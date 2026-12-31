import Sabrina.Kernel.SaturationCompleteness.CertifyCore
import Sabrina.Kernel.SaturationCompleteness.CertifyLabels

/-!
# Tree-exact 2-way chain closure (`RoundTrip` + 1-bit `Up`/`Down` direction)

In the tree unravelling (`UnravelObj`), every non-nominal object `.child parent group copy target`
has a unique parent, so two distinct parents `u₁ ≠ u₂` sharing a non-nominal saturation node `w`
never form a V-path `u₁ → w ← u₂` in the model. This module computes and certifies:

1. `RTTable`: sparse self-returning automaton state transitions `RoundTrip u q₁ q₂` staying within
   each node's non-nominal subtree (loops, transitivity, and group-matched downward-then-upward
   excursions).
2. `buildTreeChainAllVis` / `certTreeChainAllVisOk` / `certTreeChainAllNodesD`: tree-exact forward
   closure for `TreeAutoAllClosed`, packing `(q, dir)` as `packQD q dir = 2 * q + dir.toNat`.
3. `buildTreeChainExistWitness` / `checkTreeChainExistAuto`: tree-exact backward-BFS refutation
   certificate for `TreeAutoExistClosed`.

When `RTTable` exceeds a safe pair cap (`rtPairCap`), callers fall back cleanly to the collapsed
graph checker (`AutoAllClosed` / `AutoExistClosed`).
-/

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

/-- Pack automaton state `q` and direction `d` (`false` = Up+Down, `true` = Down-only) into one `Nat`. -/
@[inline] def packQD (q : Nat) (d : Bool) : Nat :=
  q * 2 + if d then 1 else 0

@[inline] def unpackQ (qd : Nat) : Nat := qd / 2
@[inline] def unpackD (qd : Nat) : Bool := qd % 2 == 1

/-- Check a predicate over all `CanonUpStep`s from canonical node `u`. -/
@[inline] def allCanonUpSteps (ix : CoreTBox.Index) (st : State)
    (tbl : NomCanonTable) (u : Nat) (f : Nat → Nat → Bool) : Bool :=
  (tbl.members.getD u #[]).all fun w =>
    (st.inn.getD w #[]).all fun p => f (ix.inverse.getD p.1 p.1) p.2

/-- Check a predicate over all `CanonDownStep`s from canonical node `u`. -/
@[inline] def allCanonDownSteps (st : State) (crit : Array Bool)
    (tbl : NomCanonTable) (u : Nat) (f : Nat → Nat → Bool) : Bool :=
  (st.out.getD u #[]).all fun e =>
    !isActive st crit e.target || f e.role (tbl.canonArr.getD e.target e.target)

/-- Check a predicate over all `CanonRevUpStep`s from canonical node `u'`. -/
@[inline] def allCanonRevUpSteps (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (tbl : NomCanonTable) (u' : Nat) (f : Nat → Nat → Bool) : Bool :=
  (st.out.getD u' #[]).all fun e =>
    !isActive st crit e.target ||
      f (ix.inverse.getD e.role e.role) (tbl.canonArr.getD e.target e.target)

/-- Check a predicate over all `CanonRevDownStep`s from canonical node `u'`. -/
@[inline] def allCanonRevDownSteps (st : State) (tbl : NomCanonTable)
    (u' : Nat) (f : Nat → Nat → Bool) : Bool :=
  (tbl.members.getD u' #[]).all fun w =>
    (st.inn.getD w #[]).all fun p => f p.1 p.2

/-! ### 1. Sparse Round-Trip Table (`RTTable`) -/

/-- Precomputed sparse self-returning automaton transitions `(q₁, q₂)` (`q₁ ≠ q₂`) per node,
    together with indexed forward/backward maps and per-role transition lists. -/
structure RTTable where
  pairs : Array (Std.HashSet (Nat × Nat))
  bySrc : Array (Std.HashMap Nat (Array Nat))
  byDst : Array (Std.HashMap Nat (Array Nat))
  roleTrans : Array (Array (Nat × Nat))
  revStepMap : Array (Std.HashMap Nat (Array Nat))
  overflowed : Bool

/-- Dynamic pair cap for `buildRTTable` before falling back to collapsed chain closure. -/
def rtPairCap : Nat := 16000000

/-- Build the sparse `RTTable` on active nodes via a worklist over loops, group-matched
    downward-then-upward excursions, and transitive composition. -/
def buildRTTable (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (cap : Nat := rtPairCap) : RTTable := Id.run do
  let n := st.rep.size
  let numRoles := c.table.roles.size
  let revStepMap := buildAutoRevStepMap auto
  let mut roleTrans : Array (Array (Nat × Nat)) := Array.replicate numRoles #[]
  for q in [0:auto.numStates] do
    for (a, q') in auto.stepList.getD q #[] do
      if a < numRoles then
        roleTrans := roleTrans.modify a (·.push (q, q'))
  let mut hasNom : Array Bool := Array.replicate n false
  for u in [0:n] do
    if isActive st crit u then
      hasNom := hasNom.set! u (hasPosNomArr c st u)
  -- Group-matched incoming parent excursions into each non-nominal target `w`:
  -- `parentExcs[w]` stores `(u, e1.role, inv e2.role)` for `e1, e2 ∈ out[u]` with `e1.group = e2.group`, `e1.target = w`.
  let mut parentExcs : Array (Array (Nat × Nat × Nat)) := Array.replicate n #[]
  let mut pairs : Array (Std.HashSet (Nat × Nat)) := Array.replicate n {}
  let mut bySrc : Array (Std.HashMap Nat (Array Nat)) := Array.replicate n {}
  let mut byDst : Array (Std.HashMap Nat (Array Nat)) := Array.replicate n {}
  let mut queue : Array (Nat × Nat × Nat) := #[]
  let mut totalPairs : Nat := 0
  let mut overflowed := false
  let mut pairStepCache : Std.HashMap (Nat × Nat) (Array (Nat × Nat)) := {}
  for u in [0:n] do
    if overflowed then break
    if !isActive st crit u then continue
    -- 1. Self-loops at `u`
    for a in st.loops.getD u {} do
      for (q1, q2) in roleTrans.getD a #[] do
        if q1 != q2 && !(pairs[u]!).contains (q1, q2) then
          pairs := pairs.modify u (·.insert (q1, q2))
          bySrc := bySrc.modify u fun m => m.alter q1 fun o => some ((o.getD #[]).push q2)
          byDst := byDst.modify u fun m => m.alter q2 fun o => some ((o.getD #[]).push q1)
          queue := queue.push (u, q1, q2)
          totalPairs := totalPairs + 1
          if totalPairs > cap then overflowed := true
    if overflowed then break
    -- 2. Group-matched 0-step excursions `(e1, e2)` from `u` to non-nominal `w`
    let edges := st.out.getD u #[]
    for e1 in edges do
      if overflowed then break
      let w := e1.target
      if !isActive st crit w || hasNom.getD w true then continue
      for e2 in edges do
        if e1.group != e2.group then continue
        let r1 := e1.role
        let r2 := ix.inverse.getD e2.role e2.role
        parentExcs := parentExcs.modify w (·.push (u, r1, r2))
        let ps ← match pairStepCache[(r1, r2)]? with
          | some arr => pure arr
          | none =>
            let mut arr : Array (Nat × Nat) := #[]
            for (q1, qa) in roleTrans.getD r1 #[] do
              if let some q2 := (auto.step.getD qa {})[r2]? then
                if q1 != q2 then arr := arr.push (q1, q2)
            pairStepCache := pairStepCache.insert (r1, r2) arr
            pure arr
        for (q1, q2) in ps do
          if !(pairs[u]!).contains (q1, q2) then
            pairs := pairs.modify u (·.insert (q1, q2))
            bySrc := bySrc.modify u fun m => m.alter q1 fun o => some ((o.getD #[]).push q2)
            byDst := byDst.modify u fun m => m.alter q2 fun o => some ((o.getD #[]).push q1)
            queue := queue.push (u, q1, q2)
            totalPairs := totalPairs + 1
            if totalPairs > cap then overflowed := true
  -- 3. Fixpoint: transitivity at `w` + nested excursions into parents of `w`
  let mut head := 0
  while head < queue.size && !overflowed do
    let (w, qa, qb) := queue[head]!
    head := head + 1
    -- Transitivity: `(q0, qa) + (qa, qb) -> (q0, qb)`
    let preds := (byDst[w]!).getD qa #[]
    for q0 in preds do
      if q0 != qb && !(pairs[w]!).contains (q0, qb) then
        pairs := pairs.modify w (·.insert (q0, qb))
        bySrc := bySrc.modify w fun m => m.alter q0 fun o => some ((o.getD #[]).push qb)
        byDst := byDst.modify w fun m => m.alter qb fun o => some ((o.getD #[]).push q0)
        queue := queue.push (w, q0, qb)
        totalPairs := totalPairs + 1
        if totalPairs > cap then overflowed := true
    if overflowed then break
    -- Transitivity: `(qa, qb) + (qb, q3) -> (qa, q3)`
    let succs := (bySrc[w]!).getD qb #[]
    for q3 in succs do
      if qa != q3 && !(pairs[w]!).contains (qa, q3) then
        pairs := pairs.modify w (·.insert (qa, q3))
        bySrc := bySrc.modify w fun m => m.alter qa fun o => some ((o.getD #[]).push q3)
        byDst := byDst.modify w fun m => m.alter q3 fun o => some ((o.getD #[]).push qa)
        queue := queue.push (w, qa, q3)
        totalPairs := totalPairs + 1
        if totalPairs > cap then overflowed := true
    if overflowed then break
    -- Nested excursions: `u --r1--> w --(qa, qb)--> w --r2--> u`
    let pex := parentExcs.getD w #[]
    if !pex.isEmpty then
      let stepQb := auto.step.getD qb {}
      let revQa := revStepMap.getD qa {}
      if !stepQb.isEmpty && !revQa.isEmpty then
        for (u, r1, r2) in pex do
          if let some q2 := stepQb[r2]? then
            for q1 in revQa.getD r1 #[] do
              if q1 != q2 && !(pairs[u]!).contains (q1, q2) then
                pairs := pairs.modify u (·.insert (q1, q2))
                bySrc := bySrc.modify u fun m => m.alter q1 fun o => some ((o.getD #[]).push q2)
                byDst := byDst.modify u fun m => m.alter q2 fun o => some ((o.getD #[]).push q1)
                queue := queue.push (u, q1, q2)
                totalPairs := totalPairs + 1
                if totalPairs > cap then overflowed := true
  return { pairs, bySrc, byDst, roleTrans, revStepMap, overflowed }

/-- Verified parallel checker for `RTTable`: guarantees that every `RoundTrip c st crit auto u q₁ q₂`
    at an active node `u` (with `q₁ < auto.numStates`) satisfies `q₁ = q₂ ∨ (q₁, q₂) ∈ rt.pairs[u]`. -/
def checkRTTable (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (rt : RTTable) : Bool :=
  let n := st.rep.size
  let roleTransOk := allRange auto.numStates fun q =>
    (auto.stepList.getD q #[]).all fun aq =>
      (rt.roleTrans.getD aq.1 #[]).contains (q, aq.2)
  let revStepOk := allRange auto.numStates fun q =>
    (auto.stepList.getD q #[]).all fun aq =>
      ((rt.revStepMap.getD aq.2 {}).getD aq.1 #[]).contains q
  let nodesOk := parAllRangeC n fun u =>
    if !isActive st crit u then true
    else
      let ps := rt.pairs.getD u {}
      let srcM := rt.bySrc.getD u {}
      let dstM := rt.byDst.getD u {}
      let idxOk := allHashSet ps fun qq =>
        (srcM.getD qq.1 #[]).contains qq.2 && (dstM.getD qq.2 #[]).contains qq.1
      let transOk := allHashSet ps fun qq =>
        (srcM.getD qq.2 #[]).all fun q3 => qq.1 == q3 || ps.contains (qq.1, q3)
      let loopOk := allHashSet (st.loops.getD u {}) fun a =>
        (rt.roleTrans.getD a #[]).all fun qq => qq.1 == qq.2 || ps.contains qq
      let edges := st.out.getD u #[]
      let excOk := edges.all fun e1 =>
        let w := e1.target
        if !isActive st crit w || hasPosNomArr c st w then true
        else
          let wPs := rt.pairs.getD w {}
          edges.all fun e2 =>
            if e1.group != e2.group then true
            else
              let r2 := ix.inverse.getD e2.role e2.role
              let exc0 := (rt.roleTrans.getD e1.role #[]).all fun qqa =>
                match (auto.step.getD qqa.2 {})[r2]? with
                | some q2 => qqa.1 == q2 || ps.contains (qqa.1, q2)
                | none => true
              let excRt := allHashSet wPs fun qab =>
                match (auto.step.getD qab.2 {})[r2]? with
                | some q2 =>
                  ((rt.revStepMap.getD qab.1 {}).getD e1.role #[]).all fun q1 =>
                    q1 == q2 || ps.contains (q1, q2)
                | none => true
              exc0 && excRt
      idxOk && transOk && loopOk && excOk
  roleTransOk && revStepOk && nodesOk

/-! ### 2. Tree-Exact Chain Universal Closure (`TreeAutoAllClosed`) -/

/-- Untrusted multi-source forward BFS computing reachable `(u, packQD q dir)` pairs per active
    chain-affected universal `(ρ', g)` under tree-exact `(Up | Down) + RT` steps. -/
def buildTreeChainAllVis (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) (auto : RoleAuto) (nomTbl : NomCanonTable) (rt : RTTable) :
    Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := Id.run do
  let t := c.table
  let n := st.rep.size
  let canonOf (u : Nat) : Nat := nomTbl.canonArr.getD u u
  let mut hasNom : Array Bool := Array.replicate n false
  for u in [0:n] do
    if isActive st crit u then
      hasNom := hasNom.set! u (hasPosNomArr c st u)
  let mut rootsByPair : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for v in [0:n] do
    if !isActive st crit v then continue
    if !hasNom.getD v false &&
        (st.out.getD v #[]).isEmpty && (st.inn.getD v #[]).isEmpty && (st.loops.getD v {}).isEmpty then
      continue
    let cv := canonOf v
    for j in st.labelList.getD v #[] do
      if let .all ρ' g := t.nodes.getD j .top then
        if affSet.contains ρ' then
          rootsByPair := rootsByPair.alter (ρ', g) fun o => some ((o.getD #[]).push cv)
  let mut out : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := {}
  for ((ρ', g), roots) in rootsByPair do
    let q0 := auto.init.getD ρ' 0
    let mut vis : Std.HashSet (Nat × Nat) := {}
    let mut queue : Array (Nat × Nat) := #[]
    for cv in roots do
      let k0 := (cv, packQD q0 false)
      if !vis.contains k0 then
        vis := vis.insert k0
        queue := queue.push k0
    let mut head := 0
    while head < queue.size do
      let (u, qd) := queue[head]!
      head := head + 1
      let q := unpackQ qd
      let d := unpackD qd
      -- 1. RoundTrip transitions at `u` (preserving `d`)
      for q' in (rt.bySrc.getD u {}).getD q #[] do
        let k' := (u, packQD q' d)
        if !vis.contains k' then
          vis := vis.insert k'
          queue := queue.push k'
      let stepQ := auto.step.getD q {}
      if stepQ.isEmpty then continue
      -- 2. Downward edges (`out[u]`): sets `d' = !hasNom[cu']`
      for e in st.out.getD u #[] do
        if isActive st crit e.target then
          let cu' := canonOf e.target
          if let some q' := stepQ[e.role]? then
            let d' := !hasNom.getD cu' false
            let k' := (cu', packQD q' d')
            if !vis.contains k' then
              vis := vis.insert k'
              queue := queue.push k'
      -- 3. Upward edges (`inn[w]` for `w ∈ members[u]`): ONLY when `d = false`
      if !d then
        for w in nomTbl.members.getD u #[] do
          for (ρ_in, u') in st.inn.getD w #[] do
            if isActive st crit u' && canonOf u' == u' then
              let a := ix.inverse.getD ρ_in ρ_in
              if let some q' := stepQ[a]? then
                let k' := (u', packQD q' false)
                if !vis.contains k' then
                  vis := vis.insert k'
                  queue := queue.push k'
    if !vis.isEmpty then
      out := out.insert (ρ', g) vis
  return out

/-- Semantic soundness property of a tree-exact chain-all visibility map `visMap`. -/
def TreeChainAllVisSound (c : CoreTBox p) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (visMap : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))) : Prop :=
  ∀ (ρ' g : Nat) (vis : Std.HashSet (Nat × Nat)), visMap[(ρ', g)]? = some vis →
    ∀ u q d, (u, packQD q d) ∈ vis →
      ActiveNode st crit u ∧
      q < auto.numStates ∧
      (auto.nullable.getD q false = true → g ∈ st.labels.getD u {}) ∧
      (∀ q', RoundTrip c st crit auto u q q' → (u, packQD q' d) ∈ vis) ∧
      (d = false → ∀ a u', ActiveNode st crit u' → canonNom c st crit u' = u' →
        CanonUpStep c st crit u a u' →
        ∀ q', (auto.step.getD q {})[a]? = some q' → (u', packQD q' false) ∈ vis) ∧
      (∀ a u', ActiveNode st crit u' → canonNom c st crit u' = u' →
        CanonDownStep c st crit u a u' →
        ∀ q', (auto.step.getD q {})[a]? = some q' →
        (hasPosNom c st u' → (u', packQD q' false) ∈ vis) ∧
        (¬ hasPosNom c st u' → (u', packQD q' true) ∈ vis))

/-- Parallel verifier for `TreeChainAllVisSound` assuming verified `RTTable`. -/
def certTreeChainAllVisOk (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (nomTbl : NomCanonTable) (rt : RTTable)
    (visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))) : Bool :=
  parAllHashMap visByPair fun pg vis =>
    let g := pg.2
    parAllHashSet vis fun uqd =>
      let u := uqd.1
      let q := unpackQ uqd.2
      let d := unpackD uqd.2
      isActive st crit u &&
      decide (q < auto.numStates) &&
      (!auto.nullable.getD q false || (st.labels.getD u {}).contains g) &&
      ((rt.bySrc.getD u {}).getD q #[]).all (fun q' => vis.contains (u, packQD q' d)) &&
      (d || allCanonUpSteps ix st nomTbl u fun a u' =>
        !(isActive st crit u' && nomTbl.canonArr.getD u' u' == u') ||
        match (auto.step.getD q {})[a]? with
        | some q' => vis.contains (u', packQD q' false)
        | none => true) &&
      allCanonDownSteps st crit nomTbl u fun a u' =>
        !(isActive st crit u' && nomTbl.canonArr.getD u' u' == u') ||
        match (auto.step.getD q {})[a]? with
        | some q' => vis.contains (u', packQD q' (!hasPosNomArr c st u'))
        | none => true

/-- Per-node checker for tree-exact `allChainClosed` + all `.max` fields, using verified `visByPair`. -/
def certLabelsTreeChainMaxNodesD (c : CoreTBox p) (ix : CoreTBox.Index) (st : State)
    (crit : Array Bool) (affSet : Std.HashSet Nat) (auto : RoleAuto) (nomTbl : NomCanonTable)
    (visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)))
    (dualArr : Array (Option Nat)) : Bool :=
  let t := c.table
  let n := st.rep.size
  let tightList : Array (Array (Nat × Nat)) := Id.run do
    let mut out : Array (Array (Nat × Nat)) := Array.replicate n #[]
    for w in [0:n] do
      if isActive st crit w then
        let mut ts : Array (Nat × Nat) := #[]
        for j in st.labelList.getD w #[] do
          if let .max m s d := t.nodes.getD j .top then
            if mergeCandidates c ix st w s d == m then
              ts := ts.push (s, d)
        if !ts.isEmpty then out := out.set! w ts
    return out
  let decidedAt (w d : Nat) : Bool :=
    let lw := st.labels.getD w {}
    lw.contains d || match dualArr.getD d none with
      | some nd => lw.contains nd
      | none => false
  parAllRangeC n fun v =>
    if !isActive st crit v then true
    else
      let lab := st.labels.getD v {}
      let edges := st.out.getD v #[]
      let inc := st.inn.getD v #[]
      let loops := st.loops.getD v {}
      let labelsOk := (st.labelList.getD v #[]).all fun j =>
        match t.nodes.getD j .top with
        | .all ρ' g =>
          !affSet.contains ρ' ||
          (edges.isEmpty && inc.isEmpty && loops.isEmpty) ||
          (let cv := nomTbl.canonArr.getD v v
           let q0 := auto.init.getD ρ' 0
           match visByPair[(ρ', g)]? with
           | some vis => vis.contains (cv, packQD q0 false)
           | none => false)
        | .max m s d =>
          decide (s < t.roles.size) &&
          !affSet.contains s &&
          decide (mergeCandidates c ix st v s d ≤ m) &&
          (!loops.contains s || decidedAt v d) &&
          edges.all (fun e => !(ix.superRoles.getD e.role #[]).contains s || decidedAt e.target d) &&
          (mergeCandidates c ix st v s d != m || (tightList.getD v #[]).contains (s, d))
        | _ => true
      let tightParentOk := edges.all fun e =>
        let tl := tightList.getD e.target #[]
        tl.isEmpty || hasPosNomArr c st e.target ||
        tl.all fun (s, d) =>
          !(ix.superRoles.getD e.role #[]).contains (ix.inverse.getD s s) ||
          (!lab.contains d && match dualArr.getD d none with
            | some nd => lab.contains nd
            | none => false)
      labelsOk && tightParentOk

/-! ### 3. Tree-Exact Chain Existential Refutation (`TreeAutoExistClosed`) -/

/-- Untrusted backward-BFS witness for verifying `TreeAutoExistClosed` over chain-affected
    antecedent existentials using tree-exact `(Up | Down) + RT` steps. -/
structure TreeChainExistWitness where
  reachByRole : Std.HashMap Nat (Std.HashSet Nat)
  accStatesForFiller : Std.HashMap Nat (Array Nat)
  witnessedAt : Std.HashMap (Nat × Nat) (Std.HashSet Nat)
  initToChainAntesF : Std.HashMap (Nat × Nat) (Array Nat)

def buildTreeChainExistWitness (c : CoreTBox p) (ix : CoreTBox.Index) (st : State)
    (crit : Array Bool) (auto : RoleAuto) (nomTbl : NomCanonTable) (rt : RTTable)
    (chainExistTriples : Array (Nat × Nat × Nat)) : TreeChainExistWitness := Id.run do
  let n := st.rep.size
  let canonOf (u : Nat) : Nat := nomTbl.canonArr.getD u u
  let mut hasNom : Array Bool := Array.replicate n false
  for u in [0:n] do
    if isActive st crit u then
      hasNom := hasNom.set! u (hasPosNomArr c st u)
  let mut reachByRole : Std.HashMap Nat (Std.HashSet Nat) := {}
  let mut accStatesForFiller : Std.HashMap Nat (Array Nat) := {}
  let mut initToChainAntesF : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for (k, r, f) in chainExistTriples do
    let q0 := auto.init.getD r 0
    initToChainAntesF := initToChainAntesF.alter (q0, f) fun o => some ((o.getD #[]).push k)
    let rset ← match reachByRole[r]? with
      | some s => pure s
      | none =>
        let reach := autoReachableStates auto q0
        let mut s : Std.HashSet Nat := {}
        for q in reach do
          s := s.insert q
        reachByRole := reachByRole.insert r s
        pure s
    for q in rset do
      if auto.nullable.getD q false then
        accStatesForFiller := accStatesForFiller.alter f fun o =>
          let arr := o.getD #[]
          some (if arr.contains q then arr else arr.push q)
  let revStepMap := rt.revStepMap
  let mut witnessedAt : Std.HashMap (Nat × Nat) (Std.HashSet Nat) := {}
  let mut witQ : Array (Nat × Nat × Nat) := #[]
  let pushWit (wm : Std.HashMap (Nat × Nat) (Std.HashSet Nat))
      (wq : Array (Nat × Nat × Nat)) (u qd f : Nat) :
      Std.HashMap (Nat × Nat) (Std.HashSet Nat) × Array (Nat × Nat × Nat) :=
    if (wm.getD (u, qd) {}).contains f then (wm, wq)
    else (wm.alter (u, qd) fun old => some ((old.getD {}).insert f), wq.push (u, qd, f))
  for u in [0:n] do
    if !isActive st crit u || canonOf u != u then continue
    for f in st.labelList.getD u #[] do
      for q in accStatesForFiller.getD f #[] do
        let (wm1, wq1) := pushWit witnessedAt witQ u (packQD q false) f
        let (wm2, wq2) := pushWit wm1 wq1 u (packQD q true) f
        witnessedAt := wm2; witQ := wq2
  let mut wh := 0
  while wh < witQ.size do
    let (u', qd', f) := witQ[wh]!
    wh := wh + 1
    let q' := unpackQ qd'
    let d' := unpackD qd'
    -- 1. Backward RoundTrip at `u'` (preserving `d'`)
    for q in (rt.byDst.getD u' {}).getD q' #[] do
      let (wm1, wq1) := pushWit witnessedAt witQ u' (packQD q d') f
      witnessedAt := wm1; witQ := wq1
    let rmap := revStepMap.getD q' {}
    if rmap.isEmpty then continue
    -- 2. Backward CanonRevDownStep (`inn[w]`): only when `d' == !hasNom[u']`, populates BOTH `false` and `true`
    if d' == !hasNom.getD u' false then
      for w in nomTbl.members.getD u' #[] do
        for (a, u) in st.inn.getD w #[] do
          if isActive st crit u && canonOf u == u then
            for q in rmap.getD a #[] do
              let (wm1, wq1) := pushWit witnessedAt witQ u (packQD q false) f
              let (wm2, wq2) := pushWit wm1 wq1 u (packQD q true) f
              witnessedAt := wm2; witQ := wq2
    -- 3. Backward CanonRevUpStep (`out[u']`): only when `d' = false`, populates `false`
    if !d' then
      for e in st.out.getD u' #[] do
        if isActive st crit e.target then
          let cu := canonOf e.target
          let a := ix.inverse.getD e.role e.role
          for q in rmap.getD a #[] do
            let (wm1, wq1) := pushWit witnessedAt witQ cu (packQD q false) f
            witnessedAt := wm1; witQ := wq1
  return { reachByRole, accStatesForFiller, witnessedAt, initToChainAntesF }

/-- Verified parallel checker for `TreeAutoExistClosed`, assuming verified `RTTable`. -/
def checkTreeChainExistAuto (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (nomTbl : NomCanonTable) (rt : RTTable)
    (chainExistTriples : Array (Nat × Nat × Nat)) : Bool :=
  if chainExistTriples.isEmpty then true
  else
    let n := st.rep.size
    let w := buildTreeChainExistWitness c ix st crit auto nomTbl rt chainExistTriples
    let reachOk := chainExistTriples.all fun krf =>
      let r := krf.2.1
      let q0 := auto.init.getD r 0
      let rset := w.reachByRole.getD r {}
      rset.contains q0 &&
      allHashSet rset fun q =>
        (auto.stepList.getD q #[]).all fun aq => rset.contains aq.2
    let accMapOk := chainExistTriples.all fun krf =>
      let r := krf.2.1
      let f := krf.2.2
      allHashSet (w.reachByRole.getD r {}) fun q =>
        !auto.nullable.getD q false || (w.accStatesForFiller.getD f #[]).contains q
    let initMapOk := chainExistTriples.all fun krf =>
      let q0 := auto.init.getD krf.2.1 0
      (w.initToChainAntesF.getD (q0, krf.2.2) #[]).contains krf.1
    let witBaseOk := parAllRangeC n fun u =>
      if !isActive st crit u || nomTbl.canonArr.getD u u != u then true
      else
        (st.labelList.getD u #[]).all fun f =>
          (w.accStatesForFiller.getD f #[]).all fun q =>
            (w.witnessedAt.getD (u, packQD q false) {}).contains f &&
            (w.witnessedAt.getD (u, packQD q true) {}).contains f
    let witStepOk := parAllHashMap w.witnessedAt fun uqd fs =>
      let u' := uqd.1
      let q' := unpackQ uqd.2
      let d' := unpackD uqd.2
      let rtOk := ((rt.byDst.getD u' {}).getD q' #[]).all fun q =>
        let dst := w.witnessedAt.getD (u', packQD q d') {}
        allHashSet fs fun f => dst.contains f
      let revDownOk :=
        (d' != !hasPosNomArr c st u') ||
        allCanonRevDownSteps st nomTbl u' fun a u =>
          !(isActive st crit u && nomTbl.canonArr.getD u u == u) ||
          ((rt.revStepMap.getD q' {}).getD a #[]).all fun q =>
            let dstF := w.witnessedAt.getD (u, packQD q false) {}
            let dstT := w.witnessedAt.getD (u, packQD q true) {}
            allHashSet fs fun f => dstF.contains f && dstT.contains f
      let revUpOk :=
        d' ||
        allCanonRevUpSteps ix st crit nomTbl u' fun a u =>
          !(isActive st crit u && nomTbl.canonArr.getD u u == u) ||
          ((rt.revStepMap.getD q' {}).getD a #[]).all fun q =>
            let dstF := w.witnessedAt.getD (u, packQD q false) {}
            allHashSet fs fun f => dstF.contains f
      rtOk && revDownOk && revUpOk
    let witInitOk := parAllHashMap w.witnessedAt fun vqd fs =>
      !isActive st crit vqd.1 || unpackD vqd.2 ||
      allHashSet fs fun f =>
        (w.initToChainAntesF.getD (unpackQ vqd.2, f) #[]).all (st.labels.getD vqd.1 {}).contains
    reachOk && accMapOk && initMapOk && witBaseOk && witStepOk && witInitOk

end Sabrina.OWL2.SatGraph.Verification
