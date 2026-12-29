import Sabrina.Kernel.LocalModelCheck.CertCtx
import Proofs.Kernel.SatHelpers

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-! ### 4. O(|g|) Local Model Checker (`checkLocalModel`) -/

/-- Collect one qualifying `LocalEdge` per distinct edge group (used for `.min cnt ρ f` with
    multiple non-nominal witness groups). -/
def collectMinWitnesses (seen : List Nat) (okEdge : LocalEdge → Bool) :
    List LocalEdge → List LocalEdge
  | [] => []
  | e :: es =>
    if okEdge e && !seen.contains e.group then
      e :: collectMinWitnesses (e.group :: seen) okEdge es
    else
      collectMinWitnesses seen okEdge es

/-- Collect one qualifying `LocalEdge` per distinct key (used for `.min cnt ρ f` with
    multiple nominal witnesses distinguished by canonical nominal target). -/
def collectMinNomWitnesses (seen : List Nat) (keyOf : LocalEdge → Nat) (okEdge : LocalEdge → Bool) :
    List LocalEdge → List LocalEdge
  | [] => []
  | e :: es =>
    let k := keyOf e
    if okEdge e && !seen.contains k then
      e :: collectMinNomWitnesses (k :: seen) keyOf okEdge es
    else
      collectMinNomWitnesses seen keyOf okEdge es

/-- Local version of `mergeCandidates` on local node `u < g.rep.size`. -/
def localMergeCandidates (ix : CoreTBox.Index) (st : State) (g : LocalGraph) (u s d : Nat) :
    Nat := Id.run do
  let mut groups : Std.HashMap Nat Nat := {}
  for edge in g.out.getD u #[] do
    let tLab := match edge.target with
      | .localNode u' => g.labels.getD u' {}
      | .satNode v => st.labels.getD v {}
    if (ix.superRoles.getD edge.role #[]).contains s && tLab.contains d then
      groups := groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
  let self := if (g.loops.getD u {}).contains s && (g.labels.getD u {}).contains d then 1 else 0
  return groups.toArray.foldl (fun acc entry => acc + entry.2) self

/-- Local data concepts at node `u < g.rep.size`. -/
def localNodeData (t : Table) (g : LocalGraph) (u : Nat) : List Concept :=
  (g.labelList.getD u #[]).toList.filterMap fun j =>
    (t.concepts[j]?).filter isDataConcept

/-- Single fold step computing the canonical nominal representative of a local node `u`
    in `graftState st g`, represented as a `LocalTarget`. -/
def localCanonStep (c : CoreTBox p) (st : State) (crit : Array Bool) (g : LocalGraph)
    (acc : Option LocalTarget) (j : Nat) : Option LocalTarget :=
  if decide (j < c.table.concepts.size) then
    match c.concept j with
    | .nom _ true =>
      match st.nodeOf[j]? with
      | some r =>
        let cand? : Option LocalTarget :=
          match overrideLookup g.nomOverrides r with
          | some u_r => if u_r < g.rep.size then some (.localNode u_r) else none
          | none => if isActive st crit r && !isDeactivated g r then some (.satNode r) else none
        match cand? with
        | some t =>
          some (match acc with
            | none => t
            | some cur =>
              match cur, t with
              | .satNode r1, .satNode r2 => .satNode (min r1 r2)
              | .satNode r1, .localNode _ => .satNode r1
              | .localNode _, .satNode r2 => .satNode r2
              | .localNode u1, .localNode u2 => .localNode (min u1 u2))
        | none => acc
      | none => acc
    | _ => acc
  else acc

/-- Computable canonical nominal representative of local node `u < g.rep.size` in `graftState st g`. -/
def localCanon (c : CoreTBox p) (st : State) (crit : Array Bool) (g : LocalGraph) (u : Nat) :
    LocalTarget :=
  ((g.labelList.getD u #[]).foldl (localCanonStep c st crit g) none).getD (.localNode u)

structure LocalCanonTable where
  canonArr : Array LocalTarget
  members : Array (Array Nat)

def buildLocalCanonTable (c : CoreTBox p) (st : State) (crit : Array Bool) (g : LocalGraph) :
    LocalCanonTable := Id.run do
  let m := g.rep.size
  let mut cArr : Array LocalTarget := Array.ofFn (n := m) fun i => .localNode i.val
  let mut mems : Array (Array Nat) := Array.replicate m #[]
  for u in [0:m] do
    let cu := localCanon c st crit g u
    cArr := cArr.set! u cu
    if let .localNode u' := cu then
      if u' < m then mems := mems.modify u' (·.push u)
  return { canonArr := cArr, members := mems }

def targetCanon (ctx : LocalCertCtx) (locTbl : LocalCanonTable) : LocalTarget → LocalTarget
  | .satNode v => .satNode (ctx.stCanonArr.getD v v)
  | .localNode u => locTbl.canonArr.getD u (.localNode u)

/-- Local-side `CanonGraphStep` iterator on canonical local node `u < g.rep.size`. -/
def allLocalCanonGraphSteps (ix : CoreTBox.Index) (ctx : LocalCertCtx) (g : LocalGraph)
    (locInn : Array (Array (Nat × Nat))) (locTbl : LocalCanonTable) (u : Nat)
    (f : Nat → LocalTarget → Bool) : Bool :=
  allHashSet (g.loops.getD u {}) (fun a => f a (.localNode u)) &&
  (g.out.getD u #[]).all (fun e => f e.role (targetCanon ctx locTbl e.target)) &&
  (locTbl.members.getD u #[]).all (fun w =>
    (locInn.getD w #[]).all (fun p => f (ix.inverse.getD p.1 p.1) (.localNode p.2)))

/-- Local-side `CanonRevGraphStep` iterator on canonical local node `u' < g.rep.size`. -/
def allLocalCanonRevGraphSteps (ix : CoreTBox.Index) (ctx : LocalCertCtx) (g : LocalGraph)
    (locInn : Array (Array (Nat × Nat))) (locTbl : LocalCanonTable) (u' : Nat)
    (f : Nat → LocalTarget → Bool) : Bool :=
  allHashSet (g.loops.getD u' {}) (fun a => f a (.localNode u')) &&
  (locTbl.members.getD u' #[]).all (fun w =>
    (locInn.getD w #[]).all (fun p => f p.1 (.localNode p.2))) &&
  (g.out.getD u' #[]).all (fun e => f (ix.inverse.getD e.role e.role) (targetCanon ctx locTbl e.target))

/-- Untrusted O(|g|) builder for `localAllVis` (chain-universal forward closure on `g`
    over exact nominal-collapsed steps). Uses dense pair IDs, packed `u * stride + q` keys,
    precomputed local canonical adjacency, and parallel per-pair BFS on large graphs. -/
def buildLocalAllVis (c : CoreTBox p) (ix : CoreTBox.Index)
    (ctx : LocalCertCtx) (g : LocalGraph) (locInn : Array (Array (Nat × Nat)))
    (locTbl : LocalCanonTable) (auto : RoleAuto) :
    Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := Id.run do
  let m := g.rep.size
  let stride := max 1 auto.numStates
  let gStride := ctx.visNodeStrideG
  let qStride := ctx.visNodeStrideQ
  let numRoles := ix.superRoles.size
  let useFlatStep := numRoles > 0 && stride * numRoles ≤ 2_000_000
  let stepFlat : Array Nat :=
    if useFlatStep then Id.run do
      let mut arr := Array.replicate (stride * numRoles) 0
      for q in [0:stride] do
        let base := q * numRoles
        for (a, q') in auto.step.getD q {} do
          if a < numRoles then
            arr := arr.set! (base + a) (q' + 1)
      return arr
    else #[]
  let stepAt (q r : Nat) : Option Nat :=
    if useFlatStep && r < numRoles then
      let v1 := stepFlat[q * numRoles + r]!
      if v1 == 0 then none else some (v1 - 1)
    else (auto.step.getD q {})[r]?
  let isCanonLoc (u : Nat) : Bool := locTbl.canonArr.getD u (.localNode u) == .localNode u
  -- Precompute canonical local-to-local adjacency once across all `(ρ', g')` pairs.
  let locCanonAdj : Array (Array (Nat × Nat)) := Id.run do
    let mut adj : Array (Array (Nat × Nat)) := Array.replicate m #[]
    for u in [0:m] do
      if !isCanonLoc u then continue
      let mut es : Array (Nat × Nat) := #[]
      for e in g.out.getD u #[] do
        if let .localNode u' := targetCanon ctx locTbl e.target then
          es := es.push (e.role, u')
      for w in locTbl.members.getD u #[] do
        for (ρ_in, u') in locInn.getD w #[] do
          if isCanonLoc u' then
            es := es.push (ix.inverse.getD ρ_in ρ_in, u')
      for a in g.loops.getD u {} do
        es := es.push (a, u)
      if !es.isEmpty then adj := adj.set! u es
    return adj
  let mut pairIdx : Std.HashMap Nat Nat := {}
  let mut touchedPairs : Array (Nat × Nat) := #[]
  let mut pairSeeds : Array (Array Nat) := #[]
  for u in [0:m] do
    -- Seed 1: 1-step local canonical successors from local nodes carrying chain-affected `.all ρ' g'`.
    if let .localNode cu := locTbl.canonArr.getD u (.localNode u) then
      let adjCu := locCanonAdj.getD cu #[]
      if !adjCu.isEmpty then
        for j in g.labelList.getD u #[] do
          if let .all ρ' g' := c.table.nodes.getD j .top then
            if ctx.affSet.contains ρ' then
              let q0 := auto.init.getD ρ' 0
              let step0Empty := !useFlatStep && (auto.step.getD q0 {}).isEmpty
              if !step0Empty then
                let pgKey := ρ' * gStride + g'
                for (a, u') in adjCu do
                  if let some q' := stepAt q0 a then
                    let pk := u' * stride + q'
                    match pairIdx[pgKey]? with
                    | some pid =>
                      pairSeeds := pairSeeds.modify pid (·.push pk)
                    | none =>
                      let pid := touchedPairs.size
                      pairIdx := pairIdx.insert pgKey pid
                      touchedPairs := touchedPairs.push (ρ', g')
                      pairSeeds := pairSeeds.push #[pk]
    -- Seed 2: transitions crossing a graft/nominal-collapsed edge into a canonical `.satNode cv`.
    if isCanonLoc u then
      for e in g.out.getD u #[] do
        if let .satNode cv := targetCanon ctx locTbl e.target then
          let a := ix.inverse.getD e.role e.role
          for (ρ', g') in ctx.stChainAlls.getD cv #[] do
            let q0 := auto.init.getD ρ' 0
            if let some q' := stepAt q0 a then
              let pgKey := ρ' * gStride + g'
              let pk := u * stride + q'
              match pairIdx[pgKey]? with
              | some pid =>
                pairSeeds := pairSeeds.modify pid (·.push pk)
              | none =>
                let pid := touchedPairs.size
                pairIdx := pairIdx.insert pgKey pid
                touchedPairs := touchedPairs.push (ρ', g')
                pairSeeds := pairSeeds.push #[pk]
          if useFlatStep && a < numRoles then
            for x in ctx.visByNode.getD cv #[] do
              let q := x % qStride
              let v1 := stepFlat[q * numRoles + a]!
              if v1 != 0 then
                let pgKey := x / qStride
                let pk := u * stride + (v1 - 1)
                match pairIdx[pgKey]? with
                | some pid =>
                  pairSeeds := pairSeeds.modify pid (·.push pk)
                | none =>
                  let pid := touchedPairs.size
                  pairIdx := pairIdx.insert pgKey pid
                  touchedPairs := touchedPairs.push (pgKey / gStride, pgKey % gStride)
                  pairSeeds := pairSeeds.push #[pk]
          else
            for x in ctx.visByNode.getD cv #[] do
              let q := x % qStride
              if let some q' := (auto.step.getD q {})[a]? then
                let pgKey := x / qStride
                let pk := u * stride + q'
                match pairIdx[pgKey]? with
                | some pid =>
                  pairSeeds := pairSeeds.modify pid (·.push pk)
                | none =>
                  let pid := touchedPairs.size
                  pairIdx := pairIdx.insert pgKey pid
                  touchedPairs := touchedPairs.push (pgKey / gStride, pgKey % gStride)
                  pairSeeds := pairSeeds.push #[pk]
  if touchedPairs.isEmpty then return {}
  let bfsOne := fun (seeds : Array Nat) => Id.run do
    let mut visPacked : Std.HashSet Nat := {}
    let mut queue : Array Nat := Array.mkEmpty seeds.size
    for pk in seeds do
      if !visPacked.contains pk then
        visPacked := visPacked.insert pk; queue := queue.push pk
    let mut head := 0
    while head < queue.size do
      let pk := queue[head]!
      head := head + 1
      let u := pk / stride
      let q := pk % stride
      if useFlatStep then
        let qOff := q * numRoles
        for (a, u') in locCanonAdj.getD u #[] do
          if a < numRoles then
            let v1 := stepFlat[qOff + a]!
            if v1 != 0 then
              let pk' := u' * stride + (v1 - 1)
              if !visPacked.contains pk' then
                visPacked := visPacked.insert pk'; queue := queue.push pk'
      else
        let stepQ := auto.step.getD q {}
        if stepQ.isEmpty then continue
        for (a, u') in locCanonAdj.getD u #[] do
          if let some q' := stepQ[a]? then
            let pk' := u' * stride + q'
            if !visPacked.contains pk' then
              visPacked := visPacked.insert pk'; queue := queue.push pk'
    let mut vis : Std.HashSet (Nat × Nat) := {}
    for pk in queue do
      vis := vis.insert (pk / stride, pk % stride)
    return vis
  let runSlice := fun (lo hi : Nat) => Id.run do
    let mut res : Array ((Nat × Nat) × Std.HashSet (Nat × Nat)) := Array.mkEmpty (hi - lo)
    for pid in [lo:hi] do
      let vis := bfsOne (pairSeeds[pid]!)
      if !vis.isEmpty then
        res := res.push (touchedPairs[pid]!, vis)
    return res
  let results : Array ((Nat × Nat) × Std.HashSet (Nat × Nat)) :=
    -- Small graphs are checked inside the per-class workers. A worker that waits for tasks makes the
    -- runtime start another thread, which opens another class: hundreds would be in memory at once.
    if m < 4096 || touchedPairs.size < 64 then runSlice 0 touchedPairs.size
    else Id.run do
      let chunks := 8
      let sz := (touchedPairs.size + chunks - 1) / chunks
      let mut tasks : Array (Task (Array ((Nat × Nat) × Std.HashSet (Nat × Nat)))) := #[]
      for k in [0:chunks] do
        let lo := k * sz
        let hi := min touchedPairs.size (lo + sz)
        if lo < hi then
          tasks := tasks.push (Task.spawn fun _ => runSlice lo hi)
      let mut merged : Array ((Nat × Nat) × Std.HashSet (Nat × Nat)) := #[]
      for tk in tasks do
        for item in tk.get do
          merged := merged.push item
      return merged
  let mut out : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := {}
  for (pg, vis) in results do
    out := out.insert pg vis
  return out

/-- Untrusted O(|g|) builder for local chain-existential backward-closure map
    `locWit` extending `ctx.witnessedAt` on `g` over exact nominal-collapsed steps. -/
def buildLocalChainExist (ix : CoreTBox.Index)
    (ctx : LocalCertCtx) (g : LocalGraph) (locInn : Array (Array (Nat × Nat)))
    (locTbl : LocalCanonTable) (auto : RoleAuto) :
    Std.HashMap (Nat × Nat) (Std.HashSet Nat) := Id.run do
  let m := g.rep.size
  let isCanonLoc (u : Nat) : Bool := locTbl.canonArr.getD u (.localNode u) == .localNode u
  let mut locWit : Std.HashMap (Nat × Nat) (Std.HashSet Nat) := {}
  let mut witQ : Array (Nat × Nat × Nat) := #[]
  -- Local filler seeds (at canonical local nodes only).
  for u in [0:m] do
    if !isCanonLoc u then continue
    for f in g.labelList.getD u #[] do
      for q in ctx.accStatesForFiller.getD f #[] do
        if !(locWit.getD (u, q) {}).contains f then
          locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
          witQ := witQ.push (u, q, f)
  -- Graft seeds: `CanonRevGraphStep cv role (n + u)` propagates `ctx.witnessedAt[(cv, q')]` to `(u, q)`.
  for u in [0:m] do
    if !isCanonLoc u then continue
    for e in g.out.getD u #[] do
      if let .satNode cv := targetCanon ctx locTbl e.target then
        for q in ctx.relStates do
          if let some q' := (auto.step.getD q {})[e.role]? then
            for f in ctx.witnessedAt.getD (cv, q') {} do
              if !(locWit.getD (u, q) {}).contains f then
                locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
                witQ := witQ.push (u, q, f)
  -- Local backward BFS for `locWit`.
  let mut wh := 0
  while wh < witQ.size do
    let (u', q', f) := witQ[wh]!
    wh := wh + 1
    let rmap := ctx.revStepMap.getD q' {}
    if rmap.isEmpty then continue
    for w in locTbl.members.getD u' #[] do
      for (a, u) in locInn.getD w #[] do
        if isCanonLoc u then
          for q in rmap.getD a #[] do
            if !(locWit.getD (u, q) {}).contains f then
              locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
              witQ := witQ.push (u, q, f)
    for e in g.out.getD u' #[] do
      if let .localNode u := targetCanon ctx locTbl e.target then
        let a := ix.inverse.getD e.role e.role
        for q in rmap.getD a #[] do
          if !(locWit.getD (u, q) {}).contains f then
            locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
            witQ := witQ.push (u, q, f)
    for a in g.loops.getD u' {} do
      for q in rmap.getD a #[] do
        if !(locWit.getD (u', q) {}).contains f then
          locWit := locWit.alter (u', q) fun o => some ((o.getD {}).insert f)
          witQ := witQ.push (u', q, f)
  return locWit

def buildLocalInn (g : LocalGraph) : Array (Array (Nat × Nat)) := Id.run do
  let m := g.rep.size
  let mut inn : Array (Array (Nat × Nat)) := Array.replicate m #[]
  for u in [0:m] do
    for e in g.out.getD u #[] do
      if let .localNode u' := e.target then
        if u' < m then inn := inn.modify u' (·.push (e.role, u))
  return inn

def buildLocalTight (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (g : LocalGraph) :
    Array (Array (Nat × Nat)) := Id.run do
  let m := g.rep.size
  let mut out : Array (Array (Nat × Nat)) := Array.replicate m #[]
  for u in [0:m] do
    let mut ts : Array (Nat × Nat) := #[]
    for j in g.labelList.getD u #[] do
      if let .max cnt s d := c.table.nodes.getD j .top then
        if localMergeCandidates ix st g u s d == cnt then ts := ts.push (s, d)
    if !ts.isEmpty then out := out.set! u ts
  return out

def checkExistFast (ctx : LocalCertCtx) (r : Nat)
    (srcLL : Array Nat) (srcLab : Std.HashSet Nat) (dstLab : Std.HashSet Nat) : Bool :=
  let exR := ctx.existByRole.getD r #[]
  if exR.isEmpty then true
  else if srcLL.size < exR.size then
    srcLL.all fun f => (ctx.existByRoleFiller.getD (r, f) #[]).all dstLab.contains
  else
    exR.all fun fk => !srcLab.contains fk.1 || dstLab.contains fk.2

def checkLabSubLL (lab : Std.HashSet Nat) (ll : Array Nat) : Bool :=
  if ll.size ≤ 16 then
    allHashSet lab ll.contains
  else
    let llSet : Std.HashSet Nat := ll.foldl (fun s j => s.insert j) {}
    allHashSet lab llSet.contains

private def buildLocInnSets (locInn : Array (Array (Nat × Nat))) :
    Array (Option (Std.HashSet (Nat × Nat))) :=
  locInn.map fun arr =>
    if arr.size ≤ 16 then none
    else some (arr.foldl (fun s p => s.insert p) {})

private theorem contains_foldl_insert_pair_lm (arr : Array (Nat × Nat))
    (init : Std.HashSet (Nat × Nat)) (x : Nat × Nat) :
    (arr.foldl (fun s p => s.insert p) init).contains x = true →
    init.contains x = true ∨ x ∈ arr.toList := by
  rw [← Array.foldl_toList]
  induction arr.toList generalizing init with
  | nil => intro h; exact Or.inl h
  | cons hd tl ih =>
    intro h
    simp only [List.foldl_cons] at h
    rcases ih (init.insert hd) h with h1 | h2
    · rw [Std.HashSet.contains_insert] at h1
      rcases Bool.or_eq_true_iff.mp h1 with hhd | hinit
      · have heq := beq_iff_eq.mp hhd
        subst heq
        exact Or.inr List.mem_cons_self
      · exact Or.inl hinit
    · exact Or.inr (List.mem_cons_of_mem _ h2)

theorem checkLocInnMem_sound {locInn : Array (Array (Nat × Nat))} {u' : Nat} {x : Nat × Nat}
    (h : (match (buildLocInnSets locInn).getD u' none with
      | some s => s.contains x
      | none => (locInn.getD u' #[]).contains x) = true) :
    x ∈ (locInn.getD u' #[]).toList := by
  by_cases hlt : u' < locInn.size
  · have hltM : u' < (buildLocInnSets locInn).size := by
      simp [buildLocInnSets, hlt]
    have hgetM : (buildLocInnSets locInn).getD u' none =
        if (locInn[u']).size ≤ 16 then none else some ((locInn[u']).foldl (fun s p => s.insert p) {}) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltM]
      simp [buildLocInnSets]
    have hgetI : locInn.getD u' #[] = locInn[u'] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]; rfl
    rw [hgetM, hgetI] at h
    rw [hgetI]
    by_cases hsz : (locInn[u']).size ≤ 16
    · rw [ite_eq_left hsz] at h
      exact mem_of_contains_array h
    · rw [ite_eq_right hsz] at h
      rcases contains_foldl_insert_pair_lm (locInn[u']) {} x h with hnil | hmem
      · simp at hnil
      · exact hmem
  · have hgeM : ¬ (u' < (buildLocInnSets locInn).size) := by
      simp [buildLocInnSets, hlt]
    have hgetM : (buildLocInnSets locInn).getD u' none = none := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    rw [hgetM] at h
    exact mem_of_contains_array h

/-- Local node `u` can serve as the root of the unravelling: when `checkLocalModel` never uses predecessor
    witnessing on it (the query root `0`, or in a multi-root model, `allowPred = false`, every node that is not
    `leaning`), or when it has no incoming local edges. -/
def localRootOk (allowPred : Bool) (st : State) (g : LocalGraph) (u : Nat) : Bool :=
  !g.mayLean allowPred u || g.out.all fun es => es.all fun e => resolveTarget st.rep.size e.target != st.rep.size + u

@[inline] abbrev localTargetLabels (st : State) (g : LocalGraph) (tgt : LocalTarget) :
    Std.HashSet Nat :=
  match tgt with
  | .localNode u' => g.labels.getD u' {}
  | .satNode v => st.labels.getD v {}

@[inline] abbrev localTargetLabelList (st : State) (g : LocalGraph) (tgt : LocalTarget) :
    Array Nat :=
  match tgt with
  | .localNode u' => g.labelList.getD u' #[]
  | .satNode v => st.labelList.getD v #[]

@[inline] abbrev localTargetHasNom (c : CoreTBox p) (ctx : LocalCertCtx) (g : LocalGraph)
    (tgt : LocalTarget) : Bool :=
  match tgt with
  | .localNode u' => hasPosNomList c (g.labelList.getD u' #[])
  | .satNode v => ctx.stHasNom.getD v false

@[inline] abbrev localDecidedAt (ctx : LocalCertCtx) (lab : Std.HashSet Nat) (d : Nat) : Bool :=
  lab.contains d || match ctx.dualOf.getD d none with
    | some nd => lab.contains nd
    | none => false

/-- Group-aware local `PredSome` check: every incoming edge `(ρ', u₀)` into local node `u`
    carries `f` on `u₀`, and either `ρ'⁻ ⊑ ρ` directly (O(1) fast path) OR every outgoing edge
    `e` from `u₀` to `u` shares its group with an edge `e'` (`e.count ≤ e'.count`) with `e'.role⁻ ⊑ ρ`. -/
@[inline] def checkLocalPredSome (ix : CoreTBox.Index) (g : LocalGraph) (u ρ f : Nat)
    (inc : Array (Nat × Nat)) : Bool :=
  inc.all fun p =>
    (g.labels.getD p.2 {}).contains f &&
    ((ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains ρ ||
      (g.out.getD p.2 #[]).all fun e =>
        e.target != .localNode u ||
        (g.out.getD p.2 #[]).any fun e' =>
          e'.group == e.group && decide (e.count ≤ e'.count) &&
          (ix.superRoles.getD (ix.inverse.getD e'.role e'.role) #[]).contains ρ)

/-- Out-of-line `.min` label witness check so Lean never hoists the `localCanon` closure
    allocation to the top of `checkLocalModel`'s per-label loop for non-`.min` labels. -/
@[noinline] def checkLocalMinWitness (c : CoreTBox p) (ix : CoreTBox.Index) (st : State)
    (crit : Array Bool) (ctx : LocalCertCtx) (g : LocalGraph) (u : Nat)
    (uHasNom allowPred : Bool) (lab loops : Std.HashSet Nat)
    (edges : Array LocalEdge) (inc : Array (Nat × Nat)) (cnt ρ f : Nat) : Bool :=
  if cnt == 0 then true
  else
    (cnt == 1 && loops.contains ρ && lab.contains f) ||
    (cnt == 1 && edges.any fun e =>
      (ix.superRoles.getD e.role #[]).contains ρ && (localTargetLabels st g e.target).contains f) ||
    edges.any (fun e => e.role == ρ && e.filler == f && decide (e.count ≥ cnt)) ||
    decide ((collectMinWitnesses [] (fun e =>
      !localTargetHasNom c ctx g e.target &&
      (ix.superRoles.getD e.role #[]).contains ρ &&
      (localTargetLabels st g e.target).contains f) edges.toList).foldl (fun acc e => acc + e.count) 0 +
      (collectMinNomWitnesses [] (fun e => match e.target with
        | .localNode u' => resolveTarget st.rep.size (localCanon c st crit g u')
        | .satNode v' => canonNom c st crit v') (fun e =>
      localTargetHasNom c ctx g e.target &&
      (ix.superRoles.getD e.role #[]).contains ρ &&
      (localTargetLabels st g e.target).contains f) edges.toList).length ≥ cnt) ||
    -- Predecessor witnessing (`PredMin`): the parent plus `cnt - 1` copies of one edge
    (g.mayLean allowPred u && !uHasNom && !inc.isEmpty &&
      checkLocalPredSome ix g u ρ f inc &&
      (decide (cnt ≤ 1) || edges.any fun e =>
        !localTargetHasNom c ctx g e.target && (ix.superRoles.getD e.role #[]).contains ρ &&
        (localTargetLabels st g e.target).contains f && decide (cnt ≤ e.count + 1)))

@[inline] def parAllHashMapIf {κ ν : Type} [BEq κ] [Hashable κ]
    (usePar : Bool) (m : Std.HashMap κ ν) (f : κ → ν → Bool) : Bool :=
  if usePar then parAllHashMap m f else allHashMap m f

/-- Whether an edge from `w` to the individual `u` gives `u` no further `s`-neighbour: `w` is an individual too, and `u`
has an `s`-edge to it. Of the nodes that `g` has for the individual, `u` must be the first. -/
def pointsBack (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (g : LocalGraph) (u s w : Nat) : Bool :=
  let ownNode? := fun (j : Nat) => match c.table.nodes.getD j .top with
    | .atom (.nom _ true) => (st.nodeOf[j]?).map (overrideLookup g.nomOverrides)
    | _ => none
  hasPosNomList c (g.labelList.getD w #[]) &&
  (g.out.getD u #[]).any (fun e => (ix.superRoles.getD e.role #[]).contains s && e.target == .localNode w) &&
  (g.labelList.getD u #[]).any (fun j => ownNode? j == some (some u)) &&
  (g.labelList.getD u #[]).all (fun j => match ownNode? j with
    | some (some u') => decide (u ≤ u')
    | some none => false
    | none => true)

/-- Per-local-node solved data edges from `solveDataCSP`. -/
def localNodeDataSol (c : CoreTBox p) (g : LocalGraph) (u : Nat) : List DataEdge :=
  let ds := localNodeData c.table g u
  if ds.isEmpty then []
  else (solveDataCSP (mkSubjectsDataCSP p [(0, ds)] [])).getD []

/-- Whether role `ρ` has no local loops and no local edges (in either direction) anywhere in `g`. -/
def localNoRoleAnywhere (ix : CoreTBox.Index) (g : LocalGraph) (ρ : Nat) : Bool :=
  allRange g.rep.size fun u =>
    !(g.loops.getD u {}).contains ρ &&
    (g.out.getD u #[]).all fun e =>
      !(ix.superRoles.getD e.role #[]).contains ρ &&
      !(ix.superRoles.getD (ix.inverse.getD e.role e.role) #[]).contains ρ

/-- Executable verifier for `SatClosed.keysClosed` on `graftState st g`. O(1) when `p.keys.isEmpty`. -/
def checkLocalKeys (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (ctx : LocalCertCtx) (g : LocalGraph) : Bool :=
  if p.keys.isEmpty then true
  else
    let t := c.table
    let n := st.rep.size
    let m := g.rep.size
    p.keys.all fun k =>
      let objAbsent := k.objProps.any fun r =>
        match t.lookupRole r with
        | some ρ => !ctx.affSet.contains ρ && noRoleAnywhere ix st crit ρ && localNoRoleAnywhere ix g ρ
        | none => false
      if objAbsent then true
      else
        let clsDual? := t.lookup k.cls.dual
        let stRuledOut (v : Nat) : Bool :=
          (match clsDual? with
           | some nd => (st.labels.getD v {}).contains nd
           | none => false) ||
          k.dataProps.any fun dp =>
            (nodeData t st v).isEmpty ||
            !(nodeDataSol c st v).any fun e => e.1 == dp && e.2.1 == 0
        let locRuledOut (u : Nat) : Bool :=
          (match clsDual? with
           | some nd => (g.labels.getD u {}).contains nd
           | none => false) ||
          k.dataProps.any fun dp =>
            (localNodeData t g u).isEmpty ||
            !(localNodeDataSol c g u).any fun e => e.1 == dp && e.2.1 == 0
        let stCands : Array Nat := Id.run do
          let mut arr : Array Nat := #[]
          for v in [0:n] do
            if isActive st crit v && !isDeactivated g v && !stRuledOut v then
              arr := arr.push v
          return arr
        let locCands : Array Nat := Id.run do
          let mut arr : Array Nat := #[]
          for u in [0:m] do
            if !locRuledOut u then
              arr := arr.push u
          return arr
        let stCandSet := arrayContainsSetC stCands
        let locCandSet := arrayContainsSetC locCands
        allRange n (fun v => !isActive st crit v || isDeactivated g v || stCandSet.contains v || stRuledOut v) &&
        allRange m (fun u => locCandSet.contains u || locRuledOut u) &&
        stCands.all (fun v₁ => stCands.all fun v₂ =>
          v₁ == v₂ || k.dataProps.any fun dp => dataEdgesDisjoint dp (nodeDataSol c st v₁) (nodeDataSol c st v₂)) &&
        stCands.all (fun v => locCands.all fun u =>
          k.dataProps.any fun dp => dataEdgesDisjoint dp (nodeDataSol c st v) (localNodeDataSol c g u)) &&
        locCands.all (fun u₁ => locCands.all fun u₂ =>
          u₁ == u₂ || k.dataProps.any fun dp => dataEdgesDisjoint dp (localNodeDataSol c g u₁) (localNodeDataSol c g u₂))

/-- Executable O(|g|) verifier certifying that `g` grafted onto `(st, crit)` yields a
    `SatClosed` completion graph and therefore a model of `p` realizing `g.labels[0]`. -/
def checkLocalModel (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (ctx : LocalCertCtx) (g : LocalGraph) (allowPred : Bool := true) : Bool :=
  let t := c.table
  let m := g.rep.size
  let botId? := t.lookup .bottom
  if m == 0 then false
  else
    -- Saturation nodes that may rely on predecessor witnessing keep it in the grafted graph:
    -- no local edge enters them and some active saturation predecessor stays active.
    let predOk := allHashSet ctx.stPredSet fun v =>
      isDeactivated g v ||
      ((g.out.all fun es => es.all fun e => resolveTarget st.rep.size e.target != v) &&
       (st.inn.getD v #[]).any fun q => isActive st crit q.2 && !isDeactivated g q.2)
    let sizesOk :=
      g.labels.size == m && g.labelList.size == m && g.out.size == m && g.loops.size == m && predOk
    -- Build local incoming edges (`locInn[u']` = all `(e.role, u)` with `e.target = .localNode u'`).
    let locInn := buildLocalInn g
    let locInnSets := buildLocInnSets locInn
    -- Verify `locInn` contains every local-to-local edge (and only valid local edges).
    let locInnOk :=
      parAllRangeC m (fun u =>
        (g.out.getD u #[]).all fun e => match e.target with
          | .localNode u' => decide (u' < m) &&
            match locInnSets.getD u' none with
            | some s => s.contains (e.role, u)
            | none => (locInn.getD u' #[]).contains (e.role, u)
          | .satNode v => isActive st crit v && !isDeactivated g v) &&
      parAllRangeC m (fun u' =>
        (locInn.getD u' #[]).all fun rp =>
          decide (rp.2 < m) &&
          (g.out.getD rp.2 #[]).any fun e => e.role == rp.1 && e.target == .localNode u')
    let nomOvOk :=
      (g.nomDeact.all fun v =>
        isActive st crit v &&
        ((st.inn.getD v #[]).all fun p => p.2 == v || !isActive st crit p.2 || isDeactivated g p.2) &&
        !isPosNomConcept c (st.rep.getD v 0)) &&
      (g.nomOverrides.all fun ru =>
        let (r, u) := ru
        isActive st crit r &&
        ((st.inn.getD r #[]).all fun p => p.2 == r || !isActive st crit p.2 || isDeactivated g p.2) &&
        (ctx.stNomUsers.getD r #[]).all (isDeactivated g) &&
        decide (u < m) &&
        g.rep.getD u 0 == st.rep.getD r 0 &&
        (st.labelList.getD r #[]).all (g.labels.getD u {}).contains &&
        (ctx.diffIndIds.all fun ab =>
          !((g.labels.getD u {}).contains ab.1 && (g.labels.getD u {}).contains ab.2)) &&
        (ctx.negObjIds.all fun rja =>
          let (ρ, ja, jb) := rja
          (!(g.labels.getD u {}).contains ja || (
            !((g.loops.getD u {}).contains ρ && (g.labels.getD u {}).contains jb) &&
            (g.out.getD u #[]).all fun e =>
              !((ix.superRoles.getD e.role #[]).contains ρ && (localTargetLabels st g e.target).contains jb))) &&
          (!(g.labels.getD u {}).contains jb ||
            (g.out.getD u #[]).all fun e =>
              !((ix.superRoles.getD e.role #[]).contains (ix.inverse.getD ρ ρ) && (localTargetLabels st g e.target).contains ja))))
    -- Local nominal-collapse table (when `ctx.auto?.isSome`).
    let locTbl : LocalCanonTable := match ctx.auto? with
      | some _ => buildLocalCanonTable c st crit g
      | none => { canonArr := #[], members := #[] }
    let locCanonOk := match ctx.auto? with
      | none => true
      | some _ =>
        parAllRangeC m fun u =>
          let cu := localCanon c st crit g u
          locTbl.canonArr.getD u (.localNode u) == cu &&
          match cu with
          | .localNode u' => decide (u' < m) && (locTbl.members.getD u' #[]).contains u
          | .satNode r => isActive st crit r && !isDeactivated g r
    -- Local tight `.max` bounds for `maxTightParent` across local edges.
    let locTight := buildLocalTight c ix st g
    -- Chain-universal check (strictly O(|g|) via indexed `ctx.stChainAlls` and `ctx.visByNode`).
    let locAllVis : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) :=
      match ctx.auto? with
      | some auto => buildLocalAllVis c ix ctx g locInn locTbl auto
      | none => {}
    let chainAllOk :=
      match ctx.auto? with
      | none => true
      | some auto =>
        -- 1. Every `(u, q) ∈ locAllVis[(ρ', g')]` is locally closed and respects `ctx.visByPair` across graft edges.
        let locVisOk := parAllHashMapIf (decide (m ≥ 256)) locAllVis fun pg lvis =>
          let stVis := ctx.visByPair.getD pg {}
          let g' := pg.2
          allHashSet lvis fun uq =>
            let (u, q) := uq
            decide (u < m) &&
            (!auto.nullable.getD q false || (g.labels.getD u {}).contains g') &&
            allLocalCanonGraphSteps ix ctx g locInn locTbl u fun a tgt =>
              match (auto.step.getD q {})[a]? with
              | none => true
              | some q' => match tgt with
                | .localNode u' =>
                  locTbl.canonArr.getD u' (.localNode u') != .localNode u' || lvis.contains (u', q')
                | .satNode cv => stVis.contains (cv, q')
        -- 2. Every graft/collapsed edge `(u, role, tgt)` with `targetCanon tgt = .satNode cv`
        --    checks `ctx.stChainAlls[cv]` and `ctx.visByNode[cv]`.
        let graftStepOk := parAllRangeC m fun u =>
          if locTbl.canonArr.getD u (.localNode u) != .localNode u then true
          else
            (g.out.getD u #[]).all fun e => match targetCanon ctx locTbl e.target with
              | .localNode _ => true
              | .satNode cv =>
                let a := ix.inverse.getD e.role e.role
                let vAllOk := (ctx.stChainAlls.getD cv #[]).all fun pg =>
                  let (ρ', _) := pg
                  let q0 := auto.init.getD ρ' 0
                  let lvis := locAllVis.getD pg {}
                  match (auto.step.getD q0 {})[a]? with
                  | none => true
                  | some q' => lvis.contains (u, q')
                let visStepOk := (ctx.visByNode.getD cv #[]).all fun x =>
                  let (ρ', g', q) := unpackVisNode ctx.visNodeStrideG ctx.visNodeStrideQ x
                  match (auto.step.getD q {})[a]? with
                  | none => true
                  | some q' => (locAllVis.getD (ρ', g') {}).contains (u, q')
                vAllOk && visStepOk
        locVisOk && graftStepOk
    -- Chain-existential check (only runs when `!ctx.chainExistTriples.isEmpty`).
    let chainExistOk :=
      if ctx.chainExistTriples.isEmpty then true
      else match ctx.auto? with
      | none => false
      | some auto =>
        let locWit := buildLocalChainExist ix ctx g locInn locTbl auto
        let baseOk := allRange m fun u =>
          if locTbl.canonArr.getD u (.localNode u) != .localNode u then true
          else
            (g.labelList.getD u #[]).all fun f =>
              (ctx.accStatesForFiller.getD f #[]).all fun q =>
                (locWit.getD (u, q) {}).contains f
        let graftInOk := allRange m fun u =>
          if locTbl.canonArr.getD u (.localNode u) != .localNode u then true
          else
            (g.out.getD u #[]).all fun e => match targetCanon ctx locTbl e.target with
              | .localNode _ => true
              | .satNode cv =>
                allHashSet ctx.relStates fun q =>
                  match (auto.step.getD q {})[e.role]? with
                  | none => true
                  | some q' =>
                    allHashSet (ctx.witnessedAt.getD (cv, q') {}) fun f =>
                      (locWit.getD (u, q) {}).contains f
        let locWitStepOk := allHashMap locWit fun uq fs =>
          allLocalCanonRevGraphSteps ix ctx g locInn locTbl uq.1 fun a tgt =>
            match tgt with
            | .localNode u =>
              locTbl.canonArr.getD u (.localNode u) != .localNode u ||
              ((ctx.revStepMap.getD uq.2 {}).getD a #[]).all fun q =>
                let dst := locWit.getD (u, q) {}
                allHashSet fs fun f => dst.contains f
            | .satNode cv =>
              ((ctx.revStepMap.getD uq.2 {}).getD a #[]).all fun q =>
                let dst := ctx.witnessedAt.getD (cv, q) {}
                allHashSet fs fun f => dst.contains f
        let locWitInitOk := allHashMap locWit fun uq fs =>
          !decide (uq.1 < m) ||
          allHashSet fs fun f =>
            (ctx.initToChainAntesF.getD (uq.2, f) #[]).all (g.labels.getD uq.1 {}).contains
        baseOk && graftInOk && locWitStepOk && locWitInitOk
    -- Per-node local closure checks on `0 .. m-1` (4-way parallel for large shared models).
    let nodesOk := parAllRangeC m fun u =>
      let lab := g.labels.getD u {}
      let ll := g.labelList.getD u #[]
      let edges := g.out.getD u #[]
      let inc := locInn.getD u #[]
      let loops := g.loops.getD u {}
      let uHasNom := hasPosNomList c ll
      -- 1. Label sync, rep, top
      let syncOk :=
        ll.all (fun j => lab.contains j && decide (j < t.concepts.size)) &&
        checkLabSubLL lab ll &&
        lab.contains (g.rep.getD u 0) &&
        match ctx.topOpt with | some j => lab.contains j | none => true
      -- 2. Edges & groups & graft obligations on `.satNode v`
      let edgesOk :=
        edges.all (fun e =>
          decide (e.role < t.roles.size) && decide (e.count ≥ 1) &&
          (localTargetLabels st g e.target).contains e.filler &&
          (!localTargetHasNom c ctx g e.target || decide (e.count ≤ 1)) &&
          -- Non-simple char: forbid edges if any char role is non-simple
          (!ctx.hasNonSimpleChar) &&
          -- Graft-specific checks on `.satNode v`
          match e.target with
          | .localNode _ => true
          | .satNode v =>
            let invR := ix.inverse.getD e.role e.role
            let invSups := ix.superRoles.getD invR #[]
            -- `allClosedInn` + `nomCoLe` on `v` for the new incoming edge `(e.role, n + u)`
            (st.labelList.getD v #[]).all (fun j => match t.nodes.getD j .top with
              | .all ρ' g' => !invSups.contains ρ' || lab.contains g'
              | .max _ s d => !ctx.stHasNom.getD v false || !invSups.contains s ||
                match ctx.dualOf.getD d none with | some nd => lab.contains nd | none => false
              | _ => true) &&
            -- `tboxExist` (non-affected `inn` disjunct) on `v`
            invSups.all (fun r =>
              ctx.affSet.contains r ||
              checkExistFast ctx r ll lab (st.labels.getD v {})) &&
            -- `maxTightParent` on `v`
            (ctx.tightList.getD v #[]).all (fun sd =>
              !(ix.superRoles.getD e.role #[]).contains (ix.inverse.getD sd.1 sd.1) ||
              (!lab.contains sd.2 && match ctx.dualOf.getD sd.2 none with
                | some nd => lab.contains nd | none => false))) &&
        -- `groupTargetEq`
        edges.all (fun e₁ => edges.all fun e₂ =>
          e₁.group != e₂.group || e₁.target == e₂.target) &&
        -- `maxTightParent` on local targets (`nomCoLe` is the rule for named ones)
        edges.all (fun e => localTargetHasNom c ctx g e.target || match e.target with
          | .satNode _ => true
          | .localNode u' =>
            (locTight.getD u' #[]).all fun sd =>
              !(ix.superRoles.getD e.role #[]).contains (ix.inverse.getD sd.1 sd.1) ||
              (!lab.contains sd.2 && match ctx.dualOf.getD sd.2 none with
                | some nd => lab.contains nd | none => false))
      -- 3. Loops & role characteristics
      let loopsOk :=
        (!ctx.hasNonSimpleChar || (edges.isEmpty && inc.isEmpty && loops.isEmpty)) &&
        allHashSet loops (fun ρ =>
          decide (ρ < t.roles.size) &&
          (ix.superRoles.getD ρ #[]).all loops.contains &&
          loops.contains (ix.inverse.getD ρ ρ)) &&
        ctx.refIds.all loops.contains &&
        ctx.irrefIds.all (fun ρ => !loops.contains ρ) &&
        ctx.asymIds.all (fun ρ => !loops.contains ρ) &&
        ctx.disjIds.all (fun ab => !(loops.contains ab.1 && loops.contains ab.2)) &&
        edges.all (fun e =>
          let sup := ix.superRoles.getD e.role #[]
          let asymOk := ctx.asymIds.all fun ρ =>
            !(sup.contains ρ && sup.contains (ix.inverse.getD ρ ρ))
          let disjOk := ctx.disjIds.all fun ab =>
            !(sup.contains ab.1 && sup.contains ab.2) &&
            !(sup.contains (ix.inverse.getD ab.1 ab.1) && sup.contains (ix.inverse.getD ab.2 ab.2))
          let nomGuard := localTargetHasNom c ctx g e.target ||
            (uHasNom && match e.target with | .satNode _ => true | .localNode _ => false)
          let nomCharOk := !nomGuard || (
            ctx.asymIds.all (fun ρ => !sup.contains ρ && !sup.contains (ix.inverse.getD ρ ρ)) &&
            ctx.disjIds.all (fun ab =>
              !sup.contains ab.1 && !sup.contains ab.2 &&
              !sup.contains (ix.inverse.getD ab.1 ab.1) && !sup.contains (ix.inverse.getD ab.2 ab.2)))
          -- Irreflexive and `Self` roles only constrain an edge whose two ends are the same
          -- nominal element: a source without a nominal, or two local nodes with different
          -- canonical nominals, is fine (`SatClosed.nomEdgeNoChar`, first clause).
          let distinctEnds := !uHasNom || match e.target with
            | .localNode u' => resolveTarget st.rep.size (localCanon c st crit g u) !=
                resolveTarget st.rep.size (localCanon c st crit g u')
            | .satNode _ => false
          let selfCharOk := !nomGuard || distinctEnds || (
            ctx.irrefIds.all (fun ρ => !sup.contains ρ && !sup.contains (ix.inverse.getD ρ ρ)) &&
            ctx.selfRoleIds.all (fun ρ => !sup.contains ρ && !sup.contains (ix.inverse.getD ρ ρ)))
          asymOk && disjOk && nomCharOk && selfCharOk) &&
        edges.all (fun e₁ => edges.all fun e₂ =>
          e₁.group != e₂.group || e₁ == e₂ || (
            let s1 := ix.superRoles.getD e₁.role #[]
            let s2 := ix.superRoles.getD e₂.role #[]
            ctx.asymIds.all (fun ρ => !(s1.contains ρ && s2.contains (ix.inverse.getD ρ ρ))) &&
            ctx.disjIds.all (fun ab =>
              !(s1.contains ab.1 && s2.contains ab.2) &&
              !(s1.contains (ix.inverse.getD ab.1 ab.1) && s2.contains (ix.inverse.getD ab.2 ab.2)))))
      -- 4. Label-expansion closure + nominals + max bounds + chain universals
      let labelsOk := ll.all fun j =>
        let notBot := match botId? with | some bj => j != bj | none => true
        let noComp := match ctx.dualOf.getD j none with
          | some k => !lab.contains k | none => true
        let nodeOk := match t.nodes.getD j .top with
          | .conj l r => lab.contains l && lab.contains r
          | .disj l r =>
            labeledAlternative t lab t.nodes.size l || labeledAlternative t lab t.nodes.size r
          | .some ρ f =>
            (loops.contains ρ && lab.contains f) ||
            (edges.any fun e => (ix.superRoles.getD e.role #[]).contains ρ && (localTargetLabels st g e.target).contains f) ||
            -- Predecessor witnessing (`PredSome`): every local parent group carries `f` via `ρ'⁻ ⊑ ρ`
            (g.mayLean allowPred u && !uHasNom && !inc.isEmpty && checkLocalPredSome ix g u ρ f inc)
          | .min cnt ρ f =>
            checkLocalMinWitness c ix st crit ctx g u uHasNom allowPred lab loops edges inc cnt ρ f
          | .all ρ' g' =>
            (!loops.contains ρ' || lab.contains g') &&
            edges.all (fun e => !(ix.superRoles.getD e.role #[]).contains ρ' ||
              labeledAlternative t (localTargetLabels st g e.target) t.nodes.size g') &&
            inc.all (fun p => !(ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains ρ' || (g.labels.getD p.2 {}).contains g') &&
            (!ctx.affSet.contains ρ' ||
              (edges.isEmpty && inc.isEmpty && loops.isEmpty) ||
              match ctx.auto? with
              | none => false
              | some auto =>
                match locTbl.canonArr.getD u (.localNode u) with
                | .satNode _ => true
                | .localNode cu =>
                  let q0 := auto.init.getD ρ' 0
                  let lvis := locAllVis.getD (ρ', g') {}
                  let stVis := ctx.visByPair.getD (ρ', g') {}
                  (!auto.nullable.getD q0 false || (g.labels.getD cu {}).contains g') &&
                  allLocalCanonGraphSteps ix ctx g locInn locTbl cu fun a tgt =>
                    match (auto.step.getD q0 {})[a]? with
                    | none => true
                    | some q' => match tgt with
                      | .localNode u' =>
                        locTbl.canonArr.getD u' (.localNode u') != .localNode u' || lvis.contains (u', q')
                      | .satNode cv => stVis.contains (cv, q'))
          | .max cnt s d =>
            decide (s < t.roles.size) &&
            !ctx.affSet.contains s &&
            decide (localMergeCandidates ix st g u s d ≤ cnt) &&
            (!loops.contains s || localDecidedAt ctx lab d) &&
            edges.all (fun e => !(ix.superRoles.getD e.role #[]).contains s || localDecidedAt ctx (localTargetLabels st g e.target) d) &&
            (localMergeCandidates ix st g u s d != cnt || (locTight.getD u #[]).contains (s, d)) &&
            (!uHasNom || inc.all (fun p => !(ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains s ||
              (match ctx.dualOf.getD d none with
               | some nd => (g.labels.getD p.2 {}).contains nd
               | none => false) ||
              pointsBack c ix st g u s p.2))
          | .atom (.self r true) =>
            match t.lookupRole r with | some ρ => loops.contains ρ | none => true
          | .atom (.self r false) =>
            match t.lookupRole r with | some ρ => !ctx.affSet.contains ρ && !loops.contains ρ | none => false
          | .atom (.nom _ true) =>
            match st.nodeOf[j]? with
            | some r =>
              match overrideLookup g.nomOverrides r with
              | some u_r =>
                decide (u_r < m) &&
                (u == u_r || (ll.all (g.labels.getD u_r {}).contains &&
                              (g.labelList.getD u_r #[]).all lab.contains))
              | none =>
                isActive st crit r &&
                ll.all (st.labels.getD r {}).contains &&
                (st.labelList.getD r #[]).all lab.contains
            | none => false
          | .atom (.nom a false) =>
            match t.lookup (.nom a true) with
            | some jpos => match st.nodeOf[jpos]? with
              | some r => match overrideLookup g.nomOverrides r with
                | some u_r => decide (u_r < m)
                | none => isActive st crit r
              | none => false
            | none => false
          | .atom (.dataSome ..) | .atom (.dataAll ..) | .atom (.dataValue ..)
          | .atom (.dataMin ..) | .atom (.dataMax ..) => true
          | .atom _ => false
          | _ => true
        notBot && noComp && nodeOk
      -- 5. Data CSP & positive data antecedents
      let ds := localNodeData t g u
      let dataOk :=
        if ds.isEmpty then true
        else
          let csp := mkSubjectsDataCSP p [(0, ds)] []
          let solO := solveDataCSP csp
          let sol := solO.getD []
          csp.isSROIQD && solO.isSome &&
          ctx.dataAnte.all fun k =>
            lab.contains k || dataSolRefutes (c.concept k) sol ||
            ds.all fun d => match dataLower d with
              | none => true
              | some low => dataImplies p low (c.concept k) == some false
      -- 6. TBox antecedent closure on `u`
      let tboxOk :=
        ll.all (fun a =>
          (ctx.toldMap.getD a #[]).all lab.contains &&
          (ctx.conjByL.getD a #[]).all (fun rk => !lab.contains rk.1 || lab.contains rk.2) &&
          (ctx.disjByArg.getD a #[]).all lab.contains) &&
        allHashSet loops (fun ρ =>
          (ctx.selfByRole.getD ρ #[]).all lab.contains &&
          (ix.superRoles.getD ρ #[]).all fun r =>
            checkExistFast ctx r ll lab lab) &&
        edges.all (fun e =>
          let lw := localTargetLabels st g e.target
          let lwLL := localTargetLabelList st g e.target
          (ix.superRoles.getD e.role #[]).all fun r =>
            checkExistFast ctx r lwLL lw lab) &&
        inc.all (fun p =>
          let lu := g.labels.getD p.2 {}
          let luLL := g.labelList.getD p.2 #[]
          (ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).all fun r =>
            ctx.affSet.contains r ||
            checkExistFast ctx r luLL lu lab) &&
        ctx.unsupTBox.all (fun e => lab.contains e.2 || conjRefutedLocalD c ctx.dualOf lab (t.nodes.size + 1) e.1)
      syncOk && edgesOk && loopsOk && labelsOk && dataOk && tboxOk
    let keysOk := p.keys.isEmpty || checkLocalKeys c ix st crit ctx g
    sizesOk && nomOvOk && locInnOk && locCanonOk && chainAllOk && chainExistOk && nodesOk && keysOk

end Sabrina.OWL2.SatGraph.Coupled
