import Sabrina.Engines.Saturation.Status
import Sabrina.Kernel.SaturationCompleteness.CertifyCore
import Sabrina.Kernel.SaturationCompleteness.TreeChains

/-!
# Disjunction-resolved, chain-unified multi-model saturation realizer

Clones a saturated base `State` for complementary seeds. When 2-way role chains (e.g.
`overlaps ∘ in_taxon ⊑ in_taxon`) cause shared target nodes to lack parent-induced existential
antecedents across incompatible clusters, each seed:
1. Restricts `st0` to the forward cone of still-unsettled named classes (for seeds ≥ 1).
2. Selects the dominant consistent antecedent existential `k*` that covers the most unsettled
   2-way chain polluters (`st0.labels[nodeOf[k*]]` implies all of a node's active prefix-chain
   antecedents) and injects `k*` along the prefix-chain target closure (1 push per target node).
3. Peels any remaining non-matching 2-way chain polluters and exceeded at-mosts (outside nominal
   cones) along with their backward cones.
4. Resolves open disjunctions and undecided at-most fillers with conflict-driven rollback on
   direct clash roots, prunes clashed sources from `st.inn`, and scores with tree-exact
   `statusWithPaths`.

This module is an untrusted model generator: every returned `(State × Array Bool)` is certified
externally by the kernel checker `certifySatClosedStrict` before any witness is harvested.
-/

namespace Sabrina.OWL2.SatGraph

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph.SatCheck

variable {p : Problem}

/-- Flatten nested `.disj l r` into leaf concept IDs (deduplicated, preserving order). -/
private def flattenDisjGo (t : Table) : Nat → Nat → Array Nat → Array Nat
  | 0, k, acc => if acc.contains k then acc else acc.push k
  | fuel + 1, k, acc =>
    match t.nodes.getD k .top with
    | .disj l r => flattenDisjGo t fuel r (flattenDisjGo t fuel l acc)
    | _ => if acc.contains k then acc else acc.push k

private def flattenDisj (t : Table) (j : Nat) : Array Nat :=
  flattenDisjGo t (t.nodes.size + 1) j #[]

/-- Fast local conflict check: whether adding concept `d` to a node carrying `(lab, ll)`
    plus already-picked concepts `pickedAtV` is locally clash-free against `st0`. -/
private def isSafeLeaf (c : CoreTBox p) (st0 : State) (dualArr : Array (Option Nat))
    (lab : Std.HashSet Nat) (ll : Array Nat) (pickedAtV : Array Nat) (d : Nat) : Bool := Id.run do
  if let .bottom := c.concept d then return false
  if let some nd := dualArr.getD d none then
    if lab.contains nd || pickedAtV.contains nd then return false
  if let some w := st0.nodeOf[d]? then
    if st0.clashed.getD w false then return false
    let wll := st0.labelList.getD w #[]
    let wlab := st0.labels.getD w {}
    for pk in pickedAtV do
      if let some npk := dualArr.getD pk none then
        if wlab.contains npk then return false
      if let some pw := st0.nodeOf[pk]? then
        let pwlab := st0.labels.getD pw {}
        for k in wll do
          if let some nk := dualArr.getD k none then
            if pwlab.contains nk then return false
    if wll.size ≤ ll.size then
      for k in wll do
        if let some nk := dualArr.getD k none then
          if lab.contains nk then return false
    else
      for k in ll do
        if let some nk := dualArr.getD k none then
          if wlab.contains nk then return false
  return true

/-- Whether node `v` carries a positive nominal whose canonical representative is a different node. -/
private def isNonCanonNominal (c : CoreTBox p) (st : State) (v : Nat) : Bool :=
  (st.labelList.getD v #[]).any fun j =>
    match c.table.nodes.getD j .top with
    | .atom (.nom _ true) =>
      match st.nodeOf[j]? with
      | some r => r != v
      | none => true
    | _ => false

/-- Whether a newly clashed node `v` has a direct local clash (rather than only propagating
    clash backward from an already-clashed outgoing neighbor). -/
private def isDirectClash (c : CoreTBox p) (dualArr : Array (Option Nat)) (st : State) (v : Nat) : Bool := Id.run do
  let lab := st.labels.getD v {}
  for j in st.labelList.getD v #[] do
    if let .bottom := c.concept j then return true
    if let some nj := dualArr.getD j none then
      if lab.contains nj then return true
  if !(st.out.getD v #[]).any (fun e => st.clashed.getD e.target false) then
    return true
  return false

/-- Remove clashed source nodes from `st.inn`. Because `certifySatClosedStrict` only requires
    `(e.role, u) ∈ st.inn[e.target]` for active `u`, dropping clashed sources preserves all kernel
    invariants while preventing clashed parents from triggering 2-way chain violations. -/
private def pruneClashedInn (st : State) : State :=
  let clashed := st.clashed
  let inn' := st.inn.map fun inc => inc.filter fun (_, u) => !clashed.getD u false
  { st with inn := inn' }

/-- Compute the forward-reachable cone under `st.out` from all nominal nodes (which must remain
    active for `tboxNom` / `certNominals`). -/
private def nominalCone (c : CoreTBox p) (st : State) : Array Bool := Id.run do
  let n := st.rep.size
  let mut keep : Array Bool := Array.replicate n false
  let mut queue : Array Nat := #[]
  let push := fun (k : Array Bool) (q : Array Nat) (v : Nat) =>
    if v < n && !k.getD v true then (k.set! v true, q.push v) else (k, q)
  for j in [0:c.table.nodes.size] do
    match c.table.nodes.getD j .top with
    | .atom (.nom _ _) =>
      if let some r := st.nodeOf[j]? then
        (keep, queue) := push keep queue r
    | _ => pure ()
  for v in [0:n] do
    if !st.clashed.getD v false then
      if (st.labelList.getD v #[]).any (fun j => match c.table.nodes.getD j .top with | .atom (.nom _ true) => true | _ => false) then
        (keep, queue) := push keep queue v
  let mut head := 0
  while head < queue.size do
    let u := queue[head]!
    head := head + 1
    for e in st.out.getD u #[] do
      (keep, queue) := push keep queue e.target
  return keep

/-- Compute the forward-reachable cone under `st0.out` starting from `seedNodes` plus all nominals. -/
private def forwardCone (c : CoreTBox p) (st0 : State) (seedNodes : Array Nat) : Array Bool := Id.run do
  let n := st0.rep.size
  let mut keep := nominalCone c st0
  let mut queue : Array Nat := #[]
  for v in seedNodes do
    if v < n && !keep.getD v true then
      keep := keep.set! v true
      queue := queue.push v
  let mut head := 0
  while head < queue.size do
    let u := queue[head]!
    head := head + 1
    for e in st0.out.getD u #[] do
      if e.target < n && !keep.getD e.target true then
        keep := keep.set! e.target true
        queue := queue.push e.target
  return keep

/-- Compact `st` to only alive nodes in forward-closed cone `keep`, remapping all node IDs to
    `0 .. m-1`, remapping `out`, `nodeOf`, and rebuilding `inn`. Preserves all `nominalCone`
    nodes (and `certifySatClosedStrict` invariants) while shrinking the graph from `N` to `m`. -/
private def compactState (st : State) (keep : Array Bool) : State := Id.run do
  let n := st.rep.size
  let mut oldToNew : Array (Option Nat) := Array.replicate n none
  let mut newToOld : Array Nat := #[]
  for v in [0:n] do
    if keep.getD v false && !st.clashed.getD v false then
      oldToNew := oldToNew.set! v (some newToOld.size)
      newToOld := newToOld.push v
  let m := newToOld.size
  let mut rep : Array Nat := Array.mkEmpty m
  let mut labels : Array (Std.HashSet Nat) := Array.mkEmpty m
  let mut labelList : Array (Array Nat) := Array.mkEmpty m
  let mut out : Array (Array WitnessEdge) := Array.mkEmpty m
  let mut inn : Array (Array (Nat × Nat)) := Array.replicate m #[]
  let mut loops : Array (Std.HashSet Nat) := Array.mkEmpty m
  let mut universals : Array (Array (Nat × Nat)) := Array.mkEmpty m
  let mut functional : Array (Array (Nat × Nat)) := Array.mkEmpty m
  for newU in [0:m] do
    let oldU := newToOld[newU]!
    rep := rep.push (st.rep.getD oldU 0)
    labels := labels.push (st.labels.getD oldU {})
    labelList := labelList.push (st.labelList.getD oldU #[])
    loops := loops.push (st.loops.getD oldU {})
    universals := universals.push (st.universals.getD oldU #[])
    functional := functional.push (st.functional.getD oldU #[])
    let mut edges : Array WitnessEdge := #[]
    for e in st.out.getD oldU #[] do
      if let some newW := oldToNew.getD e.target none then
        edges := edges.push { e with target := newW }
        inn := inn.modify newW (·.push (e.role, newU))
    out := out.push edges
  let mut nodeOf : Std.HashMap Nat Nat := {}
  for (k, oldV) in st.nodeOf do
    if let some newV := oldToNew.getD oldV none then
      nodeOf := nodeOf.insert k newV
  return {
    rep, labels, labelList, out, inn, loops, universals, functional
    clashed := Array.replicate m false
    nodeOf
    scopedNodes := {}
    nominalWatch := Array.replicate m #[]
    disjWatch := Array.replicate m #[]
    pathFacts := Array.replicate m {}
    queue := {}
    pathQueue := {}
    saturated := st.saturated
  }

/-- Restrict `st` to a forward-closed cone `keep`: mark `!keep[v]` clashed and prune `!keep`
    sources from `inn`. -/
private def restrictToCone (st : State) (keep : Array Bool) : State :=
  let n := st.rep.size
  let clashed' := Array.ofFn (n := n) fun i => st.clashed.getD i.1 false || !keep.getD i.1 false
  let inn' := st.inn.map fun inc => inc.filter fun (_, u) => !clashed'.getD u false
  { st with clashed := clashed', inn := inn' }

/-- Precomputed 2-way chain antecedent metadata for peeling & dominant-cluster unification. -/
private structure ChainAnteInfo where
  /-- Maps chained antecedent existential concept ID `k` to `(role, filler)`. -/
  anteRF : Std.HashMap Nat (Nat × Nat) := {}
  /-- Non-nullable prefix transitions `(r, a)` from `auto.init[r]` (`a` can precede `r` in a chain). -/
  prefixStep : Std.HashMap (Nat × Nat) Bool := {}

private def buildChainAnteInfo (c : CoreTBox p) (ix : CoreTBox.Index) (auto? : Option RoleAuto) :
    ChainAnteInfo := Id.run do
  let some auto := auto? | return {}
  let t := c.table
  let chained := chainRoles c ix
  let lefts := c.tbox.toList.map Prod.fst
  let antecedents := collectAntecedentExistentials t (lefts.length + 2 * t.nodes.size + 1) lefts {} #[]
  let mut anteRF : Std.HashMap Nat (Nat × Nat) := {}
  let mut prefixStep : Std.HashMap (Nat × Nat) Bool := {}
  for (k, r) in antecedents do
    if chained.contains r && r < t.roles.size then
      let f? := match t.nodes.getD k .top with
        | .some _ f | .min 1 _ f => some f
        | _ => none
      if let some f := f? then
        anteRF := anteRF.insert k (r, f)
        let q0 := auto.init.getD r 0
        let step0 := auto.step.getD q0 {}
        for (a, q') in step0 do
          if !auto.nullable.getD q' false then
            prefixStep := prefixStep.insert (r, a) true
  return { anteRF, prefixStep }

/-- Whether injecting existential `k = ∃r.f` (with filler node label `fLab`) is locally compatible
    with node `u` (neither `¬k` nor a conflicting `∀ρ.g` with `ρ ⊒ r` and `¬g ∈ fLab`). -/
private def isSafeExist (c : CoreTBox p) (ix : CoreTBox.Index) (dualArr : Array (Option Nat))
    (uLab : Std.HashSet Nat) (uLL : Array Nat) (k r : Nat) (fLab : Std.HashSet Nat) : Bool := Id.run do
  if let some nk := dualArr.getD k none then
    if uLab.contains nk then return false
  let sups := ix.superRoles.getD r #[]
  for j in uLL do
    if let .all ρ g := c.table.nodes.getD j .top then
      if sups.contains ρ then
        if let some ng := dualArr.getD g none then
          if fLab.contains ng then return false
  return true

/-- Select the dominant consistent antecedent existential `k*` that covers the most unsettled
    2-way chain polluters and positive chained universals in `st`, and collect the `WorkQueue`
    injecting `k*` along the prefix-chain target closure and specializing compatible targets. -/
private def pickAndInjectChainUnifier (c : CoreTBox p) (ix : CoreTBox.Index)
    (st0 st : State) (dualArr : Array (Option Nat)) (info : ChainAnteInfo)
    (unsettledNodeSet : Std.HashSet Nat) (triedKs : Std.HashSet Nat) :
    Option (Nat × WorkQueue × Array Nat × Nat × Nat) := Id.run do
  if info.anteRF.isEmpty then return none
  let t := c.table
  let n := st.rep.size
  let nomProt := nominalCone c st
  let chained := chainRoles c ix
  -- 1. Collect per-node active prefix-chain antecedent concepts (missing on some prefix target)
  --    plus chained universal positive/negative literal requirements in `st`.
  let mut nodeAntes : Array (Nat × Array (Nat × Nat)) := #[]
  let mut univPos : Std.HashMap (Nat × Nat) Nat := {}
  let mut univNeg : Std.HashMap (Nat × Nat) Nat := {}
  let mut candSet : Std.HashSet Nat := {}
  let mut candList : Array Nat := #[]
  let addCand := fun (cs : Std.HashSet Nat) (cl : Array Nat) (k : Nat) =>
    if cs.contains k then (cs, cl) else (cs.insert k, cl.push k)
  for u in [0:n] do
    if st.clashed.getD u false then continue
    let outU := st.out.getD u #[]
    let uProt := nomProt.getD u false
    let mut antes : Array (Nat × Nat) := #[]
    for j in st.labelList.getD u #[] do
      match t.nodes.getD j .top with
      | .all ρ g =>
        if chained.contains ρ && ρ < t.roles.size then
          match t.nodes.getD g .top with
          | .lit _ true => univPos := univPos.alter (ρ, g) fun o => some (o.getD 0 + 1)
          | .lit _ false => univNeg := univNeg.alter (ρ, g) fun o => some (o.getD 0 + 1)
          | _ => pure ()
      | _ => pure ()
      if let some (r, f) := info.anteRF[j]? then
        if let .lit _ true := t.nodes.getD f .top then
          (candSet, candList) := addCand candSet candList j
          if !uProt && !outU.isEmpty then
            let mut misses := false
            for e in outU do
              let invS := ix.inverse.getD e.role e.role
              if info.prefixStep.contains (r, invS) && !(st.labels.getD e.target {}).contains j then
                misses := true; break
            if misses then
              antes := antes.push (r, f)
    if !antes.isEmpty then
      nodeAntes := nodeAntes.push (u, antes)
  let univPosArr := univPos.toArray
  let univNegArr := univNeg.toArray
  if nodeAntes.isEmpty && univPosArr.isEmpty then return none
  -- Include any antecedent existential `k = ∃r.f` in `info.anteRF` whose filler `f` matches a
  -- required positive chained universal filler `g` (even if `k` itself is not yet in `st`).
  if !univPosArr.isEmpty then
    let mut posFillers : Std.HashSet Nat := {}
    for ((_, g), _) in univPosArr do posFillers := posFillers.insert g
    for (k, (_, f)) in info.anteRF do
      if posFillers.contains f then
        (candSet, candList) := addCand candSet candList k
  if candList.isEmpty then return none
  -- 2. Score each candidate `k = ∃r.f ∉ triedKs` against `nodeAntes`, `univPos`, and `univNeg`.
  let mut bestK : Option Nat := none
  let mut bestScore : Nat := 0
  let mut bestCovered : Nat := 0
  for k in candList do
    if triedKs.contains k then continue
    let some (rk, fk) := info.anteRF[k]? | continue
    let some wf0 := st0.nodeOf[fk]? | continue
    if st0.clashed.getD wf0 false then continue
    let fLab := st0.labels.getD wf0 {}
    let sups := ix.superRoles.getD rk #[]
    -- Reject candidates whose filler directly contradicts any active `∀ρ.¬B` with `ρ ∈ sups`
    let mut negConflict := false
    for ((ρ, g), _) in univNegArr do
      if sups.contains ρ then
        if let some ng := dualArr.getD g none then
          if fLab.contains ng then negConflict := true; break
    if negConflict then continue
    let mut score := 0
    let mut covered := 0
    for (u, antes) in nodeAntes do
      if antes.all (fun (r', f') => sups.contains r' && fLab.contains f') then
        let uLab := st.labels.getD u {}
        let uLL := st.labelList.getD u #[]
        if isSafeExist c ix dualArr uLab uLL k rk fLab then
          covered := covered + 1
          score := score + (if unsettledNodeSet.contains u then 4 else 1)
    for ((ρ, g), cnt) in univPosArr do
      if sups.contains ρ && fLab.contains g then
        covered := covered + 1
        score := score + cnt * 2
    if score > bestScore then
      bestScore := score
      bestCovered := covered
      bestK := some k
  let some kStar := bestK | return none
  let some (rStar, fStar) := info.anteRF[kStar]? | return none
  let some wf0 := st0.nodeOf[fStar]? | return none
  let fLab := st0.labels.getD wf0 {}
  let fLL := st0.labelList.getD wf0 #[]
  let sups := ix.superRoles.getD rStar #[]
  -- 3. Forward BFS along `prefixStep (rStar, inv e.role)` edges from all nodes covered by `kStar`
  --    to inject `kStar` on shared targets.
  let mut inTarget : Array Bool := Array.replicate n false
  let mut queue : Array Nat := #[]
  for (u, antes) in nodeAntes do
    if antes.all (fun (r', f') => sups.contains r' && fLab.contains f') then
      if isSafeExist c ix dualArr (st.labels.getD u {}) (st.labelList.getD u #[]) kStar rStar fLab then
        if !inTarget.getD u true then
          inTarget := inTarget.set! u true
          queue := queue.push u
  let mut head := 0
  while head < queue.size do
    let u := queue[head]!
    head := head + 1
    for e in st.out.getD u #[] do
      let w := e.target
      if w < n && !st.clashed.getD w false && !inTarget.getD w true then
        let invS := ix.inverse.getD e.role e.role
        if info.prefixStep.contains (rStar, invS) then
          inTarget := inTarget.set! w true
          queue := queue.push w
  let mut q : WorkQueue := {}
  let mut injected := 0
  -- Collect all locally-safe negative literal fillers `¬B` from `∀ρ.(¬B)` (with `ρ ∈ sups`)
  -- compatible with `fStar`, and push them onto `wfSt` (if present in `st`) and every compatible
  -- `rStar`-target `x` in `st`.
  let wfSt? := st.nodeOf[fStar]?
  let baseLab := match wfSt? with | some wfSt => st.labels.getD wfSt {} | none => fLab
  let baseLL := match wfSt? with | some wfSt => st.labelList.getD wfSt #[] | none => fLL
  let mut wfPicked : Array Nat := #[]
  for ((ρ, g), _) in univNegArr do
    if sups.contains ρ then
      if !baseLab.contains g && isSafeLeaf c st0 dualArr baseLab baseLL wfPicked g then
        wfPicked := wfPicked.push g
        if let some wfSt := wfSt? then
          if !st.clashed.getD wfSt false then
            q := q.push wfSt g
            injected := injected + 1
  -- Specialize every alive compatible `rStar`-target node `x` in `st` (whose `st.rep[x] ∈ fLab`
  -- or `⊤`) with `fStar` + `wfPicked`, so existing `rStar`-edges to coarse ancestor targets
  -- inherit `fStar`'s superclasses & `¬B`s.
  let mut seenTarget : Std.HashSet Nat := match wfSt? with | some wfSt => ({} : Std.HashSet Nat).insert wfSt | none => {}
  for u in [0:n] do
    if st.clashed.getD u false then continue
    for e in st.out.getD u #[] do
      let x := e.target
      if x < n && !seenTarget.contains x && (ix.superRoles.getD e.role #[]).contains rStar then
        seenTarget := seenTarget.insert x
        if !st.clashed.getD x false && !isNonCanonNominal c st x && !nomProt.getD x false then
          let repX := st.rep.getD x 0
          let compatRep := fLab.contains repX || match t.nodes.getD repX .top with | .top => true | _ => false
          if compatRep then
            let xLab := st.labels.getD x {}
            let xLL := st.labelList.getD x #[]
            if isSafeLeaf c st0 dualArr xLab xLL #[] fStar then
              let mut xPicked : Array Nat := #[]
              if !xLab.contains fStar then
                xPicked := xPicked.push fStar
                q := q.push x fStar
                injected := injected + 1
              for g in wfPicked do
                if !xLab.contains g && isSafeLeaf c st0 dualArr xLab xLL xPicked g then
                  xPicked := xPicked.push g
                  q := q.push x g
                  injected := injected + 1
  for v in queue do
    if !st.clashed.getD v false && !isNonCanonNominal c st v && !nomProt.getD v false then
      let lab := st.labels.getD v {}
      if !lab.contains kStar then
        let ll := st.labelList.getD v #[]
        if isSafeExist c ix dualArr lab ll kStar rStar fLab then
          q := q.push v kStar
          injected := injected + 1
  return some (kStar, q, wfPicked, injected, bestCovered)

/-- Peel remaining polluting source nodes (unmatched 2-way chain polluters, exceeded at-mosts,
    nodes with incompatible `rStar` edges to targets lacking `fStar`, and nodes carrying a `∀ρ.g`
    on `rStar` whose filler `g` is absent on the unified filler `wf`, all outside nominal cones)
    and their backward cones. -/
private def peelPollutingSources (c : CoreTBox p) (ix : CoreTBox.Index)
    (st : State) (info : ChainAnteInfo) (kStar? : Option Nat := none) : State × Nat × Nat × Nat × Nat := Id.run do
  let t := c.table
  let n := st.rep.size
  let nomProt := nominalCone c st
  let kUni? : Option (Nat × Nat × Array Nat × Std.HashSet Nat) :=
    kStar?.bind fun ks =>
      (info.anteRF[ks]?).bind fun (rk, fk) =>
        (st.nodeOf[fk]?).map fun wf =>
          (rk, fk, ix.superRoles.getD rk #[], st.labels.getD wf {})
  let mut bad : Array Bool := Array.replicate n false
  let mut queue : Array Nat := #[]
  let markBad := fun (b : Array Bool) (q : Array Nat) (v : Nat) =>
    if v < n && !st.clashed.getD v false && !nomProt.getD v false && !b.getD v true then
      (b.set! v true, q.push v)
    else (b, q)
  let mut srcMaxNodes : Array Nat := #[]
  let mut srcAnteNodes : Array Nat := #[]
  for u in [0:n] do
    if st.clashed.getD u false || nomProt.getD u false then continue
    let ll := st.labelList.getD u #[]
    let outU := st.out.getD u #[]
    let mut reason := 0
    for j in ll do
      match t.nodes.getD j .top with
      | .all ρ g =>
        if let some (_, _, supsK, wfLab) := kUni? then
          if supsK.contains ρ && !wfLab.contains g then
            reason := 3; break
      | .max m s d =>
        if mergeCandidates c ix st u s d > m then reason := 2; break
      | _ =>
        if let some (rk, _, _, _) := kUni? then
          if let some (r, f) := info.anteRF[j]? then
            if r == rk then
              if let .lit _ true := t.nodes.getD f .top then
                for e in outU do
                  let invS := ix.inverse.getD e.role e.role
                  if info.prefixStep.contains (r, invS) then
                    if !(st.labels.getD e.target {}).contains j then
                      reason := 3; break
                if reason != 0 then break
    if reason != 0 then
      if reason == 2 then srcMaxNodes := srcMaxNodes.push u else srcAnteNodes := srcAnteNodes.push u
      (bad, queue) := markBad bad queue u
  let srcMax := srcMaxNodes.size
  let srcAnte := srcAnteNodes.size
  let numSources := queue.size
  if numSources == 0 then return (st, 0, 0, 0, 0)
  let countReach (seeds : Array Nat) : Nat := Id.run do
    let mut vis : Array Bool := Array.replicate n false
    let mut q : Array Nat := #[]
    for s in seeds do
      if !vis.getD s true then vis := vis.set! s true; q := q.push s
    let mut hd := 0
    while hd < q.size do
      let w := q[hd]!; hd := hd + 1
      for (_, u) in st.inn.getD w #[] do
        if u < n && !st.clashed.getD u false && !nomProt.getD u false && !vis.getD u true then
          vis := vis.set! u true; q := q.push u
    return q.size
  let reachMax := countReach srcMaxNodes
  let reachAnte := countReach srcAnteNodes
  let nomCount := nomProt.foldl (fun acc b => if b then acc + 1 else acc) 0
  let mut head := 0
  while head < queue.size do
    let w := queue[head]!
    head := head + 1
    for (_, u) in st.inn.getD w #[] do
      (bad, queue) := markBad bad queue u
  let peeledCount := queue.size
  let keep := Array.ofFn (n := n) fun i => !bad.getD i.1 false
  return Observability.emit "coupled.sat_model.peel_diag"
    (fun _ => [("nom_prot", .nat nomCount), ("reach_max", .nat reachMax), ("reach_ante", .nat reachAnte)])
    (fun _ => (restrictToCone st keep, numSources, peeledCount, srcMax, srcAnte))

/-- Collect disjunction / at-most resolution picks for one speculative round, respecting `banned`
    `(v, leaf)` pairs and avoiding intra-node conflicts among picks on the same node `v`. -/
private def collectRoundPicks (c : CoreTBox p) (ix : CoreTBox.Index) (st0 st : State)
    (dualArr : Array (Option Nat)) (banned : Std.HashSet (Nat × Nat))
    (disjCache : Std.HashMap Nat (Array Nat)) (seedIdx : Nat) :
    WorkQueue × Std.HashMap Nat (Array Nat) × Std.HashMap Nat (Array Nat) × Nat := Id.run do
  let t := c.table
  let n := st.rep.size
  let mut q : WorkQueue := {}
  let mut picksByNode : Std.HashMap Nat (Array Nat) := {}
  let mut disjCache := disjCache
  let mut added := 0
  for v in [0:n] do
    if st.clashed.getD v false then continue
    if isNonCanonNominal c st v then continue
    let lab := st.labels.getD v {}
    let ll := st.labelList.getD v #[]
    let mut pickedV : Array Nat := #[]
    for j in ll do
      match t.nodes.getD j .top with
      | .disj l r =>
        if !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
          let leaves ← match disjCache[j]? with
            | some ls => pure ls
            | none =>
              let ls := flattenDisj t j
              disjCache := disjCache.insert j ls
              pure ls
          if !leaves.isEmpty then
            let avail := leaves.filter fun d => !banned.contains (v, d)
            let safe := avail.filter (isSafeLeaf c st0 dualArr lab ll pickedV)
            let pick? : Option Nat :=
              if !safe.isEmpty then some safe[seedIdx % safe.size]!
              else if !avail.isEmpty then some avail[seedIdx % avail.size]!
              else none
            if let some pick := pick? then
              if !lab.contains pick && !pickedV.contains pick then
                pickedV := pickedV.push pick
                q := q.push v pick
                added := added + 1
      | .max _ s d =>
        if let some nd := dualArr.getD d none then
          for e in st.out.getD v #[] do
            if (ix.superRoles.getD e.role #[]).contains s then
              let w := e.target
              if !st.clashed.getD w false && !isNonCanonNominal c st w then
                let lw := st.labels.getD w {}
                if !lw.contains d && !lw.contains nd then
                  let wll := st.labelList.getD w #[]
                  let pickedW := picksByNode.getD w #[]
                  let pick? :=
                    if !banned.contains (w, nd) && isSafeLeaf c st0 dualArr lw wll pickedW nd then some nd
                    else if !banned.contains (w, d) && isSafeLeaf c st0 dualArr lw wll pickedW d then some d
                    else if !banned.contains (w, nd) then some nd
                    else if !banned.contains (w, d) then some d
                    else none
                  if let some pick := pick? then
                    if !pickedW.contains pick then
                      picksByNode := picksByNode.insert w (pickedW.push pick)
                      q := q.push w pick
                      added := added + 1
          if (st.loops.getD v {}).contains s && !lab.contains d && !lab.contains nd then
            let pick? :=
              if !banned.contains (v, nd) && isSafeLeaf c st0 dualArr lab ll pickedV nd then some nd
              else if !banned.contains (v, d) && isSafeLeaf c st0 dualArr lab ll pickedV d then some d
              else if !banned.contains (v, nd) then some nd
              else if !banned.contains (v, d) then some d
              else none
            if let some pick := pick? then
              if !pickedV.contains pick then
                pickedV := pickedV.push pick
                q := q.push v pick
                added := added + 1
      | _ => pure ()
    if !pickedV.isEmpty then
      let prev := picksByNode.getD v #[]
      picksByNode := picksByNode.insert v (prev ++ pickedV)
  return (q, picksByNode, disjCache, added)

/-- Run saturation worklist + optional weaken + post-clash pass on a state with populated `queue`. -/
private def runIncrementalSat (c : CoreTBox p) (ix : CoreTBox.Index)
    (paths : PathConsequences) (rel : Relevance) (cfg : SatConfig) (lt : LogTables)
    (weakenCands : Std.HashMap Nat (Array (Nat × Nat))) (budget : Nat)
    (st : State) (q : WorkQueue) (doWeaken : Bool := false) : Option State :=
  let (st1, _) := satLoop c ix paths rel cfg lt budget
    { st := { st with queue := q, pathQueue := {} }, qi := 0, pi := 0, forward := {},
      clashDirty := true, log := #[] }
  if !st1.saturated then none
  else
    let st2 := if doWeaken then (allWeakenRounds c ix paths rel cfg lt weakenCands budget 2 st1 #[]).1 else st1
    let (st3, _) := postClashPass c ix cfg lt st2 #[]
    some st3

/-- Close missing universal fillers `g` along forward `(Up | Down)` automaton paths for chained
    roles, pushing ONLY bare leaf fillers `g` (negative literals `¬B` or internal non-signature
    concepts, never re-pushing `.all` universals) onto reachable alive nodes lacking `g`, with
    conflict-driven rollback on any direct clash roots. -/
private def closeSafeUniversals (c : CoreTBox p) (ix : CoreTBox.Index)
    (paths : PathConsequences) (rel : Relevance) (cfg : SatConfig) (lt : LogTables)
    (dualArr : Array (Option Nat)) (weakenCands : Std.HashMap Nat (Array (Nat × Nat)))
    (st0 : State) (auto? : Option RoleAuto) (sig : Std.HashSet IRI)
    (budget : Nat) (seedIdx : Nat) (absorbMode : Bool) (st : State) : State := Id.run do
  let some auto := auto? | return st
  let t := c.table
  let chained := chainRoles c ix
  if chained.isEmpty then return st
  let n := st.rep.size
  let nomProt := nominalCone c st
  let isLeafFiller (g : Nat) : Bool :=
    match t.nodes.getD g .top with
    | .lit _ false => !absorbMode
    | .all _ g' => !absorbMode && match t.nodes.getD g' .top with | .lit _ _ => true | _ => false
    | .lit _ true => absorbMode
    | _ => false
  -- Collect alive roots per `(ρ, g)` (remembering `j = ∀ρ.g`) for leaf fillers over chained roles
  let mut rootsByRG : Std.HashMap (Nat × Nat) (Nat × Array Nat) := {}
  for u in [0:n] do
    if st.clashed.getD u false then continue
    for j in st.labelList.getD u #[] do
      if let .all ρ g := t.nodes.getD j .top then
        if chained.contains ρ && ρ < t.roles.size && isLeafFiller g then
          rootsByRG := rootsByRG.alter (ρ, g) fun o =>
            match o with
            | some (j0, arr) => some (j0, arr.push u)
            | none => some (j, #[u])
  if rootsByRG.isEmpty then return st
  let sortedRGs := rootsByRG.toArray.qsort fun a b => a.2.2.size > b.2.2.size
  let numQ := max 1 auto.numStates
  let pack (u q : Nat) (d : Bool) : Nat := (u * numQ + q) * 2 + if d then 1 else 0
  let unpackU (k : Nat) : Nat := (k / 2) / numQ
  let unpackQ (k : Nat) : Nat := (k / 2) % numQ
  let unpackD (k : Nat) : Bool := k % 2 == 1
  let mut isNom : Array Bool := Array.replicate n false
  for u in [0:n] do
    if !st.clashed.getD u false then
      if (st.labelList.getD u #[]).any (fun j => match t.nodes.getD j .top with | .atom (.nom _ true) => true | _ => false) then
        isNom := isNom.set! u true
  -- Read-only forward `(Up | Down)` BFS per `(ρ, g)` to find the exact missing `(w, g)` targets
  let missing : Array (Nat × Nat) := Observability.timed "coupled.sat_model.close_univ_bfs" (fun _ => Id.run do
    let mut missing : Array (Nat × Nat) := #[]
    let mut seenWG : Std.HashSet (Nat × Nat) := {}
    let maxMissing := if absorbMode then 16_384 else 65_536
    let maxRGs := if absorbMode then 256 else 1024
    let mut rgDone := 0
    for ((ρ, g), (jAll, roots)) in sortedRGs do
      if missing.size ≥ maxMissing || rgDone ≥ maxRGs then break
      rgDone := rgDone + 1
      let q0 := auto.init.getD ρ 0
      let mut vis : Std.HashSet Nat := {}
      let mut bfsQ : Array Nat := #[]
      for u in roots do
        let k0 := pack u q0 false
        if !vis.contains k0 then
          vis := vis.insert k0
          bfsQ := bfsQ.push k0
      let mut hd := 0
      let cap := max 8192 (roots.size * 2)
      while hd < bfsQ.size && vis.size ≤ cap && missing.size < maxMissing do
        let k := bfsQ[hd]!; hd := hd + 1
        let u := unpackU k; let q := unpackQ k; let d := unpackD k
        if auto.nullable.getD q false then
          if !nomProt.getD u false && !isNonCanonNominal c st u &&
              !(st.labels.getD u {}).contains g && !seenWG.contains (u, g) then
            seenWG := seenWG.insert (u, g)
            missing := missing.push (u, g)
        let stepQ := auto.step.getD q {}
        if stepQ.isEmpty then continue
        -- Up step (`st.inn[u]`): allowed when `d = false`
        if !d then
          for (eRole, pNode) in st.inn.getD u #[] do
            if pNode < n && !st.clashed.getD pNode false then
              let a := ix.inverse.getD eRole eRole
              if let some q' := stepQ[a]? then
                let k' := pack pNode q' false
                if !vis.contains k' then
                  vis := vis.insert k'
                  bfsQ := bfsQ.push k'
        -- Down step (`st.out[u]`): always allowed; prune if `d' = true` and `w` already carries `jAll` & `g`
        for e in st.out.getD u #[] do
          let w := e.target
          if w < n && !st.clashed.getD w false then
            if let some q' := stepQ[e.role]? then
              let d' := !isNom.getD w false
              if d' && (st.labels.getD w {}).contains jAll && (st.labels.getD w {}).contains g then
                continue
              let k' := pack w q' d'
              if !vis.contains k' then
                vis := vis.insert k'
                bfsQ := bfsQ.push k'
    return missing) (fun m => [("seed", .nat seedIdx), ("rgs", .nat sortedRGs.size), ("missing", .nat m.size)])
  if missing.isEmpty then return st
  let aliveCur := (Array.range n).foldl (init := 0) fun acc v =>
    if !st.clashed.getD v false then acc + 1 else acc
  let maxAccept := min 64 (aliveCur / 20)
  -- Apply missing leaf fillers with up to 3 attempts (conflict-driven rollback on direct clash roots)
  let mut banned : Std.HashSet (Nat × Nat) := {}
  let mut bestSt := st
  let mut bestNewClash := n + 1
  for attempt in [0:3] do
    let mut q : WorkQueue := {}
    let mut pickedAt : Std.HashMap Nat (Array Nat) := {}
    let mut count := 0
    for (w, g) in missing do
      if banned.contains (w, g) then continue
      let wLab := st.labels.getD w {}
      if wLab.contains g then continue
      let wLL := st.labelList.getD w #[]
      let curPk := pickedAt.getD w #[]
      let toldSafe := !absorbMode || (ix.told.getD g #[]).all fun tc => isSafeLeaf c st0 dualArr wLab wLL curPk tc
      if toldSafe && isSafeLeaf c st0 dualArr wLab wLL curPk g then
        pickedAt := pickedAt.insert w (curPk.push g)
        q := q.push w g
        count := count + 1
    if count == 0 then break
    let stNext? := Observability.timed "coupled.sat_model.close_univ"
      (fun _ => runIncrementalSat c ix paths rel cfg lt weakenCands budget st q)
      (fun r =>
        let cl := match r with
          | some s => (Array.range s.rep.size).foldl (init := 0) fun acc v =>
              if s.clashed.getD v false && !(v < n && st.clashed.getD v false) then acc + 1 else acc
          | none => 0
        [("seed", .nat seedIdx), ("absorb", .bool absorbMode), ("iter", .nat attempt),
         ("missing", .nat missing.size), ("pushed", .nat count), ("new_clashed", .nat cl)])
    match stNext? with
    | none => break
    | some stNext =>
      let mut newClashed := 0
      let mut directRoots : Array Nat := #[]
      for v in [0:stNext.rep.size] do
        if stNext.clashed.getD v false && !(v < n && st.clashed.getD v false) then
          newClashed := newClashed + 1
          if isDirectClash c dualArr stNext v then
            directRoots := directRoots.push v
      if newClashed == 0 then
        bestSt := pruneClashedInn stNext
        break
      if newClashed ≤ maxAccept && newClashed < bestNewClash then
        bestNewClash := newClashed
        bestSt := pruneClashedInn stNext
      let hasDirectPicks := directRoots.any fun v => !(pickedAt.getD v #[]).isEmpty
      let mut newBans := 0
      for v in directRoots do
        let ps := pickedAt.getD v #[]
        if !ps.isEmpty then
          for g in ps do
            if !banned.contains (v, g) then
              banned := banned.insert (v, g)
              newBans := newBans + 1
        else if !hasDirectPicks then
          let innV := st.inn.getD v #[]
          if innV.size ≤ 16 then
            for (_, u) in innV do
              for g in pickedAt.getD u #[] do
                if !banned.contains (u, g) then
                  banned := banned.insert (u, g)
                  newBans := newBans + 1
          for e in st.out.getD v #[] do
            for g in pickedAt.getD e.target #[] do
              if !banned.contains (e.target, g) then
                banned := banned.insert (e.target, g)
                newBans := newBans + 1
      banned := Observability.emit "coupled.sat_model.close_univ_roots" (fun _ =>
        let ranked := directRoots.map fun v => ((st.inn.getD v #[]).size, v)
        let sample := (ranked.qsort fun a b => a.1 > b.1).toList.take 5 |>.map fun (deg, v) =>
          let rStr := reprStr (c.concept (stNext.rep.getD v 0))
          let pStr := String.intercalate "," ((pickedAt.getD v #[]).toList.take 3 |>.map fun g => reprStr (c.concept g))
          s!"deg={deg} v={v}({rStr}):[{pStr}]"
        [("absorb", .bool absorbMode), ("roots", .nat directRoots.size), ("new_bans", .nat newBans),
         ("sample", .str (String.intercalate " ; " sample))]) (fun _ => banned)
      if newBans == 0 then break
  return bestSt

/-- Split alive non-nominal target nodes that receive edges from `≥ 2` distinct roles into one
    fresh copy per incoming role, eliminating cross-role domain/range clashes on shared hubs (such
    as `owl:Thing`) while keeping every original `nodeOf[c]` root free of incoming edges. -/
private def splitTargetsByRole (c : CoreTBox p) (st : State) : State × Nat := Id.run do
  let n := st.rep.size
  let nomProt := nominalCone c st
  -- Find distinct incoming roles from alive sources for each alive non-nominal node `w`
  let mut splitMap : Std.HashMap (Nat × Nat) Nat := {}
  let mut rep := st.rep
  let mut labels := st.labels
  let mut labelList := st.labelList
  let mut out := st.out
  let mut loops := st.loops
  let mut universals := st.universals
  let mut functional := st.functional
  let mut clashed := st.clashed
  let mut nominalWatch := st.nominalWatch
  let mut disjWatch := st.disjWatch
  let mut pathFacts := st.pathFacts
  let mut added := 0
  for w in [0:n] do
    if st.clashed.getD w false || nomProt.getD w false || isNonCanonNominal c st w then continue
    let inc := st.inn.getD w #[]
    if inc.size < 2 then continue
    let mut roles : Array Nat := #[]
    for (r, u) in inc do
      if u < n && !st.clashed.getD u false then
        if !roles.contains r then roles := roles.push r
    if roles.size < 2 then continue
    let wRep := st.rep.getD w 0
    let wLab := st.labels.getD w {}
    let wLL := st.labelList.getD w #[]
    let wOut := st.out.getD w #[]
    let wLoops := st.loops.getD w {}
    let wUniv := st.universals.getD w #[]
    let wFunc := st.functional.getD w #[]
    for r in roles do
      let idx := rep.size
      splitMap := splitMap.insert (w, r) idx
      rep := rep.push wRep
      labels := labels.push wLab
      labelList := labelList.push wLL
      out := out.push wOut
      loops := loops.push wLoops
      universals := universals.push wUniv
      functional := functional.push wFunc
      clashed := clashed.push false
      nominalWatch := nominalWatch.push #[]
      disjWatch := disjWatch.push #[]
      pathFacts := pathFacts.push {}
      added := added + 1
  if added == 0 then return (st, 0)
  let newN := rep.size
  -- Redirect outgoing edges targeting split nodes to their role-specific copy, and rebuild `inn`
  let mut newOut := Array.mkEmpty newN
  let mut newInn : Array (Array (Nat × Nat)) := Array.replicate newN #[]
  for u in [0:newN] do
    if clashed.getD u false then
      newOut := newOut.push (out.getD u #[])
    else
      let edges := (out.getD u #[]).map fun e =>
        match splitMap[(e.target, e.role)]? with
        | some w' => { e with target := w' }
        | none => e
      newOut := newOut.push edges
      for e in edges do
        if e.target < newN then
          newInn := newInn.modify e.target (·.push (e.role, u))
  return ({ st with rep, labels, labelList, out := newOut, inn := newInn, loops, universals,
                    functional, clashed, nominalWatch, disjWatch, pathFacts }, added)

/-- Close missing antecedent existentials `∃r.f` (both direct-inverse and chained, excluding the
    already-unified `rStar` role) along `CanonUpStep` (`st.inn`) and `CanonDownStep` (`st.out`)
    automaton paths (without requiring `RTTable`), guarded by `isSafeExist` + `isSafeLeaf` and
    conflict-driven rollback on any direct clash roots. -/
private def closeSafeExistentials (c : CoreTBox p) (ix : CoreTBox.Index)
    (paths : PathConsequences) (rel : Relevance) (cfg : SatConfig) (lt : LogTables)
    (dualArr : Array (Option Nat)) (weakenCands : Std.HashMap Nat (Array (Nat × Nat)))
    (st0 : State) (auto? : Option RoleAuto) (info : ChainAnteInfo) (kStar? : Option Nat)
    (budget : Nat) (seedIdx : Nat) (st : State) : State := Id.run do
  let some auto := auto? | return st
  let t := c.table
  let n := st.rep.size
  let nomProt := nominalCone c st
  let chained := chainRoles c ix
  let skipRole? : Option Nat := kStar?.bind fun ks => (info.anteRF[ks]?).map Prod.fst
  let lefts := c.tbox.toList.map Prod.fst
  let antecedents := collectAntecedentExistentials t (lefts.length + 2 * t.nodes.size + 1) lefts {} #[]
  let exs := antecedents.filterMap fun (k, r) =>
    if let some rs := skipRole? then
      if r == rs || (ix.superRoles.getD r #[]).contains rs then none
      else match t.nodes.getD k .top with
        | .some _ f | .min 1 _ f => some (k, r, f)
        | _ => none
    else match t.nodes.getD k .top with
      | .some _ f | .min 1 _ f => some (k, r, f)
      | _ => none
  if exs.isEmpty then return st
  let (chainedExs, directExs) := exs.partition fun (_, r, _) => chained.contains r
  -- Skip roles with > 128 distinct chained antecedent fillers (dense multi-cluster roles) except `.top` domains
  let chainedExs := Id.run do
    let mut cntByR : Std.HashMap Nat Nat := {}
    for (_, r, _) in chainedExs do
      cntByR := cntByR.alter r fun o => some (o.getD 0 + 1)
    return chainedExs.filter fun (_, r, f) =>
      cntByR.getD r 0 ≤ 128 || match t.nodes.getD f .top with | .top => true | _ => false
  let missing : Array (Nat × Nat × Nat × Nat) := Observability.timed "coupled.sat_model.close_exist_bfs" (fun _ => Id.run do
    let mut out : Array (Nat × Nat × Nat × Nat) := #[]
    let mut seenVK : Std.HashSet (Nat × Nat) := {}
    let maxMissing := 32_768
    -- 1. Direct-inverse antecedent existentials (`u --ρ--> v` triggers `∃r.f` on `v` when `r ⊒ ρ⁻¹` and `f ∈ u`)
    if !directExs.isEmpty then
      let mut byRole : Std.HashMap Nat (Array (Nat × Nat)) := {}
      for (k, r, f) in directExs do byRole := byRole.alter r fun o => some ((o.getD #[]).push (k, f))
      for v in [0:n] do
        if st.clashed.getD v false || nomProt.getD v false || isNonCanonNominal c st v || out.size ≥ maxMissing then continue
        let vLab := st.labels.getD v {}
        for (ρ, u) in st.inn.getD v #[] do
          if u ≥ n || st.clashed.getD u false then continue
          let uLab := st.labels.getD u {}
          for r in ix.superRoles.getD (ix.inverse.getD ρ ρ) #[] do
            for (k, f) in byRole.getD r #[] do
              if uLab.contains f && !vLab.contains k && !seenVK.contains (v, k) && out.size < maxMissing then
                seenVK := seenVK.insert (v, k)
                out := out.push (v, k, r, f)
    -- 2. Chained antecedent existentials via backward `(Up | Down)` automaton BFS (no `RTTable` needed)
    if !chainedExs.isEmpty && out.size < maxMissing then
      let m := ChainAutomaton.build auto
      let mut fillersOf : Std.HashMap Nat (Array Nat) := {}
      let mut idsOf : Std.HashMap (Nat × Nat) (Array Nat) := {}
      for (k, r, f) in chainedExs do
        fillersOf := fillersOf.alter r fun o => some ((o.getD #[]).push f)
        idsOf := idsOf.alter (r, f) fun o => some ((o.getD #[]).push k)
      let mut rolesAt : Std.HashMap Nat (Array Nat) := {}
      let mut endStates : Std.HashMap Nat (Array Nat) := {}
      for (r, _) in fillersOf do
        if r < t.roles.size then
          rolesAt := rolesAt.alter (m.start r) fun o => some ((o.getD #[]).push r)
          let ends := (autoReachableStates auto (m.start r)).filter m.accepts
          for f in fillersOf.getD r #[] do
            for q in ends do
              endStates := endStates.alter f fun o =>
                let qs := o.getD #[]
                some (if qs.contains q then qs else qs.push q)
      let mut isNom : Array Bool := Array.replicate n false
      for u in [0:n] do
        if !st.clashed.getD u false then
          if (st.labelList.getD u #[]).any (fun j => match t.nodes.getD j .top with | .atom (.nom _ true) => true | _ => false) then
            isNom := isNom.set! u true
      let mut fillers : Std.HashMap Nat (Std.HashSet Nat) := {}
      let mut qKeys : Array Nat := #[]
      let mut qFillers : Array Nat := #[]
      let addW := fun (fl : Std.HashMap Nat (Std.HashSet Nat)) (qk qf : Array Nat) (key f : Nat) =>
        if (fl.getD key {}).contains f then (fl, qk, qf)
        else (fl.alter key fun o => some ((o.getD {}).insert f), qk.push key, qf.push f)
      for u in [0:n] do
        if st.clashed.getD u false then continue
        for f in st.labelList.getD u #[] do
          for q in endStates.getD f #[] do
            (fillers, qKeys, qFillers) := addW fillers qKeys qFillers (m.packD u q false) f
            (fillers, qKeys, qFillers) := addW fillers qKeys qFillers (m.packD u q true) f
      let mut h := 0
      while h < qKeys.size do
        let key := qKeys[h]!; let f := qFillers[h]!; h := h + 1
        let u' := m.nodeOfD key; let q' := m.qOfD key; let d' := ChainAutomaton.dOfD key
        let steps := m.backFrom q'
        if !steps.isEmpty then
          if d' == !isNom.getD u' false then
            for (a, u) in st.inn.getD u' #[] do
              if u < n && !st.clashed.getD u false then
                for q in steps.getD a #[] do
                  (fillers, qKeys, qFillers) := addW fillers qKeys qFillers (m.packD u q false) f
                  (fillers, qKeys, qFillers) := addW fillers qKeys qFillers (m.packD u q true) f
          if !d' then
            for e in st.out.getD u' #[] do
              if e.target < n && !st.clashed.getD e.target false then
                let a := ix.inverse.getD e.role e.role
                for q in steps.getD a #[] do
                  (fillers, qKeys, qFillers) := addW fillers qKeys qFillers (m.packD e.target q false) f
      for (key, fs) in fillers do
        if ChainAutomaton.dOfD key || out.size ≥ maxMissing then continue
        let some roles := rolesAt[m.qOfD key]? | continue
        let v := m.nodeOfD key
        if v < n && !st.clashed.getD v false && !nomProt.getD v false && !isNonCanonNominal c st v then
          let vLab := st.labels.getD v {}
          for r in roles do
            for f in fs do
              for k in idsOf.getD (r, f) #[] do
                if !vLab.contains k && !seenVK.contains (v, k) && out.size < maxMissing then
                  seenVK := seenVK.insert (v, k)
                  out := out.push (v, k, r, f)
    return out) (fun m =>
      let byR := m.foldl (init := ({} : Std.HashMap Nat Nat)) fun acc (_, _, r, _) =>
        acc.alter r fun o => some (o.getD 0 + 1)
      let topR := (byR.toArray.qsort fun a b => a.2 > b.2).toList.take 5
      let rStr := String.intercalate "; " (topR.map fun (r, cnt) => s!"{cnt}x{reprStr (c.role r)}")
      [("seed", .nat seedIdx), ("missing", .nat m.size), ("top_roles", .str rStr)])
  if missing.isEmpty then return st
  -- Group missing by existential concept `k` frequency: apply high-frequency structural existentials
  -- (`freq ≥ 100`, e.g. `∃part_of.continuant`, `∃has_part.material_entity`, `∃part_of.occurrent`)
  -- in Pass 0 so rare conflicting existentials cannot roll them back, then apply the remainder in Pass 1.
  let freqK : Std.HashMap Nat Nat := missing.foldl (init := {}) fun m (_, k, _, _) =>
    m.alter k fun o => some (o.getD 0 + 1)
  let (hiMissing, loMissing) := missing.partition fun (_, k, _, _) => freqK.getD k 0 ≥ 100
  let applyBatch (curSt : State) (batch : Array (Nat × Nat × Nat × Nat)) (passTag : Nat) : State := Id.run do
    if batch.isEmpty then return curSt
    let nCur := curSt.rep.size
    let aliveCur := (Array.range nCur).foldl (init := 0) fun acc v =>
      if !curSt.clashed.getD v false then acc + 1 else acc
    let maxAccept := min 64 (aliveCur / 20)
    let mut banned : Std.HashSet (Nat × Nat) := {}
    let mut bestSt := curSt
    let mut bestNewClash := nCur + 1
    for attempt in [0:3] do
      let mut q : WorkQueue := {}
      let mut pickedAt : Std.HashMap Nat (Array Nat) := {}
      let mut count := 0
      for (v, k, r, f) in batch do
        if banned.contains (v, k) then continue
        let vLab := curSt.labels.getD v {}
        if vLab.contains k then continue
        let vLL := curSt.labelList.getD v #[]
        let curPk := pickedAt.getD v #[]
        let fSafe := match st0.nodeOf[f]? with
          | some wf => !st0.clashed.getD wf false && isSafeExist c ix dualArr vLab vLL k r (st0.labels.getD wf {})
          | none => true
        let toldSafe := (ix.told.getD k #[]).all fun tc => isSafeLeaf c st0 dualArr vLab vLL curPk tc
        if fSafe && toldSafe && isSafeLeaf c st0 dualArr vLab vLL curPk k then
          pickedAt := pickedAt.insert v (curPk.push k)
          q := q.push v k
          count := count + 1
      if count == 0 then break
      let stNext? := Observability.timed "coupled.sat_model.close_exist"
        (fun _ => runIncrementalSat c ix paths rel cfg lt weakenCands budget curSt q)
        (fun r =>
          let cl := match r with
            | some s => (Array.range s.rep.size).foldl (init := 0) fun acc v =>
                if s.clashed.getD v false && !(v < nCur && curSt.clashed.getD v false) then acc + 1 else acc
            | none => 0
          [("seed", .nat seedIdx), ("pass", .nat passTag), ("iter", .nat attempt),
           ("missing", .nat batch.size), ("pushed", .nat count), ("new_clashed", .nat cl)])
      match stNext? with
      | none => break
      | some stNext =>
        let mut newClashed := 0
        let mut directRoots : Array Nat := #[]
        for v in [0:stNext.rep.size] do
          if stNext.clashed.getD v false && !(v < nCur && curSt.clashed.getD v false) then
            newClashed := newClashed + 1
            if isDirectClash c dualArr stNext v then
              directRoots := directRoots.push v
        if newClashed == 0 then
          bestSt := pruneClashedInn stNext
          break
        if newClashed ≤ maxAccept && newClashed < bestNewClash then
          bestNewClash := newClashed
          bestSt := pruneClashedInn stNext
        let hasDirectPicks := directRoots.any fun v => !(pickedAt.getD v #[]).isEmpty
        let mut newBans := 0
        for v in directRoots do
          let ps := pickedAt.getD v #[]
          if !ps.isEmpty then
            for k in ps do
              if !banned.contains (v, k) then
                banned := banned.insert (v, k)
                newBans := newBans + 1
          else if !hasDirectPicks then
            let innV := curSt.inn.getD v #[]
            if innV.size ≤ 16 then
              for (_, u) in innV do
                for k in pickedAt.getD u #[] do
                  if !banned.contains (u, k) then
                    banned := banned.insert (u, k)
                    newBans := newBans + 1
            for e in curSt.out.getD v #[] do
              let w := e.target
              for k in pickedAt.getD w #[] do
                if !banned.contains (w, k) then
                  banned := banned.insert (w, k)
                  newBans := newBans + 1
              for e2 in curSt.out.getD w #[] do
                for k in pickedAt.getD e2.target #[] do
                  if !banned.contains (e2.target, k) then
                    banned := banned.insert (e2.target, k)
                    newBans := newBans + 1
        banned := Observability.emit "coupled.sat_model.close_exist_roots" (fun _ =>
          let sample := directRoots.toList.take 5 |>.map fun v =>
            let rStr := reprStr (c.concept (stNext.rep.getD v 0))
            let pStr := String.intercalate "," ((pickedAt.getD v #[]).toList.take 4 |>.map fun k => reprStr (c.concept k))
            s!"v={v}({rStr}):[{pStr}]"
          [("pass", .nat passTag), ("roots", .nat directRoots.size), ("new_bans", .nat newBans),
           ("sample", .str (String.intercalate " ; " sample))]) (fun _ => banned)
        if newBans == 0 then break
    return bestSt
  let st1 := applyBatch st hiMissing 0
  return applyBatch st1 loMissing 1

/-- Push `kStar` onto any alive `prefixStep` target `w` whose parent `u` has an unsatisfied
    antecedent `j` implied by `kStar` — closing newly created or newly derived edges after
    `unify` or disjunction resolution without injecting incompatible clusters. -/
private def closeUnifierTargets (c : CoreTBox p) (ix : CoreTBox.Index)
    (paths : PathConsequences) (rel : Relevance) (cfg : SatConfig) (lt : LogTables)
    (dualArr : Array (Option Nat)) (weakenCands : Std.HashMap Nat (Array (Nat × Nat)))
    (info : ChainAnteInfo) (st0 : State) (budget : Nat)
    (kStar? : Option Nat) (st : State) : State := Id.run do
  let some (ks, rk, fLabK, supsK) :=
    kStar?.bind fun ks =>
      (info.anteRF[ks]?).bind fun (rk, fk) =>
        (st0.nodeOf[fk]?).map fun wf =>
          (ks, rk, st0.labels.getD wf {}, ix.superRoles.getD rk #[])
    | return st
  let mut st := st
  for _iter in [0:2] do
    let n := st.rep.size
    let nomProt := nominalCone c st
    let mut q : WorkQueue := {}
    let mut pushed : Std.HashSet Nat := {}
    let mut count := 0
    for u in [0:n] do
      if st.clashed.getD u false || nomProt.getD u false then continue
      let outU := st.out.getD u #[]
      if outU.isEmpty then continue
      for j in st.labelList.getD u #[] do
        if let some (r, f) := info.anteRF[j]? then
          if supsK.contains r && fLabK.contains f then
            for e in outU do
              let w := e.target
              if w < n && !st.clashed.getD w false && !nomProt.getD w false &&
                  !isNonCanonNominal c st w && !pushed.contains w then
                let invS := ix.inverse.getD e.role e.role
                if info.prefixStep.contains (r, invS) then
                  let wLab := st.labels.getD w {}
                  if !wLab.contains j && !wLab.contains ks then
                    let wLL := st.labelList.getD w #[]
                    if isSafeExist c ix dualArr wLab wLL ks rk fLabK then
                      pushed := pushed.insert w
                      q := q.push w ks
                      count := count + 1
    if count == 0 then break
    let some stNext := runIncrementalSat c ix paths rel cfg lt weakenCands budget st q | break
    st := pruneClashedInn stNext
  return st

/-- Build one unified, peeled, disjunction-resolved saturation model cloned from `stBase`. -/
private def realizeOneSatModel (c : CoreTBox p) (ix : CoreTBox.Index)
    (paths : PathConsequences) (rel : Relevance) (cfg : SatConfig) (lt : LogTables)
    (dualArr : Array (Option Nat)) (weakenCands : Std.HashMap Nat (Array (Nat × Nat)))
    (info : ChainAnteInfo) (st0 stBase : State) (auto? : Option RoleAuto) (sig : Std.HashSet IRI)
    (unsettledNodeSet : Std.HashSet Nat)
    (triedKs : Std.HashSet Nat) (seedIdx : Nat) : Option (Result × Option Nat) := Id.run do
  let t := c.table
  let nBase := stBase.rep.size
  let budget := max 20_000_000 (t.concepts.size * t.concepts.size * 16)
  -- Step 1: Inject dominant 2-way chain unifier `k*` (if large and non-clashing)
  let mut usedK : Option Nat := none
  let mut stPrep : State :=
    { stBase with
      disjWatch := Array.replicate nBase #[]
      pathFacts := Array.replicate nBase {}
      queue := {}
      pathQueue := {} }
  let aliveBase := (Array.range nBase).foldl (init := 0) fun acc v =>
    if !stBase.clashed.getD v false then acc + 1 else acc
  if let some (kStar, qUni, wfPicked, nInj, nCov) :=
      pickAndInjectChainUnifier c ix st0 stPrep dualArr info unsettledNodeSet triedKs then
    if nCov ≥ 1 && nInj > 0 then
      let hadWfBefore := ((info.anteRF[kStar]?).bind fun (_, fk) => stPrep.nodeOf[fk]?).isSome
      let stU? := Observability.timed "coupled.sat_model.unify"
        (fun _ => runIncrementalSat c ix paths rel cfg lt weakenCands budget stPrep qUni)
        (fun r =>
          let cl := match r with
            | some s => (Array.range s.rep.size).foldl (init := 0) fun acc v =>
                if s.clashed.getD v false && !(v < nBase && stBase.clashed.getD v false) then acc + 1 else acc
            | none => 0
          [("seed", .nat seedIdx), ("k", .str (reprStr (c.concept kStar))),
           ("covered", .nat nCov), ("injected", .nat nInj), ("new_clashed", .nat cl)])
      if let some stU0 := stU? then
        -- If `kStar` just created `wfSt` in `stU0`, push `wfPicked` onto it now before peeling.
        let stU :=
          if !hadWfBefore && !wfPicked.isEmpty then
            match (info.anteRF[kStar]?).bind fun (_, fk) => stU0.nodeOf[fk]? with
            | some wfU =>
              if !stU0.clashed.getD wfU false then
                let qWf := wfPicked.foldl (init := ({} : WorkQueue)) fun q g =>
                  if (stU0.labels.getD wfU {}).contains g then q else q.push wfU g
                if qWf.isEmpty then stU0
                else (runIncrementalSat c ix paths rel cfg lt weakenCands budget stU0 qWf).getD stU0
              else stU0
            | none => stU0
          else stU0
        let newCl := (Array.range stU.rep.size).foldl (init := 0) fun acc v =>
          if stU.clashed.getD v false && !(v < nBase && stBase.clashed.getD v false) then acc + 1 else acc
        let wfOk := match (info.anteRF[kStar]?).bind fun (_, fk) => stU.nodeOf[fk]? with
          | some wf => !stU.clashed.getD wf false
          | none => true
        if wfOk && newCl * 4 ≤ max 4 aliveBase then
          usedK := some kStar
          stPrep := closeUnifierTargets c ix paths rel cfg lt dualArr weakenCands info st0 budget usedK (pruneClashedInn stU)
  -- Step 2: Peel unmatched `rStar` polluters, incompatible `∀rStar` nodes, & exceeded at-mosts
  let (stStart, nSrc, nPeel, sMax, sAnte) := peelPollutingSources c ix stPrep info usedK
  let stStart := Observability.emit "coupled.sat_model.peel"
    (fun _ => [("seed", .nat seedIdx), ("sources", .nat nSrc), ("peeled", .nat nPeel),
               ("src_max", .nat sMax), ("src_ante", .nat sAnte)])
    (fun _ => stStart)
  -- Step 3: Conflict-driven disjunction resolution on the clean unified subgraph
  let n0 := stStart.rep.size
  let mkFresh : Unit → State := fun _ =>
    { stStart with
      disjWatch := Array.replicate n0 #[]
      pathFacts := Array.replicate n0 {}
      queue := {}
      pathQueue := {} }
  let mut disjCache : Std.HashMap Nat (Array Nat) := {}
  let mut banned : Std.HashSet (Nat × Nat) := {}
  let mut bestSt : State := mkFresh ()
  let mut bestNewClash : Nat := n0 + 1
  for attempt in [0:4] do
    if Observability.outOfRoom attempt then break
    let stInit := mkFresh ()
    let (q, picksByNode, dc', added) :=
      collectRoundPicks c ix st0 stInit dualArr banned disjCache seedIdx
    disjCache := dc'
    if added == 0 then
      bestSt := stInit
      bestNewClash := 0
      break
    let some st1 := Observability.timed "coupled.sat_model.attempt_sat"
      (fun _ => runIncrementalSat c ix paths rel cfg lt weakenCands budget stInit q)
      (fun _ => [("seed", .nat seedIdx), ("attempt", .nat attempt), ("added", .nat added)]) | break
    let mut newClashed := 0
    let mut directRoots : Array Nat := #[]
    for v in [0:st1.rep.size] do
      if st1.clashed.getD v false && !(v < n0 && stStart.clashed.getD v false) then
        newClashed := newClashed + 1
        if isDirectClash c dualArr st1 v then
          directRoots := directRoots.push v
    let sampleTop : String :=
      let ranked := directRoots.map fun v => ((stStart.inn.getD v #[]).size, v)
      let top := (ranked.qsort fun a b => a.1 > b.1).toList.take 6
      String.intercalate " ; " (top.map fun (deg, v) =>
        let rStr := reprStr (c.concept (st1.rep.getD v 0))
        let pStr := String.intercalate "," ((picksByNode.getD v #[]).toList.take 2 |>.map fun d => reprStr (c.concept d))
        s!"deg={deg} v={v}({rStr}) pick=[{pStr}]")
    if newClashed < bestNewClash then
      bestNewClash := newClashed
      bestSt := st1
    let mut newBans := 0
    for v in directRoots do
      let ps := picksByNode.getD v #[]
      if !ps.isEmpty then
        for d in ps do
          if !banned.contains (v, d) then
            banned := banned.insert (v, d)
            newBans := newBans + 1
      else
        let innV := stStart.inn.getD v #[]
        if innV.size ≤ 16 then
          for (_, u) in innV do
            for d in picksByNode.getD u #[] do
              if !banned.contains (u, d) then
                banned := banned.insert (u, d)
                newBans := newBans + 1
        for e in stStart.out.getD v #[] do
          let w := e.target
          for d in picksByNode.getD w #[] do
            if !banned.contains (w, d) then
              banned := banned.insert (w, d)
              newBans := newBans + 1
    banned := Observability.emit "coupled.sat_model.attempt" (fun _ =>
      [("seed", .nat seedIdx), ("attempt", .nat attempt), ("added", .nat added),
       ("new_clashed", .nat newClashed), ("direct_roots", .nat directRoots.size),
       ("new_bans", .nat newBans), ("top", .str sampleTop)]) (fun _ => banned)
    if newClashed == 0 || (attempt ≥ 1 && newClashed ≤ n0 / 10 && directRoots.size ≤ 64) then break
    if newBans == 0 then break
  let mut st := pruneClashedInn bestSt
  -- Close any new prefix-chain targets created by disjunction resolution + resolve newly exposed disjunctions
  st := Observability.timed "coupled.sat_model.close_uni"
    (fun _ => closeUnifierTargets c ix paths rel cfg lt dualArr weakenCands info st0 budget usedK st)
    (fun _ => [("seed", .nat seedIdx)])
  let (qD, _, _, dAdded) := collectRoundPicks c ix st0 st dualArr banned disjCache seedIdx
  if dAdded > 0 then
    if let some stD := Observability.timed "coupled.sat_model.round_disj"
        (fun _ => runIncrementalSat c ix paths rel cfg lt weakenCands budget st qD)
        (fun _ => [("seed", .nat seedIdx), ("added", .nat dAdded)]) then
      let mut nextClashed := 0
      for v in [0:stD.rep.size] do
        if stD.clashed.getD v false && !(v < n0 && stStart.clashed.getD v false) then
          nextClashed := nextClashed + 1
      if nextClashed ≤ bestNewClash + 64 then
        st := pruneClashedInn stD
  let (stSplit, nSplit) := splitTargetsByRole c st
  st := Observability.emit "coupled.sat_model.split_roles"
    (fun _ => [("seed", .nat seedIdx), ("added_nodes", .nat nSplit), ("total_nodes", .nat stSplit.rep.size)])
    (fun _ => stSplit)
  for _closeRound in [0:2] do
    st := closeSafeUniversals c ix paths rel cfg lt dualArr weakenCands st0 auto? sig budget seedIdx false st
    st := closeSafeUniversals c ix paths rel cfg lt dualArr weakenCands st0 auto? sig budget seedIdx true st
    st := closeSafeExistentials c ix paths rel cfg lt dualArr weakenCands st0 auto? info usedK budget seedIdx st
    -- Resolve any disjunctions newly opened by `closeSafeExistentials` / `closeSafeUniversals`
    let (qPost, _, _, postAdded) := collectRoundPicks c ix st0 st dualArr banned disjCache seedIdx
    if postAdded > 0 then
      if let some stP := Observability.timed "coupled.sat_model.post_disj"
          (fun _ => runIncrementalSat c ix paths rel cfg lt weakenCands budget st qPost)
          (fun _ => [("seed", .nat seedIdx), ("added", .nat postAdded)]) then
        st := pruneClashedInn stP
  let stClean : State := { st with queue := {}, disjWatch := #[], pathQueue := {}, pathFacts := #[] }
  let resM := Observability.timed "coupled.sat_model.status"
    (fun _ => statusWithPaths c ix paths stClean true)
    (fun rm =>
      let topHubs := Id.run do
        let mut arr : Array (Nat × Nat × Nat × Nat) := #[]
        for v in [0:rm.state.rep.size] do
          if !rm.state.clashed.getD v false && rm.directReason.getD v 99 != 99 then
            let innSz := (rm.state.inn.getD v #[]).size
            if innSz ≥ 10 then
              arr := arr.push (innSz, v, rm.directReason.getD v 99, rm.state.rep.getD v 0)
        let top := (arr.qsort fun a b => a.1 > b.1).toList.take 12
        return String.intercalate "; " (top.map fun (deg, v, rsn, rep) =>
          s!"deg={deg} v={v} r={rsn} {reprStr (c.concept rep)}")
      let wfInfo := match usedK.bind fun ks => info.anteRF[ks]? with
        | some (_, fk) => match rm.state.nodeOf[fk]? with
          | some wf => s!"wf={wf} cl={rm.state.clashed.getD wf false} cr={rm.critical.getD wf false} dr={rm.directReason.getD wf 99} inn={(rm.state.inn.getD wf #[]).size}"
          | none => "wf=none"
        | none => "wf=none"
      [("seed", .nat seedIdx), ("r6", .nat (rm.reasons.getD 6 0)), ("wf", .str wfInfo), ("top_hubs", .str topHubs)])
  return some (resM, usedK)

/-- Count active nodes and newly covered/refuted named classes across realized saturation models. -/
private def updateRealizeProgress (resBase : Result) (isNamedSig : Array Bool)
    (stM : State) (critM : Array Bool)
    (hasWit : Std.HashSet Nat) (poss : Std.HashMap Nat (Array Nat)) :
    Std.HashSet Nat × Std.HashMap Nat (Array Nat) × Nat := Id.run do
  let mut hasWit := hasWit
  let mut poss := poss
  let mut progress := 0
  let satSub (idxA idxB : Nat) : Bool :=
    match resBase.state.nodeOf[idxA]? with
    | some v => v < resBase.state.rep.size && (resBase.state.labels.getD v {}).contains idxB
    | none => false
  for v in [0:stM.rep.size] do
    if critM.getD v false || stM.clashed.getD v false then continue
    let ll := stM.labelList.getD v #[]
    let lab := stM.labels.getD v {}
    let mut namedV : Array Nat := #[]
    for k in ll do
      if isNamedSig.getD k false then namedV := namedV.push k
    for k in namedV do
      if !hasWit.contains k then
        hasWit := hasWit.insert k
        let ps := namedV.filter fun j => j != k && !satSub k j
        poss := poss.insert k ps
        progress := progress + 1
      else
        let curP := poss.getD k #[]
        if !curP.isEmpty && curP.any (fun j => !lab.contains j) then
          let nextP := curP.filter fun j => lab.contains j
          progress := progress + (curP.size - nextP.size)
          poss := poss.insert k nextP
  return (hasWit, poss, progress)

/-- Build up to `maxSeeds` complementary unified, peeled, disjunction-resolved saturation models
    from `resBase` when open disjunctions leave many nodes critical (`reasons[0] ≥ 64`). -/
def realizeSatModels (c : CoreTBox p) (ix : CoreTBox.Index) (resBase : Result)
    (auto? : Option RoleAuto) (sig : Std.HashSet IRI) (maxSeeds : Nat := 1) :
    Array (State × Array Bool) := Id.run do
  if !resBase.state.saturated then return #[]
  if resBase.reasons.getD 0 0 < 64 then return #[]
  let t := c.table
  let paths := PathConsequences.buildWithAuto c ix auto?
  let rel := Relevance.build c ix
  let cfg := SatConfig.build c ix
  let lt := LogTables.build c ix paths.conclMeta
  let dualArr := Array.ofFn (n := t.concepts.size) fun i => t.lookup (c.concept i.1).dual
  let weakenCands := allWeakenCands c
  let info := buildChainAnteInfo c ix auto?
  let mut isNamedSig : Array Bool := Array.replicate t.nodes.size false
  let mut allNamedIds : Array Nat := #[]
  for k in [0:t.nodes.size] do
    if let .lit b true := t.nodes.getD k .top then
      if sig.contains b then
        isNamedSig := isNamedSig.set! k true
        allNamedIds := allNamedIds.push k
  let mut models : Array (State × Array Bool) := #[]
  let mut hasWit : Std.HashSet Nat := {}
  let mut poss : Std.HashMap Nat (Array Nat) := {}
  let mut triedKs : Std.HashSet Nat := {}
  for k in allNamedIds do
    if let some v := resBase.state.nodeOf[k]? then
      if v < resBase.state.rep.size then
        if resBase.state.clashed.getD v false || !resBase.critical.getD v false then
          hasWit := hasWit.insert k
          poss := poss.insert k #[]
  for seedIdx in [0:maxSeeds] do
    if seedIdx ≥ 2 && Observability.memoryTight seedIdx then break
    if Observability.outOfRoom seedIdx then break
    let mut unsettledNodes : Array Nat := #[]
    let mut unsettledNodeSet : Std.HashSet Nat := {}
    for k in allNamedIds do
      if !hasWit.contains k || !(poss.getD k #[]).isEmpty then
        if let some v := resBase.state.nodeOf[k]? then
          if v < resBase.state.rep.size && !resBase.state.clashed.getD v false then
            unsettledNodes := unsettledNodes.push v
            unsettledNodeSet := unsettledNodeSet.insert v
    if unsettledNodes.isEmpty then break
    -- Diagnostic probe: measure single-class `forwardCone` sizes and test compacted realization on 16 sample classes
    if seedIdx == 0 then
      let probeRes : Array (State × Array Bool) := Observability.timed "coupled.sat_model.cone_probe" (fun _ => Id.run do
        let step := max 1 (unsettledNodes.size / 16)
        let mut sizes : Array Nat := #[]
        let mut activeHits := 0
        let mut built : Array (State × Array Bool) := #[]
        for idx in [0:16] do
          let pos := idx * step
          if pos ≥ unsettledNodes.size then break
          let v0 := unsettledNodes[pos]!
          let keep := forwardCone c resBase.state #[v0]
          let stC := compactState resBase.state keep
          sizes := sizes.push stC.rep.size
          if let some (rm, _) := realizeOneSatModel c ix paths rel cfg lt dualArr weakenCands info resBase.state stC auto? sig ({} : Std.HashSet Nat) {} idx then
            let rep0 := resBase.state.rep.getD v0 0
            if let some newV0 := rm.state.nodeOf[rep0]? then
              if !rm.state.clashed.getD newV0 false && !rm.critical.getD newV0 false then
                activeHits := activeHits + 1
            built := built.push (rm.state, rm.critical)
        let sStr := String.intercalate "," (sizes.toList.map toString)
        return Observability.emit "coupled.sat_model.cone_probe_detail"
          (fun _ => [("samples", .nat sizes.size), ("active_hits", .nat activeHits), ("sizes", .str sStr)])
          (fun _ => built)) (fun b => [("built", .nat b.size)])
      return probeRes
    let stBase :=
      if seedIdx == 0 then pruneClashedInn resBase.state
      else
        let keep := forwardCone c resBase.state unsettledNodes
        restrictToCone resBase.state keep
    match Observability.timed "coupled.sat_model.build"
        (fun _ => realizeOneSatModel c ix paths rel cfg lt dualArr weakenCands info resBase.state stBase auto? sig unsettledNodeSet triedKs seedIdx)
        (fun r => match r with
          | some (rm, _) =>
            let act := (Array.range rm.state.rep.size).foldl (init := 0) fun acc v =>
              if !rm.critical.getD v false && !rm.state.clashed.getD v false then acc + 1 else acc
            let cl := (Array.range rm.state.rep.size).foldl (init := 0) fun acc v =>
              if rm.state.clashed.getD v false then acc + 1 else acc
            let dcrit := (Array.range rm.state.rep.size).foldl (init := 0) fun acc v =>
              if rm.directReason.getD v 99 != 99 then acc + 1 else acc
            let rsns : List (String × Observability.Val) :=
              (List.range rm.reasons.size).filterMap fun k =>
                let cnt := rm.reasons.getD k 0
                if cnt > 0 then some (s!"r{k}", .nat cnt) else none
            [("seed", .nat seedIdx), ("unsettled_in", .nat unsettledNodes.size),
             ("nodes", .nat rm.state.rep.size), ("active", .nat act),
             ("clashed", .nat cl), ("direct_crit", .nat dcrit)] ++ rsns
          | none => [("seed", .nat seedIdx), ("failed", .bool true)]) with
    | none => continue
    | some (resM, usedK) =>
      if let some kStar := usedK then triedKs := triedKs.insert kStar
      let (hw', poss', progress) := updateRealizeProgress resBase isNamedSig resM.state resM.critical hasWit poss
      if progress == 0 && seedIdx ≥ 2 then break
      hasWit := hw'
      poss := poss'
      models := models.push (resM.state, resM.critical)
  return models

end Sabrina.OWL2.SatGraph
