import Sabrina.Engines.Coupled.SatState

/-! # Certified Pseudo-Model Merging (`H-MERGE`)

Untrusted search heuristic for the coupled saturation classifier:
- `rerootLocalGraph`: swaps local node `0` with any node `u` in a `LocalGraph` (graph isomorphism
  preserving `checkLocalModel`), enabling cross-class model reuse in `C-KP`.
- `buildPseudoModelIdx`: pre-indexes active non-nominal nodes in `(stSat, critSat)` carrying each
  positive or negative named class literal.
- `tryPseudoMerge`: attempts a zero-backtracking 1-node merge of an already-solved saturation root
  `vA` (carrying `idxA`) with one or more negated candidate concepts `extraPrems` (and optionally
  a compatible negative witness node `vNotB`), reusing `vA`'s active `.satNode` outgoing edges,
  running deterministic propagation plus greedy 1-pass disjunction closure, and certifying the
  resulting `LocalGraph` through `checkLocalModel`.

Every returned `LocalGraph` passes `checkLocalModel`; on any clash or failed check, returns `none`
so the caller falls through cleanly to full tableau search. Zero kernel changes required. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Swap local node `0` and `u` in a `LocalGraph`, remapping all `.localNode` edge targets and
    `nomOverrides` targets. Callers must re-check `checkLocalModel` when `u ≠ 0` because
    node `0` cannot use predecessor witnessing (`PredSome`). -/
def rerootLocalGraph (g : LocalGraph) (u : Nat) : LocalGraph :=
  if u == 0 || u ≥ g.rep.size then g
  else
    let swapIdx (x : Nat) : Nat :=
      if x == 0 then u else if x == u then 0 else x
    let swapArr {α : Type} [Inhabited α] (a : Array α) : Array α :=
      if u < a.size then
        let v0 := a[0]!
        let vu := a[u]!
        (a.set! 0 vu).set! u v0
      else a
    let outSwapped := (swapArr g.out).map fun es =>
      es.map fun e => match e.target with
        | .localNode x => { e with target := .localNode (swapIdx x) }
        | .satNode _ => e
    let ovSwapped := g.nomOverrides.map fun (r, x) => (r, swapIdx x)
    { rep := swapArr g.rep
      labels := swapArr g.labels
      labelList := swapArr g.labelList
      out := outSwapped
      loops := swapArr g.loops
      nomOverrides := ovSwapped
      nomDeact := g.nomDeact }

/-- Precomputed index of active non-nominal nodes in `sctx.st` for fast `H-MERGE` seeding. -/
structure PseudoModelIdx where
  posNode : Std.HashMap Nat Nat := {}   -- `idxA ↦ v` in `sctx.st`
  negNode : Std.HashMap Nat Nat := {}   -- `idxNotB ↦ v` in `sctx.st`

/-- Build a `PseudoModelIdx` from the active non-nominal nodes of `sctx.st` (including stacked
    `sharedModels[0]` nodes when `stSat` is stacked). Prefers nodes whose `rep` equals the class
    and smaller labels so merged roots carry minimal extra constraints. -/
def buildPseudoModelIdx (c : CoreTBox p) (sctx : CoupledSearchCtx) : PseudoModelIdx := Id.run do
  let n := sctx.st.rep.size
  let t := c.table
  let mut posNode : Std.HashMap Nat Nat := {}
  let mut negNode : Std.HashMap Nat Nat := {}
  -- Pass 1: primary representatives (O(n))
  for v in [0:n] do
    if !sctx.satActive.getD v false || sctx.ctx.stHasNom.getD v false then continue
    let k := sctx.st.rep.getD v 0
    if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .lit _ true =>
        match posNode[k]? with
        | none => posNode := posNode.insert k v
        | some vPrev =>
          if (sctx.st.labelList.getD v #[]).size < (sctx.st.labelList.getD vPrev #[]).size then
            posNode := posNode.insert k v
      | .lit _ false =>
        match negNode[k]? with
        | none => negNode := negNode.insert k v
        | some vPrev =>
          if (sctx.st.labelList.getD v #[]).size < (sctx.st.labelList.getD vPrev #[]).size then
            negNode := negNode.insert k v
      | _ => pure ()
  -- Pass 2: harvest negative literals (and any missing positive literals) from full labels
  if n ≤ 65536 then
    for v in [0:n] do
      if !sctx.satActive.getD v false || sctx.ctx.stHasNom.getD v false then continue
      let ll := sctx.st.labelList.getD v #[]
      if ll.size > 512 then continue
      for k in ll do
        if k < t.nodes.size then
          match t.nodes.getD k .top with
          | .lit _ false =>
            if !negNode.contains k then
              negNode := negNode.insert k v
          | .lit _ true =>
            if !posNode.contains k then
              posNode := posNode.insert k v
          | _ => pure ()
  return { posNode, negNode }

/-- O(1) compatibility check between a saturation label set `lab` and a concept `k`. -/
private def conceptCompatWithLab (c : CoreTBox p) (sctx : CoupledSearchCtx)
    (lab : Std.HashSet Nat) (k : Nat) : Bool :=
  if k ≥ c.table.concepts.size then false
  else match c.concept k with
    | .bottom => false
    | _ =>
      let dualClash := match sctx.dualOf.getD k none with
        | some nk => lab.contains nk
        | none => false
      let satClash := match sctx.st.nodeOf[k]? with
        | some vk => vk < sctx.st.rep.size && sctx.st.clashed.getD vk false
        | none => false
      !dualClash && !satClash

/-- Check whether two saturation nodes' labels have no immediate dual/bottom clash. -/
private def labsCompat (sctx : CoupledSearchCtx) (lab1 : Std.HashSet Nat) (ll2 : Array Nat) : Bool :=
  !ll2.any fun k =>
    match sctx.dualOf.getD k none with
    | some nk => lab1.contains nk
    | none => false

/-- Flatten disjunction leaves up to a small fuel for greedy 1-pass closure. -/
def pmFlattenDisj (t : Table) (fuel j : Nat) (acc : Array Nat := #[]) : Array Nat :=
  match fuel with
  | 0 => acc.push j
  | fuel + 1 =>
    match t.nodes.getD j .top with
    | .disj l r => pmFlattenDisj t fuel r (pmFlattenDisj t fuel l acc)
    | _ => acc.push j

/-- Attempt certified zero-backtracking pseudo-model merging (`H-MERGE`):
    starts from an active non-nominal node `vA` in `sctx.st` carrying `idxA`, adds `extraPrems`
    (typically `#[idxNotB]` or joint `#[idxNotB₁, …, idxNotBₖ]`), optionally merges a compatible
    negative witness node `vB`, copies compatible active `.satNode` edges from `vA` (and `vB`),
    runs deterministic propagation + greedy 1-pass disjunction resolution, and verifies the
    resulting 1-node `LocalGraph` via `checkLocalModel`. Returns `some g` only if kernel-certified. -/
def tryPseudoMerge (c : CoreTBox p) (sctx : CoupledSearchCtx) (pmIdx : PseudoModelIdx)
    (idxA : Nat) (extraPrems : Array Nat) (vA? : Option Nat := none) : Option LocalGraph := Id.run do
  let vA ← match vA? with
    | some v => pure v
    | none =>
      match pmIdx.posNode[idxA]? with
      | some v => pure v
      | none => return none
  if vA ≥ sctx.st.rep.size || !sctx.satActive.getD vA false || sctx.ctx.stHasNom.getD vA false then
    return none
  -- Fast O(1) clash check against `idxA`'s necessary saturation label (NOT `vA`'s full label,
  -- which already contains the open candidates we are trying to refute!).
  let origLabA : Std.HashSet Nat := match sctx.origNodeOf[idxA]? with
    | some vo => if vo < sctx.origNodeCount then sctx.st.labels.getD vo {} else {}
    | none => {}
  for k in extraPrems do
    if !conceptCompatWithLab c sctx origLabA k then return none
  -- Optional compatible negative witness node when testing a single `¬B`.
  let vB? : Option Nat :=
    if extraPrems.size == 1 then
      match pmIdx.negNode[extraPrems[0]!]? with
      | some vB =>
        if vB < sctx.st.rep.size && vB != vA && sctx.satActive.getD vB false &&
           !sctx.ctx.stHasNom.getD vB false &&
           (sctx.st.labelList.getD vB #[]).size ≤ 256 &&
           labsCompat sctx origLabA (sctx.st.labelList.getD vB #[]) then
          some vB
        else none
      | none => none
    else none
  -- Cap `maxLocalNodes` tightly so `H-MERGE` never triggers deep `.satNode` materialization
  -- cascades inside `stepOneChainEntry` (keeping every attempt strictly sub-millisecond).
  let sctxPm : CoupledSearchCtx := { sctx with maxLocalNodes := min sctx.maxLocalNodes 4 }
  -- Initialize 1-node `SatState` at root 0 with `idxA` + `extraPrems` only.
  let (_, st0) := SatState.empty.allocNode c sctxPm idxA
  let mut st := st0
  for k in extraPrems do
    st := st.addLabel c sctxPm 0 k
    if st.clashed then return none
  if let some vo := sctxPm.origNodeOf[idxA]? then
    if vo < sctxPm.origNodeCount then
      for ρ in sctxPm.st.loops.getD vo {} do
        st := st.addLoop sctxPm 0 ρ
        if st.clashed then return none
  st := st.propagate c sctxPm
  if st.clashed then return none
  -- Attach every compatible `.satNode` outgoing edge from `vA` (batching edge additions so we
  -- only run ONE `SatState.propagate` pass instead of one per edge!).
  let mut maxGrp : Nat := 0
  for e in sctxPm.st.out.getD vA #[] do
    if e.group + 1 > maxGrp then maxGrp := e.group + 1
    if let some backNeed := checkSatGraft c sctxPm st 0 e.role e.filler e.count e.target then
      if backNeed.all (st.canAddLabel c sctxPm 0) then
        let stTry := st.addEdge c sctxPm 0 e.role e.filler e.count (.satNode e.target) (some e.group)
        if !stTry.clashed then
          let mut st2 := stTry
          for g' in backNeed do
            st2 := st2.addLabel c sctxPm 0 g'
            if st2.clashed then break
          if !st2.clashed then st := st2
  if let some vB := vB? then
    for e in sctxPm.st.out.getD vB #[] do
      if let some backNeed := checkSatGraft c sctxPm st 0 e.role e.filler e.count e.target then
        if backNeed.all (st.canAddLabel c sctxPm 0) then
          let stTry := st.addEdge c sctxPm 0 e.role e.filler e.count (.satNode e.target) (some (maxGrp + e.group))
          if !stTry.clashed then
            let mut st2 := stTry
            for g' in backNeed do
              st2 := st2.addLabel c sctxPm 0 g'
              if st2.clashed then break
            if !st2.clashed then st := st2
  st := st.propagate c sctxPm
  if st.clashed then return none
  -- Greedy 1-pass open-disjunction closure on root 0 (up to 16 open disjunctions).
  let t := c.table
  let mut disjResolved : Nat := 0
  let mut di : Nat := 0
  while di < (st.oblList.getD 0 #[]).size && disjResolved < 16 do
    let j := (st.oblList.getD 0 #[])[di]!
    di := di + 1
    if let .disj l r := t.nodes.getD j .top then
      if !labeledAlternative t (st.labels.getD 0 {}) t.nodes.size l &&
         !labeledAlternative t (st.labels.getD 0 {}) t.nodes.size r then
        let leaves := (pmFlattenDisj t 16 j).reverse
        let mut picked := false
        for leaf in leaves do
          if st.canAddLabel c sctxPm 0 leaf then
            let stTry := (st.addLabel c sctxPm 0 leaf).propagate c sctxPm
            if !stTry.clashed then
              st := stTry
              disjResolved := disjResolved + 1
              picked := true
              break
        if !picked then return none
  -- Close existential labels and verify directly through the kernel checker.
  for _ in [0:2] do
    let (stC, added) := st.closeExistLabels c sctxPm
    st := stC
    if !added then break
    st := st.propagate c sctxPm
    if st.clashed then return none
  let g := st.toLocalGraphWithOverrides c sctxPm
  if g.rep.size == 0 || !(g.labels.getD 0 {}).contains idxA then return none
  for k in extraPrems do
    if !(g.labels.getD 0 {}).contains k then return none
  if checkLocalModel c sctx.ix sctx.st sctx.crit sctx.ctx g then
    return some g
  else
    return none

/-- One isolated zero-incoming-edge 1-node root built against `sctx.st` (every outgoing edge
    targets an active `.satNode` in `sctx.st`, with zero `.localNode` edges and zero nominals). -/
structure CleanRootNode where
  rep : Nat := 0
  labels : Std.HashSet Nat := {}
  labelList : Array Nat := #[]
  out : Array LocalEdge := #[]
  loops : Std.HashSet Nat := {}
  deriving Inhabited

/-- Fast local hygiene check on a 1-node zero-incoming-edge `SatState` (ensures packing into
    a batch `LocalGraph` will pass `checkLocalModel` without rejecting sibling roots). -/
private def cleanRootHygieneOk (c : CoreTBox p) (sctx : CoupledSearchCtx) (st : SatState) : Bool := Id.run do
  if st.clashed || st.rep.size != 1 || st.hasNom.getD 0 false then return false
  let lab := st.labels.getD 0 {}
  let ll := st.labelList.getD 0 #[]
  let es := st.out.getD 0 #[]
  let lo := st.loops.getD 0 {}
  let t := c.table
  -- Every edge must target an active non-deactivated `.satNode` (zero `.localNode` edges).
  for e in es do
    match e.target with
    | .localNode _ => return false
    | .satNode v =>
      if !sctx.satActive.getD v false || sctx.ctx.stPredSet.contains v then return false
  -- Check `unsupTBox` axioms directly on this root's label (exact match with `checkLocalModel`).
  if !sctx.ctx.unsupTBox.all (fun e => lab.contains e.2 || conjRefutedLocalD c sctx.dualOf lab (t.nodes.size + 1) e.1) then
    return false
  for j in ll do
    if sctx.isDataId.getD j false then return false
    match t.nodes.getD j .top with
    | .atom (.nom _ true) => return false
    | .disj l r =>
      if !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
        return false
    | .some ρ f =>
      let sat := (lo.contains ρ && lab.contains f) ||
        es.any fun e =>
          (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
          match e.target with
          | .satNode v => (sctx.st.labels.getD v {}).contains f
          | .localNode _ => false
      if !sat then return false
    | .min cnt ρ f =>
      if cnt ≥ 1 then
        let haveCnt := (collectMinWitnesses [] (fun e =>
          match e.target with
          | .satNode v =>
            !sctx.ctx.stHasNom.getD v false &&
            (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
            (sctx.st.labels.getD v {}).contains f
          | .localNode _ => false) es.toList).foldl (fun acc e => acc + e.count) 0
        let sat := (cnt == 1 && lo.contains ρ && lab.contains f) ||
          (cnt == 1 && es.any fun e =>
            (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
            match e.target with
            | .satNode v => (sctx.st.labels.getD v {}).contains f
            | .localNode _ => false) ||
          es.any (fun e => e.role == ρ && e.filler == f && e.count ≥ cnt) ||
          haveCnt ≥ cnt
        if !sat then return false
    | .max cnt sRole d =>
      let mut grps : Std.HashMap Nat Nat := {}
      for e in es do
        if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
          match e.target with
          | .satNode v =>
            let vLab := sctx.st.labels.getD v {}
            let dec := vLab.contains d || match sctx.dualOf.getD d none with
              | some nd => vLab.contains nd | none => false
            if !dec then return false
            if vLab.contains d then
              grps := grps.alter e.group fun o => some (max e.count (o.getD 0))
          | .localNode _ => return false
      let selfC := if lo.contains sRole && lab.contains d then 1 else 0
      let mc := grps.toArray.foldl (fun acc x => acc + x.2) selfC
      if mc > cnt then return false
    | _ => pure ()
  return true

/-- Build one isolated 1-node clean root for class `idxA` against stacked `sctx` (without running
    `checkLocalModel` individually — caller packs thousands into batch `LocalGraph`s and verifies
    each batch once in parallel!). Uses opposite disjunct order (`leaves.reverse`) to refute
    `sharedModels[0]` disjunction choices as well as incoming-edge inverse/chain pollution. -/
def buildOneCleanRoot (c : CoreTBox p) (sctx : CoupledSearchCtx) (pmIdx : PseudoModelIdx)
    (idxA : Nat) : Option CleanRootNode := Id.run do
  let some vA := pmIdx.posNode[idxA]? | return none
  if vA ≥ sctx.st.rep.size || !sctx.satActive.getD vA false || sctx.ctx.stHasNom.getD vA false then
    return none
  let sctx1 : CoupledSearchCtx := { sctx with maxLocalNodes := 1 }
  let (_, st0) := SatState.empty.allocNode c sctx1 idxA
  let mut st := st0
  if let some vo := sctx1.origNodeOf[idxA]? then
    if vo < sctx1.origNodeCount then
      for ρ in sctx1.st.loops.getD vo {} do
        st := st.addLoop sctx1 0 ρ
        if st.clashed then return none
  st := st.propagate c sctx1
  if st.clashed || st.rep.size != 1 then return none
  for e in sctx1.st.out.getD vA #[] do
    if let some backNeed := checkSatGraft c sctx1 st 0 e.role e.filler e.count e.target then
      if backNeed.all (st.canAddLabel c sctx1 0) then
        let stTry := st.addEdge c sctx1 0 e.role e.filler e.count (.satNode e.target) (some e.group)
        if !stTry.clashed then
          let mut st2 := stTry
          for g' in backNeed do
            st2 := st2.addLabel c sctx1 0 g'
            if st2.clashed then break
          if !st2.clashed then st := st2
  st := st.propagate c sctx1
  if st.clashed || st.rep.size != 1 then return none
  let t := c.table
  let mut disjResolved : Nat := 0
  let mut di : Nat := 0
  while di < (st.oblList.getD 0 #[]).size && disjResolved < 16 do
    let j := (st.oblList.getD 0 #[])[di]!
    di := di + 1
    if let .disj l r := t.nodes.getD j .top then
      if !labeledAlternative t (st.labels.getD 0 {}) t.nodes.size l &&
         !labeledAlternative t (st.labels.getD 0 {}) t.nodes.size r then
        let leaves := (pmFlattenDisj t 16 j).reverse
        let mut picked := false
        for leaf in leaves do
          if st.canAddLabel c sctx1 0 leaf then
            let stTry := (st.addLabel c sctx1 0 leaf).propagate c sctx1
            if !stTry.clashed && stTry.rep.size == 1 then
              st := stTry
              disjResolved := disjResolved + 1
              picked := true
              break
        if !picked then return none
  for _ in [0:2] do
    let (stC, added) := st.closeExistLabels c sctx1
    st := stC
    if !added then break
    st := st.propagate c sctx1
    if st.clashed || st.rep.size != 1 then return none
  if !cleanRootHygieneOk c sctx1 st then return none
  let lab0 := st.labels.getD 0 {}
  if !lab0.contains idxA then return none
  return some {
    rep := st.rep.getD 0 idxA
    labels := lab0
    labelList := st.labelList.getD 0 #[]
    out := st.out.getD 0 #[]
    loops := st.loops.getD 0 {}
  }

/-- Pack isolated 1-node `CleanRootNode`s into `numBatches` disconnected `LocalGraph` batches
    (zero `.localNode` edges, zero `locInn`, zero `nomOverrides`) for parallel `checkLocalModel`. -/
def packCleanRootBatches (nodes : Array CleanRootNode) (numBatches : Nat := 8) : List LocalGraph := Id.run do
  if nodes.isEmpty then return []
  let bCnt := max 1 (min numBatches nodes.size)
  let chunk := (nodes.size + bCnt - 1) / bCnt
  let mut out : Array LocalGraph := Array.mkEmpty bCnt
  let mut lo := 0
  while lo < nodes.size do
    let hi := min nodes.size (lo + chunk)
    let sz := hi - lo
    let mut rep : Array Nat := Array.mkEmpty sz
    let mut labels : Array (Std.HashSet Nat) := Array.mkEmpty sz
    let mut labelList : Array (Array Nat) := Array.mkEmpty sz
    let mut edges : Array (Array LocalEdge) := Array.mkEmpty sz
    let mut loops : Array (Std.HashSet Nat) := Array.mkEmpty sz
    for i in [lo:hi] do
      let nd := nodes[i]!
      rep := rep.push nd.rep
      labels := labels.push nd.labels
      labelList := labelList.push nd.labelList
      edges := edges.push nd.out
      loops := loops.push nd.loops
    out := out.push { rep, labels, labelList, out := edges, loops }
    lo := hi
  return out.toList

end Sabrina.OWL2.SatGraph.Coupled
