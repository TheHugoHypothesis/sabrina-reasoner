import Sabrina.Procedures.Classification.SaturationClassifier
import Sabrina.Engines.Coupled.Search
import Sabrina.Engines.Coupled.Params
import Sabrina.Observability.Trace
import Sabrina.Engines.Tableau.SROIQD.Termination.WiderDataReduction

/-! # Certified classifier coupling global saturation with tableau search

    Combines certified global saturation (`runWithABox` + `certifyCoreProblem` + `certifySatClosed`)
    with certified local models (`checkLocalModel`), certified refutations
    (`checkIntRefuteRoot`), and the parallel saturation-coupled tableau search (`solveCoupled` + `warmCoupledCache`):

    1. Absorb, normalize, intern into `CoreTBox p` (including positive & negative class literals
       and `.max` filler duals).
    2. Run global saturation `runWithABox` once.
       - If ABox-inconsistent, return `consistent := false` immediately.
       - If all named classes are certified non-critical or clashed (with an active node),
         return the complete hierarchy with zero tableau work.
    3. Otherwise build and certify `LocalCertCtx` once, build read-only `CoupledSearchCtx`,
       warm `CoupledSubGraphCache` on directly critical nodes, and solve all critical classes in
       parallel (`Task.spawn` over chunks) with bulk non-subsumption harvesting.
    4. Merge certified answers deterministically in `namedClasses` order.

    Headline theorems (zero `sorry`, strictly standard axioms):
    - `classifyCoupled_sound_complete`: end-to-end soundness and completeness under `datatypeMap`.
    - `classifyCoupled_workers_eq`: output is independent of `numWorkers`.
-/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.RoleAbsorption
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification
open Sabrina.OWL2.SatGraph.Coupled
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery
open Sabrina.OWL2.SROIQD.Termination.WiderData

/-! ### 1. Local Parallel Map & Helpers -/

private def coupledSpawnChunks {α β : Type} (chunk : Nat) (f : α → β) :
    Nat → List α → List (Task (List β))
  | 0, xs => [Task.pure (xs.map f)]
  | _ + 1, [] => []
  | workers + 1, x :: xs =>
    let (front, rest) := (x :: xs).splitAt chunk
    Task.spawn (fun () => front.map f) :: coupledSpawnChunks chunk f workers rest

private theorem coupledSpawnChunks_get {α β : Type} (chunk : Nat) (f : α → β)
    (workers : Nat) (xs : List α) :
    (coupledSpawnChunks chunk f workers xs).flatMap Task.get = xs.map f := by
  induction workers generalizing xs with
  | zero => simp [coupledSpawnChunks]
  | succ workers ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [coupledSpawnChunks, List.splitAt_eq, List.flatMap_cons, Task.spawn, ih]
      rw [← List.map_append, List.take_append_drop]

/-- Dynamic work-stealing parallel map: splits `xs` into fine-grained batches (~64× `workers` tasks)
    so Lean's work-stealing thread pool balances uneven critical classes dynamically while avoiding
    per-item task overhead on trivial classes. Kernel-proved equal to `xs.map f`. -/
private def coupledMapParallel {α β : Type} (workers : Nat) (f : α → β) (xs : List α) (tpw : Nat := 64) : List β :=
  if workers ≤ 1 || xs.length ≤ 1 then xs.map f
  else
    let targetTasks := min (workers * tpw) xs.length
    let chunk := max 1 ((xs.length + targetTasks - 1) / targetTasks)
    (coupledSpawnChunks chunk f targetTasks xs).flatMap Task.get

private theorem coupledMapParallel_eq {α β : Type} (workers : Nat) (f : α → β) (xs : List α) (tpw : Nat) :
    coupledMapParallel workers f xs tpw = xs.map f := by
  unfold coupledMapParallel
  split
  · rfl
  · apply coupledSpawnChunks_get

/-- Evaluate `a ()` on its own task while evaluating `b ()`; semantically `(a (), b ())`.
    `@[noinline]` keeps the compiler from floating `b`'s work past `a`'s join. -/
@[noinline] private def coupledPar2 {α β : Type} (a : Unit → α) (b : Unit → β) : α × β :=
  let t := Task.spawn a
  let y := b ()
  (t.get, y)

private theorem coupledPar2_eq {α β : Type} (a : Unit → α) (b : Unit → β) :
    coupledPar2 a b = (a (), b ()) := rfl

private def collectMaxDuals : Concept → List Concept
  | .max _ _ d => d.dual :: collectMaxDuals d
  | .conj a b | .disj a b => collectMaxDuals a ++ collectMaxDuals b
  | .some _ b | .all _ b | .min _ _ b => collectMaxDuals b
  | _ => []

/-- True if a TBox antecedent contains a conjunct outside the positive Horn fragment
    (so it lands in `unsupTBox` and may be refuted via `ConjRefuted.dualPresent`). -/
private def hasUnsupConjunct : Concept → Bool
  | .conj a b => hasUnsupConjunct a || hasUnsupConjunct b
  | .max _ _ _ | .min (_ + 2) _ _ | .min 0 _ _ | .all _ _
  | .lit _ false | .self _ false | .nom _ false => true
  | _ => false

/-- Collect duals of all top-level conjuncts in an unsupported TBox antecedent so
    `ConjRefuted.dualPresent` can refute any conjunct (`.some`, `.max`, `.all`, `.lit`, etc.). -/
private def collectUnsupAnteDuals : Concept → List Concept
  | .conj a b => collectUnsupAnteDuals a ++ collectUnsupAnteDuals b
  | c => c.dual :: collectMaxDuals c.dual

def coupledCoreSeeds (p : Problem) (namedClasses : List IRI) (abox : ABoxSeeds) :
    List Concept :=
  .top ::
  namedClasses.map (fun a => .lit a true) ++
  namedClasses.map (fun a => .lit a false) ++
  abox.concepts ++
  p.tbox.flatMap (fun q =>
    collectMaxDuals q.sub ++ collectMaxDuals q.sup ++
    if hasUnsupConjunct q.sub then collectUnsupAnteDuals q.sub else [])

private def coupledBuildSigSet (namedClasses : List IRI) : Std.HashSet IRI :=
  namedClasses.foldl (fun s c => s.insert c) {}

private theorem mem_coupledBuildSigSet_aux (xs : List IRI) (s : Std.HashSet IRI) (b : IRI) :
    b ∈ xs.foldl (fun acc c => acc.insert c) s ↔ b ∈ s ∨ b ∈ xs := by
  induction xs generalizing s with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((rfl | h) | h)
      · exact .inr (.inl rfl)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | rfl | h)
      · exact .inl (.inr h)
      · exact .inl (.inl rfl)
      · exact .inr h

private theorem mem_coupledBuildSigSet (namedClasses : List IRI) (b : IRI) :
    b ∈ coupledBuildSigSet namedClasses ↔ b ∈ namedClasses := by
  unfold coupledBuildSigSet
  rw [mem_coupledBuildSigSet_aux]
  simp

def coupledClassStatusAt (c : CoreTBox p) (res : Result) (a : IRI) :
    Option (Nat × Nat × Bool × Bool) :=
  match c.table.lookup (.lit a true) with
  | none => none
  | some idx =>
    match res.state.nodeOf[idx]? with
    | none => none
    | some v =>
      if v < res.state.rep.size then
        some (idx, v, res.state.clashed.getD v false, res.critical.getD v false)
      else none

private def coupledClassStatusAtBase (c : CoreTBox p) (res : Result)
    (stBase : State) (critBase : Array Bool) (a : IRI) :
    Option (Nat × Nat × Bool × Bool) :=
  match c.table.lookup (.lit a true) with
  | none => none
  | some idx =>
    match res.state.nodeOf[idx]? with
    | none => none
    | some v =>
      if v < res.state.rep.size then
        let cl := res.state.clashed.getD v false
        let cr := res.critical.getD v false ||
          !(decide (v < stBase.rep.size) && !critBase.getD v false &&
            !stBase.clashed.getD v false && stBase.rep.getD v 0 == idx)
        some (idx, v, cl, cr)
      else none

private def coupledHasActiveNodeState (st : State) (crit : Array Bool) : Bool :=
  (List.range st.rep.size).any fun v =>
    !st.clashed.getD v false && !crit.getD v false

private def coupledHasActiveNode (res : Result) : Bool :=
  coupledHasActiveNodeState res.state res.critical

private def coupledBuildHierarchy (namedClasses : List IRI)
    (isUnsat : IRI → Bool) (subsOf : IRI → Array IRI) (numWorkers : Nat := 8) : ClassHierarchy :=
  let unsat := namedClasses.filter isUnsat
  let subs := namedClasses.flatMap fun a =>
    if isUnsat a then namedClasses.map (a, ·)
    else (subsOf a).toList.map (a, ·)
  let (eqGroups, dpList) := Id.run do
    let unsatSet : Std.HashSet IRI := unsat.foldl (fun s c => s.insert c) {}
    let satClasses := namedClasses.filter fun c => !unsatSet.contains c
    let satArr : Array IRI := satClasses.toArray
    let nSat := satArr.size
    let mut iriToId : Std.HashMap IRI Nat := {}
    for i in [0:nSat] do
      let c := satArr[i]!
      if !iriToId.contains c then
        iriToId := iriToId.insert c i
    let satIdList := List.range nSat
    -- Build dense integer subsumer arrays & hash sets in parallel
    let supsPairs : Array (Array Nat × Std.HashSet Nat) :=
      (coupledMapParallel numWorkers (fun i => Id.run do
        let c := satArr[i]!
        let mut s : Std.HashSet Nat := ({} : Std.HashSet Nat).insert i
        let mut arr : Array Nat := #[i]
        for b in subsOf c do
          if let some j := iriToId[b]? then
            if !s.contains j then
              s := s.insert j
              arr := arr.push j
        return (arr, s)) satIdList).toArray
    -- Equivalence classes over integer IDs
    let mut seenEq : Array Bool := Array.replicate nSat false
    let mut eqs : Array (List IRI) := #[]
    for i in [0:nSat] do
      if !seenEq[i]! then
        let (arrI, _) := supsPairs[i]!
        let mut grpIds : Array Nat := #[]
        let mut hasI := false
        for j in arrI do
          if (supsPairs[j]!.2).contains i then
            grpIds := grpIds.push j
            if j == i then hasI := true
        if !hasI then grpIds := #[i] ++ grpIds
        let mut grpIRIs : Array IRI := Array.mkEmpty grpIds.size
        for j in grpIds do
          seenEq := seenEq.set! j true
          grpIRIs := grpIRIs.push satArr[j]!
        eqs := eqs.push grpIRIs.toList
    -- Direct parents (transitive reduction) in parallel over integer IDs
    let dps : List (IRI × List IRI) :=
      coupledMapParallel numWorkers (fun i => Id.run do
        let (arrI, _) := supsPairs[i]!
        let mut strictSups : Array Nat := #[]
        for p in arrI do
          if p != i && !(supsPairs[p]!.2).contains i then
            strictSups := strictSups.push p
        let mut direct : Array IRI := #[]
        for p in strictSups do
          let mut hasMid := false
          for mid in strictSups do
            if mid != p && (supsPairs[mid]!.2).contains p && !(supsPairs[p]!.2).contains mid then
              hasMid := true; break
          if !hasMid then
            direct := direct.push satArr[p]!
        let parents := if direct.isEmpty then [thing] else direct.toList
        return (satArr[i]!, parents)) satIdList
    return (eqs.toList, dps)
  {
    consistent := true
    classes := namedClasses
    unsatisfiable := unsat
    subsumptions := subs
    equivalences := eqGroups
    directParents := dpList
  }

/-! ### 2. Per-Class Certified Evidence (`CoupledClassCert`) & Verification -/

private instance : Inhabited LocalGraph :=
  ⟨{ rep := #[], labels := #[], labelList := #[], out := #[], loops := #[] }⟩

/-- Certified resolution of a single named class `a` in `classifyCoupled`.
    `sharedRefs` indexes `(modelIdx, nodeIdx)` pairs into pre-certified multi-root `sharedModels`,
    while `models` holds per-class local models certified against `(stSat, critSat, ctxSat)`. -/
inductive CoupledClassCert where
  | clashedSat
  | nonCritSat (idx : Nat) (subs : Array IRI)
  | critUnsat (idxA : Nat) (pf : IntRefute)
  | critSat (idxA : Nat) (satSubs : Array IRI)
      (sharedRefs : Array (Nat × Nat))
      (models : Array LocalGraph)
      (extraSubs : Array (IRI × Nat × IntRefute))

/-- Extract all certified subsumers of a class from its `CoupledClassCert`. -/
private def CoupledClassCert.allSubs : CoupledClassCert → Array IRI
  | .clashedSat => #[]
  | .nonCritSat _ subs => subs
  | .critUnsat _ _ => #[]
  | .critSat _ satSubs _ _ extraSubs =>
    extraSubs.foldl (init := satSubs) fun acc e => acc.push e.1

private def CoupledClassCert.isUnsat : CoupledClassCert → Bool
  | .clashedSat | .critUnsat _ _ => true
  | .nonCritSat _ _ | .critSat _ _ _ _ _ => false

/-- Check a single `CoupledClassCert` for class `a` against the certified saturation context
    `(stBase, critBase)` (for SAT models / non-critical completeness), original `res` (for
    clashed / subsumers / UNSAT refutations), pre-verified `sharedModels`, and per-class SAT
    context `(stSat, critSat, ctxSat)`. -/
private def verifyClassCert (c : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool)
    (sharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (sig : Std.HashSet IRI) (a : IRI) : CoupledClassCert → Bool
  | .clashedSat =>
    match coupledClassStatusAt c res a with
    | some (_, _, clashed, _) => clashed
    | none => false
  | .nonCritSat idx subs =>
    match coupledClassStatusAtBase c res stBase critBase a with
    | some (idx', _, clashed, crit) =>
      idx == idx' && !clashed && !crit && subs == subsumers c res sig idx
    | none => false
  | .critUnsat idxA pf =>
    c.table.lookup (.lit a true) == some idxA &&
    checkIntRefuteRoot c ix res.state #[idxA] pf
  | .critSat idxA satSubs sharedRefs models extraSubs =>
    c.table.lookup (.lit a true) == some idxA &&
    satSubs == subsumers c res sig idxA &&
    let refsOk := sharedRefs.all fun ref =>
      match sharedModels[ref.1]? with
      | some g => decide (ref.2 < g.rep.size) && (g.labels.getD ref.2 {}).contains idxA
      | none => false
    let modsOk := models.all fun g =>
      (g.labels.getD 0 {}).contains idxA &&
      checkLocalModel c ix stSat critSat ctxSat g
    let extraOk := extraSubs.all fun e =>
      sig.contains e.1 &&
      c.table.lookup (.lit e.1 false) == some e.2.1 &&
      checkIntRefuteRoot c ix res.state #[idxA, e.2.1] e.2.2
    let firstWitness? : Option (LocalGraph × Nat) :=
      match sharedRefs[0]? with
      | some ref =>
        match sharedModels[ref.1]? with
        | some g => some (g, ref.2)
        | none => none
      | none =>
        match models[0]? with
        | some g0 => some (g0, 0)
        | none => none
    match firstWitness? with
    | none => false
    | some (g0, u0) =>
      refsOk && modsOk && extraOk &&
      let knownSet : Std.HashSet IRI :=
        extraSubs.foldl (init := satSubs.foldl (fun s b => s.insert b) {}) fun acc e => acc.insert e.1
      (g0.labelList.getD u0 #[]).all fun j =>
        match c.concept j with
        | .lit b true =>
          !sig.contains b ||
          knownSet.contains b ||
          sharedRefs.any (fun ref =>
            match sharedModels[ref.1]? with
            | some g => !(g.labels.getD ref.2 {}).contains j
            | none => false) ||
          models.any (fun g => !(g.labels.getD 0 {}).contains j)
        | _ => true

/-- Build per-shared-model concept-ID → local-node index for O(1) class lookup. -/
private def buildSharedModelIndex (sharedModels : Array LocalGraph) :
    Array (Std.HashMap Nat Nat) := Id.run do
  let mut idxs : Array (Std.HashMap Nat Nat) := Array.mkEmpty sharedModels.size
  for g in sharedModels do
    let mut m : Std.HashMap Nat Nat := {}
    -- Primary pass: map each node's representative concept to that node
    for u in [0:g.rep.size] do
      let k := g.rep[u]!
      if !m.contains k then m := m.insert k u
    -- Secondary pass (for nodes whose rep was overwritten by a nominal override):
    -- map any concept in `g.labelList[u]` not yet indexed
    if !g.nomOverrides.isEmpty then
      for u in [0:g.rep.size] do
        for k in g.labelList.getD u #[] do
          if !m.contains k then m := m.insert k u
    idxs := idxs.push m
  return idxs

/-- `buildCoupledSearchCtx` with the local-node cap of `params`. -/
private def coupledSearchCtxP (params : CoupledParams) (core : CoreTBox p) (ix : CoreTBox.Index) (st : State)
    (crit : Array Bool) (ctx : LocalCertCtx) (origN : Option Nat := none)
    (origOf : Option (Std.HashMap Nat Nat) := none) : CoupledSearchCtx :=
  { buildCoupledSearchCtx core ix st crit ctx origN origOf with maxLocalNodes := params.maxLocalNodes }

/-- Untrusted worker function: resolve one named class `a` into a certified `CoupledClassCert`.
    Harvests O(1) satisfiability and bulk non-subsumptions from `sharedModels` first, and
    only invokes per-class SAT/UNSAT tableau search on any leftover candidates. -/
private def solveOneClassCoupled (c : CoreTBox p) (params : CoupledParams) (res : Result)
    (stBase : State) (critBase : Array Bool)
    (sharedModels : Array LocalGraph) (sharedIdx : Array (Std.HashMap Nat Nat))
    (sctxSat sctxUnsat : CoupledSearchCtx)
    (cache : CoupledSubGraphCache) (sig : Std.HashSet IRI) (a : IRI) : Option CoupledClassCert := Id.run do
  match coupledClassStatusAtBase c res stBase critBase a with
  | some (_, _, true, _) =>
    return some .clashedSat
  | some (idx, _, false, false) =>
    return some (.nonCritSat idx (subsumers c res sig idx))
  | _ =>
    let some idxA := c.table.lookup (.lit a true) | return none
    let satSubs := subsumers c res sig idxA
    -- Phase 1: Check `sharedModels` in O(k) before running per-class search!
    let mut sharedRefs : Array (Nat × Nat) := #[]
    for mi in [0:sharedModels.size] do
      if let some u := (sharedIdx[mi]!)[idxA]? then
        if u < sharedModels[mi]!.rep.size && (sharedModels[mi]!.labels.getD u {}).contains idxA then
          sharedRefs := sharedRefs.push (mi, u)
    let mut models : Array LocalGraph := #[]
    let (g0, u0) ← match sharedRefs[0]? with
      | some (mi, u) => pure (sharedModels[mi]!, u)
      | none =>
        match searchSatCoupled c sctxSat #[idxA] cache params.satBudget params.satLevels with
        | .sat g =>
          models := models.push g
          pure (g, 0)
        | _ =>
          match proveUnsatCoupled c sctxUnsat #[idxA] params.unsatBudget with
          | some pf => return some (.critUnsat idxA pf)
          | none => return none
    -- Harvest leftover candidates from `(g0, u0)` that are NOT already refuted by `sharedRefs`!
    let mut knownSet : Std.HashSet IRI := satSubs.foldl (fun s b => s.insert b) {}
    let mut remaining : Array (IRI × Nat) := #[]
    let mut seenRem : Std.HashSet IRI := {}
    for j in g0.labelList.getD u0 #[] do
      if let .lit b true := c.table.nodes.getD j .top then
        if sig.contains b && !knownSet.contains b && !seenRem.contains b then
          seenRem := seenRem.insert b
          let refutedByShared := sharedRefs.any fun (mi, u) =>
            !(sharedModels[mi]!.labels.getD u {}).contains j
          if !refutedByShared then
            remaining := remaining.push (b, j)
    -- Phase 2a: one joint search `A ⊓ ¬B₁ ⊓ … ⊓ ¬Bₖ` usually refutes every leftover candidate
    -- at once (non-subsumptions dominate); otherwise fall back to the per-candidate loop.
    let open_ := remaining.filter fun bj => !models.any (fun g => !(g.labels.getD 0 {}).contains bj.2)
    if open_.size ≥ 2 then
      let negs := open_.filterMap fun bj => c.table.lookup (.lit bj.1 false)
      if negs.size == open_.size then
        if let .sat g := searchSatCoupled c sctxSat (#[idxA] ++ negs) cache params.satBudget params.satLevels then
          models := models.push g
    -- Phase 2: Resolve leftover candidates (usually 0!)
    let mut extraSubs : Array (IRI × Nat × IntRefute) := #[]
    let mut idxRem := 0
    while idxRem < remaining.size do
      let (b, idxB) := remaining[idxRem]!
      idxRem := idxRem + 1
      if models.any (fun g => !(g.labels.getD 0 {}).contains idxB) then
        continue
      let some idxNotB := c.table.lookup (.lit b false) | return none
      match searchSatCoupled c sctxSat #[idxA, idxNotB] cache params.satBudget params.satLevels with
      | .sat g' =>
        models := models.push g'
      | _ =>
        match proveUnsatCoupled c sctxUnsat #[idxA, idxNotB] params.unsatBudget with
        | some pf =>
          extraSubs := extraSubs.push (b, idxNotB, pf)
          knownSet := knownSet.insert b
        | none => return none
    return some (.critSat idxA satSubs sharedRefs models extraSubs)

/-- Worker wrapper: solve class `a` and immediately check its certificate via `verifyClassCert`
    so verification runs in parallel across all workers with zero main-thread re-checking. -/
private def coupledSolveAndVerify (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool)
    (sharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (sig : Std.HashSet IRI) (solveFn : IRI → Option CoupledClassCert)
    (a : IRI) : Option CoupledClassCert :=
  match solveFn a with
  | some cert =>
    if verifyClassCert core ix res stBase critBase sharedModels stSat critSat ctxSat sig a cert then some cert else none
  | none => none

/-- Check that every class has a verified certificate, check consistency, and build the
    deterministic `ClassHierarchy` from `certsList`. -/
private def coupledFinalize (stBase : State) (critBase : Array Bool) (namedClasses : List IRI)
    (certsList : List (IRI × Option CoupledClassCert)) (numWorkers : Nat := 8) : Option ClassHierarchy :=
  let allOk := certsList.all fun ac => ac.2.isSome
  if !allOk then none
  else
    let consistentOk :=
      coupledHasActiveNodeState stBase critBase ||
      certsList.any fun ac =>
        match ac.2 with
        | some (.critSat _ _ _ _ _) => true
        | _ => false
    if !consistentOk then none
    else
      let certMap : Std.HashMap IRI CoupledClassCert :=
        certsList.foldl (init := {}) fun m ac =>
          match ac.2 with
          | some cert => m.insert ac.1 cert
          | none => m
      let isUnsat := fun a =>
        match certMap[a]? with
        | some cert => cert.isUnsat
        | none => false
      let subsOf := fun a =>
        match certMap[a]? with
        | some cert => cert.allSubs
        | none => #[]
      some (coupledBuildHierarchy namedClasses isUnsat subsOf numWorkers)

/-- Build & check 2 complementary shared multi-root completion graphs in parallel. Two
    complementary disjunct seeds already refute all disjuncts of any union. Needs no
    certification of `ctxBase` to run, so callers may overlap it with that certification. -/
private def coupledSharedRaw (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx) (numWorkers : Nat)
    (params : CoupledParams) : List (Option LocalGraph) :=
  let sctxBase := coupledSearchCtxP params core ix stBase critBase ctxBase
    (some res.state.rep.size) (some res.state.nodeOf)
  coupledMapParallel numWorkers (fun seed =>
    match buildSharedLocalModel core sctxBase seed with
    | some g => if checkLocalModel core ix stBase critBase ctxBase g false then some g else none
    | none => none) params.sharedSeeds params.tasksPerWorker

/-- Run the Coupled shared-model + parallel per-class tableau pipeline against a certified base
    saturation state `(stBase, critBase, ctxBase)`, with `sharedRaw = coupledSharedRaw …`. -/
private def coupledSolveWithBase (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (numWorkers : Nat) (params : CoupledParams) (namedClasses : List IRI) (sig : Std.HashSet IRI)
    (sharedRaw : List (Option LocalGraph))
    (ctxOrig? : Option LocalCertCtx := none) :
    Option ClassHierarchy :=
  let sctxBase := coupledSearchCtxP params core ix stBase critBase ctxBase
    (some res.state.rep.size) (some res.state.nodeOf)
  let sctxUnsat := match ctxOrig? with
    | some ctxOrig => coupledSearchCtxP params core ix res.state res.critical ctxOrig
    | none =>
      let ctxUnsat := buildLocalCertCtx core ix res.state res.critical
      coupledSearchCtxP params core ix res.state res.critical ctxUnsat
  let sharedModels : Array LocalGraph :=
    (sharedRaw.filterMap id).toArray
  let sharedIdx := buildSharedModelIndex sharedModels
  -- Optionally stack `sharedModels[0]` onto `(stBase, critBase)` so any leftover Phase 1 /
  -- Phase 2 queries can graft onto all resolved critical nodes in O(1). The stacked context is
  -- certified on its own task while the per-class phase runs against it.
  let stackPre? : Option (State × Array Bool × LocalCertCtx) :=
    match sharedModels[0]? with
    | some gBase =>
      if gBase.rep.size ≥ 1 && gBase.nomOverrides.isEmpty then
        let (st1, crit1) := graftStateWithNodeOf stBase critBase gBase
        some (st1, crit1, buildLocalCertCtx core ix st1 crit1)
      else none
    | none => none
  let baseRun : Unit → Option ClassHierarchy := fun _ =>
    let cache := warmCoupledCache core sctxBase params.warmCacheNodes (fun v => sharedIdx.any (·.contains (stBase.rep.getD v 0)))
    let certsList : List (IRI × Option CoupledClassCert) :=
      coupledMapParallel numWorkers
        (fun a => (a, coupledSolveAndVerify core ix res stBase critBase sharedModels stBase critBase ctxBase sig
          (solveOneClassCoupled core params res stBase critBase sharedModels sharedIdx sctxBase sctxUnsat cache sig) a))
        namedClasses params.tasksPerWorker
    coupledFinalize stBase critBase namedClasses certsList numWorkers
  match stackPre? with
  | some (stSat, critSat, ctxSat) =>
    let (okSat, certsList) := coupledPar2 (fun _ => certLocalCertCtx core ix stSat critSat ctxSat) fun _ =>
      let sctxSat := coupledSearchCtxP params core ix stSat critSat ctxSat
        (some res.state.rep.size) (some res.state.nodeOf)
      let cache := warmCoupledCache core sctxSat params.warmCacheNodes (fun v => sharedIdx.any (·.contains (stSat.rep.getD v 0)))
      (coupledMapParallel numWorkers
        (fun a => (a, coupledSolveAndVerify core ix res stBase critBase sharedModels stSat critSat ctxSat sig
          (solveOneClassCoupled core params res stBase critBase sharedModels sharedIdx sctxSat sctxUnsat cache sig) a))
        namedClasses params.tasksPerWorker : List (IRI × Option CoupledClassCert))
    if okSat then coupledFinalize stBase critBase namedClasses certsList numWorkers
    else baseRun ()
  | none => baseRun ()

/-- Attempt to refute a critical named individual via `proveUnsatCoupled`, producing a kernel-checkable
    inconsistency certificate `(iri, jInd, pf)`. -/
private def coupledTryABoxRefute (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (abox : ABoxSeeds) (params : CoupledParams) : Option (IRI × Nat × IntRefute) := Id.run do
  let ctx0 := buildLocalCertCtx core ix res.state res.critical
  let sctx0 := coupledSearchCtxP params core ix res.state res.critical ctx0
  let mut tried := 0
  for ind in abox.individuals do
    if tried ≥ params.aboxRefuteTries then break
    if let .named iri := ind then
      if let some jInd := core.table.lookup (.nom (.named iri) true) then
        let isCrit := match res.state.nodeOf[jInd]? with
          | some v => res.critical.getD v false
          | none => true
        if isCrit then
          tried := tried + 1
          if let some pf := proveUnsatCoupled core sctx0 #[jInd] params.aboxRefuteBudget then
            if checkIntRefuteRoot core ix res.state #[jInd] pf then
              return some (iri, jInd, pf)
  return none

/-- Graft an ABox local model onto `(res.state, res.critical)` and certify the whole state. -/
private def coupledCertifyABoxGraft (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (g : LocalGraph) : Option (State × Array Bool × LocalCertCtx) :=
  let (st1, crit1) := graftStateWithNodeOf res.state res.critical g
  let ctx1 := buildLocalCertCtx core ix st1 crit1
  if certLocalCertCtx core ix st1 crit1 ctx1 then some (st1, crit1, ctx1) else none

/-- A certified base `(st1, crit1, ctx1)` covering the critical ABox individuals: a stacked
    critical-nominal shared local model, else a critical-ABox tableau model
    (`buildCritABoxModel`). -/
private def coupledCritABoxBase (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (numWorkers : Nat) (params : CoupledParams) : Option (State × Array Bool × LocalCertCtx) :=
  if res.state.labels.size == res.state.rep.size &&
     res.state.labelList.size == res.state.rep.size then
    let ctx0 := buildLocalCertCtx core ix res.state res.critical
    let sctx0 := coupledSearchCtxP params core ix res.state res.critical ctx0
    let cands := coupledMapParallel numWorkers (fun seed =>
      (buildSharedLocalModel core sctx0 seed true).bind (coupledCertifyABoxGraft core ix res))
      params.critABoxSeeds params.tasksPerWorker
    match cands.findSome? id with
    | some b => some b
    | none => (buildCritABoxModel core sctx0 params.critABoxBudget).bind (coupledCertifyABoxGraft core ix res)
  else none

/-- Try to build a certified base `(st1, crit1, ctx1)` covering critical ABox individuals
    (`coupledCritABoxBase`), else refute the ABox. -/
private def coupledResolveCritABox (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (abox : ABoxSeeds) (numWorkers : Nat) (params : CoupledParams) (namedClasses : List IRI)
    (sig : Std.HashSet IRI) : Option ClassHierarchy :=
  match coupledCritABoxBase core ix res numWorkers params with
  | some (st1, crit1, ctx1) =>
    coupledSolveWithBase core ix res st1 crit1 ctx1 numWorkers params namedClasses sig
      (coupledSharedRaw core ix res st1 crit1 ctx1 numWorkers params)
  | none =>
    match coupledTryABoxRefute core ix res abox params with
    | some (iri, jInd, pf) =>
      if core.table.lookup (.nom (.named iri) true) == some jInd &&
         checkIntRefuteRoot core ix res.state #[jInd] pf then
        some {
          consistent := false
          classes := namedClasses
          unsatisfiable := namedClasses
          subsumptions := []
          equivalences := []
          directParents := []
        }
      else none
    | none => none

/-- Encode wider OWL 2 datatypes (e.g. `xsd:decimal`, `xsd:dateTime`, `xsd:float`) into
    SROIQD integer-interval ranges when `p` has non-SROIQD data ranges (in property ranges or
    in class expressions). Zero-cost no-op when all data ranges in `p` are already SROIQD. -/
def coupledNormalizeData (p : Problem) : Problem :=
  if p.dataRanges.all (fun rd => rd.2.isSROIQD) && p.allDataRanges.all (·.isSROIQD) then p
  else match encodeWiderData p with
    | some q => q
    | none => p

/-- Certified parallel Coupled classifier (`classifyCoupled`):
    - Returns `some h` with kernel-checked soundness & completeness (`classifyCoupled_sound_complete`)
      when every class in `namedClasses` is settled via saturation + Coupled local models / UNSAT proofs.
    - Handles critical ABox individuals by stacking a certified ABox local model (or certifying
      ABox inconsistency via `checkIntRefuteRoot`).
    - Returns `none` cleanly if any class or consistency check cannot be certified (caller falls back). -/
def classifyCoupled (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat := 8)
    (params : CoupledParams := {}) : Option ClassHierarchy :=
  if !namedClasses.all (fun c => isCoreClassIRI c && !usesAbsorbPrefix c) then none
  else
    let absorbed := absorbOntology o
    match normalizeWithDefs absorbed with
    | none => none
    | some (_, p0) =>
      if problemUsesOwlReal p0 then none
      else
        let p := coupledNormalizeData p0
        let abox := aboxSeeds p
        let core := CoreTBox.build p (coupledCoreSeeds p namedClasses abox)
        let (_, res, aboxStatus) := runWithABox core namedClasses abox
        if aboxStatus.inconsistent then
          some {
            consistent := false
            classes := namedClasses
            unsatisfiable := namedClasses
            subsumptions := []
            equivalences := []
            directParents := []
          }
        else if !certifyCoreProblem core then
          none
        else
          let sig := coupledBuildSigSet namedClasses
          let ix := core.index
          -- Fast path: if all classes are already clashed or non-critical in saturation,
          -- certify `SatClosed` directly without building `LocalCertCtx` / `CoupledSearchCtx`!
          let allSatDecided := namedClasses.all fun a =>
            match coupledClassStatusAt core res a with
            | some (_, _, clashed, crit) => clashed || !crit
            | none => false
          if allSatDecided then
            if certifySatClosed core res.state res.critical && coupledHasActiveNode res then
              let isUnsat := fun a =>
                match coupledClassStatusAt core res a with
                | some (_, _, clashed, _) => clashed
                | none => false
              let subsOf := fun a =>
                match coupledClassStatusAt core res a with
                | some (idx, _, _, _) => subsumers core res sig idx
                | none => #[]
              some (coupledBuildHierarchy namedClasses isUnsat subsOf numWorkers)
            else
              coupledResolveCritABox core ix res abox numWorkers params namedClasses sig
          else
            let ctx := buildLocalCertCtx core ix res.state res.critical
            -- Certify the base context on its own task while the shared models are built.
            let (ctxOk, sharedRaw) := coupledPar2 (fun _ => certLocalCertCtx core ix res.state res.critical ctx)
              (fun _ => coupledSharedRaw core ix res res.state res.critical ctx numWorkers params)
            if ctxOk then
              coupledSolveWithBase core ix res res.state res.critical ctx numWorkers params namedClasses sig sharedRaw (some ctx)
            else
              coupledResolveCritABox core ix res abox numWorkers params namedClasses sig

/-- `classifyCoupled` with structured trace events (`Observability`) at every stage: absorb, normalize,
    core build, saturation, core and closure certification, critical-ABox resolution, context
    certification, shared models and the per-class phase. Definitionally equal to `classifyCoupled`
    (`classifyCoupledTraced_eq`, proved by `rfl`), so every theorem about `classifyCoupled` holds for it. -/
def classifyCoupledTraced (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat := 8)
    (params : CoupledParams := {}) : Option ClassHierarchy :=
  if !namedClasses.all (fun c => isCoreClassIRI c && !usesAbsorbPrefix c) then none
  else
    let absorbed := Observability.timed "coupled.absorb" fun _ => absorbOntology o
    match Observability.timed "coupled.normalize" fun _ => normalizeWithDefs absorbed with
    | none => none
    | some (_, p0) =>
      if problemUsesOwlReal p0 then none
      else
        let p := coupledNormalizeData p0
        let abox := aboxSeeds p
        let core := Observability.timed "coupled.core_build"
          (fun _ => CoreTBox.build p (coupledCoreSeeds p namedClasses abox))
          (fun c => [("concepts", .nat c.table.nodes.size)])
        let (_, res, aboxStatus) := Observability.timed "coupled.saturate"
          (fun _ => runWithABox core namedClasses abox)
          (fun r => [("nodes", .nat r.2.1.state.rep.size),
                     ("critical", .nat (r.2.1.critical.foldl (fun n b => if b then n + 1 else n) 0)),
                     ("inconsistent", .bool r.2.2.inconsistent)])
        if aboxStatus.inconsistent then
          some {
            consistent := false
            classes := namedClasses
            unsatisfiable := namedClasses
            subsumptions := []
            equivalences := []
            directParents := []
          }
        else if !(Observability.timed "coupled.certify_core" fun _ => certifyCoreProblem core) then
          none
        else
          let sig := coupledBuildSigSet namedClasses
          let ix := core.index
          -- Fast path: if all classes are already clashed or non-critical in saturation,
          -- certify `SatClosed` directly without building `LocalCertCtx` / `CoupledSearchCtx`!
          let allSatDecided := namedClasses.all fun a =>
            match coupledClassStatusAt core res a with
            | some (_, _, clashed, crit) => clashed || !crit
            | none => false
          if Observability.emit "coupled.route" (fun _ => [("all_decided_by_saturation", .bool allSatDecided)])
              fun _ => allSatDecided then
            if (Observability.timed "coupled.certify_closed" fun _ => certifySatClosed core res.state res.critical) &&
                coupledHasActiveNode res then
              let isUnsat := fun a =>
                match coupledClassStatusAt core res a with
                | some (_, _, clashed, _) => clashed
                | none => false
              let subsOf := fun a =>
                match coupledClassStatusAt core res a with
                | some (idx, _, _, _) => subsumers core res sig idx
                | none => #[]
              some (coupledBuildHierarchy namedClasses isUnsat subsOf numWorkers)
            else
              Observability.timed "coupled.crit_abox"
                (fun _ => coupledResolveCritABox core ix res abox numWorkers params namedClasses sig)
                (fun r => [("answered", .bool r.isSome)])
          else
            let ctx := Observability.timed "coupled.build_ctx" fun _ => buildLocalCertCtx core ix res.state res.critical
            -- Certify the base context on its own task while the shared models are built.
            let (ctxOk, sharedRaw) := coupledPar2
              (fun _ => Observability.timed "coupled.certify_ctx"
                (fun _ => certLocalCertCtx core ix res.state res.critical ctx) (fun b => [("ok", .bool b)]))
              (fun _ => Observability.timed "coupled.shared_models"
                (fun _ => coupledSharedRaw core ix res res.state res.critical ctx numWorkers params)
                (fun r => [("built", .nat (r.filterMap id).length)]))
            if ctxOk then
              Observability.timed "coupled.per_class"
                (fun _ => coupledSolveWithBase core ix res res.state res.critical ctx numWorkers params namedClasses
                  sig sharedRaw (some ctx))
                (fun r => [("answered", .bool r.isSome), ("classes", .nat namedClasses.length)])
            else
              Observability.timed "coupled.crit_abox"
                (fun _ => coupledResolveCritABox core ix res abox numWorkers params namedClasses sig)
                (fun r => [("answered", .bool r.isSome)])

set_option maxHeartbeats 4000000 in
theorem classifyCoupledTraced_eq (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat)
    (params : CoupledParams) :
    classifyCoupledTraced o namedClasses numWorkers params = classifyCoupled o namedClasses numWorkers params :=
  rfl

/-! ### 3. Worker-Count Invariance (`classifyCoupled_workers_eq`) -/

/-- `classifyCoupled` produces the exact same result regardless of `numWorkers`. -/
theorem classifyCoupled_workers_eq (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat)
    (params : CoupledParams := {}) :
    classifyCoupled o namedClasses numWorkers params = classifyCoupled o namedClasses 1 params := by
  unfold classifyCoupled coupledResolveCritABox coupledCritABoxBase coupledSolveWithBase coupledSharedRaw coupledFinalize coupledBuildHierarchy
  simp only [coupledMapParallel_eq, coupledPar2_eq]

/-! ### 4. End-to-End Soundness & Completeness (`classifyCoupled_sound_complete`) -/

private theorem not_usesPrefix_of_false {s : IRI} (h : usesAbsorbPrefix s = false) :
    s.startsWith absorbPrefix = false ∧
    s.startsWith subAbsorbPrefix1 = false ∧
    s.startsWith subAbsorbPrefix2 = false ∧
    s.startsWith subAbsorbPrefix3 = false := by
  unfold usesAbsorbPrefix at h
  simp only [Bool.or_eq_false_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem entails_iff_not_sat_ctr {O : Ontology} {qAx wAx : Axiom}
    (hneg : negateQueryAxiom qAx = some wAx) :
    Entails datatypeMap O [qAx] ↔ ¬ Satisfiable datatypeMap (wAx :: O) := by
  rw [counterexample_sat_iff O hneg]
  exact Classical.not_not.symm

private theorem not_prefix_thing_u {pre : String} (hhead : pre.toList.head? = some 'u') :
    ¬ pre.toList <+: thing.toList := by
  intro ⟨t, ht⟩
  cases hpl : pre.toList with
  | nil => rw [hpl] at hhead; cases hhead
  | cons c cs =>
    rw [hpl] at hhead ht
    injection hhead with hc
    subst hc
    have hthing : thing.toList.head? = some 'h' := by decide
    rw [← ht] at hthing
    cases hthing

private theorem coupled_absorbOntology_entails_subClass_iff {o : Ontology} {a b : IRI}
    (ha : usesAbsorbPrefix a = false) (hb : usesAbsorbPrefix b = false) :
    Entails datatypeMap (absorbOntology o) [.subClassOf (.named a) (.named b)] ↔
      Entails datatypeMap o [.subClassOf (.named a) (.named b)] := by
  have hneg : negateQueryAxiom (.subClassOf (.named a) (.named b)) =
      some (existsWitnessAxiom (.intersection (.named a) (.complement (.named b)))) := rfl
  rw [entails_iff_not_sat_ctr hneg, entails_iff_not_sat_ctr hneg]
  apply not_congr
  let wAx := existsWitnessAxiom (.intersection (.named a) (.complement (.named b)))
  have hcons : ∀ O : Ontology, Satisfiable datatypeMap (wAx :: O) ↔ Satisfiable datatypeMap (O ++ [wAx]) := fun O =>
    satisfiable_congr_mem fun ax => by simp [or_comm]
  rw [hcons (absorbOntology o), hcons o]
  obtain ⟨ha0, ha1, ha2, ha3⟩ := not_usesPrefix_of_false ha
  obtain ⟨hb0, hb1, hb2, hb3⟩ := not_usesPrefix_of_false hb
  have hw : ∀ pre : String, pre.toList.head? = some 'u' →
      a.startsWith pre = false → b.startsWith pre = false →
      ∀ ax ∈ [wAx], axiomUsesPrefix pre ax = false := by
    intro pre hhead hpa hpb ax hax
    rw [List.mem_singleton.mp hax]
    simp [wAx, existsWitnessAxiom, axiomUsesPrefix, exprUsesPrefix, hpa, hpb,
      not_prefix_thing_u hhead]
  exact absorbOntology_append_sat_iff o [wAx]
    (hw absorbPrefix (by decide) ha0 hb0)
    (hw subAbsorbPrefix1 (by decide) ha1 hb1)
    (hw subAbsorbPrefix2 (by decide) ha2 hb2)
    (hw subAbsorbPrefix3 (by decide) ha3 hb3)

private theorem coupled_entails_unsat_iff_not_sat_witness (O : Ontology) (a : IRI) :
    Entails datatypeMap O [.subClassOf (.named a) (.named nothing)] ↔
      ¬ Satisfiable datatypeMap (existsWitnessAxiom (.named a) :: O) := by
  have hneg : negateQueryAxiom (.subClassOf (.named a) (.named nothing)) =
      some (existsWitnessAxiom (.intersection (.named a) (.complement (.named nothing)))) := rfl
  rw [entails_iff_not_sat_ctr hneg]
  apply not_congr
  constructor
  · rintro ⟨i, assign, hsat⟩
    refine ⟨i, assign, fun ax hax => ?_⟩
    rcases List.mem_cons.mp hax with rfl | htail
    · intro x hx
      obtain ⟨y, hxy, hy⟩ := hsat _ (List.mem_cons_self ..) x hx
      exact ⟨y, hxy, hy.1⟩
    · exact hsat ax (List.mem_cons_of_mem _ htail)
  · rintro ⟨i, assign, hsat⟩
    refine ⟨i, assign, fun ax hax => ?_⟩
    rcases List.mem_cons.mp hax with rfl | htail
    · intro x hx
      obtain ⟨y, hxy, hy⟩ := hsat _ (List.mem_cons_self ..) x hx
      exact ⟨y, hxy, hy, (i.withAnonymous assign).nothingExt y⟩
    · exact hsat ax (List.mem_cons_of_mem _ htail)

private theorem coupled_absorbOntology_entails_unsat_iff {o : Ontology} {a : IRI}
    (ha : usesAbsorbPrefix a = false) :
    Entails datatypeMap (absorbOntology o) [.subClassOf (.named a) (.named nothing)] ↔
      Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] := by
  rw [coupled_entails_unsat_iff_not_sat_witness, coupled_entails_unsat_iff_not_sat_witness]
  apply not_congr
  let wAx := existsWitnessAxiom (.named a)
  have hcons : ∀ O : Ontology, Satisfiable datatypeMap (wAx :: O) ↔ Satisfiable datatypeMap (O ++ [wAx]) := fun O =>
    satisfiable_congr_mem fun ax => by simp [or_comm]
  rw [hcons (absorbOntology o), hcons o]
  obtain ⟨ha0, ha1, ha2, ha3⟩ := not_usesPrefix_of_false ha
  have hw : ∀ pre : String, pre.toList.head? = some 'u' →
      a.startsWith pre = false →
      ∀ ax ∈ [wAx], axiomUsesPrefix pre ax = false := by
    intro pre hhead hpa ax hax
    rw [List.mem_singleton.mp hax]
    simp [wAx, existsWitnessAxiom, axiomUsesPrefix, exprUsesPrefix, hpa,
      not_prefix_thing_u hhead]
  exact absorbOntology_append_sat_iff o [wAx]
    (hw absorbPrefix (by decide) ha0)
    (hw subAbsorbPrefix1 (by decide) ha1)
    (hw subAbsorbPrefix2 (by decide) ha2)
    (hw subAbsorbPrefix3 (by decide) ha3)

private theorem coupled_problem_sat_iff_models {p : Problem} :
    Satisfiable datatypeMap p.toOntology ↔ ∃ i : Interpretation datatypeMap, p.Models i := by
  constructor
  · rintro ⟨i, assign, hsat⟩
    exact ⟨i.withAnonymous assign, (satisfies_toOntology_iff _ p).mp hsat⟩
  · rintro ⟨i, hm⟩
    exact ⟨i, satisfies_models ((satisfies_toOntology_iff i p).mpr hm)⟩

private theorem coupled_coreClassIRI_beq_false {a : IRI} (ha : isCoreClassIRI a = true) :
    (a == thing) = false ∧ (a == nothing) = false := by
  unfold isCoreClassIRI at ha
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
  exact ⟨beq_false_of_ne ha.1, beq_false_of_ne ha.2⟩

private theorem coupled_normalizeWithDefs_entails_subClass_iff {o : Ontology} {defs : DatatypeDefs}
    {p : Problem} (hnorm : normalizeWithDefs o = some (defs, p))
    {a b : IRI} (ha : isCoreClassIRI a = true) (hb : isCoreClassIRI b = true) :
    Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
      ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x := by
  obtain ⟨haT, haN⟩ := coupled_coreClassIRI_beq_false ha
  obtain ⟨hbT, hbN⟩ := coupled_coreClassIRI_beq_false hb
  have hq : queryToInclusions defs (.subClassOf (.named a) (.named b)) =
      some [⟨.lit a true, .lit b true⟩] := by
    simp [queryToInclusions, unfoldAxiom, unfoldClassExpr, rawQueryToInclusions,
      normClassExpr, haT, haN, hbT, hbN]
  have hnoAnon : ∀ q ∈ ([⟨.lit a true, .lit b true⟩] : List Inclusion),
      q.sub.hasNoAnon = true ∧ q.sup.hasNoAnon = true := by
    intro q hqm; rw [List.mem_singleton.mp hqm]; exact ⟨rfl, rfl⟩
  have hEnt := (query_entails_iff_inclusions hnorm hq hnoAnon).1
  rw [hEnt]
  simp only [List.mem_singleton, forall_eq, Concept.toClassExpr]
  constructor
  · intro h i hm x hx
    obtain ⟨_, hsat⟩ := h i (satisfies_models ((satisfies_toOntology_iff i p).mpr hm))
    exact hsat _ (List.mem_singleton_self _) x hx
  · intro h i ⟨assign, hsat⟩
    refine ⟨assign, fun ax hax => ?_⟩
    rw [List.mem_singleton.mp hax]
    exact h (i.withAnonymous assign) ((satisfies_toOntology_iff _ p).mp hsat)

private theorem coupled_normalizeWithDefs_entails_unsat_iff {o : Ontology} {defs : DatatypeDefs}
    {p : Problem} (hnorm : normalizeWithDefs o = some (defs, p))
    {a : IRI} (ha : isCoreClassIRI a = true) :
    Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] ↔
      ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x := by
  obtain ⟨haT, haN⟩ := coupled_coreClassIRI_beq_false ha
  have hnT : (nothing == thing) = false := by decide
  have hq : queryToInclusions defs (.subClassOf (.named a) (.named nothing)) =
      some [⟨.lit a true, .bottom⟩] := by
    simp [queryToInclusions, unfoldAxiom, unfoldClassExpr, rawQueryToInclusions,
      normClassExpr, haT, haN, hnT]
  have hnoAnon : ∀ q ∈ ([⟨.lit a true, .bottom⟩] : List Inclusion),
      q.sub.hasNoAnon = true ∧ q.sup.hasNoAnon = true := by
    intro q hqm; rw [List.mem_singleton.mp hqm]; exact ⟨rfl, rfl⟩
  have hEnt := (query_entails_iff_inclusions hnorm hq hnoAnon).1
  rw [hEnt]
  simp only [List.mem_singleton, forall_eq, Concept.toClassExpr]
  constructor
  · intro h i hm x hx
    obtain ⟨_, hsat⟩ := h i (satisfies_models ((satisfies_toOntology_iff i p).mpr hm))
    have hbot := hsat _ (List.mem_singleton_self _) x hx
    exact i.nothingExt x hbot
  · intro h i ⟨assign, hsat⟩
    refine ⟨assign, fun ax hax => ?_⟩
    rw [List.mem_singleton.mp hax]
    intro x hx
    exact False.elim (h (i.withAnonymous assign) ((satisfies_toOntology_iff _ p).mp hsat) x hx)

private theorem certLocalCertCtx_satClosed {c : CoreTBox p} {st : State} {crit : Array Bool}
    {ctx : LocalCertCtx} (h : certLocalCertCtx c c.index st crit ctx = true) :
    certifySatClosed c st crit = true := by
  unfold certLocalCertCtx at h; dsimp only at h; simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1

private theorem array_all_sound' {α : Type} {a : Array α} {f : α → Bool}
    (h : a.all f = true) : ∀ x ∈ a.toList, f x = true := by
  intro x hx
  have h1 := Array.all_eq_true.mp h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact h1 i hi

private theorem mem_foldl_insert_set' {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (l : List α) (init : Std.HashSet α) (x : α) :
    x ∈ l.foldl (fun s y => s.insert y) init ↔ x ∈ init ∨ x ∈ l := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((heq | h0) | hr)
      · exact .inr (.inl heq.symm)
      · exact .inl h0
      · exact .inr (.inr hr)
    · rintro (h0 | (heq | hr))
      · exact .inl (.inr h0)
      · exact .inl (.inl heq.symm)
      · exact .inr hr

private theorem mem_foldl_push_extra (xs : List (IRI × Nat × IntRefute)) (init : Array IRI) (b : IRI) :
    b ∈ (xs.foldl (fun acc e => acc.push e.1) init).toList ↔ b ∈ init.toList ∨ ∃ e ∈ xs, e.1 = b := by
  induction xs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, Array.toList_push, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((h0 | heq) | ⟨e, he, rfl⟩)
      · exact .inl h0
      · exact .inr ⟨hd, .inl rfl, heq.symm⟩
      · exact .inr ⟨e, .inr he, rfl⟩
    · rintro (h0 | ⟨e, rfl | he, heq⟩)
      · exact .inl (.inl h0)
      · exact .inl (.inr heq.symm)
      · exact .inr ⟨e, he, heq⟩

private theorem mem_foldl_insert_extra (xs : List (IRI × Nat × IntRefute))
    (init : Std.HashSet IRI) (b : IRI) :
    b ∈ xs.foldl (fun acc e => acc.insert e.1) init ↔ b ∈ init ∨ ∃ e ∈ xs, e.1 = b := by
  induction xs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((heq | h0) | ⟨e, he, rfl⟩)
      · exact .inr ⟨hd, .inl rfl, heq⟩
      · exact .inl h0
      · exact .inr ⟨e, .inr he, rfl⟩
    · rintro (h0 | ⟨e, rfl | he, heq⟩)
      · exact .inl (.inr h0)
      · exact .inl (.inl heq)
      · exact .inr ⟨e, he, heq⟩

private theorem certMap_lookup_of_allOk (namedClasses : List IRI)
    (f : IRI → Option CoupledClassCert) (P : IRI → CoupledClassCert → Bool)
    (hall : (namedClasses.map fun a => (a, f a)).all
      (fun ac => match ac.2 with | some cert => P ac.1 cert | none => false) = true) :
    let m : Std.HashMap IRI CoupledClassCert :=
      (namedClasses.map fun a => (a, f a)).foldl (init := {}) fun m ac =>
        match ac.2 with | some cert => m.insert ac.1 cert | none => m
    ∀ a ∈ namedClasses, ∃ cert, m[a]? = some cert ∧ P a cert = true := by
  have hstep : ∀ (xs : List IRI) (init : Std.HashMap IRI CoupledClassCert),
      (∀ a cert, init[a]? = some cert → P a cert = true) →
      (∀ x ∈ xs, ∃ cert, f x = some cert ∧ P x cert = true) →
      let m := (xs.map fun a => (a, f a)).foldl (init := init) fun m ac =>
        match ac.2 with | some cert => m.insert ac.1 cert | none => m
      (∀ a cert, m[a]? = some cert → P a cert = true) ∧
      (∀ a, (a ∈ xs ∨ ∃ c0, init[a]? = some c0) → ∃ cert, m[a]? = some cert ∧ P a cert = true) := by
    intro xs
    induction xs with
    | nil =>
      intro init hinit _
      refine ⟨hinit, fun a ha => ?_⟩
      rcases ha with hmem | ⟨c0, hget⟩
      · cases hmem
      · exact ⟨c0, hget, hinit a c0 hget⟩
    | cons x rest ih =>
      intro init hinit hxs
      obtain ⟨certX, hfx, hPx⟩ := hxs x (List.mem_cons_self ..)
      simp only [List.map_cons, List.foldl_cons, hfx]
      have hinit' : ∀ a cert, (init.insert x certX)[a]? = some cert → P a cert = true := by
        intro a cert hget
        rw [Std.HashMap.getElem?_insert] at hget
        by_cases heq : (x == a) = true
        · rw [heq, ite_eq_left rfl, Option.some.injEq] at hget
          have haEq := beq_iff_eq.mp heq
          subst haEq hget; exact hPx
        · rw [ite_eq_right heq] at hget; exact hinit a cert hget
      obtain ⟨h1, h2⟩ := ih (init.insert x certX) hinit' (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      refine ⟨h1, fun a ha => ?_⟩
      apply h2 a
      rcases ha with hmem | ⟨c0, hget⟩
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact .inr ⟨certX, by rw [Std.HashMap.getElem?_insert]; simp⟩
        · exact .inl hrest
      · by_cases heq : (x == a) = true
        · exact .inr ⟨certX, by rw [Std.HashMap.getElem?_insert, ite_eq_left heq]⟩
        · exact .inr ⟨c0, by rw [Std.HashMap.getElem?_insert, ite_eq_right heq]; exact hget⟩
  have hxs : ∀ x ∈ namedClasses, ∃ cert, f x = some cert ∧ P x cert = true := by
    intro x hx
    have h1 := List.all_eq_true.mp hall (x, f x) (List.mem_map_of_mem hx)
    cases hfx : f x with
    | none => rw [hfx] at h1; cases h1
    | some cert =>
      rw [hfx] at h1
      exact ⟨cert, rfl, h1⟩
  dsimp only
  intro a ha
  exact (hstep namedClasses {} (fun _ _ h => by simp at h) hxs).2 a (.inl ha)

private theorem coupledCheckIntRefute_ind_unsat {p : Problem} (c : CoreTBox p) (classes : List IRI)
    {iri : IRI} {jInd : Nat} {pf : IntRefute}
    (hlk : c.table.lookup (.nom (.named iri) true) = some jInd)
    (hchk : checkIntRefuteRoot c c.index (runWithABox c classes (aboxSeeds p)).2.1.state #[jInd] pf = true) :
    ¬ ∃ i : Interpretation datatypeMap, p.Models i := by
  rintro ⟨i, hm⟩
  refine checkIntRefute_sound c i hm (runWithABox_satFactsSound c classes i hm) hchk (i.individuals (.named iri)) ?_
  intro k hk
  have hk' : k = jInd := by simpa using hk
  subst hk'
  rw [c.concept_eq_of_getElem? (Table.lookup_spec hlk)]
  rfl

private theorem coupledSubsumers_mem_of_label {p : Problem} (c : CoreTBox p) {res : Result}
    {stBase : State} {critBase : Array Bool}
    (hcl : SatClosed c stBase critBase) {signature : Std.HashSet IRI}
    {idx v j : Nat} {b : IRI}
    (hno : res.state.nodeOf[idx]? = some v) (hv : ActiveNode stBase critBase v)
    (hllEq : stBase.labelList.getD v #[] = res.state.labelList.getD v #[])
    (hj : j ∈ stBase.labels.getD v {}) (hcj : c.concept j = .lit b true)
    (hsig : b ∈ signature) :
    b ∈ (subsumers c res signature idx).toList := by
  unfold subsumers
  rw [hno]; dsimp only
  have hjLL : j ∈ (res.state.labelList.getD v #[]).toList := by
    rw [← hllEq]; exact (hcl.labelListIff v hv j).mpr hj
  have hjlt : j < c.table.concepts.size := hcl.labelInBounds v hv j hj
  have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
  have hnd : c.table.nodes.getD j .top = .lit b true := by
    have hok := c.wf.nodes j hjN
    have hgetN : c.table.nodes[j]? = some (c.table.nodes.getD j .top) := by
      simp [Array.getD_eq_getD_getElem?, hjN]
    have hgetC : c.table.concepts[j]? = some (c.concept j) := by
      simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt]
    unfold Table.NodeOK at hok
    rw [hgetN, hgetC, hcj] at hok
    cases hndJ : c.table.nodes.getD j .top with
    | lit a pos =>
      rw [hndJ] at hok; cases hok; rfl
    | atom a =>
      rw [hndJ] at hok
      have hav := hcl.atomValid v hv j hj a hndJ
      rw [← hok] at hav
      exact absurd hav id
    | top | bottom | conj _ _ | disj _ _ | some _ _ | all _ _ | min _ _ _ | max _ _ _ =>
      rw [hndJ] at hok; simp_all
  have hstep : ∀ (l : List Nat) (out : Array IRI),
      (b ∈ out.toList ∨ j ∈ l) →
      b ∈ (ForIn.forIn (m := Id) l out fun k __s =>
        match c.table.nodes.getD k .top with
        | .lit a true =>
          if signature.contains a = true then pure (ForInStep.yield (__s.push a))
          else pure (ForInStep.yield __s)
        | _ => pure (ForInStep.yield __s)).run.toList := by
    intro l
    induction l with
    | nil =>
      intro out hor
      rcases hor with h0 | h1
      · exact h0
      · simp at h1
    | cons k rest ih =>
      intro out hor
      have hbody : (ForIn.forIn (m := Id) (k :: rest) out fun k __s =>
          match c.table.nodes.getD k .top with
          | .lit a true =>
            if signature.contains a = true then pure (ForInStep.yield (__s.push a))
            else pure (ForInStep.yield __s)
          | _ => pure (ForInStep.yield __s)).run =
          (ForIn.forIn (m := Id) rest
            (match c.table.nodes.getD k .top with
             | .lit a true => if signature.contains a = true then out.push a else out
             | _ => out) fun k __s =>
          match c.table.nodes.getD k .top with
          | .lit a true =>
            if signature.contains a = true then pure (ForInStep.yield (__s.push a))
            else pure (ForInStep.yield __s)
          | _ => pure (ForInStep.yield __s)).run := by
        simp only [List.forIn_cons]
        cases hnk : c.table.nodes.getD k .top with
        | lit a pos =>
          cases pos with
          | false => rfl
          | true => by_cases hc : signature.contains a = true <;> simp [hc]
        | _ => rfl
      rw [hbody]
      apply ih
      rcases hor with h0 | hmem
      · left
        cases hnk : c.table.nodes.getD k .top with
        | lit a pos =>
          cases pos with
          | false => exact h0
          | true =>
            by_cases hc : signature.contains a = true
            · simp [hc, Array.toList_push, h0]
            · simp [hc, h0]
        | _ => exact h0
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · left
          rw [hnd]
          have hc : signature.contains b = true := Std.HashSet.contains_iff_mem.mpr hsig
          simp [hc, Array.toList_push]
        · exact .inr hrest
  rw [← Array.forIn_toList]
  exact hstep (res.state.labelList.getD v #[]).toList #[] (.inr hjLL)

private theorem verifyClassCert_spec {p : Problem} (core : CoreTBox p)
    (namedClasses : List IRI)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (sharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index stBase critBase ctxBase = true)
    (hllLt : ∀ v < (runWithABox core namedClasses (aboxSeeds p)).2.1.state.rep.size,
      stBase.labelList.getD v #[] = (runWithABox core namedClasses (aboxSeeds p)).2.1.state.labelList.getD v #[])
    (hsharedOk : ∀ g ∈ sharedModels.toList,
      checkLocalModel core core.index stBase critBase ctxBase g false = true)
    (hctxSat : certLocalCertCtx core core.index stSat critSat ctxSat = true)
    {a : IRI} (_haMem : a ∈ namedClasses) {cert : CoupledClassCert}
    (hvc : verifyClassCert core core.index (runWithABox core namedClasses (aboxSeeds p)).2.1
      stBase critBase sharedModels stSat critSat ctxSat (coupledBuildSigSet namedClasses) a cert = true) :
    (cert.isUnsat = true ↔
      ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
    (cert.isUnsat = false →
      (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
      (∀ b, b ∈ cert.allSubs.toList ↔
        b ∈ namedClasses ∧
        ∀ i : Interpretation datatypeMap, p.Models i →
          ∀ x, i.classes a x → i.classes b x)) := by
  let res := (runWithABox core namedClasses (aboxSeeds p)).2.1
  let sig := coupledBuildSigSet namedClasses
  have hcertClosed : certifySatClosed core stBase critBase = true :=
    certLocalCertCtx_satClosed hctx
  have hcoreP : CoreProblem core := certifyCoreProblem_sound core hcertCore
  have hclBase : SatClosed core stBase critBase := certifySatClosed_sound core hcoreP hcertClosed
  have hlabelListOfCheck : ∀ {st' : State} {crit' : Array Bool} {ctx' : LocalCertCtx} {g : LocalGraph} {u : Nat}
      {ap : Bool},
      certLocalCertCtx core core.index st' crit' ctx' = true →
      checkLocalModel core core.index st' crit' ctx' g ap = true →
      u < g.rep.size →
      ∀ j, j ∈ g.labels.getD u {} → j ∈ (g.labelList.getD u #[]).toList := by
    intro st' crit' ctx' g u ap hctx' hg' hu j hj
    have hcl' := checkLocalModel_satClosed core hcoreP hctx' hg'
    have hstCl' := certifySatClosed_sound core hcoreP (certLocalCertCtx_satClosed hctx')
    have hglabS : g.labels.size = g.rep.size := by
      have h1 := hcl'.labelsSize; have h2 := hstCl'.labelsSize
      simp only [graftState, Array.size_append] at h1; omega
    have hgllS : g.labelList.size = g.rep.size := by
      have h1 := hcl'.labelListSize; have h2 := hstCl'.labelListSize
      simp only [graftState, Array.size_append] at h1; omega
    have hbaseSz : (Array.ofFn fun i : Fin crit'.size =>
        if isDeactivated g i.val then true else crit'[i]).size = st'.rep.size := by
      simp [hstCl'.critSize]
    have hvAct : ActiveNode (graftState st' g) (graftCrit crit' g) (st'.rep.size + u) := by
      unfold ActiveNode graftState graftCrit
      refine ⟨by simp; omega, ?_, ?_⟩
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
            (by simp [hstCl'.critSize, Array.size_replicate]; omega)]
        rw [Array.getElem_append_right (by rw [hbaseSz]; omega)]
        simp
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
            (by simp [hstCl'.clashedSize, Array.size_replicate]; omega)]
        rw [Array.getElem_append_right (by rw [hstCl'.clashedSize]; omega)]
        simp [hstCl'.clashedSize]
    have hlabEq : (graftState st' g).labels.getD (st'.rep.size + u) {} = g.labels.getD u {} := by
      simp only [graftState]
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by simp [hstCl'.labelsSize, hglabS]; omega),
          Array.getElem?_eq_getElem (by omega)]
      rw [Array.getElem_append_right (by rw [hstCl'.labelsSize]; omega)]
      simp [hstCl'.labelsSize]
    have hllEq : (graftState st' g).labelList.getD (st'.rep.size + u) #[] = g.labelList.getD u #[] := by
      simp only [graftState]
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by simp [hstCl'.labelListSize, hgllS]; omega),
          Array.getElem?_eq_getElem (by omega)]
      rw [Array.getElem_append_right (by rw [hstCl'.labelListSize]; omega)]
      simp [hstCl'.labelListSize]
    have hiff := hcl'.labelListIff (st'.rep.size + u) hvAct j
    rw [hllEq, hlabEq] at hiff
    exact hiff.mpr hj
  cases cert with
  | clashedSat =>
    unfold verifyClassCert at hvc
    cases hcs : coupledClassStatusAt core res a with
    | none => rw [hcs] at hvc; cases hvc
    | some tup =>
      rcases tup with ⟨idx, v, cl, cr⟩
      rw [hcs] at hvc
      unfold coupledClassStatusAt at hcs
      cases hlk : core.table.lookup (.lit a true) with
      | none => simp [hlk] at hcs
      | some idx' =>
        simp only [hlk] at hcs
        cases hno : res.state.nodeOf[idx']? with
        | none => simp [hno] at hcs
        | some v' =>
          simp only [hno] at hcs
          split at hcs
          · simp only [Option.some.injEq, Prod.mk.injEq] at hcs
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs
            exact ⟨⟨fun _ i hm x hx => runWithABox_clashed_unsat core i hm namedClasses hlk hno hvc x hx,
              fun _ => rfl⟩, fun h => by cases h⟩
          · cases hcs
  | nonCritSat idx subs =>
    unfold verifyClassCert at hvc
    cases hcs : coupledClassStatusAtBase core res stBase critBase a with
    | none => rw [hcs] at hvc; cases hvc
    | some tup =>
      rcases tup with ⟨idx', v, cl, cr⟩
      rw [hcs] at hvc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hvc
      obtain ⟨⟨⟨rfl, hclF⟩, hcrF⟩, rfl⟩ := hvc
      unfold coupledClassStatusAtBase at hcs
      cases hlk : core.table.lookup (.lit a true) with
      | none => simp [hlk] at hcs
      | some idx0 =>
        simp only [hlk] at hcs
        cases hno : res.state.nodeOf[idx0]? with
        | none => simp [hno] at hcs
        | some v0 =>
          simp only [hno] at hcs
          split at hcs
          · rename_i hvlt
            simp only [Option.some.injEq, Prod.mk.injEq] at hcs
            obtain ⟨rfl, rfl, rfl, hcrDef⟩ := hcs
            rw [← hcrDef] at hcrF
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
              decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hcrF
            obtain ⟨_, ⟨⟨⟨hvBaseLt, hcrBaseF⟩, hclBaseF⟩, hrepBaseEq⟩⟩ := hcrF
            have hact : ActiveNode stBase critBase v0 := ⟨hvBaseLt, hcrBaseF, hclBaseF⟩
            obtain ⟨hmU, hholdsU, hcompU⟩ := unravel_root_sat_and_complete core hclBase hcoreP hact
              (certifySatClosed_rootSomeOk core hcoreP hcertClosed _ hact)
            rw [hrepBaseEq, core.concept_eq_of_getElem? (Table.lookup_spec hlk)] at hholdsU hcompU
            have hsatA : ∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x :=
              ⟨_, hmU, _, hholdsU⟩
            refine ⟨⟨(fun h => by cases h), (fun hunsat => by
              obtain ⟨i, hm, x, hx⟩ := hsatA; exact False.elim (hunsat i hm x hx))⟩,
              fun _ => ⟨hsatA, fun b => ?_⟩⟩
            constructor
            · intro hb
              have hsigB := subsumers_mem_signature core res sig idx0 hb
              exact ⟨(mem_coupledBuildSigSet namedClasses b).mp hsigB,
                fun i hm x hx => runWithABox_subsumers_sound core i hm namedClasses sig hlk hb x hx⟩
            · rintro ⟨hbMem, hent⟩
              obtain ⟨hbCore, _⟩ := hclsCore b hbMem
              have hsigB := (mem_coupledBuildSigSet namedClasses b).mpr hbMem
              obtain ⟨jB, hjB, hcjB⟩ := hcompU b hbCore hent
              exact coupledSubsumers_mem_of_label core hclBase hno hact (hllLt v0 hvlt) hjB hcjB hsigB
          · cases hcs
  | critUnsat idxA pf =>
    unfold verifyClassCert at hvc
    simp only [Bool.and_eq_true, beq_iff_eq] at hvc
    exact ⟨⟨fun _ => checkIntRefute_unsat core namedClasses hvc.1 hvc.2,
      fun _ => rfl⟩, fun h => by cases h⟩
  | critSat idxA satSubs sharedRefs models extraSubs =>
    unfold verifyClassCert at hvc
    dsimp only at hvc
    simp only [Bool.and_eq_true, beq_iff_eq] at hvc
    obtain ⟨⟨hlkA, rfl⟩, hmod⟩ := hvc
    have hgetMem : ∀ {α : Type} {arr : Array α} {k : Nat} {x : α},
        arr[k]? = some x → x ∈ arr.toList := by
      intro α arr k x hget
      have hlt : k < arr.size := by
        cases h : decide (k < arr.size) with
        | true => exact decide_eq_true_eq.mp h
        | false =>
          rw [Array.getElem?_eq_none (Nat.le_of_not_lt (decide_eq_false_iff_not.mp h))] at hget
          cases hget
      rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hget
      subst hget; exact Array.mem_def.mp (Array.getElem_mem hlt)
    -- Extract the first witness `(g0, u0)` and verify both `hsatA` and `hlabelList0`
    have hfirst : ∃ (g0 : LocalGraph) (u0 : Nat),
        (match sharedRefs[0]? with
          | some ref => match sharedModels[ref.1]? with | some g => some (g, ref.2) | none => none
          | none => match models[0]? with | some g0 => some (g0, 0) | none => none) = some (g0, u0) ∧
        (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
        (∀ b, isCoreClassIRI b = true →
          (∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) →
          ∃ idxB, core.table.lookup (.lit b true) = some idxB ∧ idxB ∈ g0.labels.getD u0 {}) ∧
        (∀ j, j ∈ g0.labels.getD u0 {} → j ∈ (g0.labelList.getD u0 #[]).toList) := by
      cases href0 : sharedRefs[0]? with
      | some ref0 =>
        rw [href0] at hmod; dsimp only at hmod
        cases hsm0 : sharedModels[ref0.1]? with
        | none => rw [hsm0] at hmod; cases hmod
        | some g0 =>
          rw [hsm0] at hmod; dsimp only at hmod
          simp only [Bool.and_eq_true] at hmod
          have href0Ok := array_all_sound' hmod.1.1.1 ref0 (hgetMem href0)
          rw [hsm0] at href0Ok; dsimp only at href0Ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at href0Ok
          have hg0Check := hsharedOk g0 (hgetMem hsm0)
          have hspec := checkLocalModel_sat_and_nonEntails_at core hcertCore hctx hg0Check ref0.2 href0Ok.1 (by simp [localRootOk])
          refine ⟨g0, ref0.2, by simp [hsm0], hspec.2.1 a idxA hlkA (Std.HashSet.contains_iff_mem.mp href0Ok.2),
            fun b hbCore hent => Classical.byContradiction fun hnone =>
              hspec.2.2 a idxA hlkA (Std.HashSet.contains_iff_mem.mp href0Ok.2) b hbCore
                (fun idxB hlkB hmem => hnone ⟨idxB, hlkB, hmem⟩) hent,
            hlabelListOfCheck hctx hg0Check href0Ok.1⟩
      | none =>
        rw [href0] at hmod; dsimp only at hmod
        cases hm0 : models[0]? with
        | none => rw [hm0] at hmod; cases hmod
        | some g0 =>
          rw [hm0] at hmod; dsimp only at hmod
          simp only [Bool.and_eq_true] at hmod
          have hm0Ok := Bool.and_eq_true_iff.mp (array_all_sound' hmod.1.1.2 g0 (hgetMem hm0))
          have h0lt : 0 < g0.rep.size := Nat.pos_of_ne_zero fun hz => by
            have h1 := hm0Ok.2; unfold checkLocalModel at h1; simp [hz] at h1
          have hspec := checkLocalModel_sat_and_nonEntails core hcertCore hctxSat hm0Ok.2
          refine ⟨g0, 0, rfl, hspec.2.1 a idxA hlkA (Std.HashSet.contains_iff_mem.mp hm0Ok.1),
            fun b hbCore hent => Classical.byContradiction fun hnone =>
              hspec.2.2 a idxA hlkA (Std.HashSet.contains_iff_mem.mp hm0Ok.1) b hbCore
                (fun idxB hlkB hmem => hnone ⟨idxB, hlkB, hmem⟩) hent,
            hlabelListOfCheck hctxSat hm0Ok.2 h0lt⟩
    obtain ⟨g0, u0, hfwEq, hsatA, hidxIn0, hll0⟩ := hfirst
    rw [hfwEq] at hmod
    simp only [Bool.and_eq_true] at hmod
    obtain ⟨⟨⟨hrefsAll, hmodsAll⟩, hextraAll⟩, hcompAll⟩ := hmod
    refine ⟨⟨(fun h => by cases h), (fun hunsat => by
      obtain ⟨i, hm, x, hx⟩ := hsatA; exact False.elim (hunsat i hm x hx))⟩,
      fun _ => ⟨hsatA, fun b => ?_⟩⟩
    simp only [CoupledClassCert.allSubs]
    rw [← Array.foldl_toList, mem_foldl_push_extra]
    constructor
    · rintro (hbSat | ⟨e, heMem, rfl⟩)
      · have hsigB := subsumers_mem_signature core res sig idxA hbSat
        exact ⟨(mem_coupledBuildSigSet namedClasses b).mp hsigB,
          fun i hm x hx => runWithABox_subsumers_sound core i hm namedClasses sig hlkA hbSat x hx⟩
      · have heOk := array_all_sound' hextraAll e heMem
        simp only [Bool.and_eq_true, beq_iff_eq] at heOk
        exact ⟨(mem_coupledBuildSigSet namedClasses e.1).mp (Std.HashSet.contains_iff_mem.mp heOk.1.1),
          checkIntRefute_entails core namedClasses hlkA heOk.1.2 heOk.2⟩
    · rintro ⟨hbMem, hent⟩
      obtain ⟨hbCore, _⟩ := hclsCore b hbMem
      have hsigB := (mem_coupledBuildSigSet namedClasses b).mpr hbMem
      obtain ⟨idxB, hlkB, hidxB0⟩ := hidxIn0 b hbCore hent
      have hidxBInLL : idxB ∈ (g0.labelList.getD u0 #[]).toList := hll0 idxB hidxB0
      have hidxBCpt : core.concept idxB = .lit b true :=
        core.concept_eq_of_getElem? (Table.lookup_spec hlkB)
      have hchkB := array_all_sound' hcompAll idxB hidxBInLL
      rw [hidxBCpt] at hchkB; dsimp only at hchkB
      rw [Std.HashSet.contains_iff_mem.mpr hsigB, Bool.not_true, Bool.false_or] at hchkB
      have hnotRefAny : (sharedRefs.any fun ref =>
          match sharedModels[ref.1]? with
          | some g => !(g.labels.getD ref.2 {}).contains idxB
          | none => false) = false := by
        cases hany : (sharedRefs.any fun ref =>
            match sharedModels[ref.1]? with
            | some g => !(g.labels.getD ref.2 {}).contains idxB
            | none => false) with
        | false => rfl
        | true =>
          obtain ⟨k, hklt, hkc⟩ := Array.any_eq_true.mp hany
          have hrefMem : sharedRefs[k] ∈ sharedRefs.toList := Array.mem_def.mp (Array.getElem_mem hklt)
          have hrefOk := array_all_sound' hrefsAll sharedRefs[k] hrefMem
          cases hsm : sharedModels[sharedRefs[k].1]? with
          | none => rw [hsm] at hkc; cases hkc
          | some g =>
            rw [hsm] at hkc hrefOk; dsimp only at hkc hrefOk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrefOk
            have hgCheck := hsharedOk g (hgetMem hsm)
            have hnotIn : ∀ idxB', core.table.lookup (.lit b true) = some idxB' →
                idxB' ∉ g.labels.getD sharedRefs[k].2 {} := by
              intro idxB' hlkB' hmem'
              have heq : idxB' = idxB := Option.some.inj (hlkB'.symm.trans hlkB)
              subst heq
              rw [Std.HashSet.contains_iff_mem.mpr hmem'] at hkc; cases hkc
            exact False.elim ((checkLocalModel_sat_and_nonEntails_at core hcertCore hctx hgCheck
              sharedRefs[k].2 hrefOk.1 (by simp [localRootOk])).2.2 a idxA hlkA
              (Std.HashSet.contains_iff_mem.mp hrefOk.2) b hbCore hnotIn hent)
      have hnotModAny : (models.any fun g => !(g.labels.getD 0 {}).contains idxB) = false := by
        cases hany : (models.any fun g => !(g.labels.getD 0 {}).contains idxB) with
        | false => rfl
        | true =>
          obtain ⟨k, hklt, hkc⟩ := Array.any_eq_true.mp hany
          have hgMem : models[k] ∈ models.toList := Array.mem_def.mp (Array.getElem_mem hklt)
          have hgOk := Bool.and_eq_true_iff.mp (array_all_sound' hmodsAll models[k] hgMem)
          have hnotIn : ∀ idxB', core.table.lookup (.lit b true) = some idxB' →
              idxB' ∉ models[k].labels.getD 0 {} := by
            intro idxB' hlkB' hmem'
            have heq : idxB' = idxB := Option.some.inj (hlkB'.symm.trans hlkB)
            subst heq
            rw [Std.HashSet.contains_iff_mem.mpr hmem'] at hkc; cases hkc
          exact False.elim ((checkLocalModel_sat_and_nonEntails core hcertCore hctxSat hgOk.2).2.2
            a idxA hlkA (Std.HashSet.contains_iff_mem.mp hgOk.1) b hbCore hnotIn hent)
      rw [hnotRefAny, hnotModAny, Bool.or_false, Bool.or_false] at hchkB
      have hmemK := Std.HashSet.contains_iff_mem.mp hchkB
      rw [← Array.foldl_toList, mem_foldl_insert_extra, ← Array.foldl_toList,
          mem_foldl_insert_set'] at hmemK
      rcases hmemK with (h0 | hsat) | hex
      · simp at h0
      · exact .inl hsat
      · exact .inr hex

private theorem coupledNormalizeData_models_iff (p : Problem) :
    (∃ i : Interpretation datatypeMap, (coupledNormalizeData p).Models i) ↔
    (∃ i : Interpretation datatypeMap, p.Models i) := by
  unfold coupledNormalizeData
  split
  · exact Iff.rfl
  · cases h : encodeWiderData p with
    | none => exact Iff.rfl
    | some q => exact encodeWiderData_models_iff h

private theorem coupledNormalizeData_entails_unsat_iff (p : Problem) (a : IRI) :
    (∀ i : Interpretation datatypeMap, (coupledNormalizeData p).Models i → ∀ x, ¬ i.classes a x) ↔
    (∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) := by
  unfold coupledNormalizeData
  split
  · exact Iff.rfl
  · cases h : encodeWiderData p with
    | none => exact Iff.rfl
    | some q => exact encodeWiderData_entails_unsat_iff h a

private theorem coupledNormalizeData_entails_subClass_iff (p : Problem) (a b : IRI) :
    (∀ i : Interpretation datatypeMap, (coupledNormalizeData p).Models i → ∀ x, i.classes a x → i.classes b x) ↔
    (∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) := by
  unfold coupledNormalizeData
  split
  · exact Iff.rfl
  · cases h : encodeWiderData p with
    | none => exact Iff.rfl
    | some q => exact encodeWiderData_entails_subClass_iff h a b

private theorem coupledFinalize_spec {o : Ontology} {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (sharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (solveFn : IRI → Option CoupledClassCert) {numWorkers : Nat} {h : ClassHierarchy}
    (hmodels : Satisfiable datatypeMap o ↔ ∃ i : Interpretation datatypeMap, p.Models i)
    (hunsatEq : ∀ c ∈ namedClasses,
      Entails datatypeMap o [.subClassOf (.named c) (.named nothing)] ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes c x)
    (hsubEq : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
      Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index stBase critBase ctxBase = true)
    (hllLt : ∀ v < (runWithABox core namedClasses (aboxSeeds p)).2.1.state.rep.size,
      stBase.labelList.getD v #[] = (runWithABox core namedClasses (aboxSeeds p)).2.1.state.labelList.getD v #[])
    (hsharedOk : ∀ g ∈ sharedModels.toList,
      checkLocalModel core core.index stBase critBase ctxBase g false = true)
    (hctxSat : certLocalCertCtx core core.index stSat critSat ctxSat = true)
    (hfin : coupledFinalize stBase critBase namedClasses
      (namedClasses.map fun a => (a, coupledSolveAndVerify core core.index
        (runWithABox core namedClasses (aboxSeeds p)).2.1 stBase critBase sharedModels stSat critSat ctxSat
        (coupledBuildSigSet namedClasses) solveFn a)) numWorkers = some h) :
    (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
    (h.consistent = true →
      Satisfiable datatypeMap o ∧
      (∀ c, c ∈ h.unsatisfiable ↔
        c ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  let res := (runWithABox core namedClasses (aboxSeeds p)).2.1
  let sig := coupledBuildSigSet namedClasses
  let vf := coupledSolveAndVerify core core.index res stBase critBase sharedModels stSat critSat ctxSat sig solveFn
  have hcertClosed : certifySatClosed core stBase critBase = true :=
    certLocalCertCtx_satClosed hctx
  unfold coupledFinalize at hfin
  dsimp only at hfin
  cases hallSome : ((namedClasses.map fun a => (a, vf a)).all fun ac => ac.2.isSome) with
  | false =>
    change (if !(List.all (namedClasses.map fun a => (a, vf a)) fun ac => ac.2.isSome)
      then none else _) = some h at hfin
    rw [hallSome] at hfin; simp at hfin
  | true =>
    change (if !(List.all (namedClasses.map fun a => (a, vf a)) fun ac => ac.2.isSome)
      then none else _) = some h at hfin
    rw [hallSome, Bool.not_true, ite_eq_right (by decide)] at hfin
    have hallOk : ((namedClasses.map fun a => (a, vf a)).all fun ac =>
        match ac.2 with
        | some cert => verifyClassCert core core.index res stBase critBase sharedModels stSat critSat ctxSat sig ac.1 cert
        | none => false) = true := by
      rw [List.all_eq_true]
      intro ac hac
      have hsome := List.all_eq_true.mp hallSome ac hac
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hac
      dsimp only [vf, coupledSolveAndVerify] at hsome ⊢
      cases hsol : solveFn a with
      | none => simp [hsol] at hsome
      | some cert =>
        simp only [hsol] at hsome ⊢
        cases hvc : verifyClassCert core core.index res stBase critBase sharedModels stSat critSat ctxSat sig a cert with
        | false => simp [hvc] at hsome
        | true => simp [hvc]
    cases hcons : (coupledHasActiveNodeState stBase critBase ||
        (namedClasses.map fun a => (a, vf a)).any fun ac =>
          match ac.2 with | some (.critSat _ _ _ _ _) => true | _ => false) with
    | false =>
      change (if !(coupledHasActiveNodeState stBase critBase ||
        List.any (namedClasses.map fun a => (a, vf a)) fun ac =>
          match ac.2 with | some (.critSat _ _ _ _ _) => true | _ => false)
        then none else _) = some h at hfin
      rw [hcons] at hfin; simp at hfin
    | true =>
      change (if !(coupledHasActiveNodeState stBase critBase ||
        List.any (namedClasses.map fun a => (a, vf a)) fun ac =>
          match ac.2 with | some (.critSat _ _ _ _ _) => true | _ => false)
        then none else _) = some h at hfin
      rw [hcons, Bool.not_true, ite_eq_right (by decide)] at hfin
      injection hfin with hfinEq
      subst hfinEq
      have hmapSpec := certMap_lookup_of_allOk namedClasses vf
        (fun a cert => verifyClassCert core core.index res stBase critBase sharedModels stSat critSat ctxSat sig a cert) hallOk
      have hsatO : Satisfiable datatypeMap o := by
        rw [hmodels]
        rcases Bool.or_eq_true_iff.mp hcons with hactAny | hcritAny
        · unfold coupledHasActiveNodeState at hactAny
          obtain ⟨v, hvRange, hvAct⟩ := List.any_eq_true.mp hactAny
          have hvLt : v < stBase.rep.size := List.mem_range.mp hvRange
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvAct
          have hcoreP := certifyCoreProblem_sound core hcertCore
          have hclB := certifySatClosed_sound core hcoreP hcertClosed
          obtain ⟨hm, _, _⟩ := unravel_root_sat_and_complete core hclB hcoreP ⟨hvLt, hvAct.2, hvAct.1⟩
            (certifySatClosed_rootSomeOk core hcoreP hcertClosed _ ⟨hvLt, hvAct.2, hvAct.1⟩)
          exact ⟨_, hm⟩
        · obtain ⟨ac, hacMem, hacSat⟩ := List.any_eq_true.mp hcritAny
          have hvc := List.all_eq_true.mp hallOk ac hacMem
          obtain ⟨a, haMem, rfl⟩ := List.mem_map.mp hacMem
          cases hsol : vf a with
          | none => rw [hsol] at hacSat; cases hacSat
          | some cert =>
            rw [hsol] at hacSat hvc
            cases cert with
            | critSat idxA satSubs sharedRefs models extraSubs =>
              obtain ⟨i, hm, _, _⟩ := (verifyClassCert_spec core namedClasses stBase critBase ctxBase sharedModels stSat critSat ctxSat
                hclsCore hcertCore hctx hllLt hsharedOk hctxSat haMem hvc).2 rfl |>.1
              exact ⟨i, hm⟩
            | _ => cases hacSat
      refine ⟨fun hc => Bool.noConfusion hc, fun _ => ⟨hsatO, ?_, ?_⟩⟩
      · intro c
        simp only [coupledBuildHierarchy, List.mem_filter]
        constructor
        · rintro ⟨hcMem, hcl⟩
          obtain ⟨cert, hget, hvc⟩ := hmapSpec c hcMem
          rw [hget] at hcl
          refine ⟨hcMem, ?_⟩
          rw [hunsatEq c hcMem]
          exact (verifyClassCert_spec core namedClasses stBase critBase ctxBase sharedModels stSat critSat ctxSat
            hclsCore hcertCore hctx hllLt hsharedOk hctxSat hcMem hvc).1.mp hcl
        · rintro ⟨hcMem, hent⟩
          obtain ⟨cert, hget, hvc⟩ := hmapSpec c hcMem
          rw [hunsatEq c hcMem] at hent
          exact ⟨hcMem, by rw [hget]; exact (verifyClassCert_spec core namedClasses stBase critBase ctxBase sharedModels stSat critSat ctxSat
            hclsCore hcertCore hctx hllLt hsharedOk hctxSat hcMem hvc).1.mpr hent⟩
      · intro a b
        simp only [coupledBuildHierarchy, List.mem_flatMap]
        constructor
        · rintro ⟨a', ha'Mem, hab⟩
          obtain ⟨cert, hget, hvc⟩ := hmapSpec a' ha'Mem
          rw [hget] at hab
          by_cases hu : cert.isUnsat = true
          · simp only [hu, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
            obtain ⟨b', hb'Mem, haEq, hbEq⟩ := hab
            subst haEq hbEq
            refine ⟨ha'Mem, hb'Mem, ?_⟩
            rw [hsubEq a' ha'Mem b' hb'Mem]
            intro i hm x hx
            exact False.elim ((verifyClassCert_spec core namedClasses stBase critBase ctxBase sharedModels stSat critSat ctxSat
              hclsCore hcertCore hctx hllLt hsharedOk hctxSat ha'Mem hvc).1.mp hu i hm x hx)
          · have huF : cert.isUnsat = false := Bool.eq_false_iff.mpr hu
            simp only [huF, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
            obtain ⟨b', hb'Sub, haEq, hbEq⟩ := hab
            subst haEq hbEq
            obtain ⟨hbMem, hentP⟩ := ((verifyClassCert_spec core namedClasses stBase critBase ctxBase sharedModels stSat critSat ctxSat
              hclsCore hcertCore hctx hllLt hsharedOk hctxSat ha'Mem hvc).2 huF).2 b' |>.mp hb'Sub
            refine ⟨ha'Mem, hbMem, ?_⟩
            rw [hsubEq a' ha'Mem b' hbMem]
            exact hentP
        · rintro ⟨haMem, hbMem, hent⟩
          obtain ⟨cert, hget, hvc⟩ := hmapSpec a haMem
          refine ⟨a, haMem, ?_⟩
          rw [hget]
          by_cases hu : cert.isUnsat = true
          · simp only [hu, ↓reduceIte, List.mem_map]; exact ⟨b, hbMem, rfl⟩
          · have huF : cert.isUnsat = false := Bool.eq_false_iff.mpr hu
            simp only [huF, Bool.false_eq_true, ↓reduceIte, List.mem_map]
            rw [hsubEq a haMem b hbMem] at hent
            exact ⟨b, ((verifyClassCert_spec core namedClasses stBase critBase ctxBase sharedModels stSat critSat ctxSat
              hclsCore hcertCore hctx hllLt hsharedOk hctxSat haMem hvc).2 huF).2 b |>.mpr ⟨hbMem, hent⟩, rfl⟩

private theorem coupledSolveWithBase_spec {o : Ontology} {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (numWorkers : Nat) (params : CoupledParams)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    {ctxOrig? : Option LocalCertCtx} {h : ClassHierarchy}
    (hmodels : Satisfiable datatypeMap o ↔ ∃ i : Interpretation datatypeMap, p.Models i)
    (hunsatEq : ∀ c ∈ namedClasses,
      Entails datatypeMap o [.subClassOf (.named c) (.named nothing)] ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes c x)
    (hsubEq : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
      Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index stBase critBase ctxBase = true)
    (hllLt : ∀ v < (runWithABox core namedClasses (aboxSeeds p)).2.1.state.rep.size,
      stBase.labelList.getD v #[] = (runWithABox core namedClasses (aboxSeeds p)).2.1.state.labelList.getD v #[])
    (hsolve : coupledSolveWithBase core core.index (runWithABox core namedClasses (aboxSeeds p)).2.1
      stBase critBase ctxBase numWorkers params namedClasses (coupledBuildSigSet namedClasses)
      (coupledSharedRaw core core.index (runWithABox core namedClasses (aboxSeeds p)).2.1
        stBase critBase ctxBase numWorkers params) ctxOrig? = some h) :
    (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
    (h.consistent = true →
      Satisfiable datatypeMap o ∧
      (∀ c, c ∈ h.unsatisfiable ↔
        c ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  unfold coupledSolveWithBase coupledSharedRaw at hsolve
  simp only [coupledMapParallel_eq, coupledPar2_eq] at hsolve
  let res0 := (runWithABox core namedClasses (aboxSeeds p)).2.1
  let sctxBase0 := coupledSearchCtxP params core core.index stBase critBase ctxBase
    (some res0.state.rep.size) (some res0.state.nodeOf)
  have hsharedOk : ∀ g ∈ ((params.sharedSeeds.map fun seed =>
      match buildSharedLocalModel core sctxBase0 seed with
      | some g => if checkLocalModel core core.index stBase critBase ctxBase g false then some g else none
      | none => none).filterMap id).toArray.toList,
      checkLocalModel core core.index stBase critBase ctxBase g false = true := by
    intro g hgMem
    simp only [List.mem_filterMap] at hgMem
    obtain ⟨og, hogMem, hogEq⟩ := hgMem
    rw [List.mem_map] at hogMem
    obtain ⟨seed, _, rfl⟩ := hogMem
    dsimp only [id] at hogEq
    cases hbm : buildSharedLocalModel core sctxBase0 seed with
    | none => rw [hbm] at hogEq; cases hogEq
    | some g' =>
      rw [hbm] at hogEq; dsimp only at hogEq
      cases hchk : checkLocalModel core core.index stBase critBase ctxBase g' false with
      | false => rw [hchk] at hogEq; simp at hogEq
      | true =>
        rw [hchk] at hogEq; simp only [↓reduceIte, Option.some.injEq] at hogEq
        subst hogEq; exact hchk
  generalize hsmDef : ((params.sharedSeeds.map fun seed =>
      match buildSharedLocalModel core sctxBase0 seed with
      | some g => if checkLocalModel core core.index stBase critBase ctxBase g false then some g else none
      | none => none).filterMap id).toArray = sharedModels at hsolve hsharedOk
  cases hstack : (match sharedModels[0]? with
    | some gBase =>
      if gBase.rep.size ≥ 1 && gBase.nomOverrides.isEmpty then
        let (st1, crit1) := graftStateWithNodeOf stBase critBase gBase
        some (st1, crit1, buildLocalCertCtx core core.index st1 crit1)
      else none
    | none => none) with
  | some tup =>
    rcases tup with ⟨stSat, critSat, ctxSat⟩
    simp only [hstack] at hsolve
    cases hcs : certLocalCertCtx core core.index stSat critSat ctxSat with
    | true =>
      simp only [hcs, ↓reduceIte] at hsolve
      exact coupledFinalize_spec core namedClasses stBase critBase ctxBase sharedModels stSat critSat ctxSat _
        hmodels hunsatEq hsubEq hclsCore hcertCore hctx hllLt hsharedOk hcs hsolve
    | false =>
      simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hsolve
      exact coupledFinalize_spec core namedClasses stBase critBase ctxBase sharedModels stBase critBase ctxBase _
        hmodels hunsatEq hsubEq hclsCore hcertCore hctx hllLt hsharedOk hctx hsolve
  | none =>
    simp only [hstack] at hsolve
    exact coupledFinalize_spec core namedClasses stBase critBase ctxBase sharedModels stBase critBase ctxBase _
      hmodels hunsatEq hsubEq hclsCore hcertCore hctx hllLt hsharedOk hctx hsolve

private theorem coupledResolveCritABox_spec {o : Ontology} {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (numWorkers : Nat) (params : CoupledParams)
    {h : ClassHierarchy}
    (hmodels : Satisfiable datatypeMap o ↔ ∃ i : Interpretation datatypeMap, p.Models i)
    (hunsatEq : ∀ c ∈ namedClasses,
      Entails datatypeMap o [.subClassOf (.named c) (.named nothing)] ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes c x)
    (hsubEq : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
      Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hres : coupledResolveCritABox core core.index (runWithABox core namedClasses (aboxSeeds p)).2.1
      (aboxSeeds p) numWorkers params namedClasses (coupledBuildSigSet namedClasses) = some h) :
    (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
    (h.consistent = true →
      Satisfiable datatypeMap o ∧
      (∀ c, c ∈ h.unsatisfiable ↔
        c ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  let res := (runWithABox core namedClasses (aboxSeeds p)).2.1
  unfold coupledResolveCritABox at hres
  have hgraft : ∀ g tup, res.state.labelList.size = res.state.rep.size →
      coupledCertifyABoxGraft core core.index res g = some tup →
      certLocalCertCtx core core.index tup.1 tup.2.1 tup.2.2 = true ∧
      ∀ v < res.state.rep.size, tup.1.labelList.getD v #[] = res.state.labelList.getD v #[] := by
    intro g tup hllS hEq
    unfold coupledCertifyABoxGraft at hEq
    dsimp only at hEq
    cases hchk : certLocalCertCtx core core.index
        (graftStateWithNodeOf res.state res.critical g).1
        (graftStateWithNodeOf res.state res.critical g).2
        (buildLocalCertCtx core core.index
          (graftStateWithNodeOf res.state res.critical g).1
          (graftStateWithNodeOf res.state res.critical g).2) with
    | false => rw [hchk] at hEq; simp at hEq
    | true =>
      rw [hchk] at hEq; simp only [↓reduceIte, Option.some.injEq] at hEq
      subst hEq
      exact ⟨hchk, fun v hv => graftStateWithNodeOf_labelList_lt res.state res.critical g hllS hv⟩
  have hcandSpec : ∀ tup, coupledCritABoxBase core core.index res numWorkers params = some tup →
      certLocalCertCtx core core.index tup.1 tup.2.1 tup.2.2 = true ∧
      ∀ v < res.state.rep.size, tup.1.labelList.getD v #[] = res.state.labelList.getD v #[] := by
    intro tup hEq
    unfold coupledCritABoxBase at hEq
    simp only [coupledMapParallel_eq] at hEq
    cases hsz : (res.state.labels.size == res.state.rep.size &&
        res.state.labelList.size == res.state.rep.size) with
    | false => rw [hsz] at hEq; simp at hEq
    | true =>
      rw [hsz] at hEq; simp only [↓reduceIte] at hEq
      have hllS : res.state.labelList.size = res.state.rep.size :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp hsz).2
      split at hEq
      next b hfs =>
        cases hEq
        obtain ⟨elem, hmem, hid⟩ := List.exists_of_findSome?_eq_some hfs
        dsimp only [id] at hid
        obtain ⟨seed, _, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨g, _, hg⟩ := Option.bind_eq_some_iff.mp hid
        exact hgraft g _ hllS hg
      next =>
        obtain ⟨g, _, hg⟩ := Option.bind_eq_some_iff.mp hEq
        exact hgraft g _ hllS hg
  cases hab : coupledCritABoxBase core core.index res numWorkers params with
  | some tup =>
    rcases tup with ⟨st1, crit1, ctx1⟩
    rw [hab] at hres; dsimp only at hres
    obtain ⟨hctx1, hll1⟩ := hcandSpec (st1, crit1, ctx1) hab
    exact coupledSolveWithBase_spec core namedClasses numWorkers params st1 crit1 ctx1
      hmodels hunsatEq hsubEq hclsCore hcertCore hctx1 hll1 hres
  | none =>
    rw [hab] at hres; dsimp only at hres
    cases href : coupledTryABoxRefute core core.index res (aboxSeeds p) params with
    | none => rw [href] at hres; cases hres
    | some tup =>
      rcases tup with ⟨iri, jInd, pf⟩
      rw [href] at hres; dsimp only at hres
      cases hchk : (core.table.lookup (.nom (.named iri) true) == some jInd &&
          checkIntRefuteRoot core core.index res.state #[jInd] pf) with
      | false => rw [hchk] at hres; simp at hres
      | true =>
        rw [hchk] at hres; simp only [↓reduceIte, Option.some.injEq] at hres
        subst hres
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        refine ⟨fun _ => ?_, fun hc => by cases hc⟩
        rw [hmodels]
        exact coupledCheckIntRefute_ind_unsat core namedClasses hchk.1 hchk.2

/-- End-to-end kernel soundness and completeness of `classifyCoupled` under `datatypeMap`. -/
theorem classifyCoupled_sound_complete {o : Ontology} {namedClasses : List IRI} {numWorkers : Nat}
    {params : CoupledParams} {h : ClassHierarchy} (hcls : classifyCoupled o namedClasses numWorkers params = some h) :
    (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
    (h.consistent = true →
      Satisfiable datatypeMap o ∧
      (∀ c, c ∈ h.unsatisfiable ↔
        c ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  unfold classifyCoupled at hcls
  cases hallCore : namedClasses.all (fun c => isCoreClassIRI c && !usesAbsorbPrefix c) with
  | false => simp [hallCore] at hcls
  | true =>
    simp only [hallCore, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcls
    have hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false := by
      intro c hc
      have h1 := List.all_eq_true.mp hallCore c hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1
    cases hnorm : normalizeWithDefs (absorbOntology o) with
    | none => simp [hnorm] at hcls
    | some dp =>
      rcases dp with ⟨defs, p0⟩
      simp only [hnorm] at hcls
      cases hreal : problemUsesOwlReal p0 with
      | true => simp [hreal] at hcls
      | false =>
        simp only [hreal, Bool.false_eq_true, ↓reduceIte] at hcls
        let p := coupledNormalizeData p0
        have hmodels : Satisfiable datatypeMap o ↔ ∃ i : Interpretation datatypeMap, p.Models i := by
          rw [← absorbOntology_sat_iff o, normalizeWithDefs_sat_iff hnorm,
              coupled_problem_sat_iff_models, ← coupledNormalizeData_models_iff p0]
        have hunsatEq : ∀ c ∈ namedClasses,
            Entails datatypeMap o [.subClassOf (.named c) (.named nothing)] ↔
              ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes c x := by
          intro c hc
          obtain ⟨hcCore, hcPre⟩ := hclsCore c hc
          rw [← coupled_absorbOntology_entails_unsat_iff hcPre,
              coupled_normalizeWithDefs_entails_unsat_iff hnorm hcCore,
              ← coupledNormalizeData_entails_unsat_iff p0 c]
        have hsubEq : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
            Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
              ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x := by
          intro a ha b hb
          obtain ⟨haCore, haPre⟩ := hclsCore a ha
          obtain ⟨hbCore, hbPre⟩ := hclsCore b hb
          rw [← coupled_absorbOntology_entails_subClass_iff haPre hbPre,
              coupled_normalizeWithDefs_entails_subClass_iff hnorm haCore hbCore,
              ← coupledNormalizeData_entails_subClass_iff p0 a b]
        generalize hcoreDef : CoreTBox.build p (coupledCoreSeeds p namedClasses (aboxSeeds p)) = core at hcls
        generalize hresDef : runWithABox core namedClasses (aboxSeeds p) = runOut at hcls
        rcases runOut with ⟨namedArr, res, aboxStatus⟩
        have hresEq : (runWithABox core namedClasses (aboxSeeds p)).2.1 = res := by rw [hresDef]
        have haboxEq : (runWithABox core namedClasses (aboxSeeds p)).2.2 = aboxStatus := by rw [hresDef]
        dsimp only at hcls
        cases hinc : aboxStatus.inconsistent with
        | true =>
          simp only [hinc, ↓reduceIte, Option.some.injEq] at hcls
          subst hcls
          refine ⟨fun _ => ?_, fun hc => by cases hc⟩
          rw [hmodels]
          rintro ⟨i, hm⟩
          exact runWithABox_inconsistent_unsat core namedClasses (haboxEq ▸ hinc) i hm
        | false =>
          simp only [hinc, Bool.false_eq_true, ↓reduceIte] at hcls
          cases hcertCore : certifyCoreProblem core with
          | false => simp [hcertCore] at hcls
          | true =>
            simp only [hcertCore, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcls
            cases hallSat : (namedClasses.all fun a =>
                match coupledClassStatusAt core res a with
                | some (_, _, clashed, crit) => clashed || !crit
                | none => false) with
            | true =>
              -- Pure saturation fast path (or critical-ABox fallback)
              simp only [hallSat, ↓reduceIte] at hcls
              cases hfast : (certifySatClosed core res.state res.critical && coupledHasActiveNode res) with
              | false =>
                simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hcls
                rw [← hresEq] at hcls
                exact coupledResolveCritABox_spec core namedClasses numWorkers params hmodels hunsatEq hsubEq hclsCore hcertCore hcls
              | true =>
                simp only [hfast, ↓reduceIte, Option.some.injEq] at hcls
                subst hcls
                obtain ⟨hcertClosed, hactAny⟩ := Bool.and_eq_true_iff.mp hfast
                have hcertClosed' : certifySatClosed core
                    (runWithABox core namedClasses (aboxSeeds p)).2.1.state
                    (runWithABox core namedClasses (aboxSeeds p)).2.1.critical = true := hresEq ▸ hcertClosed
                have hsatO : Satisfiable datatypeMap o := by
                  rw [hmodels]
                  unfold coupledHasActiveNode coupledHasActiveNodeState at hactAny
                  obtain ⟨v, hvRange, hvAct⟩ := List.any_eq_true.mp hactAny
                  have hvLt : v < res.state.rep.size := List.mem_range.mp hvRange
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvAct
                  have hact : ActiveNode (runWithABox core namedClasses (aboxSeeds p)).2.1.state
                      (runWithABox core namedClasses (aboxSeeds p)).2.1.critical v := by
                    rw [hresEq]; exact ⟨hvLt, hvAct.2, hvAct.1⟩
                  exact certified_runWithABox_sat_of_active core namedClasses hcertCore hcertClosed' hact
                have hdecAt : ∀ a ∈ namedClasses,
                    ∃ idx v cl cr, coupledClassStatusAt core res a = some (idx, v, cl, cr) ∧
                      core.table.lookup (.lit a true) = some idx ∧
                      res.state.nodeOf[idx]? = some v ∧
                      v < res.state.rep.size ∧
                      cl = res.state.clashed.getD v false ∧
                      cr = res.critical.getD v false ∧
                      (cl = true ∨ cr = false) := by
                  intro a ha
                  have h1 := List.all_eq_true.mp hallSat a ha
                  cases hcs : coupledClassStatusAt core res a with
                  | none => rw [hcs] at h1; cases h1
                  | some tup =>
                    rcases tup with ⟨idx, v, cl, cr⟩
                    rw [hcs] at h1
                    unfold coupledClassStatusAt at hcs
                    cases hlk : core.table.lookup (.lit a true) with
                    | none => simp [hlk] at hcs
                    | some idx' =>
                      simp only [hlk] at hcs
                      cases hno : res.state.nodeOf[idx']? with
                      | none => simp [hno] at hcs
                      | some v' =>
                        simp only [hno] at hcs
                        split at hcs
                        · rename_i hvlt
                          simp only [Option.some.injEq, Prod.mk.injEq] at hcs
                          obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs
                          simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
                          exact ⟨idx', v', _, _, rfl, rfl, hno, hvlt, rfl, rfl, h1⟩
                        · cases hcs
                have hunsatIff : ∀ a ∈ namedClasses,
                    ((match coupledClassStatusAt core res a with
                      | some (_, _, clashed, _) => clashed
                      | none => false) = true) ↔
                    Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] := by
                  intro a ha
                  obtain ⟨idx, v, cl, cr, hcs, hlk, hno, hvlt, hclEq, hcrEq, hor⟩ := hdecAt a ha
                  rw [hcs, hunsatEq a ha]
                  constructor
                  · intro hclT i hm x hx
                    exact runWithABox_clashed_unsat core i hm namedClasses hlk (hresEq ▸ hno)
                      (hresEq ▸ (hclEq ▸ hclT)) x hx
                  · intro hunsat
                    cases hclB : cl with
                    | true => rfl
                    | false =>
                      have hcrF : cr = false := hor.resolve_left (by simp [hclB])
                      have hact : ActiveNode (runWithABox core namedClasses (aboxSeeds p)).2.1.state
                          (runWithABox core namedClasses (aboxSeeds p)).2.1.critical v := by
                        rw [hresEq]; exact ⟨hvlt, hcrEq ▸ hcrF, hclEq ▸ hclB⟩
                      obtain ⟨i, hm, x, hx⟩ :=
                        certified_runWithABox_noncritical_sat core namedClasses hcertCore hcertClosed'
                          hlk (hresEq ▸ hno) hact
                      exact False.elim (hunsat i hm x hx)
                refine ⟨fun hc => Bool.noConfusion hc, fun _ => ⟨hsatO, ?_, ?_⟩⟩
                · intro c
                  simp only [coupledBuildHierarchy, List.mem_filter]
                  exact ⟨fun ⟨hc, hcl⟩ => ⟨hc, (hunsatIff c hc).mp hcl⟩,
                         fun ⟨hc, he⟩ => ⟨hc, (hunsatIff c hc).mpr he⟩⟩
                · intro a b
                  simp only [coupledBuildHierarchy, List.mem_flatMap]
                  constructor
                  · rintro ⟨a', ha'Mem, hab⟩
                    by_cases hcl : (match coupledClassStatusAt core res a' with
                        | some (_, _, clashed, _) => clashed
                        | none => false) = true
                    · simp only [hcl, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
                      obtain ⟨b', hb'Mem, haEq, hbEq⟩ := hab
                      subst haEq hbEq
                      refine ⟨ha'Mem, hb'Mem, ?_⟩
                      have hunsatA := (hunsatIff a' ha'Mem).mp hcl
                      intro i hi
                      obtain ⟨assign, hsat⟩ := hunsatA i hi
                      refine ⟨assign, fun ax hax => ?_⟩
                      rw [List.mem_singleton.mp hax]
                      intro x hx
                      exact False.elim ((i.withAnonymous assign).nothingExt x
                        (hsat _ (List.mem_singleton_self _) x hx))
                    · have hclF : (match coupledClassStatusAt core res a' with
                          | some (_, _, clashed, _) => clashed
                          | none => false) = false := Bool.eq_false_iff.mpr hcl
                      simp only [hclF, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
                      obtain ⟨b', hb'Sub, haEq, hbEq⟩ := hab
                      subst haEq hbEq
                      obtain ⟨haCore, haPre⟩ := hclsCore a' ha'Mem
                      obtain ⟨idx, v, cl, cr, hcs, hlk, hno, hvlt, hclEq, hcrEq, hor⟩ := hdecAt a' ha'Mem
                      rw [hcs] at hb'Sub
                      have hsigB := subsumers_mem_signature core res (coupledBuildSigSet namedClasses) idx hb'Sub
                      have hbMem := (mem_coupledBuildSigSet namedClasses b').mp hsigB
                      refine ⟨ha'Mem, hbMem, ?_⟩
                      rw [hsubEq a' ha'Mem b' hbMem]
                      intro i hm x hx
                      exact runWithABox_subsumers_sound core i hm namedClasses
                        (coupledBuildSigSet namedClasses) hlk (hresEq ▸ hb'Sub) x hx
                  · rintro ⟨haMem, hbMem, hent⟩
                    refine ⟨a, haMem, ?_⟩
                    by_cases hcl : (match coupledClassStatusAt core res a with
                        | some (_, _, clashed, _) => clashed
                        | none => false) = true
                    · simp only [hcl, ↓reduceIte, List.mem_map]; exact ⟨b, hbMem, rfl⟩
                    · have hclF0 : (match coupledClassStatusAt core res a with
                          | some (_, _, clashed, _) => clashed
                          | none => false) = false := Bool.eq_false_iff.mpr hcl
                      simp only [hclF0, Bool.false_eq_true, ↓reduceIte, List.mem_map]
                      obtain ⟨hbCore, _⟩ := hclsCore b hbMem
                      obtain ⟨idx, v, cl, cr, hcs, hlk, hno, hvlt, hclEq, hcrEq, hor⟩ := hdecAt a haMem
                      rw [hcs] at hclF0 ⊢
                      have hcrF : cr = false := hor.resolve_left (by simp [hclF0])
                      have hact : ActiveNode (runWithABox core namedClasses (aboxSeeds p)).2.1.state
                          (runWithABox core namedClasses (aboxSeeds p)).2.1.critical v := by
                        rw [hresEq]; exact ⟨hvlt, hcrEq ▸ hcrF, hclEq ▸ hclF0⟩
                      have hentP : ∀ i : Interpretation datatypeMap, p.Models i →
                          ∀ x, i.classes a x → i.classes b x := (hsubEq a haMem b hbMem).mp hent
                      have hsigB := (mem_coupledBuildSigSet namedClasses b).mpr hbMem
                      have hsub := (certified_runWithABox_noncritical_subsumers_iff core namedClasses
                        (coupledBuildSigSet namedClasses) hcertCore hcertClosed' hlk (hresEq ▸ hno) hact
                        hbCore hsigB).mpr hentP
                      exact ⟨b, hresEq ▸ hsub, rfl⟩
            | false =>
              -- Coupled hybrid saturation + parallel tableau path (with critical-ABox support)
              simp only [hallSat, Bool.false_eq_true, ↓reduceIte] at hcls
              generalize hctxDef : buildLocalCertCtx core core.index res.state res.critical = ctx at hcls
              simp only [coupledPar2_eq] at hcls
              cases hctx : certLocalCertCtx core core.index res.state res.critical ctx with
              | false =>
                simp only [hctx, Bool.false_eq_true, ↓reduceIte] at hcls
                rw [← hresEq] at hcls
                exact coupledResolveCritABox_spec core namedClasses numWorkers params hmodels hunsatEq hsubEq hclsCore hcertCore hcls
              | true =>
                simp only [hctx, ↓reduceIte] at hcls
                rw [← hresEq] at hctx hcls
                exact coupledSolveWithBase_spec core namedClasses numWorkers params
                  (runWithABox core namedClasses (aboxSeeds p)).2.1.state
                  (runWithABox core namedClasses (aboxSeeds p)).2.1.critical ctx
                  hmodels hunsatEq hsubEq hclsCore hcertCore hctx (fun _ _ => rfl) hcls

end Sabrina.OWL2.Classifiers
