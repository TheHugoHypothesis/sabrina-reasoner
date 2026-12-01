import Sabrina.OWL2.Classification.SaturationClassifier
import Sabrina.OWL2.Tableau.V5.Search

/-! # V5.4 Certified Parallel Saturation + Exact Tableau Classifier

    Combines V2/V3 global saturation (`runWithABox` + `certifyCoreProblem` + `certifySatClosed`)
    with V5.1 certified local models (`checkLocalModel`), V5.2 certified UNSAT refutations
    (`checkIntRefuteRoot`), and V5.3 fast parallel tableau search (`solveV5` + `warmV5Cache`):

    1. Absorb, normalize, intern into `CoreTBox p` (including positive & negative class literals
       and `.max` filler duals).
    2. Run global saturation `runWithABox` once.
       - If ABox-inconsistent, return `consistent := false` immediately (V3a).
       - If all named classes are certified non-critical or clashed (with an active node),
         return the complete hierarchy with zero tableau work (V3a+V3b).
    3. Otherwise build and certify `LocalCertCtx` once, build read-only `V5SearchCtx`,
       warm `V5SubGraphCache` on directly critical nodes, and solve all critical classes in
       parallel (`Task.spawn` over chunks) with bulk non-subsumption harvesting.
    4. Merge certified answers deterministically in `namedClasses` order.

    Headline theorems (zero `sorry`, strictly standard axioms):
    - `classifyV5_sound_complete`: end-to-end soundness and completeness under `datatypeMap`.
    - `classifyV5_workers_eq`: output is independent of `numWorkers`.
-/

namespace Sabrina.OWL2.FastClassification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.RoleAbsorption
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification
open Sabrina.OWL2.SatGraph.V5
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-! ### 1. Local Parallel Map & Helpers -/

private def v5SpawnChunks {α β : Type} (chunk : Nat) (f : α → β) :
    Nat → List α → List (Task (List β))
  | 0, xs => [Task.pure (xs.map f)]
  | _ + 1, [] => []
  | workers + 1, x :: xs =>
    let (front, rest) := (x :: xs).splitAt chunk
    Task.spawn (fun () => front.map f) :: v5SpawnChunks chunk f workers rest

private theorem v5SpawnChunks_get {α β : Type} (chunk : Nat) (f : α → β)
    (workers : Nat) (xs : List α) :
    (v5SpawnChunks chunk f workers xs).flatMap Task.get = xs.map f := by
  induction workers generalizing xs with
  | zero => simp [v5SpawnChunks]
  | succ workers ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [v5SpawnChunks, List.splitAt_eq, List.flatMap_cons, Task.spawn, ih]
      rw [← List.map_append, List.take_append_drop]

private def v5MapParallel {α β : Type} (workers : Nat) (f : α → β) (xs : List α) : List β :=
  if workers ≤ 1 || xs.length ≤ 1 then xs.map f
  else
    let count := min workers xs.length
    let chunk := (xs.length + count - 1) / count
    (v5SpawnChunks chunk f count xs).flatMap Task.get

private theorem v5MapParallel_eq {α β : Type} (workers : Nat) (f : α → β) (xs : List α) :
    v5MapParallel workers f xs = xs.map f := by
  unfold v5MapParallel
  split
  · rfl
  · apply v5SpawnChunks_get

private def collectMaxDuals : Concept → List Concept
  | .max _ _ d => d.dual :: collectMaxDuals d
  | .conj a b | .disj a b => collectMaxDuals a ++ collectMaxDuals b
  | .some _ b | .all _ b | .min _ _ b => collectMaxDuals b
  | _ => []

private def v5CoreSeeds (p : Problem) (namedClasses : List IRI) (abox : ABoxSeeds) :
    List Concept :=
  .top ::
  namedClasses.map (fun a => .lit a true) ++
  namedClasses.map (fun a => .lit a false) ++
  abox.concepts ++
  p.tbox.flatMap (fun q => collectMaxDuals q.sub ++ collectMaxDuals q.sup)

private def v5BuildSigSet (namedClasses : List IRI) : Std.HashSet IRI :=
  namedClasses.foldl (fun s c => s.insert c) {}

private theorem mem_v5BuildSigSet_aux (xs : List IRI) (s : Std.HashSet IRI) (b : IRI) :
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

private theorem mem_v5BuildSigSet (namedClasses : List IRI) (b : IRI) :
    b ∈ v5BuildSigSet namedClasses ↔ b ∈ namedClasses := by
  unfold v5BuildSigSet
  rw [mem_v5BuildSigSet_aux]
  simp

private def v5ClassStatusAt (c : CoreTBox p) (res : Result) (a : IRI) :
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

private def v5HasActiveNode (res : Result) : Bool :=
  (List.range res.state.rep.size).any fun v =>
    !res.state.clashed.getD v false && !res.critical.getD v false

private def v5BuildHierarchy (namedClasses : List IRI)
    (isUnsat : IRI → Bool) (subsOf : IRI → Array IRI) : ClassHierarchy :=
  let unsat := namedClasses.filter isUnsat
  let subs := namedClasses.flatMap fun a =>
    if isUnsat a then namedClasses.map (a, ·)
    else (subsOf a).toList.map (a, ·)
  let (eqGroups, dpList) := Id.run do
    let unsatSet : Std.HashSet IRI := unsat.foldl (fun s c => s.insert c) {}
    let satClasses := namedClasses.filter fun c => !unsatSet.contains c
    let mut kSups : Std.HashMap IRI (Std.HashSet IRI) := {}
    for c in satClasses do
      let mut s : Std.HashSet IRI := ({} : Std.HashSet IRI).insert c
      for b in subsOf c do
        s := s.insert b
      kSups := kSups.insert c s
    let mut seenEq : Std.HashSet IRI := {}
    let mut eqs : Array (List IRI) := #[]
    for c in satClasses do
      if !seenEq.contains c then
        let ksC := kSups.getD c {}
        let grp := ksC.toList.filter fun d =>
          !unsatSet.contains d && (kSups.getD d {}).contains c
        let grp' := if grp.contains c then grp else c :: grp
        for d in grp' do
          seenEq := seenEq.insert d
        eqs := eqs.push grp'
    let mut dps : Array (IRI × List IRI) := #[]
    for c in satClasses do
      let ksC := kSups.getD c {}
      let strictSups := ksC.toList.filter fun p =>
        p != c && !unsatSet.contains p && !(kSups.getD p {}).contains c
      let direct := strictSups.filter fun p =>
        !strictSups.any fun mid =>
          mid != p && (kSups.getD mid {}).contains p && !(kSups.getD p {}).contains mid
      let parents := if direct.isEmpty then [thing] else direct
      dps := dps.push (c, parents)
    return (eqs.toList, dps.toList)
  {
    consistent := true
    classes := namedClasses
    unsatisfiable := unsat
    subsumptions := subs
    equivalences := eqGroups
    directParents := dpList
  }

/-! ### 2. Per-Class Certified Evidence (`V5ClassCert`) & Verification -/

/-- Certified resolution of a single named class `a` in `classifyV5`. -/
inductive V5ClassCert where
  | clashedSat
  | nonCritSat (idx : Nat) (subs : Array IRI)
  | critUnsat (idxA : Nat) (pf : IntRefute)
  | critSat (idxA : Nat) (satSubs : Array IRI) (models : Array LocalGraph)
      (extraSubs : Array (IRI × Nat × IntRefute))

/-- Extract all certified subsumers of a class from its `V5ClassCert`. -/
private def V5ClassCert.allSubs : V5ClassCert → Array IRI
  | .clashedSat => #[]
  | .nonCritSat _ subs => subs
  | .critUnsat _ _ => #[]
  | .critSat _ satSubs _ extraSubs =>
    extraSubs.foldl (init := satSubs) fun acc e => acc.push e.1

private def V5ClassCert.isUnsat : V5ClassCert → Bool
  | .clashedSat | .critUnsat _ _ => true
  | .nonCritSat _ _ | .critSat _ _ _ _ => false

/-- Check a single `V5ClassCert` for class `a` against the certified saturation context. -/
private def verifyClassCert (c : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (ctx : LocalCertCtx) (sig : Std.HashSet IRI) (a : IRI) : V5ClassCert → Bool
  | .clashedSat =>
    match v5ClassStatusAt c res a with
    | some (_, _, clashed, _) => clashed
    | none => false
  | .nonCritSat idx subs =>
    match v5ClassStatusAt c res a with
    | some (idx', _, clashed, crit) =>
      idx == idx' && !clashed && !crit && subs == subsumers c res sig idx
    | none => false
  | .critUnsat idxA pf =>
    c.table.lookup (.lit a true) == some idxA &&
    checkIntRefuteRoot c ix res.state #[idxA] pf
  | .critSat idxA satSubs models extraSubs =>
    c.table.lookup (.lit a true) == some idxA &&
    satSubs == subsumers c res sig idxA &&
    match models[0]? with
    | none => false
    | some g0 =>
      models.all (fun g =>
        (g.labels.getD 0 {}).contains idxA &&
        checkLocalModel c ix res.state res.critical ctx g) &&
      extraSubs.all (fun e =>
        sig.contains e.1 &&
        c.table.lookup (.lit e.1 false) == some e.2.1 &&
        checkIntRefuteRoot c ix res.state #[idxA, e.2.1] e.2.2) &&
      let knownSet : Std.HashSet IRI :=
        extraSubs.foldl (init := satSubs.foldl (fun s b => s.insert b) {}) fun acc e => acc.insert e.1
      (g0.labelList.getD 0 #[]).all fun j =>
        match c.concept j with
        | .lit b true =>
          !sig.contains b ||
          knownSet.contains b ||
          models.any fun g => !(g.labels.getD 0 {}).contains j
        | _ => true

/-- Untrusted worker function: resolve one named class `a` into a certified `V5ClassCert`.
    Reads only immutable `(c, sctx, cache, sig)` so it runs safely in parallel tasks. -/
private def solveOneClassV5 (c : CoreTBox p) (res : Result) (sctx : V5SearchCtx)
    (cache : V5SubGraphCache) (sig : Std.HashSet IRI) (a : IRI) : Option V5ClassCert := Id.run do
  match v5ClassStatusAt c res a with
  | some (_, _, true, _) =>
    return some .clashedSat
  | some (idx, _, false, false) =>
    return some (.nonCritSat idx (subsumers c res sig idx))
  | _ =>
    let some idxA := c.table.lookup (.lit a true) | return none
    let satSubs := subsumers c res sig idxA
    -- Phase 1: Satisfiability test for `a`
    match solveV5 c sctx #[idxA] cache with
    | .unsat pf =>
      return some (.critUnsat idxA pf)
    | .unknown =>
      return none
    | .sat g0 =>
      let mut models : Array LocalGraph := #[g0]
      let mut knownSet : Std.HashSet IRI := satSubs.foldl (fun s b => s.insert b) {}
      -- Harvest remaining candidate pairs from `g0.labelList[0]` (only classes in `g0` not in `satSubs`)
      let mut remaining : Array (IRI × Nat) := #[] -- (b, idxB)
      let mut seenRem : Std.HashSet IRI := {}
      for j in g0.labelList.getD 0 #[] do
        if let .lit b true := c.table.nodes.getD j .top then
          if sig.contains b && !knownSet.contains b && !seenRem.contains b then
            seenRem := seenRem.insert b
            remaining := remaining.push (b, j)
      -- Phase 2: Resolve leftover candidates (each SAT model bulk-refutes all absent candidates!)
      let mut extraSubs : Array (IRI × Nat × IntRefute) := #[]
      let mut idxRem := 0
      while idxRem < remaining.size do
        let (b, idxB) := remaining[idxRem]!
        idxRem := idxRem + 1
        -- Skip if already refuted by an earlier countermodel in `models`
        if models.any (fun g => !(g.labels.getD 0 {}).contains idxB) then
          continue
        let some idxNotB := c.table.lookup (.lit b false) | return none
        match solveV5 c sctx #[idxA, idxNotB] cache with
        | .sat g' =>
          models := models.push g'
        | .unsat pf =>
          extraSubs := extraSubs.push (b, idxNotB, pf)
          knownSet := knownSet.insert b
        | .unknown =>
          return none
      return some (.critSat idxA satSubs models extraSubs)

/-- Worker wrapper: solve class `a` and immediately check its certificate via `verifyClassCert`
    so verification runs in parallel across all workers with zero main-thread re-checking. -/
private def v5SolveAndVerify (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (ctx : LocalCertCtx) (sig : Std.HashSet IRI) (solveFn : IRI → Option V5ClassCert)
    (a : IRI) : Option V5ClassCert :=
  match solveFn a with
  | some cert => if verifyClassCert core ix res ctx sig a cert then some cert else none
  | none => none

/-- Check that every class has a verified certificate, check consistency, and build the
    deterministic `ClassHierarchy` from `certsList`. -/
private def v5Finalize (res : Result) (namedClasses : List IRI)
    (certsList : List (IRI × Option V5ClassCert)) : Option ClassHierarchy :=
  let allOk := certsList.all fun ac => ac.2.isSome
  if !allOk then none
  else
    let consistentOk :=
      v5HasActiveNode res ||
      certsList.any fun ac =>
        match ac.2 with
        | some (.critSat _ _ _ _) => true
        | _ => false
    if !consistentOk then none
    else
      let certMap : Std.HashMap IRI V5ClassCert :=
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
      some (v5BuildHierarchy namedClasses isUnsat subsOf)

/-- Certified parallel V5 classifier (`classifyV5`):
    - Returns `some h` with kernel-checked soundness & completeness (`classifyV5_sound_complete`)
      when every class in `namedClasses` is settled via saturation + V5 local models / UNSAT proofs.
    - Returns `none` cleanly if any class or consistency check cannot be certified (caller falls back). -/
def classifyV5 (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat := 8) :
    Option ClassHierarchy :=
  if !namedClasses.all (fun c => isCoreClassIRI c && !usesAbsorbPrefix c) then none
  else
    let absorbed := absorbOntology o
    match normalizeWithDefs absorbed with
    | none => none
    | some (_, p) =>
      if problemUsesOwlReal p then none
      else
        let abox := aboxSeeds p
        let core := CoreTBox.build p (v5CoreSeeds p namedClasses abox)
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
          let sig := v5BuildSigSet namedClasses
          -- Fast path: if all classes are already clashed or non-critical in saturation,
          -- certify `SatClosed` directly without building `LocalCertCtx` / `V5SearchCtx`!
          let allSatDecided := namedClasses.all fun a =>
            match v5ClassStatusAt core res a with
            | some (_, _, clashed, crit) => clashed || !crit
            | none => false
          if allSatDecided then
            if !certifySatClosed core res.state res.critical || !v5HasActiveNode res then none
            else
              let isUnsat := fun a =>
                match v5ClassStatusAt core res a with
                | some (_, _, clashed, _) => clashed
                | none => false
              let subsOf := fun a =>
                match v5ClassStatusAt core res a with
                | some (idx, _, _, _) => subsumers core res sig idx
                | none => #[]
              some (v5BuildHierarchy namedClasses isUnsat subsOf)
          else
            let ix := core.index
            let ctx := buildLocalCertCtx core ix res.state res.critical
            if !certLocalCertCtx core ix res.state res.critical ctx then
              none
            else
              let sctx := buildV5SearchCtx core ix res.state res.critical ctx
              let cache := warmV5Cache core sctx
              let certsList : List (IRI × Option V5ClassCert) :=
                v5MapParallel numWorkers
                  (fun a => (a, v5SolveAndVerify core ix res ctx sig
                    (solveOneClassV5 core res sctx cache sig) a)) namedClasses
              v5Finalize res namedClasses certsList

/-! ### 3. Worker-Count Invariance (`classifyV5_workers_eq`) -/

/-- `classifyV5` produces the exact same result regardless of `numWorkers`. -/
theorem classifyV5_workers_eq (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat) :
    classifyV5 o namedClasses numWorkers = classifyV5 o namedClasses 1 := by
  unfold classifyV5
  simp only [v5MapParallel_eq]

/-! ### 4. End-to-End Soundness & Completeness (`classifyV5_sound_complete`) -/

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

private theorem v5_absorbOntology_entails_subClass_iff {o : Ontology} {a b : IRI}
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

private theorem v5_entails_unsat_iff_not_sat_witness (O : Ontology) (a : IRI) :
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

private theorem v5_absorbOntology_entails_unsat_iff {o : Ontology} {a : IRI}
    (ha : usesAbsorbPrefix a = false) :
    Entails datatypeMap (absorbOntology o) [.subClassOf (.named a) (.named nothing)] ↔
      Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] := by
  rw [v5_entails_unsat_iff_not_sat_witness, v5_entails_unsat_iff_not_sat_witness]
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

private theorem v5_problem_sat_iff_models {p : Problem} :
    Satisfiable datatypeMap p.toOntology ↔ ∃ i : Interpretation datatypeMap, p.Models i := by
  constructor
  · rintro ⟨i, assign, hsat⟩
    exact ⟨i.withAnonymous assign, (satisfies_toOntology_iff _ p).mp hsat⟩
  · rintro ⟨i, hm⟩
    exact ⟨i, satisfies_models ((satisfies_toOntology_iff i p).mpr hm)⟩

private theorem v5_coreClassIRI_beq_false {a : IRI} (ha : isCoreClassIRI a = true) :
    (a == thing) = false ∧ (a == nothing) = false := by
  unfold isCoreClassIRI at ha
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
  exact ⟨beq_false_of_ne ha.1, beq_false_of_ne ha.2⟩

private theorem v5_normalizeWithDefs_entails_subClass_iff {o : Ontology} {defs : DatatypeDefs}
    {p : Problem} (hnorm : normalizeWithDefs o = some (defs, p))
    {a b : IRI} (ha : isCoreClassIRI a = true) (hb : isCoreClassIRI b = true) :
    Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
      ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x := by
  obtain ⟨haT, haN⟩ := v5_coreClassIRI_beq_false ha
  obtain ⟨hbT, hbN⟩ := v5_coreClassIRI_beq_false hb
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

private theorem v5_normalizeWithDefs_entails_unsat_iff {o : Ontology} {defs : DatatypeDefs}
    {p : Problem} (hnorm : normalizeWithDefs o = some (defs, p))
    {a : IRI} (ha : isCoreClassIRI a = true) :
    Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] ↔
      ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x := by
  obtain ⟨haT, haN⟩ := v5_coreClassIRI_beq_false ha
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
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1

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
    (f : IRI → Option V5ClassCert) (P : IRI → V5ClassCert → Bool)
    (hall : (namedClasses.map fun a => (a, f a)).all
      (fun ac => match ac.2 with | some cert => P ac.1 cert | none => false) = true) :
    let m : Std.HashMap IRI V5ClassCert :=
      (namedClasses.map fun a => (a, f a)).foldl (init := {}) fun m ac =>
        match ac.2 with | some cert => m.insert ac.1 cert | none => m
    ∀ a ∈ namedClasses, ∃ cert, m[a]? = some cert ∧ P a cert = true := by
  have hstep : ∀ (xs : List IRI) (init : Std.HashMap IRI V5ClassCert),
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

private theorem verifyClassCert_spec {p : Problem} (core : CoreTBox p)
    (namedClasses : List IRI) (ctx : LocalCertCtx)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index (runWithABox core namedClasses (aboxSeeds p)).2.1.state
      (runWithABox core namedClasses (aboxSeeds p)).2.1.critical ctx = true)
    {a : IRI} (_haMem : a ∈ namedClasses) {cert : V5ClassCert}
    (hvc : verifyClassCert core core.index (runWithABox core namedClasses (aboxSeeds p)).2.1
      ctx (v5BuildSigSet namedClasses) a cert = true) :
    (cert.isUnsat = true ↔
      ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
    (cert.isUnsat = false →
      (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
      (∀ b, b ∈ cert.allSubs.toList ↔
        b ∈ namedClasses ∧
        ∀ i : Interpretation datatypeMap, p.Models i →
          ∀ x, i.classes a x → i.classes b x)) := by
  let res := (runWithABox core namedClasses (aboxSeeds p)).2.1
  let sig := v5BuildSigSet namedClasses
  have hcertClosed : certifySatClosed core res.state res.critical = true :=
    certLocalCertCtx_satClosed hctx
  have hcoreP : CoreProblem core := certifyCoreProblem_sound core hcertCore
  cases cert with
  | clashedSat =>
    unfold verifyClassCert at hvc
    cases hcs : v5ClassStatusAt core res a with
    | none => rw [hcs] at hvc; cases hvc
    | some tup =>
      rcases tup with ⟨idx, v, cl, cr⟩
      rw [hcs] at hvc
      unfold v5ClassStatusAt at hcs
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
    cases hcs : v5ClassStatusAt core res a with
    | none => rw [hcs] at hvc; cases hvc
    | some tup =>
      rcases tup with ⟨idx', v, cl, cr⟩
      rw [hcs] at hvc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hvc
      obtain ⟨⟨⟨rfl, hclF⟩, hcrF⟩, rfl⟩ := hvc
      unfold v5ClassStatusAt at hcs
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
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs
            have hact : ActiveNode res.state res.critical v0 := ⟨hvlt, hcrF, hclF⟩
            have hsatA := certified_runWithABox_noncritical_sat core namedClasses
              hcertCore hcertClosed hlk hno hact
            refine ⟨⟨(fun h => by cases h), (fun hunsat => by
              obtain ⟨i, hm, x, hx⟩ := hsatA; exact False.elim (hunsat i hm x hx))⟩,
              fun _ => ⟨hsatA, fun b => ?_⟩⟩
            constructor
            · intro hb
              have hsigB := subsumers_mem_signature core res sig idx0 hb
              exact ⟨(mem_v5BuildSigSet namedClasses b).mp hsigB,
                fun i hm x hx => runWithABox_subsumers_sound core i hm namedClasses sig hlk hb x hx⟩
            · rintro ⟨hbMem, hent⟩
              obtain ⟨hbCore, _⟩ := hclsCore b hbMem
              have hsigB := (mem_v5BuildSigSet namedClasses b).mpr hbMem
              exact (certified_runWithABox_noncritical_subsumers_iff core namedClasses sig
                hcertCore hcertClosed hlk hno hact hbCore hsigB).mpr hent
          · cases hcs
  | critUnsat idxA pf =>
    unfold verifyClassCert at hvc
    simp only [Bool.and_eq_true, beq_iff_eq] at hvc
    exact ⟨⟨fun _ => checkIntRefute_unsat core namedClasses hvc.1 hvc.2,
      fun _ => rfl⟩, fun h => by cases h⟩
  | critSat idxA satSubs models extraSubs =>
    unfold verifyClassCert at hvc
    simp only [Bool.and_eq_true, beq_iff_eq] at hvc
    obtain ⟨⟨hlkA, rfl⟩, hmod⟩ := hvc
    cases hg0 : models[0]? with
    | none => rw [hg0] at hmod; cases hmod
    | some g0 =>
      rw [hg0] at hmod
      simp only [Bool.and_eq_true] at hmod
      obtain ⟨⟨hmodsAll, hextraAll⟩, hcompAll⟩ := hmod
      have hg0Mem : g0 ∈ models.toList := by
        have h0lt : 0 < models.size := by
          cases hlt : decide (0 < models.size) with
          | true => exact decide_eq_true_eq.mp hlt
          | false =>
            rw [Array.getElem?_eq_none (Nat.le_of_not_lt (decide_eq_false_iff_not.mp hlt))] at hg0
            cases hg0
        rw [Array.getElem?_eq_getElem h0lt, Option.some.injEq] at hg0
        subst hg0; exact Array.mem_def.mp (Array.getElem_mem h0lt)
      have hg0Ok := Bool.and_eq_true_iff.mp (array_all_sound' hmodsAll g0 hg0Mem)
      have hsatA : ∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x :=
        (checkLocalModel_sat_and_nonEntails core hcertCore hctx hg0Ok.2).2.1 a idxA
          hlkA (Std.HashSet.contains_iff_mem.mp hg0Ok.1)
      refine ⟨⟨(fun h => by cases h), (fun hunsat => by
        obtain ⟨i, hm, x, hx⟩ := hsatA; exact False.elim (hunsat i hm x hx))⟩,
        fun _ => ⟨hsatA, fun b => ?_⟩⟩
      simp only [V5ClassCert.allSubs]
      rw [← Array.foldl_toList, mem_foldl_push_extra]
      constructor
      · rintro (hbSat | ⟨e, heMem, rfl⟩)
        · have hsigB := subsumers_mem_signature core res sig idxA hbSat
          exact ⟨(mem_v5BuildSigSet namedClasses b).mp hsigB,
            fun i hm x hx => runWithABox_subsumers_sound core i hm namedClasses sig hlkA hbSat x hx⟩
        · have heOk := array_all_sound' hextraAll e heMem
          simp only [Bool.and_eq_true, beq_iff_eq] at heOk
          exact ⟨(mem_v5BuildSigSet namedClasses e.1).mp (Std.HashSet.contains_iff_mem.mp heOk.1.1),
            checkIntRefute_entails core namedClasses hlkA heOk.1.2 heOk.2⟩
      · rintro ⟨hbMem, hent⟩
        obtain ⟨hbCore, _⟩ := hclsCore b hbMem
        have hsigB := (mem_v5BuildSigSet namedClasses b).mpr hbMem
        have hidxInAll : ∀ g ∈ models.toList,
            ∃ idxB, core.table.lookup (.lit b true) = some idxB ∧ idxB ∈ g.labels.getD 0 {} := by
          intro g hgMem
          have hgOk := Bool.and_eq_true_iff.mp (array_all_sound' hmodsAll g hgMem)
          apply Classical.byContradiction
          intro hnone
          have hnot : ∀ idxB, core.table.lookup (.lit b true) = some idxB →
              idxB ∉ g.labels.getD 0 {} := fun idxB hlk hmem => hnone ⟨idxB, hlk, hmem⟩
          exact (checkLocalModel_sat_and_nonEntails core hcertCore hctx hgOk.2).2.2
            a idxA hlkA (Std.HashSet.contains_iff_mem.mp hgOk.1) b hbCore hnot hent
        obtain ⟨idxB, hlkB, hidxB0⟩ := hidxInAll g0 hg0Mem
        have hidxBInAll : ∀ g ∈ models.toList, idxB ∈ g.labels.getD 0 {} := by
          intro g hgMem
          obtain ⟨idxB', hlkB', hmem'⟩ := hidxInAll g hgMem
          have heq : idxB' = idxB := Option.some.inj (hlkB'.symm.trans hlkB)
          exact heq ▸ hmem'
        have hcl0 := checkLocalModel_satClosed core hcoreP hctx hg0Ok.2
        have hstCl := certifySatClosed_sound core hcoreP hcertClosed
        have hglabS : g0.labels.size = g0.rep.size := by
          have h1 := hcl0.labelsSize
          have h2 := hstCl.labelsSize
          dsimp only [res] at h2
          simp only [graftState, Array.size_append] at h1; omega
        have hgllS : g0.labelList.size = g0.rep.size := by
          have h1 := hcl0.labelListSize
          have h2 := hstCl.labelListSize
          dsimp only [res] at h2
          simp only [graftState, Array.size_append] at h1; omega
        have hm0Pos : 0 < g0.rep.size := Nat.pos_of_ne_zero fun hz => by
          have h1 := hg0Ok.2; unfold checkLocalModel at h1; simp [hz] at h1
        have hcrLe : res.critical.size ≤ res.state.rep.size := Nat.le_of_eq hstCl.critSize
        have hclLe : res.state.clashed.size ≤ res.state.rep.size := Nat.le_of_eq hstCl.clashedSize
        have hlbLe : res.state.labels.size ≤ res.state.rep.size := Nat.le_of_eq hstCl.labelsSize
        have hllLe : res.state.labelList.size ≤ res.state.rep.size := Nat.le_of_eq hstCl.labelListSize
        have hv₀Act : ActiveNode (graftState res.state g0) (graftCrit res.critical g0)
            res.state.rep.size := by
          unfold ActiveNode graftState graftCrit
          refine ⟨by simp; omega, ?_, ?_⟩
          · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
                (by simp [hstCl.critSize]; omega)]
            simp [Array.getElem_append_right hcrLe, hstCl.critSize]
          · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
                (by simp [hstCl.clashedSize]; omega)]
            simp [Array.getElem_append_right hclLe, hstCl.clashedSize]
        have hlab0Eq : (graftState res.state g0).labels.getD res.state.rep.size {} =
            g0.labels.getD 0 {} := by
          simp only [graftState]
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (by simp [hstCl.labelsSize, hglabS]; omega),
              Array.getElem?_eq_getElem (by omega)]
          simp [Array.getElem_append_right hlbLe, hstCl.labelsSize]
        have hll0Eq : (graftState res.state g0).labelList.getD res.state.rep.size #[] =
            g0.labelList.getD 0 #[] := by
          simp only [graftState]
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (by simp [hstCl.labelListSize, hgllS]; omega),
              Array.getElem?_eq_getElem (by omega)]
          simp [Array.getElem_append_right hllLe, hstCl.labelListSize]
        have hidxBInLL : idxB ∈ (g0.labelList.getD 0 #[]).toList := by
          have hiff := hcl0.labelListIff res.state.rep.size hv₀Act idxB
          rw [hll0Eq, hlab0Eq] at hiff
          exact hiff.mpr hidxB0
        have hidxBCpt : core.concept idxB = .lit b true :=
          core.concept_eq_of_getElem? (Table.lookup_spec hlkB)
        have hchkB := array_all_sound' hcompAll idxB hidxBInLL
        rw [hidxBCpt] at hchkB; dsimp only at hchkB
        rw [Std.HashSet.contains_iff_mem.mpr hsigB, Bool.not_true, Bool.false_or] at hchkB
        have hnotAny : (models.any fun g => !(g.labels.getD 0 {}).contains idxB) = false := by
          cases hany : (models.any fun g => !(g.labels.getD 0 {}).contains idxB) with
          | false => rfl
          | true =>
            obtain ⟨k, hklt, hkc⟩ := Array.any_eq_true.mp hany
            have hgMem : models[k] ∈ models.toList := Array.mem_def.mp (Array.getElem_mem hklt)
            rw [Std.HashSet.contains_iff_mem.mpr (hidxBInAll models[k] hgMem)] at hkc
            cases hkc
        rw [hnotAny, Bool.or_false] at hchkB
        have hmemK := Std.HashSet.contains_iff_mem.mp hchkB
        rw [← Array.foldl_toList, mem_foldl_insert_extra, ← Array.foldl_toList,
            mem_foldl_insert_set'] at hmemK
        rcases hmemK with (h0 | hsat) | hex
        · simp at h0
        · exact .inl hsat
        · exact .inr hex

private theorem v5Finalize_spec {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (ctx : LocalCertCtx)
    (solveFn : IRI → Option V5ClassCert) {h : ClassHierarchy}
    (hnorm : normalizeWithDefs (absorbOntology o) = some (defs, p))
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index (runWithABox core namedClasses (aboxSeeds p)).2.1.state
      (runWithABox core namedClasses (aboxSeeds p)).2.1.critical ctx = true)
    (hfin : v5Finalize (runWithABox core namedClasses (aboxSeeds p)).2.1 namedClasses
      (namedClasses.map fun a => (a, v5SolveAndVerify core core.index
        (runWithABox core namedClasses (aboxSeeds p)).2.1 ctx (v5BuildSigSet namedClasses) solveFn a)) = some h) :
    (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
    (h.consistent = true →
      Satisfiable datatypeMap o ∧
      (∀ c, c ∈ h.unsatisfiable ↔
        c ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  let res := (runWithABox core namedClasses (aboxSeeds p)).2.1
  let sig := v5BuildSigSet namedClasses
  let vf := v5SolveAndVerify core core.index res ctx sig solveFn
  have hcertClosed : certifySatClosed core res.state res.critical = true :=
    certLocalCertCtx_satClosed hctx
  unfold v5Finalize at hfin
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
        | some cert => verifyClassCert core core.index res ctx sig ac.1 cert
        | none => false) = true := by
      rw [List.all_eq_true]
      intro ac hac
      have hsome := List.all_eq_true.mp hallSome ac hac
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hac
      dsimp only [vf, v5SolveAndVerify] at hsome ⊢
      cases hsol : solveFn a with
      | none => simp [hsol] at hsome
      | some cert =>
        simp only [hsol] at hsome ⊢
        cases hvc : verifyClassCert core core.index res ctx sig a cert with
        | false => simp [hvc] at hsome
        | true => simp [hvc]
    cases hcons : (v5HasActiveNode res ||
        (namedClasses.map fun a => (a, vf a)).any fun ac =>
          match ac.2 with | some (.critSat _ _ _ _) => true | _ => false) with
    | false =>
      change (if !(v5HasActiveNode res ||
        List.any (namedClasses.map fun a => (a, vf a)) fun ac =>
          match ac.2 with | some (.critSat _ _ _ _) => true | _ => false)
        then none else _) = some h at hfin
      rw [hcons] at hfin; simp at hfin
    | true =>
      change (if !(v5HasActiveNode res ||
        List.any (namedClasses.map fun a => (a, vf a)) fun ac =>
          match ac.2 with | some (.critSat _ _ _ _) => true | _ => false)
        then none else _) = some h at hfin
      rw [hcons, Bool.not_true, ite_eq_right (by decide)] at hfin
      injection hfin with hfinEq
      subst hfinEq
      have hmapSpec := certMap_lookup_of_allOk namedClasses vf
        (fun a cert => verifyClassCert core core.index res ctx sig a cert) hallOk
      have hsatO : Satisfiable datatypeMap o := by
        rw [← absorbOntology_sat_iff o, normalizeWithDefs_sat_iff hnorm, v5_problem_sat_iff_models]
        rcases Bool.or_eq_true_iff.mp hcons with hactAny | hcritAny
        · unfold v5HasActiveNode at hactAny
          obtain ⟨v, hvRange, hvAct⟩ := List.any_eq_true.mp hactAny
          have hvLt : v < res.state.rep.size := List.mem_range.mp hvRange
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvAct
          exact certified_runWithABox_sat_of_active core namedClasses hcertCore hcertClosed
            ⟨hvLt, hvAct.2, hvAct.1⟩
        · obtain ⟨ac, hacMem, hacSat⟩ := List.any_eq_true.mp hcritAny
          have hvc := List.all_eq_true.mp hallOk ac hacMem
          obtain ⟨a, haMem, rfl⟩ := List.mem_map.mp hacMem
          cases hsol : vf a with
          | none => rw [hsol] at hacSat; cases hacSat
          | some cert =>
            rw [hsol] at hacSat hvc
            cases cert with
            | critSat idxA satSubs models extraSubs =>
              obtain ⟨i, hm, _, _⟩ := (verifyClassCert_spec core namedClasses ctx hclsCore hcertCore hctx haMem hvc).2 rfl |>.1
              exact ⟨i, hm⟩
            | _ => cases hacSat
      refine ⟨fun hc => Bool.noConfusion hc, fun _ => ⟨hsatO, ?_, ?_⟩⟩
      · intro c
        simp only [v5BuildHierarchy, List.mem_filter]
        constructor
        · rintro ⟨hcMem, hcl⟩
          obtain ⟨hcCore, hcPre⟩ := hclsCore c hcMem
          obtain ⟨cert, hget, hvc⟩ := hmapSpec c hcMem
          rw [hget] at hcl
          refine ⟨hcMem, ?_⟩
          rw [← v5_absorbOntology_entails_unsat_iff hcPre,
              v5_normalizeWithDefs_entails_unsat_iff hnorm hcCore]
          exact (verifyClassCert_spec core namedClasses ctx hclsCore hcertCore hctx hcMem hvc).1.mp hcl
        · rintro ⟨hcMem, hent⟩
          obtain ⟨hcCore, hcPre⟩ := hclsCore c hcMem
          obtain ⟨cert, hget, hvc⟩ := hmapSpec c hcMem
          rw [← v5_absorbOntology_entails_unsat_iff hcPre,
              v5_normalizeWithDefs_entails_unsat_iff hnorm hcCore] at hent
          exact ⟨hcMem, by rw [hget]; exact (verifyClassCert_spec core namedClasses ctx hclsCore hcertCore hctx hcMem hvc).1.mpr hent⟩
      · intro a b
        simp only [v5BuildHierarchy, List.mem_flatMap]
        constructor
        · rintro ⟨a', ha'Mem, hab⟩
          obtain ⟨cert, hget, hvc⟩ := hmapSpec a' ha'Mem
          rw [hget] at hab
          by_cases hu : cert.isUnsat = true
          · simp only [hu, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
            obtain ⟨b', hb'Mem, haEq, hbEq⟩ := hab
            subst haEq hbEq
            obtain ⟨haCore, haPre⟩ := hclsCore a' ha'Mem
            obtain ⟨hbCore, hbPre⟩ := hclsCore b' hb'Mem
            refine ⟨ha'Mem, hb'Mem, ?_⟩
            rw [← v5_absorbOntology_entails_subClass_iff haPre hbPre,
                v5_normalizeWithDefs_entails_subClass_iff hnorm haCore hbCore]
            intro i hm x hx
            exact False.elim ((verifyClassCert_spec core namedClasses ctx hclsCore hcertCore hctx ha'Mem hvc).1.mp hu i hm x hx)
          · have huF : cert.isUnsat = false := Bool.eq_false_iff.mpr hu
            simp only [huF, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
            obtain ⟨b', hb'Sub, haEq, hbEq⟩ := hab
            subst haEq hbEq
            obtain ⟨hbMem, hentP⟩ := ((verifyClassCert_spec core namedClasses ctx hclsCore hcertCore hctx ha'Mem hvc).2 huF).2 b' |>.mp hb'Sub
            obtain ⟨haCore, haPre⟩ := hclsCore a' ha'Mem
            obtain ⟨hbCore, hbPre⟩ := hclsCore b' hbMem
            refine ⟨ha'Mem, hbMem, ?_⟩
            rw [← v5_absorbOntology_entails_subClass_iff haPre hbPre,
                v5_normalizeWithDefs_entails_subClass_iff hnorm haCore hbCore]
            exact hentP
        · rintro ⟨haMem, hbMem, hent⟩
          obtain ⟨cert, hget, hvc⟩ := hmapSpec a haMem
          refine ⟨a, haMem, ?_⟩
          rw [hget]
          by_cases hu : cert.isUnsat = true
          · simp only [hu, ↓reduceIte, List.mem_map]; exact ⟨b, hbMem, rfl⟩
          · have huF : cert.isUnsat = false := Bool.eq_false_iff.mpr hu
            simp only [huF, Bool.false_eq_true, ↓reduceIte, List.mem_map]
            obtain ⟨haCore, haPre⟩ := hclsCore a haMem
            obtain ⟨hbCore, hbPre⟩ := hclsCore b hbMem
            rw [← v5_absorbOntology_entails_subClass_iff haPre hbPre,
                v5_normalizeWithDefs_entails_subClass_iff hnorm haCore hbCore] at hent
            exact ⟨b, ((verifyClassCert_spec core namedClasses ctx hclsCore hcertCore hctx haMem hvc).2 huF).2 b |>.mpr ⟨hbMem, hent⟩, rfl⟩

/-- End-to-end kernel soundness and completeness of `classifyV5` under `datatypeMap`. -/
theorem classifyV5_sound_complete {o : Ontology} {namedClasses : List IRI} {numWorkers : Nat}
    {h : ClassHierarchy} (hcls : classifyV5 o namedClasses numWorkers = some h) :
    (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
    (h.consistent = true →
      Satisfiable datatypeMap o ∧
      (∀ c, c ∈ h.unsatisfiable ↔
        c ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  unfold classifyV5 at hcls
  simp only [v5MapParallel_eq] at hcls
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
      rcases dp with ⟨defs, p⟩
      simp only [hnorm] at hcls
      cases hreal : problemUsesOwlReal p with
      | true => simp [hreal] at hcls
      | false =>
        simp only [hreal, Bool.false_eq_true, ↓reduceIte] at hcls
        generalize hcoreDef : CoreTBox.build p (v5CoreSeeds p namedClasses (aboxSeeds p)) = core at hcls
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
          rw [← absorbOntology_sat_iff o, normalizeWithDefs_sat_iff hnorm, v5_problem_sat_iff_models]
          rintro ⟨i, hm⟩
          exact runWithABox_inconsistent_unsat core namedClasses (haboxEq ▸ hinc) i hm
        | false =>
          simp only [hinc, Bool.false_eq_true, ↓reduceIte] at hcls
          cases hcertCore : certifyCoreProblem core with
          | false => simp [hcertCore] at hcls
          | true =>
            simp only [hcertCore, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcls
            cases hallSat : (namedClasses.all fun a =>
                match v5ClassStatusAt core res a with
                | some (_, _, clashed, crit) => clashed || !crit
                | none => false) with
            | true =>
              -- Pure saturation fast path
              simp only [hallSat, ↓reduceIte] at hcls
              cases hcertClosed : certifySatClosed core res.state res.critical with
              | false => simp [hcertClosed] at hcls
              | true =>
                cases hactAny : v5HasActiveNode res with
                | false => simp [hcertClosed, hactAny] at hcls
                | true =>
                  simp only [hcertClosed, hactAny, Bool.not_true, Bool.or_self, Bool.false_eq_true,
                    ↓reduceIte, Option.some.injEq] at hcls
                  subst hcls
                  have hcertClosed' : certifySatClosed core
                      (runWithABox core namedClasses (aboxSeeds p)).2.1.state
                      (runWithABox core namedClasses (aboxSeeds p)).2.1.critical = true := hresEq ▸ hcertClosed
                  have hsatO : Satisfiable datatypeMap o := by
                    rw [← absorbOntology_sat_iff o, normalizeWithDefs_sat_iff hnorm, v5_problem_sat_iff_models]
                    unfold v5HasActiveNode at hactAny
                    obtain ⟨v, hvRange, hvAct⟩ := List.any_eq_true.mp hactAny
                    have hvLt : v < res.state.rep.size := List.mem_range.mp hvRange
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvAct
                    have hact : ActiveNode (runWithABox core namedClasses (aboxSeeds p)).2.1.state
                        (runWithABox core namedClasses (aboxSeeds p)).2.1.critical v := by
                      rw [hresEq]; exact ⟨hvLt, hvAct.2, hvAct.1⟩
                    exact certified_runWithABox_sat_of_active core namedClasses hcertCore hcertClosed' hact
                  have hdecAt : ∀ a ∈ namedClasses,
                      ∃ idx v cl cr, v5ClassStatusAt core res a = some (idx, v, cl, cr) ∧
                        core.table.lookup (.lit a true) = some idx ∧
                        res.state.nodeOf[idx]? = some v ∧
                        v < res.state.rep.size ∧
                        cl = res.state.clashed.getD v false ∧
                        cr = res.critical.getD v false ∧
                        (cl = true ∨ cr = false) := by
                    intro a ha
                    have h1 := List.all_eq_true.mp hallSat a ha
                    cases hcs : v5ClassStatusAt core res a with
                    | none => rw [hcs] at h1; cases h1
                    | some tup =>
                      rcases tup with ⟨idx, v, cl, cr⟩
                      rw [hcs] at h1
                      unfold v5ClassStatusAt at hcs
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
                      ((match v5ClassStatusAt core res a with
                        | some (_, _, clashed, _) => clashed
                        | none => false) = true) ↔
                      Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] := by
                    intro a ha
                    obtain ⟨haCore, haPre⟩ := hclsCore a ha
                    obtain ⟨idx, v, cl, cr, hcs, hlk, hno, hvlt, hclEq, hcrEq, hor⟩ := hdecAt a ha
                    rw [hcs, ← v5_absorbOntology_entails_unsat_iff haPre,
                      v5_normalizeWithDefs_entails_unsat_iff hnorm haCore]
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
                    simp only [v5BuildHierarchy, List.mem_filter]
                    exact ⟨fun ⟨hc, hcl⟩ => ⟨hc, (hunsatIff c hc).mp hcl⟩,
                           fun ⟨hc, he⟩ => ⟨hc, (hunsatIff c hc).mpr he⟩⟩
                  · intro a b
                    simp only [v5BuildHierarchy, List.mem_flatMap]
                    constructor
                    · rintro ⟨a', ha'Mem, hab⟩
                      by_cases hcl : (match v5ClassStatusAt core res a' with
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
                      · have hclF : (match v5ClassStatusAt core res a' with
                            | some (_, _, clashed, _) => clashed
                            | none => false) = false := Bool.eq_false_iff.mpr hcl
                        simp only [hclF, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
                        obtain ⟨b', hb'Sub, haEq, hbEq⟩ := hab
                        subst haEq hbEq
                        obtain ⟨haCore, haPre⟩ := hclsCore a' ha'Mem
                        obtain ⟨idx, v, cl, cr, hcs, hlk, hno, hvlt, hclEq, hcrEq, hor⟩ := hdecAt a' ha'Mem
                        rw [hcs] at hb'Sub
                        have hsigB := subsumers_mem_signature core res (v5BuildSigSet namedClasses) idx hb'Sub
                        have hbMem := (mem_v5BuildSigSet namedClasses b').mp hsigB
                        obtain ⟨hbCore, hbPre⟩ := hclsCore b' hbMem
                        refine ⟨ha'Mem, hbMem, ?_⟩
                        rw [← v5_absorbOntology_entails_subClass_iff haPre hbPre,
                            v5_normalizeWithDefs_entails_subClass_iff hnorm haCore hbCore]
                        intro i hm x hx
                        exact runWithABox_subsumers_sound core i hm namedClasses
                          (v5BuildSigSet namedClasses) hlk (hresEq ▸ hb'Sub) x hx
                    · rintro ⟨haMem, hbMem, hent⟩
                      refine ⟨a, haMem, ?_⟩
                      by_cases hcl : (match v5ClassStatusAt core res a with
                          | some (_, _, clashed, _) => clashed
                          | none => false) = true
                      · simp only [hcl, ↓reduceIte, List.mem_map]; exact ⟨b, hbMem, rfl⟩
                      · have hclF0 : (match v5ClassStatusAt core res a with
                            | some (_, _, clashed, _) => clashed
                            | none => false) = false := Bool.eq_false_iff.mpr hcl
                        simp only [hclF0, Bool.false_eq_true, ↓reduceIte, List.mem_map]
                        obtain ⟨haCore, haPre⟩ := hclsCore a haMem
                        obtain ⟨hbCore, hbPre⟩ := hclsCore b hbMem
                        obtain ⟨idx, v, cl, cr, hcs, hlk, hno, hvlt, hclEq, hcrEq, hor⟩ := hdecAt a haMem
                        rw [hcs] at hclF0 ⊢
                        have hcrF : cr = false := hor.resolve_left (by simp [hclF0])
                        have hact : ActiveNode (runWithABox core namedClasses (aboxSeeds p)).2.1.state
                            (runWithABox core namedClasses (aboxSeeds p)).2.1.critical v := by
                          rw [hresEq]; exact ⟨hvlt, hcrEq ▸ hcrF, hclEq ▸ hclF0⟩
                        have hentP : ∀ i : Interpretation datatypeMap, p.Models i →
                            ∀ x, i.classes a x → i.classes b x := by
                          rw [← v5_normalizeWithDefs_entails_subClass_iff hnorm haCore hbCore,
                              v5_absorbOntology_entails_subClass_iff haPre hbPre]
                          exact hent
                        have hsigB := (mem_v5BuildSigSet namedClasses b).mpr hbMem
                        have hsub := (certified_runWithABox_noncritical_subsumers_iff core namedClasses
                          (v5BuildSigSet namedClasses) hcertCore hcertClosed' hlk (hresEq ▸ hno) hact
                          hbCore hsigB).mpr hentP
                        exact ⟨b, hresEq ▸ hsub, rfl⟩
            | false =>
              -- V5 hybrid saturation + parallel tableau path
              simp only [hallSat, Bool.false_eq_true, ↓reduceIte] at hcls
              generalize hctxDef : buildLocalCertCtx core core.index res.state res.critical = ctx at hcls
              cases hctx : certLocalCertCtx core core.index res.state res.critical ctx with
              | false => simp [hctx] at hcls
              | true =>
                simp only [hctx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcls
                rw [← hresEq] at hctx hcls
                exact v5Finalize_spec core namedClasses ctx _ hnorm hclsCore hcertCore hctx hcls

end Sabrina.OWL2.FastClassification
