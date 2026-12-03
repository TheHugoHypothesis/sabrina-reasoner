import Sabrina.OWL2.Classification.Hierarchy
import Sabrina.OWL2.Preprocess.RoleAbsorption
import Sabrina.OWL2.Verification.SaturationCompleteness

/-! # Certified Global-Saturation Classifier (architecture v2, V4.1)

    Answers ontology classification directly from the certified V2/V3 global
    saturation graph (`SatGraph.runWithABox` + `certifyCoreProblem` +
    `certifySatClosed`):

    - `classifyPureSaturation`: when `runWithABox` detects ABox inconsistency,
      or when every named class is either clashed or certified non-critical
      (with at least one active node certifying ontology consistency), returns
      a complete `ClassHierarchy` in `O(|C| · deg²)` with zero tableau calls.
    - `classifyPureSaturation_sound_complete`: kernel-checked soundness and
      completeness theorem under `datatypeMap` using strictly standard axioms.
    - `analyzeSaturation`: shared entry point producing both the pure
      certified hierarchy (when applicable) and sound/exact saturation seeds
      (`SatSeedResult`) for hybrid ontologies with remaining critical classes.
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
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-- Whether an IRI uses any of the four reserved fresh prefixes introduced by
    `RoleAbsorption.absorbOntology`. -/
def usesAbsorbPrefix (s : IRI) : Bool :=
  s.startsWith absorbPrefix ||
  s.startsWith subAbsorbPrefix1 ||
  s.startsWith subAbsorbPrefix2 ||
  s.startsWith subAbsorbPrefix3

/-- Whether a normalized `Problem` mentions `owl:real` (handled by the
    `realDatatypeMap` path rather than `datatypeMap`). -/
def problemUsesOwlReal (p : Problem) : Bool :=
  p.allDataAtoms.any fun
    | .datatype t | .restriction t _ => t == owlReal
    | _ => false

private def buildSignatureSet (namedClasses : List IRI) : Std.HashSet IRI :=
  namedClasses.foldl (fun s c => s.insert c) {}

private theorem mem_buildSignatureSet_aux (xs : List IRI) (s : Std.HashSet IRI) (b : IRI) :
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

private theorem mem_buildSignatureSet (namedClasses : List IRI) (b : IRI) :
    b ∈ buildSignatureSet namedClasses ↔ b ∈ namedClasses := by
  unfold buildSignatureSet
  rw [mem_buildSignatureSet_aux]
  simp

private def classStatusAt (c : CoreTBox p) (res : Result) (a : IRI) : Option (Nat × Nat × Bool × Bool) :=
  match c.table.lookup (.lit a true) with
  | none => none
  | some idx =>
    match res.state.nodeOf[idx]? with
    | none => none
    | some v =>
      if v < res.state.rep.size then
        some (idx, v, res.state.clashed.getD v false, res.critical.getD v false)
      else none

private def hasActiveNode (res : Result) : Bool :=
  (List.range res.state.rep.size).any fun v =>
    !res.state.clashed.getD v false && !res.critical.getD v false

/-- Build a `ClassHierarchy` in `O(|C| · deg²)` from the exact subsumer sets of
    satisfiable classes and the set of unsatisfiable classes. -/
private def buildHierarchyFromSat (namedClasses : List IRI)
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

/-- Pure certified global-saturation classifier: succeeds without any tableau
    calls whenever `runWithABox` proves inconsistency or certifies every class
    in `namedClasses` as either clashed or non-critical. -/
def classifyPureSaturation (o : Ontology) (namedClasses : List IRI) : Option ClassHierarchy :=
  if !namedClasses.all (fun c => isCoreClassIRI c && !usesAbsorbPrefix c) then none
  else
    let absorbed := absorbOntology o
    match normalizeWithDefs absorbed with
    | none => none
    | some (_, p) =>
      if problemUsesOwlReal p then none
      else
        let abox := aboxSeeds p
        let core := CoreTBox.build p (.top :: namedClasses.map (fun a => .lit a true) ++ abox.concepts)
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
        else if !certifyCoreProblem core || !certifySatClosed core res.state res.critical then
          none
        else if !hasActiveNode res then
          none
        else
          let allDecided := namedClasses.all fun a =>
            match classStatusAt core res a with
            | some (_, _, clashed, crit) => clashed || !crit
            | none => false
          if !allDecided then none
          else
            let sig := buildSignatureSet namedClasses
            let isUnsat := fun a =>
              match classStatusAt core res a with
              | some (_, _, clashed, _) => clashed
              | none => false
            let subsOf := fun a =>
              match classStatusAt core res a with
              | some (idx, _, _, _) => subsumers core res sig idx
              | none => #[]
            some (buildHierarchyFromSat namedClasses isUnsat subsOf)

/-! ### Semantic Soundness & Completeness Bridge -/

private theorem not_usesPrefix_of_not_usesAbsorbPrefix {s : IRI} (h : usesAbsorbPrefix s = false) :
    s.startsWith absorbPrefix = false ∧
    s.startsWith subAbsorbPrefix1 = false ∧
    s.startsWith subAbsorbPrefix2 = false ∧
    s.startsWith subAbsorbPrefix3 = false := by
  unfold usesAbsorbPrefix at h
  simp only [Bool.or_eq_false_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem entails_iff_not_sat_counter {O : Ontology} {qAx wAx : Axiom}
    (hneg : negateQueryAxiom qAx = some wAx) :
    Entails datatypeMap O [qAx] ↔ ¬ Satisfiable datatypeMap (wAx :: O) := by
  rw [counterexample_sat_iff O hneg]
  exact Classical.not_not.symm

private theorem not_prefix_thing_of_head_u {pre : String} (hhead : pre.toList.head? = some 'u') :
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

private theorem absorbOntology_entails_subClass_iff {o : Ontology} {a b : IRI}
    (ha : usesAbsorbPrefix a = false) (hb : usesAbsorbPrefix b = false) :
    Entails datatypeMap (absorbOntology o) [.subClassOf (.named a) (.named b)] ↔
      Entails datatypeMap o [.subClassOf (.named a) (.named b)] := by
  have hneg : negateQueryAxiom (.subClassOf (.named a) (.named b)) =
      some (existsWitnessAxiom (.intersection (.named a) (.complement (.named b)))) := rfl
  rw [entails_iff_not_sat_counter hneg, entails_iff_not_sat_counter hneg]
  apply not_congr
  let wAx := existsWitnessAxiom (.intersection (.named a) (.complement (.named b)))
  have hcons : ∀ O : Ontology, Satisfiable datatypeMap (wAx :: O) ↔ Satisfiable datatypeMap (O ++ [wAx]) := fun O =>
    satisfiable_congr_mem fun ax => by simp [or_comm]
  rw [hcons (absorbOntology o), hcons o]
  obtain ⟨ha0, ha1, ha2, ha3⟩ := not_usesPrefix_of_not_usesAbsorbPrefix ha
  obtain ⟨hb0, hb1, hb2, hb3⟩ := not_usesPrefix_of_not_usesAbsorbPrefix hb
  have hw : ∀ pre : String, pre.toList.head? = some 'u' →
      a.startsWith pre = false → b.startsWith pre = false →
      ∀ ax ∈ [wAx], axiomUsesPrefix pre ax = false := by
    intro pre hhead hpa hpb ax hax
    rw [List.mem_singleton.mp hax]
    simp [wAx, existsWitnessAxiom, axiomUsesPrefix, exprUsesPrefix, hpa, hpb,
      not_prefix_thing_of_head_u hhead]
  exact absorbOntology_append_sat_iff o [wAx]
    (hw absorbPrefix (by decide) ha0 hb0)
    (hw subAbsorbPrefix1 (by decide) ha1 hb1)
    (hw subAbsorbPrefix2 (by decide) ha2 hb2)
    (hw subAbsorbPrefix3 (by decide) ha3 hb3)

private theorem entails_unsat_iff_not_sat_witness (O : Ontology) (a : IRI) :
    Entails datatypeMap O [.subClassOf (.named a) (.named nothing)] ↔
      ¬ Satisfiable datatypeMap (existsWitnessAxiom (.named a) :: O) := by
  have hneg : negateQueryAxiom (.subClassOf (.named a) (.named nothing)) =
      some (existsWitnessAxiom (.intersection (.named a) (.complement (.named nothing)))) := rfl
  rw [entails_iff_not_sat_counter hneg]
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

private theorem absorbOntology_entails_unsat_iff {o : Ontology} {a : IRI}
    (ha : usesAbsorbPrefix a = false) :
    Entails datatypeMap (absorbOntology o) [.subClassOf (.named a) (.named nothing)] ↔
      Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] := by
  rw [entails_unsat_iff_not_sat_witness, entails_unsat_iff_not_sat_witness]
  apply not_congr
  let wAx := existsWitnessAxiom (.named a)
  have hcons : ∀ O : Ontology, Satisfiable datatypeMap (wAx :: O) ↔ Satisfiable datatypeMap (O ++ [wAx]) := fun O =>
    satisfiable_congr_mem fun ax => by simp [or_comm]
  rw [hcons (absorbOntology o), hcons o]
  obtain ⟨ha0, ha1, ha2, ha3⟩ := not_usesPrefix_of_not_usesAbsorbPrefix ha
  have hw : ∀ pre : String, pre.toList.head? = some 'u' →
      a.startsWith pre = false →
      ∀ ax ∈ [wAx], axiomUsesPrefix pre ax = false := by
    intro pre hhead hpa ax hax
    rw [List.mem_singleton.mp hax]
    simp [wAx, existsWitnessAxiom, axiomUsesPrefix, exprUsesPrefix, hpa,
      not_prefix_thing_of_head_u hhead]
  exact absorbOntology_append_sat_iff o [wAx]
    (hw absorbPrefix (by decide) ha0)
    (hw subAbsorbPrefix1 (by decide) ha1)
    (hw subAbsorbPrefix2 (by decide) ha2)
    (hw subAbsorbPrefix3 (by decide) ha3)

private theorem problem_sat_iff_models {p : Problem} :
    Satisfiable datatypeMap p.toOntology ↔ ∃ i : Interpretation datatypeMap, p.Models i := by
  constructor
  · rintro ⟨i, assign, hsat⟩
    exact ⟨i.withAnonymous assign, (satisfies_toOntology_iff _ p).mp hsat⟩
  · rintro ⟨i, hm⟩
    exact ⟨i, satisfies_models ((satisfies_toOntology_iff i p).mpr hm)⟩

private theorem coreClassIRI_beq_false {a : IRI} (ha : isCoreClassIRI a = true) :
    (a == thing) = false ∧ (a == nothing) = false := by
  unfold isCoreClassIRI at ha
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
  exact ⟨beq_false_of_ne ha.1, beq_false_of_ne ha.2⟩

private theorem normalizeWithDefs_entails_subClass_iff {o : Ontology} {defs : DatatypeDefs}
    {p : Problem} (hnorm : normalizeWithDefs o = some (defs, p))
    {a b : IRI} (ha : isCoreClassIRI a = true) (hb : isCoreClassIRI b = true) :
    Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
      ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x := by
  obtain ⟨haT, haN⟩ := coreClassIRI_beq_false ha
  obtain ⟨hbT, hbN⟩ := coreClassIRI_beq_false hb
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

private theorem normalizeWithDefs_entails_unsat_iff {o : Ontology} {defs : DatatypeDefs}
    {p : Problem} (hnorm : normalizeWithDefs o = some (defs, p))
    {a : IRI} (ha : isCoreClassIRI a = true) :
    Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] ↔
      ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x := by
  obtain ⟨haT, haN⟩ := coreClassIRI_beq_false ha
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

/-- End-to-end kernel soundness and completeness of `classifyPureSaturation`
    under `datatypeMap` (mirrors `classifyEnhancedStd_sound_complete`). -/
theorem classifyPureSaturation_sound_complete {o : Ontology} {namedClasses : List IRI}
    {h : ClassHierarchy} (hcls : classifyPureSaturation o namedClasses = some h) :
    (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
    (h.consistent = true →
      Satisfiable datatypeMap o ∧
      (∀ c, c ∈ h.unsatisfiable ↔
        c ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  unfold classifyPureSaturation at hcls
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
        generalize hcoreDef : CoreTBox.build p
            (.top :: namedClasses.map (fun a => .lit a true) ++ (aboxSeeds p).concepts) = core at hcls
        generalize hresDef : runWithABox core namedClasses (aboxSeeds p) = runOut at hcls
        rcases runOut with ⟨namedArr, res, aboxStatus⟩
        have hresEq : (runWithABox core namedClasses (aboxSeeds p)).2.1 = res := by
          rw [hresDef]
        have haboxEq : (runWithABox core namedClasses (aboxSeeds p)).2.2 = aboxStatus := by
          rw [hresDef]
        dsimp only at hcls
        cases hinc : aboxStatus.inconsistent with
        | true =>
          simp only [hinc, ↓reduceIte, Option.some.injEq] at hcls
          subst hcls
          refine ⟨fun _ => ?_, fun hc => by cases hc⟩
          rw [← absorbOntology_sat_iff o, normalizeWithDefs_sat_iff hnorm, problem_sat_iff_models]
          rintro ⟨i, hm⟩
          exact runWithABox_inconsistent_unsat core namedClasses (haboxEq ▸ hinc) i hm
        | false =>
          simp only [hinc, Bool.false_eq_true, ↓reduceIte] at hcls
          cases hcertCore : certifyCoreProblem core with
          | false => simp [hcertCore] at hcls
          | true =>
            cases hcertClosed : certifySatClosed core res.state res.critical with
            | false => simp [hcertCore, hcertClosed] at hcls
            | true =>
              simp only [hcertCore, hcertClosed, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcls
              cases hactAny : hasActiveNode res with
              | false => simp [hactAny] at hcls
              | true =>
                simp only [hactAny, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcls
                cases hdec : (namedClasses.all fun a =>
                    match classStatusAt core res a with
                    | some (_, _, clashed, crit) => clashed || !crit
                    | none => false) with
                | false => simp [hdec] at hcls
                | true =>
                  simp only [hdec, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcls
                  subst hcls
                  have hcertClosed' : certifySatClosed core
                      (runWithABox core namedClasses (aboxSeeds p)).2.1.state
                      (runWithABox core namedClasses (aboxSeeds p)).2.1.critical = true := by
                    rw [hresEq]; exact hcertClosed
                  have hsatO : Satisfiable datatypeMap o := by
                    rw [← absorbOntology_sat_iff o, normalizeWithDefs_sat_iff hnorm, problem_sat_iff_models]
                    unfold hasActiveNode at hactAny
                    obtain ⟨v, hvRange, hvAct⟩ := List.any_eq_true.mp hactAny
                    have hvLt : v < res.state.rep.size := List.mem_range.mp hvRange
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvAct
                    have hact : ActiveNode (runWithABox core namedClasses (aboxSeeds p)).2.1.state
                        (runWithABox core namedClasses (aboxSeeds p)).2.1.critical v := by
                      rw [hresEq]; exact ⟨hvLt, hvAct.2, hvAct.1⟩
                    exact certified_runWithABox_sat_of_active core namedClasses hcertCore hcertClosed' hact
                  have hdecAt : ∀ a ∈ namedClasses,
                      ∃ idx v cl cr, classStatusAt core res a = some (idx, v, cl, cr) ∧
                        core.table.lookup (.lit a true) = some idx ∧
                        res.state.nodeOf[idx]? = some v ∧
                        v < res.state.rep.size ∧
                        cl = res.state.clashed.getD v false ∧
                        cr = res.critical.getD v false ∧
                        (cl = true ∨ cr = false) := by
                    intro a ha
                    have h1 := List.all_eq_true.mp hdec a ha
                    cases hcs : classStatusAt core res a with
                    | none => rw [hcs] at h1; cases h1
                    | some tup =>
                      rcases tup with ⟨idx, v, cl, cr⟩
                      rw [hcs] at h1
                      unfold classStatusAt at hcs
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
                  -- Helper: clashed iff unsatisfiable for `a ∈ namedClasses`
                  have hunsatIff : ∀ a ∈ namedClasses,
                      ((match classStatusAt core res a with
                        | some (_, _, clashed, _) => clashed
                        | none => false) = true) ↔
                      Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] := by
                    intro a ha
                    obtain ⟨haCore, haPre⟩ := hclsCore a ha
                    obtain ⟨idx, v, cl, cr, hcs, hlk, hno, hvlt, hclEq, hcrEq, hor⟩ := hdecAt a ha
                    rw [hcs, ← absorbOntology_entails_unsat_iff haPre,
                      normalizeWithDefs_entails_unsat_iff hnorm haCore]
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
                          rw [hresEq]
                          exact ⟨hvlt, hcrEq ▸ hcrF, hclEq ▸ hclB⟩
                        obtain ⟨i, hm, x, hx⟩ :=
                          certified_runWithABox_noncritical_sat core namedClasses hcertCore hcertClosed'
                            hlk (hresEq ▸ hno) hact
                        exact False.elim (hunsat i hm x hx)
                  refine ⟨fun hc => Bool.noConfusion hc, fun _ => ⟨hsatO, ?_, ?_⟩⟩
                  · intro c
                    simp only [buildHierarchyFromSat, List.mem_filter]
                    constructor
                    · rintro ⟨hcMem, hcl⟩
                      exact ⟨hcMem, (hunsatIff c hcMem).mp hcl⟩
                    · rintro ⟨hcMem, hent⟩
                      exact ⟨hcMem, (hunsatIff c hcMem).mpr hent⟩
                  · intro a b
                    simp only [buildHierarchyFromSat, List.mem_flatMap]
                    constructor
                    · rintro ⟨a', ha'Mem, hab⟩
                      by_cases hcl : (match classStatusAt core res a' with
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
                        have hbot := hsat _ (List.mem_singleton_self _) x hx
                        exact False.elim ((i.withAnonymous assign).nothingExt x hbot)
                      · have hclF : (match classStatusAt core res a' with
                            | some (_, _, clashed, _) => clashed
                            | none => false) = false := Bool.eq_false_iff.mpr hcl
                        simp only [hclF, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
                        obtain ⟨b', hb'Sub, haEq, hbEq⟩ := hab
                        subst haEq hbEq
                        obtain ⟨haCore, haPre⟩ := hclsCore a' ha'Mem
                        obtain ⟨idx, v, cl, cr, hcs, hlk, hno, hvlt, hclEq, hcrEq, hor⟩ := hdecAt a' ha'Mem
                        rw [hcs] at hb'Sub
                        have hsigB : b' ∈ buildSignatureSet namedClasses :=
                          subsumers_mem_signature core res (buildSignatureSet namedClasses) idx hb'Sub
                        have hbMem : b' ∈ namedClasses := (mem_buildSignatureSet namedClasses b').mp hsigB
                        obtain ⟨hbCore, hbPre⟩ := hclsCore b' hbMem
                        refine ⟨ha'Mem, hbMem, ?_⟩
                        rw [← absorbOntology_entails_subClass_iff haPre hbPre,
                            normalizeWithDefs_entails_subClass_iff hnorm haCore hbCore]
                        intro i hm x hx
                        exact runWithABox_subsumers_sound core i hm namedClasses
                          (buildSignatureSet namedClasses) hlk (hresEq ▸ hb'Sub) x hx
                    · rintro ⟨haMem, hbMem, hent⟩
                      refine ⟨a, haMem, ?_⟩
                      by_cases hcl : (match classStatusAt core res a with
                          | some (_, _, clashed, _) => clashed
                          | none => false) = true
                      · simp only [hcl, ↓reduceIte, List.mem_map]
                        exact ⟨b, hbMem, rfl⟩
                      · have hclF0 : (match classStatusAt core res a with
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
                          rw [hresEq]
                          exact ⟨hvlt, hcrEq ▸ hcrF, hclEq ▸ hclF0⟩
                        have hentP : ∀ i : Interpretation datatypeMap, p.Models i →
                            ∀ x, i.classes a x → i.classes b x := by
                          rw [← normalizeWithDefs_entails_subClass_iff hnorm haCore hbCore,
                              absorbOntology_entails_subClass_iff haPre hbPre]
                          exact hent
                        have hsigB : b ∈ buildSignatureSet namedClasses :=
                          (mem_buildSignatureSet namedClasses b).mpr hbMem
                        have hsub := (certified_runWithABox_noncritical_subsumers_iff core namedClasses
                          (buildSignatureSet namedClasses) hcertCore hcertClosed' hlk (hresEq ▸ hno) hact
                          hbCore hsigB).mpr hentP
                        exact ⟨b, hresEq ▸ hsub, rfl⟩

/-! ### Shared Pure + Hybrid Saturation Seeding for Runtime Classification -/

/-- Outcome of running global saturation once on an ontology:
    - `pureHierarchy?`: complete certified `ClassHierarchy` when inconsistent or
      all named classes are certified non-critical / clashed;
    - `certified`: whether `certifyCoreProblem && certifySatClosed` succeeded;
    - `clashed`: named classes provably unsatisfiable by V3a;
    - `nonCritical`: named classes provably satisfiable with exact subsumers
      (only populated when `certified = true`);
    - `knownSups`: provably entailed subsumers per named class (V3a sound for
      all classes, V3b exact for every class in `nonCritical`);
    - `criticalCount`: number of named classes still requiring downstream work. -/
structure SatSeedResult where
  pureHierarchy? : Option ClassHierarchy := none
  certified : Bool := false
  clashed : Array IRI := #[]
  nonCritical : Std.HashSet IRI := {}
  knownSups : Std.HashMap IRI (Array IRI) := {}
  criticalCount : Nat := 0

/-- Run global saturation once and extract either a pure certified hierarchy or
    sound/exact seeds for hybrid classification (`KPState`). -/
def analyzeSaturation (o : Ontology) (namedClasses : List IRI) : Option SatSeedResult :=
  if !namedClasses.all (fun c => isCoreClassIRI c && !usesAbsorbPrefix c) then none
  else
    let absorbed := absorbOntology o
    match normalizeWithDefs absorbed with
    | none => none
    | some (_, p) =>
      if problemUsesOwlReal p then none
      else
        let abox := aboxSeeds p
        let core := CoreTBox.build p (.top :: namedClasses.map (fun a => .lit a true) ++ abox.concepts)
        let (_, res, aboxStatus) := runWithABox core namedClasses abox
        if aboxStatus.inconsistent then
          some {
            pureHierarchy? := some {
              consistent := false
              classes := namedClasses
              unsatisfiable := namedClasses
              subsumptions := []
              equivalences := []
              directParents := []
            }
            certified := true
          }
        else
          let certOk := certifyCoreProblem core && certifySatClosed core res.state res.critical
          let sig := buildSignatureSet namedClasses
          let (clashedArr, nonCritSet, kSups, critCount) := Id.run do
            let mut clashedArr : Array IRI := #[]
            let mut nonCritSet : Std.HashSet IRI := {}
            let mut kSups : Std.HashMap IRI (Array IRI) := {}
            let mut critCount : Nat := 0
            for a in namedClasses do
              match classStatusAt core res a with
              | some (idx, _, isClash, isCrit) =>
                if isClash then
                  clashedArr := clashedArr.push a
                else
                  let subs := subsumers core res sig idx
                  kSups := kSups.insert a subs
                  if certOk && !isCrit then
                    nonCritSet := nonCritSet.insert a
                  else
                    critCount := critCount + 1
              | none =>
                critCount := critCount + 1
            return (clashedArr, nonCritSet, kSups, critCount)
          if certOk && critCount == 0 && hasActiveNode res then
            let isUnsat := fun a =>
              match classStatusAt core res a with
              | some (_, _, clashed, _) => clashed
              | none => false
            let subsOf := fun a => kSups.getD a #[]
            some {
              pureHierarchy? := some (buildHierarchyFromSat namedClasses isUnsat subsOf)
              certified := true
              clashed := clashedArr
              nonCritical := nonCritSet
              knownSups := kSups
              criticalCount := 0
            }
          else
            some {
              pureHierarchy? := none
              certified := certOk
              clashed := clashedArr
              nonCritical := nonCritSet
              knownSups := kSups
              criticalCount := critCount
            }

/-- Fast kernel-verified base-ontology inconsistency check via global saturation.
    Returns `true` only when `runWithABox` proves that the base OWL 2 DL ontology `o`
    has no model (without needing to ground any SWRL rules or run full classification). -/
def isOntologyInconsistentBySat (o : Ontology) : Bool :=
  let absorbed := absorbOntology o
  match normalizeWithDefs absorbed with
  | none => false
  | some (_, p) =>
    if problemUsesOwlReal p then false
    else
      let abox := aboxSeeds p
      let core := CoreTBox.build p (.top :: abox.concepts)
      let (_, _, aboxStatus) := runWithABox core [] abox
      aboxStatus.inconsistent

theorem isOntologyInconsistentBySat_unsat {o : Ontology}
    (h : isOntologyInconsistentBySat o = true) :
    ¬ Satisfiable datatypeMap o := by
  unfold isOntologyInconsistentBySat at h
  cases hnorm : normalizeWithDefs (absorbOntology o) with
  | none => simp [hnorm] at h
  | some dp =>
    rcases dp with ⟨defs, p⟩
    simp only [hnorm] at h
    cases hreal : problemUsesOwlReal p with
    | true => simp [hreal] at h
    | false =>
      simp only [hreal, Bool.false_eq_true, ↓reduceIte] at h
      generalize hcoreDef : CoreTBox.build p (.top :: (aboxSeeds p).concepts) = core at h
      generalize hresDef : runWithABox core [] (aboxSeeds p) = runOut at h
      rcases runOut with ⟨namedArr, res, aboxStatus⟩
      have haboxEq : (runWithABox core [] (aboxSeeds p)).2.2 = aboxStatus := by rw [hresDef]
      dsimp only at h
      rw [← absorbOntology_sat_iff o, normalizeWithDefs_sat_iff hnorm, problem_sat_iff_models]
      rintro ⟨i, hm⟩
      exact runWithABox_inconsistent_unsat core [] (haboxEq ▸ h) i hm

end Sabrina.OWL2.FastClassification
