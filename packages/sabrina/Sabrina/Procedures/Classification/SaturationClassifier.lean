import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Frontend.Preprocess.RoleAbsorption
import Sabrina.Kernel.SaturationCompleteness
import Sabrina.Engines.Saturation.Graph

/-! # Certified Global-Saturation Classifier

    Answers ontology classification directly from the certified global
    saturation graph (`SatGraph.runWithABox` + `certifyCoreProblem` +
    `certifySatClosedStrict`):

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
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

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
        let auto? := if p.chains.isEmpty then none else buildCertifiedRoleAuto core core.index
        let (_, res, aboxStatus, log) := runWithABoxLogged core namedClasses abox auto?
        let chk := SatCheck.checkSatLog core auto? log
        if aboxStatus.inconsistent && SatCheck.checkABoxInconsistent core chk abox then
          some {
            consistent := false
            classes := namedClasses
            unsatisfiable := namedClasses
            subsumptions := []
            equivalences := []
            directParents := []
          }
        else if !SatCheck.checkSatStateMatches res.state chk then
          none
        else if !certifyCoreProblem core || !certifySatClosedStrict core res.state res.critical then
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

private theorem auto?_sound {p : Problem} (c : CoreTBox p) :
    ∀ auto, (if p.chains.isEmpty then none else buildCertifiedRoleAuto c c.index) = some auto →
      RoleAutoSound c auto := by
  intro auto h
  split at h
  · cases h
  · exact (buildCertifiedRoleAuto_sound c h).2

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
        generalize hautoDef : (if p.chains.isEmpty then none else buildCertifiedRoleAuto core core.index) = auto? at hcls
        have hautoSound : ∀ auto, auto? = some auto → RoleAutoSound core auto := fun auto h =>
          auto?_sound core auto (hautoDef.trans h)
        generalize hresDef : runWithABoxLogged core namedClasses (aboxSeeds p) auto? = runOut at hcls
        rcases runOut with ⟨namedArr, res, aboxStatus, log⟩
        dsimp only at hcls
        cases hinc : (aboxStatus.inconsistent &&
            SatCheck.checkABoxInconsistent core (SatCheck.checkSatLog core auto? log) (aboxSeeds p)) with
        | true =>
          simp only [hinc, ↓reduceIte, Option.some.injEq] at hcls
          subst hcls
          obtain ⟨_, hincChk⟩ := Bool.and_eq_true_iff.mp hinc
          refine ⟨fun _ => ?_, fun hc => by cases hc⟩
          rw [← absorbOntology_sat_iff o, normalizeWithDefs_sat_iff hnorm, problem_sat_iff_models]
          rintro ⟨i, hm⟩
          exact SatCheck.checkABoxInconsistent_sound hm
            (SatCheck.checkSatLog_sound core i hm hautoSound log) hincChk
        | false =>
          simp only [hinc, Bool.false_eq_true, ↓reduceIte] at hcls
          cases hmatch : SatCheck.checkSatStateMatches res.state (SatCheck.checkSatLog core auto? log) with
          | false => simp [hmatch] at hcls
          | true =>
            simp only [hmatch, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcls
            have hfacts : ∀ i : Interpretation datatypeMap, p.Models i →
                SatCheck.SatFactsSound core res.state i := fun i hm =>
              SatCheck.checkSatStateMatches_sound
                (SatCheck.checkSatLog_sound core i hm hautoSound log) hmatch
            cases hcertCore : certifyCoreProblem core with
            | false => simp [hcertCore] at hcls
            | true =>
              cases hcertClosed : certifySatClosedStrict core res.state res.critical with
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
                    have hsatO : Satisfiable datatypeMap o := by
                      rw [← absorbOntology_sat_iff o, normalizeWithDefs_sat_iff hnorm, problem_sat_iff_models]
                      unfold hasActiveNode at hactAny
                      obtain ⟨v, hvRange, hvAct⟩ := List.any_eq_true.mp hactAny
                      have hvLt : v < res.state.rep.size := List.mem_range.mp hvRange
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvAct
                      have hact : ActiveNode res.state res.critical v := ⟨hvLt, hvAct.2, hvAct.1⟩
                      exact certified_sat_of_active core res hcertCore hcertClosed hact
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
                        exact satFacts_clashed_unsat core i res.state (hfacts i hm) hlk hno hvlt
                          (hclEq ▸ hclT) x hx
                      · intro hunsat
                        cases hclB : cl with
                        | true => rfl
                        | false =>
                          have hcrF : cr = false := hor.resolve_left (by simp [hclB])
                          have hact : ActiveNode res.state res.critical v :=
                            ⟨hvlt, hcrEq ▸ hcrF, hclEq ▸ hclB⟩
                          obtain ⟨i, hm, x, hx⟩ :=
                            certified_noncritical_sat core res hcertCore hcertClosed hlk hno hact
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
                          exact satFacts_subsumers_sound core i res
                            (buildSignatureSet namedClasses) (hfacts i hm) hlk hb'Sub x hx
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
                          have hact : ActiveNode res.state res.critical v :=
                            ⟨hvlt, hcrEq ▸ hcrF, hclEq ▸ hclF0⟩
                          have hentP : ∀ i : Interpretation datatypeMap, p.Models i →
                              ∀ x, i.classes a x → i.classes b x := by
                            rw [← normalizeWithDefs_entails_subClass_iff hnorm haCore hbCore,
                                absorbOntology_entails_subClass_iff haPre hbPre]
                            exact hent
                          have hsigB : b ∈ buildSignatureSet namedClasses :=
                            (mem_buildSignatureSet namedClasses b).mpr hbMem
                          have hsub := (certified_noncritical_subsumers_iff core res
                            (buildSignatureSet namedClasses) hfacts hcertCore hcertClosed hlk hno hact
                            hbCore hsigB).mpr hentP
                          exact ⟨b, hsub, rfl⟩

/-! ### Shared Pure + Hybrid Saturation Seeding for Runtime Classification -/

/-- Outcome of running global saturation once on an ontology:
    - `pureHierarchy?`: complete certified `ClassHierarchy` when inconsistent or
      all named classes are certified non-critical / clashed;
    - `certified`: whether `certifyCoreProblem && certifySatClosedStrict` succeeded;
    - `clashed`: named classes provably unsatisfiable by saturation soundness;
    - `nonCritical`: named classes provably satisfiable with exact subsumers
      (only populated when `certified = true`);
    - `knownSups`: provably entailed subsumers per named class (sound for
      all classes, exact, by the unravelling lemma, for every class in `nonCritical`);
    - `criticalCount`: number of named classes still requiring downstream work. -/
structure SatSeedResult where
  pureHierarchy? : Option ClassHierarchy := none
  certified : Bool := false
  clashed : Array IRI := #[]
  nonCritical : Std.HashSet IRI := {}
  knownSups : Std.HashMap IRI (Array IRI) := {}
  criticalCount : Nat := 0

/-- Accumulator of the saturation seed scan: clashed classes, non-critical classes,
    known subsumers and the number of critical classes. -/
abbrev SatScan := Array IRI × Std.HashSet IRI × Std.HashMap IRI (Array IRI) × Nat

/-- One class of the saturation seed scan. -/
private def satScanStep {p : Problem} (core : CoreTBox p) (res : Result) (sig : Std.HashSet IRI)
    (certOk : Bool) (acc : SatScan) (a : IRI) : SatScan :=
  match classStatusAt core res a with
  | some (idx, _, isClash, isCrit) =>
    if isClash then (acc.1.push a, acc.2.1, acc.2.2.1, acc.2.2.2)
    else
      let ks := acc.2.2.1.insert a (subsumers core res sig idx)
      if certOk && !isCrit then (acc.1, acc.2.1.insert a, ks, acc.2.2.2)
      else (acc.1, acc.2.1, ks, acc.2.2.2 + 1)
  | none => (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + 1)

/-- Whether saturation clashed the node of class `a`. -/
private def satClashed {p : Problem} (core : CoreTBox p) (res : Result) (a : IRI) : Bool :=
  match classStatusAt core res a with
  | some (_, _, clashed, _) => clashed
  | none => false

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
        let auto? := if p.chains.isEmpty then none else buildCertifiedRoleAuto core core.index
        let (_, res, aboxStatus, log) := runWithABoxLogged core namedClasses abox auto?
        let chk := SatCheck.checkSatLog core auto? log
        if aboxStatus.inconsistent && SatCheck.checkABoxInconsistent core chk abox then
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
        else if !SatCheck.checkSatStateMatches res.state chk then
          none
        else
          let certOk := certifyCoreProblem core && certifySatClosedStrict core res.state res.critical
          let sig := buildSignatureSet namedClasses
          let scan := namedClasses.foldl (satScanStep core res sig certOk) (#[], {}, {}, 0)
          if certOk && scan.2.2.2 == 0 && hasActiveNode res then
            some {
              pureHierarchy? := some (buildHierarchyFromSat namedClasses (satClashed core res)
                (fun a => scan.2.2.1.getD a #[]))
              certified := true
              clashed := scan.1
              nonCritical := scan.2.1
              knownSups := scan.2.2.1
              criticalCount := 0
            }
          else
            some {
              pureHierarchy? := none
              certified := certOk
              clashed := scan.1
              nonCritical := scan.2.1
              knownSups := scan.2.2.1
              criticalCount := scan.2.2.2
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
      let auto? := if p.chains.isEmpty then none else buildCertifiedRoleAuto core core.index
      let (_, _, aboxStatus, log) := runWithABoxLogged core [] abox auto?
      aboxStatus.inconsistent &&
        SatCheck.checkABoxInconsistent core (SatCheck.checkSatLog core auto? log) abox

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
      generalize hresDef : runWithABoxLogged core [] (aboxSeeds p)
          (if p.chains.isEmpty then none else buildCertifiedRoleAuto core core.index) = runOut at h
      rcases runOut with ⟨namedArr, res, aboxStatus, log⟩
      dsimp only at h
      obtain ⟨_, hincChk⟩ := Bool.and_eq_true_iff.mp h
      rw [← absorbOntology_sat_iff o, normalizeWithDefs_sat_iff hnorm, problem_sat_iff_models]
      rintro ⟨i, hm⟩
      exact SatCheck.checkABoxInconsistent_sound hm
        (SatCheck.checkSatLog_sound core i hm (auto?_sound core) log) hincChk

/-! ### Saturation seeds -/

private theorem classStatusAt_eq {p : Problem} {core : CoreTBox p} {res : Result} {a : IRI}
    {idx v : Nat} {cl cr : Bool} (h : classStatusAt core res a = some (idx, v, cl, cr)) :
    core.table.lookup (.lit a true) = some idx ∧ res.state.nodeOf[idx]? = some v ∧
      v < res.state.rep.size ∧ cl = res.state.clashed.getD v false ∧
      cr = res.critical.getD v false := by
  unfold classStatusAt at h
  cases hlk : core.table.lookup (.lit a true) with
  | none => simp [hlk] at h
  | some idx' =>
    simp only [hlk] at h
    cases hno : res.state.nodeOf[idx']? with
    | none => simp [hno] at h
    | some v' =>
      simp only [hno] at h
      split at h
      · rename_i hvlt
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨rfl, hno, hvlt, rfl, rfl⟩
      · cases h

/-- What the scan has established about the classes seen so far (`S`). -/
private def SatScanInv {p : Problem} (core : CoreTBox p) (res : Result) (sig : Std.HashSet IRI)
    (certOk : Bool) (S : IRI → Prop) (acc : SatScan) : Prop :=
  (∀ x ∈ acc.1, S x ∧ ∃ idx v cr, classStatusAt core res x = some (idx, v, true, cr)) ∧
  (∀ x ∈ acc.2.1, S x ∧ certOk = true ∧ ∃ idx v, classStatusAt core res x = some (idx, v, false, false) ∧
      acc.2.2.1[x]? = some (subsumers core res sig idx)) ∧
  (∀ x ks, acc.2.2.1[x]? = some ks → S x ∧
      ∃ idx v cr, classStatusAt core res x = some (idx, v, false, cr) ∧ ks = subsumers core res sig idx) ∧
  (acc.2.2.2 = 0 → ∀ x, S x →
      (∃ idx v cr, classStatusAt core res x = some (idx, v, true, cr)) ∨ x ∈ acc.2.1)

private theorem satScanInv_step {p : Problem} {core : CoreTBox p} {res : Result}
    {sig : Std.HashSet IRI} {certOk : Bool} {S : IRI → Prop} {acc : SatScan} {a : IRI}
    (hI : SatScanInv core res sig certOk S acc) :
    SatScanInv core res sig certOk (fun x => S x ∨ x = a) (satScanStep core res sig certOk acc a) := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  unfold satScanStep
  cases hst : classStatusAt core res a with
  | none =>
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x ks hx => ?_, fun hc => ?_⟩
    · obtain ⟨hS, hr⟩ := h1 x hx; exact ⟨.inl hS, hr⟩
    · obtain ⟨hS, hr⟩ := h2 x hx; exact ⟨.inl hS, hr⟩
    · obtain ⟨hS, hr⟩ := h3 x ks hx; exact ⟨.inl hS, hr⟩
    · simp at hc
  | some t =>
    obtain ⟨idx, v, cl, cr⟩ := t
    cases cl with
    | true =>
      simp only [↓reduceIte]
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x ks hx => ?_, fun hc x hx => ?_⟩
      · rcases Array.mem_push.mp hx with hx | rfl
        · obtain ⟨hS, hr⟩ := h1 x hx; exact ⟨.inl hS, hr⟩
        · exact ⟨.inr rfl, idx, v, cr, hst⟩
      · obtain ⟨hS, hr⟩ := h2 x hx; exact ⟨.inl hS, hr⟩
      · obtain ⟨hS, hr⟩ := h3 x ks hx; exact ⟨.inl hS, hr⟩
      · rcases hx with hx | rfl
        · exact h4 hc x hx
        · exact .inl ⟨idx, v, cr, hst⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hks : ∀ x ks, (acc.2.2.1.insert a (subsumers core res sig idx))[x]? = some ks →
          (S x ∨ x = a) ∧ ∃ idx v cr, classStatusAt core res x = some (idx, v, false, cr) ∧
            ks = subsumers core res sig idx := by
        intro x ks hx
        rw [Std.HashMap.getElem?_insert] at hx
        by_cases hxa : a = x
        · subst hxa
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hx
          exact ⟨.inr rfl, idx, v, cr, hst, hx.symm⟩
        · simp only [beq_iff_eq, hxa, ↓reduceIte] at hx
          obtain ⟨hS, hr⟩ := h3 x ks hx; exact ⟨.inl hS, hr⟩
      have hnc : ∀ x ∈ acc.2.1, (S x ∨ x = a) ∧ certOk = true ∧ ∃ j w,
          classStatusAt core res x = some (j, w, false, false) ∧
            (acc.2.2.1.insert a (subsumers core res sig idx))[x]? = some (subsumers core res sig j) := by
        intro x hx
        obtain ⟨hS, hc, idx', v', hst', hk⟩ := h2 x hx
        refine ⟨.inl hS, hc, idx', v', hst', ?_⟩
        rw [Std.HashMap.getElem?_insert]
        by_cases hxa : a = x
        · subst hxa
          rw [hst] at hst'
          simp only [Option.some.injEq, Prod.mk.injEq] at hst'
          obtain ⟨rfl, -⟩ := hst'
          simp
        · simp only [beq_iff_eq, hxa, ↓reduceIte]; exact hk
      by_cases hco : (certOk && !cr) = true
      · simp only [hco, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hco
        obtain ⟨hcOk, hcr⟩ := hco
        subst hcr
        refine ⟨fun x hx => ?_, fun x hx => ?_, hks, fun hc x hx => ?_⟩
        · obtain ⟨hS, hr⟩ := h1 x hx; exact ⟨.inl hS, hr⟩
        · rcases Std.HashSet.mem_insert.mp hx with hx | hx
          · have hxa : a = x := beq_iff_eq.mp hx
            subst hxa
            exact ⟨.inr rfl, hcOk, idx, v, hst, by simp⟩
          · exact hnc x hx
        · rcases hx with hx | rfl
          · rcases h4 hc x hx with h | h
            · exact .inl h
            · exact .inr (Std.HashSet.mem_insert.mpr (.inr h))
          · exact .inr (Std.HashSet.mem_insert.mpr (.inl (beq_self_eq_true _)))
      · rw [ite_eq_right hco]
        refine ⟨fun x hx => ?_, hnc, hks, fun hc => ?_⟩
        · obtain ⟨hS, hr⟩ := h1 x hx; exact ⟨.inl hS, hr⟩
        · simp at hc

private theorem satScanInv_foldl {p : Problem} {core : CoreTBox p} {res : Result}
    {sig : Std.HashSet IRI} {certOk : Bool} (L : List IRI) :
    ∀ (S : IRI → Prop) (acc : SatScan), SatScanInv core res sig certOk S acc →
      SatScanInv core res sig certOk (fun x => S x ∨ x ∈ L)
        (L.foldl (satScanStep core res sig certOk) acc) := by
  induction L with
  | nil =>
    intro S acc hI
    have hS : (fun x => S x ∨ x ∈ ([] : List IRI)) = S := by funext x; simp
    rw [hS]; exact hI
  | cons a rest ih =>
    intro S acc hI
    have h := ih _ _ (satScanInv_step (a := a) hI)
    have hS : (fun x => (S x ∨ x = a) ∨ x ∈ rest) = (fun x => S x ∨ x ∈ a :: rest) := by
      funext x; apply propext; simp only [List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr h
    rw [hS] at h
    exact h

private theorem satScan_spec {p : Problem} (core : CoreTBox p) (res : Result)
    (sig : Std.HashSet IRI) (certOk : Bool) (L : List IRI) :
    SatScanInv core res sig certOk (fun x => x ∈ L)
      (L.foldl (satScanStep core res sig certOk) (#[], {}, {}, 0)) := by
  have h0 : SatScanInv core res sig certOk (fun _ => False) ((#[], {}, {}, 0) : SatScan) := by
    refine ⟨fun x hx => by simp at hx, fun x hx => by simp at hx, fun x ks hx => by simp at hx,
      fun _ x hx => hx.elim⟩
  have h := satScanInv_foldl L _ _ h0
  have hS : (fun x => False ∨ x ∈ L) = (fun x => x ∈ L) := by funext x; simp
  rw [hS] at h
  exact h


/-- What `analyzeSaturation` establishes about its seeds: clashed classes are unsatisfiable,
    known subsumers are entailed named classes, and once certified each non-critical class is
    satisfiable with exactly its known subsumers among `namedClasses`. -/
def SatSeedSound (o : Ontology) (namedClasses : List IRI) (s : SatSeedResult) : Prop :=
  (∀ a ∈ s.clashed, Entails datatypeMap o [.subClassOf (.named a) (.named nothing)]) ∧
  (∀ a, ∀ b ∈ s.knownSups.getD a #[],
    b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)]) ∧
  (s.certified = true →
    (∀ a ∈ s.nonCritical, a ∈ namedClasses ∧
      ¬ Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] ∧
      ∀ b ∈ namedClasses,
        (Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔ b ∈ s.knownSups.getD a #[])) ∧
    (s.nonCritical.isEmpty = false → Satisfiable datatypeMap o))

/-- `analyzeSaturation` is sound: its seeds satisfy `SatSeedSound`, and its pure hierarchy,
    when it has one, is exact under `datatypeMap`. -/
theorem analyzeSaturation_sound {o : Ontology} {namedClasses : List IRI} {s : SatSeedResult}
    (hs : analyzeSaturation o namedClasses = some s) :
    SatSeedSound o namedClasses s ∧
    ∀ h, s.pureHierarchy? = some h →
      (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
      (h.consistent = true →
        Satisfiable datatypeMap o ∧
        (∀ c, c ∈ h.unsatisfiable ↔
          c ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
        (∀ a b, (a, b) ∈ h.subsumptions ↔
          a ∈ namedClasses ∧ b ∈ namedClasses ∧
            Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  unfold analyzeSaturation at hs
  cases hallCore : namedClasses.all (fun c => isCoreClassIRI c && !usesAbsorbPrefix c) with
  | false => simp [hallCore] at hs
  | true =>
  simp only [hallCore, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
  have hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false := by
    intro c hc
    have h1 := List.all_eq_true.mp hallCore c hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact h1
  cases hnorm : normalizeWithDefs (absorbOntology o) with
  | none => simp [hnorm] at hs
  | some dp =>
  rcases dp with ⟨defs, p⟩
  simp only [hnorm] at hs
  cases hreal : problemUsesOwlReal p with
  | true => simp [hreal] at hs
  | false =>
  simp only [hreal, Bool.false_eq_true, ↓reduceIte] at hs
  generalize hcoreDef : CoreTBox.build p
      (.top :: namedClasses.map (fun a => .lit a true) ++ (aboxSeeds p).concepts) = core at hs
  generalize hautoDef : (if p.chains.isEmpty then none else buildCertifiedRoleAuto core core.index) = auto? at hs
  have hautoSound : ∀ auto, auto? = some auto → RoleAutoSound core auto := fun auto h =>
    auto?_sound core auto (hautoDef.trans h)
  generalize hresDef : runWithABoxLogged core namedClasses (aboxSeeds p) auto? = runOut at hs
  rcases runOut with ⟨namedArr, res, aboxStatus, log⟩
  dsimp only at hs
  cases hinc : (aboxStatus.inconsistent &&
      SatCheck.checkABoxInconsistent core (SatCheck.checkSatLog core auto? log) (aboxSeeds p)) with
  | true =>
    simp only [hinc, ↓reduceIte, Option.some.injEq] at hs
    subst hs
    obtain ⟨_, hincChk⟩ := Bool.and_eq_true_iff.mp hinc
    refine ⟨⟨fun a ha => by simp at ha, fun a b hb => by simp at hb,
      fun _ => ⟨fun a ha => by simp at ha, fun he => by simp at he⟩⟩, fun h hh => ?_⟩
    simp only [Option.some.injEq] at hh
    subst hh
    refine ⟨fun _ => ?_, fun hc => by cases hc⟩
    rw [← absorbOntology_sat_iff o, normalizeWithDefs_sat_iff hnorm, problem_sat_iff_models]
    rintro ⟨i, hm⟩
    exact SatCheck.checkABoxInconsistent_sound hm
      (SatCheck.checkSatLog_sound core i hm hautoSound log) hincChk
  | false =>
  simp only [hinc, Bool.false_eq_true, ↓reduceIte] at hs
  cases hmatch : SatCheck.checkSatStateMatches res.state (SatCheck.checkSatLog core auto? log) with
  | false => simp [hmatch] at hs
  | true =>
  simp only [hmatch, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
  have hfacts : ∀ i : Interpretation datatypeMap, p.Models i →
      SatCheck.SatFactsSound core res.state i := fun i hm =>
    SatCheck.checkSatStateMatches_sound
      (SatCheck.checkSatLog_sound core i hm hautoSound log) hmatch
  generalize hcertDef : (certifyCoreProblem core &&
    certifySatClosedStrict core res.state res.critical) = certOk at hs
  generalize hscanDef : namedClasses.foldl
    (satScanStep core res (buildSignatureSet namedClasses) certOk) (#[], {}, {}, 0) = scan at hs
  have hspec := hscanDef ▸ satScan_spec core res (buildSignatureSet namedClasses) certOk namedClasses
  obtain ⟨i1, i2, i3, i4⟩ := hspec
  -- Semantic facts about the saturation run.
  have S1 : ∀ a idx v cr, a ∈ namedClasses → classStatusAt core res a = some (idx, v, true, cr) →
      Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] := by
    intro a idx v cr ha hst
    obtain ⟨haCore, haPre⟩ := hclsCore a ha
    obtain ⟨hlk, hno, hvlt, hcl, -⟩ := classStatusAt_eq hst
    rw [← absorbOntology_entails_unsat_iff haPre, normalizeWithDefs_entails_unsat_iff hnorm haCore]
    intro i hm x hx
    exact satFacts_clashed_unsat core i res.state (hfacts i hm) hlk hno hvlt hcl.symm x hx
  have S2 : ∀ a idx v cr b, a ∈ namedClasses →
      classStatusAt core res a = some (idx, v, false, cr) →
      b ∈ subsumers core res (buildSignatureSet namedClasses) idx →
      b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)] := by
    intro a idx v cr b ha hst hb
    obtain ⟨haCore, haPre⟩ := hclsCore a ha
    obtain ⟨hlk, -, -, -, -⟩ := classStatusAt_eq hst
    have hb' := Array.mem_toList_iff.mpr hb
    have hbMem : b ∈ namedClasses := (mem_buildSignatureSet namedClasses b).mp
      (subsumers_mem_signature core res _ idx hb')
    obtain ⟨hbCore, hbPre⟩ := hclsCore b hbMem
    refine ⟨hbMem, ?_⟩
    rw [← absorbOntology_entails_subClass_iff haPre hbPre,
      normalizeWithDefs_entails_subClass_iff hnorm haCore hbCore]
    intro i hm x hx
    exact satFacts_subsumers_sound core i res _ (hfacts i hm) hlk hb' x hx
  have S3 : certOk = true → ∀ a idx v, a ∈ namedClasses →
      classStatusAt core res a = some (idx, v, false, false) →
      (¬ Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] ∧
        ∀ b ∈ namedClasses, (Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
          b ∈ subsumers core res (buildSignatureSet namedClasses) idx)) ∧
      Satisfiable datatypeMap o := by
    intro hc a idx v ha hst
    rw [← hcertDef, Bool.and_eq_true] at hc
    obtain ⟨hcertCore, hcertClosed⟩ := hc
    obtain ⟨haCore, haPre⟩ := hclsCore a ha
    obtain ⟨hlk, hno, hvlt, hcl, hcr⟩ := classStatusAt_eq hst
    have hact : ActiveNode res.state res.critical v := ⟨hvlt, hcr.symm, hcl.symm⟩
    refine ⟨⟨?_, fun b hb => ?_⟩, ?_⟩
    · rw [← absorbOntology_entails_unsat_iff haPre, normalizeWithDefs_entails_unsat_iff hnorm haCore]
      intro hun
      obtain ⟨i, hm, x, hx⟩ := certified_noncritical_sat core res hcertCore hcertClosed hlk hno hact
      exact hun i hm x hx
    · obtain ⟨hbCore, hbPre⟩ := hclsCore b hb
      rw [← absorbOntology_entails_subClass_iff haPre hbPre,
        normalizeWithDefs_entails_subClass_iff hnorm haCore hbCore, ← Array.mem_toList_iff]
      have hiff := certified_noncritical_subsumers_iff core res
        (buildSignatureSet namedClasses) hfacts hcertCore hcertClosed hlk hno hact hbCore
        ((mem_buildSignatureSet namedClasses b).mpr hb)
      exact hiff.symm
    · rw [← absorbOntology_sat_iff o, normalizeWithDefs_sat_iff hnorm, problem_sat_iff_models]
      exact certified_sat_of_active core res hcertCore hcertClosed hact
  -- The seeds.
  have hK : ∀ a, ∀ b ∈ scan.2.2.1.getD a #[],
      b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)] := by
    intro a b hb
    rw [Std.HashMap.getD_eq_getD_getElem?] at hb
    cases hk : scan.2.2.1[a]? with
    | none => rw [hk] at hb; simp at hb
    | some ks =>
      rw [hk, Option.getD_some] at hb
      obtain ⟨ha, idx, v, cr, hst, rfl⟩ := i3 a ks hk
      exact S2 a idx v cr b ha hst hb
  have hNC : certOk = true → ∀ a ∈ scan.2.1, a ∈ namedClasses ∧
      ¬ Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] ∧
      ∀ b ∈ namedClasses,
        (Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔ b ∈ scan.2.2.1.getD a #[]) := by
    intro hc a ha
    obtain ⟨haM, -, idx, v, hst, hget⟩ := i2 a ha
    obtain ⟨⟨hn, hiff⟩, -⟩ := S3 hc a idx v haM hst
    refine ⟨haM, hn, fun b hb => ?_⟩
    rw [Std.HashMap.getD_eq_getD_getElem?, hget, Option.getD_some]
    exact hiff b hb
  have hNE : certOk = true → scan.2.1.isEmpty = false → Satisfiable datatypeMap o := by
    intro hc hne
    obtain ⟨a, ha⟩ := Std.HashSet.isEmpty_eq_false_iff_exists_mem.mp hne
    obtain ⟨haM, -, idx, v, hst, -⟩ := i2 a ha
    exact (S3 hc a idx v haM hst).2
  have hCl : ∀ a ∈ scan.1, Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] := by
    intro a ha
    obtain ⟨haM, idx, v, cr, hst⟩ := i1 a ha
    exact S1 a idx v cr haM hst
  by_cases hpure : (certOk && scan.2.2.2 == 0 && hasActiveNode res) = true
  · rw [ite_eq_left hpure] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hpure
    obtain ⟨⟨hc, hcnt⟩, hactAny⟩ := hpure
    refine ⟨⟨hCl, hK, fun _ => ⟨hNC hc, hNE hc⟩⟩, fun h hh => ?_⟩
    simp only [Option.some.injEq] at hh
    subst hh
    have hall := i4 hcnt
    have hUn : ∀ a ∈ namedClasses, satClashed core res a = true →
        Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] := by
      intro a ha hu
      unfold satClashed at hu
      cases hst : classStatusAt core res a with
      | none => rw [hst] at hu; cases hu
      | some t =>
        obtain ⟨idx, v, cl, cr⟩ := t
        rw [hst] at hu
        subst hu
        exact S1 a idx v cr ha hst
    have hsatO : Satisfiable datatypeMap o := by
      rw [← hcertDef, Bool.and_eq_true] at hc
      obtain ⟨hcertCore, hcertClosed⟩ := hc
      rw [← absorbOntology_sat_iff o, normalizeWithDefs_sat_iff hnorm, problem_sat_iff_models]
      unfold hasActiveNode at hactAny
      obtain ⟨v, hvRange, hvAct⟩ := List.any_eq_true.mp hactAny
      have hvLt : v < res.state.rep.size := List.mem_range.mp hvRange
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvAct
      have hact : ActiveNode res.state res.critical v := ⟨hvLt, hvAct.2, hvAct.1⟩
      exact certified_sat_of_active core res hcertCore hcertClosed hact
    refine ⟨fun hc' => Bool.noConfusion hc', fun _ => ⟨hsatO, fun c => ?_, fun a b => ?_⟩⟩
    · simp only [buildHierarchyFromSat, List.mem_filter]
      constructor
      · rintro ⟨hcM, hu⟩
        exact ⟨hcM, hUn c hcM hu⟩
      · rintro ⟨hcM, hent⟩
        refine ⟨hcM, ?_⟩
        rcases hall c hcM with ⟨idx, v, cr, hst⟩ | hnc
        · simp [satClashed, hst]
        · exact absurd hent (hNC hc c hnc).2.1
    · simp only [buildHierarchyFromSat, List.mem_flatMap]
      constructor
      · rintro ⟨a', ha', hab⟩
        by_cases hu : satClashed core res a' = true
        · simp only [hu, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
          obtain ⟨b', hb', rfl, rfl⟩ := hab
          refine ⟨ha', hb', ?_⟩
          have hunsatA := hUn a' ha' hu
          intro i hi
          obtain ⟨assign, hsat⟩ := hunsatA i hi
          refine ⟨assign, fun ax hax => ?_⟩
          rw [List.mem_singleton.mp hax]
          intro x hx
          have hbot := hsat _ (List.mem_singleton_self _) x hx
          exact False.elim ((i.withAnonymous assign).nothingExt x hbot)
        · simp only [hu, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
          obtain ⟨b', hb', rfl, rfl⟩ := hab
          obtain ⟨hbM, hent⟩ := hK a' b' (Array.mem_toList_iff.mp hb')
          exact ⟨ha', hbM, hent⟩
      · rintro ⟨haM, hbM, hent⟩
        refine ⟨a, haM, ?_⟩
        rcases hall a haM with ⟨idx, v, cr, hst⟩ | hnc
        · have hu : satClashed core res a = true := by simp [satClashed, hst]
          simp only [hu, ↓reduceIte, List.mem_map]
          exact ⟨b, hbM, rfl⟩
        · obtain ⟨-, -, idx, v, hst, -⟩ := i2 a hnc
          have hu : satClashed core res a = false := by simp [satClashed, hst]
          simp only [hu, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq]
          exact ⟨b, Array.mem_toList_iff.mpr (((hNC hc a hnc).2.2 b hbM).mp hent), trivial, rfl⟩
  · rw [ite_eq_right hpure] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    exact ⟨⟨hCl, hK, fun hc => ⟨hNC hc, hNE hc⟩⟩, fun h hh => by cases hh⟩

end Sabrina.OWL2.Classifiers
