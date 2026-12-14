import Sabrina.Calculi.Tableau.SROIQD.Termination.RealDecision

/-! # `owl:real` under the official semantics

`datatypeMap` treats `owl:real` symbolically (`Value.irrational` witnesses). When the wider data
encoding of the normalized problem succeeds, `encodeWiderData_symbolic_real_iff` shows that the
problem has the same models' existence under `datatypeMap` and `realDatatypeMap`. Changing the
root of the problem to a data-free concept keeps the encoding, which gives the classification and
realization queries:

* `Ontology.realWider o`: the wider encoding of `normalizeWithDefs o` succeeds;
* `satisfiable_real_iff_wider`, `entails_subClass_real_iff_wider`,
  `entails_classAssertion_real_iff_wider`: under it, `datatypeMap` answers are
  `realDatatypeMap` answers. -/

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

/-- A concept without data: it adds nothing to the wider data encoding. -/
def _root_.Sabrina.OWL2.SROIQD.Concept.dataFree (c : Concept) : Prop :=
  c.dataPropsOf = [] ∧ c.dataLiteralsOf = [] ∧ c.dataRangesOf = []

private theorem allDataProps_root {p : Problem} {C : Concept} (hC : C.dataFree)
    (hp : p.root.dataFree) : ({ p with root := C } : Problem).allDataProps = p.allDataProps := by
  simp [Problem.allDataProps, Problem.allConcepts, hC.1, hp.1]

private theorem allDataLiterals_root {p : Problem} {C : Concept} (hC : C.dataFree)
    (hp : p.root.dataFree) :
    ({ p with root := C } : Problem).allDataLiterals = p.allDataLiterals := by
  simp [Problem.allDataLiterals, Problem.allConcepts, hC.2.1, hp.2.1]

private theorem allDataAtoms_root {p : Problem} {C : Concept} (hC : C.dataFree)
    (hp : p.root.dataFree) : ({ p with root := C } : Problem).allDataAtoms = p.allDataAtoms := by
  simp [Problem.allDataAtoms, Problem.allDataRanges, Problem.allConcepts, hC.2.2, hp.2.2]

/-- The wider encoding succeeds or fails independently of a data-free root. -/
theorem encodeWiderData_root_isSome {p : Problem} {C : Concept} (hC : C.dataFree)
    (hp : p.root.dataFree) (h : (encodeWiderData p).isSome = true) :
    (encodeWiderData { p with root := C }).isSome = true := by
  rw [encodeWiderData_eq_spec, Option.isSome_map] at h ⊢
  unfold buildWiderEncoding at h ⊢
  rw [allDataProps_root hC hp, allDataLiterals_root hC hp, allDataAtoms_root hC hp]
  dsimp only at h ⊢
  split at h
  · rename_i hc; simp only [hc, ↓reduceIte, Option.isSome_some]
  · cases h

theorem sat_real_iff_of_isSome {p : Problem} (h : (encodeWiderData p).isSome = true) :
    p.Sat ↔ p.SatWith realDatatypeMap := by
  obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp h
  exact encodeWiderData_symbolic_real_iff hp'

/-- A simple root concept that is invariant under `lowerBottom`, `substUnivDataConcept`,
    and `lowerTopDataConcept?`, and contains no data expressions. -/
private structure RootSafe (C : Concept) : Prop where
  dataFree : C.dataFree
  lowerBottom : C.lowerBottom = C
  substUniv : ∀ u, substUnivDataConcept u C = C
  lowerTop : lowerTopDataConcept? C = some C
  noTop : hasTopDataConcept C = false

private theorem top_rootSafe : RootSafe .top :=
  ⟨⟨rfl, rfl, rfl⟩, rfl, fun _ => rfl, rfl, rfl⟩

private theorem subClass_rootSafe (a b : IRI) :
    RootSafe (.conj (.lit a true) (.lit b false)) :=
  ⟨⟨rfl, rfl, rfl⟩, rfl, fun _ => rfl, rfl, rfl⟩

private theorem classAssertion_rootSafe (c a : IRI) :
    RootSafe (.conj (.nom (.named a) true) (.lit c false)) :=
  ⟨⟨rfl, rfl, rfl⟩, rfl, fun _ => rfl, rfl, rfl⟩

private theorem lowerBottom_root {p : Problem} {C : Concept} (hC : C.lowerBottom = C) :
    ({ p with root := C } : Problem).lowerBottom = { p.lowerBottom with root := C } := by
  simp only [Problem.lowerBottom, hC]

private theorem usesTopData_root {p : Problem} {C : Concept}
    (hp : hasTopDataConcept p.root = false) (hC : hasTopDataConcept C = false) :
    usesTopData { p with root := C } = usesTopData p := by
  simp only [usesTopData, hp, hC]

private theorem lowerTopDataDirect_root {q p1 : Problem} {C : Concept}
    (hq : lowerTopDataConcept? q.root = some q.root)
    (hC : lowerTopDataConcept? C = some C)
    (h : lowerTopDataDirect? q = some p1) :
    lowerTopDataDirect? { q with root := C } = some { p1 with root := C } ∧ p1.root = q.root := by
  unfold lowerTopDataDirect? at h ⊢
  dsimp only at h ⊢
  rw [hq] at h
  rw [hC]
  simp only [Option.bind_eq_some_iff, Option.map_some, Option.some.injEq] at h ⊢
  obtain ⟨tbox', ht, keys', hk, ca', hca, rfl⟩ := h
  exact ⟨⟨tbox', ht, keys', hk, ca', hca, rfl⟩, rfl⟩

private theorem lowerTopData_root_encode {p : Problem} {C : Concept}
    (hp : RootSafe p.root) (hC : RootSafe C)
    (h : (match lowerTopData? p with | some p1 => (encodeWiderData p1).isSome | none => false) = true) :
    (match lowerTopData? { p with root := C } with
     | some p1 => (encodeWiderData p1).isSome
     | none => false) = true := by
  unfold lowerTopData? at h ⊢
  rw [usesTopData_root hp.noTop hC.noTop]
  cases huse : usesTopData p with
  | false =>
    simp only [huse, Bool.not_false, ↓reduceIte] at h ⊢
    exact encodeWiderData_root_isSome hC.dataFree hp.dataFree h
  | true =>
    simp only [huse, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hbot : (univDataProps p.subData).contains bottomDataProperty with
    | true =>
      have hc1 : collapseUnivDataProps p = unsatDataProblem := by
        simp only [collapseUnivDataProps, hbot, ↓reduceIte]
      have hc2 : collapseUnivDataProps { p with root := C } = unsatDataProblem := by
        simp only [collapseUnivDataProps, hbot, ↓reduceIte]
      rw [hc1] at h; rw [hc2]; exact h
    | false =>
      have hcr : collapseUnivDataProps { p with root := C } = { collapseUnivDataProps p with root := C } := by
        simp only [collapseUnivDataProps, hbot, Bool.false_eq_true, ↓reduceIte, hC.substUniv]
      have hqr : (collapseUnivDataProps p).root = p.root := by
        simp only [collapseUnivDataProps, hbot, Bool.false_eq_true, ↓reduceIte, hp.substUniv]
      rw [hcr]
      cases hld : lowerTopDataDirect? (collapseUnivDataProps p) with
      | none => rw [hld] at h; cases h
      | some p1 =>
        rw [hld] at h
        have hq : lowerTopDataConcept? (collapseUnivDataProps p).root = some (collapseUnivDataProps p).root := by
          rw [hqr]; exact hp.lowerTop
        obtain ⟨hld', hpr⟩ := lowerTopDataDirect_root hq hC.lowerTop hld
        rw [hld']
        have hp1 : p1.root.dataFree := by rw [hpr, hqr]; exact hp.dataFree
        exact encodeWiderData_root_isSome hC.dataFree hp1 h

/-- Problem-level check: after lowering `owl:bottom*` and `owl:topDataProperty`,
    the wider data encoding succeeds. -/
def problemRealWider (p : Problem) : Bool :=
  match lowerTopData? p.lowerBottom with
  | some p1 => (encodeWiderData p1).isSome
  | none => false

theorem problemRealWider_sat_iff {p : Problem} (h : problemRealWider p = true) :
    p.Sat ↔ p.SatWith realDatatypeMap := by
  unfold problemRealWider at h
  cases hl : lowerTopData? p.lowerBottom with
  | none => simp [hl] at h
  | some p1 =>
    simp only [hl] at h
    exact (p.lowerBottom_satWith_iff (dm := datatypeMap)).symm.trans <|
      (lowerTopData_sat_iff hl).symm.trans <|
      (sat_real_iff_of_isSome h).trans <|
      (lowerTopData_real_sat_iff hl).trans
      (p.lowerBottom_satWith_iff (dm := realDatatypeMap))

theorem problemRealWider_root {p : Problem} {C : Concept}
    (hp : RootSafe p.root) (hC : RootSafe C) (h : problemRealWider p = true) :
    problemRealWider { p with root := C } = true := by
  unfold problemRealWider at h ⊢
  rw [lowerBottom_root hC.lowerBottom]
  have hp' : RootSafe p.lowerBottom.root := by
    change RootSafe p.root.lowerBottom
    rw [hp.lowerBottom]; exact hp
  exact lowerTopData_root_encode hp' hC h

/-- The runtime condition for an ontology with `owl:real`, `owl:topDataProperty`, or
    `owl:bottomDataProperty`: its normalized problem lowers and has a wider data encoding. -/
def _root_.Sabrina.OWL2.Ontology.realWider (o : Ontology) : Bool :=
  match Normalize.normalizeWithDefs o with
  | some (_, p) => problemRealWider p
  | none => false

private theorem realWider_spec {o : Ontology} (h : o.realWider = true) :
    ∃ defs p, Normalize.normalizeWithDefs o = some (defs, p) ∧ problemRealWider p = true := by
  unfold Ontology.realWider at h
  split at h
  · rename_i defs p hn; exact ⟨defs, p, hn, h⟩
  · cases h

private theorem lower_real (d : DataRange) (i : Interpretation realDatatypeMap) (y : i.Data) :
    dataHolds i y (DataRanges.lowerSmallRanges d).1 ↔ dataHolds i y d :=
  lowerSmallRanges_real_iff d i y

/-- **Consistency of ontologies with `owl:real` / built-in data properties** under the official
    semantics. -/
theorem satisfiable_real_iff_wider {o : Ontology} (h : o.realWider = true) :
    Satisfiable datatypeMap o ↔ Satisfiable realDatatypeMap o := by
  obtain ⟨defs, p, hn, he⟩ := realWider_spec h
  have hroot := Normalize.normalizeWithDefs_root hn
  exact (Normalize.normalizeWithDefs_sat_iff hn).trans <|
    (satisfiable_iff_sat p hroot).trans <| (problemRealWider_sat_iff he).trans <|
    (satisfiable_real_iff_satWith p hroot).symm.trans
      (Normalize.normalizeWithDefs_sat_iff_with (dm := realDatatypeMap) (fun _ ht => ht)
        lower_real hn).symm

theorem models_root_iff {dm : DatatypeMap} {i : Interpretation dm} {p : Problem} {C : Concept} :
    Problem.Models i { p with root := C } ↔ Problem.Models i p := by
  constructor <;> intro h <;> cases h <;> constructor <;> assumption

private theorem forall_iff_not_sat {dm : DatatypeMap} (p : Problem) (C : Concept)
    (Q : (i : Interpretation dm) → i.Object → Prop) (hC : ∀ (i : Interpretation dm) x, holds i x C ↔ ¬ Q i x) :
    (∀ i : Interpretation dm, p.Models i → ∀ x, Q i x) ↔
      ¬ ({ p with root := C } : Problem).SatWith dm := by
  constructor
  · rintro hall ⟨i, hm, x, hx⟩
    exact (hC i x).mp hx (hall i (models_root_iff.mp hm) x)
  · intro hn i hm x
    exact Classical.byContradiction fun hq => hn ⟨i, models_root_iff.mpr hm, x, (hC i x).mpr hq⟩

private theorem dataFree_subClass (a b : IRI) :
    (Concept.conj (.lit a true) (.lit b false)).dataFree := ⟨rfl, rfl, rfl⟩

private theorem dataFree_classAssertion (c a : IRI) :
    (Concept.conj (.nom (.named a) true) (.lit c false)).dataFree := ⟨rfl, rfl, rfl⟩

private theorem subClass_problem_iff {dm : DatatypeMap} (p : Problem) (a b : IRI) :
    (∀ i : Interpretation dm, p.Models i → ∀ x, i.classes a x → i.classes b x) ↔
      ¬ ({ p with root := .conj (.lit a true) (.lit b false) } : Problem).SatWith dm :=
  forall_iff_not_sat p _ (fun i x => i.classes a x → i.classes b x) fun i x => by
    simp only [holds]; constructor
    · rintro ⟨ha, hb⟩ h; exact hb (h ha)
    · intro h
      exact Classical.byContradiction fun h' =>
        h fun ha => Classical.byContradiction fun hb => h' ⟨ha, hb⟩

private theorem classAssertion_problem_iff {dm : DatatypeMap} (p : Problem) (c a : IRI) :
    (∀ i : Interpretation dm, p.Models i → i.classes c (i.individuals (.named a))) ↔
      ¬ ({ p with root := .conj (.nom (.named a) true) (.lit c false) } : Problem).SatWith dm := by
  rw [← forall_iff_not_sat p _ (fun i x => x = i.individuals (.named a) → i.classes c x) fun i x => by
    simp only [holds]; constructor
    · rintro ⟨rfl, hc⟩ h; exact hc (h rfl)
    · intro h
      exact Classical.byContradiction fun h' =>
        h fun hx => Classical.byContradiction fun hc => h' ⟨hx, hc⟩]
  constructor
  · intro h i hm x hx; subst hx; exact h i hm
  · intro h i hm; exact h i hm _ rfl

/-- **Named subsumptions of ontologies with `owl:real` / built-in data properties** under the
    official semantics. -/
theorem entails_subClass_real_iff_wider {o : Ontology} (h : o.realWider = true) (a b : IRI) :
    Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
      Entails realDatatypeMap o [.subClassOf (.named a) (.named b)] := by
  obtain ⟨defs, p, hn, he⟩ := realWider_spec h
  have hroot : RootSafe p.root := by rw [Normalize.normalizeWithDefs_root hn]; exact top_rootSafe
  have he' := problemRealWider_root hroot (subClass_rootSafe a b) he
  rw [Normalize.normalizeWithDefs_entails_subClass_iff_models (fun _ ht => ht)
      (fun d => (DataRanges.lowerSmallRanges d).2) hn,
    Normalize.normalizeWithDefs_entails_subClass_iff_models (dm := realDatatypeMap)
      (fun _ ht => ht) lower_real hn,
    subClass_problem_iff, subClass_problem_iff]
  exact not_congr (problemRealWider_sat_iff he')

/-- **Named class assertions of ontologies with `owl:real` / built-in data properties** under the
    official semantics. -/
theorem entails_classAssertion_real_iff_wider {o : Ontology} (h : o.realWider = true) (c a : IRI) :
    Entails datatypeMap o [.classAssertion (.named c) (.named a)] ↔
      Entails realDatatypeMap o [.classAssertion (.named c) (.named a)] := by
  obtain ⟨defs, p, hn, he⟩ := realWider_spec h
  have hroot : RootSafe p.root := by rw [Normalize.normalizeWithDefs_root hn]; exact top_rootSafe
  have he' := problemRealWider_root hroot (classAssertion_rootSafe c a) he
  rw [Normalize.normalizeWithDefs_entails_classAssertion_iff_models (fun _ ht => ht)
      (fun d => (DataRanges.lowerSmallRanges d).2) hn,
    Normalize.normalizeWithDefs_entails_classAssertion_iff_models (dm := realDatatypeMap)
      (fun _ ht => ht) lower_real hn,
    classAssertion_problem_iff, classAssertion_problem_iff]
  exact not_congr (problemRealWider_sat_iff he')

#print axioms satisfiable_real_iff_wider
#print axioms entails_subClass_real_iff_wider
#print axioms entails_classAssertion_real_iff_wider

end Sabrina.OWL2.SROIQD.Termination.WiderData
