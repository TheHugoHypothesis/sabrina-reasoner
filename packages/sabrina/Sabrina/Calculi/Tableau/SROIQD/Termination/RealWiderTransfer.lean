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

/-- The runtime condition for an ontology with `owl:real`: its normalized problem has a wider
    data encoding. -/
def _root_.Sabrina.OWL2.Ontology.realWider (o : Ontology) : Bool :=
  match Normalize.normalizeWithDefs o with
  | some (_, p) => (encodeWiderData p).isSome
  | none => false

private theorem top_dataFree : Concept.top.dataFree := ⟨rfl, rfl, rfl⟩

private theorem realWider_spec {o : Ontology} (h : o.realWider = true) :
    ∃ defs p, Normalize.normalizeWithDefs o = some (defs, p) ∧ (encodeWiderData p).isSome = true := by
  unfold Ontology.realWider at h
  split at h
  · rename_i defs p hn; exact ⟨defs, p, hn, h⟩
  · cases h

private theorem lower_real (d : DataRange) (i : Interpretation realDatatypeMap) (y : i.Data) :
    dataHolds i y (DataRanges.lowerSmallRanges d).1 ↔ dataHolds i y d :=
  lowerSmallRanges_real_iff d i y

/-- **Consistency of ontologies with `owl:real`** under the official semantics. -/
theorem satisfiable_real_iff_wider {o : Ontology} (h : o.realWider = true) :
    Satisfiable datatypeMap o ↔ Satisfiable realDatatypeMap o := by
  obtain ⟨defs, p, hn, he⟩ := realWider_spec h
  have hroot := Normalize.normalizeWithDefs_root hn
  exact (Normalize.normalizeWithDefs_sat_iff hn).trans <|
    (satisfiable_iff_sat p hroot).trans <| (sat_real_iff_of_isSome he).trans <|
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

/-- **Named subsumptions of ontologies with `owl:real`** under the official semantics. -/
theorem entails_subClass_real_iff_wider {o : Ontology} (h : o.realWider = true) (a b : IRI) :
    Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
      Entails realDatatypeMap o [.subClassOf (.named a) (.named b)] := by
  obtain ⟨defs, p, hn, he⟩ := realWider_spec h
  have hroot : p.root.dataFree := by rw [Normalize.normalizeWithDefs_root hn]; exact top_dataFree
  have he' := encodeWiderData_root_isSome (dataFree_subClass a b) hroot he
  rw [Normalize.normalizeWithDefs_entails_subClass_iff_models (fun _ ht => ht)
      (fun d => (DataRanges.lowerSmallRanges d).2) hn,
    Normalize.normalizeWithDefs_entails_subClass_iff_models (dm := realDatatypeMap)
      (fun _ ht => ht) lower_real hn,
    subClass_problem_iff, subClass_problem_iff]
  exact not_congr (sat_real_iff_of_isSome he')

/-- **Named class assertions of ontologies with `owl:real`** under the official semantics. -/
theorem entails_classAssertion_real_iff_wider {o : Ontology} (h : o.realWider = true) (c a : IRI) :
    Entails datatypeMap o [.classAssertion (.named c) (.named a)] ↔
      Entails realDatatypeMap o [.classAssertion (.named c) (.named a)] := by
  obtain ⟨defs, p, hn, he⟩ := realWider_spec h
  have hroot : p.root.dataFree := by rw [Normalize.normalizeWithDefs_root hn]; exact top_dataFree
  have he' := encodeWiderData_root_isSome (dataFree_classAssertion c a) hroot he
  rw [Normalize.normalizeWithDefs_entails_classAssertion_iff_models (fun _ ht => ht)
      (fun d => (DataRanges.lowerSmallRanges d).2) hn,
    Normalize.normalizeWithDefs_entails_classAssertion_iff_models (dm := realDatatypeMap)
      (fun _ ht => ht) lower_real hn,
    classAssertion_problem_iff, classAssertion_problem_iff]
  exact not_congr (sat_real_iff_of_isSome he')

#print axioms satisfiable_real_iff_wider
#print axioms entails_subClass_real_iff_wider
#print axioms entails_classAssertion_real_iff_wider

end Sabrina.OWL2.SROIQD.Termination.WiderData
