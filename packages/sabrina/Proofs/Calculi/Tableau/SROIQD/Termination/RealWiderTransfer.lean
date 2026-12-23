import Sabrina.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer
import Proofs.Calculi.Tableau.SROIQD.Termination.RealDecision

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer`. -/

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

theorem sat_real_iff_of_isSome {p : Problem} (h : (encodeWiderData p).isSome = true) :
    p.Sat ↔ p.SatWith realDatatypeMap := by
  obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp h
  exact encodeWiderData_symbolic_real_iff hp'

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
