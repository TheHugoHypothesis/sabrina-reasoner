import Sabrina.Semantics.OWL2.ClassHierarchy
import Sabrina.Semantics.OWL2.RealTransfer

/-! # Classification results under the official semantics

A classifier proved correct under `datatypeMap` is correct under `realDatatypeMap` on every
real-free ontology (`Ontology.realFree`), because named-class queries are real-free. -/

namespace Sabrina.OWL2.Classification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-- What the classifiers prove: the consistency verdict, the unsatisfiable named classes and
    the subsumptions among named classes are exact under `dm`. -/
def HierarchyCorrect (dm : DatatypeMap) (o : Ontology) (namedClasses : List IRI)
    (h : ClassHierarchy) : Prop :=
  (h.consistent = false → ¬ Satisfiable dm o) ∧
  (h.consistent = true →
    Satisfiable dm o ∧
    (∀ c, c ∈ h.unsatisfiable ↔
      c ∈ namedClasses ∧ Entails dm o [.subClassOf (.named c) (.named nothing)]) ∧
    (∀ a b, (a, b) ∈ h.subsumptions ↔
      a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails dm o [.subClassOf (.named a) (.named b)]))

theorem HierarchyCorrect.toReal {o : Ontology} {namedClasses : List IRI} {h : ClassHierarchy}
    (ho : o.realFree = true) (hc : HierarchyCorrect datatypeMap o namedClasses h) :
    HierarchyCorrect realDatatypeMap o namedClasses h := by
  have hq : ∀ a b : IRI, Ontology.realFree [.subClassOf (.named a) (.named b)] = true :=
    fun _ _ => rfl
  obtain ⟨hinc, hcons⟩ := hc
  refine ⟨fun hf => fun hr => hinc hf ((satisfiable_real_iff ho).mpr hr), fun ht => ?_⟩
  obtain ⟨hsat, hunsat, hsub⟩ := hcons ht
  refine ⟨(satisfiable_real_iff ho).mp hsat, fun c => ?_, fun a b => ?_⟩
  · rw [hunsat c, entails_real_iff ho (hq _ _)]
  · rw [hsub a b, entails_real_iff ho (hq _ _)]

/-- Named instance checks carry over the same way. -/
theorem entails_classAssertion_real_iff {o : Ontology} (ho : o.realFree = true) (c a : IRI) :
    Entails datatypeMap o [.classAssertion (.named c) (.named a)] ↔
      Entails realDatatypeMap o [.classAssertion (.named c) (.named a)] :=
  entails_real_iff ho rfl

end Sabrina.OWL2.Classification
