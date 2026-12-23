import Sabrina.Semantics.OWL2.RealHierarchy
import Proofs.Semantics.OWL2.ClassHierarchy
import Proofs.Semantics.OWL2.RealTransfer
import Proofs.Semantics.OWL2.RealTransferFull

/-! Proofs about `Sabrina.Semantics.OWL2.RealHierarchy`. -/

namespace Sabrina.OWL2.Classification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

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

theorem RealAgree.of_realFree {o : Ontology} (ho : o.realFree = true) : RealAgree o :=
  ⟨satisfiable_real_iff ho, fun _ _ => entails_real_iff ho rfl, entails_classAssertion_real_iff ho⟩

/-- Every rule-free OWL 2 DL ontology satisfies `RealAgree` unconditionally
    (`satisfiable_real_iff_all`, `entails_real_iff_all`). -/
theorem RealAgree.universal (o : Ontology) : RealAgree o :=
  ⟨satisfiable_real_iff_all o,
   fun _ _ => entails_real_iff_all o _,
   fun _ _ => entails_real_iff_all o _⟩

theorem HierarchyCorrect.toReal_all {o : Ontology} {namedClasses : List IRI} {h : ClassHierarchy}
    (hc : HierarchyCorrect datatypeMap o namedClasses h) :
    HierarchyCorrect realDatatypeMap o namedClasses h := by
  obtain ⟨hinc, hcons⟩ := hc
  refine ⟨fun hf hr => hinc hf ((satisfiable_real_iff_all o).mpr hr), fun ht => ?_⟩
  obtain ⟨hsat, hunsat, hsub⟩ := hcons ht
  refine ⟨(satisfiable_real_iff_all o).mp hsat, fun c => ?_, fun a b => ?_⟩
  · rw [hunsat c, entails_real_iff_all o _]
  · rw [hsub a b, entails_real_iff_all o _]

theorem HierarchyCorrect.toRealAgree {o : Ontology} {namedClasses : List IRI} {h : ClassHierarchy}
    (hA : RealAgree o) (hc : HierarchyCorrect datatypeMap o namedClasses h) :
    HierarchyCorrect realDatatypeMap o namedClasses h := by
  obtain ⟨hinc, hcons⟩ := hc
  refine ⟨fun hf => fun hr => hinc hf (hA.sat.mpr hr), fun ht => ?_⟩
  obtain ⟨hsat, hunsat, hsub⟩ := hcons ht
  refine ⟨hA.sat.mp hsat, fun c => ?_, fun a b => ?_⟩
  · rw [hunsat c, hA.sub]
  · rw [hsub a b, hA.sub]

end Sabrina.OWL2.Classification
