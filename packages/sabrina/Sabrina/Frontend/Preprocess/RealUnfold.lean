import Sabrina.Frontend.Preprocess.Normalize
import Sabrina.Semantics.OWL2.RealHierarchy

/-! # The official semantics through datatype definitions

`Ontology.realFree` rejects datatype definitions. Unfolding them first
(`Normalize.unfoldOntology`, which preserves satisfiability and entailment under every datatype
map whose built-ins are those of `datatypeMap`) widens the condition:

* `Ontology.realFreeUnfolded o`: `o` is real-free, or its unfolding is;
* `Ontology.queryRealFree o q`: as above, with the query `q` unfolded by the same definitions.

Under these conditions `datatypeMap` answers are answers under `realDatatypeMap`
(`satisfiable_real_iff'`, `entails_real_iff'`, `HierarchyCorrect.toReal'`). -/

namespace Sabrina.OWL2

open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Normalize

/-- Real-free, possibly after unfolding the datatype definitions. -/
def Ontology.realFreeUnfolded (o : Ontology) : Bool :=
  o.realFree || match unfoldOntology o with
    | some (_, o') => o'.realFree
    | none => false

/-- The condition for an entailment query `q` against `o`. -/
def Ontology.queryRealFree (o q : Ontology) : Bool :=
  (o.realFree && q.realFree) || match unfoldOntology o with
    | some (defs, o') => o'.realFree && match unfoldQuery defs q with
      | some q' => q'.realFree
      | none => false
    | none => false

private theorem real_builtin : ∀ t, realDatatypeMap.builtin t → datatypeMap.builtin t :=
  fun _ h => h

theorem satisfiable_real_iff_unfold {o o' : Ontology} {defs : DatatypeDefs}
    (h : unfoldOntology o = some (defs, o')) (ho' : o'.realFree = true) :
    Satisfiable datatypeMap o ↔ Satisfiable realDatatypeMap o :=
  (unfoldOntology_sat_iff_with (fun _ h => h) h).trans
    ((satisfiable_real_iff ho').trans (unfoldOntology_sat_iff_with real_builtin h).symm)

theorem entails_real_iff_unfold {o o' q q' : Ontology} {defs : DatatypeDefs}
    (h : unfoldOntology o = some (defs, o')) (ho' : o'.realFree = true)
    (hq : unfoldQuery defs q = some q') (hq' : q'.realFree = true) :
    Entails datatypeMap o q ↔ Entails realDatatypeMap o q :=
  (unfoldOntology_entails_iff_with (fun _ h => h) h hq).trans
    ((entails_real_iff ho' hq').trans (unfoldOntology_entails_iff_with real_builtin h hq).symm)

/-- **Satisfiability under `datatypeMap` is satisfiability under the official semantics** on
    ontologies that are real-free once their datatype definitions are unfolded. -/
theorem satisfiable_real_iff' {o : Ontology} (ho : o.realFreeUnfolded = true) :
    Satisfiable datatypeMap o ↔ Satisfiable realDatatypeMap o := by
  unfold Ontology.realFreeUnfolded at ho
  cases hr : o.realFree
  · simp only [hr, Bool.false_or] at ho
    split at ho
    · rename_i defs o' hu
      exact satisfiable_real_iff_unfold hu ho
    · cases ho
  · exact satisfiable_real_iff hr

/-- **Entailment under `datatypeMap` is entailment under the official semantics** when
    `Ontology.queryRealFree o q` holds. -/
theorem entails_real_iff' {o q : Ontology} (hq : o.queryRealFree q = true) :
    Entails datatypeMap o q ↔ Entails realDatatypeMap o q := by
  unfold Ontology.queryRealFree at hq
  cases hr : (o.realFree && q.realFree)
  · simp only [hr, Bool.false_or] at hq
    split at hq
    · rename_i defs o' hu
      simp only [Bool.and_eq_true] at hq
      obtain ⟨ho', hq⟩ := hq
      split at hq
      · rename_i q' huq
        exact entails_real_iff_unfold hu ho' huq hq
      · cases hq
    · cases hq
  · simp only [Bool.and_eq_true] at hr
    exact entails_real_iff hr.1 hr.2

/-- A query that unfolds to itself under any definitions and is real-free is covered whenever
    the ontology is. -/
theorem queryRealFree_of_fixed {o q : Ontology} (ho : o.realFreeUnfolded = true)
    (hq : q.realFree = true) (hfix : ∀ defs, unfoldQuery defs q = some q) :
    o.queryRealFree q = true := by
  unfold Ontology.realFreeUnfolded at ho
  unfold Ontology.queryRealFree
  cases hr : o.realFree
  · simp only [hr, Bool.false_or, Bool.false_and] at ho ⊢
    split at ho
    · rename_i defs o' hu
      simp only [ho, hfix, hq, Bool.and_self]
    · cases ho
  · simp [hq]

theorem queryRealFree_subClassOf_named {o : Ontology} (ho : o.realFreeUnfolded = true) (a b : IRI) :
    o.queryRealFree [.subClassOf (.named a) (.named b)] = true :=
  queryRealFree_of_fixed ho rfl fun _ => rfl

theorem queryRealFree_classAssertion_named {o : Ontology} (ho : o.realFreeUnfolded = true)
    (c a : IRI) : o.queryRealFree [.classAssertion (.named c) (.named a)] = true :=
  queryRealFree_of_fixed ho rfl fun _ => rfl

/-- `realFree` implies `realFreeUnfolded`. -/
theorem Ontology.realFreeUnfolded_of_realFree {o : Ontology} (ho : o.realFree = true) :
    o.realFreeUnfolded = true := by
  simp [Ontology.realFreeUnfolded, ho]

/-! ## Adding a data-free axiom -/

/-- An axiom that is not a datatype definition and unfolds to itself under any definitions. -/
def Axiom.unfoldFixed (ax : Axiom) : Prop :=
  (∀ defs, unfoldAxiom defs ax = some (some ax)) ∧ ∀ o, collectDefs (ax :: o) = collectDefs o

theorem unfoldOntology_cons_fixed {ax : Axiom} (hax : ax.unfoldFixed) {o o' : Ontology}
    {defs : DatatypeDefs} (h : unfoldOntology o = some (defs, o')) :
    unfoldOntology (ax :: o) = some (defs, ax :: o') := by
  unfold unfoldOntology at h ⊢
  rw [hax.2 o]
  obtain ⟨defs', hcd, h2⟩ := Option.bind_eq_some_iff.mp h
  rw [hcd]
  simp only [Option.bind_some] at h2 ⊢
  split at h2
  · rename_i hac
    obtain ⟨axs, hmap, heq⟩ := Option.map_eq_some_iff.mp h2
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [hac, ↓reduceIte, List.mapM_cons, hax.1 defs', hmap, bind, Option.bind_some,
      pure, Option.map_some, List.filterMap_cons]
    rfl
  · cases h2

theorem realFreeUnfolded_cons_fixed {ax : Axiom} (hax : ax.unfoldFixed) (har : ax.realFree = true)
    {o : Ontology} (ho : o.realFreeUnfolded = true) : Ontology.realFreeUnfolded (ax :: o) = true := by
  unfold Ontology.realFreeUnfolded at ho ⊢
  cases hr : o.realFree
  · simp only [hr, Bool.false_or] at ho
    split at ho
    · rename_i defs o' hu
      rw [unfoldOntology_cons_fixed hax hu]
      have ho2 : ∀ x ∈ o', x.realFree = true := by simpa [Ontology.realFree] using ho
      simp only [Ontology.realFree, List.all_cons, har, Bool.true_and, Bool.or_eq_true,
        List.all_eq_true]
      exact Or.inr ho2
    · cases ho
  · simp [Ontology.realFree, har, show o.all Axiom.realFree = true from hr]

/-! ## Classification results -/

namespace Classification

theorem HierarchyCorrect.toReal' {o : Ontology} {namedClasses : List IRI} {h : ClassHierarchy}
    (ho : o.realFreeUnfolded = true) (hc : HierarchyCorrect datatypeMap o namedClasses h) :
    HierarchyCorrect realDatatypeMap o namedClasses h := by
  obtain ⟨hinc, hcons⟩ := hc
  refine ⟨fun hf => fun hr => hinc hf ((satisfiable_real_iff' ho).mpr hr), fun ht => ?_⟩
  obtain ⟨hsat, hunsat, hsub⟩ := hcons ht
  refine ⟨(satisfiable_real_iff' ho).mp hsat, fun c => ?_, fun a b => ?_⟩
  · rw [hunsat c, entails_real_iff' (queryRealFree_subClassOf_named ho _ _)]
  · rw [hsub a b, entails_real_iff' (queryRealFree_subClassOf_named ho _ _)]

theorem entails_classAssertion_real_iff' {o : Ontology} (ho : o.realFreeUnfolded = true)
    (c a : IRI) :
    Entails datatypeMap o [.classAssertion (.named c) (.named a)] ↔
      Entails realDatatypeMap o [.classAssertion (.named c) (.named a)] :=
  entails_real_iff' (queryRealFree_classAssertion_named ho c a)

theorem RealAgree.of_unfolded {o : Ontology} (ho : o.realFreeUnfolded = true) : RealAgree o :=
  ⟨satisfiable_real_iff' ho, fun _ _ => entails_real_iff' (queryRealFree_subClassOf_named ho _ _),
    entails_classAssertion_real_iff' ho⟩

end Classification

end Sabrina.OWL2
