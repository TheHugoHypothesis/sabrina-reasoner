import Sabrina.Strategy.Pipeline.ELCoreModular
import Proofs.Strategy.Pipeline.EL
import Proofs.Calculi.Saturation.ELNormalizeSound
import Proofs.Calculi.Saturation.ParallelEL
import Proofs.Frontend.Preprocess.Locality
import Proofs.Semantics.OWL2.RealHierarchy

/-! Proofs about `Sabrina.Strategy.Pipeline.ELCoreModular`. -/

namespace Sabrina.OWL2.ELCoreModular

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.EL
open Sabrina.OWL2.Classification
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction

private theorem objectHolds_withUniv_of_in {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {r : ObjectProperty} {x y : i.Object}
    (h : propInUnivObj S r = true) :
    objectHolds (withUnivObjProps S i) r x y := by
  cases r with
  | named p => simp [objectHolds, withUnivObjProps, propInUnivObj] at h ⊢; simp [h]
  | inverse p => simp [objectHolds, withUnivObjProps, propInUnivObj] at h ⊢; simp [h]

private theorem objectHolds_withUniv_of_not_in {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {r : ObjectProperty} {x y : i.Object}
    (h : propInUnivObj S r = false) :
    objectHolds (withUnivObjProps S i) r x y ↔ objectHolds i r x y := by
  cases r with
  | named p => simp [objectHolds, withUnivObjProps, propInUnivObj] at h ⊢; simp [h]
  | inverse p => simp [objectHolds, withUnivObjProps, propInUnivObj] at h ⊢; simp [h]

private theorem objectHolds_withUniv_mono {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {r : ObjectProperty} {x y : i.Object}
    (h : objectHolds i r x y) :
    objectHolds (withUnivObjProps S i) r x y := by
  cases hp : propInUnivObj S r
  · exact (objectHolds_withUniv_of_not_in hp).mpr h
  · exact objectHolds_withUniv_of_in hp

private theorem dataHolds_withUniv {dm : DatatypeMap} (S : Std.HashSet IRI)
    (i : Interpretation dm) (x : i.Data) (dr : DataRange) :
    dataHolds (withUnivObjProps S i) x dr ↔ dataHolds i x dr := by
  induction dr with
  | datatype _ => rfl
  | complement _ ih => simp only [dataHolds, ih]
  | intersection _ _ iha ihb => simp only [dataHolds, iha, ihb]
  | union _ _ iha ihb => simp only [dataHolds, iha, ihb]
  | oneOf _ => rfl
  | restriction _ _ => rfl

private theorem atLeast_iff_of_iff {α : Type} {n : Nat} {p q : α → Prop}
    (h : ∀ x, p x ↔ q x) : AtLeast n p ↔ AtLeast n q := by
  constructor
  · rintro ⟨xs, hlen, hnd, hmem⟩
    exact ⟨xs, hlen, hnd, fun x hx => (h x).mp (hmem x hx)⟩
  · rintro ⟨xs, hlen, hnd, hmem⟩
    exact ⟨xs, hlen, hnd, fun x hx => (h x).mpr (hmem x hx)⟩

private theorem noObjPropInExpr_iff {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {c : ClassExpr} (h : noObjPropInExpr S c = true) :
    ∀ x : i.Object, classHolds (withUnivObjProps S i) x c ↔ classHolds i x c := by
  induction c with
  | named _ => intro _; rfl
  | complement a ih =>
    intro x; simp only [classHolds]; exact not_congr (ih h x)
  | intersection a b iha ihb =>
    simp only [noObjPropInExpr, Bool.and_eq_true] at h
    intro x; simp only [classHolds]; exact and_congr (iha h.1 x) (ihb h.2 x)
  | union a b iha ihb =>
    simp only [noObjPropInExpr, Bool.and_eq_true] at h
    intro x; simp only [classHolds]; exact or_congr (iha h.1 x) (ihb h.2 x)
  | oneOf _ => intro _; rfl
  | objectSome r a ih =>
    simp only [noObjPropInExpr, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x; simp only [classHolds]
    exact exists_congr fun y => and_congr (objectHolds_withUniv_of_not_in h.1) (ih h.2 y)
  | objectAll r a ih =>
    simp only [noObjPropInExpr, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x; simp only [classHolds]
    exact forall_congr' fun y => imp_congr (objectHolds_withUniv_of_not_in h.1) (ih h.2 y)
  | objectValue r a =>
    simp only [noObjPropInExpr, Bool.not_eq_true'] at h
    intro x; exact objectHolds_withUniv_of_not_in h
  | objectSelf r =>
    simp only [noObjPropInExpr, Bool.not_eq_true'] at h
    intro x; exact objectHolds_withUniv_of_not_in h
  | objectMin n r a ih =>
    simp only [noObjPropInExpr, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x; simp only [classHolds]
    exact atLeast_iff_of_iff fun y => and_congr (objectHolds_withUniv_of_not_in h.1) (ih h.2 y)
  | objectMax n r a ih =>
    simp only [noObjPropInExpr, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x; simp only [classHolds]
    exact not_congr (atLeast_iff_of_iff fun y => and_congr (objectHolds_withUniv_of_not_in h.1) (ih h.2 y))
  | objectExact n r a ih =>
    simp only [noObjPropInExpr, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x; simp only [classHolds, Exactly]
    have hiff : ∀ y, (objectHolds (withUnivObjProps S i) r x y ∧ classHolds (withUnivObjProps S i) y a) ↔
        (objectHolds i r x y ∧ classHolds i y a) :=
      fun y => and_congr (objectHolds_withUniv_of_not_in h.1) (ih h.2 y)
    exact and_congr (atLeast_iff_of_iff hiff) (not_congr (atLeast_iff_of_iff hiff))
  | dataSome _ dr =>
    intro x; simp only [classHolds, withUnivObjProps]
    exact exists_congr fun y => and_congr Iff.rfl (dataHolds_withUniv S i y dr)
  | dataAll _ dr =>
    intro x; simp only [classHolds, withUnivObjProps]
    exact forall_congr' fun y => imp_congr Iff.rfl (dataHolds_withUniv S i y dr)
  | dataValue _ _ => intro _; rfl
  | dataMin _ _ dr =>
    intro x; simp only [classHolds, withUnivObjProps]
    exact atLeast_iff_of_iff fun y => and_congr Iff.rfl (dataHolds_withUniv S i y dr)
  | dataMax _ _ dr =>
    intro x; simp only [classHolds, withUnivObjProps]
    exact not_congr (atLeast_iff_of_iff fun y => and_congr Iff.rfl (dataHolds_withUniv S i y dr))
  | dataExact _ p dr =>
    intro x; simp only [classHolds, Exactly, withUnivObjProps]
    have hiff : ∀ y, (i.dataProperties p x y ∧ dataHolds (withUnivObjProps S i) y dr) ↔
        (i.dataProperties p x y ∧ dataHolds i y dr) :=
      fun y => and_congr Iff.rfl (dataHolds_withUniv S i y dr)
    exact and_congr (atLeast_iff_of_iff hiff) (not_congr (atLeast_iff_of_iff hiff))

private theorem posObjPropInExpr_mono {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {c : ClassExpr} (h : posObjPropInExpr S c = true) :
    ∀ x : i.Object, classHolds i x c → classHolds (withUnivObjProps S i) x c := by
  induction c with
  | named _ => intro _ hx; exact hx
  | intersection a b iha ihb =>
    simp only [posObjPropInExpr, Bool.and_eq_true] at h
    intro x ⟨ha, hb⟩; exact ⟨iha h.1 x ha, ihb h.2 x hb⟩
  | union a b iha ihb =>
    simp only [posObjPropInExpr, Bool.and_eq_true] at h
    intro x hx; exact hx.elim (Or.inl ∘ iha h.1 x) (Or.inr ∘ ihb h.2 x)
  | oneOf _ => intro _ hx; exact hx
  | objectSome r a ih =>
    simp only [posObjPropInExpr] at h
    intro x ⟨y, hr, ha⟩; exact ⟨y, objectHolds_withUniv_mono hr, ih h y ha⟩
  | objectValue r a =>
    intro x hr; exact objectHolds_withUniv_mono hr
  | objectSelf r =>
    intro x hr; exact objectHolds_withUniv_mono hr
  | dataSome _ dr =>
    intro x ⟨y, hp, hd⟩; exact ⟨y, hp, (dataHolds_withUniv S i y dr).mpr hd⟩
  | dataAll _ dr =>
    intro x hall y hp; exact (dataHolds_withUniv S i y dr).mpr (hall y hp)
  | dataValue _ _ => intro _ hx; exact hx
  | dataMin _ _ dr =>
    intro x hx; exact (atLeast_iff_of_iff fun y => and_congr Iff.rfl (dataHolds_withUniv S i y dr)).mpr hx
  | dataMax _ _ dr =>
    intro x hx; exact (not_congr (atLeast_iff_of_iff fun y => and_congr Iff.rfl (dataHolds_withUniv S i y dr))).mpr hx
  | dataExact _ p dr =>
    intro x ⟨h1, h2⟩
    have hiff : ∀ y, (i.dataProperties p x y ∧ dataHolds (withUnivObjProps S i) y dr) ↔
        (i.dataProperties p x y ∧ dataHolds i y dr) :=
      fun y => and_congr Iff.rfl (dataHolds_withUniv S i y dr)
    exact ⟨(atLeast_iff_of_iff hiff).mpr h1, (not_congr (atLeast_iff_of_iff hiff)).mpr h2⟩
  | complement _ => intro x hx; exact (noObjPropInExpr_iff h x).mpr hx
  | objectAll _ _ => intro x hx; exact (noObjPropInExpr_iff h x).mpr hx
  | objectMin _ _ _ => intro x hx; exact (noObjPropInExpr_iff h x).mpr hx
  | objectMax _ _ _ => intro x hx; exact (noObjPropInExpr_iff h x).mpr hx
  | objectExact _ _ _ => intro x hx; exact (noObjPropInExpr_iff h x).mpr hx

private theorem rolePath_withUniv_of_not_in {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {rs : List ObjectProperty}
    (h : rs.all (!propInUnivObj S ·) = true) :
    ∀ x y : i.Object, rolePath (withUnivObjProps S i) rs x y ↔ rolePath i rs x y := by
  induction rs with
  | nil => intro _ _; rfl
  | cons r tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x y; simp only [rolePath]
    exact exists_congr fun z => and_congr (objectHolds_withUniv_of_not_in h.1) (ih h.2 z y)

private theorem pairwise_imp {α : Type} {P Q : α → α → Prop} {xs : List α}
    (himp : ∀ a ∈ xs, ∀ b ∈ xs, P a b → Q a b) (h : xs.Pairwise P) : xs.Pairwise Q := by
  induction xs with
  | nil => exact .nil
  | cons x tl ih =>
    cases h with
    | cons hx htl =>
      exact .cons (fun y hy => himp x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) (hx y hy))
        (ih (fun a ha b hb => himp a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) htl)

private theorem axiomHolds_withUniv_of_monotone {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {ax : Axiom}
    (hm : objPropMonotoneAxiom S ax = true) (hi : axiomHolds i ax) :
    axiomHolds (withUnivObjProps S i) ax := by
  cases ax with
  | subClassOf a b =>
    simp only [objPropMonotoneAxiom, Bool.and_eq_true] at hm
    intro (x : i.Object) hx
    exact posObjPropInExpr_mono (i := i) hm.2 x (hi x ((noObjPropInExpr_iff (i := i) hm.1 x).mp hx))
  | equivalentClasses cs =>
    simp only [objPropMonotoneAxiom, List.all_eq_true] at hm
    intro a ha b hb (x : i.Object)
    rw [noObjPropInExpr_iff (i := i) (hm a ha) x, noObjPropInExpr_iff (i := i) (hm b hb) x]
    exact hi a ha b hb x
  | disjointClasses cs =>
    simp only [objPropMonotoneAxiom, List.all_eq_true] at hm
    exact pairwise_imp (fun a ha b hb hab (x : i.Object) ⟨h1, h2⟩ =>
      hab x ⟨(noObjPropInExpr_iff (i := i) (hm a ha) x).mp h1,
             (noObjPropInExpr_iff (i := i) (hm b hb) x).mp h2⟩) hi
  | disjointUnion h cs =>
    simp only [objPropMonotoneAxiom, List.all_eq_true] at hm
    refine ⟨fun (x : i.Object) => ?_, pairwise_imp (fun a ha b hb hab (x : i.Object) ⟨h1, h2⟩ =>
      hab x ⟨(noObjPropInExpr_iff (i := i) (hm a ha) x).mp h1,
             (noObjPropInExpr_iff (i := i) (hm b hb) x).mp h2⟩) hi.2⟩
    change i.classes h x ↔ _
    rw [hi.1 x]
    constructor
    · rintro ⟨c, hc, hcx⟩; exact ⟨c, hc, (noObjPropInExpr_iff (i := i) (hm c hc) x).mpr hcx⟩
    · rintro ⟨c, hc, hcx⟩; exact ⟨c, hc, (noObjPropInExpr_iff (i := i) (hm c hc) x).mp hcx⟩
  | subObjectProperty r s =>
    simp only [objPropMonotoneAxiom, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) hx
    rcases hm with hs | ⟨hr, hs⟩
    · exact objectHolds_withUniv_of_in (i := i) hs
    · exact (objectHolds_withUniv_of_not_in (i := i) hs).mpr
        (hi x y ((objectHolds_withUniv_of_not_in (i := i) hr).mp hx))
  | subObjectPropertyChain rs s =>
    simp only [objPropMonotoneAxiom, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) hx
    rcases hm with hs | ⟨hrs, hs⟩
    · exact objectHolds_withUniv_of_in (i := i) hs
    · exact (objectHolds_withUniv_of_not_in (i := i) hs).mpr
        (hi x y ((rolePath_withUniv_of_not_in (i := i) hrs x y).mp hx))
  | equivalentObjectProperties rs =>
    simp only [objPropMonotoneAxiom, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true'] at hm
    intro r hr s hs (x : i.Object) (y : i.Object)
    rcases hm with hall | hnone
    · exact ⟨fun _ => objectHolds_withUniv_of_in (i := i) (hall s hs),
             fun _ => objectHolds_withUniv_of_in (i := i) (hall r hr)⟩
    · rw [objectHolds_withUniv_of_not_in (i := i) (hnone r hr),
          objectHolds_withUniv_of_not_in (i := i) (hnone s hs)]
      exact hi r hr s hs x y
  | disjointObjectProperties rs =>
    simp only [objPropMonotoneAxiom, List.all_eq_true, Bool.not_eq_true'] at hm
    exact pairwise_imp (fun r hr s hs hrs (x : i.Object) (y : i.Object) ⟨h1, h2⟩ =>
      hrs x y ⟨(objectHolds_withUniv_of_not_in (i := i) (hm r hr)).mp h1,
               (objectHolds_withUniv_of_not_in (i := i) (hm s hs)).mp h2⟩) hi
  | inverseObjectProperties r s =>
    simp only [objPropMonotoneAxiom, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object)
    rcases hm with ⟨hr, hs⟩ | ⟨hr, hs⟩
    · exact ⟨fun _ => objectHolds_withUniv_of_in (i := i) hs,
             fun _ => objectHolds_withUniv_of_in (i := i) hr⟩
    · rw [objectHolds_withUniv_of_not_in (i := i) hr, objectHolds_withUniv_of_not_in (i := i) hs]
      exact hi x y
  | objectPropertyDomain r c =>
    simp only [objPropMonotoneAxiom, Bool.and_eq_true, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) hxy
    exact (noObjPropInExpr_iff (i := i) hm.2 x).mpr
      (hi x y ((objectHolds_withUniv_of_not_in (i := i) hm.1).mp hxy))
  | objectPropertyRange r c =>
    simp only [objPropMonotoneAxiom, Bool.and_eq_true, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) hxy
    exact (noObjPropInExpr_iff (i := i) hm.2 y).mpr
      (hi x y ((objectHolds_withUniv_of_not_in (i := i) hm.1).mp hxy))
  | functionalObjectProperty r =>
    simp only [objPropMonotoneAxiom, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) (z : i.Object) h1 h2
    exact hi x y z ((objectHolds_withUniv_of_not_in (i := i) hm).mp h1)
      ((objectHolds_withUniv_of_not_in (i := i) hm).mp h2)
  | inverseFunctionalObjectProperty r =>
    simp only [objPropMonotoneAxiom, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) (z : i.Object) h1 h2
    exact hi x y z ((objectHolds_withUniv_of_not_in (i := i) hm).mp h1)
      ((objectHolds_withUniv_of_not_in (i := i) hm).mp h2)
  | reflexiveObjectProperty r =>
    intro (x : i.Object); exact objectHolds_withUniv_mono (i := i) (hi x)
  | irreflexiveObjectProperty r =>
    simp only [objPropMonotoneAxiom, Bool.not_eq_true'] at hm
    intro (x : i.Object) hx; exact hi x ((objectHolds_withUniv_of_not_in (i := i) hm).mp hx)
  | symmetricObjectProperty r =>
    intro (x : i.Object) (y : i.Object) hxy
    cases hp : propInUnivObj S r
    · exact (objectHolds_withUniv_of_not_in (i := i) hp).mpr
        (hi x y ((objectHolds_withUniv_of_not_in (i := i) hp).mp hxy))
    · exact objectHolds_withUniv_of_in (i := i) hp
  | asymmetricObjectProperty r =>
    simp only [objPropMonotoneAxiom, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) h1 h2
    exact hi x y ((objectHolds_withUniv_of_not_in (i := i) hm).mp h1)
      ((objectHolds_withUniv_of_not_in (i := i) hm).mp h2)
  | transitiveObjectProperty r =>
    intro (x : i.Object) (y : i.Object) (z : i.Object) h1 h2
    cases hp : propInUnivObj S r
    · exact (objectHolds_withUniv_of_not_in (i := i) hp).mpr
        (hi x y z ((objectHolds_withUniv_of_not_in (i := i) hp).mp h1)
          ((objectHolds_withUniv_of_not_in (i := i) hp).mp h2))
    · exact objectHolds_withUniv_of_in (i := i) hp
  | subDataProperty _ _ => exact hi
  | equivalentDataProperties _ => exact hi
  | disjointDataProperties _ => exact hi
  | dataPropertyDomain r c =>
    simp only [objPropMonotoneAxiom] at hm
    intro (x : i.Object) (y : i.Data) hxy; exact (noObjPropInExpr_iff (i := i) hm x).mpr (hi x y hxy)
  | dataPropertyRange r t =>
    intro (x : i.Object) (y : i.Data) hxy; exact (dataHolds_withUniv S i y t).mpr (hi x y hxy)
  | functionalDataProperty _ => exact hi
  | datatypeDefinition r t =>
    intro (y : i.Data); rw [dataHolds_withUniv S i y t]; exact hi y
  | hasKey c rs ds =>
    simp only [objPropMonotoneAxiom, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) hx hy hnx hny hrs hds
    exact hi x y ((noObjPropInExpr_iff (i := i) hm.1 x).mp hx)
      ((noObjPropInExpr_iff (i := i) hm.1 y).mp hy) hnx hny
      (fun r hr => let ⟨z, hnz, h1, h2⟩ := hrs r hr
        ⟨z, hnz, (objectHolds_withUniv_of_not_in (i := i) (hm.2 r hr)).mp h1,
                 (objectHolds_withUniv_of_not_in (i := i) (hm.2 r hr)).mp h2⟩) hds
  | sameIndividuals _ => exact hi
  | differentIndividuals _ => exact hi
  | classAssertion c a =>
    simp only [objPropMonotoneAxiom] at hm
    exact posObjPropInExpr_mono (i := i) hm _ hi
  | objectAssertion r a b =>
    exact objectHolds_withUniv_mono (i := i) hi
  | negativeObjectAssertion r a b =>
    simp only [objPropMonotoneAxiom, Bool.not_eq_true'] at hm
    intro h; exact hi ((objectHolds_withUniv_of_not_in (i := i) hm).mp h)
  | dataAssertion _ _ _ => exact hi
  | negativeDataAssertion _ _ _ => exact hi

private theorem axiomHolds_withUniv_of_satisfied {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {ax : Axiom} (h : isUnivSatisfiedAxiom S ax = true) :
    axiomHolds (withUnivObjProps S i) ax := by
  cases ax with
  | symmetricObjectProperty r =>
    intro _ _ _; exact objectHolds_withUniv_of_in (i := i) h
  | transitiveObjectProperty r =>
    intro _ _ _ _ _; exact objectHolds_withUniv_of_in (i := i) h
  | reflexiveObjectProperty r =>
    intro _; exact objectHolds_withUniv_of_in (i := i) h
  | inverseObjectProperties r s =>
    simp only [isUnivSatisfiedAxiom, Bool.and_eq_true] at h
    intro _ _; exact ⟨fun _ => objectHolds_withUniv_of_in (i := i) h.2,
                      fun _ => objectHolds_withUniv_of_in (i := i) h.1⟩
  | _ => simp [isUnivSatisfiedAxiom] at h

/-- Exactness of positive-monotone object-property erasure: dropping `oDrop` from `o` preserves
    satisfiability and every named class subsumption over arbitrary `DatatypeMap`. -/
theorem univObjProp_erasure_exact {dm : DatatypeMap} {o oKeep oDrop : Ontology}
    {S : Std.HashSet IRI}
    (hpart : ∀ a ∈ o, a ∈ oKeep ∨ a ∈ oDrop)
    (hsub : ∀ a ∈ oKeep, a ∈ o)
    (hmono : ∀ a ∈ oKeep, objPropMonotoneAxiom S a = true)
    (hdrop : ∀ a ∈ oDrop, isUnivSatisfiedAxiom S a = true) :
    (Satisfiable dm o ↔ Satisfiable dm oKeep) ∧
    (∀ a b : IRI, Entails dm o [.subClassOf (.named a) (.named b)] ↔
                  Entails dm oKeep [.subClassOf (.named a) (.named b)]) := by
  have hlift : ∀ (i : Interpretation dm), models i oKeep → models (withUnivObjProps S i) o := by
    intro i ⟨assign, hs⟩
    refine ⟨assign, fun ax hax => ?_⟩
    change axiomHolds (withUnivObjProps S (i.withAnonymous assign)) ax
    rcases hpart ax hax with hk | hd
    · exact axiomHolds_withUniv_of_monotone (hmono ax hk) (hs ax hk)
    · exact axiomHolds_withUniv_of_satisfied (hdrop ax hd)
  refine ⟨⟨fun ⟨i, assign, hs⟩ => ⟨i, assign, fun a ha => hs a (hsub a ha)⟩,
           fun ⟨i, hm⟩ => ⟨withUnivObjProps S i, hlift i hm⟩⟩, fun a b => ⟨?_, ?_⟩⟩
  · intro hent i hm
    obtain ⟨assign, hs⟩ := hent (withUnivObjProps S i) (hlift i hm)
    exact ⟨assign, fun ax hax => by
      simp only [List.mem_singleton] at hax; subst hax
      exact hs _ (List.mem_singleton.mpr rfl)⟩
  · intro hent i ⟨assign, hs⟩
    exact hent i ⟨assign, fun ax hax => hs ax (hsub ax hax)⟩

/-- Erasure changes neither consistency nor any named subsumption. -/
theorem erasePositiveObjProps_exact {dm : DatatypeMap} {o oEL oNonEL : Ontology}
    (ho : ∀ a, a ∈ o ↔ a ∈ oEL ∨ a ∈ oNonEL) :
    (Satisfiable dm o ↔ Satisfiable dm (oEL ++ erasePositiveObjProps oEL oNonEL)) ∧
    (∀ a b : IRI, Entails dm o [.subClassOf (.named a) (.named b)] ↔
      Entails dm (oEL ++ erasePositiveObjProps oEL oNonEL) [.subClassOf (.named a) (.named b)]) := by
  have same : (Satisfiable dm o ↔ Satisfiable dm (oEL ++ oNonEL)) ∧
      (∀ a b : IRI, Entails dm o [.subClassOf (.named a) (.named b)] ↔
        Entails dm (oEL ++ oNonEL) [.subClassOf (.named a) (.named b)]) := by
    have hm : ∀ i : Interpretation dm, models i o ↔ models i (oEL ++ oNonEL) := fun i =>
      exists_congr fun s => forall_congr' fun a => by rw [ho a, List.mem_append]
    exact ⟨exists_congr hm, fun a b => forall_congr' fun i => by rw [hm i]⟩
  unfold erasePositiveObjProps
  dsimp only
  generalize erasableObjProps oEL oNonEL = S
  split
  · exact same
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      refine univObjProp_erasure_exact (S := S) (oDrop := oNonEL.filter (isUnivSatisfiedAxiom S ·))
        (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_) (fun a ha => (List.mem_filter.mp ha).2)
      · rcases (ho a).mp ha with h | h
        · exact .inl (List.mem_append_left _ h)
        · cases hs : isUnivSatisfiedAxiom S a with
          | true => exact .inr (List.mem_filter.mpr ⟨h, hs⟩)
          | false => exact .inl (List.mem_append_right _ (List.mem_filter.mpr ⟨h, by simp [hs]⟩))
      · rcases List.mem_append.mp ha with h | h
        · exact (ho a).mpr (.inl h)
        · exact (ho a).mpr (.inr (List.mem_filter.mp h).1)
      · rcases List.mem_append.mp ha with h | h
        · exact hc.1 a h
        · exact hc.2 a h
    · exact same

/-- Core soundness theorem for the EL-local side: if `(mSafe, σSafe)` is a `ValidBotModule` of
    `oEL` and every axiom in `oNonEL` is ⊥-local wrt `σSafe`, then `(mSafe, σSafe)` is a
    `ValidBotModule` of the entire ontology `o`. -/
theorem validBotModule_of_el_split {o oEL oNonEL mSafe : Ontology} {seed σSafe : Sig}
    (hpart : ∀ a ∈ o, a ∈ oEL ∨ a ∈ oNonEL)
    (hsubEL : ∀ a ∈ oEL, a ∈ o)
    (hvEL : ValidBotModule oEL seed mSafe σSafe)
    (hNonEL : ∀ a ∈ oNonEL, isBotLocalAxiom σSafe a = true) :
    ValidBotModule o seed mSafe σSafe where
  subset a ha := hsubEL a (hvEL.subset a ha)
  seedSub := hvEL.seedSub
  modSig := hvEL.modSig
  localRest a ha hnot := by
    rcases hpart a ha with hEL | hNE
    · exact hvEL.localRest a hEL hnot
    · exact hNonEL a hNE

private theorem exprSig_named_subset {σ : Sig} {a : IRI} (ha : σ.hasCls a = true) :
    (exprSig (.named a)).Subset σ := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [exprSig, Sig.addCls, Sig.empty, Sig.hasCls, List.contains_iff_mem] at hx
    by_cases h1 : a == thing || a == nothing
    · simp [h1] at hx
    · simp [h1, addUnique] at hx; subst hx; exact ha
  · simp only [exprSig, Sig.addCls, Sig.empty, Sig.hasObj, List.contains_iff_mem] at hx
    by_cases h1 : a == thing || a == nothing <;> simp [h1] at hx
  · simp only [exprSig, Sig.addCls, Sig.empty, Sig.hasData, List.contains_iff_mem] at hx
    by_cases h1 : a == thing || a == nothing <;> simp [h1] at hx

private theorem exprSig_nothing_subset (σ : Sig) :
    (exprSig (.named nothing)).Subset σ := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
    simp [exprSig, Sig.addCls, Sig.empty, Sig.hasCls, Sig.hasObj, Sig.hasData] at hx

private theorem sig_union_subset {s1 s2 σ : Sig} (h1 : s1.Subset σ) (h2 : s2.Subset σ) :
    (s1.union s2).Subset σ := by
  have fold_mem : ∀ (ys xs : List IRI) (x : IRI),
      x ∈ ys.foldl addUnique xs → x ∈ xs ∨ x ∈ ys := by
    intro ys
    induction ys with
    | nil => intro xs x hx; exact .inl hx
    | cons y tl ih =>
      intro xs x hx
      rcases ih _ x hx with h | h
      · unfold addUnique at h
        split at h
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact .inr (List.mem_cons_self ..)
          · exact .inl h'
      · exact .inr (List.mem_cons_of_mem _ h)
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Sig.union, Sig.hasCls, List.contains_iff_mem] at hx
    rcases fold_mem _ _ x hx with h | h
    · exact h1.1 x (List.contains_iff_mem.mpr h)
    · exact h2.1 x (List.contains_iff_mem.mpr h)
  · simp only [Sig.union, Sig.hasObj, List.contains_iff_mem] at hx
    rcases fold_mem _ _ x hx with h | h
    · exact h1.2.1 x (List.contains_iff_mem.mpr h)
    · exact h2.2.1 x (List.contains_iff_mem.mpr h)
  · simp only [Sig.union, Sig.hasData, List.contains_iff_mem] at hx
    rcases fold_mem _ _ x hx with h | h
    · exact h1.2.2 x (List.contains_iff_mem.mpr h)
    · exact h2.2.2 x (List.contains_iff_mem.mpr h)

/-- For any class `a` in a certified ⊥-module `(mSafe, σSafe)` of `o` with `mSafe ⊆ oEL ⊆ o`,
    unsatisfiability of `a` in `o` coincides with unsatisfiability in `oEL`. -/
theorem elLocal_unsat_iff {dm : DatatypeMap} {o oEL mSafe : Ontology} {seed σSafe : Sig} {a : IRI}
    (hsubEL : ∀ ax ∈ oEL, ax ∈ o)
    (hv : ValidBotModule o seed mSafe σSafe)
    (hmSubEL : ∀ ax ∈ mSafe, ax ∈ oEL)
    (ha : σSafe.hasCls a = true) :
    Entails dm o [.subClassOf (.named a) (.named nothing)] ↔
      Entails dm oEL [.subClassOf (.named a) (.named nothing)] := by
  have hq : ∀ q ∈ ([.subClassOf (.named a) (.named nothing)] : Ontology), (axiomSig q).Subset σSafe := by
    intro q hq
    simp only [List.mem_singleton] at hq; subst hq
    exact sig_union_subset (exprSig_named_subset ha) (exprSig_nothing_subset σSafe)
  constructor
  · intro hent
    have hm := (hv.entails_iff_of_signature hq).mp hent
    intro i ⟨assign, hsat⟩
    exact hm i ⟨assign, fun ax hax => hsat ax (hmSubEL ax hax)⟩
  · intro hent i ⟨assign, hsat⟩
    exact hent i ⟨assign, fun ax hax => hsat ax (hsubEL ax hax)⟩

/-- For any class `a ∈ σSafe` (with `mSafe ⊆ oEL ⊆ o` a `ValidBotModule` of `o`) and ANY
    named class `b ≠ owl:Thing`, `o ⊨ a ⊑ b ↔ oEL ⊨ a ⊑ b`. -/
theorem elLocal_sub_iff {dm : DatatypeMap} {o oEL mSafe : Ontology} {seed σSafe : Sig} {a b : IRI}
    (hsubEL : ∀ ax ∈ oEL, ax ∈ o)
    (hv : ValidBotModule o seed mSafe σSafe)
    (hmSubEL : ∀ ax ∈ mSafe, ax ∈ oEL)
    (ha : σSafe.hasCls a = true)
    (hbTop : b ≠ thing) :
    Entails dm o [.subClassOf (.named a) (.named b)] ↔
      Entails dm oEL [.subClassOf (.named a) (.named b)] := by
  by_cases hb : σSafe.hasCls b = true
  · have hq : ∀ q ∈ ([.subClassOf (.named a) (.named b)] : Ontology), (axiomSig q).Subset σSafe := by
      intro q hq
      simp only [List.mem_singleton] at hq; subst hq
      exact sig_union_subset (exprSig_named_subset ha) (exprSig_named_subset hb)
    constructor
    · intro hent
      have hm := (hv.entails_iff_of_signature hq).mp hent
      intro i ⟨assign, hsat⟩
      exact hm i ⟨assign, fun ax hax => hsat ax (hmSubEL ax hax)⟩
    · intro hent i ⟨assign, hsat⟩
      exact hent i ⟨assign, fun ax hax => hsat ax (hsubEL ax hax)⟩
  · have hbFalse : σSafe.hasCls b = false := by
      cases h : σSafe.hasCls b
      · rfl
      · exact absurd h hb
    constructor
    · intro hent
      by_cases hunsat : Entails dm o [.subClassOf (.named a) (.named nothing)]
      · have hunsatEL := (elLocal_unsat_iff hsubEL hv hmSubEL ha).mp hunsat
        intro i hi
        obtain ⟨assign, hbot⟩ := hunsatEL i hi
        refine ⟨assign, fun ax hax => ?_⟩
        simp only [List.mem_singleton] at hax; subst hax
        intro x hx
        exact False.elim (i.nothingExt x (hbot _ (List.mem_singleton.mpr rfl) x hx))
      · have hvA : ValidBotModule o (exprSig (.named a)) mSafe σSafe :=
          ⟨hv.subset, exprSig_named_subset ha, hv.modSig, hv.localRest⟩
        exact False.elim (hvA.not_entails_sub_of_absent hunsat hbFalse hbTop hent)
    · intro hent i ⟨assign, hsat⟩
      exact hent i ⟨assign, fun ax hax => hsat ax (hsubEL ax hax)⟩

/-- For any class `a ∈ σRes` of a certified ⊥-module `(mRes, σRes)` of `o` and ANY `b ≠ thing`:
    - `o ⊨ a ⊑ ⊥ ↔ mRes ⊨ a ⊑ ⊥`
    - if `b ∈ σRes`: `o ⊨ a ⊑ b ↔ mRes ⊨ a ⊑ b`
    - if `b ∉ σRes`: `o ⊨ a ⊑ b ↔ mRes ⊨ a ⊑ ⊥`. -/
theorem resModule_sub_iff {dm : DatatypeMap} {o mRes : Ontology} {seed σRes : Sig} {a b : IRI}
    (hv : ValidBotModule o seed mRes σRes)
    (ha : σRes.hasCls a = true)
    (hbTop : b ≠ thing) :
    (Entails dm o [.subClassOf (.named a) (.named nothing)] ↔
      Entails dm mRes [.subClassOf (.named a) (.named nothing)]) ∧
    (σRes.hasCls b = true →
      (Entails dm o [.subClassOf (.named a) (.named b)] ↔
        Entails dm mRes [.subClassOf (.named a) (.named b)])) ∧
    (σRes.hasCls b = false →
      (Entails dm o [.subClassOf (.named a) (.named b)] ↔
        Entails dm mRes [.subClassOf (.named a) (.named nothing)])) := by
  have hunsat : Entails dm o [.subClassOf (.named a) (.named nothing)] ↔
      Entails dm mRes [.subClassOf (.named a) (.named nothing)] :=
    elLocal_unsat_iff hv.subset hv (fun _ h => h) ha
  refine ⟨hunsat, fun hb => ?_, fun hbFalse => ?_⟩
  · exact elLocal_sub_iff hv.subset hv (fun _ h => h) ha hbTop
  · constructor
    · intro hent
      by_cases hu : Entails dm o [.subClassOf (.named a) (.named nothing)]
      · exact hunsat.mp hu
      · have hvA : ValidBotModule o (exprSig (.named a)) mRes σRes :=
          ⟨hv.subset, exprSig_named_subset ha, hv.modSig, hv.localRest⟩
        exact False.elim (hvA.not_entails_sub_of_absent hu hbFalse hbTop hent)
    · intro hbot i hi
      have hbotO := hunsat.mpr hbot
      obtain ⟨assign, h⟩ := hbotO i hi
      refine ⟨assign, fun ax hax => ?_⟩
      simp only [List.mem_singleton] at hax; subst hax
      intro x hx
      exact False.elim (i.nothingExt x (h _ (List.mem_singleton.mpr rfl) x hx))

private theorem nameIndex_spec {NC : List IRI} (hnd : NC.Nodup) (b : IRI) (j : Nat) :
    (nameIndex NC)[b]? = some j ↔ NC[j]? = some b := by
  have key : ∀ (L : List (IRI × Nat)) (m : Std.HashMap IRI Nat), (L.map Prod.fst).Nodup →
      ((L.foldl (fun m (c, i) => m.insert c i) m)[b]? = some j ↔
        (b, j) ∈ L ∨ (b ∉ L.map Prod.fst ∧ m[b]? = some j)) := by
    intro L
    induction L with
    | nil => intro m _; simp
    | cons x L ih =>
      obtain ⟨c, i⟩ := x
      intro m hn
      rw [List.map_cons, List.nodup_cons] at hn
      rw [List.foldl_cons, ih _ hn.2, Std.HashMap.getElem?_insert]
      by_cases hc : c = b
      · subst hc
        have hno : ∀ k, (c, k) ∉ L := fun k hk => hn.1 (List.mem_map.mpr ⟨_, hk, rfl⟩)
        simp only [hno, beq_self_eq_true, ↓reduceIte, Option.some.injEq, false_or, List.mem_cons,
          Prod.mk.injEq, true_and, or_false, List.map_cons, true_or, not_true, false_and]
        exact ⟨fun h => h.2.symm, fun h => ⟨hn.1, h.symm⟩⟩
      · simp [hc, Ne.symm hc]
  have hz : NC.zipIdx.map Prod.fst = NC := by simp
  unfold nameIndex
  rw [key _ _ (hz.symm ▸ hnd), hz]
  simp [List.mem_zipIdx_iff_getElem?]

private theorem supIndex_spec (idx : Std.HashMap IRI Nat) (subs : List (IRI × IRI)) (a : IRI)
    (j : Nat) : ((supIndex idx subs)[a]?.getD {}).contains j = true ↔
      ∃ b, (a, b) ∈ subs ∧ idx[b]? = some j := by
  unfold supIndex
  have key : ∀ (L : List (IRI × IRI)) (m : Std.HashMap IRI (Std.HashSet Nat)),
      ((L.foldl (fun m (a, b) =>
        match idx[b]? with
        | some j => m.alter a fun cur => some ((cur.getD {}).insert j)
        | none => m) m)[a]?.getD {}).contains j = true ↔
        (m[a]?.getD {}).contains j = true ∨ ∃ b, (a, b) ∈ L ∧ idx[b]? = some j := by
    intro L
    induction L with
    | nil => intro m; simp
    | cons x L ih =>
      obtain ⟨a', b'⟩ := x
      intro m
      rw [List.foldl_cons, ih]
      have hstep : ((match idx[b']? with
          | some j => m.alter a' fun cur => some ((cur.getD {}).insert j)
          | none => m)[a]?.getD {}).contains j = true ↔
          (m[a]?.getD {}).contains j = true ∨ (a' = a ∧ idx[b']? = some j) := by
        cases hb : idx[b']? with
        | none => simp
        | some k =>
          simp only [Std.HashMap.getElem?_alter]
          by_cases ha : a' = a
          · subst ha
            simp [or_comm]
          · simp [ha]
      rw [hstep, or_assoc]
      refine or_congr_right ?_
      constructor
      · rintro (⟨rfl, h⟩ | ⟨b, h, h'⟩)
        · exact ⟨b', .head _, h⟩
        · exact ⟨b, .tail _ h, h'⟩
      · rintro ⟨b, h, h'⟩
        rcases List.mem_cons.mp h with h | h
        · cases h; exact .inl ⟨rfl, h'⟩
        · exact .inr ⟨b, h, h'⟩
  exact (key subs {}).trans (by simp)

private theorem contains_foldl_insert (xs : List IRI) (s : Std.HashSet IRI) (x : IRI) :
    (xs.foldl (fun s c => s.insert c) s).contains x = true ↔ s.contains x = true ∨ x ∈ xs := by
  induction xs generalizing s with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert, List.mem_cons]
    simp only [Bool.or_eq_true, beq_iff_eq]
    rw [or_comm (a := y = x), or_assoc, eq_comm (a := y)]

theorem mergeResidual_correct {dm : DatatypeMap} {o oEL mSafe mRes : Ontology}
    {seed σSafe seedRes σRes : Sig} {NC : List IRI} {elAxs : List ELAxiom}
    {t : ParallelEL.InternTable} {cert : ParallelEL.ELCertState}
    {core : ParallelEL.CompactELHierarchy} {res : ClassHierarchy} {safe : Std.HashSet IRI} {nw : Nat}
    (hsubEL : ∀ ax ∈ oEL, ax ∈ o) (hvSafe : ValidBotModule o seed mSafe σSafe)
    (hmSub : ∀ ax ∈ mSafe, ax ∈ oEL) (hvRes : ValidBotModule o seedRes mRes σRes)
    (hsafe : ∀ c, safe.contains c = σSafe.hasCls c)
    (hrest : ∀ c ∈ NC, σSafe.hasCls c = false → σRes.hasCls c = true)
    (htop : ∀ c ∈ NC, c ≠ thing)
    (hnf : ELNormalForm dm oEL NC elAxs) (hx : ParallelEL.CertExact dm elAxs t cert)
    (hcore : ParallelEL.CompactOf dm elAxs t NC core)
    (hres : HierarchyCorrect dm mRes (NC.filter σRes.hasCls) res) (hcon : res.consistent = true) :
    ParallelEL.CompactCorrect dm o NC (mergeResidual cert core res safe NC nw) := by
  obtain ⟨hsatRes, hun, hsub⟩ := hres.2 hcon
  obtain ⟨_, hNC, hcoreTax⟩ := hcore.correct.2.2 hcore.consistent
  have hget : ∀ i, i < NC.length → NC.toArray.getD i thing = NC.getD i thing := fun i hi => by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have hmem : ∀ i, i < NC.length → NC.getD i thing ∈ NC := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  have hflag : ∀ i, i < NC.length →
      (NC.toArray.map safe.contains).getD i false = σSafe.hasCls (NC.getD i thing) := fun i hi => by
    rw [← hsafe]
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hidx : ∀ (j : Nat) (b : IRI), (nameIndex NC)[b]? = some j ↔
      j < NC.length ∧ NC.getD j thing = b := fun j b => by
    rw [nameIndex_spec hNC, List.getElem?_eq_some_iff, List.getD_eq_getElem?_getD]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨h, by simp [h]⟩
    · rintro ⟨h, hb⟩; exact ⟨h, by simpa [h] using hb⟩
  -- Safe classes: the EL core decides them.
  have hsafeU : ∀ i, i < NC.length → σSafe.hasCls (NC.getD i thing) = true →
      (cert.hasSub (core.classIds.getD i 0) 1 = true ↔ ParallelEL.UnsatAt dm o NC i) := fun i hi hs =>
    ((hx.unsat (hcore.ids i hi)).trans (hnf.sub (hmem i hi) (.inr rfl))).trans
      (elLocal_unsat_iff hsubEL hvSafe hmSub hs).symm
  have hsafeE : ∀ i j, i < NC.length → j < NC.length → σSafe.hasCls (NC.getD i thing) = true →
      (ParallelEL.SubAt dm (elOntology elAxs) NC i j ↔ ParallelEL.SubAt dm o NC i j) :=
    fun i j hi hj hs => (hnf.sub (hmem i hi) (.inl (hmem j hj))).trans
      (elLocal_sub_iff hsubEL hvSafe hmSub hs (htop _ (hmem j hj))).symm
  -- The other classes: the residual module decides them.
  have hresU : ∀ i, i < NC.length → σSafe.hasCls (NC.getD i thing) = false →
      (NC.getD i thing ∈ res.unsatisfiable ↔ ParallelEL.UnsatAt dm o NC i) := fun i hi hs => by
    have hr := hrest _ (hmem i hi) hs
    rw [hun, ParallelEL.UnsatAt, elLocal_unsat_iff hvRes.subset hvRes (fun _ h => h) hr]
    simp only [List.mem_filter, hmem i hi, hr, and_self, true_and]
  have hresE : ∀ i, i < NC.length → σSafe.hasCls (NC.getD i thing) = false →
      ¬ ParallelEL.UnsatAt dm o NC i → ∀ j,
      ((supIndex (nameIndex NC) res.subsumptions)[NC.getD i thing]?.getD {}).contains j = true ↔
        j < NC.length ∧ ParallelEL.SubAt dm o NC i j := by
    intro i hi hs hu j
    have hr := hrest _ (hmem i hi) hs
    rw [supIndex_spec]
    constructor
    · rintro ⟨b, hb, hjb⟩
      obtain ⟨hj, rfl⟩ := (hidx j b).mp hjb
      obtain ⟨_, hbm, he⟩ := (hsub _ _).mp hb
      exact ⟨hj, ((resModule_sub_iff hvRes hr (htop _ (hmem j hj))).2.1
        (List.mem_filter.mp hbm).2).mpr he⟩
    · rintro ⟨hj, he⟩
      refine ⟨_, (hsub _ _).mpr ?_, (hidx j _).mpr ⟨hj, rfl⟩⟩
      obtain ⟨h1, h2, h3⟩ := resModule_sub_iff hvRes (dm := dm) hr (htop _ (hmem j hj))
      cases hbr : σRes.hasCls (NC.getD j thing) with
      | true => exact ⟨List.mem_filter.mpr ⟨hmem i hi, hr⟩, List.mem_filter.mpr ⟨hmem j hj, hbr⟩,
          (h2 hbr).mp he⟩
      | false => exact absurd (h1.mpr ((h3 hbr).mp he)) hu
  unfold mergeResidual
  dsimp only
  refine ParallelEL.taxonomyOf_correct (hvRes.sat_iff.mpr hsatRes) hNC ?_ ?_ ?_ ?_
  · intro i hi
    rw [hflag i hi, hget i hi]
    cases hs : σSafe.hasCls (NC.getD i thing) with
    | true => simpa using hsafeU i hi hs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [contains_foldl_insert, ← hresU i hi hs]; simp
  · intro i hi hu j
    rw [hflag i hi, hget i hi]
    cases hs : σSafe.hasCls (NC.getD i thing) with
    | true =>
      simp only [↓reduceIte]
      rw [hcoreTax.sup i hi j]
      have hu' : ¬ ParallelEL.UnsatAt dm (elOntology elAxs) NC i := fun h =>
        hu ((hsafeU i hi hs).mp ((hx.unsat (hcore.ids i hi)).mpr h))
      simp only [hu', not_false_eq_true, true_and]
      exact and_congr_right fun hj => hsafeE i j hi hj hs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.HashSet.mem_toList]
      exact hresE i hi hs hu j
  · intro i hi hu
    rw [hflag i hi, hget i hi]
    cases hs : σSafe.hasCls (NC.getD i thing) with
    | true => exact hcoreTax.supNodup i
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Std.HashSet.distinct_toList.imp fun h => by simpa using h
  · intro i j hi hj hu
    rw [hflag i hi, hget i hi]
    cases hs : σSafe.hasCls (NC.getD i thing) with
    | true =>
      simp only [↓reduceIte]
      have hb : cert.hasSub (core.classIds.getD i 0) 1 = false :=
        Bool.eq_false_iff.mpr fun h => hu ((hsafeU i hi hs).mp h)
      exact (hx.sub (hcore.ids i hi) (hcore.ids j hj) hb).trans (hsafeE i j hi hj hs)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hresE i hi hs hu j]
      simp [hj]

private theorem localModule_valid {idx : LocalityIndex} {oEL oNonEL : Ontology} {cls : List IRI}
    (h : (localModule idx oEL oNonEL cls).2.isEmpty = true) :
    ∃ seed mSafe σSafe, ValidBotModule (oEL ++ oNonEL) seed mSafe σSafe ∧
      (∀ ax ∈ mSafe, ax ∈ oEL) ∧
      ∀ c, (localModule idx oEL oNonEL cls).1.cls.contains c = σSafe.hasCls c := by
  have hv := extractBotModuleWithIndex_valid idx oEL { cls := cls, obj := [], data := [] }
  refine ⟨_, _, _, validBotModule_of_el_split (fun a ha => List.mem_append.mp ha)
    (fun a ha => List.mem_append_left _ ha) hv fun a ha => ?_, hv.subset,
    ModuleSig.ofSig_cls_contains _⟩
  have := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp h) a ha
  simp only [Bool.not_eq_true', Bool.not_eq_false] at this
  rw [isBotLocalAxiomFast_eq] at this
  exact isBotLocalAxiom_antitone (ModuleSig.subset_ofSig _) this

private theorem findLocalModule_valid {oEL oNonEL : Ontology} {NC : List IRI} {fs : ModuleSig}
    (h : findLocalModule oEL oNonEL NC = some fs) :
    ∃ seed mSafe σSafe, ValidBotModule (oEL ++ oNonEL) seed mSafe σSafe ∧
      (∀ ax ∈ mSafe, ax ∈ oEL) ∧ ∀ c, fs.cls.contains c = σSafe.hasCls c := by
  unfold findLocalModule at h
  dsimp only [Observability.timed_eq] at h
  split at h; · cases h
  split at h
  · rename_i hv; cases h; exact localModule_valid hv
  · split at h; · cases h
    split at h; · cases h
    split at h
    · rename_i hv; cases h; exact localModule_valid hv
    · cases h

theorem splitClassify_correct {dm : DatatypeMap} {o oEL oNonEL0 : Ontology} {NC : List IRI}
    {nw : Nat} {classifyRes : Ontology → List IRI → Option ClassHierarchy}
    {h : ParallelEL.CompactELHierarchy} (ho : ∀ a, a ∈ o ↔ a ∈ oEL ∨ a ∈ oNonEL0)
    (htop : ∀ c ∈ NC, c ≠ thing)
    (hres : ∀ m out r, classifyRes m out = some r → HierarchyCorrect dm m out r)
    (hcls : classifyELCoreModularCompact.splitClassify oEL oNonEL0 NC nw classifyRes = some h) :
    ParallelEL.CompactCorrect dm o NC h := by
  unfold classifyELCoreModularCompact.splitClassify at hcls
  dsimp only [Observability.timed_eq] at hcls
  obtain ⟨hes, hee⟩ := erasePositiveObjProps_exact (dm := dm) ho
  generalize erasePositiveObjProps oEL oNonEL0 = oNonEL at hcls hes hee
  suffices hk : ParallelEL.CompactCorrect dm (oEL ++ oNonEL) NC h from
    hk.transfer hes.symm fun a _ b _ => (hee a b).symm
  have hELsub : ∀ ax ∈ oEL, ax ∈ oEL ++ oNonEL := fun _ h => List.mem_append_left _ h
  have hcore : ∀ t cert c, (match normalizeEL oEL NC with
      | none => none
      | some elAxs => ParallelEL.classifyParallelELCore elAxs NC nw) = some (t, cert, c) →
      ParallelEL.CompactCorrect dm oEL NC c ∧ (c.consistent = true → ∃ elAxs,
        ELNormalForm dm oEL NC elAxs ∧ ParallelEL.CertExact dm elAxs t cert ∧
          ParallelEL.CompactOf dm elAxs t NC c) := by
    intro t cert c hc
    split at hc; · cases hc
    rename_i elAxs hn
    have hnf := normalizeEL_normalForm (d := dm) hn
    obtain ⟨h1, h2⟩ := ParallelEL.classifyParallelELCore_correct (dm := dm) hc
    exact ⟨h1.transfer hnf.sat fun a ha b hb => hnf.sub ha hb, fun hh => ⟨elAxs, hnf, h2 hh⟩⟩
  split at hcls
  · rename_i hemp
    obtain ⟨⟨t, cert, c⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp hcls
    rw [List.isEmpty_iff.mp hemp, List.append_nil]
    exact (hcore t cert c hc).1
  split at hcls; · cases hcls
  rename_i fsSafe hfs
  obtain ⟨seed, mSafe, σSafe, hvS, hmS, hsafe⟩ := findLocalModule_valid hfs
  have hincon : ¬ Satisfiable dm oEL → ¬ Satisfiable dm (oEL ++ oNonEL) := fun hn ⟨i, s, hs⟩ =>
    hn ⟨i, s, fun a ha => hs a (hELsub a ha)⟩
  split at hcls
  · rename_i hemp
    obtain ⟨⟨t, cert, c⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp hcls
    have hall : ∀ a ∈ NC, σSafe.hasCls a = true := fun a ha => by
      have := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp hemp) a ha
      rw [← hsafe]; simpa using this
    refine (hcore t cert c hc).1.transfer ⟨fun ⟨i, s, hs⟩ => hvS.sat_iff.mpr
      ⟨i, s, fun a ha => hs a (hmS a ha)⟩, fun ⟨i, s, hs⟩ => ⟨i, s, fun a ha => hs a (hELsub a ha)⟩⟩
      fun a ha b hb => ?_
    rcases hb with hb | rfl
    · exact (elLocal_sub_iff hELsub hvS hmS (hall a ha) (htop b hb)).symm
    · exact (elLocal_unsat_iff hELsub hvS hmS (hall a ha)).symm
  have hvR := extractBotModuleFast_valid (oEL ++ oNonEL)
    { cls := NC.filter (!fsSafe.cls.contains ·), obj := [], data := [] }
  generalize extractBotModuleFast (oEL ++ oNonEL)
    { cls := NC.filter (!fsSafe.cls.contains ·), obj := [], data := [] } = r at hcls hvR
  obtain ⟨mRes, σRes⟩ := r
  dsimp only at hcls hvR
  split at hcls; · cases hcls
  split at hcls; · cases hcls
  rename_i t cert c hc
  obtain ⟨hcc, hcx⟩ := hcore t cert c hc
  split at hcls
  · rename_i hi
    simp only [Bool.not_eq_true'] at hi
    cases hcls
    exact ⟨hcc.1, fun _ => ⟨hincon (hcc.2.1 hi).1, (hcc.2.1 hi).2⟩, fun h => by rw [hi] at h; cases h⟩
  rename_i hi
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hi
  obtain ⟨elAxs, hnf, hx, hco⟩ := hcx hi
  split at hcls; · cases hcls
  rename_i res hr
  have hr := hres _ _ _ hr
  split at hcls
  · rename_i hri
    simp only [Bool.not_eq_true'] at hri
    cases hcls
    exact .inconsistent fun hs => hr.1 hri (hvR.sat_iff.mp hs)
  · rename_i hri
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hri
    cases hcls
    have hfilter : NC.filter ((ModuleSig.ofSig σRes).cls.contains ·) = NC.filter σRes.hasCls :=
      List.filter_congr fun c _ => ModuleSig.ofSig_cls_contains σRes c
    rw [hfilter] at hr
    refine mergeResidual_correct hELsub hvS hmS hvR hsafe (fun c hc hs => ?_) htop hnf hx hco hr hri
    refine hvR.seedSub.1 c (List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hc, ?_⟩))
    rw [hsafe, hs]; rfl

/-- **`classifyELCoreModularCompact` is sound and complete** when `classifyRes` is. -/
theorem classifyELCoreModularCompact_correct {dm : DatatypeMap} {o : Ontology} {NC : List IRI}
    {nw : Nat} {classifyRes : Ontology → List IRI → Option ClassHierarchy}
    {h : ParallelEL.CompactELHierarchy} (htop : ∀ c ∈ NC, c ≠ thing)
    (hres : ∀ m out r, classifyRes m out = some r → HierarchyCorrect dm m out r)
    (hcls : classifyELCoreModularCompact o NC nw classifyRes = some h) :
    ParallelEL.CompactCorrect dm o NC h := by
  unfold classifyELCoreModularCompact at hcls
  split at hcls; · cases hcls
  rw [List.partition_eq_filter_filter] at hcls
  dsimp only at hcls
  split at hcls; · cases hcls
  refine splitClassify_correct (fun a => ?_) htop hres hcls
  simp only [List.mem_filter, Function.comp_apply, Bool.not_eq_true']
  cases isELAxiomCandidate a <;> simp

end Sabrina.OWL2.ELCoreModular
