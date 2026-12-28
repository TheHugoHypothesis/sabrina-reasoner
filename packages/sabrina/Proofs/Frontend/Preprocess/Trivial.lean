import Sabrina.Frontend.Preprocess.Trivial
import Sabrina.Semantics.OWL2.DirectSemantics

/-! # `Trivial.simplifyAxiom` keeps the meaning of an axiom in every interpretation -/

namespace Sabrina.OWL2.Trivial

open Sabrina.OWL2

variable {D : DatatypeMap}

private theorem isThing_holds {c : ClassExpr} (h : isThing c = true) (i : Interpretation D) (x : i.Object) :
    classHolds i x c := by
  cases c <;> simp [isThing] at h
  subst h
  exact i.thingExt x

private theorem isNothing_holds {c : ClassExpr} (h : isNothing c = true) (i : Interpretation D) (x : i.Object) :
    ¬ classHolds i x c := by
  cases c <;> simp [isNothing] at h
  subst h
  exact i.nothingExt x

private theorem atLeast_zero {α : Type _} (P : α → Prop) : AtLeast 0 P :=
  ⟨[], rfl, List.nodup_nil, fun _ h => nomatch h⟩

theorem simplify_holds (i : Interpretation D) (c : ClassExpr) (x : i.Object) :
    classHolds i x (simplify c) ↔ classHolds i x c := by
  induction c generalizing x with
  | complement c ih =>
    simp only [simplify]
    split
    · rename_i h
      exact ⟨fun hx => absurd hx (i.nothingExt x), fun hx => absurd ((ih x).mp (isThing_holds h i x)) hx⟩
    · split
      · rename_i h
        exact ⟨fun _ hx => isNothing_holds h i x ((ih x).mpr hx), fun _ => i.thingExt x⟩
      · exact not_congr (ih x)
  | intersection a b iha ihb =>
    simp only [simplify]
    split
    · rename_i h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ⟨fun hx => ⟨(iha x).mp (isThing_holds h i x), (ihb x).mp hx⟩, fun hx => (ihb x).mpr hx.2⟩
      · exact ⟨fun hx => absurd hx (isNothing_holds h i x), fun hx => (ihb x).mpr hx.2⟩
    · split
      · rename_i h
        rcases Bool.or_eq_true_iff.mp h with h | h
        · exact ⟨fun hx => ⟨(iha x).mp hx, (ihb x).mp (isThing_holds h i x)⟩, fun hx => (iha x).mpr hx.1⟩
        · exact ⟨fun hx => absurd hx (isNothing_holds h i x), fun hx => (iha x).mpr hx.1⟩
      · exact and_congr (iha x) (ihb x)
  | union a b iha ihb =>
    simp only [simplify]
    split
    · rename_i h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ⟨fun hx => .inr ((ihb x).mp hx),
          fun hx => hx.elim (fun ha => absurd ((iha x).mpr ha) (isNothing_holds h i x)) (ihb x).mpr⟩
      · exact ⟨fun hx => .inr ((ihb x).mp hx), fun _ => isThing_holds h i x⟩
    · split
      · rename_i h
        rcases Bool.or_eq_true_iff.mp h with h | h
        · exact ⟨fun hx => .inl ((iha x).mp hx),
            fun hx => hx.elim (iha x).mpr fun hb => absurd ((ihb x).mpr hb) (isNothing_holds h i x)⟩
        · exact ⟨fun hx => .inl ((iha x).mp hx), fun _ => isThing_holds h i x⟩
      · exact or_congr (iha x) (ihb x)
  | objectSome r c ih =>
    simp only [simplify]
    split
    · rename_i h
      exact ⟨fun hx => absurd hx (i.nothingExt x),
        fun ⟨y, _, hy⟩ => absurd ((ih y).mpr hy) (isNothing_holds h i y)⟩
    · exact exists_congr fun y => and_congr_right fun _ => ih y
  | objectAll r c ih =>
    simp only [simplify]
    split
    · rename_i h
      exact ⟨fun _ y _ => (ih y).mp (isThing_holds h i y), fun _ => i.thingExt x⟩
    · exact forall_congr' fun y => imp_congr_right fun _ => ih y
  | objectMin n r c ih =>
    simp only [simplify]
    split
    · rename_i h
      obtain rfl := eq_of_beq h
      exact ⟨fun _ => atLeast_zero _, fun _ => i.thingExt x⟩
    · simp only [classHolds, ih]
  | objectMax n r c ih => simp only [simplify, classHolds, ih]
  | objectExact n r c ih => simp only [simplify, classHolds, ih]
  | dataMin n r d =>
    simp only [simplify]
    split
    · rename_i h
      obtain rfl := eq_of_beq h
      exact ⟨fun _ => atLeast_zero _, fun _ => i.thingExt x⟩
    · rfl
  | _ => simp only [simplify]

theorem simplifyAxiom_holds (i : Interpretation D) (ax : Axiom) :
    axiomHolds i (simplifyAxiom ax) ↔ axiomHolds i ax := by
  unfold simplifyAxiom
  split
  · simp only [axiomHolds, simplify_holds]
  · simp only [axiomHolds, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, simplify_holds]
  · simp only [axiomHolds, List.pairwise_map, simplify_holds]
  · simp only [axiomHolds, List.pairwise_map, simplify_holds, List.mem_map]
    refine and_congr_left fun _ => forall_congr' fun x => iff_congr Iff.rfl ?_
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
      exact ⟨a, ha, (simplify_holds i a x).mp hx⟩
    · rintro ⟨a, ha, hx⟩
      exact ⟨_, ⟨a, ha, rfl⟩, (simplify_holds i a x).mpr hx⟩
  · simp only [axiomHolds, simplify_holds]
  · simp only [axiomHolds, simplify_holds]
  · simp only [axiomHolds, simplify_holds]
  · simp only [axiomHolds, simplify_holds]
  · rfl

private theorem isTopRole_holds {r : ObjectProperty} (h : isTopRole r = true) (i : Interpretation D) (x y : i.Object) :
    objectHolds i r x y := by
  cases r <;> obtain rfl := eq_of_beq h <;> exact i.topObjectExt ..

private theorem isBottomRole_holds {r : ObjectProperty} (h : isBottomRole r = true) (i : Interpretation D)
    (x y : i.Object) : ¬ objectHolds i r x y := by
  cases r <;> obtain rfl := eq_of_beq h <;> exact fun hr => i.bottomObjectExt _ _ hr

theorem alwaysHolds_holds {ax : Axiom} (h : alwaysHolds ax = true) (i : Interpretation D) : axiomHolds i ax := by
  unfold alwaysHolds at h
  split at h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact fun x y _ => isTopRole_holds h i x y
    · exact fun x y hr => absurd hr (isBottomRole_holds h i x y)
  · exact fun x y _ => isTopRole_holds h i x y
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hr, hs⟩ | ⟨hr, hs⟩
    · exact fun x y => ⟨fun _ => isTopRole_holds hs i y x, fun _ => isTopRole_holds hr i x y⟩
    · exact fun x y => ⟨fun h => absurd h (isBottomRole_holds hr i x y), fun h => absurd h (isBottomRole_holds hs i y x)⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact fun x _ z _ _ => isTopRole_holds h i x z
    · exact fun x y _ hr => absurd hr (isBottomRole_holds h i x y)
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact fun x y _ => isTopRole_holds h i y x
    · exact fun x y hr => absurd hr (isBottomRole_holds h i x y)
  · exact fun x => isTopRole_holds h i x x
  · exact fun x => isBottomRole_holds h i x x
  · exact fun x y hr => absurd hr (isBottomRole_holds h i x y)
  · exact fun x y _ hr => absurd hr (isBottomRole_holds h i x y)
  · exact fun x y _ hr => absurd hr (isBottomRole_holds h i y x)
  · exact fun x y hr => absurd hr (isBottomRole_holds h i x y)
  · exact fun x y hr => absurd hr (isBottomRole_holds h i x y)
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain rfl := eq_of_beq h
      exact fun x y _ => i.topDataExt x y
    · obtain rfl := eq_of_beq h
      exact fun x y hr => absurd hr (i.bottomDataExt x y)
  · obtain rfl := eq_of_beq h
    exact fun x y _ hr => absurd hr (i.bottomDataExt x y)
  · obtain rfl := eq_of_beq h
    exact fun x y hr => absurd hr (i.bottomDataExt x y)
  · obtain rfl := eq_of_beq h
    exact fun x y hr => absurd hr (i.bottomDataExt x y)
  · cases h

theorem simplified_holds (i : Interpretation D) (ax : Axiom) : satisfies i (simplified ax) ↔ axiomHolds i ax := by
  unfold simplified
  split
  · rename_i h
    exact ⟨fun _ => alwaysHolds_holds h i, fun _ _ hx => nomatch hx⟩
  · exact ⟨fun h => (simplifyAxiom_holds i ax).mp (h _ (List.mem_singleton_self _)),
      fun h x hx => List.mem_singleton.mp hx ▸ (simplifyAxiom_holds i ax).mpr h⟩

end Sabrina.OWL2.Trivial
