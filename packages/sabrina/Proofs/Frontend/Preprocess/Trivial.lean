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

end Sabrina.OWL2.Trivial
