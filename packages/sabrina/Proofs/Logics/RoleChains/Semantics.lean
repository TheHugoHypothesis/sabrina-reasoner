import Sabrina.Logics.RoleChains.Semantics
import Proofs.Logics.ALCHI.Query

/-! Proofs about `Sabrina.Logics.RoleChains.Semantics`. -/

namespace Sabrina.RoleChains

open Sabrina.ALC

theorem holds_diamond (i : Interpretation) (word : List String) (x : i.Domain) (c : Concept) :
    holds i x (diamond word c) ↔ ∃ y, Path i word x y ∧ holds i y c := by
  induction word generalizing x with
  | nil => simp [diamond, Path]
  | cons r tail ih =>
    change (∃ z, i.role r x z ∧ holds i z (diamond tail c)) ↔
      ∃ y, (∃ z, i.role r x z ∧ Path i tail z y) ∧ holds i y c
    constructor
    · rintro ⟨z, hr, hz⟩
      obtain ⟨y, hp, hy⟩ := (ih z).mp hz
      exact ⟨y, ⟨z, hr, hp⟩, hy⟩
    · rintro ⟨y, ⟨z, hr, hp⟩, hy⟩
      exact ⟨z, hr, (ih z).mpr ⟨y, hp, hy⟩⟩

private theorem wordPath_of_forward {i : Interpretation} {word : List OrientedRole}
    (hf : word.all (fun r => !r.2) = true) {x y : i.Domain}
    (hp : Path i (word.map Prod.fst) x y) : TransitivePaths.WordPath i word x y := by
  induction word generalizing x with
  | nil => exact hp
  | cons r tail ih =>
    obtain ⟨hdir, htail⟩ := Bool.and_eq_true_iff.mp hf
    obtain ⟨z, hr, ht⟩ := hp
    have hforward : r.2 = false := by simpa using hdir
    exact ⟨z, by simpa [holdsRole, hforward] using hr, ih htail ht⟩

private theorem chainHint_sound {i : Interpretation} {chains : List Chain}
    (hi : modelsChains i chains) {a : Chain} (ha : a ∈ chains) (c : Concept)
    (x : i.Domain) (hx : holds i x (chainHint a c).sub) : holds i x (chainHint a c).sup := by
  by_cases hforward : a.body.all (fun r => !r.2) = true
  · simp only [chainHint, hforward, ite_true] at hx ⊢
    obtain ⟨y, hp, hc⟩ := (holds_diamond i a.bodyNames x c).mp hx
    exact ⟨y, hi a ha x y (wordPath_of_forward hforward hp), hc⟩
  · simp [chainHint, hforward, holds]

theorem models_augment {i : Interpretation} {rules : RoleTheory} {chains : List Chain}
    {tbox : TBox} {root : Concept}
    (hc : modelsChains i chains) (ht : models i tbox) : models i (augment rules chains tbox root) := by
  intro a ha x hx
  rcases List.mem_append.mp ha with ha | ha
  · exact ht a ha x hx
  · obtain ⟨chain, hm, hchain⟩ := List.mem_flatMap.mp ha
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hchain
    exact chainHint_sound hc hm c x hx

theorem checkRefutation_sound {rules chains tbox root rounds}
    (h : checkRefutationUnder rules (augment rules chains tbox root) root rounds = true) :
    ¬ ConceptSat rules chains tbox root := by
  rintro ⟨i, hr, hc, ht, x, hx⟩
  exact checkRefutationUnder_sound h ⟨i, hr, models_augment hc ht, x, hx⟩

end Sabrina.RoleChains
