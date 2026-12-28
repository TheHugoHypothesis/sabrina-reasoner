import Sabrina.Procedures.Classification.HierarchyBuild
import Proofs.Semantics.OWL2.ClassHierarchy
import Sabrina.Logics.Parallel
import Proofs.Logics.Parallel

/-! Proofs about `Sabrina.Procedures.Classification.HierarchyBuild`. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Classification
open Sabrina.Parallel (spawnChunks spawnChunks_get)

/-- The pairs `buildHierarchy` stands for: every pair for an unsatisfiable class, its own subsumers otherwise. -/
theorem mem_buildHierarchy {NC : List IRI} {isUnsat : IRI → Bool} {subsOf : IRI → Array IRI} {w : Nat}
    {p : IRI × IRI} : p ∈ (buildHierarchy NC isUnsat subsOf w).subsumptions ↔
      ∃ a ∈ NC, p ∈ if isUnsat a then NC.map (a, ·) else (subsOf a).toList.map (a, ·) := by
  obtain ⟨a, b⟩ := p
  rw [ClassHierarchy.mem_subsumptions]
  simp only [buildHierarchy, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro (⟨x, hx, h⟩ | ⟨⟨ha, hu⟩, hb⟩)
    · split at h
      · cases h
      · rename_i hu; exact ⟨x, hx, by rw [ite_eq_right hu]; exact h⟩
    · exact ⟨a, ha, by rw [ite_eq_left hu]; exact List.mem_map.mpr ⟨b, hb, rfl⟩⟩
  · rintro ⟨x, hx, h⟩
    split at h
    · rename_i hu
      obtain ⟨y, hy, he⟩ := List.mem_map.mp h
      cases he
      exact .inr ⟨⟨hx, hu⟩, hy⟩
    · rename_i hu; exact .inl ⟨x, hx, by rw [ite_eq_right hu]; exact h⟩

theorem partsOf_flatten {α : Type} (chunk n : Nat) (xs : List α) : (partsOf chunk n xs).flatten = xs := by
  induction n generalizing xs with
  | zero => simp [partsOf]
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp only [partsOf, List.splitAt_eq, List.flatten_cons, ih, List.take_append_drop]

/-- Every result is the one of `f`, wherever the results so far are. -/
theorem finishParts_eq {α β : Type} (f : α → β) (rounds : Nat) (ys : List (α × Option β))
    (h : ∀ y ∈ ys, ∀ r, y.2 = some r → r = f y.1) : finishParts f rounds ys = ys.map fun y => f y.1 := by
  have last : ∀ ys : List (α × Option β), (∀ y ∈ ys, ∀ r, y.2 = some r → r = f y.1) →
      finishParts f 0 ys = ys.map fun y => f y.1 := by
    intro ys h
    simp only [finishParts]
    refine List.map_congr_left fun y hy => ?_
    split
    · exact h y hy _ (by assumption)
    · rfl
  induction rounds generalizing ys with
  | zero => exact last ys h
  | succ rounds ih =>
    unfold finishParts
    split
    · exact last ys h
    · dsimp only
      rw [spawnChunks_get, ih, List.map_map]
      · rfl
      · intro y' hy' r hr
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
        cases hc : y.2 with
        | some r' => simp only [hc, Option.some.injEq] at hr; exact hr ▸ h y hy r' hc
        | none => simp only [hc, Observability.attempt_eq, Option.some.injEq] at hr; exact hr.symm

theorem mapParallel_eq {α β : Type} (workers : Nat) (f : α → β) (xs : List α) (tpw : Nat) :
    mapParallel workers f xs tpw = xs.map f := by
  unfold mapParallel
  split
  · rfl
  · simp only [spawnChunks_get]
    rw [finishParts_eq]
    · simp only [List.map_map, Function.comp_def]
      rw [← List.map_flatten, partsOf_flatten]
    · intro y hy r hr
      obtain ⟨part, _, rfl⟩ := List.mem_map.mp hy
      simpa using hr.symm

theorem par2_eq {α β : Type} (a : Unit → α) (b : Unit → β) :
    par2 a b = (a (), b ()) := rfl

end Sabrina.OWL2.Classifiers
