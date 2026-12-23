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

theorem mapParallel_eq {α β : Type} (workers : Nat) (f : α → β) (xs : List α) (tpw : Nat) :
    mapParallel workers f xs tpw = xs.map f := by
  unfold mapParallel
  split
  · rfl
  · apply spawnChunks_get

theorem par2_eq {α β : Type} (a : Unit → α) (b : Unit → β) :
    par2 a b = (a (), b ()) := rfl

end Sabrina.OWL2.Classifiers
