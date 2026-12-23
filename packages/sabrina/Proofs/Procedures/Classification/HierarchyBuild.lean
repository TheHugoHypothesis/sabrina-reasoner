import Sabrina.Procedures.Classification.HierarchyBuild
import Proofs.Semantics.OWL2.ClassHierarchy

/-! Proofs about `Sabrina.Procedures.Classification.HierarchyBuild`. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Classification

private theorem spawnChunks_get {α β : Type} (chunk : Nat) (f : α → β)
    (workers : Nat) (xs : List α) :
    (spawnChunks_HierarchyBuild chunk f workers xs).flatMap Task.get = xs.map f := by
  induction workers generalizing xs with
  | zero => simp [spawnChunks_HierarchyBuild]
  | succ workers ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [spawnChunks_HierarchyBuild, List.splitAt_eq, List.flatMap_cons, Task.spawn, ih]
      rw [← List.map_append, List.take_append_drop]

theorem mapParallel_eq {α β : Type} (workers : Nat) (f : α → β) (xs : List α) (tpw : Nat) :
    mapParallel workers f xs tpw = xs.map f := by
  unfold mapParallel
  split
  · rfl
  · apply spawnChunks_get

theorem par2_eq {α β : Type} (a : Unit → α) (b : Unit → β) :
    par2 a b = (a (), b ()) := rfl

end Sabrina.OWL2.Classifiers
