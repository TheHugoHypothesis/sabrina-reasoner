import Sabrina.Procedures.Classification.HierarchyBuild
import Proofs.Semantics.OWL2.ClassHierarchy
import Sabrina.Logics.Parallel
import Proofs.Logics.Parallel

/-! Proofs about `Sabrina.Procedures.Classification.HierarchyBuild`. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Classification
open Sabrina.Parallel (spawnChunks spawnChunks_get)
theorem mapParallel_eq {α β : Type} (workers : Nat) (f : α → β) (xs : List α) (tpw : Nat) :
    mapParallel workers f xs tpw = xs.map f := by
  unfold mapParallel
  split
  · rfl
  · apply spawnChunks_get

theorem par2_eq {α β : Type} (a : Unit → α) (b : Unit → β) :
    par2 a b = (a (), b ()) := rfl

end Sabrina.OWL2.Classifiers
