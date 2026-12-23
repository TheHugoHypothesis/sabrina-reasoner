import Sabrina.Calculi.Tableau.SROIQD.Termination.ForestFold
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQDecidable

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.ForestFold`. -/

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.RoleChains (Rank)

theorem decideSROIQDWithCandidate_iff {p : Problem} {answer : Bool} {m? : Option SROIQDModel}
    (h : decideSROIQDWithCandidate? p = some (answer, m?)) : answer = true ↔ p.Sat := by
  simp only [decideSROIQDWithCandidate?, Option.bind_eq_some_iff] at h
  obtain ⟨rank, _, hdec⟩ := h
  split at hdec
  · rename_i hsroiqd
    rw [← BlockedForest.decideSROIQDBool_iff hsroiqd]
    unfold BlockedForest.decideSROIQDBool
    split at hdec <;> rename_i heq <;> simp only [Option.some.injEq, Prod.mk.injEq] at hdec <;>
      rw [heq] <;> simp [← hdec.1]
  · contradiction

theorem decideSROIQDCached_unsat {p : Problem} {skip : Nat → List Concept → OrientedRole → Concept → Bool} {fuel : Nat}
    (h : decideSROIQDCached? p skip fuel = some none) : ¬ p.Sat := by
  simp only [decideSROIQDCached?, Option.bind_eq_some_iff] at h
  obtain ⟨rank, _, hdec⟩ := h
  split at hdec
  · rename_i hsroiqd
    split at hdec
    · rename_i ref heq
      exact BlockedForest.decideCached_unsat heq
    · cases hdec
    · cases hdec
  · cases hdec

#print axioms decideSROIQDCached_unsat

#print axioms decideSROIQDWithCandidate_iff

end Sabrina.OWL2.SROIQD.Termination
