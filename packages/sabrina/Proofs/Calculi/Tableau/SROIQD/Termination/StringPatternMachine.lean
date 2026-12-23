import Sabrina.Calculi.Tableau.SROIQD.Termination.StringPatternMachine
import Proofs.Semantics.Data.Datatypes.PatternAutomata
import Proofs.Calculi.Tableau.SROIQD.Termination.RegularWords

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.StringPatternMachine`. -/

namespace Sabrina.OWL2.SROIQD.Termination.StringPatternMachine

open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.RegularWords

private theorem advance_mem {r : Regex} {s : List Regex} {c : Char} {q : Regex}
    (hs : s ⊆ residualPool r) :
    q ∈ advance r s c ↔ ∃ e ∈ s, q ∈ e.derivative c := by
  unfold advance
  simp only [List.mem_filter, List.contains_iff_mem, List.mem_flatMap]
  constructor
  · exact And.right
  · rintro ⟨e, he, hq⟩
    have h := hs he
    rw [residualPool, List.mem_cons] at h
    refine ⟨List.mem_cons_of_mem _ ?_, e, he, hq⟩
    rcases h with rfl | hr
    · exact Regex.derivative_subset _ c hq
    · exact Regex.residuals_closed hr c hq

private theorem accepts_state_iff (r : Regex) (alphabet : List Char) (s : List Regex)
    (hs : s ⊆ residualPool r) (w : List Char) :
    (machine r alphabet).accepts s w = true ↔ ∃ e ∈ s, e.Matches w := by
  induction w generalizing s with
  | nil =>
    simp only [Machine.accepts, machine, List.any_eq_true, Regex.nullable_iff]
  | cons c w ih =>
    have hsub : advance r s c ⊆ residualPool r := fun _ h => (List.mem_filter.mp h).1
    change (machine r alphabet).accepts (advance r s c) w = true ↔ _
    rw [ih _ hsub]
    constructor
    · rintro ⟨q, hq, hm⟩
      obtain ⟨e, he, hq⟩ := (advance_mem hs).mp hq
      exact ⟨e, he, (e.matches_derivative c w).mpr ⟨q, hq, hm⟩⟩
    · rintro ⟨e, he, hm⟩
      obtain ⟨q, hq, hm⟩ := (e.matches_derivative c w).mp hm
      exact ⟨q, (advance_mem hs).mpr ⟨e, he, hq⟩, hm⟩

theorem accepts_iff (r : Regex) (alphabet w : List Char) :
    (machine r alphabet).accepts [r] w = true ↔ r.Matches w := by
  have hs : [r] ⊆ residualPool r := List.Sublist.subset
    (List.Sublist.cons_cons _ (List.nil_sublist _))
  simpa using accepts_state_iff r alphabet [r] hs w

theorem sample_sound (r : Regex) (alphabet : List Char) (K : Nat) :
    (sample r alphabet K).Nodup ∧ (sample r alphabet K).length ≤ K ∧
      ∀ w ∈ sample r alphabet K, r.Matches w ∧ ∀ c ∈ w, c ∈ alphabet := by
  have h := (machine r alphabet).sampleReachable_sound K (start_mem r alphabet)
  exact ⟨h.1, h.2.1, fun w hw =>
    let ⟨hm, ha⟩ := h.2.2 w hw
    ⟨(accepts_iff r alphabet w).mp hm, ha⟩⟩

theorem sample_complete_of_lt (r : Regex) (alphabet : List Char) (K : Nat)
    (hshort : (sample r alphabet K).length < K) {w : List Char} (hm : r.Matches w)
    (ha : ∀ c ∈ w, c ∈ alphabet) : w ∈ sample r alphabet K :=
  (machine r alphabet).sampleReachable_complete K (start_mem r alphabet) hshort
    ((accepts_iff r alphabet w).mpr hm) ha

#print axioms sample_sound

#print axioms sample_complete_of_lt

end Sabrina.OWL2.SROIQD.Termination.StringPatternMachine
