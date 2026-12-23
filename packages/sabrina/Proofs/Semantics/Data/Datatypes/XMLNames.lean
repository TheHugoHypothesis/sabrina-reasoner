import Sabrina.Semantics.Data.Datatypes.XMLNames

/-! Proofs about `Sabrina.Semantics.Data.Datatypes.XMLNames`. -/

namespace Sabrina.OWL2.Datatypes.XMLNames

theorem inRanges_iff {ranges : List (Nat × Nat)} {n : Nat} :
    inRanges ranges n = true ↔ ∃ r ∈ ranges, r.1 ≤ n ∧ n < r.2 := by
  simp [inRanges, List.any_eq_true]

theorem inRanges_eq_false_of_low {ranges : List (Nat × Nat)} {n : Nat}
    (h : n < 128) (hr : ∀ r ∈ ranges, 128 ≤ r.1) :
    inRanges ranges n = false := by
  apply Bool.eq_false_iff.mpr
  intro hn
  obtain ⟨r, hm, hlo, _⟩ := inRanges_iff.mp hn
  exact Nat.not_le_of_lt h (Nat.le_trans (hr r hm) hlo)

theorem highStarts_low {n : Nat} (h : n < 128) : inRanges highStarts n = false :=
  inRanges_eq_false_of_low h (by simp [highStarts])

theorem highExtras_low {n : Nat} (h : n < 128) : inRanges highExtras n = false :=
  inRanges_eq_false_of_low h (by simp [highExtras])

end Sabrina.OWL2.Datatypes.XMLNames
