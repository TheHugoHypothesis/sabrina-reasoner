import Sabrina.Semantics.Data.DataRanges
import Proofs.Semantics.Data.Datatypes

/-! Proofs about `Sabrina.Semantics.Data.DataRanges`. -/

namespace Sabrina.OWL2.DataRanges

open Datatypes

theorem ClosedIntInterval.empty_sound {r : DataRange} (interval : ClosedIntInterval r)
    (h : interval.upper < interval.lower) (i : Interpretation datatypeMap) (y : i.Data) :
    ¬ dataHolds i y r := by
  intro hy
  obtain ⟨z, hlo, hhi, _⟩ := interval.member_bounds i y hy
  omega

theorem checkRangeEvidence_sound {r : DataRange} {e : RangeEvidence}
    (h : checkRangeEvidence r e = true) : RangeClaim r e := by
  cases e with
  | witness v =>
    simp only [checkRangeEvidence] at h
    split at h
    next compiled _ =>
      intro i
      exact (compiled.holds_iff i v).mp h
    next => contradiction
  | emptyIntInterval lo hi =>
    simp only [checkRangeEvidence] at h
    split at h
    next interval _ =>
      obtain ⟨rfl, rfl, hlt⟩ := of_decide_eq_true h
      exact interval.empty_sound hlt
    next => contradiction

end Sabrina.OWL2.DataRanges
