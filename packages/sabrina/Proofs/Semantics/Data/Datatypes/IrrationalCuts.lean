import Sabrina.Semantics.Data.Datatypes.IrrationalCuts

/-! Proofs about `Sabrina.Semantics.Data.Datatypes.IrrationalCuts`. -/

namespace Sabrina.OWL2.Datatypes

namespace IrrationalCut

theorem separated (c : IrrationalCut) {a b : Rat} (ha : c.lower a) (hb : ¬ c.lower b) : a < b := by
  apply Rat.not_le.mp
  intro h
  by_cases he : a = b
  · exact hb (he ▸ ha)
  · have ht : b < a := Rat.not_le.mp fun h' => he (Rat.le_antisymm h' h)
    exact hb (c.downward ht ha)

/-- Every nonempty rational interval contains an irrational real cut. -/
theorem exists_between {a b : Rat} (h : a < b) :
    ∃ c : IrrationalCut, c.lower a ∧ ¬ c.lower b := by
  let i : Interval := ⟨mid a b, b, (mid_between h).2⟩
  exact ⟨make i, ⟨0, (mid_between h).1⟩, fun ⟨n, hn⟩ =>
    Rat.not_le.mpr hn (Rat.le_of_lt (nested_separated i n 0))⟩

#print axioms exists_between

end IrrationalCut
end Sabrina.OWL2.Datatypes
