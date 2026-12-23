import Sabrina.Calculi.Tableau.SROIQD.Termination.TextbookSRIQ

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.TextbookSRIQ`. -/

namespace Sabrina.OWL2.SROIQD.TextbookSRIQ

theorem Model.path_nil_iff (m : Model) (x y : m.Object) :
    m.path [] x y ↔ x = y := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil x

theorem Model.path_cons_iff (m : Model) (r : Role) (rs : List Role) (x y : m.Object) :
    m.path (r :: rs) x y ↔ ∃ z, m.edge r x z ∧ m.path rs z y := by
  constructor
  · intro h
    cases h with
    | cons he hp => exact ⟨_, he, hp⟩
  · rintro ⟨_, he, hp⟩
    exact .cons he hp

end Sabrina.OWL2.SROIQD.TextbookSRIQ
