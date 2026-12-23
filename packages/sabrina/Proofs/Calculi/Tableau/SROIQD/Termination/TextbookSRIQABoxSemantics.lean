import Sabrina.Calculi.Tableau.SROIQD.Termination.TextbookSRIQABoxSemantics
import Proofs.Calculi.Tableau.SROIQD.Termination.TextbookSRIQ

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.TextbookSRIQABoxSemantics`. -/

namespace Sabrina.OWL2.SROIQD.TextbookSRIQ

theorem ABoxAssertion.simpleNegRole_implies_simpleFor {hierarchy : List Inclusion}
    {a : ABoxAssertion} (h : a.simpleNegRole hierarchy) :
    a.simpleFor hierarchy := by
  cases a <;> simp [ABoxAssertion.simpleNegRole, ABoxAssertion.simpleFor] at h ⊢
  exact h

theorem TBoxRBox.toKB_sat_iff (o : TBoxRBox) : o.toKB.Sat ↔ o.Sat := by
  constructor
  · rintro ⟨m, hm, _⟩
    exact ⟨m.toModel, hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨⟨m, fun _ => Classical.choice m.nonempty⟩, hm, by simp [TBoxRBox.toKB]⟩

end Sabrina.OWL2.SROIQD.TextbookSRIQ
