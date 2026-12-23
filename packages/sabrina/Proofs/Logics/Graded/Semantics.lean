import Sabrina.Logics.Graded.Semantics
import Proofs.Logics.RoleChains.SimpleRoles

/-! Proofs about `Sabrina.Logics.Graded.Semantics`. -/

namespace Sabrina.Graded

open ALC RoleChains

theorem holds_dual (i : Interpretation) (nom : String → i.Domain) (x : i.Domain) (c : Concept) :
    holds i nom x c.dual ↔ ¬ holds i nom x c := by
  classical
  induction c generalizing x with
  | top | bottom => simp [Concept.dual, holds]
  | lit p sign =>
    cases sign <;> simp [Concept.dual, holds]
  | nom a sign =>
    cases sign <;> simp [Concept.dual, holds]
  | self r sign =>
    cases sign <;> simp [Concept.dual, holds]
  | conj a b ha hb =>
    simp only [Concept.dual, holds, ha, hb]
    exact Classical.not_and_iff_not_or_not.symm
  | disj a b ha hb => simp [Concept.dual, holds, ha, hb]
  | some r c ih => simp [Concept.dual, holds, ih]
  | all r c ih => simp [Concept.dual, holds, ih, Classical.not_imp]
  | min n r c =>
    cases n with
    | zero =>
      have h : AtLeast 0 (fun y => i.role r x y ∧ holds i nom y c) := ⟨[],rfl,List.nodup_nil,by simp⟩
      simp [Concept.dual, holds, h]
    | succ n => rfl
  | max n r c => simp [Concept.dual, holds]

theorem Concept.countedRoles_dual (c : Concept) : c.dual.countedRoles = c.countedRoles := by
  induction c with
  | top | bottom | lit | nom | self => rfl
  | conj a b ha hb | disj a b ha hb => simp only [dual,countedRoles,ha,hb]
  | some r c ih | all r c ih => exact ih
  | min n r c => cases n <;> rfl
  | max => rfl

theorem checkSimple_iff {rules chains tbox q chars} :
    checkSimple rules chains tbox q chars = true ↔
      (∀ r ∈ countedRoles tbox q, SimpleRoles.Simple rules chains (r,false)) ∧
      (∀ r ∈ chars.simpleRoles, SimpleRoles.Simple rules chains r) := by
  unfold checkSimple
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun r hr => SimpleRoles.check_iff.mp (h1 r hr),
                          fun r hr => SimpleRoles.check_iff.mp (h2 r hr)⟩,
         fun ⟨h1, h2⟩ => ⟨fun r hr => SimpleRoles.check_iff.mpr (h1 r hr),
                          fun r hr => SimpleRoles.check_iff.mpr (h2 r hr)⟩⟩

end Sabrina.Graded
