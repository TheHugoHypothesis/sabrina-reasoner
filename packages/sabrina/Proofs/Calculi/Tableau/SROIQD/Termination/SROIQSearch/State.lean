import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQSearch.State
import Proofs.Semantics.SROIQD.Semantics
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQOps.Initial
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQOps.LocalOps
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQOps.Expansion
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQOps.Merge
import Proofs.Calculi.Tableau.DecisionProcedure

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQSearch.State`. -/

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (PathRegex Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedForest

theorem edge_admissible_of_edge {b : BlockedForest} {r : OrientedRole} {x y : b.Node}
    (he : b.Edge r x y) : b.EdgeAdmissible x y := by
  rcases he with ⟨rfl, _⟩ | ⟨hx, hy, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | htr | htr
  · exact .inl rfl
  · exact .inr (.inl ⟨hx, hy⟩)
  · exact .inr (.inr (.inl hc))
  · exact .inr (.inr (.inr (.inl hc)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨(b.toRoot_valid x _ htr).1, (b.toRoot_valid x _ htr).2.1⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨(b.toRoot_valid y _ htr).2.1, (b.toRoot_valid y _ htr).1⟩))))

theorem edge_toRoot_left {b : BlockedForest} {r : OrientedRole} {x y : b.Node}
    (he : b.Edge r x y) (hx : b.isRoot x = false) (hy : b.isRoot y = true)
    (hp : b.parent x ≠ y) : (r, y) ∈ b.toRoot x := by
  rcases he with ⟨rfl, _⟩ | ⟨hxr, _, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | htr | htr
  · rw [hx] at hy; cases hy
  · rw [hx] at hxr; cases hxr
  · have h := hc.1; rw [hy] at h; cases h
  · exact (hp hc.2).elim
  · exact htr
  · have h := (b.toRoot_valid y _ htr).1; rw [hy] at h; cases h

theorem edge_toRoot_right {b : BlockedForest} {r : OrientedRole} {x y : b.Node}
    (he : b.Edge r x y) (hx : b.isRoot x = true) (hy : b.isRoot y = false)
    (hp : b.parent y ≠ x) : (converse r, x) ∈ b.toRoot y := by
  rcases he with ⟨rfl, _⟩ | ⟨_, hyr, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | htr | htr
  · rw [hx] at hy; cases hy
  · rw [hy] at hyr; cases hyr
  · exact (hp hc.2).elim
  · have h := hc.1; rw [hx] at h; cases h
  · have h := (b.toRoot_valid x _ htr).1; rw [hx] at h; cases h
  · exact htr

theorem qualifiedPred_iff {b : BlockedForest} {x y : b.Node} {r : OrientedRole} {c : Concept} :
    b.qualifiedPred x r c y = true ↔
      (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧ b.Edge r x y ∧ c ∈ b.labels y := by
  unfold qualifiedPred Child
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    edgeBool_iff, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun hxr => ?_, h2, h3⟩
    rcases h1 with (hf | hyr) | hch
    · rw [hxr] at hf; cases hf
    · exact .inl hyr
    · exact .inr hch
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, h2⟩, h3⟩
    cases hxr : b.isRoot x with
    | false => exact .inl (.inl rfl)
    | true =>
      rcases h1 hxr with hyr | hch
      · exact .inl (.inr hyr)
      · exact .inr hch

theorem mem_qualifiedNeighbors {b : BlockedForest} {x y : b.Node} {r : OrientedRole} {c : Concept} :
    y ∈ b.qualifiedNeighbors x r c ↔
      (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧ b.Edge r x y ∧ c ∈ b.labels y := by
  simp [qualifiedNeighbors, qualifiedPred_iff]

theorem qualifiedNeighbors_nodup (b : BlockedForest) (x : b.Node) (r : OrientedRole) (c : Concept) :
    (b.qualifiedNeighbors x r c).Nodup :=
  (List.nodup_finRange (b.size + 1)).filter _

theorem SROIQState.initial_sat_iff (rank : Rank) (p : Problem) :
    (SROIQState.initial rank p).forest.Sat p ↔ p.Sat :=
  BlockedForest.initial_sat_iff p

attribute [local instance] instHashableConcept_State

attribute [local instance] instLawfulHashableConcept_State

attribute [local instance] instHashableGuard_State

attribute [local instance] instLawfulHashableGuard_State

theorem GuardIndex.contains_iff {b : BlockedForest} (index : GuardIndex b)
    {x : b.Node} {g : Guard} : index.val x g = true ↔ g ∈ b.guardLabels x :=
  (congrArg (· = true) (index.property x g)).to_iff.trans List.contains_iff_mem

end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
