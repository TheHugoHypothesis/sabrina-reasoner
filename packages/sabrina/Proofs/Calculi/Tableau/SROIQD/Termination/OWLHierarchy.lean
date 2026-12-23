import Sabrina.Calculi.Tableau.SROIQD.Termination.OWLHierarchy
import Proofs.Frontend.Preprocess.Normalize
import Proofs.Calculi.Tableau.SROIQD.Termination.HierarchyRank
import Proofs.Calculi.Tableau.SROIQD.CoreCompleteness

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.OWLHierarchy`. -/

namespace Sabrina.OWL2.RoleHierarchy

open Sabrina.ALC (OrientedRole RoleTheory converse)
open Sabrina.RoleChains (ChainShape Ranked)
open Sabrina.RoleChains.SimpleRoles (Reachable)
open Sabrina.RoleChains.TransitivePaths (flipWord)

private theorem shape_flip {head : OrientedRole} {body lower : List OrientedRole}
    (h : ChainShape head body lower) :
    ChainShape (converse head) (flipWord body) (flipWord lower) := by
  cases h with
  | transitive => exact .transitive
  | plain body => exact .plain (flipWord body)
  | left =>
    rw [show head :: lower = [head] ++ lower by rfl, RoleChains.RankedPaths.flipWord_append]
    exact .right (flipWord lower)
  | right =>
    rw [RoleChains.RankedPaths.flipWord_append]
    exact .left (flipWord lower)

private theorem rank_le_of_reachable {rules chains rank} (h : Ranked rank rules chains)
    {a b} (hr : Reachable rules a b) : rank a.1 ≤ rank b.1 := by
  rcases RoleChains.SimpleRoles.below_iff_reachable.mpr hr with rfl | hmem
  · exact Nat.le_refl _
  · exact h.respectsClosure hmem

private theorem oriented_shape {rank : RoleChains.Rank} {c : PropertyChain}
    (hlen : 2 ≤ c.orient.body.length)
    (h : ∃ lower, ChainShape (c.orient.head, false) c.orient.body lower ∧
      ∀ r ∈ lower, rank r.1 < rank c.orient.head) :
    2 ≤ c.body.length ∧
      ∃ lower, ChainShape c.head c.body lower ∧ ∀ r ∈ lower, rank r.1 < rank c.head.1 := by
  obtain ⟨body, name, _ | _⟩ := c
  · exact ⟨hlen, h⟩
  · change 2 ≤ (flipWord body).length at hlen
    have hlen' : 2 ≤ body.length := by simpa [flipWord] using hlen
    obtain ⟨lower, hshape, hlt⟩ := h
    change ChainShape (name, false) (flipWord body) lower at hshape
    have hm := shape_flip hshape
    rw [RoleChains.RankedPaths.flipWord_involution] at hm
    refine ⟨hlen', flipWord lower, hm, ?_⟩
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hr)
    exact hlt s hs

/-- The compiler's rank witnesses imply the written W3C hierarchy condition
for the same unary edges and chains, including before orienting inverse heads. -/
theorem ranked_implies_writtenRegular {rules : RoleTheory} {chains : List PropertyChain}
    {rank : RoleChains.Rank} (h : Ranked rank rules (chains.map PropertyChain.orient)) :
    WrittenRegular rules chains := by
  let lt := fun (r s : OrientedRole) => rank r.1 < rank s.1
  refine ⟨lt, fun r => Nat.lt_irrefl (rank r.1), fun _ _ _ => Nat.lt_trans,
    fun _ _ => Iff.rfl, fun r s hlt hr => Nat.not_le_of_lt hlt (rank_le_of_reachable h hr), ?_⟩
  intro c hc
  obtain ⟨hlen, hshape⟩ := h.2 c.orient (List.mem_map_of_mem hc)
  obtain ⟨hlen', hshape'⟩ := oriented_shape hlen (RoleChains.chainShape_iff.mpr hshape)
  exact ⟨hlen', .inr hshape'⟩

#print axioms ranked_implies_writtenRegular

end Sabrina.OWL2.RoleHierarchy
