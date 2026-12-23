import Sabrina.Logics.RoleChains.Model
import Proofs.Logics.RoleChains.Semantics

/-! Proofs about `Sabrina.Logics.RoleChains.Model`. -/

namespace Sabrina.RoleChains

open Sabrina.ALC

theorem Graph.oriented_iff (g : Graph) (r : OrientedRole) (x y : g.World) :
    g.oriented r x y = true ↔ holdsRole g.interpretation r x y := by
  rcases r with ⟨r, _ | _⟩ <;> rfl

theorem Graph.holds_iff (g : Graph) (x : g.World) (c : Concept) :
    g.holds x c = true ↔ ALC.holds g.interpretation x c := by
  induction c generalizing x with
  | top | atom => simp [Graph.holds, ALC.holds, Graph.interpretation]
  | neg c ih => simp [Graph.holds, ALC.holds, ← ih]
  | conj a b iha ihb => simp [Graph.holds, ALC.holds, iha, ihb]
  | some r c ih =>
    simp [Graph.holds, ALC.holds, Graph.interpretation, List.any_eq_true, Graph.worlds, ih]

private theorem Graph.mem_starts (g : Graph) (word : List OrientedRole) (x y : g.World) :
    x ∈ g.starts y word ↔ TransitivePaths.WordPath g.interpretation word x y := by
  induction word generalizing x with
  | nil => simp [Graph.starts, TransitivePaths.WordPath] <;> rfl
  | cons r tail ih =>
    simp [Graph.starts, TransitivePaths.WordPath, Graph.oriented_iff, List.any_eq_true, Graph.worlds, ih, and_comm] <;> rfl

theorem Graph.path_iff (g : Graph) (word : List OrientedRole) (x y : g.World) :
    g.path word x y = true ↔ TransitivePaths.WordPath g.interpretation word x y := by
  simpa only [Graph.path, List.contains_iff_mem] using g.mem_starts word x y

private theorem implies_of_check {p q : Bool} (h : (!p || q) = true) (hp : p = true) : q = true := by
  simpa [hp] using h

private theorem check_implication {p q : Bool} (h : p = true → q = true) : (!p || q) = true := by
  cases p with
  | false => rfl
  | true => simpa using h rfl

theorem checkRoleAxioms_iff {rules chains g} :
    checkRoleAxioms rules chains g = true ↔
      modelsRoles g.interpretation rules ∧ modelsChains g.interpretation chains := by
  simp only [checkRoleAxioms, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hr,hc⟩
    refine ⟨?_,?_⟩
    · intro r s hrs x y he
      exact (g.oriented_iff s x y).mp (implies_of_check
        (hr (r,s) hrs x (List.mem_finRange _) y (List.mem_finRange _))
        ((g.oriented_iff r x y).mpr he))
    · intro c hc' x y hp
      exact implies_of_check
        (hc c hc' x (List.mem_finRange _) y (List.mem_finRange _))
        ((g.path_iff c.body x y).mpr hp)
  · rintro ⟨hr,hc⟩
    refine ⟨?_,?_⟩
    · rintro ⟨r,s⟩ hrs x _ y _
      exact check_implication fun h => (g.oriented_iff s x y).mpr
        (hr r s hrs x y ((g.oriented_iff r x y).mp h))
    · intro c hchain x _ y _
      exact check_implication fun h => hc c hchain x y ((g.path_iff c.body x y).mp h)

theorem checkGraph_sound {rules chains tbox root g}
    (h : checkGraph rules chains tbox root g = true) : ConceptSat rules chains tbox root := by
  simp only [checkGraph, Bool.and_eq_true, List.all_eq_true] at h
  have ⟨hr,hc⟩ := checkRoleAxioms_iff.mp h.1.1
  refine ⟨g.interpretation,hr,hc,?_,?_⟩
  · intro q hq x hx
    exact (g.holds_iff x q.sup).mp (implies_of_check
      (h.1.2 q hq x (List.mem_finRange _)) ((g.holds_iff x q.sub).mpr hx))
  · obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h.2
    exact ⟨x, (g.holds_iff x root).mp hx⟩

/-- Every explicitly supplied graph satisfying the problem passes the same
    check used for generated graph evidence. -/
theorem checkGraph_complete {rules chains tbox root g}
    (hr : modelsRoles g.interpretation rules) (hc : modelsChains g.interpretation chains)
    (ht : models g.interpretation tbox) (hw : ∃ x, ALC.holds g.interpretation x root) :
    checkGraph rules chains tbox root g = true := by
  simp only [checkGraph, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  obtain ⟨w,hw⟩ := hw
  refine ⟨⟨checkRoleAxioms_iff.mpr ⟨hr,hc⟩,?_⟩,w,List.mem_finRange _,(g.holds_iff w root).mpr hw⟩
  intro q hq x _
  exact check_implication fun h => (g.holds_iff x q.sup).mpr (ht q hq x ((g.holds_iff x q.sub).mp h))

end Sabrina.RoleChains
