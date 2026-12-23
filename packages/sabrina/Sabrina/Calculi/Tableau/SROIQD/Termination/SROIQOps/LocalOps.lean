import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQOps.Initial

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedForest

/-! ### Local enrichments: `addLabel`, `addGuard`, `addEdge` -/

def addLabel (b : BlockedForest) (x : b.Node) (c : Concept) : BlockedForest :=
  { b with labels := fun y => if y = x then c :: b.labels y else b.labels y }

/-- An unsatisfiable label set applies at any node: return the first node whose labels
    contain the premises, with the clash moved to that node. This is the proof-carrying
    unsatisfiability cache. -/
def checkClashAnywhere {p : Problem} (b : BlockedForest) (clash : NodeClash p) :
    Option { _c : NodeClash p // ∀ (i : Interpretation datatypeMap), p.Models i →
      ∀ env, ¬ b.Realizes i env } :=
  (List.finRange (b.size + 1)).findSome? fun x =>
    if h : clash.premises.all (b.labels x).contains then
      some ⟨{ clash with node := x.val }, fun i hm env hr =>
        clash.sound i hm (env x) fun c hc => hr.labels x c
          (List.contains_iff_mem.mp (List.all_eq_true.mp h c hc))⟩
    else none

/-- A conflict learned deeper in search can close this forest when all its
    premises already hold at one of this forest's nodes. -/
def checkNodeClash {p : Problem} (b : BlockedForest) (clash : NodeClash p) :
    Option { _c : NodeClash p // ∀ (i : Interpretation datatypeMap), p.Models i →
      ∀ env, ¬ b.Realizes i env } := do
  if hnode : clash.node < b.size + 1 then
    let x : b.Node := ⟨clash.node, hnode⟩
    if h : clash.premises.all (b.labels x).contains then
      return ⟨clash, fun i hm env hr =>
        clash.sound i hm (env x) fun c hc => hr.labels x c
          (List.contains_iff_mem.mp (List.all_eq_true.mp h c hc))⟩
    else none
  else none

/-- Add several labels in one structure update; the node set is unchanged. -/
def addLabels (b : BlockedForest) (items : List (b.Node × Concept)) : BlockedForest :=
  { b with labels := fun y => (items.filterMap fun it => if it.1 = y then some it.2 else none) ++ b.labels y }

def addGuard (b : BlockedForest) (x : b.Node) (g : Guard) : BlockedForest :=
  { b with guardLabels := fun y => if y = x then g :: b.guardLabels y else b.guardLabels y }

/-- Add several guards in one structure update; the node set is unchanged. -/
def addGuards (b : BlockedForest) (items : List (b.Node × Guard)) : BlockedForest :=
  { b with guardLabels := fun y => (items.filterMap fun it => if it.1 = y then some it.2 else none) ++ b.guardLabels y }

def addKeyDisjoint (b : BlockedForest) (r₁ r₂ : b.Node) (dp : IRI)
    (hr₁ : b.isRoot r₁ = true) (hr₂ : b.isRoot r₂ = true) : BlockedForest :=
  { b with
    keyDisjoint := (r₁, r₂, dp) :: b.keyDisjoint
    keyDisjoint_valid := by
      intro e he
      rcases List.mem_cons.mp he with rfl | hm
      · exact ⟨hr₁, hr₂⟩
      · exact b.keyDisjoint_valid e hm }

/-- Geometric admissibility for adding an edge `(r, x, y)` in a forest:
loop, root-to-root, parent-child, or blockable-to-root (non-parent). -/
def EdgeAdmissible (b : BlockedForest) (x y : b.Node) : Prop :=
  x = y ∨ (b.isRoot x = true ∧ b.isRoot y = true) ∨ b.Child x y ∨ b.Child y x ∨
  (b.isRoot x = false ∧ b.isRoot y = true) ∨ (b.isRoot x = true ∧ b.isRoot y = false)

/-- Add an oriented edge `r` from `x` to `y` into the unique disjoint edge
bucket matching their geometric relationship. Preserves `size`, `isRoot`,
`parent`, `nomLevel`, `labels`, `guardLabels`, `noms`, `anons`, `unequal`,
and `nnBounds` definitionally. -/
def addEdge (b : BlockedForest) (r : OrientedRole) (x y : b.Node) : BlockedForest :=
  { b with
    loops := fun z =>
      if x = y ∧ z = x then r.1 :: b.loops z else b.loops z
    rootEdges :=
      if x ≠ y ∧ b.isRoot x = true ∧ b.isRoot y = true then
        (if r.2 then (r.1, y, x) else (r.1, x, y)) :: b.rootEdges
      else b.rootEdges
    rootEdges_valid := by
      intro e he
      split at he
      · rename_i h
        rcases List.mem_cons.mp he with rfl | hm
        · cases r.2 <;> simp [h.1, h.1.symm, h.2.1, h.2.2]
        · exact b.rootEdges_valid e hm
      · exact b.rootEdges_valid e he
    down := fun z =>
      if (b.isRoot y = false ∧ b.parent y = x ∧ z = y ∧ r.2 = false) ∨
         (b.isRoot x = false ∧ b.parent x = y ∧ z = x ∧ r.2 = true) then
        r.1 :: b.down z
      else b.down z
    up := fun z =>
      if (b.isRoot y = false ∧ b.parent y = x ∧ z = y ∧ r.2 = true) ∨
         (b.isRoot x = false ∧ b.parent x = y ∧ z = x ∧ r.2 = false) then
        r.1 :: b.up z
      else b.up z
    toRoot := fun z =>
      if b.isRoot x = false ∧ b.isRoot y = true ∧ b.parent x ≠ y ∧ z = x then
        (r, y) :: b.toRoot z
      else if b.isRoot x = true ∧ b.isRoot y = false ∧ b.parent y ≠ x ∧ z = y then
        (converse r, x) :: b.toRoot z
      else b.toRoot z
    toRoot_valid := by
      intro z e he
      split at he
      · rename_i h
        rcases List.mem_cons.mp he with rfl | hm
        · exact ⟨h.2.2.2 ▸ h.1, h.2.1, h.2.2.2 ▸ h.2.2.1⟩
        · exact b.toRoot_valid z e hm
      · split at he
        · rename_i h
          rcases List.mem_cons.mp he with rfl | hm
          · exact ⟨h.2.2.2 ▸ h.2.1, h.1, h.2.2.2 ▸ h.2.2.1⟩
          · exact b.toRoot_valid z e hm
        · exact b.toRoot_valid z e he }

end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
