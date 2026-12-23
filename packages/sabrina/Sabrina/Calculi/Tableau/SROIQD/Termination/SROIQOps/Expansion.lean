import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQOps.LocalOps

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedForest

/-! ### Blockable witness generation (`appendChildren`) -/

def oldNode {b : BlockedForest} (n : Nat) (x : b.Node) : Fin (b.size + n + 1) :=
  ⟨x.val, by omega⟩

def newNode (b : BlockedForest) {n : Nat} (k : Fin n) : Fin (b.size + n + 1) :=
  ⟨b.size + 1 + k.val, by omega⟩

def onExtended {b : BlockedForest} {n : Nat} {α : Type}
    (old : b.Node → α) (fresh : Fin n → α) (x : Fin (b.size + n + 1)) : α :=
  if h : x.val < b.size + 1 then old ⟨x.val, h⟩
  else fresh ⟨x.val - (b.size + 1), by have hx := x.isLt; omega⟩

theorem onExtended_old {b : BlockedForest} {n : Nat} {α : Type}
    {old : b.Node → α} {fresh : Fin n → α} (x : b.Node) :
    onExtended old fresh (oldNode n x) = old x := by
  simp [onExtended, oldNode, x.isLt]

theorem onExtended_new {b : BlockedForest} {n : Nat} {α : Type}
    {old : b.Node → α} {fresh : Fin n → α} (k : Fin n) :
    onExtended old fresh (b.newNode k) = fresh k := by
  have h : ¬ (b.size + 1 + k.val < b.size + 1) := by omega
  simp [onExtended, newNode, h]

theorem oldNode_inj {b : BlockedForest} {n : Nat} {x y : b.Node}
    (h : oldNode n x = oldNode n y) : x = y :=
  Fin.ext (by simpa [oldNode] using congrArg Fin.val h)

theorem old_ne_new {b : BlockedForest} {n : Nat} (x : b.Node) (k : Fin n) :
    oldNode n x ≠ b.newNode k := by
  intro h; have := congrArg Fin.val h; dsimp [oldNode, newNode] at this; omega

theorem extended_cases {b : BlockedForest} {n : Nat} (x : Fin (b.size + n + 1)) :
    (∃ z : b.Node, x = oldNode n z) ∨ (∃ k : Fin n, x = b.newNode k) := by
  by_cases h : x.val < b.size + 1
  · exact .inl ⟨⟨x.val, h⟩, Fin.ext rfl⟩
  · exact .inr ⟨⟨x.val - (b.size + 1), by omega⟩, Fin.ext (by dsimp [newNode]; omega)⟩

def freshPairs (b : BlockedForest) (n : Nat) :
    List (Fin (b.size + n + 1) × Fin (b.size + n + 1)) :=
  (List.finRange n).flatMap fun j =>
    (List.finRange n).filterMap fun k =>
      if j.val < k.val then some (b.newNode j, b.newNode k) else none

/-- Append `n` fresh blockable children of `x`, linked by `r` with label `c`
and pairwise recorded unequal. -/
def appendChildren (b : BlockedForest) (n : Nat) (x : b.Node) (r : OrientedRole)
    (c : Concept) : BlockedForest where
  size := b.size + n
  isRoot := onExtended b.isRoot (fun _ => false)
  root0 := by simpa [oldNode, onExtended] using b.root0
  nomLevel := onExtended b.nomLevel (fun _ => 0)
  parent := onExtended (fun u => oldNode n (b.parent u)) (fun _ => oldNode n x)
  parent_lt := by
    intro y hy
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · rw [onExtended_old] at hy ⊢
      exact b.parent_lt z hy
    · rw [onExtended_new]
      dsimp [oldNode, newNode]; omega
  labels := onExtended b.labels (fun _ => [c])
  guardLabels := onExtended b.guardLabels (fun _ => [])
  down := onExtended b.down (fun _ => if r.2 then [] else [r.1])
  up := onExtended b.up (fun _ => if r.2 then [r.1] else [])
  loops := onExtended b.loops (fun _ => [])
  rootEdges := b.rootEdges.map fun (s, u, v) => (s, oldNode n u, oldNode n v)
  rootEdges_valid := by
    intro e he
    obtain ⟨⟨s, u, v⟩, hm, rfl⟩ := List.mem_map.mp he
    have ⟨hu, hv, hne⟩ := b.rootEdges_valid _ hm
    exact ⟨by rw [onExtended_old]; exact hu, by rw [onExtended_old]; exact hv,
      fun h => hne (oldNode_inj h)⟩
  toRoot := onExtended (fun u => (b.toRoot u).map fun (s, t) => (s, oldNode n t)) (fun _ => [])
  toRoot_valid := by
    intro y e he
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · rw [onExtended_old] at he
      obtain ⟨⟨s, t⟩, hm, rfl⟩ := List.mem_map.mp he
      have ⟨hz, ht, hnp⟩ := b.toRoot_valid z _ hm
      exact ⟨by rw [onExtended_old]; exact hz, by rw [onExtended_old]; exact ht,
        by rw [onExtended_old]; exact fun h => hnp (oldNode_inj h)⟩
    · rw [onExtended_new] at he; cases he
  noms := b.noms.map fun (a, u) => (a, oldNode n u)
  noms_valid := by
    intro q hq
    obtain ⟨⟨a, u⟩, hm, rfl⟩ := List.mem_map.mp hq
    rw [onExtended_old]; exact b.noms_valid _ hm
  anons := b.anons.map fun (k, u) => (k, oldNode n u)
  anons_valid := by
    intro q hq
    obtain ⟨⟨k, u⟩, hm, rfl⟩ := List.mem_map.mp hq
    rw [onExtended_old]; exact b.anons_valid _ hm
  unequal := b.unequal.map (fun (u, v) => (oldNode n u, oldNode n v)) ++ freshPairs b n
  nnBounds := b.nnBounds.map fun (u, s, d, ts) => (oldNode n u, s, d, ts.map (oldNode n))
  nnBounds_valid := by
    intro e he
    obtain ⟨⟨u, s, d, ts⟩, hm, rfl⟩ := List.mem_map.mp he
    have ⟨hu, hts⟩ := b.nnBounds_valid _ hm
    refine ⟨by rw [onExtended_old]; exact hu, fun o ho => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
    simpa only [onExtended_old] using hts t ht
  blockedBy _ := none
  keyDisjoint := b.keyDisjoint.map fun (r₁, r₂, dp) => (oldNode n r₁, oldNode n r₂, dp)
  keyDisjoint_valid := by
    intro e he
    obtain ⟨⟨r₁, r₂, dp⟩, hm, rfl⟩ := List.mem_map.mp he
    have ⟨hr₁, hr₂⟩ := b.keyDisjoint_valid _ hm
    exact ⟨by rw [onExtended_old]; exact hr₁, by rw [onExtended_old]; exact hr₂⟩

/-! ### NN-rule root generation (`appendNNRoots`) -/

/-- Append `m` fresh root nodes at nominal level `b.nomLevel r + 1` as
exact NN-rule witnesses for `.max n rel c` at root `r`, linked by `rootEdges`
from `r`, labeled `c`, pairwise unequal, and recorded in `nnBounds`. -/
def appendNNRoots (b : BlockedForest) (m : Nat) (r : b.Node) (hr : b.isRoot r = true)
    (rel : OrientedRole) (c : Concept) : BlockedForest where
  size := b.size + m
  isRoot := onExtended b.isRoot (fun _ => true)
  root0 := by simpa [oldNode, onExtended] using b.root0
  nomLevel := onExtended b.nomLevel (fun _ => b.nomLevel r + 1)
  parent := onExtended (fun u => oldNode m (b.parent u)) (fun _ => 0)
  parent_lt := by
    intro y hy
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · rw [onExtended_old] at hy ⊢; exact b.parent_lt z hy
    · rw [onExtended_new] at hy; cases hy
  labels := onExtended b.labels (fun _ => [c])
  guardLabels := onExtended b.guardLabels (fun _ => [])
  down := onExtended b.down (fun _ => [])
  up := onExtended b.up (fun _ => [])
  loops := onExtended b.loops (fun _ => [])
  rootEdges :=
    (b.rootEdges.map fun (s, u, v) => (s, oldNode m u, oldNode m v)) ++
    (List.finRange m).map fun k =>
      if rel.2 then (rel.1, b.newNode k, oldNode m r) else (rel.1, oldNode m r, b.newNode k)
  rootEdges_valid := by
    intro e he
    rcases List.mem_append.mp he with hold | hnew
    · obtain ⟨⟨s, u, v⟩, hm, rfl⟩ := List.mem_map.mp hold
      have ⟨hu, hv, hne⟩ := b.rootEdges_valid _ hm
      exact ⟨by rw [onExtended_old]; exact hu, by rw [onExtended_old]; exact hv,
        fun h => hne (oldNode_inj h)⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hnew
      cases rel.2 <;> simp [onExtended_old, onExtended_new, hr, old_ne_new, Ne.symm (old_ne_new r k)]
  toRoot := onExtended (fun u => (b.toRoot u).map fun (s, t) => (s, oldNode m t)) (fun _ => [])
  toRoot_valid := by
    intro y e he
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · rw [onExtended_old] at he
      obtain ⟨⟨s, t⟩, hm, rfl⟩ := List.mem_map.mp he
      have ⟨hz, ht, hnp⟩ := b.toRoot_valid z _ hm
      exact ⟨by rw [onExtended_old]; exact hz, by rw [onExtended_old]; exact ht,
        by rw [onExtended_old]; exact fun h => hnp (oldNode_inj h)⟩
    · rw [onExtended_new] at he; cases he
  noms := b.noms.map fun (a, u) => (a, oldNode m u)
  noms_valid := by
    intro q hq
    obtain ⟨⟨a, u⟩, hm, rfl⟩ := List.mem_map.mp hq
    rw [onExtended_old]; exact b.noms_valid _ hm
  anons := b.anons.map fun (k, u) => (k, oldNode m u)
  anons_valid := by
    intro q hq
    obtain ⟨⟨k, u⟩, hm, rfl⟩ := List.mem_map.mp hq
    rw [onExtended_old]; exact b.anons_valid _ hm
  unequal := b.unequal.map (fun (u, v) => (oldNode m u, oldNode m v)) ++ freshPairs b m
  nnBounds :=
    (oldNode m r, rel, c, (List.finRange m).map b.newNode) ::
    b.nnBounds.map fun (u, s, d, ts) => (oldNode m u, s, d, ts.map (oldNode m))
  nnBounds_valid := by
    intro e he
    rcases List.mem_cons.mp he with rfl | hold
    · refine ⟨by rw [onExtended_old]; exact hr, fun o ho => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp ho
      simp [onExtended_old, onExtended_new]
    · obtain ⟨⟨u, s, d, ts⟩, hm, rfl⟩ := List.mem_map.mp hold
      have ⟨hu, hts⟩ := b.nnBounds_valid _ hm
      refine ⟨by rw [onExtended_old]; exact hu, fun o ho => ?_⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
      simpa only [onExtended_old] using hts t ht
  blockedBy _ := none
  keyDisjoint := b.keyDisjoint.map fun (r₁, r₂, dp) => (oldNode m r₁, oldNode m r₂, dp)
  keyDisjoint_valid := by
    intro e he
    obtain ⟨⟨r₁, r₂, dp⟩, hm, rfl⟩ := List.mem_map.mp he
    have ⟨hr₁, hr₂⟩ := b.keyDisjoint_valid _ hm
    exact ⟨by rw [onExtended_old]; exact hr₁, by rw [onExtended_old]; exact hr₂⟩

end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
