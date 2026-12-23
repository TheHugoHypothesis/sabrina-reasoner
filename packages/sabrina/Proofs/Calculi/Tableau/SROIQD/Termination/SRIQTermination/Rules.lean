import Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Rules
import Proofs.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Core

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Rules`. -/

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedBranch

variable {b : BlockedBranch}

/-- A nodewise collision is the semantic premise for an upper-bound merge. -/
theorem maximum_collision {i : Interpretation datatypeMap} {env : b.Node → i.Object}
    (he : b.Realizes i env) {x : b.Node} {r : OrientedRole} {c : Concept} {n : Nat}
    (maximum : .max n r c ∈ b.labels x) {neighbors : List b.Node}
    (len : neighbors.length = n + 1)
    (distinct : neighbors.Nodup)
    (qualified : ∀ y ∈ neighbors, b.Edge r x y ∧ c ∈ b.labels y) :
    ∃ y ∈ neighbors, ∃ z ∈ neighbors, y ≠ z ∧ env y = env z := by
  classical
  apply Classical.byContradiction
  intro none
  apply he.labels x (.max n r c) maximum
  refine ⟨neighbors.map env,by simp [len],?_,?_⟩
  · apply List.pairwise_map.mpr
    apply distinct.imp_of_mem
    intro a z am zm neq eq
    exact none ⟨a,am,z,zm,neq,eq⟩
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact ⟨he.edges r x a (qualified a ha).1,he.labels a c (qualified a ha).2⟩

/-- If a child merges into its parent's predecessor, any inequality with
another child of the same parent changes from a sibling constraint into an
ancestor/descendant constraint. The existing sibling-only storage cannot
carry that pair on the unchanged portion of the tree. -/
theorem ancestor_inequality_requires_other_storage {keep center other : b.Node}
    (hc : b.Child keep center) (ho : b.Child center other) :
    (keep,other) ∉ b.unequal := by
  intro h
  obtain ⟨hn,_,hp⟩ := b.unequal_siblings keep other h
  have h₁ := b.parent_lt keep hn
  have h₂ := child_lt hc
  have h₃ : b.parent other = center := ho.2
  rw [hp,h₃] at h₁
  exact Nat.lt_asymm h₁ h₂

theorem mergeSiblings_within {rank : Rank} {p : Problem} (hw : b.Within rank p)
    {keep drop : b.Node} (hd : drop ≠ 0) (hk0 : keep ≠ 0) (hkp : b.parent keep = b.parent drop)
    (hk : keep ∈ b.retained drop) : (b.mergeSiblings keep drop hd hk0 hkp hk).Within rank p := by
  have copied {α : Type} {L : b.Node → List α} {limit : List α}
      (h : ∀ x, L x ⊆ limit) (x : b.Pruned drop) :
      copySiblings hd keep L x ⊆ limit := by
    intro a ha
    rcases (copySiblings_mem hd).mp ha with he | he
    · exact h _ he
    · exact h drop he.2
  exact ⟨copied hw.labels,copied hw.guards,fun x =>
    ⟨copied (fun a => (hw.roles a).1) x,copied (fun a => (hw.roles a).2.1) x,
     copied (fun a => (hw.roles a).2.2) x⟩⟩

private theorem MergeRequired.equal_pair {i : Interpretation datatypeMap} {env : b.Node → i.Object}
    (m : b.MergeRequired) (he : b.Realizes i env) :
    ∃ q ∈ m.pairs, env q.1 = env q.2 := by
  obtain ⟨hlen,hnodup,hq⟩ := m.witnesses_spec
  obtain ⟨x,hx,y,hy,hne,heq⟩ := maximum_collision he m.label hlen hnodup hq
  exact ⟨(x,y),m.pair_mem.mpr ⟨hx,hy,hne,
    fun hh => he.unequal x y hh heq, fun hh => he.unequal y x hh heq.symm⟩,heq⟩

private theorem mergeAncestor_within {s : ConstrainedTree} {p : Problem} {rank : Rank}
    (hw : s.tree.Within rank p) {keep drop : s.tree.Node} (hd : drop ≠ 0)
    (shape : s.tree.AncestorMergeShape keep drop) :
    (mergeAncestor s keep drop hd shape).tree.Within rank p := by
  constructor
  · intro x c h
    exact ((copySiblings_mem hd).mp h).elim (fun h => hw.labels _ h) (fun h => hw.labels drop h.2)
  · intro x g h
    exact ((copySiblings_mem hd).mp h).elim (fun h => hw.guards _ h) (fun h => hw.guards drop h.2)
  · intro x
    refine ⟨?_,?_,?_⟩
    · intro r h
      exact ((mem_extra_when _).mp h).elim (fun h => (hw.roles _).1 h) (fun h => (hw.roles drop).2.1 h.2)
    · intro r h
      exact ((mem_extra_when _).mp h).elim (fun h => (hw.roles _).2.1 h) (fun h => (hw.roles drop).1 h.2)
    · intro r h
      rcases (mem_extra_when _).mp h with h | ⟨_,h⟩
      · exact ((copySiblings_mem hd).mp h).elim (fun h => (hw.roles _).2.2 h)
          (fun h => (hw.roles drop).2.2 h.2)
      · exact (List.mem_append.mp h).elim (fun h => (hw.roles drop).1 h) (fun h => (hw.roles drop).2.1 h)

private theorem mergeWithSibling_realizes {s : ConstrainedTree} {i : Interpretation datatypeMap}
    {env : s.tree.Node → i.Object} (hr : s.Realizes i env) {keep drop : s.tree.Node}
    (shape : s.tree.SiblingPair (keep,drop)) (hn : keep ≠ drop) (he : env keep = env drop) :
    (mergeWithSibling s keep drop shape hn).Realizes i (fun x => env (source shape.2.1 x)) := by
  let hk := retained_sibling shape.1 shape.2.1 hn shape.2.2
  refine ⟨hr.1.mergeSiblings shape.2.1 shape.1 shape.2.2 hk he,?_⟩
  intro a c h
  obtain ⟨x,y,hm,hx,hy⟩ := transported_src shape.2.1 hk h
  change env (source shape.2.1 a) ≠ env (source shape.2.1 c)
  rw [hx,hy]
  have same (z : s.tree.Node) : env (if z = drop then keep else z) = env z := by
    by_cases hz : z = drop <;> simp [hz,he]
  simpa only [same] using hr.2 x y hm

theorem mergeLocalPair_realizes {s : ConstrainedTree} {i : Interpretation datatypeMap}
    {env : s.tree.Node → i.Object} (hr : s.Realizes i env) {keep drop : s.tree.Node} {hn hg}
    (h : env keep = env drop) :
    ∃ env', (mergeLocalPair s keep drop hn hg).Realizes i env' := by
  by_cases hs : s.tree.SiblingPair (keep,drop)
  · rw [mergeLocalPair,dite_eq_left hs]
    exact ⟨_,mergeWithSibling_realizes hr hs hn h⟩
  · rw [mergeLocalPair,dite_eq_right hs]
    by_cases ha : drop ≠ 0 ∧ s.tree.AncestorMergeShape keep drop
    · rw [dite_eq_left ha]
      exact ⟨_,hr.mergeAncestor ha.1 ha.2 h⟩
    · rw [dite_eq_right ha]
      exact ⟨_,hr.mergeAncestor _ _ h.symm⟩

theorem mergeLocalPair_within {s : ConstrainedTree} {p : Problem} {rank : Rank}
    (hw : s.tree.Within rank p) {keep drop : s.tree.Node} {hn hg} :
    (mergeLocalPair s keep drop hn hg).tree.Within rank p := by
  unfold mergeLocalPair
  split
  · rename_i hs
    exact mergeSiblings_within hw hs.2.1 hs.1 hs.2.2 _
  · split <;> exact mergeAncestor_within hw _ _

theorem mergeLocalPair_root {s : ConstrainedTree} {p : Problem}
    (hw : p.root ∈ s.tree.labels 0) {keep drop : s.tree.Node} {hn hg} :
    p.root ∈ (mergeLocalPair s keep drop hn hg).tree.labels 0 := by
  by_cases hs : s.tree.SiblingPair (keep,drop)
  · rw [mergeLocalPair,dite_eq_left hs]
    exact (copySiblings_mem hs.2.1).mpr (.inl ((source_root hs.2.1).symm ▸ hw))
  · rw [mergeLocalPair,dite_eq_right hs]
    by_cases ha : drop ≠ 0 ∧ s.tree.AncestorMergeShape keep drop
    · rw [dite_eq_left ha]
      exact (copySiblings_mem ha.1).mpr (.inl ((source_root ha.1).symm ▸ hw))
    · rw [dite_eq_right ha]
      exact (copySiblings_mem _).mpr (.inl ((source_root _).symm ▸ hw))

theorem MergeRequired.constrainedEqual {s : ConstrainedTree} (m : s.tree.MergeRequired)
    {i : Interpretation datatypeMap} {env : s.tree.Node → i.Object} (h : s.Realizes i env) :
    ∃ q ∈ m.constrainedPairs s, env q.1 = env q.2 := by
  obtain ⟨q,hq,heq⟩ := m.equal_pair h.1
  have hn₁ : q ∉ s.extraUnequal := fun hneq => h.2 _ _ hneq heq
  have hn₂ : (q.2,q.1) ∉ s.extraUnequal := fun hneq => h.2 _ _ hneq heq.symm
  exact ⟨q,List.mem_filter.mpr ⟨hq,by simp [hn₁,hn₂]⟩,heq⟩

end BlockedBranch
end Sabrina.OWL2.SROIQD.Termination
