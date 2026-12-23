import Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Rules
import Proofs.Calculi.Tableau.SROIQD.Termination.BlockedBranch
import Proofs.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Core
import Proofs.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Rules

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedBranch

variable {b : BlockedBranch}

/-! ### Persistence of generated witnesses -/

theorem ConstrainedTree.ProtectedWitnesses.count {s : ConstrainedTree} {x : s.tree.Node}
    {r : OrientedRole} {c : Concept} {n : Nat} (h : s.ProtectedWitnesses x r c n) :
    n ≤ s.tree.qualifiedCount x r c := by
  obtain ⟨ys,hlen,hnd,_,hall⟩ := h
  exact qualifiedCount_spec.mpr ⟨ys,hlen,hnd,hall⟩

private theorem retained_neighbor {drop x y : b.Node} {r : OrientedRole}
    (hx : x ∈ b.retained drop) (he : b.Edge r x y) : y ∈ b.retained drop ∨ y = drop := by
  rcases he.local with hxy | hxy | hyx
  · exact .inl (hxy ▸ hx)
  · by_cases hy : y = drop
    · exact .inr hy
    · refine .inl (mem_retained.mpr ⟨hy,?_⟩)
      intro h
      exact ((Anc.child_iff hxy).mp h).elim (fun h => (mem_retained.mp hx).1 h.symm)
        (mem_retained.mp hx).2
  · exact .inl (hyx.2 ▸ retained_parent hx hyx.1)

theorem siblingIndex_kept {keep drop y : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) (hy : y ∈ b.retained drop) :
    siblingIndex hd hk y = some (compact hd hy) := by
  simp [siblingIndex,(mem_retained.mp hy).1,hy]

private theorem siblingIndex_drop {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) :
    siblingIndex hd hk drop = some (compact hd hk) := by
  simp [siblingIndex]

private theorem siblingIndex_separates {s : ConstrainedTree} {keep drop : s.tree.Node}
    (hd : drop ≠ 0) (hk : keep ∈ s.tree.retained drop)
    (allowed : ¬ s.RecordedDistinct keep drop) {y z : s.tree.Node} {y' z' : s.tree.Pruned drop}
    (hy : siblingIndex hd hk y = some y') (hz : siblingIndex hd hk z = some z')
    (hn : y ≠ z) (h : s.RecordedDistinct y z) : y' ≠ z' := by
  intro he
  have hsrc := (siblingIndex_src hd hk hy).symm.trans
    ((congrArg (source hd) he).trans (siblingIndex_src hd hk hz))
  by_cases hy0 : y = drop <;> by_cases hz0 : z = drop
  · exact hn (hy0.trans hz0.symm)
  · have eq : keep = z := by simpa [hy0,hz0] using hsrc
    exact allowed (eq.symm ▸ hy0 ▸ h.symm)
  · have eq : y = keep := by simpa [hy0,hz0] using hsrc
    exact allowed (eq ▸ hz0 ▸ h)
  · exact hn (by simpa [hy0,hz0] using hsrc)

private theorem transportedPair_mem {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) {xs : List (b.Node × b.Node)}
    {y z : b.Node} {y' z' : b.Pruned drop}
    (hy : siblingIndex hd hk y = some y') (hz : siblingIndex hd hk z = some z')
    (h : (y,z) ∈ xs) : (y',z') ∈ transportedPairs hd hk xs :=
  List.mem_filterMap.mpr ⟨(y,z),h,by simp [hy,hz]⟩

private theorem merge_index_label {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) {α : Type} {L : b.Node → List α} {y : b.Node}
    {y' : b.Pruned drop} (hy : siblingIndex hd hk y = some y') {c : α} (hc : c ∈ L y) :
    c ∈ copySiblings hd keep L y' := by
  have hs := siblingIndex_src hd hk hy
  apply (copySiblings_mem hd).mpr
  by_cases h : y = drop
  · exact .inr ⟨by simpa [h] using hs,h ▸ hc⟩
  · exact .inl ((show source hd y' = y by simpa [h] using hs).symm ▸ hc)

private theorem compact_child {drop : b.Node} (hd : drop ≠ 0) {x y : b.Pruned drop}
    (h : b.Child (source hd x) (source hd y)) :
    y ≠ 0 ∧ compactParent hd y = x := by
  have hn : y ≠ 0 := fun e => h.1 (e ▸ source_root hd)
  exact ⟨hn,source_inj hd ((compactParent_source hd hn).trans h.2)⟩

private theorem siblingIndex_root {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) : siblingIndex hd hk 0 = some 0 := by
  have h0 := retained_root hd
  refine (siblingIndex_kept hd hk h0).trans (congrArg some ?_)
  exact source_inj hd ((source_compact hd h0).trans (source_root hd).symm)

private theorem siblingIndex_inj_retained {keep drop x y : b.Node}
    (hd : drop ≠ 0) (hk : keep ∈ b.retained drop)
    {z : b.Pruned drop} (hx : x ∈ b.retained drop) (hy : y ∈ b.retained drop)
    (hxr : siblingIndex hd hk x = some z) (hyr : siblingIndex hd hk y = some z) : x = y := by
  have ex : compact hd hx = z := Option.some.inj ((siblingIndex_kept hd hk hx).symm.trans hxr)
  have ey : compact hd hy = z := Option.some.inj ((siblingIndex_kept hd hk hy).symm.trans hyr)
  exact (source_compact hd hx).symm.trans
    ((congrArg (source hd) (ex.trans ey.symm)).trans (source_compact hd hy))

private theorem siblingIndex_parent {keep drop x y : b.Node}
    (hd : drop ≠ 0) (hk : keep ∈ b.retained drop) (hc : b.Child x y)
    (hy : y ∈ b.retained drop) :
    x ∈ b.retained drop ∧ ∀ {a d : b.Pruned drop},
      siblingIndex hd hk x = some a → siblingIndex hd hk y = some d →
        d ≠ 0 ∧ compactParent hd d = a := by
  have hx : x ∈ b.retained drop := hc.2 ▸ retained_parent hy hc.1
  refine ⟨hx,?_⟩
  intro a d hxa hyd
  have ea : compact hd hx = a := Option.some.inj ((siblingIndex_kept hd hk hx).symm.trans hxa)
  have ed : compact hd hy = d := Option.some.inj ((siblingIndex_kept hd hk hy).symm.trans hyd)
  subst a
  subst d
  apply compact_child hd
  simpa only [source_compact] using hc

private theorem drop_is_child {drop x : b.Node} {r : OrientedRole}
    (hx : x ∈ b.retained drop) (he : b.Edge r x drop) : b.Child x drop := by
  rcases he.local with h | h | h
  · exact ((mem_retained.mp hx).1 h).elim
  · exact h
  · exact ((mem_retained.mp hx).2 (.parent h)).elim

def siblingWitnessMap (s : ConstrainedTree) (keep drop : s.tree.Node)
    (shape : s.tree.SiblingPair (keep,drop)) (hn : keep ≠ drop)
    (allowed : ¬ s.RecordedDistinct keep drop) :
    MergeWitnessMap s (mergeWithSibling s keep drop shape hn) drop := by
  let hd := shape.2.1
  let hk := retained_sibling shape.1 hd hn shape.2.2
  let t := mergeWithSibling s keep drop shape hn
  have mapDown {y : s.tree.Node} {y' : t.tree.Node} (hm : siblingIndex hd hk y = some y')
      {r : OrientedRole} (h : s.tree.Down r y) : t.tree.Down r y' := by
    rcases r with ⟨r,_ | _⟩
    · exact merge_index_label hd hk hm h
    · exact merge_index_label hd hk hm h
  have mapLoop {y : s.tree.Node} {y' : t.tree.Node} (hm : siblingIndex hd hk y = some y')
      {r : OrientedRole} (h : r.1 ∈ s.tree.loops y) : r.1 ∈ t.tree.loops y' :=
    merge_index_label hd hk hm h
  have keptEdge {x y : s.tree.Node} {r : OrientedRole} (hx : x ∈ s.tree.retained drop)
      (hy : y ∈ s.tree.retained drop) (he : s.tree.Edge r x y) :
      t.tree.Edge r (compact hd hx) (compact hd hy) := by
    have child {a c : s.tree.Node} (ha : a ∈ s.tree.retained drop)
        (hc : c ∈ s.tree.retained drop) (hh : s.tree.Child a c) :
        t.tree.Child (compact hd ha) (compact hd hc) := by
      apply compact_child hd
      simpa only [source_compact] using hh
    rcases he with ⟨rfl,h⟩ | ⟨ha,h⟩ | ⟨ha,h⟩
    · exact .inl ⟨rfl,mapLoop (siblingIndex_kept hd hk hx) h⟩
    · exact .inr (.inl ⟨child hx hy ha,mapDown (siblingIndex_kept hd hk hy) h⟩)
    · exact .inr (.inr ⟨child hy hx ha,mapDown (siblingIndex_kept hd hk hx) h⟩)
  refine {
    redirect := siblingIndex hd hk
    root := siblingIndex_root hd hk
    center := fun x hx => ⟨compact hd hx,siblingIndex_kept hd hk hx⟩
    injectiveOnSurvivors := siblingIndex_inj_retained hd hk
    parent := siblingIndex_parent hd hk
    edge := ?_
    label := fun hy _ hc => merge_index_label hd hk hy hc
    distinct := ?_ }
  · intro x x' hx hm r y he
    have eq : compact hd hx = x' := Option.some.inj ((siblingIndex_kept hd hk hx).symm.trans hm)
    subst x'
    rcases retained_neighbor hx he with hy | rfl
    · exact ⟨compact hd hy,siblingIndex_kept hd hk hy,keptEdge hx hy he⟩
    · have hc := drop_is_child hx he
      have hc' : s.tree.Child x keep := ⟨shape.1,shape.2.2.trans hc.2⟩
      have ht : t.tree.Child (compact hd hx) (compact hd hk) := by
        apply compact_child hd
        simpa only [source_compact] using hc'
      have hdwn := (edge_child_iff hc).mp he
      exact ⟨compact hd hk,siblingIndex_drop hd hk,
        (edge_child_iff ht).mpr (mapDown (siblingIndex_drop hd hk) hdwn)⟩
  · intro y z y' z' hy hz hdif h
    refine ⟨siblingIndex_separates hd hk allowed hy hz hdif h,?_⟩
    rcases h with (h | h) | (h | h)
    · exact .inl (.inl (transportedPair_mem hd hk hy hz h))
    · exact .inl (.inr (transportedPair_mem hd hk hy hz h))
    · exact .inr (.inl (transportedPair_mem hd hk hz hy h))
    · exact .inr (.inr (transportedPair_mem hd hk hz hy h))

def ancestorWitnessMap (s : ConstrainedTree) (keep drop : s.tree.Node)
    (hd : drop ≠ 0) (shape : s.tree.AncestorMergeShape keep drop)
    (allowed : ¬ s.RecordedDistinct keep drop) :
    MergeWitnessMap s (mergeAncestor s keep drop hd shape) drop := by
  let hk := ancestor_retained hd (mergeShape_anc hd shape)
  let t := mergeAncestor s keep drop hd shape
  have child {a c : s.tree.Node} (ha : a ∈ s.tree.retained drop)
      (hc : c ∈ s.tree.retained drop) (hh : s.tree.Child a c) :
      t.tree.Child (compact hd ha) (compact hd hc) := by
    apply compact_child hd
    simpa only [source_compact] using hh
  have mapDown {y : s.tree.Node} (hy : y ∈ s.tree.retained drop)
      {r : OrientedRole} (h : s.tree.Down r y) : t.tree.Down r (compact hd hy) := by
    rcases r with ⟨r,_ | _⟩
    · apply List.mem_append_left
      change r ∈ s.tree.down y at h
      simpa only [source_compact] using h
    · apply List.mem_append_left
      change r ∈ s.tree.up y at h
      simpa only [source_compact] using h
  have mapLoop {y : s.tree.Node} (hy : y ∈ s.tree.retained drop)
      {r : OrientedRole} (h : r.1 ∈ s.tree.loops y) : r.1 ∈ t.tree.loops (compact hd hy) :=
    List.mem_append_left _ (merge_index_label hd hk (siblingIndex_kept hd hk hy) h)
  have keptEdge {x y : s.tree.Node} {r : OrientedRole} (hx : x ∈ s.tree.retained drop)
      (hy : y ∈ s.tree.retained drop) (he : s.tree.Edge r x y) :
      t.tree.Edge r (compact hd hx) (compact hd hy) := by
    rcases he with ⟨rfl,h⟩ | ⟨ha,h⟩ | ⟨ha,h⟩
    · exact .inl ⟨rfl,mapLoop hx h⟩
    · exact .inr (.inl ⟨child hx hy ha,mapDown hy h⟩)
    · exact .inr (.inr ⟨child hy hx ha,mapDown hx h⟩)
  refine {
    redirect := siblingIndex hd hk
    root := siblingIndex_root hd hk
    center := fun x hx => ⟨compact hd hx,siblingIndex_kept hd hk hx⟩
    injectiveOnSurvivors := siblingIndex_inj_retained hd hk
    parent := siblingIndex_parent hd hk
    edge := ?_
    label := fun hy _ hc => merge_index_label hd hk hy hc
    distinct := ?_ }
  · intro x x' hx hm r y he
    have eq : compact hd hx = x' := Option.some.inj ((siblingIndex_kept hd hk hx).symm.trans hm)
    subst x'
    rcases retained_neighbor hx he with hy | hy
    · exact ⟨compact hd hy,siblingIndex_kept hd hk hy,keptEdge hx hy he⟩
    · subst y
      refine ⟨compact hd hk,siblingIndex_drop hd hk,?_⟩
      have hc := drop_is_child hx he
      have hdwn := (edge_child_iff hc).mp he
      rcases shape with near | far
      · have eq : compact hd hx = compact hd hk := by
          apply source_inj hd
          rw [source_compact,source_compact]
          exact hc.2.symm.trans near.2
        rw [eq]
        apply (edge_loop_iff t.tree r _).mpr
        have hr : r.1 ∈ s.tree.down drop ++ s.tree.up drop := by
          rcases r with ⟨r,_ | _⟩
          · exact List.mem_append_left _ hdwn
          · exact List.mem_append_right _ hdwn
        apply (mem_extra_when _).mpr
        exact .inr ⟨⟨source_compact hd hk,near.2⟩,hr⟩
      · have hc' : s.tree.Child keep x := hc.2 ▸ far
        have hneq : x ≠ keep := fun e => Nat.lt_irrefl _ (e ▸ child_lt hc')
        have label : t.tree.Down (converse r) (compact hd hx) := by
          have gate : source hd (compact hd hx) = s.tree.parent drop ∧
              source hd (compact hd hx) ≠ keep := ⟨(source_compact hd hx).trans hc.2.symm,
                fun e => hneq ((source_compact hd hx).symm.trans e)⟩
          rcases r with ⟨r,_ | _⟩
          · exact (mem_extra_when _).mpr (.inr ⟨gate,hdwn⟩)
          · exact (mem_extra_when _).mpr (.inr ⟨gate,hdwn⟩)
        exact .inr (.inr ⟨child hk hx hc',label⟩)
  · intro y z y' z' hy hz hdif h
    refine ⟨siblingIndex_separates hd hk allowed hy hz hdif h,?_⟩
    have preserves {a c : s.tree.Node} {a' c' : t.tree.Node}
        (ha : siblingIndex hd hk a = some a') (hc : siblingIndex hd hk c = some c')
        (hm : (a,c) ∈ s.tree.unequal ∨ (a,c) ∈ s.extraUnequal) :
        (a',c') ∈ t.tree.unequal ∨ (a',c') ∈ t.extraUnequal := by
      have moved := transportedPair_mem hd hk ha hc (List.mem_append.mpr hm)
      cases h : compactSiblings hd a' c' with
      | true => exact .inl (List.mem_filter.mpr ⟨moved,h⟩)
      | false => exact .inr (List.mem_filter.mpr ⟨moved,by simp [h]⟩)
    exact h.elim (fun h => .inl (preserves hy hz h)) (fun h => .inr (preserves hz hy h))

private theorem mergeLocalPair_witnessMap {s : ConstrainedTree} {keep drop : s.tree.Node}
    (hn : keep ≠ drop)
    (hg : s.tree.SiblingPair (keep,drop) ∨ (drop ≠ 0 ∧ s.tree.AncestorMergeShape keep drop) ∨
      (keep ≠ 0 ∧ s.tree.AncestorMergeShape drop keep))
    (allowed : ¬ s.RecordedDistinct keep drop) :
    ∃ d, Nonempty (MergeWitnessMap s (mergeLocalPair s keep drop hn hg) d) := by
  by_cases hs : s.tree.SiblingPair (keep,drop)
  · rw [mergeLocalPair,dite_eq_left hs]
    exact ⟨drop,⟨siblingWitnessMap s keep drop hs hn allowed⟩⟩
  · rw [mergeLocalPair,dite_eq_right hs]
    by_cases ha : drop ≠ 0 ∧ s.tree.AncestorMergeShape keep drop
    · rw [dite_eq_left ha]
      exact ⟨drop,⟨ancestorWitnessMap s keep drop ha.1 ha.2 allowed⟩⟩
    · rw [dite_eq_right ha]
      exact ⟨keep,⟨ancestorWitnessMap s drop keep _ _ (fun h => allowed h.symm)⟩⟩

private theorem MergeRequired.alternative_witnessMap (s : ConstrainedTree)
    (m : s.tree.MergeRequired) (q : {x // x ∈ m.constrainedPairs s}) :
    ∃ drop, Nonempty (MergeWitnessMap s (m.alternative s q) drop) := by
  have filtered := List.mem_filter.mp q.property
  have limits := m.pair_mem.mp filtered.1
  have extra := filtered.2
  simp only [Bool.and_eq_true,Bool.not_eq_true',contains_false] at extra
  unfold MergeRequired.alternative
  apply mergeLocalPair_witnessMap
  rintro ((h | h) | (h | h))
  · exact limits.2.2.2.1 h
  · exact extra.1 h
  · exact limits.2.2.2.2 h
  · exact extra.2 h

/-- Enumerate every admissible collision among the excess qualified
neighbors. Both sibling and ancestor pairs are handled, and each alternative
retains all redirected inequalities whose endpoints survive pruning. -/
def resolveMerge {rank : Rank} {p : Problem} (s : ConstrainedTree) (m : s.tree.MergeRequired) :
    ConstrainedTransition rank p s where
  branches := (m.constrainedPairs s).attach.map (m.alternative s)
  preserves := by
    rintro ⟨i,hm,env,he⟩
    obtain ⟨q,hq,heq⟩ := m.constrainedEqual he
    have hreal : ∃ e, (m.alternative s ⟨q,hq⟩).Realizes i e := by
      unfold MergeRequired.alternative
      apply mergeLocalPair_realizes he heq
    obtain ⟨env',hnext⟩ := hreal
    exact ⟨m.alternative s ⟨q,hq⟩,List.mem_map_of_mem (List.mem_attach ..),i,hm,env',hnext⟩
  within := by
    intro hw t ht
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
    unfold MergeRequired.alternative
    apply mergeLocalPair_within hw
  root := by
    intro hw t ht
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
    unfold MergeRequired.alternative
    apply mergeLocalPair_root hw
  protects := by
    intro t ht
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨d,hm⟩ := m.alternative_witnessMap s q
    exact ⟨some d,hm⟩

def ConstrainedTree.reblock (s : ConstrainedTree) : ConstrainedTree :=
  ⟨s.tree.reblock,s.extraUnequal⟩

theorem ConstrainedTree.reblock_sat_iff (s : ConstrainedTree) (p : Problem) :
    s.reblock.Sat p ↔ s.Sat p :=
  ⟨fun ⟨i,hm,e,h,hx⟩ => ⟨i,hm,e,⟨h.labels,h.edges,h.guards,h.unequal⟩,hx⟩,
   fun ⟨i,hm,e,h,hx⟩ => ⟨i,hm,e,⟨h.labels,h.edges,h.guards,h.unequal⟩,hx⟩⟩

def ConstrainedTransition.beforeReblock {rank : Rank} {p : Problem} {s : ConstrainedTree}
    (t : ConstrainedTransition rank p s.reblock) : ConstrainedTransition rank p s where
  branches := t.branches
  preserves := fun h => t.preserves ((s.reblock_sat_iff p).mpr h)
  within := fun h => t.within (reblock_within h)
  root := t.root
  protects := by
    intro next hnext
    obtain ⟨drop,⟨m⟩⟩ := t.protects next hnext
    have keeps (x : s.tree.Node) : KeepsVertex s.tree drop x ↔ KeepsVertex s.reblock.tree drop x := by
      cases drop with
      | none => exact Iff.rfl
      | some d =>
        exact mem_retained.trans ((and_congr Iff.rfl (not_congr same_anc_reblock.symm)).trans
          (mem_retained (b := s.reblock.tree) (drop := d) (x := x)).symm)
    exact ⟨drop,⟨{
      redirect := m.redirect
      root := m.root
      center := fun x h => m.center x ((keeps x).mp h)
      injectiveOnSurvivors := fun hx hy => m.injectiveOnSurvivors ((keeps _).mp hx) ((keeps _).mp hy)
      parent := fun hc hy =>
        let h := m.parent hc ((keeps _).mp hy)
        ⟨(keeps _).mpr h.1,h.2⟩
      edge := fun h hm => m.edge ((keeps _).mp h) hm
      label := m.label
      distinct := m.distinct }⟩⟩

structure SearchState (rank : Rank) (p : Problem) where
  branch : ConstrainedTree
  within : branch.tree.Within rank p
  root : p.root ∈ branch.tree.labels 0

def SearchState.initial (rank : Rank) (p : Problem) : SearchState rank p :=
  ⟨⟨BlockedBranch.initial p,[]⟩,initial_within rank p,by simp [BlockedBranch.initial]⟩

def SearchState.follow {rank : Rank} {p : Problem} (s : SearchState rank p)
    (t : ConstrainedTransition rank p s.branch) (next : ConstrainedTree)
    (hn : next ∈ t.branches) : SearchState rank p :=
  ⟨next,t.within s.within next hn,t.root s.root next hn⟩

def closeExtra {rank : Rank} {p : Problem} {s : ConstrainedTree}
    (h : ∃ q ∈ s.extraUnequal, q.1 = q.2) : ConstrainedTransition rank p s where
  branches := []
  preserves := by
    rintro ⟨i,hm,e,hr,hx⟩
    obtain ⟨⟨a,c⟩,h,he⟩ := h
    exact (hx a c h (congrArg e he)).elim
  within := by simp
  root := by simp
  protects := by simp

inductive StepResult {rank : Rank} {p : Problem} (s : SearchState rank p) where
  | expand (t : ConstrainedTransition rank p s.branch)
  | terminal (clashFree : s.branch.tree.reblock.BlockedClashFree p)
      (saturated : s.branch.tree.reblock.BlockedSaturated rank p)

def inspectSRIQ {rank : Rank} {p : Problem} (hs : p.isSRIQ rank = true)
    (s : SearchState rank p) : StepResult s :=
  if h : ∃ q ∈ s.branch.extraUnequal, q.1 = q.2 then .expand (closeExtra h)
  else
    match sweep (p.sriqInput hs) s.branch.tree s.within s.root with
    | .step t => .expand (t.lift s.branch.extraUnequal).beforeReblock
    | .merge m => .expand (resolveMerge s.branch.reblock m).beforeReblock
    | .saturated hc h => .terminal hc h

/-- Select one full blocked tableau step. The state carries the finite
alphabet and root invariants, plus general inequalities learned by merges. -/
def sriqStep {rank : Rank} {p : Problem} (hs : p.isSRIQ rank = true)
    (s : SearchState rank p) : Option (ConstrainedTransition rank p s.branch) :=
  match inspectSRIQ hs s with
  | .expand t => some t
  | .terminal _ _ => none

theorem sriqStep_fair {rank : Rank} {p : Problem} {hs : p.isSRIQ rank = true}
    {s : SearchState rank p} (h : sriqStep hs s = none) :
    s.branch.tree.reblock.BlockedClashFree p ∧ s.branch.tree.reblock.BlockedSaturated rank p := by
  unfold sriqStep at h
  split at h
  · contradiction
  · exact ⟨‹_›,‹_›⟩

/-- A closed search tree is a finite proof that every alternative fails. -/
inductive ConstrainedRefutation (rank : Rank) (p : Problem) : ConstrainedTree → Prop where
  | step {s} (t : ConstrainedTransition rank p s) :
      (∀ next ∈ t.branches, ConstrainedRefutation rank p next) → ConstrainedRefutation rank p s

/-- Follow a submitted branch-index sequence and validate the terminal leaf.
The sequence is a certificate of a specific derivation. -/
def checkOpenTrace {rank : Rank} {p : Problem} (hs : p.isSRIQ rank = true)
    (s : SearchState rank p) : List Nat → Bool
  | [] => (sriqStep hs s).isNone
  | index :: rest =>
    match sriqStep hs s with
    | none => false
    | some t => match t.branches.attach[index]? with
      | none => false
      | some next => checkOpenTrace hs (s.follow t next.val next.property) rest

def enqueue {rank : Rank} {p : Problem} (state : SearchState rank p)
    (t : ConstrainedTransition rank p state.branch) : List (SearchState rank p) :=
  t.branches.attach.map fun next => state.follow t next.val next.property

/-- Validate a pre-order proof of closure. An entry records the exact
number of children of one expansion. The stack must be empty once the
certificate has been consumed. -/
def checkClosedTrace {rank : Rank} {p : Problem} (hs : p.isSRIQ rank = true)
    (pending : List (SearchState rank p)) : List Nat → Bool
  | [] => pending.isEmpty
  | count :: rest => match pending with
    | [] => false
    | state :: queue =>
      match sriqStep hs state with
      | none => false
      | some t => (count == t.branches.length) &&
          checkClosedTrace hs (enqueue state t ++ queue) rest

def collisionRole : OrientedRole := ("urn:sabrina:termination:cardinality",false)

def collisionRoot : Concept := .conj (.min 2 collisionRole .top) (.max 1 collisionRole .top)

def collisionProblem : Problem := { root := collisionRoot }

def collisionSourceProblem : Problem := {tbox := [⟨.top,collisionRoot⟩]}

def collisionSource : Ontology := collisionSourceProblem.toOntology.reverse

/-- Number of new children needed for a single application of a generator. -/
def generationArity : Concept → Nat
  | .some .. => 1
  | .min n .. => n
  | _ => 0

def childSlots (p : Problem) : List (Concept × Nat) :=
  (clos p).flatMap fun c => (List.range (generationArity c)).map (c, ·)

def maxDegree (p : Problem) : Nat := ((clos p).map generationArity).sum

def children (b : BlockedBranch) (x : b.Node) : List b.Node :=
  (List.finRange (b.size+1)).filter (fun y => decide (b.Child x y))

/-- The relation used by the total recursion once accessibility of a
reachable search state has been established. -/
inductive SearchFollows {rank : Rank} {p : Problem} (hs : p.isSRIQ rank = true) :
    SearchState rank p → SearchState rank p → Prop where
  | child {s} {t : ConstrainedTransition rank p s.branch} (ht : sriqStep hs s = some t)
      {next : ConstrainedTree} (hn : next ∈ t.branches) :
      SearchFollows hs (s.follow t next hn) s

/-- Track an original vertex through actual search steps for as long as it
survives. A discarded vertex does not become a new ancestor in its lineage. -/
inductive VertexLineage {rank : Rank} {p : Problem} (hs : p.isSRIQ rank = true) :
    (s : SearchState rank p) → s.branch.tree.Node →
      (t : SearchState rank p) → t.branch.tree.Node → Prop where
  | start (s : SearchState rank p) (x : s.branch.tree.Node) : VertexLineage hs s x s x
  | follow {origin s t : SearchState rank p} {x : origin.branch.tree.Node}
      {y : s.branch.tree.Node} {z : t.branch.tree.Node} {drop : Option s.branch.tree.Node}
      (lineage : VertexLineage hs origin x s y) (step : SearchFollows hs t s)
      (map : WitnessMap s.branch t.branch drop) (survives : KeepsVertex s.branch.tree drop y)
      (image : map.redirect y = some z) : VertexLineage hs origin x t z

/-- A traversal certificate accounts for every child of each visited state.
`none` records an open terminal and `some n` records an expansion of arity
`n`, with zero recording a closed leaf. -/
def checkAccessibilityTrace {rank : Rank} {p : Problem} (hs : p.isSRIQ rank = true)
    (pending : List (SearchState rank p)) : List (Option Nat) → Bool
  | [] => pending.isEmpty
  | visit :: rest => match pending with
    | [] => false
    | state :: queue =>
      match sriqStep hs state with
      | none => visit.isNone && checkAccessibilityTrace hs queue rest
      | some t => (visit == some t.branches.length) &&
          checkAccessibilityTrace hs (enqueue state t ++ queue) rest

structure OpenBranch (rank : Rank) (p : Problem) where
  tree : BlockedBranch
  clashFree : tree.BlockedClashFree p
  saturated : tree.BlockedSaturated rank p

inductive SearchVerdict {rank : Rank} {p : Problem} (s : SearchState rank p) where
  | sat (leaf : OpenBranch rank p)
  | unsat (refutation : ConstrainedRefutation rank p s.branch)

inductive Alternatives {rank : Rank} {p : Problem} (next : List ConstrainedTree) where
  | sat (leaf : OpenBranch rank p)
  | closed (proof : ∀ s ∈ next, ConstrainedRefutation rank p s)

private def checkAlternatives {rank : Rank} {p : Problem} {s : SearchState rank p}
    (t : ConstrainedTransition rank p s.branch)
    (visit : ∀ next (h : next ∈ t.branches), SearchVerdict (s.follow t next h))
    (children : List ConstrainedTree) (known : children ⊆ t.branches) :
    Alternatives (rank := rank) (p := p) children :=
  match children with
  | [] => .closed (by simp)
  | a :: rest =>
    match visit a (known (List.mem_cons_self ..)) with
    | .sat leaf => .sat leaf
    | .unsat ha =>
      match checkAlternatives t visit rest (fun _ h => known (List.mem_cons_of_mem _ h)) with
      | .sat leaf => .sat leaf
      | .closed hr => .closed (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hr x hx)

/-- Fuel-free recursion for accessible search states. Establishing
accessibility for every admitted initial state remains a separate obligation. -/
def decideAccessible {rank : Rank} {p : Problem} (hs : p.isSRIQ rank = true)
    {s : SearchState rank p} (acc : Acc (SearchFollows hs) s) : SearchVerdict s := by
  let A := {state : SearchState rank p // Acc (SearchFollows hs) state}
  let less : A → A → Prop := InvImage (SearchFollows hs) Subtype.val
  let wf : WellFounded less := ⟨fun a => InvImage.accessible Subtype.val a.property⟩
  let run (state : A) (visit : ∀ next, less next state → SearchVerdict next.val) :
      SearchVerdict state.val :=
    match h : sriqStep hs state.val with
    | none =>
      let complete := sriqStep_fair h
      .sat ⟨state.val.branch.tree.reblock,complete.1,complete.2⟩
    | some t =>
      match checkAlternatives t
        (fun next hn =>
          let smaller := SearchFollows.child h hn
          visit ⟨state.val.follow t next hn,state.property.inv smaller⟩ smaller)
        t.branches (fun _ h => h) with
      | .sat leaf => .sat leaf
      | .closed proof => .unsat (.step t proof)
  exact wf.fix run ⟨s,acc⟩

private def grandparentFixtureProblem : Problem :=
  { tbox := [⟨.top,.max 2 collisionRole .top⟩] }

private def grandparentFixture : ConstrainedTree :=
  let initial : ConstrainedTree := ⟨BlockedBranch.initial grandparentFixtureProblem,[]⟩
  let center := initial.appendFresh 0 (converse collisionRole) .top 1
  let family := center.appendFresh 1 collisionRole .top 2
  ⟨family.tree.addLabel 1 (.max 2 collisionRole .top), family.extraUnequal⟩

private def grandparentObligation : grandparentFixture.tree.MergeRequired where
  node := 1
  role := collisionRole
  filler := .top
  limit := 2
  active := active_iff.mp (by decide +kernel)
  label := by decide +kernel
  over := by decide +kernel

def grandparentAlternatives : List ConstrainedTree :=
  (resolveMerge (rank := fun _ => 0) (p := grandparentFixtureProblem)
    grandparentFixture grandparentObligation).branches

/-! ### Step classification for well-founded termination -/

/-- Whether a generating concept already has a protected witness group at `x`.
Non-generating concepts are vacuously satisfied. -/
def GenProtected (s : ConstrainedTree) (x : s.tree.Node) : Concept → Prop
  | .some r c => s.ProtectedWitnesses x r c 1
  | .min n r c => s.ProtectedWitnesses x r c n
  | _ => True

/-- Geometric and monotonic progress classification of every branch emitted by
`sriqStep`. Each transition either enriches a surviving node in place, prunes
a non-root subtree by merging, or installs a protected witness group on an
unblocked node of bounded depth. -/
inductive StrictStep (rank : Rank) (p : Problem) (s t : ConstrainedTree) : Prop where
  | enrich (f : s.tree.Node → t.tree.Node)
      (hinj : ∀ a c, f a = f c → a = c)
      (hsurj : ∀ y, ∃ x, f x = y)
      (hdepth : ∀ z, t.tree.depth (f z) = s.tree.depth z)
      (hlabels : ∀ z, s.tree.labels z ⊆ t.tree.labels (f z))
      (hguards : ∀ z, s.tree.guardLabels z ⊆ t.tree.guardLabels (f z))
      (hdown : ∀ z, s.tree.down z ⊆ t.tree.down (f z))
      (hup : ∀ z, s.tree.up z ⊆ t.tree.up (f z))
      (hloops : ∀ z, s.tree.loops z ⊆ t.tree.loops (f z))
      (hprot : ∀ z r c n, s.ProtectedWitnesses z r c n → t.ProtectedWitnesses (f z) r c n)
      (hnew : ∃ z,
        (∃ c ∈ clos p, c ∉ s.tree.labels z ∧ c ∈ t.tree.labels (f z)) ∨
        (∃ g ∈ guards rank p, g ∉ s.tree.guardLabels z ∧ g ∈ t.tree.guardLabels (f z)) ∨
        (∃ r ∈ roleNames p,
          (r ∉ s.tree.down z ∧ r ∈ t.tree.down (f z)) ∨
          (r ∉ s.tree.up z ∧ r ∈ t.tree.up (f z)) ∨
          (r ∉ s.tree.loops z ∧ r ∈ t.tree.loops (f z))))
  | merge (drop : s.tree.Node) (hd : drop ≠ 0) (f : t.tree.Node → s.tree.Node)
      (hinj : ∀ x y, f x = f y → x = y)
      (hmem : ∀ y, f y ∈ s.tree.retained drop)
      (hsurj : ∀ x, x ∈ s.tree.retained drop → ∃ y, f y = x)
      (hdepth : ∀ y, t.tree.depth y = s.tree.depth (f y))
      (hlabels : ∀ y, s.tree.labels (f y) ⊆ t.tree.labels y)
      (hguards : ∀ y, s.tree.guardLabels (f y) ⊆ t.tree.guardLabels y)
      (hdown : ∀ y, s.tree.down (f y) ⊆ t.tree.down y)
      (hup : ∀ y, s.tree.up (f y) ⊆ t.tree.up y)
      (hloops : ∀ y, s.tree.loops (f y) ⊆ t.tree.loops y)
      (hprot : ∀ y r c n, s.ProtectedWitnesses (f y) r c n → t.ProtectedWitnesses y r c n)
  | generate (x : s.tree.Node) (hxDepth : s.tree.depth x ≤ maxDepth rank p)
      (gen : Concept) (hgenClos : gen ∈ clos p)
      (f : s.tree.Node → t.tree.Node)
      (hinj : ∀ a c, f a = f c → a = c)
      (hdepthOld : ∀ z, t.tree.depth (f z) = s.tree.depth z)
      (hdepthNew : ∀ y : t.tree.Node, (∀ z, f z ≠ y) → t.tree.depth y = s.tree.depth x + 1)
      (hlabels : ∀ z, s.tree.labels z ⊆ t.tree.labels (f z))
      (hguards : ∀ z, s.tree.guardLabels z ⊆ t.tree.guardLabels (f z))
      (hdown : ∀ z, s.tree.down z ⊆ t.tree.down (f z))
      (hup : ∀ z, s.tree.up z ⊆ t.tree.up (f z))
      (hloops : ∀ z, s.tree.loops z ⊆ t.tree.loops (f z))
      (hprot : ∀ z r c n, s.ProtectedWitnesses z r c n → t.ProtectedWitnesses (f z) r c n)
      (hnotBefore : ¬ GenProtected s x gen)
      (hprotAfter : GenProtected t (f x) gen)

def StrictTransition {rank : Rank} {p : Problem} {b : BlockedBranch}
    (t : BlockedTransition rank p b) : Prop :=
  ∀ (xs : List (b.Node × b.Node)) (next : ConstrainedTree),
    next ∈ (t.lift xs).branches → StrictStep rank p ⟨b, xs⟩ next

def Inspection.StepProp {rank : Rank} {p : Problem} {b : BlockedBranch} {done : Prop}
    (P : BlockedTransition rank p b → Prop) (i : Inspection rank p b done) : Prop :=
  ∀ t, i = .step t → P t

theorem Inspection.StepProp.satisfied {rank : Rank} {p : Problem} {b : BlockedBranch}
    {done : Prop} {P : BlockedTransition rank p b → Prop} (h : done) :
    (Inspection.satisfied (rank := rank) (p := p) (b := b) h).StepProp P := by
  intro _ heq; cases heq

theorem Inspection.StepProp.merge {rank : Rank} {p : Problem} {b : BlockedBranch}
    {done : Prop} {P : BlockedTransition rank p b → Prop} (m : b.MergeRequired) :
    (Inspection.merge (rank := rank) (p := p) (b := b) (done := done) m).StepProp P := by
  intro _ heq; cases heq

theorem Inspection.StepProp.map {rank : Rank} {p : Problem} {b : BlockedBranch}
    {P Q : Prop} {Pred : BlockedTransition rank p b → Prop} {f : P → Q}
    {i : Inspection rank p b P} (hi : i.StepProp Pred) : (i.map f).StepProp Pred := by
  intro t ht
  cases i with
  | satisfied _ => cases ht
  | merge _ => cases ht
  | step t' =>
    cases ht
    exact hi t rfl

end BlockedBranch
end Sabrina.OWL2.SROIQD.Termination
