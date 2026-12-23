import Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Measures
import Proofs.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Rules

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Measures`. -/

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedBranch

variable {b : BlockedBranch}

theorem WitnessMap.protected {s t : ConstrainedTree} {drop : Option s.tree.Node}
    (m : WitnessMap s t drop) {x : s.tree.Node} {x' : t.tree.Node}
    (hx : KeepsVertex s.tree drop x) (hmap : m.redirect x = some x')
    {r : OrientedRole} {c : Concept} {n : Nat} (hw : s.ProtectedWitnesses x r c n) :
    t.ProtectedWitnesses x' r c n := by
  obtain ⟨ys,hlen,hnd,hd,hne⟩ := hw
  let f := fun y => (m.redirect y).getD 0
  have lift (y : s.tree.Node) (hy : y ∈ ys) :
      m.redirect y = some (f y) ∧ t.tree.Edge r x' (f y) ∧ c ∈ t.tree.labels (f y) := by
    obtain ⟨y',h',he⟩ := m.edge hx hmap r y (hne y hy).1
    have eq : f y = y' := by simp [f,h']
    exact ⟨eq.symm ▸ h',eq.symm ▸ he,eq.symm ▸ m.label h' c (hne y hy).2⟩
  have apart : ys.Pairwise (fun y z => f y ≠ f z ∧ t.RecordedDistinct (f y) (f z)) := by
    apply (hnd.and hd).imp_of_mem
    intro y z hy hz h
    exact m.distinct (lift y hy).1 (lift z hz).1 h.1 h.2
  refine ⟨ys.map f,by simp [hlen], List.pairwise_map.mpr (apart.imp (fun h => h.1)),
    List.pairwise_map.mpr (apart.imp (fun h => h.2)),?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  exact (lift z hz).2

private theorem depth_child {x y : b.Node} (h : b.Child x y) :
    b.depth y = b.depth x + 1 := by
  unfold depth
  rw [ancestors]
  simp [h.1,h.2]

/-- Renumbering preserves the depth of each surviving vertex. Redirecting the
discarded vertex to its merge representative is separate from this claim. -/
theorem WitnessMap.depth_eq {s t : ConstrainedTree} {drop : Option s.tree.Node}
    (m : WitnessMap s t drop) {x : s.tree.Node} {y : t.tree.Node}
    (hx : KeepsVertex s.tree drop x) (hm : m.redirect x = some y) :
    t.tree.depth y = s.tree.depth x := by
  by_cases hz : x = 0
  · subst x
    have hy := Option.some.inj (m.root.symm.trans hm)
    subst y
    simp [depth,ancestors]
  · have child : s.tree.Child (s.tree.parent x) x := ⟨hz,rfl⟩
    obtain ⟨hp,hchild⟩ := m.parent child hx
    obtain ⟨q,hq⟩ := m.center _ hp
    rw [depth_child (hchild hq hm),depth_child child,m.depth_eq hp hq]
termination_by x.val
decreasing_by exact s.tree.parent_lt x hz

theorem SearchState.initial_sat_iff (rank : Rank) (p : Problem) :
    (SearchState.initial rank p).branch.Sat p ↔ p.Sat := by
  rw [← BlockedBranch.initial_sat_iff p]
  constructor
  · rintro ⟨i,hm,e,h,_⟩
    exact ⟨i,hm,e,h⟩
  · rintro ⟨i,hm,e,h⟩
    exact ⟨i,hm,e,h,fun _ _ hnil => (List.not_mem_nil hnil).elim⟩

theorem sriqStep_open_sound {rank : Rank} {p : Problem} {hs : p.isSRIQ rank = true}
    {s : SearchState rank p} (h : sriqStep hs s = none) : p.Sat :=
  let hw := sriqStep_fair h
  sriq_blocked_saturated_sat hs hw.1 hw.2

theorem ConstrainedRefutation.sound {rank : Rank} {p : Problem} {s : ConstrainedTree}
    (h : ConstrainedRefutation rank p s) : ¬ s.Sat p := by
  induction h with
  | step t _ ih =>
    intro hs
    obtain ⟨next,hn,h⟩ := t.preserves hs
    exact ih next hn h

theorem openTrace_sound {rank : Rank} {p : Problem} {hs : p.isSRIQ rank = true}
    {s : SearchState rank p} {trace : List Nat} (hc : checkOpenTrace hs s trace = true) :
    p.Sat := by
  induction trace generalizing s with
  | nil => exact sriqStep_open_sound (Option.isNone_iff_eq_none.mp hc)
  | cons index tail ih =>
    simp only [checkOpenTrace] at hc
    split at hc
    · contradiction
    · split at hc
      · contradiction
      · exact ih hc

theorem closedTrace_refutes {rank : Rank} {p : Problem} {hs : p.isSRIQ rank = true}
    {queue : List (SearchState rank p)} {trace : List Nat}
    (hc : checkClosedTrace hs queue trace = true) :
    ∀ state ∈ queue, ConstrainedRefutation rank p state.branch := by
  induction trace generalizing queue with
  | nil =>
    have e : queue = [] := List.isEmpty_iff.mp hc
    subst queue
    simp
  | cons count tail ih =>
    cases queue with
    | nil => contradiction
    | cons state queue =>
      simp only [checkClosedTrace] at hc
      split at hc
      · contradiction
      · rename_i t _
        have h := ih (Bool.and_eq_true_iff.mp hc).2
        intro x hx
        rcases List.mem_cons.mp hx with he | hx
        · subst x
          apply ConstrainedRefutation.step t
          intro next hn
          have hin : state.follow t next hn ∈ enqueue state t :=
            List.mem_map.mpr ⟨⟨next,hn⟩,List.mem_attach ..,rfl⟩
          exact h _ (List.mem_append_left _ hin)
        · exact h _ (List.mem_append_right _ hx)

theorem collisionFragment : collisionProblem.isSRIQ (fun _ => 0) = true := by decide

theorem infiniteChainFragment : infiniteChainRooted.isSRIQ (fun _ => 0) = true := by decide

theorem infiniteChain_via_search_trace : infiniteChainRooted.Sat := by
  apply openTrace_sound (hs := infiniteChainFragment) (s := SearchState.initial _ _)
    (trace := [1,1,0,1,1,0,0,1,1,0,1,1])
  decide +kernel

theorem collision_via_search_trace : ¬ collisionProblem.Sat := by
  let state := SearchState.initial (fun _ => 0) collisionProblem
  have checked : checkClosedTrace collisionFragment [state] [1,1,1,0] = true := by
    decide +kernel
  have closed := closedTrace_refutes checked state (List.mem_singleton_self _)
  exact fun h => closed.sound ((SearchState.initial_sat_iff _ _).mpr h)

theorem normalized_open_trace_sound {rank : Rank} {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} {hs : p.isSRIQ rank = true} {trace : List Nat}
    (hnorm : Normalize.normalizeWithDefs o = some (defs,p)) (hroot : p.root = .top)
    (h : checkOpenTrace hs (SearchState.initial rank p) trace = true) :
    Satisfiable datatypeMap o :=
  (Normalize.normalizeWithDefs_sat_iff hnorm).mpr
    ((satisfiable_iff_sat p hroot).mpr (openTrace_sound h))

theorem normalized_closed_trace_sound {rank : Rank} {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} {hs : p.isSRIQ rank = true} {trace : List Nat}
    (hnorm : Normalize.normalizeWithDefs o = some (defs,p)) (hroot : p.root = .top)
    (h : checkClosedTrace hs [SearchState.initial rank p] trace = true) :
    ¬ Satisfiable datatypeMap o := by
  intro ho
  have hp := (satisfiable_iff_sat p hroot).mp ((Normalize.normalizeWithDefs_sat_iff hnorm).mp ho)
  exact (closedTrace_refutes h _ (List.mem_singleton_self _)).sound
    ((SearchState.initial_sat_iff rank p).mpr hp)

private theorem collisionSourceFragment : collisionSourceProblem.isSRIQ (fun _ => 0) = true := by
  decide

theorem collision_source_via_search_trace : ¬ Satisfiable datatypeMap collisionSource := by
  let trace := [2,0,1,1,1,2,0,1,1,2,0,1,1,0]
  have hnorm : Normalize.normalizeWithDefs collisionSource = some ([],collisionSourceProblem) := rfl
  apply normalized_closed_trace_sound (hs := collisionSourceFragment) (trace := trace) hnorm rfl
  decide +kernel

private theorem slots_length (p : Problem) : (childSlots p).length = maxDegree p := by
  simp [childSlots,maxDegree,List.length_flatMap]

/-- The degree bound from the allocation slots. The hypothesis is an
injective allocation record assigning every live child one of its parent's
generation slots. This lemma does not derive that invariant from reachability. -/
theorem degree_le_of_slots (p : Problem) (x : b.Node) (slot : b.Node → Concept × Nat)
    (allowed : ∀ y ∈ b.children x, (slot y).1 ∈ clos p ∧ (slot y).2 < generationArity (slot y).1)
    (injective : ∀ y ∈ b.children x, ∀ z ∈ b.children x, slot y = slot z → y = z) :
    (b.children x).length ≤ maxDegree p := by
  have nd : (b.children x).Nodup := (List.nodup_finRange _).filter _
  have hm : ((b.children x).map slot).Nodup := by
    apply List.pairwise_map.mpr
    exact nd.imp_of_mem fun hy hz hneq heq => hneq (injective _ hy _ hz heq)
  have hle := hm.length_le_of_subset (l₂ := childSlots p) (by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hc,hn⟩ := allowed y hy
    exact List.mem_flatMap.mpr ⟨(slot y).1,hc,List.mem_map.mpr ⟨_,List.mem_range.mpr hn,rfl⟩⟩)
  simpa only [List.length_map,slots_length] using hle

theorem prune_size_decreases {drop : b.Node} (hd : drop ≠ 0) : b.pruneSize drop < b.size := by
  have sub : (b.retained drop).Sublist (List.finRange (b.size+1)) := List.filter_sublist
  have hlt : (b.retained drop).length < (List.finRange (b.size+1)).length := by
    have hle := sub.length_le
    by_cases he : (b.retained drop).length = (List.finRange (b.size+1)).length
    · have hmem := List.mem_finRange drop
      rw [← sub.eq_of_length he] at hmem
      exact ((mem_retained.mp hmem).1 rfl).elim
    · omega
  rw [List.length_finRange,←pruneLength hd] at hlt
  omega

/-- The actual selector supplies a witness map for every successor it emits.
The map works simultaneously for all protected cardinality groups at each
center that survives the transition. -/
theorem SearchFollows.witnessMap {rank : Rank} {p : Problem} {hs : p.isSRIQ rank = true}
    {next current : SearchState rank p} (h : SearchFollows hs next current) :
    ∃ drop, Nonempty (WitnessMap current.branch next.branch drop) := by
  cases h with
  | @child _ t _ branch hn => exact t.protects branch hn

theorem VertexLineage.protected {rank : Rank} {p : Problem} {hs : p.isSRIQ rank = true}
    {s t : SearchState rank p} {x : s.branch.tree.Node} {y : t.branch.tree.Node}
    (lineage : VertexLineage hs s x t y) {r : OrientedRole} {c : Concept} {n : Nat}
    (h : s.branch.ProtectedWitnesses x r c n) : t.branch.ProtectedWitnesses y r c n := by
  induction lineage with
  | start => exact h
  | follow _ _ map survives image ih => exact map.protected survives image (ih h)

theorem VertexLineage.depth_eq {rank : Rank} {p : Problem} {hs : p.isSRIQ rank = true}
    {s t : SearchState rank p} {x : s.branch.tree.Node} {y : t.branch.tree.Node}
    (lineage : VertexLineage hs s x t y) : t.branch.tree.depth y = s.branch.tree.depth x := by
  induction lineage with
  | start => rfl
  | follow _ _ map survives image ih => exact (map.depth_eq survives image).trans ih

theorem accessibilityTrace_sound {rank : Rank} {p : Problem} {hs : p.isSRIQ rank = true}
    {queue : List (SearchState rank p)} {trace : List (Option Nat)}
    (h : checkAccessibilityTrace hs queue trace = true) :
    ∀ state ∈ queue, Acc (SearchFollows hs) state := by
  induction trace generalizing queue with
  | nil =>
    have e : queue = [] := List.isEmpty_iff.mp h
    subst queue
    simp
  | cons visit tail ih =>
    cases queue with
    | nil => contradiction
    | cons state queue =>
      simp only [checkAccessibilityTrace] at h
      split at h
      · rename_i hstep
        intro s hmem
        rcases List.mem_cons.mp hmem with he | hmem
        · subst s
          refine ⟨state,?_⟩
          intro next hn
          cases hn with
          | child ho _ => rw [hstep] at ho; contradiction
        · exact ih (Bool.and_eq_true_iff.mp h).2 s hmem
      · rename_i t hstep
        have sub := ih (Bool.and_eq_true_iff.mp h).2
        intro s hmem
        rcases List.mem_cons.mp hmem with he | hmem
        · subst s
          refine ⟨state,?_⟩
          intro next hn
          cases hn with
          | child hother hk =>
            rw [hstep] at hother
            cases hother
            apply sub
            apply List.mem_append_left
            exact List.mem_map.mpr ⟨⟨_,hk⟩,List.mem_attach ..,rfl⟩
        · exact sub s (List.mem_append_right _ hmem)

theorem decideAccessible_sat_iff {rank : Rank} {p : Problem} {hs : p.isSRIQ rank = true}
    (a : Acc (SearchFollows hs) (SearchState.initial rank p)) :
    (∃ leaf, decideAccessible hs a = .sat leaf) ↔ p.Sat := by
  cases h : decideAccessible hs a with
  | sat leaf =>
    exact ⟨fun _ => sriq_blocked_saturated_sat hs leaf.clashFree leaf.saturated,fun _ => ⟨leaf,rfl⟩⟩
  | unsat ref =>
    exact ⟨by rintro ⟨_,h⟩; contradiction,
      fun hp => (ref.sound ((SearchState.initial_sat_iff rank p).mpr hp)).elim⟩

theorem decideAccessible_unsat_iff {rank : Rank} {p : Problem} {hs : p.isSRIQ rank = true}
    (a : Acc (SearchFollows hs) (SearchState.initial rank p)) :
    (∃ ref, decideAccessible hs a = .unsat ref) ↔ ¬ p.Sat := by
  cases h : decideAccessible hs a with
  | sat leaf =>
    exact ⟨by rintro ⟨_,h⟩; contradiction,
      fun h => (h (sriq_blocked_saturated_sat hs leaf.clashFree leaf.saturated)).elim⟩
  | unsat ref =>
    exact ⟨fun _ hp => ref.sound ((SearchState.initial_sat_iff rank p).mpr hp),fun _ => ⟨ref,rfl⟩⟩

theorem decideAccessible_ontology_iff {rank : Rank} {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} {hs : p.isSRIQ rank = true} (a : Acc (SearchFollows hs) (SearchState.initial rank p))
    (hnorm : Normalize.normalizeWithDefs o = some (defs,p)) (hroot : p.root = .top) :
    ((∃ leaf, decideAccessible hs a = .sat leaf) ↔ Satisfiable datatypeMap o) ∧
    ((∃ ref, decideAccessible hs a = .unsat ref) ↔ ¬ Satisfiable datatypeMap o) := by
  have spec := (Normalize.normalizeWithDefs_sat_iff hnorm).trans (satisfiable_iff_sat p hroot)
  exact ⟨(decideAccessible_sat_iff a).trans spec.symm,
    (decideAccessible_unsat_iff a).trans (not_congr spec.symm)⟩

theorem infiniteChainAccessible :
    Acc (SearchFollows infiniteChainFragment) (SearchState.initial (fun _ => 0) infiniteChainRooted) := by
  apply accessibilityTrace_sound (hs := infiniteChainFragment)
    (trace := [some 2,some 0,some 2,some 0,some 1,some 2,some 0,some 2,some 0,some 2,some 1,
      some 2,some 0,some 2,some 0,some 1,some 2,some 0,some 2,some 0,none,some 0])
    (queue := [SearchState.initial _ _]) _ _ (List.mem_singleton_self _)
  decide +kernel

theorem collisionAccessible :
    Acc (SearchFollows collisionFragment) (SearchState.initial (fun _ => 0) collisionProblem) := by
  apply accessibilityTrace_sound (hs := collisionFragment) (trace := [some 1,some 1,some 1,some 0])
    (queue := [SearchState.initial _ _]) _ _ (List.mem_singleton_self _)
  decide +kernel

theorem infiniteChain_accessible_verdict :
    ∃ leaf, decideAccessible infiniteChainFragment infiniteChainAccessible = .sat leaf :=
  (decideAccessible_sat_iff infiniteChainAccessible).mpr infiniteChain_via_search_trace

theorem collision_accessible_verdict :
    ∃ ref, decideAccessible collisionFragment collisionAccessible = .unsat ref :=
  (decideAccessible_unsat_iff collisionAccessible).mpr collision_via_search_trace

/-- Three qualifying neighbors are reduced to two by merging a child with
the original predecessor. The fresh sibling inequality becomes an explicit
inequality between that predecessor and the other child. -/
theorem grandparent_preserves_count_and_inequality :
    (!grandparentAlternatives.isEmpty && grandparentAlternatives.all (fun s =>
      s.tree.qualifiedCount 1 collisionRole .top == 2 && s.extraUnequal.contains (0,2))) = true := by
  decide +kernel

theorem Anc.depth_lt {a x : b.Node} (h : b.Anc a x) : b.depth a < b.depth x := by
  induction h with
  | parent hc =>
    rw [depth_child hc]
    omega
  | step _ hc ih =>
    rw [depth_child hc]
    omega

private theorem ancestors_unfold (b : BlockedBranch) (x : b.Node) :
    b.ancestors x = if x = 0 then [] else b.parent x :: b.ancestors (b.parent x) := by
  rw [ancestors]
  split <;> rfl

private theorem depth_eq_of_same_tree {b₁ b₂ : BlockedBranch}
    (hs : b₁.size = b₂.size)
    (hp : ∀ x : b₁.Node, (b₁.parent x).val = (b₂.parent ⟨x.val, hs ▸ x.isLt⟩).val)
    (x : b₁.Node) : b₁.depth x = b₂.depth ⟨x.val, hs ▸ x.isLt⟩ := by
  unfold depth
  rw [ancestors_unfold b₁, ancestors_unfold b₂]
  by_cases hx : x = 0
  · subst x
    have h0 : (⟨(0 : b₁.Node).val, hs ▸ (0 : b₁.Node).isLt⟩ : b₂.Node) = 0 := Fin.ext rfl
    rw [ite_eq_left rfl, ite_eq_left h0]
    rfl
  · have hx2 : (⟨x.val, hs ▸ x.isLt⟩ : b₂.Node) ≠ 0 := fun h =>
      hx (Fin.ext (by simpa using congrArg Fin.val h))
    rw [ite_eq_right hx, ite_eq_right hx2]
    simp only [List.length_cons]
    have heq : b₂.parent ⟨x.val, hs ▸ x.isLt⟩ =
        ⟨(b₁.parent x).val, hs ▸ (b₁.parent x).isLt⟩ := Fin.ext (hp x).symm
    rw [heq]
    exact congrArg Nat.succ (depth_eq_of_same_tree hs hp (b₁.parent x))
termination_by x.val
decreasing_by exact b₁.parent_lt x hx

private theorem reblock_depth (b : BlockedBranch) (x : b.Node) :
    b.reblock.depth x = b.depth x :=
  depth_eq_of_same_tree (b₁ := b.reblock) (b₂ := b) rfl (fun _ => rfl) x

private theorem retained_reblock_iff {drop x : b.Node} :
    x ∈ b.reblock.retained drop ↔ x ∈ b.retained drop :=
  mem_retained.trans ((and_congr Iff.rfl (not_congr same_anc_reblock)).trans mem_retained.symm)

private theorem StrictStep.ofReblock {rank : Rank} {p : Problem} {s t : ConstrainedTree}
    (h : StrictStep rank p s.reblock t) : StrictStep rank p s t := by
  cases h with
  | enrich f hinj hsurj hdepth hlabels hguards hdown hup hloops hprot hnew =>
    exact .enrich f hinj hsurj (fun z => (hdepth z).trans (reblock_depth s.tree z))
      hlabels hguards hdown hup hloops hprot hnew
  | merge drop hd f hinj hmem hsurj hdepth hlabels hguards hdown hup hloops hprot =>
    exact .merge drop hd f hinj (fun y => retained_reblock_iff.mp (hmem y))
      (fun x hx => hsurj x (retained_reblock_iff.mpr hx))
      (fun y => (hdepth y).trans (reblock_depth s.tree (f y)))
      hlabels hguards hdown hup hloops hprot
  | generate x hxDepth gen hgenClos f hinj hdepthOld hdepthNew hlabels hguards hdown hup hloops
      hprot hnotBefore hprotAfter =>
    exact .generate x (reblock_depth s.tree x ▸ hxDepth) gen hgenClos f hinj
      (fun z => (hdepthOld z).trans (reblock_depth s.tree z))
      (fun y hy => (hdepthNew y hy).trans (congrArg Nat.succ (reblock_depth s.tree x)))
      hlabels hguards hdown hup hloops hprot hnotBefore hprotAfter

private theorem Inspection.StepProp.thenCheck {rank : Rank} {p : Problem} {b : BlockedBranch}
    {P Q : Prop} {Pred : BlockedTransition rank p b → Prop}
    {first : Inspection rank p b P} {rest : P → Inspection rank p b Q}
    (h1 : first.StepProp Pred) (h2 : ∀ h, (rest h).StepProp Pred) :
    (first.thenCheck rest).StepProp Pred := by
  intro t ht
  cases first with
  | satisfied h => exact Inspection.StepProp.map (h2 h) t ht
  | step t' =>
    cases ht
    exact h1 t rfl
  | merge _ => cases ht

private theorem Inspection.StepProp.forAll {rank : Rank} {p : Problem} {b : BlockedBranch}
    {α : Type} {P : α → Prop} {Pred : BlockedTransition rank p b → Prop}
    {xs : List α} {f : ∀ a ∈ xs, Inspection rank p b (P a)}
    (hf : ∀ a (ha : a ∈ xs), (f a ha).StepProp Pred) :
    (Inspection.forAll xs f).StepProp Pred := by
  induction xs with
  | nil => exact Inspection.StepProp.satisfied _
  | cons a tail ih =>
    apply Inspection.StepProp.map
    apply Inspection.StepProp.thenCheck (hf a (List.mem_cons_self ..))
    intro _
    exact ih (fun z hz => hf z (List.mem_cons_of_mem _ hz))

private theorem Inspection.StepProp.forNodes {rank : Rank} {p : Problem} {b : BlockedBranch}
    {P : b.Node → Prop} {Pred : BlockedTransition rank p b → Prop}
    {f : ∀ x, Inspection rank p b (P x)} (hf : ∀ x, (f x).StepProp Pred) :
    (Inspection.forNodes f).StepProp Pred :=
  Inspection.StepProp.map (Inspection.StepProp.forAll fun x _ => hf x)

private theorem Inspection.StepProp.assuming {rank : Rank} {p : Problem} {b : BlockedBranch}
    {P Q : Prop} [Decidable P] {Pred : BlockedTransition rank p b → Prop}
    {f : P → Inspection rank p b Q} (hf : ∀ h, (f h).StepProp Pred) :
    (Inspection.assuming f).StepProp Pred := by
  unfold Inspection.assuming
  split
  · rename_i h
    exact Inspection.StepProp.map (hf h)
  · exact Inspection.StepProp.satisfied _

private theorem Inspection.StepProp.check {rank : Rank} {p : Problem} {b : BlockedBranch}
    {goal : Prop} [Decidable goal] {Pred : BlockedTransition rank p b → Prop}
    {expand : ¬ goal → BlockedTransition rank p b}
    (hf : ∀ h : ¬ goal, Pred (expand h)) :
    (Inspection.check goal expand).StepProp Pred := by
  unfold Inspection.check
  split
  · exact Inspection.StepProp.satisfied _
  · rename_i h
    intro t ht
    cases ht
    exact hf h

private theorem addLabel_strict {rank : Rank} {p : Problem} {x : b.Node} {c : Concept}
    (hc : c ∈ clos p) (hnot : c ∉ b.labels x) (xs : List (b.Node × b.Node)) :
    StrictStep rank p ⟨b, xs⟩ ⟨b.addLabel x c, xs⟩ := by
  let wm : WitnessMap ⟨b, xs⟩ ⟨b.addLabel x c, xs⟩ none :=
    extensionWitnessMap id (fun h => h) rfl (fun h => h) (fun h => h)
      (fun h => addLabel_mem.mpr (.inr h)) (fun h => h)
  refine .enrich id (fun _ _ h => h) (fun y => ⟨y, rfl⟩)
    (fun z => depth_eq_of_same_tree (b₁ := b.addLabel x c) (b₂ := b) rfl (fun _ => rfl) z)
    (fun z _ hd => addLabel_mem.mpr (.inr hd))
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun z r d n hp => wm.protected trivial rfl hp)
    ⟨x, .inl ⟨c, hc, hnot, addLabel_mem.mpr (.inl ⟨rfl, rfl⟩)⟩⟩

private theorem addGuard_strict {rank : Rank} {p : Problem} {x : b.Node} {g : Guard}
    (hg : g ∈ guards rank p) (hnot : g ∉ b.guardLabels x) (xs : List (b.Node × b.Node)) :
    StrictStep rank p ⟨b, xs⟩ ⟨b.addGuard x g, xs⟩ := by
  let wm : WitnessMap ⟨b, xs⟩ ⟨b.addGuard x g, xs⟩ none :=
    extensionWitnessMap id (fun h => h) rfl (fun h => h) (fun h => h) (fun h => h) (fun h => h)
  refine .enrich id (fun _ _ h => h) (fun y => ⟨y, rfl⟩)
    (fun z => depth_eq_of_same_tree (b₁ := b.addGuard x g) (b₂ := b) rfl (fun _ => rfl) z)
    (fun _ _ h => h)
    (fun z _ hk => addGuard_mem.mpr (.inr hk))
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun z r d n hp => wm.protected trivial rfl hp)
    ⟨x, .inr (.inl ⟨g, hg, hnot, addGuard_mem.mpr (.inl ⟨rfl, rfl⟩)⟩)⟩

private theorem addEdge_has_edge {r : OrientedRole} {x y : b.Node} (hloc : b.Local x y) :
    (b.addEdge r x y).Edge r x y := by
  rcases r with ⟨r, _ | _⟩
  · exact addNamedEdge_iff.mpr (.inr ⟨rfl, rfl, rfl, hloc⟩)
  · apply ((b.addEdge (r, true) x y).edge_converse (r, false) y x).mpr
    have hloc' : b.Local y x :=
      hloc.elim (fun h => .inl h.symm) (fun h => h.elim (fun h => .inr (.inr h)) (fun h => .inr (.inl h)))
    exact addNamedEdge_iff.mpr (.inr ⟨rfl, rfl, rfl, hloc'⟩)

private theorem addEdge_strict {rank : Rank} {p : Problem} {r : OrientedRole} {x y : b.Node}
    (hloc : b.Local x y) (hr : r.1 ∈ roleNames p) (hnot : ¬ b.Edge r x y)
    (xs : List (b.Node × b.Node)) :
    StrictStep rank p ⟨b, xs⟩ ⟨b.addEdge r x y, xs⟩ := by
  let wm : WitnessMap ⟨b, xs⟩ ⟨b.addEdge r x y, xs⟩ none :=
    extensionWitnessMap id (fun h => h) rfl (fun h => h) addEdge_retains (fun h => h) (fun h => h)
  have hsubDown : ∀ z, b.down z ⊆ (b.addEdge r x y).down z := by
    intro z s hs
    exact (mem_addWhere _).mpr (.inr hs)
  have hsubUp : ∀ z, b.up z ⊆ (b.addEdge r x y).up z := by
    intro z s hs
    exact (mem_addWhere _).mpr (.inr hs)
  have hsubLoops : ∀ z, b.loops z ⊆ (b.addEdge r x y).loops z := by
    intro z s hs
    exact (mem_addWhere _).mpr (.inr hs)
  have hadded : (b.addEdge r x y).Edge r x y := addEdge_has_edge hloc
  have hnew : ∃ z : b.Node,
      (∃ c ∈ clos p, c ∉ b.labels z ∧ c ∈ (b.addEdge r x y).labels z) ∨
      (∃ g ∈ guards rank p, g ∉ b.guardLabels z ∧ g ∈ (b.addEdge r x y).guardLabels z) ∨
      (∃ s ∈ roleNames p,
        (s ∉ b.down z ∧ s ∈ (b.addEdge r x y).down z) ∨
        (s ∉ b.up z ∧ s ∈ (b.addEdge r x y).up z) ∨
        (s ∉ b.loops z ∧ s ∈ (b.addEdge r x y).loops z)) := by
    rcases hloc with rfl | hxy | hyx
    · have hn : r.1 ∉ b.loops x := fun h => hnot ((edge_loop_iff b r x).mpr h)
      have ha : r.1 ∈ (b.addEdge r x x).loops x := (edge_loop_iff (b.addEdge r x x) r x).mp hadded
      exact ⟨x, .inr (.inr ⟨r.1, hr, .inr (.inr ⟨hn, ha⟩)⟩)⟩
    · have hn : ¬ b.Down r y := fun h => hnot ((edge_child_iff hxy).mpr h)
      have ha : (b.addEdge r x y).Down r y := (edge_child_iff (b := b.addEdge r x y) hxy).mp hadded
      rcases r with ⟨r, _ | _⟩
      · exact ⟨y, .inr (.inr ⟨r, hr, .inl ⟨hn, ha⟩⟩)⟩
      · exact ⟨y, .inr (.inr ⟨r, hr, .inr (.inl ⟨hn, ha⟩)⟩)⟩
    · have hnot' : ¬ b.Edge (converse r) y x := fun h => hnot ((b.edge_converse r x y).mp h)
      have hadded' : (b.addEdge r x y).Edge (converse r) y x :=
        ((b.addEdge r x y).edge_converse r x y).mpr hadded
      have hn : ¬ b.Down (converse r) x := fun h => hnot' ((edge_child_iff hyx).mpr h)
      have ha : (b.addEdge r x y).Down (converse r) x :=
        (edge_child_iff (b := b.addEdge r x y) hyx).mp hadded'
      rcases r with ⟨r, _ | _⟩
      · exact ⟨x, .inr (.inr ⟨r, hr, .inr (.inl ⟨hn, ha⟩)⟩)⟩
      · exact ⟨x, .inr (.inr ⟨r, hr, .inl ⟨hn, ha⟩⟩)⟩
  exact .enrich id (fun _ _ h => h) (fun z => ⟨z, rfl⟩)
    (fun z => depth_eq_of_same_tree (b₁ := b.addEdge r x y) (b₂ := b) rfl (fun _ => rfl) z)
    (fun _ _ h => h) (fun _ _ h => h) hsubDown hsubUp hsubLoops
    (fun z s d n hp => wm.protected trivial rfl hp) hnew

private theorem labelStep_strict {rank : Rank} {p : Problem} {x : b.Node} {c : Concept}
    {hc : b.Within rank p → c ∈ clos p} {derive} (hw : b.Within rank p) (hnot : c ∉ b.labels x) :
    StrictTransition (labelStep x c hc derive) := by
  intro xs next hn
  obtain rfl := List.mem_singleton.mp hn
  exact addLabel_strict (hc hw) hnot xs

private theorem guardStep_strict {rank : Rank} {p : Problem} {x : b.Node} {g : Guard}
    {hg : b.Within rank p → g ∈ guards rank p} {derive} (hw : b.Within rank p)
    (hnot : g ∉ b.guardLabels x) :
    StrictTransition (guardStep x g hg derive) := by
  intro xs next hn
  obtain rfl := List.mem_singleton.mp hn
  exact addGuard_strict (hg hw) hnot xs

private theorem splitStep_strict {rank : Rank} {p : Problem} {x : b.Node} {c d : Concept}
    {hc : b.Within rank p → c ∈ clos p} {hd : b.Within rank p → d ∈ clos p} {derive}
    (hw : b.Within rank p) (hnot : ¬ (c ∈ b.labels x ∨ d ∈ b.labels x)) :
    StrictTransition (splitStep x c d hc hd derive) := by
  intro xs next hn
  simp only [splitStep, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact addLabel_strict (hc hw) (fun h => hnot (.inl h)) xs
  · exact addLabel_strict (hd hw) (fun h => hnot (.inr h)) xs

private theorem edgeStep_strict {rank : Rank} {p : Problem} {r : OrientedRole} {x y : b.Node}
    {hr : b.Within rank p → r.1 ∈ roleNames p} {entails} (hw : b.Within rank p)
    (hloc : b.Local x y) (hnot : ¬ b.Edge r x y) :
    StrictTransition (edgeStep r x y hr entails) := by
  intro xs next hn
  obtain rfl := List.mem_singleton.mp hn
  exact addEdge_strict hloc (hr hw) hnot xs

private theorem generate_strict {rank : Rank} {p : Problem} {x : b.Node}
    {r : OrientedRole} {c gen : Concept} {n : Nat}
    {hc : b.Within rank p → c ∈ clos p} {hr : b.Within rank p → r.1 ∈ roleNames p} {ensure}
    (hxDepth : b.depth x ≤ maxDepth rank p) (hgenClos : gen ∈ clos p)
    (hnotBefore : ∀ xs, ¬ GenProtected ⟨b, xs⟩ x gen)
    (hprotAfter : ∀ xs, GenProtected (ConstrainedTree.appendFresh ⟨b, xs⟩ x r c n) (oldNode n x) gen) :
    StrictTransition (generate x r c n hc hr ensure) := by
  intro xs next hn
  obtain rfl := List.mem_singleton.mp hn
  let wm := appendFresh_map ⟨b, xs⟩ x r c n
  have hdepthOld : ∀ z : b.Node, (b.appendChildren n x r c).depth (oldNode n z) = b.depth z :=
    fun z => wm.depth_eq trivial rfl
  refine .generate x hxDepth gen hgenClos (oldNode n) (fun _ _ h => oldNode_inj h) hdepthOld ?_
    (fun z d hd => by simpa only [ConstrainedTree.appendFresh, appendChildren, onExtended_old] using hd)
    (fun z g hg => by simpa only [ConstrainedTree.appendFresh, appendChildren, onExtended_old] using hg)
    (fun z s hs => by simpa only [ConstrainedTree.appendFresh, appendChildren, onExtended_old] using hs)
    (fun z s hs => by simpa only [ConstrainedTree.appendFresh, appendChildren, onExtended_old] using hs)
    (fun z s hs => by simpa only [ConstrainedTree.appendFresh, appendChildren, onExtended_old] using hs)
    (fun z r' c' n' hp => wm.protected trivial rfl hp)
    (hnotBefore xs) (hprotAfter xs)
  intro y hy
  rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨w, rfl⟩
  · exact (hy z rfl).elim
  · have hch : (b.appendChildren n x r c).Child (oldNode n x) (b.newNode w) :=
      appendChild_new.mpr rfl
    change (b.appendChildren n x r c).depth (b.newNode w) = b.depth x + 1
    rw [depth_child hch, hdepthOld x]

private theorem compact_source {drop : b.Node} (hd : drop ≠ 0) (y : b.Pruned drop) :
    compact hd (source_mem hd y) = y :=
  source_inj hd (source_compact hd (source_mem hd y))

private theorem mergeWithSibling_strict {rank : Rank} {p : Problem} {s : ConstrainedTree}
    {keep drop : s.tree.Node} (shape : s.tree.SiblingPair (keep, drop)) (hn : keep ≠ drop)
    (allowed : ¬ s.RecordedDistinct keep drop) :
    StrictStep rank p s (mergeWithSibling s keep drop shape hn) := by
  let hd := shape.2.1
  let hk := retained_sibling shape.1 hd hn shape.2.2
  let wm := siblingWitnessMap s keep drop shape hn allowed
  have hmap (y : (mergeWithSibling s keep drop shape hn).tree.Node) :
      wm.redirect (source hd y) = some y := by
    change siblingIndex hd hk (source hd y) = some y
    rw [siblingIndex_kept hd hk (source_mem hd y), compact_source hd y]
    rfl
  exact .merge drop hd (source hd) (fun _ _ h => source_inj hd h) (source_mem hd)
    (fun x hx => ⟨compact hd hx, source_compact hd hx⟩)
    (fun y => wm.depth_eq (source_mem hd y) (hmap y))
    (fun y c hc => (copySiblings_mem hd).mpr (.inl hc))
    (fun y g hg => (copySiblings_mem hd).mpr (.inl hg))
    (fun y r hr => (copySiblings_mem hd).mpr (.inl hr))
    (fun y r hr => (copySiblings_mem hd).mpr (.inl hr))
    (fun y r hr => (copySiblings_mem hd).mpr (.inl hr))
    (fun y r c n hp => wm.protected (source_mem hd y) (hmap y) hp)

private theorem mergeAncestor_strict {rank : Rank} {p : Problem} {s : ConstrainedTree}
    {keep drop : s.tree.Node} (hd : drop ≠ 0) (shape : s.tree.AncestorMergeShape keep drop)
    (allowed : ¬ s.RecordedDistinct keep drop) :
    StrictStep rank p s (mergeAncestor s keep drop hd shape) := by
  let hk := ancestor_retained hd (mergeShape_anc hd shape)
  let wm := ancestorWitnessMap s keep drop hd shape allowed
  have hmap (y : (mergeAncestor s keep drop hd shape).tree.Node) :
      wm.redirect (source hd y) = some y := by
    change siblingIndex hd hk (source hd y) = some y
    rw [siblingIndex_kept hd hk (source_mem hd y), compact_source hd y]
    rfl
  exact .merge drop hd (source hd) (fun _ _ h => source_inj hd h) (source_mem hd)
    (fun x hx => ⟨compact hd hx, source_compact hd hx⟩)
    (fun y => wm.depth_eq (source_mem hd y) (hmap y))
    (fun y c hc => (copySiblings_mem hd).mpr (.inl hc))
    (fun y g hg => (copySiblings_mem hd).mpr (.inl hg))
    (fun y r hr => List.mem_append_left _ hr)
    (fun y r hr => List.mem_append_left _ hr)
    (fun y r hr => List.mem_append_left _ ((copySiblings_mem hd).mpr (.inl hr)))
    (fun y r c n hp => wm.protected (source_mem hd y) (hmap y) hp)

private theorem resolveMerge_strict {rank : Rank} {p : Problem} {s : ConstrainedTree}
    (m : s.tree.MergeRequired) {next : ConstrainedTree}
    (hn : next ∈ (resolveMerge (rank := rank) (p := p) s m).branches) :
    StrictStep rank p s next := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hn
  have filtered := List.mem_filter.mp q.property
  have limits := m.pair_mem.mp filtered.1
  have extra := filtered.2
  simp only [Bool.and_eq_true, Bool.not_eq_true', contains_false] at extra
  have allowed : ¬ s.RecordedDistinct q.val.1 q.val.2 := by
    rintro ((h | h) | (h | h))
    · exact limits.2.2.2.1 h
    · exact extra.1 h
    · exact limits.2.2.2.2 h
    · exact extra.2 h
  unfold MergeRequired.alternative mergeLocalPair
  split
  · exact mergeWithSibling_strict _ _ allowed
  · split
    · exact mergeAncestor_strict _ _ allowed
    · exact mergeAncestor_strict _ _ (fun h => allowed h.symm)

private theorem inspectLabels_strict {rank : Rank} {p : Problem} (hi : p.SRIQInput rank)
    (hw : b.Within rank p) :
    (inspectLabels (b := b) hi).StepProp StrictTransition := by
  unfold inspectLabels
  apply Inspection.StepProp.forNodes; intro x
  apply Inspection.StepProp.assuming; intro _
  apply Inspection.StepProp.forAll; intro c hc
  cases c with
  | conj a d =>
    dsimp [inspectLabel]
    apply Inspection.StepProp.thenCheck
    · exact Inspection.StepProp.check (fun hnot => by
        unfold expandConj; exact labelStep_strict hw hnot)
    · intro _
      exact Inspection.StepProp.check (fun hnot => by
        unfold expandConj; exact labelStep_strict hw hnot)
  | disj a d =>
    dsimp [inspectLabel, LabelLocal]
    exact Inspection.StepProp.check (fun hnot => by
      unfold expandDisj; exact splitStep_strict hw hnot)
  | all r d =>
    dsimp [inspectLabel, LabelLocal]
    exact Inspection.StepProp.check (fun hnot => by
      unfold startGuard; exact guardStep_strict hw hnot)
  | self r sign =>
    cases sign with
    | false => dsimp [inspectLabel]; exact Inspection.StepProp.satisfied _
    | true =>
      dsimp [inspectLabel, LabelLocal]
      exact Inspection.StepProp.check (fun hnot => by
        unfold expandSelf; exact edgeStep_strict hw (.inl rfl) hnot)
  | max n r d =>
    dsimp [inspectLabel]
    apply Inspection.StepProp.forNodes; intro y
    apply Inspection.StepProp.assuming; intro _
    exact Inspection.StepProp.check (fun hnot => by
      unfold expandMaxQual; exact splitStep_strict hw hnot)
  | _ => dsimp [inspectLabel]; exact Inspection.StepProp.satisfied _

private theorem inspectTBox_strict {rank : Rank} {p : Problem} (hw : b.Within rank p) :
    (inspectTBox (rank := rank) (p := p) (b := b)).StepProp StrictTransition := by
  unfold inspectTBox
  apply Inspection.StepProp.forAll; intro q hq
  apply Inspection.StepProp.forNodes; intro x
  apply Inspection.StepProp.assuming; intro _
  exact Inspection.StepProp.check (fun hnot => by
    unfold expandTBox; exact splitStep_strict hw hnot)

private theorem inspectRules_strict {rank : Rank} {p : Problem} (hw : b.Within rank p) :
    (inspectRules (rank := rank) (p := p) (b := b)).StepProp StrictTransition := by
  unfold inspectRules
  apply Inspection.StepProp.forAll; intro q hq
  apply Inspection.StepProp.forNodes; intro x
  apply Inspection.StepProp.forNodes; intro y
  apply Inspection.StepProp.assuming; intro he
  exact Inspection.StepProp.check (fun hnot => by
    unfold expandRoleRule; exact edgeStep_strict hw he.local hnot)

private theorem inspectReflexive_strict {rank : Rank} {p : Problem} (hw : b.Within rank p) :
    (inspectReflexive (rank := rank) (p := p) (b := b)).StepProp StrictTransition := by
  unfold inspectReflexive
  apply Inspection.StepProp.forAll; intro r hr
  apply Inspection.StepProp.forNodes; intro x
  exact Inspection.StepProp.check (fun hnot => by
    unfold expandReflexive; exact edgeStep_strict hw (.inl rfl) hnot)

private theorem inspectGuardSteps_strict {rank : Rank} {p : Problem} (hw : b.Within rank p) :
    (inspectGuardSteps (rank := rank) (p := p) (b := b) hw).StepProp StrictTransition :=
  Inspection.StepProp.map <|
    Inspection.StepProp.forAll fun _ _ =>
    Inspection.StepProp.forNodes fun _ =>
    Inspection.StepProp.forNodes fun _ =>
    Inspection.StepProp.assuming fun _ =>
    Inspection.StepProp.forAll fun _ _ =>
    Inspection.StepProp.forAll fun _ _ =>
    Inspection.StepProp.check fun hnot => by
      unfold advanceGuard; exact guardStep_strict hw hnot

private theorem inspectGuardAccept_strict {rank : Rank} {p : Problem} (hw : b.Within rank p) :
    (inspectGuardAccept (rank := rank) (p := p) (b := b)).StepProp StrictTransition := by
  unfold inspectGuardAccept
  apply Inspection.StepProp.forNodes; intro x
  apply Inspection.StepProp.forAll; intro g hg
  apply Inspection.StepProp.assuming; intro _
  exact Inspection.StepProp.check (fun hnot => by
    unfold acceptGuard; exact labelStep_strict hw hnot)

private theorem inspectUpperBounds_strict {rank : Rank} {p : Problem} :
    (inspectUpperBounds (rank := rank) (p := p) (b := b)).StepProp StrictTransition := by
  unfold inspectUpperBounds
  apply Inspection.StepProp.forNodes; intro x
  apply Inspection.StepProp.assuming; intro hx
  apply Inspection.StepProp.forAll; intro c hc
  cases c with
  | max n r d =>
    dsimp [inspectUpper]
    split
    · exact Inspection.StepProp.merge _
    · exact Inspection.StepProp.satisfied _
  | _ => dsimp [inspectUpper]; exact Inspection.StepProp.satisfied _

private theorem inspectWitnesses_strict {rank : Rank} {p : Problem}
    (hw : b.Within rank p) :
    (inspectWitnesses (rank := rank) (p := p) (b := b.reblock)).StepProp StrictTransition := by
  unfold inspectWitnesses
  apply Inspection.StepProp.forNodes; intro x
  apply Inspection.StepProp.assuming; intro hx
  have hdepth : b.reblock.depth x ≤ maxDepth rank p :=
    (reblock_depth b x).symm ▸ unblocked_depth_le hw hx
  apply Inspection.StepProp.forAll; intro c hc
  have hclos : c ∈ clos p := hw.labels x hc
  cases c with
  | some r d =>
    dsimp [inspectWitness]
    apply Inspection.StepProp.map
    exact Inspection.StepProp.check fun hnot => by
      unfold generateSome
      exact generate_strict hdepth hclos
        (fun xs hp => hnot (ConstrainedTree.ProtectedWitnesses.count hp))
        (fun xs => ConstrainedTree.appendFresh_protected ⟨b.reblock, xs⟩ x r d 1)
  | min n r d =>
    dsimp [inspectWitness]
    apply Inspection.StepProp.map
    exact Inspection.StepProp.check fun hnot => by
      unfold generateMin
      exact generate_strict hdepth hclos
        (fun xs hp => hnot (ConstrainedTree.ProtectedWitnesses.count hp))
        (fun xs => ConstrainedTree.appendFresh_protected ⟨b.reblock, xs⟩ x r d n)
  | _ => dsimp [inspectWitness]; exact Inspection.StepProp.satisfied _

private theorem sweep_step_strict {rank : Rank} {p : Problem} (hi : p.SRIQInput rank)
    (b : BlockedBranch) (hw : b.Within rank p) (root : p.root ∈ b.labels 0)
    (bt : BlockedTransition rank p b.reblock)
    (hsw : sweep hi b hw root = .step bt) : StrictTransition bt := by
  unfold sweep at hsw
  by_cases hcf : b.reblock.clashFreeCheck p = true
  · simp only [hcf, ↓reduceDIte] at hsw
    have hwr := reblock_within hw
    have hall : ((inspectLabels (b := b.reblock) hi).thenCheck fun _ =>
      inspectTBox.thenCheck fun _ => inspectRules.thenCheck fun _ =>
        inspectReflexive.thenCheck fun _ => (inspectGuardSteps hwr).thenCheck fun _ =>
          inspectGuardAccept.thenCheck fun _ => inspectUpperBounds.thenCheck fun _ =>
            inspectWitnesses).StepProp StrictTransition :=
      Inspection.StepProp.thenCheck (inspectLabels_strict hi hwr) fun _ =>
      Inspection.StepProp.thenCheck (inspectTBox_strict hwr) fun _ =>
      Inspection.StepProp.thenCheck (inspectRules_strict hwr) fun _ =>
      Inspection.StepProp.thenCheck (inspectReflexive_strict hwr) fun _ =>
      Inspection.StepProp.thenCheck (inspectGuardSteps_strict hwr) fun _ =>
      Inspection.StepProp.thenCheck (inspectGuardAccept_strict hwr) fun _ =>
      Inspection.StepProp.thenCheck inspectUpperBounds_strict fun _ =>
      inspectWitnesses_strict hw
    split at hsw
    · rename_i bt' hres
      cases hsw
      exact hall bt hres
    · cases hsw
    · cases hsw
  · simp only [hcf] at hsw
    cases hsw
    intro xs next hn
    exact (List.not_mem_nil hn).elim

/-- Every successor emitted by `sriqStep` satisfies the strict-progress
classification `StrictStep`. -/
theorem SearchFollows.strictStep {rank : Rank} {p : Problem} {hs : p.isSRIQ rank = true}
    {next current : SearchState rank p} (h : SearchFollows hs next current) :
    StrictStep rank p current.branch next.branch := by
  cases h with
  | @child _ tr ht branch hn =>
    change StrictStep rank p current.branch branch
    unfold sriqStep inspectSRIQ at ht
    by_cases hex : ∃ q ∈ current.branch.extraUnequal, q.1 = q.2
    · simp only [hex, ↓reduceDIte] at ht
      cases ht
      exact (List.not_mem_nil hn).elim
    · simp only [hex, ↓reduceDIte] at ht
      cases hsw : sweep (p.sriqInput hs) current.branch.tree current.within current.root with
      | saturated _ _ =>
        simp [hsw] at ht
      | merge m =>
        simp only [hsw, Option.some.injEq] at ht
        cases ht
        exact StrictStep.ofReblock (resolveMerge_strict (s := current.branch.reblock) m hn)
      | step bt =>
        simp only [hsw, Option.some.injEq] at ht
        cases ht
        exact StrictStep.ofReblock
          (sweep_step_strict (p.sriqInput hs) current.branch.tree current.within current.root bt hsw
            current.branch.extraUnequal branch hn)

#print axioms reblock_valid

#print axioms blocked_of_depth_gt

#print axioms Realizes.mergeSiblings

#print axioms ConstrainedTree.Realizes.mergeAncestor

#print axioms resolveMerge

#print axioms sriqStep_fair

#print axioms ConstrainedTree.appendFresh_protected

#print axioms WitnessMap.protected

#print axioms WitnessMap.depth_eq

#print axioms SearchFollows.witnessMap

#print axioms SearchFollows.strictStep

#print axioms VertexLineage.protected

#print axioms VertexLineage.depth_eq

#print axioms grandparent_preserves_count_and_inequality

#print axioms ConstrainedRefutation.sound

#print axioms infiniteChain_via_search_trace

#print axioms collision_via_search_trace

#print axioms collision_source_via_search_trace

#print axioms decideAccessible_sat_iff

#print axioms decideAccessible_unsat_iff

#print axioms decideAccessible_ontology_iff

#print axioms infiniteChain_accessible_verdict

#print axioms collision_accessible_verdict

end BlockedBranch
end Sabrina.OWL2.SROIQD.Termination
