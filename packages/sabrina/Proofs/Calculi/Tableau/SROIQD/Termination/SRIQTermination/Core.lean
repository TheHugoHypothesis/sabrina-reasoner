import Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Core
import Proofs.Calculi.Tableau.SROIQD.Termination.Unraveling

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Core`. -/

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedBranch

variable {b : BlockedBranch}

theorem initial_within (rank : Rank) (p : Problem) : (initial p).Within rank p := by
  refine ⟨?_,fun _ => List.nil_subset _,fun _ => ⟨List.nil_subset _,List.nil_subset _,List.nil_subset _⟩⟩
  intro x c h
  obtain rfl := List.mem_singleton.mp h
  exact seed_mem_clos (by simp [seeds])

theorem initial_sat_iff (p : Problem) : (initial p).Sat p ↔ p.Sat := by
  constructor
  · rintro ⟨i,hi,e,he⟩
    exact ⟨i,hi,e 0,he.labels 0 p.root (by simp [initial])⟩
  · rintro ⟨i,hi,x,hx⟩
    refine ⟨i,hi,fun _ => x,?_⟩
    constructor
    · intro y c h
      obtain rfl := List.mem_singleton.mp h
      exact hx
    · intro r y z he
      simp [Edge,Down,initial] at he
    · intro y g hg
      exact (List.not_mem_nil hg).elim
    · intro y z h
      exact (List.not_mem_nil h).elim

theorem mem_ancestors {x a : b.Node} : a ∈ b.ancestors x ↔ b.Anc a x := by
  rw [ancestors]
  split
  · rename_i hx
    subst x
    exact ⟨fun h => (List.not_mem_nil h).elim,fun h => (Nat.not_lt_zero _ h.lt).elim⟩
  · rename_i hx
    exact List.mem_cons.trans
      ((or_congr Iff.rfl (mem_ancestors (x := b.parent x))).trans
        (Anc.child_iff ⟨hx,rfl⟩).symm)
termination_by x.val
decreasing_by apply b.parent_lt; assumption

theorem mem_retained {drop x : b.Node} :
    x ∈ b.retained drop ↔ x ≠ drop ∧ ¬ b.Anc drop x := by
  simp [retained,mem_ancestors]

end BlockedBranch

theorem blockedRefutation_sound {rank : Rank} {p : Problem} {b : BlockedBranch}
    (h : BlockedRefutation rank p b) : ¬ b.Sat p := by
  induction h with
  | step t _ ih =>
    intro hb
    obtain ⟨next,hn,hs⟩ := t.preserves hb
    exact ih next hn hs

namespace BlockedBranch

variable {b : BlockedBranch}

private theorem sameMembers_iff {α : Type} [DecidableEq α] {xs ys : List α} :
    sameMembers xs ys = true ↔ ∀ x, x ∈ xs ↔ x ∈ ys := by
  simp only [sameMembers,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun ⟨a,b⟩ x => ⟨a x,b x⟩,fun h => ⟨fun x => (h x).mp,fun x => (h x).mpr⟩⟩

theorem comparePair_iff {x y : b.Node} : b.comparePair x y = true ↔ b.PairMatch x y := by
  simp only [comparePair,Bool.and_eq_true,sameMembers_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,c⟩,d⟩,e⟩,f⟩,g⟩
    refine ⟨a,c,d,e,?_⟩
    rintro ⟨r,_ | _⟩
    · exact f r
    · exact g r
  · intro h
    exact ⟨⟨⟨⟨⟨h.parentLabels,h.labels⟩,h.parentGuards⟩,h.guards⟩,
      fun r => h.roles (r,false)⟩,fun r => h.roles (r,true)⟩

private theorem candidate_some {x a : b.Node} (h : b.candidate x = some a) :
    b.Anc a x ∧ a ≠ 0 ∧ b.PairMatch x a := by
  have hc : (a != 0 && b.comparePair x a) = true := List.find?_some (p := fun n => n != 0 && b.comparePair x n) h
  simp only [Bool.and_eq_true,bne_iff_ne,comparePair_iff] at hc
  exact ⟨mem_ancestors.mp (List.mem_of_find?_eq_some h),hc⟩

private theorem candidate_none {x a : b.Node} (h : b.candidate x = none) (ha : b.Anc a x)
    (hn : a ≠ 0) : ¬ b.PairMatch x a := by
  have ht := List.find?_eq_none.mp h a (mem_ancestors.mpr ha)
  intro hm
  simp [hn,comparePair_iff.mpr hm] at ht

private theorem earlier_iff {x : b.Node} :
    b.hasEarlier x = true ↔ ∃ a, b.Anc a x ∧ b.hasCandidate a = true := by
  simp only [hasEarlier,List.any_eq_true,mem_ancestors]

private theorem earlier_false {x : b.Node} (h : b.hasEarlier x = false) {a : b.Node}
    (ha : b.Anc a x) : b.candidate a = none := by
  cases e : b.candidate a with
  | none => rfl
  | some y =>
    have ht := earlier_iff.mpr ⟨a,ha,by simp [hasCandidate,e]⟩
    rw [h] at ht
    contradiction

theorem reblock_sat_iff (p : Problem) : b.reblock.Sat p ↔ b.Sat p :=
  ⟨fun ⟨i,hm,env,he⟩ => ⟨i,hm,env,he.labels,he.edges,he.guards,he.unequal⟩,
   fun ⟨i,hm,env,he⟩ => ⟨i,hm,env,he.labels,he.edges,he.guards,he.unequal⟩⟩

theorem reblock_within {p : Problem} {rank : Rank} (h : b.Within rank p) :
    b.reblock.Within rank p := ⟨h.labels,h.guards,h.roles⟩

private theorem anc_from_reblock {x a : b.Node} (h : b.reblock.Anc a x) : b.Anc a x :=
  match h with
  | .parent hc => .parent hc
  | .step ha hc => .step (anc_from_reblock ha) hc
termination_by structural h

private theorem anc_to_reblock {x a : b.Node} (h : b.Anc a x) : b.reblock.Anc a x :=
  match h with
  | .parent hc => .parent hc
  | .step ha hc => .step (anc_to_reblock ha) hc
termination_by structural h

theorem same_anc_reblock {x a : b.Node} : b.reblock.Anc a x ↔ b.Anc a x :=
  ⟨anc_from_reblock,anc_to_reblock⟩

theorem reblock_valid (b : BlockedBranch) : b.reblock.BlockingValid := by
  constructor
  intro x y he
  change (if b.hasEarlier x then none else b.candidate x) = some y at he
  cases hb : b.hasEarlier x with
  | true => simp [hb] at he
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at he
    have ⟨ha,hn,hm⟩ := candidate_some he
    have noAt (a : b.Node) (ha : b.Anc a x) : b.reblock.blockedBy a = none := by
      change (if b.hasEarlier a then none else b.candidate a) = none
      simp [earlier_false hb ha]
    have noAnc (a : b.Node) (h : ∀ z, b.Anc z a → b.Anc z x) :
        ¬ b.reblock.IndirectlyBlocked a := by
      rintro ⟨z,hz,hb⟩
      simp [DirectlyBlocked,noAt z (h z (same_anc_reblock.mp hz))] at hb
    refine ⟨same_anc_reblock.mpr ha,hn,⟨noAt y ha,noAnc y (fun _ hz => hz.trans ha)⟩,
      noAnc x (fun _ hz => hz),?_⟩
    exact ⟨hm.parentLabels,hm.labels,hm.parentGuards,hm.guards,hm.roles⟩

private theorem candidate_exists_front {x : b.Node}
    (h : b.hasCandidate x = true) :
    ∃ a, (a = x ∨ b.Anc a x) ∧ b.reblock.DirectlyBlocked a := by
  cases he : b.hasEarlier x with
  | false => exact ⟨x,.inl rfl,by simpa [DirectlyBlocked,reblock,he,hasCandidate] using h⟩
  | true =>
    obtain ⟨a,ha,hh⟩ := earlier_iff.mp he
    obtain ⟨z,hz,hd⟩ := candidate_exists_front hh
    exact ⟨z,.inr (hz.elim (· ▸ ha) (·.trans ha)),hd⟩
termination_by x.val
decreasing_by exact ha.lt

theorem unblocked_avoids_pair {x a : b.Node} (hu : b.reblock.Unblocked x) (ha : b.Anc a x)
    (hn : a ≠ 0) : ¬ b.PairMatch x a := by
  cases h : b.candidate x with
  | none => exact candidate_none h ha hn
  | some z =>
    obtain ⟨y,hy,hd⟩ := candidate_exists_front (x := x) (by simp [hasCandidate,h])
    rcases hy with rfl | hy
    · simp [DirectlyBlocked,hu.1] at hd
    · exact (hu.2 ⟨y,same_anc_reblock.mpr hy,hd⟩).elim

theorem unblocked_ancestor {x a : b.Node} (hx : b.Unblocked x) (ha : b.Anc a x) :
    b.Unblocked a := by
  constructor
  · cases h : b.blockedBy a with
    | none => rfl
    | some y => exact (hx.2 ⟨a,ha,by simp [DirectlyBlocked,h]⟩).elim
  · rintro ⟨z,hz,hb⟩
    exact hx.2 ⟨z,hz.trans ha,hb⟩

private theorem observed_in_alphabet {rank : Rank} {p : Problem} (hw : b.Within rank p)
    {x : b.Node} {t : PairToken} (h : b.observed x t = true) : t ∈ pairAlphabet rank p := by
  cases t with
  | parent label =>
    apply List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ?_)))
    cases label with
    | inl c => exact List.mem_append_left _ (List.mem_map_of_mem (hw.labels _ (List.contains_iff_mem.mp h)))
    | inr g => exact List.mem_append_right _ (List.mem_map_of_mem (hw.guards _ (List.contains_iff_mem.mp h)))
  | child label =>
    apply List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ?_)))
    cases label with
    | inl c => exact List.mem_append_left _ (List.mem_map_of_mem (hw.labels _ (List.contains_iff_mem.mp h)))
    | inr g => exact List.mem_append_right _ (List.mem_map_of_mem (hw.guards _ (List.contains_iff_mem.mp h)))
  | down r =>
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem ((hw.roles x).1 (List.contains_iff_mem.mp h))))
  | up r =>
    exact List.mem_append_right _ (List.mem_map_of_mem ((hw.roles x).2.1 (List.contains_iff_mem.mp h)))

private theorem signature_iff {rank : Rank} {p : Problem} (hw : b.Within rank p)
    {x : b.Node} {t : PairToken} :
    t ∈ b.signature rank p x ↔ b.observed x t = true :=
  ⟨fun h => (List.mem_filter.mp h).2,fun h => List.mem_filter.mpr ⟨observed_in_alphabet hw h,h⟩⟩

private theorem signature_eq_match {rank : Rank} {p : Problem} (hw : b.Within rank p)
    {x y : b.Node} (he : b.signature rank p x = b.signature rank p y) : b.PairMatch x y := by
  have matchAt (t : PairToken) : b.observed x t = true ↔ b.observed y t = true :=
    (signature_iff hw).symm.trans (he ▸ signature_iff hw)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c; simpa only [observed,List.contains_iff_mem] using matchAt (.parent (.inl c))
  · intro c; simpa only [observed,List.contains_iff_mem] using matchAt (.child (.inl c))
  · intro g; simpa only [observed,List.contains_iff_mem] using matchAt (.parent (.inr g))
  · intro g; simpa only [observed,List.contains_iff_mem] using matchAt (.child (.inr g))
  · rintro ⟨r,_ | _⟩
    · change r ∈ b.down x ↔ r ∈ b.down y
      simpa only [observed,List.contains_iff_mem] using matchAt (.down r)
    · change r ∈ b.up x ↔ r ∈ b.up y
      simpa only [observed,List.contains_iff_mem] using matchAt (.up r)

private theorem nonroot_length (x : b.Node) : (b.nonrootPath x).length = b.depth x := by
  rw [nonrootPath,depth,ancestors]
  split
  · simp_all
  · rename_i hx
    simp only [List.length_cons]
    exact congrArg Nat.succ (nonroot_length (b.parent x))
termination_by x.val
decreasing_by apply b.parent_lt; assumption

private theorem mem_nonrootPath {x a : b.Node} (h : a ∈ b.nonrootPath x) :
    a ≠ 0 ∧ (a = x ∨ b.Anc a x) := by
  rw [nonrootPath] at h
  split at h
  · exact (List.not_mem_nil h).elim
  · rename_i hx
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hx,.inl rfl⟩
    · have ⟨hn,ha⟩ := mem_nonrootPath h
      exact ⟨hn,.inr ((Anc.child_iff ⟨hx,rfl⟩).mpr ha)⟩
termination_by x.val
decreasing_by apply b.parent_lt; assumption

private theorem distinct_signatures {rank : Rank} {p : Problem} (hw : b.Within rank p)
    (x : b.Node) (hu : b.reblock.Unblocked x) :
    ((b.nonrootPath x).map (b.signature rank p)).Nodup := by
  rw [nonrootPath]
  split
  · simp
  · rename_i hx
    simp only [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨y,hy,he⟩ := List.mem_map.mp h
      have ⟨hyn,hyp⟩ := mem_nonrootPath hy
      have hanc : b.Anc y x := (Anc.child_iff ⟨hx,rfl⟩).mpr hyp
      exact unblocked_avoids_pair hu hanc hyn (signature_eq_match hw he.symm)
    · exact distinct_signatures hw (b.parent x)
        (unblocked_ancestor hu (anc_to_reblock (.parent ⟨hx,rfl⟩)))
termination_by x.val
decreasing_by apply b.parent_lt; assumption

theorem unblocked_depth_le {rank : Rank} {p : Problem} (hw : b.Within rank p)
    {x : b.Node} (hu : b.reblock.Unblocked x) : b.depth x ≤ maxDepth rank p := by
  have hsubset : (b.nonrootPath x).map (b.signature rank p) ⊆ subsets (pairAlphabet rank p) := by
    intro row hm
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hm
    exact filter_mem_subsets _ _
  have hle := (distinct_signatures hw x hu).length_le_of_subset hsubset
  rw [List.length_map,nonroot_length,subsets_length] at hle
  have sizes : (pairAlphabet rank p).length =
      2 * (alphabet rank p).length + 2 * (roleNames p).length := by
    simp only [pairAlphabet,List.length_append,List.length_map]
    omega
  rwa [sizes] at hle

theorem blocked_of_depth_gt {rank : Rank} {p : Problem} (hw : b.Within rank p)
    {x : b.Node} (h : maxDepth rank p < b.depth x) :
    b.reblock.DirectlyBlocked x ∨ b.reblock.IndirectlyBlocked x := by
  by_cases hi : b.reblock.IndirectlyBlocked x
  · exact .inr hi
  · cases he : b.reblock.blockedBy x with
    | none => exact (Nat.not_lt_of_ge (unblocked_depth_le hw ⟨he,hi⟩) h).elim
    | some y => exact .inl (by simp [DirectlyBlocked,he])

/-- Allocation installs a protected group of the requested size, including
the explicit inequality for every pair of distinct fresh children. -/
theorem ConstrainedTree.appendFresh_protected (s : ConstrainedTree) (x : s.tree.Node)
    (r : OrientedRole) (c : Concept) (n : Nat) :
    (s.appendFresh x r c n).ProtectedWitnesses (oldNode n x) r c n := by
  let fresh (k : Fin n) : (s.appendFresh x r c n).tree.Node := s.tree.newNode k
  have inj {a d : Fin n} (h : fresh a = fresh d) : a = d := by
    have eq := congrArg Fin.val h
    change s.tree.size + 1 + a.val = s.tree.size + 1 + d.val at eq
    exact Fin.ext (by omega)
  have apart {a d : Fin n} (h : a ≠ d) : (a,d) ∈ freshPairs n := by
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_finRange a,List.mem_map.mpr ⟨d,?_ ,rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange d,bne_iff_ne.mpr (Ne.symm h)⟩
  have nd := List.nodup_finRange n
  refine ⟨(List.finRange n).map fresh,by simp, List.pairwise_map.mpr (nd.imp (fun h e => h (inj e))),
    List.pairwise_map.mpr (nd.imp (fun h => .inl (.inl
      (List.mem_append_right _ (List.mem_map_of_mem (apart h)))))),?_⟩
  intro y hm
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm
  refine ⟨appendEdge_new.mpr ⟨rfl,rfl⟩,?_⟩
  change c ∈ onExtended s.tree.labels (fun _ => [c]) (s.tree.newNode k)
  rw [onExtended_new]
  exact List.mem_singleton_self c

end BlockedBranch
end Sabrina.OWL2.SROIQD.Termination
