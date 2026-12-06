import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQOps.Expansion

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedForest

/-! ### Subtree pruning and unified forest merge (`mergeForest`) -/

def retained (b : BlockedForest) (drop : b.Node) : List b.Node :=
  (List.finRange (b.size + 1)).filter fun x => decide (x ≠ drop ∧ !(b.ancestors x).contains drop)

theorem mem_retained {b : BlockedForest} {drop x : b.Node} :
    x ∈ b.retained drop ↔ x ≠ drop ∧ ¬ b.Anc drop x := by
  simp [retained, mem_ancestors]

theorem retained_nodup (b : BlockedForest) (drop : b.Node) : (b.retained drop).Nodup :=
  (List.nodup_finRange _).filter _

theorem retained_pairwise_lt (b : BlockedForest) (drop : b.Node) :
    (b.retained drop).Pairwise (fun x y => x.val < y.val) :=
  (pairwise_lt_finRange _).filter _

theorem retained_root {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0) :
    0 ∈ b.retained drop := by
  refine mem_retained.mpr ⟨hd.symm, fun h => ?_⟩
  have hf := h.not_root_right; rw [b.root0] at hf; cases hf

theorem retained_of_isRoot {b : BlockedForest} {drop x : b.Node}
    (hx : b.isRoot x = true) (hne : x ≠ drop) : x ∈ b.retained drop := by
  refine mem_retained.mpr ⟨hne, fun h => ?_⟩
  have hf := h.not_root_right; rw [hx] at hf; cases hf

theorem retained_parent {b : BlockedForest} {drop x : b.Node}
    (hx : x ∈ b.retained drop) (hnr : b.isRoot x = false) :
    b.parent x ∈ b.retained drop := by
  have ⟨hxd, hna⟩ := mem_retained.mp hx
  have hc : b.Child (b.parent x) x := ⟨hnr, rfl⟩
  refine mem_retained.mpr ⟨fun h => hna (h ▸ .parent hc), fun h => hna (.step h hc)⟩

theorem retained_pos {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0) :
    0 < (b.retained drop).length :=
  List.length_pos_of_mem (retained_root hd)

abbrev Pruned (b : BlockedForest) (drop : b.Node) := Fin (b.retained drop).length

def source {b : BlockedForest} {drop : b.Node} (_hd : drop ≠ 0) (y : b.Pruned drop) : b.Node :=
  (b.retained drop)[y.val]'y.isLt

theorem source_mem {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0) (y : b.Pruned drop) :
    source hd y ∈ b.retained drop :=
  List.getElem_mem y.isLt

theorem source_inj {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0) {x y : b.Pruned drop}
    (h : source hd x = source hd y) : x = y :=
  Fin.ext (nodup_getElem_inj (retained_nodup b drop) x.isLt y.isLt h)

theorem source_strictMono {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0)
    {x y : b.Pruned drop} (h : x.val < y.val) : (source hd x).val < (source hd y).val :=
  (List.pairwise_iff_getElem.mp (retained_pairwise_lt b drop)) x.val y.val x.isLt y.isLt h

theorem source_lt_iff {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0)
    {x y : b.Pruned drop} : (source hd x).val < (source hd y).val ↔ x.val < y.val := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy x.val y.val with hlt | heq | hgt
    · exact hlt
    · exact (Nat.lt_irrefl _ (Fin.ext heq ▸ h)).elim
    · exact (Nat.lt_asymm h (source_strictMono hd hgt)).elim
  · exact source_strictMono hd

theorem source_zero {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0) :
    source hd ⟨0, retained_pos hd⟩ = 0 := by
  apply Classical.byContradiction
  intro hne
  have hpos : 0 < (source hd ⟨0, retained_pos hd⟩).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
  obtain ⟨j, hj, heq⟩ := List.getElem_of_mem (retained_root hd)
  cases j with
  | zero => exact hne heq
  | succ k =>
    have hlt := source_strictMono hd (x := ⟨0, retained_pos hd⟩) (y := ⟨k + 1, hj⟩) (Nat.zero_lt_succ k)
    change (source hd ⟨0, retained_pos hd⟩).val < ((b.retained drop)[k + 1]'hj).val at hlt
    rw [heq] at hlt
    have h0v : (0 : b.Node).val = 0 := rfl
    omega

def compact {b : BlockedForest} {drop x : b.Node} (_hd : drop ≠ 0) (hx : x ∈ b.retained drop) :
    b.Pruned drop :=
  ⟨(b.retained drop).idxOf x, List.idxOf_lt_length_of_mem hx⟩

theorem source_compact {b : BlockedForest} {drop x : b.Node} (hd : drop ≠ 0)
    (hx : x ∈ b.retained drop) : source hd (compact hd hx) = x :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)

theorem compact_source {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0) (y : b.Pruned drop) :
    compact hd (source_mem hd y) = y :=
  source_inj hd (source_compact hd (source_mem hd y))

def compactParent {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0)
    (y : b.Pruned drop) : b.Pruned drop :=
  if h : b.isRoot (source hd y) = true then ⟨0, retained_pos hd⟩
  else compact hd (retained_parent (source_mem hd y) (Bool.eq_false_iff.mpr h))

theorem compactParent_source {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0)
    {y : b.Pruned drop} (hnr : b.isRoot (source hd y) = false) :
    source hd (compactParent hd y) = b.parent (source hd y) := by
  have h : ¬ (b.isRoot (source hd y) = true) := by simp [hnr]
  unfold compactParent
  rw [dite_eq_right h, source_compact]

theorem compactParent_lt {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0)
    {y : b.Pruned drop} (hnr : b.isRoot (source hd y) = false) :
    (compactParent hd y).val < y.val :=
  (source_lt_iff hd).mp (by rw [compactParent_source hd hnr]; exact b.parent_lt _ hnr)

def mergeIndex {b : BlockedForest} {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) (z : b.Node) : Option (b.Pruned drop) :=
  if z = drop then some (compact hd hk)
  else if h : z ∈ b.retained drop then some (compact hd h)
  else none

theorem mergeIndex_kept {b : BlockedForest} {keep drop z : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) (hz : z ∈ b.retained drop) :
    mergeIndex hd hk z = some (compact hd hz) := by
  simp [mergeIndex, (mem_retained.mp hz).1, hz]

theorem mergeIndex_drop {b : BlockedForest} {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) :
    mergeIndex hd hk drop = some (compact hd hk) := by
  simp [mergeIndex]

theorem mergeIndex_source {b : BlockedForest} {keep drop z : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) {y : b.Pruned drop} (h : mergeIndex hd hk z = some y) :
    source hd y = if z = drop then keep else z := by
  unfold mergeIndex at h
  split at h
  · rename_i hz; cases h; simp [hz, source_compact]
  · split at h
    · rename_i hne hr; cases h; simp [hne, source_compact]
    · cases h

/-- Geometric admissibility of merging `drop` into `keep`:
- root-into-root (`nomLevel keep ≤ nomLevel drop`),
- blockable-into-root,
- blockable sibling-into-sibling (`parent keep = parent drop`), or
- blockable child/grandchild-into-ancestor (`Child keep drop ∨ Child keep (parent drop)`). -/
def MergeValid (b : BlockedForest) (keep drop : b.Node) : Prop :=
  (b.isRoot keep = true ∧ (b.isRoot drop = true → b.nomLevel keep ≤ b.nomLevel drop)) ∨
  (b.isRoot keep = false ∧ b.isRoot drop = false ∧
    (b.parent keep = b.parent drop ∨ b.Child keep drop ∨ b.Child keep (b.parent drop)))

/-- Orient two distinct roots so `keep` has smaller `nomLevel` (tie-breaking on
smaller index, guaranteeing `drop ≠ 0` whenever `nomLevel 0 = 0`). -/
def orientRootMerge (b : BlockedForest) (r₁ r₂ : b.Node) : b.Node × b.Node :=
  if b.nomLevel r₁ < b.nomLevel r₂ then (r₁, r₂)
  else if b.nomLevel r₂ < b.nomLevel r₁ then (r₂, r₁)
  else if r₁.val < r₂.val then (r₁, r₂)
  else (r₂, r₁)

theorem orientRootMerge_spec {b : BlockedForest} {r₁ r₂ : b.Node}
    (hne : r₁ ≠ r₂) (h0 : b.nomLevel 0 = 0) :
    let (keep, drop) := b.orientRootMerge r₁ r₂
    ((keep = r₁ ∧ drop = r₂) ∨ (keep = r₂ ∧ drop = r₁)) ∧
    keep ≠ drop ∧ drop ≠ 0 ∧ b.nomLevel keep ≤ b.nomLevel drop := by
  dsimp only [orientRootMerge]
  by_cases h1 : b.nomLevel r₁ < b.nomLevel r₂
  · rw [ite_eq_left h1]
    refine ⟨.inl ⟨rfl, rfl⟩, hne, ?_, Nat.le_of_lt h1⟩
    rintro rfl; rw [h0] at h1; omega
  · rw [ite_eq_right h1]
    by_cases h2 : b.nomLevel r₂ < b.nomLevel r₁
    · rw [ite_eq_left h2]
      refine ⟨.inr ⟨rfl, rfl⟩, hne.symm, ?_, Nat.le_of_lt h2⟩
      rintro rfl; rw [h0] at h2; omega
    · rw [ite_eq_right h2]
      by_cases h3 : r₁.val < r₂.val
      · rw [ite_eq_left h3]; dsimp only
        refine ⟨.inl ⟨rfl, rfl⟩, hne, ?_, by omega⟩
        rintro rfl; have h0v : (0 : b.Node).val = 0 := rfl; omega
      · rw [ite_eq_right h3]; dsimp only
        refine ⟨.inr ⟨rfl, rfl⟩, hne.symm, ?_, by omega⟩
        rintro rfl; have h0v : (0 : b.Node).val = 0 := rfl
        exact hne (Fin.ext (by omega))

private def mergeExtraLoops (b : BlockedForest) (keep drop : b.Node) : List IRI :=
  (if b.isRoot drop = true then
    b.rootEdges.filterMap fun (r, u, v) =>
      if (u == keep && v == drop) || (u == drop && v == keep) then some r else none
   else []) ++
  (if b.isRoot drop = false ∧ b.parent drop = keep then b.down drop ++ b.up drop else []) ++
  (if b.isRoot drop = false then
    (b.toRoot drop).filterMap fun (r, t) => if t == keep then some r.1 else none
   else [])

private def mergeExtraDown (b : BlockedForest) (keep drop sy : b.Node) : List IRI :=
  (if sy = keep ∧ b.isRoot keep = false ∧ b.isRoot drop = false ∧ b.parent keep = b.parent drop then
    b.down drop else []) ++
  (if b.isRoot drop = false ∧ sy = b.parent drop ∧ sy ≠ keep ∧
      b.isRoot sy = false ∧ b.parent sy = keep then
    b.up drop else []) ++
  (if b.isRoot drop = true ∧ b.isRoot sy = false ∧ b.parent sy = keep then
    (b.toRoot sy).filterMap fun (r, t) => if t == drop && r.2 then some r.1 else none
   else []) ++
  (if b.isRoot drop = false ∧ sy = keep ∧ b.isRoot keep = false then
    (b.toRoot drop).filterMap fun (r, t) => if t == b.parent keep && r.2 then some r.1 else none
   else [])

private def mergeExtraUp (b : BlockedForest) (keep drop sy : b.Node) : List IRI :=
  (if sy = keep ∧ b.isRoot keep = false ∧ b.isRoot drop = false ∧ b.parent keep = b.parent drop then
    b.up drop else []) ++
  (if b.isRoot drop = false ∧ sy = b.parent drop ∧ sy ≠ keep ∧
      b.isRoot sy = false ∧ b.parent sy = keep then
    b.down drop else []) ++
  (if b.isRoot drop = true ∧ b.isRoot sy = false ∧ b.parent sy = keep then
    (b.toRoot sy).filterMap fun (r, t) => if t == drop && !r.2 then some r.1 else none
   else []) ++
  (if b.isRoot drop = false ∧ sy = keep ∧ b.isRoot keep = false then
    (b.toRoot drop).filterMap fun (r, t) => if t == b.parent keep && !r.2 then some r.1 else none
   else [])

/-- Index conversion between `Fin ((b.retained drop).length - 1 + 1)` and `b.Pruned drop`. -/
def prunedTo {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0)
    (y : Fin ((b.retained drop).length - 1 + 1)) : b.Pruned drop :=
  ⟨y.val, by have hy := y.isLt; have hp := retained_pos hd; omega⟩

def prunedFrom {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0)
    (y : b.Pruned drop) : Fin ((b.retained drop).length - 1 + 1) :=
  ⟨y.val, by have hy := y.isLt; have hp := retained_pos hd; omega⟩

def prunedSrc {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0)
    (y : Fin ((b.retained drop).length - 1 + 1)) : b.Node :=
  source hd (prunedTo hd y)

def prunedIdx {b : BlockedForest} {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) (z : b.Node) : Option (Fin ((b.retained drop).length - 1 + 1)) :=
  (mergeIndex hd hk z).map (prunedFrom hd)

def prunedPar {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0)
    (y : Fin ((b.retained drop).length - 1 + 1)) : Fin ((b.retained drop).length - 1 + 1) :=
  prunedFrom hd (compactParent hd (prunedTo hd y))

theorem prunedSrc_from {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0)
    (y : b.Pruned drop) : prunedSrc hd (prunedFrom hd y) = source hd y := rfl

theorem prunedSrc_compact {b : BlockedForest} {drop x : b.Node} (hd : drop ≠ 0)
    (hx : x ∈ b.retained drop) : prunedSrc hd (prunedFrom hd (compact hd hx)) = x :=
  source_compact hd hx

theorem prunedSrc_inj {b : BlockedForest} {drop : b.Node} (hd : drop ≠ 0)
    {x y : Fin ((b.retained drop).length - 1 + 1)} (h : prunedSrc hd x = prunedSrc hd y) :
    x = y := by
  have hv : (prunedTo hd x).val = (prunedTo hd y).val := congrArg Fin.val (source_inj hd h)
  exact Fin.ext hv

/-- Unified forest merge: prunes `drop`'s blockable subtree and redirects all
labels, guards, edges, bindings, inequalities, and NN-bounds from `drop` to `keep`. -/
def mergeForest (b : BlockedForest) (keep drop : b.Node)
    (hd : drop ≠ 0) (hk : keep ∈ b.retained drop) (hvalid : b.MergeValid keep drop) :
    BlockedForest :=
  have hkeepRootOfDropRoot : b.isRoot drop = true → b.isRoot keep = true := by
    intro hdr
    rcases hvalid with ⟨hkr, _⟩ | ⟨_, hdnf, _⟩
    · exact hkr
    · rw [hdr] at hdnf; cases hdnf
  have mIdx_isRoot : ∀ z y', b.isRoot z = true → prunedIdx hd hk z = some y' →
      b.isRoot (prunedSrc hd y') = true := by
    intro z y' hzr hm
    obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hm
    have hs := mergeIndex_source hd hk hp'
    rw [prunedSrc_from, hs]
    split
    · subst z; exact hkeepRootOfDropRoot hzr
    · exact hzr
  { size := (b.retained drop).length - 1
    isRoot := fun y => b.isRoot (prunedSrc hd y)
    root0 := by
      have h0 : prunedTo hd 0 = ⟨0, retained_pos hd⟩ := Fin.ext rfl
      change b.isRoot (source hd (prunedTo hd 0)) = true
      rw [h0, source_zero hd]; exact b.root0
    nomLevel := fun y => b.nomLevel (prunedSrc hd y)
    parent := prunedPar hd
    parent_lt := fun y hy => compactParent_lt hd hy
    labels := fun y => b.labels (prunedSrc hd y) ++ if prunedSrc hd y = keep then b.labels drop else []
    guardLabels := fun y => b.guardLabels (prunedSrc hd y) ++ if prunedSrc hd y = keep then b.guardLabels drop else []
    down := fun y => b.down (prunedSrc hd y) ++ mergeExtraDown b keep drop (prunedSrc hd y)
    up := fun y => b.up (prunedSrc hd y) ++ mergeExtraUp b keep drop (prunedSrc hd y)
    loops := fun y => b.loops (prunedSrc hd y) ++
      if prunedSrc hd y = keep then b.loops drop ++ mergeExtraLoops b keep drop else []
    rootEdges :=
      (b.rootEdges.filterMap fun (r, u, v) =>
        match prunedIdx hd hk u, prunedIdx hd hk v with
        | some u', some v' => if u' ≠ v' then some (r, u', v') else none
        | _, _ => none) ++
      (if h : b.isRoot keep = true ∧ b.isRoot drop = false ∧
            b.isRoot (b.parent drop) = true ∧ b.parent drop ≠ keep then
        let p' := prunedFrom hd (compact hd (retained_of_isRoot h.2.2.1
          (fun heq => by rw [heq, h.2.1] at h; exact Bool.noConfusion h.2.2.1)))
        let k' := prunedFrom hd (compact hd hk)
        (b.down drop).map (fun r => (r, p', k')) ++ (b.up drop).map (fun r => (r, k', p'))
      else []) ++
      (if _h : b.isRoot keep = true ∧ b.isRoot drop = false then
        let k' := prunedFrom hd (compact hd hk)
        (b.toRoot drop).filterMap fun (r, t) =>
          match prunedIdx hd hk t with
          | some t' =>
            if t' ≠ k' then some (if r.2 then (r.1, t', k') else (r.1, k', t')) else none
          | none => none
      else [])
    rootEdges_valid := by
      intro e he
      rcases List.mem_append.mp he with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨⟨r, u, v⟩, hm, hres⟩ := List.mem_filterMap.mp h1
          have ⟨hu, hv, _⟩ := b.rootEdges_valid _ hm
          cases hu' : prunedIdx hd hk u <;> cases hv' : prunedIdx hd hk v <;> simp [hu', hv'] at hres
          rename_i u' v'
          by_cases hne : u' = v'
          · simp [hne] at hres
          · simp [hne] at hres
            cases hres
            exact ⟨mIdx_isRoot u u' hu hu', mIdx_isRoot v v' hv hv', hne⟩
        · split at h2
          · rename_i h
            have hne : prunedFrom hd (compact hd (retained_of_isRoot h.2.2.1
                (fun heq => by rw [heq, h.2.1] at h; exact Bool.noConfusion h.2.2.1))) ≠
                prunedFrom hd (compact hd hk) := by
              intro heq
              have hsrc := congrArg (prunedSrc hd) heq
              rw [prunedSrc_compact, prunedSrc_compact] at hsrc
              exact h.2.2.2 hsrc
            rcases List.mem_append.mp h2 with hd' | hu'
            · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hd'
              exact ⟨by rw [prunedSrc_compact]; exact h.2.2.1,
                by rw [prunedSrc_compact]; exact h.1, hne⟩
            · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hu'
              exact ⟨by rw [prunedSrc_compact]; exact h.1,
                by rw [prunedSrc_compact]; exact h.2.2.1, Ne.symm hne⟩
          · cases h2
      · split at h3
        · rename_i h
          obtain ⟨⟨r, t⟩, hm, hres⟩ := List.mem_filterMap.mp h3
          have ht := (b.toRoot_valid drop _ hm).2.1
          cases ht' : prunedIdx hd hk t <;> simp [ht'] at hres
          rename_i t'
          by_cases hne : t' = prunedFrom hd (compact hd hk)
          · simp [hne] at hres
          · simp [hne] at hres
            cases hres
            have hk' : b.isRoot (prunedSrc hd (prunedFrom hd (compact hd hk))) = true := by
              rw [prunedSrc_compact]; exact h.1
            cases r.2 <;> simp [hk', mIdx_isRoot t t' ht ht', hne, Ne.symm hne]
        · cases h3
    toRoot := fun y =>
      ((b.toRoot (prunedSrc hd y)).filterMap fun (r, t) =>
        match prunedIdx hd hk t with
        | some t' => if prunedPar hd y ≠ t' then some (r, t') else none
        | none => none) ++
      (if _h : b.isRoot keep = true ∧ b.isRoot drop = false ∧ prunedSrc hd y = b.parent drop ∧
            b.isRoot (prunedSrc hd y) = false ∧ b.parent (prunedSrc hd y) ≠ keep then
        let k' := prunedFrom hd (compact hd hk)
        (b.down drop).map (fun r => ((r, false), k')) ++ (b.up drop).map (fun r => ((r, true), k'))
      else []) ++
      (if _h : b.isRoot keep = false ∧ b.isRoot drop = false ∧ prunedSrc hd y = keep then
        (b.toRoot drop).filterMap fun (r, t) =>
          match prunedIdx hd hk t with
          | some t' => if prunedPar hd y ≠ t' then some (r, t') else none
          | none => none
      else [])
    toRoot_valid := by
      intro y e he
      rcases List.mem_append.mp he with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨⟨r, t⟩, hm, hres⟩ := List.mem_filterMap.mp h1
          have ⟨hsy, ht, _⟩ := b.toRoot_valid (prunedSrc hd y) _ hm
          cases ht' : prunedIdx hd hk t <;> simp [ht'] at hres
          rename_i t'
          by_cases hne : prunedPar hd y = t'
          · simp [hne] at hres
          · simp [hne] at hres
            cases hres
            exact ⟨hsy, mIdx_isRoot t t' ht ht', hne⟩
        · split at h2
          · rename_i h
            have hne : prunedPar hd y ≠ prunedFrom hd (compact hd hk) := by
              intro heq
              have hs := congrArg (prunedSrc hd) heq
              rw [prunedSrc_compact] at hs
              have hp : prunedSrc hd (prunedPar hd y) = b.parent (prunedSrc hd y) :=
                compactParent_source hd h.2.2.2.1
              exact h.2.2.2.2 (hp.symm.trans hs)
            rcases List.mem_append.mp h2 with hd' | hu'
            · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hd'
              exact ⟨h.2.2.2.1, by rw [prunedSrc_compact]; exact h.1, hne⟩
            · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hu'
              exact ⟨h.2.2.2.1, by rw [prunedSrc_compact]; exact h.1, hne⟩
          · cases h2
      · split at h3
        · rename_i h
          obtain ⟨⟨r, t⟩, hm, hres⟩ := List.mem_filterMap.mp h3
          have ht := (b.toRoot_valid drop _ hm).2.1
          cases ht' : prunedIdx hd hk t <;> simp [ht'] at hres
          rename_i t'
          by_cases hne : prunedPar hd y = t'
          · simp [hne] at hres
          · simp [hne] at hres
            cases hres
            exact ⟨h.2.2 ▸ h.1, mIdx_isRoot t t' ht ht', hne⟩
        · cases h3
    noms := b.noms.filterMap fun (a, u) => (prunedIdx hd hk u).map (a, ·)
    noms_valid := by
      intro q hq
      obtain ⟨⟨a, u⟩, hm, hres⟩ := List.mem_filterMap.mp hq
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp hres
      exact mIdx_isRoot u u' (b.noms_valid _ hm) hu'
    anons := b.anons.filterMap fun (k, u) => (prunedIdx hd hk u).map (k, ·)
    anons_valid := by
      intro q hq
      obtain ⟨⟨k, u⟩, hm, hres⟩ := List.mem_filterMap.mp hq
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp hres
      exact mIdx_isRoot u u' (b.anons_valid _ hm) hu'
    unequal := b.unequal.filterMap fun (u, v) =>
      match prunedIdx hd hk u, prunedIdx hd hk v with
      | some u', some v' => some (u', v')
      | _, _ => none
    nnBounds := b.nnBounds.filterMap fun (u, r, c, ts) =>
      if u = drop then none
      else (prunedIdx hd hk u).map fun u' => (u', r, c, ts.filterMap (prunedIdx hd hk))
    nnBounds_valid := by
      intro e he
      obtain ⟨⟨u, r, c, ts⟩, hm, hres⟩ := List.mem_filterMap.mp he
      by_cases hud : u = drop
      · simp [hud] at hres
      · simp only [hud, ↓reduceIte] at hres
        obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp hres
        have ⟨hur, hts⟩ := b.nnBounds_valid _ hm
        have hsu : prunedSrc hd u' = u := by
          obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hu'
          rw [prunedSrc_from, mergeIndex_source hd hk hp']; simp [hud]
        refine ⟨hsu.symm ▸ hur, fun o' ho' => ?_⟩
        obtain ⟨o, ho, ho'm⟩ := List.mem_filterMap.mp ho'
        have ⟨hor, holvl⟩ := hts o ho
        refine ⟨mIdx_isRoot o o' hor ho'm, ?_⟩
        obtain ⟨po, hpo, rfl⟩ := Option.map_eq_some_iff.mp ho'm
        rw [prunedSrc_from, mergeIndex_source hd hk hpo, hsu]
        split
        · subst o
          rcases hvalid with ⟨_, hkl⟩ | ⟨_, hdnf, _⟩
          · exact Nat.le_trans (hkl hor) holvl
          · rw [hor] at hdnf; cases hdnf
        · exact holvl
    blockedBy _ := none
    keyDisjoint := b.keyDisjoint.filterMap fun (r₁, r₂, dp) =>
      match prunedIdx hd hk r₁, prunedIdx hd hk r₂ with
      | some r₁', some r₂' => some (r₁', r₂', dp)
      | _, _ => none
    keyDisjoint_valid := by
      intro e he
      obtain ⟨⟨r₁, r₂, dp⟩, hm, hres⟩ := List.mem_filterMap.mp he
      have ⟨hr₁, hr₂⟩ := b.keyDisjoint_valid _ hm
      cases h1 : prunedIdx hd hk r₁ <;> cases h2 : prunedIdx hd hk r₂ <;> simp [h1, h2] at hres
      cases hres
      exact ⟨mIdx_isRoot r₁ _ hr₁ h1, mIdx_isRoot r₂ _ hr₂ h2⟩ }

private abbrev mergeSrc {b : BlockedForest} {keep drop : b.Node} {hd : drop ≠ 0}
    {hk : keep ∈ b.retained drop} {hvalid : b.MergeValid keep drop}
    (y : (b.mergeForest keep drop hd hk hvalid).Node) : b.Node :=
  prunedSrc hd y

private abbrev mergeIdx {b : BlockedForest} {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) (hvalid : b.MergeValid keep drop) (z : b.Node) :
    Option (b.mergeForest keep drop hd hk hvalid).Node :=
  prunedIdx hd hk z

private theorem mergeSrc_mem {b : BlockedForest} {keep drop : b.Node} {hd : drop ≠ 0}
    {hk : keep ∈ b.retained drop} {hvalid : b.MergeValid keep drop}
    (y : (b.mergeForest keep drop hd hk hvalid).Node) :
    mergeSrc y ∈ b.retained drop :=
  source_mem hd _

private theorem mergeSrc_inj {b : BlockedForest} {keep drop : b.Node} {hd : drop ≠ 0}
    {hk : keep ∈ b.retained drop} {hvalid : b.MergeValid keep drop}
    {x y : (b.mergeForest keep drop hd hk hvalid).Node}
    (h : mergeSrc x = mergeSrc y) : x = y :=
  prunedSrc_inj hd h

private theorem mergeIdx_kept {b : BlockedForest} {keep drop z : b.Node} {hd : drop ≠ 0}
    {hk : keep ∈ b.retained drop} {hvalid : b.MergeValid keep drop}
    (hz : z ∈ b.retained drop) :
    ∃ y, mergeIdx hd hk hvalid z = some y ∧ mergeSrc y = z := by
  refine ⟨prunedFrom hd (compact hd hz), ?_, prunedSrc_compact hd hz⟩
  unfold mergeIdx prunedIdx
  rw [mergeIndex_kept hd hk hz]; rfl

private theorem mergeIdx_drop {b : BlockedForest} {keep drop : b.Node} {hd : drop ≠ 0}
    {hk : keep ∈ b.retained drop} {hvalid : b.MergeValid keep drop} :
    ∃ y, mergeIdx hd hk hvalid drop = some y ∧ mergeSrc y = keep := by
  refine ⟨prunedFrom hd (compact hd hk), ?_, prunedSrc_compact hd hk⟩
  unfold mergeIdx prunedIdx
  rw [mergeIndex_drop hd hk]; rfl

private theorem mergeIdx_src {b : BlockedForest} {keep drop z : b.Node} {hd : drop ≠ 0}
    {hk : keep ∈ b.retained drop} {hvalid : b.MergeValid keep drop}
    {y : (b.mergeForest keep drop hd hk hvalid).Node}
    (h : mergeIdx hd hk hvalid z = some y) :
    mergeSrc y = if z = drop then keep else z := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  exact mergeIndex_source hd hk hp

private theorem mergeIdx_of_isRoot {b : BlockedForest} {keep drop z : b.Node} {hd : drop ≠ 0}
    {hk : keep ∈ b.retained drop} {hvalid : b.MergeValid keep drop}
    (hz : b.isRoot z = true) :
    ∃ y, mergeIdx hd hk hvalid z = some y := by
  by_cases hzd : z = drop
  · subst hzd; obtain ⟨y, hy, _⟩ := mergeIdx_drop (hd := hd) (hk := hk) (hvalid := hvalid)
    exact ⟨y, hy⟩
  · obtain ⟨y, hy, _⟩ := mergeIdx_kept (hd := hd) (hk := hk) (hvalid := hvalid) (retained_of_isRoot hz hzd)
    exact ⟨y, hy⟩

private theorem mergeForest_child_iff {b : BlockedForest} {keep drop : b.Node} {hd : drop ≠ 0}
    {hk : keep ∈ b.retained drop} {hvalid : b.MergeValid keep drop}
    {u v : (b.mergeForest keep drop hd hk hvalid).Node} :
    (b.mergeForest keep drop hd hk hvalid).Child u v ↔ b.Child (mergeSrc u) (mergeSrc v) := by
  constructor
  · rintro ⟨hv, hp⟩
    refine ⟨hv, ?_⟩
    have := congrArg mergeSrc hp
    change mergeSrc ⟨(compactParent hd _).val, _⟩ = mergeSrc u at this
    have hc := compactParent_source hd hv
    exact hc.symm.trans this
  · rintro ⟨hv, hp⟩
    refine ⟨hv, mergeSrc_inj ?_⟩
    change source hd (compactParent hd ⟨v.val, _⟩) = mergeSrc u
    have hc := compactParent_source hd (y := ⟨v.val, by have := v.isLt; have := retained_pos hd; dsimp [mergeForest] at *; omega⟩) hv
    exact hc.trans hp

theorem mergeForest_depth {b : BlockedForest} {keep drop : b.Node} {hd : drop ≠ 0}
    {hk : keep ∈ b.retained drop} {hvalid : b.MergeValid keep drop}
    (y : (b.mergeForest keep drop hd hk hvalid).Node) :
    (b.mergeForest keep drop hd hk hvalid).depth y = b.depth (mergeSrc y) := by
  by_cases hr : b.isRoot (mergeSrc y) = true
  · have hr' : (b.mergeForest keep drop hd hk hvalid).isRoot y = true := hr
    rw [depth_root hr', depth_root hr]
  · have hnr : b.isRoot (mergeSrc y) = false := Bool.eq_false_iff.mpr hr
    have hc : (b.mergeForest keep drop hd hk hvalid).Child
        ((b.mergeForest keep drop hd hk hvalid).parent y) y := ⟨hnr, rfl⟩
    have hc' := mergeForest_child_iff.mp hc
    rw [depth_child hc, depth_child hc', mergeForest_depth]
termination_by y.val
decreasing_by exact (b.mergeForest keep drop hd hk hvalid).parent_lt y (Bool.eq_false_iff.mpr hr)

theorem mergeForest_realizes {b : BlockedForest} {i : Interpretation datatypeMap}
    {env : b.Node → i.Object} (hr : b.Realizes i env) {keep drop : b.Node}
    (hd : drop ≠ 0) (hk : keep ∈ b.retained drop) (hvalid : b.MergeValid keep drop)
    (heq : env keep = env drop) :
    (b.mergeForest keep drop hd hk hvalid).Realizes i (fun y => env (mergeSrc y)) := by
  have envIdx (z : b.Node) (y : (b.mergeForest keep drop hd hk hvalid).Node)
      (hm : mergeIdx hd hk hvalid z = some y) : env (mergeSrc y) = env z := by
    rw [mergeIdx_src hm]
    split
    · subst z; exact heq
    · rfl
  constructor
  case labels =>
    intro y c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hr.labels _ c h1
    · split at h2
      · rename_i hsy; change holds i (env (prunedSrc hd y)) c; rw [hsy, heq]; exact hr.labels drop c h2
      · cases h2
  case guards =>
    intro y g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hr.guards _ g h1
    · split at h2
      · rename_i hsy; change g.Holds i (env (prunedSrc hd y)); rw [hsy, heq]; exact hr.guards drop g h2
      · cases h2
  case unequal =>
    intro u v huv
    obtain ⟨⟨a, d⟩, hm, hres⟩ := List.mem_filterMap.mp huv
    cases ha : mergeIdx hd hk hvalid a <;> cases hd' : mergeIdx hd hk hvalid d <;>
      simp [ha, hd'] at hres
    cases hres
    rw [envIdx a _ ha, envIdx d _ hd']
    exact hr.unequal a d hm
  case noms =>
    intro a y hy
    obtain ⟨⟨a', u⟩, hm, hres⟩ := List.mem_filterMap.mp hy
    obtain ⟨u', hu', heq'⟩ := Option.map_eq_some_iff.mp hres
    cases heq'
    rw [envIdx u y hu']
    exact hr.noms a u hm
  case anons =>
    intro k y hy
    obtain ⟨⟨k', u⟩, hm, hres⟩ := List.mem_filterMap.mp hy
    obtain ⟨u', hu', heq'⟩ := Option.map_eq_some_iff.mp hres
    cases heq'
    rw [envIdx u y hu']
    exact hr.anons k u hm
  case nnBounds =>
    intro e he z hz hzc
    obtain ⟨⟨u, s, d, ts⟩, hm, hres⟩ := List.mem_filterMap.mp he
    by_cases hud : u = drop
    · simp [hud] at hres
    · simp only [hud, ↓reduceIte] at hres
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp hres
      rw [envIdx u u' hu'] at hz
      obtain ⟨o, ho, rfl⟩ := hr.nnBounds (u, s, d, ts) hm z hz hzc
      obtain ⟨o', ho'⟩ := mergeIdx_of_isRoot (hd := hd) (hk := hk) (hvalid := hvalid)
        ((b.nnBounds_valid _ hm).2 o ho).1
      exact ⟨o', List.mem_filterMap.mpr ⟨o, ho, ho'⟩, (envIdx o o' ho').symm⟩
  case keyDisjoint =>
    intro e he y
    obtain ⟨⟨r₁, r₂, dp⟩, hm, hres⟩ := List.mem_filterMap.mp he
    cases h1 : mergeIdx hd hk hvalid r₁ <;> cases h2 : mergeIdx hd hk hvalid r₂ <;>
      simp [h1, h2] at hres
    cases hres
    rw [envIdx r₁ _ h1, envIdx r₂ _ h2]
    exact hr.keyDisjoint (r₁, r₂, dp) hm y
  case edges =>
    have childHelper (s : OrientedRole) (u v : (b.mergeForest keep drop hd hk hvalid).Node)
        (hc : (b.mergeForest keep drop hd hk hvalid).Child u v)
        (hdwn : (b.mergeForest keep drop hd hk hvalid).Down s v) :
        holdsOriented i s (env (mergeSrc u)) (env (mergeSrc v)) := by
      have hcb := mergeForest_child_iff.mp hc
      have hor : b.Down s (mergeSrc v) ∨
          (if s.2 then s.1 ∈ mergeExtraUp b keep drop (mergeSrc v)
           else s.1 ∈ mergeExtraDown b keep drop (mergeSrc v)) := by
        rcases s with ⟨sn, _ | _⟩ <;> exact List.mem_append.mp hdwn
      rcases hor with hold | hextra
      · exact hr.edges s _ _ (.inr (.inr (.inl ⟨hcb, hold⟩)))
      · rcases s with ⟨sn, _ | _⟩
        · dsimp [mergeExtraDown] at hextra
          rcases List.mem_append.mp hextra with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · split at h1
                · rename_i h
                  have hpu : b.parent keep = mergeSrc u := (congrArg b.parent h.1).symm.trans hcb.2
                  have hcd : b.Child (mergeSrc u) drop := ⟨h.2.2.1, h.2.2.2.symm.trans hpu⟩
                  rw [h.1, heq]; exact hr.edges (sn, false) _ _ (.inr (.inr (.inl ⟨hcd, h1⟩)))
                · cases h1
              · split at h2
                · rename_i h
                  have hcd : b.Child (mergeSrc v) drop := ⟨h.1, h.2.1.symm⟩
                  have huk : mergeSrc u = keep := hcb.2.symm.trans h.2.2.2.2
                  rw [huk, heq]
                  exact (orientation_flip i (sn, false) _ _).mp
                    (hr.edges (sn, true) _ _ (.inr (.inr (.inl ⟨hcd, h2⟩))))
                · cases h2
            · split at h3
              · rename_i h
                obtain ⟨⟨trel, tt⟩, htm, htres⟩ := List.mem_filterMap.mp h3
                by_cases hcond : (tt == drop && trel.2) = true
                · simp only [hcond, ↓reduceIte, Option.some.injEq] at htres
                  subst htres
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  have huk : mergeSrc u = keep := hcb.2.symm.trans h.2.2
                  have he1 := hr.edges trel (mergeSrc v) tt (.inr (.inr (.inr (.inr (.inl htm)))))
                  have hte : env (mergeSrc u) = env tt := by rw [huk, heq, hcond.1]
                  rw [hte]
                  rcases trel with ⟨tn, _ | _⟩
                  · cases hcond.2
                  · exact (orientation_flip i (tn, false) _ _).mp he1
                · simp [hcond] at htres
              · cases h3
          · split at h4
            · rename_i h
              obtain ⟨⟨trel, tt⟩, htm, htres⟩ := List.mem_filterMap.mp h4
              by_cases hcond : (tt == b.parent keep && trel.2) = true
              · simp only [hcond, ↓reduceIte, Option.some.injEq] at htres
                subst htres
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                have hu : mergeSrc u = b.parent keep := hcb.2.symm.trans (congrArg b.parent h.2.1)
                have he1 := hr.edges trel drop tt (.inr (.inr (.inr (.inr (.inl htm)))))
                have hue : env (mergeSrc u) = env tt := by rw [hu, hcond.1]
                have hve : env (mergeSrc v) = env drop := by rw [h.2.1, heq]
                rw [hue, hve]
                rcases trel with ⟨tn, _ | _⟩
                · cases hcond.2
                · exact (orientation_flip i (tn, false) _ _).mp he1
              · simp [hcond] at htres
            · cases h4
        · dsimp [mergeExtraUp] at hextra
          rcases List.mem_append.mp hextra with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · split at h1
                · rename_i h
                  have hpu : b.parent keep = mergeSrc u := (congrArg b.parent h.1).symm.trans hcb.2
                  have hcd : b.Child (mergeSrc u) drop := ⟨h.2.2.1, h.2.2.2.symm.trans hpu⟩
                  rw [h.1, heq]; exact hr.edges (sn, true) _ _ (.inr (.inr (.inl ⟨hcd, h1⟩)))
                · cases h1
              · split at h2
                · rename_i h
                  have hcd : b.Child (mergeSrc v) drop := ⟨h.1, h.2.1.symm⟩
                  have huk : mergeSrc u = keep := hcb.2.symm.trans h.2.2.2.2
                  rw [huk, heq]
                  exact (orientation_flip i (sn, false) _ _).mpr
                    (hr.edges (sn, false) _ _ (.inr (.inr (.inl ⟨hcd, h2⟩))))
                · cases h2
            · split at h3
              · rename_i h
                obtain ⟨⟨trel, tt⟩, htm, htres⟩ := List.mem_filterMap.mp h3
                by_cases hcond : (tt == drop && !trel.2) = true
                · simp only [hcond, ↓reduceIte, Option.some.injEq] at htres
                  subst htres
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                  have huk : mergeSrc u = keep := hcb.2.symm.trans h.2.2
                  have he1 := hr.edges trel (mergeSrc v) tt (.inr (.inr (.inr (.inr (.inl htm)))))
                  have hte : env (mergeSrc u) = env tt := by rw [huk, heq, hcond.1]
                  rw [hte]
                  rcases trel with ⟨tn, _ | _⟩
                  · exact (orientation_flip i (tn, false) _ _).mpr he1
                  · cases hcond.2
                · simp [hcond] at htres
              · cases h3
          · split at h4
            · rename_i h
              obtain ⟨⟨trel, tt⟩, htm, htres⟩ := List.mem_filterMap.mp h4
              by_cases hcond : (tt == b.parent keep && !trel.2) = true
              · simp only [hcond, ↓reduceIte, Option.some.injEq] at htres
                subst htres
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                have hu : mergeSrc u = b.parent keep := hcb.2.symm.trans (congrArg b.parent h.2.1)
                have he1 := hr.edges trel drop tt (.inr (.inr (.inr (.inr (.inl htm)))))
                have hue : env (mergeSrc u) = env tt := by rw [hu, hcond.1]
                have hve : env (mergeSrc v) = env drop := by rw [h.2.1, heq]
                rw [hue, hve]
                rcases trel with ⟨tn, _ | _⟩
                · exact (orientation_flip i (tn, false) _ _).mpr he1
                · cases hcond.2
              · simp [hcond] at htres
            · cases h4
    intro s u v huv
    rcases huv with ⟨rfl, hl⟩ | ⟨hu, hv, hre⟩ | ⟨hc, hd'⟩ | ⟨hc, hd'⟩ | htr | htr
    · rcases List.mem_append.mp hl with h1 | h2
      · exact hr.edges s _ _ (.inl ⟨rfl, h1⟩)
      · split at h2
        · rename_i hsu
          have hsu' : mergeSrc u = keep := hsu
          rcases List.mem_append.mp h2 with hdl | hex
          · rw [hsu', heq]; exact hr.edges s drop drop (.inl ⟨rfl, hdl⟩)
          · unfold mergeExtraLoops at hex
            rcases List.mem_append.mp hex with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · split at h1
                · obtain ⟨⟨rn, a, d⟩, hrm, hres⟩ := List.mem_filterMap.mp h1
                  by_cases hcond : ((a == keep && d == drop) || (a == drop && d == keep)) = true
                  · simp only [hcond, ↓reduceIte, Option.some.injEq] at hres
                    have he1 := hr.edges (rn, false) a d
                      (.inr (.inl ⟨(b.rootEdges_valid _ hrm).1, (b.rootEdges_valid _ hrm).2.1, hrm⟩))
                    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
                    rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · rw [hsu']; rcases s with ⟨sn, _ | _⟩ <;> (dsimp at hres; subst hres; simpa [heq, holdsOriented] using he1)
                    · rw [hsu']; rcases s with ⟨sn, _ | _⟩ <;> (dsimp at hres; subst hres; simpa [heq, holdsOriented] using he1)
                  · simp [hcond] at hres
                · cases h1
              · split at h2
                · rename_i h
                  have hcd : b.Child keep drop := ⟨h.1, h.2⟩
                  rcases List.mem_append.mp h2 with hdn | hup
                  · have he1 := hr.edges (s.1, false) keep drop (.inr (.inr (.inl ⟨hcd, hdn⟩)))
                    rw [hsu']; rcases s with ⟨sn, _ | _⟩ <;> simpa [heq, holdsOriented] using he1
                  · have he1 := hr.edges (s.1, true) keep drop (.inr (.inr (.inl ⟨hcd, hup⟩)))
                    rw [hsu']; rcases s with ⟨sn, _ | _⟩ <;> simpa [heq, holdsOriented] using he1
                · cases h2
            · split at h3
              · obtain ⟨⟨trel, tt⟩, htm, htres⟩ := List.mem_filterMap.mp h3
                by_cases htk : (tt == keep) = true
                · simp only [htk, ↓reduceIte, Option.some.injEq] at htres
                  have ht : tt = keep := beq_iff_eq.mp htk
                  have he1 := hr.edges trel drop tt (.inr (.inr (.inr (.inr (.inl htm)))))
                  rw [ht, ← heq] at he1
                  rw [hsu']
                  rcases trel with ⟨tn, _ | _⟩ <;> rcases s with ⟨sn, _ | _⟩ <;>
                    (dsimp at htres; subst htres; simpa [holdsOriented] using he1)
                · simp [htk] at htres
              · cases h3
        · cases h2
    · have rootHelper (sn : IRI) (a c : (b.mergeForest keep drop hd hk hvalid).Node)
          (h : (sn, a, c) ∈ (b.mergeForest keep drop hd hk hvalid).rootEdges) :
          holdsOriented i (sn, false) (env (mergeSrc a)) (env (mergeSrc c)) := by
        rcases List.mem_append.mp h with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨⟨rn, x, y⟩, hrm, hres⟩ := List.mem_filterMap.mp h1
            cases hx : mergeIdx hd hk hvalid x <;> cases hy : mergeIdx hd hk hvalid y <;>
              simp [hx, hy] at hres
            obtain ⟨_, h1⟩ := ite_none_some_eq_some hres; cases h1
            rw [envIdx x _ hx, envIdx y _ hy]
            exact hr.edges (sn, false) x y
              (.inr (.inl ⟨(b.rootEdges_valid _ hrm).1, (b.rootEdges_valid _ hrm).2.1, hrm⟩))
          · split at h2
            · rename_i hcond
              have hcd : b.Child (b.parent drop) drop := ⟨hcond.2.1, rfl⟩
              rcases List.mem_append.mp h2 with hdn | hup
              · obtain ⟨rn, hrm, heq'⟩ := List.mem_map.mp hdn
                cases heq'
                dsimp only [mergeSrc]
                rw [prunedSrc_compact, prunedSrc_compact, heq]
                exact hr.edges (sn, false) (b.parent drop) drop (.inr (.inr (.inl ⟨hcd, hrm⟩)))
              · obtain ⟨rn, hrm, heq'⟩ := List.mem_map.mp hup
                cases heq'
                dsimp only [mergeSrc]
                rw [prunedSrc_compact, prunedSrc_compact, heq]
                exact (orientation_flip i (sn, false) _ _).mp
                  (hr.edges (sn, true) (b.parent drop) drop (.inr (.inr (.inl ⟨hcd, hrm⟩))))
            · cases h2
        · split at h3
          · obtain ⟨⟨trel, tt⟩, htm, hres⟩ := List.mem_filterMap.mp h3
            cases ht : mergeIdx hd hk hvalid tt <;> simp [ht] at hres
            obtain ⟨_, heq'⟩ := ite_none_some_eq_some hres
            have he1 := hr.edges trel drop tt (.inr (.inr (.inr (.inr (.inl htm)))))
            rcases trel with ⟨tn, _ | _⟩ <;> simp at heq'
            · obtain ⟨rfl, rfl, rfl⟩ := heq'
              dsimp only [mergeSrc]
              rw [prunedSrc_compact, heq, envIdx tt _ ht]; exact he1
            · obtain ⟨rfl, rfl, rfl⟩ := heq'
              dsimp only [mergeSrc]
              rw [prunedSrc_compact, heq, envIdx tt _ ht]
              exact (orientation_flip i (sn, false) _ _).mp he1
          · cases h3
      rcases s with ⟨sn, _ | _⟩
      · exact rootHelper sn u v hre
      · exact (orientation_flip i (sn, false) _ _).mpr (rootHelper sn v u hre)
    · exact childHelper s u v hc hd'
    · exact (orientation_flip i s _ _).mp (childHelper (converse s) v u hc hd')
    · have toRootHelper (s' : OrientedRole) (a c : (b.mergeForest keep drop hd hk hvalid).Node)
          (h : (s', c) ∈ (b.mergeForest keep drop hd hk hvalid).toRoot a) :
          holdsOriented i s' (env (mergeSrc a)) (env (mergeSrc c)) := by
        rcases List.mem_append.mp h with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨⟨trel, tt⟩, htm, hres⟩ := List.mem_filterMap.mp h1
            cases ht : mergeIdx hd hk hvalid tt <;> simp [ht] at hres
            obtain ⟨_, h1⟩ := ite_none_some_eq_some hres; cases h1
            rw [envIdx tt _ ht]
            exact hr.edges s' (mergeSrc a) tt (.inr (.inr (.inr (.inr (.inl htm)))))
          · split at h2
            · rename_i hcond
              have hcd : b.Child (mergeSrc a) drop := ⟨hcond.2.1, hcond.2.2.1.symm⟩
              rcases List.mem_append.mp h2 with hdn | hup
              · obtain ⟨rn, hrm, heq'⟩ := List.mem_map.mp hdn
                cases heq'
                dsimp only [mergeSrc]
                rw [prunedSrc_compact, heq]
                exact hr.edges (rn, false) (prunedSrc hd a) drop (.inr (.inr (.inl ⟨hcd, hrm⟩)))
              · obtain ⟨rn, hrm, heq'⟩ := List.mem_map.mp hup
                cases heq'
                dsimp only [mergeSrc]
                rw [prunedSrc_compact, heq]
                exact hr.edges (rn, true) (prunedSrc hd a) drop (.inr (.inr (.inl ⟨hcd, hrm⟩)))
            · cases h2
        · split at h3
          · rename_i hcond
            obtain ⟨⟨trel, tt⟩, htm, hres⟩ := List.mem_filterMap.mp h3
            cases ht : mergeIdx hd hk hvalid tt <;> simp [ht] at hres
            obtain ⟨_, h1⟩ := ite_none_some_eq_some hres; cases h1
            have hae : env (mergeSrc a) = env drop := by dsimp only [mergeSrc]; rw [hcond.2.2, heq]
            rw [hae, envIdx tt _ ht]
            exact hr.edges s' drop tt (.inr (.inr (.inr (.inr (.inl htm)))))
          · cases h3
      exact toRootHelper s u v htr
    · have toRootHelper (s' : OrientedRole) (a c : (b.mergeForest keep drop hd hk hvalid).Node)
          (h : (s', c) ∈ (b.mergeForest keep drop hd hk hvalid).toRoot a) :
          holdsOriented i s' (env (mergeSrc a)) (env (mergeSrc c)) := by
        rcases List.mem_append.mp h with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨⟨trel, tt⟩, htm, hres⟩ := List.mem_filterMap.mp h1
            cases ht : mergeIdx hd hk hvalid tt <;> simp [ht] at hres
            obtain ⟨_, h1⟩ := ite_none_some_eq_some hres; cases h1
            rw [envIdx tt _ ht]
            exact hr.edges s' (mergeSrc a) tt (.inr (.inr (.inr (.inr (.inl htm)))))
          · split at h2
            · rename_i hcond
              have hcd : b.Child (mergeSrc a) drop := ⟨hcond.2.1, hcond.2.2.1.symm⟩
              rcases List.mem_append.mp h2 with hdn | hup
              · obtain ⟨rn, hrm, heq'⟩ := List.mem_map.mp hdn
                cases heq'
                dsimp only [mergeSrc]
                rw [prunedSrc_compact, heq]
                exact hr.edges (rn, false) (prunedSrc hd a) drop (.inr (.inr (.inl ⟨hcd, hrm⟩)))
              · obtain ⟨rn, hrm, heq'⟩ := List.mem_map.mp hup
                cases heq'
                dsimp only [mergeSrc]
                rw [prunedSrc_compact, heq]
                exact hr.edges (rn, true) (prunedSrc hd a) drop (.inr (.inr (.inl ⟨hcd, hrm⟩)))
            · cases h2
        · split at h3
          · rename_i hcond
            obtain ⟨⟨trel, tt⟩, htm, hres⟩ := List.mem_filterMap.mp h3
            cases ht : mergeIdx hd hk hvalid tt <;> simp [ht] at hres
            obtain ⟨_, h1⟩ := ite_none_some_eq_some hres; cases h1
            have hae : env (mergeSrc a) = env drop := by dsimp only [mergeSrc]; rw [hcond.2.2, heq]
            rw [hae, envIdx tt _ ht]
            exact hr.edges s' drop tt (.inr (.inr (.inr (.inr (.inl htm)))))
          · cases h3
      exact (orientation_flip i s _ _).mp (toRootHelper (converse s) v u htr)

theorem mergeForest_within {b : BlockedForest} {rank : Rank} {p : Problem}
    (hw : b.Within rank p) {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) (hvalid : b.MergeValid keep drop) :
    (b.mergeForest keep drop hd hk hvalid).Within rank p := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro y c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hw.labels _ h1
    · split at h2
      · exact hw.labels drop h2
      · cases h2
  · intro y g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hw.guards _ h1
    · split at h2
      · exact hw.guards drop h2
      · cases h2
  · intro y
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact (hw.roles.1 _).1 h1
      · unfold mergeExtraDown at h2
        rcases List.mem_append.mp h2 with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with ha | hb
            · split at ha; exact (hw.roles.1 drop).1 ha; cases ha
            · split at hb; exact (hw.roles.1 drop).2.1 hb; cases hb
          · split at h3
            · obtain ⟨⟨s, t⟩, hm, hres⟩ := List.mem_filterMap.mp h3
              by_cases hc : (t == drop && s.2) = true
              · simp only [hc, ↓reduceIte, Option.some.injEq] at hres; exact hres ▸ hw.roles.2.2 _ (s, t) hm
              · simp [hc] at hres
            · cases h3
        · split at h4
          · obtain ⟨⟨s, t⟩, hm, hres⟩ := List.mem_filterMap.mp h4
            by_cases hc : (t == b.parent keep && s.2) = true
            · simp only [hc, ↓reduceIte, Option.some.injEq] at hres; exact hres ▸ hw.roles.2.2 drop (s, t) hm
            · simp [hc] at hres
          · cases h4
    · intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact (hw.roles.1 _).2.1 h1
      · unfold mergeExtraUp at h2
        rcases List.mem_append.mp h2 with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with ha | hb
            · split at ha; exact (hw.roles.1 drop).2.1 ha; cases ha
            · split at hb; exact (hw.roles.1 drop).1 hb; cases hb
          · split at h3
            · obtain ⟨⟨s, t⟩, hm, hres⟩ := List.mem_filterMap.mp h3
              by_cases hc : (t == drop && !s.2) = true
              · simp only [hc, ↓reduceIte, Option.some.injEq] at hres; exact hres ▸ hw.roles.2.2 _ (s, t) hm
              · simp [hc] at hres
            · cases h3
        · split at h4
          · obtain ⟨⟨s, t⟩, hm, hres⟩ := List.mem_filterMap.mp h4
            by_cases hc : (t == b.parent keep && !s.2) = true
            · simp only [hc, ↓reduceIte, Option.some.injEq] at hres; exact hres ▸ hw.roles.2.2 drop (s, t) hm
            · simp [hc] at hres
          · cases h4
    · intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact (hw.roles.1 _).2.2 h1
      · split at h2
        · rcases List.mem_append.mp h2 with ha | hb
          · exact (hw.roles.1 drop).2.2 ha
          · unfold mergeExtraLoops at hb
            rcases List.mem_append.mp hb with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · split at h1
                · obtain ⟨⟨rn, u, v⟩, hm, hres⟩ := List.mem_filterMap.mp h1
                  by_cases hc : ((u == keep && v == drop) || (u == drop && v == keep)) = true
                  · simp only [hc, ↓reduceIte, Option.some.injEq] at hres; exact hres ▸ hw.roles.2.1 (rn, u, v) hm
                  · simp [hc] at hres
                · cases h1
              · split at h2
                · exact (List.mem_append.mp h2).elim (fun h => (hw.roles.1 drop).1 h) (fun h => (hw.roles.1 drop).2.1 h)
                · cases h2
            · split at h3
              · obtain ⟨⟨s, t⟩, hm, hres⟩ := List.mem_filterMap.mp h3
                by_cases hc : (t == keep) = true
                · simp only [hc, ↓reduceIte, Option.some.injEq] at hres; exact hres ▸ hw.roles.2.2 drop (s, t) hm
                · simp [hc] at hres
              · cases h3
        · cases h2
  · intro e he
    rcases List.mem_append.mp he with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨e0, hm, hres⟩ := List.mem_filterMap.mp h1
        cases hu : mergeIdx hd hk hvalid e0.2.1 <;> cases hv : mergeIdx hd hk hvalid e0.2.2 <;>
          simp [hu, hv] at hres
        obtain ⟨_, h1⟩ := ite_none_some_eq_some hres; cases h1; exact hw.roles.2.1 e0 hm
      · split at h2
        · rcases List.mem_append.mp h2 with hdn | hup
          · obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hdn; exact (hw.roles.1 drop).1 hm
          · obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hup; exact (hw.roles.1 drop).2.1 hm
        · cases h2
    · split at h3
      · obtain ⟨e0, hm, hres⟩ := List.mem_filterMap.mp h3
        cases ht : mergeIdx hd hk hvalid e0.2 <;> simp [ht] at hres
        obtain ⟨_, h1⟩ := ite_none_some_eq_some hres; cases h1; cases e0.1.2 <;> exact hw.roles.2.2 drop e0 hm
      · cases h3
  · intro y e he
    rcases List.mem_append.mp he with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨e0, hm, hres⟩ := List.mem_filterMap.mp h1
        cases ht : mergeIdx hd hk hvalid e0.2 <;> simp [ht] at hres
        obtain ⟨_, h1⟩ := ite_none_some_eq_some hres; cases h1; exact hw.roles.2.2 _ e0 hm
      · split at h2
        · rcases List.mem_append.mp h2 with hdn | hup
          · obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hdn; exact (hw.roles.1 drop).1 hm
          · obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hup; exact (hw.roles.1 drop).2.1 hm
        · cases h2
    · split at h3
      · obtain ⟨e0, hm, hres⟩ := List.mem_filterMap.mp h3
        cases ht : mergeIdx hd hk hvalid e0.2 <;> simp [ht] at hres
        obtain ⟨_, h1⟩ := ite_none_some_eq_some hres; cases h1; exact hw.roles.2.2 drop e0 hm
      · cases h3

theorem mergeForest_bindings {b : BlockedForest} {p : Problem}
    (hb : b.BindingsValid p) {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) (hvalid : b.MergeValid keep drop) :
    (b.mergeForest keep drop hd hk hvalid).BindingsValid p := by
  constructor
  · intro a ha
    obtain ⟨u, hu⟩ := hb.nomComplete a ha
    obtain ⟨u', hu'⟩ := mergeIdx_of_isRoot (hd := hd) (hk := hk) (hvalid := hvalid) (b.noms_valid _ hu)
    refine ⟨u', List.mem_filterMap.mpr ⟨(a, u), hu, ?_⟩⟩
    change Option.map (a, ·) (mergeIdx hd hk hvalid u) = some (a, u')
    rw [hu']; rfl
  · intro k hk'
    obtain ⟨u, hu⟩ := hb.anonComplete k hk'
    obtain ⟨u', hu'⟩ := mergeIdx_of_isRoot (hd := hd) (hk := hk) (hvalid := hvalid) (b.anons_valid _ hu)
    refine ⟨u', List.mem_filterMap.mpr ⟨(k, u), hu, ?_⟩⟩
    change Option.map (k, ·) (mergeIdx hd hk hvalid u) = some (k, u')
    rw [hu']; rfl
  · intro a r₁ r₂ h1 h2
    obtain ⟨⟨a1, u1⟩, hu1, hr1⟩ := List.mem_filterMap.mp h1
    obtain ⟨⟨a2, u2⟩, hu2, hr2⟩ := List.mem_filterMap.mp h2
    obtain ⟨x1, hx1, he1⟩ := Option.map_eq_some_iff.mp hr1
    obtain ⟨x2, hx2, he2⟩ := Option.map_eq_some_iff.mp hr2
    cases he1; cases he2
    obtain rfl := hb.nomFunctional _ u1 u2 hu1 hu2
    exact Option.some.inj (hx1.symm.trans hx2)
  · intro k r₁ r₂ h1 h2
    obtain ⟨⟨k1, u1⟩, hu1, hr1⟩ := List.mem_filterMap.mp h1
    obtain ⟨⟨k2, u2⟩, hu2, hr2⟩ := List.mem_filterMap.mp h2
    obtain ⟨x1, hx1, he1⟩ := Option.map_eq_some_iff.mp hr1
    obtain ⟨x2, hx2, he2⟩ := Option.map_eq_some_iff.mp hr2
    cases he1; cases he2
    obtain rfl := hb.anonFunctional _ u1 u2 hu1 hu2
    exact Option.some.inj (hx1.symm.trans hx2)

theorem mergeForest_geom {b : BlockedForest} {rank : Rank} {p : Problem}
    (hg : b.ForestGeom rank p) {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) (hvalid : b.MergeValid keep drop)
    (hbr : b.isRoot keep = true → b.isRoot drop = false →
      b.isRoot (b.parent drop) = false → b.parent (b.parent drop) ≠ keep →
      b.depth (b.parent drop) + b.nomLevel keep ≤ sroiqMaxDepth rank p) :
    (b.mergeForest keep drop hd hk hvalid).ForestGeom rank p := by
  have nomLeIdx : ∀ z y, b.isRoot z = true → mergeIdx hd hk hvalid z = some y →
      b.nomLevel (mergeSrc y) ≤ b.nomLevel z := by
    intro z y hzr hm
    rw [mergeIdx_src hm]
    split
    · subst z
      rcases hvalid with ⟨_, hle⟩ | ⟨_, hdnf, _⟩
      · exact hle hzr
      · rw [hzr] at hdnf; cases hdnf
    · exact Nat.le_refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change b.nomLevel (source hd ⟨0, retained_pos hd⟩) = 0
    rw [source_zero hd]; exact hg.nomLevel0
  · intro a y hy
    obtain ⟨⟨a', u⟩, hm, hres⟩ := List.mem_filterMap.mp hy
    obtain ⟨u', hu', heq⟩ := Option.map_eq_some_iff.mp hres
    cases heq
    have hle := nomLeIdx u y (b.noms_valid _ hm) hu'
    have hz := hg.boundNomZero a u hm
    change b.nomLevel (mergeSrc y) = 0
    omega
  · intro k y hy
    obtain ⟨⟨k', u⟩, hm, hres⟩ := List.mem_filterMap.mp hy
    obtain ⟨u', hu', heq⟩ := Option.map_eq_some_iff.mp hres
    cases heq
    have hle := nomLeIdx u y (b.anons_valid _ hm) hu'
    have hz := hg.boundAnonZero k u hm
    change b.nomLevel (mergeSrc y) = 0
    omega
  · intro y; rw [mergeForest_depth]; exact hg.depthBound _
  · intro y hy; exact hg.nomLevelBound _ hy
  · intro y e he
    rw [mergeForest_depth]
    rcases List.mem_append.mp he with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨⟨r, t⟩, hm, hres⟩ := List.mem_filterMap.mp h1
        cases ht : mergeIdx hd hk hvalid t <;> simp [ht] at hres
        obtain ⟨_, h1⟩ := ite_none_some_eq_some hres; cases h1
        have hle := nomLeIdx t _ (b.toRoot_valid _ _ hm).2.1 ht
        have htb := hg.toRootBound (mergeSrc y) (r, t) hm
        change b.depth (mergeSrc y) + b.nomLevel (mergeSrc _) ≤ sroiqMaxDepth rank p
        dsimp only at htb ⊢; omega
      · split at h2
        · rename_i h
          rcases List.mem_append.mp h2 with hdn | hup
          · obtain ⟨rn, _, rfl⟩ := List.mem_map.mp hdn
            change b.depth (prunedSrc hd y) + b.nomLevel (prunedSrc hd (prunedFrom hd (compact hd hk))) ≤ sroiqMaxDepth rank p
            rw [prunedSrc_compact, h.2.2.1]
            exact hbr h.1 h.2.1 (h.2.2.1 ▸ h.2.2.2.1) (h.2.2.1 ▸ h.2.2.2.2)
          · obtain ⟨rn, _, rfl⟩ := List.mem_map.mp hup
            change b.depth (prunedSrc hd y) + b.nomLevel (prunedSrc hd (prunedFrom hd (compact hd hk))) ≤ sroiqMaxDepth rank p
            rw [prunedSrc_compact, h.2.2.1]
            exact hbr h.1 h.2.1 (h.2.2.1 ▸ h.2.2.2.1) (h.2.2.1 ▸ h.2.2.2.2)
        · cases h2
    · split at h3
      · rename_i h
        obtain ⟨⟨r, t⟩, hm, hres⟩ := List.mem_filterMap.mp h3
        cases ht : mergeIdx hd hk hvalid t <;> simp [ht] at hres
        obtain ⟨_, h1⟩ := ite_none_some_eq_some hres; cases h1
        have hle := nomLeIdx t _ (b.toRoot_valid drop _ hm).2.1 ht
        have htb := hg.toRootBound drop (r, t) hm
        have hdk : b.depth keep ≤ b.depth drop := by
          rcases hvalid with ⟨hkr, _⟩ | ⟨_, _, hpar | hch | hgp⟩
          · rw [h.1] at hkr; cases hkr
          · have hc1 : b.Child (b.parent keep) keep := ⟨h.1, rfl⟩
            have hc2 : b.Child (b.parent drop) drop := ⟨h.2.1, rfl⟩
            rw [depth_child hc1, depth_child hc2, hpar]; exact Nat.le_refl _
          · exact Nat.le_of_lt (Anc.parent hch).depth_lt
          · have hc : b.Child (b.parent drop) drop := ⟨h.2.1, rfl⟩
            exact Nat.le_of_lt (Anc.step (.parent hgp) hc).depth_lt
        change b.depth (prunedSrc hd y) + b.nomLevel (mergeSrc _) ≤ sroiqMaxDepth rank p
        rw [h.2.2]; dsimp only at htb ⊢; omega
      · cases h3

theorem mergeForest_edge_transport {b : BlockedForest} {keep drop x y : b.Node}
    {hd : drop ≠ 0} {hk : keep ∈ b.retained drop} {hvalid : b.MergeValid keep drop}
    {r : OrientedRole}
    (hx : x ∈ b.retained drop)
    (hroot : b.isRoot x = true → b.isRoot y = true ∨ b.Child x y)
    (he : b.Edge r x y) :
    ∃ x' y', mergeIdx hd hk hvalid x = some x' ∧ mergeIdx hd hk hvalid y = some y' ∧
      (b.mergeForest keep drop hd hk hvalid).Edge r x' y' ∧
      ((b.mergeForest keep drop hd hk hvalid).isRoot x' = true →
        (b.mergeForest keep drop hd hk hvalid).isRoot y' = true ∨
        (b.mergeForest keep drop hd hk hvalid).Child x' y') := by
  obtain ⟨x', hx', hsx⟩ := mergeIdx_kept (hd := hd) (hk := hk) (hvalid := hvalid) hx
  have hkeepRootOfDropRoot : b.isRoot drop = true → b.isRoot keep = true := by
    intro hdr
    rcases hvalid with ⟨hkr, _⟩ | ⟨_, hdnf, _⟩
    · exact hkr
    · rw [hdr] at hdnf; cases hdnf
  have hy_cases : y ∈ b.retained drop ∨ y = drop := by
    by_cases hyd : y = drop
    · exact .inr hyd
    · refine .inl (mem_retained.mpr ⟨hyd, fun hanc => ?_⟩)
      rcases he with ⟨rfl, _⟩ | ⟨_, hyr, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | htr | htr
      · exact (mem_retained.mp hx).2 hanc
      · have hf := hanc.not_root_right; rw [hyr] at hf; cases hf
      · rcases (Anc.child_iff hc).mp hanc with rfl | ha
        · exact (mem_retained.mp hx).1 rfl
        · exact (mem_retained.mp hx).2 ha
      · exact (mem_retained.mp hx).2 (.step hanc hc)
      · have hf := hanc.not_root_right; rw [(b.toRoot_valid x _ htr).2.1] at hf; cases hf
      · rcases hroot (b.toRoot_valid y _ htr).2.1 with hyr | hcx
        · have hf := (b.toRoot_valid y _ htr).1; rw [hyr] at hf; cases hf
        · exact (b.toRoot_valid y _ htr).2.2 hcx.2
  rcases hy_cases with hy | hyd
  · obtain ⟨y', hy', hsy⟩ := mergeIdx_kept (hd := hd) (hk := hk) (hvalid := hvalid) hy
    refine ⟨x', y', hx', hy', ?_, ?_⟩
    · have hx'p : prunedIdx hd hk x = some x' := hx'
      have hy'p : prunedIdx hd hk y = some y' := hy'
      rcases he with ⟨rfl, hl⟩ | ⟨hxr, hyr, hre⟩ | ⟨hc, hdwn⟩ | ⟨hc, hdwn⟩ | htr | htr
      · obtain rfl : x' = y' := mergeSrc_inj (hsx.trans hsy.symm)
        refine .inl ⟨rfl, List.mem_append_left _ ?_⟩
        change r.1 ∈ b.loops (mergeSrc x'); rw [hsx]; exact hl
      · have hne : x' ≠ y' := by
          intro h; have := (hsx.symm.trans (congrArg mergeSrc h)).trans hsy
          rcases r with ⟨rn, _ | _⟩ <;> exact (b.rootEdges_valid _ hre).2.2 (by first | exact this | exact this.symm)
        refine .inr (.inl ⟨by change b.isRoot (mergeSrc x') = true; rw [hsx]; exact hxr,
          by change b.isRoot (mergeSrc y') = true; rw [hsy]; exact hyr, ?_⟩)
        rcases r with ⟨rn, _ | _⟩
        · exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_filterMap.mpr ⟨(rn, x, y), hre, by dsimp only; rw [hx'p, hy'p]; exact ite_eq_left hne⟩))
        · exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_filterMap.mpr ⟨(rn, y, x), hre, by dsimp only; rw [hy'p, hx'p]; exact ite_eq_left (Ne.symm hne)⟩))
      · refine .inr (.inr (.inl ⟨mergeForest_child_iff.mpr (by rw [hsx, hsy]; exact hc), ?_⟩))
        rcases r with ⟨rn, _ | _⟩
        · exact List.mem_append_left _ (by change rn ∈ b.down (mergeSrc y'); rw [hsy]; exact hdwn)
        · exact List.mem_append_left _ (by change rn ∈ b.up (mergeSrc y'); rw [hsy]; exact hdwn)
      · refine .inr (.inr (.inr (.inl ⟨mergeForest_child_iff.mpr (by rw [hsx, hsy]; exact hc), ?_⟩)))
        rcases r with ⟨rn, _ | _⟩
        · exact List.mem_append_left _ (by change rn ∈ b.up (mergeSrc x'); rw [hsx]; exact hdwn)
        · exact List.mem_append_left _ (by change rn ∈ b.down (mergeSrc x'); rw [hsx]; exact hdwn)
      · have hnp : prunedPar hd x' ≠ y' := by
          intro h
          have h1 := congrArg (prunedSrc hd) h
          have h2 : prunedSrc hd (prunedPar hd x') = b.parent x := by
            have := compactParent_source hd (y := prunedTo hd x') (by change b.isRoot (mergeSrc x') = false; rw [hsx]; exact (b.toRoot_valid x _ htr).1)
            exact this.trans (congrArg b.parent hsx)
          exact (b.toRoot_valid x _ htr).2.2 (h2.symm.trans (h1.trans hsy))
        exact .inr (.inr (.inr (.inr (.inl (List.mem_append_left _ (List.mem_append_left _
          (List.mem_filterMap.mpr ⟨(r, y), by change (r, y) ∈ b.toRoot (mergeSrc x'); rw [hsx]; exact htr,
            by dsimp only; rw [hy'p]; exact ite_eq_left hnp⟩)))))))
      · have hnp : prunedPar hd y' ≠ x' := by
          intro h
          have h1 := congrArg (prunedSrc hd) h
          have h2 : prunedSrc hd (prunedPar hd y') = b.parent y := by
            have := compactParent_source hd (y := prunedTo hd y') (by change b.isRoot (mergeSrc y') = false; rw [hsy]; exact (b.toRoot_valid y _ htr).1)
            exact this.trans (congrArg b.parent hsy)
          exact (b.toRoot_valid y _ htr).2.2 (h2.symm.trans (h1.trans hsx))
        exact .inr (.inr (.inr (.inr (.inr (List.mem_append_left _ (List.mem_append_left _
          (List.mem_filterMap.mpr ⟨(converse r, x), by change (converse r, x) ∈ b.toRoot (mergeSrc y'); rw [hsy]; exact htr,
            by dsimp only; rw [hx'p]; exact ite_eq_left hnp⟩)))))))
    · intro hxr'
      change b.isRoot (mergeSrc x') = true at hxr'
      rw [hsx] at hxr'
      rcases hroot hxr' with hyr | hc
      · exact .inl (by change b.isRoot (mergeSrc y') = true; rw [hsy]; exact hyr)
      · exact .inr (mergeForest_child_iff.mpr (by rw [hsx, hsy]; exact hc))
  · subst y
    obtain ⟨k', hk', hsk⟩ := mergeIdx_drop (hd := hd) (hk := hk) (hvalid := hvalid)
    have hx'p : prunedIdx hd hk x = some x' := hx'
    have hk'p : prunedIdx hd hk drop = some k' := hk'
    have hskp : prunedSrc hd k' = keep := hsk
    have hsxp : prunedSrc hd x' = x := hsx
    refine ⟨x', k', hx', hk', ?_, ?_⟩
    · rcases he with ⟨hxd, _⟩ | ⟨hxr, hdr, hre⟩ | ⟨hc, hdwn⟩ | ⟨hc, _⟩ | htr | htr
      · exact ((mem_retained.mp hx).1 hxd).elim
      · by_cases hxk : x = keep
        · obtain rfl : x' = k' := mergeSrc_inj (hsx.trans (hxk.trans hsk.symm))
          refine .inl ⟨rfl, List.mem_append_right _ ?_⟩
          change r.1 ∈ if prunedSrc hd x' = keep then b.loops drop ++ mergeExtraLoops b keep drop else []
          rw [hskp]; simp only [↓reduceIte]
          refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ ?_))
          simp only [hdr, ↓reduceIte]
          rcases r with ⟨rn, _ | _⟩
          · exact List.mem_filterMap.mpr ⟨(rn, keep, drop), hxk ▸ hre, by simp⟩
          · exact List.mem_filterMap.mpr ⟨(rn, drop, keep), hxk ▸ hre, by simp⟩
        · have hne : x' ≠ k' := fun h => hxk ((hsx.symm.trans (congrArg mergeSrc h)).trans hsk)
          refine .inr (.inl ⟨by change b.isRoot (mergeSrc x') = true; rw [hsx]; exact hxr,
            by change b.isRoot (mergeSrc k') = true; rw [hsk]; exact hkeepRootOfDropRoot hdr, ?_⟩)
          rcases r with ⟨rn, _ | _⟩
          · exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_filterMap.mpr ⟨(rn, x, drop), hre, by dsimp only; rw [hx'p, hk'p]; exact ite_eq_left hne⟩))
          · exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_filterMap.mpr ⟨(rn, drop, x), hre, by dsimp only; rw [hk'p, hx'p]; exact ite_eq_left (Ne.symm hne)⟩))
      · have hvalid' := hvalid
        rcases hvalid' with ⟨hkr, _⟩ | ⟨hknr, _, hpar | hch | hgp⟩
        · by_cases hxr : b.isRoot x = true
          · by_cases hxk : x = keep
            · obtain rfl : x' = k' := mergeSrc_inj (hsx.trans (hxk.trans hsk.symm))
              refine .inl ⟨rfl, List.mem_append_right _ ?_⟩
              change r.1 ∈ if prunedSrc hd x' = keep then b.loops drop ++ mergeExtraLoops b keep drop else []
              rw [hskp]; simp only [↓reduceIte]
              refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ ?_))
              have hp : b.parent drop = keep := hc.2.trans hxk
              simp only [hc.1, hp, and_self, ↓reduceIte]
              rcases r with ⟨rn, _ | _⟩
              · exact List.mem_append_left _ hdwn
              · exact List.mem_append_right _ hdwn
            · have hne : x' ≠ k' := fun h => hxk ((hsx.symm.trans (congrArg mergeSrc h)).trans hsk)
              refine .inr (.inl ⟨by change b.isRoot (mergeSrc x') = true; rw [hsx]; exact hxr,
                by change b.isRoot (mergeSrc k') = true; rw [hsk]; exact hkr, ?_⟩)
              have hcond : b.isRoot keep = true ∧ b.isRoot drop = false ∧
                  b.isRoot (b.parent drop) = true ∧ b.parent drop ≠ keep :=
                ⟨hkr, hc.1, hc.2.symm ▸ hxr, hc.2.symm ▸ hxk⟩
              have hx_eq : x' = prunedFrom hd (compact hd (retained_of_isRoot hcond.2.2.1
                  (fun heq => by rw [heq, hcond.2.1] at hcond; exact Bool.noConfusion hcond.2.2.1))) :=
                mergeSrc_inj (by rw [hsx, ← hc.2]; exact (prunedSrc_compact hd _).symm)
              have hk_eq : k' = prunedFrom hd (compact hd hk) :=
                mergeSrc_inj (by rw [hsk]; exact (prunedSrc_compact hd hk).symm)
              rcases r with ⟨rn, _ | _⟩
              · refine List.mem_append_left _ (List.mem_append_right _ ?_)
                dsimp only; rw [dite_eq_left hcond]
                exact List.mem_append_left _ (List.mem_map.mpr ⟨rn, hdwn, by rw [hx_eq, hk_eq]; rfl⟩)
              · refine List.mem_append_left _ (List.mem_append_right _ ?_)
                dsimp only; rw [dite_eq_left hcond]
                exact List.mem_append_right _ (List.mem_map.mpr ⟨rn, hdwn, by rw [hx_eq, hk_eq]; rfl⟩)
          · have hxnr : b.isRoot x = false := Bool.eq_false_iff.mpr hxr
            by_cases hpxk : b.parent x = keep
            · have hcx : b.Child keep x := ⟨hxnr, hpxk⟩
              refine .inr (.inr (.inr (.inl ⟨mergeForest_child_iff.mpr (by rw [hsk, hsx]; exact hcx), ?_⟩)))
              have hxk : x ≠ keep := fun h => by rw [h, hkr] at hxnr; cases hxnr
              have hcond : b.isRoot drop = false ∧ x = b.parent drop ∧ x ≠ keep ∧
                  b.isRoot x = false ∧ b.parent x = keep := ⟨hc.1, hc.2.symm, hxk, hxnr, hpxk⟩
              rcases r with ⟨rn, _ | _⟩
              · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
                change rn ∈ if b.isRoot drop = false ∧ prunedSrc hd x' = b.parent drop ∧ prunedSrc hd x' ≠ keep ∧
                    b.isRoot (prunedSrc hd x') = false ∧ b.parent (prunedSrc hd x') = keep then b.down drop else []
                rw [hsxp, ite_eq_left hcond]; exact hdwn
              · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
                change rn ∈ if b.isRoot drop = false ∧ prunedSrc hd x' = b.parent drop ∧ prunedSrc hd x' ≠ keep ∧
                    b.isRoot (prunedSrc hd x') = false ∧ b.parent (prunedSrc hd x') = keep then b.up drop else []
                rw [hsxp, ite_eq_left hcond]; exact hdwn
            · have hcond : b.isRoot keep = true ∧ b.isRoot drop = false ∧ x = b.parent drop ∧
                  b.isRoot x = false ∧ b.parent x ≠ keep := ⟨hkr, hc.1, hc.2.symm, hxnr, hpxk⟩
              have hk_eq : k' = prunedFrom hd (compact hd hk) :=
                mergeSrc_inj (by rw [hsk]; exact (prunedSrc_compact hd hk).symm)
              refine .inr (.inr (.inr (.inr (.inl (List.mem_append_left _ (List.mem_append_right _ ?_))))))
              have hmem : (r, prunedFrom hd (compact hd hk)) ∈
                  (if _ : b.isRoot keep = true ∧ b.isRoot drop = false ∧ prunedSrc hd x' = b.parent drop ∧
                      b.isRoot (prunedSrc hd x') = false ∧ b.parent (prunedSrc hd x') ≠ keep then
                    let k' := prunedFrom hd (compact hd hk)
                    (b.down drop).map (fun r => ((r, false), k')) ++ (b.up drop).map (fun r => ((r, true), k'))
                  else []) := by
                rw [hsxp, dite_eq_left hcond]
                rcases r with ⟨rn, _ | _⟩
                · exact List.mem_append_left _ (List.mem_map.mpr ⟨rn, hdwn, rfl⟩)
                · exact List.mem_append_right _ (List.mem_map.mpr ⟨rn, hdwn, rfl⟩)
              rw [hk_eq]; exact hmem
        · have hck : b.Child x keep := ⟨hknr, hpar.trans hc.2⟩
          refine .inr (.inr (.inl ⟨mergeForest_child_iff.mpr (by rw [hsx, hsk]; exact hck), ?_⟩))
          have hcond : keep = keep ∧ b.isRoot keep = false ∧ b.isRoot drop = false ∧
              b.parent keep = b.parent drop := ⟨rfl, hknr, hc.1, hpar⟩
          rcases r with ⟨rn, _ | _⟩
          · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
            change rn ∈ if prunedSrc hd k' = keep ∧ b.isRoot keep = false ∧ b.isRoot drop = false ∧
                b.parent keep = b.parent drop then b.down drop else []
            rw [hskp, ite_eq_left hcond]; exact hdwn
          · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
            change rn ∈ if prunedSrc hd k' = keep ∧ b.isRoot keep = false ∧ b.isRoot drop = false ∧
                b.parent keep = b.parent drop then b.up drop else []
            rw [hskp, ite_eq_left hcond]; exact hdwn
        · have hxk : x = keep := hc.2.symm.trans hch.2
          obtain rfl : x' = k' := mergeSrc_inj (hsx.trans (hxk.trans hsk.symm))
          refine .inl ⟨rfl, List.mem_append_right _ ?_⟩
          change r.1 ∈ if prunedSrc hd x' = keep then b.loops drop ++ mergeExtraLoops b keep drop else []
          rw [hskp]; simp only [↓reduceIte]
          refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ ?_))
          simp only [hc.1, hch.2, and_self, ↓reduceIte]
          rcases r with ⟨rn, _ | _⟩
          · exact List.mem_append_left _ hdwn
          · exact List.mem_append_right _ hdwn
        · have hcx : b.Child keep x := hc.2.symm ▸ hgp
          have hxk : x ≠ keep := fun h => Nat.lt_irrefl _ (h ▸ child_lt hcx)
          refine .inr (.inr (.inr (.inl ⟨mergeForest_child_iff.mpr (by rw [hsk, hsx]; exact hcx), ?_⟩)))
          have hcond : b.isRoot drop = false ∧ x = b.parent drop ∧ x ≠ keep ∧
              b.isRoot x = false ∧ b.parent x = keep := ⟨hc.1, hc.2.symm, hxk, hcx.1, hcx.2⟩
          rcases r with ⟨rn, _ | _⟩
          · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
            change rn ∈ if b.isRoot drop = false ∧ prunedSrc hd x' = b.parent drop ∧ prunedSrc hd x' ≠ keep ∧
                b.isRoot (prunedSrc hd x') = false ∧ b.parent (prunedSrc hd x') = keep then b.down drop else []
            rw [hsxp, ite_eq_left hcond]; exact hdwn
          · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
            change rn ∈ if b.isRoot drop = false ∧ prunedSrc hd x' = b.parent drop ∧ prunedSrc hd x' ≠ keep ∧
                b.isRoot (prunedSrc hd x') = false ∧ b.parent (prunedSrc hd x') = keep then b.up drop else []
            rw [hsxp, ite_eq_left hcond]; exact hdwn
      · exact ((mem_retained.mp hx).2 (.parent hc)).elim
      · have ⟨hxnr, hdr, _⟩ := b.toRoot_valid x _ htr
        have hkr : b.isRoot keep = true := hkeepRootOfDropRoot hdr
        by_cases hpxk : b.parent x = keep
        · have hcx : b.Child keep x := ⟨hxnr, hpxk⟩
          refine .inr (.inr (.inr (.inl ⟨mergeForest_child_iff.mpr (by rw [hsk, hsx]; exact hcx), ?_⟩)))
          have hcond : b.isRoot drop = true ∧ b.isRoot x = false ∧ b.parent x = keep := ⟨hdr, hxnr, hpxk⟩
          rcases r with ⟨rn, _ | _⟩
          · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ ?_))
            change rn ∈ if b.isRoot drop = true ∧ b.isRoot (prunedSrc hd x') = false ∧
                b.parent (prunedSrc hd x') = keep then _ else []
            rw [hsxp, ite_eq_left hcond]
            exact List.mem_filterMap.mpr ⟨((rn, false), drop), htr, by simp⟩
          · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ ?_))
            change rn ∈ if b.isRoot drop = true ∧ b.isRoot (prunedSrc hd x') = false ∧
                b.parent (prunedSrc hd x') = keep then _ else []
            rw [hsxp, ite_eq_left hcond]
            exact List.mem_filterMap.mpr ⟨((rn, true), drop), htr, by simp⟩
        · have hnp : prunedPar hd x' ≠ k' := by
            intro h
            have h1 := congrArg (prunedSrc hd) h
            have h2 : prunedSrc hd (prunedPar hd x') = b.parent x := by
              have := compactParent_source hd (y := prunedTo hd x') (by change b.isRoot (mergeSrc x') = false; rw [hsx]; exact hxnr)
              exact this.trans (congrArg b.parent hsx)
            exact hpxk (h2.symm.trans (h1.trans hsk))
          exact .inr (.inr (.inr (.inr (.inl (List.mem_append_left _ (List.mem_append_left _
            (List.mem_filterMap.mpr ⟨(r, drop), by change (r, drop) ∈ b.toRoot (mergeSrc x'); rw [hsx]; exact htr,
              by dsimp only; rw [hk'p]; exact ite_eq_left hnp⟩)))))))
      · have ⟨hdnr, hxr, _⟩ := b.toRoot_valid drop _ htr
        rcases hroot hxr with hdr | hcx
        · rw [hdnr] at hdr; cases hdr
        · exact ((b.toRoot_valid drop _ htr).2.2 hcx.2).elim
    · intro hxr'
      change b.isRoot (mergeSrc x') = true at hxr'
      rw [hsx] at hxr'
      rcases hroot hxr' with hdr | hcd
      · exact .inl (by change b.isRoot (mergeSrc k') = true; rw [hsk]; exact hkeepRootOfDropRoot hdr)
      · have hvalid' := hvalid
        rcases hvalid' with ⟨hkr, _⟩ | ⟨hknr, _, hpar | hch | hgp⟩
        · exact .inl (by change b.isRoot (mergeSrc k') = true; rw [hsk]; exact hkr)
        · exact .inr (mergeForest_child_iff.mpr (by rw [hsx, hsk]; exact ⟨hknr, hpar.trans hcd.2⟩))
        · exfalso
          have hf := hch.2.symm.trans hcd.2; rw [hf, hxr'] at hknr; cases hknr
        · exfalso
          have hpx : b.parent drop = x := hcd.2
          rw [hpx] at hgp
          have hf := hgp.1; rw [hxr'] at hf; cases hf

theorem mergeForest_aboxSeeded {b : BlockedForest} {p : Problem}
    (ha : b.ABoxSeeded p) {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) (hvalid : b.MergeValid keep drop) :
    (b.mergeForest keep drop hd hk hvalid).ABoxSeeded p := by
  have boundSrc (ind : Individual) (y : (b.mergeForest keep drop hd hk hvalid).Node)
      (h : (b.mergeForest keep drop hd hk hvalid).BoundTo ind y) :
      ∃ u, b.BoundTo ind u ∧ mergeIdx hd hk hvalid u = some y := by
    cases ind with
    | named a =>
      obtain ⟨⟨a', u⟩, hm, hres⟩ := List.mem_filterMap.mp h
      obtain ⟨u', hu', heq⟩ := Option.map_eq_some_iff.mp hres
      cases heq
      exact ⟨u, hm, hu'⟩
    | anonymous d l =>
      obtain ⟨⟨k', u⟩, hm, hres⟩ := List.mem_filterMap.mp h
      obtain ⟨u', hu', heq⟩ := Option.map_eq_some_iff.mp hres
      cases heq
      exact ⟨u, hm, hu'⟩
  have labelFromIdx (u : b.Node) (y : (b.mergeForest keep drop hd hk hvalid).Node)
      (hm : mergeIdx hd hk hvalid u = some y) (c : Concept) (hc : c ∈ b.labels u) :
      c ∈ (b.mergeForest keep drop hd hk hvalid).labels y := by
    have hs := mergeIdx_src hm
    by_cases hud : u = drop
    · subst hud
      refine List.mem_append_right _ ?_
      change c ∈ if mergeSrc y = keep then b.labels u else []
      simp [hs, hc]
    · refine List.mem_append_left _ ?_
      change c ∈ b.labels (mergeSrc y)
      simp [hs, hud, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.mem_append_left _ ?_
    change p.root ∈ b.labels (source hd ⟨0, retained_pos hd⟩)
    rw [source_zero hd]; exact ha.root
  · intro ac hm y hy
    obtain ⟨u, hu, hm'⟩ := boundSrc ac.1 y hy
    exact labelFromIdx u y hm' ac.2 (ha.classAssertions ac hm u hu)
  · intro rab hm y₁ y₂ h1 h2
    obtain ⟨u₁, hu1, hm1⟩ := boundSrc rab.2.1 y₁ h1
    obtain ⟨u₂, hu2, hm2⟩ := boundSrc rab.2.2 y₂ h2
    have hedge := ha.objAssertions rab hm u₁ u₂ hu1 hu2
    by_cases hu1d : u₁ = drop
    · subst u₁
      have hne : u₂ = drop ∨ u₂ ∈ b.retained drop := by
        by_cases h2d : u₂ = drop
        · exact .inl h2d
        · exact .inr (retained_of_isRoot hu2.isRoot h2d)
      rcases hne with h2d | hu2r
      · subst u₂
        have hy : y₁ = y₂ := Option.some.inj (hm1.symm.trans hm2)
        subst hy
        have hl : rab.1 ∈ b.loops drop := (edge_loop_iff b (rab.1, false) drop).mp hedge
        refine .inl ⟨rfl, List.mem_append_right _ ?_⟩
        change rab.1 ∈ if mergeSrc y₁ = keep then b.loops drop ++ mergeExtraLoops b keep drop else []
        have hs1 := mergeIdx_src hm1; simp at hs1
        simp [hs1, hl]
      · have hedge' := (b.edge_converse (rab.1, false) drop u₂).mpr hedge
        obtain ⟨x', z', hx', hz', he', _⟩ := mergeForest_edge_transport (hd := hd) (hk := hk)
          (hvalid := hvalid) hu2r (fun _ => .inl hu1.isRoot) hedge'
        have ex : x' = y₂ := Option.some.inj (hx'.symm.trans hm2)
        have ez : z' = y₁ := Option.some.inj (hz'.symm.trans hm1)
        subst x'; subst z'
        exact ((b.mergeForest keep drop hd hk hvalid).edge_converse (rab.1, false) y₁ y₂).mp he'
    · have hu1r := retained_of_isRoot hu1.isRoot hu1d
      obtain ⟨x', z', hx', hz', he', _⟩ := mergeForest_edge_transport (hd := hd) (hk := hk)
        (hvalid := hvalid) hu1r (fun _ => .inl hu2.isRoot) hedge
      have ex : x' = y₁ := Option.some.inj (hx'.symm.trans hm1)
      have ez : z' = y₂ := Option.some.inj (hz'.symm.trans hm2)
      subst ex; subst ez; exact he'
  · intro rab hm y hy
    obtain ⟨u, hu, hm'⟩ := boundSrc rab.2.1 y hy
    exact labelFromIdx u y hm' _ (ha.negObjAssertions rab hm u hu)
  · intro ab hm y hy
    obtain ⟨u, hu, hm'⟩ := boundSrc ab.1 y hy
    exact labelFromIdx u y hm' _ (ha.sameInds ab hm u hu)
  · intro ab hm y hy
    obtain ⟨u, hu, hm'⟩ := boundSrc ab.1 y hy
    exact labelFromIdx u y hm' _ (ha.diffInds ab hm u hu)
  · intro dal hm y hy
    obtain ⟨u, hu, hm'⟩ := boundSrc dal.2.1 y hy
    exact labelFromIdx u y hm' _ (ha.dataAssertions dal hm u hu)
  · intro dal hm y hy
    obtain ⟨u, hu, hm'⟩ := boundSrc dal.2.1 y hy
    exact labelFromIdx u y hm' _ (ha.negDataAssertions dal hm u hu)

theorem mergeForest_protected {b : BlockedForest} {keep drop : b.Node} {hd : drop ≠ 0}
    {hk : keep ∈ b.retained drop} {hvalid : b.MergeValid keep drop}
    (allowed : ¬ b.RecordedDistinct keep drop)
    {y : (b.mergeForest keep drop hd hk hvalid).Node} {r : OrientedRole} {c : Concept} {n : Nat}
    (hp : b.ProtectedWitnesses (mergeSrc y) r c n) :
    (b.mergeForest keep drop hd hk hvalid).ProtectedWitnesses y r c n := by
  obtain ⟨ys, hlen, hnd, hdist, hspec⟩ := hp
  have hx : mergeSrc y ∈ b.retained drop := mergeSrc_mem y
  have hy_idx : mergeIdx hd hk hvalid (mergeSrc y) = some y := by
    obtain ⟨y', hy', hsy'⟩ := mergeIdx_kept (hd := hd) (hk := hk) (hvalid := hvalid) hx
    have : y' = y := mergeSrc_inj hsy'
    exact this ▸ hy'
  let f (w : b.Node) : (b.mergeForest keep drop hd hk hvalid).Node :=
    (mergeIdx hd hk hvalid w).getD 0
  have hlift (w : b.Node) (hw : w ∈ ys) :
      mergeIdx hd hk hvalid w = some (f w) ∧
      ((b.mergeForest keep drop hd hk hvalid).isRoot y = true →
        (b.mergeForest keep drop hd hk hvalid).isRoot (f w) = true ∨
        (b.mergeForest keep drop hd hk hvalid).Child y (f w)) ∧
      (b.mergeForest keep drop hd hk hvalid).Edge r y (f w) ∧
      c ∈ (b.mergeForest keep drop hd hk hvalid).labels (f w) := by
    have ⟨hroot, hedge, hlab⟩ := hspec w hw
    obtain ⟨x', w', hx', hw', he', hrt'⟩ := mergeForest_edge_transport (hd := hd) (hk := hk)
      (hvalid := hvalid) hx hroot hedge
    have ex : x' = y := Option.some.inj (hx'.symm.trans hy_idx)
    subst ex
    have ef : f w = w' := by simp [f, hw']
    rw [ef]
    refine ⟨hw', hrt', he', ?_⟩
    have hs := mergeIdx_src hw'
    by_cases hwd : w = drop
    · subst hwd; refine List.mem_append_right _ ?_
      change c ∈ if mergeSrc w' = keep then b.labels w else []
      simp [hs, hlab]
    · refine List.mem_append_left _ ?_
      change c ∈ b.labels (mergeSrc w')
      simp [hs, hwd, hlab]
  have hsep (u v : b.Node) (hu : u ∈ ys) (hv : v ∈ ys) (hne : u ≠ v) (hrec : b.RecordedDistinct u v) :
      f u ≠ f v ∧ (b.mergeForest keep drop hd hk hvalid).RecordedDistinct (f u) (f v) := by
    have hmu := (hlift u hu).1
    have hmv := (hlift v hv).1
    constructor
    · intro heq
      have hsrc := (mergeIdx_src hmu).symm.trans ((congrArg mergeSrc heq).trans (mergeIdx_src hmv))
      by_cases hud : u = drop <;> by_cases hvd : v = drop
      · exact hne (hud.trans hvd.symm)
      · have : keep = v := by simpa [hud, hvd] using hsrc
        exact allowed (this.symm ▸ hud ▸ hrec.symm)
      · have : u = keep := by simpa [hud, hvd] using hsrc
        exact allowed (this ▸ hvd ▸ hrec)
      · exact hne (by simpa [hud, hvd] using hsrc)
    · have hmup : prunedIdx hd hk u = some (f u) := hmu
      have hmvp : prunedIdx hd hk v = some (f v) := hmv
      rcases hrec with h | h
      · exact .inl (List.mem_filterMap.mpr ⟨(u, v), h, by dsimp only; rw [hmup, hmvp]; rfl⟩)
      · exact .inr (List.mem_filterMap.mpr ⟨(v, u), h, by dsimp only; rw [hmvp, hmup]; rfl⟩)
  refine ⟨ys.map f, by simp [hlen], ?_, ?_, ?_⟩
  · exact List.pairwise_map.mpr ((hnd.and hdist).imp_of_mem fun ha hb h => (hsep _ _ ha hb h.1 h.2).1)
  · exact List.pairwise_map.mpr ((hnd.and hdist).imp_of_mem fun ha hb h => (hsep _ _ ha hb h.1 h.2).2)
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact (hlift w hw).2

/-! ### Maximal finite witness extraction for the NN-rule -/

/-- If a predicate `P` holds for at least `1` element and NOT for `n + 1`
elements, then there exists an exact maximal finite witness list `ws` of
length `m` with `1 ≤ m ≤ n` covering every element satisfying `P`. -/
theorem exists_maximal_witnesses {α : Type} {P : α → Prop} {n : Nat}
    (h1 : AtLeast 1 P) (hmax : ¬ AtLeast (n + 1) P) :
    ∃ m, 1 ≤ m ∧ m ≤ n ∧ ∃ ws : List α, ws.length = m ∧ ws.Nodup ∧
      (∀ w ∈ ws, P w) ∧ (∀ z, P z → z ∈ ws) := by
  classical
  have aux : ∀ d k, n - k = d → k ≤ n → AtLeast k P →
      ∃ m, k ≤ m ∧ m ≤ n ∧ ∃ ws : List α, ws.length = m ∧ ws.Nodup ∧
        (∀ w ∈ ws, P w) ∧ (∀ z, P z → z ∈ ws) := by
    intro d
    induction d with
    | zero =>
      intro k hd hk hAt
      have hkn : k = n := by omega
      subst hkn
      obtain ⟨ws, hlen, hnd, hsp⟩ := hAt
      refine ⟨k, Nat.le_refl k, Nat.le_refl k, ws, hlen, hnd, hsp, fun z hz => ?_⟩
      apply Classical.byContradiction
      intro hnot
      exact hmax ⟨z :: ws, by simp [hlen], List.nodup_cons.mpr ⟨hnot, hnd⟩, by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hz
        · exact hsp y hy'⟩
    | succ d ih =>
      intro k hd hk hAt
      by_cases hex : AtLeast (k + 1) P
      · obtain ⟨m, hm1, hm2, ws, hlen, hnd, hsp, hcov⟩ := ih (k + 1) (by omega) (by omega) hex
        exact ⟨m, by omega, hm2, ws, hlen, hnd, hsp, hcov⟩
      · obtain ⟨ws, hlen, hnd, hsp⟩ := hAt
        refine ⟨k, Nat.le_refl k, hk, ws, hlen, hnd, hsp, fun z hz => ?_⟩
        apply Classical.byContradiction
        intro hnot
        exact hex ⟨z :: ws, by simp [hlen], List.nodup_cons.mpr ⟨hnot, hnd⟩, by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hz
          · exact hsp y hy'⟩
  by_cases hn0 : n = 0
  · subst hn0; exact (hmax h1).elim
  · exact aux (n - 1) 1 rfl (by omega) h1

#print axioms initial_sat_iff
#print axioms addEdge_realizes
#print axioms appendChildren_realizes
#print axioms appendNNRoots_realizes
#print axioms mergeForest_realizes
#print axioms mergeForest_protected
#print axioms exists_maximal_witnesses


end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
