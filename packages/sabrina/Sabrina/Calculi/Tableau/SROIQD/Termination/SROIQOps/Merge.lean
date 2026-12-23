import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQOps.Expansion
import Proofs.Calculi.Tableau.SROIQD.Termination.BlockedForest
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQOps.Expansion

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

def mergeExtraLoops (b : BlockedForest) (keep drop : b.Node) : List IRI :=
  (if b.isRoot drop = true then
    b.rootEdges.filterMap fun (r, u, v) =>
      if (u == keep && v == drop) || (u == drop && v == keep) then some r else none
   else []) ++
  (if b.isRoot drop = false ∧ b.parent drop = keep then b.down drop ++ b.up drop else []) ++
  (if b.isRoot drop = false then
    (b.toRoot drop).filterMap fun (r, t) => if t == keep then some r.1 else none
   else [])

def mergeExtraDown (b : BlockedForest) (keep drop sy : b.Node) : List IRI :=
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

def mergeExtraUp (b : BlockedForest) (keep drop sy : b.Node) : List IRI :=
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

abbrev mergeSrc {b : BlockedForest} {keep drop : b.Node} {hd : drop ≠ 0}
    {hk : keep ∈ b.retained drop} {hvalid : b.MergeValid keep drop}
    (y : (b.mergeForest keep drop hd hk hvalid).Node) : b.Node :=
  prunedSrc hd y

abbrev mergeIdx {b : BlockedForest} {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) (hvalid : b.MergeValid keep drop) (z : b.Node) :
    Option (b.mergeForest keep drop hd hk hvalid).Node :=
  prunedIdx hd hk z

end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
