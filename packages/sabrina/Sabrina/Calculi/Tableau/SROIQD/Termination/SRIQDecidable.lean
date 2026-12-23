import Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination
import Proofs.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Core
import Proofs.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Measures
import Proofs.Calculi.Tableau.SROIQD.Termination.LexMeasure

/-!
Unconditional termination and fuel-free decidability for cyclic `SRIQ`.

Every search step strictly decreases a fixed-length, depth-indexed lexicographic
measure over levels `0 .. maxDepth rank p + 1`. At each depth `k`, the level
score `(levelCount, levelPotential)` tracks:
1. the number of live template nodes at depth `k`, and
2. the sum over depth-`k` nodes of missing local concepts, missing NFA guards,
   missing role labels (`down`/`up`/`loops`), and unallocated generating
   concepts (`some`/`min` lacking `ProtectedWitnesses`).

- Local enrichments preserve all node counts and depths and strictly lower
  `levelPotential` at the enriched node's depth.
- Sibling and ancestor merges preserve all nodes at strictly shallower depths
  with monotone local data and strictly reduce `levelCount` at the pruned
  node's depth.
- Witness generations occur only on unblocked nodes (depth `≤ maxDepth`),
  install `ProtectedWitnesses` for a previously unprotected generator at depth
  `k`, and add fresh children only at depth `k + 1 ≤ maxDepth + 1`.

Because the vector length `maxDepth rank p + 2` is fixed for a given problem,
this lexicographic order is well-founded, supplying `Acc (SearchFollows hs)` for
every admitted initial state and removing the accessibility hypothesis from
`decideAccessible`.
-/

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.OWL2.SROIQD.Termination.LexMeasure (missingCount missingCount_le missingCount_lt missingCount_sub missingCount_sub_lt sum_map_le_of_inj sum_map_lt_of_inj length_le_of_inj length_eq_of_bij length_lt_of_inj_missing PairLex wellFounded_pairLex VecLex wellFounded_vecLex vecLex_of_prefix_le_lt pairLex_or_eq_of_eq_le)
namespace BlockedBranch

/-! ### Finite missing-item counting -/

/-! ### List injection and sum comparison lemmas -/

/-! ### Fixed-length lexicographic well-foundedness -/

/-! ### Depth-indexed measure on `ConstrainedTree` -/

private noncomputable def nodePotential (rank : Rank) (p : Problem) (s : ConstrainedTree)
    (x : s.tree.Node) : Nat :=
  missingCount (clos p) (fun c => c ∈ s.tree.labels x) +
  missingCount (guards rank p) (fun g => g ∈ s.tree.guardLabels x) +
  missingCount (roleNames p) (fun r => r ∈ s.tree.down x) +
  missingCount (roleNames p) (fun r => r ∈ s.tree.up x) +
  missingCount (roleNames p) (fun r => r ∈ s.tree.loops x) +
  missingCount (clos p) (fun c => GenProtected s x c)

private def nodesAtDepth (b : BlockedBranch) (k : Nat) : List b.Node :=
  (List.finRange (b.size + 1)).filter (fun x => b.depth x == k)

private theorem mem_nodesAtDepth {b : BlockedBranch} {k : Nat} {x : b.Node} :
    x ∈ nodesAtDepth b k ↔ b.depth x = k := by
  simp [nodesAtDepth]

private theorem nodup_nodesAtDepth (b : BlockedBranch) (k : Nat) :
    (nodesAtDepth b k).Nodup :=
  (List.nodup_finRange _).filter _

private def levelCount (b : BlockedBranch) (k : Nat) : Nat :=
  (nodesAtDepth b k).length

private noncomputable def levelPotential (rank : Rank) (p : Problem) (s : ConstrainedTree)
    (k : Nat) : Nat :=
  ((nodesAtDepth s.tree k).map (nodePotential rank p s)).sum

private noncomputable def levelScore (rank : Rank) (p : Problem) (s : ConstrainedTree)
    (k : Nat) : Nat × Nat :=
  (levelCount s.tree k, levelPotential rank p s k)

private noncomputable def measureVec (rank : Rank) (p : Problem) (s : ConstrainedTree) :
    Fin (maxDepth rank p + 2) → Nat × Nat :=
  fun k => levelScore rank p s k.val

private theorem nodePotential_le {rank : Rank} {p : Problem} {s t : ConstrainedTree}
    {x : s.tree.Node} {y : t.tree.Node}
    (hlabels : s.tree.labels x ⊆ t.tree.labels y)
    (hguards : s.tree.guardLabels x ⊆ t.tree.guardLabels y)
    (hdown : s.tree.down x ⊆ t.tree.down y)
    (hup : s.tree.up x ⊆ t.tree.up y)
    (hloops : s.tree.loops x ⊆ t.tree.loops y)
    (hprot : ∀ r c n, s.ProtectedWitnesses x r c n → t.ProtectedWitnesses y r c n) :
    nodePotential rank p t y ≤ nodePotential rank p s x := by
  have h1 := missingCount_sub (clos p) hlabels
  have h2 := missingCount_sub (guards rank p) hguards
  have h3 := missingCount_sub (roleNames p) hdown
  have h4 := missingCount_sub (roleNames p) hup
  have h5 := missingCount_sub (roleNames p) hloops
  have h6 : missingCount (clos p) (fun c => GenProtected t y c) ≤
      missingCount (clos p) (fun c => GenProtected s x c) := by
    apply missingCount_le
    intro c _ hc
    cases c with
    | some r d => exact hprot r d 1 hc
    | min n r d => exact hprot r d n hc
    | _ => trivial
  unfold nodePotential
  omega

/-- Every node in a reachable state lies within the pairwise-blocking depth
horizon `maxDepth rank p + 1`. -/
def DepthBounded (rank : Rank) (p : Problem) (s : SearchState rank p) : Prop :=
  ∀ x : s.branch.tree.Node, s.branch.tree.depth x ≤ maxDepth rank p + 1

private theorem DepthBounded.initial (rank : Rank) (p : Problem) :
    DepthBounded rank p (SearchState.initial rank p) := by
  intro x
  have hx : x = 0 := Fin.ext (by
    have hlt := x.isLt
    change x.val < 0 + 1 at hlt
    change x.val = 0
    omega)
  subst x
  unfold depth
  rw [ancestors]
  simp

private theorem DepthBounded.step {rank : Rank} {p : Problem} {s t : SearchState rank p}
    (hb : DepthBounded rank p s) (hstep : StrictStep rank p s.branch t.branch) :
    DepthBounded rank p t := by
  cases hstep with
  | enrich f _ hsurj hdepth _ _ _ _ _ _ _ =>
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [hdepth x]
    exact hb x
  | merge drop _ f _ _ _ hdepth _ _ _ _ _ _ =>
    intro y
    rw [hdepth y]
    exact hb (f y)
  | generate x hxDepth _ _ f _ hdepthOld hdepthNew _ _ _ _ _ _ _ _ =>
    intro y
    by_cases hold : ∃ z, f z = y
    · obtain ⟨z, rfl⟩ := hold
      rw [hdepthOld z]
      exact hb z
    · rw [hdepthNew y (fun z hz => hold ⟨z, hz⟩)]
      omega

private theorem StrictStep.measure_lt {rank : Rank} {p : Problem} {s t : SearchState rank p}
    (hb : DepthBounded rank p s) (hstep : StrictStep rank p s.branch t.branch) :
    VecLex PairLex (measureVec rank p t.branch) (measureVec rank p s.branch) := by
  cases hstep with
  | enrich f hinj hsurj hdepth hlabels hguards hdown hup hloops hprot hnew =>
    obtain ⟨z₀, hz₀⟩ := hnew
    have hpotLe (z : s.branch.tree.Node) :
        nodePotential rank p t.branch (f z) ≤ nodePotential rank p s.branch z :=
      nodePotential_le (hlabels z) (hguards z) (hdown z) (hup z) (hloops z) (hprot z)
    have hpotLt : nodePotential rank p t.branch (f z₀) < nodePotential rank p s.branch z₀ := by
      have h1 := missingCount_sub (clos p) (hlabels z₀)
      have h2 := missingCount_sub (guards rank p) (hguards z₀)
      have h3 := missingCount_sub (roleNames p) (hdown z₀)
      have h4 := missingCount_sub (roleNames p) (hup z₀)
      have h5 := missingCount_sub (roleNames p) (hloops z₀)
      have h6 : missingCount (clos p) (fun c => GenProtected t.branch (f z₀) c) ≤
          missingCount (clos p) (fun c => GenProtected s.branch z₀ c) := by
        apply missingCount_le; intro c _ hc
        cases c <;> first | exact hprot z₀ _ _ _ hc | trivial
      unfold nodePotential
      rcases hz₀ with ⟨c, hc, hnot, hhas⟩ | ⟨g, hg, hnot, hhas⟩ | ⟨r, hr, hrole⟩
      · have hlt := missingCount_sub_lt (clos p) (hlabels z₀) hc hnot hhas
        omega
      · have hlt := missingCount_sub_lt (guards rank p) (hguards z₀) hg hnot hhas
        omega
      · rcases hrole with ⟨hnot, hhas⟩ | ⟨hnot, hhas⟩ | ⟨hnot, hhas⟩
        · have hlt := missingCount_sub_lt (roleNames p) (hdown z₀) hr hnot hhas
          omega
        · have hlt := missingCount_sub_lt (roleNames p) (hup z₀) hr hnot hhas
          omega
        · have hlt := missingCount_sub_lt (roleNames p) (hloops z₀) hr hnot hhas
          omega
    -- Build inverse `g : t.branch.tree.Node → s.branch.tree.Node` classically using `hsurj`.
    classical
    let g : t.branch.tree.Node → s.branch.tree.Node := fun y => Classical.choose (hsurj y)
    have hfg (y : t.branch.tree.Node) : f (g y) = y := Classical.choose_spec (hsurj y)
    have hgf (x : s.branch.tree.Node) : g (f x) = x := hinj _ _ (hfg (f x))
    have hlevelEq (j : Nat) : levelCount t.branch.tree j = levelCount s.branch.tree j := by
      apply length_eq_of_bij (nodesAtDepth t.branch.tree j) (nodesAtDepth s.branch.tree j)
        (nodup_nodesAtDepth _ _) (nodup_nodesAtDepth _ _) g
      · intro a _ c _ hac
        rw [← hfg a, ← hfg c, hac]
      · intro y hy
        have hdy : t.branch.tree.depth y = j := mem_nodesAtDepth.mp hy
        rw [mem_nodesAtDepth, ← hdepth (g y), hfg y]
        exact hdy
      · intro x hx
        refine ⟨f x, mem_nodesAtDepth.mpr ((hdepth x).trans (mem_nodesAtDepth.mp hx)), hgf x⟩
    have hlevelLe (j : Nat) :
        levelPotential rank p t.branch j ≤ levelPotential rank p s.branch j := by
      apply sum_map_le_of_inj (nodesAtDepth t.branch.tree j) (nodesAtDepth s.branch.tree j)
        (nodup_nodesAtDepth _ _) g
      · intro a _ c _ hac
        rw [← hfg a, ← hfg c, hac]
      · intro y hy
        rw [mem_nodesAtDepth, ← hdepth (g y), hfg y]
        exact mem_nodesAtDepth.mp hy
      · intro y _
        simpa only [hfg y] using hpotLe (g y)
    have hkLt : s.branch.tree.depth z₀ < maxDepth rank p + 2 := Nat.lt_succ_of_le (hb z₀)
    apply vecLex_of_prefix_le_lt ⟨s.branch.tree.depth z₀, hkLt⟩
    · intro j _
      exact pairLex_or_eq_of_eq_le (hlevelEq j.val) (hlevelLe j.val)
    · have hltSum : levelPotential rank p t.branch (s.branch.tree.depth z₀) <
          levelPotential rank p s.branch (s.branch.tree.depth z₀) := by
        apply sum_map_lt_of_inj (nodesAtDepth t.branch.tree (s.branch.tree.depth z₀))
          (nodesAtDepth s.branch.tree (s.branch.tree.depth z₀))
          (nodup_nodesAtDepth _ _) g _ _
          (fun a _ c _ hac => by rw [← hfg a, ← hfg c, hac])
          (fun y hy => by rw [mem_nodesAtDepth, ← hdepth (g y), hfg y]; exact mem_nodesAtDepth.mp hy)
          (fun y _ => by simpa only [hfg y] using hpotLe (g y))
          (a₀ := f z₀) (mem_nodesAtDepth.mpr (hdepth z₀))
        simpa only [hgf z₀] using hpotLt
      change PairLex (levelCount t.branch.tree (s.branch.tree.depth z₀),
        levelPotential rank p t.branch (s.branch.tree.depth z₀))
        (levelCount s.branch.tree (s.branch.tree.depth z₀),
          levelPotential rank p s.branch (s.branch.tree.depth z₀))
      rw [hlevelEq (s.branch.tree.depth z₀)]
      exact Prod.Lex.right _ hltSum

  | merge drop hd f hinj hmem hsurj hdepth hlabels hguards hdown hup hloops hprot =>
    have hpotLe (y : t.branch.tree.Node) :
        nodePotential rank p t.branch y ≤ nodePotential rank p s.branch (f y) :=
      nodePotential_le (hlabels y) (hguards y) (hdown y) (hup y) (hloops y) (hprot y)
    have hkLt : s.branch.tree.depth drop < maxDepth rank p + 2 := Nat.lt_succ_of_le (hb drop)
    apply vecLex_of_prefix_le_lt ⟨s.branch.tree.depth drop, hkLt⟩
    · intro j hj
      change j.val < s.branch.tree.depth drop at hj
      have hEq : levelCount t.branch.tree j.val = levelCount s.branch.tree j.val := by
        apply length_eq_of_bij (nodesAtDepth t.branch.tree j.val) (nodesAtDepth s.branch.tree j.val)
          (nodup_nodesAtDepth _ _) (nodup_nodesAtDepth _ _) f
        · intro a _ c _ hac
          exact hinj a c hac
        · intro y hy
          rw [mem_nodesAtDepth, ← hdepth y]
          exact mem_nodesAtDepth.mp hy
        · intro x hx
          have hdx : s.branch.tree.depth x = j.val := mem_nodesAtDepth.mp hx
          have hret : x ∈ s.branch.tree.retained drop := by
            refine mem_retained.mpr ⟨?_, ?_⟩
            · intro heq
              rw [heq] at hdx
              exact Nat.ne_of_lt hj hdx.symm
            · intro hanc
              have hlt := hanc.depth_lt
              omega
          obtain ⟨y, rfl⟩ := hsurj x hret
          exact ⟨y, mem_nodesAtDepth.mpr ((hdepth y).trans hdx), rfl⟩
      have hLe : levelPotential rank p t.branch j.val ≤ levelPotential rank p s.branch j.val := by
        apply sum_map_le_of_inj (nodesAtDepth t.branch.tree j.val) (nodesAtDepth s.branch.tree j.val)
          (nodup_nodesAtDepth _ _) f
        · intro a _ c _ hac
          exact hinj a c hac
        · intro y hy
          rw [mem_nodesAtDepth, ← hdepth y]
          exact mem_nodesAtDepth.mp hy
        · intro y _
          exact hpotLe y
      exact pairLex_or_eq_of_eq_le hEq hLe
    · have hcntLt : levelCount t.branch.tree (s.branch.tree.depth drop) <
          levelCount s.branch.tree (s.branch.tree.depth drop) := by
        apply length_lt_of_inj_missing
          (nodesAtDepth t.branch.tree (s.branch.tree.depth drop))
          (nodesAtDepth s.branch.tree (s.branch.tree.depth drop))
          (nodup_nodesAtDepth _ _) f
          (fun a _ c _ hac => hinj a c hac)
          (fun y hy => by rw [mem_nodesAtDepth, ← hdepth y]; exact mem_nodesAtDepth.mp hy)
          (b₀ := drop) (mem_nodesAtDepth.mpr rfl)
        intro y _ hfy
        exact (mem_retained.mp (hmem y)).1 hfy
      exact Prod.Lex.left _ _ hcntLt

  | generate x hxDepth gen hgenClos f hinj hdepthOld hdepthNew hlabels hguards hdown hup hloops
      hprot hnotBefore hprotAfter =>
    have hpotLe (z : s.branch.tree.Node) :
        nodePotential rank p t.branch (f z) ≤ nodePotential rank p s.branch z :=
      nodePotential_le (hlabels z) (hguards z) (hdown z) (hup z) (hloops z) (hprot z)
    have hpotLt : nodePotential rank p t.branch (f x) < nodePotential rank p s.branch x := by
      have h1 := missingCount_sub (clos p) (hlabels x)
      have h2 := missingCount_sub (guards rank p) (hguards x)
      have h3 := missingCount_sub (roleNames p) (hdown x)
      have h4 := missingCount_sub (roleNames p) (hup x)
      have h5 := missingCount_sub (roleNames p) (hloops x)
      have h6 : missingCount (clos p) (fun c => GenProtected t.branch (f x) c) <
          missingCount (clos p) (fun c => GenProtected s.branch x c) := by
        apply missingCount_lt (clos p) _ hgenClos hnotBefore hprotAfter
        intro c _ hc
        cases c <;> first | exact hprot x _ _ _ hc | trivial
      unfold nodePotential
      omega
    -- Every node in `t` at depth `j ≤ depth x` must come from an old node `f z`.
    have holdAt (j : Nat) (hj : j ≤ s.branch.tree.depth x) (y : t.branch.tree.Node)
        (hy : t.branch.tree.depth y = j) : ∃ z, f z = y := by
      by_cases hex : ∃ z, f z = y
      · exact hex
      · exfalso
        have hdn := hdepthNew y (fun z hz => hex ⟨z, hz⟩)
        omega
    classical
    let inv (y : t.branch.tree.Node) : s.branch.tree.Node :=
      if h : ∃ z, f z = y then Classical.choose h else 0
    have hfinv {y : t.branch.tree.Node} (h : ∃ z, f z = y) : f (inv y) = y := by
      simp only [inv, h, ↓reduceDIte]
      exact Classical.choose_spec h
    have hinvf (z : s.branch.tree.Node) : inv (f z) = z :=
      hinj _ _ (hfinv ⟨z, rfl⟩)
    have hlevelEq (j : Nat) (hj : j ≤ s.branch.tree.depth x) :
        levelCount t.branch.tree j = levelCount s.branch.tree j := by
      apply length_eq_of_bij (nodesAtDepth t.branch.tree j) (nodesAtDepth s.branch.tree j)
        (nodup_nodesAtDepth _ _) (nodup_nodesAtDepth _ _) inv
      · intro a ha c hc hac
        have ha' := holdAt j hj a (mem_nodesAtDepth.mp ha)
        have hc' := holdAt j hj c (mem_nodesAtDepth.mp hc)
        rw [← hfinv ha', ← hfinv hc', hac]
      · intro y hy
        have hdy := mem_nodesAtDepth.mp hy
        have hy' := holdAt j hj y hdy
        rw [mem_nodesAtDepth, ← hdepthOld (inv y), hfinv hy']
        exact hdy
      · intro z hz
        exact ⟨f z, mem_nodesAtDepth.mpr ((hdepthOld z).trans (mem_nodesAtDepth.mp hz)), hinvf z⟩
    have hlevelLe (j : Nat) (hj : j ≤ s.branch.tree.depth x) :
        levelPotential rank p t.branch j ≤ levelPotential rank p s.branch j := by
      apply sum_map_le_of_inj (nodesAtDepth t.branch.tree j) (nodesAtDepth s.branch.tree j)
        (nodup_nodesAtDepth _ _) inv
      · intro a ha c hc hac
        have ha' := holdAt j hj a (mem_nodesAtDepth.mp ha)
        have hc' := holdAt j hj c (mem_nodesAtDepth.mp hc)
        rw [← hfinv ha', ← hfinv hc', hac]
      · intro y hy
        have hdy := mem_nodesAtDepth.mp hy
        have hy' := holdAt j hj y hdy
        rw [mem_nodesAtDepth, ← hdepthOld (inv y), hfinv hy']
        exact hdy
      · intro y hy
        have hy' := holdAt j hj y (mem_nodesAtDepth.mp hy)
        simpa only [hfinv hy'] using hpotLe (inv y)
    have hkLt : s.branch.tree.depth x < maxDepth rank p + 2 := by omega
    apply vecLex_of_prefix_le_lt ⟨s.branch.tree.depth x, hkLt⟩
    · intro j hj
      exact pairLex_or_eq_of_eq_le (hlevelEq j.val (Nat.le_of_lt hj))
        (hlevelLe j.val (Nat.le_of_lt hj))
    · have hltSum : levelPotential rank p t.branch (s.branch.tree.depth x) <
          levelPotential rank p s.branch (s.branch.tree.depth x) := by
        apply sum_map_lt_of_inj (nodesAtDepth t.branch.tree (s.branch.tree.depth x))
          (nodesAtDepth s.branch.tree (s.branch.tree.depth x))
          (nodup_nodesAtDepth _ _) inv _ _
          (fun a ha c hc hac => by
            have ha' := holdAt _ (Nat.le_refl _) a (mem_nodesAtDepth.mp ha)
            have hc' := holdAt _ (Nat.le_refl _) c (mem_nodesAtDepth.mp hc)
            rw [← hfinv ha', ← hfinv hc', hac])
          (fun y hy => by
            have hdy := mem_nodesAtDepth.mp hy
            have hy' := holdAt _ (Nat.le_refl _) y hdy
            rw [mem_nodesAtDepth, ← hdepthOld (inv y), hfinv hy']
            exact hdy)
          (fun y hy => by
            have hy' := holdAt _ (Nat.le_refl _) y (mem_nodesAtDepth.mp hy)
            simpa only [hfinv hy'] using hpotLe (inv y))
          (a₀ := f x) (mem_nodesAtDepth.mpr (hdepthOld x))
        simpa only [hinvf x] using hpotLt
      change PairLex (levelCount t.branch.tree (s.branch.tree.depth x),
        levelPotential rank p t.branch (s.branch.tree.depth x))
        (levelCount s.branch.tree (s.branch.tree.depth x),
          levelPotential rank p s.branch (s.branch.tree.depth x))
      rw [hlevelEq (s.branch.tree.depth x) (Nat.le_refl _)]
      exact Prod.Lex.right _ hltSum

/-! ### Unconditional accessibility and fuel-free decision procedure -/

private theorem accessible_of_depthBounded {rank : Rank} {p : Problem}
    (hs : p.isSRIQ rank = true) :
    ∀ s : SearchState rank p, DepthBounded rank p s → Acc (SearchFollows hs) s := by
  let wfVec : WellFounded (VecLex (N := maxDepth rank p + 2) PairLex) :=
    wellFounded_vecLex wellFounded_pairLex
  let wfState : WellFounded (InvImage (VecLex (N := maxDepth rank p + 2) PairLex)
      (fun s : SearchState rank p => measureVec rank p s.branch)) :=
    InvImage.wf _ wfVec
  intro s
  induction s using wfState.induction with
  | h s ih =>
    intro hb
    refine Acc.intro s ?_
    intro next hfollow
    have hstrict := hfollow.strictStep
    exact ih next (hstrict.measure_lt hb) (hb.step hstrict)

/-- Every admitted `SRIQ` initial search state is unconditionally accessible
under `SearchFollows`. -/
theorem initial_accessible {rank : Rank} {p : Problem} (hs : p.isSRIQ rank = true) :
    Acc (SearchFollows hs) (SearchState.initial rank p) :=
  accessible_of_depthBounded hs (SearchState.initial rank p) (DepthBounded.initial rank p)

/-- Unconditional, fuel-free decision procedure for cyclic `SRIQ`. -/
def decideSRIQ {rank : Rank} {p : Problem} (hs : p.isSRIQ rank = true) :
    SearchVerdict (SearchState.initial rank p) :=
  decideAccessible hs (initial_accessible hs)

/-- Boolean wrapper for the unconditional, fuel-free `SRIQ` decision procedure. -/
def decideSRIQBool {rank : Rank} {p : Problem} (hs : p.isSRIQ rank = true) : Bool :=
  match decideSRIQ hs with
  | .sat _ => true
  | .unsat _ => false

def collisionSourceProblem' : Problem := { tbox := [⟨.top, collisionRoot⟩] }

end BlockedBranch

end Sabrina.OWL2.SROIQD.Termination
