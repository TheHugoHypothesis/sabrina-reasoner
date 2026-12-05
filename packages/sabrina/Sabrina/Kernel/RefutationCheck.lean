import Sabrina.Kernel.SaturationCompleteness

/-! # Certified refutation proofs over Interned CoreTBox IDs

    Defines `IntRefute`, a compact proof tree over `CoreTBox p` integer concept/role IDs
    with O(1)-per-step checking (`checkIntRefute` / `checkIntRefuteRoot`) and kernel-verified
    soundness (`checkIntRefute_sound`) under `datatypeMap` using strictly standard axioms.

    Supported rules:
    - Saturation bridge: `clashSat`, `satTransfer` (verified via saturation soundness, `runWithABox_satFactsSound`)
    - Clashes: `clashBot`, `clashDual`, `clashNeqSelf`, `clashIrref`, `clashAsym`, `clashDisj`,
      `clashSelfNeg`, `clashDiffInd`, `clashNegObj`, `clashData` (via `solveDataCSP_none_unsat`)
    - Linear rules: `addTop`, `told`, `conjElim`, `conjIntro`, `disjIntro`, `existIntro`,
      `selfIntro`, `selfElim`, `reflexiveEdge`, `roleSub`, `roleInv`, `roleChain`,
      `existsElim` (`some` and `min`), `allElim`, `nomMerge`, `introNom`,
      `aboxClass`, `aboxObj`, `aboxSame`, `aboxData`, `dataImpliesStep`
    - Branching rules: `disjElim`, `choose` (LEM), `maxMerge` (qualified `≤ m` pigeonhole)
-/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-! ### 1. Saturation Soundness Interface -/

/-- Semantic soundness of global saturation facts (`st.nodeOf`, `st.clashed`, `st.labels`)
    for a model `i` of `p`. Proven for `runWithABox` by saturation soundness (`runWithABox_satFactsSound`). -/
structure SatFactsSound (c : CoreTBox p) (st : State) (i : Interpretation datatypeMap) : Prop where
  clashed : ∀ j v, st.nodeOf[j]? = some v → v < st.rep.size →
    st.clashed.getD v false = true → ∀ x, ¬ holds i x (c.concept j)
  labels : ∀ j v, st.nodeOf[j]? = some v → v < st.rep.size →
    ∀ k ∈ st.labels.getD v {}, ∀ x, holds i x (c.concept j) → holds i x (c.concept k)

private theorem id_bind_const' {α β : Type} {x : Id α} {f : α → Id β} {P : β → Prop}
    (hf : ∀ a, P (f a).run) : P (x >>= f).run :=
  hf x.run

private theorem statusWithPaths_state' (c : CoreTBox p) (ix : CoreTBox.Index)
    (paths : PathConsequences) (st : State) :
    (statusWithPaths c ix paths st).state = st := by
  unfold statusWithPaths
  dsimp only
  let P (r : Result) : Prop := r.state = st
  refine id_bind_const' (P := P) (fun _ => id_bind_const' (P := P) (fun _ =>
    id_bind_const' (P := P) (fun _ => id_bind_const' (P := P) (fun _ => ?_))))
  rfl

/-- Saturation-soundness bridge: the saturation state produced by `runWithABox` satisfies `SatFactsSound`
    for every model `i` of `p`. -/
theorem runWithABox_satFactsSound (c : CoreTBox p) (classes : List IRI)
    (i : Interpretation datatypeMap) (hm : p.Models i) :
    SatFactsSound c (runWithABox c classes (aboxSeeds p)).2.1.state i := by
  let Pex (me : Bool × Array (Nat × Nat)) : Prop :=
    ∀ sl ∈ me.2.toList, ∀ y, holds i y (c.concept sl.1) → holds i y (c.concept sl.2)
  let Q (res : Array (IRI × Option Nat) × Result × ABoxStatus) : Prop :=
    SatFactsSound c res.2.1.state i
  unfold runWithABox; dsimp only
  refine id_bind_inv Pex Q ?_ ?_
  · apply forIn_list_inv (P := Pex) (fun _ h => by simp at h)
    intro ac hac ⟨miss, ex⟩ hex
    cases h1 : c.table.lookup (.nom ac.1 true) with
    | none => simp only [Id.run_pure]; exact hex
    | some n =>
      cases h2 : c.table.lookup ac.2 with
      | none => simp only [Id.run_pure]; exact hex
      | some l =>
        simp only [Id.run_pure]
        intro sl hsl y hy
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hsl
        rcases hsl with h0 | rfl
        · exact hex sl h0 y hy
        · rw [c.concept_eq_of_getElem? (Table.lookup_spec h1)] at hy
          rw [c.concept_eq_of_getElem? (Table.lookup_spec h2)]
          have hyEq : y = i.individuals ac.1 := hy
          rw [hyEq]
          exact aboxSeeds_labels_sound i hm hac
  · intro ⟨missing, extra⟩ hextra
    obtain ⟨spec⟩ := pathConsequences_sound c i hm
    have hsat := saturateWithPaths_sound c i hm spec
      (((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2)) ++
       (((aboxSeeds p).individuals.map fun a => c.table.lookup (.nom a true)).filterMap id))
      extra hextra
    generalize hstEq : saturateWithPaths c c.index (PathConsequences.build c c.index)
        (Relevance.build c c.index)
        (((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2)) ++
         (((aboxSeeds p).individuals.map fun a => c.table.lookup (.nom a true)).filterMap id))
        extra = st at hsat
    have hresOk : Q (classes.toArray.map (fun a => (a, c.table.lookup (.lit a true))),
        statusWithPaths c c.index (PathConsequences.build c c.index) st, {}) := by
      dsimp only [Q]
      rw [statusWithPaths_state']
      obtain ⟨sc, hs⟩ := hsat
      refine ⟨?_, ?_⟩
      · intro j v hno hvlt hcl x hx
        obtain ⟨_, hvrep, hvsc⟩ := hs.nodeOfSound j v hno
        have hprem : nodePremise c i st.rep sc v x := ⟨hvrep.symm ▸ hx, by simp [hvsc]⟩
        exact hs.clashedSound v hvlt hcl x hprem
      · intro j v hno hvlt k hk x hx
        obtain ⟨_, hvrep, hvsc⟩ := hs.nodeOfSound j v hno
        have hprem : nodePremise c i st.rep sc v x := ⟨hvrep.symm ▸ hx, by simp [hvsc]⟩
        exact hs.labelsSound v hvlt k hk x hprem
    refine id_bind_const' (P := Q) fun _ =>
      id_bind_const' (P := Q) fun _ => ?_
    by_cases hne : (!p.negObjAssertions.isEmpty) = true
    · rw [ite_eq_left hne]
      refine id_bind_const' (P := Q) fun _ => ?_
      split <;> exact hresOk
    · rw [ite_eq_right hne]
      split <;> exact hresOk

/-! ### 2. Refutation Branch State & Operations -/

/-- Branch state maintained while checking an `IntRefute` proof tree. -/
structure RBranch where
  labels : Std.HashMap Nat (Std.HashSet Nat) := {}
  edges : Std.HashSet (Nat × Nat × Nat) := {}
  negs : Std.HashSet (Nat × Nat) := {}
  nextNode : Nat := 1

namespace RBranch

def hasLabel (b : RBranch) (u k : Nat) : Bool :=
  (b.labels.getD u {}).contains k

def addLabel (b : RBranch) (u k : Nat) : RBranch :=
  if u < b.nextNode then
    { b with labels := b.labels.alter u fun o => some ((o.getD {}).insert k) }
  else b

def addLabels (b : RBranch) (u : Nat) (ks : Array Nat) : RBranch :=
  if u < b.nextNode then
    let s := ks.foldl (init := b.labels.getD u {}) fun acc k => acc.insert k
    { b with labels := b.labels.insert u s }
  else b

def addEdge (b : RBranch) (ρ u w : Nat) : RBranch :=
  if u < b.nextNode && w < b.nextNode then
    { b with edges := b.edges.insert (ρ, u, w) }
  else b

/-- Allocate `cnt` fresh `ρ`-successors of `u` labeled with `f` and pairwise unequal. -/
def addMinWitnesses (b : RBranch) (u ρ f cnt : Nat) : RBranch :=
  let base := b.nextNode
  let b1 : RBranch := { b with nextNode := base + cnt }
  let b2 := (List.range cnt).foldl (init := b1) fun acc t =>
    let w := base + t
    { acc with
      labels := acc.labels.alter w fun o => some ((o.getD {}).insert f)
      edges := acc.edges.insert (ρ, u, w) }
  (List.range cnt).foldl (init := b2) fun acc s =>
    (List.range cnt).foldl (init := acc) fun acc t =>
      if s < t then { acc with negs := acc.negs.insert (base + s, base + t) } else acc

/-- Merge node `drop` into `keep` throughout `b` (keeping `b.nextNode`). -/
def mergeNodes (b : RBranch) (keep drop : Nat) : RBranch :=
  if keep < b.nextNode then
    let remap (x : Nat) : Nat := if x == drop then keep else x
    let labels' := b.labels.fold (init := ({} : Std.HashMap Nat (Std.HashSet Nat))) fun acc u s =>
      let u' := remap u
      acc.alter u' fun old => some (s.fold (init := old.getD {}) fun dst k => dst.insert k)
    let edges' := b.edges.fold (init := ({} : Std.HashSet (Nat × Nat × Nat))) fun acc e =>
      acc.insert (e.1, remap e.2.1, remap e.2.2)
    let negs' := b.negs.fold (init := ({} : Std.HashSet (Nat × Nat))) fun acc p =>
      acc.insert (remap p.1, remap p.2)
    { labels := labels', edges := edges', negs := negs', nextNode := b.nextNode }
  else b

/-- Build the initial branch with root node `0` carrying `premises`. -/
def ofPremises (premises : Array Nat) : RBranch :=
  let s := premises.foldl (init := ({} : Std.HashSet Nat)) fun acc k => acc.insert k
  { labels := ({} : Std.HashMap Nat (Std.HashSet Nat)).insert 0 s, nextNode := 1 }

/-- Semantic realization of `b` in interpretation `i` under node assignment `env`. -/
structure Realizes (c : CoreTBox p) (i : Interpretation datatypeMap)
    (b : RBranch) (env : Nat → i.Object) : Prop where
  labels : ∀ u s, b.labels[u]? = some s → ∀ k ∈ s, holds i (env u) (c.concept k)
  edges : ∀ ρ u w, (ρ, u, w) ∈ b.edges → holdsOriented i (c.role ρ) (env u) (env w)
  negs : ∀ u w, (u, w) ∈ b.negs → env u ≠ env w
  labelsLt : ∀ u s, b.labels[u]? = some s → u < b.nextNode
  edgesLt : ∀ ρ u w, (ρ, u, w) ∈ b.edges → u < b.nextNode ∧ w < b.nextNode
  negsLt : ∀ u w, (u, w) ∈ b.negs → u < b.nextNode ∧ w < b.nextNode

end RBranch

/-! ### 3. `RBranch` Helper Lemmas -/

private theorem hasLabel_sound {c : CoreTBox p} {i : Interpretation datatypeMap}
    {b : RBranch} {env : Nat → i.Object} (hr : b.Realizes c i env)
    {u k : Nat} (h : b.hasLabel u k = true) :
    u < b.nextNode ∧ holds i (env u) (c.concept k) := by
  unfold RBranch.hasLabel at h
  have hmem := Std.HashSet.contains_iff_mem.mp h
  rw [Std.HashMap.getD_eq_getD_getElem?] at hmem
  cases hu : b.labels[u]? with
  | none => rw [hu] at hmem; simp at hmem
  | some s =>
    rw [hu] at hmem
    exact ⟨hr.labelsLt u s hu, hr.labels u s hu k hmem⟩

private theorem addLabel_realizes {c : CoreTBox p} {i : Interpretation datatypeMap}
    {b : RBranch} {env : Nat → i.Object} (hr : b.Realizes c i env)
    {u k : Nat} (hk : holds i (env u) (c.concept k)) :
    (b.addLabel u k).Realizes c i env := by
  unfold RBranch.addLabel
  by_cases hu : u < b.nextNode
  · rw [ite_eq_left hu]
    refine ⟨?_, hr.edges, hr.negs, ?_, hr.edgesLt, hr.negsLt⟩
    · intro u' s hs k' hk'
      rw [Std.HashMap.getElem?_alter] at hs
      by_cases heq : u == u'
      · have hEq : u = u' := beq_iff_eq.mp heq
        subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        rcases Std.HashSet.mem_insert.mp hk' with hkeq | h0
        · rw [← beq_iff_eq.mp hkeq]; exact hk
        · cases hget : b.labels[u]? with
          | none => rw [hget] at h0; simp at h0
          | some s0 => rw [hget] at h0; exact hr.labels u s0 hget k' h0
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hs
        exact hr.labels u' s hs k' hk'
    · intro u' s hs
      rw [Std.HashMap.getElem?_alter] at hs
      by_cases heq : u == u'
      · have hEq : u = u' := beq_iff_eq.mp heq; subst hEq; exact hu
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hs
        exact hr.labelsLt u' s hs
  · rw [ite_eq_right hu]; exact hr

private theorem mem_foldl_insert_set {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (l : List α) (init : Std.HashSet α) (x : α) :
    x ∈ l.foldl (fun s y => s.insert y) init ↔ x ∈ init ∨ x ∈ l := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((heq | h0) | hr)
      · exact .inr (.inl heq.symm)
      · exact .inl h0
      · exact .inr (.inr hr)
    · rintro (h0 | (heq | hr))
      · exact .inl (.inr h0)
      · exact .inl (.inl heq.symm)
      · exact .inr hr

private theorem addLabels_realizes {c : CoreTBox p} {i : Interpretation datatypeMap}
    {b : RBranch} {env : Nat → i.Object} (hr : b.Realizes c i env)
    {u : Nat} {ks : Array Nat} (hks : ∀ k ∈ ks.toList, holds i (env u) (c.concept k)) :
    (b.addLabels u ks).Realizes c i env := by
  unfold RBranch.addLabels
  by_cases hu : u < b.nextNode
  · rw [ite_eq_left hu]
    refine ⟨?_, hr.edges, hr.negs, ?_, hr.edgesLt, hr.negsLt⟩
    · intro u' s hs k' hk'
      rw [Std.HashMap.getElem?_insert] at hs
      by_cases heq : u == u'
      · have hEq : u = u' := beq_iff_eq.mp heq
        subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        rw [← Array.foldl_toList, mem_foldl_insert_set] at hk'
        rcases hk' with h0 | hin
        · rw [Std.HashMap.getD_eq_getD_getElem?] at h0
          cases hget : b.labels[u]? with
          | none => rw [hget] at h0; simp at h0
          | some s0 => rw [hget] at h0; exact hr.labels u s0 hget k' h0
        · exact hks k' hin
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hs
        exact hr.labels u' s hs k' hk'
    · intro u' s hs
      rw [Std.HashMap.getElem?_insert] at hs
      by_cases heq : u == u'
      · have hEq : u = u' := beq_iff_eq.mp heq; subst hEq; exact hu
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hs
        exact hr.labelsLt u' s hs
  · rw [ite_eq_right hu]; exact hr

private theorem addEdge_realizes {c : CoreTBox p} {i : Interpretation datatypeMap}
    {b : RBranch} {env : Nat → i.Object} (hr : b.Realizes c i env)
    {ρ u w : Nat} (hrel : holdsOriented i (c.role ρ) (env u) (env w)) :
    (b.addEdge ρ u w).Realizes c i env := by
  unfold RBranch.addEdge
  by_cases hcond : (decide (u < b.nextNode) && decide (w < b.nextNode)) = true
  · rw [ite_eq_left hcond]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    refine ⟨hr.labels, ?_, hr.negs, hr.labelsLt, ?_, hr.negsLt⟩
    · intro ρ' u' w' hmem
      rcases Std.HashSet.mem_insert.mp hmem with heq | h0
      · have hEq := beq_iff_eq.mp heq
        cases hEq; exact hrel
      · exact hr.edges ρ' u' w' h0
    · intro ρ' u' w' hmem
      rcases Std.HashSet.mem_insert.mp hmem with heq | h0
      · have hEq := beq_iff_eq.mp heq
        cases hEq; exact hcond
      · exact hr.edgesLt ρ' u' w' h0
  · rw [ite_eq_right hcond]
    exact hr

private theorem ofPremises_realizes {c : CoreTBox p} {i : Interpretation datatypeMap}
    {premises : Array Nat} {x₀ : i.Object}
    (hp : ∀ k ∈ premises.toList, holds i x₀ (c.concept k)) :
    (RBranch.ofPremises premises).Realizes c i (fun _ => x₀) := by
  unfold RBranch.ofPremises
  refine ⟨?_, fun _ _ _ h => by simp at h, fun _ _ h => by simp at h, ?_,
    fun _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  · intro u s hs k hk
    rw [Std.HashMap.getElem?_insert] at hs
    by_cases heq : (0 == u) = true
    · rw [heq, ite_eq_left rfl] at hs
      cases hs
      rw [← Array.foldl_toList, mem_foldl_insert_set] at hk
      rcases hk with h0 | hmem
      · simp at h0
      · exact hp k hmem
    · rw [ite_eq_right heq] at hs; simp at hs
  · intro u s hs
    rw [Std.HashMap.getElem?_insert] at hs
    by_cases heq : (0 == u) = true
    · have h0 := beq_iff_eq.mp heq; subst h0; exact Nat.zero_lt_one
    · rw [ite_eq_right heq] at hs; simp at hs

private theorem foldl_list_inv {α β : Type} {P : β → Prop} {l : List α} {init : β}
    {f : β → α → β} (h0 : P init) (hstep : ∀ acc, P acc → ∀ a ∈ l, P (f acc a)) :
    P (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact h0
  | cons a rest ih =>
    rw [List.foldl_cons]
    exact ih (hstep init h0 a (List.mem_cons_self ..))
      (fun acc hacc x hx => hstep acc hacc x (List.mem_cons_of_mem _ hx))

private theorem nodup_getElem_ne {α : Type} {xs : List α} (hn : xs.Nodup)
    {s t : Nat} (hs : s < xs.length) (ht : t < xs.length) (hst : s < t) :
    xs[s] ≠ xs[t] := by
  induction xs generalizing s t with
  | nil => simp at hs
  | cons x rest ih =>
    obtain ⟨hnot, hn'⟩ := List.nodup_cons.mp hn
    cases s with
    | zero =>
      cases t with
      | zero => omega
      | succ t' =>
        intro heq
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact hnot (heq ▸ List.getElem_mem (by simp at ht; omega))
    | succ s' =>
      cases t with
      | zero => omega
      | succ t' =>
        exact ih hn' (by simp at hs; omega) (by simp at ht; omega) (by omega)

private theorem addMinWitnesses_realizes {c : CoreTBox p} {i : Interpretation datatypeMap}
    {b : RBranch} {env : Nat → i.Object} (hr : b.Realizes c i env)
    {u ρ f cnt : Nat} (hu : u < b.nextNode)
    (hat : AtLeast cnt (fun y => holdsOriented i (c.role ρ) (env u) y ∧ holds i y (c.concept f))) :
    ∃ env', (b.addMinWitnesses u ρ f cnt).Realizes c i env' := by
  obtain ⟨ys, hlen, hnodup, hall⟩ := hat
  let base := b.nextNode
  let env' : Nat → i.Object := fun x =>
    if h : base ≤ x ∧ x < base + cnt then ys[x - base]'(by omega) else env x
  have henv_lt : ∀ x, x < base → env' x = env x := fun x hx => by
    simp only [env']; rw [dite_eq_right (by omega)]
  have henv_at : ∀ t (ht : t < cnt), env' (base + t) = ys[t]'(by omega) := fun t ht => by
    simp only [env']; rw [dite_eq_left ⟨Nat.le_add_right .., by omega⟩]
    congr 1; omega
  have hr1 : ({ b with nextNode := base + cnt } : RBranch).Realizes c i env' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x s hs k hk
      rw [henv_lt x (hr.labelsLt x s hs)]
      exact hr.labels x s hs k hk
    · intro r x y hmem
      obtain ⟨hx, hy⟩ := hr.edgesLt r x y hmem
      rw [henv_lt x hx, henv_lt y hy]
      exact hr.edges r x y hmem
    · intro x y hmem
      obtain ⟨hx, hy⟩ := hr.negsLt x y hmem
      rw [henv_lt x hx, henv_lt y hy]
      exact hr.negs x y hmem
    · intro x s hs; have := hr.labelsLt x s hs; dsimp only; omega
    · intro r x y hmem; obtain ⟨hx, hy⟩ := hr.edgesLt r x y hmem; dsimp only; exact ⟨by omega, by omega⟩
    · intro x y hmem; obtain ⟨hx, hy⟩ := hr.negsLt x y hmem; dsimp only; exact ⟨by omega, by omega⟩
  refine ⟨env', ?_⟩
  unfold RBranch.addMinWitnesses
  dsimp only
  let P (acc : RBranch) : Prop := acc.Realizes c i env' ∧ acc.nextNode = base + cnt
  have hb2 : P ((List.range cnt).foldl (init := { b with nextNode := b.nextNode + cnt }) fun acc t =>
      { acc with
        labels := acc.labels.alter (b.nextNode + t) fun o => some ((o.getD {}).insert f)
        edges := acc.edges.insert (ρ, u, b.nextNode + t) }) := by
    apply foldl_list_inv (P := P) ⟨hr1, rfl⟩
    intro acc ⟨hacc, hnn⟩ t ht
    have htlt : t < cnt := List.mem_range.mp ht
    have hyt := hall (ys[t]'(by omega)) (List.getElem_mem (by omega))
    have hwu : env' u = env u := henv_lt u hu
    have hwt : env' (base + t) = ys[t]'(by omega) := henv_at t htlt
    refine ⟨⟨?_, ?_, hacc.negs, ?_, ?_, hacc.negsLt⟩, hnn⟩
    · intro x s hs k hk
      rw [Std.HashMap.getElem?_alter] at hs
      by_cases heq : b.nextNode + t == x
      · have hEq := beq_iff_eq.mp heq; subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        rcases Std.HashSet.mem_insert.mp hk with hkeq | h0
        · rw [← beq_iff_eq.mp hkeq, hwt]; exact hyt.2
        · cases hget : acc.labels[b.nextNode + t]? with
          | none => rw [hget] at h0; simp at h0
          | some s0 => rw [hget] at h0; exact hacc.labels (b.nextNode + t) s0 hget k h0
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hs
        exact hacc.labels x s hs k hk
    · intro r x y hmem
      rcases Std.HashSet.mem_insert.mp hmem with heq | h0
      · have hEq := beq_iff_eq.mp heq; cases hEq
        rw [hwu, hwt]; exact hyt.1
      · exact hacc.edges r x y h0
    · intro x s hs
      rw [Std.HashMap.getElem?_alter] at hs
      by_cases heq : b.nextNode + t == x
      · have hEq := beq_iff_eq.mp heq; subst hEq; dsimp only; rw [hnn]; omega
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hs
        exact hacc.labelsLt x s hs
    · intro r x y hmem
      rcases Std.HashSet.mem_insert.mp hmem with heq | h0
      · have hEq := beq_iff_eq.mp heq; cases hEq; dsimp only; rw [hnn]; exact ⟨by omega, by omega⟩
      · exact hacc.edgesLt r x y h0
  exact (foldl_list_inv (P := P) hb2 (fun acc1 hacc1 s hs => by
    have hslt : s < cnt := List.mem_range.mp hs
    apply foldl_list_inv (P := P) hacc1
    intro acc ⟨hacc, hnn⟩ t ht
    have htlt : t < cnt := List.mem_range.mp ht
    by_cases hst : s < t
    · rw [ite_eq_left hst]
      refine ⟨⟨hacc.labels, hacc.edges, ?_, hacc.labelsLt, hacc.edgesLt, ?_⟩, hnn⟩
      · intro x y hmem
        rcases Std.HashSet.mem_insert.mp hmem with heq | h0
        · have hEq := beq_iff_eq.mp heq; cases hEq
          rw [henv_at s hslt, henv_at t htlt]
          exact nodup_getElem_ne hnodup (by omega) (by omega) hst
        · exact hacc.negs x y h0
      · intro x y hmem
        rcases Std.HashSet.mem_insert.mp hmem with heq | h0
        · have hEq := beq_iff_eq.mp heq; cases hEq; dsimp only; rw [hnn]; exact ⟨by omega, by omega⟩
        · exact hacc.negsLt x y h0
    · rw [ite_eq_right hst]; exact ⟨hacc, hnn⟩)).1

private theorem mergeNodes_realizes {c : CoreTBox p} {i : Interpretation datatypeMap}
    {b : RBranch} {env : Nat → i.Object} (hr : b.Realizes c i env)
    {keep drop : Nat} (heqObj : env keep = env drop) :
    (b.mergeNodes keep drop).Realizes c i env := by
  unfold RBranch.mergeNodes
  by_cases hkeep : keep < b.nextNode
  · rw [ite_eq_left hkeep]
    let remap (x : Nat) : Nat := if x == drop then keep else x
    have hremapEnv : ∀ x, env (remap x) = env x := fun x => by
      dsimp only [remap]
      by_cases hx : (x == drop) = true
      · rw [hx, ite_eq_left rfl, beq_iff_eq.mp hx]; exact heqObj
      · rw [ite_eq_right hx]
    have hremapLt : ∀ x, x < b.nextNode → remap x < b.nextNode := fun x hx => by
      dsimp only [remap]
      by_cases hd : (x == drop) = true
      · rw [hd, ite_eq_left rfl]; exact hkeep
      · rw [ite_eq_right hd]; exact hx
    -- 1. Labels fold
    have hlabOk :
        let labels' := b.labels.fold (init := ({} : Std.HashMap Nat (Std.HashSet Nat))) fun acc u s =>
          let u' := remap u
          acc.alter u' fun old => some (s.fold (init := old.getD {}) fun dst k => dst.insert k)
        (∀ u s, labels'[u]? = some s → ∀ k ∈ s, holds i (env u) (c.concept k)) ∧
        (∀ u s, labels'[u]? = some s → u < b.nextNode) := by
      dsimp only
      rw [Std.HashMap.fold_eq_foldl_toList]
      let Pl (m : Std.HashMap Nat (Std.HashSet Nat)) : Prop :=
        (∀ u s, m[u]? = some s → ∀ k ∈ s, holds i (env u) (c.concept k)) ∧
        (∀ u s, m[u]? = some s → u < b.nextNode)
      apply foldl_list_inv (P := Pl) ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
      intro acc ⟨haccL, haccLt⟩ us hus
      have husGet : b.labels[us.1]? = some us.2 :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hus
      have huLt : us.1 < b.nextNode := hr.labelsLt us.1 us.2 husGet
      refine ⟨?_, ?_⟩
      · intro u' s hs k hk
        rw [Std.HashMap.getElem?_alter] at hs
        by_cases heq : remap us.1 == u'
        · have hEq := beq_iff_eq.mp heq; subst hEq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs
          subst hs
          rw [Std.HashSet.fold_eq_foldl_toList, mem_foldl_insert_set] at hk
          rcases hk with h0 | hin
          · cases hget : acc[remap us.1]? with
            | none => rw [hget] at h0; simp at h0
            | some s0 => rw [hget] at h0; exact haccL _ s0 hget k h0
          · rw [hremapEnv us.1]
            exact hr.labels us.1 us.2 husGet k (Std.HashSet.mem_toList.mp hin)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hs
          exact haccL u' s hs k hk
      · intro u' s hs
        rw [Std.HashMap.getElem?_alter] at hs
        by_cases heq : remap us.1 == u'
        · have hEq := beq_iff_eq.mp heq; subst hEq; exact hremapLt us.1 huLt
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hs
          exact haccLt u' s hs
    -- 2. Edges fold
    have hedgeOk :
        let edges' := b.edges.fold (init := ({} : Std.HashSet (Nat × Nat × Nat))) fun acc e =>
          acc.insert (e.1, remap e.2.1, remap e.2.2)
        (∀ ρ u w, (ρ, u, w) ∈ edges' → holdsOriented i (c.role ρ) (env u) (env w)) ∧
        (∀ ρ u w, (ρ, u, w) ∈ edges' → u < b.nextNode ∧ w < b.nextNode) := by
      dsimp only
      rw [Std.HashSet.fold_eq_foldl_toList]
      let Pe (es : Std.HashSet (Nat × Nat × Nat)) : Prop :=
        (∀ ρ u w, (ρ, u, w) ∈ es → holdsOriented i (c.role ρ) (env u) (env w)) ∧
        (∀ ρ u w, (ρ, u, w) ∈ es → u < b.nextNode ∧ w < b.nextNode)
      apply foldl_list_inv (P := Pe) ⟨fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
      intro acc ⟨haccE, haccLt⟩ e he
      have heMem : e ∈ b.edges := Std.HashSet.mem_toList.mp he
      have heRel := hr.edges e.1 e.2.1 e.2.2 heMem
      have heLt := hr.edgesLt e.1 e.2.1 e.2.2 heMem
      refine ⟨?_, ?_⟩
      · intro ρ u w hmem
        rcases Std.HashSet.mem_insert.mp hmem with heq | h0
        · have hEq := beq_iff_eq.mp heq; cases hEq
          rw [hremapEnv, hremapEnv]; exact heRel
        · exact haccE ρ u w h0
      · intro ρ u w hmem
        rcases Std.HashSet.mem_insert.mp hmem with heq | h0
        · have hEq := beq_iff_eq.mp heq; cases hEq
          exact ⟨hremapLt _ heLt.1, hremapLt _ heLt.2⟩
        · exact haccLt ρ u w h0
    -- 3. Negs fold
    have hnegOk :
        let negs' := b.negs.fold (init := ({} : Std.HashSet (Nat × Nat))) fun acc p =>
          acc.insert (remap p.1, remap p.2)
        (∀ u w, (u, w) ∈ negs' → env u ≠ env w) ∧
        (∀ u w, (u, w) ∈ negs' → u < b.nextNode ∧ w < b.nextNode) := by
      dsimp only
      rw [Std.HashSet.fold_eq_foldl_toList]
      let Pn (ns : Std.HashSet (Nat × Nat)) : Prop :=
        (∀ u w, (u, w) ∈ ns → env u ≠ env w) ∧
        (∀ u w, (u, w) ∈ ns → u < b.nextNode ∧ w < b.nextNode)
      apply foldl_list_inv (P := Pn) ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
      intro acc ⟨haccN, haccLt⟩ q hq
      have hqMem : q ∈ b.negs := Std.HashSet.mem_toList.mp hq
      have hqNe := hr.negs q.1 q.2 hqMem
      have hqLt := hr.negsLt q.1 q.2 hqMem
      refine ⟨?_, ?_⟩
      · intro u w hmem
        rcases Std.HashSet.mem_insert.mp hmem with heq | h0
        · have hEq := beq_iff_eq.mp heq; cases hEq
          rw [hremapEnv, hremapEnv]; exact hqNe
        · exact haccN u w h0
      · intro u w hmem
        rcases Std.HashSet.mem_insert.mp hmem with heq | h0
        · have hEq := beq_iff_eq.mp heq; cases hEq
          exact ⟨hremapLt _ hqLt.1, hremapLt _ hqLt.2⟩
        · exact haccLt u w h0
    exact ⟨hlabOk.1, hedgeOk.1, hnegOk.1, hlabOk.2, hedgeOk.2, hnegOk.2⟩
  · rw [ite_eq_right hkeep]; exact hr

/-! ### 4. `IntRefute` Proof Tree & Checker -/

/-- Compact refutation proof tree over `CoreTBox p` integer IDs. -/
inductive IntRefute where
  -- Leaves (clashes)
  | clashBot (u j : Nat)
  | clashDual (u j k : Nat)
  | clashSat (u j : Nat)
  | clashNeqSelf (u : Nat)
  | clashIrref (u idx : Nat)
  | clashAsym (u w idx : Nat)
  | clashDisj (u w idx : Nat)
  | clashSelfNeg (u j ρ : Nat)
  | clashDiffInd (u idx : Nat)
  | clashNegObj (u w idx : Nat)
  | clashData (u : Nat) (js : Array Nat)
  -- Linear rules (single subproof)
  | satTransfer (u j : Nat) (ks : Array Nat) (next : IntRefute)
  | addTop (u j : Nat) (next : IntRefute)
  | told (u idx : Nat) (next : IntRefute)
  | conjElim (u j : Nat) (next : IntRefute)
  | conjIntro (u l r k : Nat) (next : IntRefute)
  | disjIntro (u j k : Nat) (isRight : Bool) (next : IntRefute)
  | existIntro (u w ρ f k : Nat) (next : IntRefute)
  | selfIntro (u ρ k : Nat) (next : IntRefute)
  | selfElim (u j ρ : Nat) (next : IntRefute)
  | reflexiveEdge (u idx : Nat) (next : IntRefute)
  | roleSub (u w ρ s : Nat) (next : IntRefute)
  | roleInv (u w ρ : Nat) (next : IntRefute)
  | roleChain (nodes : Array Nat) (roles : Array Nat) (chainIdx : Nat) (next : IntRefute)
  | existsElim (u j : Nat) (next : IntRefute)
  | allElim (u w j ρ : Nat) (next : IntRefute)
  | nomMerge (u w j : Nat) (next : IntRefute)
  | introNom (a : Individual) (j : Nat) (next : IntRefute)
  | aboxClass (u idx : Nat) (next : IntRefute)
  | aboxObj (u w idx : Nat) (next : IntRefute)
  | aboxSame (u idx : Nat) (next : IntRefute)
  | aboxData (u idx : Nat) (isNeg : Bool) (next : IntRefute)
  | dataImpliesStep (u j k : Nat) (next : IntRefute)
  -- Branching rules
  | disjElim (u j : Nat) (left right : IntRefute)
  | choose (u j negJ : Nat) (pos neg : IntRefute)
  | maxMerge (u j : Nat) (ws : Array Nat) (roles : Array Nat)
      (branches : List (Nat × Nat × IntRefute))

private def allRangeAux (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i => if f i then allRangeAux f rem (i + 1) else false

private def allRange (n : Nat) (f : Nat → Bool) : Bool :=
  allRangeAux f n 0

private theorem allRangeAux_sound (f : Nat → Bool) (rem i : Nat)
    (h : allRangeAux f rem i = true) :
    ∀ k, i ≤ k → k < i + rem → f k = true := by
  induction rem generalizing i with
  | zero => intro k h1 h2; omega
  | succ rem ih =>
    intro k h1 h2
    unfold allRangeAux at h
    cases hfi : f i with
    | false => rw [hfi] at h; simp at h
    | true =>
      rw [hfi] at h; simp only [↓reduceIte] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hfi
      · exact ih (i + 1) h k hlt (by omega)

private theorem allRange_sound {n : Nat} {f : Nat → Bool} (h : allRange n f = true) :
    ∀ k, k < n → f k = true :=
  fun k hk => allRangeAux_sound f n 0 h k (Nat.zero_le _) (by simpa using hk)

private theorem array_all_sound {α : Type} {a : Array α} {f : α → Bool}
    (h : a.all f = true) : ∀ x ∈ a.toList, f x = true := by
  intro x hx
  have h1 := Array.all_eq_true.mp h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact h1 i hi

private theorem mem_of_contains_array {α : Type} [BEq α] [LawfulBEq α] {a : Array α} {x : α}
    (h : a.contains x = true) : x ∈ a.toList :=
  Array.mem_def.mp (Array.contains_iff_mem.mp h)

/-- Check that every pair `a < bIdx < ws.size` is either already unequal in `b.negs`
    or covered by a branch `(ws[a], ws[bIdx], _)` in `branches`. -/
private def allMergePairsCovered (b : RBranch) (ws : Array Nat)
    (branches : List (Nat × Nat × IntRefute)) : Bool :=
  allRange ws.size fun a =>
    allRange ws.size fun bIdx =>
      if a < bIdx then
        let wa := ws.getD a 0
        let wb := ws.getD bIdx 0
        b.negs.contains (wa, wb) || b.negs.contains (wb, wa) ||
          branches.any fun br => br.1 == wa && br.2.1 == wb
      else true

mutual

/-- Executable checker verifying that `pf` refutes branch `b`. -/
def checkIntRefute (c : CoreTBox p) (ix : CoreTBox.Index) (st : State)
    (b : RBranch) : IntRefute → Bool
  | .clashBot u j =>
    b.hasLabel u j && match c.concept j with | .bottom => true | _ => false
  | .clashDual u j k =>
    b.hasLabel u j && b.hasLabel u k &&
    (c.table.lookup (c.concept j).dual == some k || c.table.lookup (c.concept k).dual == some j)
  | .clashSat u j =>
    b.hasLabel u j &&
    match st.nodeOf[j]? with
    | some v => decide (v < st.rep.size) && st.clashed.getD v false
    | none => false
  | .clashNeqSelf u =>
    b.negs.contains (u, u)
  | .clashIrref u idx =>
    match c.irreflexive[idx]? with
    | some r => b.edges.contains (r, u, u)
    | none => false
  | .clashAsym u w idx =>
    match c.asymmetric[idx]? with
    | some r => b.edges.contains (r, u, w) && b.edges.contains (r, w, u)
    | none => false
  | .clashDisj u w idx =>
    match c.disjoint[idx]? with
    | some (r₁, r₂) => b.edges.contains (r₁, u, w) && b.edges.contains (r₂, u, w)
    | none => false
  | .clashSelfNeg u j ρ =>
    b.hasLabel u j && b.edges.contains (ρ, u, u) &&
    decide (j < c.table.nodes.size) &&
    match c.table.nodes.getD j .top with
    | .atom (.self r false) => c.table.lookupRole r == some ρ
    | _ => false
  | .clashDiffInd u idx =>
    match c.diffInds[idx]? with
    | some (ja, jb) => b.hasLabel u ja && b.hasLabel u jb
    | none => false
  | .clashNegObj u w idx =>
    match c.negObjAssertions[idx]? with
    | some (r, ja, jb) => b.edges.contains (r, u, w) && b.hasLabel u ja && b.hasLabel w jb
    | none => false
  | .clashData u js =>
    decide (u < b.nextNode) &&
    js.all (fun j => b.hasLabel u j && decide (j < c.table.concepts.size)) &&
    let ds := js.toList.map c.concept
    let csp := mkSubjectsDataCSP p [(0, ds)] []
    csp.isSROIQD && (solveDataCSP csp).isNone
  | .satTransfer u j ks next =>
    b.hasLabel u j &&
    (match st.nodeOf[j]? with
     | some v => decide (v < st.rep.size) && ks.all (st.labels.getD v {}).contains
     | none => false) &&
    checkIntRefute c ix st (b.addLabels u ks) next
  | .addTop u j next =>
    decide (u < b.nextNode) && c.table.lookup .top == some j &&
    checkIntRefute c ix st (b.addLabel u j) next
  | .told u idx next =>
    match c.tbox[idx]? with
    | some (lhs, rhs) =>
      b.hasLabel u lhs && checkIntRefute c ix st (b.addLabel u rhs) next
    | none => false
  | .conjElim u j next =>
    b.hasLabel u j && decide (j < c.table.nodes.size) &&
    match c.table.nodes.getD j .top with
    | .conj l r => checkIntRefute c ix st ((b.addLabel u l).addLabel u r) next
    | _ => false
  | .conjIntro u l r k next =>
    b.hasLabel u l && b.hasLabel u r && decide (k < c.table.nodes.size) &&
    match c.table.nodes.getD k .top with
    | .conj l' r' => l' == l && r' == r && checkIntRefute c ix st (b.addLabel u k) next
    | _ => false
  | .disjIntro u j k isRight next =>
    b.hasLabel u j && decide (k < c.table.nodes.size) &&
    match c.table.nodes.getD k .top with
    | .disj l r =>
      (if isRight then r == j else l == j) && checkIntRefute c ix st (b.addLabel u k) next
    | _ => false
  | .existIntro u w ρ f k next =>
    b.edges.contains (ρ, u, w) && b.hasLabel w f && decide (k < c.table.nodes.size) &&
    match c.table.nodes.getD k .top with
    | .some r f' | .min 1 r f' =>
      (ix.superRoles.getD ρ #[]).contains r && f' == f &&
      checkIntRefute c ix st (b.addLabel u k) next
    | _ => false
  | .selfIntro u ρ k next =>
    b.edges.contains (ρ, u, u) && decide (k < c.table.nodes.size) &&
    match c.table.nodes.getD k .top with
    | .atom (.self r true) =>
      c.table.lookupRole r == some ρ && checkIntRefute c ix st (b.addLabel u k) next
    | _ => false
  | .selfElim u j ρ next =>
    b.hasLabel u j && decide (j < c.table.nodes.size) &&
    match c.table.nodes.getD j .top with
    | .atom (.self r true) =>
      c.table.lookupRole r == some ρ && checkIntRefute c ix st (b.addEdge ρ u u) next
    | _ => false
  | .reflexiveEdge u idx next =>
    decide (u < b.nextNode) &&
    match c.reflexive[idx]? with
    | some r => checkIntRefute c ix st (b.addEdge r u u) next
    | none => false
  | .roleSub u w ρ s next =>
    b.edges.contains (ρ, u, w) && (ix.superRoles.getD ρ #[]).contains s &&
    checkIntRefute c ix st (b.addEdge s u w) next
  | .roleInv u w ρ next =>
    b.edges.contains (ρ, u, w) && decide (ρ < c.table.roles.size) &&
    checkIntRefute c ix st (b.addEdge (ix.inverse.getD ρ ρ) w u) next
  | .roleChain nodes roles chainIdx next =>
    match c.chains[chainIdx]? with
    | none => false
    | some ch =>
      let len := ch.body.size
      nodes.size == len + 1 && roles.size == len &&
      decide (nodes.getD 0 0 < b.nextNode) && decide (nodes.getD len 0 < b.nextNode) &&
      allRange len (fun t =>
        let ρ := roles.getD t 0
        b.edges.contains (ρ, nodes.getD t 0, nodes.getD (t + 1) 0) &&
        (ix.superRoles.getD ρ #[]).contains (ch.body.getD t 0)) &&
      checkIntRefute c ix st (b.addEdge ch.head (nodes.getD 0 0) (nodes.getD len 0)) next
  | .existsElim u j next =>
    b.hasLabel u j && decide (j < c.table.nodes.size) &&
    match c.table.nodes.getD j .top with
    | .some ρ f =>
      checkIntRefute c ix st (b.addMinWitnesses u ρ f 1) next
    | .min cnt ρ f =>
      decide (cnt ≥ 1) && checkIntRefute c ix st (b.addMinWitnesses u ρ f cnt) next
    | _ => false
  | .allElim u w j ρ next =>
    b.hasLabel u j && b.edges.contains (ρ, u, w) && decide (j < c.table.nodes.size) &&
    match c.table.nodes.getD j .top with
    | .all ρ' g' =>
      (ix.superRoles.getD ρ #[]).contains ρ' &&
      checkIntRefute c ix st (b.addLabel w g') next
    | _ => false
  | .nomMerge u w j next =>
    b.hasLabel u j && b.hasLabel w j && decide (j < c.table.concepts.size) &&
    (match c.concept j with | .nom _ true => true | _ => false) &&
    checkIntRefute c ix st (b.mergeNodes u w) next
  | .introNom a j next =>
    c.table.lookup (.nom a true) == some j &&
    let w := b.nextNode
    let b' : RBranch :=
      { b with
        labels := b.labels.alter w fun o => some ((o.getD {}).insert j)
        nextNode := w + 1 }
    checkIntRefute c ix st b' next
  | .aboxClass u idx next =>
    match c.classAssertions[idx]? with
    | some (ja, jc) => b.hasLabel u ja && checkIntRefute c ix st (b.addLabel u jc) next
    | none => false
  | .aboxObj u w idx next =>
    match c.objAssertions[idx]? with
    | some (r, ja, jb) =>
      b.hasLabel u ja && b.hasLabel w jb && checkIntRefute c ix st (b.addEdge r u w) next
    | none => false
  | .aboxSame u idx next =>
    match c.sameInds[idx]? with
    | some (ja, jb) => b.hasLabel u ja && checkIntRefute c ix st (b.addLabel u jb) next
    | none => false
  | .aboxData u idx isNeg next =>
    let arr := if isNeg then c.negDataAssertions else c.dataAssertions
    match arr[idx]? with
    | some (ja, jd) => b.hasLabel u ja && checkIntRefute c ix st (b.addLabel u jd) next
    | none => false
  | .dataImpliesStep u j k next =>
    b.hasLabel u j && decide (j < c.table.concepts.size) && decide (k < c.table.concepts.size) &&
    (match dataLower (c.concept j) with
     | some low => dataImplies p low (c.concept k) == some true
     | none => false) &&
    checkIntRefute c ix st (b.addLabel u k) next
  | .disjElim u j left right =>
    b.hasLabel u j && decide (j < c.table.nodes.size) &&
    match c.table.nodes.getD j .top with
    | .disj l r =>
      checkIntRefute c ix st (b.addLabel u l) left &&
      checkIntRefute c ix st (b.addLabel u r) right
    | _ => false
  | .choose u j negJ pos neg =>
    decide (u < b.nextNode) && decide (j < c.table.concepts.size) &&
    c.table.lookup (c.concept j).dual == some negJ &&
    checkIntRefute c ix st (b.addLabel u j) pos &&
    checkIntRefute c ix st (b.addLabel u negJ) neg
  | .maxMerge u j ws roles branches =>
    b.hasLabel u j && decide (j < c.table.nodes.size) &&
    match c.table.nodes.getD j .top with
    | .max cnt s d =>
      ws.size == cnt + 1 && roles.size == cnt + 1 &&
      allRange (cnt + 1) (fun t =>
        let wt := ws.getD t 0
        let rt := roles.getD t 0
        b.edges.contains (rt, u, wt) &&
        (ix.superRoles.getD rt #[]).contains s &&
        b.hasLabel wt d) &&
      allMergePairsCovered b ws branches &&
      checkMergeBranches c ix st b branches
    | _ => false

def checkMergeBranches (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (b : RBranch) :
    List (Nat × Nat × IntRefute) → Bool
  | [] => true
  | (w₁, w₂, sub) :: rest =>
    checkIntRefute c ix st (b.mergeNodes w₁ w₂) sub &&
    checkMergeBranches c ix st b rest

end

/-- Top-level refutation checker for root premises at node `0`. -/
def checkIntRefuteRoot (c : CoreTBox p) (ix : CoreTBox.Index) (st : State)
    (premises : Array Nat) (pf : IntRefute) : Bool :=
  checkIntRefute c ix st (RBranch.ofPremises premises) pf

/-! ### 5. Soundness Proof (`checkIntRefute_sound`) -/

private theorem node_getElem?_of_getD (c : CoreTBox p) {j : Nat} {nd : Node}
    (hj : j < c.table.nodes.size) (h : c.table.nodes.getD j .top = nd) :
    c.table.nodes[j]? = some nd := by
  have h1 := Array.getElem?_eq_getElem hj
  have h2 : c.table.nodes.getD j .top = c.table.nodes[j] := by
    simp [Array.getD_eq_getD_getElem?, h1]
  exact h1.trans (congrArg some (h2.symm.trans h))

private theorem mem_of_array_getElem? {α : Type} {a : Array α} {idx : Nat} {x : α}
    (h : a[idx]? = some x) : x ∈ a.toList := by
  have hlt : idx < a.size := by
    cases hlt : decide (idx < a.size) with
    | true => exact decide_eq_true_eq.mp hlt
    | false =>
      have hge : a.size ≤ idx := Nat.le_of_not_lt (decide_eq_false_iff_not.mp hlt)
      rw [Array.getElem?_eq_none hge] at h; cases h
  rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at h
  subst h
  exact Array.mem_def.mp (Array.getElem_mem hlt)

private theorem nodup_of_pairwise_ne {α : Type} (l : List α)
    (h : ∀ a b (ha : a < l.length) (hb : b < l.length), a < b → l[a] ≠ l[b]) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    refine List.nodup_cons.mpr ⟨?_, ih ?_⟩
    · intro hmem
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
      exact h 0 (idx + 1) (by simp) (by simp; omega) (Nat.zero_lt_succ _) rfl
    · intro a b ha hb hab
      exact h (a + 1) (b + 1) (by simp; omega) (by simp; omega) (Nat.succ_lt_succ hab)

private theorem exists_eq_pair_of_not_atLeast {α : Type} {P : α → Prop} {cnt : Nat}
    (hmax : ¬ AtLeast (cnt + 1) P) (xs : List α)
    (hlen : xs.length = cnt + 1) (hP : ∀ x ∈ xs, P x) :
    ∃ (a b : Nat) (hab : a < b) (hb : b < cnt + 1),
      xs[a]'(by omega) = xs[b]'(by omega) := by
  apply Classical.byContradiction
  intro hno
  apply hmax
  refine ⟨xs, hlen, nodup_of_pairwise_ne xs ?_, hP⟩
  intro a b ha hb hab heq
  exact hno ⟨a, b, hab, by omega, heq⟩

private theorem objPath_of_chain_steps (c : CoreTBox p) {i : Interpretation datatypeMap}
    (hm : p.Models i) {b : RBranch} {env : Nat → i.Object} (hr : b.Realizes c i env)
    {nodes roles body : Array Nat}
    (hsteps : ∀ t, t < body.size →
      (roles.getD t 0, nodes.getD t 0, nodes.getD (t + 1) 0) ∈ b.edges ∧
      body.getD t 0 ∈ (c.index.superRoles.getD (roles.getD t 0) #[]).toList) :
    ∀ k, k ≤ body.size →
      objPath i ((body.toList.drop (body.size - k)).map c.role)
        (env (nodes.getD (body.size - k) 0)) (env (nodes.getD body.size 0)) := by
  intro k hk
  induction k with
  | zero =>
    have hdrop : body.toList.drop (body.size - 0) = [] := by
      simp [List.drop_eq_nil_iff]
    rw [hdrop, Nat.sub_zero]
    rfl
  | succ k ih =>
    let idx := body.size - (k + 1)
    have hidxLt : idx < body.size := by omega
    have hidx1 : idx + 1 = body.size - k := by omega
    have hdrop : body.toList.drop idx = body[idx] :: body.toList.drop (idx + 1) := by
      have hlen : idx < body.toList.length := by simpa using hidxLt
      rw [List.drop_eq_getElem_cons hlen]
      simp
    have hgetD : body.getD idx 0 = body[idx] := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidxLt]
    rw [show body.size - (k + 1) = idx from rfl, hdrop, List.map_cons]
    obtain ⟨hedge, hsup⟩ := hsteps idx hidxLt
    have hrel := c.index_superRoles_sound i hm hsup (env (nodes.getD idx 0))
      (env (nodes.getD (idx + 1) 0)) (hr.edges _ _ _ hedge)
    rw [hgetD] at hrel
    exact ⟨env (nodes.getD (idx + 1) 0), hrel, hidx1 ▸ ih (by omega)⟩

mutual

/-- Branch-level soundness of `checkIntRefute`. -/
theorem checkIntRefuteBranch_sound (c : CoreTBox p) {i : Interpretation datatypeMap}
    (hm : p.Models i) {st : State} (hsat : SatFactsSound c st i)
    (b : RBranch) (env : Nat → i.Object) (hr : b.Realizes c i env) :
    ∀ (pf : IntRefute), checkIntRefute c c.index st b pf = true → False
  | .clashBot u j, hchk => by
      obtain ⟨hlab, hbot⟩ := Bool.and_eq_true_iff.mp hchk
      have hhold := (hasLabel_sound hr hlab).2
      cases hc : c.concept j with
      | bottom => rw [hc] at hhold; exact hhold
      | _ => rw [hc] at hbot; cases hbot
  | .clashDual u j k, hchk => by
      simp only [checkIntRefute, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨hlj, hlk⟩, hdual | hdual⟩ := hchk
      · have hj := (hasLabel_sound hr hlj).2
        have hk := (hasLabel_sound hr hlk).2
        rw [c.concept_eq_of_getElem? (Table.lookup_spec hdual)] at hk
        exact ((holds_dual i (env u) (c.concept j)).mp hk) hj
      · have hj := (hasLabel_sound hr hlj).2
        have hk := (hasLabel_sound hr hlk).2
        rw [c.concept_eq_of_getElem? (Table.lookup_spec hdual)] at hj
        exact ((holds_dual i (env u) (c.concept k)).mp hj) hk
  | .clashSat u j, hchk => by
      obtain ⟨hlj, hst⟩ := Bool.and_eq_true_iff.mp hchk
      have hj := (hasLabel_sound hr hlj).2
      cases hno : st.nodeOf[j]? with
      | none => rw [hno] at hst; cases hst
      | some v =>
        rw [hno] at hst
        obtain ⟨hvlt, hcl⟩ := Bool.and_eq_true_iff.mp hst
        exact hsat.clashed j v hno (decide_eq_true_eq.mp hvlt) hcl (env u) hj
  | .clashNeqSelf u, hchk =>
      hr.negs u u (Std.HashSet.contains_iff_mem.mp hchk) rfl
  | .clashIrref u idx, hchk => by
      unfold checkIntRefute at hchk
      cases hirr : c.irreflexive[idx]? with
      | none => rw [hirr] at hchk; cases hchk
      | some r =>
        rw [hirr] at hchk
        have hedge := hr.edges r u u (Std.HashSet.contains_iff_mem.mp hchk)
        exact (c.irreflexive_iff i).mpr hm.irreflexive r (mem_of_array_getElem? hirr) (env u) hedge
  | .clashAsym u w idx, hchk => by
      unfold checkIntRefute at hchk
      cases hasy : c.asymmetric[idx]? with
      | none => rw [hasy] at hchk; cases hchk
      | some r =>
        rw [hasy] at hchk
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hchk
        exact (c.asymmetric_iff i).mpr hm.asymmetric r (mem_of_array_getElem? hasy) (env u) (env w)
          (hr.edges r u w (Std.HashSet.contains_iff_mem.mp h1))
          (hr.edges r w u (Std.HashSet.contains_iff_mem.mp h2))
  | .clashDisj u w idx, hchk => by
      unfold checkIntRefute at hchk
      cases hdisj : c.disjoint[idx]? with
      | none => rw [hdisj] at hchk; cases hchk
      | some rs =>
        rw [hdisj] at hchk
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hchk
        exact (c.disjoint_iff i).mpr hm.disjoint rs (mem_of_array_getElem? hdisj) (env u) (env w)
          ⟨hr.edges rs.1 u w (Std.HashSet.contains_iff_mem.mp h1),
           hr.edges rs.2 u w (Std.HashSet.contains_iff_mem.mp h2)⟩
  | .clashSelfNeg u j ρ, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hlj, hedge⟩, hjN⟩, hnd⟩ := hchk
      have hj := (hasLabel_sound hr hlj).2
      have hrel := hr.edges ρ u u (Std.HashSet.contains_iff_mem.mp hedge)
      cases hget : c.table.nodes.getD j .top with
      | atom cpt =>
        cases cpt with
        | self r pos =>
          cases pos with
          | true => rw [hget] at hnd; cases hnd
          | false =>
            rw [hget] at hnd; dsimp only at hnd
            have hlk := beq_iff_eq.mp hnd
            have hcj := c.concept_of_node_atom (node_getElem?_of_getD c hjN hget)
            rw [hcj] at hj
            rw [c.role_eq_of_getElem? (Table.lookupRole_spec hlk)] at hrel
            exact hj hrel
        | _ => rw [hget] at hnd; cases hnd
      | _ => rw [hget] at hnd; cases hnd
  | .clashDiffInd u idx, hchk => by
      unfold checkIntRefute at hchk
      cases hdiff : c.diffInds[idx]? with
      | none => rw [hdiff] at hchk; cases hchk
      | some ab =>
        rw [hdiff] at hchk
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hchk
        exact (c.diffInds_iff i).mpr hm.diffInds ab (mem_of_array_getElem? hdiff) (env u)
          ⟨(hasLabel_sound hr h1).2, (hasLabel_sound hr h2).2⟩
  | .clashNegObj u w idx, hchk => by
      unfold checkIntRefute at hchk
      cases hneg : c.negObjAssertions[idx]? with
      | none => rw [hneg] at hchk; cases hchk
      | some rab =>
        rw [hneg] at hchk
        simp only [Bool.and_eq_true] at hchk
        exact (c.negObjAssertions_iff i).mpr hm.negObjAssertions rab (mem_of_array_getElem? hneg)
          (env u) (env w) (hasLabel_sound hr hchk.1.2).2 (hasLabel_sound hr hchk.2).2
          (hr.edges rab.1 u w (Std.HashSet.contains_iff_mem.mp hchk.1.1))
  | .clashData u js, hchk => by
      unfold checkIntRefute at hchk
      dsimp only at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨_, hallJs⟩, ⟨hcsp, hnoneB⟩⟩ := hchk
      have hnone : solveDataCSP (mkSubjectsDataCSP p [(0, js.toList.map c.concept)] []) = none :=
        Option.isNone_iff_eq_none.mp hnoneB
      have hreal : (mkSubjectsDataCSP p [(0, js.toList.map c.concept)] []).Realizes i (fun _ => env u) := by
        refine mkSubjectsDataCSP_realizes_of_models hm ?_ (fun _ h => by simp at h)
        intro sl hsl cpt hcpt
        simp only [List.mem_singleton] at hsl
        subst hsl
        obtain ⟨j, hjMem, rfl⟩ := List.mem_map.mp hcpt
        have hjOk := Bool.and_eq_true_iff.mp (array_all_sound hallJs j hjMem)
        exact (hasLabel_sound hr hjOk.1).2
      exact solveDataCSP_none_unsat hcsp hnone hreal
  | .satTransfer u j ks next, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨hlj, hst⟩, hnext⟩ := hchk
      have hj := (hasLabel_sound hr hlj).2
      cases hno : st.nodeOf[j]? with
      | none => rw [hno] at hst; cases hst
      | some v =>
        rw [hno] at hst
        obtain ⟨hvlt, hallKs⟩ := Bool.and_eq_true_iff.mp hst
        have hksHold : ∀ k ∈ ks.toList, holds i (env u) (c.concept k) := fun k hk =>
          hsat.labels j v hno (decide_eq_true_eq.mp hvlt) k
            (Std.HashSet.contains_iff_mem.mp (array_all_sound hallKs k hk)) (env u) hj
        exact checkIntRefuteBranch_sound c hm hsat (b.addLabels u ks) env (addLabels_realizes hr hksHold) next hnext
  | .addTop u j next, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      have hjTop : holds i (env u) (c.concept j) := by
        rw [c.concept_eq_of_getElem? (Table.lookup_spec hchk.1.2)]; trivial
      exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u j) env (addLabel_realizes hr hjTop) next hchk.2
  | .told u idx next, hchk => by
      unfold checkIntRefute at hchk
      cases htb : c.tbox[idx]? with
      | none => rw [htb] at hchk; cases hchk
      | some lr =>
        rw [htb] at hchk
        obtain ⟨hlhs, hnext⟩ := Bool.and_eq_true_iff.mp hchk
        have hrhs := (c.tbox_iff i).mpr hm.tbox lr (mem_of_array_getElem? htb) (env u)
          (hasLabel_sound hr hlhs).2
        exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u lr.2) env (addLabel_realizes hr hrhs) next hnext
  | .conjElim u j next, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hlj, hjN⟩, hnd⟩ := hchk
      have hj := (hasLabel_sound hr hlj).2
      cases hget : c.table.nodes.getD j .top with
      | conj l r =>
        rw [hget] at hnd
        rw [c.concept_of_node_conj (node_getElem?_of_getD c hjN hget)] at hj
        exact checkIntRefuteBranch_sound c hm hsat ((b.addLabel u l).addLabel u r) env
          (addLabel_realizes (addLabel_realizes hr hj.1) hj.2) next hnd
      | _ => rw [hget] at hnd; cases hnd
  | .conjIntro u l r k next, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hll, hlr⟩, hkN⟩, hnd⟩ := hchk
      cases hget : c.table.nodes.getD k .top with
      | conj l' r' =>
        rw [hget] at hnd
        simp only [Bool.and_eq_true, beq_iff_eq] at hnd
        obtain ⟨⟨rfl, rfl⟩, hnext⟩ := hnd
        have hkHold : holds i (env u) (c.concept k) := by
          rw [c.concept_of_node_conj (node_getElem?_of_getD c hkN hget)]
          exact ⟨(hasLabel_sound hr hll).2, (hasLabel_sound hr hlr).2⟩
        exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u k) env (addLabel_realizes hr hkHold) next hnext
      | _ => rw [hget] at hnd; cases hnd
  | .disjIntro u j k isRight next, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hlj, hkN⟩, hnd⟩ := hchk
      cases hget : c.table.nodes.getD k .top with
      | disj l r =>
        rw [hget] at hnd
        obtain ⟨heq, hnext⟩ := Bool.and_eq_true_iff.mp hnd
        have hkHold : holds i (env u) (c.concept k) := by
          rw [c.concept_of_node_disj (node_getElem?_of_getD c hkN hget)]
          cases isRight with
          | true =>
            have hEq := beq_iff_eq.mp heq; subst hEq
            exact .inr (hasLabel_sound hr hlj).2
          | false =>
            have hEq := beq_iff_eq.mp heq; subst hEq
            exact .inl (hasLabel_sound hr hlj).2
        exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u k) env (addLabel_realizes hr hkHold) next hnext
      | _ => rw [hget] at hnd; cases hnd
  | .existIntro u w ρ f k next, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hedge, hwf⟩, hkN⟩, hnd⟩ := hchk
      have hrel := hr.edges ρ u w (Std.HashSet.contains_iff_mem.mp hedge)
      have hf := (hasLabel_sound hr hwf).2
      cases hget : c.table.nodes.getD k .top with
      | some r f' =>
        rw [hget] at hnd
        simp only [Bool.and_eq_true, beq_iff_eq] at hnd
        obtain ⟨⟨hsup, rfl⟩, hnext⟩ := hnd
        have hkHold : holds i (env u) (c.concept k) := by
          rw [c.concept_of_node_some (node_getElem?_of_getD c hkN hget)]
          exact ⟨env w, c.index_superRoles_sound i hm (mem_of_contains_array hsup) _ _ hrel, hf⟩
        exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u k) env (addLabel_realizes hr hkHold) next hnext
      | min cnt r f' =>
        cases cnt with
        | zero => rw [hget] at hnd; cases hnd
        | succ m =>
          cases m with
          | zero =>
            rw [hget] at hnd
            simp only [Bool.and_eq_true, beq_iff_eq] at hnd
            obtain ⟨⟨hsup, rfl⟩, hnext⟩ := hnd
            have hkHold : holds i (env u) (c.concept k) := by
              rw [c.concept_of_node_min (node_getElem?_of_getD c hkN hget)]
              refine ⟨[env w], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun z hz => ?_⟩
              rw [List.mem_singleton.mp hz]
              exact ⟨c.index_superRoles_sound i hm (mem_of_contains_array hsup) _ _ hrel, hf⟩
            exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u k) env (addLabel_realizes hr hkHold) next hnext
          | succ _ => rw [hget] at hnd; cases hnd
      | _ => rw [hget] at hnd; cases hnd
  | .selfIntro u ρ k next, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hedge, hkN⟩, hnd⟩ := hchk
      have hrel := hr.edges ρ u u (Std.HashSet.contains_iff_mem.mp hedge)
      cases hget : c.table.nodes.getD k .top with
      | atom cpt =>
        cases cpt with
        | self r pos =>
          cases pos with
          | false => rw [hget] at hnd; cases hnd
          | true =>
            rw [hget] at hnd
            simp only [Bool.and_eq_true, beq_iff_eq] at hnd
            have hkHold : holds i (env u) (c.concept k) := by
              rw [c.concept_of_node_atom (node_getElem?_of_getD c hkN hget)]
              rw [c.role_eq_of_getElem? (Table.lookupRole_spec hnd.1)] at hrel
              exact hrel
            exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u k) env (addLabel_realizes hr hkHold) next hnd.2
        | _ => rw [hget] at hnd; cases hnd
      | _ => rw [hget] at hnd; cases hnd
  | .selfElim u j ρ next, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hlj, hjN⟩, hnd⟩ := hchk
      have hj := (hasLabel_sound hr hlj).2
      cases hget : c.table.nodes.getD j .top with
      | atom cpt =>
        cases cpt with
        | self r pos =>
          cases pos with
          | false => rw [hget] at hnd; cases hnd
          | true =>
            rw [hget] at hnd
            simp only [Bool.and_eq_true, beq_iff_eq] at hnd
            rw [c.concept_of_node_atom (node_getElem?_of_getD c hjN hget)] at hj
            have hrel : holdsOriented i (c.role ρ) (env u) (env u) := by
              rw [c.role_eq_of_getElem? (Table.lookupRole_spec hnd.1)]; exact hj
            exact checkIntRefuteBranch_sound c hm hsat (b.addEdge ρ u u) env (addEdge_realizes hr hrel) next hnd.2
        | _ => rw [hget] at hnd; cases hnd
      | _ => rw [hget] at hnd; cases hnd
  | .reflexiveEdge u idx next, hchk => by
      unfold checkIntRefute at hchk
      obtain ⟨_, hrf⟩ := Bool.and_eq_true_iff.mp hchk
      cases href : c.reflexive[idx]? with
      | none => rw [href] at hrf; cases hrf
      | some r =>
        rw [href] at hrf
        have hrel := (c.reflexive_iff i).mpr hm.reflexive r (mem_of_array_getElem? href) (env u)
        exact checkIntRefuteBranch_sound c hm hsat (b.addEdge r u u) env (addEdge_realizes hr hrel) next hrf
  | .roleSub u w ρ s next, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true] at hchk
      have hrel := c.index_superRoles_sound i hm (mem_of_contains_array hchk.1.2)
        (env u) (env w) (hr.edges ρ u w (Std.HashSet.contains_iff_mem.mp hchk.1.1))
      exact checkIntRefuteBranch_sound c hm hsat (b.addEdge s u w) env (addEdge_realizes hr hrel) next hchk.2
  | .roleInv u w ρ next, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hrel := (holdsOriented_index_inverse c i hchk.1.2 (env w) (env u)).mpr
        (hr.edges ρ u w (Std.HashSet.contains_iff_mem.mp hchk.1.1))
      exact checkIntRefuteBranch_sound c hm hsat (b.addEdge (c.index.inverse.getD ρ ρ) w u) env
        (addEdge_realizes hr hrel) next hchk.2
  | .roleChain nodes roles chainIdx next, hchk => by
      unfold checkIntRefute at hchk
      cases hch : c.chains[chainIdx]? with
      | none => rw [hch] at hchk; cases hchk
      | some ch =>
        rw [hch] at hchk
        dsimp only at hchk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
        obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hstepsB⟩, hnext⟩ := hchk
        have hsteps : ∀ t, t < ch.body.size →
            (roles.getD t 0, nodes.getD t 0, nodes.getD (t + 1) 0) ∈ b.edges ∧
            ch.body.getD t 0 ∈ (c.index.superRoles.getD (roles.getD t 0) #[]).toList := by
          intro t ht
          have h1 := Bool.and_eq_true_iff.mp (allRange_sound hstepsB t ht)
          exact ⟨Std.HashSet.contains_iff_mem.mp h1.1, mem_of_contains_array h1.2⟩
        have hpath := objPath_of_chain_steps c hm hr hsteps ch.body.size (Nat.le_refl _)
        rw [Nat.sub_self, List.drop_zero] at hpath
        have hrel := (c.chains_iff i).mpr hm.chains ch (mem_of_array_getElem? hch)
          (env (nodes.getD 0 0)) (env (nodes.getD ch.body.size 0)) hpath
        exact checkIntRefuteBranch_sound c hm hsat
          (b.addEdge ch.head (nodes.getD 0 0) (nodes.getD ch.body.size 0)) env
          (addEdge_realizes hr hrel) next hnext
  | .existsElim u j next, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hlj, hjN⟩, hnd⟩ := hchk
      obtain ⟨huLt, hj⟩ := hasLabel_sound hr hlj
      cases hget : c.table.nodes.getD j .top with
      | some ρ f =>
        rw [hget] at hnd
        rw [c.concept_of_node_some (node_getElem?_of_getD c hjN hget)] at hj
        obtain ⟨y, hxy, hyf⟩ := hj
        have hat : AtLeast 1 (fun z => holdsOriented i (c.role ρ) (env u) z ∧ holds i z (c.concept f)) :=
          ⟨[y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
           fun z hz => (List.mem_singleton.mp hz) ▸ ⟨hxy, hyf⟩⟩
        obtain ⟨env', hr'⟩ := addMinWitnesses_realizes hr huLt hat
        exact checkIntRefuteBranch_sound c hm hsat (b.addMinWitnesses u ρ f 1) env' hr' next hnd
      | min cnt ρ f =>
        rw [hget] at hnd
        obtain ⟨_, hnext⟩ := Bool.and_eq_true_iff.mp hnd
        rw [c.concept_of_node_min (node_getElem?_of_getD c hjN hget)] at hj
        obtain ⟨env', hr'⟩ := addMinWitnesses_realizes hr huLt hj
        exact checkIntRefuteBranch_sound c hm hsat (b.addMinWitnesses u ρ f cnt) env' hr' next hnext
      | _ => rw [hget] at hnd; cases hnd
  | .allElim u w j ρ next, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hlj, hedge⟩, hjN⟩, hnd⟩ := hchk
      have hj := (hasLabel_sound hr hlj).2
      have hrel := hr.edges ρ u w (Std.HashSet.contains_iff_mem.mp hedge)
      cases hget : c.table.nodes.getD j .top with
      | all ρ' g' =>
        rw [hget] at hnd
        obtain ⟨hsup, hnext⟩ := Bool.and_eq_true_iff.mp hnd
        rw [c.concept_of_node_all (node_getElem?_of_getD c hjN hget)] at hj
        have hg := hj (env w) (c.index_superRoles_sound i hm (mem_of_contains_array hsup) _ _ hrel)
        exact checkIntRefuteBranch_sound c hm hsat (b.addLabel w g') env (addLabel_realizes hr hg) next hnext
      | _ => rw [hget] at hnd; cases hnd
  | .nomMerge u w j next, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨hlu, hlw⟩, _⟩, hnom⟩, hnext⟩ := hchk
      have hu := (hasLabel_sound hr hlu).2
      have hw := (hasLabel_sound hr hlw).2
      cases hcj : c.concept j with
      | nom a pos =>
        cases pos with
        | false => rw [hcj] at hnom; cases hnom
        | true =>
          rw [hcj] at hu hw
          have heqObj : env u = env w := hu.trans hw.symm
          exact checkIntRefuteBranch_sound c hm hsat (b.mergeNodes u w) env (mergeNodes_realizes hr heqObj) next hnext
      | _ => rw [hcj] at hnom; cases hnom
  | .introNom a j next, hchk => by
      unfold checkIntRefute at hchk
      dsimp only at hchk
      obtain ⟨hlk, hnext⟩ := Bool.and_eq_true_iff.mp hchk
      have hlkEq := beq_iff_eq.mp hlk
      let w := b.nextNode
      let env' : Nat → i.Object := fun x => if x = w then i.individuals a else env x
      have henvLt : ∀ x, x < w → env' x = env x := fun x hx => ite_eq_right (by omega)
      have hr' : ({ b with
          labels := b.labels.alter w fun o => some ((o.getD {}).insert j)
          nextNode := w + 1 } : RBranch).Realizes c i env' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x s hs k hk
          rw [Std.HashMap.getElem?_alter] at hs
          by_cases heq : w == x
          · have hEq := beq_iff_eq.mp heq; subst hEq
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs
            subst hs
            rcases Std.HashSet.mem_insert.mp hk with hkeq | h0
            · rw [← beq_iff_eq.mp hkeq, c.concept_eq_of_getElem? (Table.lookup_spec hlkEq)]
              simp [env', holds]
            · cases hget : b.labels[w]? with
              | none => rw [hget] at h0; simp at h0
              | some s0 => exact absurd (hr.labelsLt w s0 hget) (Nat.lt_irrefl _)
          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hs
            rw [henvLt x (hr.labelsLt x s hs)]
            exact hr.labels x s hs k hk
        · intro ρ x y hmem
          obtain ⟨hx, hy⟩ := hr.edgesLt ρ x y hmem
          rw [henvLt x hx, henvLt y hy]; exact hr.edges ρ x y hmem
        · intro x y hmem
          obtain ⟨hx, hy⟩ := hr.negsLt x y hmem
          rw [henvLt x hx, henvLt y hy]; exact hr.negs x y hmem
        · intro x s hs
          rw [Std.HashMap.getElem?_alter] at hs
          by_cases heq : w == x
          · have hEq := beq_iff_eq.mp heq; subst hEq; dsimp only; omega
          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hs
            have := hr.labelsLt x s hs; dsimp only; omega
        · intro ρ x y hmem
          obtain ⟨hx, hy⟩ := hr.edgesLt ρ x y hmem; dsimp only; exact ⟨by omega, by omega⟩
        · intro x y hmem
          obtain ⟨hx, hy⟩ := hr.negsLt x y hmem; dsimp only; exact ⟨by omega, by omega⟩
      exact checkIntRefuteBranch_sound c hm hsat _ env' hr' next hnext
  | .aboxClass u idx next, hchk => by
      unfold checkIntRefute at hchk
      cases hca : c.classAssertions[idx]? with
      | none => rw [hca] at hchk; cases hchk
      | some ac =>
        rw [hca] at hchk
        obtain ⟨hlu, hnext⟩ := Bool.and_eq_true_iff.mp hchk
        have hcHold := (c.classAssertions_iff i).mpr hm.classAssertions ac (mem_of_array_getElem? hca)
          (env u) (hasLabel_sound hr hlu).2
        exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u ac.2) env (addLabel_realizes hr hcHold) next hnext
  | .aboxObj u w idx next, hchk => by
      unfold checkIntRefute at hchk
      cases hoa : c.objAssertions[idx]? with
      | none => rw [hoa] at hchk; cases hchk
      | some rab =>
        rw [hoa] at hchk
        simp only [Bool.and_eq_true] at hchk
        have hrel := (c.objAssertions_iff i).mpr hm.objAssertions rab (mem_of_array_getElem? hoa)
          (env u) (env w) (hasLabel_sound hr hchk.1.1).2 (hasLabel_sound hr hchk.1.2).2
        exact checkIntRefuteBranch_sound c hm hsat (b.addEdge rab.1 u w) env (addEdge_realizes hr hrel) next hchk.2
  | .aboxSame u idx next, hchk => by
      unfold checkIntRefute at hchk
      cases hsa : c.sameInds[idx]? with
      | none => rw [hsa] at hchk; cases hchk
      | some ab =>
        rw [hsa] at hchk
        obtain ⟨hlu, hnext⟩ := Bool.and_eq_true_iff.mp hchk
        have hbHold := (c.sameInds_iff i).mpr hm.sameInds ab (mem_of_array_getElem? hsa)
          (env u) (hasLabel_sound hr hlu).2
        exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u ab.2) env (addLabel_realizes hr hbHold) next hnext
  | .aboxData u idx isNeg next, hchk => by
      unfold checkIntRefute at hchk
      dsimp only at hchk
      cases isNeg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        cases hda : c.dataAssertions[idx]? with
        | none => rw [hda] at hchk; cases hchk
        | some ad =>
          rw [hda] at hchk
          obtain ⟨hlu, hnext⟩ := Bool.and_eq_true_iff.mp hchk
          have hdHold := (c.dataAssertions_iff i).mpr hm.dataAssertions ad (mem_of_array_getElem? hda)
            (env u) (hasLabel_sound hr hlu).2
          exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u ad.2) env (addLabel_realizes hr hdHold) next hnext
      | true =>
        simp only [↓reduceIte] at hchk
        cases hda : c.negDataAssertions[idx]? with
        | none => rw [hda] at hchk; cases hchk
        | some ad =>
          rw [hda] at hchk
          obtain ⟨hlu, hnext⟩ := Bool.and_eq_true_iff.mp hchk
          have hdHold := (c.negDataAssertions_iff i).mpr hm.negDataAssertions ad (mem_of_array_getElem? hda)
            (env u) (hasLabel_sound hr hlu).2
          exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u ad.2) env (addLabel_realizes hr hdHold) next hnext
  | .dataImpliesStep u j k next, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨hlj, _⟩, _⟩, himp⟩, hnext⟩ := hchk
      cases hlow : dataLower (c.concept j) with
      | none => rw [hlow] at himp; cases himp
      | some low =>
        rw [hlow] at himp
        have hkHold := dataImplies_sound i hm hlow (beq_iff_eq.mp himp) (env u) (hasLabel_sound hr hlj).2
        exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u k) env (addLabel_realizes hr hkHold) next hnext
  | .disjElim u j left right, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hlj, hjN⟩, hnd⟩ := hchk
      have hj := (hasLabel_sound hr hlj).2
      cases hget : c.table.nodes.getD j .top with
      | disj l r =>
        rw [hget] at hnd
        obtain ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hnd
        rw [c.concept_of_node_disj (node_getElem?_of_getD c hjN hget)] at hj
        rcases hj with hl | hr0
        · exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u l) env (addLabel_realizes hr hl) left hL
        · exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u r) env (addLabel_realizes hr hr0) right hR
      | _ => rw [hget] at hnd; cases hnd
  | .choose u j negJ pos neg, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      obtain ⟨⟨⟨⟨_, _⟩, hlk⟩, hP⟩, hN⟩ := hchk
      rcases Classical.em (holds i (env u) (c.concept j)) with hj | hnj
      · exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u j) env (addLabel_realizes hr hj) pos hP
      · have hnegHold : holds i (env u) (c.concept negJ) := by
          rw [c.concept_eq_of_getElem? (Table.lookup_spec hlk)]
          exact (holds_dual i (env u) (c.concept j)).mpr hnj
        exact checkIntRefuteBranch_sound c hm hsat (b.addLabel u negJ) env (addLabel_realizes hr hnegHold) neg hN
  | .maxMerge u j ws roles branches, hchk => by
      unfold checkIntRefute at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hlj, hjN⟩, hnd⟩ := hchk
      have hj := (hasLabel_sound hr hlj).2
      cases hget : c.table.nodes.getD j .top with
      | max cnt s d =>
        rw [hget] at hnd
        simp only [Bool.and_eq_true, beq_iff_eq] at hnd
        obtain ⟨⟨⟨⟨hwsz, _⟩, hsuccs⟩, hcov⟩, hbrs⟩ := hnd
        rw [c.concept_of_node_max (node_getElem?_of_getD c hjN hget)] at hj
        have hP : ∀ x ∈ ws.toList.map env,
            holdsOriented i (c.role s) (env u) x ∧ holds i x (c.concept d) := by
          intro x hx
          obtain ⟨w, hwMem, rfl⟩ := List.mem_map.mp hx
          obtain ⟨t, htlt, rfl⟩ := List.getElem_of_mem hwMem
          have htcnt : t < cnt + 1 := by simp only [Array.length_toList] at htlt; omega
          have hwtEq : ws.getD t 0 = ws.toList[t] := by
            have htA : t < ws.size := by omega
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem htA]
          have h1 := allRange_sound hsuccs t htcnt
          simp only [Bool.and_eq_true] at h1
          rw [hwtEq] at h1
          have hrel := c.index_superRoles_sound i hm (mem_of_contains_array h1.1.2)
            (env u) (env ws.toList[t]) (hr.edges _ _ _ (Std.HashSet.contains_iff_mem.mp h1.1.1))
          exact ⟨hrel, (hasLabel_sound hr h1.2).2⟩
        have hlen : (ws.toList.map env).length = cnt + 1 := by simp [hwsz]
        obtain ⟨a, bIdx, hab, hbLt, heqEnv⟩ := exists_eq_pair_of_not_atLeast hj _ hlen hP
        have haSz : a < ws.size := by omega
        have hbSz : bIdx < ws.size := by omega
        have hwaEq : ws.getD a 0 = ws[a] := by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem haSz]
        have hwbEq : ws.getD bIdx 0 = ws[bIdx] := by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hbSz]
        have heqObj : env (ws.getD a 0) = env (ws.getD bIdx 0) := by
          rw [hwaEq, hwbEq]
          simpa using heqEnv
        have hc1 := allRange_sound (allRange_sound hcov a haSz) bIdx hbSz
        rw [ite_eq_left hab] at hc1
        simp only [Bool.or_eq_true] at hc1
        rcases hc1 with (hne1 | hne2) | hany
        · exact hr.negs _ _ (Std.HashSet.contains_iff_mem.mp hne1) heqObj
        · exact hr.negs _ _ (Std.HashSet.contains_iff_mem.mp hne2) heqObj.symm
        · obtain ⟨br, hbrMem, hbrEq⟩ := List.any_eq_true.mp hany
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hbrEq
          have hbr1 : br.1 = ws.getD a 0 := beq_iff_eq.mp h1
          have hbr2 : br.2.1 = ws.getD bIdx 0 := beq_iff_eq.mp h2
          exact checkMergeBranches_sound c hm hsat b env hr branches hbrs br.1 br.2.1 br.2.2 hbrMem
            (by rw [hbr1, hbr2]; exact heqObj)
      | _ => rw [hget] at hnd; cases hnd

private theorem checkMergeBranches_sound (c : CoreTBox p) {i : Interpretation datatypeMap}
    (hm : p.Models i) {st : State} (hsat : SatFactsSound c st i)
    (b : RBranch) (env : Nat → i.Object) (hr : b.Realizes c i env) :
    ∀ (branches : List (Nat × Nat × IntRefute)),
      checkMergeBranches c c.index st b branches = true →
      ∀ w₁ w₂ sub, (w₁, w₂, sub) ∈ branches → env w₁ = env w₂ → False
  | [], _, _, _, _, hmem, _ => by cases hmem
  | (a₁, a₂, sub₀) :: rest, hbrs, w₁, w₂, sub, hmem, heqObj => by
      unfold checkMergeBranches at hbrs
      obtain ⟨hHd, hTl⟩ := Bool.and_eq_true_iff.mp hbrs
      rcases List.mem_cons.mp hmem with h0 | htl
      · cases h0
        exact checkIntRefuteBranch_sound c hm hsat (b.mergeNodes a₁ a₂) env
          (mergeNodes_realizes hr heqObj) sub₀ hHd
      · exact checkMergeBranches_sound c hm hsat b env hr rest hTl w₁ w₂ sub htl heqObj

end

/-! ### 6. Headline Soundness & Classification Corollaries -/

/-- Headline soundness theorem for certified refutations:
    if `checkIntRefuteRoot` succeeds on `premises`, then in every model `i` of `p` satisfying
    `SatFactsSound c st i`, no object `x₀` satisfies all concepts in `premises`. -/
theorem checkIntRefute_sound (c : CoreTBox p) {st : State} {premises : Array Nat} {pf : IntRefute}
    (i : Interpretation datatypeMap) (hm : p.Models i) (hsat : SatFactsSound c st i)
    (hchk : checkIntRefuteRoot c c.index st premises pf = true) :
    ∀ x₀ : i.Object, ¬ (∀ k ∈ premises.toList, holds i x₀ (c.concept k)) := by
  intro x₀ hx₀
  exact checkIntRefuteBranch_sound c hm hsat _ _ (ofPremises_realizes hx₀) pf hchk

/-- Certified class unsatisfiability from `checkIntRefuteRoot #[idxA]`. -/
theorem checkIntRefute_unsat (c : CoreTBox p) (classes : List IRI)
    {a : IRI} {idxA : Nat} {pf : IntRefute}
    (hlk : c.table.lookup (.lit a true) = some idxA)
    (hchk : checkIntRefuteRoot c c.index (runWithABox c classes (aboxSeeds p)).2.1.state #[idxA] pf = true) :
    ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x := by
  intro i hm x hax
  refine checkIntRefute_sound c i hm (runWithABox_satFactsSound c classes i hm) hchk x ?_
  intro k hk
  have hk' : k = idxA := by simpa using hk
  subst hk'
  rw [c.concept_eq_of_getElem? (Table.lookup_spec hlk)]
  exact hax

/-- Certified subsumption `a ⊑ b` from `checkIntRefuteRoot #[idxA, idxNotB]`. -/
theorem checkIntRefute_entails (c : CoreTBox p) (classes : List IRI)
    {a b : IRI} {idxA idxNotB : Nat} {pf : IntRefute}
    (hlkA : c.table.lookup (.lit a true) = some idxA)
    (hlkNotB : c.table.lookup (.lit b false) = some idxNotB)
    (hchk : checkIntRefuteRoot c c.index (runWithABox c classes (aboxSeeds p)).2.1.state
      #[idxA, idxNotB] pf = true) :
    ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x := by
  intro i hm x hax
  apply Classical.byContradiction
  intro hnbx
  refine checkIntRefute_sound c i hm (runWithABox_satFactsSound c classes i hm) hchk x ?_
  intro k hk
  have hk' : k = idxA ∨ k = idxNotB := by simpa using hk
  rcases hk' with rfl | rfl
  · rw [c.concept_eq_of_getElem? (Table.lookup_spec hlkA)]; exact hax
  · rw [c.concept_eq_of_getElem? (Table.lookup_spec hlkNotB)]; exact hnbx

/-- Certified ontology inconsistency from `checkIntRefuteRoot #[]`. -/
theorem checkIntRefute_inconsistent (c : CoreTBox p) (classes : List IRI) {pf : IntRefute}
    (hchk : checkIntRefuteRoot c c.index (runWithABox c classes (aboxSeeds p)).2.1.state #[] pf = true) :
    ∀ i : Interpretation datatypeMap, ¬ p.Models i := by
  intro i hm
  exact checkIntRefute_sound c i hm (runWithABox_satFactsSound c classes i hm) hchk
    (i.individuals (.named "")) (fun _ h => by simp at h)

end Sabrina.OWL2.SatGraph.Coupled
