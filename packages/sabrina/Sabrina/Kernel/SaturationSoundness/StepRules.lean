import Sabrina.Kernel.SaturationSoundness.EdgeReplace

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph

variable {p : Problem}

/-! ### 6. Soundness of `satStepPop`, `satStepIdle`, `satLoop`, and `postClashPass` -/

def AddsSound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (st : State) (scopeOf : Nat → List Nat) (adds : WorkQueue) : Prop :=
  adds.nodes.size = adds.labels.size ∧
  ∀ k, k < adds.nodes.size → adds.nodes[k]! < st.rep.size ∧
    (∀ x, nodePremise c i st.rep scopeOf adds.nodes[k]! x → holds i x (c.concept adds.labels[k]!))

theorem addsSound_of_extends {c : CoreTBox p} {dm : DatatypeMap} {i : Interpretation dm}
    {st st' : State} {s s' : Nat → List Nat} (hext : ExtendsState st st' s s')
    {adds : WorkQueue} (ha : AddsSound c i st s adds) : AddsSound c i st' s' adds := by
  refine ⟨ha.1, fun k hk => ?_⟩
  obtain ⟨hult, hhold⟩ := ha.2 k hk
  exact ⟨Nat.lt_of_lt_of_le hult hext.sizeLe,
    fun x hx => hhold x ((hext.nodePremise_iff hult x).mp hx)⟩

theorem pushAdds_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf)
    {adds : WorkQueue} (hadds : AddsSound c i st scopeOf adds) :
    StateSoundWith c i spec { st with queue := adds.append st.queue } scopeOf :=
  { hs with queueSound := (workQueue_append_sound
      (P := fun u l => u < st.rep.size ∧ ∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept l))
      hadds hs.queueSound) }

structure WorkSound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i) (w : SatWork) : Prop where
  sound : ∃ scopeOf, StateSoundWith c i spec w.st scopeOf
  forwardLt : ∀ u ∈ w.forward, u < w.st.rep.size

/-- Weak state-growth relation: existing nodes keep their representative, scope, and `nodeOf` entry,
    while edges, labels, clashes, watches, and queues may be updated. -/
structure GrowsState (st st' : State) (scopeOf scopeOf' : Nat → List Nat) : Prop where
  sizeLe : st.rep.size ≤ st'.rep.size
  repEq : ∀ u, u < st.rep.size → st'.rep.getD u 0 = st.rep.getD u 0
  scopeEq : ∀ u, u < st.rep.size → scopeOf' u = scopeOf u
  nodeOfMono : ∀ (k w : Nat), st.nodeOf[k]? = some w → st'.nodeOf[k]? = some w

theorem GrowsState.refl (st : State) (scopeOf : Nat → List Nat) :
    GrowsState st st scopeOf scopeOf :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩

theorem GrowsState.trans {st₁ st₂ st₃ : State} {s₁ s₂ s₃ : Nat → List Nat}
    (h12 : GrowsState st₁ st₂ s₁ s₂) (h23 : GrowsState st₂ st₃ s₂ s₃) :
    GrowsState st₁ st₃ s₁ s₃ :=
  ⟨Nat.le_trans h12.sizeLe h23.sizeLe,
   fun u hu => (h23.repEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.repEq u hu),
   fun u hu => (h23.scopeEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.scopeEq u hu),
   fun k w h => h23.nodeOfMono k w (h12.nodeOfMono k w h)⟩

theorem GrowsState.of_extends {st st' : State} {s s' : Nat → List Nat}
    (hext : ExtendsState st st' s s') : GrowsState st st' s s' :=
  ⟨hext.sizeLe, hext.repEq, hext.scopeEq, hext.nodeOfMono⟩

theorem GrowsState.of_same {st st' : State} {s : Nat → List Nat}
    (hrep : st'.rep = st.rep) (hno : st'.nodeOf = st.nodeOf) : GrowsState st st' s s :=
  ⟨by rw [hrep]; exact Nat.le_refl _, fun _ _ => by rw [hrep], fun _ _ => rfl,
   fun _ _ h => by rw [hno]; exact h⟩

theorem GrowsState.nodePremise_iff {c : CoreTBox p} {dm : DatatypeMap} {i : Interpretation dm}
    {st st' : State} {s s' : Nat → List Nat} (hg : GrowsState st st' s s')
    {u : Nat} (hu : u < st.rep.size) (x : i.Object) :
    nodePremise c i st'.rep s' u x ↔ nodePremise c i st.rep s u x := by
  simp only [nodePremise, hg.repEq u hu, hg.scopeEq u hu]

theorem addsSound_of_grows {c : CoreTBox p} {dm : DatatypeMap} {i : Interpretation dm}
    {st st' : State} {s s' : Nat → List Nat} (hg : GrowsState st st' s s')
    {adds : WorkQueue} (ha : AddsSound c i st s adds) : AddsSound c i st' s' adds := by
  refine ⟨ha.1, fun k hk => ?_⟩
  obtain ⟨hult, hhold⟩ := ha.2 k hk
  exact ⟨Nat.lt_of_lt_of_le hult hg.sizeLe,
    fun x hx => hhold x ((hg.nodePremise_iff hult x).mp hx)⟩

theorem ensureWitness_empty_nodeOf (st : State) (f : Nat) (initial : Array Nat) :
    (st.ensureWitness f #[] initial).2.nodeOf[f]? = some (st.ensureWitness f #[] initial).1 := by
  unfold State.ensureWitness
  dsimp only
  have hemp : (#[] : Array Nat).isEmpty = true := rfl
  simp only [hemp, ↓reduceIte]
  cases hexist : st.nodeOf[f]? with
  | some v => simp only [Id.run_pure]; exact hexist
  | none =>
    let v := st.rep.size
    let P (s : State) : Prop := s.nodeOf[f]? = some v
    have h0 : P { st with
        rep := st.rep.push f, universals := st.universals.push #[], functional := st.functional.push #[]
        loops := st.loops.push {}
        nominalWatch := st.nominalWatch.push #[], disjWatch := st.disjWatch.push #[], pathFacts := st.pathFacts.push {}
        labels := st.labels.push {}, labelList := st.labelList.push #[]
        out := st.out.push #[], inn := st.inn.push #[], clashed := st.clashed.push false
        queue := st.queue.push v f
        nodeOf := st.nodeOf.insert f v } := by
      simp [P]
    refine id_bind_inv P (fun (res : Nat × State) => res.2.nodeOf[f]? = some res.1) ?_ ?_
    · apply forIn_array_inv (P := P) h0
      intro _ _ s hs; simp only [Id.run_pure]; exact hs
    · intro s1 hs1
      refine id_bind_inv P (fun (res : Nat × State) => res.2.nodeOf[f]? = some res.1) ?_ ?_
      · apply forIn_array_inv (P := P) hs1
        intro _ _ s hs; simp only [Id.run_pure]; exact hs
      · intro s2 hs2; simp only [Id.run_pure]; exact hs2

/-! #### Decoding helpers for `c.table.nodes.getD i .top` -/

private theorem nodeAt_getElem?_of_ne_top (t : Table) {i : Nat} {nd : Node}
    (h : t.nodes.getD i .top = nd) (hne : nd ≠ .top) :
    i < t.nodes.size ∧ t.nodes[i]? = some nd := by
  have hilt : i < t.nodes.size := by
    apply Classical.byContradiction; intro hge
    have : t.nodes.getD i .top = .top := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hge)]
    exact hne (h.symm.trans this)
  refine ⟨hilt, ?_⟩
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hilt, Option.getD_some] at h
  rw [Array.getElem?_eq_getElem hilt, h]

theorem concept_of_nodeAt_bottom (c : CoreTBox p) {i : Nat}
    (h : c.table.nodes.getD i .top = .bottom) : c.concept i = .bottom := by
  obtain ⟨hilt, hni⟩ := nodeAt_getElem?_of_ne_top c.table h (by intro heq; cases heq)
  have hok := c.wf.nodes i hilt
  unfold Table.NodeOK at hok; rw [hni] at hok
  cases hci : c.table.concepts[i]? with
  | none => rw [hci] at hok; exact absurd hok id
  | some ci => rw [hci] at hok; rw [c.concept_eq_of_getElem? hci, hok]

theorem concept_of_nodeAt_lit (c : CoreTBox p) {i : Nat} {a : IRI} {pos : Bool}
    (h : c.table.nodes.getD i .top = .lit a pos) : c.concept i = .lit a pos := by
  obtain ⟨hilt, hni⟩ := nodeAt_getElem?_of_ne_top c.table h (by intro heq; cases heq)
  have hok := c.wf.nodes i hilt
  unfold Table.NodeOK at hok; rw [hni] at hok
  cases hci : c.table.concepts[i]? with
  | none => rw [hci] at hok; exact absurd hok id
  | some ci => rw [hci] at hok; rw [c.concept_eq_of_getElem? hci, hok]

theorem concept_of_nodeAt_conj (c : CoreTBox p) {i l r : Nat}
    (h : c.table.nodes.getD i .top = .conj l r) :
    c.concept i = .conj (c.concept l) (c.concept r) := by
  obtain ⟨hilt, hni⟩ := nodeAt_getElem?_of_ne_top c.table h (by intro heq; cases heq)
  have hok := c.wf.nodes i hilt
  unfold Table.NodeOK at hok; rw [hni] at hok
  cases hci : c.table.concepts[i]? with
  | none => rw [hci] at hok; exact absurd hok id
  | some ci =>
    rw [hci] at hok
    obtain ⟨_, _, cl, cr, hcl, hcr, rfl⟩ := hok
    rw [c.concept_eq_of_getElem? hci, c.concept_eq_of_getElem? hcl, c.concept_eq_of_getElem? hcr]

theorem concept_of_nodeAt_disj (c : CoreTBox p) {i l r : Nat}
    (h : c.table.nodes.getD i .top = .disj l r) :
    c.table.nodes[i]? = some (.disj l r) ∧ c.concept i = .disj (c.concept l) (c.concept r) := by
  obtain ⟨hilt, hni⟩ := nodeAt_getElem?_of_ne_top c.table h (by intro heq; cases heq)
  refine ⟨hni, ?_⟩
  have hok := c.wf.nodes i hilt
  unfold Table.NodeOK at hok; rw [hni] at hok
  cases hci : c.table.concepts[i]? with
  | none => rw [hci] at hok; exact absurd hok id
  | some ci =>
    rw [hci] at hok
    obtain ⟨_, _, cl, cr, hcl, hcr, rfl⟩ := hok
    rw [c.concept_eq_of_getElem? hci, c.concept_eq_of_getElem? hcl, c.concept_eq_of_getElem? hcr]

theorem concept_of_nodeAt_some (c : CoreTBox p) {i ρ f : Nat}
    (h : c.table.nodes.getD i .top = .some ρ f) :
    c.concept i = .some (c.role ρ) (c.concept f) := by
  obtain ⟨hilt, hni⟩ := nodeAt_getElem?_of_ne_top c.table h (by intro heq; cases heq)
  have hok := c.wf.nodes i hilt
  unfold Table.NodeOK at hok; rw [hni] at hok
  cases hci : c.table.concepts[i]? with
  | none => rw [hci] at hok; exact absurd hok id
  | some ci =>
    rw [hci] at hok
    obtain ⟨_, rr, cf, hrr, hcf, rfl⟩ := hok
    rw [c.concept_eq_of_getElem? hci, c.role_eq_of_getElem? hrr, c.concept_eq_of_getElem? hcf]

theorem concept_of_nodeAt_all (c : CoreTBox p) {i ρ f : Nat}
    (h : c.table.nodes.getD i .top = .all ρ f) :
    c.concept i = .all (c.role ρ) (c.concept f) := by
  obtain ⟨hilt, hni⟩ := nodeAt_getElem?_of_ne_top c.table h (by intro heq; cases heq)
  have hok := c.wf.nodes i hilt
  unfold Table.NodeOK at hok; rw [hni] at hok
  cases hci : c.table.concepts[i]? with
  | none => rw [hci] at hok; exact absurd hok id
  | some ci =>
    rw [hci] at hok
    obtain ⟨_, rr, cf, hrr, hcf, rfl⟩ := hok
    rw [c.concept_eq_of_getElem? hci, c.role_eq_of_getElem? hrr, c.concept_eq_of_getElem? hcf]

theorem concept_of_nodeAt_min (c : CoreTBox p) {i n ρ f : Nat}
    (h : c.table.nodes.getD i .top = .min n ρ f) :
    c.concept i = .min n (c.role ρ) (c.concept f) := by
  obtain ⟨hilt, hni⟩ := nodeAt_getElem?_of_ne_top c.table h (by intro heq; cases heq)
  have hok := c.wf.nodes i hilt
  unfold Table.NodeOK at hok; rw [hni] at hok
  cases hci : c.table.concepts[i]? with
  | none => rw [hci] at hok; exact absurd hok id
  | some ci =>
    rw [hci] at hok
    obtain ⟨_, rr, cf, hrr, hcf, rfl⟩ := hok
    rw [c.concept_eq_of_getElem? hci, c.role_eq_of_getElem? hrr, c.concept_eq_of_getElem? hcf]

theorem concept_of_nodeAt_max (c : CoreTBox p) {i n ρ f : Nat}
    (h : c.table.nodes.getD i .top = .max n ρ f) :
    c.concept i = .max n (c.role ρ) (c.concept f) := by
  obtain ⟨hilt, hni⟩ := nodeAt_getElem?_of_ne_top c.table h (by intro heq; cases heq)
  have hok := c.wf.nodes i hilt
  unfold Table.NodeOK at hok; rw [hni] at hok
  cases hci : c.table.concepts[i]? with
  | none => rw [hci] at hok; exact absurd hok id
  | some ci =>
    rw [hci] at hok
    obtain ⟨_, rr, cf, hrr, hcf, rfl⟩ := hok
    rw [c.concept_eq_of_getElem? hci, c.role_eq_of_getElem? hrr, c.concept_eq_of_getElem? hcf]

theorem concept_of_nodeAt_atom (c : CoreTBox p) {i : Nat} {a : Concept}
    (h : c.table.nodes.getD i .top = .atom a) : c.concept i = a := by
  obtain ⟨hilt, hni⟩ := nodeAt_getElem?_of_ne_top c.table h (by intro heq; cases heq)
  have hok := c.wf.nodes i hilt
  unfold Table.NodeOK at hok; rw [hni] at hok
  cases hci : c.table.concepts[i]? with
  | none => rw [hci] at hok; exact absurd hok id
  | some ci => rw [hci] at hok; rw [c.concept_eq_of_getElem? hci, hok]

/-! #### Array-modify and edge-update helpers -/

private theorem array_modify_eq_set!_getD {α : Type} (xs : Array α) (f : α → α) (d : α)
    {v : Nat} (hv : v < xs.size) :
    xs.modify v f = xs.set! v (f (xs.getD v d)) := by
  apply Array.ext
  · simp [Array.set!, Array.size_setIfInBounds]
  · intro k hk1 hk2
    have hkx : k < xs.size := by simpa using hk1
    by_cases hkv : v = k
    · subst hkv
      simp [Array.set!, Array.setIfInBounds, hv, Array.getD_eq_getD_getElem?, Array.getElem_modify_self]
    · simp [Array.set!, Array.setIfInBounds, hv, Array.getElem_modify_of_ne hkv,
        Array.getElem_set, hkv]

private theorem replaceEdges_eq_set_of_same_targets (st : State) (v : Nat) (edges : Array WitnessEdge)
    (hsame : ∀ k, k < edges.size → (st.out.getD v #[])[k]!.target = edges[k]!.target) :
    st.replaceEdges v edges = { st with out := st.out.set! v edges } := by
  unfold State.replaceEdges
  dsimp only
  let st0 : State := { st with out := st.out.set! v edges }
  refine id_bind_inv (fun s => s = st0) (fun s => s = st0) ?_
    (fun s hs => by simp only [Id.run_pure]; exact hs)
  apply forIn_range_inv (P := fun s => s = st0) rfl
  intro idx _ hidx s hs
  have hbeq : ((st.out.getD v #[])[idx]!.target == edges[idx]!.target) = true :=
    beq_iff_eq.mpr (hsame idx hidx)
  simp only [hbeq, ↓reduceIte, Id.run_pure]
  exact hs

private theorem array_findIdx?_spec {α : Type} {xs : Array α} {p : α → Bool} {idx : Nat}
    (h : xs.findIdx? p = some idx) :
    ∃ hlt : idx < xs.size, p xs[idx] = true := by
  obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
  exact ⟨hlt, hp⟩

theorem pushEdge_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf)
    {v : Nat} (hv : v < st.rep.size)
    {edge : WitnessEdge} (htlt : edge.target < st.rep.size)
    (hgrp : edge.group = (st.out.getD v #[]).size)
    (hcnt : ∀ x, nodePremise c i st.rep scopeOf v x →
      AtLeast edge.count (fun y => holdsOriented i (c.role edge.role) x y ∧ holds i y (c.concept edge.filler)))
    (hwit : ∀ x, nodePremise c i st.rep scopeOf v x →
      ∃ y, holdsOriented i (c.role edge.role) x y ∧ holds i y (c.concept edge.filler) ∧
        nodePremise c i st.rep scopeOf edge.target y) :
    let st' : State := { st with
      out := st.out.modify v (·.push edge)
      inn := st.inn.modify edge.target (·.push (edge.role, v)) }
    StateSoundWith c i spec st' scopeOf ∧
    st'.rep = st.rep ∧ st'.nodeOf = st.nodeOf ∧ st'.labels = st.labels ∧ st'.labelList = st.labelList := by
  have hvOut : v < st.out.size := hs.outSize ▸ hv
  have htInn : edge.target < st.inn.size := hs.innSize ▸ htlt
  have houtV : (st.out.modify v (·.push edge)).getD v #[] = (st.out.getD v #[]).push edge := by
    rw [array_modify_eq_set!_getD st.out _ #[] hvOut]
    simp [Array.set!, Array.getD_eq_getD_getElem?, hvOut]
  have hinnT : (st.inn.modify edge.target (·.push (edge.role, v))).getD edge.target #[] =
      (st.inn.getD edge.target #[]).push (edge.role, v) := by
    rw [array_modify_eq_set!_getD st.inn _ #[] htInn]
    simp [Array.set!, Array.getD_eq_getD_getElem?, htInn]
  refine ⟨{ hs with
    outSize := by simp [hs.outSize]
    innSize := by simp [hs.innSize]
    outCountSound := by
      intro u hu e he
      by_cases huv : v = u
      · subst huv
        rw [houtV] at he ⊢
        simp only [Array.toList_push, List.mem_append, List.mem_singleton, Array.size_push] at he ⊢
        rcases he with h0 | rfl
        · obtain ⟨ht0, hg0, hc0⟩ := hs.outCountSound v hv e h0
          exact ⟨ht0, Nat.lt_succ_of_lt hg0, hc0⟩
        · exact ⟨htlt, by omega, hcnt⟩
      · rw [array_getD_modify_ne _ _ _ huv] at he ⊢
        exact hs.outCountSound u hu e he
    outGroupSound := by
      intro u hu g hg x hx
      by_cases huv : v = u
      · subst huv
        rw [houtV] at hg ⊢
        by_cases hge : g = (st.out.getD v #[]).size
        · subst hge
          obtain ⟨y, hr, hf, hnp⟩ := hwit x hx
          refine ⟨y, fun e he hge' => ?_⟩
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
          rcases he with h0 | rfl
          · have hlt := (hs.outCountSound v hv e h0).2.1
            omega
          · exact ⟨hr, hf, hnp⟩
        · obtain ⟨e0, he0, he0g⟩ := hg
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he0
          have he0Old : e0 ∈ (st.out.getD v #[]).toList := by
            rcases he0 with h0 | rfl
            · exact h0
            · exact absurd (he0g.symm.trans hgrp) hge
          obtain ⟨y, hy⟩ := hs.outGroupSound v hv g ⟨e0, he0Old, he0g⟩ x hx
          refine ⟨y, fun e he heg => ?_⟩
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
          rcases he with h0 | rfl
          · exact hy e h0 heg
          · exact absurd (heg.symm.trans hgrp) hge
      · rw [array_getD_modify_ne _ _ _ huv] at hg ⊢
        exact hs.outGroupSound u hu g hg x hx
    innSound := by
      intro w hw rv hrv
      by_cases hwt : edge.target = w
      · subst hwt
        rw [hinnT] at hrv
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hrv
        rcases hrv with h0 | rfl
        · exact hs.innSound edge.target hw rv h0
        · refine ⟨hv, fun x hx => ?_⟩
          obtain ⟨y, hr, _, hnp⟩ := hwit x hx
          exact ⟨y, hr, hnp⟩
      · rw [array_getD_modify_ne _ _ _ hwt] at hrv
        exact hs.innSound w hw rv hrv
  }, rfl, rfl, rfl, rfl⟩

/-- Helper: setting `clashed[v] := true` preserves `StateSoundWith` whenever `v` is unsatisfiable. -/
theorem setClashed_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v : Nat}
    (hunsat : ∀ x, ¬ nodePremise c i st.rep scopeOf v x) :
    StateSoundWith c i spec { st with clashed := st.clashed.set! v true } scopeOf := by
  refine { hs with
    clashedSize := by simp [hs.clashedSize]
    clashedSound := by
      intro u hu hcl x hx
      by_cases huv : v = u
      · subst huv; exact hunsat x hx
      · have hget : (st.clashed.set! v true).getD u false = st.clashed.getD u false := by
          simp [Array.set!, Array.getD_eq_getD_getElem?, huv]
        rw [hget] at hcl
        exact hs.clashedSound u hu hcl x hx
  }

theorem concept_eq_nom_of_node (c : CoreTBox p) {k : Nat} {a : Individual}
    (hk : k < c.table.nodes.size) (hnd : c.table.nodes.getD k .top = .atom (.nom a true)) :
    c.concept k = .nom a true := by
  have hkC : k < c.table.concepts.size := c.wf.size ▸ hk
  have hok := c.wf.nodes k hk
  unfold Table.NodeOK at hok
  rw [Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem hkC] at hok
  have hget : c.table.nodes[k] = .atom (.nom a true) := by
    simpa [Array.getD_eq_getD_getElem?, hk] using hnd
  rw [hget] at hok
  simpa [CoreTBox.concept, Array.getD_eq_getD_getElem?, hkC] using hok

theorem isBareNominal_exists (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} {spec : PathSpec paths c i} {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v : Nat} (hb : isBareNominal c.table st v = true) :
    v < st.rep.size ∧ ∃ a, ∀ x, nodePremise c i st.rep scopeOf v x ↔ x = i.individuals a := by
  unfold isBareNominal at hb
  by_cases hlt : st.rep.getD v 0 < c.table.nodes.size
  · simp only [hlt, ↓reduceIte] at hb
    cases hnd : c.table.nodes.getD (st.rep.getD v 0) .top with
    | atom cpt =>
      cases cpt with
      | nom a pos =>
        cases pos with
        | false => rw [hnd] at hb; cases hb
        | true =>
          rw [hnd] at hb
          have hno : st.nodeOf[st.rep.getD v 0]? = some v := beq_iff_eq.mp hb
          obtain ⟨hvlt, _, hsc⟩ := hs.nodeOfSound (st.rep.getD v 0) v hno
          have hcon := concept_eq_nom_of_node c hlt hnd
          refine ⟨hvlt, a, fun x => ?_⟩
          simp [nodePremise, hsc, -Array.getD_eq_getD_getElem?, hcon, holds]
      | _ => rw [hnd] at hb; cases hb
    | _ => rw [hnd] at hb; cases hb
  · simp only [hlt, ↓reduceIte] at hb; cases hb

theorem satStepExist_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf)
    {adds : WorkQueue} (hadds : AddsSound c i st scopeOf adds)
    {forward : Std.HashSet Nat} (hfwd : ∀ u ∈ forward, u < st.rep.size)
    {v ρ f count : Nat} (hv : v < st.rep.size)
    (hcnt : ∀ x, nodePremise c i st.rep scopeOf v x →
      AtLeast count (fun y => holdsOriented i (c.role ρ) x y ∧ holds i y (c.concept f))) :
    let res := satStepExist c c.index paths (SatConfig.build c c.index) st adds forward v ρ f count
    ∃ scopeOf',
      StateSoundWith c i spec res.1 scopeOf' ∧
      GrowsState st res.1 scopeOf scopeOf' ∧
      AddsSound c i res.1 scopeOf' res.2.1 ∧
      (∀ u ∈ res.2.2, u < res.1.rep.size) := by
  unfold satStepExist
  dsimp only
  by_cases hc0 : (count == 0) = true
  · simp only [hc0, ↓reduceIte, Id.run_pure]
    exact ⟨scopeOf, hs, GrowsState.refl st scopeOf, hadds, hfwd⟩
  · have hc0f : (count == 0) = false := Bool.eq_false_iff.mpr hc0
    have hpos : 1 ≤ count := by
      have hne : count ≠ 0 := fun h => hc0 (beq_iff_eq.mpr h)
      omega
    simp only [hc0f, Bool.false_eq_true, ↓reduceIte]
    have hfin : ∀ (st' : State) (adds' : WorkQueue) (sc' : Nat → List Nat) (b : Bool),
        StateSoundWith c i spec st' sc' →
        GrowsState st st' scopeOf sc' →
        AddsSound c i st' sc' adds' →
        ∃ scopeOf',
          let res := (if b = true then pure (st', adds', forward.insert v)
                      else pure (st', adds', forward) : Id _).run
          StateSoundWith c i spec res.1 scopeOf' ∧
          GrowsState st res.1 scopeOf scopeOf' ∧
          AddsSound c i res.1 scopeOf' res.2.1 ∧
          (∀ u ∈ res.2.2, u < res.1.rep.size) := by
      intro st' adds' sc' b hs' hg' ha'
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      · exact ⟨sc', hs', hg', ha', fun u hu => Nat.lt_of_lt_of_le (hfwd u hu) hg'.sizeLe⟩
      · refine ⟨sc', hs', hg', ha', fun u hu => ?_⟩
        rcases Std.HashSet.mem_insert.mp hu with heq | h0
        · rw [← beq_iff_eq.mp heq]; exact Nat.lt_of_lt_of_le hv hg'.sizeLe
        · exact Nat.lt_of_lt_of_le (hfwd u h0) hg'.sizeLe
    cases hfind : (st.out.getD v #[]).findIdx? (fun e => e.role == ρ && e.filler == f) with
    | some index =>
      dsimp only
      obtain ⟨hidxLt, hpred⟩ := array_findIdx?_spec hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      obtain ⟨hroleEq, hfillerEq⟩ := hpred
      let outgoing := st.out.getD v #[]
      let g : WitnessEdge → WitnessEdge := fun edge => { edge with count := max count edge.count }
      let edges := outgoing.modify index g
      have hszE : edges.size = outgoing.size := by simp [edges]
      have hedgeFields : ∀ k (hk : k < outgoing.size),
          edges[k]!.role = outgoing[k]!.role ∧
          edges[k]!.filler = outgoing[k]!.filler ∧
          edges[k]!.target = outgoing[k]!.target ∧
          edges[k]!.group = outgoing[k]!.group := by
        intro k hk
        have hkE : k < edges.size := hszE ▸ hk
        rw [getElem!_pos edges k hkE, getElem!_pos outgoing k hk]
        by_cases hik : index = k
        · subst hik
          simp [edges, g, Array.getElem_modify_self]
        · simp [edges, Array.getElem_modify_of_ne hik]
      have hedgesSound : EdgesSound c i st scopeOf v edges := by
        refine ⟨?_, ?_⟩
        · intro e he
          obtain ⟨k, hklt, rfl⟩ := List.mem_iff_getElem.mp he
          have hkE : k < edges.size := by simpa [Array.length_toList] using hklt
          have hkO : k < outgoing.size := hszE ▸ hkE
          simp only [Array.getElem_toList]
          have hmemO : outgoing[k] ∈ outgoing.toList := Array.getElem_mem_toList hkO
          obtain ⟨htlt, hglt, hcntO⟩ := hs.outCountSound v hv outgoing[k] hmemO
          by_cases hik : index = k
          · subst hik
            have hmod : edges[index] = g outgoing[index] := by
              simp [edges, Array.getElem_modify_self]
            rw [hmod]
            refine ⟨htlt, by rw [hszE]; exact hglt, fun x hx => ?_⟩
            dsimp only [g]
            by_cases hle : count ≤ outgoing[index].count
            · rw [Nat.max_eq_right hle]; exact hcntO x hx
            · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]
              rw [hroleEq, hfillerEq]
              exact hcnt x hx
          · have hmod : edges[k] = outgoing[k] := by
              simp [edges, Array.getElem_modify_of_ne hik]
            rw [hmod]
            exact ⟨htlt, by rw [hszE]; exact hglt, hcntO⟩
        · intro grp ⟨e0, he0, he0g⟩ x hx
          obtain ⟨k0, hk0lt, rfl⟩ := List.mem_iff_getElem.mp he0
          have hk0E : k0 < edges.size := by simpa [Array.length_toList] using hk0lt
          have hk0O : k0 < outgoing.size := hszE ▸ hk0E
          simp only [Array.getElem_toList] at he0g
          have hg0 : outgoing[k0]!.group = grp := by
            rw [← (hedgeFields k0 hk0O).2.2.2, getElem!_pos edges k0 hk0E]; exact he0g
          have hmem0 : outgoing[k0]! ∈ outgoing.toList := by
            rw [getElem!_pos outgoing k0 hk0O]; exact Array.getElem_mem_toList hk0O
          obtain ⟨y, hy⟩ := hs.outGroupSound v hv grp ⟨outgoing[k0]!, hmem0, hg0⟩ x hx
          refine ⟨y, fun e he heg => ?_⟩
          obtain ⟨k, hklt, rfl⟩ := List.mem_iff_getElem.mp he
          have hkE : k < edges.size := by simpa [Array.length_toList] using hklt
          have hkO : k < outgoing.size := hszE ▸ hkE
          simp only [Array.getElem_toList] at heg ⊢
          have hposE : edges[k] = edges[k]! := (getElem!_pos edges k hkE).symm
          rw [hposE] at heg ⊢
          have hmemK : outgoing[k]! ∈ outgoing.toList := by
            rw [getElem!_pos outgoing k hkO]; exact Array.getElem_mem_toList hkO
          obtain ⟨hrE, hfE, htE, hgE⟩ := hedgeFields k hkO
          rw [hrE, hfE, htE]
          exact hy outgoing[k]! hmemK (hgE ▸ heg)
      have hrepEq : { st with out := st.out.modify v (·.modify index g) } = st.replaceEdges v edges := by
        have hmod : st.out.modify v (·.modify index g) = st.out.set! v edges :=
          array_modify_eq_set!_getD st.out (·.modify index g) #[] (hs.outSize ▸ hv)
        rw [hmod]
        exact (replaceEdges_eq_set_of_same_targets st v edges (fun k hk =>
          (hedgeFields k (hszE ▸ hk)).2.2.1.symm)).symm
      have hs1 : StateSoundWith c i spec { st with out := st.out.modify v (·.modify index g) } scopeOf := by
        rw [hrepEq]
        exact (replaceEdges_sound c i spec hs hv hszE hedgesSound).1
      exact hfin { st with out := st.out.modify v (·.modify index g) } adds scopeOf _ hs1
        (GrowsState.of_same rfl rfl) hadds
    | none =>
      dsimp only
      let cond := decide (count > 1) ||
        (!((st.loops.getD v {}).contains ρ && (st.labels.getD v {}).contains f) &&
         !(st.out.getD v #[]).any (fun edge =>
           (SatConfig.build c c.index).roleSub.sub c.index edge.role ρ && (st.labels.getD edge.target {}).contains f))
      by_cases hcond : cond = true
      · simp only [cond] at hcond
        simp only [hcond, ↓reduceIte]
        have hrsub : ∀ a b, (SatConfig.build c c.index).roleSub.sub c.index a b = true →
            b ∈ (c.index.superRoles.getD a #[]).toList := fun _ _ h => roleSubTable_sub_sound c.index h
        let scope := st.scopeFor c.index (SatConfig.build c c.index).roleSub v ρ
        let nomDirect : Bool := isNomConcept c.table f && isBareNominal c.table st v
        have hewSound :=
          ensureWitness_sound c i spec hs f (if nomDirect then #[] else scope)
            (SatConfig.build c c.index).initial
            (fun tp htp => satConfig_initial_sound c i hm htp)
        cases hew : st.ensureWitness f (if nomDirect then #[] else scope) (SatConfig.build c c.index).initial with
        | mk w' st1 =>
          dsimp only
          rw [hew] at hewSound
          obtain ⟨sc1, hs1, hext1, hwlt, hwrep, hwsc⟩ := hewSound
          have hv1 : v < st1.rep.size := Nat.lt_of_lt_of_le hv hext1.sizeLe
          have hwit1 : ∀ x, nodePremise c i st1.rep sc1 v x →
              ∃ y, holdsOriented i (c.role ρ) x y ∧ holds i y (c.concept f) ∧
                nodePremise c i st1.rep sc1 w' y := by
            intro x hx
            have hx0 : nodePremise c i st.rep scopeOf v x := (hext1.nodePremise_iff hv x).mp hx
            obtain ⟨y, hxy, hfy⟩ := atLeast_one_exists (hcnt x hx0) hpos
            refine ⟨y, hxy, hfy, ?_, ?_⟩
            · rw [hwrep]; exact hfy
            · intro g hg
              rw [hwsc] at hg
              cases hndB : nomDirect with
              | true => rw [hndB] at hg; simp at hg
              | false =>
                rw [hndB] at hg; simp only [Bool.false_eq_true, ↓reduceIte] at hg
                exact scopeFor_sound c i hm spec hs hrsub hv hg x hx0 y hxy
          let edge : WitnessEdge :=
            { role := ρ, filler := f, target := w', count, group := (st.out.getD v #[]).size }
          have hgrpEq : edge.group = (st1.out.getD v #[]).size := by
            dsimp only [edge]; rw [hext1.outEq v hv]
          have hcnt1 : ∀ x, nodePremise c i st1.rep sc1 v x →
              AtLeast edge.count (fun y => holdsOriented i (c.role edge.role) x y ∧ holds i y (c.concept edge.filler)) :=
            fun x hx => hcnt x ((hext1.nodePremise_iff hv x).mp hx)
          have hpe := pushEdge_sound c i spec hs1 hv1 hwlt hgrpEq hcnt1 hwit1
          let st2 : State := { st1 with
            out := st1.out.modify v (·.push edge)
            inn := st1.inn.modify w' (·.push (ρ, v)) }
          have hs2 : StateSoundWith c i spec st2 sc1 := hpe.1
          have hrep2 : st2.rep = st1.rep := hpe.2.1
          have hno2 : st2.nodeOf = st1.nodeOf := hpe.2.2.1
          have hrep3 := replay_sound c i spec hs2 (u := v) (r := ρ) (v := w') (hrep2 ▸ hv1)
            (fun x hx => by
              obtain ⟨y, hr, _, hnp⟩ := hwit1 x (hrep2 ▸ hx)
              exact ⟨y, hr, hrep2 ▸ hnp⟩)
          let st3 := paths.replay st2 v ρ w'
          have hs3 : StateSoundWith c i spec st3 sc1 := hrep3.1
          have hrep3Eq : st3.rep = st1.rep := hrep3.2.1.trans hrep2
          have hno3Eq : st3.nodeOf = st1.nodeOf := hrep3.2.2.1.trans hno2
          have hg3 : GrowsState st st3 scopeOf sc1 :=
            (GrowsState.of_extends hext1).trans (GrowsState.of_same hrep3Eq hno3Eq)
          have hadds3 : AddsSound c i st3 sc1 adds := addsSound_of_grows hg3 hadds
          have hadds4 : AddsSound c i st3 sc1
              (replayWitness c.index (SatConfig.build c c.index).roleSub (SatConfig.build c c.index).witnessed
                (SatConfig.build c c.index).witnessedFillers st3 adds v ρ w') :=
            replayWitness_sound c i hm spec hs3 hrsub (SatConfig.build c c.index).witnessedFillers
              (hrep3Eq ▸ hv1) (hrep3Eq ▸ hwlt) hadds3
              (fun x hx => by
                obtain ⟨y, hr, _, hnp⟩ := hwit1 x (hrep3Eq ▸ hx)
                exact ⟨y, hr, hrep3Eq ▸ hnp⟩)
          by_cases hndB : (isNomConcept c.table f && isBareNominal c.table st v) = true
          · simp only [hndB, ↓reduceIte]
            have hndParts := Bool.and_eq_true_iff.mp hndB
            have hfb := hndParts.1
            have hvb := hndParts.2
            obtain ⟨_, a, haIff⟩ := isBareNominal_exists c i hs hvb
            have hfNom : ∃ b, c.concept f = .nom b true := by
              unfold isNomConcept at hfb
              by_cases hflt : f < c.table.nodes.size
              · simp only [hflt, ↓reduceIte] at hfb
                cases hfn : c.table.nodes.getD f .top with
                | atom cpt =>
                  cases cpt with
                  | nom b pos =>
                    cases pos with
                    | false => rw [hfn] at hfb; cases hfb
                    | true => exact ⟨b, concept_eq_nom_of_node c hflt hfn⟩
                  | _ => rw [hfn] at hfb; cases hfb
                | _ => rw [hfn] at hfb; cases hfb
              · simp only [hflt, ↓reduceIte] at hfb; cases hfb
            obtain ⟨b, hbEq⟩ := hfNom
            have hrelAB : holdsOriented i (c.role ρ) (i.individuals a) (i.individuals b) := by
              have hva : nodePremise c i st.rep scopeOf v (i.individuals a) := (haIff _).mpr rfl
              obtain ⟨y, hxy, hfy⟩ := atLeast_one_exists (hcnt _ hva) hpos
              rw [hbEq] at hfy; simp only [holds] at hfy
              exact hfy ▸ hxy
            let Q (res : State × WorkQueue × Std.HashSet Nat) : Prop :=
              ∃ scopeOf', StateSoundWith c i spec res.1 scopeOf' ∧
                GrowsState st res.1 scopeOf scopeOf' ∧
                AddsSound c i res.1 scopeOf' res.2.1 ∧
                (∀ u ∈ res.2.2, u < res.1.rep.size)
            refine id_bind_inv (AddsSound c i st3 sc1) Q ?_ ?_
            · apply forIn_array_inv (P := AddsSound c i st3 sc1) hadds4
              intro g hg acc hacc
              split
              · simp only [Id.run_pure]
                refine workQueue_push_sound
                  (P := fun u k => u < st3.rep.size ∧ ∀ x, nodePremise c i st3.rep sc1 u x → holds i x (c.concept k))
                  hacc.1 hacc.2 ⟨hrep3Eq ▸ hwlt, fun y hy => ?_⟩
                have hyF : holds i y (c.concept f) := by
                  have h1 := hy.1; rw [hrep3Eq, hwrep] at h1; exact h1
                rw [hbEq] at hyF; simp only [holds] at hyF
                rw [hyF]
                exact scopeFor_sound c i hm spec hs hrsub hv hg (i.individuals a) ((haIff _).mpr rfl)
                  (i.individuals b) hrelAB
              · simp only [Id.run_pure]; exact hacc
            · intro addsF haddsF
              exact hfin st3 addsF sc1 _ hs3 hg3 haddsF
          · have hndBf : (isNomConcept c.table f && isBareNominal c.table st v) = false :=
              Bool.eq_false_iff.mpr hndB
            simp only [hndBf, Bool.false_eq_true, ↓reduceIte]
            exact hfin st3 (replayWitness c.index (SatConfig.build c c.index).roleSub
                (SatConfig.build c c.index).witnessed (SatConfig.build c c.index).witnessedFillers st3 adds v ρ w')
              sc1 _ hs3 hg3 hadds4
      · have hcondf : cond = false := Bool.eq_false_iff.mpr hcond
        simp only [cond] at hcondf
        simp only [hcondf, Bool.false_eq_true, ↓reduceIte]
        exact hfin st adds scopeOf _ hs (GrowsState.refl st scopeOf) hadds

theorem satStepSelf_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf)
    {adds : WorkQueue} (hadds : AddsSound c i st scopeOf adds)
    {v : Nat} (hv : v < st.rep.size)
    {r : Sabrina.ALC.OrientedRole}
    (hself : ∀ x, nodePremise c i st.rep scopeOf v x → holdsOriented i r x x) :
    let res := satStepSelf c c.index paths (SatConfig.build c c.index) st adds v r
    StateSoundWith c i spec res.1 scopeOf ∧
    res.1.rep = st.rep ∧ res.1.nodeOf = st.nodeOf ∧
    AddsSound c i res.1 scopeOf res.2 := by
  unfold satStepSelf
  dsimp only
  cases hrl : c.table.lookupRole r with
  | none =>
    dsimp only
    exact ⟨hs, rfl, rfl, hadds⟩
  | some role =>
    dsimp only
    have hrSpec := Table.lookupRole_spec hrl
    have hrLt : role < c.table.roles.size := Table.lt_of_getElem? hrSpec
    have hroleSelf : ∀ x, nodePremise c i st.rep scopeOf v x → holdsOriented i (c.role role) x x := by
      intro x hx; rw [c.role_eq_of_getElem? hrSpec]; exact hself x hx
    let inv := c.index.inverse.getD role role
    have hinvSelf : ∀ x, nodePremise c i st.rep scopeOf v x → holdsOriented i (c.role inv) x x :=
      fun x hx => (holdsOriented_index_inverse c i hrLt x x).mpr (hroleSelf x hx)
    let cfg := SatConfig.build c c.index
    let P (tup : State × WorkQueue × Std.HashSet Nat) : Prop :=
      StateSoundWith c i spec tup.1 scopeOf ∧
      tup.1.rep = st.rep ∧ tup.1.nodeOf = st.nodeOf ∧
      tup.1.labels = st.labels ∧ tup.1.labelList = st.labelList ∧
      tup.1.universals = st.universals ∧
      AddsSound c i tup.1 scopeOf tup.2.1 ∧
      (∀ ρ ∈ tup.2.2, ∀ x, nodePremise c i st.rep scopeOf v x → holdsOriented i (c.role ρ) x x)
    refine id_bind_inv P (fun (res : State × WorkQueue) =>
      StateSoundWith c i spec res.1 scopeOf ∧ res.1.rep = st.rep ∧ res.1.nodeOf = st.nodeOf ∧
      AddsSound c i res.1 scopeOf res.2) ?_ ?_
    · apply forIn_array_inv (P := P) ⟨hs, rfl, rfl, rfl, rfl, rfl, hadds, hs.loopsSound v hv⟩
      intro s hsMem ⟨stC, addsC, loops⟩ ⟨hsC, hrepC, hnoC, hlabC, hllC, hunivC, haddsC, hloopsC⟩
      have hsSelf : ∀ x, nodePremise c i st.rep scopeOf v x → holdsOriented i (c.role s) x x := by
        simp only [Array.toList_append, List.mem_append] at hsMem
        rcases hsMem with h1 | h2
        · exact fun x hx => c.index_superRoles_sound i hm h1 x x (hroleSelf x hx)
        · exact fun x hx => c.index_superRoles_sound i hm h2 x x (hinvSelf x hx)
      by_cases hcont : loops.contains s = true
      · simp only [hcont, ↓reduceIte, Id.run_pure]
        exact ⟨hsC, hrepC, hnoC, hlabC, hllC, hunivC, haddsC, hloopsC⟩
      · have hcontf : loops.contains s = false := Bool.eq_false_iff.mpr hcont
        simp only [hcontf, Bool.false_eq_true, ↓reduceIte]
        have hloops1 : ∀ ρ ∈ loops.insert s, ∀ x,
            nodePremise c i st.rep scopeOf v x → holdsOriented i (c.role ρ) x x := by
          intro ρ hρ x hx
          rcases Std.HashSet.mem_insert.mp hρ with heq | h0
          · rw [← beq_iff_eq.mp heq]; exact hsSelf x hx
          · exact hloopsC ρ h0 x hx
        have hrepStep := replay_sound c i spec hsC (u := v) (r := s) (v := v) (hrepC ▸ hv)
          (fun x hx => ⟨x, hsSelf x (hrepC ▸ hx), hx⟩)
        let st1 := paths.replay stC v s v
        have hs1 : StateSoundWith c i spec st1 scopeOf := hrepStep.1
        have hrep1 : st1.rep = st.rep := hrepStep.2.1.trans hrepC
        have hno1 : st1.nodeOf = st.nodeOf := hrepStep.2.2.1.trans hnoC
        have hlab1 : st1.labels = st.labels := hrepStep.2.2.2.1.trans hlabC
        have hll1 : st1.labelList = st.labelList := hrepStep.2.2.2.2.1.trans hllC
        have huniv1 : st1.universals = st.universals := hrepStep.2.2.2.2.2.2.2.2.1.trans hunivC
        have hadds1 : AddsSound c i st1 scopeOf addsC :=
          addsSound_of_grows (GrowsState.of_same hrepStep.2.1 hrepStep.2.2.1) haddsC
        -- Sub-loop 1: labelList
        refine id_bind_inv (AddsSound c i st1 scopeOf) (stepInv P) ?_ ?_
        · apply forIn_array_inv (P := AddsSound c i st1 scopeOf) hadds1
          intro lbl hlbl acc hacc
          simp only [Id.run_pure]
          exact addWitnessed_sound c i hm (st.labels.getD v {}) (hrep1 ▸ hv) hacc
            (fun x hx => ⟨x, hsSelf x (hrep1 ▸ hx), hs1.labelListSound (hrep1 ▸ hv) hlbl x hx⟩)
        · intro adds2 hadds2
          -- Sub-loop 2: universals
          refine id_bind_inv (AddsSound c i st1 scopeOf) (stepInv P) ?_ ?_
          · apply forIn_array_inv (P := AddsSound c i st1 scopeOf) hadds2
            intro ug hug acc hacc
            by_cases hsu : ((s == ug.1) && !(st.labels.getD v {}).contains ug.2) = true
            · simp only [hsu, ↓reduceIte, Id.run_pure]
              have hseq : s = ug.1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hsu).1
              exact workQueue_push_sound
                (P := fun u l => u < st1.rep.size ∧ ∀ x, nodePremise c i st1.rep scopeOf u x → holds i x (c.concept l))
                hacc.1 hacc.2
                ⟨hrep1 ▸ hv, fun x hx =>
                  hs1.universalsSound v (hrep1 ▸ hv) ug hug x hx x (hseq ▸ hsSelf x (hrep1 ▸ hx))⟩
            · have hsuf : ((s == ug.1) && !(st.labels.getD v {}).contains ug.2) = false := Bool.eq_false_iff.mpr hsu
              simp only [hsuf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc
          · intro adds3 hadds3
            -- Sub-loop 3: selfLabels
            let Ps3 (sa : State × WorkQueue) : Prop :=
              StateSoundWith c i spec sa.1 scopeOf ∧
              sa.1.rep = st.rep ∧ sa.1.nodeOf = st.nodeOf ∧
              sa.1.labels = st.labels ∧ sa.1.labelList = st.labelList ∧
              sa.1.universals = st.universals ∧
              AddsSound c i sa.1 scopeOf sa.2
            refine id_bind_inv Ps3 (stepInv P) ?_ ?_
            · apply forIn_array_inv (P := Ps3) ⟨hs1, hrep1, hno1, hlab1, hll1, huniv1, hadds3⟩
              intro pl hpl ⟨sS, aS⟩ ⟨hsS, hrepS, hnoS, hlabS, hllS, hunivS, haddsS⟩
              have hplSound := satConfig_selfLabels_sound c i hpl
              cases hpos : pl.1 with
              | true =>
                simp only [↓reduceIte]
                split
                · simp only [Id.run_pure]
                  refine ⟨hsS, hrepS, hnoS, hlabS, hllS, hunivS,
                    workQueue_push_sound
                      (P := fun u l => u < sS.rep.size ∧ ∀ x, nodePremise c i sS.rep scopeOf u x → holds i x (c.concept l))
                      haddsS.1 haddsS.2
                      ⟨hrepS ▸ hv, fun x hx => by
                        have h := hplSound x (hsSelf x (hrepS ▸ hx))
                        rw [hpos] at h; exact h⟩⟩
                · simp only [Id.run_pure]
                  exact ⟨hsS, hrepS, hnoS, hlabS, hllS, hunivS, haddsS⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hlc : (st.labels.getD v {}).contains pl.2 = true
                · simp only [hlc, ↓reduceIte, Id.run_pure]
                  have hsCl := setClashed_sound c i spec hsS (v := v) (fun x hx => by
                    have hnot := hplSound x (hsSelf x (hrepS ▸ hx))
                    rw [hpos] at hnot
                    exact hnot (hs.labelsSound v hv pl.2 (Std.HashSet.contains_iff_mem.mp hlc) x (hrepS ▸ hx)))
                  exact ⟨hsCl, hrepS, hnoS, hlabS, hllS, hunivS, haddsS⟩
                · have hlcf : (st.labels.getD v {}).contains pl.2 = false := Bool.eq_false_iff.mpr hlc
                  simp only [hlcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
                  exact ⟨hsS, hrepS, hnoS, hlabS, hllS, hunivS, haddsS⟩
            · intro ⟨sF, aF⟩ ⟨hsF, hrepF, hnoF, hlabF, hllF, hunivF, haddsF⟩
              simp only [Id.run_pure]
              exact ⟨hsF, hrepF, hnoF, hlabF, hllF, hunivF, haddsF, hloops1⟩
    · intro ⟨stF, addsF, loopsF⟩ ⟨hsF, hrepF, hnoF, _, _, _, haddsF, hloopsF⟩
      have hsetLoops : ∀ (s : State), StateSoundWith c i spec s scopeOf → s.rep = st.rep →
          StateSoundWith c i spec { s with loops := s.loops.set! v loopsF } scopeOf := by
        intro s hsS hrepS
        have hvLo : v < s.loops.size := hsS.loopsSize ▸ hrepS ▸ hv
        refine { hsS with
          loopsSize := by simp [hsS.loopsSize]
          loopsSound := by
            intro u hu ρ hρ x hx
            by_cases huv : v = u
            · subst huv
              have hget : (s.loops.set! v loopsF).getD v {} = loopsF := by
                simp [Array.set!, Array.getD_eq_getD_getElem?, hvLo]
              rw [hget] at hρ
              exact hloopsF ρ hρ x (hrepS ▸ hx)
            · have hget : (s.loops.set! v loopsF).getD u {} = s.loops.getD u {} := by
                simp [Array.set!, Array.getD_eq_getD_getElem?, huv]
              rw [hget] at hρ
              exact hsS.loopsSound u hu ρ hρ x hx
        }
      by_cases hbad : ((SatConfig.build c c.index).forbiddenLoops.any loopsF.contains ||
          (SatConfig.build c c.index).disjointLoops.any (fun (a, b) => loopsF.contains a && loopsF.contains b)) = true
      · simp only [hbad, ↓reduceIte, Id.run_pure]
        have hunsat : ∀ x, ¬ nodePremise c i stF.rep scopeOf v x := by
          intro x hx
          have hx0 : nodePremise c i st.rep scopeOf v x := hrepF ▸ hx
          rcases Bool.or_eq_true_iff.mp hbad with hforb | hdisj
          · obtain ⟨ρ, hρMem, hρIn⟩ := List.any_eq_true.mp hforb
            exact satConfig_forbiddenLoops_sound c i hm hρMem x
              (hloopsF ρ (Std.HashSet.contains_iff_mem.mp hρIn) x hx0)
          · obtain ⟨⟨a, b⟩, habMem, habIn⟩ := List.any_eq_true.mp hdisj
            obtain ⟨haIn, hbIn⟩ := Bool.and_eq_true_iff.mp habIn
            exact satConfig_disjointLoops_sound c i hm habMem x x
              ⟨hloopsF a (Std.HashSet.contains_iff_mem.mp haIn) x hx0,
               hloopsF b (Std.HashSet.contains_iff_mem.mp hbIn) x hx0⟩
        have hsCl := setClashed_sound c i spec hsF hunsat
        exact ⟨hsetLoops _ hsCl hrepF, hrepF, hnoF, haddsF⟩
      · have hbadf : ((SatConfig.build c c.index).forbiddenLoops.any loopsF.contains ||
            (SatConfig.build c c.index).disjointLoops.any (fun (a, b) => loopsF.contains a && loopsF.contains b)) = false :=
          Bool.eq_false_iff.mpr hbad
        simp only [hbadf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
        exact ⟨hsetLoops _ hsF hrepF, hrepF, hnoF, haddsF⟩

private theorem relevance_fire_addsSound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {st : State} {scopeOf : Nat → List Nat}
    {lab : Std.HashSet Nat} {labels : Array Nat} {v lbl : Nat} {adds : WorkQueue}
    (hv : v < st.rep.size)
    (hlab : ∀ j ∈ lab, ∀ x, nodePremise c i st.rep scopeOf v x → holds i x (c.concept j))
    (hlist : ∀ j ∈ labels.toList, ∀ x, nodePremise c i st.rep scopeOf v x → holds i x (c.concept j))
    (hlbl : ∀ x, nodePremise c i st.rep scopeOf v x → holds i x (c.concept lbl))
    (hadds : AddsSound c i st scopeOf adds) :
    AddsSound c i st scopeOf ((Relevance.build c c.index).fire lab labels v lbl adds) := by
  obtain ⟨hbin, hpair, hct⟩ := relevance_sound c i hm
  unfold Relevance.fire
  dsimp only
  let P (acc : WorkQueue) : Prop := AddsSound c i st scopeOf acc
  have htail : ∀ acc, P acc → P (ForIn.forIn (m := Id) ((Relevance.build c c.index).conjTold.getD lbl #[])
      acc fun j __s =>
        if (!lab.contains j) = true then pure (ForInStep.yield (__s.push v j))
        else pure (ForInStep.yield __s)).run := by
    intro acc hacc
    apply forIn_array_inv (P := P) hacc
    intro j hj b hb
    split
    · simp only [Id.run_pure]
      exact workQueue_push_sound
        (P := fun u l => u < st.rep.size ∧ ∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept l))
        hb.1 hb.2 ⟨hv, fun x hx => hct lbl j hj x (hlbl x hx)⟩
    · simp only [Id.run_pure]; exact hb
  split
  · rw [Id.run_bind, Id.run_bind, Id.run_pure]
    apply htail
    apply forIn_array_inv (P := P) hadds
    intro ok hok acc hacc
    by_cases hcont : (lab.contains ok.1 && !lab.contains ok.2) = true
    · simp only [hcont, ↓reduceIte, Id.run_pure]
      have h1 : lab.contains ok.1 = true := (Bool.and_eq_true_iff.mp hcont).1
      exact workQueue_push_sound
        (P := fun u l => u < st.rep.size ∧ ∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept l))
        hacc.1 hacc.2
        ⟨hv, fun x hx => hbin lbl ok.1 ok.2 hok x (hlbl x hx)
          (hlab ok.1 (Std.HashSet.contains_iff_mem.mp h1) x hx)⟩
    · have hcf : (lab.contains ok.1 && !lab.contains ok.2) = false := Bool.eq_false_iff.mpr hcont
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      exact hacc
  · rw [Id.run_bind, Id.run_bind, Id.run_pure]
    apply htail
    apply forIn_array_inv (P := P) hadds
    intro o ho acc hacc
    rw [Id.run_bind, Id.run_pure]
    apply forIn_array_inv (P := P) hacc
    intro k hk acc' hacc'
    split
    · simp only [Id.run_pure]
      exact workQueue_push_sound
        (P := fun u l => u < st.rep.size ∧ ∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept l))
        hacc'.1 hacc'.2 ⟨hv, fun x hx => hpair lbl o k hk x (hlbl x hx) (hlist o ho x hx)⟩
    · simp only [Id.run_pure]; exact hacc'

theorem satStepTriggers_sound (c : CoreTBox p) (i : Interpretation Datatypes.datatypeMap)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf)
    {adds : WorkQueue} (hadds : AddsSound c i st scopeOf adds)
    {forward : Std.HashSet Nat} (hfwd : ∀ u ∈ forward, u < st.rep.size)
    {v lbl : Nat} (hv : v < st.rep.size)
    (hlbl : ∀ x, nodePremise c i st.rep scopeOf v x → holds i x (c.concept lbl)) :
    let res := satStepTriggers c c.index paths (Relevance.build c c.index)
      (SatConfig.build c c.index) ⟨st, adds, forward⟩ v lbl
    StateSoundWith c i spec res.st scopeOf ∧
    res.st.rep = st.rep ∧ res.st.nodeOf = st.nodeOf ∧
    AddsSound c i res.st scopeOf res.adds ∧
    (∀ u ∈ res.forward, u < res.st.rep.size) := by
  unfold satStepTriggers State.recordLabel State.markClashed setBoolTrue
  dsimp only
  let Q (res : StepAcc) : Prop :=
    StateSoundWith c i spec res.st scopeOf ∧
    res.st.rep = st.rep ∧ res.st.nodeOf = st.nodeOf ∧
    AddsSound c i res.st scopeOf res.adds ∧
    (∀ u ∈ res.forward, u < res.st.rep.size)
  -- Step 1: path seeds fold
  let P1 (s : State) : Prop :=
    StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.nodeOf = st.nodeOf
  have hst1And : P1 (if paths.seeds.isEmpty then st else
      (paths.seeds.getD lbl #[]).foldl (fun s qq => paths.advance s v qq.1 qq.2) st) := by
    split
    · exact ⟨hs, rfl, rfl⟩
    · apply foldl_array_inv (P := P1) ⟨hs, rfl, rfl⟩
      intro s ⟨hsS, hrepS, hnoS⟩ qq hqq
      have hadv := advance_sound c i spec hsS (v := v) (q := qq.1) (query := qq.2) (hrepS ▸ hv)
        (fun x hx => spec.seeds_sound lbl qq.1 qq.2 hqq x (hlbl x (hrepS ▸ hx)))
      exact ⟨hadv.1, hadv.2.1.trans hrepS, hadv.2.2.trans hnoS⟩
  generalize hst1Eq : (if paths.seeds.isEmpty = true then st else
      (paths.seeds.getD lbl #[]).foldl (fun s qq => paths.advance s v qq.1 qq.2) st) = st1 at hst1And ⊢
  · obtain ⟨hs1, hrep1, hno1⟩ := hst1And
    have hv1 : v < st1.rep.size := hrep1 ▸ hv
    have hlbl1 : ∀ x, nodePremise c i st1.rep scopeOf v x → holds i x (c.concept lbl) :=
      fun x hx => hlbl x (hrep1 ▸ hx)
    -- Step 2: insert lbl into labels[v] and push to labelList[v]
    let st2 : State := { st1 with
      labels := st1.labels.modify v (·.insert lbl)
      labelList := st1.labelList.modify v (·.push lbl) }
    have hvLab : v < st1.labels.size := hs1.labelsSize ▸ hv1
    have hvLL : v < st1.labelList.size := hs1.labelListSize ▸ hv1
    have hlabV : st2.labels.getD v {} = (st1.labels.getD v {}).insert lbl := by
      dsimp only [st2]
      rw [array_modify_eq_set!_getD st1.labels _ {} hvLab]
      simp [Array.set!, Array.getD_eq_getD_getElem?, hvLab]
    have hllV : st2.labelList.getD v #[] = (st1.labelList.getD v #[]).push lbl := by
      dsimp only [st2]
      rw [array_modify_eq_set!_getD st1.labelList _ #[] hvLL]
      simp [Array.set!, Array.getD_eq_getD_getElem?, hvLL]
    have hs2 : StateSoundWith c i spec st2 scopeOf := { hs1 with
      labelsSize := by simp [st2, hs1.labelsSize]
      labelListSize := by simp [st2, hs1.labelListSize]
      labelsSound := by
        intro u hu j hj x hx
        by_cases huv : v = u
        · subst huv
          rw [hlabV] at hj
          rcases Std.HashSet.mem_insert.mp hj with heq | h0
          · rw [← beq_iff_eq.mp heq]; exact hlbl1 x hx
          · exact hs1.labelsSound v hv1 j h0 x hx
        · dsimp only [st2] at hj
          rw [array_getD_modify_ne _ _ _ huv] at hj
          exact hs1.labelsSound u hu j hj x hx
      labelListSub := by
        intro u hu j hj
        by_cases huv : v = u
        · subst huv
          rw [hllV, Array.toList_push, List.mem_append, List.mem_singleton] at hj
          rw [hlabV]
          rcases hj with h0 | rfl
          · exact Std.HashSet.mem_insert.mpr (.inr (hs1.labelListSub v hv1 j h0))
          · exact Std.HashSet.mem_insert.mpr (.inl (beq_self_eq_true _))
        · dsimp only [st2] at hj ⊢
          rw [array_getD_modify_ne _ _ _ huv] at hj ⊢
          exact hs1.labelListSub u hu j hj
    }
    have hadds0 : AddsSound c i st2 scopeOf adds :=
      addsSound_of_grows (GrowsState.of_same hrep1 hno1) hadds
    -- Step 3: nominalWatch loop
    refine id_bind_inv (AddsSound c i st2 scopeOf) Q ?_ ?_
    · apply forIn_array_inv (P := AddsSound c i st2 scopeOf) hadds0
      intro u hu acc hacc
      split
      · simp only [Id.run_pure]
        obtain ⟨_, hult, himp⟩ := hs2.nominalWatchSound v u hu
        exact workQueue_push_sound
          (P := fun u' l => u' < st2.rep.size ∧ ∀ x, nodePremise c i st2.rep scopeOf u' x → holds i x (c.concept l))
          hacc.1 hacc.2 ⟨hult, fun x hx => hlbl1 x (himp x hx)⟩
      · simp only [Id.run_pure]; exact hacc
    · intro adds1 hadds1
      -- Step 4: loops fold (conditional on isFiller)
      let isFiller := (Relevance.build c c.index).witnessedFillers.getD lbl false
      let adds2 := if isFiller then
          let lo := st2.loops.getD v {}
          if lo.isEmpty then adds1
          else lo.fold (fun acc ρ => addWitnessed c.index (SatConfig.build c c.index).witnessed
            (st2.labels.getD v {}) acc v ρ lbl) adds1
        else adds1
      have hadds2 : AddsSound c i st2 scopeOf adds2 := by
        dsimp only [adds2]
        by_cases hf : isFiller = true
        · simp only [hf, ↓reduceIte]
          split
          · exact hadds1
          · apply fold_hashSet_inv (P := AddsSound c i st2 scopeOf) hadds1
            intro acc hacc ρ hρ
            exact addWitnessed_sound c i hm (st2.labels.getD v {}) hv1 hacc
              (fun x hx => ⟨x, hs2.loopsSound v hv1 ρ hρ x hx, hlbl1 x hx⟩)
        · have hff : isFiller = false := Bool.eq_false_iff.mpr hf
          simp only [hff, Bool.false_eq_true, ↓reduceIte]; exact hadds1
      -- Step 5: split inn folds -> adds3 and fwd3
      let inc := st2.inn.getD v #[]
      let adds3 := if isFiller && !inc.isEmpty then
          inc.foldl (init := adds2) fun acc ρu =>
            addWitnessed c.index (SatConfig.build c c.index).witnessed (st2.labels.getD ρu.2 {}) acc ρu.2 ρu.1 lbl
        else adds2
      have hadds3 : AddsSound c i st2 scopeOf adds3 := by
        dsimp only [adds3]
        split
        · apply foldl_array_inv (P := AddsSound c i st2 scopeOf) hadds2
          intro acc hacc ρu hρu
          obtain ⟨hult, hinn⟩ := hs2.innSound v hv1 ρu hρu
          exact addWitnessed_sound c i hm (st2.labels.getD ρu.2 {}) hult hacc (fun x hx => by
            obtain ⟨y, hxy, hvy⟩ := hinn x hx
            exact ⟨y, hxy, hlbl1 y hvy⟩)
        · exact hadds2
      let fwd3 := if (Relevance.build c c.index).anyFunctional && !inc.isEmpty then
          inc.foldl (init := forward) fun fwd ρu =>
            if !(st2.functional.getD ρu.2 #[]).isEmpty then fwd.insert ρu.2 else fwd
        else forward
      have hfwd3 : ∀ u ∈ fwd3, u < st2.rep.size := by
        dsimp only [fwd3]
        split
        · apply foldl_array_inv (P := fun fwd => ∀ u ∈ fwd, u < st2.rep.size) (fun u hu => hrep1 ▸ hfwd u hu)
          intro fwd hfwdC ρu hρu
          obtain ⟨hult, _⟩ := hs2.innSound v hv1 ρu hρu
          split
          · intro w hw
            rcases Std.HashSet.mem_insert.mp hw with heq | h0
            · rw [← beq_iff_eq.mp heq]; exact hult
            · exact hfwdC w h0
          · exact hfwdC
        · exact fun u hu => hrep1 ▸ hfwd u hu
      -- Step 6: booleanTriggers loop
      refine id_bind_inv (AddsSound c i st2 scopeOf) Q ?_ ?_
      · apply forIn_array_inv (P := AddsSound c i st2 scopeOf) hadds3
        intro oj hoj acc hacc
        split
        · simp only [Id.run_pure]
          exact workQueue_push_sound
            (P := fun u l => u < st2.rep.size ∧ ∀ x, nodePremise c i st2.rep scopeOf u x → holds i x (c.concept l))
            hacc.1 hacc.2 ⟨hv1, fun x hx => (booleanAntecedents_sound c i hoj).2 x (hlbl1 x hx)⟩
        · simp only [Id.run_pure]; exact hacc
      · intro adds4 hadds4
        -- Step 7: told loop
        refine id_bind_inv (AddsSound c i st2 scopeOf) Q ?_ ?_
        · apply forIn_array_inv (P := AddsSound c i st2 scopeOf) hadds4
          intro j hj acc hacc
          split
          · simp only [Id.run_pure]
            exact workQueue_push_sound
              (P := fun u l => u < st2.rep.size ∧ ∀ x, nodePremise c i st2.rep scopeOf u x → holds i x (c.concept l))
              hacc.1 hacc.2 ⟨hv1, fun x hx => c.index_told_sound i hm hj x (hlbl1 x hx)⟩
          · simp only [Id.run_pure]; exact hacc
        · intro adds5 hadds5
          -- Step 8: Relevance.fire
          have hadds6 : AddsSound c i st2 scopeOf
              ((Relevance.build c c.index).fire (st2.labels.getD v {})
                (st2.labelList.getD v #[]) v lbl adds5) :=
            relevance_fire_addsSound c i hm hv1
              (fun j hj => hs2.labelsSound v hv1 j hj)
              (fun j hj => hs2.labelListSound hv1 hj)
              hlbl1 hadds5
          -- Step 9: complement clash + resolveUnits
          let st3 : State :=
            match (SatConfig.build c c.index).disjunctions.complement.getD lbl none with
            | some k =>
              if (st2.labels.getD v {}).contains k then { st2 with clashed := st2.clashed.set! v true }
              else st2
            | none => st2
          have hs3And : StateSoundWith c i spec st3 scopeOf ∧
              st3.rep = st2.rep ∧ st3.nodeOf = st2.nodeOf ∧ st3.labels = st2.labels := by
            dsimp only [st3]
            cases hcomp : (SatConfig.build c c.index).disjunctions.complement.getD lbl none with
            | none => exact ⟨hs2, rfl, rfl, rfl⟩
            | some k =>
              by_cases hc : (st2.labels.getD v {}).contains k = true
              · simp only [hc, ↓reduceIte]
                refine ⟨setClashed_sound c i spec hs2 (v := v) (fun x hx => ?_), trivial, trivial, trivial⟩
                exact (disjunctionIndex_complement_sound c i hcomp x).mp
                  (hs2.labelsSound v hv1 k (Std.HashSet.contains_iff_mem.mp hc) x hx) (hlbl1 x hx)
              · have hcf : (st2.labels.getD v {}).contains k = false := Bool.eq_false_iff.mpr hc
                simp only [hcf, Bool.false_eq_true, ↓reduceIte]
                exact ⟨hs2, trivial, trivial, trivial⟩
          have hresUnits := resolveUnits_sound c i spec hs3And.1 (hs3And.2.1 ▸ hv1)
            ((SatConfig.build c c.index).disjunctions.refutes.getD lbl #[])
            (fun d hd => disjunctionIndex_refutes_isDisj c.table hd)
          -- Step 10: disjWatch loop and Step 11: dataAnte fold
          let refutes := (SatConfig.build c c.index).disjunctions.refutes.getD lbl #[]
          let st4 := if refutes.isEmpty then st3 else
            resolveUnits (SatConfig.build c c.index).disjunctions (st2.labels.getD v {}) v refutes st3
          have hs4And : StateSoundWith c i spec st4 scopeOf ∧ st4.rep = st.rep ∧ st4.nodeOf = st.nodeOf := by
            dsimp only [st4]
            split
            · exact ⟨hs3And.1, hs3And.2.1.trans hrep1, hs3And.2.2.1.trans hno1⟩
            · have h1 := hresUnits.1; rw [hs3And.2.2.2] at h1
              have h2 := hresUnits.2.1; rw [hs3And.2.2.2] at h2
              have h3 := hresUnits.2.2.1; rw [hs3And.2.2.2] at h3
              exact ⟨h1, h2.trans (hs3And.2.1.trans hrep1), h3.trans (hs3And.2.2.1.trans hno1)⟩
          obtain ⟨hs4, hrep4, hno4⟩ := hs4And
          have hrep4_2 : st4.rep = st2.rep := hrep4.trans hrep1.symm
          have hadds6_4 : AddsSound c i st4 scopeOf
              ((Relevance.build c c.index).fire (st2.labels.getD v {})
                (st2.labelList.getD v #[]) v lbl adds5) :=
            addsSound_of_grows (GrowsState.of_same hrep4_2 (hno4.trans hno1.symm)) hadds6
          have hstepTail : ∀ (stCur : State) (addsCur : WorkQueue),
              StateSoundWith c i spec stCur scopeOf →
              stCur.rep = st.rep → stCur.nodeOf = st.nodeOf →
              AddsSound c i stCur scopeOf addsCur →
              Q (do
                let __s ← forIn (stCur.disjWatch.getD v #[]) addsCur fun (x : Nat × Nat) __s =>
                  match c.table.nodes.getD x.snd .top with
                  | .disj l r =>
                    match stCur.nodeOf[if (stCur.nodeOf[l]? == some v) = true then r else l]? with
                    | some ov =>
                      if ((stCur.labels.getD ov ∅).contains lbl && !(stCur.labels.getD x.fst ∅).contains lbl) = true then
                        pure (ForInStep.yield (__s.push x.fst lbl))
                      else pure (ForInStep.yield __s)
                    | _ => pure (ForInStep.yield __s)
                  | _ => pure (ForInStep.yield __s)
                let __s := if (SatConfig.build c c.index).dataAnte.isEmpty = true then __s else
                  match (c.table.concepts[lbl]?).bind dataLower with
                  | none => __s
                  | some low =>
                    let supers := (SatConfig.build c c.index).dataSupersMap[low.1]?.getD [low.1]
                    supers.foldl (init := __s) fun acc0 dp =>
                      ((SatConfig.build c c.index).dataAnteByProp[dp]?.getD #[]).foldl (init := acc0) fun acc k =>
                        if !(st2.labels.getD v {}).contains k = true then
                          match c.table.concepts[k]? with
                          | some con => if (dataImpliesWith supers low con == some true) = true then acc.push v k else acc
                          | none => acc
                        else acc
                pure { st := stCur, adds := __s, forward := fwd3 } : Id _).run := by
            intro stCur addsCur hsCur hrepCur hnoCur haddsCur
            refine id_bind_inv (AddsSound c i stCur scopeOf) Q ?_ ?_
            · apply forIn_array_inv (P := AddsSound c i stCur scopeOf) haddsCur
              intro ud hud acc hacc
              cases hnd : c.table.nodes.getD ud.2 .top with
              | disj l r =>
                dsimp only
                obtain ⟨_, hult, hdHold, hwatch⟩ := hsCur.disjWatchSound v ud.1 ud.2 hud
                have hdisjC := (concept_of_nodeAt_disj c hnd).2
                cases hov : stCur.nodeOf[if (stCur.nodeOf[l]? == some v) = true then r else l]? with
                | none => simp only [Id.run_pure]; exact hacc
                | some ov =>
                  by_cases hc : ((stCur.labels.getD ov {}).contains lbl && !(stCur.labels.getD ud.1 {}).contains lbl) = true
                  · simp only [hc, ↓reduceIte, Id.run_pure]
                    have hcov : (stCur.labels.getD ov {}).contains lbl = true := (Bool.and_eq_true_iff.mp hc).1
                    exact workQueue_push_sound
                      (P := fun u l => u < stCur.rep.size ∧ ∀ x, nodePremise c i stCur.rep scopeOf u x → holds i x (c.concept l))
                      hacc.1 hacc.2
                      ⟨hult, fun x hx => by
                        have hlr : holds i x (c.concept l) ∨ holds i x (c.concept r) := by
                          have := hdHold x hx; rw [hdisjC] at this; exact this
                        by_cases hlEq : (stCur.nodeOf[l]? == some v) = true
                        · simp only [hlEq, ↓reduceIte] at hov
                          have hlv : stCur.nodeOf[l]? = some v := beq_iff_eq.mp hlEq
                          obtain ⟨_, hvRep, hvSc⟩ := hsCur.nodeOfSound l v hlv
                          obtain ⟨hovLt, hovRep, hovSc⟩ := hsCur.nodeOfSound r ov hov
                          rcases hlr with hlH | hrH
                          · exact hlbl x (hrepCur ▸ ⟨by simpa [hvRep] using hlH, by simp [hvSc]⟩)
                          · exact hsCur.labelsSound ov hovLt lbl (Std.HashSet.contains_iff_mem.mp hcov) x
                              ⟨by simpa [hovRep] using hrH, by simp [hovSc]⟩
                        · simp only [hlEq, Bool.false_eq_true, ↓reduceIte] at hov
                          have hlvNe : stCur.nodeOf[l]? ≠ some v := fun h => hlEq (beq_iff_eq.mpr h)
                          have hrv : stCur.nodeOf[r]? = some v :=
                            (hwatch l r hnd).resolve_left hlvNe
                          obtain ⟨_, hvRep, hvSc⟩ := hsCur.nodeOfSound r v hrv
                          obtain ⟨hovLt, hovRep, hovSc⟩ := hsCur.nodeOfSound l ov hov
                          rcases hlr with hlH | hrH
                          · exact hsCur.labelsSound ov hovLt lbl (Std.HashSet.contains_iff_mem.mp hcov) x
                              ⟨by simpa [hovRep] using hlH, by simp [hovSc]⟩
                          · exact hlbl x (hrepCur ▸ ⟨by simpa [hvRep] using hrH, by simp [hvSc]⟩)⟩
                  · have hcf : ((stCur.labels.getD ov {}).contains lbl && !(stCur.labels.getD ud.1 {}).contains lbl) = false :=
                      Bool.eq_false_iff.mpr hc
                    simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc
              | _ => simp only [Id.run_pure]; exact hacc
            · intro adds7 hadds7
              simp only [Id.run_pure]
              refine ⟨hsCur, hrepCur, hnoCur, ?_, hrepCur ▸ hrep1 ▸ hfwd3⟩
              split
              · exact hadds7
              · cases hlow : (c.table.concepts[lbl]?).bind dataLower with
                | none => exact hadds7
                | some low =>
                  apply foldl_list_inv (P := AddsSound c i stCur scopeOf) hadds7
                  intro acc0 hacc0 dp _
                  apply foldl_array_inv (P := AddsSound c i stCur scopeOf) hacc0
                  intro acc hacc k _
                  split
                  · cases hck : c.table.concepts[k]? with
                    | none => exact hacc
                    | some con =>
                      by_cases himp : (dataImpliesWith ((SatConfig.build c c.index).dataSupersMap[low.1]?.getD [low.1]) low con == some true) = true
                      · simp only [himp, ↓reduceIte]
                        exact workQueue_push_sound
                          (P := fun u l => u < stCur.rep.size ∧ ∀ x, nodePremise c i stCur.rep scopeOf u x → holds i x (c.concept l))
                          hacc.1 hacc.2
                          ⟨hrepCur ▸ hv, fun x hx => by
                            cases hcl : c.table.concepts[lbl]? with
                            | none => simp [hcl] at hlow
                            | some cl =>
                              rw [hcl] at hlow
                              simp only [Option.bind_some] at hlow
                              have h1 := hlbl x (hrepCur ▸ hx)
                              rw [c.concept_eq_of_getElem? hcl] at h1
                              rw [c.concept_eq_of_getElem? hck]
                              exact dataImpliesWith_sound i hm hlow
                                (buildDataSupersMap_sound p low.1) (beq_iff_eq.mp himp) x h1⟩
                      · simp only [himp]; exact hacc
                  · exact hacc
          -- Connect st3 match directly to hstepTail st4
          cases hcomp : (SatConfig.build c c.index).disjunctions.complement.getD lbl none with
          | none =>
            dsimp only
            have hst3Eq : st3 = st2 := by simp [st3, hcomp]
            have hst4Eq : (if refutes.isEmpty then st2 else
                resolveUnits (SatConfig.build c c.index).disjunctions (st2.labels.getD v {}) v refutes st2) = st4 := by
              simp [st4, hst3Eq]
            rw [hst4Eq]
            exact hstepTail st4 _ hs4 hrep4 hno4 hadds6_4
          | some k =>
            dsimp only
            by_cases hc : ((st1.labels.modify v (·.insert lbl)).getD v {}).contains k = true
            · simp only [hc, ↓reduceIte]
              have hst3Eq : st3 = { st2 with clashed := st2.clashed.set! v true } := by
                simp only [st3, st2, hcomp, hc, ↓reduceIte]
              have hst4Eq : (if refutes.isEmpty then { st2 with clashed := st2.clashed.set! v true } else
                  resolveUnits (SatConfig.build c c.index).disjunctions (st2.labels.getD v {}) v refutes
                  { st2 with clashed := st2.clashed.set! v true }) = st4 := by
                simp only [st4, hst3Eq]
              rw [hst4Eq]
              exact hstepTail st4 _ hs4 hrep4 hno4 hadds6_4
            · have hcf : ((st1.labels.modify v (·.insert lbl)).getD v {}).contains k = false :=
                Bool.eq_false_iff.mpr hc
              simp only [hcf, Bool.false_eq_true, ↓reduceIte]
              have hst3Eq : st3 = st2 := by
                simp only [st3, st2, hcomp, hcf, Bool.false_eq_true, ↓reduceIte]
              have hst4Eq : (if refutes.isEmpty then st2 else
                  resolveUnits (SatConfig.build c c.index).disjunctions (st2.labels.getD v {}) v refutes st2) = st4 := by
                simp only [st4, hst3Eq]
              rw [hst4Eq]
              exact hstepTail st4 _ hs4 hrep4 hno4 hadds6_4

