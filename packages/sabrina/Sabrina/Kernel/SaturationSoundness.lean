import Sabrina.Engines.Saturation.Graph
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# Soundness of global saturation (architecture v2, V3a)

Kernel-verified soundness proofs for every rule in `Sabrina.OWL2.SatGraph`:
- `DisjunctionIndex`, `propagateUnit`, `resolveUnits`
- `witnessedRestrictions`, `booleanAntecedents`, `Relevance`
- `dataImplies` (via `DataCSP.subDataStar`)
- `PathConsequences` (role-chain path automaton)
- `State.ensureWitness`, `State.scopeFor`, `State.mergeFunctional`, `State.refineEdges`,
  `State.replaceEdges`, `State.closeClashes`
- `satStepPop`, `satStepIdle`, `satLoop`, `postClashPass`
- Headline theorems: `saturateWithPaths_sound`, `saturate_labels_sound`,
  `saturate_clashed_unsat`, `run_subsumers_sound`, `runWithABox_inconsistent_unsat`.
-/

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph

/-! ### 1. Reusable `ForIn` / `foldl` invariant combinators -/

abbrev stepInv {β : Type} (P : β → Prop) (s : ForInStep β) : Prop :=
  ForInStep.casesOn (motive := fun _ => Prop) s P P

theorem id_bind_inv {α β : Type} {m : Id α} {f : α → Id β}
    (S : α → Prop) (R : β → Prop)
    (hm : S m.run) (hf : ∀ s, S s → R (f s).run) :
    R (m >>= f).run := by
  rw [Id.run_bind]; exact hf m.run hm

theorem foldl_list_inv {α β : Type} {xs : List α} {init : β} {f : β → α → β}
    (P : β → Prop) (hinit : P init)
    (hstep : ∀ b, P b → ∀ a ∈ xs, P (f b a)) :
    P (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    exact ih (hstep init hinit a (by simp)) (fun b hb x hx => hstep b hb x (by simp [hx]))

theorem foldl_array_inv {α β : Type} {xs : Array α} {init : β} {f : β → α → β}
    (P : β → Prop) (hinit : P init)
    (hstep : ∀ b, P b → ∀ a ∈ xs.toList, P (f b a)) :
    P (xs.foldl f init) := by
  rw [← Array.foldl_toList]
  exact foldl_list_inv P hinit hstep

theorem forIn_list_inv {α β : Type} {xs : List α} {init : β} {f : α → β → Id (ForInStep β)}
    (P : β → Prop) (hinit : P init)
    (hstep : ∀ a ∈ xs, ∀ b, P b → stepInv P (f a b).run) :
    P (ForIn.forIn (m := Id) xs init f).run := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    rw [List.forIn_cons, Id.run_bind]
    have h := hstep a (by simp) init hinit
    cases hf : (f a init).run with
    | done b' =>
      rw [hf] at h
      simpa [Id.run_pure] using h
    | yield b' =>
      rw [hf] at h
      exact ih h (fun x hx b hb => hstep x (by simp [hx]) b hb)

theorem forIn_array_inv {α β : Type} {xs : Array α} {init : β} {f : α → β → Id (ForInStep β)}
    (P : β → Prop) (hinit : P init)
    (hstep : ∀ a ∈ xs.toList, ∀ b, P b → stepInv P (f a b).run) :
    P (ForIn.forIn (m := Id) xs init f).run := by
  rw [← Array.forIn_toList]
  exact forIn_list_inv P hinit hstep

theorem forIn_list_visit {α β : Type} {xs : List α} {init : β} {f : α → β → Id (ForInStep β)}
    (P : List α → β → Prop) (Q : β → Prop)
    (hinit : P xs init)
    (hdone : ∀ b, P [] b → Q b)
    (hstep : ∀ a rest b, P (a :: rest) b →
      match (f a b).run with | .yield b' => P rest b' | .done b' => Q b') :
    Q (ForIn.forIn (m := Id) xs init f).run := by
  induction xs generalizing init with
  | nil => exact hdone init hinit
  | cons a rest ih =>
    rw [List.forIn_cons, Id.run_bind]
    have h := hstep a rest init hinit
    cases hf : (f a init).run with
    | done b' =>
      rw [hf] at h
      simpa [Id.run_pure] using h
    | yield b' =>
      rw [hf] at h
      exact ih h

theorem forIn_array_visit {α β : Type} {xs : Array α} {init : β} {f : α → β → Id (ForInStep β)}
    (P : List α → β → Prop) (Q : β → Prop)
    (hinit : P xs.toList init)
    (hdone : ∀ b, P [] b → Q b)
    (hstep : ∀ a rest b, P (a :: rest) b →
      match (f a b).run with | .yield b' => P rest b' | .done b' => Q b') :
    Q (ForIn.forIn (m := Id) xs init f).run := by
  rw [← Array.forIn_toList]
  exact forIn_list_visit P Q hinit hdone hstep

theorem forIn_range_inv {β : Type} {r : Std.Legacy.Range} {init : β}
    {f : Nat → β → Id (ForInStep β)}
    (P : β → Prop) (hinit : P init)
    (hstep : ∀ k, r.start ≤ k → k < r.stop → ∀ b, P b → stepInv P (f k b).run) :
    P (ForIn.forIn (m := Id) r init f).run := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply forIn_list_inv P hinit
  intro k hk b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hk
  have hge : r.start ≤ r.start + r.step * i := Nat.le_add_right _ _
  have hlt : r.start + r.step * i < r.stop := by
    have hle : (i + 1) * r.step ≤ r.stop - r.start + r.step - 1 :=
      (Nat.le_div_iff_mul_le r.step_pos).mp (Nat.succ_le_of_lt hi)
    have hmul : (i + 1) * r.step = r.step * i + r.step := by
      rw [Nat.succ_mul, Nat.mul_comm]
    have hstepPos : 0 < r.step := r.step_pos
    omega
  exact hstep _ hge hlt b hb

theorem forIn_hashSet_inv {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {s : Std.HashSet α} {init : β} {f : α → β → Id (ForInStep β)}
    (P : β → Prop) (hinit : P init)
    (hstep : ∀ a ∈ s, ∀ b, P b → stepInv P (f a b).run) :
    P (ForIn.forIn (m := Id) s init f).run := by
  rw [Std.HashSet.forIn_eq_forIn_toList]
  exact forIn_list_inv P hinit (fun a ha => hstep a (Std.HashSet.mem_toList.mp ha))

theorem forIn_hashMap_inv {κ ν β : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    {m : Std.HashMap κ ν} {init : β} {f : κ × ν → β → Id (ForInStep β)}
    (P : β → Prop) (hinit : P init)
    (hstep : ∀ kv ∈ m.toList, ∀ b, P b → stepInv P (f kv b).run) :
    P (ForIn.forIn (m := Id) m init f).run := by
  rw [Std.HashMap.forIn_eq_forIn_toList]
  exact forIn_list_inv P hinit hstep

theorem fold_hashSet_inv {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {s : Std.HashSet α} {init : β} {f : β → α → β}
    (P : β → Prop) (hinit : P init)
    (hstep : ∀ b, P b → ∀ a ∈ s, P (f b a)) :
    P (s.fold f init) := by
  rw [Std.HashSet.fold_eq_foldl_toList]
  exact foldl_list_inv P hinit (fun b hb a ha => hstep b hb a (Std.HashSet.mem_toList.mp ha))

/-! ### 2. Small `Array` / `HashMap` helpers -/

theorem mem_getD_modify_push {α : Type} (arr : Array (Array α)) (k s : Nat) (v u : α) :
    u ∈ ((arr.modify k (·.push v)).getD s #[]).toList ↔
      u ∈ (arr.getD s #[]).toList ∨ (k = s ∧ u = v ∧ s < arr.size) := by
  by_cases hs : s < arr.size
  · have hs' : s < (arr.modify k (·.push v)).size := by simpa using hs
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs',
      Array.getElem?_eq_getElem hs, Option.getD_some, Array.getElem_modify]
    by_cases hks : k = s
    · subst hks
      simp [Array.toList_push, hs]
    · simp [hks]
  · simp [Array.getD_eq_getD_getElem?, hs]

theorem mem_alter_push {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    (m : Std.HashMap κ (Array α)) (k k' : κ) (v u : α) :
    u ∈ ((m.alter k (fun o => some ((o.getD #[]).push v))).getD k' #[]).toList ↔
      u ∈ (m.getD k' #[]).toList ∨ (k = k' ∧ u = v) := by
  simp only [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_alter]
  by_cases hkk : k = k'
  · subst hkk
    simp only [beq_self_eq_true, ↓reduceIte, Option.getD_some, Array.toList_push,
      List.mem_append, List.mem_singleton, true_and]
  · have hne : (k == k') = false := beq_false_of_ne hkk
    simp [hne, hkk]

theorem mem_of_contains_array {α : Type} [BEq α] [LawfulBEq α] {xs : Array α} {a : α}
    (h : xs.contains a = true) : a ∈ xs.toList := by
  simpa using (Array.contains_iff_mem.mp h)

theorem mem_of_contains_hashSet {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {s : Std.HashSet α} {a : α} (h : s.contains a = true) : a ∈ s :=
  Std.HashSet.contains_iff_mem.mp h

theorem mem_getD_modify_alter_push {α : Type}
    (arr : Array (Std.HashMap Nat (Array α))) (f f' r r' : Nat) (v u : α) :
    u ∈ (((arr.modify f (·.alter r (fun ids => some ((ids.getD #[]).push v)))).getD f' {}).getD r' #[]).toList ↔
      u ∈ ((arr.getD f' {}).getD r' #[]).toList ∨ (f = f' ∧ r = r' ∧ u = v ∧ f' < arr.size) := by
  by_cases hf : f' < arr.size
  · have hf' : f' < (arr.modify f (·.alter r (fun ids => some ((ids.getD #[]).push v)))).size := by
      simpa using hf
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hf',
      Array.getElem?_eq_getElem hf, Option.getD_some, Array.getElem_modify]
    by_cases hff : f = f'
    · subst hff
      simp only [↓reduceIte, mem_alter_push, hf, and_true, true_and]
    · simp [hff]
  · simp [Array.getD_eq_getD_getElem?, hf]

theorem mem_getD_modify_insert_set {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (arr : Array (Std.HashSet α)) (k s : Nat) (v u : α) :
    u ∈ (arr.modify k (·.insert v)).getD s {} →
      u ∈ arr.getD s {} ∨ (k = s ∧ (v == u) = true ∧ s < arr.size) := by
  intro h
  by_cases hs : s < arr.size
  · have hs' : s < (arr.modify k (·.insert v)).size := by simpa using hs
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs',
      Option.getD_some, Array.getElem_modify] at h
    by_cases hks : k = s
    · subst hks
      simp only [↓reduceIte] at h
      rcases Std.HashSet.mem_insert.mp h with heq | h0
      · exact .inr ⟨rfl, heq, hs⟩
      · exact .inl (by simpa [Array.getD_eq_getD_getElem?, hs] using h0)
    · simp only [hks, ↓reduceIte] at h
      exact .inl (by simpa [Array.getD_eq_getD_getElem?, hs] using h)
  · have hs' : ¬ s < (arr.modify k (·.insert v)).size := by simpa using hs
    have hnone : (arr.modify k (·.insert v))[s]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hs')
    simp [Array.getD_eq_getD_getElem?, hnone] at h

theorem workQueue_push_sound {P : Nat → Nat → Prop} {q : WorkQueue} {v j : Nat}
    (hsz : q.nodes.size = q.labels.size)
    (hq : ∀ k, k < q.nodes.size → P q.nodes[k]! q.labels[k]!)
    (hnew : P v j) :
    (q.push v j).nodes.size = (q.push v j).labels.size ∧
    ∀ k, k < (q.push v j).nodes.size → P (q.push v j).nodes[k]! (q.push v j).labels[k]! := by
  refine ⟨by simp [WorkQueue.push, hsz], fun k hk => ?_⟩
  simp only [WorkQueue.push, Array.size_push] at hk ⊢
  by_cases hlt : k < q.nodes.size
  · have hlt' : k < q.labels.size := hsz ▸ hlt
    have hk1 : k < (q.nodes.push v).size := by simp; omega
    have hk2 : k < (q.labels.push j).size := by simp; omega
    rw [getElem!_pos (q.nodes.push v) k hk1, Array.getElem_push_lt hlt,
        getElem!_pos (q.labels.push j) k hk2, Array.getElem_push_lt hlt',
        ← getElem!_pos q.nodes k hlt, ← getElem!_pos q.labels k hlt']
    exact hq k hlt
  · have heq : k = q.nodes.size := by omega
    subst heq
    have hk1 : q.nodes.size < (q.nodes.push v).size := by simp
    have hk2 : q.nodes.size < (q.labels.push j).size := by simp [hsz]
    rw [getElem!_pos (q.nodes.push v) q.nodes.size hk1, Array.getElem_push_eq,
        getElem!_pos (q.labels.push j) q.nodes.size hk2]
    have hlabEq : (q.labels.push j)[q.nodes.size]'hk2 = j := by
      simp [hsz]
    rw [hlabEq]
    exact hnew

theorem workQueue_append_sound {P : Nat → Nat → Prop} {q1 q2 : WorkQueue}
    (h1 : q1.nodes.size = q1.labels.size ∧ ∀ k, k < q1.nodes.size → P q1.nodes[k]! q1.labels[k]!)
    (h2 : q2.nodes.size = q2.labels.size ∧ ∀ k, k < q2.nodes.size → P q2.nodes[k]! q2.labels[k]!) :
    (q1.append q2).nodes.size = (q1.append q2).labels.size ∧
    ∀ k, k < (q1.append q2).nodes.size → P (q1.append q2).nodes[k]! (q1.append q2).labels[k]! := by
  unfold WorkQueue.append
  split
  · exact h1
  · have hfoldEq : ∀ (xs dst : Array Nat), xs.foldl Array.push dst = dst ++ xs := by
      intro xs dst
      rw [← Array.foldl_toList]
      have : ∀ (ls : List Nat) (a : Array Nat), ls.foldl Array.push a = a ++ ls.toArray := by
        intro ls
        induction ls with
        | nil => intro a; simp
        | cons hd tl ih =>
          intro a
          simp only [List.foldl_cons, ih]
          apply Array.ext'
          simp
      simpa using this xs.toList dst
    dsimp only
    rw [hfoldEq, hfoldEq]
    refine ⟨by simp [h1.1, h2.1], fun k hk => ?_⟩
    simp only [Array.size_append] at hk
    by_cases hlt : k < q1.nodes.size
    · have hlt' : k < q1.labels.size := h1.1 ▸ hlt
      rw [getElem!_pos _ k (by simp; omega), Array.getElem_append_left hlt,
          getElem!_pos _ k (by simp; omega), Array.getElem_append_left hlt',
          ← getElem!_pos q1.nodes k hlt, ← getElem!_pos q1.labels k hlt']
      exact h1.2 k hlt
    · have hk2 : k - q1.nodes.size < q2.nodes.size := by omega
      have hk2' : k - q1.labels.size < q2.labels.size := by rw [← h1.1, ← h2.1]; exact hk2
      have hge1 : q1.nodes.size ≤ k := Nat.le_of_not_lt hlt
      have hge1' : q1.labels.size ≤ k := h1.1 ▸ hge1
      rw [getElem!_pos _ k (by simp; omega), Array.getElem_append_right hge1,
          getElem!_pos _ k (by simp; omega), Array.getElem_append_right hge1',
          ← getElem!_pos q2.nodes (k - q1.nodes.size) hk2,
          ← getElem!_pos q2.labels (k - q1.labels.size) hk2', ← h1.1]
      exact h2.2 (k - q1.nodes.size) hk2

/-! ### 3. Soundness of precomputed tables (`DisjunctionIndex`, `witnessed`, `booleanAntecedents`,
    `Relevance`, `dataImplies`, `SatConfig`) -/

variable {p : Problem}

theorem disjunctIds_holds_iff (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (x : i.Object) (fuel id : Nat) :
    (∃ a ∈ (disjunctIds c.table fuel id).toList, holds i x (c.concept a)) ↔
      holds i x (c.concept id) := by
  induction fuel generalizing id with
  | zero => simp [disjunctIds]
  | succ fuel ih =>
    unfold disjunctIds
    cases hn : c.table.nodes[id]? with
    | none => simp
    | some nd =>
      cases nd with
      | disj l r =>
        rw [c.concept_of_node_disj hn]
        simp only [Array.toList_append, List.mem_append, holds]
        constructor
        · rintro ⟨a, ha | ha, hhold⟩
          · exact .inl ((ih l).mp ⟨a, ha, hhold⟩)
          · exact .inr ((ih r).mp ⟨a, ha, hhold⟩)
        · rintro (hl | hr)
          · obtain ⟨a, ha, hh⟩ := (ih l).mpr hl
            exact ⟨a, .inl ha, hh⟩
          · obtain ⟨a, ha, hh⟩ := (ih r).mpr hr
            exact ⟨a, .inr ha, hh⟩
      | _ => simp

/-- Soundness of `DisjunctionIndex.build`: `complement` yields the exact dual, and every
    clause's `alternatives` array is a sound disjunction covering the clause. -/
theorem disjunctionIndex_complement_sound (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) {a k : Nat}
    (h : (DisjunctionIndex.build c.table).complement.getD a none = some k) :
    ∀ x, holds i x (c.concept k) ↔ ¬ holds i x (c.concept a) := by
  have hcomp : (DisjunctionIndex.build c.table).complement =
      c.table.concepts.map fun cpt => c.table.lookup cpt.dual := by
    unfold DisjunctionIndex.build; rfl
  rw [hcomp] at h
  by_cases ha : a < c.table.concepts.size
  · have hlt : a < (c.table.concepts.map fun cpt => c.table.lookup cpt.dual).size := by simpa using ha
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt,
      Option.getD_some, Array.getElem_map] at h
    have hk := Table.lookup_spec h
    have hca : c.concept a = c.table.concepts[a] := c.concept_eq_of_getElem? (Array.getElem?_eq_getElem ha)
    intro x
    rw [c.concept_eq_of_getElem? hk, ← hca]
    exact holds_dual i x (c.concept a)
  · have hge : (c.table.concepts.map fun cpt => c.table.lookup cpt.dual).size ≤ a := by
      simp; omega
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge, Option.getD_none] at h
    cases h

theorem disjunctionIndex_alternatives_sound (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) {d : Nat}
    (hd : ∃ l r, c.table.nodes[d]? = some (.disj l r)) :
    ∀ x, holds i x (c.concept d) →
      ∃ a ∈ ((DisjunctionIndex.build c.table).alternatives.getD d #[]).toList,
        holds i x (c.concept a) := by
  intro x hx
  have hdlt : d < c.table.nodes.size := by
    obtain ⟨l, r, h⟩ := hd; exact Table.lt_of_getElem? h
  obtain ⟨a, ha, hh⟩ := (disjunctIds_holds_iff c i x c.table.nodes.size d).mpr hx
  refine ⟨a, ?_, hh⟩
  unfold DisjunctionIndex.build
  dsimp only
  rw [Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range']
  have hmemRange : d ∈ List.range' [:c.table.nodes.size].start [:c.table.nodes.size].size [:c.table.nodes.size].step := by
    rw [List.mem_range']; refine ⟨d, ?_, by simp⟩
    simp only [Std.Legacy.Range.size]; omega
  have hnd : (List.range' [:c.table.nodes.size].start [:c.table.nodes.size].size [:c.table.nodes.size].step).Nodup :=
    List.nodup_range'
  let P (rem : List Nat) (st : Array (Array Nat) × Array (Array Nat)) : Prop :=
    st.1.size = c.table.nodes.size ∧ rem.Nodup ∧ (d ∈ rem ∨ a ∈ (st.1.getD d #[]).toList)
  let Q (st : Array (Array Nat) × Array (Array Nat)) : Prop :=
    a ∈ (st.1.getD d #[]).toList
  change Q _
  apply forIn_list_visit (P := P) (Q := Q)
  · exact ⟨by simp, hnd, .inl hmemRange⟩
  · intro st ⟨_, _, hmem⟩
    rcases hmem with h1 | h2
    · simp at h1
    · exact h2
  · intro k rest st ⟨hsz, hnd', hmem⟩
    obtain ⟨hknot, hrestnd⟩ := List.nodup_cons.mp hnd'
    by_cases hdk : d = k
    · subst hdk
      obtain ⟨l, r, hndd⟩ := hd
      have hgetD : c.table.nodes.getD d .top = .disj l r := by
        simp [Array.getD_eq_getD_getElem?, hndd]
      simp only [hgetD, Id.run_bind, Id.run_pure]
      refine ⟨by simp [hsz], hrestnd, Or.inr ?_⟩
      have hdlt' : d < st.1.size := hsz ▸ hdlt
      simp only [Array.set!, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
        hdlt', ↓reduceIte, Option.getD_some]
      let Pi (rem' : List Nat) (s : Array (Array Nat) × Std.HashSet Nat × Array Nat) : Prop :=
        (∀ y, y ∈ s.2.1 → y ∈ s.2.2.toList) ∧ (a ∈ s.2.2.toList ∨ a ∈ rem')
      let Qi (s : Array (Array Nat) × Std.HashSet Nat × Array Nat) : Prop :=
        a ∈ s.2.2.toList
      change Qi _
      apply forIn_array_visit (P := Pi) (Q := Qi)
      · exact ⟨fun _ hy => by simp at hy, .inr ha⟩
      · intro s ⟨_, ha'⟩
        rcases ha' with h1 | h2
        · exact h1
        · simp at h2
      · intro elem tl s ⟨hsu, ha'⟩
        by_cases hc : s.2.1.contains elem = true
        · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
          refine ⟨hsu, ?_⟩
          rcases ha' with h1 | h2
          · exact .inl h1
          · rcases List.mem_cons.mp h2 with heq | htl
            · subst heq; exact .inl (hsu _ (Std.HashSet.contains_iff_mem.mp hc))
            · exact .inr htl
        · have hcf : s.2.1.contains elem = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.not_false, ↓reduceIte]
          cases (Array.map (fun c_1 => c.table.lookup c_1.dual) c.table.concepts)[elem]?.getD none <;>
          · simp only [Id.run_pure]
            refine ⟨?_, ?_⟩
            · intro y hy
              rcases Std.HashSet.mem_insert.mp hy with hy1 | hy2
              · rw [← beq_iff_eq.mp hy1]; simp [Array.toList_push]
              · simp [Array.toList_push, hsu y hy2]
            · rcases ha' with h1 | h2
              · exact .inl (by simp [Array.toList_push, h1])
              · rcases List.mem_cons.mp h2 with heq | htl
                · subst heq; exact .inl (by simp [Array.toList_push])
                · exact .inr htl
    · have hmem' : d ∈ rest ∨ a ∈ (st.1.getD d #[]).toList := by
        rcases hmem with hm | halr
        · rcases List.mem_cons.mp hm with rfl | hrest
          · exact absurd rfl hdk
          · exact .inl hrest
        · exact .inr halr
      have hne : k ≠ d := fun heq => hdk heq.symm
      cases hndk : c.table.nodes.getD k .top <;> simp only [Id.run_bind, Id.run_pure]
      all_goals
        first
        | exact ⟨hsz, hrestnd, hmem'⟩
        | (refine ⟨by simp [hsz], hrestnd, ?_⟩
           rcases hmem' with h1 | h2
           · exact .inl h1
           · exact .inr (by simpa [Array.set!, Array.getD_eq_getD_getElem?, hne] using h2))

theorem propagateUnit_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (x : i.Object) (lab : Std.HashSet Nat) (d : Nat)
    (hlab : ∀ j ∈ lab, holds i x (c.concept j))
    (hd : ∃ l r, c.table.nodes[d]? = some (.disj l r))
    (hhold : holds i x (c.concept d)) :
    match propagateUnit (DisjunctionIndex.build c.table) lab d with
    | some (some a) => holds i x (c.concept a)
    | some none => False
    | none => True := by
  obtain ⟨w, hwMem, hwHold⟩ := disjunctionIndex_alternatives_sound c i hd x hhold
  unfold propagateUnit
  dsimp only
  let R (res : Option (Option Nat)) : Prop :=
    match res with
    | some (some a) => holds i x (c.concept a)
    | some none => False
    | none => True
  let Q (s : Option (Option (Option Nat)) × Option Nat) : Prop :=
    R (match s.1 with | some r => r | none => some s.2)
  let P (rem : List Nat) (s : Option (Option (Option Nat)) × Option Nat) : Prop :=
    s.1 = none ∧ (w ∈ rem ∨ s.2 = some w)
  change R _
  apply id_bind_inv Q R
  · apply forIn_array_visit (P := P) (Q := Q)
    · exact ⟨rfl, .inl hwMem⟩
    · intro ⟨early, rem⟩ ⟨he, hmem⟩
      subst he
      rcases hmem with h1 | h2
      · simp at h1
      · subst h2
        simpa [Q, R] using hwHold
    · intro a rest ⟨early, rem⟩ ⟨he, hmem⟩
      subst he
      by_cases h1 : lab.contains a = true
      · simp only [h1, ↓reduceIte, Id.run_pure, Q, R]
      · have h1f : lab.contains a = false := Bool.eq_false_iff.mpr h1
        by_cases h2 : ((DisjunctionIndex.build c.table).complement.getD a none).any lab.contains = true
        · simp only [h1f, h2, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
          refine ⟨rfl, ?_⟩
          rcases hmem with hm | hr
          · rcases List.mem_cons.mp hm with rfl | hrest
            · exfalso
              cases hcomp : (DisjunctionIndex.build c.table).complement.getD w none with
              | none => simp [hcomp] at h2
              | some k =>
                rw [hcomp] at h2
                simp only [Option.any_some] at h2
                have hkh := hlab k (Std.HashSet.contains_iff_mem.mp h2)
                exact (disjunctionIndex_complement_sound c i hcomp x).mp hkh hwHold
            · exact .inl hrest
          · exact .inr hr
        · have h2f : ((DisjunctionIndex.build c.table).complement.getD a none).any lab.contains = false :=
            Bool.eq_false_iff.mpr h2
          by_cases h3 : rem.isSome = true
          · simp only [h1f, h2f, h3, Bool.false_eq_true, ↓reduceIte, Id.run_pure, Q, R]
          · have h3f : rem.isSome = false := Bool.eq_false_iff.mpr h3
            simp only [h1f, h2f, h3f, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
            refine ⟨rfl, ?_⟩
            rcases hmem with hm | hr
            · rcases List.mem_cons.mp hm with rfl | hrest
              · exact .inr rfl
              · exact .inl hrest
            · dsimp only at hr; rw [hr] at h3f; cases h3f
  · intro ⟨early, rem⟩ hq
    cases early with
    | some r => simpa [Q, Id.run_pure] using hq
    | none => simpa [Q, Id.run_pure] using hq

theorem witnessedRestrictions_sound (c : CoreTBox p) (disj : DisjunctionIndex)
    {dm : DatatypeMap} (i : Interpretation dm)
    {r f k : Nat} (hk : k ∈ (((witnessedRestrictions c disj).getD f {}).getD r #[]).toList) :
    ∀ x, (∃ y, holdsOriented i (c.role r) x y ∧ holds i y (c.concept f)) →
      holds i x (c.concept k) := by
  have hmem : ∀ r f k, k ∈ (((witnessedRestrictions c disj).getD f {}).getD r #[]).toList →
      c.table.nodes[k]? = some (.some r f) ∨ c.table.nodes[k]? = some (.min 1 r f) := by
    unfold witnessedRestrictions
    dsimp only [Id.run]
    let P (s : Std.HashSet Nat × Array (Std.HashMap Nat (Array Nat))) : Prop :=
      ∀ r f k, k ∈ ((s.2.getD f {}).getD r #[]).toList →
        c.table.nodes[k]? = some (.some r f) ∨ c.table.nodes[k]? = some (.min 1 r f)
    have hstepOne : ∀ (idx : Nat) (s : Std.HashSet Nat × Array (Std.HashMap Nat (Array Nat))),
        P s →
        ∀ r f k, k ∈ (((match c.table.nodes.getD idx .top with
          | .some r' f' | .min 1 r' f' =>
            s.2.modify f' (·.alter r' (fun ids => some ((ids.getD #[]).push idx)))
          | _ => s.2).getD f {}).getD r #[]).toList →
          c.table.nodes[k]? = some (.some r f) ∨ c.table.nodes[k]? = some (.min 1 r f) := by
      intro idx s hs
      by_cases hlt : idx < c.table.nodes.size
      · have hget : c.table.nodes[idx]? = some c.table.nodes[idx] := Array.getElem?_eq_getElem hlt
        have hgetD : c.table.nodes.getD idx .top = c.table.nodes[idx] := by
          simp [Array.getD_eq_getD_getElem?, hget]
        cases hnd : c.table.nodes.getD idx .top with
        | some r' f' =>
          intro r f k hk'
          rcases (mem_getD_modify_alter_push s.2 f' f r' r idx k).mp hk' with h1 | ⟨rfl, rfl, rfl, _⟩
          · exact hs r f k h1
          · exact .inl (hget.trans (congrArg some (hgetD.symm.trans hnd)))
        | min n r' f' =>
          cases n with
          | zero => exact hs
          | succ n' =>
            cases n' with
            | zero =>
              intro r f k hk'
              rcases (mem_getD_modify_alter_push s.2 f' f r' r idx k).mp hk' with h1 | ⟨rfl, rfl, rfl, _⟩
              · exact hs r f k h1
              · exact .inr (hget.trans (congrArg some (hgetD.symm.trans hnd)))
            | succ _ => exact hs
        | _ => exact hs
      · have hgetD : c.table.nodes.getD idx .top = .top := by
          simp [Array.getD_eq_getD_getElem?, Nat.le_of_not_lt hlt]
        rw [hgetD]; exact hs
    apply id_bind_inv P (fun (m : Array (Std.HashMap Nat (Array Nat))) =>
      ∀ r f k, k ∈ ((m.getD f {}).getD r #[]).toList →
        c.table.nodes[k]? = some (.some r f) ∨ c.table.nodes[k]? = some (.min 1 r f))
    · apply forIn_array_inv (P := P)
      · intro r f k h
        by_cases hf : f < c.table.nodes.size <;> simp [Array.getD_eq_getD_getElem?, hf] at h
      · intro entry _ s hs
        by_cases hseen : s.1.contains entry.1 = true
        · simp only [hseen, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hs
        · have hf : s.1.contains entry.1 = false := Bool.eq_false_iff.mpr hseen
          simp only [hf, Bool.not_false, ↓reduceIte]
          have h1 := hstepOne entry.1 s hs
          cases hnd : c.table.nodes.getD entry.1 .top with
          | some r' f' =>
            simp only [Id.run_pure]; rw [hnd] at h1; exact h1
          | min n r' f' =>
            cases n with
            | zero => simp only [Id.run_pure]; exact hs
            | succ n' =>
              cases n' with
              | zero => simp only [Id.run_pure]; rw [hnd] at h1; exact h1
              | succ _ => simp only [Id.run_pure]; exact hs
          | _ => simp only [Id.run_pure]; exact hs
    · intro s1 hs1
      apply id_bind_inv P (fun (m : Array (Std.HashMap Nat (Array Nat))) =>
        ∀ r f k, k ∈ ((m.getD f {}).getD r #[]).toList →
          c.table.nodes[k]? = some (.some r f) ∨ c.table.nodes[k]? = some (.min 1 r f))
      · apply forIn_range_inv (P := P) hs1
        intro idx _ _ s hs
        by_cases hcond : (!(disj.refutes.getD idx #[]).isEmpty && !s.1.contains idx) = true
        · simp only [hcond, ↓reduceIte]
          have h1 := hstepOne idx s hs
          cases hnd : c.table.nodes.getD idx .top with
          | some r' f' =>
            simp only [Id.run_pure]; rw [hnd] at h1; exact h1
          | min n r' f' =>
            cases n with
            | zero => simp only [Id.run_pure]; exact hs
            | succ n' =>
              cases n' with
              | zero => simp only [Id.run_pure]; rw [hnd] at h1; exact h1
              | succ _ => simp only [Id.run_pure]; exact hs
          | _ => simp only [Id.run_pure]; exact hs
        · have hf : (!(disj.refutes.getD idx #[]).isEmpty && !s.1.contains idx) = false :=
            Bool.eq_false_iff.mpr hcond
          simp only [hf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hs
      · intro s2 hs2; simp only [Id.run_pure]; exact hs2
  intro x ⟨y, hxy, hyf⟩
  rcases hmem r f k hk with hs | hm
  · rw [c.concept_of_node_some hs]
    exact ⟨y, hxy, hyf⟩
  · rw [c.concept_of_node_min hm]
    exact ⟨[y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun z hz => (List.mem_singleton.mp hz) ▸ ⟨hxy, hyf⟩⟩

theorem booleanAntecedents_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {k : Nat} {other : Option Nat} {j : Nat}
    (h : (other, j) ∈ ((booleanAntecedents c).getD k #[]).toList) :
    other = none ∧ ∀ x, holds i x (c.concept k) → holds i x (c.concept j) := by
  have hwalk : ∀ (fuel : Nat) (pend : List Nat) (seen : Std.HashSet Nat)
      (trig : Array (Array (Option Nat × Nat))),
      (∀ a o b, (o, b) ∈ (trig.getD a #[]).toList →
        o = none ∧ ∀ x, holds i x (c.concept a) → holds i x (c.concept b)) →
      ∀ a o b, (o, b) ∈ ((collectDisjAntecedents c.table fuel pend seen trig).getD a #[]).toList →
        o = none ∧ ∀ x, holds i x (c.concept a) → holds i x (c.concept b) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ htrig; exact htrig
    | succ fuel ih =>
      intro pend seen trig htrig
      cases pend with
      | nil => exact htrig
      | cons idx rest =>
        unfold collectDisjAntecedents
        split
        · exact ih rest seen trig htrig
        · by_cases hlt : idx < c.table.nodes.size
          · have hget : c.table.nodes[idx]? = some c.table.nodes[idx] := Array.getElem?_eq_getElem hlt
            have hgetD : c.table.nodes.getD idx .top = c.table.nodes[idx] := by
              simp [Array.getD_eq_getD_getElem?, hget]
            cases hnd : c.table.nodes.getD idx .top with
            | conj l r => exact ih (l :: r :: rest) (seen.insert idx) trig htrig
            | disj l r =>
              have hdisj : c.table.nodes[idx]? = some (.disj l r) :=
                hget.trans (congrArg some (hgetD.symm.trans hnd))
              apply ih (l :: r :: rest) (seen.insert idx) _
              intro a o b hab
              rcases (mem_getD_modify_push _ r a (none, idx) (o, b)).mp hab with h1 | ⟨rfl, heq, _⟩
              · rcases (mem_getD_modify_push trig l a (none, idx) (o, b)).mp h1 with h2 | ⟨rfl, heq, _⟩
                · exact htrig a o b h2
                · cases heq
                  exact ⟨rfl, fun x hx => by rw [c.concept_of_node_disj hdisj]; exact .inl hx⟩
              · cases heq
                exact ⟨rfl, fun x hx => by rw [c.concept_of_node_disj hdisj]; exact .inr hx⟩
            | some _ f => exact ih (f :: rest) (seen.insert idx) trig htrig
            | min n _ f =>
              cases n with
              | zero => exact ih rest (seen.insert idx) trig htrig
              | succ m =>
                cases m with
                | zero => exact ih (f :: rest) (seen.insert idx) trig htrig
                | succ _ => exact ih rest (seen.insert idx) trig htrig
            | _ => exact ih rest (seen.insert idx) trig htrig
          · have hgetD : c.table.nodes.getD idx .top = .top := by
              simp [Array.getD_eq_getD_getElem?, Nat.le_of_not_lt hlt]
            rw [hgetD]
            exact ih rest (seen.insert idx) trig htrig
  have hinit : ∀ a o b, (o, b) ∈ ((Array.replicate c.table.nodes.size (#[] : Array (Option Nat × Nat))).getD a #[]).toList →
      o = none ∧ ∀ x, holds i x (c.concept a) → holds i x (c.concept b) := by
    intro a o b hab
    by_cases ha : a < c.table.nodes.size <;> simp [Array.getD_eq_getD_getElem?, ha] at hab
  exact hwalk _ _ _ _ hinit k other j h

theorem relevance_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) :
    let rel := Relevance.build c c.index
    (∀ a b k, (b, k) ∈ (rel.binary.getD a #[]).toList →
      ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k)) ∧
    (∀ a b k, k ∈ (rel.pair.getD (a, b) #[]).toList →
      ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k)) ∧
    (∀ sub sup, sup ∈ (rel.conjTold.getD sub #[]).toList →
      ∀ x, holds i x (c.concept sub) → holds i x (c.concept sup)) := by
  have hconj : ∀ (fuel : Nat) (pend : List Nat) (seen : Std.HashSet Nat)
      (bin : Array (Array (Nat × Nat))) (pr : Std.HashMap (Nat × Nat) (Array Nat)),
      (∀ a b k, (b, k) ∈ (bin.getD a #[]).toList →
        ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k)) →
      (∀ a b k, k ∈ (pr.getD (a, b) #[]).toList →
        ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k)) →
      let res := collectConjSubterms c.table fuel pend seen bin pr
      (∀ a b k, (b, k) ∈ (res.2.1.getD a #[]).toList →
        ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k)) ∧
      (∀ a b k, k ∈ (res.2.2.getD (a, b) #[]).toList →
        ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k)) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ hb hp; exact ⟨hb, hp⟩
    | succ fuel ih =>
      intro pend seen bin pr hb hp
      cases pend with
      | nil => exact ⟨hb, hp⟩
      | cons k rest =>
        unfold collectConjSubterms
        split
        · exact ih rest seen bin pr hb hp
        · by_cases hlt : k < c.table.nodes.size
          · have hget : c.table.nodes[k]? = some c.table.nodes[k] := Array.getElem?_eq_getElem hlt
            have hgetD : c.table.nodes.getD k .top = c.table.nodes[k] := by
              simp [Array.getD_eq_getD_getElem?, hget]
            cases hnd : c.table.nodes.getD k .top with
            | conj l r =>
              have hck : c.table.nodes[k]? = some (.conj l r) :=
                hget.trans (congrArg some (hgetD.symm.trans hnd))
              have hconc := c.concept_of_node_conj hck
              apply ih (l :: r :: rest) (seen.insert k)
              · intro a b m hm'
                have hb1 : ∀ a b m, (b, m) ∈ ((bin.modify l (·.push (r, k))).getD a #[]).toList →
                    ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept m) := by
                  intro a b m h1
                  rcases (mem_getD_modify_push bin l a (r, k) (b, m)).mp h1 with h0 | ⟨rfl, heq, _⟩
                  · exact hb a b m h0
                  · cases heq; intro x hl hr; rw [hconc]; exact ⟨hl, hr⟩
                by_cases hne : (l != r) = true
                · rw [ite_eq_left hne] at hm'
                  rcases (mem_getD_modify_push _ r a (l, k) (b, m)).mp hm' with h1 | ⟨rfl, heq, _⟩
                  · exact hb1 a b m h1
                  · cases heq; intro x hr hl; rw [hconc]; exact ⟨hl, hr⟩
                · rw [ite_eq_right hne] at hm'
                  exact hb1 a b m hm'
              · intro a b m hm'
                have hp1 : ∀ a b m, m ∈ ((pr.alter (l, r) (fun js => some ((js.getD #[]).push k))).getD (a, b) #[]).toList →
                    ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept m) := by
                  intro a b m h1
                  rcases (mem_alter_push pr (l, r) (a, b) k m).mp h1 with h0 | ⟨heq, rfl⟩
                  · exact hp a b m h0
                  · cases heq; intro x hl hr; rw [hconc]; exact ⟨hl, hr⟩
                by_cases hne : (l != r) = true
                · rw [ite_eq_left hne] at hm'
                  rcases (mem_alter_push _ (r, l) (a, b) k m).mp hm' with h1 | ⟨heq, rfl⟩
                  · exact hp1 a b m h1
                  · cases heq; intro x hr hl; rw [hconc]; exact ⟨hl, hr⟩
                · rw [ite_eq_right hne] at hm'
                  exact hp1 a b m hm'
            | disj l r => exact ih (l :: r :: rest) (seen.insert k) bin pr hb hp
            | some _ f => exact ih (f :: rest) (seen.insert k) bin pr hb hp
            | min n _ f =>
              cases n with
              | zero => exact ih rest (seen.insert k) bin pr hb hp
              | succ m =>
                cases m with
                | zero => exact ih (f :: rest) (seen.insert k) bin pr hb hp
                | succ _ => exact ih rest (seen.insert k) bin pr hb hp
            | _ => exact ih rest (seen.insert k) bin pr hb hp
          · have hgetD : c.table.nodes.getD k .top = .top := by
              simp [Array.getD_eq_getD_getElem?, Nat.le_of_not_lt hlt]
            rw [hgetD]
            exact ih rest (seen.insert k) bin pr hb hp
  have hinitBin : ∀ a b k, (b, k) ∈ ((Array.replicate c.table.nodes.size (#[] : Array (Nat × Nat))).getD a #[]).toList →
      ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k) := by
    intro a b k h
    by_cases ha : a < c.table.nodes.size <;> simp [Array.getD_eq_getD_getElem?, ha] at h
  have hinitPair : ∀ a b k, k ∈ (({} : Std.HashMap (Nat × Nat) (Array Nat)).getD (a, b) #[]).toList →
      ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k) := by
    intro a b k h; simp at h
  have hbp := hconj ((c.tbox.toList.map Prod.fst).length + 2 * c.table.nodes.size + 1)
    (c.tbox.toList.map Prod.fst) {} (Array.replicate c.table.nodes.size #[]) {} hinitBin hinitPair
  have hct : ∀ sub sup, sup ∈ ((Relevance.build c c.index).conjTold.getD sub #[]).toList →
      ∀ x, holds i x (c.concept sub) → holds i x (c.concept sup) := by
    unfold Relevance.build
    dsimp only
    let P (m : Array (Array Nat)) : Prop :=
      ∀ sub sup, sup ∈ (m.getD sub #[]).toList → ∀ x, holds i x (c.concept sub) → holds i x (c.concept sup)
    apply foldl_array_inv (P := P)
    · intro sub sup h
      by_cases hsub : sub < c.table.nodes.size <;> simp [Array.getD_eq_getD_getElem?, hsub] at h
    · intro m hmap e he
      split
      · intro sub sup h
        rcases (mem_getD_modify_push m e.1 sub e.2 sup).mp h with h1 | ⟨rfl, rfl, _⟩
        · exact hmap sub sup h1
        · exact (c.tbox_iff i).mpr hm.tbox e he
      · exact hmap
  exact ⟨hbp.1, hbp.2, hct⟩

theorem relevance_fire_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) (lab : Std.HashSet Nat) (labels : Array Nat) (v id : Nat)
    (adds : WorkQueue) (x : i.Object)
    (hlab : ∀ j ∈ lab, holds i x (c.concept j))
    (hlist : ∀ j ∈ labels.toList, holds i x (c.concept j))
    (hid : holds i x (c.concept id))
    (hadds : adds.nodes.size = adds.labels.size ∧
      ∀ k, k < adds.nodes.size → adds.nodes[k]! = v → holds i x (c.concept adds.labels[k]!)) :
    let res := (Relevance.build c c.index).fire lab labels v id adds
    res.nodes.size = res.labels.size ∧
    ∀ k, k < res.nodes.size → res.nodes[k]! = v → holds i x (c.concept res.labels[k]!) := by
  obtain ⟨hbin, hpair, hct⟩ := relevance_sound c i hm
  unfold Relevance.fire
  let P (acc : WorkQueue) : Prop :=
    acc.nodes.size = acc.labels.size ∧
    ∀ k, k < acc.nodes.size → acc.nodes[k]! = v → holds i x (c.concept acc.labels[k]!)
  have htail : ∀ acc, P acc → P (ForIn.forIn (m := Id) ((Relevance.build c c.index).conjTold.getD id #[])
      acc fun j __s =>
        if (!lab.contains j) = true then pure (ForInStep.yield (__s.push v j))
        else pure (ForInStep.yield __s)).run := by
    intro acc hacc
    apply forIn_array_inv (P := P) hacc
    intro j hj b hb
    split
    · simp only [Id.run_pure]
      exact workQueue_push_sound (P := fun u l => u = v → holds i x (c.concept l)) hb.1 hb.2
        (fun _ => hct id j hj x hid)
    · simp only [Id.run_pure]; exact hb
  change P _
  dsimp only
  split
  · rw [Id.run_bind, Id.run_bind, Id.run_pure]
    apply htail
    apply forIn_array_inv (P := P) hadds
    intro ok hok acc hacc
    by_cases hcont : (lab.contains ok.1 && !lab.contains ok.2) = true
    · simp only [hcont, ↓reduceIte, Id.run_pure]
      have h1 : lab.contains ok.1 = true := (Bool.and_eq_true_iff.mp hcont).1
      exact workQueue_push_sound (P := fun u l => u = v → holds i x (c.concept l)) hacc.1 hacc.2
        (fun _ => hbin id ok.1 ok.2 hok x hid (hlab ok.1 (Std.HashSet.contains_iff_mem.mp h1)))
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
      exact workQueue_push_sound (P := fun u l => u = v → holds i x (c.concept l)) hacc'.1 hacc'.2
        (fun _ => hpair id o k hk x hid (hlist o ho))
    · simp only [Id.run_pure]; exact hacc'

theorem subDataStar_sound {dm : DatatypeMap} (i : Interpretation dm) (hm : p.Models i)
    {q dp : IRI} (h : dp ∈ dataSupers p q) :
    ∀ x y, i.dataProperties q x y → i.dataProperties dp x y := by
  unfold dataSupers SROIQD.Termination.subDataStar at h
  have hstep : ∀ cur : List IRI,
      (∀ d ∈ cur, ∀ x y, i.dataProperties q x y → i.dataProperties d x y) →
      ∀ d ∈ SROIQD.Termination.subDataStep p.subData cur, ∀ x y, i.dataProperties q x y → i.dataProperties d x y := by
    intro cur hcur d hd x y hq
    rcases List.mem_append.mp (List.mem_eraseDups.mp hd) with h1 | h2
    · exact hcur d h1 x y hq
    · obtain ⟨⟨a, b⟩, hab, hif⟩ := List.mem_filterMap.mp h2
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hif
      obtain ⟨hca, rfl⟩ := hif
      exact hm.subData (a, b) hab x y (hcur a (List.contains_iff_mem.mp hca) x y hq)
  have hloop : ∀ (n : Nat) (cur : List IRI),
      (∀ d ∈ cur, ∀ x y, i.dataProperties q x y → i.dataProperties d x y) →
      ∀ d ∈ SROIQD.Termination.subDataLoop p.subData n cur, ∀ x y, i.dataProperties q x y → i.dataProperties d x y := by
    intro n
    induction n with
    | zero => intro cur hcur; exact hcur
    | succ n ih =>
      intro cur hcur
      unfold SROIQD.Termination.subDataLoop
      by_cases hall : (SROIQD.Termination.subDataStep p.subData cur).all (cur.contains ·) = true
      · rw [ite_eq_left hall]; exact hcur
      · rw [ite_eq_right hall]; exact ih _ (hstep cur hcur)
  exact hloop _ [q] (fun d hd x y hq => by simp at hd; rw [hd]; exact hq) dp h

private theorem atLeast_mono {α : Type} {m n : Nat} {P Q : α → Prop}
    (hle : m ≤ n) (himp : ∀ y, P y → Q y) (h : AtLeast n P) : AtLeast m Q := by
  obtain ⟨xs, hlen, hnd, hall⟩ := h
  refine ⟨xs.take m, List.length_take_of_le (by omega), (List.take_sublist m xs).nodup hnd, ?_⟩
  intro y hy
  exact himp y (hall y (List.mem_of_mem_take hy))

theorem dataImplies_sound {dm : DatatypeMap} (i : Interpretation dm) (hm : p.Models i)
    {con a : Concept} {low : IRI × DataRange × Nat}
    (hlow : dataLower con = some low)
    (himp : dataImplies p low a = some true) :
    ∀ x, holds i x con → holds i x a := by
  intro x hx
  have hlowAt : AtLeast low.2.2 (fun y => i.dataProperties low.1 x y ∧ dataHolds i y low.2.1) := by
    cases con <;> simp [dataLower] at hlow
    · rcases hlow with rfl
      obtain ⟨y, hy, hd⟩ := hx
      exact ⟨[y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun z hz => (List.mem_singleton.mp hz) ▸ ⟨hy, hd⟩⟩
    · rename_i dp l sign
      cases sign <;> simp at hlow
      rcases hlow with rfl
      exact ⟨[i.literalValue l], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun z hz => (List.mem_singleton.mp hz) ▸ ⟨hx, l, List.mem_singleton_self _, rfl⟩⟩
    · rcases hlow with rfl
      exact hx
  rcases low with ⟨q, range, count⟩
  cases a <;> simp [dataImplies] at himp
  · rename_i dp d
    split at himp
    · rename_i hsup
      split at himp
      · rename_i hcond
        obtain ⟨hge, hrange⟩ := hcond
        have hat : AtLeast 1 (fun y => i.dataProperties dp x y ∧ dataHolds i y d) :=
          atLeast_mono hge (fun y ⟨hy, hr⟩ =>
            ⟨subDataStar_sound i hm hsup x y hy,
             hrange.elim (fun heq => heq ▸ hr) (fun heq => by rw [heq]; exact i.literalDatatypeExt y)⟩) hlowAt
        obtain ⟨ys, hlen, _, hall⟩ := hat
        cases ys with
        | nil => simp at hlen
        | cons y _ => exact show ∃ y, _ from ⟨y, hall y (by simp)⟩
      · cases himp
    · cases himp
  · rename_i dp l sign
    cases sign <;> simp at himp
    split at himp
    · rename_i hsup
      split at himp
      · rename_i hcond
        obtain ⟨hge, hreq⟩ := hcond
        have hat := atLeast_mono hge (fun y h => h) hlowAt
        obtain ⟨ys, hlen, _, hall⟩ := hat
        cases ys with
        | nil => simp at hlen
        | cons y _ =>
          obtain ⟨hy, hd⟩ := hall y (by simp)
          rw [hreq] at hd
          obtain ⟨l', hl', rfl⟩ := hd
          rw [List.mem_singleton.mp hl'] at hy
          exact subDataStar_sound i hm hsup x _ hy
      · split at himp
        · split at himp
          · split at himp <;> cases himp
          · cases himp
        · cases himp
    · cases himp
  · rename_i n dp d
    split at himp
    · rename_i hsup
      split at himp
      · rename_i hcond
        obtain ⟨hge, hrange⟩ := hcond
        exact atLeast_mono hge (fun y ⟨hy, hr⟩ =>
          ⟨subDataStar_sound i hm hsup x y hy,
           hrange.elim (fun heq => heq ▸ hr) (fun heq => by rw [heq]; exact i.literalDatatypeExt y)⟩) hlowAt
      · cases himp
    · cases himp

/-- Every initial label in `SatConfig.initial` holds at every element of any model of `p`. -/
theorem satConfig_initial_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {tp : Nat} (htp : tp ∈ (SatConfig.build c c.index).initial.toList) :
    ∀ x, holds i x (c.concept tp) := by
  intro x
  unfold SatConfig.build at htp
  simp only [List.mem_append, List.mem_filterMap] at htp
  rcases htp with htop | ⟨rn, hrn, hlook⟩
  · cases hl : c.table.lookup .top with
    | none => simp [hl] at htop
    | some j =>
      rw [hl] at htop
      simp only [Option.toList_some, List.mem_singleton] at htop
      subst htop
      rw [c.concept_eq_of_getElem? (Table.lookup_spec hl)]
      trivial
  · rw [c.concept_eq_of_getElem? (Table.lookup_spec hlook)]
    exact hm.reflexive rn hrn x

theorem satConfig_forbiddenLoops_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {ρ : Nat} (hρ : ρ ∈ (SatConfig.build c c.index).forbiddenLoops) :
    ∀ x, ¬ holdsOriented i (c.role ρ) x x := by
  intro x hx
  unfold SatConfig.build at hρ
  obtain ⟨rn, hrn, hlook⟩ := List.mem_filterMap.mp hρ
  rw [c.role_eq_of_getElem? (Table.lookupRole_spec hlook)] at hx
  rcases List.mem_append.mp hrn with hirr | hasym
  · exact hm.irreflexive rn hirr x hx
  · exact hm.asymmetric rn hasym x x hx hx

theorem satConfig_disjointLoops_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {a b : Nat} (hab : (a, b) ∈ (SatConfig.build c c.index).disjointLoops) :
    ∀ x y, ¬ (holdsOriented i (c.role a) x y ∧ holdsOriented i (c.role b) x y) := by
  intro x y hxy
  unfold SatConfig.build at hab
  obtain ⟨⟨r, s⟩, hrs, hbind⟩ := List.mem_filterMap.mp hab
  cases hr : c.table.lookupRole r with
  | none => simp [hr] at hbind
  | some ra =>
    cases hs : c.table.lookupRole s with
    | none => simp [hr, hs] at hbind
    | some rb =>
      simp only [hr, hs] at hbind
      cases hbind
      rw [c.role_eq_of_getElem? (Table.lookupRole_spec hr),
          c.role_eq_of_getElem? (Table.lookupRole_spec hs)] at hxy
      exact hm.disjoint (r, s) hrs x y hxy

theorem satConfig_disjointLoops_lt (c : CoreTBox p) {a b : Nat}
    (hab : (a, b) ∈ (SatConfig.build c c.index).disjointLoops) :
    a < c.table.roles.size ∧ b < c.table.roles.size := by
  unfold SatConfig.build at hab
  obtain ⟨⟨r, s⟩, _, hbind⟩ := List.mem_filterMap.mp hab
  cases hr : c.table.lookupRole r with
  | none => simp [hr] at hbind
  | some ra =>
    cases hs : c.table.lookupRole s with
    | none => simp [hr, hs] at hbind
    | some rb =>
      simp only [hr, hs] at hbind
      cases hbind
      exact ⟨Table.lt_of_getElem? (Table.lookupRole_spec hr),
             Table.lt_of_getElem? (Table.lookupRole_spec hs)⟩

theorem satConfig_selfLabels_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {s : Nat} {pos : Bool} {lbl : Nat}
    (h : (pos, lbl) ∈ ((SatConfig.build c c.index).selfLabels.getD s #[]).toList) :
    ∀ x, holdsOriented i (c.role s) x x →
      if pos then holds i x (c.concept lbl) else ¬ holds i x (c.concept lbl) := by
  unfold SatConfig.build at h
  dsimp only at h
  let P (m : Array (Array (Bool × Nat))) : Prop :=
    ∀ s pos lbl, (pos, lbl) ∈ (m.getD s #[]).toList →
      ∀ x, holdsOriented i (c.role s) x x →
        if pos then holds i x (c.concept lbl) else ¬ holds i x (c.concept lbl)
  have hall : P (c.table.concepts.foldl (init := Array.replicate c.table.roles.size #[]) fun acc label =>
      match label with
      | .self r positive =>
        match c.table.lookupRole r, c.table.lookup label with
        | some id, some j => acc.modify id (·.push (positive, j))
        | _, _ => acc
      | _ => acc) := by
    apply foldl_array_inv (P := P)
    · intro s pos lbl h0
      by_cases hs : s < c.table.roles.size <;> simp [Array.getD_eq_getD_getElem?, hs] at h0
    · intro m hm cpt _
      cases cpt with
      | self r positive =>
        cases hr : c.table.lookupRole r with
        | none => simp only [hr]; exact hm
        | some id =>
          cases hl : c.table.lookup (.self r positive) with
          | none => simp only [hr]; exact hm
          | some idx =>
            simp only [hr]
            intro s pos lbl hmem x hx
            rcases (mem_getD_modify_push m id s (positive, idx) (pos, lbl)).mp hmem with h0 | ⟨rfl, heq, _⟩
            · exact hm s pos lbl h0 x hx
            · cases heq
              rw [c.role_eq_of_getElem? (Table.lookupRole_spec hr)] at hx
              rw [c.concept_eq_of_getElem? (Table.lookup_spec hl)]
              cases positive <;> simpa [holds] using hx
      | _ => exact hm
  exact hall s pos lbl h

/-! ### 4. Soundness of `PathConsequences.build` (role-chain path automaton) -/

structure PathSpec (paths : PathConsequences) (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) where
  rel : Nat → i.Object → i.Object → Prop
  queryPred : Nat → i.Object → Prop
  seeds_sound : ∀ seed q query, (q, query) ∈ (paths.seeds.getD seed #[]).toList →
    ∀ x, holds i x (c.concept seed) → ∃ y, rel q x y ∧ queryPred query y
  reverseStep_sound : ∀ r after before, before ∈ (paths.reverseStep.getD (r, after) #[]).toList →
    ∀ x y z, holdsOriented i (c.role r) x y → rel after y z → rel before x z
  conclusions_sound : ∀ q query label, label ∈ (paths.conclusions.getD (q, query) #[]).toList →
    ∀ x y, rel q x y → queryPred query y → holds i x (c.concept label)

theorem list_mapM_lookupRole_spec {t : Table} {bs : List Sabrina.ALC.OrientedRole} {ws : List Nat}
    (h : bs.mapM (fun role => t.lookupRole role) = some ws) :
    ws.length = bs.length ∧
    (∀ r ∈ ws, r < t.roles.size) ∧
    ws.map (fun r => t.roles.getD r ("", false)) = bs := by
  induction bs generalizing ws with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ hm => by simp at hm, rfl⟩
  | cons b tl ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hl : t.lookupRole b with
    | none => simp [hl] at h
    | some r =>
      rw [hl] at h
      simp only [Option.bind_some] at h
      cases hm : tl.mapM (fun role => t.lookupRole role) with
      | none => simp [hm] at h
      | some ws' =>
        rw [hm] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hlt, hmap⟩ := ih hm
        have hspec := Table.lookupRole_spec hl
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | htl
          · exact Table.lt_of_getElem? hspec
          · exact hlt r' htl
        · rw [List.map_cons, hmap]
          simp [Array.getD_eq_getD_getElem?, hspec]

theorem holdsOriented_index_inverse (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {ρ : Nat} (hρ : ρ < c.table.roles.size) (x y : i.Object) :
    holdsOriented i (c.role (c.index.inverse.getD ρ ρ)) x y ↔ holdsOriented i (c.role ρ) y x := by
  have h := (c.index_inverse_sound hρ).2
  rw [h]
  rcases c.role ρ with ⟨_, _ | _⟩ <;> exact Iff.rfl

theorem objPath_converse_word (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {word : List Nat} (hlt : ∀ r ∈ word, r < c.table.roles.size)
    {x y : i.Object} :
    objPath i ((word.reverse.map fun role => c.index.inverse.getD role role).map c.role) x y →
    objPath i (word.map c.role) y x := by
  have hmap : (word.reverse.map fun role => c.index.inverse.getD role role).map c.role =
      RoleChains.TransitivePaths.flipWord (word.map c.role) := by
    unfold RoleChains.TransitivePaths.flipWord
    rw [List.map_reverse, List.map_reverse, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r hr
    exact (c.index_inverse_sound (hlt r hr)).2
  rw [hmap]
  exact (objPath_flip_iff i (word.map c.role) y x).mp

theorem pathConsequences_buildLegacy_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) :
    Nonempty (PathSpec (PathConsequences.buildLegacy c c.index) c i) := by
  unfold PathConsequences.buildLegacy
  dsimp only
  by_cases hempty : p.chains.isEmpty = true
  · simp only [hempty, ↓reduceIte, Id.run_pure]
    exact ⟨{
      rel := fun _ _ _ => False
      queryPred := fun _ _ => False
      seeds_sound := fun _ _ _ h => by simp at h
      reverseStep_sound := fun _ _ _ h => by simp at h
      conclusions_sound := fun _ _ _ h => by simp at h
    }⟩
  · have hne : p.chains.isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    let t := c.table
    let ix := c.index
    let qPred (query : Nat) (y : i.Object) : Prop :=
      if query < t.nodes.size then holds i y (c.concept query)
      else holds i y (c.concept (query - t.nodes.size))
    -- 1. Invariants for existentials & universals tables
    let Pexu (s : Std.HashMap Nat (Array (Nat × Nat)) × Std.HashMap Nat (Array (Nat × Nat))) : Prop :=
      (∀ r f lbl, (f, lbl) ∈ (s.1.getD r #[]).toList →
        f < t.nodes.size ∧
        (∀ x y, holdsOriented i (c.role r) x y → holds i y (c.concept f) → holds i x (c.concept lbl))) ∧
      (∀ r lbl f, (lbl, f) ∈ (s.2.getD r #[]).toList →
        r < t.roles.size ∧ lbl < t.nodes.size ∧
        (∀ x y, holdsOriented i (c.role r) x y → holds i x (c.concept lbl) → holds i y (c.concept f)))
    -- 2. Invariant for subRoles table
    let Psub (subRoles : Array (Array Nat)) : Prop :=
      ∀ letter a, a ∈ (subRoles.getD letter #[]).toList →
        ∀ x y, holdsOriented i (c.role a) x y → holdsOriented i (c.role letter) x y
    -- 3. Invariant for (out, next) across chain loop
    let Pout (st : PathConsequences × Nat) : Prop :=
      ∃ rel : Nat → i.Object → i.Object → Prop,
        (∀ q, st.2 ≤ q → ∀ x y, ¬ rel q x y) ∧
        (∀ seed q query, (q, query) ∈ (st.1.seeds.getD seed #[]).toList →
          q < st.2 ∧ (∀ x, holds i x (c.concept seed) → ∃ y, rel q x y ∧ qPred query y)) ∧
        (∀ r after before, before ∈ (st.1.reverseStep.getD (r, after) #[]).toList →
          before < st.2 ∧ after < st.2 ∧
          (∀ x y z, holdsOriented i (c.role r) x y → rel after y z → rel before x z)) ∧
        (∀ q query lbl, lbl ∈ (st.1.conclusions.getD (q, query) #[]).toList →
          q < st.2 ∧ (∀ x y, rel q x y → qPred query y → holds i x (c.concept lbl)))
    apply id_bind_inv Pexu (fun res => Nonempty (PathSpec res c i))
    · -- Loop 1: existentials & universals
      apply forIn_range_inv (P := Pexu)
      · exact ⟨fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
      · intro k _ hklt s ⟨hex, huniv⟩
        have hok := c.wf.nodes k hklt
        unfold Table.NodeOK at hok
        cases hnk : t.nodes[k]? with
        | none => rw [hnk] at hok; exact absurd hok id
        | some nd =>
          cases hck : t.concepts[k]? with
          | none => rw [hnk, hck] at hok; exact absurd hok id
          | some cpt =>
            have hbang : c.table.nodes[k]! = nd := by
              rw [getElem!_pos c.table.nodes k hklt]
              exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hklt]; exact hnk)
            rw [hnk, hck] at hok
            rw [hbang]
            cases nd with
            | some r f =>
              simp only [Id.run_pure]
              obtain ⟨hf, rr, cf, hrr, hcf, rfl⟩ := hok
              refine ⟨?_, huniv⟩
              intro r' f' lbl' hmem
              rcases (mem_alter_push s.1 r r' (f, k) (f', lbl')).mp hmem with h0 | ⟨rfl, heq⟩
              · exact hex r' f' lbl' h0
              · cases heq
                refine ⟨Nat.lt_trans hf hklt, fun x y hxy hfy => ?_⟩
                rw [c.role_eq_of_getElem? hrr] at hxy
                rw [c.concept_eq_of_getElem? hcf] at hfy
                rw [c.concept_eq_of_getElem? hck]
                exact ⟨y, hxy, hfy⟩
            | min n r f =>
              cases n with
              | zero => simp only [Id.run_pure]; exact ⟨hex, huniv⟩
              | succ m =>
                cases m with
                | zero =>
                  simp only [Id.run_pure]
                  obtain ⟨hf, rr, cf, hrr, hcf, rfl⟩ := hok
                  refine ⟨?_, huniv⟩
                  intro r' f' lbl' hmem
                  rcases (mem_alter_push s.1 r r' (f, k) (f', lbl')).mp hmem with h0 | ⟨rfl, heq⟩
                  · exact hex r' f' lbl' h0
                  · cases heq
                    refine ⟨Nat.lt_trans hf hklt, fun x y hxy hfy => ?_⟩
                    rw [c.role_eq_of_getElem? hrr] at hxy
                    rw [c.concept_eq_of_getElem? hcf] at hfy
                    rw [c.concept_eq_of_getElem? hck]
                    exact ⟨[y], rfl, by simp, by simp [hxy, hfy]⟩
                | succ _ => simp only [Id.run_pure]; exact ⟨hex, huniv⟩
            | all r f =>
              simp only [Id.run_pure]
              obtain ⟨_, rr, cf, hrr, hcf, rfl⟩ := hok
              refine ⟨hex, ?_⟩
              intro r' lbl' f' hmem
              rcases (mem_alter_push s.2 r r' (k, f) (lbl', f')).mp hmem with h0 | ⟨rfl, heq⟩
              · exact huniv r' lbl' f' h0
              · cases heq
                refine ⟨Table.lt_of_getElem? hrr, hklt, fun x y hxy hkx => ?_⟩
                rw [c.role_eq_of_getElem? hrr] at hxy
                rw [c.concept_eq_of_getElem? hck] at hkx
                rw [c.concept_eq_of_getElem? hcf]
                exact hkx y hxy
            | _ => simp only [Id.run_pure]; exact ⟨hex, huniv⟩
    · intro ⟨existentials, universals⟩ ⟨hex, huniv⟩
      dsimp only
      apply id_bind_inv Psub (fun res => Nonempty (PathSpec res c i))
      · -- Loop 2: subRoles
        apply forIn_range_inv (P := Psub)
        · intro letter a hmem
          have : (Array.replicate t.roles.size (#[] : Array Nat)).getD letter #[] = #[] := by
            by_cases hlt : letter < t.roles.size <;> simp [Array.getD_eq_getD_getElem?, hlt]
          rw [this] at hmem; simp at hmem
        · intro r _ _ subRoles hsub
          apply forIn_array_inv (P := Psub) hsub
          intro s hs acc hacc
          simp only [Id.run_pure]
          intro letter a hmem x y hxy
          rcases (mem_getD_modify_push acc s letter r a).mp hmem with h0 | ⟨rfl, rfl, _⟩
          · exact hacc letter a h0 x y hxy
          · exact c.index_superRoles_sound i hm hs x y hxy
      · intro subRoles hsub
        apply id_bind_inv Pout (fun res => Nonempty (PathSpec res c i))
        · -- Loop 3: p.chains
          apply forIn_list_inv (P := Pout)
          · exact ⟨fun _ _ _ => False,
              fun _ _ _ _ h => h,
              fun s _ _ h => by
                by_cases hs : s < c.table.nodes.size <;>
                  simp [Array.getD_eq_getD_getElem?, hs] at h,
              fun _ _ _ h => by simp at h,
              fun _ _ _ h => by simp at h⟩
          · intro chain hchainMem st hst
            cases hhead : t.lookupRole (chain.head, false) with
            | none => simp only [Id.run_pure]; exact hst
            | some head =>
              cases hword : chain.body.mapM (fun role => t.lookupRole role) with
              | none => simp only [Id.run_pure]; exact hst
              | some word =>
                by_cases hlen : word.length < 2
                · simp only [hlen, ↓reduceIte, Id.run_pure]; exact hst
                · simp only [hlen, ↓reduceIte]
                  have hheadSpec := Table.lookupRole_spec hhead
                  have hheadLt : head < t.roles.size := Table.lt_of_getElem? hheadSpec
                  obtain ⟨hwLenEq, hwLt, hwMap⟩ := list_mapM_lookupRole_spec hword
                  have hhw1 : ∀ x y, objPath i (word.map c.role) x y → holdsOriented i (c.role head) x y := by
                    intro x y hpath
                    have hmapEq : word.map c.role = chain.body := hwMap
                    rw [hmapEq] at hpath
                    have := hm.chains chain hchainMem x y hpath
                    rw [c.role_eq_of_getElem? hheadSpec]
                    exact this
                  let inverse := ix.inverse.getD head head
                  let converse := word.reverse.map fun role => ix.inverse.getD role role
                  have hhw2 : ∀ x y, objPath i (converse.map c.role) x y → holdsOriented i (c.role inverse) x y := by
                    intro x y hpath
                    have hp := objPath_converse_word c i hwLt hpath
                    have hh := hhw1 y x hp
                    exact (holdsOriented_index_inverse c i hheadLt x y).mpr hh
                  -- Loop over the 2 orientations [(head, word), (inverse, converse)]
                  apply forIn_list_inv (P := Pout) hst
                  intro pair hpairMem ⟨out0, next0⟩ ⟨rel0, hfresh0, hseeds0, hrev0, hconcl0⟩
                  have horient : pair.2.length ≥ 2 ∧
                      (∀ x y, objPath i (pair.2.map c.role) x y → holdsOriented i (c.role pair.1) x y) := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpairMem
                    rcases hpairMem with rfl | rfl
                    · dsimp only; exact ⟨by omega, hhw1⟩
                    · dsimp only; exact ⟨by simp only [List.length_map, List.length_reverse]; omega, hhw2⟩
                  obtain ⟨hwge2, hpairChain⟩ := horient
                  -- Collect targets & checked
                  let PtgtArr (tgts : Array (Nat × Nat × Nat)) : Prop :=
                    ∀ seed query lbl, (seed, query, lbl) ∈ tgts.toList →
                      (∀ x, holds i x (c.concept seed) → qPred query x) ∧
                      (∀ x y, holdsOriented i (c.role pair.1) x y → qPred query y → holds i x (c.concept lbl))
                  let Ptgt (tc : Array (Nat × Nat × Nat) × Array Nat) : Prop := PtgtArr tc.1
                  refine id_bind_inv Ptgt (stepInv Pout) ?_ ?_
                  · -- Build targets
                    apply forIn_array_inv (P := Ptgt)
                    · intro _ _ _ h; simp at h
                    · intro r hr tc htc
                      refine id_bind_inv PtgtArr (stepInv Ptgt) ?_ ?_
                      · apply forIn_array_inv (P := PtgtArr) htc
                        intro fl hfl acc hacc
                        simp only [Id.run_pure]
                        intro seed query lbl hmem
                        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
                        rcases hmem with h0 | heq
                        · exact hacc seed query lbl h0
                        · cases heq
                          obtain ⟨hflt, hflS⟩ := hex r fl.1 fl.2 hfl
                          refine ⟨fun x hx => by simp [qPred, hflt, hx], fun x y hxy hy => ?_⟩
                          simp only [qPred, hflt, ↓reduceIte] at hy
                          exact hflS x y (c.index_superRoles_sound i hm hr x y hxy) hy
                      · intro tc1 htc1
                        refine id_bind_inv PtgtArr (stepInv Ptgt) ?_ ?_
                        · apply forIn_array_inv (P := PtgtArr) htc1
                          intro lf hlf acc hacc
                          simp only [Id.run_pure]
                          intro seed query lbl hmem
                          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
                          rcases hmem with h0 | heq
                          · exact hacc seed query lbl h0
                          · cases heq
                            obtain ⟨hrevLt, hlblLt, hlfS⟩ := huniv (ix.inverse.getD r r) lf.1 lf.2 hlf
                            have hrlt : r < t.roles.size := by
                              apply Classical.byContradiction; intro hnot
                              have hge : t.roles.size ≤ r := Nat.le_of_not_lt hnot
                              have hisz : ix.inverse.size = t.roles.size := by simp [ix, t, CoreTBox.index]
                              have hinv : ix.inverse.getD r r = r := by
                                simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hisz ▸ hge)]
                              omega
                            have hnge : ¬ (c.table.nodes.size + lf.1 < c.table.nodes.size) := by omega
                            refine ⟨fun x hx => ?_, fun x y hxy hy => ?_⟩
                            · simp only [qPred, t, hnge, ↓reduceIte, Nat.add_sub_cancel_left]; exact hx
                            · simp only [qPred, t, hnge, ↓reduceIte, Nat.add_sub_cancel_left] at hy
                              have hrxy := c.index_superRoles_sound i hm hr x y hxy
                              have hrev_yx := (holdsOriented_index_inverse c i hrlt y x).mpr hrxy
                              exact hlfS y x hrev_yx hy
                        · intro tc2 htc2
                          by_cases huc : universals.contains r = true <;> simp [huc, Id.run_pure, Ptgt, htc2]
                  · intro ⟨targets, checked⟩ htgt
                    dsimp only
                    by_cases hskip : (targets.isEmpty && checked.isEmpty) = true
                    · simp only [hskip, ↓reduceIte, Id.run_pure]
                      exact ⟨rel0, hfresh0, hseeds0, hrev0, hconcl0⟩
                    · have hskipf : (targets.isEmpty && checked.isEmpty) = false := Bool.eq_false_iff.mpr hskip
                      simp only [hskipf, Bool.false_eq_true, ↓reduceIte]
                      -- Define the extended relation rel1 on [next0, endState]
                      let h := pair.1
                      let w := pair.2
                      let endState := next0 + w.length
                      let rel1 : Nat → i.Object → i.Object → Prop := fun q x y =>
                        if q < next0 then rel0 q x y
                        else if q > endState then False
                        else if w == [h, h] then
                          if q == endState then x = y ∨ holdsOriented i (c.role h) x y
                          else holdsOriented i (c.role h) x y
                        else objPath i ((w.drop (q - next0)).map c.role) x y
                      -- Key properties of rel1:
                      have hrel1_old : ∀ q, q < next0 → ∀ x y, rel1 q x y ↔ rel0 q x y := by
                        intro q hq x y; simp [rel1, hq]
                      have hrel1_fresh : ∀ q, endState + 1 ≤ q → ∀ x y, ¬ rel1 q x y := by
                        intro q hq x y
                        have h1 : ¬ q < next0 := by omega
                        have h2 : q > endState := by omega
                        simp only [rel1, h1, h2, ↓reduceIte]; exact id
                      have hrel1_end_refl : ∀ x, rel1 endState x x := by
                        intro x
                        have h1 : ¬ endState < next0 := by omega
                        have h2 : ¬ endState > endState := by omega
                        simp only [rel1, h1, h2, ↓reduceIte]
                        by_cases htr : (w == [h, h]) = true
                        · simp [htr]
                        · have htrf : (w == [h, h]) = false := Bool.eq_false_iff.mpr htr
                          simp only [htrf, Bool.false_eq_true, ↓reduceIte]
                          have hsub : endState - next0 = w.length := by omega
                          rw [hsub, List.drop_length]; rfl
                      have hrel1_start : ∀ x y, rel1 next0 x y → holdsOriented i (c.role h) x y := by
                        intro x y hr
                        have h1 : ¬ next0 < next0 := by omega
                        have h2 : ¬ next0 > endState := by omega
                        simp only [rel1, h1, h2, ↓reduceIte] at hr
                        by_cases htr : (w == [h, h]) = true
                        · simp only [htr, ↓reduceIte] at hr
                          have hne : (next0 == endState) = false := by
                            apply beq_false_of_ne; dsimp only [endState, w]; omega
                          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hr
                          exact hr
                        · have htrf : (w == [h, h]) = false := Bool.eq_false_iff.mpr htr
                          simp only [htrf, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, List.drop_zero] at hr
                          exact hpairChain x y hr
                      have htrans_h : w == [h, h] → ∀ x y z,
                          holdsOriented i (c.role h) x y → holdsOriented i (c.role h) y z →
                          holdsOriented i (c.role h) x z := by
                        intro htr x y z hxy hyz
                        have hweq : pair.2 = [h, h] := beq_iff_eq.mp htr
                        apply hpairChain x z
                        rw [hweq]; exact ⟨y, hxy, z, hyz, rfl⟩
                      -- Verify every step in `steps` is sound under rel1
                      let baseSteps := w.zipIdx.map fun (letter, idx) => (letter, next0 + idx, next0 + idx + 1)
                      let steps := if w == [h, h] then (h, endState, endState) :: baseSteps else baseSteps
                      have hsteps_sound : ∀ letter before after, (letter, before, after) ∈ steps →
                          before < endState + 1 ∧ after < endState + 1 ∧
                          (∀ x y z, holdsOriented i (c.role letter) x y → rel1 after y z → rel1 before x z) := by
                        intro letter before after hmem
                        have hcase : (w == [h, h] ∧ letter = h ∧ before = endState ∧ after = endState) ∨
                            (letter, before, after) ∈ baseSteps := by
                          dsimp only [steps] at hmem
                          by_cases htr : (w == [h, h]) = true
                          · simp only [htr, ↓reduceIte, List.mem_cons] at hmem
                            rcases hmem with heq | htl
                            · cases heq; exact .inl ⟨htr, rfl, rfl, rfl⟩
                            · exact .inr htl
                          · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hmem
                            exact .inr hmem
                        rcases hcase with ⟨htr, rfl, rfl, rfl⟩ | hbase
                        · refine ⟨by omega, by omega, fun x y z hxy hyz => ?_⟩
                          have h1 : ¬ endState < next0 := by omega
                          have h2 : ¬ endState > endState := by omega
                          simp only [rel1, h1, h2, htr, beq_self_eq_true, ↓reduceIte] at hyz ⊢
                          rcases hyz with rfl | hyz'
                          · exact .inr hxy
                          · exact .inr (htrans_h htr x y z hxy hyz')
                        · obtain ⟨⟨lt', idx⟩, hzip, heq⟩ := List.mem_map.mp hbase
                          cases heq
                          have hzip' := List.mem_zipIdx hzip
                          have hltIdx : idx < w.length := by omega
                          have hget : w[idx]? = some letter := by
                            rw [List.getElem?_eq_getElem hltIdx]
                            simpa using congrArg some hzip'.2.2.symm
                          refine ⟨by omega, by omega, fun x y z hxy hyz => ?_⟩
                          have hb1 : ¬ (next0 + idx < next0) := by omega
                          have hb2 : ¬ (next0 + idx > endState) := by omega
                          have ha1 : ¬ (next0 + idx + 1 < next0) := by omega
                          have ha2 : ¬ (next0 + idx + 1 > endState) := by omega
                          simp only [rel1, hb1, hb2, ha1, ha2, ↓reduceIte] at hyz ⊢
                          by_cases htr : (w == [h, h]) = true
                          · have hweq : w = [h, h] := beq_iff_eq.mp htr
                            have hltEq : letter = h := by
                              rw [hweq] at hget
                              cases idx with
                              | zero => exact (Option.some.inj (by simpa using hget)).symm
                              | succ m =>
                                cases m with
                                | zero => exact (Option.some.inj (by simpa using hget)).symm
                                | succ _ => simp at hget
                            subst hltEq
                            have hbne : (next0 + idx == endState) = false := by
                              apply beq_false_of_ne; omega
                            simp only [htr, hbne, Bool.false_eq_true, ↓reduceIte] at hyz ⊢
                            by_cases hae : (next0 + idx + 1 == endState) = true
                            · simp only [hae, ↓reduceIte] at hyz
                              rcases hyz with rfl | hyz'
                              · exact hxy
                              · exact htrans_h htr x y z hxy hyz'
                            · simp only [hae, Bool.false_eq_true, ↓reduceIte] at hyz
                              exact htrans_h htr x y z hxy hyz
                          · have htrf : (w == [h, h]) = false := Bool.eq_false_iff.mpr htr
                            simp only [htrf, Bool.false_eq_true, ↓reduceIte] at hyz ⊢
                            have hsub1 : next0 + idx - next0 = idx := by omega
                            have hsub2 : next0 + idx + 1 - next0 = idx + 1 := by omega
                            rw [hsub1]
                            rw [hsub2] at hyz
                            have hdrop : w.drop idx = letter :: w.drop (idx + 1) := by
                              rw [List.drop_eq_getElem_cons hltIdx]
                              have : w[idx] = letter := Option.some.inj (by rw [← List.getElem?_eq_getElem hltIdx]; exact hget)
                              rw [this]
                            rw [hdrop, List.map_cons]
                            exact ⟨y, hxy, hyz⟩
                      -- Invariant for out across the 3 inner loops (steps, checked, targets)
                      let Pcur (o : PathConsequences) : Prop :=
                        (∀ seed q query, (q, query) ∈ (o.seeds.getD seed #[]).toList →
                          q < endState + 1 ∧ (∀ x, holds i x (c.concept seed) → ∃ y, rel1 q x y ∧ qPred query y)) ∧
                        (∀ r after before, before ∈ (o.reverseStep.getD (r, after) #[]).toList →
                          before < endState + 1 ∧ after < endState + 1 ∧
                          (∀ x y z, holdsOriented i (c.role r) x y → rel1 after y z → rel1 before x z)) ∧
                        (∀ q query lbl, lbl ∈ (o.conclusions.getD (q, query) #[]).toList →
                          q < endState + 1 ∧ (∀ x y, rel1 q x y → qPred query y → holds i x (c.concept lbl)))
                      have hcur0 : Pcur out0 := by
                        refine ⟨?_, ?_, ?_⟩
                        · intro seed q query hmem
                          obtain ⟨hqlt, hqS⟩ := hseeds0 seed q query hmem
                          refine ⟨by omega, fun x hx => ?_⟩
                          obtain ⟨y, hry, hqy⟩ := hqS x hx
                          exact ⟨y, (hrel1_old q hqlt x y).mpr hry, hqy⟩
                        · intro r after before hmem
                          obtain ⟨hblt, halt, hstepS⟩ := hrev0 r after before hmem
                          refine ⟨by omega, by omega, fun x y z hxy hyz => ?_⟩
                          exact (hrel1_old before hblt x z).mpr
                            (hstepS x y z hxy ((hrel1_old after halt y z).mp hyz))
                        · intro q query lbl hmem
                          obtain ⟨hqlt, hqC⟩ := hconcl0 q query lbl hmem
                          refine ⟨by omega, fun x y hxy hy => ?_⟩
                          exact hqC x y ((hrel1_old q hqlt x y).mp hxy) hy
                      -- Reusable proof of the 3 inner loops for any valid stepsList
                      have hrun3 : ∀ (stepsList : List (Nat × Nat × Nat)),
                          (∀ letter before after, (letter, before, after) ∈ stepsList →
                            before < endState + 1 ∧ after < endState + 1 ∧
                            (∀ x y z, holdsOriented i (c.role letter) x y → rel1 after y z → rel1 before x z)) →
                          stepInv Pout (do
                            let __s_1 ← ForIn.forIn (m := Id) stepsList out0 fun (x : Nat × Nat × Nat) __s_1 => do
                              let __s ← ForIn.forIn (m := Id) (subRoles.getD x.1 #[]) __s_1 fun a __s_2 =>
                                if (!checked.isEmpty) = true then
                                  pure (ForInStep.yield { __s_2 with
                                    nextStep := __s_2.nextStep.insert (a, x.2.1) ((__s_2.nextStep.getD (a, x.2.1) #[]).push x.2.2)
                                    continues := __s_2.continues.insert x.2.1
                                    reverseStep := __s_2.reverseStep.alter (a, x.2.2) fun old => some ((old.getD #[]).push x.2.1) })
                                else
                                  pure (ForInStep.yield { __s_2 with
                                    reverseStep := __s_2.reverseStep.alter (a, x.2.2) fun old => some ((old.getD #[]).push x.2.1) })
                              pure (ForInStep.yield __s)
                            let __s_2 ← ForIn.forIn (m := Id) checked __s_1 fun r __s =>
                              pure (ForInStep.yield { __s with
                                initial := __s.initial.alter r fun old => some ((old.getD #[]).push next0)
                                accepting := __s.accepting.insert endState })
                            let __s ← ForIn.forIn (m := Id) targets __s_2 fun (x : Nat × Nat × Nat) __s =>
                              pure (ForInStep.yield { __s with
                                seeds := __s.seeds.modify x.1 (·.push (endState, x.2.1))
                                conclusions := __s.conclusions.alter (next0, x.2.1) fun old => some ((old.getD #[]).push x.2.2) })
                            pure (ForInStep.yield (__s, endState + 1))).run := by
                        intro stepsList hstepsL
                        refine id_bind_inv Pcur (stepInv Pout) ?_ ?_
                        · apply forIn_list_inv (P := Pcur) hcur0
                          intro stp hstp o ho
                          refine id_bind_inv Pcur (stepInv Pcur) ?_ ?_
                          · apply forIn_array_inv (P := Pcur) ho
                            intro a ha o' ⟨hs', hr', hc'⟩
                            have hrevUpd : ∀ r after before,
                                before ∈ ((o'.reverseStep.alter (a, stp.2.2)
                                  (fun old => some ((old.getD #[]).push stp.2.1))).getD (r, after) #[]).toList →
                                before < endState + 1 ∧ after < endState + 1 ∧
                                (∀ x y z, holdsOriented i (c.role r) x y → rel1 after y z → rel1 before x z) := by
                              intro r after before hmem
                              rcases (mem_alter_push o'.reverseStep (a, stp.2.2) (r, after) stp.2.1 before).mp hmem with h0 | ⟨heqk, rfl⟩
                              · exact hr' r after before h0
                              · cases heqk
                                obtain ⟨hblt, halt, hsS⟩ := hstepsL stp.1 stp.2.1 stp.2.2 hstp
                                refine ⟨hblt, halt, fun x y z hxy hyz => ?_⟩
                                exact hsS x y z (hsub stp.1 a ha x y hxy) hyz
                            by_cases hchk : checked.isEmpty = true
                            · simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
                              exact ⟨hs', hrevUpd, hc'⟩
                            · have hchkf : checked.isEmpty = false := Bool.eq_false_iff.mpr hchk
                              simp only [hchkf, Bool.not_false, ↓reduceIte, Id.run_pure]
                              exact ⟨hs', hrevUpd, hc'⟩
                          · intro o' ho'; simp only [Id.run_pure]; exact ho'
                        · intro o1 ho1
                          refine id_bind_inv Pcur (stepInv Pout) ?_ ?_
                          · apply forIn_array_inv (P := Pcur) ho1
                            intro _ _ o' ho'
                            simp only [Id.run_pure]; exact ho'
                          · intro o2 ho2
                            refine id_bind_inv Pcur (stepInv Pout) ?_ ?_
                            · apply forIn_array_inv (P := Pcur) ho2
                              intro tgt htgtMem o' ⟨hs', hr', hc'⟩
                              simp only [Id.run_pure]
                              obtain ⟨hseedQ, hconclQ⟩ := htgt tgt.1 tgt.2.1 tgt.2.2 htgtMem
                              refine ⟨?_, hr', ?_⟩
                              · intro seed q query hmem
                                rcases (mem_getD_modify_push o'.seeds tgt.1 seed (endState, tgt.2.1) (q, query)).mp hmem with h0 | ⟨rfl, heq, _⟩
                                · exact hs' seed q query h0
                                · cases heq
                                  exact ⟨by omega, fun x hx => ⟨x, hrel1_end_refl x, hseedQ x hx⟩⟩
                              · intro q query lbl hmem
                                rcases (mem_alter_push o'.conclusions (next0, tgt.2.1) (q, query) tgt.2.2 lbl).mp hmem with h0 | ⟨heqk, rfl⟩
                                · exact hc' q query lbl h0
                                · cases heqk
                                  exact ⟨by omega, fun x y hxy hy => hconclQ x y (hrel1_start x y hxy) hy⟩
                            · intro o3 ⟨hs3, hr3, hc3⟩
                              simp only [Id.run_pure]
                              exact ⟨rel1, hrel1_fresh, hs3, hr3, hc3⟩
                      by_cases htr : (pair.2 == [pair.1, pair.1]) = true
                      · simp only [htr, ↓reduceIte]
                        apply hrun3 ((h, endState, endState) :: baseSteps)
                        intro letter before after hmem
                        exact hsteps_sound letter before after (by simp [steps, h, w, htr, hmem])
                      · have htrf : (pair.2 == [pair.1, pair.1]) = false := Bool.eq_false_iff.mpr htr
                        simp only [htrf, Bool.false_eq_true, ↓reduceIte]
                        apply hrun3 baseSteps
                        intro letter before after hmem
                        exact hsteps_sound letter before after (by simp [steps, h, w, htrf, hmem])
        · intro ⟨outFinal, _⟩ ⟨rel, _, hseeds, hrev, hconcl⟩
          split
          · simp only [Id.run_pure]
            exact ⟨{
              rel := rel
              queryPred := qPred
              seeds_sound := fun _ _ _ hmem => by simp at hmem
              reverseStep_sound := fun r after before hmem => (hrev r after before hmem).2.2
              conclusions_sound := fun q query lbl hmem => (hconcl q query lbl hmem).2
            }⟩
          · simp only [Id.run_pure]
            exact ⟨{
              rel := rel
              queryPred := qPred
              seeds_sound := fun seed q query hmem => (hseeds seed q query hmem).2
              reverseStep_sound := fun r after before hmem => (hrev r after before hmem).2.2
              conclusions_sound := fun q query lbl hmem => (hconcl q query lbl hmem).2
            }⟩

theorem pathConsequences_buildFromAuto_sound (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) (hm : p.Models i) {auto : RoleAuto}
    (hcert : RoleAutoCert c auto) (hsound : RoleAutoSound c auto) :
    Nonempty (PathSpec (PathConsequences.buildFromAuto c c.index auto) c i) := by
  unfold PathConsequences.buildFromAuto
  dsimp only
  let t := c.table
  let ix := c.index
  let rel : Nat → i.Object → i.Object → Prop := fun q x y =>
    ∃ w, AutoWord auto q w ∧ objPath i (w.map c.role) x y
  let qPred (query : Nat) (y : i.Object) : Prop :=
    if query < t.nodes.size then holds i y (c.concept query)
    else holds i y (c.concept (query - t.nodes.size))
  let Pex (ex : Std.HashMap Nat (Array (Nat × Nat))) : Prop :=
    ∀ r f lbl, (f, lbl) ∈ (ex.getD r #[]).toList →
      r < t.roles.size ∧ f < t.nodes.size ∧
      (∀ x y, holdsOriented i (c.role r) x y → holds i y (c.concept f) → holds i x (c.concept lbl))
  let Puniv (un : Std.HashMap Nat (Array (Nat × Nat))) : Prop :=
    ∀ r u f, (u, f) ∈ (un.getD r #[]).toList →
      r < t.roles.size ∧ u < t.nodes.size ∧
      (∀ x y, holdsOriented i (c.role r) x y → holds i y (c.concept u) → holds i x (c.concept f))
  let Pout (s : PathConsequences × Std.HashSet Nat) : Prop :=
    (∀ seed q query, (q, query) ∈ (s.1.seeds.getD seed #[]).toList →
      ∀ x, holds i x (c.concept seed) → ∃ y, rel q x y ∧ qPred query y) ∧
    (∀ a after before, before ∈ (s.1.reverseStep.getD (a, after) #[]).toList →
      ∀ x y z, holdsOriented i (c.role a) x y → rel after y z → rel before x z) ∧
    (∀ q query lbl, lbl ∈ (s.1.conclusions.getD (q, query) #[]).toList →
      ∀ x y, rel q x y → qPred query y → holds i x (c.concept lbl))
  let Pout1 (o : PathConsequences) : Prop := Pout (o, {})
  apply id_bind_inv Pex (fun res => Nonempty (PathSpec res c i))
  · -- Loop 1: existentials from witnessedRestrictions
    apply forIn_range_inv (P := Pex)
    · intro r f lbl h; simp at h
    · intro f0 _ _ ex0 hex0
      refine id_bind_inv Pex (stepInv Pex) ?_ (fun acc hacc => by simp only [Id.run_pure]; exact hacc)
      apply forIn_hashMap_inv (P := Pex) hex0
      intro kv _ ex hex
      by_cases hcond : (decide (kv.1 < c.table.roles.size) && (chainRoles c c.index).contains kv.1) = true
      · simp only [hcond, ↓reduceIte]
        have hrLt : kv.1 < c.table.roles.size :=
          decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hcond).1
        refine id_bind_inv Pex (stepInv Pex) ?_ (fun acc hacc => by simp only [Id.run_pure]; exact hacc)
        apply forIn_array_inv (P := Pex) hex
        intro idx _ acc hacc
        by_cases hidx : idx < c.table.nodes.size
        · simp only [hidx, ↓reduceIte]
          have hok := c.wf.nodes idx hidx
          unfold Table.NodeOK at hok
          have hgetN : c.table.nodes[idx]? = some c.table.nodes[idx] := Array.getElem?_eq_getElem hidx
          have hbang : c.table.nodes[idx]! = c.table.nodes[idx] := getElem!_pos c.table.nodes idx hidx
          rw [hbang]
          cases hnd : c.table.nodes[idx] with
          | some r' f' =>
            by_cases heq : (r' == kv.1 && f' == f0) = true
            · simp only [heq, ↓reduceIte, Id.run_pure]
              have hrEq : r' = kv.1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp heq).1
              have hfEq : f' = f0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp heq).2
              rw [hgetN, hnd] at hok
              cases hck : c.table.concepts[idx]? with
              | none => rw [hck] at hok; exact absurd hok id
              | some cpt =>
                rw [hck] at hok
                obtain ⟨hfLt, rr, cf, hrr, hcf, rfl⟩ := hok
                intro r f lbl hmem
                rcases (mem_alter_push acc kv.1 r (f0, idx) (f, lbl)).mp hmem with h0 | ⟨rfl, heq'⟩
                · exact hacc r f lbl h0
                · cases heq'
                  rw [← hrEq] at hrLt ⊢; rw [← hfEq]
                  refine ⟨hrLt, Nat.lt_trans hfLt hidx, fun x y hxy hfy => ?_⟩
                  rw [c.role_eq_of_getElem? hrr] at hxy
                  rw [c.concept_eq_of_getElem? hcf] at hfy
                  rw [c.concept_eq_of_getElem? hck]
                  exact ⟨y, hxy, hfy⟩
            · have hne : (r' == kv.1 && f' == f0) = false := Bool.eq_false_iff.mpr heq
              simp only [hne, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc
          | min n r' f' =>
            cases n with
            | zero => simp only [Id.run_pure]; exact hacc
            | succ m =>
              cases m with
              | zero =>
                by_cases heq : (r' == kv.1 && f' == f0) = true
                · simp only [heq, ↓reduceIte, Id.run_pure]
                  have hrEq : r' = kv.1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp heq).1
                  have hfEq : f' = f0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp heq).2
                  rw [hgetN, hnd] at hok
                  cases hck : c.table.concepts[idx]? with
                  | none => rw [hck] at hok; exact absurd hok id
                  | some cpt =>
                    rw [hck] at hok
                    obtain ⟨hfLt, rr, cf, hrr, hcf, rfl⟩ := hok
                    intro r f lbl hmem
                    rcases (mem_alter_push acc kv.1 r (f0, idx) (f, lbl)).mp hmem with h0 | ⟨rfl, heq'⟩
                    · exact hacc r f lbl h0
                    · cases heq'
                      rw [← hrEq] at hrLt ⊢; rw [← hfEq]
                      refine ⟨hrLt, Nat.lt_trans hfLt hidx, fun x y hxy hfy => ?_⟩
                      rw [c.role_eq_of_getElem? hrr] at hxy
                      rw [c.concept_eq_of_getElem? hcf] at hfy
                      rw [c.concept_eq_of_getElem? hck]
                      exact ⟨[y], rfl, by simp, by simp [hxy, hfy]⟩
                · have hne : (r' == kv.1 && f' == f0) = false := Bool.eq_false_iff.mpr heq
                  simp only [hne, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc
              | succ _ => simp only [Id.run_pure]; exact hacc
          | _ => simp only [Id.run_pure]; exact hacc
        · simp only [hidx, ↓reduceIte, Id.run_pure]; exact hacc
      · have hcf : (decide (kv.1 < c.table.roles.size) && (chainRoles c c.index).contains kv.1) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hex
  · intro existentials hex
    apply id_bind_inv Puniv (fun res => Nonempty (PathSpec res c i))
    · -- Loop 2: inverse universals
      apply forIn_range_inv (P := Puniv)
      · intro r u f h; simp at h
      · intro idx _ hidx acc hacc
        have hok := c.wf.nodes idx hidx
        unfold Table.NodeOK at hok
        have hgetN : c.table.nodes[idx]? = some c.table.nodes[idx] := Array.getElem?_eq_getElem hidx
        have hbang : c.table.nodes[idx]! = c.table.nodes[idx] := getElem!_pos c.table.nodes idx hidx
        rw [hbang]
        cases hnd : c.table.nodes[idx] with
        | all rInv f =>
          by_cases hrInvLt : rInv < c.table.roles.size
          · simp only [hrInvLt, ↓reduceIte]
            by_cases hcond : (decide (c.index.inverse.getD rInv rInv < c.table.roles.size) &&
                (chainRoles c c.index).contains (c.index.inverse.getD rInv rInv)) = true
            · simp only [hcond, ↓reduceIte, Id.run_pure]
              have hrLt : c.index.inverse.getD rInv rInv < c.table.roles.size :=
                decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hcond).1
              rw [hgetN, hnd] at hok
              cases hck : c.table.concepts[idx]? with
              | none => rw [hck] at hok; exact absurd hok id
              | some cpt =>
                rw [hck] at hok
                obtain ⟨_, rr, cf, hrr, hcf, rfl⟩ := hok
                intro r u f' hmem
                rcases (mem_alter_push acc (c.index.inverse.getD rInv rInv) r (idx, f) (u, f')).mp hmem with h0 | ⟨rfl, heq'⟩
                · exact hacc r u f' h0
                · cases heq'
                  refine ⟨hrLt, hidx, fun x y hxy hyu => ?_⟩
                  have hinv := (holdsOriented_index_inverse c i hrInvLt x y).mp hxy
                  rw [c.role_eq_of_getElem? hrr] at hinv
                  rw [c.concept_eq_of_getElem? hck] at hyu
                  rw [c.concept_eq_of_getElem? hcf]
                  exact hyu x hinv
            · have hcf : (decide (c.index.inverse.getD rInv rInv < c.table.roles.size) &&
                  (chainRoles c c.index).contains (c.index.inverse.getD rInv rInv)) = false :=
                Bool.eq_false_iff.mpr hcond
              simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc
          · simp only [hrInvLt, ↓reduceIte, Id.run_pure]; exact hacc
        | _ => simp only [Id.run_pure]; exact hacc
    · intro invUniversals huniv
      apply id_bind_inv Pout (fun res => Nonempty (PathSpec res c i))
      · -- Loop 3: per-role automaton transitions, seeds, and conclusions
        apply forIn_range_inv (P := Pout)
        · exact ⟨fun s _ _ h => by
              by_cases hs : s < c.table.nodes.size <;>
                simp [Array.getD_eq_getD_getElem?, hs] at h,
            fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
        · intro r _ hrLt st hst
          by_cases hemp : ((existentials.getD r #[]).isEmpty && (invUniversals.getD r #[]).isEmpty) = true
          · simp only [hemp, ↓reduceIte, Id.run_pure]; exact hst
          · have hne : ((existentials.getD r #[]).isEmpty && (invUniversals.getD r #[]).isEmpty) = false :=
              Bool.eq_false_iff.mpr hemp
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            by_cases hq0Ge : auto.init.getD r 0 ≥ auto.numStates
            · simp only [hq0Ge, ↓reduceIte, Id.run_pure]; exact hst
            · simp only [hq0Ge, ↓reduceIte]
              have hq0Sound : ∀ x y, rel (auto.init.getD r 0) x y → holdsOriented i (c.role r) x y := by
                intro x y ⟨w, haw, hp⟩
                exact hsound i hm r hrLt w haw x y hp
              -- Sub-loop 3a: reverseStep from `auto.stepList`
              refine id_bind_inv Pout (stepInv Pout) ?_ ?_
              · apply forIn_array_inv (P := Pout) hst
                intro q _ s ⟨hsS, hrS, hcS⟩
                by_cases hcond : (decide (q < auto.numStates) && !s.2.contains q) = true
                · simp only [hcond, ↓reduceIte]
                  have hqLt : q < auto.numStates :=
                    decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hcond).1
                  refine id_bind_inv Pout1 (stepInv Pout) ?_ (fun o ho => by
                    simp only [Id.run_pure]; exact ho)
                  apply forIn_array_inv (P := Pout1) ⟨hsS, hrS, hcS⟩
                  intro aq' haq' o ⟨hsO, hrO, hcO⟩
                  simp only [Id.run_pure]
                  refine ⟨hsO, ?_, hcO⟩
                  intro a after before hmem x y z hxy hyz
                  rcases (mem_alter_push o.reverseStep (aq'.1, aq'.2) (a, after) q before).mp hmem with h0 | ⟨heq, rfl⟩
                  · exact hrO a after before h0 x y z hxy hyz
                  · cases heq
                    have hstep := (hcert.wf.listMemStep before hqLt aq'.1 aq'.2 haq').1
                    obtain ⟨w, haw, hp⟩ := hyz
                    exact ⟨aq'.1 :: w, .cons hstep haw, ⟨y, hxy, hp⟩⟩
                · have hcf : (decide (q < auto.numStates) && !s.2.contains q) = false :=
                    Bool.eq_false_iff.mpr hcond
                  simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
                  exact ⟨hsS, hrS, hcS⟩
              · intro s1 hs1
                let accStates := (autoReachableStates auto (auto.init.getD r 0)).filter
                  fun q => auto.nullable.getD q false
                have haccNull : ∀ q ∈ accStates.toList, auto.nullable.getD q false = true := by
                  intro q hq
                  rw [Array.toList_filter, List.mem_filter] at hq
                  exact hq.2
                -- Sub-loop 3b: existential seeds & conclusions
                refine id_bind_inv (fun p : PathConsequences × Std.HashSet Nat => Pout1 p.1) (stepInv Pout) ?_ ?_
                · apply forIn_array_inv (P := fun p : PathConsequences × Std.HashSet Nat => Pout1 p.1)
                    (init := (s1.1, {})) hs1
                  intro fl hfl ⟨o, seenF⟩ ⟨hsO, hrO, hcO⟩
                  obtain ⟨_, hfLt, hflS⟩ := hex r fl.1 fl.2 hfl
                  have hseedLoop : ∀ o0, Pout1 o0 →
                      Pout1 (ForIn.forIn (m := Id) accStates o0 fun q o1 =>
                        pure (ForInStep.yield { o1 with seeds := o1.seeds.modify fl.1 (·.push (q, fl.1)) })).run := by
                    intro o0 ho0
                    apply forIn_array_inv (P := Pout1) ho0
                    intro q hq o1 ⟨hs1', hr1', hc1'⟩
                    simp only [Id.run_pure]
                    refine ⟨?_, hr1', hc1'⟩
                    intro seed q' query hmem x hx
                    rcases (mem_getD_modify_push o1.seeds fl.1 seed (q, fl.1) (q', query)).mp hmem with h0 | ⟨rfl, heq, _⟩
                    · exact hs1' seed q' query h0 x hx
                    · cases heq
                      exact ⟨x, ⟨[], .nil (haccNull q hq), rfl⟩, by simp [qPred, hfLt, hx]⟩
                  by_cases hnf : (!seenF.contains fl.1) = true
                  · simp only [hnf, ↓reduceIte]
                    refine id_bind_inv Pout1 (stepInv (fun p : PathConsequences × Std.HashSet Nat => Pout1 p.1))
                      (hseedLoop o ⟨hsO, hrO, hcO⟩) ?_
                    intro o1 ⟨hs1', hr1', hc1'⟩
                    simp only [Id.run_pure]
                    refine ⟨hs1', hr1', ?_⟩
                    intro q query lbl hmem x y hxy hy
                    rcases (mem_alter_push o1.conclusions (auto.init.getD r 0, fl.1) (q, query) fl.2 lbl).mp hmem with h0 | ⟨heq, rfl⟩
                    · exact hc1' q query lbl h0 x y hxy hy
                    · cases heq
                      simp only [qPred, hfLt, ↓reduceIte] at hy
                      exact hflS x y (hq0Sound x y hxy) hy
                  · have hnff : (!seenF.contains fl.1) = false := Bool.eq_false_iff.mpr hnf
                    simp only [hnff, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
                    refine ⟨hsO, hrO, ?_⟩
                    intro q query lbl hmem x y hxy hy
                    rcases (mem_alter_push o.conclusions (auto.init.getD r 0, fl.1) (q, query) fl.2 lbl).mp hmem with h0 | ⟨heq, rfl⟩
                    · exact hcO q query lbl h0 x y hxy hy
                    · cases heq
                      simp only [qPred, hfLt, ↓reduceIte] at hy
                      exact hflS x y (hq0Sound x y hxy) hy
                · intro ⟨o2, _⟩ ho2
                  -- Sub-loop 3c: inverse universal seeds & conclusions
                  refine id_bind_inv Pout1 (stepInv Pout) ?_ (fun o3 ho3 => by
                    simp only [Id.run_pure]; exact ho3)
                  apply forIn_array_inv (P := Pout1) ho2
                  intro uf huf o ⟨hsO, hrO, hcO⟩
                  obtain ⟨_, huLt, hufS⟩ := huniv r uf.1 uf.2 huf
                  have hnge : ¬ (c.table.nodes.size + uf.1 < c.table.nodes.size) := by omega
                  refine id_bind_inv Pout1 (stepInv Pout1) ?_ ?_
                  · apply forIn_array_inv (P := Pout1) ⟨hsO, hrO, hcO⟩
                    intro q hq o1 ⟨hs1', hr1', hc1'⟩
                    simp only [Id.run_pure]
                    refine ⟨?_, hr1', hc1'⟩
                    intro seed q' query hmem x hx
                    rcases (mem_getD_modify_push o1.seeds uf.1 seed (q, c.table.nodes.size + uf.1) (q', query)).mp hmem with h0 | ⟨rfl, heq, _⟩
                    · exact hs1' seed q' query h0 x hx
                    · cases heq
                      refine ⟨x, ⟨[], .nil (haccNull q hq), rfl⟩, ?_⟩
                      simp only [qPred, t, hnge, ↓reduceIte, Nat.add_sub_cancel_left]; exact hx
                  · intro o1 ⟨hs1', hr1', hc1'⟩
                    simp only [Id.run_pure]
                    refine ⟨hs1', hr1', ?_⟩
                    intro q query lbl hmem x y hxy hy
                    rcases (mem_alter_push o1.conclusions (auto.init.getD r 0, c.table.nodes.size + uf.1) (q, query) uf.2 lbl).mp hmem with h0 | ⟨heq, rfl⟩
                    · exact hc1' q query lbl h0 x y hxy hy
                    · cases heq
                      simp only [qPred, t, hnge, ↓reduceIte, Nat.add_sub_cancel_left] at hy
                      exact hufS x y (hq0Sound x y hxy) hy
      · intro ⟨outFinal, _⟩ ⟨hseeds, hrev, hconcl⟩
        split
        · simp only [Id.run_pure]
          exact ⟨{
            rel := rel
            queryPred := qPred
            seeds_sound := fun _ _ _ h => by simp at h
            reverseStep_sound := hrev
            conclusions_sound := hconcl
          }⟩
        · simp only [Id.run_pure]
          exact ⟨{
            rel := rel
            queryPred := qPred
            seeds_sound := hseeds
            reverseStep_sound := hrev
            conclusions_sound := hconcl
          }⟩

theorem pathConsequences_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) :
    Nonempty (PathSpec (PathConsequences.build c c.index) c i) := by
  unfold PathConsequences.build
  by_cases hempty : p.chains.isEmpty = true
  · simp only [hempty, ↓reduceIte]
    exact ⟨{
      rel := fun _ _ _ => False
      queryPred := fun _ _ => False
      seeds_sound := fun _ _ _ h => by simp at h
      reverseStep_sound := fun _ _ _ h => by simp at h
      conclusions_sound := fun _ _ _ h => by simp at h
    }⟩
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    cases hauto : buildCertifiedRoleAuto c c.index with
    | none => exact pathConsequences_buildLegacy_sound c i hm
    | some auto =>
      obtain ⟨hcert, hsound⟩ := buildCertifiedRoleAuto_sound c hauto
      exact pathConsequences_buildFromAuto_sound c i hm hcert hsound

/-! ### 5. `StateSound` invariant and state-operation preservation -/

theorem atLeast_of_le {α : Type} {m n : Nat} {P : α → Prop}
    (h : AtLeast m P) (hle : n ≤ m) : AtLeast n P := by
  obtain ⟨xs, hlen, hnd, hall⟩ := h
  refine ⟨xs.take n, ?_, hnd.take, fun y hy => hall y (List.mem_of_mem_take hy)⟩
  rw [List.length_take, hlen]; exact Nat.min_eq_left hle

theorem atLeast_one_exists {α : Type} {n : Nat} {P : α → Prop}
    (h : AtLeast n P) (hpos : 1 ≤ n) : ∃ y, P y := by
  obtain ⟨xs, hlen, _, hall⟩ := h
  cases xs with
  | nil => simp at hlen; omega
  | cons y _ => exact ⟨y, hall y (by simp)⟩

theorem atLeast_two_singleton_false {α : Type} {n : Nat} {P : α → Prop} {a : α}
    (h : AtLeast n P) (hgt : n > 1) (hsing : ∀ y, P y → y = a) : False := by
  obtain ⟨xs, hlen, hnd, hall⟩ := h
  cases xs with
  | nil => simp at hlen; omega
  | cons y₁ rest =>
    cases rest with
    | nil => simp at hlen; omega
    | cons y₂ tl =>
      have hne : y₁ ≠ y₂ := by
        have hnotmem := (List.nodup_cons.mp hnd).1
        intro heq; subst heq; exact hnotmem (by simp)
      have e1 : y₁ = a := hsing y₁ (hall y₁ (by simp))
      have e2 : y₂ = a := hsing y₂ (hall y₂ (by simp))
      exact hne (e1.trans e2.symm)

def nodePremise (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (rep : Array Nat) (scopeOf : Nat → List Nat) (v : Nat) (x : i.Object) : Prop :=
  holds i x (c.concept (rep.getD v 0)) ∧ ∀ g ∈ scopeOf v, holds i x (c.concept g)

structure StateSoundWith (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    (st : State) (scopeOf : Nat → List Nat) : Prop where
  universalsSize : st.universals.size = st.rep.size
  functionalSize : st.functional.size = st.rep.size
  loopsSize : st.loops.size = st.rep.size
  labelsSize : st.labels.size = st.rep.size
  labelListSize : st.labelList.size = st.rep.size
  outSize : st.out.size = st.rep.size
  innSize : st.inn.size = st.rep.size
  clashedSize : st.clashed.size = st.rep.size
  nodeOfSound : ∀ (f v : Nat), st.nodeOf[f]? = some v →
    v < st.rep.size ∧ st.rep.getD v 0 = f ∧ scopeOf v = []
  scopedNodesSound : ∀ (f : Nat) (scope : Array Nat) (v : Nat), st.scopedNodes[(f, scope)]? = some v →
    v < st.rep.size ∧ st.rep.getD v 0 = f ∧ scopeOf v = scope.toList
  labelsSound : ∀ v, v < st.rep.size → ∀ j ∈ st.labels.getD v {},
    ∀ x, nodePremise c i st.rep scopeOf v x → holds i x (c.concept j)
  labelListSub : ∀ v, v < st.rep.size → ∀ j ∈ (st.labelList.getD v #[]).toList,
    j ∈ st.labels.getD v {}
  clashedSound : ∀ v, v < st.rep.size → st.clashed.getD v false = true →
    ∀ x, ¬ nodePremise c i st.rep scopeOf v x
  loopsSound : ∀ v, v < st.rep.size → ∀ r ∈ st.loops.getD v {},
    ∀ x, nodePremise c i st.rep scopeOf v x → holdsOriented i (c.role r) x x
  universalsSound : ∀ v, v < st.rep.size → ∀ rg ∈ (st.universals.getD v #[]).toList,
    ∀ x, nodePremise c i st.rep scopeOf v x →
      ∀ y, holdsOriented i (c.role rg.1) x y → holds i y (c.concept rg.2)
  functionalSound : ∀ v, v < st.rep.size → ∀ rd ∈ (st.functional.getD v #[]).toList,
    ∀ x, nodePremise c i st.rep scopeOf v x →
      holds i x (.max 1 (c.role rd.1) (c.concept rd.2))
  outCountSound : ∀ v, v < st.rep.size → ∀ e ∈ (st.out.getD v #[]).toList,
    e.target < st.rep.size ∧ e.group < (st.out.getD v #[]).size ∧
    (∀ x, nodePremise c i st.rep scopeOf v x →
      AtLeast e.count (fun y => holdsOriented i (c.role e.role) x y ∧ holds i y (c.concept e.filler)))
  outGroupSound : ∀ v, v < st.rep.size → ∀ g,
    (∃ e ∈ (st.out.getD v #[]).toList, e.group = g) →
    ∀ x, nodePremise c i st.rep scopeOf v x →
      ∃ y, ∀ e ∈ (st.out.getD v #[]).toList, e.group = g →
        holdsOriented i (c.role e.role) x y ∧ holds i y (c.concept e.filler) ∧
        nodePremise c i st.rep scopeOf e.target y
  innSound : ∀ w, w < st.rep.size → ∀ rv ∈ (st.inn.getD w #[]).toList,
    rv.2 < st.rep.size ∧
    (∀ x, nodePremise c i st.rep scopeOf rv.2 x →
      ∃ y, holdsOriented i (c.role rv.1) x y ∧ nodePremise c i st.rep scopeOf w y)
  nominalWatchSound : ∀ v u, u ∈ (st.nominalWatch.getD v #[]).toList →
    v < st.rep.size ∧ u < st.rep.size ∧
    (∀ x, nodePremise c i st.rep scopeOf u x → nodePremise c i st.rep scopeOf v x)
  disjWatchSound : ∀ w u d, (u, d) ∈ (st.disjWatch.getD w #[]).toList →
    w < st.rep.size ∧ u < st.rep.size ∧
    (∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept d)) ∧
    (∀ l r, c.table.nodes.getD d .top = .disj l r →
      st.nodeOf[l]? = some w ∨ st.nodeOf[r]? = some w)
  queueSound : st.queue.nodes.size = st.queue.labels.size ∧
    ∀ k, k < st.queue.nodes.size →
      st.queue.nodes[k]! < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf st.queue.nodes[k]! x → holds i x (c.concept st.queue.labels[k]!))
  pathFactsSound : ∀ v q query, (q, query) ∈ st.pathFacts.getD v {} →
    v < st.rep.size ∧
    (∀ x, nodePremise c i st.rep scopeOf v x → ∃ y, spec.rel q x y ∧ spec.queryPred query y)
  pathQueueSound : ∀ t ∈ st.pathQueue.toList,
    t.1 < st.rep.size ∧
    (∀ x, nodePremise c i st.rep scopeOf t.1 x → ∃ y, spec.rel t.2.1 x y ∧ spec.queryPred t.2.2 y)

structure ExtendsState (st st' : State) (scopeOf scopeOf' : Nat → List Nat) : Prop where
  sizeLe : st.rep.size ≤ st'.rep.size
  repEq : ∀ u, u < st.rep.size → st'.rep.getD u 0 = st.rep.getD u 0
  scopeEq : ∀ u, u < st.rep.size → scopeOf' u = scopeOf u
  nodeOfMono : ∀ (k w : Nat), st.nodeOf[k]? = some w → st'.nodeOf[k]? = some w
  labelsEq : ∀ u, u < st.rep.size → st'.labels.getD u {} = st.labels.getD u {}
  labelListEq : ∀ u, u < st.rep.size → st'.labelList.getD u #[] = st.labelList.getD u #[]
  outEq : ∀ u, u < st.rep.size → st'.out.getD u #[] = st.out.getD u #[]
  universalsEq : ∀ u, u < st.rep.size → st'.universals.getD u #[] = st.universals.getD u #[]
  functionalEq : ∀ u, u < st.rep.size → st'.functional.getD u #[] = st.functional.getD u #[]
  loopsEq : ∀ u, u < st.rep.size → st'.loops.getD u {} = st.loops.getD u {}

theorem ExtendsState.refl (st : State) (scopeOf : Nat → List Nat) :
    ExtendsState st st scopeOf scopeOf :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ => rfl, fun _ _ => rfl⟩

theorem ExtendsState.trans {st₁ st₂ st₃ : State} {s₁ s₂ s₃ : Nat → List Nat}
    (h12 : ExtendsState st₁ st₂ s₁ s₂) (h23 : ExtendsState st₂ st₃ s₂ s₃) :
    ExtendsState st₁ st₃ s₁ s₃ :=
  ⟨Nat.le_trans h12.sizeLe h23.sizeLe,
   fun u hu => (h23.repEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.repEq u hu),
   fun u hu => (h23.scopeEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.scopeEq u hu),
   fun k w h => h23.nodeOfMono k w (h12.nodeOfMono k w h),
   fun u hu => (h23.labelsEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.labelsEq u hu),
   fun u hu => (h23.labelListEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.labelListEq u hu),
   fun u hu => (h23.outEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.outEq u hu),
   fun u hu => (h23.universalsEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.universalsEq u hu),
   fun u hu => (h23.functionalEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.functionalEq u hu),
   fun u hu => (h23.loopsEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.loopsEq u hu)⟩

theorem ExtendsState.nodePremise_iff {c : CoreTBox p} {dm : DatatypeMap} {i : Interpretation dm}
    {st st' : State} {s s' : Nat → List Nat} (hext : ExtendsState st st' s s')
    {u : Nat} (hu : u < st.rep.size) (x : i.Object) :
    nodePremise c i st'.rep s' u x ↔ nodePremise c i st.rep s u x := by
  simp only [nodePremise, hext.repEq u hu, hext.scopeEq u hu]

theorem StateSoundWith.labelListSound {c : CoreTBox p} {dm : DatatypeMap} {i : Interpretation dm}
    {paths : PathConsequences} {spec : PathSpec paths c i} {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v : Nat} (hv : v < st.rep.size)
    {j : Nat} (hj : j ∈ (st.labelList.getD v #[]).toList) (x : i.Object)
    (hx : nodePremise c i st.rep scopeOf v x) : holds i x (c.concept j) :=
  hs.labelsSound v hv j (hs.labelListSub v hv j hj) x hx

theorem stateSoundWith_empty (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i) :
    StateSoundWith c i spec ({} : State) (fun _ => []) where
  universalsSize := rfl
  functionalSize := rfl
  loopsSize := rfl
  labelsSize := rfl
  labelListSize := rfl
  outSize := rfl
  innSize := rfl
  clashedSize := rfl
  nodeOfSound := fun _ _ h => by simp at h
  scopedNodesSound := fun _ _ _ h => by simp at h
  labelsSound := fun _ h => by simp at h
  labelListSub := fun _ h => by simp at h
  clashedSound := fun _ h => by simp at h
  loopsSound := fun _ h => by simp at h
  universalsSound := fun _ h => by simp at h
  functionalSound := fun _ h => by simp at h
  outCountSound := fun _ h => by simp at h
  outGroupSound := fun _ h => by simp at h
  innSound := fun _ h => by simp at h
  nominalWatchSound := fun _ _ h => by simp at h
  disjWatchSound := fun _ _ _ h => by simp at h
  queueSound := ⟨rfl, fun _ h => by cases h⟩
  pathFactsSound := fun _ _ _ h => by simp at h
  pathQueueSound := fun _ h => by simp at h

theorem array_getD_push_lt {α : Type} (xs : Array α) (a d : α) {u : Nat} (hu : u < xs.size) :
    (xs.push a).getD u d = xs.getD u d := by
  have hne : u ≠ xs.size := Nat.ne_of_lt hu
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hu, hne]

theorem array_getD_push_self {α : Type} (xs : Array α) (a d : α) :
    (xs.push a).getD xs.size d = a := by
  simp [Array.getD_eq_getD_getElem?]

theorem ensureWitness_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf)
    (f : Nat) (scope initial : Array Nat)
    (hinit : ∀ tp ∈ initial.toList, ∀ x, holds i x (c.concept tp)) :
    ∃ scopeOf',
      let res := st.ensureWitness f scope initial
      StateSoundWith c i spec res.2 scopeOf' ∧
      ExtendsState st res.2 scopeOf scopeOf' ∧
      res.1 < res.2.rep.size ∧
      res.2.rep.getD res.1 0 = f ∧
      scopeOf' res.1 = scope.toList := by
  unfold State.ensureWitness
  dsimp only
  cases hexist : (if scope.isEmpty then st.nodeOf[f]? else st.scopedNodes[(f, scope)]?) with
  | some v =>
    refine ⟨scopeOf, ?_, ExtendsState.refl st scopeOf, ?_, ?_, ?_⟩
    · simp only [Id.run_pure]; exact hs
    · simp only [Id.run_pure]
      by_cases hemp : scope.isEmpty = true
      · simp only [hemp, ↓reduceIte] at hexist; exact (hs.nodeOfSound f v hexist).1
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hexist; exact (hs.scopedNodesSound f scope v hexist).1
    · simp only [Id.run_pure]
      by_cases hemp : scope.isEmpty = true
      · simp only [hemp, ↓reduceIte] at hexist; exact (hs.nodeOfSound f v hexist).2.1
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hexist; exact (hs.scopedNodesSound f scope v hexist).2.1
    · simp only [Id.run_pure]
      by_cases hemp : scope.isEmpty = true
      · simp only [hemp, ↓reduceIte] at hexist
        have hnil : scope.toList = [] := by
          have : scope.size = 0 := by simpa [Array.isEmpty] using hemp
          exact List.eq_nil_of_length_eq_zero (by simpa using this)
        rw [hnil]; exact (hs.nodeOfSound f v hexist).2.2
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hexist; exact (hs.scopedNodesSound f scope v hexist).2.2
  | none =>
    let v := st.rep.size
    let scopeOf' : Nat → List Nat := fun u => if u = v then scope.toList else scopeOf u
    refine ⟨scopeOf', ?_⟩
    have hbase : ∀ (st0 : State),
        st0 = (if scope.isEmpty then
          { st with
            rep := st.rep.push f, universals := st.universals.push #[], functional := st.functional.push #[]
            loops := st.loops.push {}
            nominalWatch := st.nominalWatch.push #[], disjWatch := st.disjWatch.push #[], pathFacts := st.pathFacts.push {}
            labels := st.labels.push {}, labelList := st.labelList.push #[]
            out := st.out.push #[], inn := st.inn.push #[], clashed := st.clashed.push false
            queue := st.queue.push v f
            nodeOf := st.nodeOf.insert f v }
        else
          { st with
            rep := st.rep.push f, universals := st.universals.push #[], functional := st.functional.push #[]
            loops := st.loops.push {}
            nominalWatch := st.nominalWatch.push #[], disjWatch := st.disjWatch.push #[], pathFacts := st.pathFacts.push {}
            labels := st.labels.push {}, labelList := st.labelList.push #[]
            out := st.out.push #[], inn := st.inn.push #[], clashed := st.clashed.push false
            queue := st.queue.push v f
            scopedNodes := st.scopedNodes.insert (f, scope) v }) →
        StateSoundWith c i spec st0 scopeOf' ∧ ExtendsState st st0 scopeOf scopeOf' ∧
        v < st0.rep.size ∧ st0.rep.getD v 0 = f ∧ scopeOf' v = scope.toList := by
      intro st0 hst0
      have hrepEq0 : st0.rep = st.rep.push f := by subst hst0; split <;> rfl
      have hunivEq0 : st0.universals = st.universals.push #[] := by subst hst0; split <;> rfl
      have hfuncEq0 : st0.functional = st.functional.push #[] := by subst hst0; split <;> rfl
      have hloopsEq0 : st0.loops = st.loops.push {} := by subst hst0; split <;> rfl
      have hlabEq0 : st0.labels = st.labels.push {} := by subst hst0; split <;> rfl
      have hllEq0 : st0.labelList = st.labelList.push #[] := by subst hst0; split <;> rfl
      have houtEq0 : st0.out = st.out.push #[] := by subst hst0; split <;> rfl
      have hinnEq0 : st0.inn = st.inn.push #[] := by subst hst0; split <;> rfl
      have hclEq0 : st0.clashed = st.clashed.push false := by subst hst0; split <;> rfl
      have hqEq0 : st0.queue = st.queue.push v f := by subst hst0; split <;> rfl
      have hnwEq0 : st0.nominalWatch = st.nominalWatch.push #[] := by subst hst0; split <;> rfl
      have hdwEq0 : st0.disjWatch = st.disjWatch.push #[] := by subst hst0; split <;> rfl
      have hpfEq0 : st0.pathFacts = st.pathFacts.push {} := by subst hst0; split <;> rfl
      have hpqEq0 : st0.pathQueue = st.pathQueue := by subst hst0; split <;> rfl
      have hsz0 : st0.rep.size = v + 1 := by simp [hrepEq0, v]
      have hnodeOfMono : ∀ (k w : Nat), st.nodeOf[k]? = some w → st0.nodeOf[k]? = some w := by
        intro k w hk
        subst hst0
        by_cases hemp : scope.isEmpty = true
        · simp only [hemp, ↓reduceIte] at hexist ⊢
          have hne : (f == k) = false := by
            apply beq_false_of_ne; intro hfk; subst hfk; rw [hk] at hexist; cases hexist
          simp [Std.HashMap.getElem?_insert, hne, hk]
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte]; exact hk
      have hext0 : ExtendsState st st0 scopeOf scopeOf' :=
        { sizeLe := by rw [hsz0]; omega
          repEq := fun u hu => by rw [hrepEq0]; exact array_getD_push_lt _ _ _ hu
          scopeEq := fun u hu => by simp [scopeOf', show u ≠ v by omega]
          nodeOfMono := hnodeOfMono
          labelsEq := fun u hu => by rw [hlabEq0]; exact array_getD_push_lt _ _ _ (hs.labelsSize ▸ hu)
          labelListEq := fun u hu => by rw [hllEq0]; exact array_getD_push_lt _ _ _ (hs.labelListSize ▸ hu)
          outEq := fun u hu => by rw [houtEq0]; exact array_getD_push_lt _ _ _ (hs.outSize ▸ hu)
          universalsEq := fun u hu => by rw [hunivEq0]; exact array_getD_push_lt _ _ _ (hs.universalsSize ▸ hu)
          functionalEq := fun u hu => by rw [hfuncEq0]; exact array_getD_push_lt _ _ _ (hs.functionalSize ▸ hu)
          loopsEq := fun u hu => by rw [hloopsEq0]; exact array_getD_push_lt _ _ _ (hs.loopsSize ▸ hu) }
      have hrepV : st0.rep.getD v 0 = f := by rw [hrepEq0]; exact array_getD_push_self _ _ _
      have hscV : scopeOf' v = scope.toList := by simp [scopeOf']
      refine ⟨?_, hext0, by rw [hsz0]; omega, hrepV, hscV⟩
      refine {
        universalsSize := by simp [hunivEq0, hrepEq0, hs.universalsSize]
        functionalSize := by simp [hfuncEq0, hrepEq0, hs.functionalSize]
        loopsSize := by simp [hloopsEq0, hrepEq0, hs.loopsSize]
        labelsSize := by simp [hlabEq0, hrepEq0, hs.labelsSize]
        labelListSize := by simp [hllEq0, hrepEq0, hs.labelListSize]
        outSize := by simp [houtEq0, hrepEq0, hs.outSize]
        innSize := by simp [hinnEq0, hrepEq0, hs.innSize]
        clashedSize := by simp [hclEq0, hrepEq0, hs.clashedSize]
        nodeOfSound := by
          intro k w hkw
          subst hst0
          by_cases hemp : scope.isEmpty = true
          · simp only [hemp, ↓reduceIte] at hkw
            rw [Std.HashMap.getElem?_insert] at hkw
            by_cases hfk : (f == k) = true
            · simp only [hfk, ↓reduceIte, Option.some.injEq] at hkw
              subst hkw
              have hfeq : f = k := beq_iff_eq.mp hfk
              subst hfeq
              have hnil : scope.toList = [] := by
                have : scope.size = 0 := by simpa [Array.isEmpty] using hemp
                exact List.eq_nil_of_length_eq_zero (by simpa using this)
              exact ⟨by rw [hsz0]; omega, hrepV, by rw [hscV, hnil]⟩
            · simp only [hfk, Bool.false_eq_true, ↓reduceIte] at hkw
              obtain ⟨hwlt, hwrep, hwsc⟩ := hs.nodeOfSound k w hkw
              exact ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe, (hext0.repEq w hwlt).trans hwrep,
                     (hext0.scopeEq w hwlt).trans hwsc⟩
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hkw
            obtain ⟨hwlt, hwrep, hwsc⟩ := hs.nodeOfSound k w hkw
            exact ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe, (hext0.repEq w hwlt).trans hwrep,
                   (hext0.scopeEq w hwlt).trans hwsc⟩
        scopedNodesSound := by
          intro k sc w hkw
          subst hst0
          by_cases hemp : scope.isEmpty = true
          · simp only [hemp, ↓reduceIte] at hkw
            obtain ⟨hwlt, hwrep, hwsc⟩ := hs.scopedNodesSound k sc w hkw
            exact ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe, (hext0.repEq w hwlt).trans hwrep,
                   (hext0.scopeEq w hwlt).trans hwsc⟩
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hkw
            rw [Std.HashMap.getElem?_insert] at hkw
            by_cases hfk : ((f, scope) == (k, sc)) = true
            · simp only [hfk, ↓reduceIte, Option.some.injEq] at hkw
              subst hkw
              have hpeq : (f, scope) = (k, sc) := beq_iff_eq.mp hfk
              cases hpeq
              exact ⟨by rw [hsz0]; omega, hrepV, hscV⟩
            · simp only [hfk, Bool.false_eq_true, ↓reduceIte] at hkw
              obtain ⟨hwlt, hwrep, hwsc⟩ := hs.scopedNodesSound k sc w hkw
              exact ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe, (hext0.repEq w hwlt).trans hwrep,
                     (hext0.scopeEq w hwlt).trans hwsc⟩
        labelsSound := by
          intro u hu j hj x hx
          by_cases huv : u = v
          · subst huv; rw [hlabEq0, show v = st.labels.size from hs.labelsSize.symm, array_getD_push_self] at hj; simp at hj
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hext0.labelsEq u hult] at hj
            exact hs.labelsSound u hult j hj x ((hext0.nodePremise_iff hult x).mp hx)
        labelListSub := by
          intro u hu j hj
          by_cases huv : u = v
          · subst huv; rw [hllEq0, show v = st.labelList.size from hs.labelListSize.symm, array_getD_push_self] at hj; simp at hj
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hext0.labelListEq u hult] at hj; rw [hext0.labelsEq u hult]
            exact hs.labelListSub u hult j hj
        clashedSound := by
          intro u hu hcl x hx
          by_cases huv : u = v
          · subst huv; rw [hclEq0, show v = st.clashed.size from hs.clashedSize.symm, array_getD_push_self] at hcl; cases hcl
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hclEq0, array_getD_push_lt _ _ _ (hs.clashedSize ▸ hult)] at hcl
            exact hs.clashedSound u hult hcl x ((hext0.nodePremise_iff hult x).mp hx)
        loopsSound := by
          intro u hu r hr x hx
          by_cases huv : u = v
          · subst huv; rw [hloopsEq0, show v = st.loops.size from hs.loopsSize.symm, array_getD_push_self] at hr; simp at hr
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hext0.loopsEq u hult] at hr
            exact hs.loopsSound u hult r hr x ((hext0.nodePremise_iff hult x).mp hx)
        universalsSound := by
          intro u hu rg hrg x hx
          by_cases huv : u = v
          · subst huv; rw [hunivEq0, show v = st.universals.size from hs.universalsSize.symm, array_getD_push_self] at hrg; simp at hrg
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hext0.universalsEq u hult] at hrg
            exact hs.universalsSound u hult rg hrg x ((hext0.nodePremise_iff hult x).mp hx)
        functionalSound := by
          intro u hu rd hrd x hx
          by_cases huv : u = v
          · subst huv; rw [hfuncEq0, show v = st.functional.size from hs.functionalSize.symm, array_getD_push_self] at hrd; simp at hrd
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hext0.functionalEq u hult] at hrd
            exact hs.functionalSound u hult rd hrd x ((hext0.nodePremise_iff hult x).mp hx)
        outCountSound := by
          intro u hu e he
          by_cases huv : u = v
          · subst huv; rw [houtEq0, show v = st.out.size from hs.outSize.symm, array_getD_push_self] at he; simp at he
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hext0.outEq u hult] at he ⊢
            obtain ⟨htlt, hglt, hcnt⟩ := hs.outCountSound u hult e he
            exact ⟨Nat.lt_of_lt_of_le htlt hext0.sizeLe, hglt,
              fun x hx => hcnt x ((hext0.nodePremise_iff hult x).mp hx)⟩
        outGroupSound := by
          intro u hu g hg x hx
          by_cases huv : u = v
          · subst huv; obtain ⟨e, he, _⟩ := hg
            rw [houtEq0, show v = st.out.size from hs.outSize.symm, array_getD_push_self] at he; simp at he
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hext0.outEq u hult] at hg ⊢
            obtain ⟨y, hy⟩ := hs.outGroupSound u hult g hg x ((hext0.nodePremise_iff hult x).mp hx)
            refine ⟨y, fun e he hge => ?_⟩
            obtain ⟨htlt, _, _⟩ := hs.outCountSound u hult e he
            obtain ⟨hr, hf, hnp⟩ := hy e he hge
            exact ⟨hr, hf, (hext0.nodePremise_iff htlt y).mpr hnp⟩
        innSound := by
          intro w hw rv hrv
          by_cases hwv : w = v
          · subst hwv; rw [hinnEq0, show v = st.inn.size from hs.innSize.symm, array_getD_push_self] at hrv; simp at hrv
          · have hwlt : w < st.rep.size := by rw [hsz0] at hw; omega
            rw [hinnEq0, array_getD_push_lt _ _ _ (hs.innSize ▸ hwlt)] at hrv
            obtain ⟨hult, hinn⟩ := hs.innSound w hwlt rv hrv
            refine ⟨Nat.lt_of_lt_of_le hult hext0.sizeLe, fun x hx => ?_⟩
            obtain ⟨y, hr, hnp⟩ := hinn x ((hext0.nodePremise_iff hult x).mp hx)
            exact ⟨y, hr, (hext0.nodePremise_iff hwlt y).mpr hnp⟩
        nominalWatchSound := by
          intro w u hu
          rw [hnwEq0] at hu
          have hu' : u ∈ (st.nominalWatch.getD w #[]).toList := by
            by_cases hw : w < st.nominalWatch.size
            · rwa [array_getD_push_lt _ _ _ hw] at hu
            · by_cases hweq : w = st.nominalWatch.size
              · subst hweq; rw [array_getD_push_self] at hu; simp at hu
              · have hge : (st.nominalWatch.push #[]).size ≤ w := by simp; omega
                simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge] at hu
          obtain ⟨hwlt, hult, himp⟩ := hs.nominalWatchSound w u hu'
          exact ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe, Nat.lt_of_lt_of_le hult hext0.sizeLe,
            fun x hx => (hext0.nodePremise_iff hwlt x).mpr (himp x ((hext0.nodePremise_iff hult x).mp hx))⟩
        disjWatchSound := by
          intro w u d hud
          rw [hdwEq0] at hud
          have hud' : (u, d) ∈ (st.disjWatch.getD w #[]).toList := by
            by_cases hw : w < st.disjWatch.size
            · rwa [array_getD_push_lt _ _ _ hw] at hud
            · by_cases hweq : w = st.disjWatch.size
              · subst hweq; rw [array_getD_push_self] at hud; simp at hud
              · have hge : (st.disjWatch.push #[]).size ≤ w := by simp; omega
                simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge] at hud
          obtain ⟨hwlt, hult, hdH, hdisj⟩ := hs.disjWatchSound w u d hud'
          refine ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe, Nat.lt_of_lt_of_le hult hext0.sizeLe,
            fun x hx => hdH x ((hext0.nodePremise_iff hult x).mp hx), fun l r hlr => ?_⟩
          rcases hdisj l r hlr with h1 | h2
          · exact .inl (hnodeOfMono l w h1)
          · exact .inr (hnodeOfMono r w h2)
        queueSound := by
          rw [hqEq0]
          exact workQueue_push_sound
            (P := fun u lbl => u < st0.rep.size ∧ ∀ x, nodePremise c i st0.rep scopeOf' u x → holds i x (c.concept lbl))
            hs.queueSound.1
            (fun k hk => by
              obtain ⟨hult, hq⟩ := hs.queueSound.2 k hk
              exact ⟨Nat.lt_of_lt_of_le hult hext0.sizeLe,
                fun x hx => hq x ((hext0.nodePremise_iff hult x).mp hx)⟩)
            ⟨by rw [hsz0]; omega, fun x hx => by simpa [nodePremise, hrepV] using hx.1⟩
        pathFactsSound := by
          intro w q query hmem
          rw [hpfEq0] at hmem
          have hmem' : (q, query) ∈ st.pathFacts.getD w {} := by
            by_cases hw : w < st.pathFacts.size
            · rwa [array_getD_push_lt _ _ _ hw] at hmem
            · by_cases hweq : w = st.pathFacts.size
              · subst hweq; rw [array_getD_push_self] at hmem; simp at hmem
              · have hge : (st.pathFacts.push {}).size ≤ w := by simp; omega
                simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge] at hmem
          obtain ⟨hwlt, hpf⟩ := hs.pathFactsSound w q query hmem'
          exact ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe,
            fun x hx => hpf x ((hext0.nodePremise_iff hwlt x).mp hx)⟩
        pathQueueSound := by
          intro tr hmem
          rw [hpqEq0] at hmem
          obtain ⟨hwlt, hpq⟩ := hs.pathQueueSound tr hmem
          exact ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe,
            fun x hx => hpq x ((hext0.nodePremise_iff hwlt x).mp hx)⟩
      }
    -- Helper: pushing a valid queue item preserves StateSoundWith and ExtendsState
    let Pst (s : State) : Prop :=
      StateSoundWith c i spec s scopeOf' ∧ ExtendsState st s scopeOf scopeOf' ∧
      v < s.rep.size ∧ s.rep.getD v 0 = f ∧ scopeOf' v = scope.toList
    have hpushQ : ∀ (s : State) (lbl : Nat), Pst s →
        (∀ x, nodePremise c i s.rep scopeOf' v x → holds i x (c.concept lbl)) →
        Pst { s with queue := s.queue.push v lbl } := by
      intro s lbl ⟨hsS, hextS, hvlt, hvrep, hvsc⟩ hlbl
      refine ⟨{ hsS with queueSound := (workQueue_push_sound
          (P := fun u l => u < s.rep.size ∧ ∀ x, nodePremise c i s.rep scopeOf' u x → holds i x (c.concept l))
          hsS.queueSound.1 hsS.queueSound.2 ⟨hvlt, hlbl⟩) },
        ⟨hextS.sizeLe, hextS.repEq, hextS.scopeEq, hextS.nodeOfMono,
         hextS.labelsEq, hextS.labelListEq, hextS.outEq,
         hextS.universalsEq, hextS.functionalEq, hextS.loopsEq⟩, hvlt, hvrep, hvsc⟩
    -- Now step through the two queue loops in ensureWitness
    by_cases hemp : scope.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      have h0 := hbase _ rfl
      simp only [hemp, ↓reduceIte] at h0
      refine id_bind_inv Pst (fun (res : Nat × State) =>
        StateSoundWith c i spec res.2 scopeOf' ∧ ExtendsState st res.2 scopeOf scopeOf' ∧
        res.1 < res.2.rep.size ∧ res.2.rep.getD res.1 0 = f ∧ scopeOf' res.1 = scope.toList) ?_ ?_
      · apply forIn_array_inv (P := Pst) h0
        intro tp htp s hsS
        simp only [Id.run_pure]
        exact hpushQ s tp hsS (fun x _ => hinit tp htp x)
      · intro s1 hs1
        refine id_bind_inv Pst (fun (res : Nat × State) =>
          StateSoundWith c i spec res.2 scopeOf' ∧ ExtendsState st res.2 scopeOf scopeOf' ∧
          res.1 < res.2.rep.size ∧ res.2.rep.getD res.1 0 = f ∧ scopeOf' res.1 = scope.toList) ?_ ?_
        · apply forIn_array_inv (P := Pst) hs1
          intro g hg s hsS
          simp only [Id.run_pure]
          exact hpushQ s g hsS (fun x hx => hx.2 g (hsS.2.2.2.2 ▸ hg))
        · intro s2 hs2; simp only [Id.run_pure]; exact hs2
    · have hempf : scope.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hempf, Bool.false_eq_true, ↓reduceIte]
      have h0 := hbase _ rfl
      simp only [hempf, Bool.false_eq_true, ↓reduceIte] at h0
      refine id_bind_inv Pst (fun (res : Nat × State) =>
        StateSoundWith c i spec res.2 scopeOf' ∧ ExtendsState st res.2 scopeOf scopeOf' ∧
        res.1 < res.2.rep.size ∧ res.2.rep.getD res.1 0 = f ∧ scopeOf' res.1 = scope.toList) ?_ ?_
      · apply forIn_array_inv (P := Pst) h0
        intro tp htp s hsS
        simp only [Id.run_pure]
        exact hpushQ s tp hsS (fun x _ => hinit tp htp x)
      · intro s1 hs1
        refine id_bind_inv Pst (fun (res : Nat × State) =>
          StateSoundWith c i spec res.2 scopeOf' ∧ ExtendsState st res.2 scopeOf scopeOf' ∧
          res.1 < res.2.rep.size ∧ res.2.rep.getD res.1 0 = f ∧ scopeOf' res.1 = scope.toList) ?_ ?_
        · apply forIn_array_inv (P := Pst) hs1
          intro g hg s hsS
          simp only [Id.run_pure]
          exact hpushQ s g hsS (fun x hx => hx.2 g (hsS.2.2.2.2 ▸ hg))
        · intro s2 hs2; simp only [Id.run_pure]; exact hs2

theorem addPathFact_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v q query : Nat}
    (hv : v < st.rep.size)
    (hfact : ∀ x, nodePremise c i st.rep scopeOf v x → ∃ y, spec.rel q x y ∧ spec.queryPred query y) :
    StateSoundWith c i spec (st.addPathFact v q query) scopeOf ∧
    (st.addPathFact v q query).rep = st.rep ∧
    (st.addPathFact v q query).nodeOf = st.nodeOf ∧
    (st.addPathFact v q query).labels = st.labels ∧
    (st.addPathFact v q query).labelList = st.labelList ∧
    (st.addPathFact v q query).out = st.out ∧
    (st.addPathFact v q query).inn = st.inn ∧
    (st.addPathFact v q query).loops = st.loops ∧
    (st.addPathFact v q query).universals = st.universals ∧
    (st.addPathFact v q query).functional = st.functional := by
  unfold State.addPathFact
  by_cases hc : (st.pathFacts.getD v {}).contains (q, query) = true
  · simp only [hc, ↓reduceIte]
    exact ⟨hs, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · have hcf : (st.pathFacts.getD v {}).contains (q, query) = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨{ hs with pathFactsSound := ?_, pathQueueSound := ?_ },
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    · intro w q' query' hmem
      rcases mem_getD_modify_insert_set st.pathFacts v w (q, query) (q', query') hmem with h0 | ⟨rfl, heq, _⟩
      · exact hs.pathFactsSound w q' query' h0
      · have hp : (q, query) = (q', query') := beq_iff_eq.mp heq
        cases hp; exact ⟨hv, hfact⟩
    · intro tr hmem
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h0 | heq
      · exact hs.pathQueueSound tr h0
      · cases heq; exact ⟨hv, hfact⟩

theorem stepBack_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {u r q query : Nat}
    (hu : u < st.rep.size)
    (hstep : ∀ x, nodePremise c i st.rep scopeOf u x →
      ∃ y z, holdsOriented i (c.role r) x y ∧ spec.rel q y z ∧ spec.queryPred query z) :
    StateSoundWith c i spec (paths.stepBack st u r q query) scopeOf ∧
    (paths.stepBack st u r q query).rep = st.rep ∧
    (paths.stepBack st u r q query).nodeOf = st.nodeOf ∧
    (paths.stepBack st u r q query).labels = st.labels ∧
    (paths.stepBack st u r q query).labelList = st.labelList ∧
    (paths.stepBack st u r q query).out = st.out ∧
    (paths.stepBack st u r q query).inn = st.inn ∧
    (paths.stepBack st u r q query).loops = st.loops ∧
    (paths.stepBack st u r q query).universals = st.universals ∧
    (paths.stepBack st u r q query).functional = st.functional := by
  unfold PathConsequences.stepBack
  let P (s : State) : Prop :=
    StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.nodeOf = st.nodeOf ∧
    s.labels = st.labels ∧ s.labelList = st.labelList ∧ s.out = st.out ∧
    s.inn = st.inn ∧ s.loops = st.loops ∧ s.universals = st.universals ∧
    s.functional = st.functional
  apply foldl_array_inv (P := P) ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro s ⟨hsS, hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc⟩ stBefore hmem
  have hadd := addPathFact_sound c i spec hsS (v := u) (q := stBefore) (query := query) (hrep ▸ hu)
    (fun x hx => by
      obtain ⟨y, z, hxy, hyz, hqz⟩ := hstep x (hrep ▸ hx)
      exact ⟨z, spec.reverseStep_sound r q stBefore hmem x y z hxy hyz, hqz⟩)
  exact ⟨hadd.1, hadd.2.1.trans hrep, hadd.2.2.1.trans hno, hadd.2.2.2.1.trans hlab,
    hadd.2.2.2.2.1.trans hll, hadd.2.2.2.2.2.1.trans hout, hadd.2.2.2.2.2.2.1.trans hinn,
    hadd.2.2.2.2.2.2.2.1.trans hlo, hadd.2.2.2.2.2.2.2.2.1.trans huniv, hadd.2.2.2.2.2.2.2.2.2.trans hfunc⟩

theorem replay_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {u r v : Nat}
    (hu : u < st.rep.size)
    (hedge : ∀ x, nodePremise c i st.rep scopeOf u x →
      ∃ y, holdsOriented i (c.role r) x y ∧ nodePremise c i st.rep scopeOf v y) :
    StateSoundWith c i spec (paths.replay st u r v) scopeOf ∧
    (paths.replay st u r v).rep = st.rep ∧
    (paths.replay st u r v).nodeOf = st.nodeOf ∧
    (paths.replay st u r v).labels = st.labels ∧
    (paths.replay st u r v).labelList = st.labelList ∧
    (paths.replay st u r v).out = st.out ∧
    (paths.replay st u r v).inn = st.inn ∧
    (paths.replay st u r v).loops = st.loops ∧
    (paths.replay st u r v).universals = st.universals ∧
    (paths.replay st u r v).functional = st.functional := by
  unfold PathConsequences.replay
  let P (s : State) : Prop :=
    StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.nodeOf = st.nodeOf ∧
    s.labels = st.labels ∧ s.labelList = st.labelList ∧ s.out = st.out ∧
    s.inn = st.inn ∧ s.loops = st.loops ∧ s.universals = st.universals ∧
    s.functional = st.functional
  have hst1 : P ((st.pathFacts.getD v {}).fold (fun st (q, f) => paths.stepBack st u r q f) st) := by
    apply fold_hashSet_inv (P := P) ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro s ⟨hsS, hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc⟩ qf hqf
    have hpf := (hs.pathFactsSound v qf.1 qf.2 hqf).2
    have hsb := stepBack_sound c i spec hsS (u := u) (r := r) (q := qf.1) (query := qf.2) (hrep ▸ hu)
      (fun x hx => by
        obtain ⟨y, hxy, hvy⟩ := hedge x (hrep ▸ hx)
        obtain ⟨z, hyz, hqz⟩ := hpf y hvy
        exact ⟨y, z, hxy, hyz, hqz⟩)
    exact ⟨hsb.1, hsb.2.1.trans hrep, hsb.2.2.1.trans hno, hsb.2.2.2.1.trans hlab,
      hsb.2.2.2.2.1.trans hll, hsb.2.2.2.2.2.1.trans hout, hsb.2.2.2.2.2.2.1.trans hinn,
      hsb.2.2.2.2.2.2.2.1.trans hlo, hsb.2.2.2.2.2.2.2.2.1.trans huniv, hsb.2.2.2.2.2.2.2.2.2.trans hfunc⟩
  by_cases hemp : paths.seeds.isEmpty = true
  · simp only [hemp, ↓reduceIte]; exact hst1
  · simp only [hemp]
    apply foldl_array_inv (P := P) hst1
    intro s1 hP1 lbl hlbl
    have hlblMem : lbl ∈ (st.labelList.getD v #[]).toList := hst1.2.2.2.2.1 ▸ hlbl
    have hvlt : v < st.rep.size := Classical.byContradiction fun hge => by
      have hge' : st.labelList.size ≤ v := by rw [hs.labelListSize]; omega
      have hem : st.labelList.getD v #[] = #[] := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge']
      rw [hem] at hlblMem; simp at hlblMem
    have hlblSound := hs.labelsSound v hvlt lbl (hs.labelListSub v hvlt lbl hlblMem)
    apply foldl_array_inv (P := P) hP1
    intro s ⟨hsS, hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc⟩ qq hqq
    have hsb := stepBack_sound c i spec hsS (u := u) (r := r) (q := qq.1) (query := qq.2) (hrep ▸ hu)
      (fun x hx => by
        obtain ⟨y, hxy, hvy⟩ := hedge x (hrep ▸ hx)
        obtain ⟨z, hyz, hqz⟩ := spec.seeds_sound lbl qq.1 qq.2 hqq y (hlblSound y hvy)
        exact ⟨y, z, hxy, hyz, hqz⟩)
    exact ⟨hsb.1, hsb.2.1.trans hrep, hsb.2.2.1.trans hno, hsb.2.2.2.1.trans hlab,
      hsb.2.2.2.2.1.trans hll, hsb.2.2.2.2.2.1.trans hout, hsb.2.2.2.2.2.2.1.trans hinn,
      hsb.2.2.2.2.2.2.2.1.trans hlo, hsb.2.2.2.2.2.2.2.2.1.trans huniv, hsb.2.2.2.2.2.2.2.2.2.trans hfunc⟩

theorem advance_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v q query : Nat}
    (hv : v < st.rep.size)
    (hfact : ∀ x, nodePremise c i st.rep scopeOf v x → ∃ y, spec.rel q x y ∧ spec.queryPred query y) :
    StateSoundWith c i spec (paths.advance st v q query) scopeOf ∧
    (paths.advance st v q query).rep = st.rep ∧
    (paths.advance st v q query).nodeOf = st.nodeOf := by
  unfold PathConsequences.advance
  dsimp only
  let P (s : State) : Prop :=
    StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.nodeOf = st.nodeOf ∧
    s.inn = st.inn ∧ s.loops = st.loops
  let Q (s : State) : Prop :=
    StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.nodeOf = st.nodeOf
  refine id_bind_inv P Q ?_ ?_
  · apply forIn_array_inv (P := P) ⟨hs, rfl, rfl, rfl, rfl⟩
    intro lbl hlbl s ⟨hsS, hrep, hno, hinn, hlo⟩
    by_cases hc : (s.labels.getD v {}).contains lbl = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      exact ⟨hsS, hrep, hno, hinn, hlo⟩
    · have hcf : (s.labels.getD v {}).contains lbl = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.not_false, ↓reduceIte, Id.run_pure]
      refine ⟨{ hsS with queueSound := (workQueue_push_sound
          (P := fun u l => u < s.rep.size ∧ ∀ x, nodePremise c i s.rep scopeOf u x → holds i x (c.concept l))
          hsS.queueSound.1 hsS.queueSound.2
          ⟨hrep ▸ hv, fun x hx => by
            obtain ⟨y, hxy, hqy⟩ := hfact x (hrep ▸ hx)
            exact spec.conclusions_sound q query lbl hlbl x y hxy hqy⟩) }, hrep, hno, hinn, hlo⟩
  · intro s1 hs1
    refine id_bind_inv P Q ?_ ?_
    · apply forIn_array_inv (P := P) hs1
      intro rp hrp s ⟨hsS, hrep, hno, hinn, hlo⟩
      simp only [Id.run_pure]
      have hrp0 : rp ∈ (st.inn.getD v #[]).toList := hs1.2.2.2.1 ▸ hrp
      obtain ⟨hplt, hinnS⟩ := hs.innSound v hv rp hrp0
      have hsb := stepBack_sound c i spec hsS (u := rp.2) (r := rp.1) (q := q) (query := query) (hrep ▸ hplt)
        (fun x hx => by
          obtain ⟨y, hxy, hvy⟩ := hinnS x (hrep ▸ hx)
          obtain ⟨z, hyz, hqz⟩ := hfact y hvy
          exact ⟨y, z, hxy, hyz, hqz⟩)
      exact ⟨hsb.1, hsb.2.1.trans hrep, hsb.2.2.1.trans hno, hsb.2.2.2.2.2.2.1.trans hinn,
        hsb.2.2.2.2.2.2.2.1.trans hlo⟩
    · intro s2 hs2
      by_cases hloE : (s2.loops.getD v {}).isEmpty = true
      · simp only [hloE, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
        exact ⟨hs2.1, hs2.2.1, hs2.2.2.1⟩
      · have hloEf : (s2.loops.getD v {}).isEmpty = false := Bool.eq_false_iff.mpr hloE
        simp only [hloEf, Bool.not_false, ↓reduceIte]
        refine id_bind_inv P Q ?_ ?_
        · apply forIn_hashSet_inv (P := P) hs2
          intro r hr s ⟨hsS, hrep, hno, hinn, hlo⟩
          simp only [Id.run_pure]
          have hr0 : r ∈ st.loops.getD v {} := hs2.2.2.2.2 ▸ hr
          have hloop := hs.loopsSound v hv r hr0
          have hsb := stepBack_sound c i spec hsS (u := v) (r := r) (q := q) (query := query) (hrep ▸ hv)
            (fun x hx => by
              have hxx := hloop x (hrep ▸ hx)
              obtain ⟨z, hxz, hqz⟩ := hfact x (hrep ▸ hx)
              exact ⟨x, z, hxx, hxz, hqz⟩)
          exact ⟨hsb.1, hsb.2.1.trans hrep, hsb.2.2.1.trans hno, hsb.2.2.2.2.2.2.1.trans hinn,
            hsb.2.2.2.2.2.2.2.1.trans hlo⟩
        · intro s3 hs3; simp only [Id.run_pure]; exact ⟨hs3.1, hs3.2.1, hs3.2.2.1⟩

theorem scopeFor_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v r g : Nat}
    (hv : v < st.rep.size) (hg : g ∈ (st.scopeFor c.index v r).toList) :
    ∀ x, nodePremise c i st.rep scopeOf v x →
      ∀ y, holdsOriented i (c.role r) x y → holds i y (c.concept g) := by
  unfold State.scopeFor at hg
  dsimp only at hg
  by_cases hemp : (st.universals.getD v #[]).isEmpty = true
  · simp only [hemp, ↓reduceIte] at hg; simp at hg
  · have hempf : (st.universals.getD v #[]).isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hempf, Bool.false_eq_true, ↓reduceIte] at hg
    let Good (g' : Nat) : Prop :=
      ∀ x, nodePremise c i st.rep scopeOf v x →
        ∀ y, holdsOriented i (c.role r) x y → holds i y (c.concept g')
    let P (acc : Option Nat × Option (Std.HashSet Nat)) : Prop :=
      (∀ g0, acc.1 = some g0 → Good g0) ∧
      (∀ sc, acc.2 = some sc → ∀ g' ∈ sc, Good g')
    let Q (arr : Array Nat) : Prop := g ∈ arr.toList → Good g
    revert hg
    refine id_bind_inv P Q ?_ ?_
    · apply forIn_array_inv (P := P) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      intro sg hsg acc ⟨h1, h2⟩
      by_cases hc : (c.index.superRoles.getD r #[]).contains sg.1 = true
      · simp only [hc, ↓reduceIte]
        have hgoodSg : Good sg.2 := fun x hx y hxy =>
          hs.universalsSound v hv sg hsg x hx y
            (c.index_superRoles_sound i hm (mem_of_contains_array hc) x y hxy)
        cases hm2 : acc.2 with
        | some sc =>
          simp only [Id.run_pure]
          refine ⟨h1, fun sc' hsc' g' hg' => ?_⟩
          cases hsc'
          rcases Std.HashSet.mem_insert.mp hg' with heq | h0
          · rw [← beq_iff_eq.mp heq]; exact hgoodSg
          · exact h2 sc hm2 g' h0
        | none =>
          cases hm1 : acc.1 with
          | none =>
            simp only [Id.run_pure]
            refine ⟨?_, fun _ h => by cases h⟩
            intro g0 hg0; cases hg0; exact hgoodSg
          | some g0 =>
            by_cases hne : (sg.2 != g0) = true
            · simp only [hne, ↓reduceIte, Id.run_pure]
              refine ⟨fun g1 hg1 => h1 g1 (hm1.trans hg1), fun sc' hsc' g' hg' => ?_⟩
              cases hsc'
              rcases Std.HashSet.mem_insert.mp hg' with heq | h0
              · rw [← beq_iff_eq.mp heq]; exact hgoodSg
              · rcases Std.HashSet.mem_insert.mp h0 with heq0 | hnil
                · rw [← beq_iff_eq.mp heq0]; exact h1 g0 hm1
                · simp at hnil
            · have hnef : (sg.2 != g0) = false := Bool.eq_false_iff.mpr hne
              simp only [hnef, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
              exact ⟨h1, h2⟩
      · have hcf : (c.index.superRoles.getD r #[]).contains sg.1 = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact ⟨h1, h2⟩
    · intro acc hall hg'
      cases hm2 : acc.2 with
      | some sc =>
        rw [hm2] at hg'; simp only [Id.run_pure] at hg'
        have hmem : g ∈ sc := Std.HashSet.mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp hg')
        exact hall.2 sc hm2 g hmem
      | none =>
        rw [hm2] at hg'
        cases hm1 : acc.1 with
        | some g0 =>
          rw [hm1] at hg'; simp only [Id.run_pure, List.mem_singleton] at hg'
          subst hg'; exact hall.1 g hm1
        | none => rw [hm1] at hg'; simp [Id.run_pure] at hg'

theorem foldl_min_mem (xs : List Nat) (acc : Nat) :
    xs.foldl min acc = acc ∨ xs.foldl min acc ∈ xs := by
  induction xs generalizing acc with
  | nil => exact .inl rfl
  | cons a rest ih =>
    rw [List.foldl_cons]
    rcases ih (min acc a) with h1 | h2
    · by_cases hle : acc ≤ a
      · rw [Nat.min_eq_left hle] at h1 ⊢; exact .inl h1
      · rw [Nat.min_eq_right (Nat.le_of_not_le hle)] at h1 ⊢; exact .inr (by simp [h1])
    · exact .inr (by simp [h2])

theorem array_getD_modify_ne {α : Type} (xs : Array α) (f : α → α) (d : α) {i j : Nat}
    (hne : i ≠ j) : (xs.modify i f).getD j d = xs.getD j d := by
  by_cases hj : j < xs.size
  · have hj' : j < (xs.modify i f).size := by simpa using hj
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj,
      Array.getElem?_eq_getElem hj', Array.getElem_modify_of_ne hne]
  · have hj' : ¬ j < (xs.modify i f).size := by simpa using hj
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hj),
      Array.getElem?_eq_none (Nat.le_of_not_lt hj')]

/-- Local edge-array soundness predicate for node `v` under `(st, scopeOf)`. -/
def EdgesSound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (st : State) (scopeOf : Nat → List Nat) (v : Nat) (edges : Array WitnessEdge) : Prop :=
  (∀ e ∈ edges.toList,
    e.target < st.rep.size ∧ e.group < edges.size ∧
    (∀ x, nodePremise c i st.rep scopeOf v x →
      AtLeast e.count (fun y => holdsOriented i (c.role e.role) x y ∧ holds i y (c.concept e.filler)))) ∧
  (∀ g, (∃ e ∈ edges.toList, e.group = g) →
    ∀ x, nodePremise c i st.rep scopeOf v x →
      ∃ y, ∀ e ∈ edges.toList, e.group = g →
        holdsOriented i (c.role e.role) x y ∧ holds i y (c.concept e.filler) ∧
        nodePremise c i st.rep scopeOf e.target y)

theorem edgesSound_of_extends {c : CoreTBox p} {dm : DatatypeMap} {i : Interpretation dm}
    {st st' : State} {s s' : Nat → List Nat} (hext : ExtendsState st st' s s')
    {v : Nat} (hv : v < st.rep.size) {edges : Array WitnessEdge}
    (he : EdgesSound c i st s v edges) : EdgesSound c i st' s' v edges := by
  refine ⟨?_, ?_⟩
  · intro e hmem
    obtain ⟨htlt, hglt, hcnt⟩ := he.1 e hmem
    exact ⟨Nat.lt_of_lt_of_le htlt hext.sizeLe, hglt,
      fun x hx => hcnt x ((hext.nodePremise_iff hv x).mp hx)⟩
  · intro g hg x hx
    obtain ⟨y, hy⟩ := he.2 g hg x ((hext.nodePremise_iff hv x).mp hx)
    refine ⟨y, fun e hmem hge => ?_⟩
    obtain ⟨htlt, _, _⟩ := he.1 e hmem
    obtain ⟨hr, hf, hnp⟩ := hy e hmem hge
    exact ⟨hr, hf, (hext.nodePremise_iff htlt y).mpr hnp⟩

theorem mergeFunctional_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v : Nat} (hv : v < st.rep.size) :
    let edges := st.mergeFunctional c.index v
    edges.size = (st.out.getD v #[]).size ∧ EdgesSound c i st scopeOf v edges := by
  unfold State.mergeFunctional
  dsimp only
  let P (edges : Array WitnessEdge) : Prop :=
    edges.size = (st.out.getD v #[]).size ∧ EdgesSound c i st scopeOf v edges
  have hinit : P (st.out.getD v #[]) :=
    ⟨rfl, hs.outCountSound v hv, hs.outGroupSound v hv⟩
  apply id_bind_inv P P
  · apply forIn_array_inv (P := P) hinit
    intro rd hrd edges ⟨hsz, hcnt, hgrp⟩
    let groups : Std.HashSet Nat := edges.foldl (init := {}) fun acc edge =>
      if edge.count == 1 && (c.index.superRoles.getD edge.role #[]).contains rd.1 &&
          (st.labels.getD edge.target {}).contains rd.2 then acc.insert edge.group else acc
    have hgroupsSpec : ∀ g ∈ groups, ∃ e ∈ edges.toList,
        e.group = g ∧ e.count = 1 ∧
        (c.index.superRoles.getD e.role #[]).contains rd.1 = true ∧
        (st.labels.getD e.target {}).contains rd.2 = true := by
      let Pg (acc : Std.HashSet Nat) : Prop :=
        ∀ g ∈ acc, ∃ e ∈ edges.toList, e.group = g ∧ e.count = 1 ∧
          (c.index.superRoles.getD e.role #[]).contains rd.1 = true ∧
          (st.labels.getD e.target {}).contains rd.2 = true
      apply foldl_array_inv (P := Pg)
      · intro _ h; simp at h
      · intro acc hacc edge hedge
        by_cases hcond : (edge.count == 1 && (c.index.superRoles.getD edge.role #[]).contains rd.1 &&
            (st.labels.getD edge.target {}).contains rd.2) = true
        · simp only [hcond, ↓reduceIte]
          intro g hg
          rcases Std.HashSet.mem_insert.mp hg with heq | h0
          · have hge : edge.group = g := beq_iff_eq.mp heq
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact ⟨edge, hedge, hge, hcond.1.1, hcond.1.2, hcond.2⟩
          · exact hacc g h0
        · have hcf : (edge.count == 1 && (c.index.superRoles.getD edge.role #[]).contains rd.1 &&
              (st.labels.getD edge.target {}).contains rd.2) = false := Bool.eq_false_iff.mpr hcond
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact hacc
    split
    · rename_i hgtRaw
      have hgt : groups.size > 1 := hgtRaw
      simp only [Id.run_pure]
      let gMin := groups.toArray.foldl min edges.size
      have hgMinLt : gMin < edges.size := by
        have hne : groups.toArray.toList ≠ [] := by
          intro hempty
          have hlen : groups.toList.length = 0 := by
            have := congrArg List.length hempty
            simpa [Std.HashSet.toList_toArray] using this
          have hszg : groups.size = 0 := by rw [← Std.HashSet.length_toList]; exact hlen
          omega
        cases hlst : groups.toArray.toList with
        | nil => exact absurd hlst hne
        | cons g0 tl =>
          have hg0Mem : g0 ∈ groups := by
            have : g0 ∈ groups.toArray.toList := by rw [hlst]; simp
            exact Std.HashSet.mem_toList.mp (by simpa [Std.HashSet.toList_toArray] using this)
          obtain ⟨e0, he0, he0g, _, _, _⟩ := hgroupsSpec g0 hg0Mem
          have hg0Lt : g0 < edges.size := he0g ▸ (hcnt e0 he0).2.1
          have hfoldLe : ∀ (xs : List Nat) (acc : Nat), xs.foldl min acc ≤ acc := by
            intro xs; induction xs with
            | nil => intro acc; exact Nat.le_refl _
            | cons a rest ih => intro acc; exact Nat.le_trans (ih _) (Nat.min_le_left _ _)
          have : gMin ≤ min edges.size g0 := by
            dsimp only [gMin]; rw [← Array.foldl_toList, hlst, List.foldl_cons]
            exact hfoldLe tl _
          have : min edges.size g0 ≤ g0 := Nat.min_le_right _ _
          omega
      change P (edges.map fun edge => if groups.contains edge.group then { edge with group := gMin } else edge)
      refine ⟨by simp [hsz], ?_, ?_⟩
      · intro e' he'
        have he'm : e' ∈ edges.toList.map (fun edge => if groups.contains edge.group then { edge with group := gMin } else edge) := by
          simpa [Array.toList_map] using he'
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'm
        obtain ⟨htlt, hglt, hce⟩ := hcnt e he
        by_cases hc : groups.contains e.group = true
        · simp only [hc, ↓reduceIte, Array.size_map]; exact ⟨htlt, hgMinLt, hce⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Array.size_map]; exact ⟨htlt, hglt, hce⟩
      · intro g ⟨e', he', he'g⟩ x hx
        have he'm : e' ∈ edges.toList.map (fun edge => if groups.contains edge.group then { edge with group := gMin } else edge) := by
          simpa [Array.toList_map] using he'
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he'm
        by_cases hmerge : g = gMin
        · have hne : groups.toList ≠ [] := by
            intro hempty
            have hszg : groups.size = 0 := by rw [← Std.HashSet.length_toList, hempty]; rfl
            omega
          cases hglst : groups.toList with
          | nil => exact absurd hglst hne
          | cons g1 _ =>
            have hg1Mem : g1 ∈ groups := Std.HashSet.mem_toList.mp (by rw [hglst]; simp)
            obtain ⟨e1, he1, he1g, _, hr1, hd1⟩ := hgroupsSpec g1 hg1Mem
            obtain ⟨y1, hy1⟩ := hgrp g1 ⟨e1, he1, he1g⟩ x hx
            have hbound : holds i x (.max 1 (c.role rd.1) (c.concept rd.2)) :=
              hs.functionalSound v hv rd hrd x hx
            have hy1Qual : holdsOriented i (c.role rd.1) x y1 ∧ holds i y1 (c.concept rd.2) := by
              obtain ⟨hr, _, hnp⟩ := hy1 e1 he1 he1g
              have ht1 : e1.target < st.rep.size := (hcnt e1 he1).1
              exact ⟨c.index_superRoles_sound i hm (mem_of_contains_array hr1) x y1 hr,
                hs.labelsSound e1.target ht1 rd.2 (Std.HashSet.contains_iff_mem.mp hd1) y1 hnp⟩
            have hgMinMem : gMin ∈ groups := by
              have hmem := foldl_min_mem groups.toArray.toList edges.size
              rw [Array.foldl_toList] at hmem
              rcases hmem with heq | hlstMem
              · exact absurd heq (Nat.ne_of_lt hgMinLt)
              · exact Std.HashSet.mem_toList.mp (by rw [← Std.HashSet.toList_toArray]; exact hlstMem)
            refine ⟨y1, fun e2 he2 he2g => ?_⟩
            have he2m : e2 ∈ edges.toList.map (fun edge => if groups.contains edge.group then { edge with group := gMin } else edge) := by
              simpa [Array.toList_map] using he2
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp he2m
            by_cases hc2 : groups.contains e.group = true
            · simp only [hc2, ↓reduceIte] at he2g ⊢
              have hgMem : e.group ∈ groups := Std.HashSet.contains_iff_mem.mp hc2
              obtain ⟨eg, heg, hegg, _, hrg, hdg⟩ := hgroupsSpec e.group hgMem
              obtain ⟨yg, hyg⟩ := hgrp e.group ⟨eg, heg, hegg⟩ x hx
              have hygQual : holdsOriented i (c.role rd.1) x yg ∧ holds i yg (c.concept rd.2) := by
                obtain ⟨hr, _, hnp⟩ := hyg eg heg hegg
                have htg : eg.target < st.rep.size := (hcnt eg heg).1
                exact ⟨c.index_superRoles_sound i hm (mem_of_contains_array hrg) x yg hr,
                  hs.labelsSound eg.target htg rd.2 (Std.HashSet.contains_iff_mem.mp hdg) yg hnp⟩
              have heqY : yg = y1 := functionalWitness_eq hbound hygQual hy1Qual
              rw [← heqY]
              exact hyg e he rfl
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at he2g ⊢
              rw [hmerge] at he2g
              rw [← he2g] at hgMinMem
              exact absurd (Std.HashSet.contains_iff_mem.mpr hgMinMem) hc2
        · have he0Not : groups.contains e0.group = false := by
            by_cases hc0 : groups.contains e0.group = true
            · simp only [hc0, ↓reduceIte] at he'g; exact absurd he'g.symm hmerge
            · exact Bool.eq_false_iff.mpr hc0
          simp only [he0Not, Bool.false_eq_true, ↓reduceIte] at he'g
          obtain ⟨y, hy⟩ := hgrp g ⟨e0, he0, he'g⟩ x hx
          refine ⟨y, fun e2 he2 he2g => ?_⟩
          have he2m : e2 ∈ edges.toList.map (fun edge => if groups.contains edge.group then { edge with group := gMin } else edge) := by
            simpa [Array.toList_map] using he2
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp he2m
          by_cases hc2 : groups.contains e.group = true
          · simp only [hc2, ↓reduceIte] at he2g; exact absurd he2g.symm hmerge
          · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at he2g ⊢
            exact hy e he he2g
    · simp only [Id.run_pure]; exact ⟨hsz, hcnt, hgrp⟩
  · intro edges hedges; simp only [Id.run_pure]; exact hedges

theorem refineEdges_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v : Nat} (hv : v < st.rep.size)
    (initial : Array Nat) (hinit : ∀ tp ∈ initial.toList, ∀ x, holds i x (c.concept tp)) :
    let res := st.refineEdges c.index v initial
    ∃ scopeOf',
      StateSoundWith c i spec res.1 scopeOf' ∧
      ExtendsState st res.1 scopeOf scopeOf' ∧
      res.2.size = (st.out.getD v #[]).size ∧
      EdgesSound c i res.1 scopeOf' v res.2 := by
  unfold State.refineEdges
  dsimp only
  let Q (res : State × Array WitnessEdge) : Prop :=
    ∃ scopeOf',
      StateSoundWith c i spec res.1 scopeOf' ∧
      ExtendsState st res.1 scopeOf scopeOf' ∧
      res.2.size = (st.out.getD v #[]).size ∧
      EdgesSound c i res.1 scopeOf' v res.2
  by_cases hemp : (st.functional.getD v #[]).isEmpty = true
  · simp only [hemp, ↓reduceIte]
    let P1 (se : State × Array WitnessEdge) : Prop :=
      ∃ scopeOf',
        StateSoundWith c i spec se.1 scopeOf' ∧
        ExtendsState st se.1 scopeOf scopeOf' ∧
        se.2.size = (st.out.getD v #[]).size ∧
        EdgesSound c i se.1 scopeOf' v se.2
    refine id_bind_inv P1 Q ?_ ?_
    · apply forIn_range_inv (P := P1)
      · exact ⟨scopeOf, hs, ExtendsState.refl st scopeOf, rfl, hs.outCountSound v hv, hs.outGroupSound v hv⟩
      · intro idx _ hidxLt ⟨s, edges⟩ ⟨sc, hsS, hext, hsz, hcnt, hgrp⟩
        have hidxLt' : idx < edges.size := by rw [hsz]; exact hidxLt
        have hedgeMem : edges[idx]! ∈ edges.toList := by
          rw [getElem!_pos edges idx hidxLt']; exact Array.getElem_mem_toList hidxLt'
        let edge := edges[idx]!
        let scope := s.scopeFor c.index v edge.role
        split
        · simp only [Id.run_pure]
          exact ⟨sc, hsS, hext, hsz, hcnt, hgrp⟩
        · simp only [Id.run_pure]
          obtain ⟨sc', hs', hext', htlt, htrep, htsc⟩ :=
            ensureWitness_sound c i spec hsS edge.filler scope initial hinit
          let target := (s.ensureWitness edge.filler scope initial).1
          let next := (s.ensureWitness edge.filler scope initial).2
          have hv' : v < s.rep.size := Nat.lt_of_lt_of_le hv hext.sizeLe
          have hedges' := edgesSound_of_extends hext' hv' ⟨hcnt, hgrp⟩
          refine ⟨sc', hs', hext.trans hext', by simp [hsz], ?_, ?_⟩
          · intro e' he'
            change e' ∈ (edges.set! idx { edge with target }).toList at he'
            obtain ⟨k, hklt, rfl⟩ := List.mem_iff_getElem.mp he'
            have hklt' : k < edges.size := by simpa [Array.length_toList] using hklt
            have hkset : k < (edges.set! idx { edge with target }).size := by simpa using hklt'
            have hgetK : (edges.set! idx { edge with target }).toList[k] =
                if idx = k then { edge with target } else edges[k] := by
              rw [Array.getElem_toList]
              simp only [Array.set!, Array.setIfInBounds, hidxLt', ↓reduceDIte, Array.getElem_set]
            dsimp only
            rw [hgetK]
            by_cases hik : idx = k
            · subst hik
              simp only [↓reduceIte]
              obtain ⟨_, hglt, hce⟩ := hedges'.1 edge hedgeMem
              exact ⟨htlt, by simpa using hglt, hce⟩
            · simp only [hik, ↓reduceIte]
              have hmemk : edges[k] ∈ edges.toList := Array.getElem_mem_toList hklt'
              obtain ⟨htk, hgk, hck⟩ := hedges'.1 edges[k] hmemk
              exact ⟨htk, by simpa using hgk, hck⟩
          · intro g ⟨e', he', he'g⟩ x hx
            change e' ∈ (edges.set! idx { edge with target }).toList at he'
            obtain ⟨k, hklt, rfl⟩ := List.mem_iff_getElem.mp he'
            have hklt' : k < edges.size := by simpa [Array.length_toList] using hklt
            have hgetK : (edges.set! idx { edge with target }).toList[k] =
                if idx = k then { edge with target } else edges[k] := by
              rw [Array.getElem_toList]
              simp only [Array.set!, Array.setIfInBounds, hidxLt', ↓reduceDIte, Array.getElem_set]
            have hgk_eq : edges[k].group = g := by
              rw [hgetK] at he'g
              by_cases hik : idx = k
              · subst hik; simp only [↓reduceIte] at he'g
                simpa [edge, getElem!_pos edges idx hidxLt'] using he'g
              · simp only [hik, ↓reduceIte] at he'g; exact he'g
            obtain ⟨y, hy⟩ := hedges'.2 g ⟨edges[k], Array.getElem_mem_toList hklt', hgk_eq⟩ x hx
            refine ⟨y, fun e2 he2 he2g => ?_⟩
            change e2 ∈ (edges.set! idx { edge with target }).toList at he2
            obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp he2
            have hjlt' : j < edges.size := by simpa [Array.length_toList] using hjlt
            have hgetJ : (edges.set! idx { edge with target }).toList[j] =
                if idx = j then { edge with target } else edges[j] := by
              rw [Array.getElem_toList]
              simp only [Array.set!, Array.setIfInBounds, hidxLt', ↓reduceDIte, Array.getElem_set]
            rw [hgetJ] at he2g ⊢
            by_cases hij : idx = j
            · subst hij
              simp only [↓reduceIte] at he2g ⊢
              obtain ⟨hr, hf, _⟩ := hy edge hedgeMem he2g
              refine ⟨hr, hf, ?_⟩
              refine ⟨by change holds i y (c.concept (next.rep.getD target 0)); rw [htrep]; exact hf, fun gf hgf => ?_⟩
              rw [htsc] at hgf
              have hscS := scopeFor_sound c i hm spec hsS hv' hgf
              exact hscS x ((hext'.nodePremise_iff hv' x).mp hx) y hr
            · simp only [hij, ↓reduceIte] at he2g ⊢
              exact hy edges[j] (Array.getElem_mem_toList hjlt') he2g
    · intro se hse; simp only [Id.run_pure]; exact hse
  · have hempf : (st.functional.getD v #[]).isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hempf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hmergeSz, hmergeSound⟩ := mergeFunctional_sound c i hm spec hs hv
    let edges0 := st.mergeFunctional c.index v
    let Pgrp (groups : Std.HashMap Nat (Array Nat)) : Prop :=
      ∀ kv ∈ groups.toList, kv.2.size > 0 ∧
        ∀ idx ∈ kv.2.toList, idx < edges0.size ∧ edges0[idx]!.group = kv.1
    refine id_bind_inv Pgrp Q ?_ ?_
    · apply forIn_range_inv (P := Pgrp)
      · intro kv hkv; simp at hkv
      · intro idx _ hidxLt groups hgrps
        simp only [Id.run_pure]
        intro ⟨g, mems⟩ hkv
        have hget : (groups.alter edges0[idx]!.group (fun ids => some ((ids.getD #[]).push idx)))[g]? = some mems :=
          Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hkv
        rw [Std.HashMap.getElem?_alter] at hget
        by_cases heqg : (edges0[idx]!.group == g) = true
        · simp only [heqg, ↓reduceIte, Option.some.injEq] at hget
          subst hget
          have hgeq : edges0[idx]!.group = g := beq_iff_eq.mp heqg
          refine ⟨by simp, fun j hj => ?_⟩
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hj
          rcases hj with h0 | rfl
          · cases hprev : groups[edges0[idx]!.group]? with
            | none => simp [hprev] at h0
            | some prev =>
              simp only [hprev, Option.getD_some] at h0
              have hpm := (hgrps (edges0[idx]!.group, prev)
                (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hprev)).2 j h0
              exact ⟨hpm.1, hpm.2.trans hgeq⟩
          · exact ⟨hidxLt, hgeq⟩
        · simp only [heqg, Bool.false_eq_true, ↓reduceIte] at hget
          exact hgrps (g, mems) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget)
    · intro groups hgrps
      let P2 (se : State × Array WitnessEdge) : Prop :=
        ∃ scopeOf',
          StateSoundWith c i spec se.1 scopeOf' ∧
          ExtendsState st se.1 scopeOf scopeOf' ∧
          se.2.size = edges0.size ∧
          (∀ k, k < edges0.size →
            se.2[k]!.role = edges0[k]!.role ∧ se.2[k]!.filler = edges0[k]!.filler ∧
            se.2[k]!.count = edges0[k]!.count ∧ se.2[k]!.group = edges0[k]!.group) ∧
          EdgesSound c i se.1 scopeOf' v se.2
      refine id_bind_inv P2 Q ?_ ?_
      · apply forIn_hashMap_inv (P := P2)
        · exact ⟨scopeOf, hs, ExtendsState.refl st scopeOf, rfl,
            fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, hmergeSound⟩
        · intro ⟨g, members⟩ hgm ⟨s, edges⟩ ⟨sc, hsS, hext, hsz, hsame, hcnt, hgrp⟩
          obtain ⟨hmemPos, hmemSpec⟩ := hgrps (g, members) hgm
          have hv' : v < s.rep.size := Nat.lt_of_lt_of_le hv hext.sizeLe
          have hfirstIdx : members[0]! < edges0.size ∧ edges0[members[0]!]!.group = g := by
            have h0lt : 0 < members.size := hmemPos
            have h0mem : members[0]! ∈ members.toList := by
              rw [getElem!_pos members 0 h0lt]; exact Array.getElem_mem_toList h0lt
            exact hmemSpec members[0]! h0mem
          let first := edges[members[0]!]!
          -- Invariant for (seed, required) loop over members
          let Psr (sr : Nat × Std.HashSet Nat) : Prop :=
            (∃ idx ∈ members.toList, sr.1 = edges[idx]!.filler) ∧
            (∀ h ∈ sr.2, ∃ idx ∈ members.toList,
              h = edges[idx]!.filler ∨ h ∈ (s.scopeFor c.index v edges[idx]!.role).toList)
          refine id_bind_inv Psr (stepInv P2) ?_ ?_
          · apply forIn_array_inv (P := Psr)
            · refine ⟨⟨members[0]!, ?_, rfl⟩, fun _ h => by simp at h⟩
              rw [getElem!_pos members 0 hmemPos]; exact Array.getElem_mem_toList hmemPos
            · intro idx hidx ⟨seed, req⟩ ⟨⟨k0, hk0, hseed0⟩, hreq0⟩
              let req1 := req.insert edges[idx]!.filler
              let seed1 := min seed edges[idx]!.filler
              have hseed1 : ∃ k ∈ members.toList, seed1 = edges[k]!.filler := by
                dsimp only at hseed0
                by_cases hle : seed ≤ edges[idx]!.filler
                · exact ⟨k0, hk0, by dsimp only [seed1]; rw [Nat.min_eq_left hle, hseed0]⟩
                · exact ⟨idx, hidx, Nat.min_eq_right (Nat.le_of_not_le hle)⟩
              have hreq1 : ∀ h ∈ req1, ∃ k ∈ members.toList,
                  h = edges[k]!.filler ∨ h ∈ (s.scopeFor c.index v edges[k]!.role).toList := by
                intro h hh
                rcases Std.HashSet.mem_insert.mp hh with heq | h0
                · exact ⟨idx, hidx, .inl (beq_iff_eq.mp heq).symm⟩
                · exact hreq0 h h0
              let Preq (rset : Std.HashSet Nat) : Prop :=
                ∀ h ∈ rset, ∃ k ∈ members.toList,
                  h = edges[k]!.filler ∨ h ∈ (s.scopeFor c.index v edges[k]!.role).toList
              refine id_bind_inv Preq (stepInv Psr) ?_ ?_
              · apply forIn_array_inv (P := Preq) hreq1
                intro gf hgf rset hrset
                simp only [Id.run_pure]
                intro h hh
                rcases Std.HashSet.mem_insert.mp hh with heq | h0
                · exact ⟨idx, hidx, .inr (by rw [← beq_iff_eq.mp heq]; exact hgf)⟩
                · exact hrset h h0
              · intro rset hrset; simp only [Id.run_pure]; exact ⟨hseed1, hrset⟩
          · intro ⟨seed, required⟩ ⟨⟨kSeed, hkSeed, hseedEq⟩, hreqSpec⟩
            dsimp only at hseedEq
            split
            · simp only [Id.run_pure]
              exact ⟨sc, hsS, hext, hsz, hsame, hcnt, hgrp⟩
            · let scope := ((required.toList.filter (· != seed)).mergeSort (· ≤ ·)).toArray
              obtain ⟨sc', hs', hext', htlt, htrep, htsc⟩ :=
                ensureWitness_sound c i spec hsS seed scope initial hinit
              let target := (s.ensureWitness seed scope initial).1
              let next := (s.ensureWitness seed scope initial).2
              have hedges' := edgesSound_of_extends hext' hv' ⟨hcnt, hgrp⟩
              -- For any x satisfying nodePremise v x and any y witnessing group g in `edges`,
              -- y satisfies nodePremise target y!
              have htargetPrem : ∀ x, nodePremise c i next.rep sc' v x →
                  ∀ y, (∀ e ∈ edges.toList, e.group = g →
                    holdsOriented i (c.role e.role) x y ∧ holds i y (c.concept e.filler) ∧
                    nodePremise c i next.rep sc' e.target y) →
                  nodePremise c i next.rep sc' target y := by
                intro x hx y hy
                have hmemEdge : ∀ idx ∈ members.toList,
                    edges[idx]! ∈ edges.toList ∧ edges[idx]!.group = g := by
                  intro idx hidx
                  obtain ⟨hidxLt, hidxG⟩ := hmemSpec idx hidx
                  have hidxLt' : idx < edges.size := hsz ▸ hidxLt
                  refine ⟨by rw [getElem!_pos edges idx hidxLt']; exact Array.getElem_mem_toList hidxLt', ?_⟩
                  rw [(hsame idx hidxLt).2.2.2]; exact hidxG
                refine ⟨?_, ?_⟩
                · rw [htrep, hseedEq]
                  obtain ⟨heMem, heG⟩ := hmemEdge kSeed hkSeed
                  exact (hy edges[kSeed]! heMem heG).2.1
                · intro gf hgf
                  rw [htsc] at hgf
                  have hgf1 : gf ∈ required.toList.filter (· != seed) :=
                    (List.mergeSort_perm _ _).mem_iff.mp hgf
                  have hgf2 : gf ∈ required := Std.HashSet.mem_toList.mp (List.mem_filter.mp hgf1).1
                  obtain ⟨k, hk, hcase⟩ := hreqSpec gf hgf2
                  obtain ⟨heMem, heG⟩ := hmemEdge k hk
                  obtain ⟨hr, hf, _⟩ := hy edges[k]! heMem heG
                  rcases hcase with rfl | hscMem
                  · exact hf
                  · exact scopeFor_sound c i hm spec hsS hv' hscMem x ((hext'.nodePremise_iff hv' x).mp hx) y hr
              -- Loop modifying edges at indices in members
              let Pmod (ed : Array WitnessEdge) : Prop :=
                ed.size = edges0.size ∧
                (∀ k, k < edges0.size →
                  ed[k]!.role = edges0[k]!.role ∧ ed[k]!.filler = edges0[k]!.filler ∧
                  ed[k]!.count = edges0[k]!.count ∧ ed[k]!.group = edges0[k]!.group) ∧
                (∀ k, k < edges0.size → ed[k]! = edges[k]! ∨
                  (edges0[k]!.group = g ∧ ed[k]! = { edges[k]! with target := target }))
              refine id_bind_inv Pmod (stepInv P2) ?_ ?_
              · apply forIn_array_inv (P := Pmod) ⟨hsz, hsame, fun _ _ => .inl rfl⟩
                intro idx hidx ed ⟨hesz, hesame, healt⟩
                simp only [Id.run_pure]
                obtain ⟨hidxLt, hidxG⟩ := hmemSpec idx hidx
                have hidxLt' : idx < ed.size := hesz ▸ hidxLt
                refine ⟨by simp [hesz], ?_, ?_⟩
                · intro k hk
                  have hk' : k < ed.size := hesz ▸ hk
                  by_cases hik : idx = k
                  · subst hik
                    rw [getElem!_pos (ed.modify idx _) idx (by simp [hk']), Array.getElem_modify_self]
                    have hpos : ed[idx] = ed[idx]! := (getElem!_pos ed idx hk').symm
                    rw [hpos]; exact hesame idx hk
                  · rw [getElem!_pos (ed.modify idx _) k (by simp [hk']), Array.getElem_modify_of_ne hik]
                    have hpos : ed[k] = ed[k]! := (getElem!_pos ed k hk').symm
                    rw [hpos]; exact hesame k hk
                · intro k hk
                  have hk' : k < ed.size := hesz ▸ hk
                  by_cases hik : idx = k
                  · subst hik
                    right
                    refine ⟨hidxG, ?_⟩
                    rw [getElem!_pos (ed.modify idx _) idx (by simp [hk']), Array.getElem_modify_self]
                    have hpos : ed[idx] = ed[idx]! := (getElem!_pos ed idx hk').symm
                    rw [hpos]
                    rcases healt idx hk with h0 | ⟨_, h1⟩
                    · rw [h0]
                    · rw [h1]
                  · rw [getElem!_pos (ed.modify idx _) k (by simp [hk']), Array.getElem_modify_of_ne hik]
                    have hpos : ed[k] = ed[k]! := (getElem!_pos ed k hk').symm
                    rw [hpos]; exact healt k hk
              · intro ed ⟨hesz, hesame, healt⟩
                simp only [Id.run_pure]
                refine ⟨sc', hs', hext.trans hext', hesz, hesame, ?_, ?_⟩
                · intro e' he'
                  obtain ⟨k, hklt, rfl⟩ := List.mem_iff_getElem.mp he'
                  have hk0 : k < edges0.size := by rw [← hesz]; simpa [Array.length_toList] using hklt
                  have hkE : k < edges.size := hsz ▸ hk0
                  have hpos : ed[k] = ed[k]! := (getElem!_pos ed k (hesz ▸ hk0)).symm
                  have hposE : edges[k] = edges[k]! := (getElem!_pos edges k hkE).symm
                  simp only [Array.getElem_toList]
                  rw [hpos]
                  have hekMem : edges[k]! ∈ edges.toList := by rw [← hposE]; exact Array.getElem_mem_toList hkE
                  obtain ⟨htk, hgk, hck⟩ := hedges'.1 edges[k]! hekMem
                  have hgkEd : edges[k]!.group < ed.size := by rw [hesz, ← hsz]; exact hgk
                  rcases healt k hk0 with h0 | ⟨_, h1⟩
                  · rw [h0]; exact ⟨htk, hgkEd, hck⟩
                  · rw [h1]; exact ⟨htlt, hgkEd, hck⟩
                · intro g' ⟨e', he', he'g⟩ x hx
                  obtain ⟨k, hklt, rfl⟩ := List.mem_iff_getElem.mp he'
                  have hk0 : k < edges0.size := by rw [← hesz]; simpa [Array.length_toList] using hklt
                  have hkE : k < edges.size := hsz ▸ hk0
                  have hpos : ed[k] = ed[k]! := (getElem!_pos ed k (hesz ▸ hk0)).symm
                  have hposE : edges[k] = edges[k]! := (getElem!_pos edges k hkE).symm
                  have hgkE : edges[k]!.group = g' := by
                    simp only [Array.getElem_toList] at he'g
                    rw [hpos] at he'g
                    rw [(hsame k hk0).2.2.2, ← (hesame k hk0).2.2.2]; exact he'g
                  have hekMem : edges[k]! ∈ edges.toList := by rw [← hposE]; exact Array.getElem_mem_toList hkE
                  obtain ⟨y, hy⟩ := hedges'.2 g' ⟨edges[k]!, hekMem, hgkE⟩ x hx
                  refine ⟨y, fun e2 he2 he2g => ?_⟩
                  obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp he2
                  have hj0 : j < edges0.size := by rw [← hesz]; simpa [Array.length_toList] using hjlt
                  have hjE : j < edges.size := hsz ▸ hj0
                  have hposj : ed[j] = ed[j]! := (getElem!_pos ed j (hesz ▸ hj0)).symm
                  have hposEj : edges[j] = edges[j]! := (getElem!_pos edges j hjE).symm
                  have hejMem : edges[j]! ∈ edges.toList := by rw [← hposEj]; exact Array.getElem_mem_toList hjE
                  simp only [Array.getElem_toList] at he2g ⊢
                  rw [hposj] at he2g ⊢
                  have hgjE : edges[j]!.group = g' := by
                    rw [(hsame j hj0).2.2.2, ← (hesame j hj0).2.2.2]; exact he2g
                  rcases healt j hj0 with h0 | ⟨hg0eq, h1⟩
                  · rw [h0]; exact hy edges[j]! hejMem hgjE
                  · rw [h1]
                    obtain ⟨hr, hf, _⟩ := hy edges[j]! hejMem hgjE
                    have hg'eq : g' = g := by rw [← hgjE, (hsame j hj0).2.2.2, hg0eq]
                    subst hg'eq
                    exact ⟨hr, hf, htargetPrem x hx y hy⟩
      · intro ⟨s, edges⟩ ⟨sc, hsS, hext, hsz, _, hes⟩
        simp only [Id.run_pure]
        exact ⟨sc, hsS, hext, hsz.trans hmergeSz, hes⟩

theorem replaceEdges_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v : Nat} (hv : v < st.rep.size)
    {edges : Array WitnessEdge} (hsz : edges.size = (st.out.getD v #[]).size)
    (he : EdgesSound c i st scopeOf v edges) :
    StateSoundWith c i spec (st.replaceEdges v edges) scopeOf ∧
    (st.replaceEdges v edges).rep = st.rep ∧
    (st.replaceEdges v edges).out.getD v #[] = edges := by
  unfold State.replaceEdges
  dsimp only
  let st0 : State := { st with out := st.out.set! v edges }
  have hst0 : StateSoundWith c i spec st0 scopeOf ∧ st0.rep = st.rep ∧ st0.out.getD v #[] = edges := by
    have hvOut : v < st.out.size := hs.outSize ▸ hv
    have houtV : st0.out.getD v #[] = edges := by
      simp [st0, Array.set!, Array.getD_eq_getD_getElem?, hvOut]
    refine ⟨{ hs with
      outSize := by simp [st0, hs.outSize]
      outCountSound := by
        intro u hu e hmem
        by_cases huv : u = v
        · subst huv; rw [houtV] at hmem ⊢; exact he.1 e hmem
        · have houtU : st0.out.getD u #[] = st.out.getD u #[] := by
            simp [st0, Array.set!, Array.getD_eq_getD_getElem?, show v ≠ u from fun h => huv h.symm]
          rw [houtU] at hmem ⊢; exact hs.outCountSound u hu e hmem
      outGroupSound := by
        intro u hu g hg x hx
        by_cases huv : u = v
        · subst huv; rw [houtV] at hg ⊢; exact he.2 g hg x hx
        · have houtU : st0.out.getD u #[] = st.out.getD u #[] := by
            simp [st0, Array.set!, Array.getD_eq_getD_getElem?, show v ≠ u from fun h => huv h.symm]
          rw [houtU] at hg ⊢; exact hs.outGroupSound u hu g hg x hx
    }, rfl, houtV⟩
  let P (s : State) : Prop :=
    StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.out.getD v #[] = edges
  refine id_bind_inv P P ?_ ?_
  · apply forIn_range_inv (P := P) hst0
    intro idx _ hidxLt s ⟨hsS, hrep, houtV⟩
    have hedgeMem : edges[idx]! ∈ edges.toList := by
      rw [getElem!_pos edges idx hidxLt]; exact Array.getElem_mem_toList hidxLt
    let edge := edges[idx]!
    let old := (st.out.getD v #[])[idx]!
    split
    · simp only [Id.run_pure]; exact ⟨hsS, hrep, houtV⟩
    · -- Step 1: optional filter of inn[old.target]
      have hfilter : ∀ (s1 : State), StateSoundWith c i spec s1 scopeOf → s1.rep = st.rep →
          s1.out.getD v #[] = edges →
          let s2 := { s1 with inn := s1.inn.modify old.target (·.filter (· != (old.role, v))) }
          StateSoundWith c i spec s2 scopeOf ∧ s2.rep = st.rep ∧ s2.out.getD v #[] = edges := by
        intro s1 hs1 hrep1 hout1
        refine ⟨{ hs1 with
          innSize := by simp [hs1.innSize]
          innSound := by
            intro w hw rv hrv
            by_cases hwo : old.target = w
            · subst hwo
              have hw' : old.target < s1.inn.size := hs1.innSize ▸ hw
              have hw'' : old.target < (s1.inn.modify old.target (·.filter (· != (old.role, v)))).size := by
                simpa using hw'
              have hget : (s1.inn.modify old.target (·.filter (· != (old.role, v)))).getD old.target #[] =
                  (s1.inn.getD old.target #[]).filter (· != (old.role, v)) := by
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw'', Option.getD_some,
                    Array.getElem_modify_self, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw',
                    Option.getD_some]
              rw [hget] at hrv
              have hmem0 : rv ∈ (s1.inn.getD old.target #[]).toList := by
                have := (Array.mem_toList_iff.mp hrv)
                rw [Array.mem_filter] at this
                exact Array.mem_toList_iff.mpr this.1
              exact hs1.innSound old.target hw rv hmem0
            · rw [array_getD_modify_ne _ _ _ hwo] at hrv
              exact hs1.innSound w hw rv hrv
        }, hrep1, hout1⟩
      -- Step 2: conditional push of (edge.role, v) to inn[edge.target]
      have hpush : ∀ (s1 : State), StateSoundWith c i spec s1 scopeOf → s1.rep = st.rep →
          s1.out.getD v #[] = edges →
          let s2 := { s1 with inn := s1.inn.modify edge.target (fun inc =>
            if inc.contains (edge.role, v) then inc else inc.push (edge.role, v)) }
          StateSoundWith c i spec s2 scopeOf ∧ s2.rep = st.rep ∧ s2.out.getD v #[] = edges := by
        intro s1 hs1 hrep1 hout1
        refine ⟨{ hs1 with
          innSize := by simp [hs1.innSize]
          innSound := by
            intro w hw rv hrv
            by_cases hwe : edge.target = w
            · subst hwe
              have hw' : edge.target < s1.inn.size := hs1.innSize ▸ hw
              have hw'' : edge.target < (s1.inn.modify edge.target (fun inc =>
                  if inc.contains (edge.role, v) then inc else inc.push (edge.role, v))).size := by
                simpa using hw'
              have hget : (s1.inn.modify edge.target (fun inc =>
                  if inc.contains (edge.role, v) then inc else inc.push (edge.role, v))).getD edge.target #[] =
                  if (s1.inn.getD edge.target #[]).contains (edge.role, v) then s1.inn.getD edge.target #[]
                  else (s1.inn.getD edge.target #[]).push (edge.role, v) := by
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw'', Option.getD_some,
                    Array.getElem_modify_self, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw',
                    Option.getD_some]
              rw [hget] at hrv
              by_cases hc : (s1.inn.getD edge.target #[]).contains (edge.role, v) = true
              · simp only [hc, ↓reduceIte] at hrv; exact hs1.innSound edge.target hw rv hrv
              · simp only [hc, Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hrv
                rcases hrv with h0 | heq
                · exact hs1.innSound edge.target hw rv h0
                · cases heq
                  refine ⟨hrep1 ▸ hv, fun x hx => ?_⟩
                  obtain ⟨y, hy⟩ := he.2 edge.group ⟨edge, hedgeMem, rfl⟩ x (hrep1 ▸ hx)
                  obtain ⟨hr, _, hnp⟩ := hy edge hedgeMem rfl
                  exact ⟨y, hr, hrep1 ▸ hnp⟩
            · rw [array_getD_modify_ne _ _ _ hwe] at hrv
              exact hs1.innSound w hw rv hrv
        }, hrep1, hout1⟩
      split
      · simp only [Id.run_pure]
        have hf := hfilter s hsS hrep houtV
        exact hpush _ hf.1 hf.2.1 hf.2.2
      · simp only [Id.run_pure]
        exact hpush s hsS hrep houtV
  · intro s hs'; simp only [Id.run_pure]; exact hs'

/-- Soundness of batched incoming-edge additions waiting to be flushed by `State.applyInnBatch`. -/
def InnAddSound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (rep : Array Nat) (scopeOf : Nat → List Nat)
    (innAdd : Std.HashMap Nat (Array (Nat × Nat))) : Prop :=
  ∀ w r u, (r, u) ∈ (innAdd.getD w #[]).toList →
    w < rep.size ∧ u < rep.size ∧
    ∀ x, nodePremise c i rep scopeOf u x →
      ∃ y, holdsOriented i (c.role r) x y ∧ nodePremise c i rep scopeOf w y

theorem innAddSound_of_extends {c : CoreTBox p} {dm : DatatypeMap} {i : Interpretation dm}
    {st st' : State} {sc sc' : Nat → List Nat} (hext : ExtendsState st st' sc sc')
    {innAdd : Std.HashMap Nat (Array (Nat × Nat))}
    (h : InnAddSound c i st.rep sc innAdd) :
    InnAddSound c i st'.rep sc' innAdd := by
  intro w r u hmem
  obtain ⟨hw, hu, hwit⟩ := h w r u hmem
  refine ⟨Nat.lt_of_lt_of_le hw hext.sizeLe, Nat.lt_of_lt_of_le hu hext.sizeLe, fun x hx => ?_⟩
  obtain ⟨y, hr, hy⟩ := hwit x ((hext.nodePremise_iff hu x).mp hx)
  exact ⟨y, hr, (hext.nodePremise_iff hw y).mpr hy⟩

theorem setOut_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v : Nat} (hv : v < st.rep.size)
    {edges : Array WitnessEdge} (he : EdgesSound c i st scopeOf v edges) :
    let st0 : State := { st with out := st.out.set! v edges }
    StateSoundWith c i spec st0 scopeOf ∧ st0.out.getD v #[] = edges := by
  dsimp only
  have hvOut : v < st.out.size := hs.outSize ▸ hv
  have houtV : ({ st with out := st.out.set! v edges } : State).out.getD v #[] = edges := by
    simp [Array.set!, Array.getD_eq_getD_getElem?, hvOut]
  refine ⟨{ hs with
    outSize := by simp [hs.outSize]
    outCountSound := by
      intro u hu e hmem
      by_cases huv : u = v
      · subst huv; rw [houtV] at hmem ⊢; exact he.1 e hmem
      · have houtU : (st.out.set! v edges).getD u #[] = st.out.getD u #[] := by
          simp [Array.set!, Array.getD_eq_getD_getElem?, show v ≠ u from fun h => huv h.symm]
        rw [houtU] at hmem ⊢; exact hs.outCountSound u hu e hmem
    outGroupSound := by
      intro u hu g hg x hx
      by_cases huv : u = v
      · subst huv; rw [houtV] at hg ⊢; exact he.2 g hg x hx
      · have houtU : (st.out.set! v edges).getD u #[] = st.out.getD u #[] := by
          simp [Array.set!, Array.getD_eq_getD_getElem?, show v ≠ u from fun h => huv h.symm]
        rw [houtU] at hg ⊢; exact hs.outGroupSound u hu g hg x hx
  }, houtV⟩

theorem applyInnBatch_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf)
    (innRem : Std.HashMap Nat (Std.HashSet (Nat × Nat)))
    {innAdd : Std.HashMap Nat (Array (Nat × Nat))}
    (hadd : InnAddSound c i st.rep scopeOf innAdd) :
    StateSoundWith c i spec (st.applyInnBatch innRem innAdd) scopeOf := by
  unfold State.applyInnBatch
  dsimp only
  let InnOk (inn : Array (Array (Nat × Nat))) : Prop :=
    inn.size = st.rep.size ∧
    ∀ w, w < st.rep.size → ∀ rv, rv ∈ (inn.getD w #[]).toList →
      rv.2 < st.rep.size ∧
      ∀ x, nodePremise c i st.rep scopeOf rv.2 x →
        ∃ y, holdsOriented i (c.role rv.1) x y ∧ nodePremise c i st.rep scopeOf w y
  have hinit : InnOk st.inn := ⟨hs.innSize, hs.innSound⟩
  refine id_bind_inv InnOk (fun s => StateSoundWith c i spec s scopeOf) ?_ ?_
  · apply forIn_hashMap_inv (P := InnOk) hinit
    intro ⟨w0, rem⟩ _ inn ⟨hsz, hsnd⟩
    simp only [Id.run_pure]
    refine ⟨by simp [hsz], fun w hw rv hrv => ?_⟩
    by_cases hww : w0 = w
    · subst hww
      have hw' : w0 < inn.size := hsz ▸ hw
      have hw'' : w0 < (inn.modify w0 (·.filter fun p => !rem.contains p)).size := by simpa using hw'
      have hget : (inn.modify w0 (·.filter fun p => !rem.contains p)).getD w0 #[] =
          (inn.getD w0 #[]).filter fun p => !rem.contains p := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw'', Option.getD_some,
            Array.getElem_modify_self, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw',
            Option.getD_some]
      rw [hget] at hrv
      have hmem0 : rv ∈ (inn.getD w0 #[]).toList := by
        have := Array.mem_toList_iff.mp hrv
        rw [Array.mem_filter] at this
        exact Array.mem_toList_iff.mpr this.1
      exact hsnd w0 hw rv hmem0
    · rw [array_getD_modify_ne _ _ _ hww] at hrv
      exact hsnd w hw rv hrv
  · intro inn1 hinn1
    refine id_bind_inv InnOk (fun s => StateSoundWith c i spec s scopeOf) ?_ ?_
    · apply forIn_hashMap_inv (P := InnOk) hinn1
      intro ⟨w0, adds⟩ hkv inn ⟨hsz, hsnd⟩
      simp only [Id.run_pure]
      have haddsEq : innAdd.getD w0 #[] = adds := by
        have hget : innAdd[w0]? = some adds := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hkv
        rw [Std.HashMap.getD_eq_getD_getElem?, hget, Option.getD_some]
      have haddsSnd : ∀ rv, rv ∈ adds.toList →
          rv.2 < st.rep.size ∧
          ∀ x, nodePremise c i st.rep scopeOf rv.2 x →
            ∃ y, holdsOriented i (c.role rv.1) x y ∧ nodePremise c i st.rep scopeOf w0 y := by
        intro ⟨r, u⟩ hmem
        have := hadd w0 r u (haddsEq ▸ hmem)
        exact ⟨this.2.1, this.2.2⟩
      refine ⟨by simp [hsz], fun w hw rv hrv => ?_⟩
      by_cases hww : w0 = w
      · subst hww
        have hw' : w0 < inn.size := hsz ▸ hw
        have hget : ∀ (f : Array (Nat × Nat) → Array (Nat × Nat)),
            (inn.modify w0 f).getD w0 #[] = f (inn.getD w0 #[]) := fun f => by
          have hw'' : w0 < (inn.modify w0 f).size := by simpa using hw'
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw'', Option.getD_some,
              Array.getElem_modify_self, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw',
              Option.getD_some]
        rw [hget] at hrv
        by_cases hsmall : (inn.getD w0 #[]).size + adds.size ≤ 16
        · simp only [hsmall, ↓reduceIte] at hrv
          have hfold : ∀ (arr : Array (Nat × Nat)), (∀ x ∈ arr.toList, x.2 < st.rep.size ∧
              ∀ o, nodePremise c i st.rep scopeOf x.2 o →
                ∃ y, holdsOriented i (c.role x.1) o y ∧ nodePremise c i st.rep scopeOf w0 y) →
              ∀ x ∈ (adds.foldl (init := arr) fun inc p => if inc.contains p then inc else inc.push p).toList,
              x.2 < st.rep.size ∧
              ∀ o, nodePremise c i st.rep scopeOf x.2 o →
                ∃ y, holdsOriented i (c.role x.1) o y ∧ nodePremise c i st.rep scopeOf w0 y := by
            intro arr harr
            rw [← Array.foldl_toList]
            have : ∀ (xs : List (Nat × Nat)), (∀ p ∈ xs, p.2 < st.rep.size ∧
                ∀ o, nodePremise c i st.rep scopeOf p.2 o →
                  ∃ y, holdsOriented i (c.role p.1) o y ∧ nodePremise c i st.rep scopeOf w0 y) →
                ∀ (a : Array (Nat × Nat)), (∀ x ∈ a.toList, x.2 < st.rep.size ∧
                  ∀ o, nodePremise c i st.rep scopeOf x.2 o →
                    ∃ y, holdsOriented i (c.role x.1) o y ∧ nodePremise c i st.rep scopeOf w0 y) →
                ∀ x ∈ (xs.foldl (fun inc p => if inc.contains p then inc else inc.push p) a).toList,
                x.2 < st.rep.size ∧
                ∀ o, nodePremise c i st.rep scopeOf x.2 o →
                  ∃ y, holdsOriented i (c.role x.1) o y ∧ nodePremise c i st.rep scopeOf w0 y := by
              intro xs
              induction xs with
              | nil => intro _ a ha; exact ha
              | cons hd tl ih =>
                intro hxs a ha
                simp only [List.foldl_cons]
                apply ih (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
                split
                · exact ha
                · intro x hx
                  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                  rcases hx with h0 | rfl
                  · exact ha x h0
                  · exact hxs x List.mem_cons_self
            exact this adds.toList haddsSnd arr harr
          exact hfold (inn.getD w0 #[]) (fun x hx => hsnd w0 hw x hx) rv hrv
        · simp only [hsmall, ↓reduceIte] at hrv
          have hfold : ∀ (xs : List (Nat × Nat)), (∀ p ∈ xs, p.2 < st.rep.size ∧
              ∀ o, nodePremise c i st.rep scopeOf p.2 o →
                ∃ y, holdsOriented i (c.role p.1) o y ∧ nodePremise c i st.rep scopeOf w0 y) →
              ∀ (acc : Array (Nat × Nat) × Std.HashSet (Nat × Nat)),
              (∀ x ∈ acc.1.toList, x.2 < st.rep.size ∧
                ∀ o, nodePremise c i st.rep scopeOf x.2 o →
                  ∃ y, holdsOriented i (c.role x.1) o y ∧ nodePremise c i st.rep scopeOf w0 y) →
              ∀ x ∈ (xs.foldl (fun (inc, seen) p =>
                if seen.contains p then (inc, seen) else (inc.push p, seen.insert p)) acc).1.toList,
              x.2 < st.rep.size ∧
              ∀ o, nodePremise c i st.rep scopeOf x.2 o →
                ∃ y, holdsOriented i (c.role x.1) o y ∧ nodePremise c i st.rep scopeOf w0 y := by
            intro xs
            induction xs with
            | nil => intro _ acc hacc; exact hacc
            | cons hd tl ih =>
              intro hxs ⟨inc, seen⟩ hacc
              simp only [List.foldl_cons]
              apply ih (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
              split
              · exact hacc
              · intro x hx
                simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                rcases hx with h0 | rfl
                · exact hacc x h0
                · exact hxs x List.mem_cons_self
          rw [← Array.foldl_toList] at hrv
          exact hfold adds.toList haddsSnd _ (fun x hx => hsnd w0 hw x hx) rv hrv
      · rw [array_getD_modify_ne _ _ _ hww] at hrv
        exact hsnd w hw rv hrv
    · intro inn2 ⟨hsz2, hsnd2⟩
      simp only [Id.run_pure]
      exact { hs with innSize := hsz2, innSound := hsnd2 }

theorem disjunctionIndex_refutes_isDisj (t : Table) {i d : Nat}
    (h : d ∈ ((DisjunctionIndex.build t).refutes.getD i #[]).toList) :
    ∃ l r, t.nodes[d]? = some (.disj l r) := by
  let P (st : Array (Array Nat) × Array (Array Nat)) : Prop :=
    ∀ idx d', d' ∈ (st.2.getD idx #[]).toList → ∃ l r, t.nodes[d']? = some (.disj l r)
  have hall : ∀ idx d', d' ∈ ((DisjunctionIndex.build t).refutes.getD idx #[]).toList →
      ∃ l r, t.nodes[d']? = some (.disj l r) := by
    unfold DisjunctionIndex.build
    dsimp only
    refine id_bind_inv P (fun (res : DisjunctionIndex) =>
      ∀ idx d', d' ∈ (res.refutes.getD idx #[]).toList → ∃ l r, t.nodes[d']? = some (.disj l r)) ?_
      (fun st hst => by simp only [Id.run_pure]; exact hst)
    apply forIn_range_inv (P := P)
    · intro idx d' hm
      have : (Array.replicate t.nodes.size (#[] : Array Nat)).getD idx #[] = #[] := by
        by_cases hlt : idx < t.nodes.size <;> simp [Array.getD_eq_getD_getElem?, hlt]
      rw [this] at hm; simp at hm
    · intro k _ hklt st hst
      cases hnk : t.nodes.getD k .top with
      | disj l r =>
        have hget : t.nodes[k]? = some (.disj l r) := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hklt, Option.getD_some] at hnk
          rw [Array.getElem?_eq_getElem hklt, hnk]
        let Pi (s : Array (Array Nat) × Std.HashSet Nat × Array Nat) : Prop :=
          ∀ idx d', d' ∈ (s.1.getD idx #[]).toList → ∃ l' r', t.nodes[d']? = some (.disj l' r')
        refine id_bind_inv Pi (stepInv P) ?_ ?_
        · apply forIn_array_inv (P := Pi) hst
          intro d' _ s hs'
          split
          · split
            · rename_i nd _
              simp only [Id.run_pure]
              intro idx d'' hm
              rcases (mem_getD_modify_push s.1 nd idx k d'').mp hm with h0 | ⟨rfl, rfl, _⟩
              · exact hs' idx d'' h0
              · exact ⟨l, r, hget⟩
            · simp only [Id.run_pure]; exact hs'
          · simp only [Id.run_pure]; exact hs'
        · intro r hr; simp only [Id.run_pure]; exact hr
      | _ => simp only [Id.run_pure]; exact hst
  exact hall i d h

theorem resolveUnits_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v : Nat} (hv : v < st.rep.size)
    (clauses : Array Nat)
    (hdisj : ∀ d ∈ clauses.toList, ∃ l r, c.table.nodes[d]? = some (.disj l r)) :
    StateSoundWith c i spec (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st) scopeOf ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).rep = st.rep ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).nodeOf = st.nodeOf ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).labels = st.labels ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).labelList = st.labelList ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).out = st.out ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).inn = st.inn ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).loops = st.loops ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).universals = st.universals ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).functional = st.functional ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).disjWatch = st.disjWatch := by
  unfold resolveUnits
  dsimp only
  let P (s : State) : Prop :=
    StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.nodeOf = st.nodeOf ∧
    s.labels = st.labels ∧ s.labelList = st.labelList ∧ s.out = st.out ∧
    s.inn = st.inn ∧ s.loops = st.loops ∧ s.universals = st.universals ∧
    s.functional = st.functional ∧ s.disjWatch = st.disjWatch
  refine id_bind_inv P P ?_ (fun s hs' => by simp only [Id.run_pure]; exact hs')
  apply forIn_array_inv (P := P) ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro d hdMem s ⟨hsS, hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc, hdw⟩
  by_cases hc : (st.labels.getD v {}).contains d = true
  · simp only [hc, ↓reduceIte]
    have hdIn : d ∈ st.labels.getD v {} := Std.HashSet.contains_iff_mem.mp hc
    have hpu : ∀ x, nodePremise c i st.rep scopeOf v x →
        match propagateUnit (DisjunctionIndex.build c.table) (st.labels.getD v {}) d with
        | some (some a) => holds i x (c.concept a)
        | some none => False
        | none => True := fun x hx =>
      propagateUnit_sound c i x (st.labels.getD v {}) d
        (fun j hj => hs.labelsSound v hv j hj x hx) (hdisj d hdMem) (hs.labelsSound v hv d hdIn x hx)
    cases hres : propagateUnit (DisjunctionIndex.build c.table) (st.labels.getD v {}) d with
    | none =>
      simp only [Id.run_pure]
      exact ⟨hsS, hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc, hdw⟩
    | some opt =>
      cases opt with
      | some a =>
        simp only [Id.run_pure]
        refine ⟨{ hsS with queueSound := (workQueue_push_sound
            (P := fun u l => u < s.rep.size ∧ ∀ x, nodePremise c i s.rep scopeOf u x → holds i x (c.concept l))
            hsS.queueSound.1 hsS.queueSound.2
            ⟨hrep ▸ hv, fun x hx => by have h := hpu x (hrep ▸ hx); rw [hres] at h; exact h⟩) },
          hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc, hdw⟩
      | none =>
        simp only [Id.run_pure]
        refine ⟨{ hsS with
          clashedSize := by simp [hsS.clashedSize]
          clashedSound := by
            intro u hu hcl x hx
            by_cases huv : u = v
            · subst huv
              have h := hpu x (hrep ▸ hx); rw [hres] at h; exact h
            · have hne : v ≠ u := fun h => huv h.symm
              have hget : (s.clashed.set! v true).getD u false = s.clashed.getD u false := by
                simp [Array.set!, Array.getD_eq_getD_getElem?, hne]
              rw [hget] at hcl
              exact hsS.clashedSound u hu hcl x hx
        }, hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc, hdw⟩
  · have hcf : (st.labels.getD v {}).contains d = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
    exact ⟨hsS, hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc, hdw⟩

theorem addWitnessed_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {st : State} {scopeOf : Nat → List Nat}
    (labV : Std.HashSet Nat) {adds : WorkQueue} {v ρ f : Nat}
    (hv : v < st.rep.size)
    (hadds : adds.nodes.size = adds.labels.size ∧
      ∀ k, k < adds.nodes.size → adds.nodes[k]! < st.rep.size ∧
        (∀ x, nodePremise c i st.rep scopeOf adds.nodes[k]! x → holds i x (c.concept adds.labels[k]!)))
    (hwit : ∀ x, nodePremise c i st.rep scopeOf v x →
      ∃ y, holdsOriented i (c.role ρ) x y ∧ holds i y (c.concept f)) :
    let res := addWitnessed c.index (witnessedRestrictions c (DisjunctionIndex.build c.table)) labV adds v ρ f
    res.nodes.size = res.labels.size ∧
    ∀ k, k < res.nodes.size → res.nodes[k]! < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf res.nodes[k]! x → holds i x (c.concept res.labels[k]!)) := by
  unfold addWitnessed
  dsimp only
  let P (acc : WorkQueue) : Prop :=
    acc.nodes.size = acc.labels.size ∧
    ∀ k, k < acc.nodes.size → acc.nodes[k]! < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf acc.nodes[k]! x → holds i x (c.concept acc.labels[k]!))
  split
  · simp only [Id.run_pure]; exact hadds
  · refine id_bind_inv P P ?_ (fun acc hacc => by simp only [Id.run_pure]; exact hacc)
    apply forIn_array_inv (P := P) hadds
    intro r hr acc hacc
    refine id_bind_inv P (stepInv P) ?_ (fun acc' hacc' => by simp only [Id.run_pure]; exact hacc')
    apply forIn_array_inv (P := P) hacc
    intro lbl hlbl acc' hacc'
    split
    · simp only [Id.run_pure]
      exact workQueue_push_sound
        (P := fun u l => u < st.rep.size ∧ ∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept l))
        hacc'.1 hacc'.2
        ⟨hv, fun x hx => by
          obtain ⟨y, hxy, hfy⟩ := hwit x hx
          exact witnessedRestrictions_sound c (DisjunctionIndex.build c.table) i hlbl x
            ⟨y, c.index_superRoles_sound i hm hr x y hxy, hfy⟩⟩
    · simp only [Id.run_pure]; exact hacc'

theorem replayWitness_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {adds : WorkQueue} {v ρ w : Nat}
    (hv : v < st.rep.size) (hw : w < st.rep.size)
    (hadds : adds.nodes.size = adds.labels.size ∧
      ∀ k, k < adds.nodes.size → adds.nodes[k]! < st.rep.size ∧
        (∀ x, nodePremise c i st.rep scopeOf adds.nodes[k]! x → holds i x (c.concept adds.labels[k]!)))
    (hedge : ∀ x, nodePremise c i st.rep scopeOf v x →
      ∃ y, holdsOriented i (c.role ρ) x y ∧ nodePremise c i st.rep scopeOf w y) :
    let res := replayWitness c.table c.index (witnessedRestrictions c (DisjunctionIndex.build c.table)) st adds v ρ w
    res.nodes.size = res.labels.size ∧
    ∀ k, k < res.nodes.size → res.nodes[k]! < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf res.nodes[k]! x → holds i x (c.concept res.labels[k]!)) := by
  unfold replayWitness
  dsimp only
  let P (acc : WorkQueue) : Prop :=
    acc.nodes.size = acc.labels.size ∧
    ∀ k, k < acc.nodes.size → acc.nodes[k]! < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf acc.nodes[k]! x → holds i x (c.concept acc.labels[k]!))
  refine id_bind_inv P P ?_ (fun acc hacc => by simp only [Id.run_pure]; exact hacc)
  apply forIn_array_inv (P := P) hadds
  intro j hj acc hacc
  have hacc1 : P (addWitnessed c.index (witnessedRestrictions c (DisjunctionIndex.build c.table))
      (st.labels.getD v {}) acc v ρ j) :=
    addWitnessed_sound c i hm (st.labels.getD v {}) hv hacc (fun x hx => by
      obtain ⟨y, hxy, hwy⟩ := hedge x hx
      exact ⟨y, hxy, hs.labelListSound hw hj y hwy⟩)
  cases hnd : c.table.nodes.getD j .top with
  | all r g =>
    by_cases hc : ((c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).contains r &&
        !(st.labels.getD v {}).contains g) = true
    · simp only [hc, ↓reduceIte, Id.run_pure]
      have hcr : (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).contains r = true :=
        (Bool.and_eq_true_iff.mp hc).1
      exact workQueue_push_sound
        (P := fun u l => u < st.rep.size ∧ ∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept l))
        hacc1.1 hacc1.2
        ⟨hv, fun x hx => by
          obtain ⟨y, hxy, hwy⟩ := hedge x hx
          have hjy := hs.labelListSound hw hj y hwy
          have hjlt : j < c.table.nodes.size := by
            apply Classical.byContradiction; intro hge
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd
          have hok := c.wf.nodes j hjlt
          unfold Table.NodeOK at hok
          have hnj : c.table.nodes[j]? = some (.all r g) := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjlt, Option.getD_some] at hnd
            rw [Array.getElem?_eq_getElem hjlt, hnd]
          rw [hnj] at hok
          cases hcj : c.table.concepts[j]? with
          | none => rw [hcj] at hok; exact absurd hok id
          | some cj =>
            rw [hcj] at hok
            obtain ⟨_, rr, cg, hrr, hcg, rfl⟩ := hok
            rw [c.concept_eq_of_getElem? hcj] at hjy
            rw [c.concept_eq_of_getElem? hcg]
            apply hjy x
            rw [← c.role_eq_of_getElem? hrr]
            have hsub := c.index_superRoles_sound i hm (mem_of_contains_array hcr) y x
            apply hsub
            have hρlt : ρ < c.table.roles.size := by
              apply Classical.byContradiction; intro hnot
              have hge : c.table.roles.size ≤ ρ := Nat.le_of_not_lt hnot
              have hisz : c.index.inverse.size = c.table.roles.size := by simp [CoreTBox.index]
              have hinv : c.index.inverse.getD ρ ρ = ρ := by
                simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hisz ▸ hge)]
              rw [hinv] at hcr
              have hssz : c.index.superRoles.size = c.table.roles.size := by simp [CoreTBox.index]
              have hem : c.index.superRoles.getD ρ #[] = #[] := by
                simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hssz ▸ hge)]
              rw [hem] at hcr; simp at hcr
            exact (holdsOriented_index_inverse c i hρlt y x).mpr hxy⟩
    · have hcf : ((c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).contains r &&
          !(st.labels.getD v {}).contains g) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc1
  | _ => simp only [Id.run_pure]; exact hacc1

theorem propagateClashes_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    (fuel : Nat) (pending : List Nat) (st : State) (scopeOf : Nat → List Nat)
    (hs : StateSoundWith c i spec st scopeOf)
    (hpend : ∀ v ∈ pending, v < st.rep.size ∧ st.clashed.getD v false = true) :
    StateSoundWith c i spec (propagateClashes c.table fuel pending st) scopeOf ∧
    (propagateClashes c.table fuel pending st).rep = st.rep := by
  induction fuel generalizing pending st with
  | zero => exact ⟨hs, rfl⟩
  | succ fuel ih =>
    cases pending with
    | nil => exact ⟨hs, rfl⟩
    | cons v rest =>
      unfold propagateClashes
      dsimp only
      obtain ⟨hvLt, hvCl⟩ := hpend v (by simp)
      have hvUnsat : ∀ x, ¬ nodePremise c i st.rep scopeOf v x :=
        hs.clashedSound v hvLt hvCl
      let P (sp : State × List Nat) : Prop :=
        StateSoundWith c i spec sp.1 scopeOf ∧ sp.1.rep = st.rep ∧ sp.1.nodeOf = st.nodeOf ∧
        sp.1.disjWatch = st.disjWatch ∧
        (∀ u ∈ sp.2, u < sp.1.rep.size ∧ sp.1.clashed.getD u false = true)
      have hpred : P (((st.inn.getD v #[]).map Prod.snd ++ st.nominalWatch.getD v #[]).foldl
          (init := (st, rest)) fun (s, pend) u =>
            if !s.clashed.getD u false then ({ s with clashed := s.clashed.set! u true }, u :: pend)
            else (s, pend)) := by
        apply foldl_array_inv (P := P)
        · exact ⟨hs, rfl, rfl, rfl, fun u hu => hpend u (by simp [hu])⟩
        · intro ⟨s, pend⟩ ⟨hsS, hrep, hno, hdw, hp⟩ u hu
          have huSpec : u < st.rep.size ∧ (∀ x, nodePremise c i st.rep scopeOf u x → False) := by
            simp only [Array.toList_append, List.mem_append] at hu
            rcases hu with h1 | h2
            · simp only [Array.toList_map] at h1
              obtain ⟨⟨ρ, u'⟩, hmem, rfl⟩ := List.mem_map.mp h1
              obtain ⟨hult, hinn⟩ := hs.innSound v hvLt (ρ, u') hmem
              exact ⟨hult, fun x hx => by
                obtain ⟨y, _, hvy⟩ := hinn x hx; exact hvUnsat y hvy⟩
            · obtain ⟨_, hult, hnw⟩ := hs.nominalWatchSound v u h2
              exact ⟨hult, fun x hx => hvUnsat x (hnw x hx)⟩
          by_cases hcl : s.clashed.getD u false = true
          · simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hsS, hrep, hno, hdw, hp⟩
          · have hclf : s.clashed.getD u false = false := Bool.eq_false_iff.mpr hcl
            simp only [hclf, Bool.not_false, ↓reduceIte]
            have huLt' : u < s.clashed.size := by rw [hsS.clashedSize, hrep]; exact huSpec.1
            refine ⟨{ hsS with
              clashedSize := by simp [hsS.clashedSize]
              clashedSound := by
                intro w hw hclw x hx
                by_cases huw : u = w
                · subst huw; exact huSpec.2 x (hrep ▸ hx)
                · have hget : (s.clashed.set! u true).getD w false = s.clashed.getD w false := by
                    simp [Array.set!, Array.getD_eq_getD_getElem?, huw]
                  rw [hget] at hclw
                  exact hsS.clashedSound w hw hclw x hx
            }, hrep, hno, hdw, ?_⟩
            intro w hw
            rcases List.mem_cons.mp hw with rfl | htl
            · refine ⟨hrep ▸ huSpec.1, ?_⟩
              simp [Array.set!, Array.getD_eq_getD_getElem?, huLt']
            · obtain ⟨hwlt, hwcl⟩ := hp w htl
              refine ⟨hwlt, ?_⟩
              by_cases huw : u = w
              · subst huw
                simp [Array.set!, Array.getD_eq_getD_getElem?, huLt']
              · simpa [Array.set!, Array.getD_eq_getD_getElem?, huw] using hwcl
      -- Step 2: foldl over st1.disjWatch.getD v #[]
      have hdisj : ∀ (st1 : State) (pending1 : List Nat), P (st1, pending1) →
          P ((st1.disjWatch.getD v #[]).foldl (init := (st1, pending1)) fun (s, pend) (u, disj) =>
            if s.clashed.getD u false then (s, pend)
            else match c.table.nodes.getD disj .top with
            | .disj l r =>
              let surviving := if s.nodeOf[l]? == some v then r else l
              if (s.nodeOf[surviving]?).any (s.clashed.getD · false) then
                ({ s with clashed := s.clashed.set! u true }, u :: pend)
              else if !(s.labels.getD u {}).contains surviving then
                ({ s with queue := s.queue.push u surviving }, pend)
              else (s, pend)
            | _ => (s, pend)) := by
        intro st1 pending1 hstep1
        apply foldl_array_inv (P := P) hstep1
        intro ⟨s, pend⟩ ⟨hsS, hrep, hno, hdw, hp⟩ ⟨u, disj⟩ hud
        have hud0 : (u, disj) ∈ (st.disjWatch.getD v #[]).toList := hstep1.2.2.2.1 ▸ hud
        by_cases hclu : s.clashed.getD u false = true
        · simp only [hclu, ↓reduceIte]; exact ⟨hsS, hrep, hno, hdw, hp⟩
        · have hcluf : s.clashed.getD u false = false := Bool.eq_false_iff.mpr hclu
          simp only [hcluf, Bool.false_eq_true, ↓reduceIte]
          cases hnd : c.table.nodes.getD disj .top with
          | disj l r =>
            obtain ⟨_, huLt, hdH, hlrNode⟩ := hs.disjWatchSound v u disj hud0
            have hdisjLt : disj < c.table.nodes.size := by
              apply Classical.byContradiction; intro hge
              simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd
            have hok := c.wf.nodes disj hdisjLt
            unfold Table.NodeOK at hok
            have hndj : c.table.nodes[disj]? = some (.disj l r) := by
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hdisjLt, Option.getD_some] at hnd
              rw [Array.getElem?_eq_getElem hdisjLt, hnd]
            rw [hndj] at hok
            have hlor : ∀ x, nodePremise c i st.rep scopeOf u x →
                holds i x (c.concept l) ∨ holds i x (c.concept r) := by
              intro x hx
              have hd := hdH x hx
              cases hcd : c.table.concepts[disj]? with
              | none => rw [hcd] at hok; exact absurd hok id
              | some cd =>
                rw [hcd] at hok
                obtain ⟨_, _, cl, cr, hcl, hcr, rfl⟩ := hok
                rw [c.concept_eq_of_getElem? hcd] at hd
                rw [c.concept_eq_of_getElem? hcl, c.concept_eq_of_getElem? hcr]
                exact hd
            let surviving := if s.nodeOf[l]? == some v then r else l
            have hsurv : ∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept surviving) := by
              intro x hx
              have hdisjOr := hlor x hx
              dsimp only [surviving]
              by_cases hl : (s.nodeOf[l]? == some v) = true
              · simp only [hl, ↓reduceIte]
                have hlv : st.nodeOf[l]? = some v := hno ▸ beq_iff_eq.mp hl
                obtain ⟨_, hrepL, hscL⟩ := hs.nodeOfSound l v hlv
                rcases hdisjOr with hxl | hxr
                · exact absurd ⟨by simpa [hrepL] using hxl, by simp [hscL]⟩ (hvUnsat x)
                · exact hxr
              · have hlf : (s.nodeOf[l]? == some v) = false := Bool.eq_false_iff.mpr hl
                simp only [hlf, Bool.false_eq_true, ↓reduceIte]
                have hrv : st.nodeOf[r]? = some v := by
                  rcases hlrNode l r hnd with h1 | h2
                  · rw [← hno] at h1; rw [h1] at hlf; simp at hlf
                  · exact h2
                obtain ⟨_, hrepR, hscR⟩ := hs.nodeOfSound r v hrv
                rcases hdisjOr with hxl | hxr
                · exact hxl
                · exact absurd ⟨by simpa [hrepR] using hxr, by simp [hscR]⟩ (hvUnsat x)
            have hstepSurv : ∀ (surv : Nat),
                (∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept surv)) →
                P (if (s.nodeOf[surv]?).any (s.clashed.getD · false) then
                    ({ s with clashed := s.clashed.set! u true }, u :: pend)
                  else if !(s.labels.getD u {}).contains surv then
                    ({ s with queue := s.queue.push u surv }, pend)
                  else (s, pend)) := by
              intro surv hsurv'
              by_cases hsurvCl : (s.nodeOf[surv]?).any (s.clashed.getD · false) = true
              · simp only [hsurvCl, ↓reduceIte]
                have huUnsat : ∀ x, ¬ nodePremise c i s.rep scopeOf u x := by
                  intro x hx
                  cases hns : s.nodeOf[surv]? with
                  | none => simp [hns] at hsurvCl
                  | some w =>
                    rw [hns] at hsurvCl; simp only [Option.any_some] at hsurvCl
                    obtain ⟨hwLt, hwRep, hwSc⟩ := hsS.nodeOfSound surv w hns
                    have hsx := hsurv' x (hrep ▸ hx)
                    exact hsS.clashedSound w hwLt hsurvCl x ⟨by simpa [hwRep] using hsx, by simp [hwSc]⟩
                have huLt' : u < s.clashed.size := by rw [hsS.clashedSize, hrep]; exact huLt
                refine ⟨{ hsS with
                  clashedSize := by simp [hsS.clashedSize]
                  clashedSound := by
                    intro w hw hclw x hx
                    by_cases huw : u = w
                    · subst huw; exact huUnsat x hx
                    · have hget : (s.clashed.set! u true).getD w false = s.clashed.getD w false := by
                        simp [Array.set!, Array.getD_eq_getD_getElem?, huw]
                      rw [hget] at hclw
                      exact hsS.clashedSound w hw hclw x hx
                }, hrep, hno, hdw, ?_⟩
                intro w hw
                rcases List.mem_cons.mp hw with rfl | htl
                · refine ⟨hrep ▸ huLt, ?_⟩
                  simp [Array.set!, Array.getD_eq_getD_getElem?, huLt']
                · obtain ⟨hwlt, hwcl⟩ := hp w htl
                  refine ⟨hwlt, ?_⟩
                  by_cases huw : u = w
                  · subst huw
                    simp [Array.set!, Array.getD_eq_getD_getElem?, huLt']
                  · simpa [Array.set!, Array.getD_eq_getD_getElem?, huw] using hwcl
              · have hsurvClf : (s.nodeOf[surv]?).any (s.clashed.getD · false) = false :=
                  Bool.eq_false_iff.mpr hsurvCl
                simp only [hsurvClf, Bool.false_eq_true, ↓reduceIte]
                by_cases hlabS : (s.labels.getD u {}).contains surv = true
                · simp only [hlabS, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨hsS, hrep, hno, hdw, hp⟩
                · have hlabSf : (s.labels.getD u {}).contains surv = false :=
                    Bool.eq_false_iff.mpr hlabS
                  simp only [hlabSf, Bool.not_false, ↓reduceIte]
                  refine ⟨{ hsS with queueSound := (workQueue_push_sound
                      (P := fun u' l => u' < s.rep.size ∧ ∀ x, nodePremise c i s.rep scopeOf u' x → holds i x (c.concept l))
                      hsS.queueSound.1 hsS.queueSound.2
                      ⟨hrep ▸ huLt, fun x hx => hsurv' x (hrep ▸ hx)⟩) }, hrep, hno, hdw, hp⟩
            exact hstepSurv surviving hsurv
          | _ => exact ⟨hsS, hrep, hno, hdw, hp⟩
      obtain ⟨hs2, hrep2, _, _, hp2⟩ := hdisj _ _ hpred
      have hrec := ih _ _ hs2 hp2
      exact ⟨hrec.1, hrec.2.trans hrep2⟩

theorem closeClashes_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) :
    StateSoundWith c i spec (st.closeClashes c.table c.index) scopeOf ∧
    (st.closeClashes c.table c.index).rep = st.rep := by
  unfold State.closeClashes
  dsimp only
  let isNom (k : Nat) : Bool := match c.table.nodes.getD k .top with | .atom (.nom _ true) => true | _ => false
  have hisNom : ∀ k, isNom k = true → ∃ a, c.concept k = .nom a true := by
    intro k hk
    dsimp only [isNom] at hk
    cases hnd : c.table.nodes.getD k .top with
    | atom cpt =>
      cases cpt with
      | nom a pos =>
        cases pos with
        | true =>
          have hklt : k < c.table.nodes.size := by
            apply Classical.byContradiction; intro hge
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd
          have hok := c.wf.nodes k hklt
          unfold Table.NodeOK at hok
          have hnk : c.table.nodes[k]? = some (.atom (.nom a true)) := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hklt, Option.getD_some] at hnd
            rw [Array.getElem?_eq_getElem hklt, hnd]
          rw [hnk] at hok
          cases hck : c.table.concepts[k]? with
          | none => rw [hck] at hok; exact absurd hok id
          | some ck =>
            rw [hck] at hok
            exact ⟨a, by rw [c.concept_eq_of_getElem? hck, hok]⟩
        | false => simp [hnd] at hk
      | _ => simp [hnd] at hk
    | _ => simp [hnd] at hk
  let P (s : State) : Prop :=
    StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.out = st.out ∧
    s.labels = st.labels ∧ s.labelList = st.labelList ∧ s.nodeOf = st.nodeOf ∧
    s.universals = st.universals ∧ s.loops = st.loops
  have hclashSet : ∀ (s : State) (v : Nat), P s → v < s.rep.size →
      (∀ x, ¬ nodePremise c i s.rep scopeOf v x) →
      P { s with clashed := s.clashed.set! v true } := by
    intro s v ⟨hsS, hrep, hout, hlab, hll, hno, huniv, hlo⟩ hv hunsat
    refine ⟨{ hsS with
      clashedSize := by simp [hsS.clashedSize]
      clashedSound := by
        intro u hu hcl x hx
        by_cases huv : u = v
        · subst huv; exact hunsat x hx
        · have hne : v ≠ u := fun h => huv h.symm
          have hget : (s.clashed.set! v true).getD u false = s.clashed.getD u false := by
            simp [Array.set!, Array.getD_eq_getD_getElem?, hne]
          rw [hget] at hcl
          exact hsS.clashedSound u hu hcl x hx
    }, hrep, hout, hlab, hll, hno, huniv, hlo⟩
  have hfinish : ∀ sFinal, P sFinal →
      StateSoundWith c i spec
        (if (!sFinal.clashed.any id) = true then pure (f := Id) sFinal
         else pure (f := Id) (propagateClashes c.table (sFinal.rep.size + 1)
           ((List.range sFinal.rep.size).filter (sFinal.clashed.getD · false)) sFinal)).run scopeOf ∧
      (if (!sFinal.clashed.any id) = true then pure (f := Id) sFinal
       else pure (f := Id) (propagateClashes c.table (sFinal.rep.size + 1)
         ((List.range sFinal.rep.size).filter (sFinal.clashed.getD · false)) sFinal)).run.rep = st.rep := by
    intro sFinal ⟨hsF, hrepF, _, _, _, _, _, _⟩
    split
    · simp only [Id.run_pure]; exact ⟨hsF, hrepF⟩
    · simp only [Id.run_pure]
      have hpend : ∀ v ∈ (List.range sFinal.rep.size).filter (sFinal.clashed.getD · false),
          v < sFinal.rep.size ∧ sFinal.clashed.getD v false = true := by
        intro v hv
        obtain ⟨hvR, hvCl⟩ := List.mem_filter.mp hv
        exact ⟨List.mem_range.mp hvR, hvCl⟩
      have hprop := propagateClashes_sound c i spec (sFinal.rep.size + 1) _ sFinal scopeOf hsF hpend
      exact ⟨hprop.1, hprop.2.trans hrepF⟩
  split
  · refine id_bind_inv P (fun s => StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep) ?_ hfinish
    apply forIn_range_inv (P := P) ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro v _ hvLt s0 hs0
    have hAfter1 : ∀ (s1 : State), P s1 →
        stepInv P (if (c.table.nodes.any fun nd => match nd with | .max _ _ _ => true | _ => false) = true then
          do
            let mut st := s1
            for upper in st.labelList.getD v #[] do
              let .max m r d := c.table.nodes.getD upper .top | continue
              let lab := st.labels.getD v {}
              if m == 0 && (st.loops.getD v {}).contains r && lab.contains d then
                st := { st with clashed := st.clashed.set! v true }
              for (edge : WitnessEdge) in st.out.getD v #[] do
                if !(c.index.superRoles.getD edge.role #[]).contains r then continue
                let forced := if m == 0 then (st.labels.getD edge.target {}).contains d
                  else edge.filler == d ||
                    (st.nodeOf[edge.filler]?).any (fun w => (st.labels.getD w {}).contains d) ||
                    (st.scopeFor c.index v edge.role).contains d
                if decide (edge.count > m) && forced then st := { st with clashed := st.clashed.set! v true }
            pure (ForInStep.yield st)
        else pure (ForInStep.yield s1) : Id _).run := by
      intro s1 hs1
      split
      · refine id_bind_inv P (stepInv P) ?_ (fun s2 hs2 => by simp only [Id.run_pure]; exact hs2)
        apply forIn_array_inv (P := P) hs1
        intro upper hupper s hsS
        have hupper0 : upper ∈ (st.labelList.getD v #[]).toList := hs1.2.2.2.2.1 ▸ hupper
        cases hnd : c.table.nodes.getD upper .top with
        | max m r d =>
          have hupperLt : upper < c.table.nodes.size := by
            apply Classical.byContradiction; intro hge
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd
          have hok := c.wf.nodes upper hupperLt
          unfold Table.NodeOK at hok
          have hnu : c.table.nodes[upper]? = some (.max m r d) := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hupperLt, Option.getD_some] at hnd
            rw [Array.getElem?_eq_getElem hupperLt, hnd]
          rw [hnu] at hok
          have hmaxH : ∀ x, nodePremise c i st.rep scopeOf v x →
              ¬ AtLeast (m + 1) (fun y => holdsOriented i (c.role r) x y ∧ holds i y (c.concept d)) := by
            intro x hx
            have hu := hs.labelListSound hvLt hupper0 x hx
            cases hcu : c.table.concepts[upper]? with
            | none => rw [hcu] at hok; exact absurd hok id
            | some cu =>
              rw [hcu] at hok
              obtain ⟨_, rr, cd, hrr, hcd, rfl⟩ := hok
              rw [c.concept_eq_of_getElem? hcu] at hu
              rw [c.role_eq_of_getElem? hrr, c.concept_eq_of_getElem? hcd]
              exact hu
          -- First check loop clash (m == 0 ∧ loop r ∧ d ∈ lab)
          have hsAfterLoop : P (if (m == 0 && (s.loops.getD v {}).contains r && (s.labels.getD v {}).contains d) = true
              then { s with clashed := s.clashed.set! v true } else s) := by
            by_cases hlc : (m == 0 && (s.loops.getD v {}).contains r && (s.labels.getD v {}).contains d) = true
            · simp only [hlc, ↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq] at hlc
              obtain ⟨⟨hm0, hrLoop⟩, hdLab⟩ := hlc
              subst hm0
              apply hclashSet s v hsS (hsS.2.1 ▸ hvLt)
              intro x hx
              have hx0 := hsS.2.1 ▸ hx
              have hxx := hsS.1.loopsSound v (hsS.2.1 ▸ hvLt) r (Std.HashSet.contains_iff_mem.mp hrLoop) x hx
              have hdx := hsS.1.labelsSound v (hsS.2.1 ▸ hvLt) d (Std.HashSet.contains_iff_mem.mp hdLab) x hx
              exact hmaxH x hx0 ⟨[x], rfl, by simp, by simp [hxx, hdx]⟩
            · have hlcf : (m == 0 && (s.loops.getD v {}).contains r && (s.labels.getD v {}).contains d) = false :=
                Bool.eq_false_iff.mpr hlc
              simp only [hlcf, Bool.false_eq_true, ↓reduceIte]; exact hsS
          -- Now inner loop over edges
          have hloopInner : ∀ (sA : State), P sA →
              P (ForIn.forIn (m := Id) (sA.out.getD v #[]) sA fun edge sB =>
                if !((c.index.superRoles.getD edge.role #[]).contains r) then pure (ForInStep.yield sB)
                else
                  let forced := if m == 0 then (sB.labels.getD edge.target {}).contains d
                    else edge.filler == d ||
                      (sB.nodeOf[edge.filler]?).any (fun w => (sB.labels.getD w {}).contains d) ||
                      (sB.scopeFor c.index v edge.role).contains d
                  if decide (edge.count > m) && forced then
                    pure (ForInStep.yield { sB with clashed := sB.clashed.set! v true })
                  else pure (ForInStep.yield sB)).run := by
            intro sA hsA
            apply forIn_array_inv (P := P) hsA
            intro edge hedge sB hsB
            have hedge0 : edge ∈ (st.out.getD v #[]).toList := hsA.2.2.1 ▸ hedge
            by_cases hsub : (c.index.superRoles.getD edge.role #[]).contains r = true
            · simp only [hsub, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hcf : (decide (edge.count > m) &&
                  (if m == 0 then (sB.labels.getD edge.target {}).contains d
                    else edge.filler == d ||
                      (sB.nodeOf[edge.filler]?).any (fun w => (sB.labels.getD w {}).contains d) ||
                      (sB.scopeFor c.index v edge.role).contains d)) = true
              · simp only [hcf, ↓reduceIte, Id.run_pure]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcf
                obtain ⟨hgtM, hforced⟩ := hcf
                apply hclashSet sB v hsB (hsB.2.1 ▸ hvLt)
                intro x hx
                have hx0 := hsB.2.1 ▸ hx
                by_cases hm0 : m = 0
                · subst hm0
                  simp only [beq_self_eq_true, ↓reduceIte] at hforced
                  obtain ⟨y, hy⟩ := hs.outGroupSound v hvLt edge.group ⟨edge, hedge0, rfl⟩ x hx0
                  obtain ⟨hrE, _, hnpT⟩ := hy edge hedge0 rfl
                  have htlt : edge.target < st.rep.size := (hs.outCountSound v hvLt edge hedge0).1
                  have hrR := c.index_superRoles_sound i hm (mem_of_contains_array hsub) x y hrE
                  have hdY := hs.labelsSound edge.target htlt d
                    (Std.HashSet.contains_iff_mem.mp (hsB.2.2.2.1 ▸ hforced)) y hnpT
                  exact hmaxH x hx0 ⟨[y], rfl, by simp, by simp [hrR, hdY]⟩
                · have hm0f : (m == 0) = false := beq_false_of_ne hm0
                  simp only [hm0f, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hforced
                  have hcnt := (hs.outCountSound v hvLt edge hedge0).2.2 x hx0
                  have hcntM1 : AtLeast (m + 1) (fun y => holdsOriented i (c.role edge.role) x y ∧ holds i y (c.concept edge.filler)) :=
                    atLeast_of_le hcnt (by omega)
                  apply hmaxH x hx0
                  apply atLeast_mono (Nat.le_refl _) _ hcntM1
                  intro y ⟨hrE, hfY⟩
                  refine ⟨c.index_superRoles_sound i hm (mem_of_contains_array hsub) x y hrE, ?_⟩
                  rcases hforced with (h1 | h2) | h3
                  · rw [← beq_iff_eq.mp h1]; exact hfY
                  · cases hnf : sB.nodeOf[edge.filler]? with
                    | none => rw [hnf] at h2; simp at h2
                    | some w =>
                      rw [hnf] at h2; simp only [Option.any_some] at h2
                      obtain ⟨hwLt, hwRep, hwSc⟩ := hsB.1.nodeOfSound edge.filler w hnf
                      exact hsB.1.labelsSound w hwLt d (Std.HashSet.contains_iff_mem.mp h2) y
                        ⟨by simpa [hwRep] using hfY, by simp [hwSc]⟩
                  · exact scopeFor_sound c i hm spec hsB.1 (hsB.2.1 ▸ hvLt)
                      (mem_of_contains_array h3) x hx y hrE
              · have hcff : (decide (edge.count > m) &&
                    (if m == 0 then (sB.labels.getD edge.target {}).contains d
                      else edge.filler == d ||
                        (sB.nodeOf[edge.filler]?).any (fun w => (sB.labels.getD w {}).contains d) ||
                        (sB.scopeFor c.index v edge.role).contains d)) = false :=
                  Bool.eq_false_iff.mpr hcf
                simp only [hcff, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hsB
            · have hsubf : (c.index.superRoles.getD edge.role #[]).contains r = false :=
                Bool.eq_false_iff.mpr hsub
              simp only [hsubf, Bool.not_false, ↓reduceIte, Id.run_pure]; exact hsB
          by_cases hlc : (m == 0 && (s.loops.getD v {}).contains r && (s.labels.getD v {}).contains d) = true
          · simp only [hlc, ↓reduceIte] at hsAfterLoop ⊢
            refine id_bind_inv P (stepInv P) (hloopInner _ hsAfterLoop)
              (fun sB hsB => by simp only [Id.run_pure]; exact hsB)
          · have hlcf : (m == 0 && (s.loops.getD v {}).contains r && (s.labels.getD v {}).contains d) = false :=
              Bool.eq_false_iff.mpr hlc
            simp only [hlcf, Bool.false_eq_true, ↓reduceIte] at hsAfterLoop ⊢
            refine id_bind_inv P (stepInv P) (hloopInner _ hsAfterLoop)
              (fun sB hsB => by simp only [Id.run_pure]; exact hsB)
        | _ => simp only [Id.run_pure]; exact hsS
      · simp only [Id.run_pure]; exact hs1
    split
    · refine id_bind_inv P (stepInv P) ?_ hAfter1
      -- Loop 1: Condition 5 (edge.count > 1 with forced nominal)
      apply forIn_array_inv (P := P) hs0
      intro edge hedge s hsS
      have hedge0 : edge ∈ (st.out.getD v #[]).toList := hs0.2.2.1 ▸ hedge
      by_cases hgt1 : decide (edge.count > 1) = true
      · simp only [hgt1, ↓reduceIte]
        have hgt1' : edge.count > 1 := of_decide_eq_true hgt1
        have hnomCheck : ∀ (fillerLabs : Array Nat),
            (∀ k ∈ fillerLabs.toList, ∃ w, s.nodeOf[edge.filler]? = some w ∧ k ∈ (s.labelList.getD w #[]).toList) →
            stepInv P (if (isNom edge.filler || fillerLabs.any isNom || (s.scopeFor c.index v edge.role).any isNom) = true then
              pure (f := Id) (ForInStep.yield { s with clashed := s.clashed.set! v true })
            else pure (f := Id) (ForInStep.yield s)).run := by
          intro fillerLabs hfl
          by_cases hnom : (isNom edge.filler || fillerLabs.any isNom || (s.scopeFor c.index v edge.role).any isNom) = true
          · simp only [hnom, ↓reduceIte, Id.run_pure]
            apply hclashSet s v hsS (hsS.2.1 ▸ hvLt)
            intro x hx
            have hcnt := (hs.outCountSound v hvLt edge hedge0).2.2 x (hsS.2.1 ▸ hx)
            simp only [Bool.or_eq_true] at hnom
            rcases hnom with (h1 | h2) | h3
            · obtain ⟨a, ha⟩ := hisNom edge.filler h1
              exact atLeast_two_singleton_false hcnt hgt1' (fun y hy => by simpa [ha, holds] using hy.2)
            · obtain ⟨idx, hidx, _, _, hkNom⟩ := Array.any_iff_exists.mp h2
              obtain ⟨w, hnf, hkW⟩ := hfl fillerLabs[idx] (Array.getElem_mem_toList hidx)
              obtain ⟨a, ha⟩ := hisNom fillerLabs[idx] hkNom
              obtain ⟨hwLt, hwRep, hwSc⟩ := hsS.1.nodeOfSound edge.filler w hnf
              exact atLeast_two_singleton_false hcnt hgt1' (fun y hy => by
                have hpremW : nodePremise c i s.rep scopeOf w y :=
                  ⟨by simpa [hwRep] using hy.2, by simp [hwSc]⟩
                have hky := hsS.1.labelListSound hwLt hkW y hpremW
                simpa [ha, holds] using hky)
            · obtain ⟨idx, hidx, _, _, hkNom⟩ := Array.any_iff_exists.mp h3
              obtain ⟨a, ha⟩ := hisNom (s.scopeFor c.index v edge.role)[idx] hkNom
              exact atLeast_two_singleton_false hcnt hgt1' (fun y hy => by
                have hky := scopeFor_sound c i hm spec hsS.1 (hsS.2.1 ▸ hvLt)
                  (Array.getElem_mem_toList hidx) x hx y hy.1
                simpa [ha, holds] using hky)
          · have hnomf : (isNom edge.filler || fillerLabs.any isNom || (s.scopeFor c.index v edge.role).any isNom) = false :=
              Bool.eq_false_iff.mpr hnom
            simp only [hnomf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hsS
        cases hnf : s.nodeOf[edge.filler]? with
        | some w => exact hnomCheck (s.labelList.getD w #[]) (fun k hk => ⟨w, hnf, hk⟩)
        | none => exact hnomCheck #[] (fun k hk => by simp at hk)
      · have hgt1f : decide (edge.count > 1) = false := Bool.eq_false_iff.mpr hgt1
        simp only [hgt1f, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hsS
    · exact hAfter1 s0 hs0
  · exact hfinish st ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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

private theorem concept_of_nodeAt_bottom (c : CoreTBox p) {i : Nat}
    (h : c.table.nodes.getD i .top = .bottom) : c.concept i = .bottom := by
  obtain ⟨hilt, hni⟩ := nodeAt_getElem?_of_ne_top c.table h (by intro heq; cases heq)
  have hok := c.wf.nodes i hilt
  unfold Table.NodeOK at hok; rw [hni] at hok
  cases hci : c.table.concepts[i]? with
  | none => rw [hci] at hok; exact absurd hok id
  | some ci => rw [hci] at hok; rw [c.concept_eq_of_getElem? hci, hok]

private theorem concept_of_nodeAt_lit (c : CoreTBox p) {i : Nat} {a : IRI} {pos : Bool}
    (h : c.table.nodes.getD i .top = .lit a pos) : c.concept i = .lit a pos := by
  obtain ⟨hilt, hni⟩ := nodeAt_getElem?_of_ne_top c.table h (by intro heq; cases heq)
  have hok := c.wf.nodes i hilt
  unfold Table.NodeOK at hok; rw [hni] at hok
  cases hci : c.table.concepts[i]? with
  | none => rw [hci] at hok; exact absurd hok id
  | some ci => rw [hci] at hok; rw [c.concept_eq_of_getElem? hci, hok]

private theorem concept_of_nodeAt_conj (c : CoreTBox p) {i l r : Nat}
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

private theorem concept_of_nodeAt_disj (c : CoreTBox p) {i l r : Nat}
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

private theorem concept_of_nodeAt_some (c : CoreTBox p) {i ρ f : Nat}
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

private theorem concept_of_nodeAt_all (c : CoreTBox p) {i ρ f : Nat}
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

private theorem concept_of_nodeAt_min (c : CoreTBox p) {i n ρ f : Nat}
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

private theorem concept_of_nodeAt_max (c : CoreTBox p) {i n ρ f : Nat}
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

private theorem concept_of_nodeAt_atom (c : CoreTBox p) {i : Nat} {a : Concept}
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
private theorem setClashed_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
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

private theorem concept_eq_nom_of_node (c : CoreTBox p) {k : Nat} {a : Individual}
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

private theorem isBareNominal_exists (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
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
           (c.index.superRoles.getD edge.role #[]).contains ρ && (st.labels.getD edge.target {}).contains f))
      by_cases hcond : cond = true
      · simp only [cond] at hcond
        simp only [hcond, ↓reduceIte]
        let scope := st.scopeFor c.index v ρ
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
                exact scopeFor_sound c i hm spec hs hv hg x hx0 y hxy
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
              (replayWitness c.table c.index (SatConfig.build c c.index).witnessed st3 adds v ρ w') :=
            replayWitness_sound c i hm spec hs3 (hrep3Eq ▸ hv1) (hrep3Eq ▸ hwlt) hadds3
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
                exact scopeFor_sound c i hm spec hs hv hg (i.individuals a) ((haIff _).mpr rfl)
                  (i.individuals b) hrelAB
              · simp only [Id.run_pure]; exact hacc
            · intro addsF haddsF
              exact hfin st3 addsF sc1 _ hs3 hg3 haddsF
          · have hndBf : (isNomConcept c.table f && isBareNominal c.table st v) = false :=
              Bool.eq_false_iff.mpr hndB
            simp only [hndBf, Bool.false_eq_true, ↓reduceIte]
            exact hfin st3 (replayWitness c.table c.index (SatConfig.build c c.index).witnessed st3 adds v ρ w')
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

theorem satStepTriggers_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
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
                    (SatConfig.build c c.index).dataAnte.foldl (init := __s) fun acc k =>
                      if !(st2.labels.getD v {}).contains k = true then
                        match c.table.concepts[k]? with
                        | some con => if (dataImplies p low con == some true) = true then acc.push v k else acc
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
                  apply foldl_array_inv (P := AddsSound c i stCur scopeOf) hadds7
                  intro acc hacc k _
                  split
                  · cases hck : c.table.concepts[k]? with
                    | none => exact hacc
                    | some con =>
                      by_cases himp : (dataImplies p low con == some true) = true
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
                              exact dataImplies_sound i hm hlow (beq_iff_eq.mp himp) x h1⟩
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

theorem satStepNode_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf)
    {adds : WorkQueue} (hadds : AddsSound c i st scopeOf adds)
    {forward : Std.HashSet Nat} (hfwd : ∀ u ∈ forward, u < st.rep.size)
    {v lbl : Nat} (hv : v < st.rep.size)
    (hlbl : ∀ x, nodePremise c i st.rep scopeOf v x → holds i x (c.concept lbl)) :
    let res := satStepNode c c.index paths (SatConfig.build c c.index) ⟨st, adds, forward⟩ v lbl
    ∃ scopeOf',
      StateSoundWith c i spec res.st scopeOf' ∧
      GrowsState st res.st scopeOf scopeOf' ∧
      AddsSound c i res.st scopeOf' res.adds ∧
      (∀ u ∈ res.forward, u < res.st.rep.size) := by
  unfold satStepNode State.markClashed State.addFunctional State.addUniversal
    State.addNominalWatch State.addDisjWatch modifyPushPair modifyPushNat setBoolTrue
  dsimp only
  cases hnd : c.table.nodes.getD lbl .top with
  | bottom =>
    dsimp only
    have hbot := concept_of_nodeAt_bottom c hnd
    have hsCl := setClashed_sound c i spec hs (v := v) (fun x hx => by
      have h := hlbl x hx; rw [hbot] at h; exact h)
    exact ⟨scopeOf, hsCl, GrowsState.of_same rfl rfl, hadds, hfwd⟩
  | conj l r =>
    dsimp only
    have hconj := concept_of_nodeAt_conj c hnd
    have hfinConj : ∀ a, AddsSound c i st scopeOf a →
        ∃ scopeOf',
          let res := (if !(st.labels.getD v {}).contains r = true then pure { st, adds := a.push v r, forward }
                      else pure { st, adds := a, forward } : Id StepAcc).run
          StateSoundWith c i spec res.st scopeOf' ∧
          GrowsState st res.st scopeOf scopeOf' ∧
          AddsSound c i res.st scopeOf' res.adds ∧
          (∀ u ∈ res.forward, u < res.st.rep.size) := by
      intro a ha
      split
      · simp only [Id.run_pure]
        exact ⟨scopeOf, hs, GrowsState.refl st scopeOf,
          workQueue_push_sound
            (P := fun u k => u < st.rep.size ∧ ∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept k))
            ha.1 ha.2 ⟨hv, fun x hx => by have h := hlbl x hx; rw [hconj] at h; exact h.2⟩, hfwd⟩
      · simp only [Id.run_pure]
        exact ⟨scopeOf, hs, GrowsState.refl st scopeOf, ha, hfwd⟩
    split
    · exact hfinConj (adds.push v l) (workQueue_push_sound
        (P := fun u k => u < st.rep.size ∧ ∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept k))
        hadds.1 hadds.2 ⟨hv, fun x hx => by have h := hlbl x hx; rw [hconj] at h; exact h.1⟩)
    · exact hfinConj adds hadds
  | disj l r =>
    dsimp only
    obtain ⟨hndGet, hdisjC⟩ := concept_of_nodeAt_disj c hnd
    have hres := resolveUnits_sound c i spec hs hv #[lbl] (fun d hd => by
      simp at hd; subst hd; exact ⟨l, r, hndGet⟩)
    let st0 := resolveUnits (SatConfig.build c c.index).disjunctions (st.labels.getD v {}) v #[lbl] st
    have hs0 : StateSoundWith c i spec st0 scopeOf := hres.1
    have hrep0 : st0.rep = st.rep := hres.2.1
    have hno0 : st0.nodeOf = st.nodeOf := hres.2.2.1
    have hew1S := ensureWitness_sound c i spec hs0 l #[] (SatConfig.build c c.index).initial
      (fun tp htp => satConfig_initial_sound c i hm htp)
    have hno1L := ensureWitness_empty_nodeOf st0 l (SatConfig.build c c.index).initial
    cases hew1 : st0.ensureWitness l #[] (SatConfig.build c c.index).initial with
    | mk vl st1 =>
      dsimp only
      rw [hew1] at hew1S hno1L
      obtain ⟨sc1, hs1, hext1, hvllt, hvlrep, hvlsc⟩ := hew1S
      have hew2S := ensureWitness_sound c i spec hs1 r #[] (SatConfig.build c c.index).initial
        (fun tp htp => satConfig_initial_sound c i hm htp)
      have hno2R := ensureWitness_empty_nodeOf st1 r (SatConfig.build c c.index).initial
      cases hew2 : st1.ensureWitness r #[] (SatConfig.build c c.index).initial with
      | mk vr st2 =>
        dsimp only
        rw [hew2] at hew2S hno2R
        obtain ⟨sc2, hs2, hext2, hvrlt, hvrrep, hvrsc⟩ := hew2S
        have hno2L : st2.nodeOf[l]? = some vl := hext2.nodeOfMono l vl hno1L
        have hvllt2 : vl < st2.rep.size := Nat.lt_of_lt_of_le hvllt hext2.sizeLe
        have hg02 : GrowsState st st2 scopeOf sc2 :=
          (GrowsState.of_same hrep0 hno0).trans ((GrowsState.of_extends hext1).trans (GrowsState.of_extends hext2))
        have hv2 : v < st2.rep.size := Nat.lt_of_lt_of_le hv hg02.sizeLe
        have hlbl2 : ∀ x, nodePremise c i st2.rep sc2 v x → holds i x (c.concept lbl) :=
          fun x hx => hlbl x ((hg02.nodePremise_iff hv x).mp hx)
        let dw2 := (st2.disjWatch.modify vl (·.push (v, lbl))).modify vr (·.push (v, lbl))
        let st3 : State := { st2 with disjWatch := dw2 }
        have hs3 : StateSoundWith c i spec st3 sc2 := { hs2 with
          disjWatchSound := by
            intro w u d hud
            dsimp only [st3] at hud
            rcases (mem_getD_modify_push _ vr w (v, lbl) (u, d)).mp hud with h1 | ⟨rfl, heq, _⟩
            · rcases (mem_getD_modify_push _ vl w (v, lbl) (u, d)).mp h1 with h0 | ⟨rfl, heq, _⟩
              · exact hs2.disjWatchSound w u d h0
              · cases heq
                refine ⟨hvllt2, hv2, hlbl2, fun l' r' hlr' => ?_⟩
                rw [hnd] at hlr'; cases hlr'; exact .inl hno2L
            · cases heq
              refine ⟨hvrlt, hv2, hlbl2, fun l' r' hlr' => ?_⟩
              rw [hnd] at hlr'; cases hlr'; exact .inr hno2R
        }
        have hg03 : GrowsState st st3 scopeOf sc2 := hg02.trans (GrowsState.of_same rfl rfl)
        have hadds3 : AddsSound c i st3 sc2 adds := addsSound_of_grows hg03 hadds
        have hvlRep2 : st3.rep.getD vl 0 = l := (hext2.repEq vl hvllt).trans hvlrep
        have hvlSc2 : sc2 vl = [] := (hext2.scopeEq vl hvllt).trans (by simpa using hvlsc)
        have hvrSc2 : sc2 vr = [] := by simpa using hvrsc
        let Q (res : StepAcc) : Prop :=
          ∃ scopeOf', StateSoundWith c i spec res.st scopeOf' ∧
            GrowsState st res.st scopeOf scopeOf' ∧
            AddsSound c i res.st scopeOf' res.adds ∧
            (∀ u ∈ res.forward, u < res.st.rep.size)
        refine id_bind_inv (AddsSound c i st3 sc2) Q ?_ ?_
        · apply forIn_array_inv (P := AddsSound c i st3 sc2) hadds3
          intro d hd acc hacc
          by_cases hc : ((st2.labels.getD vl {}).contains d && !(st.labels.getD v {}).contains d) = true
          · simp only [hc, ↓reduceIte, Id.run_pure]
            have hcl : (st2.labels.getD vl {}).contains d = true := (Bool.and_eq_true_iff.mp hc).1
            exact workQueue_push_sound
              (P := fun u k => u < st3.rep.size ∧ ∀ x, nodePremise c i st3.rep sc2 u x → holds i x (c.concept k))
              hacc.1 hacc.2
              ⟨hv2, fun x hx => by
                have hlr : holds i x (c.concept l) ∨ holds i x (c.concept r) := by
                  have h := hlbl2 x hx; rw [hdisjC] at h; exact h
                rcases hlr with hlH | hrH
                · exact hs3.labelsSound vl hvllt2 d (Std.HashSet.contains_iff_mem.mp hcl) x
                    ⟨by simpa [hvlRep2] using hlH, by simp [hvlSc2]⟩
                · exact hs3.labelListSound hvrlt hd x
                    ⟨by simpa [st3, hvrrep] using hrH, by simp [hvrSc2]⟩⟩
          · have hcf : ((st2.labels.getD vl {}).contains d && !(st.labels.getD v {}).contains d) = false :=
              Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc
        · intro addsF haddsF
          simp only [Id.run_pure]
          exact ⟨sc2, hs3, hg03, haddsF, fun u hu => Nat.lt_of_lt_of_le (hfwd u hu) hg03.sizeLe⟩
  | some ρ f =>
    dsimp only
    have hsome := concept_of_nodeAt_some c hnd
    have hcnt : ∀ x, nodePremise c i st.rep scopeOf v x →
        AtLeast 1 (fun y => holdsOriented i (c.role ρ) x y ∧ holds i y (c.concept f)) := by
      intro x hx
      have h := hlbl x hx; rw [hsome] at h
      obtain ⟨y, hr, hf⟩ := h
      exact ⟨[y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun z hz => (List.mem_singleton.mp hz) ▸ ⟨hr, hf⟩⟩
    have hex := satStepExist_sound c i hm spec hs hadds hfwd hv hcnt
    cases hexEq : satStepExist c c.index paths (SatConfig.build c c.index) st adds forward v ρ f 1 with
    | mk st' af =>
      cases af with
      | mk adds' fwd' =>
        dsimp only; rw [hexEq] at hex; exact hex
  | min n ρ f =>
    dsimp only
    have hmin := concept_of_nodeAt_min c hnd
    have hcnt : ∀ x, nodePremise c i st.rep scopeOf v x →
        AtLeast n (fun y => holdsOriented i (c.role ρ) x y ∧ holds i y (c.concept f)) := by
      intro x hx; have h := hlbl x hx; rw [hmin] at h; exact h
    have hex := satStepExist_sound c i hm spec hs hadds hfwd hv hcnt
    cases hexEq : satStepExist c c.index paths (SatConfig.build c c.index) st adds forward v ρ f n with
    | mk st' af =>
      cases af with
      | mk adds' fwd' =>
        dsimp only; rw [hexEq] at hex; exact hex
  | max n r d =>
    cases n with
    | zero =>
      exact ⟨scopeOf, hs, GrowsState.refl st scopeOf, hadds, hfwd⟩
    | succ m =>
      cases m with
      | zero =>
        have hmax := concept_of_nodeAt_max c hnd
        have hs1 : StateSoundWith c i spec { st with functional := st.functional.modify v (·.push (r, d)) } scopeOf := { hs with
          functionalSize := by simp [hs.functionalSize]
          functionalSound := by
            intro u hu rd hrd x hx
            rcases (mem_getD_modify_push st.functional v u (r, d) rd).mp hrd with h0 | ⟨rfl, rfl, _⟩
            · exact hs.functionalSound u hu rd h0 x hx
            · have h := hlbl x hx; rw [hmax] at h; exact h
        }
        refine ⟨scopeOf, hs1, GrowsState.of_same rfl rfl, hadds, ?_⟩
        intro u hu
        rcases Std.HashSet.mem_insert.mp hu with heq | h0
        · rw [← beq_iff_eq.mp heq]; exact hv
        · exact hfwd u h0
      | succ _ =>
        exact ⟨scopeOf, hs, GrowsState.refl st scopeOf, hadds, hfwd⟩
  | all ρ' g =>
    dsimp only
    have hall := concept_of_nodeAt_all c hnd
    let st1 : State := { st with universals := st.universals.modify v (·.push (ρ', g)) }
    have hs1 : StateSoundWith c i spec st1 scopeOf := { hs with
      universalsSize := by simp [st1, hs.universalsSize]
      universalsSound := by
        intro u hu rg hrg x hx y hxy
        dsimp only [st1] at hrg
        rcases (mem_getD_modify_push st.universals v u (ρ', g) rg).mp hrg with h0 | ⟨rfl, rfl, _⟩
        · exact hs.universalsSound u hu rg h0 x hx y hxy
        · have h := hlbl x hx; rw [hall] at h; exact h y hxy
    }
    have haddsLoop : ∀ (adds0 : WorkQueue) (fwd0 : Std.HashSet Nat),
        AddsSound c i st1 scopeOf adds0 → (∀ u ∈ fwd0, u < st1.rep.size) →
        let res := (do
          let __s ← forIn (st.inn.getD v #[]) adds0 fun x __s =>
            if ((c.index.superRoles.getD (c.index.inverse.getD x.fst x.fst) #[]).contains ρ' &&
                !(st.labels.getD x.snd ∅).contains g) = true then
              pure (ForInStep.yield (__s.push x.snd g))
            else pure (ForInStep.yield __s)
          pure { st := st1, adds := __s, forward := fwd0 } : Id StepAcc).run
        ∃ scopeOf', StateSoundWith c i spec res.st scopeOf' ∧
          GrowsState st res.st scopeOf scopeOf' ∧
          AddsSound c i res.st scopeOf' res.adds ∧
          (∀ u ∈ res.forward, u < res.st.rep.size) := by
      intro adds0 fwd0 hadds0 hfwd0
      let Q (res : StepAcc) : Prop :=
        ∃ scopeOf', StateSoundWith c i spec res.st scopeOf' ∧
          GrowsState st res.st scopeOf scopeOf' ∧
          AddsSound c i res.st scopeOf' res.adds ∧
          (∀ u ∈ res.forward, u < res.st.rep.size)
      refine id_bind_inv (AddsSound c i st1 scopeOf) Q ?_ ?_
      · apply forIn_array_inv (P := AddsSound c i st1 scopeOf) hadds0
        intro ρu hρu acc hacc
        by_cases hsub : ((c.index.superRoles.getD (c.index.inverse.getD ρu.1 ρu.1) #[]).contains ρ' &&
            !(st.labels.getD ρu.2 {}).contains g) = true
        · simp only [hsub, ↓reduceIte, Id.run_pure]
          have hsub' : (c.index.superRoles.getD (c.index.inverse.getD ρu.1 ρu.1) #[]).contains ρ' = true :=
            (Bool.and_eq_true_iff.mp hsub).1
          obtain ⟨hult, hinn⟩ := hs.innSound v hv ρu hρu
          exact workQueue_push_sound
            (P := fun u k => u < st1.rep.size ∧ ∀ x, nodePremise c i st1.rep scopeOf u x → holds i x (c.concept k))
            hacc.1 hacc.2
            ⟨hult, fun x hx => by
              obtain ⟨y, hxy, hvy⟩ := hinn x hx
              have hyAll := hlbl y hvy; rw [hall] at hyAll
              have hρlt : ρu.1 < c.table.roles.size := by
                apply Classical.byContradiction; intro hnot
                have hge : c.table.roles.size ≤ ρu.1 := Nat.le_of_not_lt hnot
                have hisz : c.index.inverse.size = c.table.roles.size := by simp [CoreTBox.index]
                have hinv : c.index.inverse.getD ρu.1 ρu.1 = ρu.1 := by
                  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hisz ▸ hge)]
                rw [hinv] at hsub'
                have hssz : c.index.superRoles.size = c.table.roles.size := by simp [CoreTBox.index]
                have hem : c.index.superRoles.getD ρu.1 #[] = #[] := by
                  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hssz ▸ hge)]
                rw [hem] at hsub'; simp at hsub'
              have hinvR := (holdsOriented_index_inverse c i hρlt y x).mpr hxy
              exact hyAll x (c.index_superRoles_sound i hm (mem_of_contains_array hsub') y x hinvR)⟩
        · have hsubf : ((c.index.superRoles.getD (c.index.inverse.getD ρu.1 ρu.1) #[]).contains ρ' &&
              !(st.labels.getD ρu.2 {}).contains g) = false :=
            Bool.eq_false_iff.mpr hsub
          simp only [hsubf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc
      · intro addsF haddsF
        simp only [Id.run_pure]
        exact ⟨scopeOf, hs1, GrowsState.of_same rfl rfl, haddsF, hfwd0⟩
    have haddsPush : ((st.loops.getD v {}).contains ρ' && !(st.labels.getD v {}).contains g) = true →
        AddsSound c i st1 scopeOf (adds.push v g) := by
      intro hlc
      have hlc' : (st.loops.getD v {}).contains ρ' = true := (Bool.and_eq_true_iff.mp hlc).1
      exact workQueue_push_sound
        (P := fun u k => u < st1.rep.size ∧ ∀ x, nodePremise c i st1.rep scopeOf u x → holds i x (c.concept k))
        hadds.1 hadds.2
        ⟨hv, fun x hx => by
          have h := hlbl x hx; rw [hall] at h
          exact h x (hs.loopsSound v hv ρ' (Std.HashSet.contains_iff_mem.mp hlc') x hx)⟩
    have hfwdIns : ∀ u ∈ forward.insert v, u < st1.rep.size := by
      intro u hu
      rcases Std.HashSet.mem_insert.mp hu with heq | h0
      · rw [← beq_iff_eq.mp heq]; exact hv
      · exact hfwd u h0
    have hnomOut : ∀ (adds0 : WorkQueue), AddsSound c i st1 scopeOf adds0 →
        let adds1 := (if isBareNominal c.table st1 v = true then
          forIn (st1.out.getD v #[]) adds0 fun edge r =>
            if ((c.index.superRoles.getD edge.role #[]).contains ρ' && isBareNominal c.table st1 edge.target) = true then
              if !(st1.labels.getD edge.target {}).contains g = true then pure (.yield (r.push edge.target g))
              else pure (.yield r)
            else pure (.yield r)
          else pure adds0 : Id WorkQueue).run
        AddsSound c i st1 scopeOf adds1 := by
      intro adds0 hadds0
      cases hvb : isBareNominal c.table st1 v with
      | false => simpa [Bool.false_eq_true] using hadds0
      | true =>
        simp only [↓reduceIte]
        obtain ⟨_, a, haIff⟩ := isBareNominal_exists c i hs1 hvb
        apply forIn_array_inv (P := AddsSound c i st1 scopeOf) hadds0
        intro edge hedge acc hacc
        by_cases hcond : ((c.index.superRoles.getD edge.role #[]).contains ρ' &&
            isBareNominal c.table st1 edge.target) = true
        · simp only [hcond, ↓reduceIte]
          obtain ⟨hsubE, htb⟩ := Bool.and_eq_true_iff.mp hcond
          obtain ⟨htlt, b, hbIff⟩ := isBareNominal_exists c i hs1 htb
          split
          · simp only [Id.run_pure]
            refine workQueue_push_sound
              (P := fun u k => u < st1.rep.size ∧ ∀ x, nodePremise c i st1.rep scopeOf u x → holds i x (c.concept k))
              hacc.1 hacc.2 ⟨htlt, fun y hy => ?_⟩
            have hyB : y = i.individuals b := (hbIff y).mp hy
            have hva : nodePremise c i st1.rep scopeOf v (i.individuals a) := (haIff _).mpr rfl
            obtain ⟨y', hy'⟩ := hs1.outGroupSound v hv edge.group ⟨edge, hedge, rfl⟩ _ hva
            obtain ⟨hrel, _, hnp⟩ := hy' edge hedge rfl
            have hy'B : y' = i.individuals b := (hbIff y').mp hnp
            have hrelAB : holdsOriented i (c.role edge.role) (i.individuals a) y := hyB ▸ hy'B ▸ hrel
            have hsubR := c.index_superRoles_sound i hm (mem_of_contains_array hsubE) _ _ hrelAB
            have haAll := hlbl (i.individuals a) hva; rw [hall] at haAll
            exact haAll y hsubR
          · simp only [Id.run_pure]; exact hacc
        · have hcondf : ((c.index.superRoles.getD edge.role #[]).contains ρ' &&
              isBareNominal c.table st1 edge.target) = false := Bool.eq_false_iff.mpr hcond
          simp only [hcondf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc
    have hrunAfterNom : ∀ (adds0 : WorkQueue), AddsSound c i st1 scopeOf adds0 →
        let Q (res : StepAcc) : Prop :=
          ∃ scopeOf', StateSoundWith c i spec res.st scopeOf' ∧
            GrowsState st res.st scopeOf scopeOf' ∧
            AddsSound c i res.st scopeOf' res.adds ∧
            (∀ u ∈ res.forward, u < res.st.rep.size)
        Q (Id.run do
          let mut adds := adds0
          if isBareNominal c.table st1 v then
            for edge in st1.out.getD v #[] do
              if (c.index.superRoles.getD edge.role #[]).contains ρ' && isBareNominal c.table st1 edge.target then
                if !(st1.labels.getD edge.target {}).contains g then
                  adds := adds.push edge.target g
          let mut fwd := forward
          if (st1.out.getD v #[]).any (fun edge => (c.index.superRoles.getD edge.role #[]).contains ρ') then
            fwd := fwd.insert v
          for (ρ, u) in st1.inn.getD v #[] do
            if (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).contains ρ' && !(st1.labels.getD u {}).contains g then
              adds := adds.push u g
          return { st := st1, adds, forward := fwd }) := by
      intro adds0 hadds0
      have h1 := hnomOut adds0 hadds0
      let Q (res : StepAcc) : Prop :=
        ∃ scopeOf', StateSoundWith c i spec res.st scopeOf' ∧
          GrowsState st res.st scopeOf scopeOf' ∧
          AddsSound c i res.st scopeOf' res.adds ∧
          (∀ u ∈ res.forward, u < res.st.rep.size)
      cases hvb : isBareNominal c.table st1 v with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hany : (st1.out.getD v #[]).any (fun edge => (c.index.superRoles.getD edge.role #[]).contains ρ') = true
        · simp only [hany, ↓reduceIte]; exact haddsLoop _ _ hadds0 hfwdIns
        · have hanyf : (st1.out.getD v #[]).any (fun edge => (c.index.superRoles.getD edge.role #[]).contains ρ') = false :=
            Bool.eq_false_iff.mpr hany
          simp only [hanyf, Bool.false_eq_true, ↓reduceIte]; exact haddsLoop _ _ hadds0 hfwd
      | true =>
        simp only [hvb, ↓reduceIte] at h1
        simp only [↓reduceIte]
        refine id_bind_inv (AddsSound c i st1 scopeOf) Q h1 ?_
        intro adds1 hadds1
        by_cases hany : (st1.out.getD v #[]).any (fun edge => (c.index.superRoles.getD edge.role #[]).contains ρ') = true
        · simp only [hany, ↓reduceIte]; exact haddsLoop _ _ hadds1 hfwdIns
        · have hanyf : (st1.out.getD v #[]).any (fun edge => (c.index.superRoles.getD edge.role #[]).contains ρ') = false :=
            Bool.eq_false_iff.mpr hany
          simp only [hanyf, Bool.false_eq_true, ↓reduceIte]; exact haddsLoop _ _ hadds1 hfwd
    by_cases hlc : ((st.loops.getD v {}).contains ρ' && !(st.labels.getD v {}).contains g) = true
    · simp only [hlc, ↓reduceIte]
      exact hrunAfterNom (adds.push v g) (haddsPush hlc)
    · have hlcf : ((st.loops.getD v {}).contains ρ' && !(st.labels.getD v {}).contains g) = false :=
        Bool.eq_false_iff.mpr hlc
      simp only [hlcf, Bool.false_eq_true, ↓reduceIte]
      exact hrunAfterNom adds hadds
  | atom cpt =>
    cases cpt with
    | nom a pos =>
      cases pos with
      | false => dsimp only; exact ⟨scopeOf, hs, GrowsState.refl st scopeOf, hadds, hfwd⟩
      | true =>
        dsimp only
        have hewS := ensureWitness_sound c i spec hs lbl #[] (SatConfig.build c c.index).initial
          (fun tp htp => satConfig_initial_sound c i hm htp)
        cases hew : st.ensureWitness lbl #[] (SatConfig.build c c.index).initial with
        | mk nominal next =>
          dsimp only
          rw [hew] at hewS
          obtain ⟨sc1, hs1, hext1, hnomLt, hnomRep, hnomSc⟩ := hewS
          have hv1 : v < next.rep.size := Nat.lt_of_lt_of_le hv hext1.sizeLe
          have hnomScNil : sc1 nominal = [] := by simpa using hnomSc
          have htoNom : ∀ x, nodePremise c i next.rep sc1 v x → nodePremise c i next.rep sc1 nominal x := by
            intro x hx
            have h := hlbl x ((hext1.nodePremise_iff hv x).mp hx)
            exact ⟨by simpa [hnomRep] using h, by simp [hnomScNil]⟩
          by_cases hne : (v != nominal) = true
          · simp only [hne, ↓reduceIte]
            let st2 : State := { next with
              nominalWatch := next.nominalWatch.modify nominal (·.push v) }
            have hs2 : StateSoundWith c i spec st2 sc1 := { hs1 with
              nominalWatchSound := by
                intro w u hu
                dsimp only [st2] at hu
                rcases (mem_getD_modify_push next.nominalWatch nominal w v u).mp hu with h0 | ⟨rfl, rfl, _⟩
                · exact hs1.nominalWatchSound w u h0
                · exact ⟨hnomLt, hv1, htoNom⟩
            }
            have hg2 : GrowsState st st2 scopeOf sc1 :=
              (GrowsState.of_extends hext1).trans (GrowsState.of_same rfl rfl)
            have hadds2 : AddsSound c i st2 sc1 adds := addsSound_of_grows hg2 hadds
            let Q (res : StepAcc) : Prop :=
              ∃ scopeOf', StateSoundWith c i spec res.st scopeOf' ∧
                GrowsState st res.st scopeOf scopeOf' ∧
                AddsSound c i res.st scopeOf' res.adds ∧
                (∀ u ∈ res.forward, u < res.st.rep.size)
            refine id_bind_inv (AddsSound c i st2 sc1) Q ?_ ?_
            · apply forIn_array_inv (P := AddsSound c i st2 sc1) hadds2
              intro j hj acc hacc
              split
              · simp only [Id.run_pure]
                exact workQueue_push_sound
                  (P := fun u k => u < st2.rep.size ∧ ∀ x, nodePremise c i st2.rep sc1 u x → holds i x (c.concept k))
                  hacc.1 hacc.2 ⟨hv1, fun x hx => hs2.labelListSound hnomLt hj x (htoNom x hx)⟩
              · simp only [Id.run_pure]; exact hacc
            · intro addsF haddsF
              cases hvb : isBareNominal c.table st2 v with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Id.run_pure]
                exact ⟨sc1, hs2, hg2, haddsF, fun u hu => Nat.lt_of_lt_of_le (hfwd u hu) hg2.sizeLe⟩
              | true =>
                simp only [↓reduceIte]
                obtain ⟨_, a', ha'Iff⟩ := isBareNominal_exists c i hs2 hvb
                have hlblLt : lbl < c.table.nodes.size := by
                  apply Classical.byContradiction; intro hge
                  have hge' : c.table.nodes.size ≤ lbl := Nat.le_of_not_lt hge
                  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge'] at hnd
                  cases hnd
                have hcon : c.concept lbl = .nom a true := concept_eq_nom_of_node c hlblLt hnd
                have hfromNom : ∀ x, nodePremise c i st2.rep sc1 nominal x → nodePremise c i st2.rep sc1 v x := by
                  intro x hx
                  have hnomA : nodePremise c i st2.rep sc1 nominal (i.individuals a') :=
                    htoNom _ ((ha'Iff _).mpr rfl)
                  have hxEq : x = i.individuals a := by
                    have h1 := hx.1; rw [hnomRep, hcon] at h1; exact h1
                  have ha'Eq : i.individuals a' = i.individuals a := by
                    have h1 := hnomA.1; rw [hnomRep, hcon] at h1; exact h1
                  exact (ha'Iff x).mpr (hxEq.trans ha'Eq.symm)
                let st3 : State := { st2 with
                  nominalWatch := st2.nominalWatch.modify v (·.push nominal) }
                have hs3 : StateSoundWith c i spec st3 sc1 := { hs2 with
                  nominalWatchSound := by
                    intro w u hu
                    dsimp only [st3] at hu
                    rcases (mem_getD_modify_push st2.nominalWatch v w nominal u).mp hu with h0 | ⟨rfl, rfl, _⟩
                    · exact hs2.nominalWatchSound w u h0
                    · exact ⟨hv1, hnomLt, hfromNom⟩
                }
                have hg3 : GrowsState st st3 scopeOf sc1 :=
                  hg2.trans (GrowsState.of_same rfl rfl)
                have hadds3 : AddsSound c i st3 sc1 addsF := haddsF
                refine id_bind_inv (AddsSound c i st3 sc1) Q ?_ ?_
                · apply forIn_array_inv (P := AddsSound c i st3 sc1) hadds3
                  intro j hj acc hacc
                  split
                  · simp only [Id.run_pure]
                    exact workQueue_push_sound
                      (P := fun u k => u < st3.rep.size ∧ ∀ x, nodePremise c i st3.rep sc1 u x → holds i x (c.concept k))
                      hacc.1 hacc.2 ⟨hnomLt, fun x hx => hs3.labelListSound hv1 hj x (hfromNom x hx)⟩
                  · simp only [Id.run_pure]; exact hacc
                · intro addsF2 haddsF2
                  simp only [Id.run_pure]
                  exact ⟨sc1, hs3, hg3, haddsF2, fun u hu => Nat.lt_of_lt_of_le (hfwd u hu) hg3.sizeLe⟩
          · have hnef : (v != nominal) = false := Bool.eq_false_iff.mpr hne
            simp only [hnef, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
            have hg1 : GrowsState st next scopeOf sc1 := GrowsState.of_extends hext1
            exact ⟨sc1, hs1, hg1, addsSound_of_grows hg1 hadds,
              fun u hu => Nat.lt_of_lt_of_le (hfwd u hu) hg1.sizeLe⟩
    | self r pos =>
      cases pos with
      | true =>
        dsimp only
        have hselfC := concept_of_nodeAt_atom c hnd
        have hself : ∀ x, nodePremise c i st.rep scopeOf v x → holdsOriented i r x x := by
          intro x hx; have h := hlbl x hx; rw [hselfC] at h; exact h
        have hss := satStepSelf_sound c i hm spec hs hadds hv hself
        cases hssEq : satStepSelf c c.index paths (SatConfig.build c c.index) st adds v r with
        | mk st' adds' =>
          dsimp only; rw [hssEq] at hss
          obtain ⟨hs', hrep', hno', hadds'⟩ := hss
          exact ⟨scopeOf, hs', GrowsState.of_same hrep' hno', hadds', fun u hu => hrep' ▸ hfwd u hu⟩
      | false =>
        dsimp only
        have hselfC := concept_of_nodeAt_atom c hnd
        by_cases hany : (c.table.lookupRole r).any (st.loops.getD v {}).contains = true
        · simp only [hany, ↓reduceIte, Id.run_pure]
          have hunsat : ∀ x, ¬ nodePremise c i st.rep scopeOf v x := by
            intro x hx
            cases hrl : c.table.lookupRole r with
            | none => simp [hrl] at hany
            | some ρ =>
              rw [hrl] at hany; simp only [Option.any_some] at hany
              have hnot := hlbl x hx; rw [hselfC] at hnot
              have hloop := hs.loopsSound v hv ρ (Std.HashSet.contains_iff_mem.mp hany) x hx
              rw [c.role_eq_of_getElem? (Table.lookupRole_spec hrl)] at hloop
              exact hnot hloop
          exact ⟨scopeOf, setClashed_sound c i spec hs hunsat, GrowsState.of_same rfl rfl, hadds, hfwd⟩
        · have hanyf : (c.table.lookupRole r).any (st.loops.getD v {}).contains = false :=
            Bool.eq_false_iff.mpr hany
          simp only [hanyf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
          exact ⟨scopeOf, hs, GrowsState.refl st scopeOf, hadds, hfwd⟩
    | _ => dsimp only; exact ⟨scopeOf, hs, GrowsState.refl st scopeOf, hadds, hfwd⟩
  | _ => dsimp only; exact ⟨scopeOf, hs, GrowsState.refl st scopeOf, hadds, hfwd⟩

theorem satStepPop_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {qi pi : Nat} {forward : Std.HashSet Nat} {clashDirty : Bool}
    (hw : WorkSound c i spec { st, qi, pi, forward, clashDirty })
    (hqi : qi < st.queue.size) :
    WorkSound c i spec
      (satStepPop c c.index paths (Relevance.build c c.index) (SatConfig.build c c.index)
        st qi pi forward clashDirty) := by
  obtain ⟨scopeOf, hs⟩ := hw.sound
  have hfwd := hw.forwardLt
  unfold satStepPop State.takeQueue State.putQueue
  dsimp only
  obtain ⟨hv, hlbl⟩ := hs.queueSound.2 qi hqi
  by_cases hc : (if h : st.queue.nodes[qi]! < st.labels.size then st.labels[st.queue.nodes[qi]!].contains st.queue.labels[qi]! else false) = true
  · simp only [hc, ↓reduceIte]
    exact ⟨⟨scopeOf, hs⟩, hfwd⟩
  · have hcf : (if h : st.queue.nodes[qi]! < st.labels.size then st.labels[st.queue.nodes[qi]!].contains st.queue.labels[qi]! else false) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    let st0 : State := { st with queue := {} }
    have hs0 : StateSoundWith c i spec st0 scopeOf :=
      { hs with queueSound := ⟨rfl, fun _ h => by cases h⟩ }
    have hq0 : AddsSound c i st0 scopeOf st.queue := hs.queueSound
    have htrig := satStepTriggers_sound c i hm spec hs0 hq0 hfwd hv hlbl
    cases htrEq : satStepTriggers c c.index paths (Relevance.build c c.index)
        (SatConfig.build c c.index) ⟨st0, st.queue, forward⟩ st.queue.nodes[qi]! st.queue.labels[qi]! with
    | mk st1 adds1 fwd1 =>
      rw [htrEq] at htrig
      obtain ⟨hs1, hrep1, _, hadds1, hfwd1⟩ := htrig
      have hnode := satStepNode_sound c i hm spec hs1 hadds1 hfwd1 (hrep1 ▸ hv)
        (fun x hx => hlbl x (hrep1 ▸ hx))
      cases hndEq : satStepNode c c.index paths (SatConfig.build c c.index)
          ⟨st1, adds1, fwd1⟩ st.queue.nodes[qi]! st.queue.labels[qi]! with
      | mk st2 adds2 fwd2 =>
        rw [hndEq] at hnode
        obtain ⟨sc2, hs2, _, hadds2, hfwd2⟩ := hnode
        exact ⟨⟨sc2, pushAdds_sound c i spec hs2 hadds2⟩, hfwd2⟩

theorem satStepIdle_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {qi pi : Nat} {forward : Std.HashSet Nat} {clashDirty : Bool}
    (hw : WorkSound c i spec { st, qi, pi, forward, clashDirty }) :
    WorkSound c i spec
      (satStepIdle c c.index paths (SatConfig.build c c.index) st qi pi forward clashDirty) := by
  obtain ⟨scopeOf, hs⟩ := hw.sound
  have hfwd := hw.forwardLt
  unfold satStepIdle
  dsimp only
  by_cases hpi : pi < st.pathQueue.size
  · simp only [hpi, ↓reduceIte]
    have hmemP : st.pathQueue[pi]! ∈ st.pathQueue.toList := by
      rw [getElem!_pos st.pathQueue pi hpi]; exact Array.getElem_mem_toList hpi
    cases hpq : st.pathQueue[pi]! with
    | mk v qf =>
      cases qf with
      | mk q f =>
        dsimp only
        simp only [Id.run_pure]
        rw [hpq] at hmemP
        obtain ⟨hv, hfact⟩ := hs.pathQueueSound (v, q, f) hmemP
        have hadv := advance_sound c i spec hs hv hfact
        exact ⟨⟨scopeOf, hadv.1⟩, fun u hu => by rw [hadv.2.1]; exact hfwd u hu⟩
  · simp only [hpi, ↓reduceIte]
    by_cases hemp : forward.isEmpty = true
    · simp only [hemp, ↓reduceIte, Id.run_pure]
      have hcl := closeClashes_sound c i hm spec hs
      exact ⟨⟨scopeOf, hcl.1⟩, fun u hu => by rw [hcl.2]; exact hfwd u hu⟩
    · have hempf : forward.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hempf, Bool.false_eq_true, ↓reduceIte]
      let P (acc : State × Std.HashMap Nat (Std.HashSet (Nat × Nat)) ×
          Std.HashMap Nat (Array (Nat × Nat))) : Prop :=
        ∃ sc, StateSoundWith c i spec acc.1 sc ∧
          InnAddSound c i acc.1.rep sc acc.2.2 ∧
          st.rep.size ≤ acc.1.rep.size
      refine id_bind_inv P (WorkSound c i spec) ?_ ?_
      · apply forIn_hashSet_inv (P := P) ⟨scopeOf, hs,
          fun _ _ _ h => by simp [Std.HashMap.getD_eq_getD_getElem?] at h, Nat.le_refl _⟩
        intro v hvFwd ⟨s, rem, addM⟩ ⟨sc, hsS, haddS, hszLe⟩
        have hv : v < s.rep.size := Nat.lt_of_lt_of_le (hfwd v hvFwd) hszLe
        have hrefS := refineEdges_sound c i hm spec hsS hv (SatConfig.build c c.index).initial
          (fun tp htp => satConfig_initial_sound c i hm htp)
        cases href : s.refineEdges c.index v (SatConfig.build c c.index).initial with
        | mk next edges =>
          dsimp only
          rw [href] at hrefS
          obtain ⟨sc1, hs1, hext1, hszE, hedgesS⟩ := hrefS
          have hszLe1 : st.rep.size ≤ next.rep.size := Nat.le_trans hszLe hext1.sizeLe
          have hadd1 : InnAddSound c i next.rep sc1 addM := innAddSound_of_extends hext1 haddS
          by_cases hsame : (s.out.getD v #[] == edges) = true
          · simp only [hsame, ↓reduceIte, Id.run_pure]
            exact ⟨sc1, hs1, hadd1, hszLe1⟩
          · have hsamef : (s.out.getD v #[] == edges) = false := Bool.eq_false_iff.mpr hsame
            simp only [hsamef, Bool.false_eq_true, ↓reduceIte]
            have hv1 : v < next.rep.size := Nat.lt_of_lt_of_le hv hext1.sizeLe
            have hsetO := setOut_sound c i spec hs1 hv1 hedgesS
            let st1 : State := { next with out := next.out.set! v edges }
            let Pinner (accI : State × Std.HashMap Nat (Std.HashSet (Nat × Nat)) ×
                Std.HashMap Nat (Array (Nat × Nat))) : Prop :=
              StateSoundWith c i spec accI.1 sc1 ∧
              InnAddSound c i accI.1.rep sc1 accI.2.2 ∧
              accI.1.rep = next.rep ∧
              accI.1.out.getD v #[] = edges
            refine id_bind_inv Pinner (stepInv P) ?_ ?_
            · apply forIn_range_inv (P := Pinner) ⟨hsetO.1, hadd1, rfl, hsetO.2⟩
              intro idx _ hidx ⟨sI, remI, addI⟩ ⟨hsI, haddI, hrepI, houtI⟩
              by_cases hne : (edges[idx]!.target != (s.out.getD v #[])[idx]!.target) = true
              · simp only [hne, ↓reduceIte]
                have hedgeMem : edges[idx]! ∈ edges.toList := by
                  rw [getElem!_pos edges idx hidx]; exact Array.getElem_mem_toList hidx
                have hedgeOut : edges[idx]! ∈ (sI.out.getD v #[]).toList := houtI ▸ hedgeMem
                have htlt : edges[idx]!.target < sI.rep.size :=
                  (hsI.outCountSound v (hrepI ▸ hv1) edges[idx]! hedgeOut).1
                have hedgeWit : ∀ x, nodePremise c i sI.rep sc1 v x →
                    ∃ y, holdsOriented i (c.role edges[idx]!.role) x y ∧
                      nodePremise c i sI.rep sc1 edges[idx]!.target y := by
                  intro x hx
                  obtain ⟨y, hy⟩ := hsI.outGroupSound v (hrepI ▸ hv1) edges[idx]!.group
                    ⟨edges[idx]!, hedgeOut, rfl⟩ x hx
                  obtain ⟨hr, _, hnp⟩ := hy edges[idx]! hedgeOut rfl
                  exact ⟨y, hr, hnp⟩
                have haddI' : InnAddSound c i sI.rep sc1
                    (addI.alter edges[idx]!.target fun a => some ((a.getD #[]).push (edges[idx]!.role, v))) := by
                  intro w r u hmem
                  rcases (mem_alter_push addI edges[idx]!.target w (edges[idx]!.role, v) (r, u)).mp hmem with h0 | ⟨hwEq, hpEq⟩
                  · exact haddI w r u h0
                  · cases hwEq; cases hpEq
                    exact ⟨htlt, hrepI ▸ hv1, hedgeWit⟩
                have hplay := replay_sound c i spec hsI (u := v) (r := edges[idx]!.role)
                  (v := edges[idx]!.target) (hrepI ▸ hv1) hedgeWit
                let s1 := paths.replay sI v edges[idx]!.role edges[idx]!.target
                have hs1' : StateSoundWith c i spec s1 sc1 := hplay.1
                have hrep1' : s1.rep = sI.rep := hplay.2.1
                have hout1' : s1.out = sI.out := hplay.2.2.2.2.2.1
                let s2 : State := { s1 with queue := {} }
                have hs2' : StateSoundWith c i spec s2 sc1 :=
                  { hs1' with queueSound := ⟨rfl, fun _ h => by cases h⟩ }
                have haddsQ : AddsSound c i s2 sc1 s1.queue := hs1'.queueSound
                have haddsNew : AddsSound c i s2 sc1
                    (replayWitness c.table c.index (SatConfig.build c c.index).witnessed s2 s1.queue
                      v edges[idx]!.role edges[idx]!.target) :=
                  replayWitness_sound c i hm spec hs2' (hrep1' ▸ hrepI ▸ hv1) (hrep1' ▸ htlt)
                    haddsQ (fun x hx => by
                      obtain ⟨y, hr, hnp⟩ := hedgeWit x (hrep1' ▸ hx)
                      exact ⟨y, hr, hrep1' ▸ hnp⟩)
                let q3 := replayWitness c.table c.index
                  (SatConfig.build c c.index).witnessed s2 s1.queue
                  v edges[idx]!.role edges[idx]!.target
                let s3 : State := { s2 with queue := q3 }
                have hres : ∀ r', Pinner (s3, r',
                    addI.alter edges[idx]!.target fun a => some ((a.getD #[]).push (edges[idx]!.role, v))) := by
                  intro _
                  refine ⟨{ hs2' with queueSound := haddsNew }, ?_, hrep1'.trans hrepI, ?_⟩
                  · change InnAddSound c i s1.rep sc1 _
                    rw [hrep1']; exact haddI'
                  · change s1.out.getD v #[] = edges
                    rw [hout1']; exact houtI
                split
                · simp only [Id.run_pure]; exact hres _
                · simp only [Id.run_pure]; exact hres _
              · have hnef : (edges[idx]!.target != (s.out.getD v #[])[idx]!.target) = false :=
                  Bool.eq_false_iff.mpr hne
                simp only [hnef, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
                exact ⟨hsI, haddI, hrepI, houtI⟩
            · intro ⟨sF, remF, addF⟩ ⟨hsF, haddF, hrepF, _⟩
              simp only [Id.run_pure]
              exact ⟨sc1, hsF, haddF, hrepF ▸ hszLe1⟩
      · intro ⟨sFinal, remFinal, addFinal⟩ ⟨scF, hsF, haddF, _⟩
        simp only [Id.run_pure]
        exact ⟨⟨scF, applyInnBatch_sound c i spec hsF remFinal haddF⟩, fun _ hu => by simp at hu⟩

theorem satLoopGo_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    (fuel : Nat) (acc : StepAcc) (qi pi : Nat) (clashDirty : Bool)
    (hacc : ∃ scopeOf, StateSoundWith c i spec acc.st scopeOf ∧
      AddsSound c i acc.st scopeOf acc.adds ∧
      (∀ u ∈ acc.forward, u < acc.st.rep.size)) :
    ∃ scopeOf, StateSoundWith c i spec
      (satLoopGo c c.index paths (Relevance.build c c.index) (SatConfig.build c c.index)
        fuel acc qi pi clashDirty) scopeOf := by
  induction fuel generalizing acc qi pi clashDirty with
  | zero =>
    obtain ⟨sc, hs, hadds, _⟩ := hacc
    unfold satLoopGo State.putQueue
    exact ⟨sc, { pushAdds_sound c i spec hs hadds with }⟩
  | succ fuel ih =>
    unfold satLoopGo
    by_cases hq : qi < acc.adds.size
    · simp only [hq, ↓reduceIte]
      obtain ⟨sc, hs, hadds, hfwd⟩ := hacc
      obtain ⟨hv, hlbl⟩ := hadds.2 qi hq
      by_cases hc : (if h : acc.adds.nodes[qi]! < acc.st.labels.size then
          acc.st.labels[acc.adds.nodes[qi]!].contains acc.adds.labels[qi]! else false) = true
      · simp only [hc, ↓reduceIte]
        exact ih acc (qi + 1) pi clashDirty ⟨sc, hs, hadds, hfwd⟩
      · have hcf : (if h : acc.adds.nodes[qi]! < acc.st.labels.size then
            acc.st.labels[acc.adds.nodes[qi]!].contains acc.adds.labels[qi]! else false) = false :=
          Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        cases acc with
        | mk st0 adds0 fwd0 =>
          dsimp only at hs hadds hfwd hv hlbl ⊢
          have htrig := satStepTriggers_sound c i hm spec hs hadds hfwd hv hlbl
          cases htrEq : satStepTriggers c c.index paths (Relevance.build c c.index)
              (SatConfig.build c c.index) ⟨st0, adds0, fwd0⟩ adds0.nodes[qi]! adds0.labels[qi]! with
          | mk st1 adds1 fwd1 =>
            rw [htrEq] at htrig
            obtain ⟨hs1, hrep1, _, hadds1, hfwd1⟩ := htrig
            have hnode := satStepNode_sound c i hm spec hs1 hadds1 hfwd1 (hrep1 ▸ hv)
              (fun x hx => hlbl x (hrep1 ▸ hx))
            cases hndEq : satStepNode c c.index paths (SatConfig.build c c.index)
                ⟨st1, adds1, fwd1⟩ adds0.nodes[qi]! adds0.labels[qi]! with
            | mk st2 adds2 fwd2 =>
              rw [hndEq] at hnode
              obtain ⟨sc2, hs2, _, hadds2, hfwd2⟩ := hnode
              have hdrain : ∃ scopeOf, StateSoundWith c i spec (StepAcc.drainStateQueue ⟨st2, adds2, fwd2⟩).st scopeOf ∧
                  AddsSound c i (StepAcc.drainStateQueue ⟨st2, adds2, fwd2⟩).st scopeOf
                    (StepAcc.drainStateQueue ⟨st2, adds2, fwd2⟩).adds ∧
                  (∀ u ∈ (StepAcc.drainStateQueue ⟨st2, adds2, fwd2⟩).forward,
                    u < (StepAcc.drainStateQueue ⟨st2, adds2, fwd2⟩).st.rep.size) := by
                unfold StepAcc.drainStateQueue State.takeQueue
                split
                · exact ⟨sc2, hs2, hadds2, hfwd2⟩
                · exact ⟨sc2, { hs2 with queueSound := ⟨rfl, fun _ h => by cases h⟩ },
                    workQueue_append_sound
                      (P := fun u l => u < st2.rep.size ∧ ∀ x, nodePremise c i st2.rep sc2 u x → holds i x (c.concept l))
                      hadds2 hs2.queueSound,
                    hfwd2⟩
              exact ih _ (qi + 1) pi true hdrain
    · simp only [hq, ↓reduceIte]
      obtain ⟨sc, hs, hadds, hfwd⟩ := hacc
      by_cases hidle : (pi < acc.st.pathQueue.size || !acc.forward.isEmpty || clashDirty) = true
      · simp only [hidle, ↓reduceIte]
        have hw : WorkSound c i spec
            { st := acc.st.putQueue acc.adds, qi, pi, forward := acc.forward, clashDirty } := by
          unfold State.putQueue
          exact ⟨⟨sc, pushAdds_sound c i spec hs hadds⟩, hfwd⟩
        have hid := satStepIdle_sound c i hm spec hw
        cases hidEq : satStepIdle c c.index paths (SatConfig.build c c.index)
            (acc.st.putQueue acc.adds) qi pi acc.forward clashDirty with
        | mk st' qi' pi' fwd' cd' =>
          rw [hidEq] at hid
          obtain ⟨⟨sc', hs'⟩, hfwd'⟩ := hid
          dsimp only [State.takeQueue]
          exact ih ⟨{ st' with queue := {} }, st'.queue, fwd'⟩ qi' pi' cd'
            ⟨sc', { hs' with queueSound := ⟨rfl, fun _ h => by cases h⟩ }, hs'.queueSound, hfwd'⟩
      · have hidlef : (pi < acc.st.pathQueue.size || !acc.forward.isEmpty || clashDirty) = false :=
          Bool.eq_false_iff.mpr hidle
        simp only [hidlef, Bool.false_eq_true, ↓reduceIte]
        unfold State.putQueue
        exact ⟨sc, { pushAdds_sound c i spec hs hadds with }⟩

theorem satLoop_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    (fuel : Nat) (w : SatWork) (hw : WorkSound c i spec w) :
    ∃ scopeOf, StateSoundWith c i spec
      (satLoop c c.index paths (Relevance.build c c.index) (SatConfig.build c c.index) fuel w)
      scopeOf := by
  unfold satLoop State.takeQueue
  obtain ⟨sc, hs⟩ := hw.sound
  exact satLoopGo_sound c i hm spec fuel ⟨{ w.st with queue := {} }, w.st.queue, w.forward⟩ w.qi w.pi w.clashDirty
    ⟨sc, { hs with queueSound := ⟨rfl, fun _ h => by cases h⟩ }, hs.queueSound, hw.forwardLt⟩

theorem postClashPass_sound (c : CoreTBox p) (i : Interpretation Datatypes.datatypeMap)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) :
    StateSoundWith c i spec (postClashPass c c.index (SatConfig.build c c.index) st) scopeOf := by
  unfold postClashPass
  dsimp only
  let asymIds := p.chars.asymmetric.filterMap fun r => c.table.lookupRole (r, false)
  let P (sb : State × Bool) : Prop :=
    StateSoundWith c i spec sb.1 scopeOf ∧
    sb.1.rep = st.rep ∧ sb.1.out = st.out ∧ sb.1.labelList = st.labelList
  let Q (s : State) : Prop := StateSoundWith c i spec s scopeOf
  have hAfter1 : ∀ (sb1 : State × Bool), P sb1 →
      Q (do
        let mut st := sb1.1
        let mut dataClash := sb1.2
        if c.table.concepts.any isDataConcept then
          for v in [0:st.rep.size] do
            let ds := nodeData c.table st v
            if ds.isEmpty then continue
            let csp := SROIQD.Termination.mkSubjectsDataCSP p [(0, ds)] []
            if csp.isSROIQD && (SROIQD.Termination.solveDataCSP csp).isNone then
              st := { st with clashed := st.clashed.set! v true }
              dataClash := true
        if dataClash then st := st.closeClashes c.table c.index
        return st : Id _).run := by
    intro ⟨s1, dc1⟩ hP1
    have hAfter2 : ∀ (sb2 : State × Bool), P sb2 →
        Q (if sb2.2 = true then pure (f := Id) (sb2.1.closeClashes c.table c.index)
           else pure (f := Id) sb2.1).run := by
      intro ⟨s2, dc2⟩ ⟨hs2, _, _, _⟩
      cases dc2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Id.run_pure]
        exact hs2
      | true =>
        simp only [↓reduceIte, Id.run_pure]
        exact (closeClashes_sound c i hm spec hs2).1
    split
    · refine id_bind_inv P Q ?_ hAfter2
      -- Loop 2: per-node DataCSP clashes
      apply forIn_range_inv (P := P) hP1
      intro v _ hv ⟨s, dc⟩ ⟨hsS, hrepS, houtS, hllS⟩
      by_cases hemp : (nodeData c.table s v).isEmpty = true
      · simp only [hemp, ↓reduceIte, Id.run_pure]
        exact ⟨hsS, hrepS, houtS, hllS⟩
      · have hempf : (nodeData c.table s v).isEmpty = false := Bool.eq_false_iff.mpr hemp
        simp only [hempf, Bool.false_eq_true, ↓reduceIte]
        let csp := SROIQD.Termination.mkSubjectsDataCSP p [(0, nodeData c.table s v)] []
        by_cases hbad : (csp.isSROIQD && (SROIQD.Termination.solveDataCSP csp).isNone) = true
        · simp only [csp] at hbad
          simp only [hbad, ↓reduceIte, Id.run_pure]
          obtain ⟨hcsp, hnoneB⟩ := Bool.and_eq_true_iff.mp hbad
          have hnone : SROIQD.Termination.solveDataCSP csp = none :=
            Option.isNone_iff_eq_none.mp hnoneB
          have hvS : v < s.rep.size := hrepS ▸ hP1.2.1 ▸ hv
          have hunsat : ∀ x, ¬ nodePremise c i s.rep scopeOf v x := by
            intro x hx
            have hreal : csp.Realizes i (fun _ => x) := by
              refine SROIQD.Termination.mkSubjectsDataCSP_realizes_of_models hm ?_
                (fun _ h => by simp at h)
              intro sl hsl cpt hcpt
              simp only [List.mem_singleton] at hsl
              subst hsl
              unfold nodeData at hcpt
              obtain ⟨j, hj, hfilt⟩ := List.mem_filterMap.mp hcpt
              cases hcj : c.table.concepts[j]? with
              | none => simp [hcj] at hfilt
              | some cj =>
                rw [hcj] at hfilt
                have heq : cj = cpt := by
                  simp only [Option.filter] at hfilt
                  split at hfilt <;> simp at hfilt
                  exact hfilt
                subst heq
                have hjHold := hsS.labelListSound hvS hj x hx
                rw [c.concept_eq_of_getElem? hcj] at hjHold
                exact hjHold
            exact SROIQD.Termination.solveDataCSP_none_unsat hcsp hnone hreal
          exact ⟨setClashed_sound c i spec hsS hunsat, hrepS, houtS, hllS⟩
        · have hbadf : (csp.isSROIQD && (SROIQD.Termination.solveDataCSP csp).isNone) = false :=
            Bool.eq_false_iff.mpr hbad
          simp only [csp] at hbadf
          simp only [hbadf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
          exact ⟨hsS, hrepS, houtS, hllS⟩
    · exact hAfter2 (s1, dc1) hP1
  split
  · refine id_bind_inv P Q ?_ hAfter1
    -- Loop 1: role-characteristic edge clashes
    apply forIn_range_inv (P := P) ⟨hs, rfl, rfl, rfl⟩
    intro v _ hv ⟨s, dc⟩ hP
    apply forIn_array_inv (P := P) hP
    intro edge hedge ⟨s1, dc1⟩ ⟨hs1, hrep1, hout1, hll1⟩
    let sup := c.index.superRoles.getD edge.role #[]
    let cond := asymIds.any (fun r => sup.contains r && sup.contains (c.index.inverse.getD r r)) ||
      (SatConfig.build c c.index).disjointLoops.any (fun (a, b) =>
        (sup.contains a && sup.contains b) ||
        (sup.contains (c.index.inverse.getD a a) && sup.contains (c.index.inverse.getD b b)))
    by_cases hcond : cond = true
    · simp only [cond, asymIds, sup] at hcond
      simp only [hcond, ↓reduceIte, Id.run_pure]
      have hv1 : v < s1.rep.size := hrep1 ▸ hv
      have hedge1 : edge ∈ (s1.out.getD v #[]).toList := by
        rw [hout1, ← hP.2.2.1]; exact hedge
      have hunsat : ∀ x, ¬ nodePremise c i s1.rep scopeOf v x := by
        intro x hx
        obtain ⟨y, hy⟩ := hs1.outGroupSound v hv1 edge.group ⟨edge, hedge1, rfl⟩ x hx
        obtain ⟨hre, _, _⟩ := hy edge hedge1 rfl
        rcases Bool.or_eq_true_iff.mp hcond with hasym | hdisj
        · obtain ⟨r, hrMem, hrBoth⟩ := List.any_eq_true.mp hasym
          obtain ⟨hr1, hr2⟩ := Bool.and_eq_true_iff.mp hrBoth
          obtain ⟨rn, hrn, hlook⟩ := List.mem_filterMap.mp hrMem
          have hrSpec := Table.lookupRole_spec hlook
          have hrLt : r < c.table.roles.size := Table.lt_of_getElem? hrSpec
          have hxy : holdsOriented i (c.role r) x y :=
            c.index_superRoles_sound i hm (mem_of_contains_array hr1) x y hre
          have hinvxy : holdsOriented i (c.role (c.index.inverse.getD r r)) x y :=
            c.index_superRoles_sound i hm (mem_of_contains_array hr2) x y hre
          have hyx : holdsOriented i (c.role r) y x :=
            (holdsOriented_index_inverse c i hrLt x y).mp hinvxy
          rw [c.role_eq_of_getElem? hrSpec] at hxy hyx
          exact hm.asymmetric rn hrn x y hxy hyx
        · obtain ⟨⟨a, b⟩, habMem, habBoth⟩ := List.any_eq_true.mp hdisj
          rcases Bool.or_eq_true_iff.mp habBoth with hfwd | hrev
          · obtain ⟨ha1, hb1⟩ := Bool.and_eq_true_iff.mp hfwd
            exact satConfig_disjointLoops_sound c i hm habMem x y
              ⟨c.index_superRoles_sound i hm (mem_of_contains_array ha1) x y hre,
               c.index_superRoles_sound i hm (mem_of_contains_array hb1) x y hre⟩
          · obtain ⟨ha1, hb1⟩ := Bool.and_eq_true_iff.mp hrev
            obtain ⟨haLt, hbLt⟩ := satConfig_disjointLoops_lt c habMem
            have hayx : holdsOriented i (c.role a) y x :=
              (holdsOriented_index_inverse c i haLt x y).mp
                (c.index_superRoles_sound i hm (mem_of_contains_array ha1) x y hre)
            have hbyx : holdsOriented i (c.role b) y x :=
              (holdsOriented_index_inverse c i hbLt x y).mp
                (c.index_superRoles_sound i hm (mem_of_contains_array hb1) x y hre)
            exact satConfig_disjointLoops_sound c i hm habMem y x ⟨hayx, hbyx⟩
      exact ⟨setClashed_sound c i spec hs1 hunsat, hrep1, hout1, hll1⟩
    · have hcondf : cond = false := Bool.eq_false_iff.mpr hcond
      simp only [cond, asymIds, sup] at hcondf
      simp only [hcondf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      exact ⟨hs1, hrep1, hout1, hll1⟩
  · exact hAfter1 (st, false) ⟨hs, rfl, rfl, rfl⟩

/-! ### 6b. `∀`-weakening -/

theorem allWeakenOk_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} {spec : PathSpec paths c i}
    {st : State} {sc : Nat → List Nat} (hs : StateSoundWith c i spec st sc) {v k : Nat}
    (h : allWeakenOk c c.index st v k = true) :
    v < st.rep.size ∧ ∀ x, nodePremise c i st.rep sc v x → holds i x (c.concept k) := by
  unfold allWeakenOk at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, h⟩ := h
  refine ⟨hv, fun x hx => ?_⟩
  split at h
  · rename_i ρ g hk
    rw [c.concept_of_node_all hk]
    obtain ⟨rz, hrzMem, hrz⟩ := Array.any_eq_true'.mp h
    rw [Bool.and_eq_true] at hrz
    obtain ⟨hsup, hz⟩ := hrz
    have hU := hs.universalsSound v hv rz (Array.mem_toList_iff.mpr hrzMem) x hx
    intro y hxy
    have hzy := hU y (c.index_superRoles_sound i hm (mem_of_contains_array hsup) x y hxy)
    rcases Bool.or_eq_true_iff.mp hz with hzg | hnode
    · rw [beq_iff_eq.mp hzg] at hzy; exact hzy
    · split at hnode
      · rename_i w hw
        obtain ⟨hwlt, hwrep, hwsc⟩ := hs.nodeOfSound _ w hw
        exact hs.labelsSound w hwlt g (Std.HashSet.contains_iff_mem.mp hnode) y
          ⟨by rw [hwrep]; exact hzy, by rw [hwsc]; simp⟩
      · cases hnode
  · cases h

/-- Pushing checked `∀`-weakening consequences keeps the state sound. -/
theorem allWeakenPush_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} {spec : PathSpec paths c i}
    (cands : Std.HashMap Nat (Array (Nat × Nat)))
    {st : State} {sc : Nat → List Nat} (hs : StateSoundWith c i spec st sc) :
    StateSoundWith c i spec (allWeakenPush c c.index cands st) sc := by
  unfold allWeakenPush
  dsimp only
  let P := fun (q : WorkQueue) => q.nodes.size = q.labels.size ∧ ∀ k, k < q.nodes.size →
    q.nodes[k]! < st.rep.size ∧
    (∀ x, nodePremise c i st.rep sc q.nodes[k]! x → holds i x (c.concept q.labels[k]!))
  refine id_bind_inv P (fun s => StateSoundWith c i spec s sc) ?_ ?_
  · apply forIn_array_inv (P := P) hs.queueSound
    intro vk _ q hq
    split
    · rename_i hok
      obtain ⟨hv, hhold⟩ := allWeakenOk_sound c i hm hs hok
      exact workQueue_push_sound (P := fun u k => u < st.rep.size ∧
        ∀ x, nodePremise c i st.rep sc u x → holds i x (c.concept k)) hq.1 hq.2 ⟨hv, hhold⟩
    · exact hq
  · intro q hq
    exact { hs with queueSound := hq }

theorem allWeakenRounds_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    (cands : Std.HashMap Nat (Array (Nat × Nat))) (budget : Nat) :
    ∀ (n : Nat) (st : State), (∃ sc, StateSoundWith c i spec st sc) →
      ∃ sc, StateSoundWith c i spec
        (allWeakenRounds c c.index paths (Relevance.build c c.index) (SatConfig.build c c.index)
          cands budget n st) sc
  | 0, st, h => by unfold allWeakenRounds; exact h
  | n + 1, st, ⟨sc, hs⟩ => by
    unfold allWeakenRounds
    dsimp only
    split
    · exact ⟨sc, hs⟩
    · let w : SatWork := ⟨allWeakenPush c c.index cands st, st.queue.nodes.size,
        (allWeakenPush c c.index cands st).pathQueue.size, {}, true⟩
      have hw : WorkSound c i spec w := ⟨⟨sc, allWeakenPush_sound c i hm cands hs⟩, fun _ h => by simp [w] at h⟩
      exact allWeakenRounds_sound c i hm spec cands budget n _ (satLoop_sound c i hm spec budget _ hw)

/-! ### 7. Headline V3a soundness theorems -/

theorem saturateWithPaths_sound (c : CoreTBox p) (i : Interpretation Datatypes.datatypeMap)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    (seeds : Array Nat) (extra : Array (Nat × Nat) := #[])
    (hextra : ∀ sl ∈ extra.toList, ∀ x, holds i x (c.concept sl.1) → holds i x (c.concept sl.2)) :
    ∃ scopeOf, StateSoundWith c i spec
      (saturateWithPaths c c.index paths (Relevance.build c c.index) seeds extra) scopeOf := by
  unfold saturateWithPaths
  dsimp only
  let Pst (s : State) : Prop := ∃ sc, StateSoundWith c i spec s sc
  refine id_bind_inv Pst Pst ?_ ?_
  · apply forIn_array_inv (P := Pst) ⟨fun _ => [], stateSoundWith_empty c i spec⟩
    intro seed _ s ⟨sc, hsS⟩
    simp only [Id.run_pure]
    obtain ⟨sc', hs', _, _, _, _⟩ :=
      ensureWitness_sound c i spec hsS seed #[] (SatConfig.build c c.index).initial
        (fun tp htp => satConfig_initial_sound c i hm htp)
    exact ⟨sc', hs'⟩
  · intro st0 ⟨sc0, hs0⟩
    refine id_bind_inv (fun s => StateSoundWith c i spec s sc0) Pst ?_ ?_
    · apply forIn_array_inv (P := fun s => StateSoundWith c i spec s sc0) hs0
      intro sl hsl s hsS
      cases hns : s.nodeOf[sl.1]? with
      | none => simp only [Id.run_pure]; exact hsS
      | some v =>
        simp only [Id.run_pure]
        obtain ⟨hvlt, hvrep, hvsc⟩ := hsS.nodeOfSound sl.1 v hns
        exact { hsS with queueSound := (workQueue_push_sound
            (P := fun u k => u < s.rep.size ∧ ∀ x, nodePremise c i s.rep sc0 u x → holds i x (c.concept k))
            hsS.queueSound.1 hsS.queueSound.2
            ⟨hvlt, fun x hx => hextra sl hsl x (by simpa [nodePremise, hvrep] using hx.1)⟩) }
    · intro st1 hs1
      simp only [Id.run_pure]
      have hw : WorkSound c i spec { st := st1, qi := 0, pi := 0, forward := {}, clashDirty := true } :=
        ⟨⟨sc0, hs1⟩, fun _ h => by simp at h⟩
      obtain ⟨scLoop, hsLoop⟩ := allWeakenRounds_sound c i hm spec (allWeakenCands c)
        (max 20_000_000 (c.table.concepts.size * c.table.concepts.size * 16)) 8 _
        (satLoop_sound c i hm spec
          (max 20_000_000 (c.table.concepts.size * c.table.concepts.size * 16)) _ hw)
      have hsPost := postClashPass_sound c i hm spec hsLoop
      exact ⟨scLoop, { hsPost with
        disjWatchSound := fun _ _ _ h => by simp at h
        queueSound := ⟨rfl, fun _ h => by cases h⟩
        pathFactsSound := fun _ _ _ h => by simp at h
        pathQueueSound := fun _ h => by simp at h
      }⟩

theorem saturate_labels_sound (c : CoreTBox p) (i : Interpretation Datatypes.datatypeMap)
    (hm : p.Models i) (seeds : Array Nat) {a v b : Nat}
    (hnode : (saturate c c.index seeds).nodeOf[a]? = some v)
    (hmem : b ∈ (saturate c c.index seeds).labels.getD v {}) :
    ∀ x, holds i x (c.concept a) → holds i x (c.concept b) := by
  intro x hx
  obtain ⟨spec⟩ := pathConsequences_sound c i hm
  obtain ⟨sc, hs⟩ := saturateWithPaths_sound c i hm spec seeds #[] (fun _ h => by simp at h)
  unfold saturate at hnode hmem
  obtain ⟨hvlt, hvrep, hvsc⟩ := hs.nodeOfSound a v hnode
  exact hs.labelsSound v hvlt b hmem x ⟨by simpa [hvrep] using hx, by simp [hvsc]⟩

theorem saturate_clashed_unsat (c : CoreTBox p) (i : Interpretation Datatypes.datatypeMap)
    (hm : p.Models i) (seeds : Array Nat) {a v : Nat}
    (hnode : (saturate c c.index seeds).nodeOf[a]? = some v)
    (hcl : (saturate c c.index seeds).clashed.getD v false = true) :
    ∀ x, ¬ holds i x (c.concept a) := by
  intro x hx
  obtain ⟨spec⟩ := pathConsequences_sound c i hm
  obtain ⟨sc, hs⟩ := saturateWithPaths_sound c i hm spec seeds #[] (fun _ h => by simp at h)
  unfold saturate at hnode hcl
  obtain ⟨hvlt, hvrep, hvsc⟩ := hs.nodeOfSound a v hnode
  exact hs.clashedSound v hvlt hcl x ⟨by simpa [hvrep] using hx, by simp [hvsc]⟩

private theorem id_bind_const {α β : Type} {m : Id α} {f : α → Id β} {P : β → Prop}
    (hf : ∀ a, P (f a).run) : P (m >>= f).run := by
  rw [Id.run_bind]; exact hf m.run

private theorem statusWithPaths_state (c : CoreTBox p) (ix : CoreTBox.Index)
    (paths : PathConsequences) (st : State) :
    (statusWithPaths c ix paths st).state = st := by
  unfold statusWithPaths
  dsimp only
  let P (r : Result) : Prop := r.state = st
  change P _
  refine id_bind_const (P := P) (fun _ => id_bind_const (P := P) (fun _ =>
    id_bind_const (P := P) (fun _ => id_bind_const (P := P) (fun _ => rfl))))

theorem run_subsumers_sound (c : CoreTBox p) (i : Interpretation Datatypes.datatypeMap)
    (hm : p.Models i) (classes : List IRI) (signature : Std.HashSet IRI)
    {a b : IRI} {idx : Nat}
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hsub : b ∈ (subsumers c (run c classes).2 signature idx).toList) :
    ∀ x, i.classes a x → i.classes b x := by
  intro x hx
  unfold run at hsub
  dsimp only at hsub
  unfold subsumers at hsub
  rw [statusWithPaths_state] at hsub
  obtain ⟨spec⟩ := pathConsequences_sound c i hm
  have hsat := saturateWithPaths_sound c i hm spec
    ((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2)) #[]
    (fun _ h => by simp at h)
  generalize hstEq : saturateWithPaths c c.index (PathConsequences.build c c.index)
      (Relevance.build c c.index)
      ((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2)) = st at hsub hsat
  cases hno : st.nodeOf[idx]? with
  | none =>
    rw [hno] at hsub
    dsimp only at hsub
    simp [Id.run_pure] at hsub
  | some v =>
    rw [hno] at hsub
    dsimp only at hsub
    obtain ⟨sc, hs⟩ := hsat
    obtain ⟨hvlt, hvrep, hvsc⟩ := hs.nodeOfSound idx v hno
    have hprem : nodePremise c i st.rep sc v x := by
      refine ⟨?_, by simp [hvsc]⟩
      rw [hvrep, c.concept_eq_of_getElem? (Table.lookup_spec hlook)]
      exact hx
    let P (out : Array IRI) : Prop := ∀ cls ∈ out.toList, i.classes cls x
    have hall : P (do
        let __s ← forIn (st.labelList.getD v #[]) #[] fun j __s =>
          match c.table.nodes.getD j .top with
          | .lit a_1 true =>
            if signature.contains a_1 = true then pure (ForInStep.yield (__s.push a_1))
            else pure (ForInStep.yield __s)
          | _ => pure (ForInStep.yield __s)
        pure __s : Id _).run := by
      apply forIn_array_inv (P := P) (fun _ h => by simp at h)
      intro j hj out hout
      cases hnd : c.table.nodes.getD j .top with
      | lit cls pos =>
        cases pos with
        | false => simp only [Id.run_pure]; exact hout
        | true =>
          by_cases hsig : signature.contains cls = true
          · simp only [hsig, ↓reduceIte, Id.run_pure]
            intro cls' hcls'
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hcls'
            rcases hcls' with h0 | rfl
            · exact hout cls' h0
            · have hjH := hs.labelListSound hvlt hj x hprem
              rw [concept_of_nodeAt_lit c hnd] at hjH
              exact hjH
          · have hsigf : signature.contains cls = false := Bool.eq_false_iff.mpr hsig
            simp only [hsigf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hout
      | _ => simp only [Id.run_pure]; exact hout
    exact hall b hsub

theorem aboxSeeds_labels_sound {p : Problem} {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {a : Individual} {cpt : Concept}
    (hmem : (a, cpt) ∈ (aboxSeeds p).labels) :
    holds i (i.individuals a) cpt := by
  have hall : ∀ ac ∈ (aboxSeeds p).labels, holds i (i.individuals ac.1) ac.2 := by
    unfold aboxSeeds
    dsimp only
    let P (tup : Array Individual × Std.HashSet String × List (Individual × Concept)) : Prop :=
      ∀ ac ∈ tup.2.2, holds i (i.individuals ac.1) ac.2
    let Q (res : ABoxSeeds) : Prop := ∀ ac ∈ res.labels, holds i (i.individuals ac.1) ac.2
    refine id_bind_inv P Q ?_ ?_
    · apply forIn_list_inv (P := P) (fun _ h => by simp at h)
      intro ac hac ⟨inds, seen, labels⟩ hP
      simp only [Id.run_pure]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hm.classAssertions ac hac
      · exact hP x htl
    · intro s1 hs1
      refine id_bind_inv P Q ?_ ?_
      · apply forIn_list_inv (P := P) hs1
        intro rab hrab ⟨inds, seen, labels⟩ hP
        simp only [Id.run_pure]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ⟨i.individuals rab.2.2, hm.objAssertions rab hrab, rfl⟩
        · exact hP x htl
      · intro s2 hs2
        refine id_bind_const (P := Q) fun x1 => ?_
        refine id_bind_inv P Q ?_ ?_
        · apply forIn_list_inv (P := P) (init := (x1.1, x1.2, s2.2.2)) hs2
          intro ab hab ⟨inds, seen, labels⟩ hP
          simp only [Id.run_pure]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | h1
          · exact hm.sameInds ab hab
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact (hm.sameInds ab hab).symm
            · exact hP x h2
        · intro s4 hs4
          refine id_bind_const (P := Q) fun x2 => ?_
          refine id_bind_inv P Q ?_ ?_
          · apply forIn_list_inv (P := P) (init := (x2.1, x2.2, s4.2.2)) hs4
            intro dal hdal ⟨inds, seen, labels⟩ hP
            simp only [Id.run_pure]
            intro x hx
            rcases List.mem_cons.mp hx with rfl | htl
            · exact hm.dataAssertions dal hdal
            · exact hP x htl
          · intro s6 hs6
            refine id_bind_inv P Q ?_ ?_
            · apply forIn_list_inv (P := P) hs6
              intro dal hdal ⟨inds, seen, labels⟩ hP
              simp only [Id.run_pure]
              intro x hx
              rcases List.mem_cons.mp hx with rfl | htl
              · exact hm.negDataAssertions dal hdal
              · exact hP x htl
            · intro s7 hs7
              simp only [Id.run_pure]
              intro ac hac
              exact hs7 ac (List.mem_reverse.mp hac)
  exact hall (a, cpt) hmem

theorem runWithABox_inconsistent_unsat (c : CoreTBox p) (classes : List IRI)
    (hinc : (runWithABox c classes (aboxSeeds p)).2.2.inconsistent = true) :
    ∀ (i : Interpretation Datatypes.datatypeMap), ¬ p.Models i := by
  intro i hm
  have hfalse : (runWithABox c classes (aboxSeeds p)).2.2.inconsistent = false := by
    unfold runWithABox
    dsimp only
    let t := c.table
    let Pex (me : Bool × Array (Nat × Nat)) : Prop :=
      ∀ sl ∈ me.2.toList, ∀ x, holds i x (c.concept sl.1) → holds i x (c.concept sl.2)
    let Q (res : Array (IRI × Option Nat) × Result × ABoxStatus) : Prop :=
      res.2.2.inconsistent = false
    refine id_bind_inv Pex Q ?_ ?_
    · apply forIn_list_inv (P := Pex) (fun _ h => by simp at h)
      intro ac hac ⟨missing, extra⟩ hP
      cases hn : t.lookup (.nom ac.1 true) with
      | none => simp only [Id.run_pure]; exact hP
      | some n =>
        cases hl : t.lookup ac.2 with
        | none => simp only [Id.run_pure]; exact hP
        | some l =>
          simp only [Id.run_pure]
          intro sl hsl x hx
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hsl
          rcases hsl with h0 | rfl
          · exact hP sl h0 x hx
          · rw [c.concept_eq_of_getElem? (Table.lookup_spec hn)] at hx
            have hxeq : x = i.individuals ac.1 := hx
            subst hxeq
            rw [c.concept_eq_of_getElem? (Table.lookup_spec hl)]
            exact aboxSeeds_labels_sound i hm hac
    · intro ⟨missing, extra⟩ hextra
      dsimp only
      obtain ⟨spec⟩ := pathConsequences_sound c i hm
      have hsat := saturateWithPaths_sound c i hm spec
        ((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2) ++
          ((aboxSeeds p).individuals.map fun a => c.table.lookup (.nom a true)).filterMap id)
        extra hextra
      generalize hstEq : saturateWithPaths c c.index (PathConsequences.build c c.index)
          (Relevance.build c c.index)
          ((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2) ++
            ((aboxSeeds p).individuals.map fun a => c.table.lookup (.nom a true)).filterMap id)
          extra = st at hsat ⊢
      obtain ⟨sc, hs⟩ := hsat
      have hnodePrem : ∀ (a : Individual) (v : Nat),
          ((c.table.lookup (.nom a true)).bind fun k => st.nodeOf[k]?) = some v →
          v < st.rep.size ∧ nodePremise c i st.rep sc v (i.individuals a) := by
        intro a v hbind
        cases hj : c.table.lookup (.nom a true) with
        | none => simp [hj] at hbind
        | some j =>
          rw [hj] at hbind; simp only [Option.bind_some] at hbind
          obtain ⟨hvlt, hvrep, hvsc⟩ := hs.nodeOfSound j v hbind
          refine ⟨hvlt, ?_, by simp [hvsc]⟩
          rw [hvrep, c.concept_eq_of_getElem? (Table.lookup_spec hj)]
          rfl
      have hholdsNom : ∀ (v : Nat) (hv : v < st.rep.size) (b : Individual) (x : i.Object),
          nodePremise c i st.rep sc v x →
          (match c.table.lookup (.nom b true) with | some j => (st.labels.getD v {}).contains j | none => false) = true →
          x = i.individuals b := by
        intro v hv b x hx hnom
        cases hj : c.table.lookup (.nom b true) with
        | none => simp [hj] at hnom
        | some j =>
          rw [hj] at hnom
          have h := hs.labelsSound v hv j (Std.HashSet.contains_iff_mem.mp hnom) x hx
          rw [c.concept_eq_of_getElem? (Table.lookup_spec hj)] at h
          exact h
      -- Loop 1: abox.individuals
      let P1 (tup : Bool × Bool × Std.HashMap Nat Nat) : Prop := tup.1 = false
      refine id_bind_inv P1 Q ?_ ?_
      · apply forIn_array_inv (P := P1) rfl
        intro a _ ⟨inc, incomp, cr⟩ hinc0
        cases hna : ((c.table.lookup (.nom a true)).bind fun k => st.nodeOf[k]?) with
        | none => simp only [Id.run_pure]; exact hinc0
        | some v =>
          dsimp only
          obtain ⟨hvlt, hvprem⟩ := hnodePrem a v hna
          by_cases hcl : st.clashed.getD v false = true
          · exact absurd hvprem (hs.clashedSound v hvlt hcl (i.individuals a))
          · have hclf : st.clashed.getD v false = false := Bool.eq_false_iff.mpr hcl
            simp only [hclf, Bool.false_eq_true, ↓reduceIte]
            split <;> simp only [Id.run_pure] <;> exact hinc0
      · intro ⟨inc1, incomp1, cr1⟩ hinc1
        -- Loop 2: p.diffInds
        refine id_bind_inv (fun b => b = false) Q ?_ ?_
        · apply forIn_list_inv (P := fun b => b = false) hinc1
          intro ab hab incC hincC
          split
          · rename_i hany
            exfalso
            cases hna : ((c.table.lookup (.nom ab.1 true)).bind fun k => st.nodeOf[k]?) with
            | none => rw [hna] at hany; simp at hany
            | some va =>
              rw [hna] at hany; simp only [Option.any_some] at hany
              obtain ⟨hvalt, hvaprem⟩ := hnodePrem ab.1 va hna
              exact hm.diffInds ab hab (hholdsNom va hvalt ab.2 (i.individuals ab.1) hvaprem hany)
          · simp only [Id.run_pure]; exact hincC
        · intro inc2 hinc2
          -- Loop 3: p.negObjAssertions
          by_cases hnegNe : (!p.negObjAssertions.isEmpty) = true
          · simp only [hnegNe, ↓reduceIte]
            let nomReps : Array Nat := st.nodeOf.fold (init := #[]) fun acc j u =>
              match c.table.nodes.getD j .top with
              | .atom (.nom _ true) => acc.push u
              | _ => acc
            have hnomRepPrem : ∀ u ∈ nomReps.toList,
                u < st.rep.size ∧ ∃ ind, nodePremise c i st.rep sc u (i.individuals ind) := by
              have hfold : ∀ (l : List (Nat × Nat)) (acc : Array Nat),
                  (∀ j u, (j, u) ∈ l → st.nodeOf[j]? = some u) →
                  (∀ u ∈ acc.toList, u < st.rep.size ∧ ∃ ind, nodePremise c i st.rep sc u (i.individuals ind)) →
                  ∀ u ∈ (l.foldl (fun acc kv =>
                    match c.table.nodes.getD kv.1 .top with
                    | .atom (.nom _ true) => acc.push kv.2
                    | _ => acc) acc).toList,
                    u < st.rep.size ∧ ∃ ind, nodePremise c i st.rep sc u (i.individuals ind) := by
                intro l
                induction l with
                | nil => intro acc _ hacc; exact hacc
                | cons kv rest ih =>
                  intro acc hmem hacc
                  apply ih _ (fun j u h => hmem j u (List.mem_cons_of_mem kv h))
                  intro u hu
                  dsimp only at hu
                  split at hu
                  · rename_i ind hnd
                    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
                    rcases hu with hu0 | rfl
                    · exact hacc u hu0
                    · have hget := hmem kv.1 kv.2 (List.mem_cons_self ..)
                      obtain ⟨hult, hrep, hsc⟩ := hs.nodeOfSound kv.1 kv.2 hget
                      have hlt : kv.1 < c.table.nodes.size := Classical.byContradiction fun hge => by
                        have htop : c.table.nodes.getD kv.1 .top = .top := by
                          simp [Array.getD_eq_getD_getElem?, Nat.le_of_not_lt hge]
                        rw [htop] at hnd; cases hnd
                      have hnode : c.table.nodes[kv.1]? = some (.atom (.nom ind true)) := by
                        have hge := Array.getElem?_eq_getElem hlt
                        have hgetD : c.table.nodes.getD kv.1 .top = c.table.nodes[kv.1] := by
                          simp [Array.getD_eq_getD_getElem?, hge]
                        exact hge.trans (congrArg some (hgetD.symm.trans hnd))
                      have hconc : c.concept kv.1 = .nom ind true := c.concept_of_node_atom hnode
                      refine ⟨hult, ind, ?_⟩
                      unfold nodePremise
                      rw [hrep, hsc]
                      exact ⟨by rw [hconc]; rfl, fun _ h => by simp at h⟩
                  · exact hacc u hu
              have hEq : nomReps = st.nodeOf.toList.foldl (fun acc kv =>
                  match c.table.nodes.getD kv.1 .top with
                  | .atom (.nom _ true) => acc.push kv.2
                  | _ => acc) #[] := by
                exact Std.HashMap.fold_eq_foldl_toList
              rw [hEq]
              exact hfold st.nodeOf.toList #[]
                (fun j u h => Std.HashMap.mem_toList_iff_getElem?_eq_some.mp h)
                (fun _ h => by simp at h)
            let P3 (ii : Bool × Bool) : Prop := ii.1 = false
            refine id_bind_inv P3 Q ?_ ?_
            · apply forIn_list_inv (P := P3) hinc2
              intro rab hrab ⟨incC, incompC⟩ hincC
              have hneg := hm.negObjAssertions rab hrab
              cases hna : ((c.table.lookup (.nom rab.2.1 true)).bind fun k => st.nodeOf[k]?) with
              | none => simp only [Id.run_pure]; exact hincC
              | some va =>
                cases hnb : ((c.table.lookup (.nom rab.2.2 true)).bind fun k => st.nodeOf[k]?) with
                | none => simp only [Id.run_pure]; exact hincC
                | some vb =>
                  cases hρ : c.table.lookupRole (rab.1, false) with
                  | none => simp only [Id.run_pure]; exact hincC
                  | some ρ =>
                    dsimp only
                    have hρSpec := Table.lookupRole_spec hρ
                    have hρLt : ρ < c.table.roles.size := Table.lt_of_getElem? hρSpec
                    refine id_bind_inv (fun b => b = false) (stepInv P3) ?_ ?_
                    · apply forIn_array_inv (P := fun b => b = false) hincC
                      intro u hu b hb
                      obtain ⟨hult, ind, hindPrem⟩ := hnomRepPrem u hu
                      have hrevLoop : ∀ (b0 : Bool), b0 = false →
                          stepInv (fun b => b = false)
                            (Id.run (if (match c.table.lookup (.nom rab.2.2 true) with
                                | some j => (st.labels.getD u ∅).contains j
                                | none => false) = true then do
                              let __s ← forIn (st.out.getD u #[]) b0 fun (edge : WitnessEdge) __s =>
                                if ((c.index.superRoles.getD edge.role #[]).contains (c.index.inverse.getD ρ ρ) &&
                                    match c.table.lookup (.nom rab.2.1 true) with
                                    | some j => (st.labels.getD edge.target ∅).contains j
                                    | none => false) = true then
                                  pure (ForInStep.yield true)
                                else pure (ForInStep.yield __s)
                              pure (ForInStep.yield __s)
                            else pure (ForInStep.yield b0))) := by
                        intro b0 hb0
                        by_cases hub : (match c.table.lookup (.nom rab.2.2 true) with
                            | some j => (st.labels.getD u ∅).contains j
                            | none => false) = true
                        · rw [ite_eq_left hub]
                          have hindEqB := hholdsNom u hult rab.2.2 (i.individuals ind) hindPrem hub
                          have hubPrem : nodePremise c i st.rep sc u (i.individuals rab.2.2) :=
                            hindEqB ▸ hindPrem
                          refine id_bind_inv (fun b => b = false) (stepInv (fun b => b = false)) ?_ ?_
                          · apply forIn_array_inv (P := fun b => b = false) hb0
                            intro edge hedge b1 hb1
                            by_cases hcond : ((c.index.superRoles.getD edge.role #[]).contains (c.index.inverse.getD ρ ρ) &&
                                match c.table.lookup (.nom rab.2.1 true) with
                                | some j => (st.labels.getD edge.target ∅).contains j
                                | none => false) = true
                            · rw [ite_eq_left hcond]
                              exfalso
                              obtain ⟨hsup, hnaH⟩ := Bool.and_eq_true_iff.mp hcond
                              have htlt := (hs.outCountSound u hult edge hedge).1
                              obtain ⟨y, hy⟩ := hs.outGroupSound u hult edge.group ⟨edge, hedge, rfl⟩ (i.individuals rab.2.2) hubPrem
                              obtain ⟨hre, _, hynp⟩ := hy edge hedge rfl
                              have hinv := c.index_superRoles_sound i hm (mem_of_contains_array hsup) (i.individuals rab.2.2) y hre
                              have hry := (holdsOriented_index_inverse c i hρLt (i.individuals rab.2.2) y).mp hinv
                              rw [c.role_eq_of_getElem? hρSpec] at hry
                              have hya := hholdsNom edge.target htlt rab.2.1 y hynp hnaH
                              rw [hya] at hry
                              exact hneg hry
                            · rw [ite_eq_right hcond]; simp only [Id.run_pure]; exact hb1
                          · intro b1 hb1; simp only [Id.run_pure]; exact hb1
                        · rw [ite_eq_right hub]; simp only [Id.run_pure]; exact hb0
                      split
                      · rename_i hua
                        have hindEqA := hholdsNom u hult rab.2.1 (i.individuals ind) hindPrem hua
                        have huaPrem : nodePremise c i st.rep sc u (i.individuals rab.2.1) :=
                          hindEqA ▸ hindPrem
                        split
                        · rename_i hboth
                          exfalso
                          obtain ⟨hlo, hnbH⟩ := Bool.and_eq_true_iff.mp hboth
                          have hrr := hs.loopsSound u hult ρ (Std.HashSet.contains_iff_mem.mp hlo) (i.individuals rab.2.1) huaPrem
                          rw [c.role_eq_of_getElem? hρSpec] at hrr
                          have heq := hholdsNom u hult rab.2.2 (i.individuals rab.2.1) huaPrem hnbH
                          rw [← heq] at hneg
                          exact hneg hrr
                        · refine id_bind_inv (fun b => b = false) (stepInv (fun b => b = false)) ?_ ?_
                          · apply forIn_array_inv (P := fun b => b = false) hb
                            intro edge hedge b1 hb1
                            split
                            · rename_i hcond
                              exfalso
                              obtain ⟨hsup, hnbH⟩ := Bool.and_eq_true_iff.mp hcond
                              have htlt := (hs.outCountSound u hult edge hedge).1
                              obtain ⟨y, hy⟩ := hs.outGroupSound u hult edge.group ⟨edge, hedge, rfl⟩ (i.individuals rab.2.1) huaPrem
                              obtain ⟨hre, _, hynp⟩ := hy edge hedge rfl
                              have hry := c.index_superRoles_sound i hm (mem_of_contains_array hsup) (i.individuals rab.2.1) y hre
                              rw [c.role_eq_of_getElem? hρSpec] at hry
                              have hyb := hholdsNom edge.target htlt rab.2.2 y hynp hnbH
                              rw [hyb] at hry
                              exact hneg hry
                            · simp only [Id.run_pure]; exact hb1
                          · intro b1 hb1; exact hrevLoop b1 hb1
                      · exact hrevLoop b hb
                    · intro b1 hb1; simp only [Id.run_pure]; exact hb1
            · intro ⟨inc3, incomp3⟩ hinc3
              split <;> simp only [Id.run_pure] <;> exact hinc3
          · rw [ite_eq_right hnegNe]
            split <;> exact hinc2
  rw [hfalse] at hinc; cases hinc

