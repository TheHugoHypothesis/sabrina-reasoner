import Sabrina.OWL2.Saturation.Graph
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

theorem witnessedRestrictions_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {r f k : Nat} (hk : k ∈ ((witnessedRestrictions c.table).getD (r, f) #[]).toList) :
    ∀ x, (∃ y, holdsOriented i (c.role r) x y ∧ holds i y (c.concept f)) →
      holds i x (c.concept k) := by
  have hmem : ∀ r f k, k ∈ ((witnessedRestrictions c.table).getD (r, f) #[]).toList →
      c.table.nodes[k]? = some (.some r f) ∨ c.table.nodes[k]? = some (.min 1 r f) := by
    unfold witnessedRestrictions
    dsimp only [Id.run]
    let P (m : Std.HashMap (Nat × Nat) (Array Nat)) : Prop :=
      ∀ r f k, k ∈ (m.getD (r, f) #[]).toList →
        c.table.nodes[k]? = some (.some r f) ∨ c.table.nodes[k]? = some (.min 1 r f)
    apply forIn_range_inv (P := P)
    · intro r f k h; simp at h
    · intro idx _ hlt m hm
      dsimp only [Id.run]
      have hget : c.table.nodes[idx]? = some c.table.nodes[idx] := Array.getElem?_eq_getElem hlt
      have hgetD : c.table.nodes.getD idx .top = c.table.nodes[idx] := by
        simp [Array.getD_eq_getD_getElem?, hget]
      cases hnd : c.table.nodes.getD idx .top with
      | some r' f' =>
        simp only
        intro r f k hk'
        rcases (mem_alter_push m (r', f') (r, f) idx k).mp hk' with h1 | ⟨heq, rfl⟩
        · exact hm r f k h1
        · cases heq; exact .inl (hget.trans (congrArg some (hgetD.symm.trans hnd)))
      | min n r' f' =>
        cases n with
        | zero => exact hm
        | succ n' =>
          cases n' with
          | zero =>
            simp only
            intro r f k hk'
            rcases (mem_alter_push m (r', f') (r, f) idx k).mp hk' with h1 | ⟨heq, rfl⟩
            · exact hm r f k h1
            · cases heq; exact .inr (hget.trans (congrArg some (hgetD.symm.trans hnd)))
          | succ _ => exact hm
      | _ => exact hm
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
    let P (m : Std.HashMap Nat (Array Nat)) : Prop :=
      ∀ sub sup, sup ∈ (m.getD sub #[]).toList → ∀ x, holds i x (c.concept sub) → holds i x (c.concept sup)
    apply foldl_array_inv (P := P)
    · intro sub sup h; simp at h
    · intro m hmap e he
      split
      · intro sub sup h
        rcases (mem_alter_push m e.1 sub e.2 sup).mp h with h1 | ⟨rfl, rfl⟩
        · exact hmap sub sup h1
        · exact (c.tbox_iff i).mpr hm.tbox e he
      · exact hmap
  exact ⟨hbp.1, hbp.2, hct⟩

theorem relevance_fire_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) (lab : Std.HashSet Nat) (labels : Array Nat) (v id : Nat)
    (adds : Array (Nat × Nat)) (x : i.Object)
    (hlab : ∀ j ∈ lab, holds i x (c.concept j))
    (hlist : ∀ j ∈ labels.toList, holds i x (c.concept j))
    (hid : holds i x (c.concept id))
    (hadds : ∀ u j, (u, j) ∈ adds.toList → u = v → holds i x (c.concept j)) :
    ∀ u j, (u, j) ∈ ((Relevance.build c c.index).fire lab labels v id adds).toList →
      u = v → holds i x (c.concept j) := by
  obtain ⟨hbin, hpair, hct⟩ := relevance_sound c i hm
  unfold Relevance.fire
  let P (acc : Array (Nat × Nat)) : Prop :=
    ∀ u j, (u, j) ∈ acc.toList → u = v → holds i x (c.concept j)
  have htail : ∀ acc, P acc → P (ForIn.forIn (m := Id) ((Relevance.build c c.index).conjTold.getD id #[])
      acc fun j __s => pure (ForInStep.yield (__s.push (v, j)))).run := by
    intro acc hacc
    apply forIn_array_inv (P := P) hacc
    intro j hj b hb
    simp only [Id.run_pure]
    intro u k hk huv
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hk
    rcases hk with h0 | heq
    · exact hb u k h0 huv
    · cases heq; exact hct id j hj x hid
  change P _
  dsimp only
  split
  · rw [Id.run_bind, Id.run_bind, Id.run_pure]
    apply htail
    apply forIn_array_inv (P := P) hadds
    intro ok hok acc hacc
    by_cases hcont : lab.contains ok.1 = true
    · simp only [hcont, ↓reduceIte, Id.run_pure]
      intro u j hj huv
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hj
      rcases hj with h0 | heq
      · exact hacc u j h0 huv
      · cases heq; exact hbin id ok.1 ok.2 hok x hid (hlab ok.1 (Std.HashSet.contains_iff_mem.mp hcont))
    · have hcf : lab.contains ok.1 = false := Bool.eq_false_iff.mpr hcont
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      exact hacc
  · rw [Id.run_bind, Id.run_bind, Id.run_pure]
    apply htail
    apply forIn_array_inv (P := P) hadds
    intro o ho acc hacc
    rw [Id.run_bind, Id.run_pure]
    apply forIn_array_inv (P := P) hacc
    intro k hk acc' hacc'
    simp only [Id.run_pure]
    intro u j hj huv
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hj
    rcases hj with h0 | heq
    · exact hacc' u j h0 huv
    · cases heq; exact hpair id o k hk x hid (hlist o ho)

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

theorem satConfig_selfLabels_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {s : Nat} {pos : Bool} {lbl : Nat}
    (h : (pos, lbl) ∈ ((SatConfig.build c c.index).selfLabels.getD s #[]).toList) :
    ∀ x, holdsOriented i (c.role s) x x →
      if pos then holds i x (c.concept lbl) else ¬ holds i x (c.concept lbl) := by
  unfold SatConfig.build at h
  dsimp only at h
  let P (m : Std.HashMap Nat (Array (Bool × Nat))) : Prop :=
    ∀ s pos lbl, (pos, lbl) ∈ (m.getD s #[]).toList →
      ∀ x, holdsOriented i (c.role s) x x →
        if pos then holds i x (c.concept lbl) else ¬ holds i x (c.concept lbl)
  have hall : P (c.table.concepts.foldl (init := ({} : Std.HashMap Nat (Array (Bool × Nat)))) fun acc label =>
      match label with
      | .self r positive =>
        match c.table.lookupRole r, c.table.lookup label with
        | some id, some j => acc.alter id (fun old => some ((old.getD #[]).push (positive, j)))
        | _, _ => acc
      | _ => acc) := by
    apply foldl_array_inv (P := P)
    · intro s pos lbl h0; simp at h0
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
            rcases (mem_alter_push m id s (positive, idx) (pos, lbl)).mp hmem with h0 | ⟨rfl, heq⟩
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

theorem pathConsequences_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) :
    Nonempty (PathSpec (PathConsequences.build c c.index) c i) := by
  unfold PathConsequences.build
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
              fun _ _ _ h => by simp at h,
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
                                seeds := __s.seeds.alter x.1 fun old => some ((old.getD #[]).push (endState, x.2.1))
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
                                rcases (mem_alter_push o'.seeds tgt.1 seed (endState, tgt.2.1) (q, query)).mp hmem with h0 | ⟨rfl, heq⟩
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
          simp only [Id.run_pure]
          exact ⟨{
            rel := rel
            queryPred := qPred
            seeds_sound := fun seed q query hmem => (hseeds seed q query hmem).2
            reverseStep_sound := fun r after before hmem => (hrev r after before hmem).2.2
            conclusions_sound := fun q query lbl hmem => (hconcl q query lbl hmem).2
          }⟩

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
  queueSound : ∀ vj ∈ st.queue.toList,
    vj.1 < st.rep.size ∧ (∀ x, nodePremise c i st.rep scopeOf vj.1 x → holds i x (c.concept vj.2))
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
  queueSound := fun _ h => by simp at h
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
            loops := st.loops.push {}, labels := st.labels.push {}, labelList := st.labelList.push #[]
            out := st.out.push #[], inn := st.inn.push #[], clashed := st.clashed.push false
            queue := st.queue.push (v, f)
            nodeOf := st.nodeOf.insert f v }
        else
          { st with
            rep := st.rep.push f, universals := st.universals.push #[], functional := st.functional.push #[]
            loops := st.loops.push {}, labels := st.labels.push {}, labelList := st.labelList.push #[]
            out := st.out.push #[], inn := st.inn.push #[], clashed := st.clashed.push false
            queue := st.queue.push (v, f)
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
      have hqEq0 : st0.queue = st.queue.push (v, f) := by subst hst0; split <;> rfl
      have hnwEq0 : st0.nominalWatch = st.nominalWatch := by subst hst0; split <;> rfl
      have hdwEq0 : st0.disjWatch = st.disjWatch := by subst hst0; split <;> rfl
      have hpfEq0 : st0.pathFacts = st.pathFacts := by subst hst0; split <;> rfl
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
          obtain ⟨hwlt, hult, himp⟩ := hs.nominalWatchSound w u hu
          exact ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe, Nat.lt_of_lt_of_le hult hext0.sizeLe,
            fun x hx => (hext0.nodePremise_iff hwlt x).mpr (himp x ((hext0.nodePremise_iff hult x).mp hx))⟩
        disjWatchSound := by
          intro w u d hud
          rw [hdwEq0] at hud
          obtain ⟨hwlt, hult, hdH, hdisj⟩ := hs.disjWatchSound w u d hud
          refine ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe, Nat.lt_of_lt_of_le hult hext0.sizeLe,
            fun x hx => hdH x ((hext0.nodePremise_iff hult x).mp hx), fun l r hlr => ?_⟩
          rcases hdisj l r hlr with h1 | h2
          · exact .inl (hnodeOfMono l w h1)
          · exact .inr (hnodeOfMono r w h2)
        queueSound := by
          intro vj hvj
          rw [hqEq0, Array.toList_push, List.mem_append, List.mem_singleton] at hvj
          rcases hvj with h0 | heq
          · obtain ⟨hult, hq⟩ := hs.queueSound vj h0
            exact ⟨Nat.lt_of_lt_of_le hult hext0.sizeLe,
              fun x hx => hq x ((hext0.nodePremise_iff hult x).mp hx)⟩
          · cases heq
            exact ⟨by rw [hsz0]; omega, fun x hx => by simpa [nodePremise, hrepV] using hx.1⟩
        pathFactsSound := by
          intro w q query hmem
          rw [hpfEq0] at hmem
          obtain ⟨hwlt, hpf⟩ := hs.pathFactsSound w q query hmem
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
        Pst { s with queue := s.queue.push (v, lbl) } := by
      intro s lbl ⟨hsS, hextS, hvlt, hvrep, hvsc⟩ hlbl
      refine ⟨{ hsS with queueSound := ?_ },
        ⟨hextS.sizeLe, hextS.repEq, hextS.scopeEq, hextS.nodeOfMono,
         hextS.labelsEq, hextS.labelListEq, hextS.outEq,
         hextS.universalsEq, hextS.functionalEq, hextS.loopsEq⟩, hvlt, hvrep, hvsc⟩
      intro vj hvj
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hvj
      rcases hvj with h0 | heq
      · exact hsS.queueSound vj h0
      · cases heq; exact ⟨hvlt, hlbl⟩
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
      simp only [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert] at hmem
      by_cases hvw : (v == w) = true
      · simp only [hvw, ↓reduceIte, Option.getD_some] at hmem
        have hveq : v = w := beq_iff_eq.mp hvw
        subst hveq
        rcases Std.HashSet.mem_insert.mp hmem with heq | h0
        · have hp : (q, query) = (q', query') := beq_iff_eq.mp heq
          cases hp; exact ⟨hv, hfact⟩
        · exact hs.pathFactsSound v q' query' (by simpa [Std.HashMap.getD_eq_getD_getElem?] using h0)
      · simp only [hvw, Bool.false_eq_true, ↓reduceIte] at hmem
        exact hs.pathFactsSound w q' query' (by simpa [Std.HashMap.getD_eq_getD_getElem?] using hmem)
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

theorem advance_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v q query : Nat}
    (hv : v < st.rep.size)
    (hfact : ∀ x, nodePremise c i st.rep scopeOf v x → ∃ y, spec.rel q x y ∧ spec.queryPred query y) :
    StateSoundWith c i spec (paths.advance st v q query) scopeOf := by
  unfold PathConsequences.advance
  dsimp only
  let P (s : State) : Prop :=
    StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.inn = st.inn ∧ s.loops = st.loops
  refine id_bind_inv P (fun s => StateSoundWith c i spec s scopeOf) ?_ ?_
  · apply forIn_array_inv (P := P) ⟨hs, rfl, rfl, rfl⟩
    intro lbl hlbl s ⟨hsS, hrep, hinn, hlo⟩
    by_cases hc : (s.labels.getD v {}).contains lbl = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      exact ⟨hsS, hrep, hinn, hlo⟩
    · have hcf : (s.labels.getD v {}).contains lbl = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.not_false, ↓reduceIte, Id.run_pure]
      refine ⟨{ hsS with queueSound := ?_ }, hrep, hinn, hlo⟩
      intro vj hvj
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hvj
      rcases hvj with h0 | heq
      · exact hsS.queueSound vj h0
      · cases heq
        refine ⟨hrep ▸ hv, fun x hx => ?_⟩
        obtain ⟨y, hxy, hqy⟩ := hfact x (hrep ▸ hx)
        exact spec.conclusions_sound q query lbl hlbl x y hxy hqy
  · intro s1 hs1
    refine id_bind_inv P (fun s => StateSoundWith c i spec s scopeOf) ?_ ?_
    · apply forIn_array_inv (P := P) hs1
      intro rp hrp s ⟨hsS, hrep, hinn, hlo⟩
      simp only [Id.run_pure]
      have hrp0 : rp ∈ (st.inn.getD v #[]).toList := hs1.2.2.1 ▸ hrp
      obtain ⟨hplt, hinnS⟩ := hs.innSound v hv rp hrp0
      have hsb := stepBack_sound c i spec hsS (u := rp.2) (r := rp.1) (q := q) (query := query) (hrep ▸ hplt)
        (fun x hx => by
          obtain ⟨y, hxy, hvy⟩ := hinnS x (hrep ▸ hx)
          obtain ⟨z, hyz, hqz⟩ := hfact y hvy
          exact ⟨y, z, hxy, hyz, hqz⟩)
      exact ⟨hsb.1, hsb.2.1.trans hrep, hsb.2.2.2.2.2.2.1.trans hinn, hsb.2.2.2.2.2.2.2.1.trans hlo⟩
    · intro s2 hs2
      refine id_bind_inv P (fun s => StateSoundWith c i spec s scopeOf) ?_ ?_
      · apply forIn_hashSet_inv (P := P) hs2
        intro r hr s ⟨hsS, hrep, hinn, hlo⟩
        simp only [Id.run_pure]
        have hr0 : r ∈ st.loops.getD v {} := hs2.2.2.2 ▸ hr
        have hloop := hs.loopsSound v hv r hr0
        have hsb := stepBack_sound c i spec hsS (u := v) (r := r) (q := q) (query := query) (hrep ▸ hv)
          (fun x hx => by
            have hxx := hloop x (hrep ▸ hx)
            obtain ⟨z, hxz, hqz⟩ := hfact x (hrep ▸ hx)
            exact ⟨x, z, hxx, hxz, hqz⟩)
        exact ⟨hsb.1, hsb.2.1.trans hrep, hsb.2.2.2.2.2.2.1.trans hinn, hsb.2.2.2.2.2.2.2.1.trans hlo⟩
      · intro s3 hs3; simp only [Id.run_pure]; exact hs3.1

theorem scopeFor_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v r g : Nat}
    (hv : v < st.rep.size) (hg : g ∈ (st.scopeFor c.index v r).toList) :
    ∀ x, nodePremise c i st.rep scopeOf v x →
      ∀ y, holdsOriented i (c.role r) x y → holds i y (c.concept g) := by
  unfold State.scopeFor at hg
  have hg' : g ∈ ((st.universals.getD v #[]).foldl (init := ({} : Std.HashSet Nat)) fun scope (s, g') =>
      if (c.index.superRoles.getD r #[]).contains s then scope.insert g' else scope) := by
    exact Std.HashSet.mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp hg)
  let P (sc : Std.HashSet Nat) : Prop :=
    ∀ g' ∈ sc, ∀ x, nodePremise c i st.rep scopeOf v x →
      ∀ y, holdsOriented i (c.role r) x y → holds i y (c.concept g')
  have hall : P ((st.universals.getD v #[]).foldl (init := ({} : Std.HashSet Nat)) fun scope (s, g') =>
      if (c.index.superRoles.getD r #[]).contains s then scope.insert g' else scope) := by
    apply foldl_array_inv (P := P)
    · intro _ h; simp at h
    · intro sc hsc sg hsg
      by_cases hc : (c.index.superRoles.getD r #[]).contains sg.1 = true
      · simp only [hc, ↓reduceIte]
        intro g' hg' x hx y hxy
        rcases Std.HashSet.mem_insert.mp hg' with heq | h0
        · rw [← beq_iff_eq.mp heq]
          exact hs.universalsSound v hv sg hsg x hx y
            (c.index_superRoles_sound i hm (mem_of_contains_array hc) x y hxy)
        · exact hsc g' h0 x hx y hxy
      · have hcf : (c.index.superRoles.getD r #[]).contains sg.1 = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact hsc
  exact hall g hg'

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
            | none => simp [Std.HashMap.getD_eq_getD_getElem?, hprev] at h0
            | some prev =>
              simp only [Std.HashMap.getD_eq_getD_getElem?, hprev, Option.getD_some] at h0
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
        refine ⟨{ hsS with queueSound := ?_ },
          hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc, hdw⟩
        intro vj hvj
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hvj
        rcases hvj with h0 | heq
        · exact hsS.queueSound vj h0
        · cases heq
          refine ⟨hrep ▸ hv, fun x hx => ?_⟩
          have h := hpu x (hrep ▸ hx); rw [hres] at h; exact h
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
    {adds : Array (Nat × Nat)} {v ρ f : Nat}
    (hv : v < st.rep.size)
    (hadds : ∀ vj ∈ adds.toList, vj.1 < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf vj.1 x → holds i x (c.concept vj.2)))
    (hwit : ∀ x, nodePremise c i st.rep scopeOf v x →
      ∃ y, holdsOriented i (c.role ρ) x y ∧ holds i y (c.concept f)) :
    ∀ vj ∈ (addWitnessed c.index (witnessedRestrictions c.table) adds v ρ f).toList,
      vj.1 < st.rep.size ∧ (∀ x, nodePremise c i st.rep scopeOf vj.1 x → holds i x (c.concept vj.2)) := by
  unfold addWitnessed
  dsimp only
  let P (acc : Array (Nat × Nat)) : Prop :=
    ∀ vj ∈ acc.toList, vj.1 < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf vj.1 x → holds i x (c.concept vj.2))
  refine id_bind_inv P P ?_ (fun acc hacc => by simp only [Id.run_pure]; exact hacc)
  apply forIn_array_inv (P := P) hadds
  intro r hr acc hacc
  refine id_bind_inv P (stepInv P) ?_ (fun acc' hacc' => by simp only [Id.run_pure]; exact hacc')
  apply forIn_array_inv (P := P) hacc
  intro lbl hlbl acc' hacc'
  simp only [Id.run_pure]
  intro vj hvj
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hvj
  rcases hvj with h0 | heq
  · exact hacc' vj h0
  · cases heq
    refine ⟨hv, fun x hx => ?_⟩
    obtain ⟨y, hxy, hfy⟩ := hwit x hx
    exact witnessedRestrictions_sound c i hlbl x ⟨y, c.index_superRoles_sound i hm hr x y hxy, hfy⟩

theorem replayWitness_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {adds : Array (Nat × Nat)} {v ρ w : Nat}
    (hv : v < st.rep.size) (hw : w < st.rep.size)
    (hadds : ∀ vj ∈ adds.toList, vj.1 < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf vj.1 x → holds i x (c.concept vj.2)))
    (hedge : ∀ x, nodePremise c i st.rep scopeOf v x →
      ∃ y, holdsOriented i (c.role ρ) x y ∧ nodePremise c i st.rep scopeOf w y) :
    ∀ vj ∈ (replayWitness c.table c.index (witnessedRestrictions c.table) st adds v ρ w).toList,
      vj.1 < st.rep.size ∧ (∀ x, nodePremise c i st.rep scopeOf vj.1 x → holds i x (c.concept vj.2)) := by
  unfold replayWitness
  dsimp only
  let P (acc : Array (Nat × Nat)) : Prop :=
    ∀ vj ∈ acc.toList, vj.1 < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf vj.1 x → holds i x (c.concept vj.2))
  refine id_bind_inv P P ?_ (fun acc hacc => by simp only [Id.run_pure]; exact hacc)
  apply forIn_array_inv (P := P) hadds
  intro j hj acc hacc
  have hacc1 : P (addWitnessed c.index (witnessedRestrictions c.table) acc v ρ j) :=
    addWitnessed_sound c i hm hv hacc (fun x hx => by
      obtain ⟨y, hxy, hwy⟩ := hedge x hx
      exact ⟨y, hxy, hs.labelListSound hw hj y hwy⟩)
  cases hnd : c.table.nodes.getD j .top with
  | all r g =>
    by_cases hc : (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).contains r = true
    · simp only [hc, ↓reduceIte, Id.run_pure]
      intro vj hvj
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hvj
      rcases hvj with h0 | heq
      · exact hacc1 vj h0
      · cases heq
        refine ⟨hv, fun x hx => ?_⟩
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
          have hsub := c.index_superRoles_sound i hm (mem_of_contains_array hc) y x
          apply hsub
          -- Need ρ < c.table.roles.size! Wait: if ρ ≥ c.table.roles.size, then superRoles[inv ρ] = #[], contradicting hc!
          have hρlt : ρ < c.table.roles.size := by
            apply Classical.byContradiction; intro hnot
            have hge : c.table.roles.size ≤ ρ := Nat.le_of_not_lt hnot
            have hisz : c.index.inverse.size = c.table.roles.size := by simp [CoreTBox.index]
            have hinv : c.index.inverse.getD ρ ρ = ρ := by
              simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hisz ▸ hge)]
            rw [hinv] at hc
            have hssz : c.index.superRoles.size = c.table.roles.size := by simp [CoreTBox.index]
            have hem : c.index.superRoles.getD ρ #[] = #[] := by
              simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hssz ▸ hge)]
            rw [hem] at hc; simp at hc
          exact (holdsOriented_index_inverse c i hρlt y x).mpr hxy
    · have hcf : (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).contains r = false :=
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
                ({ s with queue := s.queue.push (u, surviving) }, pend)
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
                    ({ s with queue := s.queue.push (u, surv) }, pend)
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
                  refine ⟨{ hsS with queueSound := ?_ }, hrep, hno, hdw, hp⟩
                  intro vj hvj
                  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hvj
                  rcases hvj with h0 | heq
                  · exact hsS.queueSound vj h0
                  · cases heq; exact ⟨hrep ▸ huLt, fun x hx => hsurv' x (hrep ▸ hx)⟩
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
  refine id_bind_inv P (fun s => StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep) ?_ ?_
  · apply forIn_range_inv (P := P) ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro v _ hvLt s0 hs0
    refine id_bind_inv P (stepInv P) ?_ ?_
    · -- Loop 1: Condition 5 (edge.count > 1 with forced nominal)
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
    · intro s1 hs1
      -- Loop 2: upper bounds (.max m r d) against loops and edges
      refine id_bind_inv P (stepInv P) ?_ (fun s2 hs2 => by simp only [Id.run_pure]; exact hs2)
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
  · intro sFinal ⟨hsF, hrepF, _, _, _, _, _, _⟩
    simp only [Id.run_pure]
    have hpend : ∀ v ∈ (List.range sFinal.rep.size).filter (sFinal.clashed.getD · false),
        v < sFinal.rep.size ∧ sFinal.clashed.getD v false = true := by
      intro v hv
      obtain ⟨hvR, hvCl⟩ := List.mem_filter.mp hv
      exact ⟨List.mem_range.mp hvR, hvCl⟩
    have hprop := propagateClashes_sound c i spec (sFinal.rep.size + 1) _ sFinal scopeOf hsF hpend
    exact ⟨hprop.1, hprop.2.trans hrepF⟩

/-! ### 6. Soundness of `satStepPop`, `satStepIdle`, `satLoop`, and `postClashPass` -/

def AddsSound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (st : State) (scopeOf : Nat → List Nat) (adds : Array (Nat × Nat)) : Prop :=
  ∀ vj ∈ adds.toList, vj.1 < st.rep.size ∧
    (∀ x, nodePremise c i st.rep scopeOf vj.1 x → holds i x (c.concept vj.2))

theorem addsSound_of_extends {c : CoreTBox p} {dm : DatatypeMap} {i : Interpretation dm}
    {st st' : State} {s s' : Nat → List Nat} (hext : ExtendsState st st' s s')
    {adds : Array (Nat × Nat)} (ha : AddsSound c i st s adds) : AddsSound c i st' s' adds := by
  intro vj hvj
  obtain ⟨hult, hhold⟩ := ha vj hvj
  exact ⟨Nat.lt_of_lt_of_le hult hext.sizeLe,
    fun x hx => hhold x ((hext.nodePremise_iff hult x).mp hx)⟩

theorem pushAdds_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf)
    {adds : Array (Nat × Nat)} (hadds : AddsSound c i st scopeOf adds) :
    StateSoundWith c i spec { st with queue := adds.foldl Array.push st.queue } scopeOf := by
  refine { hs with queueSound := ?_ }
  let P (q : Array (Nat × Nat)) : Prop :=
    ∀ vj ∈ q.toList, vj.1 < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf vj.1 x → holds i x (c.concept vj.2))
  apply foldl_array_inv (P := P) hs.queueSound
  intro q hq vj hvj
  intro ab hab
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hab
  rcases hab with h0 | rfl
  · exact hq ab h0
  · exact hadds ab hvj

structure WorkSound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i) (w : SatWork) : Prop where
  sound : ∃ scopeOf, StateSoundWith c i spec w.st scopeOf
  forwardLt : ∀ u ∈ w.forward, u < w.st.rep.size

