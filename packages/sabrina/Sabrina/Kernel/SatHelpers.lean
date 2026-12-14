import Sabrina.Calculi.Saturation.State
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# Shared Kernel helpers for saturation checking and completeness

Pure `ForIn`/`foldl`/`Array`/`HashMap`/`HashSet` invariant combinators, cardinality
helpers, and data-implication soundness lemmas. Depends only on `Calculi/Saturation/State.lean`
(never on the saturation engine `Graph.lean`).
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

/-! ### 2. Small `Array` / `HashMap` / `HashSet` helpers -/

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

theorem getElem?_getD_modify_insert_map {α : Type}
    (arr : Array (Std.HashMap Nat α)) (i i' k k' : Nat) (v w : α) :
    ((arr.modify i (fun m => m.insert k v)).getD i' {})[k']? = some w →
      (arr.getD i' {})[k']? = some w ∨ (i = i' ∧ k = k' ∧ v = w) := by
  intro h
  by_cases hi : i' < arr.size
  · have hi' : i' < (arr.modify i (fun m => m.insert k v)).size := by simpa using hi
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi',
      Option.getD_some, Array.getElem_modify] at h
    by_cases hii : i = i'
    · subst hii
      simp only [↓reduceIte, Std.HashMap.getElem?_insert] at h
      by_cases hkk : (k == k') = true
      · simp only [hkk, ↓reduceIte, Option.some.injEq] at h
        exact .inr ⟨rfl, beq_iff_eq.mp hkk, h⟩
      · have hkkf : (k == k') = false := Bool.eq_false_iff.mpr hkk
        simp only [hkkf, Bool.false_eq_true, ↓reduceIte] at h
        exact .inl (by simpa [Array.getD_eq_getD_getElem?, hi] using h)
    · simp only [hii, ↓reduceIte] at h
      exact .inl (by simpa [Array.getD_eq_getD_getElem?, hi] using h)
  · have hi' : ¬ i' < (arr.modify i (fun m => m.insert k v)).size := by simpa using hi
    have hnone : (arr.modify i (fun m => m.insert k v))[i']? = none :=
      Array.getElem?_eq_none (Nat.le_of_not_lt hi')
    simp [Array.getD_eq_getD_getElem?, hnone] at h

theorem unpackPathQ_packPathKey {q f : Nat} (hf : f < pathKeyStride) :
    unpackPathQ (packPathKey q f) = q := by
  unfold unpackPathQ packPathKey
  have hpos : 0 < pathKeyStride := by decide
  rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hf, Nat.add_zero]

theorem unpackPathF_packPathKey {q f : Nat} (hf : f < pathKeyStride) :
    unpackPathF (packPathKey q f) = f := by
  unfold unpackPathF packPathKey
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hf]

theorem pathQueue_push_sound {P : Nat → Nat → Nat → Prop} {pq : PathQueue} {v s f : Nat}
    (hsz1 : pq.nodes.size = pq.states.size)
    (hsz2 : pq.nodes.size = pq.queries.size)
    (hpq : ∀ k, k < pq.nodes.size → P pq.nodes[k]! pq.states[k]! pq.queries[k]!)
    (hnew : P v s f) :
    (pq.push v s f).nodes.size = (pq.push v s f).states.size ∧
    (pq.push v s f).nodes.size = (pq.push v s f).queries.size ∧
    ∀ k, k < (pq.push v s f).nodes.size →
      P (pq.push v s f).nodes[k]! (pq.push v s f).states[k]! (pq.push v s f).queries[k]! := by
  refine ⟨by simp [PathQueue.push, hsz1], by simp [PathQueue.push, hsz2], fun k hk => ?_⟩
  simp only [PathQueue.push, Array.size_push] at hk ⊢
  by_cases hlt : k < pq.nodes.size
  · have hlt1 : k < pq.states.size := hsz1 ▸ hlt
    have hlt2 : k < pq.queries.size := hsz2 ▸ hlt
    have hk0 : k < (pq.nodes.push v).size := by simp; omega
    have hk1 : k < (pq.states.push s).size := by simp; omega
    have hk2 : k < (pq.queries.push f).size := by simp; omega
    rw [getElem!_pos (pq.nodes.push v) k hk0, Array.getElem_push_lt hlt,
        getElem!_pos (pq.states.push s) k hk1, Array.getElem_push_lt hlt1,
        getElem!_pos (pq.queries.push f) k hk2, Array.getElem_push_lt hlt2,
        ← getElem!_pos pq.nodes k hlt, ← getElem!_pos pq.states k hlt1,
        ← getElem!_pos pq.queries k hlt2]
    exact hpq k hlt
  · have heq : k = pq.nodes.size := by omega
    subst heq
    have hk0 : pq.nodes.size < (pq.nodes.push v).size := by simp
    have hk1 : pq.nodes.size < (pq.states.push s).size := by simp [hsz1]
    have hk2 : pq.nodes.size < (pq.queries.push f).size := by simp [hsz2]
    rw [getElem!_pos (pq.nodes.push v) pq.nodes.size hk0, Array.getElem_push_eq,
        getElem!_pos (pq.states.push s) pq.nodes.size hk1,
        getElem!_pos (pq.queries.push f) pq.nodes.size hk2]
    have hsEq : (pq.states.push s)[pq.nodes.size]'hk1 = s := by simp [hsz1]
    have hfEq : (pq.queries.push f)[pq.nodes.size]'hk2 = f := by simp [hsz2]
    rw [hsEq, hfEq]
    exact hnew

/-! ### 3. Cardinality and data-implication helpers -/

variable {p : Problem}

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

theorem atLeast_mono {α : Type} {m n : Nat} {P Q : α → Prop}
    (hle : m ≤ n) (himp : ∀ y, P y → Q y) (h : AtLeast n P) : AtLeast m Q := by
  obtain ⟨xs, hlen, hnd, hall⟩ := h
  refine ⟨xs.take m, List.length_take_of_le (by omega), (List.take_sublist m xs).nodup hnd, ?_⟩
  intro y hy
  exact himp y (hall y (List.mem_of_mem_take hy))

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

theorem buildDataSupersMap_sound (p : Problem) (q : IRI) :
    ∀ dp ∈ (buildDataSupersMap p)[q]?.getD [q], dp ∈ dataSupers p q := by
  have hinv : ∀ (xs : List (IRI × IRI)) (m : Std.HashMap IRI (List IRI)),
      (∀ k v, m[k]? = some v → v = dataSupers p k) →
      ∀ k v, (xs.foldl (fun acc ab => if acc.contains ab.1 then acc else acc.insert ab.1 (dataSupers p ab.1)) m)[k]? = some v →
        v = dataSupers p k := by
    intro xs
    induction xs with
    | nil => intro m hm; exact hm
    | cons ab rest ih =>
      intro m hm
      simp only [List.foldl_cons]
      apply ih
      intro k v hkv
      split at hkv
      · exact hm k v hkv
      · by_cases heq : ab.1 = k
        · subst heq
          rw [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hkv
          exact hkv.symm
        · rw [Std.HashMap.getElem?_insert, beq_false_of_ne heq] at hkv
          simp only [Bool.false_eq_true, ↓reduceIte] at hkv
          exact hm k v hkv
  cases h : (buildDataSupersMap p)[q]? with
  | some vs =>
    have heq := hinv p.subData {} (fun _ _ hm => by simp at hm) q vs h
    subst heq; intro dp hdp; exact hdp
  | none =>
    intro dp hdp
    simp only [Option.getD_none, List.mem_singleton] at hdp
    subst hdp
    exact SROIQD.Termination.self_mem_subDataStar p.subData dp

theorem dataImpliesWith_sound (i : Interpretation Datatypes.datatypeMap) (hm : p.Models i)
    {con a : Concept} {low : IRI × DataRange × Nat} {supers : List IRI}
    (hlow : dataLower con = some low)
    (hsupSub : ∀ dp ∈ supers, dp ∈ dataSupers p low.1)
    (himp : dataImpliesWith supers low a = some true) :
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
  have hdataHoldsLit : ∀ (l : Literal) (d : DataRange) (v : Datatypes.Value) (y : i.Data),
      d.isSROIQD = true → Datatypes.decodeLiteral l = some v →
      SROIQD.Termination.evalDataRange d v = true →
      dataHolds i y (.oneOf [l]) → dataHolds i y d := by
    intro l d v y hdS hdec hev hy
    obtain ⟨l', hl', rfl⟩ := hy
    rw [List.mem_singleton.mp hl']
    have hlit : i.literalValue l = i.embedValue v := i.lexicalAgreement l v hdec
    rw [hlit]
    exact (SROIQD.Termination.evalDataRange_iff hdS i v).mp hev
  rcases low with ⟨q, range, count⟩
  cases a <;> simp [dataImpliesWith] at himp
  · rename_i dp d
    split at himp
    · rename_i hsup
      have hsup' : dp ∈ dataSupers p q := hsupSub dp hsup
      split at himp
      · rename_i hcond
        obtain ⟨hge, hrange⟩ := hcond
        have hat : AtLeast 1 (fun y => i.dataProperties dp x y ∧ dataHolds i y d) :=
          atLeast_mono hge (fun y ⟨hy, hr⟩ =>
            ⟨subDataStar_sound i hm hsup' x y hy,
             hrange.elim (fun heq => heq ▸ hr) (fun heq => by rw [heq]; exact i.literalDatatypeExt y)⟩) hlowAt
        obtain ⟨ys, hlen, _, hall⟩ := hat
        cases ys with
        | nil => simp at hlen
        | cons y _ => exact show ∃ y, _ from ⟨y, hall y (by simp)⟩
      · cases range with
        | oneOf ls =>
          cases ls with
          | nil => simp at himp
          | cons l rest =>
            cases rest with
            | cons _ _ => simp at himp
            | nil =>
              dsimp only at himp
              split at himp
              · rename_i hdS
                cases hdec : Datatypes.decodeLiteral l with
                | none => rw [hdec] at himp; simp at himp
                | some v =>
                  rw [hdec] at himp; dsimp only at himp
                  split at himp
                  · rename_i hev
                    split at himp
                    · rename_i hge
                      have hat : AtLeast 1 (fun y => i.dataProperties dp x y ∧ dataHolds i y d) :=
                        atLeast_mono hge (fun y ⟨hy, hr⟩ =>
                          ⟨subDataStar_sound i hm hsup' x y hy, hdataHoldsLit l d v y hdS hdec hev hr⟩) hlowAt
                      obtain ⟨ys, hlen, _, hall⟩ := hat
                      cases ys with
                      | nil => simp at hlen
                      | cons y _ => exact show ∃ y, _ from ⟨y, hall y (by simp)⟩
                    · cases himp
                  · cases himp
              · cases himp
        | _ => cases himp
    · cases himp
  · rename_i dp l sign
    cases sign <;> simp at himp
    split at himp
    · rename_i hsup
      have hsup' : dp ∈ dataSupers p q := hsupSub dp hsup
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
          exact subDataStar_sound i hm hsup' x _ hy
      · split at himp
        · split at himp
          · split at himp <;> cases himp
          · cases himp
        · cases himp
    · cases himp
  · rename_i n dp d
    split at himp
    · rename_i hsup
      have hsup' : dp ∈ dataSupers p q := hsupSub dp hsup
      split at himp
      · rename_i hcond
        obtain ⟨hge, hrange⟩ := hcond
        exact atLeast_mono hge (fun y ⟨hy, hr⟩ =>
          ⟨subDataStar_sound i hm hsup' x y hy,
           hrange.elim (fun heq => heq ▸ hr) (fun heq => by rw [heq]; exact i.literalDatatypeExt y)⟩) hlowAt
      · cases range with
        | oneOf ls =>
          cases ls with
          | nil => simp at himp
          | cons l rest =>
            cases rest with
            | cons _ _ => simp at himp
            | nil =>
              dsimp only at himp
              split at himp
              · rename_i hdS
                cases hdec : Datatypes.decodeLiteral l with
                | none => rw [hdec] at himp; simp at himp
                | some v =>
                  rw [hdec] at himp; dsimp only at himp
                  split at himp
                  · rename_i hev
                    split at himp
                    · rename_i hge
                      exact atLeast_mono hge (fun y ⟨hy, hr⟩ =>
                        ⟨subDataStar_sound i hm hsup' x y hy, hdataHoldsLit l d v y hdS hdec hev hr⟩) hlowAt
                    · cases himp
                  · cases himp
              · cases himp
        | _ => cases himp
    · cases himp

theorem dataImplies_sound (i : Interpretation Datatypes.datatypeMap) (hm : p.Models i)
    {con a : Concept} {low : IRI × DataRange × Nat}
    (hlow : dataLower con = some low)
    (himp : dataImplies p low a = some true) :
    ∀ x, holds i x con → holds i x a :=
  dataImpliesWith_sound i hm hlow (fun _ h => h) himp

end Sabrina.OWL2.SatGraph.Verification
