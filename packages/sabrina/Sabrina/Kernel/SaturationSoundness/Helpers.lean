import Sabrina.Calculi.Saturation.Graph
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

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

theorem roleSubTable_sub_sound (ix : CoreTBox.Index) {a b : Nat}
    (h : (RoleSubTable.build ix).sub ix a b = true) :
    b ∈ (ix.superRoles.getD a #[]).toList := by
  unfold RoleSubTable.build at h
  dsimp only at h
  generalize ix.superRoles.size = n at h
  split at h
  · simp only [Id.run_pure] at h
    unfold RoleSubTable.sub at h
    simp only [Nat.lt_irrefl, ↓reduceIte] at h
    exact mem_of_contains_array h
  · rename_i hskip
    have hnPos : 0 < n := by
      have : ¬ (n = 0 ∨ n > 2048) := by
        simpa [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] using hskip
      omega
    let P (data : Array UInt8) : Prop :=
      data.size = n * n ∧
      ∀ a' b', a' < n → b' < n → data.getD (a' * n + b') 0 ≠ 0 →
        b' ∈ (ix.superRoles.getD a' #[]).toList
    let finalData : Array UInt8 :=
      (ForIn.forIn (m := Id) [0:n] (Array.replicate (n * n) (0 : UInt8)) fun a0 data => do
        let mut d := data
        for b0 in ix.superRoles.getD a0 #[] do
          if b0 < n then d := d.set! (a0 * n + b0) 1
        return .yield d).run
    have hP : P finalData := by
      apply forIn_range_inv (P := P)
      · refine ⟨by simp, fun a' b' ha' hb' hnz => ?_⟩
        have hlt : a' * n + b' < n * n := by
          have : a' * n + b' < (a' + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
          have : (a' + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
          omega
        simp [Array.getD_eq_getD_getElem?, hlt] at hnz
      · intro a0 _ ha0 data hdata
        refine id_bind_inv P (stepInv P) ?_ (fun d hd => by simp only [Id.run_pure]; exact hd)
        apply forIn_array_inv (P := P) hdata
        intro b0 hb0 d ⟨hsz, hinv⟩
        by_cases hb0Lt : b0 < n
        · simp only [hb0Lt, ↓reduceIte, Id.run_pure]
          refine ⟨by simp [hsz], fun a' b' ha' hb' hnz => ?_⟩
          have hidxLt : a' * n + b' < d.size := by
            rw [hsz]
            have : a' * n + b' < (a' + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
            have : (a' + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
            omega
          by_cases heq : a0 * n + b0 = a' * n + b'
          · have haEq : a0 = a' := by
              have hd1 := congrArg (· / n) heq
              rw [Nat.mul_comm a0 n, Nat.mul_add_div hnPos, Nat.div_eq_of_lt hb0Lt, Nat.add_zero] at hd1
              rw [Nat.mul_comm a' n, Nat.mul_add_div hnPos, Nat.div_eq_of_lt hb', Nat.add_zero] at hd1
              exact hd1
            have hbEq : b0 = b' := by
              have hm1 := congrArg (· % n) heq
              rw [Nat.mul_comm a0 n, Nat.mul_add_mod, Nat.mod_eq_of_lt hb0Lt] at hm1
              rw [Nat.mul_comm a' n, Nat.mul_add_mod, Nat.mod_eq_of_lt hb'] at hm1
              exact hm1
            subst haEq; subst hbEq; exact hb0
          · have hget : (d.set! (a0 * n + b0) 1).getD (a' * n + b') 0 = d.getD (a' * n + b') 0 := by
              simp [Array.set!, Array.getD_eq_getD_getElem?, hidxLt, heq]
            rw [hget] at hnz
            exact hinv a' b' ha' hb' hnz
        · simp only [hb0Lt, ↓reduceIte, Id.run_pure]; exact ⟨hsz, hinv⟩
    simp only [Id.run_bind, Id.run_pure] at h
    unfold RoleSubTable.sub at h
    simp only [hnPos, ↓reduceIte] at h
    split at h
    · rename_i hab
      have ⟨ha', hb'⟩ : a < n ∧ b < n := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using hab
      have hidxLt : a * n + b < finalData.size := by
        rw [hP.1]
        have : a * n + b < (a + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
        have : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        omega
      have hnz : finalData.getD (a * n + b) 0 ≠ (0 : UInt8) := by
        intro hz
        have hget : (ByteArray.mk finalData).get! (a * n + b) = 0 := by
          change finalData[a * n + b]! = 0
          rw [getElem!_pos finalData (a * n + b) hidxLt]
          simpa [Array.getD_eq_getD_getElem?, hidxLt] using hz
        change ((ByteArray.mk finalData).get! (a * n + b) != 0) = true at h
        rw [hget] at h; simp at h
      exact hP.2 a b ha' hb' hnz
    · cases h

