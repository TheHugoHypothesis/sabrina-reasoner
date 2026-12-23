import Sabrina.Kernel.SatHelpers
import Proofs.Frontend.Preprocess.Interned
import Proofs.Calculi.Tableau.SROIQD.Termination.DataCSP

/-! Proofs about `Sabrina.Kernel.SatHelpers`. -/

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph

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

theorem mem_of_contains_array {α : Type} [BEq α] [LawfulBEq α] {xs : Array α} {a : α}
    (h : xs.contains a = true) : a ∈ xs.toList := by
  simpa using (Array.contains_iff_mem.mp h)

theorem mem_of_contains_hashSet {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {s : Std.HashSet α} {a : α} (h : s.contains a = true) : a ∈ s :=
  Std.HashSet.contains_iff_mem.mp h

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

theorem unpackPathQ_packPathKey {q f : Nat} (hf : f < pathKeyStride) :
    unpackPathQ (packPathKey q f) = q := by
  unfold unpackPathQ packPathKey
  have hpos : 0 < pathKeyStride := by decide
  rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hf, Nat.add_zero]

theorem unpackPathF_packPathKey {q f : Nat} (hf : f < pathKeyStride) :
    unpackPathF (packPathKey q f) = f := by
  unfold unpackPathF packPathKey
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hf]

variable {p : Problem}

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
