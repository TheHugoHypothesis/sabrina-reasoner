import Std.Data.HashMap
import Init.Data.Nat.Bitwise.Lemmas

namespace Sabrina.OWL2

/-- Sparse rows of 32-bit words. Empty words take no storage, even when the
    symbol table is large and a row uses only a few symbols. -/
private abbrev PackedRows (Row : Type) [BEq Row] [Hashable Row] :=
  Std.HashMap (Row × Nat) Nat

@[inline] private def packedHas [BEq Row] [Hashable Row]
    (rows : PackedRows Row) (row : Row) (id : Nat) : Bool :=
  (rows.getD (row, id / 32) 0).testBit (id % 32)

@[inline] private def packedInsert [BEq Row] [Hashable Row]
    (rows : PackedRows Row) (row : Row) (id : Nat) : PackedRows Row :=
  rows.alter (row, id / 32) fun word => some (word.getD 0 ||| (1 <<< (id % 32)))

private theorem packedHas_insert [BEq Row] [Hashable Row] [LawfulBEq Row] [LawfulHashable Row]
    (rows : PackedRows Row) (r s : Row) (i j : Nat) :
    packedHas (packedInsert rows r i) s j = ((s == r && j == i) || packedHas rows s j) := by
  simp only [packedHas, packedInsert, Std.HashMap.getD_alter]
  by_cases h : (r, i / 32) = (s, j / 32)
  · have hr := congrArg Prod.fst h
    have hq := congrArg Prod.snd h
    change r = s at hr
    change i / 32 = j / 32 at hq
    subst s
    have he : j = i ↔ j % 32 = i % 32 := by omega
    simp only [h, beq_self_eq_true, ↓reduceIte, Option.getD_some, Nat.testBit_or,
      Nat.testBit_shiftLeft, Std.HashMap.getD_eq_getD_getElem?]
    rw [Bool.or_comm]
    congr 1
    by_cases hi : j = i
    · simp [hi]
    · simp only [beq_false_of_ne hi]
      apply Bool.eq_false_iff.mpr
      intro hbit
      have hh := Bool.and_eq_true_iff.mp hbit
      exact hi (he.mpr (by
        have := of_decide_eq_true hh.1
        have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh.2
        omega))
  · have hne : ¬ (s = r ∧ j = i) := by rintro ⟨rfl, rfl⟩; exact h rfl
    simp [h, beq_iff_eq, hne]

/-- Membership in `(row, symbol)` pairs, with a single dictionary shared by
    every row and packed membership words keyed by integers. -/
structure PackedIndex (Row Symbol : Type) [BEq Row] [Hashable Row] [BEq Symbol] [Hashable Symbol] where
  private mk ::
  private symbols : Std.HashMap Symbol Nat
  private rows : PackedRows Row
  private nextId : Nat
  private bounded : ∀ (a : Symbol) id, symbols[a]? = some id → id < nextId
  private unique : ∀ (a b : Symbol) id, symbols[a]? = some id → symbols[b]? = some id → a = b
  private vacant : ∀ row id, nextId ≤ id → packedHas rows row id = false

namespace PackedIndex

variable [BEq Row] [Hashable Row] [BEq Symbol] [Hashable Symbol]

def empty (capacity : Nat := 0) : PackedIndex Row Symbol :=
  ⟨{}, Std.HashMap.emptyWithCapacity capacity, 0,
    fun _ _ h => by simp at h, fun _ _ _ h _ => by simp at h,
    fun _ _ _ => by simp [packedHas, Std.HashMap.getD_emptyWithCapacity]⟩

@[inline] def containsAt (idx : PackedIndex Row Symbol) (row : Row) (a : Symbol) : Bool :=
  match idx.symbols[a]? with
  | some id => packedHas idx.rows row id
  | none => false

@[inline] def contains (idx : PackedIndex Row Symbol) (fact : Symbol × Row) : Bool :=
  idx.containsAt fact.2 fact.1

/-- Resolve the symbol once when testing the same symbol in several rows. -/
@[inline] def lookup (idx : PackedIndex Row Symbol) (a : Symbol) : Row → Bool :=
  match idx.symbols[a]? with
  | some id => fun row => packedHas idx.rows row id
  | none => fun _ => false

theorem lookup_eq_containsAt (idx : PackedIndex Row Symbol) (a : Symbol) (row : Row) :
    idx.lookup a row = idx.containsAt row a := by
  unfold lookup containsAt
  cases idx.symbols[a]? <;> rfl

variable [LawfulBEq Row] [LawfulHashable Row] [LawfulBEq Symbol] [LawfulHashable Symbol]

@[inline] def insert (idx : PackedIndex Row Symbol) (row : Row) (a : Symbol) : PackedIndex Row Symbol :=
  match h : idx.symbols[a]? with
  | some id =>
    { idx with
      rows := packedInsert idx.rows row id
      vacant := fun s j hj => by
        have hb := idx.bounded a id h
        simp [packedHas_insert, idx.vacant s j hj, beq_iff_eq, show j ≠ id by omega] }
  | none =>
    ⟨idx.symbols.insert a idx.nextId, packedInsert idx.rows row idx.nextId, idx.nextId + 1,
      fun b id hb => by
        by_cases he : a = b
        · subst b; simp at hb; omega
        · simp [Std.HashMap.getElem?_insert, beq_iff_eq, he] at hb
          have := idx.bounded b id hb
          omega,
      fun b c id hb hc => by
        by_cases heb : a = b <;> by_cases hec : a = c <;>
          simp [Std.HashMap.getElem?_insert, beq_iff_eq, heb, hec] at hb hc
        · exact heb.symm.trans hec
        · subst b
          simp [beq_iff_eq, hec] at hc
          have := idx.bounded c id hc
          omega
        · subst c
          simp [beq_iff_eq, heb] at hb
          have := idx.bounded b id hb
          omega
        · exact idx.unique b c id hb hc,
      fun s j hj => by
        simp [packedHas_insert, idx.vacant s j (by omega), beq_iff_eq,
          show j ≠ idx.nextId by omega]⟩

omit [LawfulBEq Row] [LawfulHashable Row] in
@[simp] theorem contains_empty (capacity : Nat) (r : Row) (a : Symbol) :
    (empty capacity : PackedIndex Row Symbol).containsAt r a = false := by
  simp [empty, containsAt]

theorem contains_insert (idx : PackedIndex Row Symbol) (r s : Row) (a b : Symbol) :
    (idx.insert r a).containsAt s b = ((s == r && b == a) || idx.containsAt s b) := by
  unfold insert
  split
  · rename_i i ha
    by_cases he : b = a
    · subst b
      simp [containsAt, ha, packedHas_insert]
    · cases hb : idx.symbols[b]? with
      | none => simp [containsAt, hb, beq_iff_eq, he]
      | some j =>
        have hij : j ≠ i := fun h => he (idx.unique b a i (h ▸ hb) ha)
        simp [containsAt, hb, packedHas_insert, beq_false_of_ne he, beq_false_of_ne hij]
  · rename_i ha
    by_cases he : a = b
    · subst b
      simp [containsAt, ha, packedHas_insert, idx.vacant s idx.nextId (Nat.le_refl _)]
    · have hba := Ne.symm he
      cases hb : idx.symbols[b]? with
      | none => simp [containsAt, hb, Std.HashMap.getElem?_insert, beq_iff_eq, he, hba]
      | some j =>
        have hj := idx.bounded b j hb
        simp [containsAt, hb, Std.HashMap.getElem?_insert, packedHas_insert,
          beq_false_of_ne he, beq_false_of_ne hba, beq_false_of_ne (show j ≠ idx.nextId by omega)]

def ofList (xs : List (Row × Symbol)) : PackedIndex Row Symbol :=
  xs.foldl (fun idx (r, a) => idx.insert r a) (empty xs.length)

theorem contains_ofList (xs : List (Row × Symbol)) (r : Row) (a : Symbol) :
    (ofList xs).containsAt r a = xs.contains (r, a) := by
  suffices h : ∀ (xs : List (Row × Symbol)) (idx : PackedIndex Row Symbol),
      (xs.foldl (fun idx (s, b) => idx.insert s b) idx).containsAt r a =
        (xs.contains (r, a) || idx.containsAt r a) by
    simpa [ofList] using h xs (empty xs.length)
  intro xs idx
  induction xs generalizing idx with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨s, b⟩
    rw [List.foldl_cons, ih, contains_insert]
    simp only [List.contains_cons]
    change (xs.contains (r, a) || ((r == s && a == b) || idx.containsAt r a)) =
      ((r == s && a == b || xs.contains (r, a)) || idx.containsAt r a)
    rw [Bool.or_assoc, Bool.or_left_comm]

end PackedIndex
end Sabrina.OWL2
