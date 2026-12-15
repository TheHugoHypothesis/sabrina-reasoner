import Sabrina.Calculi.Tableau.SROIQD.Termination.DataRangeExact
import Sabrina.Calculi.Tableau.SROIQD.Termination.StringLengthCells

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.DataRanges
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination

/-! ### 1. Elementary `Rat` order helpers & exact rational interval algebra -/

private theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by
  rw [Rat.lt_iff] at h1 h2 ⊢
  have ha : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have hc : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have h1' : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hc
  have h2' : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 ha
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hcomb : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hl, hr]; omega
  exact Int.lt_of_mul_lt_mul_right hcomb (Int.le_of_lt hb)

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  by_cases h : c ≤ a
  · exact (Rat.not_lt.mpr (Rat.le_trans h h1) h2).elim
  · exact Rat.not_le.mp h

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  by_cases h : c ≤ a
  · exact (Rat.not_lt.mpr (Rat.le_trans h2 h) h1).elim
  · exact Rat.not_le.mp h

private theorem rat_trichotomy (a b : Rat) : a < b ∨ b < a ∨ a = b := by
  by_cases h1 : a < b
  · exact .inl h1
  · by_cases h2 : b < a
    · exact .inr (.inl h2)
    · exact .inr (.inr (Rat.le_antisymm (Rat.not_lt.mp h2) (Rat.not_lt.mp h1)))

structure RatEndpoint where
  val : Rat
  inclusive : Bool
  deriving DecidableEq, Repr

def RatEndpoint.holdsLower (e : RatEndpoint) (q : Rat) : Prop :=
  if e.inclusive then e.val ≤ q else e.val < q

def RatEndpoint.holdsUpper (e : RatEndpoint) (q : Rat) : Prop :=
  if e.inclusive then q ≤ e.val else q < e.val

instance (e : RatEndpoint) (q : Rat) : Decidable (e.holdsLower q) := by
  unfold RatEndpoint.holdsLower; split <;> infer_instance

instance (e : RatEndpoint) (q : Rat) : Decidable (e.holdsUpper q) := by
  unfold RatEndpoint.holdsUpper; split <;> infer_instance

def RatEndpoint.maxLower (a b : RatEndpoint) : RatEndpoint :=
  if a.val < b.val then b
  else if b.val < a.val then a
  else ⟨a.val, a.inclusive && b.inclusive⟩

def RatEndpoint.minUpper (a b : RatEndpoint) : RatEndpoint :=
  if a.val < b.val then a
  else if b.val < a.val then b
  else ⟨a.val, a.inclusive && b.inclusive⟩

theorem RatEndpoint.holdsLower_maxLower (a b : RatEndpoint) (q : Rat) :
    (a.maxLower b).holdsLower q ↔ a.holdsLower q ∧ b.holdsLower q := by
  rcases a with ⟨av, ai⟩
  rcases b with ⟨bv, bi⟩
  unfold maxLower holdsLower
  rcases rat_trichotomy av bv with hlt | hgt | heq
  · simp only [hlt, ↓reduceIte]
    cases ai <;> cases bi <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact ⟨fun h => ⟨rat_lt_trans hlt h, h⟩, And.right⟩
    · exact ⟨fun h => ⟨rat_lt_of_lt_of_le hlt h, h⟩, And.right⟩
    · exact ⟨fun h => ⟨Rat.le_of_lt (rat_lt_trans hlt h), h⟩, And.right⟩
    · exact ⟨fun h => ⟨Rat.le_trans (Rat.le_of_lt hlt) h, h⟩, And.right⟩
  · have hnot : ¬ av < bv := fun h => Rat.lt_irrefl (rat_lt_trans hgt h)
    simp only [hnot, hgt, ↓reduceIte]
    cases ai <;> cases bi <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact ⟨fun h => ⟨h, rat_lt_trans hgt h⟩, And.left⟩
    · exact ⟨fun h => ⟨h, Rat.le_of_lt (rat_lt_trans hgt h)⟩, And.left⟩
    · exact ⟨fun h => ⟨h, rat_lt_of_lt_of_le hgt h⟩, And.left⟩
    · exact ⟨fun h => ⟨h, Rat.le_trans (Rat.le_of_lt hgt) h⟩, And.left⟩
  · subst heq
    have hnot : ¬ av < av := Rat.lt_irrefl
    simp only [hnot, ↓reduceIte]
    cases ai <;> cases bi <;> simp only [Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true]
    · exact ⟨fun h => ⟨h, h⟩, And.left⟩
    · exact ⟨fun h => ⟨h, Rat.le_of_lt h⟩, And.left⟩
    · exact ⟨fun h => ⟨Rat.le_of_lt h, h⟩, And.right⟩
    · exact ⟨fun h => ⟨h, h⟩, And.left⟩

theorem RatEndpoint.holdsUpper_minUpper (a b : RatEndpoint) (q : Rat) :
    (a.minUpper b).holdsUpper q ↔ a.holdsUpper q ∧ b.holdsUpper q := by
  rcases a with ⟨av, ai⟩
  rcases b with ⟨bv, bi⟩
  unfold minUpper holdsUpper
  rcases rat_trichotomy av bv with hlt | hgt | heq
  · simp only [hlt, ↓reduceIte]
    cases ai <;> cases bi <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact ⟨fun h => ⟨h, rat_lt_trans h hlt⟩, And.left⟩
    · exact ⟨fun h => ⟨h, Rat.le_of_lt (rat_lt_trans h hlt)⟩, And.left⟩
    · exact ⟨fun h => ⟨h, rat_lt_of_le_of_lt h hlt⟩, And.left⟩
    · exact ⟨fun h => ⟨h, Rat.le_trans h (Rat.le_of_lt hlt)⟩, And.left⟩
  · have hnot : ¬ av < bv := fun h => Rat.lt_irrefl (rat_lt_trans hgt h)
    simp only [hnot, hgt, ↓reduceIte]
    cases ai <;> cases bi <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact ⟨fun h => ⟨rat_lt_trans h hgt, h⟩, And.right⟩
    · exact ⟨fun h => ⟨rat_lt_of_le_of_lt h hgt, h⟩, And.right⟩
    · exact ⟨fun h => ⟨Rat.le_of_lt (rat_lt_trans h hgt), h⟩, And.right⟩
    · exact ⟨fun h => ⟨Rat.le_trans h (Rat.le_of_lt hgt), h⟩, And.right⟩
  · subst heq
    have hnot : ¬ av < av := Rat.lt_irrefl
    simp only [hnot, ↓reduceIte]
    cases ai <;> cases bi <;> simp only [Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true]
    · exact ⟨fun h => ⟨h, h⟩, And.left⟩
    · exact ⟨fun h => ⟨h, Rat.le_of_lt h⟩, And.left⟩
    · exact ⟨fun h => ⟨Rat.le_of_lt h, h⟩, And.right⟩
    · exact ⟨fun h => ⟨h, h⟩, And.left⟩

structure RatBounds where
  lower : Option RatEndpoint := none
  upper : Option RatEndpoint := none
  deriving DecidableEq, Repr

def RatBounds.contains (b : RatBounds) (q : Rat) : Prop :=
  (b.lower.elim True (·.holdsLower q)) ∧ (b.upper.elim True (·.holdsUpper q))

instance (b : RatBounds) (q : Rat) : Decidable (b.contains q) := by
  rcases b with ⟨lo, hi⟩
  cases lo <;> cases hi <;> unfold RatBounds.contains <;> dsimp <;> infer_instance

def RatBounds.intersect (a b : RatBounds) : RatBounds :=
  { lower := match a.lower, b.lower with
      | none, y => y
      | x, none => x
      | some x, some y => some (x.maxLower y),
    upper := match a.upper, b.upper with
      | none, y => y
      | x, none => x
      | some x, some y => some (x.minUpper y) }

theorem RatBounds.contains_intersect (a b : RatBounds) (q : Rat) :
    (a.intersect b).contains q ↔ a.contains q ∧ b.contains q := by
  rcases a with ⟨al, au⟩
  rcases b with ⟨bl, bu⟩
  have hl : (match al, bl with
      | none, y => y
      | x, none => x
      | some x, some y => some (x.maxLower y)).elim True (·.holdsLower q) ↔
      al.elim True (·.holdsLower q) ∧ bl.elim True (·.holdsLower q) := by
    cases al <;> cases bl <;> simp [RatEndpoint.holdsLower_maxLower]
  have hu : (match au, bu with
      | none, y => y
      | x, none => x
      | some x, some y => some (x.minUpper y)).elim True (·.holdsUpper q) ↔
      au.elim True (·.holdsUpper q) ∧ bu.elim True (·.holdsUpper q) := by
    cases au <;> cases bu <;> simp [RatEndpoint.holdsUpper_minUpper]
  simp only [RatBounds.intersect, RatBounds.contains, hl, hu]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩,
         fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩

def isNonEmptyRatBounds (b : RatBounds) : Bool :=
  match b.lower, b.upper with
  | some lo, some hi =>
    if lo.val < hi.val then true
    else lo.val == hi.val && lo.inclusive && hi.inclusive
  | _, _ => true

theorem isNonEmptyRatBounds_of_contains {b : RatBounds} {q : Rat}
    (h : b.contains q) : isNonEmptyRatBounds b = true := by
  rcases b with ⟨lo, hi⟩
  cases lo with
  | none => rfl
  | some lo =>
    rcases lo with ⟨lov, loi⟩
    cases hi with
    | none => rfl
    | some hi =>
      rcases hi with ⟨hiv, hii⟩
      obtain ⟨h1, h2⟩ := h
      simp only [Option.elim_some, RatEndpoint.holdsLower, RatEndpoint.holdsUpper] at h1 h2
      simp only [isNonEmptyRatBounds]
      split
      · rfl
      · rename_i hnot
        have hle1 : lov ≤ q := by cases loi <;> simp at h1; exact Rat.le_of_lt h1; exact h1
        have hle2 : q ≤ hiv := by cases hii <;> simp at h2; exact Rat.le_of_lt h2; exact h2
        have hle : lov ≤ hiv := Rat.le_trans hle1 hle2
        have heq : lov = hiv := by
          rcases rat_trichotomy lov hiv with hlt | hgt | heq
          · exact (hnot hlt).elim
          · exact (Rat.not_lt.mpr hle hgt).elim
          · exact heq
        subst heq
        have hq : q = lov := Rat.le_antisymm hle2 hle1
        subst hq
        have hli : loi = true := by
          cases loi
          · simp at h1
          · rfl
        have hhi : hii = true := by
          cases hii
          · simp at h2
          · rfl
        simp [hli, hhi]

def subtractRatBoundsOne (cur neg : RatBounds) : List RatBounds :=
  let left : List RatBounds :=
    match neg.lower with
    | none => []
    | some nlo =>
      let cap : RatEndpoint := ⟨nlo.val, !nlo.inclusive⟩
      [{ lower := cur.lower,
         upper := match cur.upper with
           | none => some cap
           | some chi => some (chi.minUpper cap) }]
  let right : List RatBounds :=
    match neg.upper with
    | none => []
    | some nhi =>
      let flr : RatEndpoint := ⟨nhi.val, !nhi.inclusive⟩
      [{ lower := match cur.lower with
           | none => some flr
           | some clo => some (clo.maxLower flr),
         upper := cur.upper }]
  (left ++ right).filter isNonEmptyRatBounds

private theorem not_holdsLower_iff (e : RatEndpoint) (q : Rat) :
    ¬ e.holdsLower q ↔ (⟨e.val, !e.inclusive⟩ : RatEndpoint).holdsUpper q := by
  rcases e with ⟨v, _ | _⟩ <;> simp [RatEndpoint.holdsLower, RatEndpoint.holdsUpper, Rat.not_le, Rat.not_lt]

private theorem not_holdsUpper_iff (e : RatEndpoint) (q : Rat) :
    ¬ e.holdsUpper q ↔ (⟨e.val, !e.inclusive⟩ : RatEndpoint).holdsLower q := by
  rcases e with ⟨v, _ | _⟩ <;> simp [RatEndpoint.holdsLower, RatEndpoint.holdsUpper, Rat.not_le, Rat.not_lt]

theorem mem_subtractRatBoundsOne_iff (cur neg : RatBounds) (q : Rat) :
    (∃ b ∈ subtractRatBoundsOne cur neg, b.contains q) ↔ (cur.contains q ∧ ¬ neg.contains q) := by
  classical
  rcases cur with ⟨clo, chi⟩
  rcases neg with ⟨nlo, nhi⟩
  let leftL : List RatBounds :=
    match nlo with
    | none => []
    | some e => [⟨clo, match chi with
        | none => some ⟨e.val, !e.inclusive⟩
        | some c => some (c.minUpper ⟨e.val, !e.inclusive⟩)⟩]
  let rightL : List RatBounds :=
    match nhi with
    | none => []
    | some e => [⟨match clo with
        | none => some ⟨e.val, !e.inclusive⟩
        | some c => some (c.maxLower ⟨e.val, !e.inclusive⟩), chi⟩]
  have hleft : (∃ b ∈ leftL, b.contains q) ↔
      (clo.elim True (·.holdsLower q) ∧ chi.elim True (·.holdsUpper q) ∧ ¬ nlo.elim True (·.holdsLower q)) := by
    dsimp only [leftL]
    cases nlo with
    | none => simp
    | some e =>
      cases chi with
      | none => simp [RatBounds.contains, not_holdsLower_iff]
      | some c =>
        simp only [List.mem_singleton, exists_eq_left, RatBounds.contains, Option.elim_some,
          RatEndpoint.holdsUpper_minUpper, not_holdsLower_iff]
  have hright : (∃ b ∈ rightL, b.contains q) ↔
      (clo.elim True (·.holdsLower q) ∧ chi.elim True (·.holdsUpper q) ∧ ¬ nhi.elim True (·.holdsUpper q)) := by
    dsimp only [rightL]
    cases nhi with
    | none => simp
    | some e =>
      cases clo with
      | none =>
        simp only [List.mem_singleton, exists_eq_left, RatBounds.contains, Option.elim_none,
          Option.elim_some, true_and, not_holdsUpper_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
      | some c =>
        simp only [List.mem_singleton, exists_eq_left, RatBounds.contains, Option.elim_some,
          RatEndpoint.holdsLower_maxLower, not_holdsUpper_iff]
        exact ⟨fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩⟩
  have hfilt : (∃ b ∈ (leftL ++ rightL).filter isNonEmptyRatBounds, b.contains q) ↔
      (∃ b ∈ leftL ++ rightL, b.contains q) :=
    ⟨fun ⟨b, hb, hq⟩ => ⟨b, (List.mem_filter.mp hb).1, hq⟩,
     fun ⟨b, hb, hq⟩ => ⟨b, List.mem_filter.mpr ⟨hb, isNonEmptyRatBounds_of_contains hq⟩, hq⟩⟩
  change (∃ b ∈ (leftL ++ rightL).filter isNonEmptyRatBounds, b.contains q) ↔ _
  rw [hfilt]
  simp only [List.mem_append, RatBounds.contains]
  constructor
  · rintro ⟨b, h1 | h2, hb⟩
    · obtain ⟨hlo, hhi, hnl⟩ := hleft.mp ⟨b, h1, hb⟩
      exact ⟨⟨hlo, hhi⟩, fun h => hnl h.1⟩
    · obtain ⟨hlo, hhi, hnh⟩ := hright.mp ⟨b, h2, hb⟩
      exact ⟨⟨hlo, hhi⟩, fun h => hnh h.2⟩
  · rintro ⟨⟨hlo, hhi⟩, hnot⟩
    by_cases hl : nlo.elim True (·.holdsLower q)
    · have hh : ¬ nhi.elim True (·.holdsUpper q) := fun hh => hnot ⟨hl, hh⟩
      obtain ⟨b, hm, hb⟩ := hright.mpr ⟨hlo, hhi, hh⟩
      exact ⟨b, .inr hm, hb⟩
    · obtain ⟨b, hm, hb⟩ := hleft.mpr ⟨hlo, hhi, hl⟩
      exact ⟨b, .inl hm, hb⟩

def foldSubtractRatBounds : List RatBounds → List RatBounds → List RatBounds
  | bs, [] => bs
  | bs, neg :: rest => foldSubtractRatBounds (bs.flatMap (subtractRatBoundsOne · neg)) rest

theorem mem_foldSubtractRatBounds_iff (bs negs : List RatBounds) (q : Rat) :
    (∃ b ∈ foldSubtractRatBounds bs negs, b.contains q) ↔
      ((∃ b ∈ bs, b.contains q) ∧ ∀ n ∈ negs, ¬ n.contains q) := by
  induction negs generalizing bs with
  | nil => simp [foldSubtractRatBounds]
  | cons neg rest ih =>
    simp only [foldSubtractRatBounds, ih, List.mem_flatMap, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨b, ⟨b₀, hb₀, hb⟩, hq⟩, hrest⟩
      have ⟨h1, h2⟩ := (mem_subtractRatBoundsOne_iff b₀ neg q).mp ⟨b, hb, hq⟩
      exact ⟨⟨b₀, hb₀, h1⟩, h2, hrest⟩
    · rintro ⟨⟨b₀, hb₀, h1⟩, h2, hrest⟩
      obtain ⟨b, hb, hq⟩ := (mem_subtractRatBoundsOne_iff b₀ neg q).mpr ⟨h1, h2⟩
      exact ⟨⟨b, ⟨b₀, hb₀, hb⟩, hq⟩, hrest⟩

def RatBounds.toIntBounds (b : RatBounds) : IntegerBounds :=
  { lower := b.lower.map fun e => if e.inclusive then e.val.ceil else e.val.floor + 1,
    upper := b.upper.map fun e => if e.inclusive then e.val.floor else e.val.ceil - 1 }

theorem RatBounds.toIntBounds_iff (b : RatBounds) (z : Int) :
    b.toIntBounds.contains z ↔ b.contains (Rat.ofInt z) := by
  rcases b with ⟨lo, hi⟩
  have hlo : (lo.map fun e => if e.inclusive then e.val.ceil else e.val.floor + 1).elim True (· ≤ z) ↔
      lo.elim True (·.holdsLower (Rat.ofInt z)) := by
    cases lo with
    | none => simp
    | some e =>
      rcases e with ⟨v, _ | _⟩
      · simp only [Option.map_some, Option.elim_some, Bool.false_eq_true, ↓reduceIte, RatEndpoint.holdsLower]
        change v.floor + 1 ≤ z ↔ v < (z : Rat)
        rw [← Rat.floor_lt_iff]; omega
      · simp only [Option.map_some, Option.elim_some, ↓reduceIte, RatEndpoint.holdsLower]
        exact Rat.ceil_le_iff
  have hhi : (hi.map fun e => if e.inclusive then e.val.floor else e.val.ceil - 1).elim True (z ≤ ·) ↔
      hi.elim True (·.holdsUpper (Rat.ofInt z)) := by
    cases hi with
    | none => simp
    | some e =>
      rcases e with ⟨v, _ | _⟩
      · simp only [Option.map_some, Option.elim_some, Bool.false_eq_true, ↓reduceIte, RatEndpoint.holdsUpper]
        change z ≤ v.ceil - 1 ↔ (z : Rat) < v
        rw [← Rat.lt_ceil_iff]; omega
      · simp only [Option.map_some, Option.elim_some, ↓reduceIte, RatEndpoint.holdsUpper]
        exact Rat.le_floor_iff
  exact and_congr hlo hhi

def intBoundsToRatBounds (b : IntegerBounds) : RatBounds :=
  { lower := b.lower.map fun lo => ⟨Rat.ofInt lo, true⟩,
    upper := b.upper.map fun hi => ⟨Rat.ofInt hi, true⟩ }

theorem intBoundsToRatBounds_iff (b : IntegerBounds) (z : Int) :
    (intBoundsToRatBounds b).contains (Rat.ofInt z) ↔ b.contains z := by
  rcases b with ⟨lo, hi⟩
  have hlo : (lo.map fun l => RatEndpoint.mk (Rat.ofInt l) true).elim True (·.holdsLower (Rat.ofInt z)) ↔
      lo.elim True (· ≤ z) := by
    cases lo with
    | none => simp
    | some l => simp [RatEndpoint.holdsLower, Rat.le_iff]
  have hhi : (hi.map fun u => RatEndpoint.mk (Rat.ofInt u) true).elim True (·.holdsUpper (Rat.ofInt z)) ↔
      hi.elim True (z ≤ ·) := by
    cases hi with
    | none => simp
    | some u => simp [RatEndpoint.holdsUpper, Rat.le_iff]
  exact and_congr hlo hhi

/-! ### 2. Constructive dense witnesses for proper decimals & non-decimal rationals -/

private theorem ten_pow_pos (p : Nat) : 0 < (10 : Nat) ^ p :=
  Nat.pow_pos (by decide)

private theorem three_pow_pos (p : Nat) : 0 < (3 : Nat) ^ p :=
  Nat.pow_pos (by decide)

private def pow10Above (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, p, _ => p
    | fuel + 1, p, cur =>
      if n < cur then p
      else go fuel (p + 1) (cur * 10)
  go (n + 1) 1 10

private theorem pow10Above_gt (n : Nat) : n < 10 ^ (pow10Above n) := by
  unfold pow10Above
  suffices ∀ fuel p cur, cur = 10 ^ p → n < cur + fuel → n < 10 ^ (pow10Above.go n fuel p cur) by
    exact this (n + 1) 1 10 rfl (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro p cur hcur hlt
    simpa [pow10Above.go, hcur] using hlt
  | succ f ih =>
    intro p cur hcur hlt
    unfold pow10Above.go
    split
    · rename_i hlt'
      simpa [hcur] using hlt'
    · rename_i hge
      have hcurPos : 1 ≤ cur := by rw [hcur]; exact ten_pow_pos p
      have hnext : cur * 10 = 10 ^ (p + 1) := by rw [hcur, Nat.pow_succ]
      exact ih (p + 1) (cur * 10) hnext (by omega)

private theorem nat_dvd_natAbs_to_int {d : Nat} {z : Int} (h : d ∣ z.natAbs) :
    (d : Int) ∣ z := by
  obtain ⟨k, hk⟩ := h
  cases z with
  | ofNat m =>
    have hm : m = d * k := hk
    refine ⟨(k : Int), ?_⟩
    change ((m : Nat) : Int) = (d : Int) * (k : Int)
    exact_mod_cast hm
  | negSucc m =>
    have hm : m + 1 = d * k := hk
    refine ⟨-(k : Int), ?_⟩
    have : ((m + 1 : Nat) : Int) = (d : Int) * (k : Int) := by exact_mod_cast hm
    rw [Int.mul_neg]
    omega

private theorem mkRat_lt_iff {n₁ n₂ : Int} {d₁ d₂ : Nat} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    mkRat n₁ d₁ < mkRat n₂ d₂ ↔ n₁ * (d₂ : Int) < n₂ * (d₁ : Int) := by
  have hd1z : d₁ ≠ 0 := Nat.ne_of_gt hd₁
  have hd2z : d₂ ≠ 0 := Nat.ne_of_gt hd₂
  have hg1 : 0 < d₁.gcd n₁.natAbs := Nat.gcd_pos_of_pos_left _ hd₁
  have hg2 : 0 < d₂.gcd n₂.natAbs := Nat.gcd_pos_of_pos_left _ hd₂
  have hcancel1 : (d₁ / d₁.gcd n₁.natAbs) * d₁.gcd n₁.natAbs = d₁ :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left d₁ n₁.natAbs)
  have hcancel2 : (d₂ / d₂.gcd n₂.natAbs) * d₂.gcd n₂.natAbs = d₂ :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left d₂ n₂.natAbs)
  have hnd1 : (n₁ / (d₁.gcd n₁.natAbs : Int)) * (d₁.gcd n₁.natAbs : Int) = n₁ :=
    Int.ediv_mul_cancel (nat_dvd_natAbs_to_int (Nat.gcd_dvd_right d₁ n₁.natAbs))
  have hnd2 : (n₂ / (d₂.gcd n₂.natAbs : Int)) * (d₂.gcd n₂.natAbs : Int) = n₂ :=
    Int.ediv_mul_cancel (nat_dvd_natAbs_to_int (Nat.gcd_dvd_right d₂ n₂.natAbs))
  rw [Rat.lt_iff, Rat.num_mkRat, Rat.den_mkRat, Rat.num_mkRat, Rat.den_mkRat,
    ite_eq_right hd1z, ite_eq_right hd2z, ite_eq_right hd2z, ite_eq_right hd1z]
  have hg1pos : (0 : Int) < (d₁.gcd n₁.natAbs : Int) := by omega
  have hg2pos : (0 : Int) < (d₂.gcd n₂.natAbs : Int) := by omega
  have hprodPos : (0 : Int) < (d₁.gcd n₁.natAbs : Int) * (d₂.gcd n₂.natAbs : Int) :=
    Int.mul_pos hg1pos hg2pos
  have hc1 : ((d₁ / d₁.gcd n₁.natAbs : Nat) : Int) * (d₁.gcd n₁.natAbs : Int) = (d₁ : Int) := by
    exact_mod_cast hcancel1
  have hc2 : ((d₂ / d₂.gcd n₂.natAbs : Nat) : Int) * (d₂.gcd n₂.natAbs : Int) = (d₂ : Int) := by
    exact_mod_cast hcancel2
  have hlhs : ((n₁ / (d₁.gcd n₁.natAbs : Int)) * ((d₂ / d₂.gcd n₂.natAbs : Nat) : Int)) *
      ((d₁.gcd n₁.natAbs : Int) * (d₂.gcd n₂.natAbs : Int)) = n₁ * (d₂ : Int) := by
    calc ((n₁ / (d₁.gcd n₁.natAbs : Int)) * ((d₂ / d₂.gcd n₂.natAbs : Nat) : Int)) *
          ((d₁.gcd n₁.natAbs : Int) * (d₂.gcd n₂.natAbs : Int))
        = ((n₁ / (d₁.gcd n₁.natAbs : Int)) * (d₁.gcd n₁.natAbs : Int)) *
          (((d₂ / d₂.gcd n₂.natAbs : Nat) : Int) * (d₂.gcd n₂.natAbs : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm ((d₂ / d₂.gcd n₂.natAbs : Nat) : Int), ← Int.mul_assoc]
      _ = n₁ * (d₂ : Int) := by rw [hnd1, hc2]
  have hrhs : ((n₂ / (d₂.gcd n₂.natAbs : Int)) * ((d₁ / d₁.gcd n₁.natAbs : Nat) : Int)) *
      ((d₁.gcd n₁.natAbs : Int) * (d₂.gcd n₂.natAbs : Int)) = n₂ * (d₁ : Int) := by
    calc ((n₂ / (d₂.gcd n₂.natAbs : Int)) * ((d₁ / d₁.gcd n₁.natAbs : Nat) : Int)) *
          ((d₁.gcd n₁.natAbs : Int) * (d₂.gcd n₂.natAbs : Int))
        = ((n₂ / (d₂.gcd n₂.natAbs : Int)) * (d₂.gcd n₂.natAbs : Int)) *
          (((d₁ / d₁.gcd n₁.natAbs : Nat) : Int) * (d₁.gcd n₁.natAbs : Int)) := by
          rw [Int.mul_comm (d₁.gcd n₁.natAbs : Int) (d₂.gcd n₂.natAbs : Int),
            Int.mul_assoc, Int.mul_left_comm ((d₁ / d₁.gcd n₁.natAbs : Nat) : Int), ← Int.mul_assoc]
      _ = n₂ * (d₁ : Int) := by rw [hnd2, hc1]
  constructor
  · intro h
    have := Int.mul_lt_mul_of_pos_right h hprodPos
    rwa [hlhs, hrhs] at this
  · intro h
    rw [← hlhs, ← hrhs] at h
    exact Int.lt_of_mul_lt_mul_right h (Int.le_of_lt hprodPos)

private theorem mkRat_lt_rat_iff {n : Int} {d : Nat} (hd : 0 < d) (q : Rat) :
    mkRat n d < q ↔ n * (q.den : Int) < q.num * (d : Int) := by
  have h := mkRat_lt_iff (n₁ := n) (n₂ := q.num) (d₁ := d) (d₂ := q.den) hd q.den_pos
  simpa [Rat.mkRat_self] using h

private theorem gcd_ten_pow_add_mod1 (m : Int) (p s k : Nat) :
    (10 ^ (p + s + 1)).gcd (m * ((10 ^ (s + 1) : Nat) : Int) + ((10 * k + 1 : Nat) : Int)).natAbs = 1 := by
  have h10 : (10 : Nat).Coprime (m * ((10 ^ (s + 1) : Nat) : Int) + ((10 * k + 1 : Nat) : Int)).natAbs := by
    have hmod : (m * ((10 ^ (s + 1) : Nat) : Int) + ((10 * k + 1 : Nat) : Int)) % 10 = 1 := by
      have hpow : ((10 ^ (s + 1) : Nat) : Int) = ((10 ^ s : Nat) : Int) * 10 := by
        exact_mod_cast Nat.pow_succ 10 s
      rw [hpow, ← Int.mul_assoc, Int.add_emod, Int.mul_emod_left]
      omega
    have h2 : ¬ (2 ∣ (m * ((10 ^ (s + 1) : Nat) : Int) + ((10 * k + 1 : Nat) : Int)).natAbs) := by
      intro hd
      obtain ⟨t, ht⟩ := nat_dvd_natAbs_to_int hd
      omega
    have h5 : ¬ (5 ∣ (m * ((10 ^ (s + 1) : Nat) : Int) + ((10 * k + 1 : Nat) : Int)).natAbs) := by
      intro hd
      obtain ⟨t, ht⟩ := nat_dvd_natAbs_to_int hd
      omega
    let g := (10 : Nat).gcd (m * ((10 ^ (s + 1) : Nat) : Int) + ((10 * k + 1 : Nat) : Int)).natAbs
    have hdvd10 : g ∣ 10 := Nat.gcd_dvd_left ..
    have hdvdN : g ∣ (m * ((10 ^ (s + 1) : Nat) : Int) + ((10 * k + 1 : Nat) : Int)).natAbs := Nat.gcd_dvd_right ..
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by decide)
    show g = 1
    have hgle : g ≤ 10 := Nat.le_of_dvd (by decide) hdvd10
    have hmod10 : 10 % g = 0 := Nat.mod_eq_zero_of_dvd hdvd10
    have h10mod : ∀ n < 11, 0 < n → 10 % n = 0 → n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 10 := by decide
    have hcases : g = 1 ∨ g = 2 ∨ g = 5 ∨ g = 10 := h10mod g (by omega) hgpos hmod10
    rcases hcases with h1 | h2e | h5e | h10e
    · exact h1
    · exact (h2 (h2e ▸ hdvdN)).elim
    · exact (h5 (h5e ▸ hdvdN)).elim
    · exact (h2 (Nat.dvd_trans (by decide : 2 ∣ 10) (h10e ▸ hdvdN))).elim
  exact (Nat.Coprime.pow_left (p + s + 1) h10).gcd_eq_one

private def properDecStep (m : Int) (p s k : Nat) : Rat :=
  mkRat (m * ((10 ^ (s + 1) : Nat) : Int) + ((10 * k + 1 : Nat) : Int)) (10 ^ (p + s + 1))

private theorem properDecStep_den (m : Int) (p s k : Nat) :
    (properDecStep m p s k).den = 10 ^ (p + s + 1) := by
  unfold properDecStep
  rw [Rat.den_mkRat, ite_eq_right (Nat.ne_of_gt (ten_pow_pos _)),
    gcd_ten_pow_add_mod1, Nat.div_one]

private theorem properDecStep_isProperDec (m : Int) (p s k : Nat) :
    DecimalValue (properDecStep m p s k) ∧ (properDecStep m p s k).den ≠ 1 := by
  refine ⟨⟨m * ((10 ^ (s + 1) : Nat) : Int) + ((10 * k + 1 : Nat) : Int), p + s + 1, rfl⟩, ?_⟩
  rw [properDecStep_den]
  have h10 : 10 ≤ 10 ^ (p + s + 1) := by
    calc 10 = 10 ^ 1 := by decide
      _ ≤ 10 ^ (p + s + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem properDecStep_strictMono (m : Int) (p s : Nat) {k₁ k₂ : Nat} (hlt : k₁ < k₂) :
    properDecStep m p s k₁ < properDecStep m p s k₂ := by
  unfold properDecStep
  have hd : 0 < (10 : Nat) ^ (p + s + 1) := ten_pow_pos _
  rw [mkRat_lt_iff hd hd]
  have hdz : (0 : Int) < ((10 ^ (p + s + 1) : Nat) : Int) := by omega
  exact Int.mul_lt_mul_of_pos_right (by omega) hdz

private theorem properDecStep_inj (m : Int) (p s : Nat) {k₁ k₂ : Nat}
    (h : properDecStep m p s k₁ = properDecStep m p s k₂) : k₁ = k₂ := by
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · exact (Rat.lt_irrefl (h ▸ properDecStep_strictMono m p s hlt)).elim
  · exact heq
  · exact (Rat.lt_irrefl (h ▸ properDecStep_strictMono m p s hgt)).elim

private theorem properDecStep_between (m : Int) (p s k : Nat) (hk : 10 * k + 1 < 10 ^ (s + 1)) :
    mkRat m (10 ^ p) < properDecStep m p s k ∧ properDecStep m p s k < mkRat (m + 1) (10 ^ p) := by
  unfold properDecStep
  have hp : 0 < (10 : Nat) ^ p := ten_pow_pos p
  have hpk : 0 < (10 : Nat) ^ (p + s + 1) := ten_pow_pos (p + s + 1)
  have hmul : (10 : Nat) ^ (p + s + 1) = 10 ^ p * 10 ^ (s + 1) := by
    rw [Nat.add_assoc, Nat.pow_add]
  have hpz : (0 : Int) < ((10 ^ p : Nat) : Int) := by omega
  have hm : ((10 ^ (p + s + 1) : Nat) : Int) = ((10 ^ p : Nat) : Int) * ((10 ^ (s + 1) : Nat) : Int) := by
    exact_mod_cast hmul
  constructor
  · rw [mkRat_lt_iff hp hpk, hm]
    calc m * (((10 ^ p : Nat) : Int) * ((10 ^ (s + 1) : Nat) : Int))
        = (m * ((10 ^ (s + 1) : Nat) : Int)) * ((10 ^ p : Nat) : Int) := by
          rw [Int.mul_left_comm, Int.mul_comm ((10 ^ p : Nat) : Int)]
      _ < (m * ((10 ^ (s + 1) : Nat) : Int) + ((10 * k + 1 : Nat) : Int)) * ((10 ^ p : Nat) : Int) :=
          Int.mul_lt_mul_of_pos_right (by omega) hpz
  · rw [mkRat_lt_iff hpk hp, hm]
    calc (m * ((10 ^ (s + 1) : Nat) : Int) + ((10 * k + 1 : Nat) : Int)) * ((10 ^ p : Nat) : Int)
        < (m * ((10 ^ (s + 1) : Nat) : Int) + ((10 ^ (s + 1) : Nat) : Int)) * ((10 ^ p : Nat) : Int) :=
          Int.mul_lt_mul_of_pos_right (by omega) hpz
      _ = ((m + 1) * ((10 ^ (s + 1) : Nat) : Int)) * ((10 ^ p : Nat) : Int) := by
          rw [Int.add_mul m 1, Int.one_mul]
      _ = (m + 1) * (((10 ^ p : Nat) : Int) * ((10 ^ (s + 1) : Nat) : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm ((10 ^ (s + 1) : Nat) : Int)]

private def nonDecRatStep (m : Int) (p K k : Nat) : Rat :=
  mkRat (m * ((3 * (K + 1) : Nat) : Int) + ((3 * k + 1 : Nat) : Int)) (10 ^ p * (3 * (K + 1)))

private theorem dvd_of_three_dvd_mul {a b : Nat} (h : 3 ∣ a * b) (hb : ¬ 3 ∣ b) : 3 ∣ a := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hbm : b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hmod : (a * b) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at hmod
  rcases ha with h0 | h1 | h2
  · exact Nat.dvd_of_mod_eq_zero h0
  · rcases hbm with hb1 | hb2
    · rw [h1, hb1] at hmod; cases hmod
    · rw [h1, hb2] at hmod; cases hmod
  · rcases hbm with hb1 | hb2
    · rw [h2, hb1] at hmod; cases hmod
    · rw [h2, hb2] at hmod; cases hmod

private theorem nonDecRatStep_not_decimal (m : Int) (p K k : Nat) :
    ¬ DecimalValue (nonDecRatStep m p K k) := by
  intro hdec
  rcases hdec with ⟨c, j, heq⟩
  have hj : (nonDecRatStep m p K k).den ∣ 10 ^ j := by
    rw [heq, Rat.den_mkRat, ite_eq_right (Nat.ne_of_gt (ten_pow_pos j))]
    exact ⟨_, (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩
  have h3not : ¬ (3 ∣ (m * ((3 * (K + 1) : Nat) : Int) + ((3 * k + 1 : Nat) : Int)).natAbs) := by
    intro hd
    obtain ⟨t, ht⟩ := nat_dvd_natAbs_to_int hd
    have hmul : ((3 * (K + 1) : Nat) : Int) = 3 * ((K + 1 : Nat) : Int) := by exact_mod_cast rfl
    have hadd : ((3 * k + 1 : Nat) : Int) = 3 * (k : Int) + 1 := by exact_mod_cast rfl
    rw [hmul, hadd, ← Int.mul_assoc, Int.mul_comm m 3, Int.mul_assoc] at ht
    omega
  have hcop3g : ¬ (3 ∣ (10 ^ p * (3 * (K + 1))).gcd (m * ((3 * (K + 1) : Nat) : Int) + ((3 * k + 1 : Nat) : Int)).natAbs) :=
    fun hd => h3not (Nat.dvd_trans hd (Nat.gcd_dvd_right ..))
  have h3inD : 3 ∣ 10 ^ p * (3 * (K + 1)) :=
    ⟨10 ^ p * (K + 1), by rw [Nat.mul_left_comm]⟩
  have hdpos : 0 < 10 ^ p * (3 * (K + 1)) := Nat.mul_pos (ten_pow_pos p) (by omega)
  have hdenEq : (nonDecRatStep m p K k).den =
      (10 ^ p * (3 * (K + 1))) / (10 ^ p * (3 * (K + 1))).gcd
        (m * ((3 * (K + 1) : Nat) : Int) + ((3 * k + 1 : Nat) : Int)).natAbs := by
    unfold nonDecRatStep
    rw [Rat.den_mkRat, ite_eq_right (Nat.ne_of_gt hdpos)]
  have h3den : 3 ∣ (nonDecRatStep m p K k).den := by
    rw [hdenEq]
    have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left (10 ^ p * (3 * (K + 1)))
      (m * ((3 * (K + 1) : Nat) : Int) + ((3 * k + 1 : Nat) : Int)).natAbs)
    have h3prod : 3 ∣ ((10 ^ p * (3 * (K + 1))) /
        (10 ^ p * (3 * (K + 1))).gcd (m * ((3 * (K + 1) : Nat) : Int) + ((3 * k + 1 : Nat) : Int)).natAbs) *
        (10 ^ p * (3 * (K + 1))).gcd (m * ((3 * (K + 1) : Nat) : Int) + ((3 * k + 1 : Nat) : Int)).natAbs := by
      rwa [hmul]
    exact dvd_of_three_dvd_mul h3prod hcop3g
  have h3pow10 : 3 ∣ 10 ^ j := Nat.dvd_trans h3den hj
  have hcop : Nat.Coprime 3 (10 ^ j) := Nat.Coprime.pow_right j (by decide)
  have h1 : 3 ∣ 1 := by
    have hg := Nat.dvd_gcd (Nat.dvd_refl 3) h3pow10
    rwa [hcop.gcd_eq_one] at hg
  omega

private theorem nonDecRatStep_strictMono (m : Int) (p K : Nat) {k₁ k₂ : Nat} (hlt : k₁ < k₂) :
    nonDecRatStep m p K k₁ < nonDecRatStep m p K k₂ := by
  unfold nonDecRatStep
  have hd : 0 < 10 ^ p * (3 * (K + 1)) := Nat.mul_pos (ten_pow_pos p) (by omega)
  rw [mkRat_lt_iff hd hd]
  have hdz : (0 : Int) < ((10 ^ p * (3 * (K + 1)) : Nat) : Int) := by omega
  exact Int.mul_lt_mul_of_pos_right (by omega) hdz

private theorem nonDecRatStep_inj (m : Int) (p K : Nat) {k₁ k₂ : Nat}
    (h : nonDecRatStep m p K k₁ = nonDecRatStep m p K k₂) : k₁ = k₂ := by
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · exact (Rat.lt_irrefl (h ▸ nonDecRatStep_strictMono m p K hlt)).elim
  · exact heq
  · exact (Rat.lt_irrefl (h ▸ nonDecRatStep_strictMono m p K hgt)).elim

private theorem nonDecRatStep_between (m : Int) (p K k : Nat) (hk : k < K) :
    mkRat m (10 ^ p) < nonDecRatStep m p K k ∧ nonDecRatStep m p K k < mkRat (m + 1) (10 ^ p) := by
  unfold nonDecRatStep
  have hp : 0 < (10 : Nat) ^ p := ten_pow_pos p
  have hpk : 0 < 10 ^ p * (3 * (K + 1)) := Nat.mul_pos hp (by omega)
  have hpz : (0 : Int) < ((10 ^ p : Nat) : Int) := by omega
  have hm : ((10 ^ p * (3 * (K + 1)) : Nat) : Int) = ((10 ^ p : Nat) : Int) * ((3 * (K + 1) : Nat) : Int) := by
    exact_mod_cast rfl
  constructor
  · rw [mkRat_lt_iff hp hpk, hm]
    calc m * (((10 ^ p : Nat) : Int) * ((3 * (K + 1) : Nat) : Int))
        = (m * ((3 * (K + 1) : Nat) : Int)) * ((10 ^ p : Nat) : Int) := by
          rw [Int.mul_left_comm, Int.mul_comm ((10 ^ p : Nat) : Int)]
      _ < (m * ((3 * (K + 1) : Nat) : Int) + ((3 * k + 1 : Nat) : Int)) * ((10 ^ p : Nat) : Int) :=
          Int.mul_lt_mul_of_pos_right (by omega) hpz
  · rw [mkRat_lt_iff hpk hp, hm]
    calc (m * ((3 * (K + 1) : Nat) : Int) + ((3 * k + 1 : Nat) : Int)) * ((10 ^ p : Nat) : Int)
        < (m * ((3 * (K + 1) : Nat) : Int) + ((3 * (K + 1) : Nat) : Int)) * ((10 ^ p : Nat) : Int) :=
          Int.mul_lt_mul_of_pos_right (by omega) hpz
      _ = ((m + 1) * ((3 * (K + 1) : Nat) : Int)) * ((10 ^ p : Nat) : Int) := by
          rw [Int.add_mul m 1, Int.one_mul]
      _ = (m + 1) * (((10 ^ p : Nat) : Int) * ((3 * (K + 1) : Nat) : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm ((3 * (K + 1) : Nat) : Int)]

private def openBracket (lo hi : Rat) : Int × Nat :=
  let d := hi - lo
  let p := pow10Above (2 * d.den)
  let m := (lo * Rat.ofInt (10 ^ p : Nat)).floor + 1
  (m, p)

private theorem openBracket_spec {lo hi : Rat} (hlt : lo < hi) :
    let (m, p) := openBracket lo hi
    lo < mkRat m (10 ^ p) ∧ mkRat (m + 1) (10 ^ p) < hi := by
  dsimp only [openBracket]
  let d := hi - lo
  let p := pow10Above (2 * d.den)
  let m := (lo * Rat.ofInt (10 ^ p : Nat)).floor + 1
  have hp : 0 < (10 : Nat) ^ p := ten_pow_pos p
  have hpz : (0 : Int) < ((10 ^ p : Nat) : Int) := by omega
  have hpR : (0 : Rat) < Rat.ofInt ((10 ^ p : Nat) : Int) := by
    rw [Rat.lt_iff]
    simpa [Rat.ofInt] using hpz
  have h1 : lo < mkRat m (10 ^ p) := by
    have hfl : lo * Rat.ofInt ((10 ^ p : Nat) : Int) < Rat.ofInt m := Rat.lt_floor_add_one _
    have hdiv := Rat.mul_lt_mul_of_pos_right hfl (Rat.inv_pos.mpr hpR)
    have hcancel : lo * Rat.ofInt ((10 ^ p : Nat) : Int) * (Rat.ofInt ((10 ^ p : Nat) : Int))⁻¹ = lo := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hpR), Rat.mul_one]
    rw [hcancel] at hdiv
    have hmk : mkRat m (10 ^ p) = Rat.ofInt m * (Rat.ofInt ((10 ^ p : Nat) : Int))⁻¹ := by
      rw [Rat.mkRat_eq_div, Rat.div_def]; rfl
    rw [hmk]; exact hdiv
  have h2 : mkRat (m + 1) (10 ^ p) < hi := by
    have hfl : Rat.ofInt (lo * Rat.ofInt ((10 ^ p : Nat) : Int)).floor ≤ lo * Rat.ofInt ((10 ^ p : Nat) : Int) :=
      Rat.floor_le _
    have hle1 : mkRat (m + 1) (10 ^ p) ≤ lo + mkRat 2 (10 ^ p) := by
      have hnum : Rat.ofInt (m + 1) ≤ lo * Rat.ofInt ((10 ^ p : Nat) : Int) + Rat.ofInt 2 := by
        have hm : Rat.ofInt (m + 1) = Rat.ofInt (lo * Rat.ofInt ((10 ^ p : Nat) : Int)).floor + Rat.ofInt 2 := by
          have : m + 1 = (lo * Rat.ofInt ((10 ^ p : Nat) : Int)).floor + 2 := by omega
          rw [this]
          apply Rat.ext <;> simp [Rat.ofInt, Rat.add_def]
        rw [hm]
        exact Rat.add_le_add_right.mpr hfl
      have hdiv := Rat.mul_le_mul_of_nonneg_right hnum (Rat.le_of_lt (Rat.inv_pos.mpr hpR))
      rw [Rat.add_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hpR), Rat.mul_one] at hdiv
      have hmk1 : mkRat (m + 1) (10 ^ p) = Rat.ofInt (m + 1) * (Rat.ofInt ((10 ^ p : Nat) : Int))⁻¹ := by
        rw [Rat.mkRat_eq_div, Rat.div_def]; rfl
      have hmk2 : mkRat 2 (10 ^ p) = Rat.ofInt 2 * (Rat.ofInt ((10 ^ p : Nat) : Int))⁻¹ := by
        rw [Rat.mkRat_eq_div, Rat.div_def]; rfl
      rw [hmk1, hmk2]; exact hdiv
    have hdpos : (0 : Rat) < d := by
      have hadd : lo + 0 < lo + d := by
        have hsum : lo + d = hi := by
          dsimp [d]; rw [Rat.sub_eq_add_neg, Rat.add_comm hi, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
        rw [Rat.add_zero, hsum]; exact hlt
      exact (Rat.add_lt_add_left).mp hadd
    have hdnum : 1 ≤ d.num := by
      rw [Rat.lt_iff] at hdpos
      simp at hdpos
      omega
    have hgt : 2 * d.den < 10 ^ p := pow10Above_gt (2 * d.den)
    have hgap : mkRat 2 (10 ^ p) < d := by
      rw [mkRat_lt_rat_iff hp d]
      have h1' : (2 : Int) * (d.den : Int) < ((10 ^ p : Nat) : Int) := by exact_mod_cast hgt
      have h2' : ((10 ^ p : Nat) : Int) ≤ d.num * ((10 ^ p : Nat) : Int) := by
        calc ((10 ^ p : Nat) : Int) = 1 * ((10 ^ p : Nat) : Int) := (Int.one_mul _).symm
          _ ≤ d.num * ((10 ^ p : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hdnum (Int.le_of_lt hpz)
      omega
    have hsum : lo + mkRat 2 (10 ^ p) < hi := by
      have h1' := (Rat.add_lt_add_left (c := lo)).mpr hgap
      have heq : lo + d = hi := by
        dsimp [d]; rw [Rat.sub_eq_add_neg, Rat.add_comm hi, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rwa [heq] at h1'
    exact rat_lt_of_le_of_lt hle1 hsum
  exact ⟨h1, h2⟩

def sampleProperDecBounds (K : Nat) (b : RatBounds) : List Rat :=
  let s := pow10Above (10 * K + 1)
  match b.lower, b.upper with
  | none, none => (List.range K).map fun k => properDecStep 0 0 s k
  | some ⟨lo, _⟩, none => (List.range K).map fun k => properDecStep (lo.floor + 1) 0 s k
  | none, some ⟨hi, _⟩ => (List.range K).map fun k => properDecStep (hi.ceil - 2) 0 s k
  | some ⟨lo, loInc⟩, some ⟨hi, hiInc⟩ =>
    if lo < hi then
      let (m, p) := openBracket lo hi
      (List.range K).map fun k => properDecStep m p s k
    else if lo == hi && loInc && hiInc && checkDecimalValue lo && lo.den != 1 then
      [lo]
    else []

theorem sampleProperDecBounds_nodup (K : Nat) (b : RatBounds) :
    (sampleProperDecBounds K b).Nodup := by
  rcases b with ⟨lo, hi⟩
  cases lo <;> cases hi <;> simp only [sampleProperDecBounds]
  · exact nodup_map_inj (properDecStep_inj 0 0 _) List.nodup_range
  · rename_i hi; exact nodup_map_inj (properDecStep_inj (hi.val.ceil - 2) 0 _) List.nodup_range
  · rename_i lo; exact nodup_map_inj (properDecStep_inj (lo.val.floor + 1) 0 _) List.nodup_range
  · rename_i lo hi
    split
    · exact nodup_map_inj (properDecStep_inj _ _ _) List.nodup_range
    · split
      · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
      · exact List.nodup_nil

private theorem properDecStep_bound_of_mem_range {K k : Nat} (hk : k ∈ List.range K) :
    10 * k + 1 < 10 ^ (pow10Above (10 * K + 1) + 1) := by
  have hlt : k < K := List.mem_range.mp hk
  have hp1 : 10 * K + 1 < 10 ^ pow10Above (10 * K + 1) := pow10Above_gt (10 * K + 1)
  have hp2 : 10 ^ pow10Above (10 * K + 1) ≤ 10 ^ (pow10Above (10 * K + 1) + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem sampleProperDecBounds_sound (K : Nat) (b : RatBounds) {q : Rat}
    (hq : q ∈ sampleProperDecBounds K b) :
    b.contains q ∧ DecimalValue q ∧ q.den ≠ 1 := by
  rcases b with ⟨lo, hi⟩
  cases lo <;> cases hi <;> simp only [sampleProperDecBounds] at hq
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨⟨trivial, trivial⟩, properDecStep_isProperDec 0 0 _ k⟩
  · rename_i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hlt := (properDecStep_between (hi.val.ceil - 2) 0 _ k (properDecStep_bound_of_mem_range hk)).2
    have htop : mkRat (hi.val.ceil - 2 + 1) (10 ^ 0) < hi.val := by
      have : mkRat (hi.val.ceil - 2 + 1) (10 ^ 0) = Rat.ofInt (hi.val.ceil - 1) := by
        apply Rat.ext <;> simp [Rat.num_mkRat, Rat.den_mkRat]; omega
      rw [this]
      exact Rat.lt_ceil_iff.mp (by omega)
    have hqlt : properDecStep (hi.val.ceil - 2) 0 (pow10Above (10 * K + 1)) k < hi.val := rat_lt_trans hlt htop
    refine ⟨⟨trivial, ?_⟩, properDecStep_isProperDec _ 0 _ k⟩
    cases hi.inclusive <;> simp [RatEndpoint.holdsUpper, hqlt, Rat.le_of_lt hqlt]
  · rename_i lo
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hgt := (properDecStep_between (lo.val.floor + 1) 0 _ k (properDecStep_bound_of_mem_range hk)).1
    have hbot : lo.val < mkRat (lo.val.floor + 1) (10 ^ 0) := by
      have : mkRat (lo.val.floor + 1) (10 ^ 0) = Rat.ofInt (lo.val.floor + 1) := by
        apply Rat.ext <;> simp [Rat.num_mkRat, Rat.den_mkRat]
      rw [this]
      exact Rat.lt_floor_add_one lo.val
    have hqgt : lo.val < properDecStep (lo.val.floor + 1) 0 (pow10Above (10 * K + 1)) k := rat_lt_trans hbot hgt
    refine ⟨⟨?_, trivial⟩, properDecStep_isProperDec _ 0 _ k⟩
    cases lo.inclusive <;> simp [RatEndpoint.holdsLower, hqgt, Rat.le_of_lt hqgt]
  · rename_i lo hi
    split at hq
    · rename_i hlt
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
      have hbr := openBracket_spec hlt
      have hbt := properDecStep_between (openBracket lo.val hi.val).1 (openBracket lo.val hi.val).2 _ k
        (properDecStep_bound_of_mem_range hk)
      have hlo : lo.val < properDecStep (openBracket lo.val hi.val).1 (openBracket lo.val hi.val).2
          (pow10Above (10 * K + 1)) k :=
        rat_lt_trans hbr.1 hbt.1
      have hhi : properDecStep (openBracket lo.val hi.val).1 (openBracket lo.val hi.val).2
          (pow10Above (10 * K + 1)) k < hi.val :=
        rat_lt_trans hbt.2 hbr.2
      refine ⟨⟨?_, ?_⟩, properDecStep_isProperDec _ _ _ k⟩
      · cases lo.inclusive <;> simp [RatEndpoint.holdsLower, hlo, Rat.le_of_lt hlo]
      · cases hi.inclusive <;> simp [RatEndpoint.holdsUpper, hhi, Rat.le_of_lt hhi]
    · split at hq
      · rename_i hcond
        obtain rfl := List.mem_singleton.mp hq
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
        obtain ⟨⟨⟨⟨heq, hli⟩, hhi⟩, hdec⟩, hden⟩ := hcond
        refine ⟨⟨?_, ?_⟩, (checkDecimalValue_iff _).mp hdec, hden⟩
        · simp [RatEndpoint.holdsLower, hli]
        · simp [RatEndpoint.holdsUpper, hhi, heq]
      · cases hq

theorem properDecimalWitnesses_between (K : Nat) {lo hi : Rat} (h : lo < hi) :
    ∃ xs : List Rat, xs.length = K ∧ xs.Nodup ∧
      ∀ q ∈ xs, lo < q ∧ q < hi ∧ DecimalValue q ∧ q.den ≠ 1 := by
  let b : RatBounds := ⟨some ⟨lo, false⟩, some ⟨hi, false⟩⟩
  refine ⟨sampleProperDecBounds K b, by simp [sampleProperDecBounds, b, h],
    sampleProperDecBounds_nodup K b, ?_⟩
  intro q hq
  obtain ⟨⟨hl, hu⟩, hd, hn⟩ := sampleProperDecBounds_sound K b hq
  exact ⟨hl, hu, hd, hn⟩

theorem sampleProperDecBounds_complete_of_lt (K : Nat) (b : RatBounds)
    (hlt : (sampleProperDecBounds K b).length < K) {q : Rat}
    (hq : b.contains q) (hdec : DecimalValue q) (hden : q.den ≠ 1) :
    q ∈ sampleProperDecBounds K b := by
  rcases b with ⟨lo, hi⟩
  cases lo <;> cases hi <;> simp only [sampleProperDecBounds] at hlt ⊢
  · simp at hlt
  · simp at hlt
  · simp at hlt
  · rename_i lo hi
    rcases lo with ⟨lov, loi⟩
    rcases hi with ⟨hiv, hii⟩
    obtain ⟨h1, h2⟩ := hq
    simp only [Option.elim_some, RatEndpoint.holdsLower, RatEndpoint.holdsUpper] at h1 h2
    by_cases hlt' : lov < hiv
    · simp [hlt'] at hlt
    · simp only [hlt', ↓reduceIte] at hlt ⊢
      have hle : lov ≤ q := by cases loi <;> simp at h1; exact Rat.le_of_lt h1; exact h1
      have hle2 : q ≤ hiv := by cases hii <;> simp at h2; exact Rat.le_of_lt h2; exact h2
      have hlov_le_hiv : lov ≤ hiv := Rat.le_trans hle hle2
      have heq : lov = hiv := by
        rcases rat_trichotomy lov hiv with h | h | h
        · exact (hlt' h).elim
        · exact (Rat.not_lt.mpr hlov_le_hiv h).elim
        · exact h
      subst heq
      have hqeq : q = lov := Rat.le_antisymm hle2 hle
      subst hqeq
      have hloi : loi = true := by
        cases loi
        · simp at h1
        · rfl
      have hhii : hii = true := by
        cases hii
        · simp at h2
        · rfl
      have hchk : checkDecimalValue q = true := (checkDecimalValue_iff q).mpr hdec
      simp [hloi, hhii, hchk, hden]

def sampleNonDecRatBounds (K : Nat) (b : RatBounds) : List Rat :=
  match b.lower, b.upper with
  | none, none => (List.range K).map fun k => nonDecRatStep 0 0 K k
  | some ⟨lo, _⟩, none => (List.range K).map fun k => nonDecRatStep (lo.floor + 1) 0 K k
  | none, some ⟨hi, _⟩ => (List.range K).map fun k => nonDecRatStep (hi.ceil - 2) 0 K k
  | some ⟨lo, loInc⟩, some ⟨hi, hiInc⟩ =>
    if lo < hi then
      let (m, p) := openBracket lo hi
      (List.range K).map fun k => nonDecRatStep m p K k
    else if lo == hi && loInc && hiInc && !checkDecimalValue lo then
      [lo]
    else []

theorem sampleNonDecRatBounds_nodup (K : Nat) (b : RatBounds) :
    (sampleNonDecRatBounds K b).Nodup := by
  rcases b with ⟨lo, hi⟩
  cases lo <;> cases hi <;> simp only [sampleNonDecRatBounds]
  · exact nodup_map_inj (nonDecRatStep_inj 0 0 K) List.nodup_range
  · rename_i hi; exact nodup_map_inj (nonDecRatStep_inj (hi.val.ceil - 2) 0 K) List.nodup_range
  · rename_i lo; exact nodup_map_inj (nonDecRatStep_inj (lo.val.floor + 1) 0 K) List.nodup_range
  · rename_i lo hi
    split
    · exact nodup_map_inj (nonDecRatStep_inj _ _ K) List.nodup_range
    · split
      · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
      · exact List.nodup_nil

theorem sampleNonDecRatBounds_sound (K : Nat) (b : RatBounds) {q : Rat}
    (hq : q ∈ sampleNonDecRatBounds K b) :
    b.contains q ∧ ¬ DecimalValue q := by
  rcases b with ⟨lo, hi⟩
  cases lo <;> cases hi <;> simp only [sampleNonDecRatBounds] at hq
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨⟨trivial, trivial⟩, nonDecRatStep_not_decimal 0 0 K k⟩
  · rename_i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hlt := (nonDecRatStep_between (hi.val.ceil - 2) 0 K k (List.mem_range.mp hk)).2
    have htop : mkRat (hi.val.ceil - 2 + 1) (10 ^ 0) < hi.val := by
      have : mkRat (hi.val.ceil - 2 + 1) (10 ^ 0) = Rat.ofInt (hi.val.ceil - 1) := by
        apply Rat.ext <;> simp [Rat.num_mkRat, Rat.den_mkRat]; omega
      rw [this]
      exact Rat.lt_ceil_iff.mp (by omega)
    have hqlt : nonDecRatStep (hi.val.ceil - 2) 0 K k < hi.val := rat_lt_trans hlt htop
    refine ⟨⟨trivial, ?_⟩, nonDecRatStep_not_decimal _ 0 K k⟩
    cases hi.inclusive <;> simp [RatEndpoint.holdsUpper, hqlt, Rat.le_of_lt hqlt]
  · rename_i lo
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hgt := (nonDecRatStep_between (lo.val.floor + 1) 0 K k (List.mem_range.mp hk)).1
    have hbot : lo.val < mkRat (lo.val.floor + 1) (10 ^ 0) := by
      have : mkRat (lo.val.floor + 1) (10 ^ 0) = Rat.ofInt (lo.val.floor + 1) := by
        apply Rat.ext <;> simp [Rat.num_mkRat, Rat.den_mkRat]
      rw [this]
      exact Rat.lt_floor_add_one lo.val
    have hqgt : lo.val < nonDecRatStep (lo.val.floor + 1) 0 K k := rat_lt_trans hbot hgt
    refine ⟨⟨?_, trivial⟩, nonDecRatStep_not_decimal _ 0 K k⟩
    cases lo.inclusive <;> simp [RatEndpoint.holdsLower, hqgt, Rat.le_of_lt hqgt]
  · rename_i lo hi
    split at hq
    · rename_i hlt
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
      have hbr := openBracket_spec hlt
      have hbt := nonDecRatStep_between (openBracket lo.val hi.val).1 (openBracket lo.val hi.val).2 K k
        (List.mem_range.mp hk)
      have hlo : lo.val < nonDecRatStep (openBracket lo.val hi.val).1 (openBracket lo.val hi.val).2 K k :=
        rat_lt_trans hbr.1 hbt.1
      have hhi : nonDecRatStep (openBracket lo.val hi.val).1 (openBracket lo.val hi.val).2 K k < hi.val :=
        rat_lt_trans hbt.2 hbr.2
      refine ⟨⟨?_, ?_⟩, nonDecRatStep_not_decimal _ _ K k⟩
      · cases lo.inclusive <;> simp [RatEndpoint.holdsLower, hlo, Rat.le_of_lt hlo]
      · cases hi.inclusive <;> simp [RatEndpoint.holdsUpper, hhi, Rat.le_of_lt hhi]
    · split at hq
      · rename_i hcond
        obtain rfl := List.mem_singleton.mp hq
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
        obtain ⟨⟨⟨heq, hli⟩, hhi⟩, hndec⟩ := hcond
        refine ⟨⟨?_, ?_⟩, fun hd => by rw [(checkDecimalValue_iff _).mpr hd] at hndec; cases hndec⟩
        · simp [RatEndpoint.holdsLower, hli]
        · simp [RatEndpoint.holdsUpper, hhi, heq]
      · cases hq

theorem sampleNonDecRatBounds_complete_of_lt (K : Nat) (b : RatBounds)
    (hlt : (sampleNonDecRatBounds K b).length < K) {q : Rat}
    (hq : b.contains q) (hndec : ¬ DecimalValue q) :
    q ∈ sampleNonDecRatBounds K b := by
  rcases b with ⟨lo, hi⟩
  cases lo <;> cases hi <;> simp only [sampleNonDecRatBounds] at hlt ⊢
  · simp at hlt
  · simp at hlt
  · simp at hlt
  · rename_i lo hi
    rcases lo with ⟨lov, loi⟩
    rcases hi with ⟨hiv, hii⟩
    obtain ⟨h1, h2⟩ := hq
    simp only [Option.elim_some, RatEndpoint.holdsLower, RatEndpoint.holdsUpper] at h1 h2
    by_cases hlt' : lov < hiv
    · simp [hlt'] at hlt
    · simp only [hlt', ↓reduceIte] at hlt ⊢
      have hle : lov ≤ q := by cases loi <;> simp at h1; exact Rat.le_of_lt h1; exact h1
      have hle2 : q ≤ hiv := by cases hii <;> simp at h2; exact Rat.le_of_lt h2; exact h2
      have hlov_le_hiv : lov ≤ hiv := Rat.le_trans hle hle2
      have heq : lov = hiv := by
        rcases rat_trichotomy lov hiv with h | h | h
        · exact (hlt' h).elim
        · exact (Rat.not_lt.mpr hlov_le_hiv h).elim
        · exact h
      subst heq
      have hqeq : q = lov := Rat.le_antisymm hle2 hle
      subst hqeq
      have hloi : loi = true := by
        cases loi
        · simp at h1
        · rfl
      have hhii : hii = true := by
        cases hii
        · simp at h2
        · rfl
      have hchk : checkDecimalValue q = false := by
        cases h : checkDecimalValue q
        · rfl
        · exact (hndec ((checkDecimalValue_iff q).mp h)).elim
      simp [hloi, hhii, hchk]

def sampleProperDecSet (K : Nat) (bs : List RatBounds) : List Rat :=
  (bs.flatMap (sampleProperDecBounds K)).eraseDups

theorem sampleProperDecSet_nodup (K : Nat) (bs : List RatBounds) :
    (sampleProperDecSet K bs).Nodup := nodup_eraseDups_list _

theorem sampleProperDecSet_sound (K : Nat) (bs : List RatBounds) {q : Rat}
    (hq : q ∈ sampleProperDecSet K bs) :
    (∃ b ∈ bs, b.contains q) ∧ DecimalValue q ∧ q.den ≠ 1 := by
  obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hq)
  obtain ⟨hc, hd, hn⟩ := sampleProperDecBounds_sound K b hqb
  exact ⟨⟨b, hb, hc⟩, hd, hn⟩

theorem sampleProperDecSet_complete_of_lt (K : Nat) (bs : List RatBounds)
    (hlt : (sampleProperDecSet K bs).length < K) {q : Rat}
    (hq : ∃ b ∈ bs, b.contains q) (hdec : DecimalValue q) (hden : q.den ≠ 1) :
    q ∈ sampleProperDecSet K bs := by
  obtain ⟨b, hb, hqb⟩ := hq
  have hsub : ∀ x ∈ sampleProperDecBounds K b, x ∈ sampleProperDecSet K bs := fun x hx =>
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨b, hb, hx⟩)
  have hle := (sampleProperDecBounds_nodup K b).length_le_of_subset hsub
  exact hsub q (sampleProperDecBounds_complete_of_lt K b (Nat.lt_of_le_of_lt hle hlt) hqb hdec hden)

def sampleNonDecRatSet (K : Nat) (bs : List RatBounds) : List Rat :=
  (bs.flatMap (sampleNonDecRatBounds K)).eraseDups

theorem sampleNonDecRatSet_nodup (K : Nat) (bs : List RatBounds) :
    (sampleNonDecRatSet K bs).Nodup := nodup_eraseDups_list _

theorem sampleNonDecRatSet_sound (K : Nat) (bs : List RatBounds) {q : Rat}
    (hq : q ∈ sampleNonDecRatSet K bs) :
    (∃ b ∈ bs, b.contains q) ∧ ¬ DecimalValue q := by
  obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hq)
  obtain ⟨hc, hnd⟩ := sampleNonDecRatBounds_sound K b hqb
  exact ⟨⟨b, hb, hc⟩, hnd⟩

theorem sampleNonDecRatSet_complete_of_lt (K : Nat) (bs : List RatBounds)
    (hlt : (sampleNonDecRatSet K bs).length < K) {q : Rat}
    (hq : ∃ b ∈ bs, b.contains q) (hndec : ¬ DecimalValue q) :
    q ∈ sampleNonDecRatSet K bs := by
  obtain ⟨b, hb, hqb⟩ := hq
  have hsub : ∀ x ∈ sampleNonDecRatBounds K b, x ∈ sampleNonDecRatSet K bs := fun x hx =>
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨b, hb, hx⟩)
  have hle := (sampleNonDecRatBounds_nodup K b).length_le_of_subset hsub
  exact hsub q (sampleNonDecRatBounds_complete_of_lt K b (Nat.lt_of_le_of_lt hle hlt) hqb hndec)

/-! ### 3. Numeric atomic classification (`NumericKind`, `extractNumAtom`) -/

inductive NumericKind where
  | int
  | dec
  | rat
  deriving DecidableEq, Repr

def numericBase (t : IRI) : Option (NumericKind × RatBounds) :=
  if t == xsd "decimal" then some (.dec, {})
  else if t == owlRational || t == owlReal then some (.rat, {})
  else (integerBounds t).map fun b => (.int, intBoundsToRatBounds b)

def ratFacetBounds (f : Facet) : Option RatBounds :=
  match orderFacet f.name, decodeLiteral f.bound with
  | some .minInclusive, some (.number b) => some { lower := some ⟨b, true⟩ }
  | some .maxInclusive, some (.number b) => some { upper := some ⟨b, true⟩ }
  | some .minExclusive, some (.number b) => some { lower := some ⟨b, false⟩ }
  | some .maxExclusive, some (.number b) => some { upper := some ⟨b, false⟩ }
  | _, _ => none

def foldRatFacetBounds (acc : RatBounds) : List Facet → Option RatBounds
  | [] => some acc
  | f :: fs => do
    let fb ← ratFacetBounds f
    foldRatFacetBounds (acc.intersect fb) fs

def extractNumAtom : DataRange → Option (NumericKind × RatBounds)
  | .datatype t => numericBase t
  | .restriction t fs => do
    let (kind, base) ← numericBase t
    let bounds ← foldRatFacetBounds base fs
    some (kind, bounds)
  | _ => none

def aboveFacetBounds (f : Facet) : Option RatBounds :=
  (ratFacetBounds f).map fun b =>
    ⟨b.lower.map (fun e => ⟨e.val, true⟩), b.upper.map (fun e => ⟨e.val, false⟩)⟩

def foldAboveFacetBounds (acc : RatBounds) : List Facet → Option RatBounds
  | [] => some acc
  | f :: fs => (aboveFacetBounds f).bind fun fb => foldAboveFacetBounds (acc.intersect fb) fs

def extractIrrationalBounds : DataRange → Option RatBounds
  | .datatype t => if t = owlReal then some {} else none
  | .restriction t fs => if t = owlReal then foldAboveFacetBounds {} fs else none
  | _ => none

def NumericKind.holds : NumericKind → Rat → Prop
  | .int, q => q.den = 1
  | .dec, q => DecimalValue q
  | .rat, _ => True

instance (k : NumericKind) (q : Rat) : Decidable (k.holds q) := by
  cases k <;> unfold NumericKind.holds <;> infer_instance

theorem numericBase_supported {t : IRI} {kind : NumericKind} {base : RatBounds}
    (h : numericBase t = some (kind, base)) : supportedDatatype t = true := by
  unfold numericBase at h
  split at h
  · rename_i hd; rw [beq_iff_eq.mp hd]; decide
  · split at h
    · rename_i hr
      rcases Bool.or_eq_true_iff.mp hr with h1 | h2
      · rw [beq_iff_eq.mp h1]; decide
      · rw [beq_iff_eq.mp h2]; decide
    · obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp h
      exact integerBounds_supported hb

theorem valueSpace_numericBase_iff {t : IRI} {kind : NumericKind} {base : RatBounds}
    (h : numericBase t = some (kind, base)) (v : Value)
    (hnot : ∀ q, v ≠ .irrational q) :
    valueSpace t v ↔ ∃ q : Rat, kind.holds q ∧ base.contains q ∧ v = .number q := by
  unfold numericBase at h
  split at h
  · rename_i hd
    have ht := beq_iff_eq.mp hd; subst ht
    cases h
    rw [valueSpace_decimal_iff]
    exact exists_congr fun q => by simp [NumericKind.holds, RatBounds.contains]
  · split at h
    · rename_i hr
      cases h
      rcases Bool.or_eq_true_iff.mp hr with h1 | h2
      · have ht := beq_iff_eq.mp h1; subst ht
        rw [valueSpace_rational_iff]
        exact exists_congr fun q => by simp [NumericKind.holds, RatBounds.contains]
      · have ht := beq_iff_eq.mp h2; subst ht
        rw [valueSpace_real_iff]
        simp [NumericKind.holds, RatBounds.contains, hnot]
    · obtain ⟨ib, hib, hpair⟩ := Option.map_eq_some_iff.mp h
      cases hpair
      rw [valueSpace_integerSubtype_iff hib]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨Rat.ofInt z, rfl, (intBoundsToRatBounds_iff ib z).mpr hz, rfl⟩
      · rintro ⟨q, hden, hcon, rfl⟩
        have hden' : q.den = 1 := hden
        have hq : q = Rat.ofInt q.num := by apply Rat.ext <;> simp [hden']
        rw [hq] at hcon ⊢
        exact ⟨q.num, (intBoundsToRatBounds_iff ib q.num).mp hcon, rfl⟩

private theorem ratFacetBounds_iff {t : IRI} {f : Facet} {fb : RatBounds}
    (hfb : ratFacetBounds f = some fb) (i : Interpretation datatypeMap) (q : Rat)
    (hvs : valueSpace t (.number q)) :
    facetHolds i t f (i.embedValue (.number q)) ↔ fb.contains q := by
  unfold ratFacetBounds at hfb
  cases ho : orderFacet f.name with
  | none => simp [ho] at hfb
  | some ord =>
    cases hb : decodeLiteral f.bound with
    | none => simp [ho, hb] at hfb
    | some v =>
      cases v <;> simp only [ho, hb] at hfb
      case number b =>
        rw [facetHolds_iff_check i t f (.number b) (.number q) hb,
            checkFacet_iff t f.name (.number b) (.number q)]
        simp only [facetSpace, hvs, true_and, ho, Option.some.injEq, exists_eq_left']
        cases ord <;> simp only [Option.some.injEq] at hfb <;> subst hfb <;>
          simp [OrderFacet.holds, RatBounds.contains, RatEndpoint.holdsLower, RatEndpoint.holdsUpper]
      all_goals cases ord <;> contradiction

private theorem foldRatFacetBounds_iff {t : IRI} {fs : List Facet} {acc res : RatBounds}
    (hfold : foldRatFacetBounds acc fs = some res) (i : Interpretation datatypeMap) (q : Rat)
    (hvs : valueSpace t (.number q)) :
    (acc.contains q ∧ ∀ f ∈ fs, facetHolds i t f (i.embedValue (.number q))) ↔ res.contains q := by
  induction fs generalizing acc with
  | nil => cases hfold; simp
  | cons f tail ih =>
    simp only [foldRatFacetBounds] at hfold
    obtain ⟨fb, hfb, htail⟩ := Option.bind_eq_some_iff.mp hfold
    rw [← ih htail, RatBounds.contains_intersect, List.forall_mem_cons,
      ratFacetBounds_iff hfb i q hvs]
    exact ⟨fun ⟨ha, hf, hr⟩ => ⟨⟨ha, hf⟩, hr⟩, fun ⟨⟨ha, hf⟩, hr⟩ => ⟨ha, hf, hr⟩⟩

theorem extractNumAtom_iff {a : DataRange} {kind : NumericKind} {bounds : RatBounds}
    (h : extractNumAtom a = some (kind, bounds)) (i : Interpretation datatypeMap)
    (v : Value) (hn : ∀ q, v ≠ .irrational q) :
    dataHolds i (i.embedValue v) a ↔ ∃ q : Rat, v = .number q ∧ kind.holds q ∧ bounds.contains q := by
  have embedded (t : IRI) (h : supportedDatatype t = true) :
      i.datatypes t (i.embedValue v) ↔ valueSpace t v := by
    rw [i.datatypeAgreement t h]
    exact ⟨fun ⟨w, hw, he⟩ => i.embedValue_injective he ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
  cases a with
  | datatype t =>
    simp only [extractNumAtom] at h
    rw [dataHolds, embedded t (numericBase_supported h), valueSpace_numericBase_iff h v hn]
    exact exists_congr fun _ => ⟨fun ⟨hk, hb, hv⟩ => ⟨hv, hk, hb⟩,
      fun ⟨hv, hk, hb⟩ => ⟨hk, hb, hv⟩⟩
  | restriction t fs =>
    simp only [extractNumAtom] at h
    obtain ⟨⟨k, base⟩, ht, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hfold, hpair⟩ := Option.bind_eq_some_iff.mp hrest
    cases hpair
    rw [dataHolds, embedded t (numericBase_supported ht)]
    constructor
    · rintro ⟨hv, hfs⟩
      obtain ⟨q, hk, hb, rfl⟩ := (valueSpace_numericBase_iff ht v hn).mp hv
      exact ⟨q, rfl, hk, (foldRatFacetBounds_iff hfold i q hv).mp ⟨hb, hfs⟩⟩
    · rintro ⟨q, rfl, hk, hcon⟩
      have hsub : ∀ (l : List Facet) (acc : RatBounds),
          foldRatFacetBounds acc l = some bounds → bounds.contains q → acc.contains q := by
        intro l
        induction l with
        | nil =>
          intro acc hf hr
          cases hf
          exact hr
        | cons f tail ih =>
          intro acc hf hr
          obtain ⟨fb, _, htail⟩ := Option.bind_eq_some_iff.mp hf
          exact ((RatBounds.contains_intersect _ _ _).mp (ih _ htail hr)).1
      have hv := (valueSpace_numericBase_iff ht (.number q) hn).mpr
        ⟨q, hk, hsub fs base hfold hcon, rfl⟩
      exact ⟨hv, ((foldRatFacetBounds_iff hfold i q hv).mpr hcon).2⟩
  | _ => cases h


end Sabrina.OWL2.SROIQD.Termination.WiderData
