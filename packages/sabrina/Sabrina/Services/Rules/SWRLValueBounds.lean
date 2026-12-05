import Sabrina.Semantics.Rules.SWRLBuiltins
import Init.Data.List.Count
import Init.Data.List.OfFn
import Init.Omega

/-!
A finite value bound for natural number slots subject to equality, order, and
successor constraints. This is the arithmetic part of a finite reduction for
recursive SWRL rules using `add(output, input, 1)`.

The slots contain the values in one putative model, including any literals
compared by successor. The anchor fixes all smaller values exactly. This bound
does not by itself establish that changing a model's data values preserves OWL
axioms.
-/

namespace Sabrina.OWL2.SWRL.ValueBounds

open Sabrina.OWL2.Datatypes

private def distinct : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

private theorem mem_distinct (x : Nat) (xs : List Nat) : x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    by_cases h : a ∈ as
    · simp only [distinct, ite_eq_left h, ih, List.mem_cons]
      exact ⟨Or.inr, fun e => e.elim (fun he => he.symm ▸ h) id⟩
    · simp [distinct, h, ih]

private theorem nodup_distinct (xs : List Nat) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons a as ih =>
    by_cases h : a ∈ as <;> simp [distinct, h, ih, mem_distinct]

private theorem length_distinct_le (xs : List Nat) : (distinct xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [distinct]
  | cons a as ih =>
    by_cases h : a ∈ as <;> simp [distinct, h] <;> omega

private def marks (anchor : Nat) (slots : List Nat) : List Nat :=
  distinct ((slots.flatMap fun x => [x, x + 1]).filter fun x => anchor < x)

/-- Keep the prefix through `anchor` and count the observed values and their
    immediate successors beyond it. The successor marks prevent the compression
    from making two formerly nonadjacent observed values adjacent. -/
def compact (anchor : Nat) (slots : List Nat) (x : Nat) : Nat :=
  min anchor x + (marks anchor slots).countP (fun m => m ≤ x)

private theorem mem_marks {anchor m : Nat} {slots : List Nat} :
    m ∈ marks anchor slots ↔ anchor < m ∧ ∃ x ∈ slots, m = x ∨ m = x + 1 := by
  simp only [marks, mem_distinct, List.mem_filter, List.mem_flatMap, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  exact and_comm

private theorem count_interval (xs : List Nat) {x y : Nat} (h : x ≤ y) :
    xs.countP (fun m => m ≤ y) =
      xs.countP (fun m => m ≤ x) + xs.countP (fun m => x < m && m ≤ y) := by
  induction xs with
  | nil => rfl
  | cons m xs ih =>
    by_cases hx : m ≤ x
    · have hy : m ≤ y := Nat.le_trans hx h
      simp [hx, hy, Nat.not_lt.mpr hx, ih]
      omega
    · have hm : x < m := by omega
      by_cases hy : m ≤ y <;> simp [hx, hm, hy, ih] <;> omega

private theorem count_interval_succ (xs : List Nat) (hd : xs.Nodup) (x : Nat) :
    xs.countP (fun m => x < m && m ≤ x + 1) =
      if x + 1 ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons m xs ih =>
    have hn := List.nodup_cons.mp hd
    by_cases e : m = x + 1
    · subst m
      simp [ih hn.2, hn.1]
    · have h : (decide (x < m) && decide (m ≤ x + 1)) = false := by
        by_cases hm : x < m
        · simp [hm, show ¬ m ≤ x + 1 by omega]
        · simp [hm]
      simp [h, Ne.symm e, ih hn.2]

private theorem count_interval_two {xs : List Nat} {x y a b : Nat}
    (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≠ b)
    (hxa : x < a) (hay : a ≤ y) (hxb : x < b) (hby : b ≤ y) :
    2 ≤ xs.countP (fun m => x < m && m ≤ y) := by
  let ys := xs.filter fun m => x < m && m ≤ y
  have ha' : a ∈ ys := by simp [ys, ha, hxa, hay]
  have hb' : b ∈ ys := by simp [ys, hb, hxb, hby]
  rw [List.countP_eq_length_filter]
  change 2 ≤ ys.length
  revert ha' hb'
  generalize ys = zs
  intro ha' hb'
  cases zs with
  | nil => simp at ha'
  | cons u us =>
    cases us with
    | nil => simp_all
    | cons v vs => simp

theorem compact_fixed {anchor x : Nat} (slots : List Nat) (hx : x ≤ anchor) :
    compact anchor slots x = x := by
  have hz : (marks anchor slots).countP (fun m => m ≤ x) = 0 := by
    apply List.countP_eq_zero.mpr
    intro m hm
    have := (mem_marks.mp hm).1
    simp only [decide_eq_true_eq]
    omega
  simp [compact, hz, Nat.min_eq_right hx]

theorem compact_above {anchor x : Nat} {slots : List Nat}
    (hx : x ∈ slots) (h : anchor < x) : anchor < compact anchor slots x := by
  have hm : x ∈ marks anchor slots := mem_marks.mpr ⟨h, x, hx, .inl rfl⟩
  have hp : 0 < (marks anchor slots).countP (fun m => m ≤ x) :=
    List.countP_pos_iff.mpr ⟨x, hm, by simp⟩
  simpa [compact, Nat.min_eq_left (Nat.le_of_lt h)] using hp

private theorem compact_gap {anchor x y : Nat} (slots : List Nat) (hxy : x ≤ y) :
    compact anchor slots y = compact anchor slots x +
      (min anchor y - min anchor x) +
      (marks anchor slots).countP (fun m => x < m && m ≤ y) := by
  have hmin : min anchor x ≤ min anchor y := by omega
  unfold compact
  rw [count_interval _ hxy]
  omega

private theorem compact_ge_two_of_gap {anchor x y : Nat} {slots : List Nat}
    (hx : x ∈ slots) (hy : y ∈ slots) (hxy : x + 1 < y) :
    compact anchor slots x + 2 ≤ compact anchor slots y := by
  have hgap := compact_gap (anchor := anchor) slots (show x ≤ y by omega)
  by_cases hyb : y ≤ anchor
  · omega
  · have hm : y ∈ marks anchor slots := mem_marks.mpr ⟨by omega, y, hy, .inl rfl⟩
    by_cases hxb : x < anchor
    · have hp : 0 < (marks anchor slots).countP (fun m => x < m && m ≤ y) :=
        List.countP_pos_iff.mpr ⟨y, hm, by simp [show x < y by omega]⟩
      omega
    · have hs : x + 1 ∈ marks anchor slots :=
        mem_marks.mpr ⟨by omega, x, hx, .inr rfl⟩
      have hp := count_interval_two hs hm (by omega) (by omega)
        (Nat.le_of_lt hxy) (show x < y by omega) (Nat.le_refl y)
      omega

theorem compact_adjacent {anchor x : Nat} {slots : List Nat} (hx : x ∈ slots) :
    compact anchor slots (x + 1) = compact anchor slots x + 1 := by
  have hd : (marks anchor slots).Nodup := nodup_distinct _
  have hgap := compact_gap (anchor := anchor) slots (Nat.le_succ x)
  rw [count_interval_succ _ hd x] at hgap
  by_cases h : x + 1 ≤ anchor
  · rw [compact_fixed slots h, compact_fixed slots (show x ≤ anchor by omega)]
  · have hm : x + 1 ∈ marks anchor slots :=
      mem_marks.mpr ⟨by omega, x, hx, .inr rfl⟩
    rw [Nat.min_eq_left (show anchor ≤ x + 1 by omega),
      Nat.min_eq_left (show anchor ≤ x by omega), ite_eq_left hm] at hgap
    simpa using hgap

theorem compact_lt_iff {anchor x y : Nat} {slots : List Nat}
    (hx : x ∈ slots) (hy : y ∈ slots) :
    compact anchor slots x < compact anchor slots y ↔ x < y := by
  have forward {a b : Nat} (ha : a ∈ slots) (hb : b ∈ slots) (h : a < b) :
      compact anchor slots a < compact anchor slots b := by
    by_cases e : b = a + 1
    · subst b
      rw [compact_adjacent ha]
      omega
    · have := compact_ge_two_of_gap (anchor := anchor) ha hb (by omega)
      omega
  refine ⟨fun h => ?_, forward hx hy⟩
  rcases Nat.lt_trichotomy x y with hxy | e | hyx
  · exact hxy
  · subst y
    omega
  · have := forward hy hx hyx
    omega

theorem compact_eq_iff {anchor x y : Nat} {slots : List Nat}
    (hx : x ∈ slots) (hy : y ∈ slots) :
    compact anchor slots x = compact anchor slots y ↔ x = y := by
  constructor
  · intro h
    have hxy := compact_lt_iff (anchor := anchor) hx hy
    have hyx := compact_lt_iff (anchor := anchor) hy hx
    omega
  · rintro rfl
    rfl

theorem compact_succ_iff {anchor x y : Nat} {slots : List Nat}
    (hx : x ∈ slots) (hy : y ∈ slots) :
    compact anchor slots y = compact anchor slots x + 1 ↔ y = x + 1 := by
  refine ⟨fun h => ?_, fun e => e ▸ compact_adjacent hx⟩
  have hlt := (compact_lt_iff hx hy).mp (show compact anchor slots x <
    compact anchor slots y by omega)
  by_cases hn : y = x + 1
  · exact hn
  · have := compact_ge_two_of_gap (anchor := anchor) hx hy (by omega)
    omega

/-- The arithmetic test on compacted slots agrees with the original SWRL
    built-in under the exact real datatype map. -/
theorem compact_preserves_add_one (i : Interpretation realDatatypeMap)
    {anchor x y : Nat} {slots : List Nat} (hx : x ∈ slots) (hy : y ∈ slots) :
    let number := fun n : Nat => i.embedValue (.inl (.number (Rat.ofInt n)))
    realBuiltinSem i (swrlb "add") [number (compact anchor slots y),
      number (compact anchor slots x), number 1] ↔
    realBuiltinSem i (swrlb "add") [number y, number x, number 1] := by
  intro number
  have hinj {a b : Nat} : number a = number b ↔ a = b := by
    refine ⟨fun h => ?_, congrArg number⟩
    have hr := Value.number.inj (Sum.inl.inj (i.embedValue_injective h))
    have hn := congrArg Rat.num hr
    exact Int.ofNat.inj (by simpa using hn)
  change realBuiltinSem i (swrlb "add") [number _, number _, i.embedValue (.inl (.number 1))] ↔
    realBuiltinSem i (swrlb "add") [number _, number _, i.embedValue (.inl (.number 1))]
  rw [realBuiltinSem_add_nat_succ_iff, realBuiltinSem_add_nat_succ_iff]
  change number _ = number _ ↔ number _ = number _
  rw [hinj, hinj]
  exact compact_succ_iff hx hy

theorem compact_bound (anchor : Nat) (slots : List Nat) (x : Nat) :
    compact anchor slots x ≤ anchor + 2 * slots.length := by
  have len : (slots.flatMap fun n => [n, n + 1]).length = 2 * slots.length := by
    induction slots with
    | nil => rfl
    | cons a as ih => simp [ih]; omega
  have hf := List.length_filter_le (fun (m : Nat) => anchor < m)
    (slots.flatMap fun n => [n, n + 1])
  have hd := length_distinct_le
    ((slots.flatMap fun n => [n, n + 1]).filter fun m => anchor < m)
  have hc := List.countP_le_length (l := marks anchor slots) (p := fun m => m ≤ x)
  unfold marks at hc
  unfold compact marks
  omega

/-- Upper range limits that already hold continue to hold after compression.
    Reflecting an upper range test requires including its limit in the fixed
    prefix (or separately proving preservation of that test). -/
theorem compact_le_original (anchor : Nat) (slots : List Nat) (x : Nat) :
    compact anchor slots x ≤ x := by
  induction x with
  | zero => simp [compact_fixed slots (Nat.zero_le anchor)]
  | succ x ih =>
    change compact anchor slots (x + 1) ≤ x + 1
    by_cases h : x + 1 ≤ anchor
    · exact Nat.le_of_eq (compact_fixed slots h)
    · have hd : (marks anchor slots).Nodup := nodup_distinct _
      have hgap := compact_gap (anchor := anchor) slots (Nat.le_succ x)
      change compact anchor slots (x + 1) = compact anchor slots x +
        (min anchor (x + 1) - min anchor x) +
        (marks anchor slots).countP (fun m => x < m && m ≤ x + 1) at hgap
      rw [count_interval_succ _ hd x,
        Nat.min_eq_left (show anchor ≤ x + 1 by omega),
        Nat.min_eq_left (show anchor ≤ x by omega)] at hgap
      split at hgap <;> omega

/-- Simultaneously bound all slots, preserving the relations used by copying
    and successor rules. Counting slots rather than individual names permits
    several single valued properties per individual and allows names to alias. -/
theorem finite_slots {n : Nat} (anchor : Nat) (value : Fin n → Nat) :
    ∃ bounded : Fin n → Fin (anchor + 2 * n + 1),
      (∀ j, (bounded j).val ≤ value j) ∧
      (∀ j, value j ≤ anchor → (bounded j).val = value j) ∧
      (∀ j k, (bounded j).val = (bounded k).val ↔ value j = value k) ∧
      (∀ j k, (bounded j).val < (bounded k).val ↔ value j < value k) ∧
      (∀ j k, (bounded k).val = (bounded j).val + 1 ↔ value k = value j + 1) := by
  let slots := List.ofFn value
  have hmem (j : Fin n) : value j ∈ slots := List.mem_ofFn.mpr ⟨j, rfl⟩
  refine ⟨fun j => ⟨compact anchor slots (value j), ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.lt_succ_of_le (by simpa [slots] using compact_bound anchor slots (value j))
  · intro j
    exact compact_le_original anchor slots _
  · intro j hj
    exact compact_fixed slots hj
  · intro j k
    exact compact_eq_iff (hmem j) (hmem k)
  · intro j k
    exact compact_lt_iff (hmem j) (hmem k)
  · intro j k
    exact compact_succ_iff (hmem j) (hmem k)

/-- A data property with a domain whose members have exactly one value in a
    covering range has at most one value at each object. This turns the domain
    and cardinality pattern of list ontologies into a finite slot budget on
    the named objects, without requiring an explicit functionality axiom. -/
theorem functional_of_domain_and_exactly_one {dm : DatatypeMap} (i : Interpretation dm)
    (p : IRI) (c : ClassExpr) (r : DataRange)
    (domain : axiomHolds i (.dataPropertyDomain p c))
    (exactlyOne : axiomHolds i (.subClassOf c (.dataExact 1 p r)))
    (range : axiomHolds i (.dataPropertyRange p r)) :
    axiomHolds i (.functionalDataProperty p) := by
  intro x y z hy hz
  have h : Exactly 1 (fun v => i.dataProperties p x v ∧ dataHolds i v r) :=
    exactlyOne x (domain x y hy)
  exact (atMostOne_iff _).mp h.2 y z ⟨hy, range x y hy⟩ ⟨hz, range x z hz⟩

/-- Unqualified exact cardinality uses the top datatype as its range. -/
theorem functional_of_domain_and_unqualified_one {dm : DatatypeMap} (i : Interpretation dm)
    (p : IRI) (c : ClassExpr)
    (domain : axiomHolds i (.dataPropertyDomain p c))
    (exactlyOne : axiomHolds i (.subClassOf c (.dataExact 1 p (.datatype literalDatatype)))) :
    axiomHolds i (.functionalDataProperty p) :=
  functional_of_domain_and_exactly_one i p c (.datatype literalDatatype) domain exactlyOne
    (fun _ y _ => i.literalDatatypeExt y)

/-- For a finite list of names and functional data properties, one optional
    slot per name and property captures all their edges in the model. The
    equivalence also forces agreement when two names denote the same object. -/
theorem functional_named_slots {dm : DatatypeMap} (i : Interpretation dm) {n k : Nat}
    (names : Fin n → IRI) (props : Fin k → IRI)
    (functional : ∀ p, axiomHolds i (.functionalDataProperty (props p))) :
    ∃ slot : Fin n → Fin k → Option i.Data, ∀ a p v,
      i.dataProperties (props p) (i.individuals (.named (names a))) v ↔ slot a p = some v := by
  classical
  let edge := fun a p v => i.dataProperties (props p) (i.individuals (.named (names a))) v
  refine ⟨fun a p => if h : ∃ v, edge a p v then some (Classical.choose h) else none, ?_⟩
  intro a p v
  change edge a p v ↔ (if h : ∃ w, edge a p w then some (Classical.choose h) else none) =
    some v
  by_cases h : ∃ w, edge a p w
  · rw [dite_eq_left h]
    constructor
    · intro hv
      exact congrArg some (functional p _ _ _ (Classical.choose_spec h) hv)
    · intro hv
      rw [← Option.some.inj hv]
      exact Classical.choose_spec h
  · rw [dite_eq_right h]
    exact ⟨fun hv => (h ⟨v, hv⟩).elim, fun hv => nomatch hv⟩

#print axioms compact_succ_iff
#print axioms compact_preserves_add_one
#print axioms finite_slots
#print axioms functional_of_domain_and_exactly_one
#print axioms functional_named_slots

end Sabrina.OWL2.SWRL.ValueBounds
