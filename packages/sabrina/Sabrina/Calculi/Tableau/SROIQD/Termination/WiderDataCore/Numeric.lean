import Sabrina.Calculi.Tableau.SROIQD.Termination.DataRangeExact
import Sabrina.Calculi.Tableau.SROIQD.Termination.StringLengthCells

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.DataRanges
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination

/-! ### 1. Elementary `Rat` order helpers & exact rational interval algebra -/

theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  by_cases h : c ≤ a
  · exact (Rat.not_lt.mpr (Rat.le_trans h h1) h2).elim
  · exact Rat.not_le.mp h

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

structure RatBounds where
  lower : Option RatEndpoint := none
  upper : Option RatEndpoint := none
  deriving DecidableEq, Repr

def RatBounds.contains (b : RatBounds) (q : Rat) : Prop :=
  (b.lower.elim True (·.holdsLower q)) ∧ (b.upper.elim True (·.holdsUpper q))

instance (b : RatBounds) (q : Rat) : Decidable (b.contains q) := by
  rcases b with ⟨lo, hi⟩
  cases lo <;> cases hi <;> unfold RatBounds.contains <;> dsimp <;> infer_instance

/-- The stricter of two optional endpoints, `none` meaning unbounded. -/
def meetEndpoints (stricter : RatEndpoint → RatEndpoint → RatEndpoint) :
    Option RatEndpoint → Option RatEndpoint → Option RatEndpoint
  | none, y => y
  | x, none => x
  | some x, some y => some (stricter x y)

def RatBounds.intersect (a b : RatBounds) : RatBounds :=
  { lower := meetEndpoints RatEndpoint.maxLower a.lower b.lower,
    upper := meetEndpoints RatEndpoint.minUpper a.upper b.upper }

def isNonEmptyRatBounds (b : RatBounds) : Bool :=
  match b.lower, b.upper with
  | some lo, some hi =>
    if lo.val < hi.val then true
    else lo.val == hi.val && lo.inclusive && hi.inclusive
  | _, _ => true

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

def foldSubtractRatBounds : List RatBounds → List RatBounds → List RatBounds
  | bs, [] => bs
  | bs, neg :: rest => foldSubtractRatBounds (bs.flatMap (subtractRatBoundsOne · neg)) rest

def RatBounds.toIntBounds (b : RatBounds) : IntegerBounds :=
  { lower := b.lower.map fun e => if e.inclusive then e.val.ceil else e.val.floor + 1,
    upper := b.upper.map fun e => if e.inclusive then e.val.floor else e.val.ceil - 1 }

def intBoundsToRatBounds (b : IntegerBounds) : RatBounds :=
  { lower := b.lower.map fun lo => ⟨Rat.ofInt lo, true⟩,
    upper := b.upper.map fun hi => ⟨Rat.ofInt hi, true⟩ }

/-! ### 2. Constructive dense witnesses for proper decimals & non-decimal rationals -/

theorem ten_pow_pos (p : Nat) : 0 < (10 : Nat) ^ p :=
  Nat.pow_pos (by decide)

def pow10Above (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, p, _ => p
    | fuel + 1, p, cur =>
      if n < cur then p
      else go fuel (p + 1) (cur * 10)
  go (n + 1) 1 10

theorem pow10Above_gt (n : Nat) : n < 10 ^ (pow10Above n) := by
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

theorem nat_dvd_natAbs_to_int {d : Nat} {z : Int} (h : d ∣ z.natAbs) :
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

theorem mkRat_lt_iff {n₁ n₂ : Int} {d₁ d₂ : Nat} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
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

def properDecStep (m : Int) (p s k : Nat) : Rat :=
  mkRat (m * ((10 ^ (s + 1) : Nat) : Int) + ((10 * k + 1 : Nat) : Int)) (10 ^ (p + s + 1))

def nonDecRatStep (m : Int) (p K k : Nat) : Rat :=
  mkRat (m * ((3 * (K + 1) : Nat) : Int) + ((3 * k + 1 : Nat) : Int)) (10 ^ p * (3 * (K + 1)))

def openBracket (lo hi : Rat) : Int × Nat :=
  let d := hi - lo
  let p := pow10Above (2 * d.den)
  let m := (lo * Rat.ofInt (10 ^ p : Nat)).floor + 1
  (m, p)

theorem openBracket_spec {lo hi : Rat} (hlt : lo < hi) :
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

def sampleProperDecSet (K : Nat) (bs : List RatBounds) : List Rat :=
  (bs.flatMap (sampleProperDecBounds K)).eraseDups

/-- `sampleProperDecSet` in linear time. -/
def sampleProperDecSetFast (K : Nat) (bs : List RatBounds) : List Rat :=
  eraseDupsHash (bs.flatMap (sampleProperDecBounds K))

@[csimp] theorem sampleProperDecSet_eq_fast : @sampleProperDecSet = @sampleProperDecSetFast := by
  funext K bs
  exact (eraseDupsHash_eq _).symm

def sampleNonDecRatSet (K : Nat) (bs : List RatBounds) : List Rat :=
  (bs.flatMap (sampleNonDecRatBounds K)).eraseDups

/-- `sampleNonDecRatSet` in linear time. -/
def sampleNonDecRatSetFast (K : Nat) (bs : List RatBounds) : List Rat :=
  eraseDupsHash (bs.flatMap (sampleNonDecRatBounds K))

@[csimp] theorem sampleNonDecRatSet_eq_fast : @sampleNonDecRatSet = @sampleNonDecRatSetFast := by
  funext K bs
  exact (eraseDupsHash_eq _).symm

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

end Sabrina.OWL2.SROIQD.Termination.WiderData
