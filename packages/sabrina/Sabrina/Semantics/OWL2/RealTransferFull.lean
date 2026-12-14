import Sabrina.Semantics.OWL2.DirectSemantics
import Sabrina.Semantics.OWL2.RealTransfer
import Sabrina.Semantics.Data.Datatypes
import Sabrina.Semantics.Data.Datatypes.RealDatatype
import Sabrina.Semantics.Data.Datatypes.IrrationalCuts

/-! # Unconditional transfer between `datatypeMap` and `realDatatypeMap`

For every rule-free OWL 2 DL ontology `o` and query `q` — with no syntactic restriction on
`owl:real`, `owl:topDataProperty`, custom datatypes, facets (`xsd:pattern`, `rdf:langRange`),
`DatatypeDefinition`, `HasKey`, or anonymous individuals — satisfiability and entailment agree
between `datatypeMap` and the official OWL 2 datatype map `realDatatypeMap`:

* `satisfiable_real_iff_all : Satisfiable datatypeMap o ↔ Satisfiable realDatatypeMap o`
* `entails_real_iff_all : Entails datatypeMap o q ↔ Entails realDatatypeMap o q`

Proof outline:
1. A finite list of axioms `fs` mentions only finitely many rational facet bounds `qs`,
   literals `lits`, and non-builtin datatypes `customs`.
2. **Forward (`datatypeMap → realDatatypeMap`)**: keep the object domain unchanged; map each
   proper irrational witness `Value.irrational q` injectively to an `IrrationalCut` with the
   same order signature relative to `qs`; assign extra `IrrationalCut`s and dummy `.inl (.irrational q)`
   witnesses to infinite `(interval, custom-datatype)` cells of `i` and connect them only via
   universal data properties (`∀ x y, i.dataProperties p x y`).
3. **Backward (`realDatatypeMap → datatypeMap`)**: take a countable elementary submodel of
   `i.Object` (closed under Skolem witnesses for all sub-expressions of `fs` and all finite
   assignments to anonymous individuals in `fs`) together with a countable set of `IrrationalCut`s;
   inject those cuts into proper irrational witnesses `Value.irrational q` with the same order
   signature relative to `qs`; assign extra proper witnesses to infinite cells and universal
   data properties.
-/

namespace Sabrina.OWL2.RealTransferFull

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-! ## 1. Rational & Irrational Interval Sequences and Pigeonhole -/

/-- A rational anchor that gives a valid `owl:real` irrational witness in `datatypeMap`. -/
def isProperIrr (q : Rat) : Prop := DecimalValue q ∧ q.den ≠ 1

private theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c :=
  Rat.not_le.mp (fun h => Rat.not_le.mpr hab (Rat.le_trans (Rat.le_of_lt hbc) h))

private theorem rat_lt_le_trans {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c :=
  Rat.not_le.mp (fun h => Rat.not_le.mpr hab (Rat.le_trans hbc h))

private theorem rat_le_lt_trans {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c :=
  Rat.not_le.mp (fun h => Rat.not_le.mpr hbc (Rat.le_trans h hab))

private def mid (a b : Rat) : Rat := (a + b) / 2

private theorem mid_between {a b : Rat} (h : a < b) : a < mid a b ∧ mid a b < b := by
  have two : (2 : Rat) = 1 + 1 := by apply Rat.ext <;> simp [Rat.add_def]
  constructor
  · rw [mid, Rat.lt_div_iff (by decide : (0 : Rat) < 2), two, Rat.mul_add, Rat.mul_one]
    exact Rat.add_lt_add_left.mpr h
  · rw [mid, Rat.div_lt_iff (by decide : (0 : Rat) < 2), two, Rat.mul_add, Rat.mul_one]
    exact Rat.add_lt_add_right.mpr h

/-- Strictly increasing sequence of rationals inside `[a, b)`. -/
private def incSeq (a b : Rat) : Nat → Rat
  | 0 => a
  | n + 1 => mid (incSeq a b n) b

private theorem incSeq_lt_upper {a b : Rat} (h : a < b) (n : Nat) : incSeq a b n < b := by
  induction n with
  | zero => exact h
  | succ n ih => exact (mid_between ih).2

private theorem incSeq_step {a b : Rat} (h : a < b) (n : Nat) :
    incSeq a b n < incSeq a b (n + 1) :=
  (mid_between (incSeq_lt_upper h n)).1

private theorem incSeq_mono {a b : Rat} (h : a < b) {m n : Nat} (hmn : m ≤ n) :
    incSeq a b m ≤ incSeq a b n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact Rat.le_refl
  | succ n ih =>
    by_cases hEq : m = n + 1
    · subst hEq; exact Rat.le_refl
    · exact Rat.le_trans (ih (by omega)) (Rat.le_of_lt (incSeq_step h n))

/-- Every nonempty open rational interval `(a, b)` contains an injective sequence of
    `IrrationalCut`s. -/
theorem cutSeq_between {a b : Rat} (h : a < b) :
    ∃ f : Nat → IrrationalCut, (∀ m n, f m = f n → m = n) ∧
      ∀ n, (f n).lower a ∧ ¬ (f n).lower b := by
  have hex : ∀ n : Nat, ∃ c : IrrationalCut,
      c.lower (incSeq a b n) ∧ ¬ c.lower (incSeq a b (n + 1)) :=
    fun n => IrrationalCut.exists_between (incSeq_step h n)
  let f : Nat → IrrationalCut := fun n => Classical.choose (hex n)
  have hf : ∀ n, (f n).lower (incSeq a b n) ∧ ¬ (f n).lower (incSeq a b (n + 1)) :=
    fun n => Classical.choose_spec (hex n)
  refine ⟨f, ?_, ?_⟩
  · intro m n hEq
    by_cases hmn : m < n
    · have hle : incSeq a b (m + 1) ≤ incSeq a b n := incSeq_mono h (by omega)
      have h1 : (f n).lower (incSeq a b (m + 1)) := by
        by_cases he : incSeq a b (m + 1) = incSeq a b n
        · exact he ▸ (hf n).1
        · exact (f n).downward (Rat.not_le.mp fun hc => he (Rat.le_antisymm hle hc)) (hf n).1
      exact ((hf m).2 (hEq ▸ h1)).elim
    · by_cases hnm : n < m
      · have hle : incSeq a b (n + 1) ≤ incSeq a b m := incSeq_mono h (by omega)
        have h1 : (f m).lower (incSeq a b (n + 1)) := by
          by_cases he : incSeq a b (n + 1) = incSeq a b m
          · exact he ▸ (hf m).1
          · exact (f m).downward (Rat.not_le.mp fun hc => he (Rat.le_antisymm hle hc)) (hf m).1
        exact ((hf n).2 (hEq.symm ▸ h1)).elim
      · omega
  · intro n
    constructor
    · have hle : a ≤ incSeq a b n := incSeq_mono h (Nat.zero_le n)
      by_cases he : a = incSeq a b n
      · exact he ▸ (hf n).1
      · exact (f n).downward (Rat.not_le.mp fun hc => he (Rat.le_antisymm hle hc)) (hf n).1
    · intro hb
      exact (hf n).2 ((f n).downward (incSeq_lt_upper h (n + 1)) hb)

/-- Smallest endpoint in `qs` strictly above `q` (or `q + 1` if none). -/
private theorem nextEndpoint (q : Rat) (qs : List Rat) :
    ∃ u, q < u ∧ ∀ b ∈ qs, q < b → u ≤ b := by
  induction qs with
  | nil =>
    refine ⟨q + 1, ?_, by simp⟩
    have h : q + 0 < q + 1 := Rat.add_lt_add_left.mpr (by decide : (0 : Rat) < 1)
    simpa only [Rat.add_zero] using h
  | cons b bs ih =>
    obtain ⟨u, hqu, hu⟩ := ih
    by_cases h : q < b ∧ b < u
    · refine ⟨b, h.1, fun x hx hqx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Rat.le_refl
      · exact Rat.le_trans (Rat.le_of_lt h.2) (hu x hx hqx)
    · refine ⟨u, hqu, fun x hx hqx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Rat.not_lt.mp fun hb => h ⟨hqx, hb⟩
      · exact hu x hx hqx

/-- Order signature of a rational `q` relative to a finite list of rational endpoints `qs`. -/
def ratSig (qs : List Rat) (q : Rat) : List Bool :=
  qs.map fun b => decide (b ≤ q)

/-- Order signature of an `IrrationalCut` relative to a finite list of rational endpoints `qs`. -/
noncomputable def cutSig (qs : List Rat) (c : IrrationalCut) : List Bool :=
  qs.map fun b => @decide (c.lower b) (Classical.propDecidable _)

theorem ratSig_eq_cutSig_iff {qs : List Rat} {q : Rat} {c : IrrationalCut} :
    ratSig qs q = cutSig qs c ↔ ∀ b ∈ qs, b ≤ q ↔ c.lower b := by
  classical
  unfold ratSig cutSig
  induction qs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.cons.injEq, List.mem_cons, forall_eq_or_imp, ih]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h
      by_cases h1 : b ≤ q <;> by_cases h2 : c.lower b <;> simp [h1, h2] at h ⊢
    · intro h
      by_cases h1 : b ≤ q
      · simp [h1, h.mp h1]
      · have h2 : ¬ c.lower b := fun hc => h1 (h.mpr hc)
        simp [h1, h2]

/-- Every rational `q` has an injective sequence of `IrrationalCut`s with the exact same
    order signature relative to `qs`. -/
theorem cutSeq_of_rat (q : Rat) (qs : List Rat) :
    ∃ f : Nat → IrrationalCut, (∀ m n, f m = f n → m = n) ∧
      ∀ n, cutSig qs (f n) = ratSig qs q := by
  obtain ⟨u, hqu, hu⟩ := nextEndpoint q qs
  obtain ⟨f, hinj, hbet⟩ := cutSeq_between hqu
  refine ⟨f, hinj, fun n => (ratSig_eq_cutSig_iff.mpr ?_).symm⟩
  intro b hb
  obtain ⟨hlo, hhi⟩ := hbet n
  constructor
  · intro hle
    by_cases he : b = q
    · exact he ▸ hlo
    · exact (f n).downward (Rat.not_le.mp fun hc => he (Rat.le_antisymm hle hc)) hlo
  · intro hlb
    by_cases hle : b ≤ q
    · exact hle
    · have huc := hu b hb (Rat.not_le.mp hle)
      exact False.elim (Rat.not_le.mpr ((f n).separated hlb hhi) huc)

/-- Every `IrrationalCut` is bracketed by rationals `a < b` with no element of `qs` in `(a, b)`. -/
private theorem cutBracket (c : IrrationalCut) (qs : List Rat) :
    ∃ a b, c.lower a ∧ ¬ c.lower b ∧
      ∀ q ∈ qs, (c.lower q → q ≤ a) ∧ (¬ c.lower q → b ≤ q) := by
  classical
  induction qs with
  | nil =>
    obtain ⟨a, ha⟩ := c.inhabited
    obtain ⟨b, hb⟩ := c.proper
    exact ⟨a, b, ha, hb, by simp⟩
  | cons q rest ih =>
    obtain ⟨a, b, ha, hb, hs⟩ := ih
    by_cases hq : c.lower q
    · rcases (Rat.le_total : q ≤ a ∨ a ≤ q) with hqa | haq
      · exact ⟨a, b, ha, hb, by simpa [hq, hqa] using hs⟩
      · refine ⟨q, b, hq, hb, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨fun _ => Rat.le_refl, fun h => (h hq).elim⟩
        · exact ⟨fun h => Rat.le_trans ((hs r hr).1 h) haq, (hs r hr).2⟩
    · rcases (Rat.le_total : b ≤ q ∨ q ≤ b) with hbq | hqb
      · exact ⟨a, b, ha, hb, by simpa [hq, hbq] using hs⟩
      · refine ⟨a, q, ha, hq, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨fun h => (hq h).elim, fun _ => Rat.le_refl⟩
        · exact ⟨(hs r hr).1, fun h => Rat.le_trans hqb ((hs r hr).2 h)⟩

private theorem ten_pow_pos (k : Nat) : (0 : Nat) < 10 ^ k := Nat.pow_pos (by decide)

private theorem gcd_ten_pow_one_of_mod_ten {m : Int} {p q : Nat} (hp : 1 ≤ p) :
    Nat.gcd (m * ((10 ^ p : Nat) : Int) + 1).natAbs (10 ^ q) = 1 := by
  have h10 : 10 ∣ 10 ^ p := by
    cases p with
    | zero => omega
    | succ k => exact ⟨10 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have hg_dvd_pow : Nat.gcd (m * ((10 ^ p : Nat) : Int) + 1).natAbs (10 ^ q) ∣ 10 ^ q :=
    Nat.gcd_dvd_right _ _
  have hg_dvd_num : Nat.gcd (m * ((10 ^ p : Nat) : Int) + 1).natAbs (10 ^ q) ∣
      (m * ((10 ^ p : Nat) : Int) + 1).natAbs := Nat.gcd_dvd_left _ _
  have hnot_dvd : ∀ k : Nat, (k = 2 ∨ k = 5) → ¬ (k ∣ (m * ((10 ^ p : Nat) : Int) + 1).natAbs) := by
    intro k hk h
    obtain ⟨c, hc⟩ := h
    have hmod_nat : ((m * ((10 ^ p : Nat) : Int) + 1).natAbs) % k = 0 := by
      rw [hc, Nat.mul_mod_right]
    have hkdvd10 : k ∣ 10 := by rcases hk with rfl | rfl <;> decide
    have hkdvd : (k : Int) ∣ ((10 ^ p : Nat) : Int) := by
      obtain ⟨t, ht⟩ := Nat.dvd_trans hkdvd10 h10
      exact ⟨(t : Int), by exact_mod_cast ht⟩
    obtain ⟨t, ht⟩ := hkdvd
    have h1 : (m * ((10 ^ p : Nat) : Int) + 1) % (k : Int) = 1 := by
      rw [ht]
      have hmul : m * ((k : Int) * t) = (k : Int) * (m * t) := by
        rw [Int.mul_left_comm]
      rw [hmul, Int.mul_add_emod_self_left]
      rcases hk with rfl | rfl <;> decide
    have habs_mod : (m * ((10 ^ p : Nat) : Int) + 1) % (k : Int) = 0 := by
      have : ((k : Int) ∣ (m * ((10 ^ p : Nat) : Int) + 1)) := by
        have hnat : ((k : Int) ∣ ((m * ((10 ^ p : Nat) : Int) + 1).natAbs : Int)) := by
          exact ⟨(c : Int), by exact_mod_cast hc⟩
        rcases Int.natAbs_eq (m * ((10 ^ p : Nat) : Int) + 1) with heq | heq
        · rw [heq]; exact hnat
        · obtain ⟨w, hw⟩ := hnat
          exact ⟨-w, by rw [Int.mul_neg, ← hw]; exact heq⟩
      exact Int.emod_eq_zero_of_dvd this
    omega
  have hnot2 : ¬ 2 ∣ Nat.gcd (m * ((10 ^ p : Nat) : Int) + 1).natAbs (10 ^ q) :=
    fun h => hnot_dvd 2 (.inl rfl) (Nat.dvd_trans h hg_dvd_num)
  have hnot5 : ¬ 5 ∣ Nat.gcd (m * ((10 ^ p : Nat) : Int) + 1).natAbs (10 ^ q) :=
    fun h => hnot_dvd 5 (.inr rfl) (Nat.dvd_trans h hg_dvd_num)
  have aux : ∀ r d : Nat, d ∣ 10 ^ r → ¬ 2 ∣ d → ¬ 5 ∣ d → d = 1 := by
    intro r
    induction r with
    | zero => intro d hd _ _; exact Nat.eq_one_of_dvd_one hd
    | succ r ih =>
      intro d hd hd2 hd5
      rw [Nat.pow_succ] at hd
      have hcop2 : Nat.gcd d 2 = 1 := by
        have hle : Nat.gcd d 2 ≤ 2 := Nat.gcd_le_right d (by decide)
        have hdvd2 := Nat.gcd_dvd_right d 2
        have hdvdd := Nat.gcd_dvd_left d 2
        have hne0 : Nat.gcd d 2 ≠ 0 := by
          intro hz; have := Nat.eq_zero_of_gcd_eq_zero_right hz; omega
        have hne2 : Nat.gcd d 2 ≠ 2 := fun h => hd2 (h ▸ hdvdd)
        omega
      have hcop5 : Nat.gcd d 5 = 1 := by
        have hle : Nat.gcd d 5 ≤ 5 := Nat.gcd_le_right d (by decide)
        have hdvd5 := Nat.gcd_dvd_right d 5
        have hdvdd := Nat.gcd_dvd_left d 5
        have hne0 : Nat.gcd d 5 ≠ 0 := by
          intro hz; have := Nat.eq_zero_of_gcd_eq_zero_right hz; omega
        have hne5 : Nat.gcd d 5 ≠ 5 := fun h => hd5 (h ▸ hdvdd)
        have hpos : Nat.gcd d 5 = 1 ∨ Nat.gcd d 5 = 5 := by
          obtain ⟨t, ht⟩ := hdvd5
          match t with
          | 0 => simp at ht
          | 1 => omega
          | 2 => omega
          | 3 => omega
          | 4 => omega
          | 5 => omega
          | m + 6 =>
            have : 1 * 6 ≤ Nat.gcd d 5 * 6 := Nat.mul_le_mul_right 6 (by omega)
            have : Nat.gcd d 5 * 6 ≤ Nat.gcd d 5 * (m + 6) := Nat.mul_le_mul_left (Nat.gcd d 5) (by omega)
            omega
        rcases hpos with h | h
        · exact h
        · exact (hne5 h).elim
      have hd1 : d ∣ 10 ^ r * 2 * 5 := by
        simpa [Nat.mul_assoc] using hd
      have hd2' : d ∣ 10 ^ r * 2 := Nat.Coprime.dvd_of_dvd_mul_right hcop5 hd1
      have hd3' : d ∣ 10 ^ r := Nat.Coprime.dvd_of_dvd_mul_right hcop2 hd2'
      exact ih d hd3' hd2 hd5
  exact aux q _ hg_dvd_pow hnot2 hnot5

private theorem mkRat_lt_mkRat {a b : Int} {d : Nat} (hd : 0 < d) (hab : a < b) :
    mkRat a d < mkRat b d := by
  have hd_ne : d ≠ 0 := by omega
  have h1 : mkRat a d = Rat.ofInt a * (Rat.ofInt (d : Int))⁻¹ := by
    rw [Rat.mkRat_eq_div, Rat.div_def]; rfl
  have h2 : mkRat b d = Rat.ofInt b * (Rat.ofInt (d : Int))⁻¹ := by
    rw [Rat.mkRat_eq_div, Rat.div_def]; rfl
  have hlt : Rat.ofInt a < Rat.ofInt b := by
    rw [Rat.lt_iff]; simp [hab]
  have hd_pos : (0 : Rat) < Rat.ofInt (d : Int) := by
    rw [Rat.lt_iff]; simp [hd]
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  change Rat.ofInt a / Rat.ofInt (d : Int) < Rat.ofInt b / Rat.ofInt (d : Int)
  rw [Rat.div_lt_iff hd_pos]
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hd_pos)]
  exact hlt

/-- Find `k : Nat` and `m : Int` such that `a < mkRat m (10^k) < mkRat (m+1) (10^k) < b`. -/
private theorem exists_decimal_bracket {a b : Rat} (h : a < b) :
    ∃ (k : Nat) (m : Int),
      a < mkRat m (10 ^ k) ∧ mkRat (m + 1) (10 ^ k) < b := by
  have hpos : (0 : Rat) < b - a := by
    have h1 := Rat.add_lt_add_right (c := -a).mpr h
    simpa [Rat.sub_eq_add_neg, Rat.add_neg_cancel] using h1
  let d := (b - a).den
  have h10_gt : ∀ n : Nat, n < 10 ^ n := by
    intro n; induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      omega
  let k := 2 * d + 1
  have hk_gt : 2 * d < 10 ^ k := by have := h10_gt k; omega
  have hscale : (2 : Rat) < (b - a) * Rat.ofInt ((10 ^ k : Nat) : Int) := by
    have hnum_pos : (0 : Int) < (b - a).num := by
      have h0 := (Rat.lt_iff (0 : Rat) (b - a)).mp hpos
      simpa using h0
    have hba : b - a = mkRat (b - a).num d := (b - a).mkRat_self.symm
    have hd_pos : 0 < d := (b - a).den_pos
    have hd_rat_pos : (0 : Rat) < Rat.ofInt (d : Int) := by
      rw [Rat.lt_iff]; simp [hd_pos]
    have hmul : (b - a) * Rat.ofInt ((10 ^ k : Nat) : Int) =
        mkRat ((b - a).num * ((10 ^ k : Nat) : Int)) d := by
      calc (b - a) * Rat.ofInt ((10 ^ k : Nat) : Int)
          = mkRat (b - a).num d * Rat.ofInt ((10 ^ k : Nat) : Int) := by rw [← hba]
        _ = (Rat.ofInt (b - a).num / Rat.ofInt (d : Int)) * Rat.ofInt ((10 ^ k : Nat) : Int) := by
            rw [Rat.mkRat_eq_div]; rfl
        _ = Rat.ofInt ((b - a).num * ((10 ^ k : Nat) : Int)) / Rat.ofInt (d : Int) := by
            rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm (Rat.ofInt (d : Int))⁻¹,
                ← Rat.mul_assoc]
            congr 1
            apply Rat.ext <;> simp [Rat.mul_def]
        _ = mkRat ((b - a).num * ((10 ^ k : Nat) : Int)) d := by
            rw [Rat.mkRat_eq_div]; rfl
    rw [hmul]
    have h2eq : (2 : Rat) = mkRat (2 * (d : Int)) d := by
      have := Rat.mkRat_mul_right (n := 2) (d := 1) (a := d) (by omega)
      simpa [Rat.mkRat_one] using this.symm
    rw [h2eq]
    apply mkRat_lt_mkRat hd_pos
    have h1 : (2 * (d : Int)) < ((10 ^ k : Nat) : Int) := by exact_mod_cast hk_gt
    have h2 : ((10 ^ k : Nat) : Int) ≤ (b - a).num * ((10 ^ k : Nat) : Int) := by
      have h10nn : (0 : Int) ≤ ((10 ^ k : Nat) : Int) := by omega
      have hle1 : (1 : Int) ≤ (b - a).num := by omega
      have := Int.mul_le_mul_of_nonneg_right hle1 h10nn
      simpa using this
    omega
  let ak : Rat := a * Rat.ofInt ((10 ^ k : Nat) : Int)
  let m : Int := ak.floor + 1
  have hm_gt : ak < Rat.ofInt m := Rat.lt_floor_add_one ak
  have hm_le : Rat.ofInt (m - 1) ≤ ak := by
    have : m - 1 = ak.floor := by omega
    rw [this]; exact Rat.floor_le ak
  have h10_pos : (0 : Rat) < Rat.ofInt ((10 ^ k : Nat) : Int) := by
    rw [Rat.lt_iff]
    have hpos10 : (0 : Int) < ((10 ^ k : Nat) : Int) := Int.ofNat_lt.mpr (ten_pow_pos k)
    simpa using hpos10
  refine ⟨k, m, ?_, ?_⟩
  · rw [Rat.mkRat_eq_div]
    change a < Rat.ofInt m / Rat.ofInt ((10 ^ k : Nat) : Int)
    rw [Rat.lt_div_iff h10_pos]
    exact hm_gt
  · rw [Rat.mkRat_eq_div]
    change Rat.ofInt (m + 1) / Rat.ofInt ((10 ^ k : Nat) : Int) < b
    rw [Rat.div_lt_iff h10_pos]
    have h1 : Rat.ofInt (m + 1) ≤ ak + 2 := by
      have : Rat.ofInt (m + 1) = Rat.ofInt (m - 1) + 2 := by
        apply Rat.ext <;> simp [Rat.add_def]; omega
      rw [this]
      exact Rat.add_le_add_right.mpr hm_le
    have h2 : ak + 2 < b * Rat.ofInt ((10 ^ k : Nat) : Int) := by
      have hba : ak + (b - a) * Rat.ofInt ((10 ^ k : Nat) : Int) =
          b * Rat.ofInt ((10 ^ k : Nat) : Int) := by
        rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.add_assoc,
            Rat.add_comm ak, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      rw [← hba]
      exact Rat.add_lt_add_left.mpr hscale
    exact rat_le_lt_trans h1 h2

/-- Every nonempty open rational interval `(a, b)` contains an injective sequence of proper
    decimals (`DecimalValue q ∧ q.den ≠ 1`). -/
theorem properDecSeq_between {a b : Rat} (h : a < b) :
    ∃ f : Nat → Rat, (∀ m n, f m = f n → m = n) ∧
      ∀ n, a < f n ∧ f n < b ∧ isProperIrr (f n) := by
  obtain ⟨k, m, ha, hb⟩ := exists_decimal_bracket h
  let f : Nat → Rat := fun n => mkRat (m * ((10 ^ (n + 1) : Nat) : Int) + 1) (10 ^ (k + n + 1))
  have hstep : ∀ n, f (n + 1) < f n := by
    intro n
    have h1 : f n = mkRat ((m * ((10 ^ (n + 1) : Nat) : Int) + 1) * 10) (10 ^ (k + (n + 1) + 1)) := by
      have h10 : (10 : Nat) ≠ 0 := by decide
      have hmul := Rat.mkRat_mul_right (n := m * ((10 ^ (n + 1) : Nat) : Int) + 1)
        (d := 10 ^ (k + n + 1)) (a := 10) h10
      have hexp : 10 ^ (k + n + 1) * 10 = 10 ^ (k + (n + 1) + 1) := by
        rw [← Nat.pow_succ]; exact congrArg (10 ^ ·) (by omega)
      rw [← hexp]; exact hmul.symm
    rw [h1]
    apply mkRat_lt_mkRat (ten_pow_pos _)
    have hexp : ((10 ^ (n + 1 + 1) : Nat) : Int) = ((10 ^ (n + 1) : Nat) : Int) * 10 := by
      have : 10 ^ (n + 1 + 1) = 10 ^ (n + 1) * 10 := Nat.pow_succ 10 (n + 1)
      exact_mod_cast this
    rw [hexp, Int.add_mul, ← Int.mul_assoc]
    omega
  have hdec : ∀ i j, i < j → f j < f i := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hEq : i = j
      · subst hEq; exact hstep i
      · exact rat_lt_trans (hstep j) (ih (by omega))
  refine ⟨f, ?_, ?_⟩
  · intro i j hEq
    by_cases hij : i < j
    · exact (Rat.lt_irrefl (hEq ▸ hdec i j hij)).elim
    · by_cases hji : j < i
      · exact (Rat.lt_irrefl (hEq.symm ▸ hdec j i hji)).elim
      · omega
  · intro n
    have hlo : mkRat m (10 ^ k) < f n := by
      have h1 : mkRat m (10 ^ k) = mkRat (m * ((10 ^ (n + 1) : Nat) : Int)) (10 ^ (k + n + 1)) := by
        have hmul := Rat.mkRat_mul_right (n := m) (d := 10 ^ k) (a := 10 ^ (n + 1))
          (Nat.ne_of_gt (ten_pow_pos _))
        have hexp : 10 ^ k * 10 ^ (n + 1) = 10 ^ (k + n + 1) := by
          rw [← Nat.pow_add]; exact congrArg (10 ^ ·) (by omega)
        rw [← hexp]; exact hmul.symm
      rw [h1]
      apply mkRat_lt_mkRat (ten_pow_pos _)
      omega
    have hhi : f n < mkRat (m + 1) (10 ^ k) := by
      have h1 : mkRat (m + 1) (10 ^ k) =
          mkRat ((m + 1) * ((10 ^ (n + 1) : Nat) : Int)) (10 ^ (k + n + 1)) := by
        have hmul := Rat.mkRat_mul_right (n := m + 1) (d := 10 ^ k) (a := 10 ^ (n + 1))
          (Nat.ne_of_gt (ten_pow_pos _))
        have hexp : 10 ^ k * 10 ^ (n + 1) = 10 ^ (k + n + 1) := by
          rw [← Nat.pow_add]; exact congrArg (10 ^ ·) (by omega)
        rw [← hexp]; exact hmul.symm
      rw [h1]
      apply mkRat_lt_mkRat (ten_pow_pos _)
      have h10 : 10 ≤ 10 ^ (n + 1) := by
        rw [Nat.pow_succ]; have := ten_pow_pos n; omega
      have h10i : (1 : Int) < ((10 ^ (n + 1) : Nat) : Int) := by omega
      rw [Int.add_mul, Int.one_mul]
      omega
    refine ⟨rat_lt_trans ha hlo, rat_lt_trans hhi hb, ⟨_, k + n + 1, rfl⟩, ?_⟩
    have hden : (f n).den = 10 ^ (k + n + 1) /
        Nat.gcd (m * ((10 ^ (n + 1) : Nat) : Int) + 1).natAbs (10 ^ (k + n + 1)) := by
      simp [f, Rat.den_mkRat, Nat.gcd_comm]
    rw [hden, gcd_ten_pow_one_of_mod_ten (by omega), Nat.div_one]
    have : 10 ≤ 10 ^ (k + n + 1) := by
      rw [Nat.pow_succ]; have := ten_pow_pos (k + n); omega
    omega

/-- Every `IrrationalCut` has an injective sequence of proper decimals with the exact same
    order signature relative to `qs`. -/
theorem properDecSeq_of_cut (c : IrrationalCut) (qs : List Rat) :
    ∃ f : Nat → Rat, (∀ m n, f m = f n → m = n) ∧
      ∀ n, isProperIrr (f n) ∧ ratSig qs (f n) = cutSig qs c := by
  obtain ⟨a, b, ha, hb, hs⟩ := cutBracket c qs
  obtain ⟨f, hinj, hbet⟩ := properDecSeq_between (c.separated ha hb)
  refine ⟨f, hinj, fun n => ?_⟩
  obtain ⟨hlo, hhi, hprop⟩ := hbet n
  refine ⟨hprop, ratSig_eq_cutSig_iff.mpr fun bound hbound => ?_⟩
  constructor
  · intro hle
    exact Classical.byContradiction fun hn =>
      Rat.not_le.mpr hhi (Rat.le_trans ((hs bound hbound).2 hn) hle)
  · intro h
    exact Rat.le_trans ((hs bound hbound).1 h) (Rat.le_of_lt hlo)

/-! ## 2. Countable Encodings and Finite-Type Pigeonhole -/

/-- Cantor pairing `Nat × Nat ↪ Nat`. -/
def pairNat (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

theorem pairNat_injective {a₁ b₁ a₂ b₂ : Nat} (h : pairNat a₁ b₁ = pairNat a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have htri : ∀ s, 2 * (s * (s + 1) / 2) = s * (s + 1) := by
    intro s
    have heven : 2 ∣ s * (s + 1) := by
      by_cases hpar : s % 2 = 0
      · exact ⟨(s / 2) * (s + 1), by
          have hs : 2 * (s / 2) = s := by omega
          rw [← Nat.mul_assoc, hs]⟩
      · exact ⟨s * ((s + 1) / 2), by
          have hs : 2 * ((s + 1) / 2) = s + 1 := by omega
          rw [Nat.mul_left_comm, hs]⟩
    exact Nat.mul_div_cancel' heven
  have hlt : ∀ s₁ s₂, s₁ < s₂ → s₁ * (s₁ + 1) / 2 + s₁ < s₂ * (s₂ + 1) / 2 := by
    intro s₁ s₂ hs
    have h1 := htri s₁
    have h2 := htri s₂
    have h3 : (s₁ + 1) * (s₁ + 2) ≤ s₂ * (s₂ + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h4 : s₁ * (s₁ + 1) + 2 * s₁ < (s₁ + 1) * (s₁ + 2) := by
      have : (s₁ + 1) * (s₁ + 2) = s₁ * (s₁ + 1) + 2 * s₁ + 2 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        omega
      omega
    omega
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    by_cases h1 : a₁ + b₁ < a₂ + b₂
    · have := hlt (a₁ + b₁) (a₂ + b₂) h1
      unfold pairNat at h; omega
    · by_cases h2 : a₂ + b₂ < a₁ + b₁
      · have := hlt (a₂ + b₂) (a₁ + b₁) h2
        unfold pairNat at h; omega
      · omega
  unfold pairNat at h
  rw [hsum] at h
  omega

/-- Encoding `Int ↪ Nat`. -/
def intEncode : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

theorem intEncode_injective {x y : Int} (h : intEncode x = intEncode y) : x = y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => simp [intEncode] at h; congr 1; omega
    | negSucc b => simp [intEncode] at h; omega
  | negSucc a =>
    cases y with
    | ofNat b => simp [intEncode] at h; omega
    | negSucc b => simp [intEncode] at h; congr 1; omega

/-- Encoding `Rat ↪ Nat`. -/
def ratEncode (q : Rat) : Nat := pairNat (intEncode q.num) q.den

theorem ratEncode_injective {p q : Rat} (h : ratEncode p = ratEncode q) : p = q := by
  obtain ⟨h1, h2⟩ := pairNat_injective h
  exact Rat.ext (intEncode_injective h1) h2

/-- All Boolean lists of length `k`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

theorem mem_allBoolLists (bs : List Bool) : bs ∈ allBoolLists bs.length := by
  induction bs with
  | nil => simp [allBoolLists]
  | cons b bs ih =>
    cases b <;> simp [allBoolLists, ih]

/-- Pigeonhole over a finite list of tags: if `seq : Nat → α` is injective, `avoid` is finite,
    and every `tag (seq n)` lies in a finite list `tags`, then some `τ ∈ tags` is hit for
    infinitely many `n` outside `avoid`. -/
theorem pigeonhole_infinite {α β : Type} (seq : Nat → α) (hinj : ∀ m n, seq m = seq n → m = n)
    (avoid : List α) (tags : List β) (tag : α → β) (htag : ∀ n, tag (seq n) ∈ tags) :
    ∃ τ ∈ tags, ∀ N : Nat, ∃ n ≥ N, seq n ∉ avoid ∧ tag (seq n) = τ := by
  classical
  -- First, there is M_avoid such that ∀ n ≥ M_avoid, seq n ∉ avoid.
  have havoid : ∃ M : Nat, ∀ n ≥ M, seq n ∉ avoid := by
    induction avoid with
    | nil => exact ⟨0, fun _ _ => by simp⟩
    | cons a as ih =>
      obtain ⟨M, hM⟩ := ih
      by_cases hex : ∃ k, seq k = a
      · obtain ⟨k, hk⟩ := hex
        refine ⟨max M (k + 1), fun n hn hmem => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hmem
        · have := hinj n k hk.symm; omega
        · exact hM n (by omega) hmem
      · refine ⟨M, fun n hn hmem => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hex ⟨n, rfl⟩
        · exact hM n hn hmem
  obtain ⟨M₀, hM₀⟩ := havoid
  -- Suppose for contradiction every τ ∈ tags is only hit finitely often.
  apply Classical.byContradiction
  intro hno
  have hfin : ∀ τ ∈ tags, ∃ M : Nat, ∀ n ≥ M, seq n ∉ avoid → tag (seq n) ≠ τ := by
    intro τ hτ
    have h1 : ¬ ∀ N : Nat, ∃ n ≥ N, seq n ∉ avoid ∧ tag (seq n) = τ := fun h => hno ⟨τ, hτ, h⟩
    have ⟨N, hN⟩ := Classical.not_forall.mp h1
    exact ⟨N, fun n hn hna heq => hN ⟨n, hn, hna, heq⟩⟩
  -- Take M greater than M₀ and all finite bounds for τ ∈ tags.
  have hbound : ∀ ts : List β, (∀ τ ∈ ts, ∃ M : Nat, ∀ n ≥ M, seq n ∉ avoid → tag (seq n) ≠ τ) →
      ∃ M : Nat, ∀ τ ∈ ts, ∀ n ≥ M, seq n ∉ avoid → tag (seq n) ≠ τ := by
    intro ts
    induction ts with
    | nil => intro _; exact ⟨0, by simp⟩
    | cons t ts ih =>
      intro h
      obtain ⟨M₁, hM₁⟩ := h t (List.mem_cons_self ..)
      obtain ⟨M₂, hM₂⟩ := ih fun τ hτ => h τ (List.mem_cons_of_mem _ hτ)
      refine ⟨max M₁ M₂, fun τ hτ n hn hna => ?_⟩
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact hM₁ n (by omega) hna
      · exact hM₂ τ hτ n (by omega) hna
  obtain ⟨M₁, hM₁⟩ := hbound tags hfin
  let N := max M₀ M₁
  exact hM₁ (tag (seq N)) (htag N) N (by omega) (hM₀ N (by omega)) rfl

/-- An infinite sequence of distinct elements satisfying `p` yields `AtLeast k p` for every `k`. -/
theorem atLeast_of_infinite {α : Type} (seq : Nat → α) (hinj : ∀ m n, seq m = seq n → m = n)
    (p : α → Prop) (hinf : ∀ N : Nat, ∃ n ≥ N, p (seq n)) (k : Nat) : AtLeast k p := by
  have aux : ∀ k : Nat, ∃ ns : List Nat, ns.length = k ∧ ns.Nodup ∧ ∀ n ∈ ns, p (seq n) := by
    intro k
    induction k with
    | zero => exact ⟨[], rfl, List.nodup_nil, by simp⟩
    | succ k ih =>
      obtain ⟨ns, hlen, hnd, hp⟩ := ih
      let M := ns.foldl max 0 + 1
      have hlt : ∀ m ∈ ns, m < M := by
        have hfold : ∀ (l : List Nat) (acc : Nat), (∀ m ∈ l, m ≤ l.foldl max acc) ∧ acc ≤ l.foldl max acc := by
          intro l
          induction l with
          | nil => intro acc; exact ⟨by simp, Nat.le_refl _⟩
          | cons x as ih' =>
            intro acc
            simp only [List.foldl_cons]
            obtain ⟨h1, h2⟩ := ih' (max acc x)
            refine ⟨fun m hm => ?_, Nat.le_trans (Nat.le_max_left acc x) h2⟩
            rcases List.mem_cons.mp hm with rfl | hm
            · exact Nat.le_trans (Nat.le_max_right acc m) h2
            · exact h1 m hm
        intro m hm
        have := (hfold ns 0).1 m hm
        omega
      obtain ⟨n, hn, hpn⟩ := hinf M
      have hnotmem : n ∉ ns := fun hm => by have := hlt n hm; omega
      refine ⟨n :: ns, by simp [hlen], List.nodup_cons.mpr ⟨hnotmem, hnd⟩, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hpn
      · exact hp m hm
  obtain ⟨ns, hlen, hnd, hp⟩ := aux k
  refine ⟨ns.map seq, by simp [hlen], ?_, fun x hx => ?_⟩
  · exact hnd.map seq (fun a b hne heq => hne (hinj a b heq))
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    exact hp n hn

end Sabrina.OWL2.RealTransferFull

/-! ## 3. Syntax Collectors for a Finite Set of Axioms -/

namespace Sabrina.OWL2.RealTransferFull

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

def drEndpoints : DataRange → List Rat
  | .datatype _ | .oneOf _ => []
  | .complement r => drEndpoints r
  | .intersection a b | .union a b => drEndpoints a ++ drEndpoints b
  | .restriction _ fs => fs.filterMap fun f =>
      match decodeLiteral f.bound with
      | some (.number b) => some b
      | _ => none

def drLiterals : DataRange → List Literal
  | .datatype _ | .restriction _ _ => []
  | .complement r => drLiterals r
  | .intersection a b | .union a b => drLiterals a ++ drLiterals b
  | .oneOf ls => ls

def drDatatypes : DataRange → List IRI
  | .datatype t => [t]
  | .restriction t _ => [t]
  | .complement r => drDatatypes r
  | .intersection a b | .union a b => drDatatypes a ++ drDatatypes b
  | .oneOf _ => []

def ceEndpoints : ClassExpr → List Rat
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ | .dataValue _ _ => []
  | .complement c => ceEndpoints c
  | .intersection a b | .union a b => ceEndpoints a ++ ceEndpoints b
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
      ceEndpoints c
  | .dataSome _ t | .dataAll _ t | .dataMin _ _ t | .dataMax _ _ t | .dataExact _ _ t =>
      drEndpoints t

def ceLiterals : ClassExpr → List Literal
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ => []
  | .complement c => ceLiterals c
  | .intersection a b | .union a b => ceLiterals a ++ ceLiterals b
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
      ceLiterals c
  | .dataSome _ t | .dataAll _ t | .dataMin _ _ t | .dataMax _ _ t | .dataExact _ _ t =>
      drLiterals t
  | .dataValue _ l => [l]

def ceDatatypes : ClassExpr → List IRI
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ | .dataValue _ _ => []
  | .complement c => ceDatatypes c
  | .intersection a b | .union a b => ceDatatypes a ++ ceDatatypes b
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
      ceDatatypes c
  | .dataSome _ t | .dataAll _ t | .dataMin _ _ t | .dataMax _ _ t | .dataExact _ _ t =>
      drDatatypes t

def axEndpoints : Axiom → List Rat
  | .subClassOf a b => ceEndpoints a ++ ceEndpoints b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap ceEndpoints
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .classAssertion c _ | .hasKey c _ _ => ceEndpoints c
  | .dataPropertyRange _ t | .datatypeDefinition _ t => drEndpoints t
  | _ => []

def axLiterals : Axiom → List Literal
  | .subClassOf a b => ceLiterals a ++ ceLiterals b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap ceLiterals
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .classAssertion c _ | .hasKey c _ _ => ceLiterals c
  | .dataPropertyRange _ t | .datatypeDefinition _ t => drLiterals t
  | .dataAssertion _ _ l | .negativeDataAssertion _ _ l => [l]
  | _ => []

def axDatatypes : Axiom → List IRI
  | .subClassOf a b => ceDatatypes a ++ ceDatatypes b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap ceDatatypes
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .classAssertion c _ | .hasKey c _ _ => ceDatatypes c
  | .dataPropertyRange _ t => drDatatypes t
  | .datatypeDefinition r t => r :: drDatatypes t
  | _ => []

def axiomsEndpoints (fs : List Axiom) : List Rat := fs.flatMap axEndpoints
def axiomsLiterals (fs : List Axiom) : List Literal := fs.flatMap axLiterals
def axiomsCustomDatatypes (fs : List Axiom) : List IRI :=
  (fs.flatMap axDatatypes).filter fun t => !supportedDatatype t

/-- A `DataRange` is covered by `(qs, lits, customs)` if all its rational facet bounds are in
    `qs`, its literals are in `lits`, and its non-builtin datatypes are in `customs`. -/
def drCovered (qs : List Rat) (lits : List Literal) (customs : List IRI) (D : DataRange) : Prop :=
  (∀ b ∈ drEndpoints D, b ∈ qs) ∧
  (∀ l ∈ drLiterals D, l ∈ lits) ∧
  (∀ t ∈ drDatatypes D, ¬ supportedDatatype t = true → t ∈ customs)

def ceCovered (qs : List Rat) (lits : List Literal) (customs : List IRI) (C : ClassExpr) : Prop :=
  (∀ b ∈ ceEndpoints C, b ∈ qs) ∧
  (∀ l ∈ ceLiterals C, l ∈ lits) ∧
  (∀ t ∈ ceDatatypes C, ¬ supportedDatatype t = true → t ∈ customs)

private theorem drCovered_of_sub {qs : List Rat} {lits : List Literal} {customs : List IRI}
    {a b : DataRange} (h : drCovered qs lits customs (.intersection a b)) :
    drCovered qs lits customs a ∧ drCovered qs lits customs b := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨⟨fun x hx => h1 x (by simp [drEndpoints, hx]),
          fun x hx => h2 x (by simp [drLiterals, hx]),
          fun x hx hn => h3 x (by simp [drDatatypes, hx]) hn⟩,
         ⟨fun x hx => h1 x (by simp [drEndpoints, hx]),
          fun x hx => h2 x (by simp [drLiterals, hx]),
          fun x hx hn => h3 x (by simp [drDatatypes, hx]) hn⟩⟩

private theorem drCovered_of_union {qs : List Rat} {lits : List Literal} {customs : List IRI}
    {a b : DataRange} (h : drCovered qs lits customs (.union a b)) :
    drCovered qs lits customs a ∧ drCovered qs lits customs b := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨⟨fun x hx => h1 x (by simp [drEndpoints, hx]),
          fun x hx => h2 x (by simp [drLiterals, hx]),
          fun x hx hn => h3 x (by simp [drDatatypes, hx]) hn⟩,
         ⟨fun x hx => h1 x (by simp [drEndpoints, hx]),
          fun x hx => h2 x (by simp [drLiterals, hx]),
          fun x hx hn => h3 x (by simp [drDatatypes, hx]) hn⟩⟩

private theorem drCovered_of_comp {qs : List Rat} {lits : List Literal} {customs : List IRI}
    {a : DataRange} (h : drCovered qs lits customs (.complement a)) :
    drCovered qs lits customs a := h

private theorem ceCovered_of_inter {qs : List Rat} {lits : List Literal} {customs : List IRI}
    {a b : ClassExpr} (h : ceCovered qs lits customs (.intersection a b)) :
    ceCovered qs lits customs a ∧ ceCovered qs lits customs b := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨⟨fun x hx => h1 x (by simp [ceEndpoints, hx]),
          fun x hx => h2 x (by simp [ceLiterals, hx]),
          fun x hx hn => h3 x (by simp [ceDatatypes, hx]) hn⟩,
         ⟨fun x hx => h1 x (by simp [ceEndpoints, hx]),
          fun x hx => h2 x (by simp [ceLiterals, hx]),
          fun x hx hn => h3 x (by simp [ceDatatypes, hx]) hn⟩⟩

private theorem ceCovered_of_union {qs : List Rat} {lits : List Literal} {customs : List IRI}
    {a b : ClassExpr} (h : ceCovered qs lits customs (.union a b)) :
    ceCovered qs lits customs a ∧ ceCovered qs lits customs b := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨⟨fun x hx => h1 x (by simp [ceEndpoints, hx]),
          fun x hx => h2 x (by simp [ceLiterals, hx]),
          fun x hx hn => h3 x (by simp [ceDatatypes, hx]) hn⟩,
         ⟨fun x hx => h1 x (by simp [ceEndpoints, hx]),
          fun x hx => h2 x (by simp [ceLiterals, hx]),
          fun x hx hn => h3 x (by simp [ceDatatypes, hx]) hn⟩⟩

/-- Facet agreement between a proper irrational witness `q` and an `IrrationalCut` `c` with
    the same order signature on rational bounds. -/
theorem proxyFacet_iff {c : IrrationalCut} {q : Rat} {t : IRI} {f : Facet} {b : Value}
    (hq : isProperIrr q) (hobs : ∀ r, b = .number r → (r ≤ q ↔ c.lower r)) :
    facetSpace t f.name b (.irrational q) ↔ realFacetSpace t f.name (.inl b) (.inr c) := by
  cases b <;> try exact Iff.rfl
  case number r =>
    have hr := hobs r rfl
    simp only [facetSpace, realFacetSpace, valueSpace_irrational_iff, hq.1, true_and]
    exact and_congr ⟨And.left, fun h => ⟨h, hq.2⟩⟩ (exists_congr fun order => and_congr Iff.rfl (by
      cases order <;> simp [OrderFacet.holdsAbove, IrrationalCut.atFacet, ← Rat.not_le, hr]))

/-- A proper irrational witness has the same builtin datatype membership as an `IrrationalCut`. -/
theorem proxyValueSpace_iff {q : Rat} {c : IrrationalCut} {t : IRI} (hq : isProperIrr q) :
    valueSpace t (.irrational q) ↔ realValueSpace t (.inr c) := by
  simp [valueSpace_irrational_iff, realValueSpace, hq.1, hq.2]

/-- An improper irrational witness (e.g. integer anchor) has no builtin datatype membership
    and satisfies no facet in either `datatypeMap` or `realDatatypeMap`. -/
theorem improper_no_valueSpace {q : Rat} (h : ¬ isProperIrr q) (t : IRI) :
    ¬ valueSpace t (.irrational q) := by
  rw [valueSpace_irrational_iff]
  intro ⟨_, hdec, hden⟩
  exact h ⟨hdec, hden⟩

theorem improper_no_facetSpace {q : Rat} (h : ¬ isProperIrr q) (t f : IRI) (b : Value) :
    ¬ facetSpace t f b (.irrational q) := by
  cases b <;> simp [facetSpace]
  intro hv _ _ _
  exact improper_no_valueSpace h t hv

theorem exists_sigPreserving_toCut (qs : List Rat) :
    ∃ φ : { q : Rat // isProperIrr q } → IrrationalCut,
      (∀ q₁ q₂, φ q₁ = φ q₂ → q₁ = q₂) ∧
      ∀ q, cutSig qs (φ q) = ratSig qs q.1 := by
  classical
  let hasSeq (s : List Bool) : Prop :=
    ∃ f : Nat → IrrationalCut, (∀ m n, f m = f n → m = n) ∧ ∀ n, cutSig qs (f n) = s
  have hhas : ∀ q : { q : Rat // isProperIrr q }, hasSeq (ratSig qs q.1) :=
    fun q => cutSeq_of_rat q.1 qs
  let seqFor : (s : List Bool) → hasSeq s → (Nat → IrrationalCut) :=
    fun _ h => Classical.choose h
  let φ : { q : Rat // isProperIrr q } → IrrationalCut :=
    fun q => seqFor (ratSig qs q.1) (hhas q) (ratEncode q.1)
  have hsig : ∀ q, cutSig qs (φ q) = ratSig qs q.1 :=
    fun q => (Classical.choose_spec (hhas q)).2 (ratEncode q.1)
  refine ⟨φ, ?_, hsig⟩
  intro q₁ q₂ hEq
  have hsigEq : ratSig qs q₁.1 = ratSig qs q₂.1 := by
    rw [← hsig q₁, ← hsig q₂, hEq]
  have hfunEq : seqFor (ratSig qs q₁.1) (hhas q₁) = seqFor (ratSig qs q₂.1) (hhas q₂) :=
    congrArg (fun (s : { s : List Bool // hasSeq s }) => seqFor s.1 s.2)
      (Subtype.ext hsigEq : (⟨ratSig qs q₁.1, hhas q₁⟩ : { s // hasSeq s }) = ⟨ratSig qs q₂.1, hhas q₂⟩)
  have hEncEq : ratEncode q₁.1 = ratEncode q₂.1 := by
    have h1 : seqFor (ratSig qs q₁.1) (hhas q₁) (ratEncode q₁.1) =
        seqFor (ratSig qs q₁.1) (hhas q₁) (ratEncode q₂.1) := by
      dsimp only [φ] at hEq
      rw [← hfunEq] at hEq
      exact hEq
    exact (Classical.choose_spec (hhas q₁)).1 _ _ h1
  exact Subtype.ext (ratEncode_injective hEncEq)

/-- Universal data property predicate in an interpretation `i`. -/
def isUniversalDataProp {d : DatatypeMap} (i : Interpretation d) (p : IRI) : Prop :=
  ∀ x y, i.dataProperties p x y

/-- Forward model transfer: given any finite list of axioms `fs` and `i : Interpretation datatypeMap`,
    there exists `j : Interpretation realDatatypeMap` with the **same `Object` carrier and
    `individuals` map** such that for EVERY anonymous assignment `assign` and EVERY `ax ∈ fs`,
    `axiomHolds (j.withAnonymous assign) ax ↔ axiomHolds (i.withAnonymous assign) ax`. -/
theorem exists_real_model_equiv (fs : List Axiom) (i : Interpretation datatypeMap) :
    ∃ (j : Interpretation realDatatypeMap),
      ∃ (eObj : j.Object = i.Object),
        ∀ (assign : String → String → i.Object), ∀ ax ∈ fs,
          axiomHolds (j.withAnonymous (fun d k => eObj ▸ assign d k)) ax ↔
          axiomHolds (i.withAnonymous assign) ax := by
  classical
  let qs := axiomsEndpoints fs
  let lits := axiomsLiterals fs
  let customs := axiomsCustomDatatypes fs
  let litImgs : List i.Data := lits.map i.literalValue
  let tagOf : i.Data → List Bool := fun y => customs.map fun r => decide (i.datatypes r y)
  have htag_mem : ∀ y, tagOf y ∈ allBoolLists customs.length := by
    intro y
    have hlen : (tagOf y).length = customs.length := by simp [tagOf]
    rw [← hlen]; exact mem_allBoolLists (tagOf y)
  -- 1. Signature-preserving injection φ : ProperIrr ↪ IrrationalCut
  obtain ⟨φ, hφ_inj, hφ_sig⟩ := exists_sigPreserving_toCut qs
  -- 2. Infinite cell of improper irrational witnesses (for dummy `.inl (.irrational q)` in `realDatatypeMap`)
  let seq0 : Nat → i.Data := fun n => i.embedValue (.irrational (Rat.ofInt (n : Int)))
  have hseq0_inj : ∀ m n, seq0 m = seq0 n → m = n := by
    intro m n h
    have h1 := Value.irrational.inj (i.embedValue_injective h)
    have h2 : (m : Int) = (n : Int) := by
      have := congrArg Rat.num h1; simpa using this
    omega
  obtain ⟨τ0, _, hτ0_inf⟩ := pigeonhole_infinite seq0 hseq0_inj litImgs
    (allBoolLists customs.length) tagOf (fun n => htag_mem (seq0 n))
  let rep0 : i.Data := seq0 (Classical.choose (hτ0_inf 0))
  have hrep0_spec : rep0 ∉ litImgs ∧ tagOf rep0 = τ0 := (Classical.choose_spec (hτ0_inf 0)).2
  -- 3. For each `IrrationalCut` c, an infinite cell of proper irrational witnesses in `i` with
  --    the same `cutSig qs c`.
  have hcutCell : ∀ c : IrrationalCut,
      ∃ (seq : Nat → Rat) (τ : List Bool),
        (∀ m n, seq m = seq n → m = n) ∧
        (∀ n, isProperIrr (seq n) ∧ ratSig qs (seq n) = cutSig qs c) ∧
        (∀ N : Nat, ∃ n ≥ N, i.embedValue (.irrational (seq n)) ∉ litImgs ∧
          tagOf (i.embedValue (.irrational (seq n))) = τ) := by
    intro c
    obtain ⟨seq, hseq_inj, hseq_prop⟩ := properDecSeq_of_cut c qs
    have hemb_inj : ∀ m n, i.embedValue (.irrational (seq m)) = i.embedValue (.irrational (seq n)) → m = n :=
      fun m n h => hseq_inj m n (Value.irrational.inj (i.embedValue_injective h))
    obtain ⟨τ, _, hτ_inf⟩ := pigeonhole_infinite (fun n => i.embedValue (.irrational (seq n)))
      hemb_inj litImgs (allBoolLists customs.length) tagOf (fun n => htag_mem _)
    exact ⟨seq, τ, hseq_inj, hseq_prop, hτ_inf⟩
  let repCut : IrrationalCut → i.Data := fun c =>
    let seq := Classical.choose (hcutCell c)
    let h1 := Classical.choose_spec (hcutCell c)
    let hinf := (Classical.choose_spec h1).2.2
    i.embedValue (.irrational (seq (Classical.choose (hinf 0))))
  have hrepCut_tag : ∀ c, tagOf (repCut c) = Classical.choose (Classical.choose_spec (hcutCell c)) := by
    intro c
    exact (Classical.choose_spec ((Classical.choose_spec (Classical.choose_spec (hcutCell c))).2.2 0)).2.2
  -- 4. Build `j.Data` and `mapData : i.Data → j.Data`
  let NonProper := { y : i.Data // ∀ q, isProperIrr q → i.embedValue (.irrational q) ≠ y }
  let JData := NonProper ⊕ { q : Rat // isProperIrr q } ⊕ IrrationalCut
  let mapData : i.Data → JData := fun y =>
    if h : ∃ q, isProperIrr q ∧ i.embedValue (.irrational q) = y then
      .inr (.inr (φ ⟨Classical.choose h, (Classical.choose_spec h).1⟩))
    else
      .inl ⟨y, fun q hq he => h ⟨q, hq, he⟩⟩
  have hmapData_inj : ∀ {y₁ y₂}, mapData y₁ = mapData y₂ → y₁ = y₂ := by
    intro y₁ y₂ heq
    dsimp only [mapData] at heq
    split at heq <;> split at heq
    · rename_i h1 h2
      have hq := hφ_inj _ _ (Sum.inr.inj (Sum.inr.inj heq))
      have hq1 : Classical.choose h1 = Classical.choose h2 := congrArg Subtype.val hq
      rw [← (Classical.choose_spec h1).2, ← (Classical.choose_spec h2).2, hq1]
    · cases heq
    · cases heq
    · exact congrArg Subtype.val (Sum.inl.inj heq)
  have hmapData_proper : ∀ (q : Rat) (hq : isProperIrr q),
      mapData (i.embedValue (.irrational q)) = .inr (.inr (φ ⟨q, hq⟩)) := by
    intro q hq
    have hex : ∃ q', isProperIrr q' ∧ i.embedValue (.irrational q') = i.embedValue (.irrational q) :=
      ⟨q, hq, rfl⟩
    simp only [mapData, dif_pos hex]
    have hqeq : Classical.choose hex = q :=
      Value.irrational.inj (i.embedValue_injective (Classical.choose_spec hex).2)
    exact congrArg (fun x => Sum.inr (Sum.inr (φ x))) (Subtype.ext hqeq)
  have hmapData_nonProper : ∀ (y : i.Data) (h : ∀ q, isProperIrr q → i.embedValue (.irrational q) ≠ y),
      mapData y = .inl ⟨y, h⟩ := by
    intro y h
    have hne : ¬ ∃ q, isProperIrr q ∧ i.embedValue (.irrational q) = y := by
      rintro ⟨q, hq, he⟩; exact h q hq he
    simp only [mapData, dif_neg hne]
  -- 5. Build `j.embedValue : RealValue → JData`
  let jEmbed : RealValue → JData
    | .inr c => .inr (.inr c)
    | .inl v =>
      if h : v.isIrrationalWitness = true then
        match v, h with
        | .irrational q, _ =>
          if hq : isProperIrr q then .inr (.inl ⟨q, hq⟩)
          else .inl ⟨i.embedValue (.irrational q), fun q' hq' he =>
            hq (Value.irrational.inj (i.embedValue_injective he) ▸ hq')⟩
      else
        .inl ⟨i.embedValue v, fun q' _ he => by
          have hve := i.embedValue_injective he
          rw [← hve] at h
          exact h rfl⟩
  have hjEmbed_inj : ∀ {v w : RealValue}, jEmbed v = jEmbed w → v = w := by
    -- Helper: extract the `Value` or `IrrationalCut` cleanly from `jEmbed`.
    have hjEmbed_eq_inl : ∀ v : Value,
        (∃ (q : Rat) (hq : isProperIrr q), v = .irrational q ∧ jEmbed (.inl v) = .inr (.inl ⟨q, hq⟩)) ∨
        ∃ hnp, jEmbed (.inl v) = .inl ⟨i.embedValue v, hnp⟩ := by
      intro v
      by_cases hirr : v.isIrrationalWitness = true
      · cases v with
        | irrational q =>
          by_cases hq : isProperIrr q
          · exact .inl ⟨q, hq, rfl, by simp [jEmbed, Value.isIrrationalWitness, hq]⟩
          · exact .inr ⟨fun q' hq' he => hq (Value.irrational.inj (i.embedValue_injective he) ▸ hq'),
              by simp [jEmbed, Value.isIrrationalWitness, hq]⟩
        | _ => simp [Value.isIrrationalWitness] at hirr
      · exact .inr ⟨fun q' _ he => by
            have hve := i.embedValue_injective he; rw [← hve] at hirr; exact hirr rfl,
          by simp [jEmbed, hirr]⟩
    intro v w heq
    cases v with
    | inr c₁ =>
      cases w with
      | inr c₂ => exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj heq))
      | inl w =>
        rcases hjEmbed_eq_inl w with ⟨q, _, _, hw⟩ | ⟨_, hw⟩ <;> rw [hw] at heq <;> cases heq
    | inl v =>
      cases w with
      | inr c₂ =>
        rcases hjEmbed_eq_inl v with ⟨q, _, _, hv⟩ | ⟨_, hv⟩ <;> rw [hv] at heq <;> cases heq
      | inl w =>
        rcases hjEmbed_eq_inl v with ⟨q₁, hq₁, rfl, hv⟩ | ⟨_, hv⟩ <;>
        rcases hjEmbed_eq_inl w with ⟨q₂, hq₂, rfl, hw⟩ | ⟨_, hw⟩ <;>
        rw [hv, hw] at heq
        · have := congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj heq))
          exact congrArg (fun x => Sum.inl (Value.irrational x)) this
        · cases heq
        · cases heq
        · exact congrArg Sum.inl (i.embedValue_injective (congrArg Subtype.val (Sum.inl.inj heq)))
  have hjEmbed_ordinary : ∀ v : Value, v.isIrrationalWitness = false →
      jEmbed (.inl v) = mapData (i.embedValue v) := by
    intro v hv
    have hnp : ∀ q, isProperIrr q → i.embedValue (.irrational q) ≠ i.embedValue v := by
      intro q _ he
      have := i.embedValue_injective he
      subst this; simp [Value.isIrrationalWitness] at hv
    rw [hmapData_nonProper _ hnp]
    simp [jEmbed, hv]
  -- 6. Build `j : Interpretation realDatatypeMap`
  let jDatatypes : IRI → JData → Prop := fun r y' =>
    if r = literalDatatype then True
    else if datatypeMap.builtin r then ∃ v, realValueSpace r v ∧ jEmbed v = y'
    else if h : ∃ y, mapData y = y' then i.datatypes r (Classical.choose h)
    else match y' with
      | .inl ⟨y, _⟩ => i.datatypes r y
      | .inr (.inl _) => i.datatypes r rep0
      | .inr (.inr c) => i.datatypes r (repCut c)
  let jDataProps : IRI → i.Object → JData → Prop := fun p x y' =>
    if h : ∃ y, mapData y = y' then i.dataProperties p x (Classical.choose h)
    else isUniversalDataProp i p
  let j : Interpretation realDatatypeMap := {
    Object := i.Object
    objectNonempty := i.objectNonempty
    Data := JData
    dataNonempty := ⟨.inr (.inr (Classical.choose (IrrationalCut.exists_between (by decide : (0 : Rat) < 1))))⟩
    embedValue := jEmbed
    embedValue_injective := hjEmbed_inj
    classes := i.classes
    objectProperties := i.objectProperties
    dataProperties := jDataProps
    individuals := i.individuals
    datatypes := jDatatypes
    literalValue := fun l => mapData (i.literalValue l)
    lexicalAgreement := fun l v hl => by
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hl
      rw [i.lexicalAgreement l w hw, hjEmbed_ordinary w (decodeLiteral_not_witness hw)]
    named := i.named
    namedIndividual := i.namedIndividual
    thingExt := i.thingExt
    nothingExt := i.nothingExt
    topObjectExt := i.topObjectExt
    bottomObjectExt := i.bottomObjectExt
    topDataExt := fun x y' => by
      dsimp only [jDataProps]
      split
      · exact i.topDataExt x _
      · exact fun x₀ y₀ => i.topDataExt x₀ y₀
    bottomDataExt := fun x y' => by
      dsimp only [jDataProps]
      split
      · exact i.bottomDataExt x _
      · intro hu
        obtain ⟨x₀⟩ := i.objectNonempty
        obtain ⟨y₀⟩ := i.dataNonempty
        exact i.bottomDataExt x₀ y₀ (hu x₀ y₀)
    literalDatatypeExt := fun y' => by simp [jDatatypes]
    datatypeAgreement := fun r hr y' => by
      have hne : r ≠ literalDatatype := fun h => datatypeMap.literal_not_builtin (h ▸ hr)
      have hbi : datatypeMap.builtin r := hr
      change jDatatypes r y' ↔ _
      simp only [jDatatypes, if_neg hne, if_pos hbi]
      rfl
  }
  -- 7. Helper lemmas on `j`
  have hjDataProps_map : ∀ p x y, j.dataProperties p x (mapData y) ↔ i.dataProperties p x y := by
    intro p x y
    change jDataProps p x (mapData y) ↔ _
    have hex : ∃ y', mapData y' = mapData y := ⟨y, rfl⟩
    simp only [jDataProps, dif_pos hex]
    rw [hmapData_inj (Classical.choose_spec hex)]
  have hjDataProps_extra : ∀ p x y', (∀ y, mapData y ≠ y') →
      (j.dataProperties p x y' ↔ isUniversalDataProp i p) := by
    intro p x y' hne
    change jDataProps p x y' ↔ _
    have hnot : ¬ ∃ y, mapData y = y' := by rintro ⟨y, hy⟩; exact hne y hy
    simp only [jDataProps, dif_neg hnot]
  have hjDatatypes_map : ∀ r y, j.datatypes r (mapData y) ↔ i.datatypes r y := by
    intro r y
    change jDatatypes r (mapData y) ↔ _
    by_cases hlit : r = literalDatatype
    · subst hlit; simp [jDatatypes, i.literalDatatypeExt]
    · by_cases hbi : datatypeMap.builtin r
      · simp only [jDatatypes, if_neg hlit, if_pos hbi, i.datatypeAgreement r hbi]
        constructor
        · rintro ⟨v, hv, he⟩
          cases v with
          | inl v =>
            have hord : v.isIrrationalWitness = false := hv.1
            rw [hjEmbed_ordinary v hord] at he
            exact ⟨v, hv.2, hmapData_inj he⟩
          | inr c =>
            have hr : r = owlReal := hv
            subst hr
            -- `jEmbed (.inr c) = .inr (.inr c) = mapData y` implies y = i.embedValue (.irrational q) with isProperIrr q
            dsimp only [mapData] at he
            split at he
            · rename_i hex
              exact ⟨.irrational (Classical.choose hex),
                (valueSpace_irrational_iff _ _).mpr ⟨rfl, (Classical.choose_spec hex).1⟩,
                (Classical.choose_spec hex).2⟩
            · cases he
        · rintro ⟨v, hv, rfl⟩
          by_cases hord : v.isIrrationalWitness = false
          · exact ⟨.inl v, ⟨hord, hv⟩, hjEmbed_ordinary v hord⟩
          · cases v with
            | irrational q =>
              have hq : isProperIrr q := by
                have := (valueSpace_irrational_iff r q).mp hv
                exact ⟨this.2.1, this.2.2⟩
              have hr : r = owlReal := ((valueSpace_irrational_iff r q).mp hv).1
              rw [hmapData_proper q hq]
              exact ⟨.inr (φ ⟨q, hq⟩), hr, rfl⟩
            | _ => exact (hord rfl).elim
      · have hex : ∃ y', mapData y' = mapData y := ⟨y, rfl⟩
        simp only [jDatatypes, if_neg hlit, if_neg hbi, dif_pos hex]
        rw [hmapData_inj (Classical.choose_spec hex)]
  have hjFacet_map : ∀ t f y, (∀ r, decodeLiteral f.bound = some (.number r) → r ∈ qs) →
      (facetHolds j t f (mapData y) ↔ facetHolds i t f y) := by
    intro t f y hqs
    constructor
    · rintro ⟨b, v, hlb, hfs, he⟩
      obtain ⟨b₀, hlb₀, rfl⟩ := Option.map_eq_some_iff.mp hlb
      cases v with
      | inl v =>
        have hord : v.isIrrationalWitness = false := hfs.1
        change jEmbed (.inl v) = mapData y at he
        rw [hjEmbed_ordinary v hord] at he
        exact ⟨b₀, v, hlb₀, hfs.2, hmapData_inj he⟩
      | inr c =>
        change jEmbed (.inr c) = mapData y at he
        dsimp only [jEmbed, mapData] at he
        split at he
        · rename_i hex
          have hceq : c = φ ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩ :=
            Sum.inr.inj (Sum.inr.inj he)
          subst hceq
          have hobs : ∀ r, b₀ = .number r → (r ≤ Classical.choose hex ↔ (φ ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩).lower r) := by
            intro r hr
            have hr_mem : r ∈ qs := hqs r (hr ▸ hlb₀)
            exact ratSig_eq_cutSig_iff.mp (hφ_sig ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩).symm r hr_mem
          exact ⟨b₀, .irrational (Classical.choose hex), hlb₀,
            (proxyFacet_iff (Classical.choose_spec hex).1 hobs).mpr hfs,
            (Classical.choose_spec hex).2⟩
        · cases he
    · rintro ⟨b₀, v, hlb₀, hfs, rfl⟩
      by_cases hord : v.isIrrationalWitness = false
      · exact ⟨.inl b₀, .inl v, realDatatypeMap_lexical _ _ hlb₀, ⟨hord, hfs⟩,
          hjEmbed_ordinary v hord⟩
      · cases v with
        | irrational q =>
          by_cases hq : isProperIrr q
          · rw [hmapData_proper q hq]
            have hobs : ∀ r, b₀ = .number r → (r ≤ q ↔ (φ ⟨q, hq⟩).lower r) := by
              intro r hr
              have hr_mem : r ∈ qs := hqs r (hr ▸ hlb₀)
              exact ratSig_eq_cutSig_iff.mp (hφ_sig ⟨q, hq⟩).symm r hr_mem
            exact ⟨.inl b₀, .inr (φ ⟨q, hq⟩), realDatatypeMap_lexical _ _ hlb₀,
              (proxyFacet_iff hq hobs).mp hfs, rfl⟩
          · exact (improper_no_facetSpace hq t f.name b₀ hfs).elim
        | _ => exact (hord rfl).elim
  have hjDataHolds_map : ∀ D, drCovered qs lits customs D → ∀ y,
      dataHolds j (mapData y) D ↔ dataHolds i y D := by
    intro D hcov
    induction D with
    | datatype r => intro y; exact hjDatatypes_map r y
    | complement a ih =>
      intro y; exact not_congr (ih (drCovered_of_comp hcov) y)
    | intersection a b iha ihb =>
      intro y; obtain ⟨ha, hb⟩ := drCovered_of_sub hcov
      exact and_congr (iha ha y) (ihb hb y)
    | union a b iha ihb =>
      intro y; obtain ⟨ha, hb⟩ := drCovered_of_union hcov
      exact or_congr (iha ha y) (ihb hb y)
    | oneOf ls =>
      intro y
      simp only [dataHolds]
      exact exists_congr fun l => and_congr Iff.rfl
        ⟨fun h => hmapData_inj h, fun h => congrArg mapData h⟩
    | restriction t fs' =>
      intro y
      simp only [dataHolds]
      refine and_congr (hjDatatypes_map t y) (forall_congr' fun f => imp_congr_right fun hf => ?_)
      apply hjFacet_map t f y
      intro r hr
      exact hcov.1 r (List.mem_filterMap.mpr ⟨f, hf, by simp [hr]⟩)
  -- 8. Every extra element `y'` (not in range of `mapData`) matches an infinite sequence in `i`.
  have hjExtra_inf : ∀ y' : JData, (∀ y, mapData y ≠ y') →
      ∃ (seq : Nat → i.Data), (∀ m n, seq m = seq n → m = n) ∧
        ∀ N : Nat, ∃ n ≥ N, ∀ D, drCovered qs lits customs D →
          (dataHolds j y' D ↔ dataHolds i (seq n) D) := by
    intro y' hne
    have htag_eq : ∀ {y₁ y₂ : i.Data}, tagOf y₁ = tagOf y₂ →
        ∀ r ∈ customs, i.datatypes r y₁ ↔ i.datatypes r y₂ := by
      intro y₁ y₂ hEq r hr
      have haux : ∀ (cs : List IRI), cs.map (fun r => decide (i.datatypes r y₁)) =
          cs.map (fun r => decide (i.datatypes r y₂)) → ∀ r ∈ cs, i.datatypes r y₁ ↔ i.datatypes r y₂ := by
        intro cs
        induction cs with
        | nil => simp
        | cons a as ih =>
          intro hm r' hr'
          simp only [List.map_cons, List.cons.injEq] at hm
          rcases List.mem_cons.mp hr' with rfl | hr'
          · by_cases h1 : i.datatypes r' y₁ <;> by_cases h2 : i.datatypes r' y₂ <;> simp [h1, h2] at hm ⊢
          · exact ih hm.2 r' hr'
      exact haux customs hEq r hr
    cases y' with
    | inl y =>
      exact (hne y.1 (hmapData_nonProper y.1 y.2)).elim
    | inr y' =>
      cases y' with
      | inl q =>
        -- Dummy `.inl (.irrational q)` witness: matches the infinite `seq0` cell `τ0`.
        refine ⟨seq0, hseq0_inj, fun N => ?_⟩
        obtain ⟨n, hn, hnotlit, htag⟩ := hτ0_inf N
        refine ⟨n, hn, fun D hcov => ?_⟩
        induction D with
        | datatype r =>
          change jDatatypes r (.inr (.inl q)) ↔ i.datatypes r (seq0 n)
          by_cases hlit : r = literalDatatype
          · subst hlit; simp [jDatatypes, i.literalDatatypeExt]
          · by_cases hbi : datatypeMap.builtin r
            · simp only [jDatatypes, if_neg hlit, if_pos hbi, i.datatypeAgreement r hbi]
              constructor
              · rintro ⟨v, hv, he⟩
                cases v with
                | inr c => change jEmbed (.inr c) = _ at he; simp [jEmbed] at he; cases he
                | inl v =>
                  have hord : v.isIrrationalWitness = false := hv.1
                  change jEmbed (.inl v) = _ at he
                  simp [jEmbed, hord] at he
              · rintro ⟨v, hv, he⟩
                have hve := i.embedValue_injective he
                subst hve
                have hnotp : ¬ isProperIrr (Rat.ofInt (n : Int)) := by
                  intro ⟨_, hden⟩; exact hden rfl
                exact (improper_no_valueSpace hnotp r hv).elim
            · have hnotmap : ¬ ∃ y, mapData y = (.inr (.inl q) : JData) := by
                rintro ⟨y, hy⟩; exact hne y hy
              simp only [jDatatypes, if_neg hlit, if_neg hbi, dif_neg hnotmap]
              have hrmem : r ∈ customs := hcov.2.2 r (by simp [drDatatypes]) hbi
              exact htag_eq (hrep0_spec.2.trans htag.symm) r hrmem
        | complement a ih => exact not_congr (ih (drCovered_of_comp hcov))
        | intersection a b iha ihb =>
          obtain ⟨ha, hb⟩ := drCovered_of_sub hcov
          exact and_congr (iha ha) (ihb hb)
        | union a b iha ihb =>
          obtain ⟨ha, hb⟩ := drCovered_of_union hcov
          exact or_congr (iha ha) (ihb hb)
        | oneOf ls =>
          simp only [dataHolds]
          constructor
          · rintro ⟨l, _, he⟩; exact (hne (i.literalValue l) he).elim
          · rintro ⟨l, hl, he⟩
            have hmem : l ∈ lits := hcov.2.1 l hl
            exact (hnotlit (he ▸ List.mem_map_of_mem hmem)).elim
        | restriction t fs' =>
          simp only [dataHolds]
          have ht : j.datatypes t (.inr (.inl q)) ↔ i.datatypes t (seq0 n) := by
            -- Reuse datatype case:
            change jDatatypes t (.inr (.inl q)) ↔ i.datatypes t (seq0 n)
            by_cases hlit : t = literalDatatype
            · subst hlit; simp [jDatatypes, i.literalDatatypeExt]
            · by_cases hbi : datatypeMap.builtin t
              · simp only [jDatatypes, if_neg hlit, if_pos hbi, i.datatypeAgreement t hbi]
                constructor
                · rintro ⟨v, hv, he⟩
                  cases v with
                  | inr c => dsimp only [jEmbed] at he; cases he
                  | inl v =>
                    cases v with
                    | irrational q' => simp [realValueSpace, Value.isIrrationalWitness] at hv
                    | _ => dsimp only [jEmbed] at he; cases he
                · rintro ⟨v, hv, he⟩
                  have hve := i.embedValue_injective he; subst hve
                  exact (improper_no_valueSpace (fun ⟨_, hden⟩ => hden rfl) t hv).elim
              · have hnotmap : ¬ ∃ y, mapData y = (.inr (.inl q) : JData) := by
                  rintro ⟨y, hy⟩; exact hne y hy
                simp only [jDatatypes, if_neg hlit, if_neg hbi, dif_neg hnotmap]
                exact htag_eq (hrep0_spec.2.trans htag.symm) t (hcov.2.2 t (by simp [drDatatypes]) hbi)
          refine and_congr ht (forall_congr' fun f => imp_congr_right fun _ => ?_)
          constructor
          · rintro ⟨b, v, hlb, hfs, he⟩
            obtain ⟨b₀, _, rfl⟩ := Option.map_eq_some_iff.mp hlb
            cases v with
            | inr c => change jEmbed (.inr c) = _ at he; simp [jEmbed] at he; cases he
            | inl v =>
              have hord : v.isIrrationalWitness = false := hfs.1
              change jEmbed (.inl v) = _ at he
              simp [jEmbed, hord] at he
          · rintro ⟨b₀, v, _, hfs, he⟩
            have hve := i.embedValue_injective he; subst hve
            exact (improper_no_facetSpace (fun ⟨_, hden⟩ => hden rfl) t f.name b₀ hfs).elim
      | inr c =>
        -- Extra `IrrationalCut` c: matches the infinite cell `hcutCell c`.
        let seqRat := Classical.choose (hcutCell c)
        have h1 := Classical.choose_spec (hcutCell c)
        let τc := Classical.choose h1
        have hspec := Classical.choose_spec h1
        have hseq_inj : ∀ m n, i.embedValue (.irrational (seqRat m)) = i.embedValue (.irrational (seqRat n)) → m = n :=
          fun m n h => hspec.1 m n (Value.irrational.inj (i.embedValue_injective h))
        refine ⟨fun n => i.embedValue (.irrational (seqRat n)), hseq_inj, fun N => ?_⟩
        obtain ⟨n, hn, hnotlit, htag⟩ := hspec.2.2 N
        obtain ⟨hprop_n, hsig_n⟩ := hspec.2.1 n
        refine ⟨n, hn, fun D hcov => ?_⟩
        have hdt : ∀ r, (¬ datatypeMap.builtin r → r ∈ customs) →
            (j.datatypes r (.inr (.inr c)) ↔ i.datatypes r (i.embedValue (.irrational (seqRat n)))) := by
          intro r hr
          change jDatatypes r (.inr (.inr c)) ↔ _
          by_cases hlit : r = literalDatatype
          · subst hlit; simp [jDatatypes, i.literalDatatypeExt]
          · by_cases hbi : datatypeMap.builtin r
            · simp only [jDatatypes, if_neg hlit, if_pos hbi, i.datatypeAgreement r hbi]
              constructor
              · rintro ⟨v, hv, he⟩
                cases v with
                | inr c' =>
                  have hc : c' = c := Sum.inr.inj (Sum.inr.inj he)
                  subst hc
                  exact ⟨.irrational (seqRat n), (proxyValueSpace_iff hprop_n).mpr hv, rfl⟩
                | inl v =>
                  have hord : v.isIrrationalWitness = false := hv.1
                  change jEmbed (.inl v) = _ at he
                  simp [jEmbed, hord] at he
              · rintro ⟨v, hv, he⟩
                have hve := i.embedValue_injective he; subst hve
                exact ⟨.inr c, (proxyValueSpace_iff hprop_n).mp hv, rfl⟩
            · have hnotmap : ¬ ∃ y, mapData y = (.inr (.inr c) : JData) := by
                rintro ⟨y, hy⟩; exact hne y hy
              simp only [jDatatypes, if_neg hlit, if_neg hbi, dif_neg hnotmap]
              exact htag_eq ((hrepCut_tag c).trans htag.symm) r (hr hbi)
        induction D with
        | datatype r => exact hdt r (fun hbi => hcov.2.2 r (by simp [drDatatypes]) hbi)
        | complement a ih => exact not_congr (ih (drCovered_of_comp hcov))
        | intersection a b iha ihb =>
          obtain ⟨ha, hb⟩ := drCovered_of_sub hcov
          exact and_congr (iha ha) (ihb hb)
        | union a b iha ihb =>
          obtain ⟨ha, hb⟩ := drCovered_of_union hcov
          exact or_congr (iha ha) (ihb hb)
        | oneOf ls =>
          simp only [dataHolds]
          constructor
          · rintro ⟨l, _, he⟩; exact (hne (i.literalValue l) he).elim
          · rintro ⟨l, hl, he⟩
            exact (hnotlit (he ▸ List.mem_map_of_mem (hcov.2.1 l hl))).elim
        | restriction t fs' =>
          simp only [dataHolds]
          refine and_congr (hdt t (fun hbi => hcov.2.2 t (by simp [drDatatypes]) hbi))
            (forall_congr' fun f => imp_congr_right fun hf => ?_)
          have hobs : ∀ r, decodeLiteral f.bound = some (.number r) → (r ≤ seqRat n ↔ c.lower r) := by
            intro r hr
            have hr_mem : r ∈ qs := hcov.1 r (List.mem_filterMap.mpr ⟨f, hf, by simp [hr]⟩)
            exact ratSig_eq_cutSig_iff.mp hsig_n r hr_mem
          constructor
          · rintro ⟨b, v, hlb, hfs, he⟩
            obtain ⟨b₀, hlb₀, rfl⟩ := Option.map_eq_some_iff.mp hlb
            cases v with
            | inr c' =>
              have hc : c' = c := Sum.inr.inj (Sum.inr.inj he); subst hc
              exact ⟨b₀, .irrational (seqRat n), hlb₀,
                (proxyFacet_iff hprop_n (fun r hr => hobs r (hr ▸ hlb₀))).mpr hfs, rfl⟩
            | inl v =>
              have hord : v.isIrrationalWitness = false := hfs.1
              change jEmbed (.inl v) = _ at he
              simp [jEmbed, hord] at he
          · rintro ⟨b₀, v, hlb₀, hfs, he⟩
            have hve := i.embedValue_injective he; subst hve
            exact ⟨.inl b₀, .inr c, realDatatypeMap_lexical _ _ hlb₀,
              (proxyFacet_iff hprop_n (fun r hr => hobs r (hr ▸ hlb₀))).mp hfs, rfl⟩
  -- 9. From `hjDataHolds_map` and `hjExtra_inf`, prove `AtLeast`, `∃`, `∀` preservation on data!
  have hjDataAtLeast : ∀ p x D, drCovered qs lits customs D → ∀ k,
      AtLeast k (fun y' => j.dataProperties p x y' ∧ dataHolds j y' D) ↔
      AtLeast k (fun y => i.dataProperties p x y ∧ dataHolds i y D) := by
    intro p x D hcov k
    constructor
    · rintro ⟨ys, hlen, hnd, hpy⟩
      by_cases hex : ∃ y' ∈ ys, ∀ y, mapData y ≠ y'
      · -- Some y' ∈ ys is an extra element, so `isUniversalDataProp i p` holds and D holds on
        -- an infinite sequence in `i`!
        obtain ⟨y', hy'm, hnotm⟩ := hex
        have hp' := (hpy y' hy'm).1; have hd' := (hpy y' hy'm).2
        have huniv : isUniversalDataProp i p := (hjDataProps_extra p x y' hnotm).mp hp'
        obtain ⟨seq, hseq_inj, hinf⟩ := hjExtra_inf y' hnotm
        exact atLeast_of_infinite seq hseq_inj (fun y => i.dataProperties p x y ∧ dataHolds i y D)
          (fun N => by
            obtain ⟨n, hn, hiff⟩ := hinf N
            exact ⟨n, hn, huniv x (seq n), (hiff D hcov).mp hd'⟩) k
      · -- Every y' ∈ ys is in the image of `mapData`, so pull back via `mapData`.
        have hsurj : ∀ y' ∈ ys, ∃ y, mapData y = y' := by
          intro y' hy'
          apply Classical.byContradiction
          intro hno
          exact hex ⟨y', hy', fun y he => hno ⟨y, he⟩⟩
        have hpull : ∀ l : List JData, (∀ y' ∈ l, ∃ y, mapData y = y') →
            ∃ l₀ : List i.Data, l₀.map mapData = l := by
          intro l; induction l with
          | nil => intro _; exact ⟨[], rfl⟩
          | cons a as ih =>
            intro h
            obtain ⟨y, hy⟩ := h a (List.mem_cons_self ..)
            obtain ⟨as₀, has₀⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
            exact ⟨y :: as₀, by simp [hy, has₀]⟩
        obtain ⟨ys₀, hys₀⟩ := hpull ys hsurj
        refine ⟨ys₀, by rw [← hlen, ← hys₀, List.length_map], ?_, fun y hy => ?_⟩
        · rw [← hys₀] at hnd
          have hnodup_map : ∀ (l : List i.Data), (l.map mapData).Nodup → l.Nodup := by
            intro l; induction l with
            | nil => intro _; exact List.nodup_nil
            | cons a as ih =>
              intro h
              obtain ⟨hnm, hnd'⟩ := List.nodup_cons.mp h
              exact List.nodup_cons.mpr ⟨fun hm => hnm (List.mem_map_of_mem hm), ih hnd'⟩
          exact hnodup_map ys₀ hnd
        · have hm : mapData y ∈ ys := hys₀ ▸ List.mem_map_of_mem hy
          have ⟨hp', hd'⟩ := hpy (mapData y) hm
          exact ⟨(hjDataProps_map p x y).mp hp', (hjDataHolds_map D hcov y).mp hd'⟩
    · rintro ⟨ys, hlen, hnd, hpy⟩
      refine ⟨ys.map mapData, by simp [hlen],
        hnd.map mapData (fun a b hne heq => hne (hmapData_inj heq)), fun y' hy' => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
      exact ⟨(hjDataProps_map p x y).mpr (hpy y hy).1, (hjDataHolds_map D hcov y).mpr (hpy y hy).2⟩
  have hjDataAll : ∀ p x D, drCovered qs lits customs D →
      ((∀ y', j.dataProperties p x y' → dataHolds j y' D) ↔
       (∀ y, i.dataProperties p x y → dataHolds i y D)) := by
    intro p x D hcov
    constructor
    · intro h y hp
      exact (hjDataHolds_map D hcov y).mp (h (mapData y) ((hjDataProps_map p x y).mpr hp))
    · intro h y' hp'
      by_cases hm : ∃ y, mapData y = y'
      · obtain ⟨y, rfl⟩ := hm
        exact (hjDataHolds_map D hcov y).mpr (h y ((hjDataProps_map p x y).mp hp'))
      · have hnotm : ∀ y, mapData y ≠ y' := fun y he => hm ⟨y, he⟩
        have huniv : isUniversalDataProp i p := (hjDataProps_extra p x y' hnotm).mp hp'
        obtain ⟨seq, _, hinf⟩ := hjExtra_inf y' hnotm
        obtain ⟨n, _, hiff⟩ := hinf 0
        exact (hiff D hcov).mpr (h (seq n) (huniv x (seq n)))
  have hjDataSome : ∀ p x D, drCovered qs lits customs D →
      ((∃ y', j.dataProperties p x y' ∧ dataHolds j y' D) ↔
       (∃ y, i.dataProperties p x y ∧ dataHolds i y D)) := by
    intro p x D hcov
    constructor
    · rintro ⟨y', hp', hd'⟩
      by_cases hm : ∃ y, mapData y = y'
      · obtain ⟨y, rfl⟩ := hm
        exact ⟨y, (hjDataProps_map p x y).mp hp', (hjDataHolds_map D hcov y).mp hd'⟩
      · have hnotm : ∀ y, mapData y ≠ y' := fun y he => hm ⟨y, he⟩
        have huniv : isUniversalDataProp i p := (hjDataProps_extra p x y' hnotm).mp hp'
        obtain ⟨seq, _, hinf⟩ := hjExtra_inf y' hnotm
        obtain ⟨n, _, hiff⟩ := hinf 0
        exact ⟨seq n, huniv x (seq n), (hiff D hcov).mp hd'⟩
    · rintro ⟨y, hp, hd⟩
      exact ⟨mapData y, (hjDataProps_map p x y).mpr hp, (hjDataHolds_map D hcov y).mpr hd⟩
  -- 10. Now prove `classHolds` and `axiomHolds` for any anonymous assignment `assign`!
  refine ⟨j, rfl, fun assign ax hax => ?_⟩
  let jA := j.withAnonymous assign
  let iA := i.withAnonymous assign
  have hdh_jA : ∀ y' D, dataHolds jA y' D ↔ dataHolds j y' D := by
    intro y' D; induction D with
    | datatype _ | oneOf _ | restriction _ _ => exact Iff.rfl
    | complement _ ih => exact not_congr ih
    | intersection _ _ iha ihb => exact and_congr iha ihb
    | union _ _ iha ihb => exact or_congr iha ihb
  have hdh_iA : ∀ y D, dataHolds iA y D ↔ dataHolds i y D := by
    intro y D; induction D with
    | datatype _ | oneOf _ | restriction _ _ => exact Iff.rfl
    | complement _ ih => exact not_congr ih
    | intersection _ _ iha ihb => exact and_congr iha ihb
    | union _ _ iha ihb => exact or_congr iha ihb
  have hjDataAtLeastA : ∀ p x D, drCovered qs lits customs D → ∀ k,
      (AtLeast k (fun y' => jA.dataProperties p x y' ∧ dataHolds jA y' D) ↔
       AtLeast k (fun y => iA.dataProperties p x y ∧ dataHolds iA y D)) := by
    intro p x D hcov k
    have h1 : (fun y' => jA.dataProperties p x y' ∧ dataHolds jA y' D) =
        (fun y' => j.dataProperties p x y' ∧ dataHolds j y' D) := by
      funext y'; exact propext (and_congr Iff.rfl (hdh_jA y' D))
    have h2 : (fun y => iA.dataProperties p x y ∧ dataHolds iA y D) =
        (fun y => i.dataProperties p x y ∧ dataHolds i y D) := by
      funext y; exact propext (and_congr Iff.rfl (hdh_iA y D))
    rw [h1, h2]; exact hjDataAtLeast p x D hcov k
  have hjDataAllA : ∀ p x D, drCovered qs lits customs D →
      ((∀ y', jA.dataProperties p x y' → dataHolds jA y' D) ↔
       (∀ y, iA.dataProperties p x y → dataHolds iA y D)) := by
    intro p x D hcov
    refine (forall_congr' fun y' => imp_congr_right fun _ => hdh_jA y' D).trans ?_
    exact (hjDataAll p x D hcov).trans (forall_congr' fun y => imp_congr_right fun _ => (hdh_iA y D).symm)
  have hjDataSomeA : ∀ p x D, drCovered qs lits customs D →
      ((∃ y', jA.dataProperties p x y' ∧ dataHolds jA y' D) ↔
       (∃ y, iA.dataProperties p x y ∧ dataHolds iA y D)) := by
    intro p x D hcov
    refine (exists_congr fun y' => and_congr Iff.rfl (hdh_jA y' D)).trans ?_
    exact (hjDataSome p x D hcov).trans (exists_congr fun y => and_congr Iff.rfl (hdh_iA y D).symm)
  have hjClass : ∀ C, ceCovered qs lits customs C → ∀ x : i.Object,
      classHolds jA x C ↔ classHolds iA x C := by
    intro C hcov
    induction C with
    | named c => intro x; exact Iff.rfl
    | complement a ih => intro x; exact not_congr (ih hcov x)
    | intersection a b iha ihb =>
      intro x; obtain ⟨ha, hb⟩ := ceCovered_of_inter hcov
      exact and_congr (iha ha x) (ihb hb x)
    | union a b iha ihb =>
      intro x; obtain ⟨ha, hb⟩ := ceCovered_of_union hcov
      exact or_congr (iha ha x) (ihb hb x)
    | oneOf inds => intro x; exact Iff.rfl
    | objectSome r a ih =>
      intro x; exact exists_congr fun y => and_congr Iff.rfl (ih hcov y)
    | objectAll r a ih =>
      intro x; exact forall_congr' fun y => imp_congr_right fun _ => ih hcov y
    | objectValue r a => intro x; exact Iff.rfl
    | objectSelf r => intro x; exact Iff.rfl
    | objectMin n r a ih =>
      intro x
      exact exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
        (forall_congr' fun y => imp_congr_right fun _ => and_congr Iff.rfl (ih hcov y)))
    | objectMax n r a ih =>
      intro x
      exact not_congr (exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
        (forall_congr' fun y => imp_congr_right fun _ => and_congr Iff.rfl (ih hcov y))))
    | objectExact n r a ih =>
      intro x
      refine and_congr
        (exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
          (forall_congr' fun y => imp_congr_right fun _ => and_congr Iff.rfl (ih hcov y))))
        (not_congr (exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
          (forall_congr' fun y => imp_congr_right fun _ => and_congr Iff.rfl (ih hcov y)))))
    | dataSome r t => intro x; exact hjDataSomeA r x t hcov
    | dataAll r t => intro x; exact hjDataAllA r x t hcov
    | dataValue r l => intro x; exact hjDataProps_map r x (i.literalValue l)
    | dataMin n r t => intro x; exact hjDataAtLeastA r x t hcov n
    | dataMax n r t => intro x; exact not_congr (hjDataAtLeastA r x t hcov (n + 1))
    | dataExact n r t =>
      intro x; exact and_congr (hjDataAtLeastA r x t hcov n) (not_congr (hjDataAtLeastA r x t hcov (n + 1)))
  -- Helper to extract coverage for subexpressions of `ax ∈ fs`.
  have hax_ep : ∀ b ∈ axEndpoints ax, b ∈ qs := fun b hb => List.mem_flatMap.mpr ⟨ax, hax, hb⟩
  have hax_lit : ∀ l ∈ axLiterals ax, l ∈ lits := fun l hl => List.mem_flatMap.mpr ⟨ax, hax, hl⟩
  have hax_dt : ∀ t ∈ axDatatypes ax, ¬ supportedDatatype t = true → t ∈ customs := by
    intro t ht hns
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨ax, hax, ht⟩, by simp [hns]⟩
  cases ax with
  | subClassOf a b =>
    have ha : ceCovered qs lits customs a :=
      ⟨fun x hx => hax_ep x (by simp [axEndpoints, hx]),
       fun x hx => hax_lit x (by simp [axLiterals, hx]),
       fun x hx hn => hax_dt x (by simp [axDatatypes, hx]) hn⟩
    have hb : ceCovered qs lits customs b :=
      ⟨fun x hx => hax_ep x (by simp [axEndpoints, hx]),
       fun x hx => hax_lit x (by simp [axLiterals, hx]),
       fun x hx hn => hax_dt x (by simp [axDatatypes, hx]) hn⟩
    exact forall_congr' fun x => imp_congr (hjClass a ha x) (hjClass b hb x)
  | equivalentClasses cs =>
    have hc : ∀ c ∈ cs, ceCovered qs lits customs c := fun c hcm =>
      ⟨fun x hx => hax_ep x (List.mem_flatMap.mpr ⟨c, hcm, hx⟩),
       fun x hx => hax_lit x (List.mem_flatMap.mpr ⟨c, hcm, hx⟩),
       fun x hx hn => hax_dt x (List.mem_flatMap.mpr ⟨c, hcm, hx⟩) hn⟩
    exact forall_congr' fun a => imp_congr_right fun ha =>
      forall_congr' fun b => imp_congr_right fun hb =>
      forall_congr' fun x => iff_congr (hjClass a (hc a ha) x) (hjClass b (hc b hb) x)
  | disjointClasses cs =>
    have hc : ∀ c ∈ cs, ceCovered qs lits customs c := fun c hcm =>
      ⟨fun x hx => hax_ep x (List.mem_flatMap.mpr ⟨c, hcm, hx⟩),
       fun x hx => hax_lit x (List.mem_flatMap.mpr ⟨c, hcm, hx⟩),
       fun x hx hn => hax_dt x (List.mem_flatMap.mpr ⟨c, hcm, hx⟩) hn⟩
    have hpw : ∀ (l : List ClassExpr), (∀ c ∈ l, ceCovered qs lits customs c) →
        ((l.Pairwise fun a b => ∀ x, ¬ (classHolds jA x a ∧ classHolds jA x b)) ↔
         (l.Pairwise fun a b => ∀ x, ¬ (classHolds iA x a ∧ classHolds iA x b))) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hl
        simp only [List.pairwise_cons]
        refine and_congr (forall_congr' fun b => imp_congr_right fun hb =>
          forall_congr' fun x => not_congr (and_congr
            (hjClass a (hl a (List.mem_cons_self ..)) x)
            (hjClass b (hl b (List.mem_cons_of_mem _ hb)) x)))
          (ih fun c hcm => hl c (List.mem_cons_of_mem _ hcm))
    exact hpw cs hc
  | disjointUnion h cs =>
    have hc : ∀ c ∈ cs, ceCovered qs lits customs c := fun c hcm =>
      ⟨fun x hx => hax_ep x (List.mem_flatMap.mpr ⟨c, hcm, hx⟩),
       fun x hx => hax_lit x (List.mem_flatMap.mpr ⟨c, hcm, hx⟩),
       fun x hx hn => hax_dt x (List.mem_flatMap.mpr ⟨c, hcm, hx⟩) hn⟩
    have hpw : ∀ (l : List ClassExpr), (∀ c ∈ l, ceCovered qs lits customs c) →
        ((l.Pairwise fun a b => ∀ x, ¬ (classHolds jA x a ∧ classHolds jA x b)) ↔
         (l.Pairwise fun a b => ∀ x, ¬ (classHolds iA x a ∧ classHolds iA x b))) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hl
        simp only [List.pairwise_cons]
        refine and_congr (forall_congr' fun b => imp_congr_right fun hb =>
          forall_congr' fun x => not_congr (and_congr
            (hjClass a (hl a (List.mem_cons_self ..)) x)
            (hjClass b (hl b (List.mem_cons_of_mem _ hb)) x)))
          (ih fun c hcm => hl c (List.mem_cons_of_mem _ hcm))
    refine and_congr (forall_congr' fun x => iff_congr Iff.rfl ?_) (hpw cs hc)
    constructor
    · rintro ⟨c, hcm, hch⟩; exact ⟨c, hcm, (hjClass c (hc c hcm) x).mp hch⟩
    · rintro ⟨c, hcm, hch⟩; exact ⟨c, hcm, (hjClass c (hc c hcm) x).mpr hch⟩
  | subObjectPropertyChain rs s =>
    have hrp : ∀ l x y, rolePath jA l x y ↔ rolePath iA l x y := by
      intro l; induction l with
      | nil => intro _ _; exact Iff.rfl
      | cons r rest ih =>
        intro x y
        exact exists_congr fun z => and_congr Iff.rfl (ih z y)
    exact forall_congr' fun x => forall_congr' fun y => imp_congr (hrp rs x y) Iff.rfl
  | subObjectProperty _ _ | equivalentObjectProperties _
  | disjointObjectProperties _ | inverseObjectProperties _ _ | functionalObjectProperty _
  | inverseFunctionalObjectProperty _ | reflexiveObjectProperty _ | irreflexiveObjectProperty _
  | symmetricObjectProperty _ | asymmetricObjectProperty _ | transitiveObjectProperty _
  | sameIndividuals _ | differentIndividuals _ | objectAssertion _ _ _
  | negativeObjectAssertion _ _ _ => exact Iff.rfl
  | objectPropertyDomain _ c =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
      hjClass c ⟨hax_ep, hax_lit, hax_dt⟩ x
  | objectPropertyRange _ c =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
      hjClass c ⟨hax_ep, hax_lit, hax_dt⟩ y
  | subDataProperty r s =>
    constructor
    · intro h x y hr
      exact (hjDataProps_map s x y).mp (h x (mapData y) ((hjDataProps_map r x y).mpr hr))
    · intro h x y' hr'
      by_cases hm : ∃ y, mapData y = y'
      · obtain ⟨y, rfl⟩ := hm
        exact (hjDataProps_map s x y).mpr (h x y ((hjDataProps_map r x y).mp hr'))
      · have hnotm : ∀ y, mapData y ≠ y' := fun y he => hm ⟨y, he⟩
        have huniv : isUniversalDataProp i r := (hjDataProps_extra r x y' hnotm).mp hr'
        exact (hjDataProps_extra s x y' hnotm).mpr fun x₀ y₀ => h x₀ y₀ (huniv x₀ y₀)
  | equivalentDataProperties rs =>
    have hsub : ∀ r s, (∀ x y', jA.dataProperties r x y' → jA.dataProperties s x y') ↔
        (∀ x y, iA.dataProperties r x y → iA.dataProperties s x y) := by
      intro r s
      constructor
      · intro h x y hr
        exact (hjDataProps_map s x y).mp (h x (mapData y) ((hjDataProps_map r x y).mpr hr))
      · intro h x y' hr'
        by_cases hm : ∃ y, mapData y = y'
        · obtain ⟨y, rfl⟩ := hm
          exact (hjDataProps_map s x y).mpr (h x y ((hjDataProps_map r x y).mp hr'))
        · have hnotm : ∀ y, mapData y ≠ y' := fun y he => hm ⟨y, he⟩
          have huniv : isUniversalDataProp i r := (hjDataProps_extra r x y' hnotm).mp hr'
          exact (hjDataProps_extra s x y' hnotm).mpr fun x₀ y₀ => h x₀ y₀ (huniv x₀ y₀)
    refine forall_congr' fun r => imp_congr_right fun _ =>
      forall_congr' fun s => imp_congr_right fun _ => ?_
    constructor
    · intro h x y
      exact ⟨fun hr => ((hsub r s).mp fun x' y' h' => (h x' y').mp h') x y hr,
             fun hs => ((hsub s r).mp fun x' y' h' => (h x' y').mpr h') x y hs⟩
    · intro h x y'
      exact ⟨fun hr => ((hsub r s).mpr fun x' y' h' => (h x' y').mp h') x y' hr,
             fun hs => ((hsub s r).mpr fun x' y' h' => (h x' y').mpr h') x y' hs⟩
  | disjointDataProperties rs =>
    have hdisj : ∀ r s, (∀ x y', ¬ (jA.dataProperties r x y' ∧ jA.dataProperties s x y')) ↔
        (∀ x y, ¬ (iA.dataProperties r x y ∧ iA.dataProperties s x y)) := by
      intro r s
      constructor
      · rintro h x y ⟨hr, hs⟩
        exact h x (mapData y) ⟨(hjDataProps_map r x y).mpr hr, (hjDataProps_map s x y).mpr hs⟩
      · rintro h x y' ⟨hr', hs'⟩
        by_cases hm : ∃ y, mapData y = y'
        · obtain ⟨y, rfl⟩ := hm
          exact h x y ⟨(hjDataProps_map r x y).mp hr', (hjDataProps_map s x y).mp hs'⟩
        · have hnotm : ∀ y, mapData y ≠ y' := fun y he => hm ⟨y, he⟩
          have hur : isUniversalDataProp i r := (hjDataProps_extra r x y' hnotm).mp hr'
          have hus : isUniversalDataProp i s := (hjDataProps_extra s x y' hnotm).mp hs'
          obtain ⟨x₀⟩ := i.objectNonempty
          obtain ⟨y₀⟩ := i.dataNonempty
          exact h x₀ y₀ ⟨hur x₀ y₀, hus x₀ y₀⟩
    have hpw : ∀ l : List IRI,
        (l.Pairwise fun r s => ∀ x y', ¬ (jA.dataProperties r x y' ∧ jA.dataProperties s x y')) ↔
        (l.Pairwise fun r s => ∀ x y, ¬ (iA.dataProperties r x y ∧ iA.dataProperties s x y)) := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.pairwise_cons]
        exact and_congr (forall_congr' fun b => imp_congr_right fun _ => hdisj a b) ih
    exact hpw rs
  | dataPropertyDomain r c =>
    have hc : ceCovered qs lits customs c := ⟨hax_ep, hax_lit, hax_dt⟩
    constructor
    · intro h x y hr
      exact (hjClass c hc x).mp (h x (mapData y) ((hjDataProps_map r x y).mpr hr))
    · intro h x y' hr'
      by_cases hm : ∃ y, mapData y = y'
      · obtain ⟨y, rfl⟩ := hm
        exact (hjClass c hc x).mpr (h x y ((hjDataProps_map r x y).mp hr'))
      · have hnotm : ∀ y, mapData y ≠ y' := fun y he => hm ⟨y, he⟩
        have huniv : isUniversalDataProp i r := (hjDataProps_extra r x y' hnotm).mp hr'
        obtain ⟨y₀⟩ := i.dataNonempty
        exact (hjClass c hc x).mpr (h x y₀ (huniv x y₀))
  | dataPropertyRange r t =>
    have ht : drCovered qs lits customs t := ⟨hax_ep, hax_lit, hax_dt⟩
    exact forall_congr' fun x => hjDataAllA r x t ht
  | functionalDataProperty r =>
    constructor
    · intro h x y₁ y₂ h1 h2
      exact hmapData_inj (h x (mapData y₁) (mapData y₂)
        ((hjDataProps_map r x y₁).mpr h1) ((hjDataProps_map r x y₂).mpr h2))
    · intro h x y₁' y₂' h1 h2
      have hnotuniv : ¬ isUniversalDataProp i r := by
        intro huniv
        have h01 : i.embedValue (.number 0) = i.embedValue (.number 1) :=
          h x _ _ (huniv x _) (huniv x _)
        have := Value.number.inj (i.embedValue_injective h01)
        exact (by decide : (0 : Rat) ≠ 1) this
      have hm1 : ∃ y₁, mapData y₁ = y₁' := Classical.byContradiction fun hno =>
        hnotuniv ((hjDataProps_extra r x y₁' (fun y he => hno ⟨y, he⟩)).mp h1)
      have hm2 : ∃ y₂, mapData y₂ = y₂' := Classical.byContradiction fun hno =>
        hnotuniv ((hjDataProps_extra r x y₂' (fun y he => hno ⟨y, he⟩)).mp h2)
      obtain ⟨y₁, rfl⟩ := hm1
      obtain ⟨y₂, rfl⟩ := hm2
      exact congrArg mapData (h x y₁ y₂ ((hjDataProps_map r x y₁).mp h1) ((hjDataProps_map r x y₂).mp h2))
  | datatypeDefinition r t =>
    have ht : drCovered qs lits customs t :=
      ⟨hax_ep, hax_lit, fun dt hdt hn => hax_dt dt (by simp [axDatatypes, hdt]) hn⟩
    have hr_cov : drCovered qs lits customs (.datatype r) :=
      ⟨by simp [drEndpoints], by simp [drLiterals],
       fun dt hdt hn => hax_dt dt (by simp [drDatatypes] at hdt; subst hdt; simp [axDatatypes]) hn⟩
    have hdh_jA : ∀ y' D, dataHolds jA y' D ↔ dataHolds j y' D := by
      intro y' D; induction D with
      | datatype _ | oneOf _ | restriction _ _ => exact Iff.rfl
      | complement _ ih => exact not_congr ih
      | intersection _ _ iha ihb => exact and_congr iha ihb
      | union _ _ iha ihb => exact or_congr iha ihb
    have hdh_iA : ∀ y D, dataHolds iA y D ↔ dataHolds i y D := by
      intro y D; induction D with
      | datatype _ | oneOf _ | restriction _ _ => exact Iff.rfl
      | complement _ ih => exact not_congr ih
      | intersection _ _ iha ihb => exact and_congr iha ihb
      | union _ _ iha ihb => exact or_congr iha ihb
    constructor
    · intro h y
      exact (hjDatatypes_map r y).symm.trans (((h (mapData y)).trans (hdh_jA _ _)).trans
        ((hjDataHolds_map t ht y).trans (hdh_iA _ _).symm))
    · intro h y'
      by_cases hm : ∃ y, mapData y = y'
      · obtain ⟨y, rfl⟩ := hm
        exact (hjDatatypes_map r y).trans (((h y).trans (hdh_iA _ _)).trans
          ((hjDataHolds_map t ht y).symm.trans (hdh_jA _ _).symm))
      · have hnotm : ∀ y, mapData y ≠ y' := fun y he => hm ⟨y, he⟩
        obtain ⟨seq, _, hinf⟩ := hjExtra_inf y' hnotm
        obtain ⟨n, _, hiff⟩ := hinf 0
        have h1 : j.datatypes r y' ↔ i.datatypes r (seq n) := hiff (.datatype r) hr_cov
        have h2 : dataHolds j y' t ↔ dataHolds i (seq n) t := hiff t ht
        exact h1.trans (((h (seq n)).trans (hdh_iA _ _)).trans (h2.symm.trans (hdh_jA _ _).symm))
  | hasKey c rs ds =>
    have hc : ceCovered qs lits customs c := ⟨hax_ep, hax_lit, hax_dt⟩
    have hdp : ∀ p x y, (∃ z', jA.dataProperties p x z' ∧ jA.dataProperties p y z') ↔
        (∃ z, iA.dataProperties p x z ∧ iA.dataProperties p y z) := by
      intro p x y
      constructor
      · rintro ⟨z', h1, h2⟩
        by_cases hm : ∃ z, mapData z = z'
        · obtain ⟨z, rfl⟩ := hm
          exact ⟨z, (hjDataProps_map p x z).mp h1, (hjDataProps_map p y z).mp h2⟩
        · have hnotm : ∀ z, mapData z ≠ z' := fun z he => hm ⟨z, he⟩
          have huniv : isUniversalDataProp i p := (hjDataProps_extra p x z' hnotm).mp h1
          obtain ⟨z₀⟩ := i.dataNonempty
          exact ⟨z₀, huniv x z₀, huniv y z₀⟩
      · rintro ⟨z, h1, h2⟩
        exact ⟨mapData z, (hjDataProps_map p x z).mpr h1, (hjDataProps_map p y z).mpr h2⟩
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (hjClass c hc x) (imp_congr (hjClass c hc y)
        (imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
          imp_congr (forall_congr' fun p => imp_congr_right fun _ => hdp p x y) Iff.rfl))
  | classAssertion c a => exact hjClass c ⟨hax_ep, hax_lit, hax_dt⟩ (iA.individuals a)
  | dataAssertion r a l => exact hjDataProps_map r (iA.individuals a) (i.literalValue l)
  | negativeDataAssertion r a l => exact not_congr (hjDataProps_map r (iA.individuals a) (i.literalValue l))

end Sabrina.OWL2.RealTransferFull

/-! ## 5. Backward Transfer: `realDatatypeMap → datatypeMap` -/

namespace Sabrina.OWL2.RealTransferFull

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-- Collect all sub-class-expressions of a `ClassExpr`. -/
def ceSubExprs : ClassExpr → List ClassExpr
  | c@(.named _) | c@(.oneOf _) | c@(.objectValue _ _) | c@(.objectSelf _)
  | c@(.dataSome _ _) | c@(.dataAll _ _) | c@(.dataValue _ _)
  | c@(.dataMin _ _ _) | c@(.dataMax _ _ _) | c@(.dataExact _ _ _) => [c]
  | c@(.complement a) | c@(.objectSome _ a) | c@(.objectAll _ a)
  | c@(.objectMin _ _ a) | c@(.objectMax _ _ a) | c@(.objectExact _ _ a) => c :: ceSubExprs a
  | c@(.intersection a b) | c@(.union a b) => c :: (ceSubExprs a ++ ceSubExprs b)

theorem self_mem_ceSubExprs (C : ClassExpr) : C ∈ ceSubExprs C := by
  cases C <;> simp [ceSubExprs]

def axClassExprs : Axiom → List ClassExpr
  | .subClassOf a b => ceSubExprs a ++ ceSubExprs b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap ceSubExprs
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .classAssertion c _ | .hasKey c _ _ => ceSubExprs c
  | _ => []

def axiomsClassExprs (fs : List Axiom) : List ClassExpr := fs.flatMap axClassExprs

def ceInds : ClassExpr → List Individual
  | .oneOf inds => inds
  | .objectValue _ a => [a]
  | .complement a | .objectSome _ a | .objectAll _ a
  | .objectMin _ _ a | .objectMax _ _ a | .objectExact _ _ a => ceInds a
  | .intersection a b | .union a b => ceInds a ++ ceInds b
  | _ => []

def axInds : Axiom → List Individual
  | .subClassOf a b => ceInds a ++ ceInds b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap ceInds
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .hasKey c _ _ => ceInds c
  | .sameIndividuals as | .differentIndividuals as => as
  | .classAssertion c a => a :: ceInds c
  | .objectAssertion _ a b | .negativeObjectAssertion _ a b => [a, b]
  | .dataAssertion _ a _ | .negativeDataAssertion _ a _ => [a]
  | _ => []

def axiomsInds (fs : List Axiom) : List Individual := fs.flatMap axInds

def axiomsAnonKeys (fs : List Axiom) : List (String × String) :=
  (axiomsInds fs).filterMap fun
    | .anonymous d k => some (d, k)
    | .named _ => none

def axiomsRoleChains (fs : List Axiom) : List (List ObjectProperty) :=
  fs.filterMap fun
    | .subObjectPropertyChain rs _ => some rs
    | _ => none

/-- All finite assignments from a finite list of anonymous keys into a finite list of objects. -/
def allAnonMaps {α : Type} : List (String × String) → List α → List (List ((String × String) × α))
  | [], _ => [[]]
  | k :: ks, objs =>
    (allAnonMaps ks objs).flatMap fun rest =>
      objs.map fun x => (k, x) :: rest

theorem mem_allAnonMaps {α : Type} (ks : List (String × String)) (objs : List α)
    (f : String → String → α) (hf : ∀ p ∈ ks, f p.1 p.2 ∈ objs) :
    ∃ m ∈ allAnonMaps ks objs, ∀ p ∈ ks, m.lookup p = some (f p.1 p.2) := by
  induction ks with
  | nil => exact ⟨[], by simp [allAnonMaps], by simp⟩
  | cons k ks ih =>
    obtain ⟨m, hm, hlookup⟩ := ih (fun p hp => hf p (List.mem_cons_of_mem _ hp))
    refine ⟨(k, f k.1 k.2) :: m, ?_, ?_⟩
    · simp only [allAnonMaps, List.mem_flatMap, List.mem_map]
      exact ⟨m, hm, f k.1 k.2, hf k (List.mem_cons_self ..), rfl⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [List.lookup]
      · by_cases heq : p = k
        · subst heq; simp [List.lookup]
        · simp [List.lookup, beq_false_of_ne heq, hlookup p hp]

/-- Apply a finite anonymous assignment list on top of a base `Interpretation`. -/
def applyAnonMap {d : DatatypeMap} (i : Interpretation d)
    (m : List ((String × String) × i.Object)) : Interpretation d :=
  i.withAnonymous fun doc key =>
    match m.lookup (doc, key) with
    | some x => x
    | none => i.individuals (.anonymous doc key)

theorem dataHolds_withAnonymous {d : DatatypeMap} (i : Interpretation d)
    (a : String → String → i.Object) (y : i.Data) (D : DataRange) :
    dataHolds (i.withAnonymous a) y D ↔ dataHolds i y D := by
  induction D with
  | datatype _ | oneOf _ | restriction _ _ => exact Iff.rfl
  | complement _ ih => exact not_congr ih
  | intersection _ _ iha ihb => exact and_congr iha ihb
  | union _ _ iha ihb => exact or_congr iha ihb

theorem withAnonymous_self {d : DatatypeMap} (i : Interpretation d) :
    i.withAnonymous (fun doc key => i.individuals (.anonymous doc key)) = i := by
  cases i with
  | mk _ _ _ _ _ _ _ _ _ inds _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only [Interpretation.withAnonymous]
    congr 1
    funext a; cases a <;> rfl

/-- If two `Interpretation`s with identical carriers/relations agree on all anonymous keys in `C`,
    then `classHolds` agrees on `C`. -/
theorem classHolds_anon_congr {d : DatatypeMap} (i : Interpretation d)
    (a₁ a₂ : String → String → i.Object) (C : ClassExpr)
    (h : ∀ doc key, Individual.anonymous doc key ∈ ceInds C → a₁ doc key = a₂ doc key) :
    ∀ x, classHolds (i.withAnonymous a₁) x C ↔ classHolds (i.withAnonymous a₂) x C := by
  have hdh : ∀ y D, dataHolds (i.withAnonymous a₁) y D ↔ dataHolds (i.withAnonymous a₂) y D :=
    fun y D => (dataHolds_withAnonymous i a₁ y D).trans (dataHolds_withAnonymous i a₂ y D).symm
  induction C with
  | named _ | objectSelf _ | dataValue _ _ => intro _; exact Iff.rfl
  | dataSome r t => intro x; exact exists_congr fun y => and_congr Iff.rfl (hdh y t)
  | dataAll r t => intro x; exact forall_congr' fun y => imp_congr_right fun _ => hdh y t
  | dataMin n r t =>
    intro x
    exact exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun y => imp_congr_right fun _ => and_congr Iff.rfl (hdh y t)))
  | dataMax n r t =>
    intro x
    exact not_congr (exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun y => imp_congr_right fun _ => and_congr Iff.rfl (hdh y t))))
  | dataExact n r t =>
    intro x
    exact and_congr
      (exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
        (forall_congr' fun y => imp_congr_right fun _ => and_congr Iff.rfl (hdh y t))))
      (not_congr (exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
        (forall_congr' fun y => imp_congr_right fun _ => and_congr Iff.rfl (hdh y t)))))
  | complement a ih => intro x; exact not_congr (ih h x)
  | intersection a b iha ihb =>
    intro x
    exact and_congr
      (iha (fun d k hm => h d k (by simp [ceInds, hm])) x)
      (ihb (fun d k hm => h d k (by simp [ceInds, hm])) x)
  | union a b iha ihb =>
    intro x
    exact or_congr
      (iha (fun d k hm => h d k (by simp [ceInds, hm])) x)
      (ihb (fun d k hm => h d k (by simp [ceInds, hm])) x)
  | oneOf inds =>
    intro x
    simp only [classHolds]
    constructor
    · rintro ⟨ind, hind, heq⟩
      refine ⟨ind, hind, ?_⟩
      cases ind with
      | named _ => exact heq
      | anonymous d k =>
        simp only [Interpretation.withAnonymous] at heq ⊢
        exact (h d k hind).symm.trans heq
    · rintro ⟨ind, hind, heq⟩
      refine ⟨ind, hind, ?_⟩
      cases ind with
      | named _ => exact heq
      | anonymous d k =>
        simp only [Interpretation.withAnonymous] at heq ⊢
        exact (h d k hind).trans heq
  | objectValue r ind =>
    intro x
    cases ind with
    | named _ => exact Iff.rfl
    | anonymous d k =>
      have heq := h d k (by simp [ceInds])
      simp only [classHolds, Interpretation.withAnonymous, heq]
      exact Iff.rfl
  | objectSome r a ih =>
    intro x; exact exists_congr fun y => and_congr Iff.rfl (ih h y)
  | objectAll r a ih =>
    intro x; exact forall_congr' fun y => imp_congr_right fun _ => ih h y
  | objectMin n r a ih =>
    intro x
    exact exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun y => imp_congr_right fun _ => and_congr Iff.rfl (ih h y)))
  | objectMax n r a ih =>
    intro x
    exact not_congr (exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun y => imp_congr_right fun _ => and_congr Iff.rfl (ih h y))))
  | objectExact n r a ih =>
    intro x
    exact and_congr
      (exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
        (forall_congr' fun y => imp_congr_right fun _ => and_congr Iff.rfl (ih h y))))
      (not_congr (exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
        (forall_congr' fun y => imp_congr_right fun _ => and_congr Iff.rfl (ih h y)))))

/-- Global signature-preserving injection from any countable set of `IrrationalCut`s (given by
    an injection `enc : { c // S c } → Nat`) into proper irrational anchors `{ q // isProperIrr q }`. -/
theorem exists_sigPreserving_toRat (qs : List Rat) (S : IrrationalCut → Prop)
    (enc : { c : IrrationalCut // S c } → Nat) (henc : ∀ c₁ c₂, enc c₁ = enc c₂ → c₁ = c₂) :
    ∃ ψ : { c : IrrationalCut // S c } → { q : Rat // isProperIrr q },
      (∀ c₁ c₂, ψ c₁ = ψ c₂ → c₁ = c₂) ∧
      ∀ c, ratSig qs (ψ c).1 = cutSig qs c.1 := by
  classical
  let hasSeq (s : List Bool) : Prop :=
    ∃ f : Nat → Rat, (∀ m n, f m = f n → m = n) ∧ ∀ n, isProperIrr (f n) ∧ ratSig qs (f n) = s
  have hhas : ∀ c : { c : IrrationalCut // S c }, hasSeq (cutSig qs c.1) :=
    fun c => properDecSeq_of_cut c.1 qs
  let seqFor : (s : List Bool) → hasSeq s → (Nat → Rat) := fun _ h => Classical.choose h
  let ψ : { c : IrrationalCut // S c } → { q : Rat // isProperIrr q } :=
    fun c => ⟨seqFor (cutSig qs c.1) (hhas c) (enc c),
      ((Classical.choose_spec (hhas c)).2 (enc c)).1⟩
  have hsig : ∀ c, ratSig qs (ψ c).1 = cutSig qs c.1 :=
    fun c => ((Classical.choose_spec (hhas c)).2 (enc c)).2
  refine ⟨ψ, ?_, hsig⟩
  intro c₁ c₂ hEq
  have hvalEq : (ψ c₁).1 = (ψ c₂).1 := congrArg Subtype.val hEq
  have hsigEq : cutSig qs c₁.1 = cutSig qs c₂.1 := by
    rw [← hsig c₁, ← hsig c₂, hvalEq]
  have hfunEq : seqFor (cutSig qs c₁.1) (hhas c₁) = seqFor (cutSig qs c₂.1) (hhas c₂) :=
    congrArg (fun (s : { s : List Bool // hasSeq s }) => seqFor s.1 s.2)
      (Subtype.ext hsigEq : (⟨cutSig qs c₁.1, hhas c₁⟩ : { s // hasSeq s }) = ⟨cutSig qs c₂.1, hhas c₂⟩)
  have hEncEq : enc c₁ = enc c₂ := by
    have h1 : seqFor (cutSig qs c₁.1) (hhas c₁) (enc c₁) =
        seqFor (cutSig qs c₁.1) (hhas c₁) (enc c₂) := by
      dsimp only [ψ] at hvalEq
      rw [← hfunEq] at hvalEq
      exact hvalEq
    exact (Classical.choose_spec (hhas c₁)).1 _ _ h1
  exact henc c₁ c₂ hEncEq

end Sabrina.OWL2.RealTransferFull

namespace Sabrina.OWL2.RealTransferFull

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-! ### 5.1 Skolem Hull for Downward Löwenheim–Skolem -/

section SkolemHull
open Classical

/-- If `y` is an embedded `IrrationalCut`, return `[c]`, else `[]`. -/
noncomputable def extractCut (i : Interpretation realDatatypeMap) (y : i.Data) : List IrrationalCut :=
  if h : ∃ c : IrrationalCut, i.embedValue (.inr c) = y then [Classical.choose h] else []

theorem mem_extractCut (i : Interpretation realDatatypeMap) (c : IrrationalCut) :
    c ∈ extractCut i (i.embedValue (.inr c)) := by
  have hex : ∃ c' : IrrationalCut, i.embedValue (.inr c') = i.embedValue (.inr c) := ⟨c, rfl⟩
  simp only [extractCut, dite_eq_left hex, List.mem_singleton]
  exact (Sum.inr.inj (i.embedValue_injective (Classical.choose_spec hex))).symm

/-- Pick intermediate objects witnessing `rolePath i rs x y`. -/
noncomputable def pickRolePath {d : DatatypeMap} (i : Interpretation d) :
    List ObjectProperty → i.Object → i.Object → List i.Object
  | [], _, _ => []
  | r :: rs, x, y =>
    if h : ∃ z, objectHolds i r x z ∧ rolePath i rs z y then
      let z := Classical.choose h
      z :: pickRolePath i rs z y
    else []

def rolePathIn {d : DatatypeMap} (i : Interpretation d) (S : i.Object → Prop) :
    List ObjectProperty → i.Object → i.Object → Prop
  | [], a, b => a = b
  | r :: rest, a, b => ∃ z, S z ∧ objectHolds i r a z ∧ rolePathIn i S rest z b

theorem pickRolePath_spec {d : DatatypeMap} (i : Interpretation d)
    (rs : List ObjectProperty) (x y : i.Object) (h : rolePath i rs x y)
    (S : i.Object → Prop) (hS : ∀ z ∈ pickRolePath i rs x y, S z) :
    rolePathIn i S rs x y := by
  induction rs generalizing x with
  | nil => exact h
  | cons r rest ih =>
    have h' : ∃ z, objectHolds i r x z ∧ rolePath i rest z y := h
    simp only [pickRolePath, h', ↓reduceDIte] at hS
    let z := Classical.choose h'
    have hz : objectHolds i r x z ∧ rolePath i rest z y := Classical.choose_spec h'
    exact ⟨z, hS z (List.mem_cons_self ..), hz.1,
      ih z hz.2 (fun w hw => hS w (List.mem_cons_of_mem _ hw))⟩

/-- Skolem witnesses for one `ClassExpr` at one object `x`. -/
noncomputable def skolemClassExpr (i : Interpretation realDatatypeMap) (x : i.Object) :
    ClassExpr → List i.Object × List IrrationalCut
  | .objectSome r a =>
    if h : ∃ y, objectHolds i r x y ∧ classHolds i y a then ([Classical.choose h], []) else ([], [])
  | .objectAll r a =>
    if h : ∃ y, objectHolds i r x y ∧ ¬ classHolds i y a then ([Classical.choose h], []) else ([], [])
  | .objectMin n r a | .objectMax n r a | .objectExact n r a =>
    let w1 := if h : AtLeast n (fun y => objectHolds i r x y ∧ classHolds i y a) then
      Classical.choose h else []
    let w2 := if h : AtLeast (n + 1) (fun y => objectHolds i r x y ∧ classHolds i y a) then
      Classical.choose h else []
    (w1 ++ w2, [])
  | .dataSome r t =>
    if h : ∃ y, i.dataProperties r x y ∧ dataHolds i y t then
      ([], extractCut i (Classical.choose h)) else ([], [])
  | .dataAll r t =>
    if h : ∃ y, i.dataProperties r x y ∧ ¬ dataHolds i y t then
      ([], extractCut i (Classical.choose h)) else ([], [])
  | .dataMin n r t | .dataMax n r t | .dataExact n r t =>
    let w1 := if h : AtLeast n (fun y => i.dataProperties r x y ∧ dataHolds i y t) then
      (Classical.choose h).flatMap (extractCut i) else []
    let w2 := if h : AtLeast (n + 1) (fun y => i.dataProperties r x y ∧ dataHolds i y t) then
      (Classical.choose h).flatMap (extractCut i) else []
    ([], w1 ++ w2)
  | _ => ([], [])

/-- Counterexample witnesses for a single axiom `ax` that fails in `i`. -/
noncomputable def skolemAxiomCounterexample (i : Interpretation realDatatypeMap) :
    Axiom → List i.Object × List IrrationalCut
  | .subClassOf a b =>
    if h : ∃ x, classHolds i x a ∧ ¬ classHolds i x b then ([Classical.choose h], []) else ([], [])
  | .equivalentClasses cs =>
    (cs.flatMap fun a => cs.flatMap fun b =>
      if h : ∃ x, ¬ (classHolds i x a ↔ classHolds i x b) then [Classical.choose h] else [], [])
  | .disjointClasses cs =>
    (cs.flatMap fun a => cs.flatMap fun b =>
      if h : ∃ x, classHolds i x a ∧ classHolds i x b then [Classical.choose h] else [], [])
  | .disjointUnion h cs =>
    let w1 := if hex : ∃ x, ¬ (i.classes h x ↔ ∃ c ∈ cs, classHolds i x c) then
      [Classical.choose hex] else []
    let w2 := cs.flatMap fun a => cs.flatMap fun b =>
      if hex : ∃ x, classHolds i x a ∧ classHolds i x b then [Classical.choose hex] else []
    (w1 ++ w2, [])
  | .subObjectProperty r s =>
    if h : ∃ p : i.Object × i.Object, objectHolds i r p.1 p.2 ∧ ¬ objectHolds i s p.1 p.2 then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | .subObjectPropertyChain rs s =>
    if h : ∃ p : i.Object × i.Object, rolePath i rs p.1 p.2 ∧ ¬ objectHolds i s p.1 p.2 then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | .equivalentObjectProperties rs =>
    (rs.flatMap fun r => rs.flatMap fun s =>
      if h : ∃ p : i.Object × i.Object, ¬ (objectHolds i r p.1 p.2 ↔ objectHolds i s p.1 p.2) then
        [(Classical.choose h).1, (Classical.choose h).2] else [], [])
  | .disjointObjectProperties rs =>
    (rs.flatMap fun r => rs.flatMap fun s =>
      if h : ∃ p : i.Object × i.Object, objectHolds i r p.1 p.2 ∧ objectHolds i s p.1 p.2 then
        [(Classical.choose h).1, (Classical.choose h).2] else [], [])
  | .inverseObjectProperties r s =>
    if h : ∃ p : i.Object × i.Object, ¬ (objectHolds i r p.1 p.2 ↔ objectHolds i s p.2 p.1) then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | .objectPropertyDomain r c =>
    if h : ∃ p : i.Object × i.Object, objectHolds i r p.1 p.2 ∧ ¬ classHolds i p.1 c then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | .objectPropertyRange r c =>
    if h : ∃ p : i.Object × i.Object, objectHolds i r p.1 p.2 ∧ ¬ classHolds i p.2 c then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | .functionalObjectProperty r =>
    if h : ∃ t : i.Object × i.Object × i.Object,
        objectHolds i r t.1 t.2.1 ∧ objectHolds i r t.1 t.2.2 ∧ t.2.1 ≠ t.2.2 then
      ([(Classical.choose h).1, (Classical.choose h).2.1, (Classical.choose h).2.2], []) else ([], [])
  | .inverseFunctionalObjectProperty r =>
    if h : ∃ t : i.Object × i.Object × i.Object,
        objectHolds i r t.2.1 t.1 ∧ objectHolds i r t.2.2 t.1 ∧ t.2.1 ≠ t.2.2 then
      ([(Classical.choose h).1, (Classical.choose h).2.1, (Classical.choose h).2.2], []) else ([], [])
  | .reflexiveObjectProperty r =>
    if h : ∃ x, ¬ objectHolds i r x x then ([Classical.choose h], []) else ([], [])
  | .irreflexiveObjectProperty r =>
    if h : ∃ x, objectHolds i r x x then ([Classical.choose h], []) else ([], [])
  | .symmetricObjectProperty r =>
    if h : ∃ p : i.Object × i.Object, objectHolds i r p.1 p.2 ∧ ¬ objectHolds i r p.2 p.1 then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | .asymmetricObjectProperty r =>
    if h : ∃ p : i.Object × i.Object, objectHolds i r p.1 p.2 ∧ objectHolds i r p.2 p.1 then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | .transitiveObjectProperty r =>
    if h : ∃ t : i.Object × i.Object × i.Object,
        objectHolds i r t.1 t.2.1 ∧ objectHolds i r t.2.1 t.2.2 ∧ ¬ objectHolds i r t.1 t.2.2 then
      ([(Classical.choose h).1, (Classical.choose h).2.1, (Classical.choose h).2.2], []) else ([], [])
  | .subDataProperty r s =>
    if h : ∃ p : i.Object × i.Data, i.dataProperties r p.1 p.2 ∧ ¬ i.dataProperties s p.1 p.2 then
      ([(Classical.choose h).1], extractCut i (Classical.choose h).2) else ([], [])
  | .equivalentDataProperties rs =>
    let pairs := rs.flatMap fun r => rs.flatMap fun s =>
      if h : ∃ p : i.Object × i.Data, ¬ (i.dataProperties r p.1 p.2 ↔ i.dataProperties s p.1 p.2) then
        [Classical.choose h] else []
    (pairs.map Prod.fst, pairs.flatMap fun p => extractCut i p.2)
  | .disjointDataProperties rs =>
    let pairs := rs.flatMap fun r => rs.flatMap fun s =>
      if h : ∃ p : i.Object × i.Data, i.dataProperties r p.1 p.2 ∧ i.dataProperties s p.1 p.2 then
        [Classical.choose h] else []
    (pairs.map Prod.fst, pairs.flatMap fun p => extractCut i p.2)
  | .dataPropertyDomain r c =>
    if h : ∃ p : i.Object × i.Data, i.dataProperties r p.1 p.2 ∧ ¬ classHolds i p.1 c then
      ([(Classical.choose h).1], extractCut i (Classical.choose h).2) else ([], [])
  | .dataPropertyRange r t =>
    if h : ∃ p : i.Object × i.Data, i.dataProperties r p.1 p.2 ∧ ¬ dataHolds i p.2 t then
      ([(Classical.choose h).1], extractCut i (Classical.choose h).2) else ([], [])
  | .functionalDataProperty r =>
    if h : ∃ t : i.Object × i.Data × i.Data,
        i.dataProperties r t.1 t.2.1 ∧ i.dataProperties r t.1 t.2.2 ∧ t.2.1 ≠ t.2.2 then
      ([(Classical.choose h).1],
       extractCut i (Classical.choose h).2.1 ++ extractCut i (Classical.choose h).2.2) else ([], [])
  | .datatypeDefinition r t =>
    if h : ∃ y : i.Data, ¬ (i.datatypes r y ↔ dataHolds i y t) then
      ([], extractCut i (Classical.choose h)) else ([], [])
  | .hasKey c rs ds =>
    if h : ∃ p : i.Object × i.Object,
        classHolds i p.1 c ∧ classHolds i p.2 c ∧ i.named p.1 ∧ i.named p.2 ∧
        (∀ r ∈ rs, ∃ z, i.named z ∧ objectHolds i r p.1 z ∧ objectHolds i r p.2 z) ∧
        (∀ p' ∈ ds, ∃ z, i.dataProperties p' p.1 z ∧ i.dataProperties p' p.2 z) ∧
        p.1 ≠ p.2 then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | _ => ([], [])

/-- One Skolem closure step for `fs` over the finite object list `objs`. -/
noncomputable def skolemStep (fs : List Axiom) (i : Interpretation realDatatypeMap)
    (objs : List i.Object) : List i.Object × List IrrationalCut :=
  let anons := axiomsAnonKeys fs
  let ces := axiomsClassExprs fs
  let chains := axiomsRoleChains fs
  let maps := allAnonMaps anons objs
  let fromClass := maps.flatMap fun m =>
    let iM := applyAnonMap i m
    objs.flatMap fun x => ces.map fun C => skolemClassExpr iM x C
  let fromChains := objs.flatMap fun x => objs.flatMap fun y =>
    chains.flatMap fun rs => pickRolePath i rs x y
  let fromHasKeyObjs := objs.flatMap fun x => objs.flatMap fun y =>
    fs.flatMap fun ax => match ax with
      | .hasKey _ rs _ => rs.flatMap fun r =>
          if h : ∃ z, i.named z ∧ objectHolds i r x z ∧ objectHolds i r y z then
            [Classical.choose h] else []
      | _ => []
  let fromHasKeyCuts := objs.flatMap fun x => objs.flatMap fun y =>
    fs.flatMap fun ax => match ax with
      | .hasKey _ _ ds => ds.flatMap fun p =>
          if h : ∃ z, i.dataProperties p x z ∧ i.dataProperties p y z then
            extractCut i (Classical.choose h) else []
      | _ => []
  let fromAx := maps.flatMap fun m =>
    let iM := applyAnonMap i m
    fs.map fun ax => skolemAxiomCounterexample iM ax
  (fromClass.flatMap Prod.fst ++ fromChains ++ fromHasKeyObjs ++ fromAx.flatMap Prod.fst,
   fromClass.flatMap Prod.snd ++ fromHasKeyCuts ++ fromAx.flatMap Prod.snd)

/-- The `ω`-chain of finite object lists and finite irrational-cut lists. -/
noncomputable def skolemChain (fs : List Axiom) (i : Interpretation realDatatypeMap) :
    Nat → List i.Object × List IrrationalCut
  | 0 =>
    let x0 := i.individuals (.named "")
    let seedO := x0 :: (axiomsInds fs).map i.individuals
    let seedC := (axiomsLiterals fs).flatMap fun l => extractCut i (i.literalValue l)
    (seedO, seedC)
  | n + 1 =>
    let (O, C) := skolemChain fs i n
    let (O', C') := skolemStep fs i O
    (O ++ O', C ++ C')

theorem skolemChain_mono_obj (fs : List Axiom) (i : Interpretation realDatatypeMap)
    {m n : Nat} (hmn : m ≤ n) {x : i.Object} (hx : x ∈ (skolemChain fs i m).1) :
    x ∈ (skolemChain fs i n).1 := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact hx
  | succ n ih =>
    by_cases hEq : m = n + 1
    · subst hEq; exact hx
    · simp only [skolemChain, List.mem_append]
      exact .inl (ih (by omega))

theorem skolemChain_mono_cut (fs : List Axiom) (i : Interpretation realDatatypeMap)
    {m n : Nat} (hmn : m ≤ n) {c : IrrationalCut} (hc : c ∈ (skolemChain fs i m).2) :
    c ∈ (skolemChain fs i n).2 := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact hc
  | succ n ih =>
    by_cases hEq : m = n + 1
    · subst hEq; exact hc
    · simp only [skolemChain, List.mem_append]
      exact .inl (ih (by omega))

theorem mem_skolemChain_step_obj (fs : List Axiom) (i : Interpretation realDatatypeMap)
    (n : Nat) {x : i.Object} (hx : x ∈ (skolemStep fs i (skolemChain fs i n).1).1) :
    x ∈ (skolemChain fs i (n + 1)).1 := by
  simp only [skolemChain, List.mem_append]
  exact .inr hx

theorem mem_skolemChain_step_cut (fs : List Axiom) (i : Interpretation realDatatypeMap)
    (n : Nat) {c : IrrationalCut} (hc : c ∈ (skolemStep fs i (skolemChain fs i n).1).2) :
    c ∈ (skolemChain fs i (n + 1)).2 := by
  simp only [skolemChain, List.mem_append]
  exact .inr hc

theorem mem_skolemStep_class_obj {fs : List Axiom} {i : Interpretation realDatatypeMap}
    {objs : List i.Object} {m : List ((String × String) × i.Object)} {x : i.Object} {C : ClassExpr} {y : i.Object}
    (hm : m ∈ allAnonMaps (axiomsAnonKeys fs) objs) (hx : x ∈ objs) (hC : C ∈ axiomsClassExprs fs)
    (hy : y ∈ (skolemClassExpr (applyAnonMap i m) x C).1) :
    y ∈ (skolemStep fs i objs).1 := by
  unfold skolemStep
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨skolemClassExpr (applyAnonMap i m) x C, ?_, hy⟩
  refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
  refine List.mem_flatMap.mpr ⟨x, hx, ?_⟩
  exact List.mem_map.mpr ⟨C, hC, rfl⟩

theorem mem_skolemStep_class_cut {fs : List Axiom} {i : Interpretation realDatatypeMap}
    {objs : List i.Object} {m : List ((String × String) × i.Object)} {x : i.Object} {C : ClassExpr} {c : IrrationalCut}
    (hm : m ∈ allAnonMaps (axiomsAnonKeys fs) objs) (hx : x ∈ objs) (hC : C ∈ axiomsClassExprs fs)
    (hc : c ∈ (skolemClassExpr (applyAnonMap i m) x C).2) :
    c ∈ (skolemStep fs i objs).2 := by
  unfold skolemStep
  apply List.mem_append_left; apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨skolemClassExpr (applyAnonMap i m) x C, ?_, hc⟩
  refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
  refine List.mem_flatMap.mpr ⟨x, hx, ?_⟩
  exact List.mem_map.mpr ⟨C, hC, rfl⟩

theorem mem_skolemStep_chain_obj {fs : List Axiom} {i : Interpretation realDatatypeMap}
    {objs : List i.Object} {x y z : i.Object} {rs : List ObjectProperty}
    (hx : x ∈ objs) (hy : y ∈ objs) (hrs : rs ∈ axiomsRoleChains fs)
    (hz : z ∈ pickRolePath i rs x y) :
    z ∈ (skolemStep fs i objs).1 := by
  unfold skolemStep
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, List.mem_flatMap.mpr ⟨rs, hrs, hz⟩⟩⟩

theorem mem_skolemStep_haskey_obj {fs : List Axiom} {i : Interpretation realDatatypeMap}
    {objs : List i.Object} {x y z : i.Object} {c : ClassExpr} {rs : List ObjectProperty} {ds : List IRI}
    {r : ObjectProperty} (hx : x ∈ objs) (hy : y ∈ objs) (hax : Axiom.hasKey c rs ds ∈ fs)
    (hr : r ∈ rs) (hex : ∃ w, i.named w ∧ objectHolds i r x w ∧ objectHolds i r y w)
    (hz : z = Classical.choose hex) :
    z ∈ (skolemStep fs i objs).1 := by
  unfold skolemStep
  apply List.mem_append_left; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, List.mem_flatMap.mpr ⟨.hasKey c rs ds, hax, ?_⟩⟩⟩
  refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
  split
  · rw [hz]; exact List.mem_singleton_self _
  · contradiction

theorem mem_skolemStep_haskey_cut {fs : List Axiom} {i : Interpretation realDatatypeMap}
    {objs : List i.Object} {x y : i.Object} {c : ClassExpr} {rs : List ObjectProperty} {ds : List IRI}
    {p : IRI} {cut : IrrationalCut} (hx : x ∈ objs) (hy : y ∈ objs) (hax : Axiom.hasKey c rs ds ∈ fs)
    (hp : p ∈ ds) (hex : ∃ w, i.dataProperties p x w ∧ i.dataProperties p y w)
    (hc : cut ∈ extractCut i (Classical.choose hex)) :
    cut ∈ (skolemStep fs i objs).2 := by
  unfold skolemStep
  apply List.mem_append_left; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, List.mem_flatMap.mpr ⟨.hasKey c rs ds, hax, ?_⟩⟩⟩
  refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
  split
  · exact hc
  · contradiction

theorem mem_skolemStep_ax_obj {fs : List Axiom} {i : Interpretation realDatatypeMap}
    {objs : List i.Object} {m : List ((String × String) × i.Object)} {ax : Axiom} {x : i.Object}
    (hm : m ∈ allAnonMaps (axiomsAnonKeys fs) objs) (hax : ax ∈ fs)
    (hx : x ∈ (skolemAxiomCounterexample (applyAnonMap i m) ax).1) :
    x ∈ (skolemStep fs i objs).1 := by
  unfold skolemStep
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨skolemAxiomCounterexample (applyAnonMap i m) ax, ?_, hx⟩
  exact List.mem_flatMap.mpr ⟨m, hm, List.mem_map.mpr ⟨ax, hax, rfl⟩⟩

theorem mem_skolemStep_ax_cut {fs : List Axiom} {i : Interpretation realDatatypeMap}
    {objs : List i.Object} {m : List ((String × String) × i.Object)} {ax : Axiom} {c : IrrationalCut}
    (hm : m ∈ allAnonMaps (axiomsAnonKeys fs) objs) (hax : ax ∈ fs)
    (hc : c ∈ (skolemAxiomCounterexample (applyAnonMap i m) ax).2) :
    c ∈ (skolemStep fs i objs).2 := by
  unfold skolemStep
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨skolemAxiomCounterexample (applyAnonMap i m) ax, ?_, hc⟩
  exact List.mem_flatMap.mpr ⟨m, hm, List.mem_map.mpr ⟨ax, hax, rfl⟩⟩

/-- Any finite list of elements in `⋃ n, (skolemChain fs i n).1` lies in a single stage `N`. -/
theorem exists_stage_of_list {α : Type} (L : Nat → List α)
    (hmono : ∀ {m n}, m ≤ n → ∀ x ∈ L m, x ∈ L n)
    (xs : List α) (hxs : ∀ x ∈ xs, ∃ n, x ∈ L n) :
    ∃ N : Nat, ∀ x ∈ xs, x ∈ L N := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a as ih =>
    obtain ⟨n₁, hn₁⟩ := hxs a (List.mem_cons_self ..)
    obtain ⟨n₂, hn₂⟩ := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
    refine ⟨max n₁ n₂, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hmono (Nat.le_max_left n₁ n₂) x hn₁
    · exact hmono (Nat.le_max_right n₁ n₂) x (hn₂ x hx)

/-- First index of an element in a list (classical, for countable encoding). -/
noncomputable def listPos {α : Type} (x : α) : List α → Nat
  | [] => 0
  | a :: as => if a = x then 0 else listPos x as + 1

theorem listPos_inj {α : Type} {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (heq : listPos x l = listPos y l) : x = y := by
  classical
  induction l with
  | nil => cases hx
  | cons a as ih =>
    dsimp only [listPos] at heq
    split at heq <;> split at heq
    · rename_i h1 h2; exact h1.symm.trans h2
    · omega
    · omega
    · rename_i h1 h2
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (h1 rfl).elim
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact (h2 rfl).elim
        · exact ih hx' hy' (by omega)

/-- Any union of a `Nat`-indexed sequence of finite lists is countable. -/
theorem countable_of_list_chain {α : Type} (L : Nat → List α) :
    ∃ enc : { x : α // ∃ n, x ∈ L n } → Nat, ∀ x₁ x₂, enc x₁ = enc x₂ → x₁ = x₂ := by
  classical
  let enc : { x : α // ∃ n, x ∈ L n } → Nat := fun x =>
    let n := Classical.choose x.2
    pairNat n (listPos x.1 (L n))
  refine ⟨enc, fun x₁ x₂ heq => ?_⟩
  obtain ⟨hn, hp⟩ := pairNat_injective heq
  have h1 := Classical.choose_spec x₁.2
  have h2 := Classical.choose_spec x₂.2
  rw [← hn] at h2
  exact Subtype.ext (listPos_inj h1 h2 (by simpa [hn] using hp))

end SkolemHull

end Sabrina.OWL2.RealTransferFull

/-! ### 5.2 Backward Model Transfer (`realDatatypeMap → datatypeMap`) -/

namespace Sabrina.OWL2.RealTransferFull

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-- Backward model transfer: given any finite list of axioms `fs` and `i : Interpretation realDatatypeMap`,
    there exists `j : Interpretation datatypeMap` and an injection `incl : j.Object → i.Object`
    such that:
    1. `∀ ax ∈ fs, axiomHolds i ax → axiomHolds j ax` (in fact `↔`), and
    2. for EVERY anonymous assignment `assign : String → String → j.Object` and EVERY `ax ∈ fs`,
       `axiomHolds (j.withAnonymous assign) ax ↔ axiomHolds (i.withAnonymous (fun d k => incl (assign d k))) ax`. -/
theorem exists_rat_model_equiv (fs : List Axiom) (i : Interpretation realDatatypeMap) :
    ∃ (j : Interpretation datatypeMap) (incl : j.Object → i.Object),
      (∀ x y, incl x = incl y → x = y) ∧
      (∀ ax ∈ fs, axiomHolds j ax ↔ axiomHolds i ax) ∧
      (∀ (assign : String → String → j.Object), ∀ ax ∈ fs,
        axiomHolds (j.withAnonymous assign) ax ↔
        axiomHolds (i.withAnonymous (fun d k => incl (assign d k))) ax) := by
  classical
  let qs := axiomsEndpoints fs
  let lits := axiomsLiterals fs
  let customs := axiomsCustomDatatypes fs
  let anons := axiomsAnonKeys fs
  let litImgs : List i.Data := lits.map i.literalValue
  let tagOf : i.Data → List Bool := fun y => customs.map fun r => decide (i.datatypes r y)
  have htag_mem : ∀ y, tagOf y ∈ allBoolLists customs.length := by
    intro y
    have hlen : (tagOf y).length = customs.length := by simp [tagOf]
    rw [← hlen]; exact mem_allBoolLists (tagOf y)
  -- 1. Skolem hull sets S_O and S_C
  let SO : i.Object → Prop := fun x => ∃ n, x ∈ (skolemChain fs i n).1
  let SC : IrrationalCut → Prop := fun c => ∃ n, c ∈ (skolemChain fs i n).2
  have hSO_ind : ∀ ind ∈ axiomsInds fs, SO (i.individuals ind) := fun ind hind =>
    ⟨0, by simp [skolemChain, List.mem_map_of_mem hind]⟩
  have hSO_x0 : SO (i.individuals (.named "")) := ⟨0, by simp [skolemChain]⟩
  have hSC_lit : ∀ l ∈ lits, ∀ c : IrrationalCut, i.embedValue (.inr c) = i.literalValue l → SC c := by
    intro l hl c hc
    refine ⟨0, ?_⟩
    simp only [skolemChain, List.mem_flatMap]
    exact ⟨l, hl, hc ▸ mem_extractCut i c⟩
  -- 2. Countable signature-preserving injection ψ : { c // SC c } ↪ { q // isProperIrr q }
  obtain ⟨encC, hencC⟩ := countable_of_list_chain (fun n => (skolemChain fs i n).2)
  obtain ⟨ψ, hψ_inj, hψ_sig⟩ := exists_sigPreserving_toRat qs SC encC hencC
  -- 3. For each proper irrational anchor q, an infinite cell of `IrrationalCut`s in `i` with
  --    the same `ratSig qs q`, avoiding `litImgs`.
  have hratCell : ∀ q : Rat,
      ∃ (seq : Nat → IrrationalCut) (τ : List Bool),
        (∀ m n, seq m = seq n → m = n) ∧
        (∀ n, cutSig qs (seq n) = ratSig qs q) ∧
        (∀ N : Nat, ∃ n ≥ N, i.embedValue (.inr (seq n)) ∉ litImgs ∧
          tagOf (i.embedValue (.inr (seq n))) = τ) := by
    intro q
    obtain ⟨seq, hseq_inj, hseq_sig⟩ := cutSeq_of_rat q qs
    have hemb_inj : ∀ m n, i.embedValue (.inr (seq m)) = i.embedValue (.inr (seq n)) → m = n :=
      fun m n h => hseq_inj m n (Sum.inr.inj (i.embedValue_injective h))
    obtain ⟨τ, _, hτ_inf⟩ := pigeonhole_infinite (fun n => i.embedValue (.inr (seq n)))
      hemb_inj litImgs (allBoolLists customs.length) tagOf (fun n => htag_mem _)
    exact ⟨seq, τ, hseq_inj, hseq_sig, hτ_inf⟩
  let repRat : Rat → i.Data := fun q =>
    let seq := Classical.choose (hratCell q)
    let h1 := Classical.choose_spec (hratCell q)
    let hinf := (Classical.choose_spec h1).2.2
    i.embedValue (.inr (seq (Classical.choose (hinf 0))))
  have hrepRat_tag : ∀ q, tagOf (repRat q) = Classical.choose (Classical.choose_spec (hratCell q)) := by
    intro q
    exact (Classical.choose_spec ((Classical.choose_spec (Classical.choose_spec (hratCell q))).2.2 0)).2.2
  -- 4. Build `j.Object`, `j.Data`, `SubData`, and `mapData : SubData → j.Data`
  let JObj := { x : i.Object // SO x }
  let NonCut := { y : i.Data // ∀ c : IrrationalCut, i.embedValue (.inr c) ≠ y }
  let JData := NonCut ⊕ { q : Rat // isProperIrr q }
  let inSubData (y : i.Data) : Prop := ∀ c : IrrationalCut, i.embedValue (.inr c) = y → SC c
  let SubData := { y : i.Data // inSubData y }
  let mapData : SubData → JData := fun y =>
    if h : ∃ c : IrrationalCut, i.embedValue (.inr c) = y.1 then
      .inr (ψ ⟨Classical.choose h, y.2 _ (Classical.choose_spec h)⟩)
    else
      .inl ⟨y.1, fun c he => h ⟨c, he⟩⟩
  have hmapData_inj : ∀ {y₁ y₂ : SubData}, mapData y₁ = mapData y₂ → y₁ = y₂ := by
    intro y₁ y₂ heq
    dsimp only [mapData] at heq
    split at heq <;> split at heq
    · rename_i h1 h2
      have hc : Classical.choose h1 = Classical.choose h2 :=
        congrArg Subtype.val (hψ_inj _ _ (Sum.inr.inj heq))
      apply Subtype.ext
      exact (Classical.choose_spec h1).symm.trans ((congrArg (fun c => i.embedValue (.inr c)) hc).trans (Classical.choose_spec h2))
    · cases heq
    · cases heq
    · have hinl := Sum.inl.inj heq
      exact Subtype.ext (congrArg (fun x : NonCut => x.1) hinl)
  have hmapData_cut : ∀ (c : IrrationalCut) (hc : SC c),
      mapData ⟨i.embedValue (.inr c), fun c' he =>
        (Sum.inr.inj (i.embedValue_injective he)) ▸ hc⟩ = .inr (ψ ⟨c, hc⟩) := by
    intro c hc
    have hex : ∃ c' : IrrationalCut, i.embedValue (.inr c') = i.embedValue (.inr c) := ⟨c, rfl⟩
    simp only [mapData, hex, ↓reduceDIte]
    have hceq : Classical.choose hex = c := Sum.inr.inj (i.embedValue_injective (Classical.choose_spec hex))
    exact congrArg (fun x => Sum.inr (ψ x)) (Subtype.ext hceq)
  have hmapData_nonCut : ∀ (y : i.Data) (h : ∀ c : IrrationalCut, i.embedValue (.inr c) ≠ y),
      mapData ⟨y, fun c he => (h c he).elim⟩ = .inl ⟨y, h⟩ := by
    intro y h
    have hne : ¬ ∃ c : IrrationalCut, i.embedValue (.inr c) = y := by
      rintro ⟨c, hc⟩; exact h c hc
    simp only [mapData, hne, ↓reduceDIte]
  -- 5. Build `j.embedValue : Value → JData`
  let jEmbed : Value → JData
    | .irrational q =>
      if hq : isProperIrr q then .inr ⟨q, hq⟩
      else .inl ⟨i.embedValue (.inl (.irrational q)), fun c he => by
        have := i.embedValue_injective he; cases this⟩
    | v => .inl ⟨i.embedValue (.inl v), fun c he => by
        have := i.embedValue_injective he; cases this⟩
  have hjEmbed_eq : ∀ v : Value,
      (∃ (q : Rat) (hq : isProperIrr q), v = .irrational q ∧ jEmbed v = .inr ⟨q, hq⟩) ∨
      ∃ hnc, jEmbed v = .inl ⟨i.embedValue (.inl v), hnc⟩ := by
    intro v
    cases v with
    | irrational q =>
      by_cases hq : isProperIrr q
      · exact .inl ⟨q, hq, rfl, by simp [jEmbed, hq]⟩
      · exact .inr ⟨(fun c he => by cases i.embedValue_injective he), by simp [jEmbed, hq]⟩
    | _ => exact .inr ⟨(fun c he => by cases i.embedValue_injective he), by simp [jEmbed]⟩
  have hjEmbed_inj : ∀ {v w : Value}, jEmbed v = jEmbed w → v = w := by
    intro v w heq
    rcases hjEmbed_eq v with ⟨q₁, hq₁, rfl, hv⟩ | ⟨_, hv⟩ <;>
    rcases hjEmbed_eq w with ⟨q₂, hq₂, rfl, hw⟩ | ⟨_, hw⟩ <;>
    rw [hv, hw] at heq
    · exact congrArg Value.irrational (congrArg Subtype.val (Sum.inr.inj heq))
    · cases heq
    · cases heq
    · exact Sum.inl.inj (i.embedValue_injective (congrArg Subtype.val (Sum.inl.inj heq)))
  have hjEmbed_ordinary : ∀ v : Value, v.isIrrationalWitness = false →
      ∃ hnc, jEmbed v = mapData ⟨i.embedValue (.inl v), hnc⟩ := by
    intro v hv
    have hnc : ∀ c : IrrationalCut, i.embedValue (.inr c) ≠ i.embedValue (.inl v) :=
      fun c he => by cases i.embedValue_injective he
    refine ⟨fun c he => (hnc c he).elim, ?_⟩
    rw [hmapData_nonCut _ hnc]
    cases v <;> simp [Value.isIrrationalWitness] at hv ⊢ <;> rfl
  -- 6. Build `j : Interpretation datatypeMap`
  let jDatatypes : IRI → JData → Prop := fun r y' =>
    if r = literalDatatype then True
    else if datatypeMap.builtin r then ∃ v, valueSpace r v ∧ jEmbed v = y'
    else if h : ∃ y : SubData, mapData y = y' then i.datatypes r (Classical.choose h).1
    else match y' with
      | .inl ⟨y, _⟩ => i.datatypes r y
      | .inr ⟨q, _⟩ => i.datatypes r (repRat q)
  let jDataProps : IRI → JObj → JData → Prop := fun p x y' =>
    if h : ∃ y : SubData, mapData y = y' then i.dataProperties p x.1 (Classical.choose h).1
    else isUniversalDataProp i p
  let jInds : Individual → JObj := fun ind =>
    if h : SO (i.individuals ind) then ⟨i.individuals ind, h⟩
    else ⟨i.individuals (.named ""), hSO_x0⟩
  let jLit : Literal → JData := fun l =>
    if h : inSubData (i.literalValue l) then mapData ⟨i.literalValue l, h⟩
    else .inl ⟨i.embedValue (.inl (.number 0)), fun c he => by cases i.embedValue_injective he⟩
  let j : Interpretation datatypeMap := {
    Object := JObj
    objectNonempty := ⟨⟨i.individuals (.named ""), hSO_x0⟩⟩
    Data := JData
    dataNonempty := ⟨.inl ⟨i.embedValue (.inl (.number 0)), fun c he => by cases i.embedValue_injective he⟩⟩
    embedValue := jEmbed
    embedValue_injective := hjEmbed_inj
    classes := fun c x => i.classes c x.1
    objectProperties := fun r x y => i.objectProperties r x.1 y.1
    dataProperties := jDataProps
    individuals := jInds
    datatypes := jDatatypes
    literalValue := jLit
    lexicalAgreement := fun l v hl => by
      have hreal := i.lexicalAgreement l (.inl v) (realDatatypeMap_lexical l v hl)
      have hsub : inSubData (i.literalValue l) := fun c he => by
        rw [hreal] at he; cases i.embedValue_injective he
      simp only [jLit, hsub, ↓reduceDIte]
      obtain ⟨hnc, hje⟩ := hjEmbed_ordinary v (decodeLiteral_not_witness hl)
      rw [hje]
      congr 1; exact Subtype.ext hreal
    named := fun x => i.named x.1
    namedIndividual := fun a => by
      dsimp only [jInds]
      split
      · exact i.namedIndividual a
      · exact i.namedIndividual ""
    thingExt := fun x => i.thingExt x.1
    nothingExt := fun x => i.nothingExt x.1
    topObjectExt := fun x y => i.topObjectExt x.1 y.1
    bottomObjectExt := fun x y => i.bottomObjectExt x.1 y.1
    topDataExt := fun x y' => by
      dsimp only [jDataProps]
      split
      · exact i.topDataExt x.1 _
      · exact fun x₀ y₀ => i.topDataExt x₀ y₀
    bottomDataExt := fun x y' => by
      dsimp only [jDataProps]
      split
      · exact i.bottomDataExt x.1 _
      · intro hu
        obtain ⟨x₀⟩ := i.objectNonempty
        obtain ⟨y₀⟩ := i.dataNonempty
        exact i.bottomDataExt x₀ y₀ (hu x₀ y₀)
    literalDatatypeExt := fun y' => by simp [jDatatypes]
    datatypeAgreement := fun r hr y' => by
      have hne : r ≠ literalDatatype := fun h => datatypeMap.literal_not_builtin (h ▸ hr)
      change jDatatypes r y' ↔ _
      simp only [jDatatypes, hne, hr, ↓reduceIte]
      rfl
  }
  -- 7. Helper lemmas on `j`
  have hjDataProps_map : ∀ p (x : JObj) (y : SubData),
      j.dataProperties p x (mapData y) ↔ i.dataProperties p x.1 y.1 := by
    intro p x y
    change jDataProps p x (mapData y) ↔ _
    have hex : ∃ y' : SubData, mapData y' = mapData y := ⟨y, rfl⟩
    simp only [jDataProps, hex, ↓reduceDIte]
    rw [hmapData_inj (Classical.choose_spec hex)]
  have hjDataProps_extra : ∀ p (x : JObj) (y' : JData), (∀ y : SubData, mapData y ≠ y') →
      (j.dataProperties p x y' ↔ isUniversalDataProp i p) := by
    intro p x y' hne
    change jDataProps p x y' ↔ _
    have hnot : ¬ ∃ y : SubData, mapData y = y' := by rintro ⟨y, hy⟩; exact hne y hy
    simp only [jDataProps, hnot, ↓reduceDIte]
  have hjLit_eq : ∀ (l : Literal) (hl : l ∈ lits), j.literalValue l = mapData ⟨i.literalValue l, hSC_lit l hl⟩ := by
    intro l hl
    change jLit l = _
    have hsub : inSubData (i.literalValue l) := hSC_lit l hl
    simp only [jLit, hsub, ↓reduceDIte]
  have hjDatatypes_map : ∀ r (y : SubData), j.datatypes r (mapData y) ↔ i.datatypes r y.1 := by
    intro r y
    change jDatatypes r (mapData y) ↔ _
    by_cases hlit : r = literalDatatype
    · subst hlit; simp [jDatatypes, i.literalDatatypeExt]
    · by_cases hbi : datatypeMap.builtin r
      · simp only [jDatatypes, hlit, hbi, ↓reduceIte, i.datatypeAgreement r hbi]
        constructor
        · rintro ⟨v, hv, he⟩
          rcases hjEmbed_eq v with ⟨q, hq, rfl, hjv⟩ | ⟨hnc, hjv⟩
          · rw [hjv] at he
            dsimp only [mapData] at he
            split at he
            · rename_i hex
              exact ⟨.inr (Classical.choose hex), (proxyValueSpace_iff (c := Classical.choose hex) hq).mp hv, Classical.choose_spec hex⟩
            · cases he
          · rw [hjv] at he
            have hord : v.isIrrationalWitness = false := by
              cases v with
              | irrational q =>
                have hnotp : ¬ isProperIrr q := by
                  intro hq
                  have : jEmbed (.irrational q) = .inr ⟨q, hq⟩ := by simp [jEmbed, hq]
                  rw [hjv] at this; cases this
                exact (improper_no_valueSpace hnotp r hv).elim
              | _ => rfl
            have he2 : mapData ⟨i.embedValue (.inl v), fun c hc => (hnc c hc).elim⟩ = mapData y := by
              rw [hmapData_nonCut _ hnc]; exact he
            exact ⟨.inl v, ⟨hord, hv⟩, congrArg Subtype.val (hmapData_inj he2)⟩
        · rintro ⟨v, hv, he⟩
          cases v with
          | inl v =>
            have hord : v.isIrrationalWitness = false := hv.1
            obtain ⟨hnc, hjv⟩ := hjEmbed_ordinary v hord
            have hy : y = ⟨i.embedValue (.inl v), hnc⟩ := Subtype.ext he.symm
            rw [hy]
            exact ⟨v, hv.2, hjv⟩
          | inr c =>
            have hc : SC c := y.2 c he
            have hy : y = ⟨i.embedValue (.inr c), fun c' h' => (Sum.inr.inj (i.embedValue_injective h')) ▸ hc⟩ :=
              Subtype.ext he.symm
            rw [hy, hmapData_cut c hc]
            have hqp : isProperIrr (ψ ⟨c, hc⟩).1 := (ψ ⟨c, hc⟩).2
            exact ⟨.irrational (ψ ⟨c, hc⟩).1, (proxyValueSpace_iff (c := c) hqp).mpr hv,
              by simp [jEmbed, hqp]⟩
      · have hex : ∃ y' : SubData, mapData y' = mapData y := ⟨y, rfl⟩
        simp only [jDatatypes, hlit, hbi, ↓reduceIte, hex, ↓reduceDIte]
        rw [hmapData_inj (Classical.choose_spec hex)]
  have hjFacet_map : ∀ t f (y : SubData),
      (∀ r, decodeLiteral f.bound = some (.number r) → r ∈ qs) →
      (facetHolds j t f (mapData y) ↔ facetHolds i t f y.1) := by
    intro t f y hqs
    constructor
    · rintro ⟨b₀, v, hlb₀, hfs, he⟩
      change jEmbed v = mapData y at he
      rcases hjEmbed_eq v with ⟨q, hq, rfl, hjv⟩ | ⟨hnc, hjv⟩
      · rw [hjv] at he
        dsimp only [mapData] at he
        split at he
        · rename_i hex
          have hqeq : q = (ψ ⟨Classical.choose hex, y.2 _ (Classical.choose_spec hex)⟩).1 :=
            congrArg Subtype.val (Sum.inr.inj he)
          subst hqeq
          have hobs : ∀ r, b₀ = .number r →
              (r ≤ (ψ ⟨Classical.choose hex, y.2 _ (Classical.choose_spec hex)⟩).1 ↔ (Classical.choose hex).lower r) := by
            intro r hr
            have hr_mem : r ∈ qs := hqs r (hr ▸ hlb₀)
            exact ratSig_eq_cutSig_iff.mp (hψ_sig ⟨Classical.choose hex, y.2 _ (Classical.choose_spec hex)⟩) r hr_mem
          exact ⟨.inl b₀, .inr (Classical.choose hex), realDatatypeMap_lexical _ _ hlb₀,
            (proxyFacet_iff hq hobs).mp hfs, Classical.choose_spec hex⟩
        · cases he
      · rw [hjv] at he
        have hord : v.isIrrationalWitness = false := by
          cases v with
          | irrational q =>
            have hnotp : ¬ isProperIrr q := by
              intro hq
              have : jEmbed (.irrational q) = .inr ⟨q, hq⟩ := by simp [jEmbed, hq]
              rw [hjv] at this; cases this
            exact (improper_no_facetSpace hnotp t f.name b₀ hfs).elim
          | _ => rfl
        have he2 : mapData ⟨i.embedValue (.inl v), fun c hc => (hnc c hc).elim⟩ = mapData y := by
          rw [hmapData_nonCut _ hnc]; exact he
        exact ⟨.inl b₀, .inl v, realDatatypeMap_lexical _ _ hlb₀, ⟨hord, hfs⟩,
          congrArg Subtype.val (hmapData_inj he2)⟩
    · rintro ⟨b, v, hlb, hfs, he⟩
      obtain ⟨b₀, hlb₀, rfl⟩ := Option.map_eq_some_iff.mp hlb
      cases v with
      | inl v =>
        have hord : v.isIrrationalWitness = false := hfs.1
        obtain ⟨hnc, hjv⟩ := hjEmbed_ordinary v hord
        have hy : y = ⟨i.embedValue (.inl v), hnc⟩ := Subtype.ext he.symm
        rw [hy]
        exact ⟨b₀, v, hlb₀, hfs.2, hjv⟩
      | inr c =>
        have hc : SC c := y.2 c he
        have hy : y = ⟨i.embedValue (.inr c), fun c' h' => (Sum.inr.inj (i.embedValue_injective h')) ▸ hc⟩ :=
          Subtype.ext he.symm
        rw [hy, hmapData_cut c hc]
        have hqp : isProperIrr (ψ ⟨c, hc⟩).1 := (ψ ⟨c, hc⟩).2
        have hobs : ∀ r, b₀ = .number r → (r ≤ (ψ ⟨c, hc⟩).1 ↔ c.lower r) := by
          intro r hr
          have hr_mem : r ∈ qs := hqs r (hr ▸ hlb₀)
          exact ratSig_eq_cutSig_iff.mp (hψ_sig ⟨c, hc⟩) r hr_mem
        exact ⟨b₀, .irrational (ψ ⟨c, hc⟩).1, hlb₀, (proxyFacet_iff hqp hobs).mpr hfs,
          by change jEmbed (.irrational (ψ ⟨c, hc⟩).1) = _; simp [jEmbed, hqp]⟩
  have hjDataHolds_map : ∀ D, drCovered qs lits customs D → ∀ (y : SubData),
      dataHolds j (mapData y) D ↔ dataHolds i y.1 D := by
    intro D hcov
    induction D with
    | datatype r => intro y; exact hjDatatypes_map r y
    | complement a ih => intro y; exact not_congr (ih (drCovered_of_comp hcov) y)
    | intersection a b iha ihb =>
      intro y; obtain ⟨ha, hb⟩ := drCovered_of_sub hcov
      exact and_congr (iha ha y) (ihb hb y)
    | union a b iha ihb =>
      intro y; obtain ⟨ha, hb⟩ := drCovered_of_union hcov
      exact or_congr (iha ha y) (ihb hb y)
    | oneOf ls =>
      intro y
      simp only [dataHolds]
      constructor
      · rintro ⟨l, hl, he⟩
        have hlm : l ∈ lits := hcov.2.1 l hl
        rw [hjLit_eq l hlm] at he
        exact ⟨l, hl, congrArg Subtype.val (hmapData_inj he)⟩
      · rintro ⟨l, hl, he⟩
        have hlm : l ∈ lits := hcov.2.1 l hl
        refine ⟨l, hl, ?_⟩
        rw [hjLit_eq l hlm]
        exact congrArg mapData (Subtype.ext he)
    | restriction t fs' =>
      intro y
      simp only [dataHolds]
      refine and_congr (hjDatatypes_map t y) (forall_congr' fun f => imp_congr_right fun hf => ?_)
      apply hjFacet_map t f y
      intro r hr
      exact hcov.1 r (List.mem_filterMap.mpr ⟨f, hf, by simp [hr]⟩)
  -- 8. Every extra element `y'` (not in range of `mapData`) matches an infinite sequence in `i`.
  have hjExtra_inf : ∀ y' : JData, (∀ y : SubData, mapData y ≠ y') →
      ∃ (seq : Nat → i.Data), (∀ m n, seq m = seq n → m = n) ∧
        ∀ N : Nat, ∃ n ≥ N, ∀ D, drCovered qs lits customs D →
          (dataHolds j y' D ↔ dataHolds i (seq n) D) := by
    intro y' hne
    have htag_eq : ∀ {y₁ y₂ : i.Data}, tagOf y₁ = tagOf y₂ →
        ∀ r ∈ customs, i.datatypes r y₁ ↔ i.datatypes r y₂ := by
      intro y₁ y₂ hEq r hr
      have haux : ∀ (cs : List IRI), cs.map (fun r => decide (i.datatypes r y₁)) =
          cs.map (fun r => decide (i.datatypes r y₂)) → ∀ r ∈ cs, i.datatypes r y₁ ↔ i.datatypes r y₂ := by
        intro cs
        induction cs with
        | nil => simp
        | cons a as ih =>
          intro hm r' hr'
          simp only [List.map_cons, List.cons.injEq] at hm
          rcases List.mem_cons.mp hr' with rfl | hr'
          · by_cases h1 : i.datatypes r' y₁ <;> by_cases h2 : i.datatypes r' y₂ <;> simp [h1, h2] at hm ⊢
          · exact ih hm.2 r' hr'
      exact haux customs hEq r hr
    cases y' with
    | inl y =>
      exact (hne ⟨y.1, fun c he => (y.2 c he).elim⟩ (hmapData_nonCut y.1 y.2)).elim
    | inr q =>
      let seqCut := Classical.choose (hratCell q.1)
      have h1 := Classical.choose_spec (hratCell q.1)
      have hspec := Classical.choose_spec h1
      have hseq_inj : ∀ m n, i.embedValue (.inr (seqCut m)) = i.embedValue (.inr (seqCut n)) → m = n :=
        fun m n h => hspec.1 m n (Sum.inr.inj (i.embedValue_injective h))
      refine ⟨fun n => i.embedValue (.inr (seqCut n)), hseq_inj, fun N => ?_⟩
      obtain ⟨n, hn, hnotlit, htag⟩ := hspec.2.2 N
      have hsig_n : cutSig qs (seqCut n) = ratSig qs q.1 := hspec.2.1 n
      refine ⟨n, hn, fun D hcov => ?_⟩
      have hdt : ∀ r, (¬ datatypeMap.builtin r → r ∈ customs) →
          (j.datatypes r (.inr q) ↔ i.datatypes r (i.embedValue (.inr (seqCut n)))) := by
        intro r hr
        change jDatatypes r (.inr q) ↔ _
        by_cases hlit : r = literalDatatype
        · subst hlit; simp [jDatatypes, i.literalDatatypeExt]
        · by_cases hbi : datatypeMap.builtin r
          · simp only [jDatatypes, hlit, hbi, ↓reduceIte, i.datatypeAgreement r hbi]
            constructor
            · rintro ⟨v, hv, he⟩
              rcases hjEmbed_eq v with ⟨q', hq', rfl, hjv⟩ | ⟨_, hjv⟩
              · exact ⟨.inr (seqCut n), (proxyValueSpace_iff (c := seqCut n) hq').mp hv, rfl⟩
              · rw [hjv] at he; cases he
            · rintro ⟨v, hv, he⟩
              have hve := i.embedValue_injective he; subst hve
              exact ⟨.irrational q.1, (proxyValueSpace_iff (c := seqCut n) q.2).mpr hv, by simp [jEmbed, q.2]⟩
          · have hnotmap : ¬ ∃ y : SubData, mapData y = (.inr q : JData) := by
              rintro ⟨y, hy⟩; exact hne y hy
            simp only [jDatatypes, hlit, hbi, ↓reduceIte, hnotmap, ↓reduceDIte]
            exact htag_eq ((hrepRat_tag q.1).trans htag.symm) r (hr hbi)
      induction D with
      | datatype r => exact hdt r (fun hbi => hcov.2.2 r (by simp [drDatatypes]) hbi)
      | complement a ih => exact not_congr (ih (drCovered_of_comp hcov))
      | intersection a b iha ihb =>
        obtain ⟨ha, hb⟩ := drCovered_of_sub hcov
        exact and_congr (iha ha) (ihb hb)
      | union a b iha ihb =>
        obtain ⟨ha, hb⟩ := drCovered_of_union hcov
        exact or_congr (iha ha) (ihb hb)
      | oneOf ls =>
        simp only [dataHolds]
        constructor
        · rintro ⟨l, hl, he⟩
          have hlm : l ∈ lits := hcov.2.1 l hl
          rw [hjLit_eq l hlm] at he
          exact (hne _ he).elim
        · rintro ⟨l, hl, he⟩
          exact (hnotlit (he ▸ List.mem_map_of_mem (hcov.2.1 l hl))).elim
      | restriction t fs' =>
        simp only [dataHolds]
        refine and_congr (hdt t (fun hbi => hcov.2.2 t (by simp [drDatatypes]) hbi))
          (forall_congr' fun f => imp_congr_right fun hf => ?_)
        have hobs : ∀ r, decodeLiteral f.bound = some (.number r) → (r ≤ q.1 ↔ (seqCut n).lower r) := by
          intro r hr
          have hr_mem : r ∈ qs := hcov.1 r (List.mem_filterMap.mpr ⟨f, hf, by simp [hr]⟩)
          exact ratSig_eq_cutSig_iff.mp hsig_n.symm r hr_mem
        constructor
        · rintro ⟨b₀, v, hlb₀, hfs, he⟩
          change jEmbed v = .inr q at he
          rcases hjEmbed_eq v with ⟨q', hq', rfl, hjv⟩ | ⟨_, hjv⟩
          · rw [hjv] at he
            have hqeq : q' = q.1 := congrArg Subtype.val (Sum.inr.inj he)
            subst hqeq
            exact ⟨.inl b₀, .inr (seqCut n), realDatatypeMap_lexical _ _ hlb₀,
              (proxyFacet_iff q.2 (fun r hr => hobs r (hr ▸ hlb₀))).mp hfs, rfl⟩
          · rw [hjv] at he; cases he
        · rintro ⟨b, v, hlb, hfs, he⟩
          obtain ⟨b₀, hlb₀, rfl⟩ := Option.map_eq_some_iff.mp hlb
          have hve := i.embedValue_injective he; subst hve
          exact ⟨b₀, .irrational q.1, hlb₀,
            (proxyFacet_iff q.2 (fun r hr => hobs r (hr ▸ hlb₀))).mpr hfs,
            by change jEmbed (.irrational q.1) = _; simp [jEmbed, q.2]⟩
  -- 9. Core equivalence for ANY anonymous assignment `assign : String → String → JObj`!
  have hMain : ∀ (assign : String → String → JObj), ∀ ax ∈ fs,
      axiomHolds (j.withAnonymous assign) ax ↔
      axiomHolds (i.withAnonymous (fun d k => (assign d k).1)) ax := by
    intro assign
    let jA := j.withAnonymous assign
    let iA := i.withAnonymous (fun d k => (assign d k).1)
    -- Find a single stage N_a containing all `(assign p.1 p.2).1` for `p ∈ anons`.
    obtain ⟨Na, hNa⟩ := exists_stage_of_list (fun n => (skolemChain fs i n).1)
      (fun hle x hx => skolemChain_mono_obj fs i hle hx)
      (anons.map fun p => (assign p.1 p.2).1)
      (fun x hx => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; exact (assign p.1 p.2).2)
    have hAnonMap : ∀ M ≥ Na, ∃ m ∈ allAnonMaps anons (skolemChain fs i M).1,
        ∀ d k, (d, k) ∈ anons → (applyAnonMap i m).individuals (.anonymous d k) = (assign d k).1 := by
      intro M hM
      obtain ⟨m, hm, hlook⟩ := mem_allAnonMaps anons (skolemChain fs i M).1
        (fun d k => (assign d k).1)
        (fun p hp => skolemChain_mono_obj fs i hM (hNa _ (List.mem_map_of_mem hp)))
      refine ⟨m, hm, fun d k hdk => ?_⟩
      simp only [applyAnonMap, Interpretation.withAnonymous, hlook (d, k) hdk]
    have hClassCongr : ∀ M ≥ Na, ∀ m ∈ allAnonMaps anons (skolemChain fs i M).1,
        (∀ d k, (d, k) ∈ anons → (applyAnonMap i m).individuals (.anonymous d k) = (assign d k).1) →
        ∀ C, (∀ ind ∈ ceInds C, ind ∈ axiomsInds fs) →
        ∀ x, classHolds (applyAnonMap i m) x C ↔ classHolds iA x C := by
      intro M _ m _ hagree C hCinds x
      apply classHolds_anon_congr i
      intro d k hdk
      have hin : (d, k) ∈ anons := List.mem_filterMap.mpr ⟨.anonymous d k, hCinds _ hdk, rfl⟩
      exact hagree d k hin
    have hdh_jA : ∀ y' D, dataHolds jA y' D ↔ dataHolds j y' D := dataHolds_withAnonymous j assign
    have hdh_iA : ∀ y D, dataHolds iA y D ↔ dataHolds i y D :=
      dataHolds_withAnonymous i (fun d k => (assign d k).1)
    -- Helper: `classHolds jA x C ↔ classHolds iA x.1 C` for any `C ∈ axiomsClassExprs fs`!
    have hInd_eq : ∀ ind ∈ axiomsInds fs, (jA.individuals ind).1 = iA.individuals ind := by
      intro ind hind
      cases ind with
      | named a =>
        change (jInds (.named a)).1 = i.individuals (.named a)
        simp only [jInds, hSO_ind (.named a) hind, ↓reduceDIte]
      | anonymous d k => rfl
    have hSubExpr_closed : ∀ {C : ClassExpr},
        (C ∈ axiomsClassExprs fs) →
        ceCovered qs lits customs C ∧ (∀ ind ∈ ceInds C, ind ∈ axiomsInds fs) := by
      intro C hC
      obtain ⟨ax, hax, hCax⟩ := List.mem_flatMap.mp hC
      have hsub_ep : ∀ C' C'', C'' ∈ ceSubExprs C' → ∀ b ∈ ceEndpoints C'', b ∈ ceEndpoints C' := by
        intro C'; induction C' with
        | named _ | oneOf _ | objectValue _ _ | objectSelf _
        | dataSome _ _ | dataAll _ _ | dataValue _ _
        | dataMin _ _ _ | dataMax _ _ _ | dataExact _ _ _ =>
          intro C'' h b hb; simp [ceSubExprs] at h; subst h; exact hb
        | complement a ih | objectSome _ a ih | objectAll _ a ih
        | objectMin _ _ a ih | objectMax _ _ a ih | objectExact _ _ a ih =>
          intro C'' h b hb
          rcases List.mem_cons.mp h with rfl | h'
          · exact hb
          · exact ih C'' h' b hb
        | intersection a b iha ihb | union a b iha ihb =>
          intro C'' h b' hb'
          rcases List.mem_cons.mp h with rfl | h'
          · exact hb'
          · rcases List.mem_append.mp h' with ha' | hb''
            · exact List.mem_append_left _ (iha C'' ha' b' hb')
            · exact List.mem_append_right _ (ihb C'' hb'' b' hb')
      have hsub_lit : ∀ C' C'', C'' ∈ ceSubExprs C' → ∀ l ∈ ceLiterals C'', l ∈ ceLiterals C' := by
        intro C'; induction C' with
        | named _ | oneOf _ | objectValue _ _ | objectSelf _
        | dataSome _ _ | dataAll _ _ | dataValue _ _
        | dataMin _ _ _ | dataMax _ _ _ | dataExact _ _ _ =>
          intro C'' h l hl; simp [ceSubExprs] at h; subst h; exact hl
        | complement a ih | objectSome _ a ih | objectAll _ a ih
        | objectMin _ _ a ih | objectMax _ _ a ih | objectExact _ _ a ih =>
          intro C'' h l hl
          rcases List.mem_cons.mp h with rfl | h'
          · exact hl
          · exact ih C'' h' l hl
        | intersection a b iha ihb | union a b iha ihb =>
          intro C'' h l hl
          rcases List.mem_cons.mp h with rfl | h'
          · exact hl
          · rcases List.mem_append.mp h' with ha' | hb''
            · exact List.mem_append_left _ (iha C'' ha' l hl)
            · exact List.mem_append_right _ (ihb C'' hb'' l hl)
      have hsub_dt : ∀ C' C'', C'' ∈ ceSubExprs C' → ∀ t ∈ ceDatatypes C'', t ∈ ceDatatypes C' := by
        intro C'; induction C' with
        | named _ | oneOf _ | objectValue _ _ | objectSelf _
        | dataSome _ _ | dataAll _ _ | dataValue _ _
        | dataMin _ _ _ | dataMax _ _ _ | dataExact _ _ _ =>
          intro C'' h t ht; simp [ceSubExprs] at h; subst h; exact ht
        | complement a ih | objectSome _ a ih | objectAll _ a ih
        | objectMin _ _ a ih | objectMax _ _ a ih | objectExact _ _ a ih =>
          intro C'' h t ht
          rcases List.mem_cons.mp h with rfl | h'
          · exact ht
          · exact ih C'' h' t ht
        | intersection a b iha ihb | union a b iha ihb =>
          intro C'' h t ht
          rcases List.mem_cons.mp h with rfl | h'
          · exact ht
          · rcases List.mem_append.mp h' with ha' | hb''
            · exact List.mem_append_left _ (iha C'' ha' t ht)
            · exact List.mem_append_right _ (ihb C'' hb'' t ht)
      have hsub_ind : ∀ C' C'', C'' ∈ ceSubExprs C' → ∀ ind ∈ ceInds C'', ind ∈ ceInds C' := by
        intro C'; induction C' with
        | named _ | oneOf _ | objectValue _ _ | objectSelf _
        | dataSome _ _ | dataAll _ _ | dataValue _ _
        | dataMin _ _ _ | dataMax _ _ _ | dataExact _ _ _ =>
          intro C'' h ind hind; simp [ceSubExprs] at h; subst h; exact hind
        | complement a ih | objectSome _ a ih | objectAll _ a ih
        | objectMin _ _ a ih | objectMax _ _ a ih | objectExact _ _ a ih =>
          intro C'' h ind hind
          rcases List.mem_cons.mp h with rfl | h'
          · exact hind
          · exact ih C'' h' ind hind
        | intersection a b iha ihb | union a b iha ihb =>
          intro C'' h ind hind
          rcases List.mem_cons.mp h with rfl | h'
          · exact hind
          · rcases List.mem_append.mp h' with ha' | hb''
            · exact List.mem_append_left _ (iha C'' ha' ind hind)
            · exact List.mem_append_right _ (ihb C'' hb'' ind hind)
      have hmem_ep : ∀ b ∈ axEndpoints ax, b ∈ qs := fun b hb => List.mem_flatMap.mpr ⟨ax, hax, hb⟩
      have hmem_lit : ∀ l ∈ axLiterals ax, l ∈ lits := fun l hl => List.mem_flatMap.mpr ⟨ax, hax, hl⟩
      have hmem_dt : ∀ t ∈ axDatatypes ax, ¬ supportedDatatype t = true → t ∈ customs :=
        fun t ht hns => List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨ax, hax, ht⟩, by simp [hns]⟩
      have hmem_ind : ∀ ind ∈ axInds ax, ind ∈ axiomsInds fs := fun ind hind => List.mem_flatMap.mpr ⟨ax, hax, hind⟩
      cases ax with
      | subClassOf a b =>
        rcases List.mem_append.mp hCax with hCa | hCb
        · exact ⟨⟨fun x hx => hmem_ep x (by simp [axEndpoints, hsub_ep a C hCa x hx]),
                  fun x hx => hmem_lit x (by simp [axLiterals, hsub_lit a C hCa x hx]),
                  fun x hx hn => hmem_dt x (by simp [axDatatypes, hsub_dt a C hCa x hx]) hn⟩,
                 fun ind hind => hmem_ind ind (by simp [axInds, hsub_ind a C hCa ind hind])⟩
        · exact ⟨⟨fun x hx => hmem_ep x (by simp [axEndpoints, hsub_ep b C hCb x hx]),
                  fun x hx => hmem_lit x (by simp [axLiterals, hsub_lit b C hCb x hx]),
                  fun x hx hn => hmem_dt x (by simp [axDatatypes, hsub_dt b C hCb x hx]) hn⟩,
                 fun ind hind => hmem_ind ind (by simp [axInds, hsub_ind b C hCb ind hind])⟩
      | equivalentClasses cs | disjointClasses cs | disjointUnion _ cs =>
        obtain ⟨c, hcm, hCc⟩ := List.mem_flatMap.mp hCax
        exact ⟨⟨fun x hx => hmem_ep x (List.mem_flatMap.mpr ⟨c, hcm, hsub_ep c C hCc x hx⟩),
                fun x hx => hmem_lit x (List.mem_flatMap.mpr ⟨c, hcm, hsub_lit c C hCc x hx⟩),
                fun x hx hn => hmem_dt x (List.mem_flatMap.mpr ⟨c, hcm, hsub_dt c C hCc x hx⟩) hn⟩,
               fun ind hind => hmem_ind ind (List.mem_flatMap.mpr ⟨c, hcm, hsub_ind c C hCc ind hind⟩)⟩
      | objectPropertyDomain _ c | objectPropertyRange _ c | dataPropertyDomain _ c
      | hasKey c _ _ =>
        exact ⟨⟨fun x hx => hmem_ep x (hsub_ep c C hCax x hx),
                fun x hx => hmem_lit x (hsub_lit c C hCax x hx),
                fun x hx hn => hmem_dt x (hsub_dt c C hCax x hx) hn⟩,
               fun ind hind => hmem_ind ind (hsub_ind c C hCax ind hind)⟩
      | classAssertion c a =>
        exact ⟨⟨fun x hx => hmem_ep x (hsub_ep c C hCax x hx),
                fun x hx => hmem_lit x (hsub_lit c C hCax x hx),
                fun x hx hn => hmem_dt x (hsub_dt c C hCax x hx) hn⟩,
               fun ind hind => hmem_ind ind (List.mem_cons_of_mem _ (hsub_ind c C hCax ind hind))⟩
      | _ => simp [axClassExprs] at hCax
    have hSubExpr_mem : ∀ C₁ C₂, C₁ ∈ axiomsClassExprs fs → C₂ ∈ ceSubExprs C₁ → C₂ ∈ axiomsClassExprs fs := by
      have htrans : ∀ C₁ C₂ C₃, C₂ ∈ ceSubExprs C₁ → C₃ ∈ ceSubExprs C₂ → C₃ ∈ ceSubExprs C₁ := by
        intro C₁; induction C₁ with
        | named _ | oneOf _ | objectValue _ _ | objectSelf _
        | dataSome _ _ | dataAll _ _ | dataValue _ _
        | dataMin _ _ _ | dataMax _ _ _ | dataExact _ _ _ =>
          intro C₂ C₃ h12 h23; simp [ceSubExprs] at h12; subst h12; exact h23
        | complement a ih | objectSome _ a ih | objectAll _ a ih
        | objectMin _ _ a ih | objectMax _ _ a ih | objectExact _ _ a ih =>
          intro C₂ C₃ h12 h23
          rcases List.mem_cons.mp h12 with rfl | h12'
          · exact h23
          · exact List.mem_cons_of_mem _ (ih C₂ C₃ h12' h23)
        | intersection a b iha ihb | union a b iha ihb =>
          intro C₂ C₃ h12 h23
          rcases List.mem_cons.mp h12 with rfl | h12'
          · exact h23
          · rcases List.mem_append.mp h12' with h1 | h2
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ (iha C₂ C₃ h1 h23))
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihb C₂ C₃ h2 h23))
      intro C₁ C₂ h1 h2
      obtain ⟨ax, hax, h1ax⟩ := List.mem_flatMap.mp h1
      refine List.mem_flatMap.mpr ⟨ax, hax, ?_⟩
      cases ax with
      | subClassOf a b =>
        rcases List.mem_append.mp h1ax with h | h
        · exact List.mem_append_left _ (htrans a C₁ C₂ h h2)
        · exact List.mem_append_right _ (htrans b C₁ C₂ h h2)
      | equivalentClasses cs | disjointClasses cs | disjointUnion _ cs =>
        obtain ⟨c, hcm, hc⟩ := List.mem_flatMap.mp h1ax
        exact List.mem_flatMap.mpr ⟨c, hcm, htrans c C₁ C₂ hc h2⟩
      | objectPropertyDomain _ c | objectPropertyRange _ c | dataPropertyDomain _ c
      | classAssertion c _ | hasKey c _ _ =>
        exact htrans c C₁ C₂ h1ax h2
      | _ => simp [axClassExprs] at h1ax
    -- Helper: skolem step membership for `skolemClassExpr`.
    have hSkolemClass_obj : ∀ (x : JObj) (C : ClassExpr), C ∈ axiomsClassExprs fs →
        ∃ (M : Nat) (m : List ((String × String) × i.Object)),
          M ≥ Na ∧ x.1 ∈ (skolemChain fs i M).1 ∧
          m ∈ allAnonMaps anons (skolemChain fs i M).1 ∧
          (∀ d k, (d, k) ∈ anons → (applyAnonMap i m).individuals (.anonymous d k) = (assign d k).1) ∧
          (∀ y ∈ (skolemClassExpr (applyAnonMap i m) x.1 C).1, SO y) ∧
          (∀ c ∈ (skolemClassExpr (applyAnonMap i m) x.1 C).2, SC c) := by
      intro x C hC
      obtain ⟨nx, hnx⟩ := x.2
      let M := max Na nx
      have hxM : x.1 ∈ (skolemChain fs i M).1 := skolemChain_mono_obj fs i (Nat.le_max_right Na nx) hnx
      obtain ⟨m, hm, hagree⟩ := hAnonMap M (Nat.le_max_left Na nx)
      refine ⟨M, m, Nat.le_max_left Na nx, hxM, hm, hagree, ?_, ?_⟩
      · intro y hy
        exact ⟨M + 1, mem_skolemChain_step_obj fs i M (mem_skolemStep_class_obj hm hxM hC hy)⟩
      · intro c hc
        exact ⟨M + 1, mem_skolemChain_step_cut fs i M (mem_skolemStep_class_cut hm hxM hC hc)⟩
    -- Prove `classHolds jA x C ↔ classHolds iA x.1 C` by structural induction on `C`!
    have hjClass : ∀ C, C ∈ axiomsClassExprs fs → ∀ x : JObj,
        classHolds jA x C ↔ classHolds iA x.1 C := by
      intro C
      induction C with
      | named _ => intro _ _; exact Iff.rfl
      | complement a ih =>
        intro hC x
        exact not_congr (ih (hSubExpr_mem _ a hC (by simp [ceSubExprs, self_mem_ceSubExprs])) x)
      | intersection a b iha ihb =>
        intro hC x
        exact and_congr
          (iha (hSubExpr_mem _ a hC (by simp [ceSubExprs, self_mem_ceSubExprs])) x)
          (ihb (hSubExpr_mem _ b hC (by simp [ceSubExprs, self_mem_ceSubExprs])) x)
      | union a b iha ihb =>
        intro hC x
        exact or_congr
          (iha (hSubExpr_mem _ a hC (by simp [ceSubExprs, self_mem_ceSubExprs])) x)
          (ihb (hSubExpr_mem _ b hC (by simp [ceSubExprs, self_mem_ceSubExprs])) x)
      | oneOf inds =>
        intro hC x
        have hinds := (hSubExpr_closed hC).2
        simp only [classHolds]
        constructor
        · rintro ⟨ind, hind, heq⟩
          exact ⟨ind, hind, by rw [← heq]; exact (hInd_eq ind (hinds ind hind)).symm⟩
        · rintro ⟨ind, hind, heq⟩
          exact ⟨ind, hind, Subtype.ext (by rw [hInd_eq ind (hinds ind hind)]; exact heq)⟩
      | objectValue r ind =>
        intro hC x
        have hinds := (hSubExpr_closed hC).2
        have heq := hInd_eq ind (hinds ind (by simp [ceInds]))
        cases r <;> (change i.objectProperties _ _ _ ↔ i.objectProperties _ _ _; rw [heq])
      | objectSelf r => intro _ _; cases r <;> exact Iff.rfl
      | objectSome r a ih =>
        intro hC x
        have ha : a ∈ axiomsClassExprs fs := hSubExpr_mem _ a hC (by simp [ceSubExprs, self_mem_ceSubExprs])
        constructor
        · rintro ⟨y, hr, hca⟩
          exact ⟨y.1, hr, (ih ha y).mp hca⟩
        · intro h
          obtain ⟨M, m, hM, _, hm, hagree, hSOw, _⟩ := hSkolemClass_obj x (.objectSome r a) hC
          have hcongr := hClassCongr M hM m hm hagree a (hSubExpr_closed ha).2
          have hex : ∃ y, objectHolds (applyAnonMap i m) r x.1 y ∧ classHolds (applyAnonMap i m) y a := by
            obtain ⟨y, hr, hca⟩ := h
            exact ⟨y, hr, (hcongr y).mpr hca⟩
          have hySO : SO (Classical.choose hex) := by
            apply hSOw
            dsimp only [skolemClassExpr]
            rw [dite_eq_left hex]
            exact List.mem_singleton_self _
          have hspec := Classical.choose_spec hex
          exact ⟨⟨Classical.choose hex, hySO⟩, hspec.1, (ih ha _).mpr ((hcongr _).mp hspec.2)⟩
      | objectAll r a ih =>
        intro hC x
        have ha : a ∈ axiomsClassExprs fs := hSubExpr_mem _ a hC (by simp [ceSubExprs, self_mem_ceSubExprs])
        constructor
        · intro hall y hr
          apply Classical.byContradiction
          intro hnot
          obtain ⟨M, m, hM, _, hm, hagree, hSOw, _⟩ := hSkolemClass_obj x (.objectAll r a) hC
          have hcongr := hClassCongr M hM m hm hagree a (hSubExpr_closed ha).2
          have hex : ∃ y, objectHolds (applyAnonMap i m) r x.1 y ∧ ¬ classHolds (applyAnonMap i m) y a :=
            ⟨y, hr, fun hc => hnot ((hcongr y).mp hc)⟩
          have hySO : SO (Classical.choose hex) := by
            apply hSOw
            dsimp only [skolemClassExpr]
            rw [dite_eq_left hex]
            exact List.mem_singleton_self _
          have hspec := Classical.choose_spec hex
          exact hspec.2 ((hcongr _).mpr ((ih ha ⟨_, hySO⟩).mp (hall ⟨_, hySO⟩ hspec.1)))
        · intro hall y hr
          exact (ih ha y).mpr (hall y.1 hr)
      | objectMin n r a ih =>
        intro hC x
        have ha : a ∈ axiomsClassExprs fs := hSubExpr_mem _ a hC (by simp [ceSubExprs, self_mem_ceSubExprs])
        constructor
        · rintro ⟨ys, hlen, hnd, hpy⟩
          refine ⟨ys.map Subtype.val, (List.length_map (f := Subtype.val) (as := ys)).trans hlen,
            hnd.map Subtype.val (fun u v hne heq => hne (Subtype.ext heq)), fun y hy => ?_⟩
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
          exact ⟨(hpy u hu).1, (ih ha u).mp (hpy u hu).2⟩
        · intro hat
          obtain ⟨M, m, hM, _, hm, hagree, hSOw, _⟩ := hSkolemClass_obj x (.objectMin n r a) hC
          have hcongr := hClassCongr M hM m hm hagree a (hSubExpr_closed ha).2
          have hatM : AtLeast n (fun y => objectHolds (applyAnonMap i m) r x.1 y ∧ classHolds (applyAnonMap i m) y a) := by
            obtain ⟨ys, hlen, hnd, hpy⟩ := hat
            exact ⟨ys, hlen, hnd, fun y hy => ⟨(hpy y hy).1, (hcongr y).mpr (hpy y hy).2⟩⟩
          let ws := Classical.choose hatM
          have hws := Classical.choose_spec hatM
          have hwsSO : ∀ y ∈ ws, SO y := fun y hy => by
            apply hSOw
            dsimp only [skolemClassExpr]
            exact List.mem_append_left _ (by rw [dite_eq_left hatM]; exact hy)
          let wsJ : List JObj := ws.pmap (fun y (hy : SO y) => (⟨y, hy⟩ : JObj)) hwsSO
          have hmap : wsJ.map Subtype.val = ws := by
            have aux : ∀ (l : List i.Object) (hl : ∀ y ∈ l, SO y),
                (l.pmap (fun y (hy : SO y) => (⟨y, hy⟩ : JObj)) hl).map Subtype.val = l := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons u us ih' =>
                intro hl
                simp only [List.pmap, List.map_cons]
                exact congrArg (u :: ·) (ih' (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
            exact aux ws hwsSO
          refine ⟨wsJ, (List.length_pmap (l := ws)).trans hws.1, ?_, fun u hu => ?_⟩
          · have hnodup_map : ∀ (l : List JObj), (l.map Subtype.val).Nodup → l.Nodup := by
              intro l; induction l with
              | nil => intro _; exact List.nodup_nil
              | cons u us ih' =>
                intro h
                obtain ⟨hnm, hnd'⟩ := List.nodup_cons.mp h
                exact List.nodup_cons.mpr ⟨fun hm => hnm (List.mem_map_of_mem hm), ih' hnd'⟩
            exact hnodup_map wsJ (hmap ▸ hws.2.1)
          · obtain ⟨y, hy, rfl⟩ := List.mem_pmap.mp hu
            exact ⟨(hws.2.2 y hy).1, (ih ha _).mpr ((hcongr y).mp (hws.2.2 y hy).2)⟩
      | objectMax n r a ih =>
        intro hC x
        have ha : a ∈ axiomsClassExprs fs := hSubExpr_mem _ a hC (by simp [ceSubExprs, self_mem_ceSubExprs])
        apply not_congr
        constructor
        · rintro ⟨ys, hlen, hnd, hpy⟩
          refine ⟨ys.map Subtype.val, (List.length_map (f := Subtype.val) (as := ys)).trans hlen,
            hnd.map Subtype.val (fun u v hne heq => hne (Subtype.ext heq)), fun y hy => ?_⟩
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
          exact ⟨(hpy u hu).1, (ih ha u).mp (hpy u hu).2⟩
        · intro hat
          obtain ⟨M, m, hM, _, hm, hagree, hSOw, _⟩ := hSkolemClass_obj x (.objectMax n r a) hC
          have hcongr := hClassCongr M hM m hm hagree a (hSubExpr_closed ha).2
          have hatM : AtLeast (n + 1) (fun y => objectHolds (applyAnonMap i m) r x.1 y ∧ classHolds (applyAnonMap i m) y a) := by
            obtain ⟨ys, hlen, hnd, hpy⟩ := hat
            exact ⟨ys, hlen, hnd, fun y hy => ⟨(hpy y hy).1, (hcongr y).mpr (hpy y hy).2⟩⟩
          let ws := Classical.choose hatM
          have hws := Classical.choose_spec hatM
          have hwsSO : ∀ y ∈ ws, SO y := fun y hy => by
            apply hSOw
            dsimp only [skolemClassExpr]
            exact List.mem_append_right _ (by rw [dite_eq_left hatM]; exact hy)
          let wsJ : List JObj := ws.pmap (fun y (hy : SO y) => (⟨y, hy⟩ : JObj)) hwsSO
          have hmap : wsJ.map Subtype.val = ws := by
            have aux : ∀ (l : List i.Object) (hl : ∀ y ∈ l, SO y),
                (l.pmap (fun y (hy : SO y) => (⟨y, hy⟩ : JObj)) hl).map Subtype.val = l := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons u us ih' =>
                intro hl
                simp only [List.pmap, List.map_cons]
                exact congrArg (u :: ·) (ih' (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
            exact aux ws hwsSO
          refine ⟨wsJ, (List.length_pmap (l := ws)).trans hws.1, ?_, fun u hu => ?_⟩
          · have hnodup_map : ∀ (l : List JObj), (l.map Subtype.val).Nodup → l.Nodup := by
              intro l; induction l with
              | nil => intro _; exact List.nodup_nil
              | cons u us ih' =>
                intro h
                obtain ⟨hnm, hnd'⟩ := List.nodup_cons.mp h
                exact List.nodup_cons.mpr ⟨fun hm => hnm (List.mem_map_of_mem hm), ih' hnd'⟩
            exact hnodup_map wsJ (hmap ▸ hws.2.1)
          · obtain ⟨y, hy, rfl⟩ := List.mem_pmap.mp hu
            exact ⟨(hws.2.2 y hy).1, (ih ha _).mpr ((hcongr y).mp (hws.2.2 y hy).2)⟩
      | objectExact n r a ih =>
        intro hC x
        have ha : a ∈ axiomsClassExprs fs := hSubExpr_mem _ a hC (by simp [ceSubExprs, self_mem_ceSubExprs])
        have hAt : ∀ k, (k = n ∨ k = n + 1) →
            (AtLeast k (fun y => objectHolds jA r x y ∧ classHolds jA y a) ↔
             AtLeast k (fun y => objectHolds iA r x.1 y ∧ classHolds iA y a)) := by
          intro k hk
          constructor
          · rintro ⟨ys, hlen, hnd, hpy⟩
            refine ⟨ys.map Subtype.val, (List.length_map (f := Subtype.val) (as := ys)).trans hlen,
              hnd.map Subtype.val (fun u v hne heq => hne (Subtype.ext heq)), fun y hy => ?_⟩
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
            exact ⟨(hpy u hu).1, (ih ha u).mp (hpy u hu).2⟩
          · intro hat
            obtain ⟨M, m, hM, _, hm, hagree, hSOw, _⟩ := hSkolemClass_obj x (.objectExact n r a) hC
            have hcongr := hClassCongr M hM m hm hagree a (hSubExpr_closed ha).2
            have hatM : AtLeast k (fun y => objectHolds (applyAnonMap i m) r x.1 y ∧ classHolds (applyAnonMap i m) y a) := by
              obtain ⟨ys, hlen, hnd, hpy⟩ := hat
              exact ⟨ys, hlen, hnd, fun y hy => ⟨(hpy y hy).1, (hcongr y).mpr (hpy y hy).2⟩⟩
            let ws := Classical.choose hatM
            have hws := Classical.choose_spec hatM
            have hwsSO : ∀ y ∈ ws, SO y := fun y hy => by
              apply hSOw
              dsimp only [skolemClassExpr]
              rcases hk with rfl | rfl
              · exact List.mem_append_left _ (by rw [dite_eq_left hatM]; exact hy)
              · exact List.mem_append_right _ (by rw [dite_eq_left hatM]; exact hy)
            let wsJ : List JObj := ws.pmap (fun y (hy : SO y) => (⟨y, hy⟩ : JObj)) hwsSO
            have hmap : wsJ.map Subtype.val = ws := by
              have aux : ∀ (l : List i.Object) (hl : ∀ y ∈ l, SO y),
                  (l.pmap (fun y (hy : SO y) => (⟨y, hy⟩ : JObj)) hl).map Subtype.val = l := by
                intro l; induction l with
                | nil => intro _; rfl
                | cons u us ih' =>
                  intro hl
                  simp only [List.pmap, List.map_cons]
                  exact congrArg (u :: ·) (ih' (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
              exact aux ws hwsSO
            refine ⟨wsJ, (List.length_pmap (l := ws)).trans hws.1, ?_, fun u hu => ?_⟩
            · have hnodup_map : ∀ (l : List JObj), (l.map Subtype.val).Nodup → l.Nodup := by
                intro l; induction l with
                | nil => intro _; exact List.nodup_nil
                | cons u us ih' =>
                  intro h
                  obtain ⟨hnm, hnd'⟩ := List.nodup_cons.mp h
                  exact List.nodup_cons.mpr ⟨fun hm => hnm (List.mem_map_of_mem hm), ih' hnd'⟩
              exact hnodup_map wsJ (hmap ▸ hws.2.1)
            · obtain ⟨y, hy, rfl⟩ := List.mem_pmap.mp hu
              exact ⟨(hws.2.2 y hy).1, (ih ha _).mpr ((hcongr y).mp (hws.2.2 y hy).2)⟩
        exact and_congr (hAt n (.inl rfl)) (not_congr (hAt (n + 1) (.inr rfl)))
      | dataSome r t =>
        intro hC x
        have hcov : drCovered qs lits customs t := (hSubExpr_closed hC).1
        constructor
        · rintro ⟨y', hp', hd'⟩
          have hd'j : dataHolds j y' t := (hdh_jA y' t).mp hd'
          by_cases hm : ∃ y : SubData, mapData y = y'
          · obtain ⟨y, rfl⟩ := hm
            exact ⟨y.1, (hjDataProps_map r x y).mp hp', (hdh_iA y.1 t).mpr ((hjDataHolds_map t hcov y).mp hd'j)⟩
          · have hnotm : ∀ y : SubData, mapData y ≠ y' := fun y he => hm ⟨y, he⟩
            have huniv : isUniversalDataProp i r := (hjDataProps_extra r x y' hnotm).mp hp'
            obtain ⟨seq, _, hinf⟩ := hjExtra_inf y' hnotm
            obtain ⟨n, _, hiff⟩ := hinf 0
            exact ⟨seq n, huniv x.1 (seq n), (hdh_iA (seq n) t).mpr ((hiff t hcov).mp hd'j)⟩
        · intro h
          obtain ⟨M, m, _, _, _, _, _, hSCw⟩ := hSkolemClass_obj x (.dataSome r t) hC
          have hex : ∃ y, (applyAnonMap i m).dataProperties r x.1 y ∧ dataHolds (applyAnonMap i m) y t := by
            obtain ⟨y, hp, hd⟩ := h
            exact ⟨y, hp, (dataHolds_withAnonymous i _ y t).mpr ((hdh_iA y t).mp hd)⟩
          have hySub : inSubData (Classical.choose hex) := fun c hc => by
            apply hSCw
            dsimp only [skolemClassExpr]
            rw [dite_eq_left hex]
            exact hc ▸ mem_extractCut i c
          have hspec := Classical.choose_spec hex
          exact ⟨mapData ⟨Classical.choose hex, hySub⟩,
            (hjDataProps_map r x ⟨_, hySub⟩).mpr hspec.1,
            (hdh_jA _ t).mpr ((hjDataHolds_map t hcov ⟨_, hySub⟩).mpr ((dataHolds_withAnonymous i _ _ t).mp hspec.2))⟩
      | dataAll r t =>
        intro hC x
        have hcov : drCovered qs lits customs t := (hSubExpr_closed hC).1
        constructor
        · intro hall y hp
          apply Classical.byContradiction
          intro hnot
          obtain ⟨M, m, _, _, _, _, _, hSCw⟩ := hSkolemClass_obj x (.dataAll r t) hC
          have hex : ∃ y, (applyAnonMap i m).dataProperties r x.1 y ∧ ¬ dataHolds (applyAnonMap i m) y t :=
            ⟨y, hp, fun hd => hnot ((hdh_iA y t).mpr ((dataHolds_withAnonymous i _ y t).mp hd))⟩
          have hySub : inSubData (Classical.choose hex) := fun c hc => by
            apply hSCw
            dsimp only [skolemClassExpr]
            rw [dite_eq_left hex]
            exact hc ▸ mem_extractCut i c
          have hspec := Classical.choose_spec hex
          exact hspec.2 ((dataHolds_withAnonymous i _ _ t).mpr
            ((hjDataHolds_map t hcov ⟨_, hySub⟩).mp ((hdh_jA _ t).mp
              (hall (mapData ⟨_, hySub⟩) ((hjDataProps_map r x ⟨_, hySub⟩).mpr hspec.1)))))
        · intro hall y' hp'
          by_cases hm : ∃ y : SubData, mapData y = y'
          · obtain ⟨y, rfl⟩ := hm
            exact (hdh_jA _ t).mpr ((hjDataHolds_map t hcov y).mpr
              ((hdh_iA y.1 t).mp (hall y.1 ((hjDataProps_map r x y).mp hp'))))
          · have hnotm : ∀ y : SubData, mapData y ≠ y' := fun y he => hm ⟨y, he⟩
            have huniv : isUniversalDataProp i r := (hjDataProps_extra r x y' hnotm).mp hp'
            obtain ⟨seq, _, hinf⟩ := hjExtra_inf y' hnotm
            obtain ⟨n, _, hiff⟩ := hinf 0
            exact (hdh_jA _ t).mpr ((hiff t hcov).mpr
              ((hdh_iA (seq n) t).mp (hall (seq n) (huniv x.1 (seq n)))))
      | dataValue r l =>
        intro hC x
        have hlm : l ∈ lits := (hSubExpr_closed hC).1.2.1 l (by simp [ceLiterals])
        change j.dataProperties r x (j.literalValue l) ↔ i.dataProperties r x.1 (i.literalValue l)
        rw [hjLit_eq l hlm]
        exact hjDataProps_map r x ⟨i.literalValue l, hSC_lit l hlm⟩
      | dataMin n r t =>
        intro hC x
        have hcov : drCovered qs lits customs t := (hSubExpr_closed hC).1
        constructor
        · rintro ⟨ys, hlen, hnd, hpy⟩
          by_cases hex : ∃ y' ∈ ys, ∀ y : SubData, mapData y ≠ y'
          · obtain ⟨y', hy'm, hnotm⟩ := hex
            have hp' := (hpy y' hy'm).1; have hd' := (hpy y' hy'm).2
            have huniv : isUniversalDataProp i r := (hjDataProps_extra r x y' hnotm).mp hp'
            obtain ⟨seq, hseq_inj, hinf⟩ := hjExtra_inf y' hnotm
            exact atLeast_of_infinite seq hseq_inj (fun y => iA.dataProperties r x.1 y ∧ dataHolds iA y t)
              (fun N => by
                obtain ⟨n, hn, hiff⟩ := hinf N
                exact ⟨n, hn, huniv x.1 (seq n), (hdh_iA _ t).mpr ((hiff t hcov).mp ((hdh_jA _ t).mp hd'))⟩) n
          · have hsurj : ∀ y' ∈ ys, ∃ y : SubData, mapData y = y' := fun y' hy' =>
              Classical.byContradiction fun hno => hex ⟨y', hy', fun y he => hno ⟨y, he⟩⟩
            have hpull : ∀ l : List JData, (∀ y' ∈ l, ∃ y : SubData, mapData y = y') →
                ∃ l₀ : List SubData, l₀.map mapData = l := by
              intro l; induction l with
              | nil => intro _; exact ⟨[], rfl⟩
              | cons a as ih =>
                intro h
                obtain ⟨y, hy⟩ := h a (List.mem_cons_self ..)
                obtain ⟨as₀, has₀⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
                exact ⟨y :: as₀, by simp [hy, has₀]⟩
            obtain ⟨ys₀, hys₀⟩ := hpull ys hsurj
            refine ⟨ys₀.map Subtype.val, ((List.length_map (f := Subtype.val) (as := ys₀)).trans ((List.length_map (f := mapData) (as := ys₀)).symm.trans ((congrArg List.length hys₀).trans hlen))), ?_, fun y hy => ?_⟩
            · have hnd0 : ys₀.Nodup := by
                rw [← hys₀] at hnd
                have hnodup_map : ∀ (l : List SubData), (l.map mapData).Nodup → l.Nodup := by
                  intro l; induction l with
                  | nil => intro _; exact List.nodup_nil
                  | cons a as ih =>
                    intro h
                    obtain ⟨hnm, hnd'⟩ := List.nodup_cons.mp h
                    exact List.nodup_cons.mpr ⟨fun hm => hnm (List.mem_map_of_mem hm), ih hnd'⟩
                exact hnodup_map ys₀ hnd
              exact hnd0.map Subtype.val (fun u v hne heq => hne (Subtype.ext heq))
            · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
              have hm : mapData u ∈ ys := hys₀ ▸ List.mem_map_of_mem hu
              have hp' := (hpy (mapData u) hm).1; have hd' := (hpy (mapData u) hm).2
              exact ⟨(hjDataProps_map r x u).mp hp',
                (hdh_iA u.1 t).mpr ((hjDataHolds_map t hcov u).mp ((hdh_jA _ t).mp hd'))⟩
        · intro hat
          obtain ⟨M, m, _, _, _, _, _, hSCw⟩ := hSkolemClass_obj x (.dataMin n r t) hC
          have hatM : AtLeast n (fun y => (applyAnonMap i m).dataProperties r x.1 y ∧ dataHolds (applyAnonMap i m) y t) := by
            obtain ⟨ys, hlen, hnd, hpy⟩ := hat
            exact ⟨ys, hlen, hnd, fun y hy => ⟨(hpy y hy).1, (dataHolds_withAnonymous i _ y t).mpr ((hdh_iA y t).mp (hpy y hy).2)⟩⟩
          let ws := Classical.choose hatM
          have hws := Classical.choose_spec hatM
          have hwsSub : ∀ y ∈ ws, inSubData y := fun y hy c hc => by
            apply hSCw
            dsimp only [skolemClassExpr]
            exact List.mem_append_left _ (by rw [dite_eq_left hatM]; exact List.mem_flatMap.mpr ⟨y, hy, hc ▸ mem_extractCut i c⟩)
          let wsJ : List JData := ws.pmap (fun y (hy : inSubData y) => mapData ⟨y, hy⟩) hwsSub
          refine ⟨wsJ, by rw [← hws.1]; exact List.length_pmap, ?_, fun y' hy' => ?_⟩
          · have hnd_pmap : ∀ (l : List i.Data) (hl : ∀ y ∈ l, inSubData y), l.Nodup →
                (l.pmap (fun y (hy : inSubData y) => mapData ⟨y, hy⟩) hl).Nodup := by
              intro l; induction l with
              | nil => intro _ _; exact List.nodup_nil
              | cons u us ih' =>
                intro hl hnd
                obtain ⟨hnm, hnd'⟩ := List.nodup_cons.mp hnd
                refine List.nodup_cons.mpr ⟨fun hm => ?_, ih' (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hnd'⟩
                obtain ⟨b, hb, heq⟩ := List.mem_pmap.mp hm
                have hba : b = u := congrArg Subtype.val (hmapData_inj heq)
                exact hnm (hba ▸ hb)
            exact hnd_pmap ws hwsSub hws.2.1
          · obtain ⟨y, hy, rfl⟩ := List.mem_pmap.mp hy'
            exact ⟨(hjDataProps_map r x ⟨y, hwsSub y hy⟩).mpr (hws.2.2 y hy).1,
              (hdh_jA _ t).mpr ((hjDataHolds_map t hcov ⟨y, hwsSub y hy⟩).mpr
                ((dataHolds_withAnonymous i _ y t).mp (hws.2.2 y hy).2))⟩
      | dataMax n r t =>
        intro hC x
        have hcov : drCovered qs lits customs t := (hSubExpr_closed hC).1
        apply not_congr
        constructor
        · rintro ⟨ys, hlen, hnd, hpy⟩
          by_cases hex : ∃ y' ∈ ys, ∀ y : SubData, mapData y ≠ y'
          · obtain ⟨y', hy'm, hnotm⟩ := hex
            have hp' := (hpy y' hy'm).1; have hd' := (hpy y' hy'm).2
            have huniv : isUniversalDataProp i r := (hjDataProps_extra r x y' hnotm).mp hp'
            obtain ⟨seq, hseq_inj, hinf⟩ := hjExtra_inf y' hnotm
            exact atLeast_of_infinite seq hseq_inj (fun y => iA.dataProperties r x.1 y ∧ dataHolds iA y t)
              (fun N => by
                obtain ⟨n, hn, hiff⟩ := hinf N
                exact ⟨n, hn, huniv x.1 (seq n), (hdh_iA _ t).mpr ((hiff t hcov).mp ((hdh_jA _ t).mp hd'))⟩) (n + 1)
          · have hsurj : ∀ y' ∈ ys, ∃ y : SubData, mapData y = y' := fun y' hy' =>
              Classical.byContradiction fun hno => hex ⟨y', hy', fun y he => hno ⟨y, he⟩⟩
            have hpull : ∀ l : List JData, (∀ y' ∈ l, ∃ y : SubData, mapData y = y') →
                ∃ l₀ : List SubData, l₀.map mapData = l := by
              intro l; induction l with
              | nil => intro _; exact ⟨[], rfl⟩
              | cons a as ih =>
                intro h
                obtain ⟨y, hy⟩ := h a (List.mem_cons_self ..)
                obtain ⟨as₀, has₀⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
                exact ⟨y :: as₀, by simp [hy, has₀]⟩
            obtain ⟨ys₀, hys₀⟩ := hpull ys hsurj
            refine ⟨ys₀.map Subtype.val, ((List.length_map (f := Subtype.val) (as := ys₀)).trans ((List.length_map (f := mapData) (as := ys₀)).symm.trans ((congrArg List.length hys₀).trans hlen))), ?_, fun y hy => ?_⟩
            · have hnd0 : ys₀.Nodup := by
                rw [← hys₀] at hnd
                have hnodup_map : ∀ (l : List SubData), (l.map mapData).Nodup → l.Nodup := by
                  intro l; induction l with
                  | nil => intro _; exact List.nodup_nil
                  | cons a as ih =>
                    intro h
                    obtain ⟨hnm, hnd'⟩ := List.nodup_cons.mp h
                    exact List.nodup_cons.mpr ⟨fun hm => hnm (List.mem_map_of_mem hm), ih hnd'⟩
                exact hnodup_map ys₀ hnd
              exact hnd0.map Subtype.val (fun u v hne heq => hne (Subtype.ext heq))
            · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
              have hm : mapData u ∈ ys := hys₀ ▸ List.mem_map_of_mem hu
              have hp' := (hpy (mapData u) hm).1; have hd' := (hpy (mapData u) hm).2
              exact ⟨(hjDataProps_map r x u).mp hp',
                (hdh_iA u.1 t).mpr ((hjDataHolds_map t hcov u).mp ((hdh_jA _ t).mp hd'))⟩
        · intro hat
          obtain ⟨M, m, _, _, _, _, _, hSCw⟩ := hSkolemClass_obj x (.dataMax n r t) hC
          have hatM : AtLeast (n + 1) (fun y => (applyAnonMap i m).dataProperties r x.1 y ∧ dataHolds (applyAnonMap i m) y t) := by
            obtain ⟨ys, hlen, hnd, hpy⟩ := hat
            exact ⟨ys, hlen, hnd, fun y hy => ⟨(hpy y hy).1, (dataHolds_withAnonymous i _ y t).mpr ((hdh_iA y t).mp (hpy y hy).2)⟩⟩
          let ws := Classical.choose hatM
          have hws := Classical.choose_spec hatM
          have hwsSub : ∀ y ∈ ws, inSubData y := fun y hy c hc => by
            apply hSCw
            dsimp only [skolemClassExpr]
            exact List.mem_append_right _ (by rw [dite_eq_left hatM]; exact List.mem_flatMap.mpr ⟨y, hy, hc ▸ mem_extractCut i c⟩)
          let wsJ : List JData := ws.pmap (fun y (hy : inSubData y) => mapData ⟨y, hy⟩) hwsSub
          refine ⟨wsJ, by rw [← hws.1]; exact List.length_pmap, ?_, fun y' hy' => ?_⟩
          · have hnd_pmap : ∀ (l : List i.Data) (hl : ∀ y ∈ l, inSubData y), l.Nodup →
                (l.pmap (fun y (hy : inSubData y) => mapData ⟨y, hy⟩) hl).Nodup := by
              intro l; induction l with
              | nil => intro _ _; exact List.nodup_nil
              | cons u us ih' =>
                intro hl hnd
                obtain ⟨hnm, hnd'⟩ := List.nodup_cons.mp hnd
                refine List.nodup_cons.mpr ⟨fun hm => ?_, ih' (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hnd'⟩
                obtain ⟨b, hb, heq⟩ := List.mem_pmap.mp hm
                have hba : b = u := congrArg Subtype.val (hmapData_inj heq)
                exact hnm (hba ▸ hb)
            exact hnd_pmap ws hwsSub hws.2.1
          · obtain ⟨y, hy, rfl⟩ := List.mem_pmap.mp hy'
            exact ⟨(hjDataProps_map r x ⟨y, hwsSub y hy⟩).mpr (hws.2.2 y hy).1,
              (hdh_jA _ t).mpr ((hjDataHolds_map t hcov ⟨y, hwsSub y hy⟩).mpr
                ((dataHolds_withAnonymous i _ y t).mp (hws.2.2 y hy).2))⟩
      | dataExact n r t =>
        intro hC x
        have hcov : drCovered qs lits customs t := (hSubExpr_closed hC).1
        have hAt : ∀ k, (k = n ∨ k = n + 1) →
            (AtLeast k (fun y' => jA.dataProperties r x y' ∧ dataHolds jA y' t) ↔
             AtLeast k (fun y => iA.dataProperties r x.1 y ∧ dataHolds iA y t)) := by
          intro k hk
          constructor
          · rintro ⟨ys, hlen, hnd, hpy⟩
            by_cases hex : ∃ y' ∈ ys, ∀ y : SubData, mapData y ≠ y'
            · obtain ⟨y', hy'm, hnotm⟩ := hex
              have hp' := (hpy y' hy'm).1; have hd' := (hpy y' hy'm).2
              have huniv : isUniversalDataProp i r := (hjDataProps_extra r x y' hnotm).mp hp'
              obtain ⟨seq, hseq_inj, hinf⟩ := hjExtra_inf y' hnotm
              exact atLeast_of_infinite seq hseq_inj (fun y => iA.dataProperties r x.1 y ∧ dataHolds iA y t)
                (fun N => by
                  obtain ⟨m', hm', hiff⟩ := hinf N
                  exact ⟨m', hm', huniv x.1 (seq m'), (hdh_iA _ t).mpr ((hiff t hcov).mp ((hdh_jA _ t).mp hd'))⟩) k
            · have hsurj : ∀ y' ∈ ys, ∃ y : SubData, mapData y = y' := fun y' hy' =>
                Classical.byContradiction fun hno => hex ⟨y', hy', fun y he => hno ⟨y, he⟩⟩
              have hpull : ∀ l : List JData, (∀ y' ∈ l, ∃ y : SubData, mapData y = y') →
                  ∃ l₀ : List SubData, l₀.map mapData = l := by
                intro l; induction l with
                | nil => intro _; exact ⟨[], rfl⟩
                | cons a as ih =>
                  intro h
                  obtain ⟨y, hy⟩ := h a (List.mem_cons_self ..)
                  obtain ⟨as₀, has₀⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
                  exact ⟨y :: as₀, by simp [hy, has₀]⟩
              obtain ⟨ys₀, hys₀⟩ := hpull ys hsurj
              refine ⟨ys₀.map Subtype.val, ((List.length_map (f := Subtype.val) (as := ys₀)).trans ((List.length_map (f := mapData) (as := ys₀)).symm.trans ((congrArg List.length hys₀).trans hlen))), ?_, fun y hy => ?_⟩
              · have hnd0 : ys₀.Nodup := by
                  rw [← hys₀] at hnd
                  have hnodup_map : ∀ (l : List SubData), (l.map mapData).Nodup → l.Nodup := by
                    intro l; induction l with
                    | nil => intro _; exact List.nodup_nil
                    | cons a as ih =>
                      intro h
                      obtain ⟨hnm, hnd'⟩ := List.nodup_cons.mp h
                      exact List.nodup_cons.mpr ⟨fun hm => hnm (List.mem_map_of_mem hm), ih hnd'⟩
                  exact hnodup_map ys₀ hnd
                exact hnd0.map Subtype.val (fun u v hne heq => hne (Subtype.ext heq))
              · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
                have hm : mapData u ∈ ys := hys₀ ▸ List.mem_map_of_mem hu
                have hp' := (hpy (mapData u) hm).1; have hd' := (hpy (mapData u) hm).2
                exact ⟨(hjDataProps_map r x u).mp hp',
                  (hdh_iA u.1 t).mpr ((hjDataHolds_map t hcov u).mp ((hdh_jA _ t).mp hd'))⟩
          · intro hat
            obtain ⟨M, m, _, _, _, _, _, hSCw⟩ := hSkolemClass_obj x (.dataExact n r t) hC
            have hatM : AtLeast k (fun y => (applyAnonMap i m).dataProperties r x.1 y ∧ dataHolds (applyAnonMap i m) y t) := by
              obtain ⟨ys, hlen, hnd, hpy⟩ := hat
              exact ⟨ys, hlen, hnd, fun y hy => ⟨(hpy y hy).1, (dataHolds_withAnonymous i _ y t).mpr ((hdh_iA y t).mp (hpy y hy).2)⟩⟩
            let ws := Classical.choose hatM
            have hws := Classical.choose_spec hatM
            have hwsSub : ∀ y ∈ ws, inSubData y := fun y hy c hc => by
              apply hSCw
              dsimp only [skolemClassExpr]
              rcases hk with rfl | rfl
              · exact List.mem_append_left _ (by rw [dite_eq_left hatM]; exact List.mem_flatMap.mpr ⟨y, hy, hc ▸ mem_extractCut i c⟩)
              · exact List.mem_append_right _ (by rw [dite_eq_left hatM]; exact List.mem_flatMap.mpr ⟨y, hy, hc ▸ mem_extractCut i c⟩)
            let wsJ : List JData := ws.pmap (fun y (hy : inSubData y) => mapData ⟨y, hy⟩) hwsSub
            refine ⟨wsJ, (List.length_pmap (l := ws)).trans hws.1, ?_, fun y' hy' => ?_⟩
            · have hnd_pmap : ∀ (l : List i.Data) (hl : ∀ y ∈ l, inSubData y), l.Nodup →
                  (l.pmap (fun y (hy : inSubData y) => mapData ⟨y, hy⟩) hl).Nodup := by
                intro l; induction l with
                | nil => intro _ _; exact List.nodup_nil
                | cons u us ih' =>
                  intro hl hnd
                  obtain ⟨hnm, hnd'⟩ := List.nodup_cons.mp hnd
                  refine List.nodup_cons.mpr ⟨fun hm => ?_, ih' (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hnd'⟩
                  obtain ⟨b, hb, heq⟩ := List.mem_pmap.mp hm
                  have hba : b = u := congrArg Subtype.val (hmapData_inj heq)
                  exact hnm (hba ▸ hb)
              exact hnd_pmap ws hwsSub hws.2.1
            · obtain ⟨y, hy, rfl⟩ := List.mem_pmap.mp hy'
              exact ⟨(hjDataProps_map r x ⟨y, hwsSub y hy⟩).mpr (hws.2.2 y hy).1,
                (hdh_jA _ t).mpr ((hjDataHolds_map t hcov ⟨y, hwsSub y hy⟩).mpr
                  ((dataHolds_withAnonymous i _ y t).mp (hws.2.2 y hy).2))⟩
        exact and_congr (hAt n (.inl rfl)) (not_congr (hAt (n + 1) (.inr rfl)))
    -- Helper: skolem counterexample membership at stage Na.
    obtain ⟨mA, hmA, hagreeA⟩ := hAnonMap Na (Nat.le_refl Na)
    have hSkolemAx_obj : ∀ ax ∈ fs, ∀ x ∈ (skolemAxiomCounterexample (applyAnonMap i mA) ax).1, SO x :=
      fun ax hax x hx => ⟨Na + 1, mem_skolemChain_step_obj fs i Na (mem_skolemStep_ax_obj hmA hax hx)⟩
    have hSkolemAx_cut : ∀ ax ∈ fs, ∀ c ∈ (skolemAxiomCounterexample (applyAnonMap i mA) ax).2, SC c :=
      fun ax hax c hc => ⟨Na + 1, mem_skolemChain_step_cut fs i Na (mem_skolemStep_ax_cut hmA hax hc)⟩
    -- Now prove `axiomHolds jA ax ↔ axiomHolds iA ax` for every `ax ∈ fs`!
    intro ax hax
    have hax_ep : ∀ b ∈ axEndpoints ax, b ∈ qs := fun b hb => List.mem_flatMap.mpr ⟨ax, hax, hb⟩
    have hax_lit : ∀ l ∈ axLiterals ax, l ∈ lits := fun l hl => List.mem_flatMap.mpr ⟨ax, hax, hl⟩
    have hax_dt : ∀ t ∈ axDatatypes ax, ¬ supportedDatatype t = true → t ∈ customs :=
      fun t ht hns => List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨ax, hax, ht⟩, by simp [hns]⟩
    have hax_ind : ∀ ind ∈ axInds ax, ind ∈ axiomsInds fs := fun ind hind => List.mem_flatMap.mpr ⟨ax, hax, hind⟩
    have hax_ce : ∀ C ∈ axClassExprs ax, C ∈ axiomsClassExprs fs := fun C hC => List.mem_flatMap.mpr ⟨ax, hax, hC⟩
    have hcongrA : ∀ C ∈ axiomsClassExprs fs, ∀ x, classHolds (applyAnonMap i mA) x C ↔ classHolds iA x C :=
      fun C hC => hClassCongr Na (Nat.le_refl Na) mA hmA hagreeA C (hSubExpr_closed hC).2
    cases ax with
    | subClassOf a b =>
      have ha : a ∈ axiomsClassExprs fs := hax_ce a (by simp [axClassExprs, self_mem_ceSubExprs])
      have hb : b ∈ axiomsClassExprs fs := hax_ce b (by simp [axClassExprs, self_mem_ceSubExprs])
      constructor
      · intro hj x hxa
        apply Classical.byContradiction; intro hnxb
        have hex : ∃ x, classHolds (applyAnonMap i mA) x a ∧ ¬ classHolds (applyAnonMap i mA) x b :=
          ⟨x, (hcongrA a ha x).mpr hxa, fun h => hnxb ((hcongrA b hb x).mp h)⟩
        have hxSO : SO (Classical.choose hex) := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hspec := Classical.choose_spec hex
        exact hspec.2 ((hcongrA b hb _).mpr ((hjClass b hb ⟨_, hxSO⟩).mp (hj ⟨_, hxSO⟩ ((hjClass a ha ⟨_, hxSO⟩).mpr ((hcongrA a ha _).mp hspec.1)))))
      · intro hi x hxa
        exact (hjClass b hb x).mpr (hi x.1 ((hjClass a ha x).mp hxa))
    | equivalentClasses cs =>
      have hcs : ∀ c ∈ cs, c ∈ axiomsClassExprs fs := fun c hcm =>
        hax_ce c (List.mem_flatMap.mpr ⟨c, hcm, self_mem_ceSubExprs c⟩)
      constructor
      · intro hj a ha b hb x
        apply Classical.byContradiction; intro hnot
        have hex : ∃ x, ¬ (classHolds (applyAnonMap i mA) x a ↔ classHolds (applyAnonMap i mA) x b) :=
          ⟨x, fun hiff => hnot ((hcongrA a (hcs a ha) x).symm.trans (hiff.trans (hcongrA b (hcs b hb) x)))⟩
        have hxSO : SO (Classical.choose hex) := by
          apply hSkolemAx_obj _ hax
          dsimp [skolemAxiomCounterexample]
          exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb,
            by split; { exact List.mem_singleton_self _ }; { contradiction }⟩⟩
        have hspec := Classical.choose_spec hex
        exact hspec ((hcongrA a (hcs a ha) _).trans (((hjClass a (hcs a ha) ⟨_, hxSO⟩).symm.trans
          ((hj a ha b hb ⟨_, hxSO⟩).trans (hjClass b (hcs b hb) ⟨_, hxSO⟩))).trans (hcongrA b (hcs b hb) _).symm))
      · intro hi a ha b hb x
        exact (hjClass a (hcs a ha) x).trans ((hi a ha b hb x.1).trans (hjClass b (hcs b hb) x).symm)
    | disjointClasses cs =>
      have hcs : ∀ c ∈ cs, c ∈ axiomsClassExprs fs := fun c hcm =>
        hax_ce c (List.mem_flatMap.mpr ⟨c, hcm, self_mem_ceSubExprs c⟩)
      have hdisj : ∀ a ∈ cs, ∀ b ∈ cs,
          (∀ x : JObj, ¬ (classHolds jA x a ∧ classHolds jA x b)) ↔
          (∀ x : i.Object, ¬ (classHolds iA x a ∧ classHolds iA x b)) := by
        intro a ha b hb
        constructor
        · rintro hj x ⟨h1, h2⟩
          have hex : ∃ x, classHolds (applyAnonMap i mA) x a ∧ classHolds (applyAnonMap i mA) x b :=
            ⟨x, (hcongrA a (hcs a ha) x).mpr h1, (hcongrA b (hcs b hb) x).mpr h2⟩
          have hxSO : SO (Classical.choose hex) := by
            apply hSkolemAx_obj _ hax
            dsimp [skolemAxiomCounterexample]
            exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb,
              by split; { exact List.mem_singleton_self _ }; { contradiction }⟩⟩
          have hspec := Classical.choose_spec hex
          exact hj ⟨_, hxSO⟩ ⟨(hjClass a (hcs a ha) _).mpr ((hcongrA a (hcs a ha) _).mp hspec.1),
            (hjClass b (hcs b hb) _).mpr ((hcongrA b (hcs b hb) _).mp hspec.2)⟩
        · rintro hi x ⟨h1, h2⟩
          exact hi x.1 ⟨(hjClass a (hcs a ha) x).mp h1, (hjClass b (hcs b hb) x).mp h2⟩
      have hpw : ∀ l : List ClassExpr, (∀ c ∈ l, c ∈ cs) →
          ((l.Pairwise fun a b => ∀ x : JObj, ¬ (classHolds jA x a ∧ classHolds jA x b)) ↔
           (l.Pairwise fun a b => ∀ x : i.Object, ¬ (classHolds iA x a ∧ classHolds iA x b))) := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a as ih =>
          intro hl
          simp only [List.pairwise_cons]
          exact and_congr
            (forall_congr' fun b => imp_congr_right fun hb =>
              hdisj a (hl a (List.mem_cons_self ..)) b (hl b (List.mem_cons_of_mem _ hb)))
            (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
      exact hpw cs (fun _ h => h)
    | disjointUnion h cs =>
      have hcs : ∀ c ∈ cs, c ∈ axiomsClassExprs fs := fun c hcm =>
        hax_ce c (List.mem_flatMap.mpr ⟨c, hcm, self_mem_ceSubExprs c⟩)
      have hdisj : ∀ a ∈ cs, ∀ b ∈ cs,
          (∀ x : JObj, ¬ (classHolds jA x a ∧ classHolds jA x b)) ↔
          (∀ x : i.Object, ¬ (classHolds iA x a ∧ classHolds iA x b)) := by
        intro a ha b hb
        constructor
        · rintro hj x ⟨h1, h2⟩
          have hex : ∃ x, classHolds (applyAnonMap i mA) x a ∧ classHolds (applyAnonMap i mA) x b :=
            ⟨x, (hcongrA a (hcs a ha) x).mpr h1, (hcongrA b (hcs b hb) x).mpr h2⟩
          have hxSO : SO (Classical.choose hex) := by
            apply hSkolemAx_obj _ hax
            dsimp [skolemAxiomCounterexample]
            exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb,
              by split; { exact List.mem_singleton_self _ }; { contradiction }⟩⟩)
          have hspec := Classical.choose_spec hex
          exact hj ⟨_, hxSO⟩ ⟨(hjClass a (hcs a ha) _).mpr ((hcongrA a (hcs a ha) _).mp hspec.1),
            (hjClass b (hcs b hb) _).mpr ((hcongrA b (hcs b hb) _).mp hspec.2)⟩
        · rintro hi x ⟨h1, h2⟩
          exact hi x.1 ⟨(hjClass a (hcs a ha) x).mp h1, (hjClass b (hcs b hb) x).mp h2⟩
      have hpw : ∀ l : List ClassExpr, (∀ c ∈ l, c ∈ cs) →
          ((l.Pairwise fun a b => ∀ x : JObj, ¬ (classHolds jA x a ∧ classHolds jA x b)) ↔
           (l.Pairwise fun a b => ∀ x : i.Object, ¬ (classHolds iA x a ∧ classHolds iA x b))) := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a as ih =>
          intro hl
          simp only [List.pairwise_cons]
          exact and_congr
            (forall_congr' fun b => imp_congr_right fun hb =>
              hdisj a (hl a (List.mem_cons_self ..)) b (hl b (List.mem_cons_of_mem _ hb)))
            (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
      refine and_congr ?_ (hpw cs (fun _ h => h))
      constructor
      · intro hj x
        apply Classical.byContradiction; intro hnot
        have hex : ∃ x, ¬ ((applyAnonMap i mA).classes h x ↔ ∃ c ∈ cs, classHolds (applyAnonMap i mA) x c) := by
          refine ⟨x, fun hiff => hnot (hiff.trans (exists_congr fun c => ?_))⟩
          constructor
          · rintro ⟨hcm, hc⟩; exact ⟨hcm, (hcongrA c (hcs c hcm) x).mp hc⟩
          · rintro ⟨hcm, hc⟩; exact ⟨hcm, (hcongrA c (hcs c hcm) x).mpr hc⟩
        have hxSO : SO (Classical.choose hex) := by
          apply hSkolemAx_obj _ hax
          dsimp [skolemAxiomCounterexample]
          exact List.mem_append_left _ (by split; { exact List.mem_singleton_self _ }; { contradiction })
        have hspec := Classical.choose_spec hex
        apply hspec
        refine (hj ⟨_, hxSO⟩).trans ?_
        constructor
        · rintro ⟨c, hcm, hc⟩; exact ⟨c, hcm, (hcongrA c (hcs c hcm) _).mpr ((hjClass c (hcs c hcm) _).mp hc)⟩
        · rintro ⟨c, hcm, hc⟩; exact ⟨c, hcm, (hjClass c (hcs c hcm) _).mpr ((hcongrA c (hcs c hcm) _).mp hc)⟩
      · intro hi x
        refine (hi x.1).trans ?_
        constructor
        · rintro ⟨c, hcm, hc⟩; exact ⟨c, hcm, (hjClass c (hcs c hcm) x).mpr hc⟩
        · rintro ⟨c, hcm, hc⟩; exact ⟨c, hcm, (hjClass c (hcs c hcm) x).mp hc⟩
    | subObjectProperty r s =>
      constructor
      · intro hj x y hr
        apply Classical.byContradiction; intro hns
        have hex : ∃ p : i.Object × i.Object, objectHolds (applyAnonMap i mA) r p.1 p.2 ∧ ¬ objectHolds (applyAnonMap i mA) s p.1 p.2 :=
          ⟨(x, y), hr, hns⟩
        have hxSO : SO (Classical.choose hex).1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hySO : SO (Classical.choose hex).2 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hspec := Classical.choose_spec hex
        exact hspec.2 (hj ⟨_, hxSO⟩ ⟨_, hySO⟩ hspec.1)
      · intro hi x y hr; exact hi x.1 y.1 hr
    | subObjectPropertyChain rs s =>
      have hrp_to : ∀ l (x y : JObj), rolePath jA l x y → rolePath iA l x.1 y.1 := by
        intro l; induction l with
        | nil => intro x y h; exact congrArg Subtype.val h
        | cons r rest ih =>
          rintro x y ⟨z, hr, hrest⟩
          exact ⟨z.1, hr, ih z y hrest⟩
      have hrp_in : ∀ l (x y : JObj), rolePathIn i SO l x.1 y.1 → rolePath jA l x y := by
        intro l; induction l with
        | nil => intro x y h; exact Subtype.ext h
        | cons r rest ih =>
          rintro x y ⟨z, hzSO, hr, hrest⟩
          exact ⟨⟨z, hzSO⟩, hr, ih ⟨z, hzSO⟩ y hrest⟩
      have hrp_anon : ∀ (a' : String → String → i.Object) (l : List ObjectProperty) (x y : i.Object),
          rolePath (i.withAnonymous a') l x y ↔ rolePath i l x y := by
        intro a' l; induction l with
        | nil => intro _ _; exact Iff.rfl
        | cons r rest ih => intro x y; exact exists_congr fun z => and_congr Iff.rfl (ih z y)
      have hchain_mem : rs ∈ axiomsRoleChains fs :=
        List.mem_filterMap.mpr ⟨.subObjectPropertyChain rs s, hax, rfl⟩
      constructor
      · intro hj x y hrp
        apply Classical.byContradiction; intro hns
        have hex : ∃ p : i.Object × i.Object, rolePath (applyAnonMap i mA) rs p.1 p.2 ∧ ¬ objectHolds (applyAnonMap i mA) s p.1 p.2 :=
          ⟨(x, y), by dsimp only; unfold applyAnonMap; apply (hrp_anon _ rs x y).mpr; exact (hrp_anon (fun d k => (assign d k).1) rs x y).mp hrp, hns⟩
        have hxSO : SO (Classical.choose hex).1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hySO : SO (Classical.choose hex).2 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hspec := Classical.choose_spec hex
        have ⟨n1, hn1⟩ := hxSO
        have ⟨n2, hn2⟩ := hySO
        let M := max n1 n2
        have hxM : (Classical.choose hex).1 ∈ (skolemChain fs i M).1 := skolemChain_mono_obj fs i (Nat.le_max_left n1 n2) hn1
        have hyM : (Classical.choose hex).2 ∈ (skolemChain fs i M).1 := skolemChain_mono_obj fs i (Nat.le_max_right n1 n2) hn2
        have hpathSO : ∀ z ∈ pickRolePath i rs (Classical.choose hex).1 (Classical.choose hex).2, SO z :=
          fun z hz => ⟨M + 1, mem_skolemChain_step_obj fs i M (mem_skolemStep_chain_obj hxM hyM hchain_mem hz)⟩
        have hin := pickRolePath_spec i rs _ _ ((hrp_anon _ rs _ _).mp hspec.1) SO hpathSO
        exact hspec.2 (hj ⟨_, hxSO⟩ ⟨_, hySO⟩ (hrp_in rs ⟨_, hxSO⟩ ⟨_, hySO⟩ hin))
      · intro hi x y hrp
        exact hi x.1 y.1 (hrp_to rs x y hrp)
    | equivalentObjectProperties rs =>
      constructor
      · intro hj r hr s hs x y
        apply Classical.byContradiction; intro hnot
        have hex : ∃ p : i.Object × i.Object, ¬ (objectHolds (applyAnonMap i mA) r p.1 p.2 ↔ objectHolds (applyAnonMap i mA) s p.1 p.2) :=
          ⟨(x, y), hnot⟩
        have hxSO : SO (Classical.choose hex).1 := by
          apply hSkolemAx_obj _ hax
          dsimp [skolemAxiomCounterexample]
          exact List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨s, hs,
            by split; { first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) }; { contradiction }⟩⟩
        have hySO : SO (Classical.choose hex).2 := by
          apply hSkolemAx_obj _ hax
          dsimp [skolemAxiomCounterexample]
          exact List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨s, hs,
            by split; { first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) }; { contradiction }⟩⟩
        exact Classical.choose_spec hex (hj r hr s hs ⟨_, hxSO⟩ ⟨_, hySO⟩)
      · intro hi r hr s hs x y; exact hi r hr s hs x.1 y.1
    | disjointObjectProperties rs =>
      have hdisj : ∀ r ∈ rs, ∀ s ∈ rs,
          (∀ x y : JObj, ¬ (objectHolds jA r x y ∧ objectHolds jA s x y)) ↔
          (∀ x y : i.Object, ¬ (objectHolds iA r x y ∧ objectHolds iA s x y)) := by
        intro r hr s hs
        constructor
        · rintro hj x y ⟨h1, h2⟩
          have hex : ∃ p : i.Object × i.Object, objectHolds (applyAnonMap i mA) r p.1 p.2 ∧ objectHolds (applyAnonMap i mA) s p.1 p.2 :=
            ⟨(x, y), h1, h2⟩
          have hxSO : SO (Classical.choose hex).1 := by
            apply hSkolemAx_obj _ hax
            dsimp [skolemAxiomCounterexample]
            exact List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨s, hs,
              by split; { first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) }; { contradiction }⟩⟩
          have hySO : SO (Classical.choose hex).2 := by
            apply hSkolemAx_obj _ hax
            dsimp [skolemAxiomCounterexample]
            exact List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨s, hs,
              by split; { first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) }; { contradiction }⟩⟩
          exact hj ⟨_, hxSO⟩ ⟨_, hySO⟩ (Classical.choose_spec hex)
        · intro hi x y h; exact hi x.1 y.1 h
      have hpw : ∀ l : List ObjectProperty, (∀ r ∈ l, r ∈ rs) →
          ((l.Pairwise fun r s => ∀ x y : JObj, ¬ (objectHolds jA r x y ∧ objectHolds jA s x y)) ↔
           (l.Pairwise fun r s => ∀ x y : i.Object, ¬ (objectHolds iA r x y ∧ objectHolds iA s x y))) := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a as ih =>
          intro hl
          simp only [List.pairwise_cons]
          exact and_congr
            (forall_congr' fun b => imp_congr_right fun hb =>
              hdisj a (hl a (List.mem_cons_self ..)) b (hl b (List.mem_cons_of_mem _ hb)))
            (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
      exact hpw rs (fun _ h => h)
    | inverseObjectProperties r s =>
      constructor
      · intro hj x y
        apply Classical.byContradiction; intro hnot
        have hex : ∃ p : i.Object × i.Object, ¬ (objectHolds (applyAnonMap i mA) r p.1 p.2 ↔ objectHolds (applyAnonMap i mA) s p.2 p.1) :=
          ⟨(x, y), hnot⟩
        have hxSO : SO (Classical.choose hex).1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hySO : SO (Classical.choose hex).2 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        exact Classical.choose_spec hex (hj ⟨_, hxSO⟩ ⟨_, hySO⟩)
      · intro hi x y; exact hi x.1 y.1
    | objectPropertyDomain r c =>
      have hc : c ∈ axiomsClassExprs fs := hax_ce c (self_mem_ceSubExprs c)
      constructor
      · intro hj x y hr
        apply Classical.byContradiction; intro hnc
        have hex : ∃ p : i.Object × i.Object, objectHolds (applyAnonMap i mA) r p.1 p.2 ∧ ¬ classHolds (applyAnonMap i mA) p.1 c :=
          ⟨(x, y), hr, fun h => hnc ((hcongrA c hc x).mp h)⟩
        have hxSO : SO (Classical.choose hex).1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hySO : SO (Classical.choose hex).2 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hspec := Classical.choose_spec hex
        exact hspec.2 ((hcongrA c hc _).mpr ((hjClass c hc ⟨_, hxSO⟩).mp (hj ⟨_, hxSO⟩ ⟨_, hySO⟩ hspec.1)))
      · intro hi x y hr; exact (hjClass c hc x).mpr (hi x.1 y.1 hr)
    | objectPropertyRange r c =>
      have hc : c ∈ axiomsClassExprs fs := hax_ce c (self_mem_ceSubExprs c)
      constructor
      · intro hj x y hr
        apply Classical.byContradiction; intro hnc
        have hex : ∃ p : i.Object × i.Object, objectHolds (applyAnonMap i mA) r p.1 p.2 ∧ ¬ classHolds (applyAnonMap i mA) p.2 c :=
          ⟨(x, y), hr, fun h => hnc ((hcongrA c hc y).mp h)⟩
        have hxSO : SO (Classical.choose hex).1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hySO : SO (Classical.choose hex).2 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hspec := Classical.choose_spec hex
        exact hspec.2 ((hcongrA c hc _).mpr ((hjClass c hc ⟨_, hySO⟩).mp (hj ⟨_, hxSO⟩ ⟨_, hySO⟩ hspec.1)))
      · intro hi x y hr; exact (hjClass c hc y).mpr (hi x.1 y.1 hr)
    | functionalObjectProperty r =>
      constructor
      · intro hj x y z h1 h2
        apply Classical.byContradiction; intro hne
        have hex : ∃ t : i.Object × i.Object × i.Object, objectHolds (applyAnonMap i mA) r t.1 t.2.1 ∧ objectHolds (applyAnonMap i mA) r t.1 t.2.2 ∧ t.2.1 ≠ t.2.2 :=
          ⟨(x, y, z), h1, h2, hne⟩
        have hxSO : SO (Classical.choose hex).1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hySO : SO (Classical.choose hex).2.1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hzSO : SO (Classical.choose hex).2.2 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hspec := Classical.choose_spec hex
        exact hspec.2.2 (congrArg Subtype.val (hj ⟨_, hxSO⟩ ⟨_, hySO⟩ ⟨_, hzSO⟩ hspec.1 hspec.2.1))
      · intro hi x y z h1 h2; exact Subtype.ext (hi x.1 y.1 z.1 h1 h2)
    | inverseFunctionalObjectProperty r =>
      constructor
      · intro hj x y z h1 h2
        apply Classical.byContradiction; intro hne
        have hex : ∃ t : i.Object × i.Object × i.Object, objectHolds (applyAnonMap i mA) r t.2.1 t.1 ∧ objectHolds (applyAnonMap i mA) r t.2.2 t.1 ∧ t.2.1 ≠ t.2.2 :=
          ⟨(x, y, z), h1, h2, hne⟩
        have hxSO : SO (Classical.choose hex).1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hySO : SO (Classical.choose hex).2.1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hzSO : SO (Classical.choose hex).2.2 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hspec := Classical.choose_spec hex
        exact hspec.2.2 (congrArg Subtype.val (hj ⟨_, hxSO⟩ ⟨_, hySO⟩ ⟨_, hzSO⟩ hspec.1 hspec.2.1))
      · intro hi x y z h1 h2; exact Subtype.ext (hi x.1 y.1 z.1 h1 h2)
    | reflexiveObjectProperty r =>
      constructor
      · intro hj x
        apply Classical.byContradiction; intro hnot
        have hex : ∃ x, ¬ objectHolds (applyAnonMap i mA) r x x := ⟨x, hnot⟩
        have hxSO : SO (Classical.choose hex) := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        exact Classical.choose_spec hex (hj ⟨_, hxSO⟩)
      · intro hi x; exact hi x.1
    | irreflexiveObjectProperty r =>
      constructor
      · intro hj x hr
        have hex : ∃ x, objectHolds (applyAnonMap i mA) r x x := ⟨x, hr⟩
        have hxSO : SO (Classical.choose hex) := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        exact hj ⟨_, hxSO⟩ (Classical.choose_spec hex)
      · intro hi x hr; exact hi x.1 hr
    | symmetricObjectProperty r =>
      constructor
      · intro hj x y hr
        apply Classical.byContradiction; intro hnot
        have hex : ∃ p : i.Object × i.Object, objectHolds (applyAnonMap i mA) r p.1 p.2 ∧ ¬ objectHolds (applyAnonMap i mA) r p.2 p.1 :=
          ⟨(x, y), hr, hnot⟩
        have hxSO : SO (Classical.choose hex).1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hySO : SO (Classical.choose hex).2 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hspec := Classical.choose_spec hex
        exact hspec.2 (hj ⟨_, hxSO⟩ ⟨_, hySO⟩ hspec.1)
      · intro hi x y hr; exact hi x.1 y.1 hr
    | asymmetricObjectProperty r =>
      constructor
      · intro hj x y h1 h2
        have hex : ∃ p : i.Object × i.Object, objectHolds (applyAnonMap i mA) r p.1 p.2 ∧ objectHolds (applyAnonMap i mA) r p.2 p.1 :=
          ⟨(x, y), h1, h2⟩
        have hxSO : SO (Classical.choose hex).1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hySO : SO (Classical.choose hex).2 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hspec := Classical.choose_spec hex
        exact hj ⟨_, hxSO⟩ ⟨_, hySO⟩ hspec.1 hspec.2
      · intro hi x y h1 h2; exact hi x.1 y.1 h1 h2
    | transitiveObjectProperty r =>
      constructor
      · intro hj x y z h1 h2
        apply Classical.byContradiction; intro hnot
        have hex : ∃ t : i.Object × i.Object × i.Object, objectHolds (applyAnonMap i mA) r t.1 t.2.1 ∧ objectHolds (applyAnonMap i mA) r t.2.1 t.2.2 ∧ ¬ objectHolds (applyAnonMap i mA) r t.1 t.2.2 :=
          ⟨(x, y, z), h1, h2, hnot⟩
        have hxSO : SO (Classical.choose hex).1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hySO : SO (Classical.choose hex).2.1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hzSO : SO (Classical.choose hex).2.2 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hspec := Classical.choose_spec hex
        exact hspec.2.2 (hj ⟨_, hxSO⟩ ⟨_, hySO⟩ ⟨_, hzSO⟩ hspec.1 hspec.2.1)
      · intro hi x y z h1 h2; exact hi x.1 y.1 z.1 h1 h2
    | subDataProperty r s =>
      constructor
      · intro hj x y hr
        apply Classical.byContradiction; intro hns
        have hex : ∃ p : i.Object × i.Data, (applyAnonMap i mA).dataProperties r p.1 p.2 ∧ ¬ (applyAnonMap i mA).dataProperties s p.1 p.2 :=
          ⟨(x, y), hr, hns⟩
        have hxSO : SO (Classical.choose hex).1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hySub : inSubData (Classical.choose hex).2 := fun c hc =>
          hSkolemAx_cut _ hax c (by dsimp only [skolemAxiomCounterexample]; split; { exact hc ▸ mem_extractCut i c }; { contradiction })
        have hspec := Classical.choose_spec hex
        exact hspec.2 ((hjDataProps_map s ⟨_, hxSO⟩ ⟨_, hySub⟩).mp (hj ⟨_, hxSO⟩ (mapData ⟨_, hySub⟩) ((hjDataProps_map r ⟨_, hxSO⟩ ⟨_, hySub⟩).mpr hspec.1)))
      · intro hi x y' hr'
        by_cases hm : ∃ y : SubData, mapData y = y'
        · obtain ⟨y, rfl⟩ := hm
          exact (hjDataProps_map s x y).mpr (hi x.1 y.1 ((hjDataProps_map r x y).mp hr'))
        · have hnotm : ∀ y : SubData, mapData y ≠ y' := fun y he => hm ⟨y, he⟩
          have huniv : isUniversalDataProp i r := (hjDataProps_extra r x y' hnotm).mp hr'
          exact (hjDataProps_extra s x y' hnotm).mpr fun x₀ y₀ => hi x₀ y₀ (huniv x₀ y₀)
    | equivalentDataProperties rs =>
      constructor
      · intro hj r hr s hs x y
        apply Classical.byContradiction; intro hnot
        have hex : ∃ p : i.Object × i.Data, ¬ ((applyAnonMap i mA).dataProperties r p.1 p.2 ↔ (applyAnonMap i mA).dataProperties s p.1 p.2) :=
          ⟨(x, y), hnot⟩
        have hxSO : SO (Classical.choose hex).1 := by
          apply hSkolemAx_obj _ hax
          dsimp [skolemAxiomCounterexample]
          exact List.mem_map.mpr ⟨Classical.choose hex, List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨s, hs,
            by split; { exact List.mem_singleton_self _ }; { contradiction }⟩⟩, rfl⟩
        have hySub : inSubData (Classical.choose hex).2 := fun c hc => by
          apply hSkolemAx_cut _ hax
          dsimp [skolemAxiomCounterexample]
          exact List.mem_flatMap.mpr ⟨Classical.choose hex, List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨s, hs,
            by split; { exact List.mem_singleton_self _ }; { contradiction }⟩⟩, hc ▸ mem_extractCut i c⟩
        exact Classical.choose_spec hex
          ((hjDataProps_map r ⟨_, hxSO⟩ ⟨_, hySub⟩).symm.trans
            ((hj r hr s hs ⟨_, hxSO⟩ (mapData ⟨_, hySub⟩)).trans (hjDataProps_map s ⟨_, hxSO⟩ ⟨_, hySub⟩)))
      · intro hi r hr s hs x y'
        by_cases hm : ∃ y : SubData, mapData y = y'
        · obtain ⟨y, rfl⟩ := hm
          exact (hjDataProps_map r x y).trans ((hi r hr s hs x.1 y.1).trans (hjDataProps_map s x y).symm)
        · have hnotm : ∀ y : SubData, mapData y ≠ y' := fun y he => hm ⟨y, he⟩
          exact (hjDataProps_extra r x y' hnotm).trans
            ((forall_congr' fun x₀ => forall_congr' fun y₀ => hi r hr s hs x₀ y₀).trans
              (hjDataProps_extra s x y' hnotm).symm)
    | disjointDataProperties rs =>
      have hdisj : ∀ r ∈ rs, ∀ s ∈ rs,
          (∀ (x : JObj) (y' : JData), ¬ (jA.dataProperties r x y' ∧ jA.dataProperties s x y')) ↔
          (∀ (x : i.Object) (y : i.Data), ¬ (iA.dataProperties r x y ∧ iA.dataProperties s x y)) := by
        intro r hr s hs
        constructor
        · rintro hj x y ⟨h1, h2⟩
          have hex : ∃ p : i.Object × i.Data, (applyAnonMap i mA).dataProperties r p.1 p.2 ∧ (applyAnonMap i mA).dataProperties s p.1 p.2 :=
            ⟨(x, y), h1, h2⟩
          have hxSO : SO (Classical.choose hex).1 := by
            apply hSkolemAx_obj _ hax
            dsimp [skolemAxiomCounterexample]
            exact List.mem_map.mpr ⟨Classical.choose hex, List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨s, hs,
              by split; { exact List.mem_singleton_self _ }; { contradiction }⟩⟩, rfl⟩
          have hySub : inSubData (Classical.choose hex).2 := fun c hc => by
            apply hSkolemAx_cut _ hax
            dsimp [skolemAxiomCounterexample]
            exact List.mem_flatMap.mpr ⟨Classical.choose hex, List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨s, hs,
              by split; { exact List.mem_singleton_self _ }; { contradiction }⟩⟩, hc ▸ mem_extractCut i c⟩
          have hspec := Classical.choose_spec hex
          exact hj ⟨_, hxSO⟩ (mapData ⟨_, hySub⟩)
            ⟨(hjDataProps_map r ⟨_, hxSO⟩ ⟨_, hySub⟩).mpr hspec.1,
             (hjDataProps_map s ⟨_, hxSO⟩ ⟨_, hySub⟩).mpr hspec.2⟩
        · rintro hi x y' ⟨h1, h2⟩
          by_cases hm : ∃ y : SubData, mapData y = y'
          · obtain ⟨y, rfl⟩ := hm
            exact hi x.1 y.1 ⟨(hjDataProps_map r x y).mp h1, (hjDataProps_map s x y).mp h2⟩
          · have hnotm : ∀ y : SubData, mapData y ≠ y' := fun y he => hm ⟨y, he⟩
            have hur := (hjDataProps_extra r x y' hnotm).mp h1
            have hus := (hjDataProps_extra s x y' hnotm).mp h2
            obtain ⟨x₀⟩ := i.objectNonempty
            obtain ⟨y₀⟩ := i.dataNonempty
            exact hi x₀ y₀ ⟨hur x₀ y₀, hus x₀ y₀⟩
      have hpw : ∀ l : List IRI, (∀ r ∈ l, r ∈ rs) →
          ((l.Pairwise fun r s => ∀ (x : JObj) (y' : JData), ¬ (jA.dataProperties r x y' ∧ jA.dataProperties s x y')) ↔
           (l.Pairwise fun r s => ∀ (x : i.Object) (y : i.Data), ¬ (iA.dataProperties r x y ∧ iA.dataProperties s x y))) := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a as ih =>
          intro hl
          simp only [List.pairwise_cons]
          exact and_congr
            (forall_congr' fun b => imp_congr_right fun hb =>
              hdisj a (hl a (List.mem_cons_self ..)) b (hl b (List.mem_cons_of_mem _ hb)))
            (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
      exact hpw rs (fun _ h => h)
    | dataPropertyDomain r c =>
      have hc : c ∈ axiomsClassExprs fs := hax_ce c (self_mem_ceSubExprs c)
      constructor
      · intro hj x y hr
        apply Classical.byContradiction; intro hnc
        have hex : ∃ p : i.Object × i.Data, (applyAnonMap i mA).dataProperties r p.1 p.2 ∧ ¬ classHolds (applyAnonMap i mA) p.1 c :=
          ⟨(x, y), hr, fun h => hnc ((hcongrA c hc x).mp h)⟩
        have hxSO : SO (Classical.choose hex).1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hySub : inSubData (Classical.choose hex).2 := fun c' hc' =>
          hSkolemAx_cut _ hax c' (by dsimp only [skolemAxiomCounterexample]; split; { exact hc' ▸ mem_extractCut i c' }; { contradiction })
        have hspec := Classical.choose_spec hex
        exact hspec.2 ((hcongrA c hc _).mpr ((hjClass c hc ⟨_, hxSO⟩).mp
          (hj ⟨_, hxSO⟩ (mapData ⟨_, hySub⟩) ((hjDataProps_map r ⟨_, hxSO⟩ ⟨_, hySub⟩).mpr hspec.1))))
      · intro hi x y' hr'
        by_cases hm : ∃ y : SubData, mapData y = y'
        · obtain ⟨y, rfl⟩ := hm
          exact (hjClass c hc x).mpr (hi x.1 y.1 ((hjDataProps_map r x y).mp hr'))
        · have hnotm : ∀ y : SubData, mapData y ≠ y' := fun y he => hm ⟨y, he⟩
          have huniv : isUniversalDataProp i r := (hjDataProps_extra r x y' hnotm).mp hr'
          obtain ⟨y₀⟩ := i.dataNonempty
          exact (hjClass c hc x).mpr (hi x.1 y₀ (huniv x.1 y₀))
    | dataPropertyRange r t =>
      have hcov : drCovered qs lits customs t := ⟨hax_ep, hax_lit, hax_dt⟩
      constructor
      · intro hj x y hr
        apply Classical.byContradiction; intro hnt
        have hex : ∃ p : i.Object × i.Data, (applyAnonMap i mA).dataProperties r p.1 p.2 ∧ ¬ dataHolds (applyAnonMap i mA) p.2 t :=
          ⟨(x, y), hr, fun h => hnt ((hdh_iA y t).mpr ((dataHolds_withAnonymous i _ y t).mp h))⟩
        have hxSO : SO (Classical.choose hex).1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hySub : inSubData (Classical.choose hex).2 := fun c hc =>
          hSkolemAx_cut _ hax c (by dsimp only [skolemAxiomCounterexample]; split; { exact hc ▸ mem_extractCut i c }; { contradiction })
        have hspec := Classical.choose_spec hex
        exact hspec.2 ((dataHolds_withAnonymous i _ _ t).mpr
          ((hjDataHolds_map t hcov ⟨_, hySub⟩).mp ((hdh_jA _ t).mp
            (hj ⟨_, hxSO⟩ (mapData ⟨_, hySub⟩) ((hjDataProps_map r ⟨_, hxSO⟩ ⟨_, hySub⟩).mpr hspec.1)))))
      · intro hi x y' hr'
        by_cases hm : ∃ y : SubData, mapData y = y'
        · obtain ⟨y, rfl⟩ := hm
          exact (hdh_jA _ t).mpr ((hjDataHolds_map t hcov y).mpr ((hdh_iA y.1 t).mp (hi x.1 y.1 ((hjDataProps_map r x y).mp hr'))))
        · have hnotm : ∀ y : SubData, mapData y ≠ y' := fun y he => hm ⟨y, he⟩
          have huniv : isUniversalDataProp i r := (hjDataProps_extra r x y' hnotm).mp hr'
          obtain ⟨seq, _, hinf⟩ := hjExtra_inf y' hnotm
          obtain ⟨n, _, hiff⟩ := hinf 0
          exact (hdh_jA _ t).mpr ((hiff t hcov).mpr ((hdh_iA _ t).mp (hi x.1 (seq n) (huniv x.1 (seq n)))))
    | functionalDataProperty r =>
      constructor
      · intro hj x y₁ y₂ h1 h2
        apply Classical.byContradiction; intro hne
        have hex : ∃ t : i.Object × i.Data × i.Data, (applyAnonMap i mA).dataProperties r t.1 t.2.1 ∧ (applyAnonMap i mA).dataProperties r t.1 t.2.2 ∧ t.2.1 ≠ t.2.2 :=
          ⟨(x, y₁, y₂), h1, h2, hne⟩
        have hxSO : SO (Classical.choose hex).1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hy1Sub : inSubData (Classical.choose hex).2.1 := fun c hc =>
          hSkolemAx_cut _ hax c (by dsimp only [skolemAxiomCounterexample]; split; { exact List.mem_append_left _ (hc ▸ mem_extractCut i c) }; { contradiction })
        have hy2Sub : inSubData (Classical.choose hex).2.2 := fun c hc =>
          hSkolemAx_cut _ hax c (by dsimp only [skolemAxiomCounterexample]; split; { exact List.mem_append_right _ (hc ▸ mem_extractCut i c) }; { contradiction })
        have hspec := Classical.choose_spec hex
        have heq := hj ⟨_, hxSO⟩ (mapData ⟨_, hy1Sub⟩) (mapData ⟨_, hy2Sub⟩)
          ((hjDataProps_map r ⟨_, hxSO⟩ ⟨_, hy1Sub⟩).mpr hspec.1)
          ((hjDataProps_map r ⟨_, hxSO⟩ ⟨_, hy2Sub⟩).mpr hspec.2.1)
        exact hspec.2.2 (congrArg Subtype.val (hmapData_inj heq))
      · intro hi x y₁' y₂' h1 h2
        have hnotuniv : ¬ isUniversalDataProp i r := by
          intro huniv
          have h01 : i.embedValue (.inl (.number 0)) = i.embedValue (.inl (.number 1)) :=
            hi x.1 _ _ (huniv x.1 _) (huniv x.1 _)
          exact (by decide : (0 : Rat) ≠ 1) (Value.number.inj (Sum.inl.inj (i.embedValue_injective h01)))
        have hm1 : ∃ y₁ : SubData, mapData y₁ = y₁' := Classical.byContradiction fun hno =>
          hnotuniv ((hjDataProps_extra r x y₁' (fun y he => hno ⟨y, he⟩)).mp h1)
        have hm2 : ∃ y₂ : SubData, mapData y₂ = y₂' := Classical.byContradiction fun hno =>
          hnotuniv ((hjDataProps_extra r x y₂' (fun y he => hno ⟨y, he⟩)).mp h2)
        obtain ⟨y₁, rfl⟩ := hm1
        obtain ⟨y₂, rfl⟩ := hm2
        exact congrArg mapData (Subtype.ext (hi x.1 y₁.1 y₂.1
          ((hjDataProps_map r x y₁).mp h1) ((hjDataProps_map r x y₂).mp h2)))
    | datatypeDefinition r t =>
      have ht : drCovered qs lits customs t :=
        ⟨hax_ep, hax_lit, fun dt hdt hn => hax_dt dt (by simp [axDatatypes, hdt]) hn⟩
      have hr_cov : drCovered qs lits customs (.datatype r) :=
        ⟨by simp [drEndpoints], by simp [drLiterals],
         fun dt hdt hn => hax_dt dt (by simp [drDatatypes] at hdt; subst hdt; simp [axDatatypes]) hn⟩
      constructor
      · intro hj y
        apply Classical.byContradiction; intro hnot
        have hex : ∃ y : i.Data, ¬ ((applyAnonMap i mA).datatypes r y ↔ dataHolds (applyAnonMap i mA) y t) :=
          ⟨y, fun hiff => hnot (hiff.trans ((dataHolds_withAnonymous i _ y t).trans (hdh_iA y t).symm))⟩
        have hySub : inSubData (Classical.choose hex) := fun c hc =>
          hSkolemAx_cut _ hax c (by dsimp only [skolemAxiomCounterexample]; split; { exact hc ▸ mem_extractCut i c }; { contradiction })
        exact Classical.choose_spec hex
          ((hjDatatypes_map r ⟨_, hySub⟩).symm.trans
            (((hj (mapData ⟨_, hySub⟩)).trans (hdh_jA _ t)).trans
              ((hjDataHolds_map t ht ⟨_, hySub⟩).trans (dataHolds_withAnonymous i _ _ t).symm)))
      · intro hi y'
        by_cases hm : ∃ y : SubData, mapData y = y'
        · obtain ⟨y, rfl⟩ := hm
          exact (hjDatatypes_map r y).trans (((hi y.1).trans (hdh_iA y.1 t)).trans
            ((hjDataHolds_map t ht y).symm.trans (hdh_jA _ t).symm))
        · have hnotm : ∀ y : SubData, mapData y ≠ y' := fun y he => hm ⟨y, he⟩
          obtain ⟨seq, _, hinf⟩ := hjExtra_inf y' hnotm
          obtain ⟨n, _, hiff⟩ := hinf 0
          exact (hiff (.datatype r) hr_cov).trans
            (((hi (seq n)).trans (hdh_iA _ t)).trans ((hiff t ht).symm.trans (hdh_jA _ t).symm))
    | hasKey c rs ds =>
      have hc : c ∈ axiomsClassExprs fs := hax_ce c (self_mem_ceSubExprs c)
      have hk_r : ∀ (x y : JObj), ∀ r ∈ rs,
          (∃ z : JObj, jA.named z ∧ objectHolds jA r x z ∧ objectHolds jA r y z) ↔
          (∃ z : i.Object, iA.named z ∧ objectHolds iA r x.1 z ∧ objectHolds iA r y.1 z) := by
        intro x y r hr
        constructor
        · rintro ⟨z, hn, h1, h2⟩; exact ⟨z.1, hn, h1, h2⟩
        · intro hex
          obtain ⟨n1, hn1⟩ := x.2
          obtain ⟨n2, hn2⟩ := y.2
          let M := max n1 n2
          have hxM : x.1 ∈ (skolemChain fs i M).1 := skolemChain_mono_obj fs i (Nat.le_max_left n1 n2) hn1
          have hyM : y.1 ∈ (skolemChain fs i M).1 := skolemChain_mono_obj fs i (Nat.le_max_right n1 n2) hn2
          have hzSO : SO (Classical.choose hex) :=
            ⟨M + 1, mem_skolemChain_step_obj fs i M (mem_skolemStep_haskey_obj hxM hyM hax hr hex rfl)⟩
          exact ⟨⟨Classical.choose hex, hzSO⟩, Classical.choose_spec hex⟩
      have hk_d : ∀ (x y : JObj), ∀ p ∈ ds,
          (∃ z' : JData, jA.dataProperties p x z' ∧ jA.dataProperties p y z') ↔
          (∃ z : i.Data, iA.dataProperties p x.1 z ∧ iA.dataProperties p y.1 z) := by
        intro x y p hp
        constructor
        · rintro ⟨z', h1, h2⟩
          by_cases hm : ∃ z : SubData, mapData z = z'
          · obtain ⟨z, rfl⟩ := hm
            exact ⟨z.1, (hjDataProps_map p x z).mp h1, (hjDataProps_map p y z).mp h2⟩
          · have hnotm : ∀ z : SubData, mapData z ≠ z' := fun z he => hm ⟨z, he⟩
            have huniv : isUniversalDataProp i p := (hjDataProps_extra p x z' hnotm).mp h1
            obtain ⟨z₀⟩ := i.dataNonempty
            exact ⟨z₀, huniv x.1 z₀, huniv y.1 z₀⟩
        · intro hex
          obtain ⟨n1, hn1⟩ := x.2
          obtain ⟨n2, hn2⟩ := y.2
          let M := max n1 n2
          have hxM : x.1 ∈ (skolemChain fs i M).1 := skolemChain_mono_obj fs i (Nat.le_max_left n1 n2) hn1
          have hyM : y.1 ∈ (skolemChain fs i M).1 := skolemChain_mono_obj fs i (Nat.le_max_right n1 n2) hn2
          have hzSub : inSubData (Classical.choose hex) := fun c' hc' =>
            ⟨M + 1, mem_skolemChain_step_cut fs i M (mem_skolemStep_haskey_cut hxM hyM hax hp hex (hc' ▸ mem_extractCut i c'))⟩
          have hspec := Classical.choose_spec hex
          exact ⟨mapData ⟨Classical.choose hex, hzSub⟩,
            (hjDataProps_map p x ⟨_, hzSub⟩).mpr hspec.1,
            (hjDataProps_map p y ⟨_, hzSub⟩).mpr hspec.2⟩
      constructor
      · intro hj x y hcx hcy hnx hny hrs hds
        apply Classical.byContradiction; intro hne
        have hex : ∃ p : i.Object × i.Object,
            classHolds (applyAnonMap i mA) p.1 c ∧ classHolds (applyAnonMap i mA) p.2 c ∧
            (applyAnonMap i mA).named p.1 ∧ (applyAnonMap i mA).named p.2 ∧
            (∀ r ∈ rs, ∃ z, (applyAnonMap i mA).named z ∧ objectHolds (applyAnonMap i mA) r p.1 z ∧ objectHolds (applyAnonMap i mA) r p.2 z) ∧
            (∀ p' ∈ ds, ∃ z, (applyAnonMap i mA).dataProperties p' p.1 z ∧ (applyAnonMap i mA).dataProperties p' p.2 z) ∧
            p.1 ≠ p.2 :=
          ⟨(x, y), (hcongrA c hc x).mpr hcx, (hcongrA c hc y).mpr hcy, hnx, hny, hrs, hds, hne⟩
        have hxSO : SO (Classical.choose hex).1 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hySO : SO (Classical.choose hex).2 := hSkolemAx_obj _ hax _ (by dsimp only [skolemAxiomCounterexample]; split; { dsimp only; first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..) | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) }; { contradiction })
        have hspec := Classical.choose_spec hex
        have heq := hj ⟨_, hxSO⟩ ⟨_, hySO⟩
          ((hjClass c hc _).mpr ((hcongrA c hc _).mp hspec.1))
          ((hjClass c hc _).mpr ((hcongrA c hc _).mp hspec.2.1))
          hspec.2.2.1 hspec.2.2.2.1
          (fun r hr => (hk_r ⟨_, hxSO⟩ ⟨_, hySO⟩ r hr).mpr (hspec.2.2.2.2.1 r hr))
          (fun p hp => (hk_d ⟨_, hxSO⟩ ⟨_, hySO⟩ p hp).mpr (hspec.2.2.2.2.2.1 p hp))
        exact hspec.2.2.2.2.2.2 (congrArg Subtype.val heq)
      · intro hi x y hcx hcy hnx hny hrs hds
        exact Subtype.ext (hi x.1 y.1 ((hjClass c hc x).mp hcx) ((hjClass c hc y).mp hcy)
          hnx hny (fun r hr => (hk_r x y r hr).mp (hrs r hr))
          (fun p hp => (hk_d x y p hp).mp (hds p hp)))
    | sameIndividuals as =>
      refine forall_congr' fun a => imp_congr_right fun ha =>
        forall_congr' fun b => imp_congr_right fun hb => ?_
      have hea := hInd_eq a (hax_ind a ha)
      have heb := hInd_eq b (hax_ind b hb)
      constructor
      · intro h; rw [← hea, ← heb, h]
      · intro h; apply Subtype.ext; rw [hea, heb]; exact h
    | differentIndividuals as =>
      have hpw : ∀ l : List Individual, (∀ a ∈ l, a ∈ as) →
          ((l.Pairwise fun a b => jA.individuals a ≠ jA.individuals b) ↔
           (l.Pairwise fun a b => iA.individuals a ≠ iA.individuals b)) := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a rest ih =>
          intro hl
          simp only [List.pairwise_cons]
          refine and_congr (forall_congr' fun b => imp_congr_right fun hb => ?_)
            (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
          have hea := hInd_eq a (hax_ind a (hl a (List.mem_cons_self ..)))
          have heb := hInd_eq b (hax_ind b (hl b (List.mem_cons_of_mem _ hb)))
          constructor
          · intro h heq; exact h (Subtype.ext (by rw [hea, heb]; exact heq))
          · intro h heq; exact h (by rw [← hea, ← heb, heq])
      exact hpw as (fun _ h => h)
    | classAssertion c a =>
      have hc : c ∈ axiomsClassExprs fs := hax_ce c (self_mem_ceSubExprs c)
      have hea := hInd_eq a (hax_ind a (by simp [axInds]))
      simpa only [axiomHolds, hea] using hjClass c hc (jA.individuals a)
    | objectAssertion r a b =>
      have hea := hInd_eq a (hax_ind a (by simp [axInds]))
      have heb := hInd_eq b (hax_ind b (by simp [axInds]))
      cases r <;> (change i.objectProperties _ _ _ ↔ i.objectProperties _ _ _; rw [hea, heb])
    | negativeObjectAssertion r a b =>
      have hea := hInd_eq a (hax_ind a (by simp [axInds]))
      have heb := hInd_eq b (hax_ind b (by simp [axInds]))
      cases r <;> (change ¬ i.objectProperties _ _ _ ↔ ¬ i.objectProperties _ _ _; rw [hea, heb])
    | dataAssertion r a l =>
      have hea := hInd_eq a (hax_ind a (by simp [axInds]))
      have hlm : l ∈ lits := hax_lit l (by simp [axLiterals])
      change j.dataProperties r (jA.individuals a) (j.literalValue l) ↔ i.dataProperties r (iA.individuals a) (i.literalValue l)
      rw [hjLit_eq l hlm, ← hea]
      exact hjDataProps_map r (jA.individuals a) ⟨i.literalValue l, hSC_lit l hlm⟩
    | negativeDataAssertion r a l =>
      have hea := hInd_eq a (hax_ind a (by simp [axInds]))
      have hlm : l ∈ lits := hax_lit l (by simp [axLiterals])
      change ¬ j.dataProperties r (jA.individuals a) (j.literalValue l) ↔ ¬ i.dataProperties r (iA.individuals a) (i.literalValue l)
      rw [hjLit_eq l hlm, ← hea]
      exact not_congr (hjDataProps_map r (jA.individuals a) ⟨i.literalValue l, hSC_lit l hlm⟩)
  -- 10. Package the final result!
  refine ⟨j, Subtype.val, fun _ _ h => Subtype.ext h, ?_, hMain⟩
  intro ax hax
  -- Apply `hMain` to `assign₀ d k := j.individuals (.anonymous d k)`!
  let assign₀ : String → String → JObj := fun d k => j.individuals (.anonymous d k)
  have hjEq : j.withAnonymous assign₀ = j := withAnonymous_self j
  have hM0 := hMain assign₀ ax hax
  have hM0' : axiomHolds j ax ↔ axiomHolds (i.withAnonymous fun d k => (assign₀ d k).val) ax := by
    simpa only [hjEq] using hM0
  refine hM0'.trans ?_
  -- `i.withAnonymous (fun d k => (assign₀ d k).1)` agrees with `i` on every anonymous individual in `ax`!
  have hagree : ∀ d k, Individual.anonymous d k ∈ axInds ax →
      (assign₀ d k).1 = i.individuals (.anonymous d k) := by
    intro d k hdk
    have hind : Individual.anonymous d k ∈ axiomsInds fs := List.mem_flatMap.mpr ⟨ax, hax, hdk⟩
    change (jInds (.anonymous d k)).1 = _
    simp only [jInds, hSO_ind _ hind, ↓reduceDIte]
  -- Since `i.withAnonymous (fun d k => i.individuals (.anonymous d k)) = i`, use congruence on `ax`!
  let a₁ : String → String → i.Object := fun d k => (assign₀ d k).1
  let a₂ : String → String → i.Object := fun d k => i.individuals (.anonymous d k)
  have hiEq : i.withAnonymous a₂ = i := withAnonymous_self i
  refine (show axiomHolds (i.withAnonymous a₁) ax ↔ axiomHolds (i.withAnonymous a₂) ax from ?_).trans (by rw [hiEq])
  have hCE : ∀ C, (∀ d k, Individual.anonymous d k ∈ ceInds C → a₁ d k = a₂ d k) →
      ∀ x, classHolds (i.withAnonymous a₁) x C ↔ classHolds (i.withAnonymous a₂) x C :=
    classHolds_anon_congr i a₁ a₂
  have hInd : ∀ ind ∈ axInds ax, (i.withAnonymous a₁).individuals ind = (i.withAnonymous a₂).individuals ind := by
    intro ind hind
    cases ind with
    | named _ => rfl
    | anonymous d k => exact hagree d k hind
  cases ax with
  | subClassOf a b =>
    exact forall_congr' fun x => imp_congr
      (hCE a (fun d k h => hagree d k (by simp [axInds, h])) x)
      (hCE b (fun d k h => hagree d k (by simp [axInds, h])) x)
  | equivalentClasses cs =>
    exact forall_congr' fun a => imp_congr_right fun ha =>
      forall_congr' fun b => imp_congr_right fun hb =>
      forall_congr' fun x => iff_congr
        (hCE a (fun d k h => hagree d k (List.mem_flatMap.mpr ⟨a, ha, h⟩)) x)
        (hCE b (fun d k h => hagree d k (List.mem_flatMap.mpr ⟨b, hb, h⟩)) x)
  | disjointClasses cs =>
    have hpw : ∀ l : List ClassExpr, (∀ c ∈ l, c ∈ cs) →
        ((l.Pairwise fun a b => ∀ x, ¬ (classHolds (i.withAnonymous a₁) x a ∧ classHolds (i.withAnonymous a₁) x b)) ↔
         (l.Pairwise fun a b => ∀ x, ¬ (classHolds (i.withAnonymous a₂) x a ∧ classHolds (i.withAnonymous a₂) x b))) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hl; simp only [List.pairwise_cons]
        exact and_congr (forall_congr' fun b => imp_congr_right fun hb =>
          forall_congr' fun x => not_congr (and_congr
            (hCE a (fun d k h => hagree d k (List.mem_flatMap.mpr ⟨a, hl a (List.mem_cons_self ..), h⟩)) x)
            (hCE b (fun d k h => hagree d k (List.mem_flatMap.mpr ⟨b, hl b (List.mem_cons_of_mem _ hb), h⟩)) x)))
          (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
    exact hpw cs (fun _ h => h)
  | disjointUnion h cs =>
    have hpw : ∀ l : List ClassExpr, (∀ c ∈ l, c ∈ cs) →
        ((l.Pairwise fun a b => ∀ x, ¬ (classHolds (i.withAnonymous a₁) x a ∧ classHolds (i.withAnonymous a₁) x b)) ↔
         (l.Pairwise fun a b => ∀ x, ¬ (classHolds (i.withAnonymous a₂) x a ∧ classHolds (i.withAnonymous a₂) x b))) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hl; simp only [List.pairwise_cons]
        exact and_congr (forall_congr' fun b => imp_congr_right fun hb =>
          forall_congr' fun x => not_congr (and_congr
            (hCE a (fun d k h => hagree d k (List.mem_flatMap.mpr ⟨a, hl a (List.mem_cons_self ..), h⟩)) x)
            (hCE b (fun d k h => hagree d k (List.mem_flatMap.mpr ⟨b, hl b (List.mem_cons_of_mem _ hb), h⟩)) x)))
          (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
    refine and_congr (forall_congr' fun x => iff_congr Iff.rfl ?_) (hpw cs (fun _ h => h))
    constructor
    · rintro ⟨c, hcm, hc⟩; exact ⟨c, hcm, (hCE c (fun d k h => hagree d k (List.mem_flatMap.mpr ⟨c, hcm, h⟩)) x).mp hc⟩
    · rintro ⟨c, hcm, hc⟩; exact ⟨c, hcm, (hCE c (fun d k h => hagree d k (List.mem_flatMap.mpr ⟨c, hcm, h⟩)) x).mpr hc⟩
  | objectPropertyDomain _ c =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => hCE c hagree x
  | objectPropertyRange _ c =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => hCE c hagree y
  | dataPropertyDomain _ c =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => hCE c hagree x
  | dataPropertyRange r t =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
      (dataHolds_withAnonymous i a₁ y t).trans (dataHolds_withAnonymous i a₂ y t).symm
  | datatypeDefinition r t =>
    exact forall_congr' fun y => iff_congr Iff.rfl
      ((dataHolds_withAnonymous i a₁ y t).trans (dataHolds_withAnonymous i a₂ y t).symm)
  | hasKey c rs ds =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (hCE c hagree x) (imp_congr (hCE c hagree y) Iff.rfl)
  | sameIndividuals as =>
    refine forall_congr' fun a => imp_congr_right fun ha =>
      forall_congr' fun b => imp_congr_right fun hb => ?_
    rw [hInd a ha, hInd b hb]; exact Iff.rfl
  | differentIndividuals as =>
    have hpw : ∀ l : List Individual, (∀ a ∈ l, a ∈ as) →
        ((l.Pairwise fun a b => (i.withAnonymous a₁).individuals a ≠ (i.withAnonymous a₁).individuals b) ↔
         (l.Pairwise fun a b => (i.withAnonymous a₂).individuals a ≠ (i.withAnonymous a₂).individuals b)) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro hl; simp only [List.pairwise_cons]
        refine and_congr (forall_congr' fun b => imp_congr_right fun hb => ?_)
          (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
        rw [hInd a (hl a (List.mem_cons_self ..)), hInd b (hl b (List.mem_cons_of_mem _ hb))]
        exact Iff.rfl
    exact hpw as (fun _ h => h)
  | classAssertion c a =>
    rw [show axiomHolds (i.withAnonymous a₁) (.classAssertion c a) =
        classHolds (i.withAnonymous a₁) ((i.withAnonymous a₁).individuals a) c from rfl,
        show axiomHolds (i.withAnonymous a₂) (.classAssertion c a) =
        classHolds (i.withAnonymous a₂) ((i.withAnonymous a₂).individuals a) c from rfl,
        hInd a (by simp [axInds])]
    exact hCE c (fun d k h => hagree d k (by simp [axInds, h])) _
  | objectAssertion r a b =>
    simp only [axiomHolds, hInd a (by simp [axInds]), hInd b (by simp [axInds])]
    exact Iff.rfl
  | negativeObjectAssertion r a b =>
    simp only [axiomHolds, hInd a (by simp [axInds]), hInd b (by simp [axInds])]
    exact Iff.rfl
  | dataAssertion r a l =>
    simp only [axiomHolds, hInd a (by simp [axInds])]
    exact Iff.rfl
  | negativeDataAssertion r a l =>
    simp only [axiomHolds, hInd a (by simp [axInds])]
    exact Iff.rfl
  | subObjectPropertyChain rs s =>
    have hrp : ∀ l x y, rolePath (i.withAnonymous a₁) l x y ↔ rolePath (i.withAnonymous a₂) l x y := by
      intro l; induction l with
      | nil => intro _ _; exact Iff.rfl
      | cons r rest ih => intro x y; exact exists_congr fun z => and_congr Iff.rfl (ih z y)
    exact forall_congr' fun x => forall_congr' fun y => imp_congr (hrp rs x y) Iff.rfl
  | subObjectProperty _ _ | equivalentObjectProperties _ | disjointObjectProperties _
  | inverseObjectProperties _ _ | functionalObjectProperty _ | inverseFunctionalObjectProperty _
  | reflexiveObjectProperty _ | irreflexiveObjectProperty _ | symmetricObjectProperty _
  | asymmetricObjectProperty _ | transitiveObjectProperty _ | subDataProperty _ _
  | equivalentDataProperties _ | disjointDataProperties _ | functionalDataProperty _ => exact Iff.rfl

/-! ## 6. Unconditional Satisfiability and Entailment Transfer -/

/-- **Unconditional satisfiability transfer**: every rule-free OWL 2 DL ontology has the same
    satisfiability under `datatypeMap` and the official OWL 2 `realDatatypeMap`. -/
theorem _root_.Sabrina.OWL2.satisfiable_real_iff_all (o : Ontology) :
    Satisfiable datatypeMap o ↔ Satisfiable realDatatypeMap o := by
  constructor
  · rintro ⟨i, assign, hs⟩
    obtain ⟨j, eObj, heq⟩ := exists_real_model_equiv o i
    exact ⟨j, fun d k => eObj ▸ assign d k, fun ax hax => (heq assign ax hax).mpr (hs ax hax)⟩
  · rintro ⟨i, assign, hs⟩
    obtain ⟨j, _, _, hsat, _⟩ := exists_rat_model_equiv o (i.withAnonymous assign)
    exact ⟨j, satisfies_models fun ax hax => (hsat ax hax).mpr (hs ax hax)⟩

/-- **Unconditional entailment transfer**: every rule-free OWL 2 DL ontology and query have
    the same entailment relation under `datatypeMap` and the official OWL 2 `realDatatypeMap`. -/
theorem _root_.Sabrina.OWL2.entails_real_iff_all (o q : Ontology) :
    Entails datatypeMap o q ↔ Entails realDatatypeMap o q := by
  constructor
  · intro h i ho
    apply Classical.byContradiction
    intro hnq
    obtain ⟨assign₀, hs₀⟩ := ho
    obtain ⟨j, incl, _, hsat, hMain⟩ := exists_rat_model_equiv (o ++ q) (i.withAnonymous assign₀)
    have hjo : models j o :=
      satisfies_models fun ax hax => (hsat ax (List.mem_append_left _ hax)).mpr (hs₀ ax hax)
    obtain ⟨assignJ, hsJ⟩ := h j hjo
    apply hnq
    refine ⟨fun d k => incl (assignJ d k), fun ax hax => ?_⟩
    exact (hMain assignJ ax (List.mem_append_right _ hax)).mp (hsJ ax hax)
  · intro h i ho
    apply Classical.byContradiction
    intro hnq
    obtain ⟨assign₀, hs₀⟩ := ho
    obtain ⟨j, eObj, heq⟩ := exists_real_model_equiv (o ++ q) i
    have hjo : models j o :=
      ⟨fun d k => eObj ▸ assign₀ d k, fun ax hax =>
        (heq assign₀ ax (List.mem_append_left _ hax)).mpr (hs₀ ax hax)⟩
    obtain ⟨assignJ, hsJ⟩ := h j hjo
    apply hnq
    refine ⟨fun d k => eObj ▸ assignJ d k, fun ax hax => ?_⟩
    have hcast : ∀ {α β : Type} (h : β = α) (f : String → String → β),
        (fun d k => h ▸ (h ▸ f d k)) = f := by
      intro α β h f; subst h; rfl
    exact (heq (fun d k => eObj ▸ assignJ d k) ax (List.mem_append_right _ hax)).mp
      (by rw [hcast eObj assignJ]; exact hsJ ax hax)

end Sabrina.OWL2.RealTransferFull

