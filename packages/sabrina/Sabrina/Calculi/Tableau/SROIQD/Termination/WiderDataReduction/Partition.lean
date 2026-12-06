import Sabrina.Calculi.Tableau.SROIQD.Termination.OWLUniversal
import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataAlgebra
import Sabrina.Calculi.Tableau.SROIQD.Termination.BuiltInDataProps
import Sabrina.Calculi.Tableau.SROIQD.Termination.UniversalRoleAxioms

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.BlockedForest
open Sabrina.RoleChains (findRank)

/-! ### 1. Constructive base-10 natural literals and integer-interval data ranges -/

private def digitChar : Nat → Char
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | _ => '9'

private theorem asciiDigit_digitChar (d : Nat) : AsciiDigit (digitChar d) := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | _ + 9 => simp only [digitChar]; decide

private theorem decimalValue_digitChar {d : Nat} (hd : d < 10) :
    decimalValue [digitChar d] = d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

def natToDigits (n : Nat) : List Char :=
  if n < 10 then [digitChar n]
  else natToDigits (n / 10) ++ [digitChar (n % 10)]
termination_by n

private theorem decimalValue_append_singleton (cs : List Char) (c : Char) :
    decimalValue (cs ++ [c]) = decimalValue cs * 10 + decimalValue [c] := by
  induction cs with
  | nil => simp [decimalValue]
  | cons a rest ih =>
    simp only [List.cons_append, decimalValue, List.length_append, List.length_singleton, ih]
    rw [Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

private theorem magnitudeLexical_natToDigits (n : Nat) :
    MagnitudeLexical (natToDigits n) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natToDigits
    split
    · rename_i hlt
      refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact asciiDigit_digitChar n
      · exact (decimalValue_digitChar hlt).symm
    · rename_i hge
      have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨hne, hall, hval⟩ := ih (n / 10) hlt
      refine ⟨by simp, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hall c h1
        · simp only [List.mem_singleton] at h2; subst h2; exact asciiDigit_digitChar (n % 10)
      · rw [decimalValue_append_singleton, ← hval, decimalValue_digitChar (Nat.mod_lt n (by decide))]
        omega

/-- Constructive `xsd:integer` literal denoting `Int.ofNat n`. -/
def natLit (n : Nat) : Literal :=
  ⟨String.ofList (natToDigits n), xsd "integer"⟩

theorem decodeLiteral_natLit (n : Nat) :
    decodeLiteral (natLit n) = some (.integer (Int.ofNat n)) := by
  have hb : integerBounds (xsd "integer") = some {} := rfl
  rw [natLit, decodeInteger_iff hb]
  exact ⟨SignedIntegerLexical.unsigned (by simpa using magnitudeLexical_natToDigits n), trivial, trivial⟩

/-- Closed `xsd:integer` interval `[lo, hi]` as a `DataRange.isSROIQD` atom. -/
def intIntervalDR (lo hi : Nat) : DataRange :=
  .restriction (xsd "integer")
    [⟨xsd "minInclusive", natLit lo⟩, ⟨xsd "maxInclusive", natLit hi⟩]

private theorem rat_ofInt_le_iff (a b : Int) : Rat.ofInt a ≤ Rat.ofInt b ↔ a ≤ b := by
  simp [Rat.le_iff]

theorem dataHolds_intIntervalDR_iff (i : Interpretation datatypeMap) (y : i.Data) (lo hi : Nat) :
    dataHolds i y (intIntervalDR lo hi) ↔
      ∃ n : Nat, lo ≤ n ∧ n ≤ hi ∧ y = i.embedValue (.integer (Int.ofNat n)) := by
  have hsup : datatypeMap.builtin (xsd "integer") := (by decide : supportedDatatype (xsd "integer") = true)
  have hdecLo := decodeLiteral_natLit lo
  have hdecHi := decodeLiteral_natLit hi
  simp only [intIntervalDR, dataHolds, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, i.datatypeAgreement (xsd "integer") hsup y]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hlo, hhi⟩
    obtain ⟨z, _, rfl⟩ := (valueSpace_integerSubtype_iff (t := xsd "integer") (bounds := {}) rfl v).mp hv
    have hlo' := (checkFacet_iff _ _ _ _).mp ((facetHolds_iff_check i _ _ _ _ hdecLo).mp hlo)
    have hhi' := (checkFacet_iff _ _ _ _).mp ((facetHolds_iff_check i _ _ _ _ hdecHi).mp hhi)
    simp only [facetSpace] at hlo' hhi'
    obtain ⟨_, o1, ho1, hh1⟩ := hlo'
    obtain ⟨_, o2, ho2, hh2⟩ := hhi'
    have ho1' : o1 = .minInclusive := Option.some.inj (ho1.symm.trans (by decide))
    have ho2' : o2 = .maxInclusive := Option.some.inj (ho2.symm.trans (by decide))
    subst ho1'; subst ho2'
    simp only [OrderFacet.holds, rat_ofInt_le_iff, Int.ofNat_eq_natCast] at hh1 hh2
    have hlo' : (lo : Int) ≤ z := hh1
    have hhi' : z ≤ (hi : Int) := hh2
    refine ⟨z.toNat, by omega, by omega, ?_⟩
    congr 2
    rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg (by omega)]
  · rintro ⟨n, hlo, hhi, rfl⟩
    have hv : valueSpace (xsd "integer") (.integer (Int.ofNat n)) :=
      (valueSpace_integerSubtype_iff (t := xsd "integer") (bounds := {}) rfl _).mpr
        ⟨Int.ofNat n, ⟨trivial, trivial⟩, rfl⟩
    refine ⟨⟨.integer (Int.ofNat n), hv, rfl⟩, ?_, ?_⟩
    · apply (facetHolds_iff_check i _ _ _ _ hdecLo).mpr
      apply (checkFacet_iff _ _ _ _).mpr
      exact ⟨hv, .minInclusive, rfl, by simp [OrderFacet.holds, rat_ofInt_le_iff]; omega⟩
    · apply (facetHolds_iff_check i _ _ _ _ hdecHi).mpr
      apply (checkFacet_iff _ _ _ _).mpr
      exact ⟨hv, .maxInclusive, rfl, by simp [OrderFacet.holds, rat_ofInt_le_iff]; omega⟩

/-- Finite union of closed `xsd:integer` intervals. -/
def intIntervalsDR : List (Nat × Nat) → DataRange
  | [] => .complement (.datatype literalDatatype)
  | [p] => intIntervalDR p.1 p.2
  | p :: rest => .union (intIntervalDR p.1 p.2) (intIntervalsDR rest)

private def prependInterval (iv : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [iv]
  | next :: rest =>
    if iv.1 ≤ iv.2 ∧ next.1 ≤ next.2 ∧ iv.1 ≤ next.2 + 1 ∧ next.1 ≤ iv.2 + 1 then
      (min iv.1 next.1, max iv.2 next.2) :: rest
    else iv :: next :: rest

private def compactIntervals (ivs : List (Nat × Nat)) : List (Nat × Nat) :=
  ivs.foldr prependInterval []

private theorem prependInterval_covers (iv : Nat × Nat) (ivs : List (Nat × Nat)) (n : Nat) :
    (∃ p ∈ prependInterval iv ivs, p.1 ≤ n ∧ n ≤ p.2) ↔
    (iv.1 ≤ n ∧ n ≤ iv.2) ∨ ∃ p ∈ ivs, p.1 ≤ n ∧ n ≤ p.2 := by
  cases ivs with
  | nil => simp [prependInterval]
  | cons next rest =>
    by_cases h : iv.1 ≤ iv.2 ∧ next.1 ≤ next.2 ∧ iv.1 ≤ next.2 + 1 ∧ next.1 ≤ iv.2 + 1
    · simp only [prependInterval, if_pos h]
      have hmerge : (min iv.1 next.1 ≤ n ∧ n ≤ max iv.2 next.2) ↔
          (iv.1 ≤ n ∧ n ≤ iv.2) ∨ (next.1 ≤ n ∧ n ≤ next.2) := by
        obtain ⟨_, _, _, _⟩ := h
        omega
      simp only [List.mem_cons, exists_eq_or_imp, hmerge, or_assoc]
    · simp only [prependInterval, if_neg h, List.mem_cons, exists_eq_or_imp]

private theorem compactIntervals_covers (ivs : List (Nat × Nat)) (n : Nat) :
    (∃ p ∈ compactIntervals ivs, p.1 ≤ n ∧ n ≤ p.2) ↔
    ∃ p ∈ ivs, p.1 ≤ n ∧ n ≤ p.2 := by
  induction ivs with
  | nil => rfl
  | cons iv rest ih =>
    change (∃ p ∈ prependInterval iv (compactIntervals rest), p.1 ≤ n ∧ n ≤ p.2) ↔ _
    rw [prependInterval_covers, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

theorem dataHolds_intIntervalsDR_iff (i : Interpretation datatypeMap) (y : i.Data)
    (ivs : List (Nat × Nat)) :
    dataHolds i y (intIntervalsDR ivs) ↔
      ∃ p ∈ ivs, ∃ n : Nat, p.1 ≤ n ∧ n ≤ p.2 ∧ y = i.embedValue (.integer (Int.ofNat n)) := by
  induction ivs with
  | nil =>
    simp [intIntervalsDR, dataHolds, i.literalDatatypeExt y]
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [intIntervalsDR, List.mem_singleton, exists_eq_left, dataHolds_intIntervalDR_iff]
    | cons q qs =>
      simp only [intIntervalsDR, dataHolds, dataHolds_intIntervalDR_iff, ih, List.mem_cons,
        exists_eq_or_imp]

theorem dataHolds_intIntervalsDR_compact_iff (i : Interpretation datatypeMap) (y : i.Data)
    (ivs : List (Nat × Nat)) :
    dataHolds i y (intIntervalsDR (compactIntervals ivs)) ↔ dataHolds i y (intIntervalsDR ivs) := by
  rw [dataHolds_intIntervalsDR_iff, dataHolds_intIntervalsDR_iff]
  constructor
  · rintro ⟨p, hp, n, hlo, hhi, hy⟩
    obtain ⟨q, hq, hqlo, hqhi⟩ := (compactIntervals_covers ivs n).mp ⟨p, hp, hlo, hhi⟩
    exact ⟨q, hq, n, hqlo, hqhi, hy⟩
  · rintro ⟨p, hp, n, hlo, hhi, hy⟩
    obtain ⟨q, hq, hqlo, hqhi⟩ := (compactIntervals_covers ivs n).mpr ⟨p, hp, hlo, hhi⟩
    exact ⟨q, hq, n, hqlo, hqhi, hy⟩

def allSlotsDR (totalSlots : Nat) : DataRange :=
  if totalSlots = 0 then .complement (.datatype literalDatatype)
  else intIntervalDR 0 (totalSlots - 1)

theorem dataHolds_allSlotsDR_iff (i : Interpretation datatypeMap) (y : i.Data) (totalSlots : Nat) :
    dataHolds i y (allSlotsDR totalSlots) ↔
      ∃ n : Nat, n < totalSlots ∧ y = i.embedValue (.integer (Int.ofNat n)) := by
  unfold allSlotsDR
  split
  · rename_i hz
    subst hz
    simp [dataHolds, i.literalDatatypeExt y]
  · rename_i hnz
    rw [dataHolds_intIntervalDR_iff]
    constructor
    · rintro ⟨n, _, hle, rfl⟩; exact ⟨n, by omega, rfl⟩
    · rintro ⟨n, hlt, rfl⟩; exact ⟨n, Nat.zero_le _, by omega, rfl⟩

/-! ### 2. Problem-level data collection, witness demand, and admissibility -/

def _root_.Sabrina.OWL2.SROIQD.Concept.dataRangesOf : Concept → List DataRange
  | .conj a b | .disj a b => a.dataRangesOf ++ b.dataRangesOf
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => c.dataRangesOf
  | .dataSome _ d | .dataAll _ d | .dataMin _ _ d | .dataMax _ _ d => [d]
  | _ => []

def _root_.Sabrina.OWL2.SROIQD.Concept.dataLiteralsOf : Concept → List Literal
  | .conj a b | .disj a b => a.dataLiteralsOf ++ b.dataLiteralsOf
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => c.dataLiteralsOf
  | .dataValue _ l _ => [l]
  | _ => []

def _root_.Sabrina.OWL2.SROIQD.Concept.dataPropsOf : Concept → List IRI
  | .conj a b | .disj a b => a.dataPropsOf ++ b.dataPropsOf
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => c.dataPropsOf
  | .dataSome dp _ | .dataAll dp _ | .dataValue dp _ _
  | .dataMin _ dp _ | .dataMax _ dp _ => [dp]
  | _ => []

def _root_.Sabrina.OWL2.SROIQD.Concept.dataDemand : Concept → Nat
  | .conj a b | .disj a b => a.dataDemand + b.dataDemand
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => c.dataDemand
  | .dataSome _ _ => 1
  | .dataAll _ _ => 1
  | .dataMin n _ _ => n
  | .dataMax n _ _ => n + 1
  | _ => 0

def _root_.Sabrina.OWL2.SROIQD.Problem.allConcepts (p : Problem) : List Concept :=
  p.root ::
  (((p.tbox.flatMap fun q => [q.sub, q.sup]) ++
    (p.keys.map fun k => k.cls)) ++
    (p.classAssertions.map Prod.snd))

def _root_.Sabrina.OWL2.SROIQD.Problem.allDataProps (p : Problem) : List IRI :=
  ((p.allConcepts.flatMap Concept.dataPropsOf) ++
    (p.dataRanges.map Prod.fst) ++
    (p.subData.flatMap fun ab => [ab.1, ab.2]) ++
    (p.disjointData.flatMap fun ab => [ab.1, ab.2]) ++
    p.funcData ++
    (p.keys.flatMap KeyAxiom.dataProps) ++
    (p.dataAssertions.map Prod.fst) ++
    (p.negDataAssertions.map Prod.fst)).eraseDups

def _root_.Sabrina.OWL2.SROIQD.Problem.allDataLiterals (p : Problem) : List Literal :=
  ((p.allConcepts.flatMap Concept.dataLiteralsOf) ++
    (p.dataAssertions.map fun x => x.2.2) ++
    (p.negDataAssertions.map fun x => x.2.2)).eraseDups

def _root_.Sabrina.OWL2.SROIQD.Problem.allDataRanges (p : Problem) : List DataRange :=
  (p.allConcepts.flatMap Concept.dataRangesOf) ++ (p.dataRanges.map Prod.snd)

def _root_.Sabrina.OWL2.SROIQD.Problem.allDataAtoms (p : Problem) : List DataRange :=
  (p.allDataRanges.flatMap atomsOfDataRange).eraseDups

def _root_.Sabrina.OWL2.SROIQD.Problem.localDataDemand (p : Problem) : Nat :=
  (p.allConcepts.map Concept.dataDemand).sum

def _root_.Sabrina.OWL2.SROIQD.Problem.widerWitnessCap (p : Problem) : Nat :=
  let mult := if p.keys.all (fun k => k.dataProps.isEmpty) then 1 else 1 + p.nominals.length
  max 1 (mult * p.localDataDemand)

/-! ### 2b. Family- and Subtype-Pruned Venn Partition Construction -/

/-- Pairwise-disjoint primitive OWL 2 value-space families. -/
inductive DataFamily where
  | numeric
  | float
  | double
  | string
  | boolean
  | dateTime
  | hexBinary
  | base64
  | anyURI
  | xmlLiteral
  deriving DecidableEq, Repr

def valueFamily : Value → DataFamily
  | .number _ | .irrational _ => .numeric
  | .float _ => .float
  | .double _ => .double
  | .plainLiteral _ _ => .string
  | .boolean _ => .boolean
  | .dateTime _ => .dateTime
  | .hexBinary _ => .hexBinary
  | .base64Binary _ => .base64
  | .anyURI _ => .anyURI
  | .xmlLiteral _ => .xmlLiteral

def datatypeFamily? (t : IRI) : Option DataFamily :=
  if t == xsd "float" then some .float
  else if t == xsd "double" then some .double
  else if t == xsd "boolean" then some .boolean
  else if t == xsd "dateTime" || t == xsd "dateTimeStamp" then some .dateTime
  else if t == xsd "hexBinary" then some .hexBinary
  else if t == xsd "base64Binary" then some .base64
  else if t == xsd "anyURI" then some .anyURI
  else if t == rdf "XMLLiteral" then some .xmlLiteral
  else if t == owlReal || t == owlRational || t == xsd "decimal" || (integerBounds t).isSome then
    some .numeric
  else if isStringDatatype t then some .string
  else none

def atomDatatypeW : DataRange → Option IRI
  | .datatype t | .restriction t _ => some t
  | _ => none

def atomFamily? : DataRange → Option DataFamily
  | .datatype t | .restriction t _ => datatypeFamily? t
  | .oneOf ls =>
    match decodeLiteralsList ls with
    | some (v :: vs) =>
      let f := valueFamily v
      if vs.all (fun w => valueFamily w == f) then some f else none
    | _ => none
  | _ => none

/-- Reflexive-transitive subtype check across OWL 2 numeric, string, and dateTime
    datatype hierarchies (verified sound by `checkValue_of_isSubtypeDatatype`). -/
def isSubtypeDatatype (sub sup : IRI) : Bool :=
  if sub == sup then true
  else if sup == owlReal then datatypeFamily? sub == some .numeric
  else if sup == owlRational then sub != owlReal && datatypeFamily? sub == some .numeric
  else if sup == xsd "decimal" then
    sub != owlReal && sub != owlRational && datatypeFamily? sub == some .numeric
  else if sup == xsd "integer" then (integerBounds sub).isSome
  else if sup == rdf "PlainLiteral" then datatypeFamily? sub == some .string
  else if sup == xsd "string" then sub != rdf "PlainLiteral" && datatypeFamily? sub == some .string
  else if sup == xsd "dateTime" then sub == xsd "dateTimeStamp"
  else
    match integerBounds sub, integerBounds sup with
    | some b1, some b2 =>
      (match b2.lower with
       | none => true
       | some lo2 => match b1.lower with | some lo1 => lo2 ≤ lo1 | none => false) &&
      (match b2.upper with
       | none => true
       | some hi2 => match b1.upper with | some hi1 => hi1 ≤ hi2 | none => false)
    | _, _ => false

private theorem checkValue_family {t : IRI} {f : DataFamily} {v : Value}
    (hf : datatypeFamily? t = some f) (hc : checkValue t v = true) :
    valueFamily v = f := by
  have hvs := (checkValue_iff t v).mp hc
  unfold datatypeFamily? at hf
  split at hf
  · rename_i h; have ht := beq_iff_eq.mp h; subst ht; cases hf
    cases v with
    | float _ => rfl
    | double fv => have := ((valueSpace_double_iff _ fv).mp hvs).1; simp [xsd] at this
    | dateTime dt => rcases ((valueSpace_dateTime_iff _ dt).mp hvs).2 with h1 | ⟨h1, _⟩ <;> simp [xsd] at h1
    | _ => rw [checkValue_ordered_false (by decide : isOrderedDatatype (xsd "float") = true) rfl] at hc; cases hc
  · split at hf
    · rename_i h; have ht := beq_iff_eq.mp h; subst ht; cases hf
      cases v with
      | double _ => rfl
      | float fv => have := ((valueSpace_float_iff _ fv).mp hvs).1; simp [xsd] at this
      | dateTime dt => rcases ((valueSpace_dateTime_iff _ dt).mp hvs).2 with h1 | ⟨h1, _⟩ <;> simp [xsd] at h1
      | _ => rw [checkValue_ordered_false (by decide : isOrderedDatatype (xsd "double") = true) rfl] at hc; cases hc
    · split at hf
      · rename_i h; have ht := beq_iff_eq.mp h; subst ht; cases hf
        obtain ⟨_, rfl⟩ := (valueSpace_boolean_iff v).mp hvs; rfl
      · split at hf
        · rename_i h; cases hf
          simp only [Bool.or_eq_true, beq_iff_eq] at h
          cases v with
          | dateTime _ => rfl
          | float fv =>
            have h1 := ((valueSpace_float_iff _ fv).mp hvs).1
            rcases h with rfl | rfl <;> simp [xsd] at h1
          | double fv =>
            have h1 := ((valueSpace_double_iff _ fv).mp hvs).1
            rcases h with rfl | rfl <;> simp [xsd] at h1
          | _ =>
            rcases h with rfl | rfl
            · rw [checkValue_ordered_false (by decide : isOrderedDatatype (xsd "dateTime") = true) rfl] at hc; cases hc
            · rw [checkValue_ordered_false (by decide : isOrderedDatatype (xsd "dateTimeStamp") = true) rfl] at hc; cases hc
        · split at hf
          · rename_i h; have ht := beq_iff_eq.mp h; subst ht; cases hf
            obtain ⟨_, rfl⟩ := (valueSpace_hexBinary_iff v).mp hvs; rfl
          · split at hf
            · rename_i h; have ht := beq_iff_eq.mp h; subst ht; cases hf
              obtain ⟨_, rfl⟩ := (valueSpace_base64Binary_iff v).mp hvs; rfl
            · split at hf
              · rename_i h; have ht := beq_iff_eq.mp h; subst ht; cases hf
                cases v with
                | anyURI _ => rfl
                | plainLiteral _ _ =>
                  rcases valueSpace_plainLiteral_iri hvs with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
                    simp [rdf, xsd] at h1
                | _ => rw [checkValue_lexical_false (by decide : isLexicalDatatype (xsd "anyURI") = true) rfl] at hc; cases hc
              · split at hf
                · rename_i h; have ht := beq_iff_eq.mp h; subst ht; cases hf
                  obtain ⟨_, _, rfl⟩ := (valueSpace_xmlLiteral_iff v).mp hvs; rfl
                · split at hf
                  · rename_i h; cases hf
                    simp only [Bool.or_eq_true, beq_iff_eq] at h
                    rcases h with ((rfl | rfl) | rfl) | hib
                    · rcases (valueSpace_real_iff v).mp hvs with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
                    · obtain ⟨_, rfl⟩ := (valueSpace_rational_iff v).mp hvs; rfl
                    · obtain ⟨_, _, rfl⟩ := (valueSpace_decimal_iff v).mp hvs; rfl
                    · obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hib
                      obtain ⟨_, _, rfl⟩ := (valueSpace_integerSubtype_iff hbs v).mp hvs; rfl
                  · split at hf
                    · rename_i h; cases hf
                      simp only [isStringDatatype, Bool.or_eq_true, beq_iff_eq] at h
                      rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
                      · obtain ⟨_, _, rfl⟩ := valueSpace_plainLiteral_is_plain hvs; rfl
                      · obtain ⟨_, rfl⟩ := (valueSpace_string_iff v).mp hvs; rfl
                      · obtain ⟨_, rfl⟩ := (valueSpace_string_iff v).mp (valueSpace_string_of_subtype (by decide) hvs); rfl
                      · obtain ⟨_, rfl⟩ := (valueSpace_string_iff v).mp (valueSpace_string_of_subtype (by decide) hvs); rfl
                      · obtain ⟨_, rfl⟩ := (valueSpace_string_iff v).mp (valueSpace_string_of_subtype (by decide) hvs); rfl
                      · obtain ⟨_, rfl⟩ := (valueSpace_string_iff v).mp (valueSpace_string_of_subtype (by decide) hvs); rfl
                      · obtain ⟨_, rfl⟩ := (valueSpace_string_iff v).mp (valueSpace_string_of_subtype (by decide) hvs); rfl
                      · obtain ⟨_, rfl⟩ := (valueSpace_string_iff v).mp (valueSpace_string_of_subtype (by decide) hvs); rfl
                    · cases hf

theorem datatypeFamily_literal_none : datatypeFamily? literalDatatype = none := by
  decide

theorem evalWiderAtom_family {a : DataRange} {f : DataFamily} {v : Value}
    (hf : atomFamily? a = some f) (hev : evalWiderAtom a v = true) :
    valueFamily v = f := by
  cases a with
  | datatype t =>
    have hne : t ≠ literalDatatype := by
      intro he; subst he
      simp [atomFamily?, datatypeFamily_literal_none] at hf
    have hc : checkValue t v = true := by simpa [evalWiderAtom, hne] using hev
    exact checkValue_family hf hc
  | restriction t fs =>
    have hc : checkValue t v = true := (Bool.and_eq_true_iff.mp hev).1
    exact checkValue_family hf hc
  | oneOf ls =>
    simp only [atomFamily?] at hf
    cases hdl : decodeLiteralsList ls with
    | none => rw [hdl] at hf; cases hf
    | some vs =>
      rw [hdl] at hf
      cases vs with
      | nil => cases hf
      | cons v0 rest =>
        simp only [] at hf
        split at hf
        · rename_i hall
          cases hf
          have hvMem : v ∈ v0 :: rest := by
            simp only [evalWiderAtom, hdl] at hev
            exact List.contains_iff_mem.mp hev
          rcases List.mem_cons.mp hvMem with rfl | hrest
          · rfl
          · exact beq_iff_eq.mp (List.all_eq_true.mp hall v hrest)
        · cases hf
  | _ => simp [atomFamily?] at hf

theorem atomFamily_ne_literal {a : DataRange} {f : DataFamily}
    (hf : atomFamily? a = some f) : a ≠ .datatype literalDatatype := by
  intro he; subst he
  simp [atomFamily?, datatypeFamily_literal_none] at hf

theorem checkValue_of_isSubtypeDatatype {sub sup : IRI} {v : Value}
    (hsub : isSubtypeDatatype sub sup = true) (hc : checkValue sub v = true) :
    checkValue sup v = true := by
  have hvs := (checkValue_iff sub v).mp hc
  rw [checkValue_iff]
  unfold isSubtypeDatatype at hsub
  split at hsub
  · exact beq_iff_eq.mp ‹_› ▸ hvs
  · split at hsub
    · rename_i h1; have hsup := beq_iff_eq.mp h1; subst hsup
      have hfam := checkValue_family (beq_iff_eq.mp hsub) hc
      cases v with
      | number q => exact (valueSpace_real_iff _).mpr (Or.inl ⟨q, rfl⟩)
      | irrational q =>
        have hsubReal : sub = owlReal := ((valueSpace_irrational_iff sub q).mp hvs).1
        exact hsubReal ▸ hvs
      | _ => simp [valueFamily] at hfam
    · split at hsub
      · rename_i h2; have hsup := beq_iff_eq.mp h2; subst hsup
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hsub
        have hfam := checkValue_family hsub.2 hc
        cases v with
        | number q => exact (valueSpace_rational_iff _).mpr ⟨q, rfl⟩
        | irrational q =>
          have hsubReal : sub = owlReal := ((valueSpace_irrational_iff sub q).mp hvs).1
          exact (hsub.1 hsubReal).elim
        | _ => simp [valueFamily] at hfam
      · split at hsub
        · rename_i h3; have hsup := beq_iff_eq.mp h3; subst hsup
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hsub
          have hnum : sub = xsd "decimal" ∨ (integerBounds sub).isSome = true := by
            have hfam := hsub.2
            unfold datatypeFamily? at hfam
            split at hfam
            · cases hfam
            · split at hfam
              · cases hfam
              · split at hfam
                · cases hfam
                · split at hfam
                  · cases hfam
                  · split at hfam
                    · cases hfam
                    · split at hfam
                      · cases hfam
                      · split at hfam
                        · cases hfam
                        · split at hfam
                          · cases hfam
                          · split at hfam
                            · rename_i h9
                              simp only [Bool.or_eq_true, beq_iff_eq] at h9
                              rcases h9 with ((rfl | rfl) | rfl) | hib
                              · exact (hsub.1.1 rfl).elim
                              · exact (hsub.1.2 rfl).elim
                              · exact .inl rfl
                              · exact .inr hib
                            · split at hfam <;> cases hfam
          rcases hnum with rfl | hib
          · exact hvs
          · obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hib
            obtain ⟨z, _, rfl⟩ := (valueSpace_integerSubtype_iff hbs _).mp hvs
            exact (valueSpace_decimal_iff _).mpr ⟨Rat.ofInt z, ⟨z, 0, by apply Rat.ext <;> simp [Rat.num_mkRat, Rat.den_mkRat]⟩, rfl⟩
        · split at hsub
          · rename_i h4; have hsup := beq_iff_eq.mp h4; subst hsup
            obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hsub
            obtain ⟨z, _, rfl⟩ := (valueSpace_integerSubtype_iff hbs _).mp hvs
            exact (valueSpace_integer_iff _).mpr ⟨z, rfl⟩
          · split at hsub
            · rename_i h5; have hsup := beq_iff_eq.mp h5; subst hsup
              have hfam := checkValue_family (beq_iff_eq.mp hsub) hc
              cases v with
              | plainLiteral s lang =>
                rcases valueSpace_plainLiteral_iri hvs with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hvs
                · exact valueSpace_string_to_plainLiteral hvs
                · exact valueSpace_string_to_plainLiteral (valueSpace_string_of_subtype (by decide) hvs)
                · exact valueSpace_string_to_plainLiteral (valueSpace_string_of_subtype (by decide) hvs)
                · exact valueSpace_string_to_plainLiteral (valueSpace_string_of_subtype (by decide) hvs)
                · exact valueSpace_string_to_plainLiteral (valueSpace_string_of_subtype (by decide) hvs)
                · exact valueSpace_string_to_plainLiteral (valueSpace_string_of_subtype (by decide) hvs)
                · exact valueSpace_string_to_plainLiteral (valueSpace_string_of_subtype (by decide) hvs)
              | _ => simp [valueFamily] at hfam
            · split at hsub
              · rename_i h6; have hsup := beq_iff_eq.mp h6; subst hsup
                simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hsub
                have hfam := checkValue_family hsub.2 hc
                cases v with
                | plainLiteral s lang =>
                  rcases valueSpace_plainLiteral_iri hvs with
                    hpl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact (hsub.1 hpl).elim
                  · exact hvs
                  · exact valueSpace_string_of_subtype (by decide) hvs
                  · exact valueSpace_string_of_subtype (by decide) hvs
                  · exact valueSpace_string_of_subtype (by decide) hvs
                  · exact valueSpace_string_of_subtype (by decide) hvs
                  · exact valueSpace_string_of_subtype (by decide) hvs
                  · exact valueSpace_string_of_subtype (by decide) hvs
                | _ => simp [valueFamily] at hfam
              · split at hsub
                · rename_i h7; have hsup := beq_iff_eq.mp h7; subst hsup
                  have hsubEq := beq_iff_eq.mp hsub; subst hsubEq
                  cases v with
                  | dateTime dt =>
                    obtain ⟨hval, _⟩ := (valueSpace_dateTime_iff _ dt).mp hvs
                    exact (valueSpace_dateTime_iff _ dt).mpr ⟨hval, Or.inl rfl⟩
                  | float fv => have := ((valueSpace_float_iff _ fv).mp hvs).1; simp [xsd] at this
                  | double fv => have := ((valueSpace_double_iff _ fv).mp hvs).1; simp [xsd] at this
                  | _ =>
                    rw [checkValue_ordered_false (by decide : isOrderedDatatype (xsd "dateTimeStamp") = true) rfl] at hc
                    cases hc
                · cases hb1 : integerBounds sub with
                  | none => rw [hb1] at hsub; cases hsub
                  | some b1 =>
                    cases hb2 : integerBounds sup with
                    | none => rw [hb1, hb2] at hsub; cases hsub
                    | some b2 =>
                      rw [hb1, hb2] at hsub
                      simp only [Bool.and_eq_true] at hsub
                      obtain ⟨z, ⟨hzlo, hzhi⟩, rfl⟩ := (valueSpace_integerSubtype_iff hb1 _).mp hvs
                      refine (valueSpace_integerSubtype_iff hb2 _).mpr ⟨z, ⟨?_, ?_⟩, rfl⟩
                      · cases hlo2 : b2.lower with
                        | none => trivial
                        | some lo2 =>
                          rw [hlo2] at hsub
                          cases hlo1 : b1.lower with
                          | none => rw [hlo1] at hsub; cases hsub.1
                          | some lo1 =>
                            rw [hlo1] at hsub hzlo
                            have hle : lo2 ≤ lo1 := decide_eq_true_eq.mp hsub.1
                            exact Int.le_trans hle hzlo
                      · cases hhi2 : b2.upper with
                        | none => trivial
                        | some hi2 =>
                          rw [hhi2] at hsub
                          cases hhi1 : b1.upper with
                          | none => rw [hhi1] at hsub; cases hsub.2
                          | some hi1 =>
                            rw [hhi1] at hsub hzhi
                            have hle : hi1 ≤ hi2 := decide_eq_true_eq.mp hsub.2
                            exact Int.le_trans hzhi hle

/-- Decide whether placing `a` into `pos` is consistent with existing `(pos, neg)`
    under disjoint datatype families, subtype chains, and finite `oneOf` sets. -/
def canAddPos (a : DataRange) (pos neg : List DataRange) : Bool :=
  if a == .oneOf [] then false
  else if pos.any (fun b =>
    match atomFamily? b, atomFamily? a with
    | some f1, some f2 => f1 != f2
    | _, _ => false) then false
  else if pos.any (fun
    | .oneOf ls =>
      match decodeLiteralsList ls with
      | some vs => vs.all (fun v => !evalWiderAtom a v)
      | none => false
    | _ => false) then false
  else if (match atomDatatypeW a with
    | some sub => neg.any (fun
      | .datatype sup => isSubtypeDatatype sub sup
      | _ => false)
    | none => false) then false
  else true

/-- Decide whether placing `a` into `neg` is consistent with existing `(pos, neg)`
    under `rdfs:Literal`, datatype subtype chains, and finite `oneOf` sets. -/
def canAddNeg (a : DataRange) (pos _neg : List DataRange) : Bool :=
  if a == .datatype literalDatatype then false
  else if pos.any (fun
    | .oneOf ls =>
      match decodeLiteralsList ls with
      | some vs => vs.all (fun v => evalWiderAtom a v)
      | none => false
    | _ => false) then false
  else if (match a with
    | .datatype sup => pos.any (fun b =>
      match atomDatatypeW b with
      | some sub => isSubtypeDatatype sub sup
      | none => false)
    | _ => false) then false
  else true

/-- Incremental family-, subtype-, and `oneOf`-pruned Venn partition generator.
    Avoids exponential $2^N$ blowup across disjoint datatype families and
    produces strictly duplicate-free partitions when `atoms.Nodup`. -/
def prunedWiderPartitionsAux : List DataRange → List DataRange → List DataRange →
    List (List DataRange × List DataRange)
  | [], pos, neg => [(pos, neg)]
  | a :: rest, pos, neg =>
    let pBranch := if canAddPos a pos neg then prunedWiderPartitionsAux rest (a :: pos) neg else []
    let nBranch := if canAddNeg a pos neg then prunedWiderPartitionsAux rest pos (a :: neg) else []
    pBranch ++ nBranch

def prunedWiderPartitions (atoms : List DataRange) : List (List DataRange × List DataRange) :=
  prunedWiderPartitionsAux atoms [] []

private theorem prunedWiderPartitionsAux_mem_sub {atoms pos0 neg0 pos neg : List DataRange}
    (hmem : (pos, neg) ∈ prunedWiderPartitionsAux atoms pos0 neg0) :
    (∀ a ∈ pos0, a ∈ pos) ∧ (∀ a ∈ neg0, a ∈ neg) ∧
    (∀ a ∈ pos, a ∈ pos0 ∨ a ∈ atoms) ∧
    (∀ a ∈ neg, a ∈ neg0 ∨ a ∈ atoms) ∧
    (pos.length + neg.length = pos0.length + neg0.length + atoms.length) ∧
    (∀ a ∈ atoms, a ∈ pos ∨ a ∈ neg) := by
  induction atoms generalizing pos0 neg0 pos neg with
  | nil =>
    simp only [prunedWiderPartitionsAux, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => .inl h, fun _ h => .inl h, by simp, fun _ h => by cases h⟩
  | cons a rest ih =>
    simp only [prunedWiderPartitionsAux, List.mem_append] at hmem
    rcases hmem with hp | hn
    · split at hp
      · obtain ⟨hp0, hn0, hpSub, hnSub, hlen, hcov⟩ := ih hp
        refine ⟨fun x hx => hp0 x (List.mem_cons_of_mem _ hx), hn0, fun x hx => ?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
        · rcases hpSub x hx with hx' | hx'
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · exact .inr (List.mem_cons_self ..)
            · exact .inl hx''
          · exact .inr (List.mem_cons_of_mem _ hx')
        · rcases hnSub x hx with hx' | hx'
          · exact .inl hx'
          · exact .inr (List.mem_cons_of_mem _ hx')
        · simp only [List.length_cons] at hlen ⊢; omega
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact .inl (hp0 x (List.mem_cons_self ..))
          · exact hcov x hx'
      · cases hp
    · split at hn
      · obtain ⟨hp0, hn0, hpSub, hnSub, hlen, hcov⟩ := ih hn
        refine ⟨hp0, fun x hx => hn0 x (List.mem_cons_of_mem _ hx), fun x hx => ?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
        · rcases hpSub x hx with hx' | hx'
          · exact .inl hx'
          · exact .inr (List.mem_cons_of_mem _ hx')
        · rcases hnSub x hx with hx' | hx'
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · exact .inr (List.mem_cons_self ..)
            · exact .inl hx''
          · exact .inr (List.mem_cons_of_mem _ hx')
        · simp only [List.length_cons] at hlen ⊢; omega
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact .inr (hn0 x (List.mem_cons_self ..))
          · exact hcov x hx'
      · cases hn

theorem prunedWiderPartitions_mem_sub {atoms pos neg : List DataRange}
    (hpart : (pos, neg) ∈ prunedWiderPartitions atoms) :
    (∀ a ∈ pos, a ∈ atoms) ∧ (∀ a ∈ neg, a ∈ atoms) ∧
    (pos.length + neg.length = atoms.length) ∧
    (∀ a ∈ atoms, a ∈ pos ∨ a ∈ neg) := by
  obtain ⟨_, _, hp, hn, hlen, hcov⟩ := prunedWiderPartitionsAux_mem_sub hpart
  exact ⟨fun a ha => (hp a ha).resolve_left (by simp),
         fun a ha => (hn a ha).resolve_left (by simp),
         by simpa using hlen, hcov⟩

private theorem prunedWiderPartitionsAux_nodup {atoms pos0 neg0 : List DataRange}
    (hnd : atoms.Nodup) (hdisj : ∀ a ∈ atoms, a ∉ pos0 ∧ a ∉ neg0) :
    (prunedWiderPartitionsAux atoms pos0 neg0).Nodup := by
  induction atoms generalizing pos0 neg0 with
  | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | cons a rest ih =>
    obtain ⟨hna, hndR⟩ := List.nodup_cons.mp hnd
    have haDisj := hdisj a (List.mem_cons_self ..)
    have hrestDisj : ∀ x ∈ rest, x ∉ pos0 ∧ x ∉ neg0 :=
      fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
    have hndP : (if canAddPos a pos0 neg0 then prunedWiderPartitionsAux rest (a :: pos0) neg0 else []).Nodup := by
      split
      · exact ih hndR fun x hx => ⟨fun h => by
          rcases List.mem_cons.mp h with rfl | h'
          · exact hna hx
          · exact (hrestDisj x hx).1 h', (hrestDisj x hx).2⟩
      · exact List.nodup_nil
    have hndN : (if canAddNeg a pos0 neg0 then prunedWiderPartitionsAux rest pos0 (a :: neg0) else []).Nodup := by
      split
      · exact ih hndR fun x hx => ⟨(hrestDisj x hx).1, fun h => by
          rcases List.mem_cons.mp h with rfl | h'
          · exact hna hx
          · exact (hrestDisj x hx).2 h'⟩
      · exact List.nodup_nil
    unfold prunedWiderPartitionsAux
    refine List.pairwise_append.mpr ⟨hndP, hndN, fun x hx y hy heq => ?_⟩
    subst heq
    split at hx
    · split at hy
      · have hxa : a ∈ x.1 := (prunedWiderPartitionsAux_mem_sub hx).1 a (List.mem_cons_self ..)
        rcases (prunedWiderPartitionsAux_mem_sub hy).2.2.1 a hxa with h1 | h2
        · exact haDisj.1 h1
        · exact hna h2
      · cases hy
    · cases hx

theorem prunedWiderPartitions_nodup {atoms : List DataRange} (hnd : atoms.Nodup) :
    (prunedWiderPartitions atoms).Nodup :=
  prunedWiderPartitionsAux_nodup hnd (fun _ _ => ⟨by simp, by simp⟩)

private theorem prunedWiderPartitionsAux_unique {dm : DatatypeMap} {i : Interpretation dm} {y : i.Data}
    {atoms pos0 neg0 p₁ n₁ p₂ n₂ : List DataRange}
    (hm₁ : (p₁, n₁) ∈ prunedWiderPartitionsAux atoms pos0 neg0)
    (hm₂ : (p₂, n₂) ∈ prunedWiderPartitionsAux atoms pos0 neg0)
    (h₁ : dataHolds i y (partitionRange p₁ n₁))
    (h₂ : dataHolds i y (partitionRange p₂ n₂)) :
    (p₁, n₁) = (p₂, n₂) := by
  induction atoms generalizing pos0 neg0 with
  | nil =>
    simp only [prunedWiderPartitionsAux, List.mem_singleton] at hm₁ hm₂
    exact hm₁.trans hm₂.symm
  | cons a rest ih =>
    simp only [prunedWiderPartitionsAux, List.mem_append] at hm₁ hm₂
    obtain ⟨hp₁, hn₁⟩ := (dataHolds_partitionRange_iff i y p₁ n₁).mp h₁
    obtain ⟨hp₂, hn₂⟩ := (dataHolds_partitionRange_iff i y p₂ n₂).mp h₂
    rcases hm₁ with h1p | h1n <;> rcases hm₂ with h2p | h2n
    · split at h1p
      · rename_i hcp; simp only [hcp, ↓reduceIte] at h2p; exact ih h1p h2p
      · cases h1p
    · split at h1p
      · split at h2n
        · have ha1 : a ∈ p₁ := (prunedWiderPartitionsAux_mem_sub h1p).1 a (List.mem_cons_self ..)
          have ha2 : a ∈ n₂ := (prunedWiderPartitionsAux_mem_sub h2n).2.1 a (List.mem_cons_self ..)
          exact (hn₂ a ha2 (hp₁ a ha1)).elim
        · cases h2n
      · cases h1p
    · split at h1n
      · split at h2p
        · have ha1 : a ∈ n₁ := (prunedWiderPartitionsAux_mem_sub h1n).2.1 a (List.mem_cons_self ..)
          have ha2 : a ∈ p₂ := (prunedWiderPartitionsAux_mem_sub h2p).1 a (List.mem_cons_self ..)
          exact (hn₁ a ha1 (hp₂ a ha2)).elim
        · cases h2p
      · cases h1n
    · split at h1n
      · rename_i hcn; simp only [hcn, ↓reduceIte] at h2n; exact ih h1n h2n
      · cases h1n

theorem prunedWiderPartitions_unique {dm : DatatypeMap} {i : Interpretation dm} {y : i.Data}
    {atoms : List DataRange} {pq₁ pq₂ : List DataRange × List DataRange}
    (hm₁ : pq₁ ∈ prunedWiderPartitions atoms) (hm₂ : pq₂ ∈ prunedWiderPartitions atoms)
    (h₁ : dataHolds i y (partitionRange pq₁.1 pq₁.2))
    (h₂ : dataHolds i y (partitionRange pq₂.1 pq₂.2)) : pq₁ = pq₂ :=
  prunedWiderPartitionsAux_unique hm₁ hm₂ h₁ h₂

theorem evalOnPartition_iff_pruned {dm : DatatypeMap} {i : Interpretation dm} {y : i.Data}
    {atoms pos neg : List DataRange}
    (hpart : (pos, neg) ∈ prunedWiderPartitions atoms)
    (hy : dataHolds i y (partitionRange pos neg))
    {d : DataRange} (hd : ∀ a ∈ atomsOfDataRange d, a ∈ atoms) :
    evalOnPartition pos d = true ↔ dataHolds i y d := by
  obtain ⟨_, _, _, hcov⟩ := prunedWiderPartitions_mem_sub hpart
  obtain ⟨hpos, hneg⟩ := (dataHolds_partitionRange_iff i y pos neg).mp hy
  induction d with
  | complement r ih =>
    simp only [evalOnPartition, Bool.not_eq_true', Bool.eq_false_iff, dataHolds]
    exact not_congr (ih hd)
  | intersection a b iha ihb =>
    simp only [evalOnPartition, Bool.and_eq_true, dataHolds]
    refine and_congr (iha fun x hx => hd x ?_) (ihb fun x hx => hd x ?_)
    · exact List.mem_eraseDups.mpr (List.mem_append_left _ hx)
    · exact List.mem_eraseDups.mpr (List.mem_append_right _ hx)
  | union a b iha ihb =>
    simp only [evalOnPartition, Bool.or_eq_true, dataHolds]
    refine or_congr (iha fun x hx => hd x ?_) (ihb fun x hx => hd x ?_)
    · exact List.mem_eraseDups.mpr (List.mem_append_left _ hx)
    · exact List.mem_eraseDups.mpr (List.mem_append_right _ hx)
  | datatype t =>
    have hmem : .datatype t ∈ atoms := hd _ (List.mem_singleton_self _)
    simp only [evalOnPartition, List.contains_iff_mem]
    exact ⟨fun hp => hpos _ hp, fun hh => (hcov _ hmem).resolve_right fun hn => hneg _ hn hh⟩
  | restriction t fs =>
    have hmem : .restriction t fs ∈ atoms := hd _ (List.mem_singleton_self _)
    simp only [evalOnPartition, List.contains_iff_mem]
    exact ⟨fun hp => hpos _ hp, fun hh => (hcov _ hmem).resolve_right fun hn => hneg _ hn hh⟩
  | oneOf ls =>
    have hmem : .oneOf ls ∈ atoms := hd _ (List.mem_singleton_self _)
    simp only [evalOnPartition, List.contains_iff_mem]
    exact ⟨fun hp => hpos _ hp, fun hh => (hcov _ hmem).resolve_right fun hn => hneg _ hn hh⟩

theorem widerAtomsAdmissible_partition {lits : List Literal}
    {atoms pos neg : List DataRange}
    (hadm : widerAtomsAdmissible (.oneOf lits :: atoms) = true)
    (hpart : (pos, neg) ∈ prunedWiderPartitions atoms) :
    widerAtomsAdmissible (pos ++ (.oneOf lits :: neg)) = true := by
  obtain ⟨hpSub, hnSub, _, _⟩ := prunedWiderPartitions_mem_sub hpart
  have hsub : ∀ a ∈ pos ++ (.oneOf lits :: neg), a ∈ DataRange.oneOf lits :: atoms := by
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact List.mem_cons_of_mem _ (hpSub a h1)
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hnSub a h3)
  exact List.all_eq_true.mpr fun a ha => List.all_eq_true.mp hadm a (hsub a ha)

/-! ### 3. Venn-cell slot table and problem encoding -/

structure CellSpec where
  pos : List DataRange
  neg : List DataRange
  lo : Nat
  values : Option (List Value)
  len : Nat
  deriving Repr

def buildCellTable (K : Nat) (lits : List Literal) :
    Nat → List (List DataRange × List DataRange) → List CellSpec × Nat
  | offset, [] => ([], offset)
  | offset, (pos, neg) :: rest =>
    if neg.contains (.datatype literalDatatype) then
      buildCellTable K lits offset rest
    else if pos.all (· == .datatype literalDatatype) then
      let cs : CellSpec := ⟨pos, neg, offset, none, K⟩
      let (tail, total) := buildCellTable K lits (offset + K) rest
      (cs :: tail, total)
    else
      let ws := sampleWiderCell K pos (.oneOf lits :: neg)
      let cs : CellSpec := ⟨pos, neg, offset, some ws, ws.length⟩
      let (tail, total) := buildCellTable K lits (offset + ws.length) rest
      (cs :: tail, total)

theorem buildCellTable_total_ge (K : Nat) (lits : List Literal)
    (offset : Nat) (parts : List (List DataRange × List DataRange)) :
    offset ≤ (buildCellTable K lits offset parts).2 := by
  induction parts generalizing offset with
  | nil => exact Nat.le_refl _
  | cons pn rest ih =>
    rcases pn with ⟨pos, neg⟩
    unfold buildCellTable
    split
    · exact ih offset
    · split
      · exact Nat.le_trans (Nat.le_add_right offset K) (ih (offset + K))
      · exact Nat.le_trans (Nat.le_add_right offset _) (ih (offset + _))

theorem buildCellTable_spec (K : Nat) (lits : List Literal)
    (offset : Nat) (parts : List (List DataRange × List DataRange)) :
    (∀ cs ∈ (buildCellTable K lits offset parts).1,
      (cs.pos, cs.neg) ∈ parts ∧
      offset ≤ cs.lo ∧ cs.lo + cs.len ≤ (buildCellTable K lits offset parts).2 ∧
      cs.neg.contains (.datatype literalDatatype) = false ∧
      match cs.values with
      | none => cs.pos.all (· == .datatype literalDatatype) = true ∧ cs.len = K
      | some ws =>
        cs.pos.all (· == .datatype literalDatatype) = false ∧
        ws = sampleWiderCell K cs.pos (.oneOf lits :: cs.neg) ∧ cs.len = ws.length) ∧
    (∀ cs₁ ∈ (buildCellTable K lits offset parts).1, ∀ cs₂ ∈ (buildCellTable K lits offset parts).1, ∀ n : Nat,
      cs₁.lo ≤ n → n < cs₁.lo + cs₁.len →
      cs₂.lo ≤ n → n < cs₂.lo + cs₂.len → cs₁ = cs₂) ∧
    (∀ n : Nat, offset ≤ n → n < (buildCellTable K lits offset parts).2 →
      ∃ cs ∈ (buildCellTable K lits offset parts).1, cs.lo ≤ n ∧ n < cs.lo + cs.len) ∧
    (∀ pos neg, (pos, neg) ∈ parts → neg.contains (.datatype literalDatatype) = false →
      ∃ cs ∈ (buildCellTable K lits offset parts).1, cs.pos = pos ∧ cs.neg = neg) := by
  induction parts generalizing offset with
  | nil =>
    refine ⟨by simp [buildCellTable], by simp [buildCellTable],
      fun n h1 h2 => by simp [buildCellTable] at h2; omega, by simp [buildCellTable]⟩
  | cons pn rest ih =>
    rcases pn with ⟨pos, neg⟩
    unfold buildCellTable
    split
    · rename_i hnegLit
      obtain ⟨hmem, hdisj, hcov, hhas⟩ := ih offset
      refine ⟨fun cs hcs => ?_, hdisj, hcov, fun p' n' hpn hnlit => ?_⟩
      · obtain ⟨hm, h1, h2, h3, h4⟩ := hmem cs hcs
        exact ⟨List.mem_cons_of_mem _ hm, h1, h2, h3, h4⟩
      · rcases List.mem_cons.mp hpn with heq | hr
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; rw [hnegLit] at hnlit; cases hnlit
        · exact hhas p' n' hr hnlit
    · rename_i hnegNotLit
      have hnegF : neg.contains (.datatype literalDatatype) = false := Bool.eq_false_iff.mpr hnegNotLit
      split
      · rename_i hposLit
        obtain ⟨hmem, hdisj, hcov, hhas⟩ := ih (offset + K)
        have htotGe := buildCellTable_total_ge K lits (offset + K) rest
        refine ⟨fun cs hcs => ?_, ?_, ?_, fun p' n' hpn hnlit => ?_⟩
        · rcases List.mem_cons.mp hcs with rfl | hcs'
          · exact ⟨List.mem_cons_self .., Nat.le_refl _, htotGe, hnegF, hposLit, rfl⟩
          · obtain ⟨hm, h1, h2, h3, h4⟩ := hmem cs hcs'
            exact ⟨List.mem_cons_of_mem _ hm, by omega, h2, h3, h4⟩
        · intro c1 hc1 c2 hc2 n h1l h1h h2l h2h
          rcases List.mem_cons.mp hc1 with rfl | hc1' <;> rcases List.mem_cons.mp hc2 with rfl | hc2'
          · rfl
          · dsimp only at h1l h1h; have := (hmem c2 hc2').2.1; omega
          · dsimp only at h2l h2h; have := (hmem c1 hc1').2.1; omega
          · exact hdisj c1 hc1' c2 hc2' n h1l h1h h2l h2h
        · intro n hlo hhi
          by_cases hlt : n < offset + K
          · exact ⟨⟨pos, neg, offset, none, K⟩, List.mem_cons_self .., hlo, hlt⟩
          · obtain ⟨cs, hcs, h1, h2⟩ := hcov n (by omega) hhi
            exact ⟨cs, List.mem_cons_of_mem _ hcs, h1, h2⟩
        · rcases List.mem_cons.mp hpn with heq | hr
          · obtain ⟨hp', hn'⟩ := Prod.mk.inj heq
            exact ⟨⟨pos, neg, offset, none, K⟩, List.mem_cons_self .., hp'.symm, hn'.symm⟩
          · obtain ⟨cs, hcs, h1, h2⟩ := hhas p' n' hr hnlit
            exact ⟨cs, List.mem_cons_of_mem _ hcs, h1, h2⟩
      · rename_i hposNotLit
        have hposF : pos.all (· == .datatype literalDatatype) = false := Bool.eq_false_iff.mpr hposNotLit
        let ws := sampleWiderCell K pos (.oneOf lits :: neg)
        obtain ⟨hmem, hdisj, hcov, hhas⟩ := ih (offset + ws.length)
        have htotGe := buildCellTable_total_ge K lits (offset + ws.length) rest
        refine ⟨fun cs hcs => ?_, ?_, ?_, fun p' n' hpn hnlit => ?_⟩
        · rcases List.mem_cons.mp hcs with rfl | hcs'
          · exact ⟨List.mem_cons_self .., Nat.le_refl _, htotGe, hnegF, hposF, rfl, rfl⟩
          · obtain ⟨hm, h1, h2, h3, h4⟩ := hmem cs hcs'
            exact ⟨List.mem_cons_of_mem _ hm, by omega, h2, h3, h4⟩
        · intro c1 hc1 c2 hc2 n h1l h1h h2l h2h
          rcases List.mem_cons.mp hc1 with rfl | hc1' <;> rcases List.mem_cons.mp hc2 with rfl | hc2'
          · rfl
          · dsimp only [ws] at h1l h1h; have := (hmem c2 hc2').2.1; dsimp only [ws] at this; omega
          · dsimp only [ws] at h2l h2h; have := (hmem c1 hc1').2.1; dsimp only [ws] at this; omega
          · exact hdisj c1 hc1' c2 hc2' n h1l h1h h2l h2h
        · intro n hlo hhi
          by_cases hlt : n < offset + ws.length
          · exact ⟨⟨pos, neg, offset, some ws, ws.length⟩, List.mem_cons_self .., hlo, hlt⟩
          · obtain ⟨cs, hcs, h1, h2⟩ := hcov n (by omega) hhi
            exact ⟨cs, List.mem_cons_of_mem _ hcs, h1, h2⟩
        · rcases List.mem_cons.mp hpn with heq | hr
          · obtain ⟨hp', hn'⟩ := Prod.mk.inj heq
            exact ⟨⟨pos, neg, offset, some ws, ws.length⟩, List.mem_cons_self .., hp'.symm, hn'.symm⟩
          · obtain ⟨cs, hcs, h1, h2⟩ := hhas p' n' hr hnlit
            exact ⟨cs, List.mem_cons_of_mem _ hcs, h1, h2⟩

structure WiderEncoding where
  K : Nat
  lits : List Literal
  litVals : List Value
  atoms : List DataRange
  cells : List CellSpec
  totalSlots : Nat

def buildWiderEncoding (p : Problem) : Option WiderEncoding :=
  let dprops := p.allDataProps
  let lits := p.allDataLiterals
  let atoms := p.allDataAtoms
  let K := p.widerWitnessCap
  if dprops.all (fun dp => dp != topDataProperty && dp != bottomDataProperty) &&
     lits.all (fun l => (decodeLiteral l).isSome) &&
     widerAtomsAdmissible (.oneOf lits :: atoms) then
    let litVals := (lits.filterMap decodeLiteral).eraseDups
    let parts := prunedWiderPartitions atoms
    let (cells, totalSlots) := buildCellTable K lits litVals.length parts
    some ⟨K, lits, litVals, atoms, cells, totalSlots⟩
  else none

def idxOfList {α : Type} [DecidableEq α] (xs : List α) (x : α) : Nat :=
  match xs with
  | [] => 0
  | a :: rest => if a = x then 0 else idxOfList rest x + 1

theorem idxOfList_lt {α : Type} [DecidableEq α] {xs : List α} {x : α} (h : x ∈ xs) :
    idxOfList xs x < xs.length := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    simp only [idxOfList, List.length_cons]
    split
    · omega
    · rename_i hne
      rcases List.mem_cons.mp h with rfl | hr
      · exact (hne rfl).elim
      · have := ih hr; omega

theorem getElem_idxOfList {α : Type} [DecidableEq α] {xs : List α} {x : α} (h : x ∈ xs) :
    xs[idxOfList xs x]'(idxOfList_lt h) = x := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    simp only [idxOfList]
    split
    · rename_i heq; exact heq
    · rename_i hne
      rcases List.mem_cons.mp h with rfl | hr
      · exact (hne rfl).elim
      · exact ih hr

theorem idxOfList_getElem {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {k : Nat} (hk : k < xs.length) :
    idxOfList xs xs[k] = k := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    cases k with
    | zero => simp [idxOfList]
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have hne : a ≠ rest[k'] := fun heq => hna (heq ▸ List.getElem_mem hk')
      simp only [List.getElem_cons_succ, idxOfList, hne, ↓reduceIte]
      rw [ih hnd' hk']

theorem idxOfList_inj {α : Type} [DecidableEq α] {xs : List α} {x y : α}
    (hx : x ∈ xs) (hy : y ∈ xs) (heq : idxOfList xs x = idxOfList xs y) : x = y := by
  have h1 := getElem_idxOfList hx
  have h2 := getElem_idxOfList hy
  rw [← h1, ← h2]
  congr

def WiderEncoding.encodeLiteral (enc : WiderEncoding) (l : Literal) : Literal :=
  match decodeLiteral l with
  | some v => natLit (idxOfList enc.litVals v)
  | none => natLit 0

def WiderEncoding.encodeIntervals (enc : WiderEncoding) (d : DataRange) : List (Nat × Nat) :=
  let litIvs := (List.range enc.litVals.length).filterMap fun idx =>
    if h : idx < enc.litVals.length then
      if evalWiderDataRange d enc.litVals[idx] then some (idx, idx) else none
    else none
  let cellIvs := enc.cells.filterMap fun cs =>
    if 0 < cs.len && evalOnPartition cs.pos d then some (cs.lo, cs.lo + cs.len - 1) else none
  litIvs ++ cellIvs

def WiderEncoding.encodeDataRange (enc : WiderEncoding) (d : DataRange) : DataRange :=
  intIntervalsDR (compactIntervals (enc.encodeIntervals d))

def WiderEncoding.encodeConcept (enc : WiderEncoding) : Concept → Concept
  | .top => .top
  | .bottom => .bottom
  | .lit n b => .lit n b
  | .nom a b => .nom a b
  | .self r b => .self r b
  | .conj a b => .conj (enc.encodeConcept a) (enc.encodeConcept b)
  | .disj a b => .disj (enc.encodeConcept a) (enc.encodeConcept b)
  | .some r c => .some r (enc.encodeConcept c)
  | .all r c => .all r (enc.encodeConcept c)
  | .min n r c => .min n r (enc.encodeConcept c)
  | .max n r c => .max n r (enc.encodeConcept c)
  | .dataSome dp d => .dataSome dp (enc.encodeDataRange d)
  | .dataAll dp d => .dataAll dp (enc.encodeDataRange d)
  | .dataValue dp l b => .dataValue dp (enc.encodeLiteral l) b
  | .dataMin n dp d => .dataMin n dp (enc.encodeDataRange d)
  | .dataMax n dp d => .dataMax n dp (enc.encodeDataRange d)

def WiderEncoding.encodeProblem (enc : WiderEncoding) (p : Problem) : Problem :=
  let domRanges := p.allDataProps.map fun dp => (dp, allSlotsDR enc.totalSlots)
  { p with
    root := enc.encodeConcept p.root
    tbox := p.tbox.map fun q => ⟨enc.encodeConcept q.sub, enc.encodeConcept q.sup⟩
    keys := p.keys.map fun k => { k with cls := enc.encodeConcept k.cls }
    classAssertions := p.classAssertions.map fun (a, c) => (a, enc.encodeConcept c)
    dataRanges := (p.dataRanges.map fun (dp, d) => (dp, enc.encodeDataRange d)) ++ domRanges
    dataAssertions := p.dataAssertions.map fun (dp, a, l) => (dp, a, enc.encodeLiteral l)
    negDataAssertions := p.negDataAssertions.map fun (dp, a, l) => (dp, a, enc.encodeLiteral l) }

/-- Encode a `Problem` in the wider exact datatype/facet fragment into an
equisatisfiable `Problem` whose data ranges are finite unions of `xsd:integer`
intervals (`DataRange.isSROIQD = true`). -/
def encodeWiderData (p : Problem) : Option Problem :=
  (buildWiderEncoding p).map (·.encodeProblem p)


end Sabrina.OWL2.SROIQD.Termination.WiderData
