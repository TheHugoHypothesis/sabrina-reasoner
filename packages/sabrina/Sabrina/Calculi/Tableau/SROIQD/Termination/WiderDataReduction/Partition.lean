import Std.Data.HashSet
import Std.Data.HashMap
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
    · simp only [prependInterval, ite_eq_left h]
      have hmerge : (min iv.1 next.1 ≤ n ∧ n ≤ max iv.2 next.2) ↔
          (iv.1 ≤ n ∧ n ≤ iv.2) ∨ (next.1 ≤ n ∧ n ≤ next.2) := by
        obtain ⟨_, _, _, _⟩ := h
        omega
      simp only [List.mem_cons, exists_eq_or_imp, hmerge, or_assoc]
    · simp only [prependInterval, ite_eq_right h, List.mem_cons, exists_eq_or_imp]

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

def isIntNumAtom (a : DataRange) : Bool :=
  match extractNumAtom a with
  | some (.int, _) => true
  | _ => false

def intBoundsHasPoint (b : IntegerBounds) : Bool :=
  match b.lower, b.upper with
  | some lo, some hi => decide (lo ≤ hi)
  | _, _ => true

/-- Decide whether an integer-constrained partial Venn cell `(pos, neg)` has an empty
    integer interval set (`foldSubtractBounds`). Avoids $2^N$ blowup across ordered
    integer restrictions (e.g. `≤ 3, > 3, ≤ 8, > 8, ...`). -/
def intPartitionEmptyCore (pos neg : List DataRange) : Bool :=
  pos.any isIntNumAtom &&
  let posBounds := pos.filterMap fun a => (extractNumAtom a).map fun (_, b) => b.toIntBounds
  let base : IntegerBounds := posBounds.foldr IntegerBounds.intersect {}
  let negBounds := neg.filterMap fun a => (extractNumAtom a).map fun (_, b) => b.toIntBounds
  (foldSubtractBounds [base] negBounds).all fun b => !intBoundsHasPoint b

private theorem isIntNumAtom_ne_literal {a : DataRange} (h : isIntNumAtom a = true) :
    a ≠ .datatype literalDatatype := by
  intro he; subst he
  have hf : isIntNumAtom (.datatype literalDatatype) = false := by decide
  rw [hf] at h; cases h

theorem intPartitionEmptyCore_sound {pos neg : List DataRange}
    (hp : ∀ a ∈ pos, isWiderExactAtom a = true)
    (hn : ∀ a ∈ neg, isWiderExactAtom a = true)
    (hemp : intPartitionEmptyCore pos neg = true) :
    (∃ a ∈ pos, a ≠ .datatype literalDatatype) ∧
    ∀ v : Value, evalWiderPartition pos neg v = false := by
  unfold intPartitionEmptyCore at hemp
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true'] at hemp
  obtain ⟨⟨a₀, ha₀, ha₀Int⟩, hnoPt⟩ := hemp
  refine ⟨⟨a₀, ha₀, isIntNumAtom_ne_literal ha₀Int⟩, fun v => ?_⟩
  cases hev : evalWiderPartition pos neg v with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨hposEv, hnegEv⟩ := Bool.and_eq_true_iff.mp hev
    have hposA : ∀ a ∈ pos, evalWiderAtom a v = true := List.all_eq_true.mp hposEv
    have hnegA : ∀ a ∈ neg, evalWiderAtom a v = false := fun a ha => by
      simpa [Bool.not_eq_true'] using List.all_eq_true.mp hnegEv a ha
    cases hex₀ : extractNumAtom a₀ with
    | none => simp [isIntNumAtom, hex₀] at ha₀Int
    | some kb₀ =>
      rcases kb₀ with ⟨k₀, b₀⟩
      cases k₀ with
      | dec | rat => simp [isIntNumAtom, hex₀] at ha₀Int
      | int =>
        have hnotIrr : ∀ q, v ≠ .irrational q := by
          intro q hq; subst hq
          have ha₀E := hposA a₀ ha₀
          have hnbNotReal : ∀ t, numericBase t = some (.int, b₀) → t ≠ owlReal := by
            intro t ht hr; subst hr; simp [numericBase, owlReal, owlRational, xsd] at ht
          cases a₀ with
          | datatype t =>
            simp only [extractNumAtom] at hex₀
            have hneLit : t ≠ literalDatatype := fun h => isIntNumAtom_ne_literal ha₀Int (congrArg DataRange.datatype h)
            simp only [evalWiderAtom, beq_false_of_ne hneLit] at ha₀E
            have hvs := (checkValue_iff t (.irrational q)).mp ha₀E
            have hr := ((valueSpace_irrational_iff t q).mp hvs).1
            exact hnbNotReal t hex₀ hr
          | restriction t fs =>
            simp only [extractNumAtom, Option.bind_eq_bind] at hex₀
            cases hnb : numericBase t with
            | none => simp [hnb] at hex₀
            | some kb' =>
              cases hfb : foldRatFacetBounds kb'.2 fs with
              | none => simp [hnb, hfb] at hex₀
              | some b'' =>
                simp [hnb, hfb] at hex₀
                obtain ⟨hk', _⟩ := hex₀
                have hcv := (Bool.and_eq_true_iff.mp ha₀E).1
                have hvs := (checkValue_iff t (.irrational q)).mp hcv
                have hr := ((valueSpace_irrational_iff t q).mp hvs).1
                subst hr; simp [numericBase, owlReal, owlRational, xsd] at hnb
                cases hnb; cases hk'
          | _ => simp [extractNumAtom] at hex₀
        have hi₀ := (extractNumAtom_iff hex₀ observationInterpretation v hnotIrr).mp
          ((evalWiderAtom_iff (hp a₀ ha₀) observationInterpretation v).mp (hposA a₀ ha₀))
        obtain ⟨q, rfl, hqInt, _⟩ := hi₀
        have hqDen : q.den = 1 := hqInt
        have hqEq : Rat.ofInt q.num = q := by
          apply Rat.ext <;> simp [Rat.ofInt, hqDen]
        have hposB : ∀ b ∈ (pos.filterMap fun a => (extractNumAtom a).map fun (_, b) => b.toIntBounds),
            b.contains q.num := by
          intro b hb
          obtain ⟨a, ha, hab⟩ := List.mem_filterMap.mp hb
          cases hex : extractNumAtom a with
          | none => rw [hex] at hab; simp at hab
          | some kb =>
            rw [hex] at hab; simp only [Option.map_some, Option.some.injEq] at hab; subst hab
            have hi := (extractNumAtom_iff hex observationInterpretation (.number q) hnotIrr).mp
              ((evalWiderAtom_iff (hp a ha) observationInterpretation (.number q)).mp (hposA a ha))
            obtain ⟨q', hqq', _, hbc⟩ := hi
            cases Value.number.inj hqq'
            exact (kb.2.toIntBounds_iff q.num).mpr (hqEq.symm ▸ hbc)
        have hnegB : ∀ b ∈ (neg.filterMap fun a => (extractNumAtom a).map fun (_, b) => b.toIntBounds),
            ¬ b.contains q.num := by
          intro b hb hcon
          obtain ⟨a, ha, hab⟩ := List.mem_filterMap.mp hb
          cases hex : extractNumAtom a with
          | none => rw [hex] at hab; simp at hab
          | some kb =>
            rw [hex] at hab; simp only [Option.map_some, Option.some.injEq] at hab; subst hab
            have hkHolds : kb.1.holds q := by
              cases kb.1 with
              | int => exact hqInt
              | dec =>
                rw [← hqEq]
                exact ⟨q.num, 0, by apply Rat.ext <;> simp [Rat.num_mkRat, Rat.den_mkRat]⟩
              | rat => trivial
            have hbc : kb.2.contains q := hqEq ▸ (kb.2.toIntBounds_iff q.num).mp hcon
            have hdh := (extractNumAtom_iff hex observationInterpretation (.number q) hnotIrr).mpr
              ⟨q, rfl, hkHolds, hbc⟩
            have hevA := (evalWiderAtom_iff (hn a ha) observationInterpretation (.number q)).mpr hdh
            rw [hnegA a ha] at hevA; cases hevA
        have hbase : ((pos.filterMap fun a => (extractNumAtom a).map fun (_, b) => b.toIntBounds).foldr
            IntegerBounds.intersect {}).contains q.num :=
          (foldr_intersect_int_iff _ _).mpr hposB
        have hexB : ∃ b ∈ foldSubtractBounds
            [((pos.filterMap fun a => (extractNumAtom a).map fun (_, b) => b.toIntBounds).foldr
              IntegerBounds.intersect {})]
            (neg.filterMap fun a => (extractNumAtom a).map fun (_, b) => b.toIntBounds),
            b.contains q.num :=
          (mem_foldSubtractBounds_iff _ _ _).mpr ⟨⟨_, List.mem_singleton_self _, hbase⟩, hnegB⟩
        obtain ⟨b, hbMem, hbCon⟩ := hexB
        have hpt : intBoundsHasPoint b = true := by
          unfold intBoundsHasPoint
          rcases b with ⟨lo, hi⟩
          cases lo <;> cases hi <;> try rfl
          simp only [IntegerBounds.contains, Option.elim_some] at hbCon
          exact decide_eq_true (Int.le_trans hbCon.1 hbCon.2)
        rw [hnoPt b hbMem] at hpt; cases hpt

def isDecNumAtom (a : DataRange) : Bool :=
  match extractNumAtom a with
  | some (.dec, _) => true
  | _ => false

private theorem isDecNumAtom_ne_literal {a : DataRange} (h : isDecNumAtom a = true) :
    a ≠ .datatype literalDatatype := by
  intro he; subst he
  have hf : isDecNumAtom (.datatype literalDatatype) = false := by decide
  rw [hf] at h; cases h

/-- Decide whether a decimal-constrained partial Venn cell `(pos, neg)` has an empty
    rational interval set (`foldSubtractRatBounds`). Avoids $2^N$ blowup across ordered
    `xsd:decimal` restrictions. -/
def decPartitionEmpty (pos neg : List DataRange) : Bool :=
  pos.any isDecNumAtom &&
  let posBounds := pos.filterMap fun a => (extractNumAtom a).map fun (_, b) => b
  let base : RatBounds := posBounds.foldr RatBounds.intersect {}
  let negBounds := neg.filterMap fun a =>
    match extractNumAtom a with
    | some (.dec, b) | some (.rat, b) => some b
    | _ => none
  (foldSubtractRatBounds [base] negBounds).all fun b => !isNonEmptyRatBounds b

theorem decPartitionEmpty_sound {pos neg : List DataRange}
    (hp : ∀ a ∈ pos, isWiderExactAtom a = true)
    (hn : ∀ a ∈ neg, isWiderExactAtom a = true)
    (hemp : decPartitionEmpty pos neg = true) :
    (∃ a ∈ pos, a ≠ .datatype literalDatatype) ∧
    ∀ v : Value, evalWiderPartition pos neg v = false := by
  unfold decPartitionEmpty at hemp
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true'] at hemp
  obtain ⟨⟨a₀, ha₀, ha₀Dec⟩, hnoPt⟩ := hemp
  refine ⟨⟨a₀, ha₀, isDecNumAtom_ne_literal ha₀Dec⟩, fun v => ?_⟩
  cases hev : evalWiderPartition pos neg v with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨hposEv, hnegEv⟩ := Bool.and_eq_true_iff.mp hev
    have hposA : ∀ a ∈ pos, evalWiderAtom a v = true := List.all_eq_true.mp hposEv
    have hnegA : ∀ a ∈ neg, evalWiderAtom a v = false := fun a ha => by
      simpa [Bool.not_eq_true'] using List.all_eq_true.mp hnegEv a ha
    cases hex₀ : extractNumAtom a₀ with
    | none => simp [isDecNumAtom, hex₀] at ha₀Dec
    | some kb₀ =>
      rcases kb₀ with ⟨k₀, b₀⟩
      cases k₀ with
      | int | rat => simp [isDecNumAtom, hex₀] at ha₀Dec
      | dec =>
        have hnotIrr : ∀ q, v ≠ .irrational q := by
          intro q hq; subst hq
          have ha₀E := hposA a₀ ha₀
          have hnbNotReal : ∀ t, numericBase t = some (.dec, b₀) → t ≠ owlReal := by
            intro t ht hr; subst hr; simp [numericBase, owlReal, owlRational, xsd] at ht
          cases a₀ with
          | datatype t =>
            simp only [extractNumAtom] at hex₀
            have hneLit : t ≠ literalDatatype := fun h => isDecNumAtom_ne_literal ha₀Dec (congrArg DataRange.datatype h)
            simp only [evalWiderAtom, beq_false_of_ne hneLit] at ha₀E
            have hvs := (checkValue_iff t (.irrational q)).mp ha₀E
            have hr := ((valueSpace_irrational_iff t q).mp hvs).1
            exact hnbNotReal t hex₀ hr
          | restriction t fs =>
            simp only [extractNumAtom, Option.bind_eq_bind] at hex₀
            cases hnb : numericBase t with
            | none => simp [hnb] at hex₀
            | some kb' =>
              cases hfb : foldRatFacetBounds kb'.2 fs with
              | none => simp [hnb, hfb] at hex₀
              | some b'' =>
                simp [hnb, hfb] at hex₀
                obtain ⟨hk', _⟩ := hex₀
                have hcv := (Bool.and_eq_true_iff.mp ha₀E).1
                have hvs := (checkValue_iff t (.irrational q)).mp hcv
                have hr := ((valueSpace_irrational_iff t q).mp hvs).1
                subst hr; simp [numericBase, owlReal, owlRational, xsd] at hnb
                cases hnb; cases hk'
          | _ => simp [extractNumAtom] at hex₀
        have hi₀ := (extractNumAtom_iff hex₀ observationInterpretation v hnotIrr).mp
          ((evalWiderAtom_iff (hp a₀ ha₀) observationInterpretation v).mp (hposA a₀ ha₀))
        obtain ⟨q, rfl, hqDec, _⟩ := hi₀
        have hposB : ∀ b ∈ (pos.filterMap fun a => (extractNumAtom a).map fun (_, b) => b),
            b.contains q := by
          intro b hb
          obtain ⟨a, ha, hab⟩ := List.mem_filterMap.mp hb
          cases hex : extractNumAtom a with
          | none => rw [hex] at hab; simp at hab
          | some kb =>
            rw [hex] at hab; simp only [Option.map_some, Option.some.injEq] at hab; subst hab
            have hi := (extractNumAtom_iff hex observationInterpretation (.number q) hnotIrr).mp
              ((evalWiderAtom_iff (hp a ha) observationInterpretation (.number q)).mp (hposA a ha))
            obtain ⟨q', hqq', _, hbc⟩ := hi
            cases Value.number.inj hqq'
            exact hbc
        have hnegB : ∀ b ∈ (neg.filterMap fun a =>
            match extractNumAtom a with
            | some (.dec, b) | some (.rat, b) => some b
            | _ => none), ¬ b.contains q := by
          intro b hb hcon
          obtain ⟨a, ha, hab⟩ := List.mem_filterMap.mp hb
          cases hex : extractNumAtom a with
          | none => rw [hex] at hab; simp at hab
          | some kb =>
            rcases kb with ⟨k, kb⟩
            cases k with
            | int => rw [hex] at hab; simp at hab
            | dec =>
              rw [hex] at hab; simp only [Option.some.injEq] at hab; subst hab
              have hdh := (extractNumAtom_iff hex observationInterpretation (.number q) hnotIrr).mpr
                ⟨q, rfl, hqDec, hcon⟩
              have hevA := (evalWiderAtom_iff (hn a ha) observationInterpretation (.number q)).mpr hdh
              rw [hnegA a ha] at hevA; cases hevA
            | rat =>
              rw [hex] at hab; simp only [Option.some.injEq] at hab; subst hab
              have hdh := (extractNumAtom_iff hex observationInterpretation (.number q) hnotIrr).mpr
                ⟨q, rfl, trivial, hcon⟩
              have hevA := (evalWiderAtom_iff (hn a ha) observationInterpretation (.number q)).mpr hdh
              rw [hnegA a ha] at hevA; cases hevA
        have hbase : ((pos.filterMap fun a => (extractNumAtom a).map fun (_, b) => b).foldr
            RatBounds.intersect {}).contains q :=
          (foldr_intersect_rat_iff _ _).mpr hposB
        have hexB : ∃ b ∈ foldSubtractRatBounds
            [((pos.filterMap fun a => (extractNumAtom a).map fun (_, b) => b).foldr
              RatBounds.intersect {})]
            (neg.filterMap fun a =>
              match extractNumAtom a with
              | some (.dec, b) | some (.rat, b) => some b
              | _ => none),
            b.contains q :=
          (mem_foldSubtractRatBounds_iff _ _ _).mpr ⟨⟨_, List.mem_singleton_self _, hbase⟩, hnegB⟩
        obtain ⟨b, hbMem, hbCon⟩ := hexB
        have hpt := isNonEmptyRatBounds_of_contains hbCon
        rw [hnoPt b hbMem] at hpt; cases hpt

private theorem floatPartitionEmpty_sound {format : FloatFormat} {pos neg : List DataRange}
    (hemp : floatPartitionEmpty format pos neg = true) :
    (∃ a ∈ pos, a ≠ .datatype literalDatatype) ∧
    ∀ v : Value, evalWiderPartition pos neg v = false := by
  unfold floatPartitionEmpty at hemp
  simp only [Bool.and_eq_true, List.any_eq_true] at hemp
  obtain ⟨⟨⟨a₀, ha₀, ha₀F⟩, hspec⟩, hnoPt⟩ := hemp
  refine ⟨⟨a₀, ha₀, isFloatAtom_ne_literal ha₀F⟩, fun v => ?_⟩
  cases hev : evalWiderPartition pos neg v with
  | false => rfl
  | true =>
    exfalso
    have hposA := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hev).1 a₀ ha₀
    cases format with
    | binary32 =>
      have hchk := isFloatAtom_checkValue_binary32 ha₀F hposA
      have hfam := checkValue_family (t := xsd "float") (f := .float) (by decide) hchk
      cases v with
      | float f =>
        have hc := ((valueSpace_float_iff (xsd "float") f).mp ((checkValue_iff _ _).mp hchk)).2
        have hfl := floatPartitionEmpty_sound_binary32 hspec hnoPt hc
        rw [hev] at hfl; cases hfl
      | _ => simp [valueFamily] at hfam
    | binary64 =>
      have hchk := isFloatAtom_checkValue_binary64 ha₀F hposA
      have hfam := checkValue_family (t := xsd "double") (f := .double) (by decide) hchk
      cases v with
      | double f =>
        have hc := ((valueSpace_double_iff (xsd "double") f).mp ((checkValue_iff _ _).mp hchk)).2
        have hfl := floatPartitionEmpty_sound_binary64 hspec hnoPt hc
        rw [hev] at hfl; cases hfl
      | _ => simp [valueFamily] at hfam

/-- Decide whether an ordered-interval partial Venn cell `(pos, neg)` is empty across
    integer, decimal, float, or double restrictions. -/
def intPartitionEmpty (pos neg : List DataRange) : Bool :=
  intPartitionEmptyCore pos neg ||
  decPartitionEmpty pos neg ||
  floatPartitionEmpty .binary32 pos neg ||
  floatPartitionEmpty .binary64 pos neg

theorem intPartitionEmpty_sound {pos neg : List DataRange}
    (hp : ∀ a ∈ pos, isWiderExactAtom a = true)
    (hn : ∀ a ∈ neg, isWiderExactAtom a = true)
    (hemp : intPartitionEmpty pos neg = true) :
    (∃ a ∈ pos, a ≠ .datatype literalDatatype) ∧
    ∀ v : Value, evalWiderPartition pos neg v = false := by
  unfold intPartitionEmpty at hemp
  simp only [Bool.or_eq_true] at hemp
  rcases hemp with ((hi | hd) | hf) | hdbl
  · exact intPartitionEmptyCore_sound hp hn hi
  · exact decPartitionEmpty_sound hp hn hd
  · exact floatPartitionEmpty_sound hf
  · exact floatPartitionEmpty_sound hdbl

/-- Decide whether placing `a` into `pos` is consistent with existing `(pos, neg)`
    under disjoint datatype families, subtype chains, integer intervals, and finite `oneOf` sets. -/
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
  else if intPartitionEmpty (a :: pos) neg then false
  else if (match atomDatatypeW a with
    | some sub => neg.any (fun
      | .datatype sup => isSubtypeDatatype sub sup
      | _ => false)
    | none => false) then false
  else true

/-- Decide whether placing `a` into `neg` is consistent with existing `(pos, neg)`
    under `rdfs:Literal`, datatype subtype chains, integer intervals, and finite `oneOf` sets. -/
def canAddNeg (a : DataRange) (pos neg : List DataRange) : Bool :=
  if a == .datatype literalDatatype then false
  else if pos.any (fun
    | .oneOf ls =>
      match decodeLiteralsList ls with
      | some vs => vs.all (fun v => evalWiderAtom a v)
      | none => false
    | _ => false) then false
  else if intPartitionEmpty pos (a :: neg) then false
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

/-- Group literal values by datatype family (and numeric order within numbers) so
    `compactIntervals` collapses each datatype / numeric interval into a single interval. -/
def valueSortTag : Value → Nat
  | .boolean _ => 0
  | .number q => if q.den == 1 then 1 else 2
  | .irrational _ => 3
  | .float _ => 4
  | .double _ => 5
  | .plainLiteral _ "" => 6
  | .plainLiteral _ _ => 7
  | .anyURI _ => 8
  | .hexBinary _ => 9
  | .base64Binary _ => 10
  | .dateTime _ => 11
  | .xmlLiteral _ => 12

def valueGroupLe (a b : Value) : Bool :=
  let ta := valueSortTag a
  let tb := valueSortTag b
  if ta != tb then ta < tb
  else match a, b with
    | .boolean x, .boolean y => !x || y
    | .number x, .number y => decide (x ≤ y)
    | .irrational x, .irrational y => decide (x ≤ y)
    | .plainLiteral s1 l1, .plainLiteral s2 l2 =>
      if l1 != l2 then l1 ≤ l2 else s1.length ≤ s2.length
    | _, _ => true

def groupLitVals (vs : List Value) : List Value :=
  vs.mergeSort valueGroupLe

theorem groupLitVals_perm (vs : List Value) : (groupLitVals vs).Perm vs :=
  List.mergeSort_perm vs valueGroupLe

def buildWiderEncoding (p : Problem) : Option WiderEncoding :=
  let dprops := p.allDataProps
  let lits := p.allDataLiterals
  let atoms := p.allDataAtoms
  let K := p.widerWitnessCap
  if dprops.all (fun dp => dp != topDataProperty && dp != bottomDataProperty) &&
     lits.all (fun l => (decodeLiteral l).isSome) &&
     widerAtomsAdmissible (.oneOf lits :: atoms) then
    let litVals := groupLitVals (lits.filterMap decodeLiteral).eraseDups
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

/-! ### 4. O(N) hash-accelerated encoding proved equal to the spec -/

private local instance : Hashable Literal := ⟨Literal.shash⟩
private local instance : Hashable DataRange := ⟨DataRange.shash⟩

private def eraseDupsFast {α : Type} [BEq α] [Hashable α] (as : List α) : List α :=
  go as {} []
where
  go : List α → Std.HashSet α → List α → List α
  | [], _, bs => bs.reverse
  | a :: rest, seen, bs =>
    if seen.contains a then go rest seen bs
    else go rest (seen.insert a) (a :: bs)

private theorem eraseDupsFast_go_eq {α : Type} [BEq α] [LawfulBEq α] [Hashable α]
    (as : List α) (seen : Std.HashSet α) (bs : List α)
    (hseen : ∀ x, seen.contains x = bs.any (· == x)) :
    eraseDupsFast.go as seen bs = List.eraseDupsBy.loop (· == ·) as bs := by
  induction as generalizing seen bs with
  | nil => simp [eraseDupsFast.go, List.eraseDupsBy.loop]
  | cons a rest ih =>
    simp only [eraseDupsFast.go, List.eraseDupsBy.loop]
    have hany : (bs.any fun b => a == b) = bs.any (· == a) := by
      congr 1; funext b
      by_cases h : a = b
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    rw [hseen a, hany]
    cases hb : bs.any (· == a)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih
      intro x
      rw [Std.HashSet.contains_insert, hseen x, List.any_cons]
    · simp only [↓reduceIte]
      exact ih seen bs hseen

private theorem eraseDupsFast_eq {α : Type} [BEq α] [LawfulBEq α] [Hashable α] (as : List α) :
    eraseDupsFast as = as.eraseDups :=
  eraseDupsFast_go_eq as {} [] (fun _ => by simp)

private def allDataPropsFast (p : Problem) : List IRI :=
  eraseDupsFast
    ((p.allConcepts.flatMap Concept.dataPropsOf) ++
      (p.dataRanges.map Prod.fst) ++
      (p.subData.flatMap fun ab => [ab.1, ab.2]) ++
      (p.disjointData.flatMap fun ab => [ab.1, ab.2]) ++
      p.funcData ++
      (p.keys.flatMap KeyAxiom.dataProps) ++
      (p.dataAssertions.map Prod.fst) ++
      (p.negDataAssertions.map Prod.fst))

private theorem allDataPropsFast_eq (p : Problem) : allDataPropsFast p = p.allDataProps :=
  eraseDupsFast_eq _

private def allDataLiteralsFast (p : Problem) : List Literal :=
  eraseDupsFast
    ((p.allConcepts.flatMap Concept.dataLiteralsOf) ++
      (p.dataAssertions.map fun x => x.2.2) ++
      (p.negDataAssertions.map fun x => x.2.2))

private theorem allDataLiteralsFast_eq (p : Problem) : allDataLiteralsFast p = p.allDataLiterals :=
  eraseDupsFast_eq _

private def allDataAtomsFast (p : Problem) : List DataRange :=
  eraseDupsFast (p.allDataRanges.flatMap atomsOfDataRange)

private theorem allDataAtomsFast_eq (p : Problem) : allDataAtomsFast p = p.allDataAtoms :=
  eraseDupsFast_eq _

private def decodeLiteralsPairsGo :
    List Literal → List (Literal × Value) → Option (List (Literal × Value))
  | [], acc => some acc.reverse
  | l :: rest, acc =>
    match decodeLiteral l with
    | none => none
    | some v => decodeLiteralsPairsGo rest ((l, v) :: acc)

private def decodeLiteralsPairs (ls : List Literal) : Option (List (Literal × Value)) :=
  decodeLiteralsPairsGo ls []

private def decodeLiteralsPairsAux : List Literal → Option (List (Literal × Value))
  | [] => some []
  | l :: rest =>
    match decodeLiteral l with
    | none => none
    | some v => (decodeLiteralsPairsAux rest).map ((l, v) :: ·)

private theorem decodeLiteralsPairsGo_eq (ls : List Literal) (acc : List (Literal × Value)) :
    decodeLiteralsPairsGo ls acc = (decodeLiteralsPairsAux ls).map (acc.reverse ++ ·) := by
  induction ls generalizing acc with
  | nil => simp [decodeLiteralsPairsGo, decodeLiteralsPairsAux]
  | cons l rest ih =>
    unfold decodeLiteralsPairsGo decodeLiteralsPairsAux
    cases decodeLiteral l with
    | none => rfl
    | some v =>
      dsimp only
      rw [ih ((l, v) :: acc)]
      cases decodeLiteralsPairsAux rest with
      | none => rfl
      | some ps => simp [List.reverse_cons, List.append_assoc]

private theorem decodeLiteralsPairs_eq (ls : List Literal) :
    decodeLiteralsPairs ls = decodeLiteralsPairsAux ls := by
  unfold decodeLiteralsPairs
  rw [decodeLiteralsPairsGo_eq]
  cases decodeLiteralsPairsAux ls <;> simp

private theorem decodeLiteralsPairs_spec (ls : List Literal) :
    match decodeLiteralsPairs ls with
    | none => ls.all (fun l => (decodeLiteral l).isSome) = false
    | some pairs =>
      ls.all (fun l => (decodeLiteral l).isSome) = true ∧
      decodeLiteralsList ls = some (pairs.map Prod.snd) ∧
      ls.filterMap decodeLiteral = pairs.map Prod.snd ∧
      (∀ lv ∈ pairs, decodeLiteral lv.1 = some lv.2) := by
  rw [decodeLiteralsPairs_eq]
  induction ls with
  | nil => simp [decodeLiteralsPairsAux, decodeLiteralsList]
  | cons l rest ih =>
    unfold decodeLiteralsPairsAux
    cases hdl : decodeLiteral l with
    | none => simp [hdl]
    | some v =>
      dsimp only
      cases hrest : decodeLiteralsPairsAux rest with
      | none =>
        rw [hrest] at ih
        simp [hdl, ih]
      | some ps =>
        rw [hrest] at ih
        obtain ⟨hall, hlist, hfm, hmem⟩ := ih
        simp only [Option.map_some]
        refine ⟨by simp [hdl, hall], by simp [decodeLiteralsList, hdl, hlist],
          by simp [List.filterMap_cons, hdl, hfm], ?_⟩
        intro lv hlv
        rcases List.mem_cons.mp hlv with rfl | hlv'
        · exact hdl
        · exact hmem lv hlv'

private def buildCellTableFast (litSet : Std.HashSet Value) (K : Nat) (lits : List Literal) :
    Nat → List (List DataRange × List DataRange) → List CellSpec × Nat
  | offset, [] => ([], offset)
  | offset, (pos, neg) :: rest =>
    if neg.contains (.datatype literalDatatype) then
      buildCellTableFast litSet K lits offset rest
    else if pos.all (· == .datatype literalDatatype) then
      let cs : CellSpec := ⟨pos, neg, offset, none, K⟩
      let (tail, total) := buildCellTableFast litSet K lits (offset + K) rest
      (cs :: tail, total)
    else
      let ws := sampleWiderCellWithLitSet litSet K lits pos neg
      let cs : CellSpec := ⟨pos, neg, offset, some ws, ws.length⟩
      let (tail, total) := buildCellTableFast litSet K lits (offset + ws.length) rest
      (cs :: tail, total)

private theorem buildCellTableFast_eq {litSet : Std.HashSet Value} {lits : List Literal}
    {decVals : List Value}
    (hdec : decodeLiteralsList lits = some decVals)
    (hset : ∀ v, litSet.contains v = decVals.contains v)
    (K : Nat) (offset : Nat) (parts : List (List DataRange × List DataRange)) :
    buildCellTableFast litSet K lits offset parts = buildCellTable K lits offset parts := by
  induction parts generalizing offset with
  | nil => rfl
  | cons pn rest ih =>
    rcases pn with ⟨pos, neg⟩
    unfold buildCellTableFast buildCellTable
    split
    · exact ih offset
    · split
      · simp only [ih (offset + K)]
      · rw [sampleWiderCellWithLitSet_eq hdec hset K pos neg]
        simp only [ih]

private theorem mem_foldl_insert_hs_val (vs : List Value) (s : Std.HashSet Value) (x : Value) :
    (vs.foldl (fun acc v => acc.insert v) s).contains x = (s.contains x || vs.contains x) := by
  induction vs generalizing s with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.contains_insert, List.contains_cons]
    by_cases h : a = x
    · subst h; simp
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

private def buildWiderEncodingFastWithPairs (p : Problem) :
    Option (WiderEncoding × List (Literal × Value)) :=
  let dprops := allDataPropsFast p
  if !dprops.all (fun dp => dp != topDataProperty && dp != bottomDataProperty) then none
  else
    let atoms := allDataAtomsFast p
    if !widerAtomsAdmissible atoms then none
    else
      let lits := allDataLiteralsFast p
      match decodeLiteralsPairs lits with
      | none => none
      | some pairs =>
        let decVals := pairs.map Prod.snd
        let litVals := groupLitVals (eraseDupsFast decVals)
        let litSet : Std.HashSet Value := decVals.foldl (fun acc v => acc.insert v) {}
        let K := p.widerWitnessCap
        let parts := prunedWiderPartitions atoms
        let (cells, totalSlots) := buildCellTableFast litSet K lits litVals.length parts
        some (⟨K, lits, litVals, atoms, cells, totalSlots⟩, pairs)

private theorem buildWiderEncodingFastWithPairs_spec (p : Problem) :
    (buildWiderEncodingFastWithPairs p).map Prod.fst = buildWiderEncoding p ∧
    ∀ enc pairs, buildWiderEncodingFastWithPairs p = some (enc, pairs) →
      ∀ lv ∈ pairs, decodeLiteral lv.1 = some lv.2 := by
  unfold buildWiderEncodingFastWithPairs buildWiderEncoding
  dsimp only
  rw [allDataPropsFast_eq, allDataAtomsFast_eq, allDataLiteralsFast_eq]
  cases hd : p.allDataProps.all (fun dp => dp != topDataProperty && dp != bottomDataProperty) with
  | false =>
    simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    cases ha : widerAtomsAdmissible p.allDataAtoms with
    | false =>
      have hadmF : widerAtomsAdmissible (.oneOf p.allDataLiterals :: p.allDataAtoms) = false := by
        unfold widerAtomsAdmissible at ha ⊢
        simp [ha]
      simp [hadmF]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hspec := decodeLiteralsPairs_spec p.allDataLiterals
      cases hp : decodeLiteralsPairs p.allDataLiterals with
      | none =>
        rw [hp] at hspec
        simp [hspec]
      | some pairs =>
        rw [hp] at hspec
        obtain ⟨hall, hlist, hfm, hmem⟩ := hspec
        have honeOf : isWiderExactAtom (.oneOf p.allDataLiterals) = true := by
          simp [isWiderExactAtom, base_isWiderExactAtom, hall]
        have hadmT : widerAtomsAdmissible (.oneOf p.allDataLiterals :: p.allDataAtoms) = true := by
          unfold widerAtomsAdmissible at ha ⊢
          simp [honeOf, ha]
        have hset : ∀ v, ((pairs.map Prod.snd).foldl (fun acc v => acc.insert v) ({} : Std.HashSet Value)).contains v =
            (pairs.map Prod.snd).contains v := fun v => by
          simpa using mem_foldl_insert_hs_val (pairs.map Prod.snd) {} v
        constructor
        · simp only [Option.map_some, hall, hadmT, Bool.and_self, ↓reduceIte, hfm, eraseDupsFast_eq]
          rw [buildCellTableFast_eq hlist hset]
        · intro enc' pairs' heq
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
          exact hmem

private def buildLitIdxMap (xs : List Value) : Std.HashMap Value Nat :=
  go 0 xs {}
where
  go : Nat → List Value → Std.HashMap Value Nat → Std.HashMap Value Nat
  | _, [], m => m
  | idx, a :: rest, m =>
    if m.contains a then go (idx + 1) rest m
    else go (idx + 1) rest (m.insert a idx)

private theorem idxOfList_of_not_mem {α : Type} [DecidableEq α] {xs : List α} {x : α} (h : x ∉ xs) :
    idxOfList xs x = xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have hne : a ≠ x := fun he => h (he ▸ List.mem_cons_self ..)
    have hnr : x ∉ rest := fun hr => h (List.mem_cons_of_mem _ hr)
    simp only [idxOfList, hne, ↓reduceIte, List.length_cons, ih hnr]

private theorem buildLitIdxMap_go_getElem? (idx : Nat) (xs : List Value)
    (m : Std.HashMap Value Nat) (v : Value) :
    (buildLitIdxMap.go idx xs m)[v]? =
      match m[v]? with
      | some k => some k
      | none => if v ∈ xs then some (idx + idxOfList xs v) else none := by
  induction xs generalizing idx m with
  | nil =>
    simp only [buildLitIdxMap.go, List.not_mem_nil, ↓reduceIte]
    cases m[v]? <;> rfl
  | cons a rest ih =>
    unfold buildLitIdxMap.go
    split
    · rename_i hcon
      rw [ih (idx + 1) m]
      cases hmv : m[v]? with
      | some k => rfl
      | none =>
        have hne : a ≠ v := by
          intro he; subst he
          rw [Std.HashMap.contains_eq_isSome_getElem?, hmv] at hcon; cases hcon
        have hidx : idxOfList (a :: rest) v = idxOfList rest v + 1 := by
          rw [idxOfList]; simp [hne]
        simp only [List.mem_cons, hne.symm, false_or, hidx]
        split
        · congr 1; omega
        · rfl
    · rename_i hncon
      rw [ih (idx + 1) (m.insert a idx)]
      by_cases hav : a = v
      · subst hav
        have hnone : m[a]? = none := by
          cases h : m[a]? with
          | none => rfl
          | some _ =>
            have : m.contains a = true := by rw [Std.HashMap.contains_eq_isSome_getElem?, h]; rfl
            exact absurd this hncon
        rw [Std.HashMap.getElem?_insert_self, hnone]
        simp [idxOfList]
      · have hbeq : (a == v) = false := beq_false_of_ne hav
        rw [Std.HashMap.getElem?_insert, hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases m[v]? with
        | some k => rfl
        | none =>
          have hidx : idxOfList (a :: rest) v = idxOfList rest v + 1 := by
            rw [idxOfList]; simp [hav]
          simp only [List.mem_cons, Ne.symm hav, false_or, hidx]
          split
          · congr 1; omega
          · rfl

private theorem buildLitIdxMap_getD_eq (xs : List Value) (v : Value) :
    (buildLitIdxMap xs)[v]?.getD xs.length = idxOfList xs v := by
  unfold buildLitIdxMap
  rw [buildLitIdxMap_go_getElem? 0 xs {} v]
  simp only [Std.HashMap.getElem?_empty]
  split
  · simp
  · rename_i hnm; simp [idxOfList_of_not_mem hnm]

private def compileWiderDR : DataRange → Value → Bool
  | .complement r =>
    let f := compileWiderDR r
    fun v => !f v
  | .intersection a b =>
    let fa := compileWiderDR a
    let fb := compileWiderDR b
    fun v => fa v && fb v
  | .union a b =>
    let fa := compileWiderDR a
    let fb := compileWiderDR b
    fun v => fa v || fb v
  | .datatype t =>
    if t == literalDatatype then fun _ => true else fun v => checkValue t v
  | .restriction t fs =>
    let decFs := fs.map fun f => (f.name, decodeLiteral f.bound)
    fun v => checkValue t v && decFs.all fun (name, b?) =>
      match b? with
      | some b => checkFacet t name b v
      | none => false
  | .oneOf ls =>
    match decodeLiteralsList ls with
    | some vs =>
      let s : Std.HashSet Value := vs.foldl (fun acc v => acc.insert v) {}
      fun v => s.contains v
    | none => fun _ => false

private theorem mem_foldl_insert_hs {α : Type} [BEq α] [LawfulBEq α] [Hashable α]
    (vs : List α) (s : Std.HashSet α) (x : α) :
    (vs.foldl (fun acc v => acc.insert v) s).contains x = (s.contains x || vs.contains x) := by
  induction vs generalizing s with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.contains_insert, List.contains_cons]
    by_cases h : a = x
    · subst h; simp
    · have h1 : (a == x) = false := beq_false_of_ne h
      have h2 : (x == a) = false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2]

private theorem compileWiderDR_eq (d : DataRange) (v : Value) :
    compileWiderDR d v = evalWiderDataRange d v := by
  induction d with
  | complement r ih => simp [compileWiderDR, evalWiderDataRange, ih]
  | intersection a b iha ihb => simp [compileWiderDR, evalWiderDataRange, iha, ihb]
  | union a b iha ihb => simp [compileWiderDR, evalWiderDataRange, iha, ihb]
  | datatype t =>
    simp only [compileWiderDR, evalWiderDataRange, evalWiderAtom]
    split <;> rfl
  | restriction t fs =>
    simp only [compileWiderDR, evalWiderDataRange, evalWiderAtom]
    congr 1
    induction fs with
    | nil => rfl
    | cons f rest ih => simp only [List.map_cons, List.all_cons, ih]; rfl
  | oneOf ls =>
    simp only [compileWiderDR, evalWiderDataRange, evalWiderAtom]
    cases decodeLiteralsList ls with
    | none => rfl
    | some vs => simpa using mem_foldl_insert_hs vs {} v

private def litIntervalsGo (f : Value → Bool) (idx : Nat) : List Value → List (Nat × Nat)
  | [] => []
  | v :: rest =>
    if f v then (idx, idx) :: litIntervalsGo f (idx + 1) rest
    else litIntervalsGo f (idx + 1) rest

private theorem litIntervalsGo_eq (f g : Value → Bool) (hfg : ∀ v, f v = g v)
    (idx : Nat) (xs : List Value) :
    litIntervalsGo f idx xs =
      (List.range xs.length).filterMap fun k =>
        if h : k < xs.length then
          if g xs[k] then some (idx + k, idx + k) else none
        else none := by
  induction xs generalizing idx with
  | nil => rfl
  | cons a rest ih =>
    have hrange : List.range (a :: rest).length = 0 :: (List.range rest.length).map Nat.succ := by
      rw [List.length_cons, List.range_succ_eq_map]
    rw [hrange, List.filterMap_cons]
    simp only [litIntervalsGo, hfg a, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
      List.getElem_cons_zero, Nat.add_zero]
    rw [List.filterMap_map]
    have htail :
        (List.range rest.length).filterMap
          ((fun k => if h : k < rest.length + 1 then
              if g (a :: rest)[k] then some (idx + k, idx + k) else none else none) ∘ Nat.succ) =
        (List.range rest.length).filterMap fun k =>
          if h : k < rest.length then
            if g rest[k] then some (idx + 1 + k, idx + 1 + k) else none
          else none := by
      congr 1; funext k
      simp only [Function.comp]
      by_cases hk : k < rest.length
      · have hk' : k + 1 < rest.length + 1 := by omega
        simp only [hk, hk', ↓reduceDIte, List.getElem_cons_succ]
        have hadd : idx + (k + 1) = idx + 1 + k := by omega
        rw [hadd]
      · have hk' : ¬ k + 1 < rest.length + 1 := by omega
        simp only [hk, hk', ↓reduceDIte]
    rw [htail, ← ih (idx + 1)]
    cases g a <;> rfl

private def WiderEncoding.encodeIntervalsFast (enc : WiderEncoding) (d : DataRange) :
    List (Nat × Nat) :=
  let litIvs := litIntervalsGo (compileWiderDR d) 0 enc.litVals
  let cellIvs := enc.cells.filterMap fun cs =>
    if 0 < cs.len && evalOnPartition cs.pos d then some (cs.lo, cs.lo + cs.len - 1) else none
  litIvs ++ cellIvs

private theorem encodeIntervalsFast_eq (enc : WiderEncoding) (d : DataRange) :
    enc.encodeIntervalsFast d = enc.encodeIntervals d := by
  unfold WiderEncoding.encodeIntervalsFast WiderEncoding.encodeIntervals
  congr 1
  simpa using litIntervalsGo_eq (compileWiderDR d) (evalWiderDataRange d)
    (compileWiderDR_eq d) 0 enc.litVals

private def WiderEncoding.encodeDataRangeFast (enc : WiderEncoding) (d : DataRange) : DataRange :=
  intIntervalsDR (compactIntervals (enc.encodeIntervalsFast d))

private theorem encodeDataRangeFast_eq (enc : WiderEncoding) (d : DataRange) :
    enc.encodeDataRangeFast d = enc.encodeDataRange d := by
  simp only [WiderEncoding.encodeDataRangeFast, WiderEncoding.encodeDataRange,
    encodeIntervalsFast_eq]

private def buildDRCache (enc : WiderEncoding) (drs : List DataRange) :
    Std.HashMap DataRange DataRange :=
  drs.foldl (fun m d => if m.contains d then m else m.insert d (enc.encodeDataRangeFast d)) {}

private theorem buildDRCache_sound (enc : WiderEncoding) (drs : List DataRange) :
    ∀ d r, (buildDRCache enc drs)[d]? = some r → r = enc.encodeDataRange d := by
  have hgen : ∀ (xs : List DataRange) (m : Std.HashMap DataRange DataRange),
      (∀ d r, m[d]? = some r → r = enc.encodeDataRange d) →
      ∀ d r, (xs.foldl (fun acc x =>
        if acc.contains x then acc else acc.insert x (enc.encodeDataRangeFast x)) m)[d]? = some r →
        r = enc.encodeDataRange d := by
    intro xs
    induction xs with
    | nil => intro m hm; exact hm
    | cons x rest ih =>
      intro m hm
      simp only [List.foldl_cons]
      apply ih
      intro d r hdr
      split at hdr
      · exact hm d r hdr
      · by_cases hxd : x = d
        · subst hxd
          rw [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hdr
          rw [← hdr, encodeDataRangeFast_eq]
        · rw [Std.HashMap.getElem?_insert, beq_false_of_ne hxd] at hdr
          simp only [Bool.false_eq_true, ↓reduceIte] at hdr
          exact hm d r hdr
  exact hgen drs {} (fun d r h => by simp at h)

private def buildLitStrMap (litMap : Std.HashMap Value Nat) (n : Nat)
    (pairs : List (Literal × Value)) : Std.HashMap Literal Literal :=
  pairs.foldl (fun m (l, v) => m.insert l (natLit (litMap[v]?.getD n))) {}

private theorem buildLitStrMap_sound (enc : WiderEncoding)
    (pairs : List (Literal × Value))
    (hpairs : ∀ lv ∈ pairs, decodeLiteral lv.1 = some lv.2) :
    ∀ l r, (buildLitStrMap (buildLitIdxMap enc.litVals) enc.litVals.length pairs)[l]? = some r →
      r = enc.encodeLiteral l := by
  have hgen : ∀ (ps : List (Literal × Value)) (m : Std.HashMap Literal Literal),
      (∀ lv ∈ ps, decodeLiteral lv.1 = some lv.2) →
      (∀ l r, m[l]? = some r → r = enc.encodeLiteral l) →
      ∀ l r, (ps.foldl (fun acc (x, v) =>
        acc.insert x (natLit ((buildLitIdxMap enc.litVals)[v]?.getD enc.litVals.length))) m)[l]? = some r →
        r = enc.encodeLiteral l := by
    intro ps
    induction ps with
    | nil => intro m _ hm; exact hm
    | cons xv rest ih =>
      intro m hps hm
      simp only [List.foldl_cons]
      apply ih _ (fun lv hlv => hps lv (List.mem_cons_of_mem _ hlv))
      intro l r hlr
      by_cases hxl : xv.1 = l
      · subst hxl
        rw [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hlr
        rw [← hlr, WiderEncoding.encodeLiteral, hps xv (List.mem_cons_self ..), buildLitIdxMap_getD_eq]
      · rw [Std.HashMap.getElem?_insert, beq_false_of_ne hxl] at hlr
        simp only [Bool.false_eq_true, ↓reduceIte] at hlr
        exact hm l r hlr
  exact hgen pairs {} hpairs (fun _ _ h => by simp at h)

private def WiderEncoding.encodeConceptFast (enc : WiderEncoding)
    (litMap : Std.HashMap Value Nat) (litStrMap : Std.HashMap Literal Literal)
    (drCache : Std.HashMap DataRange DataRange) :
    Concept → Concept
  | .top => .top
  | .bottom => .bottom
  | .lit n b => .lit n b
  | .nom a b => .nom a b
  | .self r b => .self r b
  | .conj a b => .conj (enc.encodeConceptFast litMap litStrMap drCache a) (enc.encodeConceptFast litMap litStrMap drCache b)
  | .disj a b => .disj (enc.encodeConceptFast litMap litStrMap drCache a) (enc.encodeConceptFast litMap litStrMap drCache b)
  | .some r c => .some r (enc.encodeConceptFast litMap litStrMap drCache c)
  | .all r c => .all r (enc.encodeConceptFast litMap litStrMap drCache c)
  | .min n r c => .min n r (enc.encodeConceptFast litMap litStrMap drCache c)
  | .max n r c => .max n r (enc.encodeConceptFast litMap litStrMap drCache c)
  | .dataSome dp d => .dataSome dp (drCache[d]?.getD (enc.encodeDataRangeFast d))
  | .dataAll dp d => .dataAll dp (drCache[d]?.getD (enc.encodeDataRangeFast d))
  | .dataValue dp l b =>
    let l' := match litStrMap[l]? with
      | some cached => cached
      | none =>
        match decodeLiteral l with
        | some v => natLit (litMap[v]?.getD enc.litVals.length)
        | none => natLit 0
    .dataValue dp l' b
  | .dataMin n dp d => .dataMin n dp (drCache[d]?.getD (enc.encodeDataRangeFast d))
  | .dataMax n dp d => .dataMax n dp (drCache[d]?.getD (enc.encodeDataRangeFast d))

private theorem lookupDRCache_eq (enc : WiderEncoding) (drCache : Std.HashMap DataRange DataRange)
    (hcache : ∀ d r, drCache[d]? = some r → r = enc.encodeDataRange d) (d : DataRange) :
    drCache[d]?.getD (enc.encodeDataRangeFast d) = enc.encodeDataRange d := by
  cases h : drCache[d]? with
  | none => exact encodeDataRangeFast_eq enc d
  | some r => exact hcache d r h

private theorem lookupLitStrMap_eq (enc : WiderEncoding)
    (litStrMap : Std.HashMap Literal Literal)
    (hlsm : ∀ l r, litStrMap[l]? = some r → r = enc.encodeLiteral l) (l : Literal) :
    (match litStrMap[l]? with
      | some cached => cached
      | none =>
        match decodeLiteral l with
        | some v => natLit ((buildLitIdxMap enc.litVals)[v]?.getD enc.litVals.length)
        | none => natLit 0) = enc.encodeLiteral l := by
  cases h : litStrMap[l]? with
  | some cached => exact hlsm l cached h
  | none =>
    unfold WiderEncoding.encodeLiteral
    cases decodeLiteral l with
    | none => rfl
    | some v => simp [buildLitIdxMap_getD_eq]

private theorem encodeConceptFast_eq (enc : WiderEncoding)
    (litStrMap : Std.HashMap Literal Literal)
    (hlsm : ∀ l r, litStrMap[l]? = some r → r = enc.encodeLiteral l)
    (drCache : Std.HashMap DataRange DataRange)
    (hcache : ∀ d r, drCache[d]? = some r → r = enc.encodeDataRange d) (c : Concept) :
    enc.encodeConceptFast (buildLitIdxMap enc.litVals) litStrMap drCache c = enc.encodeConcept c := by
  induction c with
  | top | bottom | lit _ _ | nom _ _ | self _ _ => rfl
  | conj a b iha ihb => simp [WiderEncoding.encodeConceptFast, WiderEncoding.encodeConcept, iha, ihb]
  | disj a b iha ihb => simp [WiderEncoding.encodeConceptFast, WiderEncoding.encodeConcept, iha, ihb]
  | some r c ih => simp [WiderEncoding.encodeConceptFast, WiderEncoding.encodeConcept, ih]
  | all r c ih => simp [WiderEncoding.encodeConceptFast, WiderEncoding.encodeConcept, ih]
  | min n r c ih => simp [WiderEncoding.encodeConceptFast, WiderEncoding.encodeConcept, ih]
  | max n r c ih => simp [WiderEncoding.encodeConceptFast, WiderEncoding.encodeConcept, ih]
  | dataSome dp d =>
    simp [WiderEncoding.encodeConceptFast, WiderEncoding.encodeConcept, lookupDRCache_eq enc drCache hcache d]
  | dataAll dp d =>
    simp [WiderEncoding.encodeConceptFast, WiderEncoding.encodeConcept, lookupDRCache_eq enc drCache hcache d]
  | dataMin n dp d =>
    simp [WiderEncoding.encodeConceptFast, WiderEncoding.encodeConcept, lookupDRCache_eq enc drCache hcache d]
  | dataMax n dp d =>
    simp [WiderEncoding.encodeConceptFast, WiderEncoding.encodeConcept, lookupDRCache_eq enc drCache hcache d]
  | dataValue dp l b =>
    simp only [WiderEncoding.encodeConceptFast, WiderEncoding.encodeConcept]
    rw [lookupLitStrMap_eq enc litStrMap hlsm l]

private def WiderEncoding.encodeProblemFast (enc : WiderEncoding)
    (pairs : List (Literal × Value)) (p : Problem) : Problem :=
  let litMap := buildLitIdxMap enc.litVals
  let litStrMap := buildLitStrMap litMap enc.litVals.length pairs
  let drCache := buildDRCache enc p.allDataRanges
  let encLit (l : Literal) : Literal :=
    match litStrMap[l]? with
    | some cached => cached
    | none =>
      match decodeLiteral l with
      | some v => natLit (litMap[v]?.getD enc.litVals.length)
      | none => natLit 0
  let encDR (d : DataRange) : DataRange := drCache[d]?.getD (enc.encodeDataRangeFast d)
  let encC := enc.encodeConceptFast litMap litStrMap drCache
  let domRanges := (allDataPropsFast p).map fun dp => (dp, allSlotsDR enc.totalSlots)
  { p with
    root := encC p.root
    tbox := p.tbox.map fun q => ⟨encC q.sub, encC q.sup⟩
    keys := p.keys.map fun k => { k with cls := encC k.cls }
    classAssertions := p.classAssertions.map fun (a, c) => (a, encC c)
    dataRanges := (p.dataRanges.map fun (dp, d) => (dp, encDR d)) ++ domRanges
    dataAssertions := p.dataAssertions.map fun (dp, a, l) => (dp, a, encLit l)
    negDataAssertions := p.negDataAssertions.map fun (dp, a, l) => (dp, a, encLit l) }

private theorem encodeProblemFast_eq (enc : WiderEncoding)
    (pairs : List (Literal × Value))
    (hpairs : ∀ lv ∈ pairs, decodeLiteral lv.1 = some lv.2)
    (p : Problem) :
    enc.encodeProblemFast pairs p = enc.encodeProblem p := by
  have hcache := buildDRCache_sound enc p.allDataRanges
  have hlsm := buildLitStrMap_sound enc pairs hpairs
  have hc : ∀ c, enc.encodeConceptFast (buildLitIdxMap enc.litVals)
      (buildLitStrMap (buildLitIdxMap enc.litVals) enc.litVals.length pairs)
      (buildDRCache enc p.allDataRanges) c =
      enc.encodeConcept c := encodeConceptFast_eq enc _ hlsm _ hcache
  have hdr : ∀ d, (buildDRCache enc p.allDataRanges)[d]?.getD (enc.encodeDataRangeFast d) =
      enc.encodeDataRange d := lookupDRCache_eq enc _ hcache
  have hlit : ∀ l, (match (buildLitStrMap (buildLitIdxMap enc.litVals) enc.litVals.length pairs)[l]? with
      | some cached => cached
      | none =>
        match decodeLiteral l with
        | some v => natLit ((buildLitIdxMap enc.litVals)[v]?.getD enc.litVals.length)
        | none => natLit 0) = enc.encodeLiteral l := lookupLitStrMap_eq enc _ hlsm
  unfold WiderEncoding.encodeProblemFast WiderEncoding.encodeProblem
  simp only [allDataPropsFast_eq, hc, hdr, hlit]

/-- Encode a `Problem` in the wider exact datatype/facet fragment into an
equisatisfiable `Problem` whose data ranges are finite unions of `xsd:integer`
intervals (`DataRange.isSROIQD = true`). -/
def encodeWiderData (p : Problem) : Option Problem :=
  (buildWiderEncodingFastWithPairs p).map fun (enc, pairs) => enc.encodeProblemFast pairs p

theorem encodeWiderData_eq_spec (p : Problem) :
    encodeWiderData p = (buildWiderEncoding p).map (·.encodeProblem p) := by
  obtain ⟨hmap, hpairs⟩ := buildWiderEncodingFastWithPairs_spec p
  unfold encodeWiderData
  rw [← hmap]
  cases h : buildWiderEncodingFastWithPairs p with
  | none => rfl
  | some ep =>
    rcases ep with ⟨enc, pairs⟩
    simp only [Option.map_some]
    congr 1
    exact encodeProblemFast_eq enc pairs (hpairs enc pairs h) p


end Sabrina.OWL2.SROIQD.Termination.WiderData
