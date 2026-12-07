import Std.Data.HashSet
import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderOrderCells
import Sabrina.Calculi.Tableau.SROIQD.Termination.StringFacetCells

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2 Sabrina.OWL2.Datatypes Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination

/-! The combined exact datatype sampler. Floating-point, date/time, and
string/URI lexical-facet strata use the same Venn partition interface as the
existing numeric, string, and other datatype strata. -/

def isOrderedDatatype (t : IRI) : Bool :=
  t == xsd "float" || t == xsd "double" || t == xsd "dateTime" || t == xsd "dateTimeStamp"

def isOrderedExactAtom : DataRange → Bool
  | .datatype t => isOrderedDatatype t
  | .restriction t fs => isOrderedDatatype t && fs.all (fun f =>
      (decodeLiteral f.bound).any (checkApplicableFacet t f.name))
  | _ => false

def isStringFacetExtraAtom (a : DataRange) : Bool :=
  isStringFacetExactAtom a && !base_isWiderExactAtom a

def isWiderExactAtom (a : DataRange) : Bool :=
  base_isWiderExactAtom a || isOrderedExactAtom a || isStringFacetExactAtom a

def isWiderDataRange : DataRange → Bool
  | .complement r => isWiderDataRange r
  | .intersection a b | .union a b => isWiderDataRange a && isWiderDataRange b
  | a => isWiderExactAtom a

def widerAtomsAdmissible (atoms : List DataRange) : Bool :=
  atoms.all isWiderExactAtom

private theorem orderedDatatype_supported {t : IRI} (h : isOrderedDatatype t = true) :
    supportedDatatype t = true := by
  simp only [isOrderedDatatype, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl <;> decide

theorem widerDatatype_supported {t : IRI} (h : isWiderExactAtom (.datatype t) = true)
    (hne : t ≠ literalDatatype) : supportedDatatype t = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact base_widerDatatype_supported h hne
    · exact orderedDatatype_supported h
  · exact lexicalDatatype_supported h

theorem widerRestriction_supported {t : IRI} {fs : List Facet}
    (h : isWiderExactAtom (.restriction t fs) = true) :
    supportedDatatype t = true ∧ ∀ f ∈ fs, (decodeLiteral f.bound).isSome = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact base_widerRestriction_supported h
    · obtain ⟨ht, hfs⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨orderedDatatype_supported ht, fun f hf => ?_⟩
      have hb := List.all_eq_true.mp hfs f hf
      cases hl : decodeLiteral f.bound <;> simp [hl] at hb ⊢
  · exact stringFacetRestriction_supported h

theorem widerOneOf_decoded {ls : List Literal}
    (h : isWiderExactAtom (.oneOf ls) = true) :
    ls.all (fun l => (decodeLiteral l).isSome) = true := by
  simpa [isWiderExactAtom, isOrderedExactAtom, isStringFacetExactAtom, base_isWiderExactAtom] using h

theorem evalWiderAtom_iff {a : DataRange} (ha : isWiderExactAtom a = true)
    (i : Interpretation datatypeMap) (v : Value) :
    evalWiderAtom a v = true ↔ dataHolds i (i.embedValue v) a := by
  cases a with
  | datatype t =>
    simp only [evalWiderAtom]
    by_cases hlit : t = literalDatatype
    · subst hlit; simp [dataHolds, i.literalDatatypeExt]
    · have hsup : datatypeMap.builtin t := widerDatatype_supported ha hlit
      rw [beq_false_of_ne hlit]
      change checkValue t v = true ↔ i.datatypes t (i.embedValue v)
      rw [checkValue_iff, i.datatypeAgreement t hsup (i.embedValue v)]
      exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨w, hw, he⟩ => i.embedValue_injective he ▸ hw⟩
  | restriction t fs =>
    have ⟨hsup, hbounds⟩ := widerRestriction_supported ha
    simp only [evalWiderAtom, Bool.and_eq_true, List.all_eq_true, dataHolds]
    refine and_congr ?_ ?_
    · rw [checkValue_iff, i.datatypeAgreement t hsup (i.embedValue v)]
      exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨w, hw, he⟩ => i.embedValue_injective he ▸ hw⟩
    · refine forall_congr' fun f => imp_congr_right fun hf => ?_
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hbounds f hf)
      simp only [hb]
      exact (facetHolds_iff_check i t f b v hb).symm
  | oneOf ls =>
    have ha : ls.all (fun l => (decodeLiteral l).isSome) = true := by
      simpa [isWiderExactAtom, isOrderedExactAtom, isStringFacetExactAtom, base_isWiderExactAtom] using ha
    obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp (decodeLiteralsList_isSome ha)
    rw [decodeLiteralsList_iff hvs i (i.embedValue v)]
    simp only [evalWiderAtom, hvs, List.contains_iff_mem]
    exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨w, hw, he⟩ => i.embedValue_injective he ▸ hw⟩
  | complement _ | intersection _ _ | union _ _ =>
    simp [isWiderExactAtom, isOrderedExactAtom, isStringFacetExactAtom, base_isWiderExactAtom] at ha

theorem evalWiderDataRange_iff {d : DataRange} (hd : isWiderDataRange d = true)
    (i : Interpretation datatypeMap) (v : Value) :
    evalWiderDataRange d v = true ↔ dataHolds i (i.embedValue v) d := by
  induction d with
  | complement r ih =>
    simp only [evalWiderDataRange, Bool.not_eq_true', Bool.eq_false_iff, dataHolds]
    exact not_congr (ih hd)
  | intersection a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hd
    simp only [evalWiderDataRange, Bool.and_eq_true, dataHolds]
    exact and_congr (iha ha) (ihb hb)
  | union a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hd
    simp only [evalWiderDataRange, Bool.or_eq_true, dataHolds]
    exact or_congr (iha ha) (ihb hb)
  | datatype _ | restriction _ _ | oneOf _ =>
    exact evalWiderAtom_iff hd i v

theorem evalWiderPartition_iff {pos neg : List DataRange}
    (hpos : ∀ a ∈ pos, isWiderExactAtom a = true)
    (hneg : ∀ a ∈ neg, isWiderExactAtom a = true)
    (i : Interpretation datatypeMap) (v : Value) :
    evalWiderPartition pos neg v = true ↔
      dataHolds i (i.embedValue v) (partitionRange pos neg) := by
  rw [dataHolds_partitionRange_iff]
  simp only [evalWiderPartition, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  refine and_congr
    ⟨fun h a ha => (evalWiderAtom_iff (hpos a ha) i v).mp (h a ha),
     fun h a ha => (evalWiderAtom_iff (hpos a ha) i v).mpr (h a ha)⟩
    ⟨fun h a ha hd => ?_, fun h a ha => ?_⟩
  · have h1 := (evalWiderAtom_iff (hneg a ha) i v).mpr hd
    rw [h a ha] at h1; cases h1
  · cases h1 : evalWiderAtom a v
    · rfl
    · exact (h a ha ((evalWiderAtom_iff (hneg a ha) i v).mp h1)).elim

theorem widerEmbedded_of_nonLiteral_atom {a : DataRange}
    (ha : isWiderExactAtom a = true) (hne : a ≠ .datatype literalDatatype)
    {i : Interpretation datatypeMap} {y : i.Data} (hy : dataHolds i y a) :
    ∃ v : Value, i.embedValue v = y := by
  cases a with
  | datatype t =>
    have hne' : t ≠ literalDatatype := fun h => hne (congrArg DataRange.datatype h)
    have hsup : datatypeMap.builtin t := widerDatatype_supported ha hne'
    obtain ⟨v, _, rfl⟩ := (i.datatypeAgreement t hsup y).mp hy
    exact ⟨v, rfl⟩
  | restriction t fs =>
    have ⟨hsup, _⟩ := widerRestriction_supported ha
    obtain ⟨v, _, rfl⟩ := (i.datatypeAgreement t hsup y).mp hy.1
    exact ⟨v, rfl⟩
  | oneOf ls =>
    have ha : ls.all (fun l => (decodeLiteral l).isSome) = true := by
      simpa [isWiderExactAtom, isOrderedExactAtom, isStringFacetExactAtom, base_isWiderExactAtom] using ha
    obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp (decodeLiteralsList_isSome ha)
    obtain ⟨v, _, rfl⟩ := (decodeLiteralsList_iff hvs i y).mp hy
    exact ⟨v, rfl⟩
  | _ => simp [isWiderExactAtom, isOrderedExactAtom, isStringFacetExactAtom, base_isWiderExactAtom] at ha

def isOrderedValue : Value → Bool
  | .float _ | .double _ | .dateTime _ => true
  | _ => false

def isLexicalValue : Value → Bool
  | .plainLiteral _ _ | .anyURI _ => true
  | _ => false

theorem checkValue_ordered_false {t : IRI} {v : Value}
    (ht : isOrderedDatatype t = true) (hv : isOrderedValue v = false) : checkValue t v = false := by
  simp only [isOrderedDatatype, Bool.or_eq_true, beq_iff_eq] at ht
  rcases ht with ((rfl | rfl) | rfl) | rfl <;> cases v <;> first | rfl | cases hv

theorem checkValue_lexical_false {t : IRI} {v : Value}
    (ht : isLexicalDatatype t = true) (hv : isLexicalValue v = false) : checkValue t v = false := by
  simp only [isLexicalDatatype, isStringDatatype, Bool.or_eq_true, beq_iff_eq] at ht
  rcases ht with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
    cases v <;> first | rfl | cases hv

private theorem orderedType_of_checkValue {t : IRI} {v : Value}
    (hv : isOrderedValue v = true) (hc : checkValue t v = true) : isOrderedDatatype t = true := by
  cases v <;> try (cases hv)
  case float f =>
    have h := (valueSpace_float_iff t f).mp ((checkValue_iff _ _).mp hc)
    simp [isOrderedDatatype, h.1]
  case double f =>
    have h := (valueSpace_double_iff t f).mp ((checkValue_iff _ _).mp hc)
    simp [isOrderedDatatype, h.1]
  case dateTime dt =>
    rcases ((valueSpace_dateTime_iff t dt).mp ((checkValue_iff _ _).mp hc)).2 with rfl | ⟨rfl, _⟩ <;>
      simp [isOrderedDatatype]

private theorem lexicalType_of_checkValue {t : IRI} {v : Value}
    (hv : isLexicalValue v = true) (hc : checkValue t v = true) : isLexicalDatatype t = true := by
  cases v <;> try (cases hv)
  case plainLiteral s lang =>
    rcases valueSpace_plainLiteral_iri ((checkValue_iff _ _).mp hc) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  case anyURI s =>
    rw [(valueSpace_anyURI_iff t s).mp ((checkValue_iff _ _).mp hc)]
    decide

private theorem eval_orderedAtom_false {a : DataRange} {v : Value}
    (ha : isOrderedExactAtom a = true) (hv : isOrderedValue v = false) :
    evalWiderAtom a v = false := by
  cases a with
  | datatype t =>
    have hne : t ≠ literalDatatype := by
      intro he
      subst t
      cases ha
    simp [evalWiderAtom, hne, checkValue_ordered_false ha hv]
  | restriction t fs =>
    exact Bool.and_eq_false_iff.mpr (.inl (checkValue_ordered_false (Bool.and_eq_true_iff.mp ha).1 hv))
  | _ => cases ha

private theorem eval_lexicalAtom_false {a : DataRange} {v : Value}
    (ha : isStringFacetExactAtom a = true) (hv : isLexicalValue v = false) :
    evalWiderAtom a v = false := by
  cases a with
  | datatype t =>
    have hne : t ≠ literalDatatype := by
      intro he
      subst t
      cases ha
    simp [evalWiderAtom, hne, checkValue_lexical_false ha hv]
  | restriction t fs =>
    exact Bool.and_eq_false_iff.mpr (.inl (checkValue_lexical_false (Bool.and_eq_true_iff.mp ha).1 hv))
  | _ => cases ha

private theorem stringFacetSupported_of_lenFacet {t : IRI} {f : Facet}
    (ht : isLexicalDatatype t = true) (hlen : (lenFacetBounds f).isSome = true) :
    isStringFacetSupported t f = true := by
  unfold lenFacetBounds at hlen
  cases hlf : lengthFacet f.name with
  | none => simp [hlf] at hlen
  | some lf =>
    cases hdec : decodeLiteral f.bound with
    | none => simp [hlf, hdec] at hlen
    | some bound =>
      cases bound with
      | number q =>
        cases lf <;> simp only [hlf, hdec] at hlen
        all_goals
          split at hlen
          · rename_i hq
            have hne : f.name ≠ xsd "pattern" := by
              intro heq; rw [heq] at hlf; cases hlf
            have happ : checkApplicableFacet t f.name (.number q) = true := by
              apply (checkApplicableFacet_iff t f.name (.number q)).mpr
              simp only [isLexicalDatatype, isStringDatatype, Bool.or_eq_true, beq_iff_eq] at ht
              rcases ht with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
              all_goals exact ⟨hq.1, hq.2, by simp [hlf]⟩
            simp [isStringFacetSupported, hdec, happ, beq_false_of_ne hne]
          · cases hlen
      | _ => cases lf <;> simp [hlf, hdec] at hlen

private theorem widerRestriction_stringFacets_supported {t : IRI} {fs : List Facet}
    (ha : isWiderExactAtom (.restriction t fs) = true) (ht : isLexicalDatatype t = true) :
    ∀ f ∈ fs, isStringFacetSupported t f = true := by
  rcases Bool.or_eq_true_iff.mp ha with ha | ha
  · rcases Bool.or_eq_true_iff.mp ha with ha | ha
    · have hnotNum : (numericBase t).isSome = false := by
        simp only [isLexicalDatatype, isStringDatatype, Bool.or_eq_true, beq_iff_eq] at ht
        rcases ht with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
      simp only [base_isWiderExactAtom, hnotNum, Bool.false_and, Bool.false_or,
        Bool.and_eq_true, List.all_eq_true] at ha
      intro f hf
      exact stringFacetSupported_of_lenFacet ht (ha.2 f hf)
    · have hnotOrd : isOrderedDatatype t = false := by
        simp only [isLexicalDatatype, isStringDatatype, Bool.or_eq_true, beq_iff_eq] at ht
        rcases ht with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
      simp [isOrderedExactAtom, hnotOrd] at ha
  · exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).2

private def atomDatatype : DataRange → Option IRI
  | .datatype t | .restriction t _ => some t
  | _ => none

private theorem atomDatatype_of_positive {a : DataRange} {v : Value}
    (h : evalWiderAtom a v = true) (hn : a ≠ .datatype literalDatatype)
    (he : ∀ ls, a ≠ .oneOf ls) :
    ∃ t, atomDatatype a = some t ∧ checkValue t v = true := by
  cases a with
  | datatype t =>
    have hne : t ≠ literalDatatype := fun h => hn (congrArg DataRange.datatype h)
    exact ⟨t, rfl, by simpa [evalWiderAtom, hne] using h⟩
  | restriction t fs => exact ⟨t, rfl, (Bool.and_eq_true_iff.mp h).1⟩
  | oneOf ls => exact (he ls rfl).elim
  | _ => cases h

private theorem eval_pos_of_checkValue {a : DataRange} {v : Value} {t : IRI}
    (ha : atomDatatype a = some t) (h : evalWiderAtom a v = true)
    (hn : a ≠ .datatype literalDatatype) : checkValue t v = true := by
  obtain ⟨s, hs, hc⟩ := atomDatatype_of_positive h hn (by intro ls he; subst a; cases ha)
  exact Option.some.inj (hs.symm.trans ha) ▸ hc

private def baseAtoms (as : List DataRange) : List DataRange :=
  as.filter base_isWiderExactAtom

private def hasOrderedConstraint (pos : List DataRange) : Bool :=
  pos.any fun a => (atomDatatype a).any isOrderedDatatype

private def hasStringConstraint (pos : List DataRange) : Bool :=
  pos.any fun a => (atomDatatype a).any isStringDatatype

private def hasURIConstraint (pos : List DataRange) : Bool :=
  pos.any fun a => atomDatatype a == some (xsd "anyURI")

private def hasStringFacetExtra (pos neg : List DataRange) : Bool :=
  (pos ++ neg).any isStringFacetExtraAtom

private def hasOneOfConstraint (pos : List DataRange) : Bool :=
  pos.any fun | .oneOf _ => true | _ => false

private def hasBoolConstraint (pos : List DataRange) : Bool :=
  pos.any fun a => atomDatatype a == some (xsd "boolean")

private def hasFloatConstraint (pos : List DataRange) : Bool :=
  pos.any fun a => atomDatatype a == some (xsd "float")

private def hasDoubleConstraint (pos : List DataRange) : Bool :=
  pos.any fun a => atomDatatype a == some (xsd "double")

private def hasDateConstraint (pos : List DataRange) : Bool :=
  pos.any fun a =>
    atomDatatype a == some (xsd "dateTime") || atomDatatype a == some (xsd "dateTimeStamp")

private def orderedCandidates (K : Nat) (pos neg : List DataRange) : List Value :=
  (if hasFloatConstraint pos then orderedFloatCandidates .binary32 K pos neg else []) ++
  (if hasDoubleConstraint pos then orderedFloatCandidates .binary64 K pos neg else []) ++
  (if hasDateConstraint pos then orderedDateCandidates K pos neg else [])

def widerCandidates (K : Nat) (pos neg : List DataRange) : List Value :=
  if hasOneOfConstraint pos then
    allOneOfValues pos
  else if hasBoolConstraint pos then
    [Value.boolean false, Value.boolean true]
  else if hasOrderedConstraint pos then
    orderedCandidates K pos neg
  else if hasStringFacetExtra pos neg && hasStringConstraint pos then
    stringFacetPlainCandidates K pos neg
  else if hasStringFacetExtra pos neg && hasURIConstraint pos then
    stringFacetURICandidates K pos neg
  else
    base_widerCandidates K (baseAtoms pos) (baseAtoms neg)

/-- Collect at most `K` distinct elements of `xs` satisfying `p`, stopping early
    as soon as `K` matches are found (avoiding quadratic `eraseDups` on non-matching
    candidates). Semantically equal to `(xs.eraseDups.filter p).take K`. -/
def takeDistinctFilter {α : Type} [BEq α] (K : Nat) (p : α → Bool) (xs : List α) : List α :=
  go K xs []
where
  go : Nat → List α → List α → List α
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | rem + 1, x :: rest, acc =>
    if p x && !acc.contains x then
      go rem rest (x :: acc)
    else
      go (rem + 1) rest acc

private theorem nodup_reverse_aux {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    obtain ⟨hna, hnd⟩ := List.nodup_cons.mp h
    rw [List.reverse_cons]
    exact List.pairwise_append.mpr ⟨ih hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx y hy => by
      simp only [List.mem_singleton] at hy; subst hy
      intro he; subst he; exact hna (List.mem_reverse.mp hx)⟩

private theorem takeDistinctFilter_go_nodup {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool)
    (rem : Nat) (xs acc : List α) (hnd : acc.Nodup) :
    (takeDistinctFilter.go p rem xs acc).Nodup := by
  induction rem generalizing xs acc with
  | zero => simpa [takeDistinctFilter.go] using nodup_reverse_aux hnd
  | succ k ih =>
    induction xs generalizing acc with
    | nil => simpa [takeDistinctFilter.go] using nodup_reverse_aux hnd
    | cons x rest ihx =>
      unfold takeDistinctFilter.go
      split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hnot : x ∉ acc := fun hm => Bool.false_ne_true (hc.2 ▸ List.contains_iff_mem.mpr hm)
        exact ih rest (x :: acc) (List.nodup_cons.mpr ⟨hnot, hnd⟩)
      · exact ihx acc hnd

private theorem takeDistinctFilter_go_length_le {α : Type} [BEq α] (p : α → Bool)
    (rem : Nat) (xs acc : List α) :
    (takeDistinctFilter.go p rem xs acc).length ≤ rem + acc.length := by
  induction rem generalizing xs acc with
  | zero => simp [takeDistinctFilter.go]
  | succ k ih =>
    induction xs generalizing acc with
    | nil => simp [takeDistinctFilter.go]
    | cons x rest ihx =>
      unfold takeDistinctFilter.go
      split
      · have h := ih rest (x :: acc)
        simp only [List.length_cons] at h; omega
      · exact ihx acc

private theorem takeDistinctFilter_go_mem {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool)
    (rem : Nat) (xs acc : List α) (hacc : ∀ y ∈ acc, p y = true) :
    ∀ y ∈ takeDistinctFilter.go p rem xs acc, (y ∈ acc ∨ y ∈ xs) ∧ p y = true := by
  induction rem generalizing xs acc with
  | zero =>
    intro y hy
    simp only [takeDistinctFilter.go, List.mem_reverse] at hy
    exact ⟨Or.inl hy, hacc y hy⟩
  | succ k ih =>
    induction xs generalizing acc with
    | nil =>
      intro y hy
      simp only [takeDistinctFilter.go, List.mem_reverse] at hy
      exact ⟨Or.inl hy, hacc y hy⟩
    | cons x rest ihx =>
      intro y hy
      unfold takeDistinctFilter.go at hy
      split at hy
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        have hrec := ih rest (x :: acc) (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hc.1
          · exact hacc z hz') y hy
        refine ⟨?_, hrec.2⟩
        rcases hrec.1 with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl h1'
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · have hrec := ihx acc hacc y hy
        exact ⟨hrec.1.elim Or.inl (fun hr => Or.inr (List.mem_cons_of_mem _ hr)), hrec.2⟩

private theorem takeDistinctFilter_go_acc_sub {α : Type} [BEq α] (p : α → Bool)
    (rem : Nat) (xs acc : List α) :
    ∀ z ∈ acc, z ∈ takeDistinctFilter.go p rem xs acc := by
  induction rem generalizing xs acc with
  | zero => intro z hz; simp [takeDistinctFilter.go, hz]
  | succ k ih =>
    induction xs generalizing acc with
    | nil => intro z hz; simp [takeDistinctFilter.go, hz]
    | cons u us ihl =>
      intro z hz
      unfold takeDistinctFilter.go
      split
      · exact ih us (u :: acc) z (List.mem_cons_of_mem _ hz)
      · exact ihl acc z hz

private theorem takeDistinctFilter_go_complete_of_lt {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool)
    (rem : Nat) (xs acc : List α)
    (hlt : (takeDistinctFilter.go p rem xs acc).length < rem + acc.length) :
    ∀ y ∈ xs, p y = true → y ∈ takeDistinctFilter.go p rem xs acc := by
  induction rem generalizing xs acc with
  | zero =>
    simp [takeDistinctFilter.go] at hlt
  | succ k ih =>
    induction xs generalizing acc with
    | nil => intro _ hx; cases hx
    | cons x rest ihx =>
      intro y hy hpy
      unfold takeDistinctFilter.go at hlt ⊢
      split at hlt
      · rename_i hc
        simp only [hc, ↓reduceIte]
        have hlt' : (takeDistinctFilter.go p k rest (x :: acc)).length < k + (x :: acc).length := by
          simp only [List.length_cons]; omega
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact takeDistinctFilter_go_acc_sub p k rest (y :: acc) y (List.mem_cons_self ..)
        · exact ih rest (x :: acc) hlt' y hy' hpy
      · rename_i hnc
        simp only [hnc]
        rcases List.mem_cons.mp hy with rfl | hy'
        · have hmemA : y ∈ acc := by
            simp only [hpy, Bool.true_and, Bool.not_eq_true'] at hnc
            cases hc : acc.contains y with
            | true => exact List.contains_iff_mem.mp hc
            | false => exact absurd hc hnc
          exact takeDistinctFilter_go_acc_sub p (k + 1) rest acc y hmemA
        · exact ihx acc hlt y hy' hpy

private theorem takeDistinctFilter_length_eq {α : Type} [BEq α] [LawfulBEq α]
    (K : Nat) (p : α → Bool) (xs : List α)
    (hlt : (takeDistinctFilter K p xs).length < K) :
    (xs.eraseDups.filter p).length < K := by
  have hsub : ∀ x ∈ xs.eraseDups.filter p, x ∈ takeDistinctFilter K p xs := by
    intro x hx
    obtain ⟨hxe, hpx⟩ := List.mem_filter.mp hx
    exact takeDistinctFilter_go_complete_of_lt p K xs [] (by simpa [takeDistinctFilter] using hlt)
      x (List.mem_eraseDups.mp hxe) hpx
  have hle := (List.filter_sublist.nodup (nodup_eraseDups_list xs)).length_le_of_subset hsub
  exact Nat.lt_of_le_of_lt hle hlt

private def hashRat (q : Rat) : UInt64 := mixHash (hash q.num) (hash q.den)

private def hashFloatVal : FloatVal → UInt64
  | .negInf => 1
  | .finite q => mixHash 2 (hashRat q)
  | .negZero => 3
  | .posZero => 4
  | .posInf => 5
  | .nan => 6

instance instHashableValue : Hashable Value where
  hash
    | .boolean b => mixHash 10 (hash b)
    | .number q => mixHash 11 (hashRat q)
    | .float f => mixHash 12 (hashFloatVal f)
    | .double f => mixHash 13 (hashFloatVal f)
    | .plainLiteral s l => mixHash 14 (mixHash (hash s) (hash l))
    | .anyURI s => mixHash 15 (hash s)
    | .hexBinary bs => mixHash 16 (hash bs)
    | .base64Binary bs => mixHash 17 (hash bs)
    | .dateTime dt => mixHash 18 (mixHash (hashRat dt.epochSeconds) (hash dt.timezoneOffset))
    | .xmlLiteral s => mixHash 19 (hash s)
    | .irrational q => mixHash 20 (hashRat q)

private theorem mem_foldl_insert_hashSet {α : Type} [BEq α] [LawfulBEq α] [Hashable α]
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

/-- Pre-compile an atomic data range evaluator so `.oneOf ls` decodes its literals once
    into a `Std.HashSet Value` and `.restriction t fs` decodes facet bounds once. -/
private def compileWiderAtom : DataRange → Value → Bool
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
  | _ => fun _ => false

private theorem compileWiderAtom_eq (a : DataRange) (v : Value) :
    compileWiderAtom a v = evalWiderAtom a v := by
  cases a with
  | datatype t =>
    simp only [compileWiderAtom, evalWiderAtom]
    split <;> rfl
  | restriction t fs =>
    simp only [compileWiderAtom, evalWiderAtom]
    congr 1
    induction fs with
    | nil => rfl
    | cons f rest ih =>
      simp only [List.map_cons, List.all_cons, ih]
      rfl
  | oneOf ls =>
    simp only [compileWiderAtom, evalWiderAtom]
    cases decodeLiteralsList ls with
    | none => rfl
    | some vs =>
      simpa using mem_foldl_insert_hashSet vs {} v
  | complement _ | intersection _ _ | union _ _ => rfl

private def compileWiderPartition (pos neg : List DataRange) : Value → Bool :=
  let cpos := pos.map compileWiderAtom
  let cneg := neg.map compileWiderAtom
  fun v => cpos.all (· v) && cneg.all (fun f => !f v)

private theorem compileWiderPartition_eq (pos neg : List DataRange) (v : Value) :
    compileWiderPartition pos neg v = evalWiderPartition pos neg v := by
  simp only [compileWiderPartition, evalWiderPartition, List.all_map]
  congr 1
  · induction pos with
    | nil => rfl
    | cons a rest ih => simp only [List.all_cons, Function.comp, compileWiderAtom_eq, ih]
  · induction neg with
    | nil => rfl
    | cons a rest ih => simp only [List.all_cons, Function.comp, compileWiderAtom_eq, ih]

/-- Hash-accelerated `takeDistinctFilter` using `Std.HashSet` for O(1) duplicate checks. -/
private def takeDistinctFilterHash {α : Type} [BEq α] [Hashable α]
    (K : Nat) (p : α → Bool) (xs : List α) : List α :=
  go K xs {} []
where
  go : Nat → List α → Std.HashSet α → List α → List α
  | 0, _, _, acc => acc.reverse
  | _, [], _, acc => acc.reverse
  | rem + 1, x :: rest, seen, acc =>
    if p x && !seen.contains x then
      go rem rest (seen.insert x) (x :: acc)
    else
      go (rem + 1) rest seen acc

private theorem takeDistinctFilterHash_go_eq {α : Type} [BEq α] [LawfulBEq α] [Hashable α]
    (p q : α → Bool) (hpq : ∀ x, p x = q x)
    (rem : Nat) (xs : List α) (seen : Std.HashSet α) (acc : List α)
    (hseen : ∀ x, seen.contains x = acc.contains x) :
    takeDistinctFilterHash.go p rem xs seen acc = takeDistinctFilter.go q rem xs acc := by
  induction rem generalizing xs seen acc with
  | zero => simp [takeDistinctFilterHash.go, takeDistinctFilter.go]
  | succ k ih =>
    induction xs generalizing seen acc with
    | nil => simp [takeDistinctFilterHash.go, takeDistinctFilter.go]
    | cons x rest ihx =>
      unfold takeDistinctFilterHash.go takeDistinctFilter.go
      rw [hpq x, hseen x]
      split
      · apply ih
        intro y
        rw [Std.HashSet.contains_insert, hseen y, List.contains_cons]
        by_cases h : x = y
        · subst h; simp
        · have h1 : (x == y) = false := beq_false_of_ne h
          have h2 : (y == x) = false := beq_false_of_ne (Ne.symm h)
          simp [h1, h2]
      · exact ihx seen acc hseen

private theorem takeDistinctFilterHash_eq {α : Type} [BEq α] [LawfulBEq α] [Hashable α]
    (K : Nat) (p q : α → Bool) (hpq : ∀ x, p x = q x) (xs : List α) :
    takeDistinctFilterHash K p xs = takeDistinctFilter K q xs :=
  takeDistinctFilterHash_go_eq p q hpq K xs {} [] (fun _ => by simp)

/-- Probe up to `steps` generated values `gen 0, gen 1, ...`, collecting up to `rem`
    distinct values satisfying `p`. Stops immediately once `rem` values are found. -/
private def probeFastGo (p : Value → Bool) (gen : Nat → Value) :
    Nat → Nat → Nat → Std.HashSet Value → List Value → Std.HashSet Value × List Value
  | 0, _, _, seen, acc => (seen, acc)
  | _, 0, _, seen, acc => (seen, acc)
  | rem + 1, steps + 1, idx, seen, acc =>
    let v := gen idx
    if p v && !seen.contains v then
      probeFastGo p gen rem steps (idx + 1) (seen.insert v) (v :: acc)
    else
      probeFastGo p gen (rem + 1) steps (idx + 1) seen acc

private theorem probeFastGo_inv (p : Value → Bool) (gen : Nat → Value)
    (rem steps idx : Nat) (seen : Std.HashSet Value) (acc : List Value)
    (hnd : acc.Nodup)
    (hseen : ∀ x, seen.contains x = acc.contains x)
    (hp : ∀ x ∈ acc, p x = true) :
    let res := probeFastGo p gen rem steps idx seen acc
    res.2.Nodup ∧ (∀ x, res.1.contains x = res.2.contains x) ∧
      (∀ x ∈ res.2, p x = true) ∧ res.2.length ≤ rem + acc.length := by
  induction steps generalizing rem idx seen acc with
  | zero =>
    cases rem <;> exact ⟨hnd, hseen, hp, by simp [probeFastGo]⟩
  | succ s ih =>
    cases rem with
    | zero => exact ⟨hnd, hseen, hp, by simp [probeFastGo]⟩
    | succ r =>
      unfold probeFastGo; dsimp only
      split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hnot : gen idx ∉ acc := by
          intro hm
          have : seen.contains (gen idx) = true := by rw [hseen]; exact List.contains_iff_mem.mpr hm
          rw [hc.2] at this; cases this
        have hseen' : ∀ x, (seen.insert (gen idx)).contains x = (gen idx :: acc).contains x := by
          intro x
          rw [Std.HashSet.contains_insert, hseen x, List.contains_cons]
          by_cases h : gen idx = x
          · subst h; simp
          · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
        have hp' : ∀ x ∈ gen idx :: acc, p x = true := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hc.1
          · exact hp x hx'
        have hres := ih r (idx + 1) (seen.insert (gen idx)) (gen idx :: acc)
          (List.nodup_cons.mpr ⟨hnot, hnd⟩) hseen' hp'
        refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_⟩
        have hlen := hres.2.2.2
        simp only [List.length_cons] at hlen; omega
      · exact ih (r + 1) (idx + 1) seen acc hnd hseen hp

private def fastProbeStream (K : Nat) (p : Value → Bool) (gens : List (Nat × (Nat → Value))) :
    List Value :=
  go gens {} []
where
  go : List (Nat × (Nat → Value)) → Std.HashSet Value → List Value → List Value
  | [], _, acc => acc.reverse
  | (steps, gen) :: rest, seen, acc =>
    if acc.length ≥ K then acc.reverse
    else
      let (seen', acc') := probeFastGo p gen (K - acc.length) steps 0 seen acc
      go rest seen' acc'

private theorem fastProbeStream_go_inv (K : Nat) (p : Value → Bool)
    (gens : List (Nat × (Nat → Value))) (seen : Std.HashSet Value) (acc : List Value)
    (hnd : acc.Nodup)
    (hseen : ∀ x, seen.contains x = acc.contains x)
    (hp : ∀ x ∈ acc, p x = true)
    (hlen : acc.length ≤ K) :
    let out := fastProbeStream.go K p gens seen acc
    out.Nodup ∧ (∀ x ∈ out, p x = true) ∧ out.length ≤ K := by
  induction gens generalizing seen acc with
  | nil =>
    exact ⟨nodup_reverse_aux hnd, fun x hx => hp x (List.mem_reverse.mp hx),
      by simpa [fastProbeStream.go] using hlen⟩
  | cons sg rest ih =>
    rcases sg with ⟨steps, gen⟩
    unfold fastProbeStream.go; dsimp only
    split
    · exact ⟨nodup_reverse_aux hnd, fun x hx => hp x (List.mem_reverse.mp hx),
        by simpa using hlen⟩
    · rename_i hlt
      have hpr := probeFastGo_inv p gen (K - acc.length) steps 0 seen acc hnd hseen hp
      exact ih _ _ hpr.1 hpr.2.1 hpr.2.2.1 (by have := hpr.2.2.2; omega)

private def fastSampleGenerators (K : Nat) (pos neg : List DataRange) : List (Nat × (Nat → Value)) :=
  let budget := K + 1024
  let intGen : Nat → Value := fun k =>
    if k % 2 == 0 then Value.integer (Int.ofNat (k / 2))
    else Value.integer (-(Int.ofNat (k / 2 + 1)))
  let decGen : Nat → Value := fun k => Value.number (mkRat (2 * Int.ofNat k + 1) 2)
  let ratGen : Nat → Value := fun k => Value.number (mkRat (3 * Int.ofNat k + 1) 3)
  let strGen : Nat → Value := fun k => Value.string s!"__w{k}"
  let plainGen : Nat → Value := fun k => Value.plainLiteral "a" s!"en{k}"
  let floatGen : Nat → Value := fun k =>
    match k with
    | 0 => Value.float .posZero
    | 1 => Value.float .negZero
    | _ => Value.float (.finite (Rat.ofInt (Int.ofNat (k + 1000001))))
  let doubleGen : Nat → Value := fun k =>
    match k with
    | 0 => Value.double .posZero
    | 1 => Value.double .negZero
    | _ => Value.double (.finite (Rat.ofInt (Int.ofNat (k + 1000001))))
  let dateGen : Nat → Value := fun k =>
    if k % 2 == 0 then Value.dateTime ⟨Rat.ofInt (Int.ofNat (k / 2)), some 0⟩
    else Value.dateTime ⟨Rat.ofInt (Int.ofNat (k / 2)), none⟩
  let uriGen : Nat → Value := fun k => Value.anyURI s!"http://e.org/__w{k}"
  let xmlGen : Nat → Value := fun k => Value.xmlLiteral s!"x{k}"
  let hexGen : Nat → Value := fun k =>
    Value.hexBinary [UInt8.ofNat (k % 256), UInt8.ofNat ((k / 256) % 256), UInt8.ofNat (k / 65536)]
  let b64Gen : Nat → Value := fun k =>
    Value.base64Binary [UInt8.ofNat (k % 256), UInt8.ofNat ((k / 256) % 256), UInt8.ofNat (k / 65536)]
  let dt? := pos.findSome? fun a =>
    match atomDatatype a with
    | some t => if t == literalDatatype then none else some t
    | none => none
  match dt? with
  | some t =>
    if t == xsd "float" then [(budget, floatGen)]
    else if t == xsd "double" then [(budget, doubleGen)]
    else if t == xsd "dateTime" || t == xsd "dateTimeStamp" then [(budget, dateGen)]
    else if t == xsd "boolean" then [(2, fun k => Value.boolean (k == 1))]
    else if isStringDatatype t || t == rdf "PlainLiteral" then
      [(budget, strGen), (budget, plainGen)]
    else if t == xsd "anyURI" then [(budget, uriGen)]
    else if t == rdf "XMLLiteral" then [(budget, xmlGen)]
    else if t == xsd "hexBinary" then [(budget, hexGen)]
    else if t == xsd "base64Binary" then [(budget, b64Gen)]
    else if (numericBase t).isSome then
      let posB := pos.filterMap fun a => (extractNumAtom a).map fun (_, b) => b.toIntBounds
      let base : IntegerBounds := posB.foldr IntegerBounds.intersect {}
      let negB := neg.filterMap fun a => (extractNumAtom a).map fun (_, b) => b.toIntBounds
      let intIvs := foldSubtractBounds [base] negB
      let ivGens := intIvs.filterMap fun b =>
        match b.lower, b.upper with
        | some lo, some hi =>
          if lo ≤ hi then some (min budget (Int.toNat (hi - lo) + 1), fun k => Value.integer (lo + Int.ofNat k))
          else none
        | some lo, none => some (budget, fun k => Value.integer (lo + Int.ofNat k))
        | none, some hi => some (budget, fun k => Value.integer (hi - Int.ofNat k))
        | none, none => some (budget, intGen)
      ivGens ++ [(budget, intGen), (budget, decGen), (budget, ratGen)]
    else []
  | none => []

private theorem probeFastGo_congr (p q : Value → Bool) (hpq : ∀ v, p v = q v) (gen : Nat → Value)
    (rem steps idx : Nat) (seen : Std.HashSet Value) (acc : List Value) :
    probeFastGo p gen rem steps idx seen acc = probeFastGo q gen rem steps idx seen acc := by
  induction steps generalizing rem idx seen acc with
  | zero => cases rem <;> rfl
  | succ s ih =>
    cases rem with
    | zero => rfl
    | succ r =>
      unfold probeFastGo
      dsimp only
      rw [hpq]
      split
      · exact ih r (idx + 1) _ _
      · exact ih (r + 1) (idx + 1) _ _

private theorem fastProbeStream_go_congr (K : Nat) (p q : Value → Bool) (hpq : ∀ v, p v = q v)
    (gens : List (Nat × (Nat → Value))) (seen : Std.HashSet Value) (acc : List Value) :
    fastProbeStream.go K p gens seen acc = fastProbeStream.go K q gens seen acc := by
  induction gens generalizing seen acc with
  | nil => rfl
  | cons sg rest ih =>
    rcases sg with ⟨steps, gen⟩
    unfold fastProbeStream.go
    dsimp only
    split
    · rfl
    · rw [probeFastGo_congr p q hpq]
      exact ih _ _

private theorem fastProbeStream_congr (K : Nat) (p q : Value → Bool) (hpq : ∀ v, p v = q v)
    (gens : List (Nat × (Nat → Value))) :
    fastProbeStream K p gens = fastProbeStream K q gens :=
  fastProbeStream_go_congr K p q hpq gens {} []

def sampleWiderCell (K : Nat) (pos neg : List DataRange) : List Value :=
  let eval := compileWiderPartition pos neg
  let fast := fastProbeStream K eval (fastSampleGenerators K pos neg)
  if fast.length == K then fast
  else takeDistinctFilterHash K eval (widerCandidates K pos neg)

/-- Fast variant of `sampleWiderCell K pos (.oneOf lits :: neg)` that reuses a
    precomputed `Std.HashSet Value` for `lits` instead of re-decoding all literals
    on every Venn cell. -/
def sampleWiderCellWithLitSet (litSet : Std.HashSet Value) (K : Nat)
    (lits : List Literal) (pos neg : List DataRange) : List Value :=
  let evalBase := compileWiderPartition pos neg
  let eval : Value → Bool := fun v => evalBase v && !litSet.contains v
  let fast := fastProbeStream K eval (fastSampleGenerators K pos neg)
  if fast.length == K then fast
  else takeDistinctFilterHash K eval (widerCandidates K pos (.oneOf lits :: neg))

theorem sampleWiderCellWithLitSet_eq {litSet : Std.HashSet Value} {lits : List Literal}
    {decVals : List Value}
    (hdec : decodeLiteralsList lits = some decVals)
    (hset : ∀ v, litSet.contains v = decVals.contains v)
    (K : Nat) (pos neg : List DataRange) :
    sampleWiderCellWithLitSet litSet K lits pos neg =
      sampleWiderCell K pos (.oneOf lits :: neg) := by
  have heval : ∀ v, (compileWiderPartition pos neg v && !litSet.contains v) =
      compileWiderPartition pos (.oneOf lits :: neg) v := by
    intro v
    rw [compileWiderPartition_eq, compileWiderPartition_eq]
    unfold evalWiderPartition
    simp only [List.all_cons]
    have h1 : evalWiderAtom (.oneOf lits) v = litSet.contains v := by
      simp [evalWiderAtom, hdec, hset v]
    rw [h1]
    cases pos.all (evalWiderAtom · v) <;> cases litSet.contains v <;>
      cases neg.all (fun a => !evalWiderAtom a v) <;> rfl
  have hgens : fastSampleGenerators K pos neg = fastSampleGenerators K pos (.oneOf lits :: neg) := rfl
  unfold sampleWiderCellWithLitSet sampleWiderCell
  dsimp only
  rw [hgens, fastProbeStream_congr K _ _ heval]
  split
  · rfl
  · exact takeDistinctFilterHash_eq K _ _ heval _ |>.trans
      (takeDistinctFilterHash_eq K _ _ (fun _ => rfl) _).symm

private theorem sampleWiderCell_eq_spec_of_lt {K : Nat} {pos neg : List DataRange}
    (hlt : (sampleWiderCell K pos neg).length < K) :
    sampleWiderCell K pos neg =
      takeDistinctFilter K (evalWiderPartition pos neg) (widerCandidates K pos neg) := by
  unfold sampleWiderCell at hlt ⊢
  dsimp only at hlt ⊢
  split at hlt
  · rename_i heq
    have hK : (fastProbeStream K (compileWiderPartition pos neg) (fastSampleGenerators K pos neg)).length = K :=
      beq_iff_eq.mp heq
    omega
  · rename_i hne
    simp only [hne]
    exact takeDistinctFilterHash_eq K (compileWiderPartition pos neg) (evalWiderPartition pos neg)
      (compileWiderPartition_eq pos neg) (widerCandidates K pos neg)

theorem sampleWiderCell_nodup (K : Nat) (pos neg : List DataRange) :
    (sampleWiderCell K pos neg).Nodup := by
  unfold sampleWiderCell; dsimp only
  split
  · exact (fastProbeStream_go_inv K _ _ {} [] List.nodup_nil (fun _ => by simp)
      (fun _ h => by cases h) (Nat.zero_le _)).1
  · rw [takeDistinctFilterHash_eq K (compileWiderPartition pos neg) (evalWiderPartition pos neg)
      (compileWiderPartition_eq pos neg)]
    exact takeDistinctFilter_go_nodup (evalWiderPartition pos neg) K _ [] List.nodup_nil

theorem sampleWiderCell_length_le (K : Nat) (pos neg : List DataRange) :
    (sampleWiderCell K pos neg).length ≤ K := by
  unfold sampleWiderCell; dsimp only
  split
  · rename_i heq; exact Nat.le_of_eq (beq_iff_eq.mp heq)
  · rw [takeDistinctFilterHash_eq K (compileWiderPartition pos neg) (evalWiderPartition pos neg)
      (compileWiderPartition_eq pos neg)]
    simpa [takeDistinctFilter] using
      takeDistinctFilter_go_length_le (evalWiderPartition pos neg) K (widerCandidates K pos neg) []

theorem sampleWiderCell_eval {K : Nat} {pos neg : List DataRange} {v : Value}
    (hv : v ∈ sampleWiderCell K pos neg) :
    evalWiderPartition pos neg v = true := by
  unfold sampleWiderCell at hv; dsimp only at hv
  split at hv
  · have h := (fastProbeStream_go_inv K _ _ {} [] List.nodup_nil (fun _ => by simp)
      (fun _ h => by cases h) (Nat.zero_le _)).2.1 v hv
    rwa [compileWiderPartition_eq] at h
  · rw [takeDistinctFilterHash_eq K (compileWiderPartition pos neg) (evalWiderPartition pos neg)
      (compileWiderPartition_eq pos neg)] at hv
    exact (takeDistinctFilter_go_mem (evalWiderPartition pos neg) K _ [] (fun _ h => by cases h) v hv).2

theorem sampleWiderCell_sound {K : Nat} {pos neg : List DataRange}
    (hpos : ∀ a ∈ pos, isWiderExactAtom a = true)
    (hneg : ∀ a ∈ neg, isWiderExactAtom a = true)
    {v : Value} (hv : v ∈ sampleWiderCell K pos neg)
    (i : Interpretation datatypeMap) :
    dataHolds i (i.embedValue v) (partitionRange pos neg) :=
  (evalWiderPartition_iff hpos hneg i v).mp (sampleWiderCell_eval hv)

private theorem filteredCandidates_bound {pos neg : List DataRange}
    {xs ys : List Value} (hsub : ∀ v ∈ xs, v ∈ ys) :
    (xs.eraseDups.filter (evalWiderPartition pos neg)).length ≤
      (ys.eraseDups.filter (evalWiderPartition pos neg)).length :=
  (List.filter_sublist.nodup (nodup_eraseDups_list _)).length_le_of_subset fun v hv =>
    let ⟨hx, he⟩ := List.mem_filter.mp hv
    List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (hsub v (List.mem_eraseDups.mp hx)), he⟩

private theorem eval_basePartition_iff {pos neg : List DataRange}
    (hnadm : ∀ a ∈ neg, isWiderExactAtom a = true)
    {v : Value} (hv : isOrderedValue v = false)
    (hlex : hasStringFacetExtra pos neg = false ∨ isLexicalValue v = false) :
    evalWiderPartition pos (baseAtoms neg) v = true ↔ evalWiderPartition pos neg v = true := by
  simp only [evalWiderPartition, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  refine and_congr Iff.rfl ?_
  constructor
  · intro he a ha
    cases h : base_isWiderExactAtom a
    · rcases Bool.or_eq_true_iff.mp (hnadm a ha) with ha' | ha'
      · have hord : isOrderedExactAtom a = true := by simpa [h] using ha'
        exact eval_orderedAtom_false hord hv
      · rcases hlex with hnoex | hnotlex
        · have hex : hasStringFacetExtra pos neg = true :=
            List.any_eq_true.mpr ⟨a, List.mem_append_right pos ha, by simp [isStringFacetExtraAtom, ha', h]⟩
          rw [hnoex] at hex; cases hex
        · exact eval_lexicalAtom_false ha' hnotlex
    · exact he a (List.mem_filter.mpr ⟨ha, h⟩)
  · intro he a ha
    exact he a (List.mem_filter.mp ha).1

private theorem orderedCell_cover {K : Nat} {pos neg : List DataRange} {v : Value}
    (hadm : widerAtomsAdmissible (pos ++ neg) = true)
    (i : Interpretation datatypeMap)
    (hev : evalWiderPartition pos neg v = true)
    (hsome : ∃ a ∈ pos, a ≠ .datatype literalDatatype)
    (hshort : ((widerCandidates K pos neg).eraseDups.filter
      (evalWiderPartition pos neg)).length < K) :
    v ∈ widerCandidates K pos neg := by
  have hp a ha := List.all_eq_true.mp hadm a (List.mem_append_left neg ha)
  have hn a ha := List.all_eq_true.mp hadm a (List.mem_append_right pos ha)
  have hpos := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hev).1
  -- Branch 1: `pos` contains a `oneOf` enumeration
  cases hOne : hasOneOfConstraint pos with
  | true =>
    unfold widerCandidates
    simp only [hOne, ↓reduceIte]
    obtain ⟨b, hb, hbo⟩ := List.any_eq_true.mp hOne
    cases b with
    | oneOf ls =>
      exact List.mem_flatMap.mpr ⟨.oneOf ls, hb, evalWiderAtom_oneOf_mem (hpos _ hb)⟩
    | _ => simp at hbo
  | false =>
    have hen : ¬ ∃ ls, DataRange.oneOf ls ∈ pos := by
      rintro ⟨ls, hl⟩
      have : hasOneOfConstraint pos = true := List.any_eq_true.mpr ⟨.oneOf ls, hl, rfl⟩
      rw [hOne] at this; cases this
    -- Branch 2: `pos` contains a `xsd:boolean` constraint
    cases hBool : hasBoolConstraint pos with
    | true =>
      unfold widerCandidates
      simp only [hOne, hBool, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp hBool
      have hbt' : atomDatatype b = some (xsd "boolean") := by
        simpa [beq_iff_eq] using hbt
      have hneLit : b ≠ .datatype literalDatatype := by
        intro he; subst he; simp [atomDatatype, literalDatatype, xsd] at hbt'
      have hcv := eval_pos_of_checkValue hbt' (hpos b hb) hneLit
      obtain ⟨bv, rfl⟩ := (valueSpace_boolean_iff v).mp ((checkValue_iff _ _).mp hcv)
      cases bv <;> simp
    | false =>
      obtain ⟨a, ha, hane⟩ := hsome
      obtain ⟨t, ht, htv⟩ := atomDatatype_of_positive (hpos a ha) hane
        (fun ls he => hen ⟨ls, he ▸ ha⟩)
      -- Branch 3: `pos` contains an ordered datatype constraint (`float`/`double`/`dateTime`)
      cases hOrd : hasOrderedConstraint pos with
      | true =>
        have hwc : widerCandidates K pos neg = orderedCandidates K pos neg := by
          simp [widerCandidates, hOne, hBool, hOrd]
        obtain ⟨b, hb, hbo⟩ := List.any_eq_true.mp hOrd
        cases htb : atomDatatype b with
        | none => simp [htb] at hbo
        | some tb =>
          have hordB : isOrderedDatatype tb = true := by simpa [htb] using hbo
          have hneLitB : b ≠ .datatype literalDatatype := by
            intro he; subst he; simp [atomDatatype] at htb; subst htb; simp [isOrderedDatatype, literalDatatype, xsd] at hordB
          have hcvB := eval_pos_of_checkValue htb (hpos b hb) hneLitB
          cases hv' : v with
          | float f =>
            subst hv'
            have htf : tb = xsd "float" :=
              ((valueSpace_float_iff tb f).mp ((checkValue_iff _ _).mp hcvB)).1
            have hhf : hasFloatConstraint pos = true :=
              List.any_eq_true.mpr ⟨b, hb, by simp [htb, htf]⟩
            have hsub : ∀ w ∈ orderedFloatCandidates .binary32 K pos neg,
                w ∈ widerCandidates K pos neg := fun w hw => by
              rw [hwc]; simp only [orderedCandidates, hhf, ↓reduceIte]
              exact List.mem_append_left _ (List.mem_append_left _ hw)
            exact hsub _ (orderedFloatCandidates_cover .binary32
              ((valueSpace_float_iff t f).mp ((checkValue_iff _ _).mp htv)).2
              hev (Nat.lt_of_le_of_lt (filteredCandidates_bound hsub) hshort))
          | double f =>
            subst hv'
            have htd : tb = xsd "double" :=
              ((valueSpace_double_iff tb f).mp ((checkValue_iff _ _).mp hcvB)).1
            have hhd : hasDoubleConstraint pos = true :=
              List.any_eq_true.mpr ⟨b, hb, by simp [htb, htd]⟩
            have hsub : ∀ w ∈ orderedFloatCandidates .binary64 K pos neg,
                w ∈ widerCandidates K pos neg := fun w hw => by
              rw [hwc]; simp only [orderedCandidates, hhd, ↓reduceIte]
              exact List.mem_append_left _ (List.mem_append_right _ hw)
            exact hsub _ (orderedFloatCandidates_cover .binary64
              ((valueSpace_double_iff t f).mp ((checkValue_iff _ _).mp htv)).2
              hev (Nat.lt_of_le_of_lt (filteredCandidates_bound hsub) hshort))
          | dateTime dt =>
            subst hv'
            have htdt := ((valueSpace_dateTime_iff tb dt).mp ((checkValue_iff _ _).mp hcvB)).2
            have hhdt : hasDateConstraint pos = true :=
              List.any_eq_true.mpr ⟨b, hb, by
                rcases htdt with h1 | ⟨h2, _⟩
                · simp [htb, h1]
                · simp [htb, h2]⟩
            have hsub : ∀ w ∈ orderedDateCandidates K pos neg,
                w ∈ widerCandidates K pos neg := fun w hw => by
              rw [hwc]; simp only [orderedCandidates, hhdt, ↓reduceIte]
              exact List.mem_append_right _ hw
            exact hsub _ (orderedDateCandidates_cover
              (((valueSpace_dateTime_iff t dt).mp ((checkValue_iff _ _).mp htv)).1)
              hev (Nat.lt_of_le_of_lt (filteredCandidates_bound hsub) hshort))
          | _ =>
            have hnotOrdV : isOrderedValue v = false := by subst hv'; rfl
            rw [checkValue_ordered_false hordB hnotOrdV] at hcvB; cases hcvB
      | false =>
        have hnotOrdV : isOrderedValue v = false := by
          cases hv' : isOrderedValue v with
          | false => rfl
          | true =>
            have : hasOrderedConstraint pos = true :=
              List.any_eq_true.mpr ⟨a, ha, by simp [ht, orderedType_of_checkValue hv' htv]⟩
            rw [hOrd] at this; cases this
        -- Branch 4: string extra facets + string constraint in `pos`
        cases hStrEx : (hasStringFacetExtra pos neg && hasStringConstraint pos) with
        | true =>
          have hwc : widerCandidates K pos neg = stringFacetPlainCandidates K pos neg := by
            simp [widerCandidates, hOne, hBool, hOrd, hStrEx]
          simp only [Bool.and_eq_true] at hStrEx
          obtain ⟨b, hb, hbs⟩ := List.any_eq_true.mp hStrEx.2
          cases htb : atomDatatype b with
          | none => simp [htb] at hbs
          | some tb =>
            have hstrB : isStringDatatype tb = true := by simpa [htb] using hbs
            have hneLitB : b ≠ .datatype literalDatatype := by
              intro he; subst he; simp [atomDatatype] at htb; subst htb
              simp [isStringDatatype, literalDatatype, rdf, xsd] at hstrB
            have hcvB := eval_pos_of_checkValue htb (hpos b hb) hneLitB
            cases hv' : v with
            | plainLiteral s lang =>
              subst hv'
              have hsub : ∀ w ∈ stringFacetPlainCandidates K pos neg, w ∈ widerCandidates K pos neg := by
                intro w hw; rw [hwc]; exact hw
              have hsfAdm : ∀ c ∈ pos ++ neg, match c with
                  | .restriction t' fs => isStringDatatype t' = true → ∀ f ∈ fs, isStringFacetSupported t' f = true
                  | _ => True := by
                intro c hc
                cases c with
                | restriction t' fs =>
                  intro hst'
                  exact widerRestriction_stringFacets_supported (List.all_eq_true.mp hadm _ hc)
                    (by simp [isLexicalDatatype, hst'])
                | _ => trivial
              exact hsub _ (stringFacetPlainCandidates_cover hsfAdm hev
                (Nat.lt_of_le_of_lt (filteredCandidates_bound hsub) hshort))
            | anyURI s =>
              subst hv'
              have h := (valueSpace_anyURI_iff tb s).mp ((checkValue_iff _ _).mp hcvB)
              subst h; simp [isStringDatatype, rdf, xsd] at hstrB
            | _ =>
              subst hv'
              rw [checkValue_lexical_false (by simp [isLexicalDatatype, hstrB]) (by rfl)] at hcvB
              cases hcvB
        | false =>
          -- Branch 5: string extra facets + anyURI constraint in `pos`
          cases hUriEx : (hasStringFacetExtra pos neg && hasURIConstraint pos) with
          | true =>
            have hwc : widerCandidates K pos neg = stringFacetURICandidates K pos neg := by
              simp [widerCandidates, hOne, hBool, hOrd, hStrEx, hUriEx]
            simp only [Bool.and_eq_true] at hUriEx
            obtain ⟨b, hb, hbu⟩ := List.any_eq_true.mp hUriEx.2
            have htb : atomDatatype b = some (xsd "anyURI") := by simpa [beq_iff_eq] using hbu
            have hneLitB : b ≠ .datatype literalDatatype := by
              intro he; subst he; simp [atomDatatype, literalDatatype, xsd] at htb
            have hcvB := eval_pos_of_checkValue htb (hpos b hb) hneLitB
            cases hv' : v with
            | anyURI s =>
              subst hv'
              have hsub : ∀ w ∈ stringFacetURICandidates K pos neg, w ∈ widerCandidates K pos neg := by
                intro w hw; rw [hwc]; exact hw
              have hsfAdm : ∀ c ∈ pos ++ neg, match c with
                  | .restriction t' fs => t' = xsd "anyURI" → ∀ f ∈ fs, isStringFacetSupported t' f = true
                  | _ => True := by
                intro c hc
                cases c with
                | restriction t' fs =>
                  intro hut'
                  exact widerRestriction_stringFacets_supported (List.all_eq_true.mp hadm _ hc)
                    (by simp [isLexicalDatatype, hut'])
                | _ => trivial
              exact hsub _ (stringFacetURICandidates_cover hsfAdm hev
                (Nat.lt_of_le_of_lt (filteredCandidates_bound hsub) hshort))
            | plainLiteral s lang =>
              subst hv'
              rcases valueSpace_plainLiteral_iri ((checkValue_iff _ _).mp hcvB) with
                h | h | h | h | h | h | h | h <;> simp [rdf, xsd] at h
            | _ =>
              subst hv'
              rw [checkValue_lexical_false (by decide : isLexicalDatatype (xsd "anyURI") = true) (by rfl)] at hcvB
              cases hcvB
          | false =>
            -- Branch 6: base-fragment candidates
            have hwc : widerCandidates K pos neg = base_widerCandidates K (baseAtoms pos) (baseAtoms neg) := by
              simp [widerCandidates, hOne, hBool, hOrd, hStrEx, hUriEx]
            have hlex : hasStringFacetExtra pos neg = false ∨ isLexicalValue v = false := by
              cases hex : hasStringFacetExtra pos neg with
              | false => exact .inl rfl
              | true =>
                right
                cases hv' : v with
                | plainLiteral s lang =>
                  have hstrT : isStringDatatype t = true := by
                    rcases valueSpace_plainLiteral_iri ((checkValue_iff _ _).mp (hv' ▸ htv)) with
                      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                  have hhas : hasStringConstraint pos = true :=
                    List.any_eq_true.mpr ⟨a, ha, by simp [ht, hstrT]⟩
                  simp [hex, hhas] at hStrEx
                | anyURI s =>
                  have huriT : t = xsd "anyURI" := (valueSpace_anyURI_iff t s).mp ((checkValue_iff _ _).mp (hv' ▸ htv))
                  have hhas : hasURIConstraint pos = true :=
                    List.any_eq_true.mpr ⟨a, ha, by simp [ht, huriT]⟩
                  simp [hex, hhas] at hUriEx
                | _ => rfl
            have hposScope : baseAtoms pos = pos := by
              apply List.filter_eq_self.mpr
              intro b hb
              cases h : base_isWiderExactAtom b
              · rcases Bool.or_eq_true_iff.mp (hp b hb) with hc | hc
                · have hord : isOrderedExactAtom b = true := by simpa [h] using hc
                  have hpass := hpos b hb
                  rw [eval_orderedAtom_false hord hnotOrdV] at hpass
                  contradiction
                · rcases hlex with hnoex | hnotlex
                  · have hex : hasStringFacetExtra pos neg = true :=
                      List.any_eq_true.mpr ⟨b, List.mem_append_left neg hb, by simp [isStringFacetExtraAtom, hc, h]⟩
                    rw [hnoex] at hex; cases hex
                  · have hpass := hpos b hb
                    rw [eval_lexicalAtom_false hc hnotlex] at hpass
                    contradiction
              · rfl
            have hall : base_widerAtomsAdmissible (pos ++ baseAtoms neg) = true := by
              apply List.all_eq_true.mpr
              intro b hb
              rcases List.mem_append.mp hb with hb | hb
              · exact (List.mem_filter.mp (hposScope ▸ hb)).2
              · exact (List.mem_filter.mp hb).2
            have hpart := (eval_basePartition_iff hn hnotOrdV hlex).mpr hev
            have hasTag (w : Value) (hw : evalWiderPartition pos (baseAtoms neg) w = true) :
                isOrderedValue w = false := by
              cases hw' : isOrderedValue w
              · rfl
              · have hc := eval_pos_of_checkValue ht
                  (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hw).1 a ha) hane
                exact False.elim (by rw [checkValue_ordered_false (orderedType_of_checkValue hw' hc) hnotOrdV] at htv
                                     cases htv)
            have hasLexTag (w : Value) (hw : evalWiderPartition pos (baseAtoms neg) w = true) :
                hasStringFacetExtra pos neg = false ∨ isLexicalValue w = false := by
              rcases hlex with hnoex | hnotlex
              · exact .inl hnoex
              · right
                cases hw' : isLexicalValue w
                · rfl
                · have hc := eval_pos_of_checkValue ht
                    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hw).1 a ha) hane
                  exact False.elim (by rw [checkValue_lexical_false (lexicalType_of_checkValue hw' hc) hnotlex] at htv
                                       cases htv)
            have hle : ((base_widerCandidates K pos (baseAtoms neg)).eraseDups.filter
                (evalWiderPartition pos (baseAtoms neg))).length ≤
                ((widerCandidates K pos neg).eraseDups.filter (evalWiderPartition pos neg)).length := by
              apply (List.filter_sublist.nodup (nodup_eraseDups_list _)).length_le_of_subset
              intro w hw
              obtain ⟨hm, he⟩ := List.mem_filter.mp hw
              refine List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (by rw [hwc, hposScope]; exact List.mem_eraseDups.mp hm), ?_⟩
              exact (eval_basePartition_iff hn (hasTag w he) (hasLexTag w he)).mp he
            rcases base_cover_of_evalWiderPartition (K := K) hall i hpart ⟨a, ha, hane⟩ (by
              intro dt he; rw [he] at hnotOrdV; cases hnotOrdV) with hge | hm
            · omega
            · rw [hwc, hposScope]; exact hm

/-- Below the witness cap the sampler returns every value of a supported cell
that contains a positive, non-universal datatype or enumeration. -/
theorem sampleWiderCell_complete_of_lt {K : Nat} {pos neg : List DataRange}
    (hadm : widerAtomsAdmissible (pos ++ neg) = true)
    (hlt : (sampleWiderCell K pos neg).length < K)
    (hpos : ∃ a ∈ pos, a ≠ .datatype literalDatatype)
    (i : Interpretation datatypeMap) (y : i.Data)
    (hy : dataHolds i y (partitionRange pos neg)) :
    ∃ v ∈ sampleWiderCell K pos neg, i.embedValue v = y := by
  have hspec := sampleWiderCell_eq_spec_of_lt hlt
  rw [hspec] at hlt ⊢
  have hp a ha := List.all_eq_true.mp hadm a (List.mem_append_left neg ha)
  have hn a ha := List.all_eq_true.mp hadm a (List.mem_append_right pos ha)
  have hshort : (((widerCandidates K pos neg).eraseDups).filter
      (evalWiderPartition pos neg)).length < K :=
    takeDistinctFilter_length_eq K (evalWiderPartition pos neg) (widerCandidates K pos neg) hlt
  obtain ⟨a, ha, hne⟩ := hpos
  obtain ⟨v, rfl⟩ := widerEmbedded_of_nonLiteral_atom (hp a ha) hne
    ((dataHolds_partitionRange_iff i y pos neg).mp hy |>.1 a ha)
  have hev := (evalWiderPartition_iff hp hn i v).mpr hy
  refine ⟨v, ?_, rfl⟩
  have hmem := orderedCell_cover hadm i hev ⟨a, ha, hne⟩ hshort
  exact takeDistinctFilter_go_complete_of_lt (evalWiderPartition pos neg) K (widerCandidates K pos neg) []
    (by simpa [takeDistinctFilter] using hlt) v hmem hev

theorem sampleWiderCell_complete_value_of_lt {K : Nat} {pos neg : List DataRange} {v : Value}
    (hadm : widerAtomsAdmissible (pos ++ neg) = true)
    (hlt : (sampleWiderCell K pos neg).length < K)
    (hpos : ∃ a ∈ pos, a ≠ .datatype literalDatatype)
    (hv : evalWiderPartition pos neg v = true) :
    v ∈ sampleWiderCell K pos neg := by
  let i := observationInterpretation
  have hp a ha := List.all_eq_true.mp hadm a (List.mem_append_left neg ha)
  have hn a ha := List.all_eq_true.mp hadm a (List.mem_append_right pos ha)
  have hy := (evalWiderPartition_iff hp hn i v).mp hv
  obtain ⟨w, hw, he⟩ := sampleWiderCell_complete_of_lt hadm hlt hpos i (i.embedValue v) hy
  exact i.embedValue_injective he ▸ hw

#print axioms sampleWiderCell_sound
#print axioms sampleWiderCell_complete_of_lt

end Sabrina.OWL2.SROIQD.Termination.WiderData
