import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataCore.Strings

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.DataRanges
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination

/-! ### 6. Unified wider exact `DataRange` fragment, evaluator, and bounded sampler -/

private def isLenFacet (f : Facet) : Bool :=
  (lenFacetBounds f).isSome

private def isOrderFacet (f : Facet) : Bool :=
  (ratFacetBounds f).isSome

/-- Exact atomic data ranges supported by the wider algebra. -/
def base_isWiderExactAtom : DataRange → Bool
  | .datatype t =>
    t == literalDatatype ||
    t == xsd "boolean" ||
    (numericBase t).isSome ||
    (strTierOfIRI t).isSome ||
    t == xsd "anyURI" ||
    t == rdf "XMLLiteral" ||
    t == xsd "hexBinary" ||
    t == xsd "base64Binary" ||
    t == xsd "dateTime" ||
    t == xsd "dateTimeStamp"
  | .restriction t fs =>
    ((numericBase t).isSome && fs.all isOrderFacet) ||
    ((t == xsd "string" || t == rdf "PlainLiteral" || t == xsd "anyURI" ||
      t == xsd "hexBinary" || t == xsd "base64Binary") &&
      fs.all isLenFacet)
  | .oneOf ls =>
    ls.all fun l => (decodeLiteral l).isSome
  | _ => false

def atomUsesStrSubtype : DataRange → Bool
  | .datatype t =>
    t == xsd "language" || t == xsd "NCName" || t == xsd "Name" || t == xsd "NMTOKEN" ||
    t == xsd "token" || t == xsd "normalizedString"
  | _ => false

/-- Each input atom must be in the wider exact datatype algebra. -/
def base_widerAtomsAdmissible (atoms : List DataRange) : Bool :=
  atoms.all base_isWiderExactAtom

/-- Total atomic evaluator for all wider exact atoms. -/
def evalWiderAtom : DataRange → Value → Bool
  | .datatype t, v =>
    if t == literalDatatype then true else checkValue t v
  | .restriction t fs, v =>
    checkValue t v &&
    fs.all fun f =>
      match decodeLiteral f.bound with
      | some b => checkFacet t f.name b v
      | none => false
  | .oneOf ls, v =>
    match decodeLiteralsList ls with
    | some vs => vs.contains v
    | none => false
  | _, _ => false

def evalWiderDataRange : DataRange → Value → Bool
  | .complement r, v => !evalWiderDataRange r v
  | .intersection a b, v => evalWiderDataRange a v && evalWiderDataRange b v
  | .union a b, v => evalWiderDataRange a v || evalWiderDataRange b v
  | a, v => evalWiderAtom a v

def evalWiderPartition (pos neg : List DataRange) (v : Value) : Bool :=
  pos.all (evalWiderAtom · v) && neg.all (fun a => !evalWiderAtom a v)

theorem base_widerDatatype_supported {t : IRI} (h : base_isWiderExactAtom (.datatype t) = true)
    (hne : t ≠ literalDatatype) : supportedDatatype t = true := by
  simp only [base_isWiderExactAtom, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((((rfl | rfl) | hnum) | hstr) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact (hne rfl).elim
  · decide
  · obtain ⟨⟨k, b⟩, hb⟩ := Option.isSome_iff_exists.mp hnum; exact numericBase_supported hb
  · obtain ⟨tier, ht⟩ := Option.isSome_iff_exists.mp hstr; exact strTierOfIRI_supported ht
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

theorem base_widerRestriction_supported {t : IRI} {fs : List Facet}
    (h : base_isWiderExactAtom (.restriction t fs) = true) :
    supportedDatatype t = true ∧ ∀ f ∈ fs, (decodeLiteral f.bound).isSome = true := by
  simp only [base_isWiderExactAtom, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨hnum, hfs⟩ | ⟨ht, hfs⟩
  · obtain ⟨⟨k, b⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
    refine ⟨numericBase_supported hb, fun f hf => ?_⟩
    have hof := hfs f hf
    unfold isOrderFacet ratFacetBounds at hof
    cases orderFacet f.name <;> cases hdec : decodeLiteral f.bound <;> simp [hdec] at hof ⊢
  · refine ⟨?_, fun f hf => ?_⟩
    · rcases ht with (((rfl | rfl) | rfl) | rfl) | rfl <;> decide
    · have hlf := hfs f hf
      unfold isLenFacet lenFacetBounds at hlf
      cases lengthFacet f.name <;> cases hdec : decodeLiteral f.bound <;> simp [hdec] at hlf ⊢

theorem base_evalWiderAtom_iff {a : DataRange} (ha : base_isWiderExactAtom a = true)
    (i : Interpretation datatypeMap) (v : Value) :
    evalWiderAtom a v = true ↔ dataHolds i (i.embedValue v) a := by
  cases a with
  | datatype t =>
    simp only [evalWiderAtom]
    by_cases hlit : t = literalDatatype
    · subst hlit; simp [dataHolds, i.literalDatatypeExt]
    · have hsup : datatypeMap.builtin t := base_widerDatatype_supported ha hlit
      rw [beq_false_of_ne hlit]
      change checkValue t v = true ↔ i.datatypes t (i.embedValue v)
      rw [checkValue_iff, i.datatypeAgreement t hsup (i.embedValue v)]
      exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨w, hw, he⟩ => i.embedValue_injective he ▸ hw⟩
  | restriction t fs =>
    have ⟨hsup, hbounds⟩ := base_widerRestriction_supported ha
    simp only [evalWiderAtom, Bool.and_eq_true, List.all_eq_true, dataHolds]
    refine and_congr ?_ ?_
    · rw [checkValue_iff, i.datatypeAgreement t hsup (i.embedValue v)]
      exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨w, hw, he⟩ => i.embedValue_injective he ▸ hw⟩
    · refine forall_congr' fun f => imp_congr_right fun hf => ?_
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hbounds f hf)
      simp only [hb]
      exact (facetHolds_iff_check i t f b v hb).symm
  | oneOf ls =>
    simp only [base_isWiderExactAtom] at ha
    obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp (decodeLiteralsList_isSome ha)
    rw [decodeLiteralsList_iff hvs i (i.embedValue v)]
    simp only [evalWiderAtom, hvs, List.contains_iff_mem]
    exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨w, hw, he⟩ => i.embedValue_injective he ▸ hw⟩
  | complement _ | intersection _ _ | union _ _ => cases ha

theorem evalWiderDataRange_of_atoms {dm : DatatypeMap} (i : Interpretation dm)
    (y : i.Data) (v : Value) (d : DataRange)
    (h : ∀ a ∈ atomsOfDataRange d, evalWiderAtom a v = true ↔ dataHolds i y a) :
    evalWiderDataRange d v = true ↔ dataHolds i y d := by
  induction d with
  | complement r ih =>
    simpa only [evalWiderDataRange, Bool.not_eq_true', Bool.eq_false_iff, dataHolds] using
      not_congr (ih h)
  | intersection a b iha ihb =>
    exact (Bool.and_eq_true_iff).trans (and_congr
      (iha fun r hr => h r (List.mem_eraseDups.mpr (List.mem_append_left _ hr)))
      (ihb fun r hr => h r (List.mem_eraseDups.mpr (List.mem_append_right _ hr))))
  | union a b iha ihb =>
    exact (Bool.or_eq_true_iff).trans (or_congr
      (iha fun r hr => h r (List.mem_eraseDups.mpr (List.mem_append_left _ hr)))
      (ihb fun r hr => h r (List.mem_eraseDups.mpr (List.mem_append_right _ hr))))
  | datatype _ | restriction _ _ | oneOf _ =>
    exact h _ (List.mem_singleton_self _)

/-! ### 7. Candidate generation for the original wider strata -/

private def negRatBoundsForStratum (stratum : NumericKind) : DataRange → List RatBounds
  | .oneOf ls =>
    ((decodeLiteralsList ls).getD []).filterMap fun
      | .number q => some { lower := some ⟨q, true⟩, upper := some ⟨q, true⟩ }
      | _ => none
  | a =>
    match extractNumAtom a with
    | some (k, b) =>
      match stratum, k with
      | .int, _ => [b]
      | .dec, .dec => [b]
      | .dec, .rat => [b]
      | .rat, .rat => [b]
      | _, _ => []
    | none => []

def vennNumRatBounds (stratum : NumericKind) (pos neg : List DataRange) : List RatBounds :=
  let posBounds := pos.filterMap fun a => (extractNumAtom a).map Prod.snd
  let base : RatBounds := posBounds.foldr RatBounds.intersect {}
  let negBounds := neg.flatMap (negRatBoundsForStratum stratum)
  foldSubtractRatBounds [base] negBounds

def vennIrrationalBounds (pos neg : List DataRange) : List RatBounds :=
  let lower := (pos.filterMap extractIrrationalBounds).foldr RatBounds.intersect {}
  foldSubtractRatBounds [lower] (neg.filterMap extractIrrationalBounds)

def vennNumIntBounds (pos neg : List DataRange) : List IntegerBounds :=
  let posBounds := pos.filterMap fun a => (extractNumAtom a).map fun (_, b) => b.toIntBounds
  let base : IntegerBounds := posBounds.foldr IntegerBounds.intersect {}
  let negBounds := neg.flatMap fun
    | .oneOf ls =>
      ((decodeLiteralsList ls).getD []).filterMap fun
        | .number q => if q.den == 1 then some { lower := some q.num, upper := some q.num } else none
        | _ => none
    | a =>
      match extractNumAtom a with
      | some (_, b) => [b.toIntBounds]
      | none => []
  foldSubtractBounds [base] negBounds

def extractLenOf (sort : IRI) : DataRange → Option NatBounds
  | .datatype t => if t == sort then some {} else none
  | .restriction t fs => if t == sort then foldLenFacetBounds {} fs else none
  | _ => none

def extractStrOrPlainLen : DataRange → Option NatBounds
  | .datatype t =>
    if t == xsd "string" || t == rdf "PlainLiteral" then some {} else none
  | .restriction t fs =>
    if t == xsd "string" || t == rdf "PlainLiteral" then foldLenFacetBounds {} fs else none
  | _ => none

def vennLenBounds (ext : DataRange → Option NatBounds) (pos neg : List DataRange) :
    List NatBounds :=
  let posB := pos.filterMap ext
  let base : NatBounds := posB.foldr NatBounds.intersect {}
  let negB := neg.filterMap ext
  foldSubtractNatBounds [base] negB

private def sampleWordBounds {α} (alphabet : BoundedWords.Alphabet α) (filler : α)
    (count : Nat) (bs : List NatBounds) : List (List α) :=
  bs.flatMap fun b =>
    match b.upper with
    | none => (List.range count).map fun k => List.replicate (b.lower + k) filler
    | some hi =>
      if hi < b.lower then [] else alphabet.sample count b.lower hi

private def sampleLenStringsForBounds (count : Nat) (bs : List NatBounds) : List String :=
  (sampleWordBounds BoundedWords.scalars 'a' count bs).map String.ofList

private def sampleLenBytesForBounds (count : Nat) (bs : List NatBounds) : List (List UInt8) :=
  sampleWordBounds BoundedWords.bytes 0 count bs

def matchesSubtypes (pos neg : List DataRange) (s : String) : Bool :=
  ((pos.filter atomUsesStrSubtype).all fun a => evalWiderAtom a (Value.string s)) &&
    ((neg.filter atomUsesStrSubtype).all fun a => !evalWiderAtom a (Value.string s))

def sampleSubtypeLengths (count : Nat) (bounds : List NatBounds)
    (accept : String → Bool) : List String :=
  bounds.flatMap fun b =>
    match b.upper with
    | none => stringCharacterProfiles.flatMap fun c =>
        (List.range count).map fun k => stratumWitness c (b.lower + k)
    | some hi => (List.range' b.lower (hi + 1 - b.lower)).flatMap (fun n => StringLengthCells.sample count n accept)

def quickSubtypeCandidates (K : Nat) (pos neg : List DataRange) (bounds : List NatBounds) :
    List Value :=
  let accept := matchesSubtypes pos neg
  let count := K + (allOneOfValues neg).length
  let samples := bounds.flatMap fun b =>
    ([b.lower, max 2 b.lower, max 3 b.lower].filter fun n =>
      b.upper.isNone || n ≤ b.upper.getD n).flatMap fun n =>
      StringLengthCells.sampleShortlist count n accept
  ((samples.map Value.string).filter (evalWiderPartition pos neg)).eraseDups

def noNumericPosAtom (pos : List DataRange) : Bool :=
  !pos.any fun a => match a with
    | .datatype t | .restriction t _ => (numericBase t).isSome
    | _ => false

def base_widerCandidates (K : Nat) (pos neg : List DataRange) : List Value :=
  let noNum := noNumericPosAtom pos
  let M := if noNum then K + (allOneOfValues neg).length else 0
  let bools := [Value.boolean false, Value.boolean true]
  let oneOfs := allOneOfValues pos ++ (if noNum then allOneOfValues neg else [])
  let ints := (sampleIntSet K (vennNumIntBounds pos neg)).map Value.integer
  let decs := (sampleProperDecSet K (vennNumRatBounds .dec pos neg)).map Value.number
  let rats := (sampleNonDecRatSet K (vennNumRatBounds .rat pos neg)).map Value.number
  let strLenBs := if noNum then vennLenBounds extractStrOrPlainLen pos neg else []
  let strLens := if noNum then (sampleLenStringsForBounds M strLenBs).map Value.string else []
  let strTiers :=
    if noNum then
      let accept := matchesSubtypes pos neg
      if (pos ++ neg).any atomUsesStrSubtype &&
          stringCharacterProfiles.any (fun c => accept (stratumWitness c 0)) then
        let quick := quickSubtypeCandidates K pos neg strLenBs
        if K ≤ quick.length then quick
        else (sampleSubtypeLengths M strLenBs accept).map Value.string
      else []
    else []
  let plainLenBs := if noNum then vennLenBounds (extractLenOf (rdf "PlainLiteral")) pos neg else []
  let plainLangs := if noNum then plainLenBs.flatMap fun b =>
    (List.range M).map fun k =>
      Value.plainLiteral (String.ofList (List.replicate b.lower 'a'))
        (String.ofList (List.replicate (k + 1) 'e')) else []
  let uriLenBs := if noNum then vennLenBounds (extractLenOf (xsd "anyURI")) pos neg else []
  let uris := if noNum then (sampleLenStringsForBounds M uriLenBs).map Value.anyURI else []
  let xmls := if noNum then (List.range M).map fun k => Value.xmlLiteral (String.ofList (List.replicate k 'a')) else []
  let hexLenBs := if noNum then vennLenBounds (extractLenOf (xsd "hexBinary")) pos neg else []
  let hexs := if noNum then (sampleLenBytesForBounds M hexLenBs).map Value.hexBinary else []
  let b64LenBs := if noNum then vennLenBounds (extractLenOf (xsd "base64Binary")) pos neg else []
  let b64s := if noNum then (sampleLenBytesForBounds M b64LenBs).map Value.base64Binary else []
  let dtsZ := if noNum then (List.range M).map fun k => Value.dateTime ⟨Rat.ofInt (Int.ofNat k), some 0⟩ else []
  let dtsL := if noNum then (List.range M).map fun k => Value.dateTime ⟨Rat.ofInt (Int.ofNat k), none⟩ else []
  let irrationals := (sampleProperDecSet K (vennIrrationalBounds pos neg)).map Value.irrational
  irrationals ++ (bools ++ oneOfs ++ ints ++ decs ++ rats ++ strLens ++ strTiers ++ plainLangs ++
    uris ++ xmls ++ hexs ++ b64s ++ dtsZ ++ dtsL)

/-! ### 8. Coverage of the original candidate families -/

theorem w_mem_allOneOfValues_of_mem {xs : List DataRange} {a : DataRange} {v : Value}
    (ha : a ∈ xs) (hv : v ∈ oneOfValuesOfAtom a) : v ∈ allOneOfValues xs :=
  List.mem_flatMap.mpr ⟨a, ha, hv⟩

private theorem w_nodup_map_range {α : Type} (n : Nat) (f : Nat → α)
    (hinj : ∀ {k₁ k₂}, k₁ < n → k₂ < n → f k₁ = f k₂ → k₁ = k₂) :
    ((List.range n).map f).Nodup := by
  have aux : ∀ (l : List Nat), l.Nodup → (∀ k ∈ l, k < n) → (l.map f).Nodup := by
    intro l hnd hlt
    induction l with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      obtain ⟨hna, hnda⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, ih hnda fun k hk => hlt k (List.mem_cons_of_mem _ hk)⟩
      intro hm
      obtain ⟨b, hb, hfab⟩ := List.mem_map.mp hm
      have heq := hinj (hlt b (List.mem_cons_of_mem _ hb)) (hlt a (List.mem_cons_self ..)) hfab
      exact hna (heq ▸ hb)
  exact aux (List.range n) List.nodup_range fun k hk => List.mem_range.mp hk

theorem w_nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ {x y}, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    obtain ⟨hna, hnda⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hnda⟩
    intro hm
    obtain ⟨b, hb, hfab⟩ := List.mem_map.mp hm
    exact hna (hinj hfab ▸ hb)

theorem w_filter_length_le_of_sub_eraseDups {α : Type} [BEq α] [LawfulBEq α]
    (xs ys : List α) (p : α → Bool) (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    (xs.filter p).length ≤ (ys.eraseDups.filter p).length := by
  classical
  exact StringLengthCells.length_le_of_nodup_subset (List.filter_sublist.nodup hnd) fun x hx => by
    obtain ⟨hxm, hxp⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (hsub x hxm), hxp⟩

theorem w_filter_pred_length_ge_of_avoid {α : Type} [DecidableEq α]
    (xs bad : List α) (p : α → Bool) (hnd : xs.Nodup)
    (hp : ∀ x ∈ xs, x ∉ bad → p x = true) :
    xs.length ≤ (xs.filter p).length + bad.length := by
  have hbad : (xs.filter fun x => !p x).length ≤ bad.length :=
    StringLengthCells.length_le_of_nodup_subset (List.filter_sublist.nodup hnd) fun x hx => by
      obtain ⟨hxm, hnp⟩ := List.mem_filter.mp hx
      by_cases hb : x ∈ bad
      · exact hb
      · rw [hp x hxm hb] at hnp; cases hnp
  have hsum : ∀ l : List α, (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      cases hpa : p a <;> simp [hpa] <;> omega
  have := hsum xs
  omega

theorem w_bounded_family_ge_K {pos neg : List DataRange} (K : Nat)
    (mkVal : Nat → Value)
    (hinj : ∀ {k₁ k₂}, k₁ < K + (allOneOfValues neg).length →
      k₂ < K + (allOneOfValues neg).length → mkVal k₁ = mkVal k₂ → k₁ = k₂)
    (hsub : ∀ x ∈ (List.range (K + (allOneOfValues neg).length)).map mkVal,
      x ∈ base_widerCandidates K pos neg)
    (heval : ∀ k < K + (allOneOfValues neg).length,
      mkVal k ∉ allOneOfValues neg → evalWiderPartition pos neg (mkVal k) = true) :
    K ≤ ((base_widerCandidates K pos neg).eraseDups.filter (evalWiderPartition pos neg)).length := by
  let M := K + (allOneOfValues neg).length
  let xs := (List.range M).map mkVal
  have hnd : xs.Nodup := w_nodup_map_range M mkVal hinj
  have h1 := w_filter_pred_length_ge_of_avoid xs (allOneOfValues neg) (evalWiderPartition pos neg)
    hnd fun x hx hnb => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact heval k (List.mem_range.mp hk) hnb
  have h2 := w_filter_length_le_of_sub_eraseDups xs (base_widerCandidates K pos neg)
    (evalWiderPartition pos neg) hnd hsub
  have hlen : xs.length = M := by simp [xs]
  omega

theorem evalWiderAtom_oneOf_mem {ls : List Literal} {v : Value}
    (h : evalWiderAtom (.oneOf ls) v = true) : v ∈ oneOfValuesOfAtom (.oneOf ls) := by
  simp only [evalWiderAtom, oneOfValuesOfAtom] at h ⊢
  cases hd : decodeLiteralsList ls with
  | none => simp [hd] at h
  | some vs =>
    simp only [hd, List.contains_iff_mem] at h
    simpa [hd] using h

theorem evalWiderAtom_oneOf_not_mem {ls : List Literal} {v : Value}
    (h : v ∉ oneOfValuesOfAtom (.oneOf ls)) : evalWiderAtom (.oneOf ls) v = false := by
  cases he : evalWiderAtom (.oneOf ls) v
  · rfl
  · exact (h (evalWiderAtom_oneOf_mem he)).elim

theorem checkValue_numericBase_false {t : IRI} {k : NumericKind} {b : RatBounds}
    (hb : numericBase t = some (k, b)) {v : Value} (h : ∀ q, v ≠ .number q)
    (hnot : ∀ q, v ≠ .irrational q := by intro q he; cases he) :
    checkValue t v = false := by
  cases hc : checkValue t v
  · rfl
  · obtain ⟨q, _, _, hq⟩ := (valueSpace_numericBase_iff hb v hnot).mp ((checkValue_iff _ _).mp hc)
    exact (h q hq).elim

theorem checkValue_strTier_false {t : IRI} {tier : StrTier}
    (ht : strTierOfIRI t = some tier) {v : Value} (h : ∀ s l, v ≠ .plainLiteral s l) :
    checkValue t v = false := by
  cases hc : checkValue t v
  · rfl
  · obtain ⟨s, l, _, hq⟩ := (valueSpace_strTier_iff ht v).mp ((checkValue_iff _ _).mp hc)
    exact (h s l hq).elim

theorem evalWiderAtom_extractNumAtom_iff {a : DataRange} {k : NumericKind} {b : RatBounds}
    (ha : base_isWiderExactAtom a = true) (hex : extractNumAtom a = some (k, b))
    (i : Interpretation datatypeMap) (v : Value)
    (hnot : ∀ q, v ≠ .irrational q := by intro q h; cases h) :
    evalWiderAtom a v = true ↔ ∃ q, v = .number q ∧ k.holds q ∧ b.contains q := by
  rw [base_evalWiderAtom_iff ha i v]
  exact extractNumAtom_iff hex i v hnot

theorem evalWiderAtom_nonNum_number_false {a : DataRange}
    (ha : base_isWiderExactAtom a = true) (hnoLit : a ≠ .datatype literalDatatype)
    (hnoOneOf : ∀ ls, a ≠ .oneOf ls) (hnoNum : extractNumAtom a = none)
    (q : Rat) : evalWiderAtom a (.number q) = false := by
  cases a with
  | datatype t =>
    simp only [base_isWiderExactAtom, Bool.or_eq_true, beq_iff_eq] at ha
    have hne : t ≠ literalDatatype := fun h => hnoLit (congrArg DataRange.datatype h)
    simp only [evalWiderAtom, beq_false_of_ne hne]
    rcases ha with (((((((((rfl | rfl) | hnum) | hstr) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact (hne rfl).elim
    · rfl
    · obtain ⟨⟨k, b⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
      simp [extractNumAtom, hb] at hnoNum
    · obtain ⟨tier, ht⟩ := Option.isSome_iff_exists.mp hstr
      exact checkValue_strTier_false ht (fun _ _ h => by cases h)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  | restriction t fs =>
    simp only [base_isWiderExactAtom, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ha
    rcases ha with ⟨hnum, hfs⟩ | ⟨ht, _⟩
    · obtain ⟨⟨k, b⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
      have hfold : (foldRatFacetBounds b fs).isSome = true := by
        have aux : ∀ (acc : RatBounds) (l : List Facet),
            (∀ f ∈ l, isOrderFacet f = true) → (foldRatFacetBounds acc l).isSome = true := by
          intro acc l hl
          induction l generalizing acc with
          | nil => rfl
          | cons f rest ih =>
            obtain ⟨fb, hfb⟩ := Option.isSome_iff_exists.mp (hl f (List.mem_cons_self ..))
            simp only [foldRatFacetBounds, hfb]
            exact ih _ fun f' hf' => hl f' (List.mem_cons_of_mem _ hf')
        exact aux b fs hfs
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hfold
      simp [extractNumAtom, hb, hb'] at hnoNum
    · simp only [evalWiderAtom, Bool.and_eq_false_iff]
      left
      rcases ht with (((rfl | rfl) | rfl) | rfl) | rfl <;> rfl
  | oneOf ls => exact (hnoOneOf ls rfl).elim
  | _ => cases ha

theorem evalWiderAtom_float_or_double_false {a : DataRange}
    (ha : base_isWiderExactAtom a = true) (hnoLit : a ≠ .datatype literalDatatype)
    (hnoOneOf : ∀ ls, a ≠ .oneOf ls) (v : Value)
    (hfd : (∃ f, v = .float f) ∨ (∃ d, v = .double d)) :
    evalWiderAtom a v = false := by
  have hnotNum : ∀ q, v ≠ .number q := fun q h => by rcases hfd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h
  have hnotPL : ∀ s l, v ≠ .plainLiteral s l := fun s l h => by rcases hfd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h
  cases a with
  | datatype t =>
    simp only [base_isWiderExactAtom, Bool.or_eq_true, beq_iff_eq] at ha
    have hne : t ≠ literalDatatype := fun h => hnoLit (congrArg DataRange.datatype h)
    simp only [evalWiderAtom, beq_false_of_ne hne]
    rcases ha with (((((((((rfl | rfl) | hnum) | hstr) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact (hne rfl).elim
    · rcases hfd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
      exact checkValue_numericBase_false hb hnotNum (fun _ hi => by
        rw [hi] at hfd
        rcases hfd with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
    · obtain ⟨_, ht⟩ := Option.isSome_iff_exists.mp hstr
      exact checkValue_strTier_false ht hnotPL
    · rcases hfd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · rcases hfd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · rcases hfd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · rcases hfd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · rcases hfd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · rcases hfd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  | restriction t fs =>
    simp only [base_isWiderExactAtom, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
    simp only [evalWiderAtom, Bool.and_eq_false_iff]; left
    rcases ha with ⟨hnum, _⟩ | ⟨ht, _⟩
    · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
      exact checkValue_numericBase_false hb hnotNum (fun _ hi => by
        rw [hi] at hfd
        rcases hfd with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
    · rcases hfd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases ht with (((rfl | rfl) | rfl) | rfl) | rfl <;> rfl
  | oneOf ls => exact (hnoOneOf ls rfl).elim
  | _ => cases ha

theorem foldr_intersect_int_iff (bs : List IntegerBounds) (z : Int) :
    (bs.foldr IntegerBounds.intersect {}).contains z ↔ ∀ b ∈ bs, b.contains z := by
  induction bs with
  | nil => simp [IntegerBounds.contains]
  | cons b rest ih =>
    simp only [List.foldr_cons, IntegerBounds.contains_intersect, ih, List.forall_mem_cons]

theorem foldr_intersect_rat_iff (bs : List RatBounds) (q : Rat) :
    (bs.foldr RatBounds.intersect {}).contains q ↔ ∀ b ∈ bs, b.contains q := by
  induction bs with
  | nil => simp [RatBounds.contains]
  | cons b rest ih =>
    simp only [List.foldr_cons, RatBounds.contains_intersect, ih, List.forall_mem_cons]

theorem foldr_intersect_nat_iff (bs : List NatBounds) (n : Nat) :
    (bs.foldr NatBounds.intersect {}).contains n ↔ ∀ b ∈ bs, b.contains n := by
  induction bs with
  | nil => simp [NatBounds.contains]
  | cons b rest ih =>
    simp only [List.foldr_cons, NatBounds.contains_intersect, ih, List.forall_mem_cons]

theorem decimalValue_ofInt (z : Int) : DecimalValue (Rat.ofInt z) :=
  ⟨z, 0, by apply Rat.ext <;> simp [Rat.ofInt, Rat.num_mkRat, Rat.den_mkRat]⟩

theorem evalWiderAtom_neg_int_iff {a : DataRange}
    (ha : base_isWiderExactAtom a = true) (hnoLit : a ≠ .datatype literalDatatype)
    (i : Interpretation datatypeMap) (z : Int) :
    evalWiderAtom a (.integer z) = false ↔
      ∀ b ∈ (match a with
        | .oneOf ls =>
          ((decodeLiteralsList ls).getD []).filterMap fun
            | Value.number q =>
              if q.den == 1 then some ({ lower := some q.num, upper := some q.num } : IntegerBounds)
              else none
            | _ => none
        | a => match extractNumAtom a with | some (_, b) => [b.toIntBounds] | none => []),
        ¬ b.contains z := by
  cases a with
  | oneOf ls =>
    simp only [base_isWiderExactAtom] at ha
    obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp (decodeLiteralsList_isSome ha)
    simp only [evalWiderAtom, hvs, Option.getD_some, Bool.eq_false_iff, ne_eq,
      List.contains_iff_mem, List.mem_filterMap]
    constructor
    · intro hnot b ⟨v, hv, hvb⟩
      cases v with
      | number q =>
        dsimp only at hvb
        split at hvb
        · rename_i hden
          cases hvb
          intro hcon
          have hze : q.num = z := by
            simp only [IntegerBounds.contains, Option.elim_some] at hcon; omega
          have hqe : q = Rat.ofInt z := by
            apply Rat.ext
            · simp [hze]
            · simp [beq_iff_eq.mp hden]
          have hveq : Value.number q = Value.integer z := by
            simp [Value.integer, hqe]
          exact hnot (hveq ▸ hv)
        · cases hvb
      | _ => cases hvb
    · intro hall hmem
      have hb : ({ lower := some z, upper := some z } : IntegerBounds).contains z := by
        simp [IntegerBounds.contains]
      exact hall _ ⟨.integer z, hmem, by simp⟩ hb
  | datatype t =>
    dsimp only
    cases hex : extractNumAtom (.datatype t) with
    | none =>
      simp [evalWiderAtom_nonNum_number_false ha hnoLit (fun _ h => by cases h) hex (Rat.ofInt z)]
    | some kb =>
      rcases kb with ⟨k, b⟩
      simp only [List.mem_singleton, forall_eq, Bool.eq_false_iff, ne_eq]
      rw [evalWiderAtom_extractNumAtom_iff ha hex i (.integer z), b.toIntBounds_iff z]
      have hk : k.holds (Rat.ofInt z) := by
        cases k <;> simp [NumericKind.holds]
        exact decimalValue_ofInt z
      constructor
      · intro h hcon; exact h ⟨Rat.ofInt z, rfl, hk, hcon⟩
      · rintro h ⟨q, hq, _, hcon⟩
        have hqe := Value.number.inj hq
        rw [← hqe] at hcon; exact h hcon
  | restriction t fs =>
    dsimp only
    cases hex : extractNumAtom (.restriction t fs) with
    | none =>
      simp [evalWiderAtom_nonNum_number_false ha hnoLit (fun _ h => by cases h) hex (Rat.ofInt z)]
    | some kb =>
      rcases kb with ⟨k, b⟩
      simp only [List.mem_singleton, forall_eq, Bool.eq_false_iff, ne_eq]
      rw [evalWiderAtom_extractNumAtom_iff ha hex i (.integer z), b.toIntBounds_iff z]
      have hk : k.holds (Rat.ofInt z) := by
        cases k <;> simp [NumericKind.holds]
        exact decimalValue_ofInt z
      constructor
      · intro h hcon; exact h ⟨Rat.ofInt z, rfl, hk, hcon⟩
      · rintro h ⟨q, hq, _, hcon⟩
        have hqe := Value.number.inj hq
        rw [← hqe] at hcon; exact h hcon
  | _ => cases ha

theorem evalWiderAtom_neg_rat_iff {a : DataRange} {stratum : NumericKind}
    (ha : base_isWiderExactAtom a = true) (hnoLit : a ≠ .datatype literalDatatype)
    (i : Interpretation datatypeMap) {q : Rat}
    (hstratum : (stratum = .dec ∧ DecimalValue q ∧ q.den ≠ 1) ∨
      (stratum = .rat ∧ ¬ DecimalValue q)) :
    evalWiderAtom a (.number q) = false ↔
      ∀ b ∈ negRatBoundsForStratum stratum a, ¬ b.contains q := by
  have hnonOneOf (hno : ∀ ls, a ≠ .oneOf ls) :
      evalWiderAtom a (.number q) = false ↔
        ∀ b ∈ (match extractNumAtom a with
          | some (k, b) =>
            match stratum, k with
            | .int, _ => [b]
            | .dec, .dec => [b]
            | .dec, .rat => [b]
            | .rat, .rat => [b]
            | _, _ => []
          | none => []), ¬ b.contains q := by
    cases hex : extractNumAtom a with
    | none =>
      simp [evalWiderAtom_nonNum_number_false ha hnoLit hno hex q]
    | some kb =>
      rcases kb with ⟨k, b⟩
      rw [Bool.eq_false_iff]
      change ¬ evalWiderAtom a (.number q) = true ↔ _
      rw [evalWiderAtom_extractNumAtom_iff ha hex i (.number q)]
      rcases hstratum with ⟨rfl, hdec, hden⟩ | ⟨rfl, hndec⟩
      · cases k
        · simp [NumericKind.holds, hden]
        · simp [NumericKind.holds, hdec]
        · simp [NumericKind.holds]
      · cases k
        · have hden : q.den ≠ 1 := fun h1 => hndec ⟨q.num, 0, by
            apply Rat.ext <;> simp [Rat.num_mkRat, Rat.den_mkRat, h1]⟩
          simp [NumericKind.holds, hden]
        · simp [NumericKind.holds, hndec]
        · simp [NumericKind.holds]
  cases a with
  | oneOf ls =>
    simp only [base_isWiderExactAtom] at ha
    obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp (decodeLiteralsList_isSome ha)
    simp only [evalWiderAtom, hvs, negRatBoundsForStratum, Option.getD_some,
      Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_filterMap]
    constructor
    · intro hnot b ⟨v, hv, hvb⟩
      cases v with
      | number q' =>
        cases hvb
        intro hcon
        simp only [RatBounds.contains, Option.elim_some, RatEndpoint.holdsLower,
          RatEndpoint.holdsUpper, ↓reduceIte] at hcon
        have hqe : q' = q := Rat.le_antisymm hcon.1 hcon.2
        exact hnot (hqe ▸ hv)
      | _ => cases hvb
    · intro hall hmem
      have hb : ({ lower := some ⟨q, true⟩, upper := some ⟨q, true⟩ } : RatBounds).contains q := by
        simp [RatBounds.contains, RatEndpoint.holdsLower, RatEndpoint.holdsUpper]
      exact hall _ ⟨.number q, hmem, rfl⟩ hb
  | datatype t => exact hnonOneOf (fun _ h => by cases h)
  | restriction t fs => exact hnonOneOf (fun _ h => by cases h)
  | _ => cases ha

/-! Length-facet evaluation & completeness helpers -/

private theorem foldLenFacetBounds_holds_iff {fs : List Facet} {acc b : NatBounds}
    (hfold : foldLenFacetBounds acc fs = some b) {n : Nat} :
    (acc.contains n ∧ ∀ f ∈ fs,
      ∃ q : Rat, decodeLiteral f.bound = some (.number q) ∧ q.den = 1 ∧ 0 ≤ q.num ∧
        ∃ lf, lengthFacet f.name = some lf ∧ lf.holdsNat q.num.toNat n) ↔ b.contains n := by
  induction fs generalizing acc with
  | nil =>
    cases hfold; simp
  | cons f rest ih =>
    simp only [foldLenFacetBounds] at hfold
    cases hfb : lenFacetBounds f with
    | none => simp [hfb] at hfold
    | some fb =>
      simp only [hfb] at hfold
      rw [← ih hfold, NatBounds.contains_intersect, List.forall_mem_cons,
        lenFacetBounds_holdsNat_iff hfb]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

private theorem lenFacetBounds_isSome_spec {f : Facet} (h : isLenFacet f = true) :
    ∃ q : Rat, decodeLiteral f.bound = some (.number q) ∧ q.den = 1 ∧ 0 ≤ q.num ∧
      (lengthFacet f.name).isSome = true := by
  unfold isLenFacet lenFacetBounds at h
  cases hl : lengthFacet f.name with
  | none => simp [hl] at h
  | some lf =>
    cases hb : decodeLiteral f.bound with
    | none => simp [hl, hb] at h
    | some v =>
      cases v <;> simp only [hl, hb] at h
      case number q =>
        cases lf <;> simp only at h <;> split at h <;> try contradiction
        all_goals
          rename_i hq
          exact ⟨q, rfl, hq.1, hq.2, rfl⟩
      all_goals cases lf <;> contradiction

theorem evalWiderAtom_lenRestriction_iff {t : IRI} {fs : List Facet} {b : NatBounds}
    (ha : base_isWiderExactAtom (.restriction t fs) = true)
    (hfsAll : ∀ f ∈ fs, isLenFacet f = true)
    (hfold : foldLenFacetBounds {} fs = some b)
    (i : Interpretation datatypeMap) (v : Value) (n : Nat)
    (hvalLen : valueSpace t v →
      ∀ f ∈ fs, ∀ q : Rat, q.den = 1 → 0 ≤ q.num →
        (facetSpace t f.name (.number q) v ↔
          ∃ lf, lengthFacet f.name = some lf ∧ lf.holdsNat q.num.toNat n)) :
    evalWiderAtom (.restriction t fs) v = true ↔ valueSpace t v ∧ b.contains n := by
  have ⟨hsup, _⟩ := base_widerRestriction_supported ha
  rw [base_evalWiderAtom_iff ha i v]
  simp only [dataHolds, i.datatypeAgreement t hsup (i.embedValue v)]
  constructor
  · rintro ⟨⟨w, hw, he⟩, hfs⟩
    have hwe : w = v := i.embedValue_injective he
    subst hwe
    refine ⟨hw, (foldLenFacetBounds_holds_iff hfold).mp ⟨⟨Nat.zero_le _, trivial⟩, fun f hf => ?_⟩⟩
    obtain ⟨q, hbd, hq1, hq2, _⟩ := lenFacetBounds_isSome_spec (hfsAll f hf)
    have hfh := (facetHolds_iff_check i t f (.number q) w hbd).mp (hfs f hf)
    have hfs' := (checkFacet_iff t f.name (.number q) w).mp hfh
    obtain ⟨lf, hlf, hh⟩ := (hvalLen hw f hf q hq1 hq2).mp hfs'
    exact ⟨q, hbd, hq1, hq2, lf, hlf, hh⟩
  · rintro ⟨hv, hcon⟩
    have hrest := ((foldLenFacetBounds_holds_iff hfold).mpr hcon).2
    refine ⟨⟨v, hv, rfl⟩, fun f hf => ?_⟩
    obtain ⟨q, hqdec, hq1, hq2, lf, hlf, hh⟩ := hrest f hf
    have hfs' := (hvalLen hv f hf q hq1 hq2).mpr ⟨lf, hlf, hh⟩
    exact (facetHolds_iff_check i t f (.number q) v hqdec).mpr ((checkFacet_iff t f.name (.number q) v).mpr hfs')

theorem foldLenFacetBounds_isSome_of_all {fs : List Facet}
    (h : ∀ f ∈ fs, isLenFacet f = true) : (foldLenFacetBounds {} fs).isSome = true := by
  have aux : ∀ (acc : NatBounds) (l : List Facet),
      (∀ f ∈ l, isLenFacet f = true) → (foldLenFacetBounds acc l).isSome = true := by
    intro acc l hl
    induction l generalizing acc with
    | nil => rfl
    | cons f rest ih =>
      obtain ⟨fb, hfb⟩ := Option.isSome_iff_exists.mp (hl f (List.mem_cons_self ..))
      simp only [foldLenFacetBounds, hfb]
      exact ih _ fun f' hf' => hl f' (List.mem_cons_of_mem _ hf')
  exact aux {} fs h

theorem sampleWordBounds_cover {α} (alphabet : BoundedWords.Alphabet α) (filler : α)
    {K : Nat} {pos neg : List DataRange} {bounds : List NatBounds}
    (wrap : List α → Value) (hwrapInj : ∀ {xs ys}, wrap xs = wrap ys → xs = ys)
    (hsub : ∀ xs ∈ sampleWordBounds alphabet filler (K + (allOneOfValues neg).length) bounds,
      wrap xs ∈ base_widerCandidates K pos neg)
    (heval : ∀ xs, wrap xs ∉ allOneOfValues neg →
      (∃ b ∈ bounds, b.contains xs.length) → evalWiderPartition pos neg (wrap xs) = true)
    {xs : List α} (hxs : ∃ b ∈ bounds, b.contains xs.length) :
    K ≤ ((base_widerCandidates K pos neg).eraseDups.filter (evalWiderPartition pos neg)).length ∨
      wrap xs ∈ base_widerCandidates K pos neg := by
  let count := K + (allOneOfValues neg).length
  obtain ⟨b, hb, hcontains⟩ := hxs
  cases upper : b.upper with
  | none =>
    refine .inl (w_bounded_family_ge_K K
      (fun k => wrap (List.replicate (b.lower + k) filler)) (fun _ _ heq => ?_) ?_ ?_)
    · have eq := congrArg List.length (hwrapInj heq)
      simpa using eq
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
      apply hsub
      exact List.mem_flatMap.mpr ⟨b, hb, by rw [upper]; exact List.mem_map_of_mem hk⟩
    · intro k _ hnot
      exact heval _ hnot ⟨b, hb, by simp [NatBounds.contains, upper]⟩
  | some hi =>
    have hlo : b.lower ≤ xs.length := hcontains.1
    have hhi : xs.length ≤ hi := by simpa [upper] using hcontains.2
    have valid : b.lower ≤ hi := Nat.le_trans hlo hhi
    let n := BoundedWords.sampleLength count b.lower hi
    by_cases enough : count ≤ alphabet.size ^ n
    · have boundsN := BoundedWords.sampleLength_bounds (k := count) valid
      refine .inl (w_bounded_family_ge_K K (fun k => wrap (alphabet.word n k))
        (fun _ _ heq => alphabet.word_injective (by omega) (by omega) (hwrapInj heq)) ?_ ?_)
      · intro v hv
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
        apply hsub
        refine List.mem_flatMap.mpr ⟨b, hb, ?_⟩
        simp only [upper, Nat.not_lt.mpr valid, ite_false]
        exact alphabet.large_mem enough (List.mem_range.mp hk)
      · intro k _ hnot
        exact heval _ hnot ⟨b, hb, by simpa [NatBounds.contains, upper, alphabet.word_length] using boundsN⟩
    · refine .inr (hsub xs (List.mem_flatMap.mpr ⟨b, hb, ?_⟩))
      simp only [upper, Nat.not_lt.mpr valid, ite_false]
      exact alphabet.small_mem enough hlo hhi

theorem sampleLenStrings_cover {K : Nat} {pos neg : List DataRange} {bounds : List NatBounds}
    (wrap : String → Value) (hwrapInj : ∀ {s₁ s₂}, wrap s₁ = wrap s₂ → s₁ = s₂)
    (hsub : ∀ s ∈ sampleLenStringsForBounds (K + (allOneOfValues neg).length) bounds,
      wrap s ∈ base_widerCandidates K pos neg)
    (heval : ∀ s, wrap s ∉ allOneOfValues neg →
      (∃ b ∈ bounds, b.contains s.length) → evalWiderPartition pos neg (wrap s) = true)
    {s : String} (hs : ∃ b ∈ bounds, b.contains s.length) :
    K ≤ ((base_widerCandidates K pos neg).eraseDups.filter (evalWiderPartition pos neg)).length ∨
      wrap s ∈ base_widerCandidates K pos neg := by
  have h := sampleWordBounds_cover (K := K) (pos := pos) (neg := neg) (bounds := bounds)
    BoundedWords.scalars 'a' (fun xs => wrap (String.ofList xs))
    (fun {xs ys} eq => by
      have e := congrArg String.toList (hwrapInj eq)
      simpa using e)
    (fun xs h => hsub _ (List.mem_map_of_mem h))
    (fun xs h hb => heval _ h (by simpa [String.length] using hb))
    (xs := s.toList) hs
  simpa using h

theorem lengthFacet_holds_iff_holdsNat (lf : LengthFacet) (n : Nat) (s : String) :
    lf.holds n s ↔ lf.holdsNat n s.length := by
  cases lf <;> rfl


end Sabrina.OWL2.SROIQD.Termination.WiderData
