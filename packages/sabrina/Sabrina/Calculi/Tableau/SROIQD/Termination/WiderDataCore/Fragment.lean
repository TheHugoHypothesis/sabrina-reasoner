import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataCore.Strings

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.DataRanges
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination

/-! ### 6. Unified wider exact `DataRange` fragment, evaluator, and bounded sampler -/

def isLenFacet (f : Facet) : Bool :=
  (lenFacetBounds f).isSome

def isOrderFacet (f : Facet) : Bool :=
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

/-! ### 7. Candidate generation for the original wider strata -/

def negRatBoundsForStratum (stratum : NumericKind) : DataRange → List RatBounds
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

def sampleWordBounds {α} (alphabet : BoundedWords.Alphabet α) (filler : α)
    (count : Nat) (bs : List NatBounds) : List (List α) :=
  bs.flatMap fun b =>
    match b.upper with
    | none => (List.range count).map fun k => List.replicate (b.lower + k) filler
    | some hi =>
      if hi < b.lower then [] else alphabet.sample count b.lower hi

def sampleLenStringsForBounds (count : Nat) (bs : List NatBounds) : List String :=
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

end Sabrina.OWL2.SROIQD.Termination.WiderData
