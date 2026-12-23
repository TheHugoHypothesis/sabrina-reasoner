import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataCore

/-! Exact bounded sampling for the ordered floating-point and date/time
strata. Rational intervals represent observations; the samplers respect the
different sets of representable coordinates in each stratum. -/

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2 Sabrina.OWL2.Datatypes Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination

def singletonBounds (q : Rat) : RatBounds :=
  ⟨some ⟨q, true⟩, some ⟨q, true⟩⟩

def orderBounds (order : OrderFacet) (q : Rat) : RatBounds :=
  match order with
  | .minInclusive => ⟨some ⟨q, true⟩, none⟩
  | .minExclusive => ⟨some ⟨q, false⟩, none⟩
  | .maxInclusive => ⟨none, some ⟨q, true⟩⟩
  | .maxExclusive => ⟨none, some ⟨q, false⟩⟩

def intersectFacets (bound : Facet → Option RatBounds) : List Facet → Option RatBounds
  | [] => some {}
  | f :: fs => (bound f).bind fun a => (intersectFacets bound fs).map (a.intersect ·)

def axisAtom (named : IRI → Bool) (bound : Facet → Option RatBounds)
    (project : Value → Option Rat) : DataRange → List RatBounds
  | .datatype t => if t == literalDatatype || named t then [{}] else []
  | .restriction t fs => if named t then (intersectFacets bound fs).toList else []
  | .oneOf ls => ((decodeLiteralsList ls).getD []).filterMap fun v =>
      (project v).map singletonBounds
  | _ => []

def positiveAxis (atom : DataRange → List RatBounds) : List DataRange → List RatBounds
  | [] => [{}]
  | a :: rest => (atom a).flatMap fun b => (positiveAxis atom rest).map (b.intersect ·)

def axisCell (atom : DataRange → List RatBounds) (pos neg : List DataRange) : List RatBounds :=
  foldSubtractRatBounds (positiveAxis atom pos) (neg.flatMap atom)

def floatName : FloatFormat → IRI
  | .binary32 => xsd "float"
  | .binary64 => xsd "double"

def packFloat : FloatFormat → FloatVal → Value
  | .binary32 => .float
  | .binary64 => .double

def unpackFloat : FloatFormat → Value → Option FloatVal
  | .binary32, .float v | .binary64, .double v => some v
  | _, _ => none

def finiteFloatFacet (f : OrderFacet) : FloatVal → Option RatBounds
  | .finite q => some (orderBounds f q)
  | .negZero | .posZero => some (orderBounds f 0)
  | .nan => none
  | .negInf => match f with
    | .minInclusive | .minExclusive => some {}
    | _ => none
  | .posInf => match f with
    | .maxInclusive | .maxExclusive => some {}
    | _ => none

def floatFacet (format : FloatFormat) (f : Facet) : Option RatBounds := do
  let order ← orderFacet f.name
  let value ← decodeLiteral f.bound
  let b ← unpackFloat format value
  finiteFloatFacet order b

def floatProject (format : FloatFormat) (v : Value) : Option Rat := do
  let f ← unpackFloat format v
  match f with
  | .finite q => some q
  | _ => none

def floatAxis (format : FloatFormat) :
    DataRange → List RatBounds :=
  axisAtom (· == floatName format) (floatFacet format) (floatProject format)

def dateNamed (offset : Option Int) (t : IRI) : Bool :=
  t == xsd "dateTime" || (t == xsd "dateTimeStamp" && offset.isSome)

def dateOrderBounds (order : OrderFacet) (b : DateTimeVal) (offset : Option Int) : RatBounds :=
  if b.hasTimezone == offset.isSome then orderBounds order b.epochSeconds
  else match order with
    | .minInclusive | .minExclusive => orderBounds .minExclusive (b.epochSeconds + 50400)
    | .maxInclusive | .maxExclusive => orderBounds .maxExclusive (b.epochSeconds - 50400)

def dateFacet (offset : Option Int) (f : Facet) : Option RatBounds :=
  match orderFacet f.name, decodeLiteral f.bound with
  | some order, some (.dateTime b) => some (dateOrderBounds order b offset)
  | _, _ => none

def dateProject (offset : Option Int) : Value → Option Rat
  | .dateTime dt => if dt.timezoneOffset == offset then some dt.epochSeconds else none
  | _ => none

def dateAxis (offset : Option Int) : DataRange → List RatBounds :=
  axisAtom (dateNamed offset) (dateFacet offset) (dateProject offset)

def scaleBounds (unit : Rat) (b : RatBounds) : RatBounds :=
  ⟨b.lower.map (fun e => ⟨e.val / unit, e.inclusive⟩),
    b.upper.map (fun e => ⟨e.val / unit, e.inclusive⟩)⟩

def floatBandCell (band : FloatBand) (rs : List RatBounds) : List IntegerBounds :=
  rs.map fun r => (scaleBounds band.unit r).toIntBounds.intersect ⟨some band.lo, some band.hi⟩

def floatBandSamples (format : FloatFormat) (K : Nat) (rs : List RatBounds)
    (band : FloatBand) : List Value :=
  (sampleIntSet K (floatBandCell band rs)).map fun z => packFloat format (.finite (band.value z))

def floatSpecials (format : FloatFormat) : List Value :=
  [.negInf, .posInf, .negZero, .posZero, .nan].map (packFloat format)

/-- Stop as soon as one piece supplies the entire cap. -/
def collectSamples (K : Nat) (samples : α → List Value) : List α → List Value
  | [] => []
  | a :: rest =>
    let xs := (samples a).eraseDups
    if K ≤ xs.length then xs else xs ++ collectSamples K samples rest

/-- Sample exponent bands with integer interval arithmetic. Special values
are individually tested by the final partition filter. -/
def orderedFloatCandidates (format : FloatFormat) (K : Nat) (pos neg : List DataRange) : List Value :=
  let rs := axisCell (floatAxis format) pos neg
  floatSpecials format ++ (if rs.isEmpty then []
    else collectSamples K (floatBandSamples format K rs) format.bands)

def dateIntSamples (offset : Option Int) (K : Nat) (rs : List RatBounds) : List Value :=
  (sampleIntSet K (rs.map RatBounds.toIntBounds)).map fun z => .dateTime ⟨Rat.ofInt z, offset⟩

def dateDecSamples (offset : Option Int) (K : Nat) (rs : List RatBounds) : List Value :=
  (sampleProperDecSet K rs).map fun q => .dateTime ⟨q, offset⟩

def dateOffsetSamples (K : Nat) (pos neg : List DataRange) (offset : Option Int) : List Value :=
  let rs := axisCell (dateAxis offset) pos neg
  dateIntSamples offset K rs ++ dateDecSamples offset K rs

def orderedDateCandidates (K : Nat) (pos neg : List DataRange) : List Value :=
  collectSamples K (dateOffsetSamples K pos neg) dateTimeOffsets

def isFloatAtom (format : FloatFormat) : DataRange → Bool
  | .datatype t => t == floatName format
  | .restriction t _ => t == floatName format
  | _ => false

def floatSpecialValues (format : FloatFormat) : List Value :=
  [.negZero, .posZero, .negInf, .posInf, .nan].map (packFloat format)

/-- Decide whether a `xsd:float` or `xsd:double`-constrained partial Venn cell `(pos, neg)`
    is empty, pruning contradictory ordered float/double interval combinations early. -/
def floatPartitionEmpty (format : FloatFormat) (pos neg : List DataRange) : Bool :=
  pos.any (isFloatAtom format) &&
  (floatSpecialValues format).all (fun v => !evalWiderPartition pos neg v) &&
  (axisCell (floatAxis format) pos neg).all fun b => !isNonEmptyRatBounds b

end Sabrina.OWL2.SROIQD.Termination.WiderData
