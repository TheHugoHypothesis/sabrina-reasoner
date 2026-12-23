import Sabrina.Semantics.Data.DataRanges
import Sabrina.Calculi.Tableau.SROIQD.Model
import Proofs.Semantics.Data.Datatypes

/-!
Exact Boolean-closed `DataRange` decision algebra and bounded witness sampler
for `SROIQ(D)`.

Covers `rdfs:Literal`, `xsd:boolean`, `xsd:integer` and all 12 named integer
subtypes with arbitrary order facets (`minInclusive`, `maxInclusive`,
`minExclusive`, `maxExclusive`), `xsd:string`, `xsd:anyURI`, `rdf:XMLLiteral`,
`xsd:hexBinary`, `xsd:base64Binary`, arbitrary `oneOf` literal enumerations,
and arbitrary nested `complement`, `intersection`, and `union` combinations.
-/

namespace Sabrina.OWL2.SROIQD

open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.DataRanges

/-! ### 1. Exact decidable `DataRange` fragment (`DataRange.isSROIQD`) -/

def isNumericFacetBound (l : Literal) : Bool :=
  match decodeLiteral l with
  | some (.number _) => true
  | _ => false

def isOrderIntFacet (f : Facet) : Bool :=
  (orderFacet f.name).isSome && isNumericFacetBound f.bound

def isExactAtomicDataRange : DataRange → Bool
  | .datatype t =>
    t == literalDatatype ||
    t == xsd "boolean" ||
    (integerBounds t).isSome ||
    t == xsd "string" ||
    t == xsd "anyURI" ||
    t == rdf "XMLLiteral" ||
    t == xsd "hexBinary" ||
    t == xsd "base64Binary" ||
    t == xsd "double" ||
    t == xsd "float"
  | .restriction t fs =>
    (integerBounds t).isSome && fs.all isOrderIntFacet
  | .oneOf ls =>
    ls.all fun l => (decodeLiteral l).isSome
  | _ => false

def _root_.Sabrina.OWL2.DataRange.isSROIQD : DataRange → Bool
  | .complement r => r.isSROIQD
  | .intersection a b => a.isSROIQD && b.isSROIQD
  | .union a b => a.isSROIQD && b.isSROIQD
  | r => isExactAtomicDataRange r

@[simp] theorem DataRange.isSROIQD_complement (r : DataRange) :
    (DataRange.complement r).isSROIQD = r.isSROIQD := rfl

@[simp] theorem DataRange.isSROIQD_intersection (a b : DataRange) :
    (DataRange.intersection a b).isSROIQD = (a.isSROIQD && b.isSROIQD) := rfl

@[simp] theorem DataRange.isSROIQD_union (a b : DataRange) :
    (DataRange.union a b).isSROIQD = (a.isSROIQD && b.isSROIQD) := rfl

namespace Termination

/-! ### 2. Exact integer interval difference and bounded sampling -/

def isNonEmptyBounds (b : IntegerBounds) : Bool :=
  match b.lower, b.upper with
  | some lo, some hi => decide (lo ≤ hi)
  | _, _ => true

def subtractBoundsOne (cur neg : IntegerBounds) : List IntegerBounds :=
  let left : List IntegerBounds :=
    match neg.lower with
    | none => []
    | some nlo =>
      [{ lower := cur.lower,
         upper := match cur.upper with
           | none => some (nlo - 1)
           | some chi => some (min chi (nlo - 1)) }]
  let right : List IntegerBounds :=
    match neg.upper with
    | none => []
    | some nhi =>
      [{ lower := match cur.lower with
           | none => some (nhi + 1)
           | some clo => some (max clo (nhi + 1)),
         upper := cur.upper }]
  (left ++ right).filter isNonEmptyBounds

def foldSubtractBounds : List IntegerBounds → List IntegerBounds → List IntegerBounds
  | bs, [] => bs
  | bs, neg :: rest => foldSubtractBounds (bs.flatMap (subtractBoundsOne · neg)) rest

def sampleIntBounds (K : Nat) (b : IntegerBounds) : List Int :=
  match b.lower, b.upper with
  | some lo, some hi =>
    if hi < lo then []
    else
      let cnt := min K ((hi - lo).toNat + 1)
      (List.range cnt).map fun k => lo + Int.ofNat k
  | some lo, none =>
    (List.range K).map fun k => lo + Int.ofNat k
  | none, some hi =>
    (List.range K).map fun k => hi - Int.ofNat k
  | none, none =>
    (List.range K).map fun k => Int.ofNat k

def sampleIntSet (K : Nat) (bs : List IntegerBounds) : List Int :=
  (bs.flatMap (sampleIntBounds K)).eraseDups

/-! ### 4. Exact two-way integer interval characterization -/

def intFacetBounds (f : Facet) : Option IntegerBounds :=
  match orderFacet f.name, decodeLiteral f.bound with
  | some .minInclusive, some (.number b) => some { lower := some b.ceil }
  | some .maxInclusive, some (.number b) => some { upper := some b.floor }
  | some .minExclusive, some (.number b) => some { lower := some (b.floor + 1) }
  | some .maxExclusive, some (.number b) => some { upper := some (b.ceil - 1) }
  | _, _ => none

def foldIntFacetBounds (acc : IntegerBounds) : List Facet → Option IntegerBounds
  | [] => some acc
  | f :: fs => do
    let fb ← intFacetBounds f
    foldIntFacetBounds (acc.intersect fb) fs

def extractIntAtomBounds : DataRange → Option IntegerBounds
  | .datatype t => integerBounds t
  | .restriction t fs => do
    let base ← integerBounds t
    foldIntFacetBounds base fs
  | _ => none

/-! ### 5. Exact `oneOf` literal decoding and total atomic evaluation -/

def decodeLiteralsList : List Literal → Option (List Value)
  | [] => some []
  | l :: ls => (decodeLiteral l).bind fun v => (decodeLiteralsList ls).map (v :: ·)

def evalAtom : DataRange → Value → Bool
  | .datatype t, v =>
    if t == literalDatatype then true else checkValue t v
  | .restriction t fs, v =>
    match extractIntAtomBounds (.restriction t fs), v with
    | some b, .number q => decide (q.den = 1 ∧ b.contains q.num)
    | _, _ => false
  | .oneOf ls, v =>
    match decodeLiteralsList ls with
    | some vs => vs.contains v
    | none => false
  | _, _ => false

/-- Pre-compiled atomic data range: resolves `findDatatype`, `extractIntAtomBounds`, and
    `decodeLiteralsList` once instead of on every `Value` evaluation. -/
inductive CompiledAtom where
  | top
  | bottom
  | pred (f : Value → Bool)
  | intBounds (b : IntegerBounds)
  | oneOf (vs : List Value)

def compileAtom : DataRange → CompiledAtom
  | .datatype t =>
    if t == literalDatatype then .top
    else .pred (compileCheckValue t)
  | .restriction t fs =>
    match extractIntAtomBounds (.restriction t fs) with
    | some b => .intBounds b
    | none => .bottom
  | .oneOf ls =>
    match decodeLiteralsList ls with
    | some vs => .oneOf vs
    | none => .bottom
  | _ => .bottom

def evalCompiledAtom : CompiledAtom → Value → Bool
  | .top, _ => true
  | .bottom, _ => false
  | .pred f, v => f v
  | .intBounds b, .number q => decide (q.den = 1 ∧ b.contains q.num)
  | .intBounds _, _ => false
  | .oneOf vs, v => vs.contains v

theorem evalCompiledAtom_eq (a : DataRange) (v : Value) :
    evalCompiledAtom (compileAtom a) v = evalAtom a v := by
  cases a with
  | datatype t =>
    simp only [compileAtom, evalAtom]
    by_cases ht : (t == literalDatatype) = true
    · simp [ht, evalCompiledAtom]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, evalCompiledAtom]
      exact compileCheckValue_eq t v
  | restriction t fs =>
    simp only [compileAtom, evalAtom]
    cases hb : extractIntAtomBounds (.restriction t fs) with
    | none => cases v <;> rfl
    | some b => cases v <;> rfl
  | oneOf ls =>
    simp only [compileAtom, evalAtom]
    cases hdl : decodeLiteralsList ls <;> rfl
  | complement _ | intersection _ _ | union _ _ => rfl

/-! ### 6. Atomic decomposition, Venn partitions, and Boolean evaluation -/

def atomsOfDataRange : DataRange → List DataRange
  | .complement r => atomsOfDataRange r
  | .intersection a b => (atomsOfDataRange a ++ atomsOfDataRange b).eraseDups
  | .union a b => (atomsOfDataRange a ++ atomsOfDataRange b).eraseDups
  | a => [a]

def allPartitions : List DataRange → List (List DataRange × List DataRange)
  | [] => [([], [])]
  | a :: rest =>
    (allPartitions rest).flatMap fun (p, n) => [(a :: p, n), (p, a :: n)]

def vennPartitions (atoms : List DataRange) : List (List DataRange × List DataRange) :=
  (allPartitions atoms).eraseDups

def partitionRange (pos neg : List DataRange) : DataRange :=
  pos.foldr DataRange.intersection
    (neg.foldr (fun a acc => DataRange.intersection (.complement a) acc)
      (.datatype literalDatatype))

def evalPartition (pos neg : List DataRange) (v : Value) : Bool :=
  pos.all (evalAtom · v) && neg.all (fun a => !evalAtom a v)

def evalOnPartition (pos : List DataRange) : DataRange → Bool
  | .complement r => !evalOnPartition pos r
  | .intersection a b => evalOnPartition pos a && evalOnPartition pos b
  | .union a b => evalOnPartition pos a || evalOnPartition pos b
  | a => pos.contains a

/-! ### 7. Bounded witness sampling for atomic Venn partitions -/

def oneOfValuesOfAtom : DataRange → List Value
  | .oneOf ls => (decodeLiteralsList ls).getD []
  | _ => []

def allOneOfValues (atoms : List DataRange) : List Value :=
  atoms.flatMap oneOfValuesOfAtom

def negIntBoundsOfAtom : DataRange → List IntegerBounds
  | .oneOf ls =>
    ((decodeLiteralsList ls).getD []).filterMap fun
      | .number q => if q.den == 1 then some { lower := some q.num, upper := some q.num } else none
      | _ => none
  | a =>
    match extractIntAtomBounds a with
    | some b => [b]
    | none => []

def vennIntSet (pos neg : List DataRange) : List IntegerBounds :=
  let posBounds := pos.filterMap extractIntAtomBounds
  let base : IntegerBounds := posBounds.foldr IntegerBounds.intersect {}
  let negBounds := neg.flatMap negIntBoundsOfAtom
  foldSubtractBounds [base] negBounds

def ratWitness (k : Nat) : Value :=
  .number (mkRat 1 (k + 2))

def repStr (k : Nat) : String :=
  String.ofList (List.replicate k 'a')

def repBytes (k : Nat) : List UInt8 :=
  List.replicate k 0

/-- Below these witness counts the sampler uses one unit-exponent band of the format.
    Larger counts take the whole finite value space, so sampling stays complete. -/
def doubleWitnessCap : Nat := 2 ^ 52

def floatWitnessCap : Nat := 2 ^ 23

def doubleWitness (k : Nat) : Value := .double (.finite (((2 ^ 52 + k : Nat) : Int) : Rat))

def floatWitness (k : Nat) : Value := .float (.finite (((2 ^ 23 + k : Nat) : Int) : Rat))

/-- The whole value space of a float format. Only reached when more witnesses are requested
    than one band holds; `never_extract` keeps the compiler from building it at startup. -/
@[never_extract, noinline] def allFloatValues (fmt : FloatFormat) (mk : FloatVal → Value) : List Value :=
  ([FloatVal.negInf, .negZero, .posZero, .posInf, .nan] ++ fmt.allFinite).map mk

/-- Is this an enumeration? -/
def isOneOfRange : DataRange → Bool
  | .oneOf _ => true
  | _ => false

def vennCandidates (K : Nat) (pos neg : List DataRange) : List Value :=
  let M := K + (allOneOfValues neg).length
  if pos.any isOneOfRange then
    allOneOfValues pos
  else if pos.any (fun a => (extractIntAtomBounds a).isSome) then
    (sampleIntSet K (vennIntSet pos neg)).map Value.integer
  else if pos.any (fun a => a == .datatype (xsd "boolean")) then
    [Value.boolean false, Value.boolean true]
  else if pos.any (fun a => a == .datatype (xsd "string")) then
    (List.range M).map fun k => Value.string (repStr k)
  else if pos.any (fun a => a == .datatype (xsd "anyURI")) then
    (List.range M).map fun k => Value.anyURI (repStr k)
  else if pos.any (fun a => a == .datatype (rdf "XMLLiteral")) then
    (List.range M).map fun k => Value.xmlLiteral (repStr k)
  else if pos.any (fun a => a == .datatype (xsd "hexBinary")) then
    (List.range M).map fun k => Value.hexBinary (repBytes k)
  else if pos.any (fun a => a == .datatype (xsd "base64Binary")) then
    (List.range M).map fun k => Value.base64Binary (repBytes k)
  else if pos.any (fun a => a == .datatype (xsd "double")) then
    if M < doubleWitnessCap then (List.range M).map doubleWitness
    else allFloatValues .binary64 .double
  else if pos.any (fun a => a == .datatype (xsd "float")) then
    if M < floatWitnessCap then (List.range M).map floatWitness
    else allFloatValues .binary32 .float
  else
    (List.range M).map ratWitness

def samplePartition (K : Nat) (pos neg : List DataRange) : List Value :=
  (((vennCandidates K pos neg).eraseDups).filter (evalPartition pos neg)).take K

private def samplePartitionFast (K : Nat) (pos neg : List DataRange) : List Value :=
  let cPos := pos.map compileAtom
  let cNeg := neg.map compileAtom
  (((vennCandidates K pos neg).eraseDups).filter fun v =>
    cPos.all (evalCompiledAtom · v) && cNeg.all (fun a => !evalCompiledAtom a v)).take K

@[csimp] private theorem samplePartition_eq_fast :
    samplePartition = samplePartitionFast := by
  funext K pos neg
  unfold samplePartition samplePartitionFast
  congr 1
  apply List.filter_congr
  intro v _
  simp only [evalPartition, List.all_map]
  congr 1
  · apply List.all_congr rfl; intro a; exact (evalCompiledAtom_eq a v).symm
  · apply List.all_congr rfl; intro a; exact congrArg (!·) (evalCompiledAtom_eq a v).symm

/-! ### 8. Family- and interval-pruned exact Venn partitions -/

def intBoundsDisjoint (b₁ b₂ : IntegerBounds) : Bool :=
  (match b₁.upper, b₂.lower with
   | some hi1, some lo2 => decide (hi1 < lo2)
   | _, _ => false) ||
  (match b₂.upper, b₁.lower with
   | some hi2, some lo1 => decide (hi2 < lo1)
   | _, _ => false)

def intBoundsSubset (sub sup : IntegerBounds) : Bool :=
  (match sup.lower with
   | none => true
   | some lo2 => match sub.lower with | some lo1 => decide (lo2 ≤ lo1) | none => false) &&
  (match sup.upper with
   | none => true
   | some hi2 => match sub.upper with | some hi1 => decide (hi1 ≤ hi2) | none => false)

def exactAtomFamily? : DataRange → Option Nat
  | .datatype t =>
    if t == xsd "boolean" then some 0
    else if (integerBounds t).isSome then some 1
    else if t == xsd "string" then some 2
    else if t == rdf "XMLLiteral" then some 4
    else if t == xsd "hexBinary" then some 5
    else if t == xsd "base64Binary" then some 6
    else none
  | .restriction t fs =>
    if (extractIntAtomBounds (.restriction t fs)).isSome then some 1 else none
  | _ => none

def exactValueFamily : Value → Option Nat
  | .boolean _ => some 0
  | .number _ => some 1
  | .plainLiteral _ _ => some 2
  | .xmlLiteral _ => some 4
  | .hexBinary _ => some 5
  | .base64Binary _ => some 6
  | _ => none

def canAddPosExact (a : DataRange) (pos neg : List DataRange) : Bool :=
  if a == .oneOf [] then false
  else if pos.any (fun b =>
    match exactAtomFamily? b, exactAtomFamily? a with
    | some f1, some f2 => f1 != f2
    | _, _ => false) then false
  else if (match extractIntAtomBounds a with
    | some ba =>
      pos.any (fun b => match extractIntAtomBounds b with | some bb => intBoundsDisjoint ba bb | none => false) ||
      neg.any (fun b => match extractIntAtomBounds b with | some bb => intBoundsSubset ba bb | none => false)
    | none => false) then false
  else if pos.any (fun
    | .oneOf ls =>
      match decodeLiteralsList ls with
      | some vs => vs.all (fun v => !evalAtom a v)
      | none => false
    | _ => false) then false
  else true

def canAddNegExact (a : DataRange) (pos _neg : List DataRange) : Bool :=
  if a == .datatype literalDatatype then false
  else if (match extractIntAtomBounds a with
    | some ba =>
      pos.any (fun b => match extractIntAtomBounds b with | some bb => intBoundsSubset bb ba | none => false)
    | none => false) then false
  else if pos.any (fun
    | .oneOf ls =>
      match decodeLiteralsList ls with
      | some vs => vs.all (fun v => evalAtom a v)
      | none => false
    | _ => false) then false
  else true

def prunedExactPartitionsAux : List DataRange → List DataRange → List DataRange →
    List (List DataRange × List DataRange)
  | [], pos, neg => [(pos, neg)]
  | a :: rest, pos, neg =>
    (if canAddPosExact a pos neg then prunedExactPartitionsAux rest (a :: pos) neg else []) ++
    (if canAddNegExact a pos neg then prunedExactPartitionsAux rest pos (a :: neg) else [])

def prunedExactPartitions (atoms : List DataRange) : List (List DataRange × List DataRange) :=
  prunedExactPartitionsAux atoms [] []

/-- Pre-decoded metadata for an atomic data range, computed once per atom in `prunedExactPartitionsFast`. -/
structure PreAtom where
  raw : DataRange
  isEmptyOneOf : Bool
  isLiteralDt : Bool
  family? : Option Nat
  intBounds? : Option IntegerBounds
  oneOfVals? : Option (List Value)
  compiled : CompiledAtom

private def precompileAtom (a : DataRange) : PreAtom :=
  { raw := a
    isEmptyOneOf := a == .oneOf []
    isLiteralDt := a == .datatype literalDatatype
    family? := exactAtomFamily? a
    intBounds? := extractIntAtomBounds a
    oneOfVals? := match a with | .oneOf ls => decodeLiteralsList ls | _ => none
    compiled := compileAtom a }

private def canAddPosExactPre (a : PreAtom) (pos neg : List PreAtom) : Bool :=
  if a.isEmptyOneOf then false
  else if pos.any (fun b =>
    match b.family?, a.family? with
    | some f1, some f2 => f1 != f2
    | _, _ => false) then false
  else if (match a.intBounds? with
    | some ba =>
      pos.any (fun b => match b.intBounds? with | some bb => intBoundsDisjoint ba bb | none => false) ||
      neg.any (fun b => match b.intBounds? with | some bb => intBoundsSubset ba bb | none => false)
    | none => false) then false
  else if pos.any (fun b =>
    match b.oneOfVals? with
    | some vs => vs.all (fun v => !evalCompiledAtom a.compiled v)
    | none => false) then false
  else true

private def canAddNegExactPre (a : PreAtom) (pos : List PreAtom) : Bool :=
  if a.isLiteralDt then false
  else if (match a.intBounds? with
    | some ba =>
      pos.any (fun b => match b.intBounds? with | some bb => intBoundsSubset bb ba | none => false)
    | none => false) then false
  else if pos.any (fun b =>
    match b.oneOfVals? with
    | some vs => vs.all (fun v => evalCompiledAtom a.compiled v)
    | none => false) then false
  else true

private theorem canAddPosExactPre_eq (a : DataRange) (pos neg : List DataRange) :
    canAddPosExactPre (precompileAtom a) (pos.map precompileAtom) (neg.map precompileAtom) =
      canAddPosExact a pos neg := by
  unfold canAddPosExactPre canAddPosExact precompileAtom
  simp only [List.any_map]
  have h4 : (pos.any fun x => match (match x with | .oneOf ls => decodeLiteralsList ls | _ => none) with
      | some vs => vs.all fun v => !evalCompiledAtom (compileAtom a) v
      | none => false) =
      (pos.any fun
        | .oneOf ls => match decodeLiteralsList ls with | some vs => vs.all fun v => !evalAtom a v | none => false
        | _ => false) := by
    apply List.any_congr rfl; intro x
    cases x with
    | oneOf ls =>
      dsimp only
      cases decodeLiteralsList ls with
      | none => rfl
      | some vs => apply List.all_congr rfl; intro v; exact congrArg (!·) (evalCompiledAtom_eq a v)
    | datatype _ | restriction _ _ | complement _ | intersection _ _ | union _ _ => rfl
  simp only [Function.comp_def, h4]

private theorem canAddNegExactPre_eq (a : DataRange) (pos neg : List DataRange) :
    canAddNegExactPre (precompileAtom a) (pos.map precompileAtom) =
      canAddNegExact a pos neg := by
  unfold canAddNegExactPre canAddNegExact precompileAtom
  simp only [List.any_map]
  have h3 : (pos.any fun x => match (match x with | .oneOf ls => decodeLiteralsList ls | _ => none) with
      | some vs => vs.all fun v => evalCompiledAtom (compileAtom a) v
      | none => false) =
      (pos.any fun
        | .oneOf ls => match decodeLiteralsList ls with | some vs => vs.all fun v => evalAtom a v | none => false
        | _ => false) := by
    apply List.any_congr rfl; intro x
    cases x with
    | oneOf ls =>
      dsimp only
      cases decodeLiteralsList ls with
      | none => rfl
      | some vs => apply List.all_congr rfl; intro v; exact evalCompiledAtom_eq a v
    | datatype _ | restriction _ _ | complement _ | intersection _ _ | union _ _ => rfl
  simp only [Function.comp_def, h3]

private def prunedExactPartitionsAuxPre : List PreAtom → List PreAtom → List PreAtom →
    List (List DataRange × List DataRange)
  | [], pos, neg => [(pos.map PreAtom.raw, neg.map PreAtom.raw)]
  | a :: rest, pos, neg =>
    (if canAddPosExactPre a pos neg then prunedExactPartitionsAuxPre rest (a :: pos) neg else []) ++
    (if canAddNegExactPre a pos then prunedExactPartitionsAuxPre rest pos (a :: neg) else [])

private theorem map_raw_precompile (xs : List DataRange) :
    (xs.map precompileAtom).map PreAtom.raw = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [precompileAtom, ih]

private theorem prunedExactPartitionsAuxPre_eq :
    ∀ (rest pos neg : List DataRange),
      prunedExactPartitionsAuxPre (rest.map precompileAtom) (pos.map precompileAtom) (neg.map precompileAtom) =
        prunedExactPartitionsAux rest pos neg
  | [], pos, neg => by
    simp only [List.map_nil, prunedExactPartitionsAuxPre, prunedExactPartitionsAux, map_raw_precompile]
  | a :: rest, pos, neg => by
    simp only [List.map_cons, prunedExactPartitionsAuxPre, prunedExactPartitionsAux]
    rw [canAddPosExactPre_eq a pos neg, canAddNegExactPre_eq a pos neg]
    congr 1
    · split
      · exact prunedExactPartitionsAuxPre_eq rest (a :: pos) neg
      · rfl
    · split
      · exact prunedExactPartitionsAuxPre_eq rest pos (a :: neg)
      · rfl

private def prunedExactPartitionsFast (atoms : List DataRange) : List (List DataRange × List DataRange) :=
  prunedExactPartitionsAuxPre (atoms.map precompileAtom) [] []

@[csimp] private theorem prunedExactPartitions_eq_fast :
    prunedExactPartitions = prunedExactPartitionsFast := by
  funext atoms
  exact (prunedExactPartitionsAuxPre_eq atoms [] []).symm

end Termination
end Sabrina.OWL2.SROIQD
