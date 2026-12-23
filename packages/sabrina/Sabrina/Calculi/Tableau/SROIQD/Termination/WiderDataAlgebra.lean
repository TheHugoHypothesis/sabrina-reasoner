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

def isOrderedValue : Value → Bool
  | .float _ | .double _ | .dateTime _ => true
  | _ => false

def isLexicalValue : Value → Bool
  | .plainLiteral _ _ | .anyURI _ => true
  | _ => false

def atomDatatype : DataRange → Option IRI
  | .datatype t | .restriction t _ => some t
  | _ => none

def baseAtoms (as : List DataRange) : List DataRange :=
  as.filter base_isWiderExactAtom

def hasOrderedConstraint (pos : List DataRange) : Bool :=
  pos.any fun a => (atomDatatype a).any isOrderedDatatype

def hasStringConstraint (pos : List DataRange) : Bool :=
  pos.any fun a => (atomDatatype a).any isStringDatatype

def hasURIConstraint (pos : List DataRange) : Bool :=
  pos.any fun a => atomDatatype a == some (xsd "anyURI")

def hasStringFacetExtra (pos neg : List DataRange) : Bool :=
  (pos ++ neg).any isStringFacetExtraAtom

def hasOneOfConstraint (pos : List DataRange) : Bool :=
  pos.any fun | .oneOf _ => true | _ => false

def hasBoolConstraint (pos : List DataRange) : Bool :=
  pos.any fun a => atomDatatype a == some (xsd "boolean")

def hasFloatConstraint (pos : List DataRange) : Bool :=
  pos.any fun a => atomDatatype a == some (xsd "float")

def hasDoubleConstraint (pos : List DataRange) : Bool :=
  pos.any fun a => atomDatatype a == some (xsd "double")

def hasDateConstraint (pos : List DataRange) : Bool :=
  pos.any fun a =>
    atomDatatype a == some (xsd "dateTime") || atomDatatype a == some (xsd "dateTimeStamp")

def orderedCandidates (K : Nat) (pos neg : List DataRange) : List Value :=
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

/-- Pre-compile an atomic data range evaluator so `.oneOf ls` decodes its literals once
    into a `Std.HashSet Value` and `.restriction t fs` decodes facet bounds once. -/
def compileWiderAtom : DataRange → Value → Bool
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

def compileWiderPartition (pos neg : List DataRange) : Value → Bool :=
  let cpos := pos.map compileWiderAtom
  let cneg := neg.map compileWiderAtom
  fun v => cpos.all (· v) && cneg.all (fun f => !f v)

/-- Hash-accelerated `takeDistinctFilter` using `Std.HashSet` for O(1) duplicate checks. -/
def takeDistinctFilterHash {α : Type} [BEq α] [Hashable α]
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

/-- Probe up to `steps` generated values `gen 0, gen 1, ...`, collecting up to `rem`
    distinct values satisfying `p`. Stops immediately once `rem` values are found. -/
def probeFastGo (p : Value → Bool) (gen : Nat → Value) :
    Nat → Nat → Nat → Std.HashSet Value → List Value → Std.HashSet Value × List Value
  | 0, _, _, seen, acc => (seen, acc)
  | _, 0, _, seen, acc => (seen, acc)
  | rem + 1, steps + 1, idx, seen, acc =>
    let v := gen idx
    if p v && !seen.contains v then
      probeFastGo p gen rem steps (idx + 1) (seen.insert v) (v :: acc)
    else
      probeFastGo p gen (rem + 1) steps (idx + 1) seen acc

def fastProbeStream (K : Nat) (p : Value → Bool) (gens : List (Nat × (Nat → Value))) :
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

def fastSampleGenerators (K : Nat) (pos neg : List DataRange) : List (Nat × (Nat → Value)) :=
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

end Sabrina.OWL2.SROIQD.Termination.WiderData
