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

def digitChar : Nat → Char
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

def natToDigits (n : Nat) : List Char :=
  if n < 10 then [digitChar n]
  else natToDigits (n / 10) ++ [digitChar (n % 10)]
termination_by n

/-- Constructive `xsd:integer` literal denoting `Int.ofNat n`. -/
def natLit (n : Nat) : Literal :=
  ⟨String.ofList (natToDigits n), xsd "integer"⟩

/-- Closed `xsd:integer` interval `[lo, hi]` as a `DataRange.isSROIQD` atom. -/
def intIntervalDR (lo hi : Nat) : DataRange :=
  .restriction (xsd "integer")
    [⟨xsd "minInclusive", natLit lo⟩, ⟨xsd "maxInclusive", natLit hi⟩]

/-- Finite union of closed `xsd:integer` intervals. -/
def intIntervalsDR : List (Nat × Nat) → DataRange
  | [] => .complement (.datatype literalDatatype)
  | [p] => intIntervalDR p.1 p.2
  | p :: rest => .union (intIntervalDR p.1 p.2) (intIntervalsDR rest)

def prependInterval (iv : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [iv]
  | next :: rest =>
    if iv.1 ≤ iv.2 ∧ next.1 ≤ next.2 ∧ iv.1 ≤ next.2 + 1 ∧ next.1 ≤ iv.2 + 1 then
      (min iv.1 next.1, max iv.2 next.2) :: rest
    else iv :: next :: rest

def compactIntervals (ivs : List (Nat × Nat)) : List (Nat × Nat) :=
  ivs.foldr prependInterval []

def allSlotsDR (totalSlots : Nat) : DataRange :=
  if totalSlots = 0 then .complement (.datatype literalDatatype)
  else intIntervalDR 0 (totalSlots - 1)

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

def isDecNumAtom (a : DataRange) : Bool :=
  match extractNumAtom a with
  | some (.dec, _) => true
  | _ => false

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

/-- Decide whether an ordered-interval partial Venn cell `(pos, neg)` is empty across
    integer, decimal, float, or double restrictions. -/
def intPartitionEmpty (pos neg : List DataRange) : Bool :=
  intPartitionEmptyCore pos neg ||
  decPartitionEmpty pos neg ||
  floatPartitionEmpty .binary32 pos neg ||
  floatPartitionEmpty .binary64 pos neg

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

local instance : Hashable Literal := ⟨Literal.shash⟩

local instance : Hashable DataRange := ⟨DataRange.shash⟩

def eraseDupsFast {α : Type} [BEq α] [Hashable α] (as : List α) : List α :=
  go as {} []
where
  go : List α → Std.HashSet α → List α → List α
  | [], _, bs => bs.reverse
  | a :: rest, seen, bs =>
    if seen.contains a then go rest seen bs
    else go rest (seen.insert a) (a :: bs)

def allDataPropsFast (p : Problem) : List IRI :=
  eraseDupsFast
    ((p.allConcepts.flatMap Concept.dataPropsOf) ++
      (p.dataRanges.map Prod.fst) ++
      (p.subData.flatMap fun ab => [ab.1, ab.2]) ++
      (p.disjointData.flatMap fun ab => [ab.1, ab.2]) ++
      p.funcData ++
      (p.keys.flatMap KeyAxiom.dataProps) ++
      (p.dataAssertions.map Prod.fst) ++
      (p.negDataAssertions.map Prod.fst))

def allDataLiteralsFast (p : Problem) : List Literal :=
  eraseDupsFast
    ((p.allConcepts.flatMap Concept.dataLiteralsOf) ++
      (p.dataAssertions.map fun x => x.2.2) ++
      (p.negDataAssertions.map fun x => x.2.2))

def allDataAtomsFast (p : Problem) : List DataRange :=
  eraseDupsFast (p.allDataRanges.flatMap atomsOfDataRange)

private def decodeLiteralsPairsGo :
    List Literal → List (Literal × Value) → Option (List (Literal × Value))
  | [], acc => some acc.reverse
  | l :: rest, acc =>
    match decodeLiteral l with
    | none => none
    | some v => decodeLiteralsPairsGo rest ((l, v) :: acc)

def decodeLiteralsPairs (ls : List Literal) : Option (List (Literal × Value)) :=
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

theorem decodeLiteralsPairs_spec (ls : List Literal) :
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

def buildCellTableFast (litSet : Std.HashSet Value) (K : Nat) (lits : List Literal) :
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

def buildWiderEncodingFastWithPairs (p : Problem) :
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

def buildLitIdxMap (xs : List Value) : Std.HashMap Value Nat :=
  go 0 xs {}
where
  go : Nat → List Value → Std.HashMap Value Nat → Std.HashMap Value Nat
  | _, [], m => m
  | idx, a :: rest, m =>
    if m.contains a then go (idx + 1) rest m
    else go (idx + 1) rest (m.insert a idx)

def compileWiderDR : DataRange → Value → Bool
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

def litIntervalsGo (f : Value → Bool) (idx : Nat) : List Value → List (Nat × Nat)
  | [] => []
  | v :: rest =>
    if f v then (idx, idx) :: litIntervalsGo f (idx + 1) rest
    else litIntervalsGo f (idx + 1) rest

def WiderEncoding.encodeIntervalsFast (enc : WiderEncoding) (d : DataRange) :
    List (Nat × Nat) :=
  let litIvs := litIntervalsGo (compileWiderDR d) 0 enc.litVals
  let cellIvs := enc.cells.filterMap fun cs =>
    if 0 < cs.len && evalOnPartition cs.pos d then some (cs.lo, cs.lo + cs.len - 1) else none
  litIvs ++ cellIvs

def WiderEncoding.encodeDataRangeFast (enc : WiderEncoding) (d : DataRange) : DataRange :=
  intIntervalsDR (compactIntervals (enc.encodeIntervalsFast d))

def buildDRCache (enc : WiderEncoding) (drs : List DataRange) :
    Std.HashMap DataRange DataRange :=
  drs.foldl (fun m d => if m.contains d then m else m.insert d (enc.encodeDataRangeFast d)) {}

def buildLitStrMap (litMap : Std.HashMap Value Nat) (n : Nat)
    (pairs : List (Literal × Value)) : Std.HashMap Literal Literal :=
  pairs.foldl (fun m (l, v) => m.insert l (natLit (litMap[v]?.getD n))) {}

/-- `WiderEncoding.encodeLiteral` through the caches. -/
def WiderEncoding.encodeLiteralFast (enc : WiderEncoding) (litMap : Std.HashMap Value Nat)
    (litStrMap : Std.HashMap Literal Literal) (l : Literal) : Literal :=
  match litStrMap[l]? with
  | some cached => cached
  | none =>
    match decodeLiteral l with
    | some v => natLit (litMap[v]?.getD enc.litVals.length)
    | none => natLit 0

def WiderEncoding.encodeConceptFast (enc : WiderEncoding)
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
    .dataValue dp (enc.encodeLiteralFast litMap litStrMap l) b
  | .dataMin n dp d => .dataMin n dp (drCache[d]?.getD (enc.encodeDataRangeFast d))
  | .dataMax n dp d => .dataMax n dp (drCache[d]?.getD (enc.encodeDataRangeFast d))

def WiderEncoding.encodeProblemFast (enc : WiderEncoding)
    (pairs : List (Literal × Value)) (p : Problem) : Problem :=
  let litMap := buildLitIdxMap enc.litVals
  let litStrMap := buildLitStrMap litMap enc.litVals.length pairs
  let drCache := buildDRCache enc p.allDataRanges
  let encLit := enc.encodeLiteralFast litMap litStrMap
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

/-- Encode a `Problem` in the wider exact datatype/facet fragment into an
equisatisfiable `Problem` whose data ranges are finite unions of `xsd:integer`
intervals (`DataRange.isSROIQD = true`). -/
def encodeWiderData (p : Problem) : Option Problem :=
  (buildWiderEncodingFastWithPairs p).map fun (enc, pairs) => enc.encodeProblemFast pairs p

end Sabrina.OWL2.SROIQD.Termination.WiderData
