import Sabrina.Frontend.Preprocess.Normalize
import Sabrina.Calculi.Tableau.SROIQD.Search.Propose
import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Partition
import Sabrina.Calculi.Tableau.SROIQD.Termination.UniversalRoleRestrictions
import Sabrina.Calculi.Tableau.SROIQD.Termination.ForestFold

/-!
# Exact decision procedure for data constraints over undefined datatypes

During `--explain`, checking a subset of axioms can leave a custom datatype without its
`DatatypeDefinition`. In OWL 2 Direct Semantics such an undefined datatype stands for an
arbitrary subset of the data domain `i.Data`, which may participate in arbitrary Boolean
combinations with built-in datatypes, cardinality restrictions (`DataMin`, `DataMax`,
`DataExact`), `FunctionalDataProperty`, `SubDataPropertyOf`, `DisjointDataProperties`, and
`DataPropertyRange`.

Rather than enumerating definitions for each undefined datatype (which blows up exponentially in
the number of undefined datatypes and misses counting contradictions), this module reifies the
data domain as a disjoint object class `DataObj` alongside `Obj`:

* each undefined datatype `t` becomes an object class `dtCls t ⊑ DataObj`;
* each data property `dp` becomes a simple object property `dpProp dp` from `Obj` to `DataObj`;
* literals and exact-finite built-in Venn cells (such as `xsd:boolean` or small integer
  intervals) become pairwise-distinct nominals in `DataObj`;
* remaining built-in Venn cells become pairwise-disjoint open classes `cellCls idx ⊑ DataObj`.

The resulting problem is pure `SROIQ` (no data properties or undefined datatypes), decided by
the existing verified tableau and exact `BlockedForest` solvers:

* **UNSAT** of the reified problem always proves UNSAT of the original ontology (any model over
  `realDatatypeMap` embeds directly into `Sum i.Object i.Data`).
* **SAT** of the reified problem proves SAT of the original ontology whenever every open cell
  either carries a certified `Nat → Value` infinite witness (`InfWitness`) or a checked finite
  `SROIQDModel` uses at most as many elements of that cell as `sampleWiderCell` constructs
  outside `concreteVals`. If a finite built-in cell (e.g., `xsd:byte`) runs out in a finite
  model, its complete value set is promoted to exact nominals and the loop repeats.

Soundness and completeness (`decideWithFreeDatatypes_iff`) are proved in
`Proofs/Services/Explain/FreeDataDecision.lean`.
-/

set_option autoImplicit false

namespace Sabrina.OWL2.Justification.FreeDataDecision

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.DataRanges
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.ALC (OrientedRole)
open Sabrina.RoleChains (findRank)

/-! ## 1. Fresh naming scheme -/

def reifyPrefix : String := "urn:sabrina:reify:"
def objCls : IRI := reifyPrefix ++ "obj"
def dataCls : IRI := reifyPrefix ++ "data"
def objWit : IRI := reifyPrefix ++ "wit"
def dtCls (t : IRI) : IRI := reifyPrefix ++ "dt:" ++ t
def dpProp (dp : IRI) : IRI := reifyPrefix ++ "dp:" ++ dp
def cellCls (idx : Nat) : IRI := reifyPrefix ++ "cell:" ++ toString idx
def valInd (idx : Nat) : IRI := reifyPrefix ++ "val:" ++ toString idx

def iriAvoidsReify (s : IRI) : Bool := !reifyPrefix.toList.isPrefixOf s.toList

def indAvoidsReify : Individual → Bool
  | .named a => iriAvoidsReify a
  | .anonymous _ _ => true

def conceptAvoidsReify : Concept → Bool
  | .top | .bottom => true
  | .lit a _ => iriAvoidsReify a
  | .nom a _ => indAvoidsReify a
  | .self r _ => iriAvoidsReify r.1
  | .conj a b | .disj a b => conceptAvoidsReify a && conceptAvoidsReify b
  | .some r c | .all r c | .min _ r c | .max _ r c => iriAvoidsReify r.1 && conceptAvoidsReify c
  | .dataSome _ _ | .dataAll _ _ | .dataValue _ _ _ | .dataMin _ _ _ | .dataMax _ _ _ => true

def problemAvoidsReify (p : Problem) : Bool :=
  conceptAvoidsReify p.root &&
  p.tbox.all (fun q => conceptAvoidsReify q.sub && conceptAvoidsReify q.sup) &&
  p.rules.all (fun (r, s) => iriAvoidsReify r.1 && iriAvoidsReify s.1) &&
  p.chains.all (fun c => iriAvoidsReify c.head && c.body.all (fun r => iriAvoidsReify r.1)) &&
  p.chars.reflexive.all iriAvoidsReify &&
  p.chars.irreflexive.all iriAvoidsReify &&
  p.chars.asymmetric.all iriAvoidsReify &&
  p.chars.disjoint.all (fun (r, s) => iriAvoidsReify r.1 && iriAvoidsReify s.1) &&
  p.keys.all (fun k => conceptAvoidsReify k.cls && k.objProps.all (fun r => iriAvoidsReify r.1)) &&
  p.classAssertions.all (fun (a, c) => indAvoidsReify a && conceptAvoidsReify c) &&
  p.objAssertions.all (fun (r, a, b) => iriAvoidsReify r && indAvoidsReify a && indAvoidsReify b) &&
  p.negObjAssertions.all (fun (r, a, b) => iriAvoidsReify r && indAvoidsReify a && indAvoidsReify b) &&
  p.sameInds.all (fun (a, b) => indAvoidsReify a && indAvoidsReify b) &&
  p.diffInds.all (fun (a, b) => indAvoidsReify a && indAvoidsReify b) &&
  p.dataAssertions.all (fun (_, a, _) => indAvoidsReify a) &&
  p.negDataAssertions.all (fun (_, a, _) => indAvoidsReify a)

/-! ## 2. Collecting object properties, built-in atoms, free datatypes, and literals -/

def conceptObjProps : Concept → List IRI
  | .conj a b | .disj a b => conceptObjProps a ++ conceptObjProps b
  | .some r c | .all r c | .min _ r c | .max _ r c => r.1 :: conceptObjProps c
  | .self r _ => [r.1]
  | _ => []

def problemObjProps (p : Problem) : List IRI :=
  (p.allConcepts.flatMap conceptObjProps ++
    p.rules.flatMap (fun (r, s) => [r.1, s.1]) ++
    p.chains.flatMap (fun c => c.head :: c.body.map Prod.fst) ++
    p.chars.reflexive ++ p.chars.irreflexive ++ p.chars.asymmetric ++
    p.chars.disjoint.flatMap (fun (r, s) => [r.1, s.1]) ++
    p.keys.flatMap (fun k => k.objProps.map Prod.fst) ++
    p.objAssertions.map Prod.fst ++
    p.negObjAssertions.map Prod.fst).eraseDups.filter fun r =>
      r != topObjectProperty && r != bottomObjectProperty

def isFreeDatatypeAtom : DataRange → Bool
  | .datatype t => t != literalDatatype && !supportedDatatype t
  | _ => false

def isBuiltinNonLitAtom : DataRange → Bool
  | .oneOf _ => false
  | .datatype t => t != literalDatatype && isWiderExactAtom (.datatype t)
  | a => isWiderExactAtom a

def dataRangeOneOfLits : DataRange → List Literal
  | .oneOf ls => ls
  | .complement r => dataRangeOneOfLits r
  | .intersection a b | .union a b => dataRangeOneOfLits a ++ dataRangeOneOfLits b
  | _ => []

def problemAllLits (p : Problem) : List Literal :=
  (p.allDataLiterals ++ p.allDataRanges.flatMap dataRangeOneOfLits).eraseDups

/-! ## 3. Certified infinite witnesses for built-in Venn cells -/

/-- An explicit, verified countable family `Nat → Value` lying inside a built-in Venn cell
    and disjoint from `concreteVals`. -/
inductive InfWitness where
  | extra
  | intAbove (start : Int)
  | intBelow (start : Int)
  | decAbove (start : Int)
  | ratAbove (start : Int)
  | strAbove (start : Nat)
  | plainLang (len : Nat) (minLang : Nat)
  | uriAbove (start : Nat)
  | xmlAbove (start : Nat)
  | hexAbove (start : Nat)
  | b64Above (start : Nat)
  | dateAbove (start : Int) (hasTz : Bool)
  deriving DecidableEq, Repr

/-- The `k`-th concrete `Value` produced by `w`. Every family is strictly injective in `k`. -/
def infValue : InfWitness → Nat → Value
  | .extra, k => .irrational (Rat.ofInt ((k + 1 : Nat) : Int))
  | .intAbove s, k => .integer (s + (k : Int))
  | .intBelow s, k => .integer (s - (k : Int))
  | .decAbove s, k => .number (mkRat (2 * (s + (k : Int)) + 1) 2)
  | .ratAbove s, k => .number (mkRat (3 * (s + (k : Int)) + 1) 3)
  | .strAbove s, k => .string (String.ofList (List.replicate (s + k) 'a'))
  | .plainLang len m, k => .plainLiteral (String.ofList (List.replicate len 'a'))
      (String.ofList (List.replicate (m + k + 1) 'e'))
  | .uriAbove s, k => .anyURI (String.ofList (List.replicate (s + k) 'a'))
  | .xmlAbove s, k => .xmlLiteral (String.ofList (List.replicate (s + k) 'a'))
  | .hexAbove s, k => .hexBinary (List.replicate (s + k) 0)
  | .b64Above s, k => .base64Binary (List.replicate (s + k) 0)
  | .dateAbove s hasTz, k => .dateTime ⟨Rat.ofInt (s + (k : Int)), if hasTz then some 0 else none⟩

/-- Whether `v` cannot collide with `infValue w k` for any `k : Nat`. -/
def valAvoidsInf : InfWitness → Value → Bool
  | .extra, v => !v.isIrrationalWitness
  | .intAbove s, .number q => !(q.den == 1 && s ≤ q.num)
  | .intBelow s, .number q => !(q.den == 1 && q.num ≤ s)
  | .decAbove s, .number q => !(q.den == 2 && 2 * s + 1 ≤ q.num)
  | .ratAbove s, .number q => !(q.den == 3 && 3 * s + 1 ≤ q.num)
  | .strAbove s, .plainLiteral str lang => !(lang == "" && s ≤ str.length)
  | .plainLang _ m, .plainLiteral _ lang => !(m + 1 ≤ lang.length)
  | .uriAbove s, .anyURI str => !(s ≤ str.length)
  | .xmlAbove s, .xmlLiteral str => !(s ≤ str.length)
  | .hexAbove s, .hexBinary bs => !(s ≤ bs.length)
  | .b64Above s, .base64Binary bs => !(s ≤ bs.length)
  | .dateAbove s _, .dateTime dt => !(Rat.ofInt s ≤ dt.epochSeconds)
  | _, _ => true

def intBoundsAcceptAbove (s : Int) (b : IntegerBounds) : Bool :=
  (b.lower.all fun lo => decide (lo ≤ s)) && b.upper.isNone

def intBoundsRejectAbove (s : Int) (b : IntegerBounds) : Bool :=
  match b.upper with
  | some hi => decide (hi < s)
  | none => false

def intBoundsAcceptBelow (s : Int) (b : IntegerBounds) : Bool :=
  b.lower.isNone && (b.upper.all fun hi => decide (s ≤ hi))

def intBoundsRejectBelow (s : Int) (b : IntegerBounds) : Bool :=
  match b.lower with
  | some lo => decide (s < lo)
  | none => false

def ratBoundsAcceptAbove (q0 : Rat) (b : WiderData.RatBounds) : Bool :=
  (b.lower.all fun lo => if lo.inclusive then decide (lo.val ≤ q0) else decide (lo.val < q0)) &&
  b.upper.isNone

def ratBoundsRejectAbove (q0 : Rat) (b : WiderData.RatBounds) : Bool :=
  match b.upper with
  | some hi => if hi.inclusive then decide (hi.val < q0) else decide (hi.val ≤ q0)
  | none => false

def natBoundsAcceptAbove (s : Nat) (b : NatBounds) : Bool :=
  decide (b.lower ≤ s) && b.upper.isNone

def natBoundsRejectAbove (s : Nat) (b : NatBounds) : Bool :=
  match b.upper with
  | some hi => decide (hi < s)
  | none => false

/-- Check whether `a` accepts `infValue w k` for every `k : Nat`. -/
def atomAcceptsInf (w : InfWitness) (a : DataRange) : Bool :=
  match a with
  | .datatype t =>
    if t == literalDatatype then true
    else match w with
      | .extra => false
      | .intAbove s => match integerBounds t with
        | some b => intBoundsAcceptAbove s b
        | none => t == owlReal || t == owlRational || t == xsd "decimal"
      | .intBelow s => match integerBounds t with
        | some b => intBoundsAcceptBelow s b
        | none => t == owlReal || t == owlRational || t == xsd "decimal"
      | .decAbove _ => t == owlReal || t == owlRational || t == xsd "decimal"
      | .ratAbove _ => t == owlReal || t == owlRational
      | .strAbove s =>
        t == xsd "string" || t == rdf "PlainLiteral" ||
        t == xsd "normalizedString" || t == xsd "token" ||
        (1 ≤ s && (t == xsd "NMTOKEN" || t == xsd "Name" || t == xsd "NCName"))
      | .plainLang _ _ => t == rdf "PlainLiteral"
      | .uriAbove _ => t == xsd "anyURI"
      | .xmlAbove _ => t == rdf "XMLLiteral"
      | .hexAbove _ => t == xsd "hexBinary"
      | .b64Above _ => t == xsd "base64Binary"
      | .dateAbove _ hasTz => t == xsd "dateTime" || (hasTz && t == xsd "dateTimeStamp")
  | .restriction t fs =>
    match w with
    | .intAbove s => match extractNumAtom (.restriction t fs) with
      | some (_, b) => intBoundsAcceptAbove s b.toIntBounds
      | none => false
    | .intBelow s => match extractNumAtom (.restriction t fs) with
      | some (_, b) => intBoundsAcceptBelow s b.toIntBounds
      | none => false
    | .decAbove s => match extractNumAtom (.restriction t fs) with
      | some (k, b) =>
        (k == .dec || k == .rat) && ratBoundsAcceptAbove (mkRat (2 * s + 1) 2) b
      | none => false
    | .ratAbove s => match extractNumAtom (.restriction t fs) with
      | some (.rat, b) => ratBoundsAcceptAbove (mkRat (3 * s + 1) 3) b
      | _ => false
    | .strAbove s =>
      (t == xsd "string" || t == rdf "PlainLiteral") &&
      match foldLenFacetBounds {} fs with
      | some b => natBoundsAcceptAbove s b
      | none => false
    | .plainLang len _ =>
      t == rdf "PlainLiteral" &&
      match foldLenFacetBounds {} fs with
      | some b => decide (b.contains len)
      | none => false
    | .uriAbove s =>
      t == xsd "anyURI" &&
      match foldLenFacetBounds {} fs with
      | some b => natBoundsAcceptAbove s b
      | none => false
    | .hexAbove s =>
      t == xsd "hexBinary" &&
      match foldLenFacetBounds {} fs with
      | some b => natBoundsAcceptAbove s b
      | none => false
    | .b64Above s =>
      t == xsd "base64Binary" &&
      match foldLenFacetBounds {} fs with
      | some b => natBoundsAcceptAbove s b
      | none => false
    | .dateAbove s hasTz =>
      (t == xsd "dateTime" || (hasTz && t == xsd "dateTimeStamp")) &&
      fs.all fun f =>
        match orderFacet f.name, decodeLiteral f.bound with
        | some .minInclusive, some (.dateTime dt) =>
          (dt.timezoneOffset.isSome == hasTz) && decide (dt.epochSeconds ≤ Rat.ofInt s)
        | some .minExclusive, some (.dateTime dt) =>
          (dt.timezoneOffset.isSome == hasTz) && decide (dt.epochSeconds < Rat.ofInt s)
        | _, _ => false
    | _ => false
  | _ => false

/-- Check whether `a` rejects `infValue w k` for every `k : Nat`. -/
def atomRejectsInf (w : InfWitness) (a : DataRange) : Bool :=
  match a with
  | .datatype t =>
    if t == literalDatatype then false
    else match w with
      | .extra => true
      | .intAbove s => match integerBounds t with
        | some b => intBoundsRejectAbove s b
        | none => !(t == owlReal || t == owlRational || t == xsd "decimal")
      | .intBelow s => match integerBounds t with
        | some b => intBoundsRejectBelow s b
        | none => !(t == owlReal || t == owlRational || t == xsd "decimal")
      | .decAbove _ => !(t == owlReal || t == owlRational || t == xsd "decimal")
      | .ratAbove _ => !(t == owlReal || t == owlRational)
      | .strAbove s =>
        if t == xsd "language" then decide (9 ≤ s)
        else !(t == xsd "string" || t == rdf "PlainLiteral" || isStringDatatype t)
      | .plainLang _ _ => t != rdf "PlainLiteral"
      | .uriAbove _ => t != xsd "anyURI"
      | .xmlAbove _ => t != rdf "XMLLiteral"
      | .hexAbove _ => t != xsd "hexBinary"
      | .b64Above _ => t != xsd "base64Binary"
      | .dateAbove _ hasTz =>
        if t == xsd "dateTime" then false
        else if t == xsd "dateTimeStamp" then !hasTz
        else true
  | .restriction t fs =>
    match w with
    | .extra => true
    | .intAbove s => match extractNumAtom (.restriction t fs) with
      | some (_, b) => intBoundsRejectAbove s b.toIntBounds
      | none => (numericBase t).isNone
    | .intBelow s => match extractNumAtom (.restriction t fs) with
      | some (_, b) => intBoundsRejectBelow s b.toIntBounds
      | none => (numericBase t).isNone
    | .decAbove s => match extractNumAtom (.restriction t fs) with
      | some (.int, _) => true
      | some (_, b) => ratBoundsRejectAbove (mkRat (2 * s + 1) 2) b
      | none => (numericBase t).isNone
    | .ratAbove s => match extractNumAtom (.restriction t fs) with
      | some (.int, _) | some (.dec, _) => true
      | some (.rat, b) => ratBoundsRejectAbove (mkRat (3 * s + 1) 3) b
      | none => (numericBase t).isNone
    | .strAbove s =>
      if !(t == xsd "string" || t == rdf "PlainLiteral" || isStringDatatype t) then true
      else if t == xsd "language" then decide (9 ≤ s)
      else match foldLenFacetBounds {} fs with
        | some b => natBoundsRejectAbove s b
        | none => false
    | .plainLang len _ =>
      if t != rdf "PlainLiteral" then true
      else match foldLenFacetBounds {} fs with
        | some b => !decide (b.contains len)
        | none => false
    | .uriAbove s =>
      if t != xsd "anyURI" then true
      else match foldLenFacetBounds {} fs with
        | some b => natBoundsRejectAbove s b
        | none => false
    | .xmlAbove _ => t != rdf "XMLLiteral"
    | .hexAbove s =>
      if t != xsd "hexBinary" then true
      else match foldLenFacetBounds {} fs with
        | some b => natBoundsRejectAbove s b
        | none => false
    | .b64Above s =>
      if t != xsd "base64Binary" then true
      else match foldLenFacetBounds {} fs with
        | some b => natBoundsRejectAbove s b
        | none => false
    | .dateAbove s hasTz =>
      if t != xsd "dateTime" && t != xsd "dateTimeStamp" then true
      else if t == xsd "dateTimeStamp" && !hasTz then true
      else fs.any fun f =>
        match orderFacet f.name, decodeLiteral f.bound with
        | some .maxInclusive, some (.dateTime dt) =>
          (dt.timezoneOffset.isSome == hasTz) && decide (dt.epochSeconds < Rat.ofInt s)
        | some .maxExclusive, some (.dateTime dt) =>
          (dt.timezoneOffset.isSome == hasTz) && decide (dt.epochSeconds ≤ Rat.ofInt s)
        | _, _ => false
  | _ => false

/-- Verified decidable check that `infValue w` is an injective sequence in `(pos, neg)` disjoint
    from `concreteVals`. -/
def infWitnessValid (concreteVals : List Value) (pos neg : List DataRange) (w : InfWitness) : Bool :=
  pos.all (atomAcceptsInf w) &&
  neg.all (atomRejectsInf w) &&
  concreteVals.all (valAvoidsInf w)

/-- Heuristic proposer for an `InfWitness` of a built-in Venn cell, always filtered through
    `infWitnessValid`. -/
def findInfWitness (concreteVals : List Value) (pos neg : List DataRange) : Option InfWitness :=
  let maxInt : Int :=
    let fromVals := concreteVals.foldl (fun m v => match v with
      | .number q => max m (Int.ofNat (q.num.natAbs + 1))
      | .dateTime dt => max m (Int.ofNat (dt.epochSeconds.num.natAbs + 1))
      | _ => m) (10 : Int)
    let fromAtoms := (pos ++ neg).foldl (fun m a => match a with
      | .datatype t => match integerBounds t with
        | some b => max (max m (b.lower.map (fun x => Int.ofNat (x.natAbs + 1)) |>.getD 0))
            (b.upper.map (fun x => Int.ofNat (x.natAbs + 1)) |>.getD 0)
        | none => m
      | .restriction _ fs => fs.foldl (fun m' f => match decodeLiteral f.bound with
          | some (.number q) => max m' (Int.ofNat (q.num.natAbs + 2))
          | some (.dateTime dt) => max m' (Int.ofNat (dt.epochSeconds.num.natAbs + 2))
          | _ => m') m
      | _ => m) fromVals
    fromAtoms
  let maxLen : Nat :=
    let fromVals := concreteVals.foldl (fun m v => match v with
      | .plainLiteral s l => max m (max s.length l.length + 1)
      | .anyURI s | .xmlLiteral s => max m (s.length + 1)
      | .hexBinary bs | .base64Binary bs => max m (bs.length + 1)
      | _ => m) 10
    let fromAtoms := (pos ++ neg).foldl (fun m a => match a with
      | .restriction _ fs => fs.foldl (fun m' f => match decodeLiteral f.bound with
          | some (.number q) => max m' (q.num.natAbs + 2)
          | _ => m') m
      | _ => m) fromVals
    fromAtoms
  let lenCands : List Nat :=
    let fromPos := pos.filterMap fun a => match a with
      | .restriction _ fs => (foldLenFacetBounds {} fs).map (·.lower)
      | _ => none
    (0 :: maxLen :: fromPos).eraseDups
  let cands : List InfWitness :=
    [.extra, .intAbove maxInt, .intBelow (-maxInt), .decAbove maxInt, .ratAbove maxInt,
     .strAbove maxLen, .uriAbove maxLen, .xmlAbove maxLen, .hexAbove maxLen, .b64Above maxLen,
     .dateAbove maxInt true, .dateAbove maxInt false] ++
    lenCands.map (fun len => .plainLang len maxLen)
  cands.find? (infWitnessValid concreteVals pos neg)

/-! ## 4. Free-datatype reification encoding -/

structure OpenCell where
  idx : Nat
  pos : List DataRange
  neg : List DataRange
  witness : Option InfWitness
  deriving DecidableEq, Repr

structure FreeReifyEnc where
  lits : List Literal
  builtinAtoms : List DataRange
  freeDTs : List IRI
  objProps : List IRI
  dataProps : List IRI
  concreteVals : List Value
  openCells : List OpenCell
  deriving Repr

def FreeReifyEnc.hasBoundedCells (enc : FreeReifyEnc) : Bool :=
  enc.openCells.any fun c => c.witness.isNone

def finiteCellCap : Nat := 64

def buildCells (litVals : List Value) (parts : List (List DataRange × List DataRange)) :
    List Value × List OpenCell :=
  let (extraVals, rawOpen) := parts.foldl (fun (acc : List Value × List (List DataRange × List DataRange)) pn =>
    let (evs, opens) := acc
    let (pos, neg) := pn
    if pos.all (· == .datatype literalDatatype) then
      (evs, (pos, neg) :: opens)
    else
      let raw := sampleWiderCell (finiteCellCap + 1) pos neg
      if raw.length ≤ finiteCellCap && raw.all (fun v => !v.isIrrationalWitness) then
        let fresh := raw.filter fun v => !litVals.contains v && !evs.contains v
        (evs ++ fresh, opens)
      else
        (evs, (pos, neg) :: opens)) ([], [])
  let concreteVals := (litVals ++ extraVals).eraseDups
  let openCells := (rawOpen.reverse.zipIdx).map fun ((pos, neg), idx) =>
    { idx := idx, pos := pos, neg := neg, witness := findInfWitness concreteVals pos neg }
  (concreteVals, openCells)

def allDistinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

def buildFreeReifyEnc (p : Problem) : Option FreeReifyEnc :=
  let dprops := p.allDataProps
  if !dprops.all (fun dp => dp != topDataProperty && dp != bottomDataProperty) then none
  else if !p.keys.all (fun k => k.dataProps.isEmpty) then none
  else if !p.rules.all (fun (r, _) => r.1 != topObjectProperty) then none
  else if !p.chains.all (fun c => c.body.all (fun r => r.1 != topObjectProperty)) then none
  else if !problemAvoidsReify p then none
  else
    let atoms := p.allDataAtoms
    if !atoms.all (fun a => isWiderExactAtom a || isFreeDatatypeAtom a) then none
    else
      let freeDTs := (atoms.filterMap fun
        | .datatype t => if t != literalDatatype && !supportedDatatype t then some t else none
        | _ => none).eraseDups
      if freeDTs.isEmpty then none
      else
        let lits := problemAllLits p
        if !lits.all (fun l => (decodeLiteral l).isSome) then none
        else
          let builtinAtoms := (atoms.filter isBuiltinNonLitAtom).eraseDups
          let litVals := (lits.filterMap decodeLiteral).eraseDups
          let parts := (prunedWiderPartitions builtinAtoms).filter fun (_, neg) =>
            !neg.contains (.datatype literalDatatype)
          let (concreteVals, openCells) := buildCells litVals parts
          let valNames := (List.range concreteVals.length).map valInd
          let cellNames := openCells.map fun c => cellCls c.idx
          if !allDistinct valNames || !allDistinct cellNames then none
          else
            some {
              lits := lits
              builtinAtoms := builtinAtoms
              freeDTs := freeDTs
              objProps := problemObjProps p
              dataProps := dprops
              concreteVals := concreteVals
              openCells := openCells }

def disjList : List Concept → Concept
  | [] => .bottom
  | [c] => c
  | c :: cs => .disj c (disjList cs)

def conjList : List Concept → Concept
  | [] => .top
  | [c] => c
  | c :: cs => .conj c (conjList cs)

def FreeReifyEnc.valIdxOf (enc : FreeReifyEnc) (v : Value) : Nat :=
  idxOfList enc.concreteVals v

def FreeReifyEnc.litIdxOf (enc : FreeReifyEnc) (l : Literal) : Nat :=
  match decodeLiteral l with
  | some v => enc.valIdxOf v
  | none => 0

def FreeReifyEnc.encodeBuiltinAtom (enc : FreeReifyEnc) (b : Bool) (a : DataRange) : Concept :=
  let valNoms := (enc.concreteVals.zipIdx).filterMap fun (v, idx) =>
    if evalWiderAtom a v == b then some (.nom (.named (valInd idx)) true) else none
  let cellLits := enc.openCells.filterMap fun c =>
    if c.pos.contains a == b then some (.lit (cellCls c.idx) true) else none
  disjList (valNoms ++ cellLits)

def FreeReifyEnc.encodeDR (enc : FreeReifyEnc) (pos : Bool) : DataRange → Concept
  | .complement r => enc.encodeDR (!pos) r
  | .intersection a b =>
    if pos then .conj (enc.encodeDR true a) (enc.encodeDR true b)
    else .disj (enc.encodeDR false a) (enc.encodeDR false b)
  | .union a b =>
    if pos then .disj (enc.encodeDR true a) (enc.encodeDR true b)
    else .conj (enc.encodeDR false a) (enc.encodeDR false b)
  | .oneOf ls =>
    let idxs := ((ls.filterMap decodeLiteral).map enc.valIdxOf).eraseDups
    if pos then disjList (idxs.map fun k => .nom (.named (valInd k)) true)
    else conjList (idxs.map fun k => .nom (.named (valInd k)) false)
  | .datatype t =>
    if t == literalDatatype then if pos then .top else .bottom
    else if !supportedDatatype t then .lit (dtCls t) pos
    else enc.encodeBuiltinAtom pos (.datatype t)
  | a => enc.encodeBuiltinAtom pos a

def FreeReifyEnc.encodeConcept (enc : FreeReifyEnc) : Concept → Concept
  | .top => .top
  | .bottom => .bottom
  | .lit a b => .lit a b
  | .nom a b => .nom a b
  | .self r b => .self r b
  | .conj a b => .conj (enc.encodeConcept a) (enc.encodeConcept b)
  | .disj a b => .disj (enc.encodeConcept a) (enc.encodeConcept b)
  | .some r c => .some r (if r.1 == topObjectProperty then .conj (.lit objCls true) (enc.encodeConcept c)
      else enc.encodeConcept c)
  | .all r c => .all r (if r.1 == topObjectProperty then .disj (.lit objCls false) (enc.encodeConcept c)
      else enc.encodeConcept c)
  | .min n r c => .min n r (if r.1 == topObjectProperty then .conj (.lit objCls true) (enc.encodeConcept c)
      else enc.encodeConcept c)
  | .max n r c => .max n r (if r.1 == topObjectProperty then .conj (.lit objCls true) (enc.encodeConcept c)
      else enc.encodeConcept c)
  | .dataSome dp d => .some (dpProp dp, false) (enc.encodeDR true d)
  | .dataAll dp d => .all (dpProp dp, false) (enc.encodeDR true d)
  | .dataValue dp l true => .some (dpProp dp, false) (.nom (.named (valInd (enc.litIdxOf l))) true)
  | .dataValue dp l false => .all (dpProp dp, false) (.nom (.named (valInd (enc.litIdxOf l))) false)
  | .dataMin n dp d => .min n (dpProp dp, false) (enc.encodeDR true d)
  | .dataMax n dp d => .max n (dpProp dp, false) (enc.encodeDR true d)

def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ pairsOf xs

def FreeReifyEnc.reifyProblem (enc : FreeReifyEnc) (p : Problem) : Problem :=
  let valNoms : List Concept :=
    (List.range enc.concreteVals.length).map fun k => .nom (.named (valInd k)) true
  let cellLits : List Concept :=
    enc.openCells.map fun c => .lit (cellCls c.idx) true
  let domainSplit : List Inclusion := [
    ⟨.conj (.lit objCls true) (.lit dataCls true), .bottom⟩,
    ⟨.top, .disj (.lit objCls true) (.lit dataCls true)⟩,
    ⟨.lit dataCls true, disjList (valNoms ++ cellLits)⟩]
  let cellSubData : List Inclusion :=
    enc.openCells.map fun c => ⟨.lit (cellCls c.idx) true, .lit dataCls true⟩
  let cellDisj : List Inclusion :=
    (pairsOf enc.openCells).map fun (c1, c2) =>
      ⟨.conj (.lit (cellCls c1.idx) true) (.lit (cellCls c2.idx) true), .bottom⟩
  let objClosure : List Inclusion :=
    enc.objProps.flatMap fun r => [
      ⟨.lit objCls true, .all (r, false) (.lit objCls true)⟩,
      ⟨.lit objCls true, .all (r, true) (.lit objCls true)⟩]
  let dpTyping : List Inclusion :=
    enc.dataProps.map fun dp => ⟨.lit objCls true, .all (dpProp dp, false) (.lit dataCls true)⟩
  let funcIncl : List Inclusion :=
    p.funcData.map fun dp => ⟨.lit objCls true, .max 1 (dpProp dp, false) .top⟩
  let rangeIncl : List Inclusion :=
    p.dataRanges.map fun (dp, d) => ⟨.lit objCls true, .all (dpProp dp, false) (enc.encodeDR true d)⟩
  let relTBox : List Inclusion :=
    p.tbox.map fun q => ⟨.conj (.lit objCls true) (enc.encodeConcept q.sub), enc.encodeConcept q.sup⟩
  let origIndTyping : List (Individual × Concept) :=
    (.named objWit, .lit objCls true) ::
    p.allIndividuals.map fun a => (a, .lit objCls true)
  let valTyping : List (Individual × Concept) :=
    (List.range enc.concreteVals.length).flatMap fun k =>
      (.named (valInd k), .lit dataCls true) ::
      enc.openCells.map fun c => (.named (valInd k), .lit (cellCls c.idx) false)
  let relCA : List (Individual × Concept) :=
    p.classAssertions.map fun (a, c) => (a, enc.encodeConcept c)
  let valDiffs : List (Individual × Individual) :=
    (pairsOf (List.range enc.concreteVals.length)).map fun (k1, k2) =>
      (.named (valInd k1), .named (valInd k2))
  let dpRules : Sabrina.ALC.RoleTheory :=
    p.subData.map fun (r, s) => ((dpProp r, false), (dpProp s, false))
  let dpDisj : List (OrientedRole × OrientedRole) :=
    p.disjointData.map fun (r, s) => ((dpProp r, false), (dpProp s, false))
  let dpOA : List (IRI × Individual × Individual) :=
    p.dataAssertions.map fun (dp, a, l) => (dpProp dp, a, .named (valInd (enc.litIdxOf l)))
  let dpNOA : List (IRI × Individual × Individual) :=
    p.negDataAssertions.map fun (dp, a, l) => (dpProp dp, a, .named (valInd (enc.litIdxOf l)))
  { tbox := domainSplit ++ cellSubData ++ cellDisj ++ objClosure ++ dpTyping ++
            funcIncl ++ rangeIncl ++ relTBox
    rules := p.rules ++ dpRules
    chains := p.chains
    chars := { p.chars with disjoint := p.chars.disjoint ++ dpDisj }
    subData := []
    disjointData := []
    funcData := []
    dataRanges := []
    keys := p.keys.map fun k =>
      { k with cls := .conj (.lit objCls true) (enc.encodeConcept k.cls), dataProps := [] }
    classAssertions := origIndTyping ++ valTyping ++ relCA
    objAssertions := p.objAssertions ++ dpOA
    negObjAssertions := p.negObjAssertions ++ dpNOA
    sameInds := p.sameInds
    diffInds := p.diffInds ++ valDiffs
    dataAssertions := []
    negDataAssertions := []
    root := .top }

/-! ## 5. Checking bounded cells against a finite model and CEGAR promotion -/

/-- Count how many worlds in `m` carry the open-cell class `cellCls c.idx`. -/
def countCellWorlds (m : SROIQDModel) (c : OpenCell) : Nat :=
  let cls := cellCls c.idx
  (m.graph.worlds.filter fun w => m.graph.atoms.contains (cls, w)).length

/-- Sample enough distinct values for a bounded open cell outside `enc.concreteVals`.
    Returns `.inr ws` when at least `need` ordinary values exist (settling SAT), or
    `.inl allCellVals` when `sampleWiderCell` exhausted the entire finite cell (triggering
    exact-finite promotion). -/
def checkBoundedCell (enc : FreeReifyEnc) (m : SROIQDModel) (c : OpenCell) :
    Option (Sum (List Value) (List Value)) :=
  let need := countCellWorlds m c
  if need == 0 then some (.inr [])
  else
    let cap := need + enc.concreteVals.length
    let raw := sampleWiderCell (cap + 1) c.pos c.neg
    let outside := raw.filter fun v => !enc.concreteVals.contains v && !v.isIrrationalWitness
    if need ≤ outside.length then some (.inr (outside.take need))
    else if raw.length ≤ cap && raw.all (fun v => !v.isIrrationalWitness) &&
            c.pos.any (· != .datatype literalDatatype) then
      some (.inl (raw.filter fun v => !enc.concreteVals.contains v))
    else none

/-- Promote a bounded open cell `c` whose full value list `freshVals` was discovered into
    exact nominals inside `enc.concreteVals`. -/
def promoteCell (enc : FreeReifyEnc) (c : OpenCell) (freshVals : List Value) : Option FreeReifyEnc :=
  let concreteVals := (enc.concreteVals ++ freshVals).eraseDups
  let remaining := (enc.openCells.filter fun c' => c'.idx != c.idx).zipIdx.map fun (c', idx) =>
    let w? := match c'.witness with
      | some w => if infWitnessValid concreteVals c'.pos c'.neg w then some w
          else findInfWitness concreteVals c'.pos c'.neg
      | none => findInfWitness concreteVals c'.pos c'.neg
    { c' with idx := idx, witness := w? }
  let valNames := (List.range concreteVals.length).map valInd
  let cellNames := remaining.map fun c' => cellCls c'.idx
  if !allDistinct valNames || !allDistinct cellNames then none
  else some { enc with concreteVals := concreteVals, openCells := remaining }

/-! ## 6. Verified decision driver (fast tableau + exact `BlockedForest` + CEGAR) -/

/-- Fast tableau check returning `(consistent, checkedFiniteModel?)`. -/
def tryTableauWithModel (p : Problem) : Option (Bool × Option SROIQDModel) :=
  let base := Limits.forProblem p
  let tryOne (lim : Limits) : Option (Bool × Option SROIQDModel) :=
    match propose p lim with
    | some (.model m) =>
      if checkConsistency p lim.worlds (.model m) then some (true, some m) else none
    | some ev@(.refutation _ _) =>
      if checkConsistency p lim.worlds ev then some (false, none) else none
    | none => none
  tryOne base <|>
    tryOne { base with worlds := max base.worlds 128, visits := max base.visits 8192 }

/-- Exact `SROIQ` decision (handling `owl:topObjectProperty` restrictions via
    `expandTopRestrictions`), returning `false` if unsatisfiable, or `true` with an optional
    checked finite folded model when satisfiable. -/
def exactDecideReified (p : Problem) : Option (Bool × Option SROIQDModel) :=
  (findRank p.rules p.chains).bind fun rank =>
    if h : p.isSROIQDWithTop rank = true then
      let rec go : (qs : List Problem) → (∀ q ∈ qs, q ∈ expandTopRestrictions p) →
          Bool × Option SROIQDModel
        | [], _ => (false, none)
        | q :: qs, hmem =>
          have hq : q.isSROIQD rank = true :=
            expandTopRestrictions_isSROIQD h q (hmem q (List.mem_cons_self ..))
          match BlockedForest.decideSROIQD hq with
          | .sat leaf =>
            let m? := (leaf.forest.foldForest).filter (checkModel p)
            (true, m?)
          | .unsat _ => go qs (fun q' hq' => hmem q' (List.mem_cons_of_mem _ hq'))
      some (go (expandTopRestrictions p) (fun _ hmem => hmem))
    else none

/-- Solve a reified encoding, promoting any bounded cell that runs out in a finite model. -/
def solveReifiedLoop (p : Problem) : Nat → FreeReifyEnc → Option Bool
  | 0, _ => none
  | fuel + 1, enc =>
    let p' := enc.reifyProblem p
    let dec? := tryTableauWithModel p' <|> exactDecideReified p'
    match dec? with
    | none => none
    | some (false, _) => some false
    | some (true, m?) =>
      if !enc.hasBoundedCells then some true
      else match m? with
        | none => none
        | some m =>
          let bounded := enc.openCells.filter fun c => c.witness.isNone
          let rec checkAll : List OpenCell → Option (Option (OpenCell × List Value))
            | [] => some none
            | c :: rest =>
              match checkBoundedCell enc m c with
              | none => none
              | some (.inr _) => checkAll rest
              | some (.inl freshVals) => some (some (c, freshVals))
          match checkAll bounded with
          | none => none
          | some none => some true
          | some (some (c, freshVals)) =>
            match promoteCell enc c freshVals with
            | none => none
            | some enc' => solveReifiedLoop p fuel enc'

/-- Exact consistency decision for an ontology with undefined datatypes (no SWRL rules). -/
def decideWithFreeDatatypes? (o : Ontology) : Option Bool :=
  (Normalize.normalizeWithDefs o).bind fun (_, p0) =>
    if p0.root == .top then
      let p := p0.lowerBottom
      (buildFreeReifyEnc p).bind fun enc =>
        solveReifiedLoop p (enc.openCells.length + 1) enc
    else none

end Sabrina.OWL2.Justification.FreeDataDecision
