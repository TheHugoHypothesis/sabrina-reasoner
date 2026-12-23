import Sabrina.Calculi.Tableau.SROIQD.Termination.BottomProperties
import Sabrina.Calculi.Tableau.SROIQD.Termination.RealObservations
import Proofs.Calculi.Tableau.SROIQD.Termination.RealObservations

/-! Exact elimination of `owl:topDataProperty` (and any data properties forced
universal by `SubDataPropertyOf(owl:topDataProperty, ...)`) over both the
standard `datatypeMap` and the Dedekind-cut `realDatatypeMap`.

Every admitted `DataRange` (`isWiderDataRange d = true`) has an interpretation-
independent cardinality across `i.Data`:
- If non-builtin elements satisfy `d` (`evalExtraDataRange d = true`), there are
  infinitely many distinct witnesses in every interpretation of both maps
  (already embedded via unused `Value.irrational (Rat.ofInt k)` codes).
- Otherwise (`evalExtraDataRange d = false`), every element of `i.Data`
  satisfying `d` lies in a Venn cell with a positive non-`rdfs:Literal` atom,
  where `sampleWiderCell` counts distinct values up to `n` exactly.

Consequently, every occurrence of `owl:topDataProperty` in class expressions
(`dataSome`, `dataAll`, `dataMin`, `dataMax`, `dataValue`), data-property
axioms (`subData`, `disjointData`, `funcData`, `dataRanges`), `HasKey`, and
positive/negative data assertions reduces exactly without losing completeness
or termination. -/

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination

/-! ### 1. Exact data-domain cardinality decider -/

/-- Truth value of an admitted `DataRange` on elements that satisfy `rdfs:Literal`
and no built-in datatype or decoded literal. -/
def evalExtraDataRange : DataRange → Bool
  | .datatype t => t == literalDatatype
  | .restriction _ _ => false
  | .oneOf _ => false
  | .complement r => !evalExtraDataRange r
  | .intersection a b => evalExtraDataRange a && evalExtraDataRange b
  | .union a b => evalExtraDataRange a || evalExtraDataRange b

def IsExtraElement {dm : DatatypeMap} (i : Interpretation dm) (y : i.Data) : Prop :=
  (∀ t, dm.builtin t → ¬ i.datatypes t y) ∧
  (∀ l, (decodeLiteral l).isSome = true → i.literalValue l ≠ y)

/-- Collect up to `n` distinct witness values satisfying `d` across all
non-universal Venn cells of `atomsOfDataRange d`. -/
def sampleDataRange (d : DataRange) (n : Nat) : List Value :=
  let atoms := atomsOfDataRange d
  let parts := vennPartitions atoms
  let raw := parts.flatMap fun (pos, neg) =>
    if !neg.contains (.datatype literalDatatype) && evalOnPartition pos d then
      sampleWiderCell n pos neg
    else []
  raw.eraseDups.take n

/-- Exact decision procedure for `AtLeast n (fun y => dataHolds i y d)` over
both `datatypeMap` and `realDatatypeMap` for any `isWiderDataRange d = true`. -/
def dataRangeHasAtLeast (d : DataRange) (n : Nat) : Bool :=
  n == 0 || evalExtraDataRange d || decide (n ≤ (sampleDataRange d n).length)

def rangeObsPoints (d : DataRange) (ws : List Value) : List Rat :=
  (atomsOfDataRange d).flatMap rationalEndpoints ++
    ws.filterMap (fun | .irrational q => some q | _ => none)

noncomputable def rangeCut (d : DataRange) (ws : List Value) (q : Rat) : IrrationalCut :=
  Classical.choose (realize_proxy q (rangeObsPoints d ws))

noncomputable def realizeForRange (d : DataRange) (ws : List Value) : Value → RealValue
  | .irrational q =>
    if DecimalValue q ∧ q.den ≠ 1 ∧ .irrational q ∈ ws then .inr (rangeCut d ws q)
    else .inl (.irrational q)
  | v => .inl v

/-! ### 3. Universal data-property closure (`SubDataPropertyOf(owl:topDataProperty, ...)`) -/

def univDataStep (subData : List (IRI × IRI)) (u : List IRI) : List IRI :=
  u ++ (subData.filterMap fun rs => if u.contains rs.1 && !u.contains rs.2 then some rs.2 else none).eraseDups

def univDataLoop (subData : List (IRI × IRI)) : Nat → List IRI → List IRI
  | 0, u => u
  | n + 1, u =>
    let u' := univDataStep subData u
    if u'.length == u.length then u else univDataLoop subData n u'

/-- Least fixed point of data properties forced universal by `subData`,
starting from `owl:topDataProperty`. -/
def univDataProps (subData : List (IRI × IRI)) : List IRI :=
  univDataLoop subData (subData.length + 1) [topDataProperty]

def substUnivData (u : List IRI) (dp : IRI) : IRI :=
  if u.contains dp then topDataProperty else dp

def substUnivDataConcept (u : List IRI) : Concept → Concept
  | .conj a b => .conj (substUnivDataConcept u a) (substUnivDataConcept u b)
  | .disj a b => .disj (substUnivDataConcept u a) (substUnivDataConcept u b)
  | .some r c => .some r (substUnivDataConcept u c)
  | .all r c => .all r (substUnivDataConcept u c)
  | .min n r c => .min n r (substUnivDataConcept u c)
  | .max n r c => .max n r (substUnivDataConcept u c)
  | .dataSome dp d => .dataSome (substUnivData u dp) d
  | .dataAll dp d => .dataAll (substUnivData u dp) d
  | .dataValue dp l b => .dataValue (substUnivData u dp) l b
  | .dataMin n dp d => .dataMin n (substUnivData u dp) d
  | .dataMax n dp d => .dataMax n (substUnivData u dp) d
  | c => c

def unsatDataProblem : Problem :=
  { tbox := [⟨.top, .bottom⟩], root := .top }

def collapseUnivDataProps (p : Problem) : Problem :=
  let u := univDataProps p.subData
  if u.contains bottomDataProperty then unsatDataProblem
  else
    { p with
      tbox := p.tbox.map fun q => ⟨substUnivDataConcept u q.sub, substUnivDataConcept u q.sup⟩
      subData := p.subData.map fun (r, s) => (substUnivData u r, substUnivData u s)
      disjointData := p.disjointData.map fun (r, s) => (substUnivData u r, substUnivData u s)
      funcData := p.funcData.map (substUnivData u)
      dataRanges := p.dataRanges.map fun (r, d) => (substUnivData u r, d)
      keys := p.keys.map fun k => { k with cls := substUnivDataConcept u k.cls, dataProps := k.dataProps.map (substUnivData u) }
      classAssertions := p.classAssertions.map fun (a, c) => (a, substUnivDataConcept u c)
      dataAssertions := p.dataAssertions.map fun (r, a, l) => (substUnivData u r, a, l)
      negDataAssertions := p.negDataAssertions.map fun (r, a, l) => (substUnivData u r, a, l)
      root := substUnivDataConcept u p.root }

def withUnivDataProps {dm : DatatypeMap} (i : Interpretation dm) (u : List IRI)
    (hnoBot : u.contains bottomDataProperty = false) : Interpretation dm where
  Object := i.Object
  objectNonempty := i.objectNonempty
  Data := i.Data
  dataNonempty := i.dataNonempty
  embedValue := i.embedValue
  embedValue_injective := i.embedValue_injective
  classes := i.classes
  objectProperties := i.objectProperties
  dataProperties := fun dp x y => if u.contains dp then True else i.dataProperties dp x y
  individuals := i.individuals
  datatypes := i.datatypes
  literalValue := i.literalValue
  lexicalAgreement := i.lexicalAgreement
  named := i.named
  namedIndividual := i.namedIndividual
  thingExt := i.thingExt
  nothingExt := i.nothingExt
  topObjectExt := i.topObjectExt
  bottomObjectExt := i.bottomObjectExt
  topDataExt := fun x y => by
    split
    · trivial
    · exact i.topDataExt x y
  bottomDataExt := fun x y => by
    simp only [hnoBot, Bool.false_eq_true, ↓reduceIte]
    exact i.bottomDataExt x y
  literalDatatypeExt := i.literalDatatypeExt
  datatypeAgreement := i.datatypeAgreement

/-! ### 4. Lowering `owl:topDataProperty` from concepts and problems -/

def isTopData (dp : IRI) : Bool := dp == topDataProperty

def lowerTopDataConcept? : Concept → Option Concept
  | .conj a b => (lowerTopDataConcept? a).bind fun a' => (lowerTopDataConcept? b).map fun b' => .conj a' b'
  | .disj a b => (lowerTopDataConcept? a).bind fun a' => (lowerTopDataConcept? b).map fun b' => .disj a' b'
  | .some r c => (lowerTopDataConcept? c).map fun c' => .some r c'
  | .all r c => (lowerTopDataConcept? c).map fun c' => .all r c'
  | .min n r c => (lowerTopDataConcept? c).map fun c' => .min n r c'
  | .max n r c => (lowerTopDataConcept? c).map fun c' => .max n r c'
  | .dataSome dp d =>
    if isTopData dp then
      if isWiderDataRange d then some (if dataRangeHasAtLeast d 1 then .top else .bottom) else none
    else some (.dataSome dp d)
  | .dataAll dp d =>
    if isTopData dp then
      if isWiderDataRange d then
        some (if dataRangeHasAtLeast (.complement d) 1 then .bottom else .top)
      else none
    else some (.dataAll dp d)
  | .dataValue dp l b =>
    if isTopData dp then some (if b then .top else .bottom)
    else some (.dataValue dp l b)
  | .dataMin n dp d =>
    if isTopData dp then
      if isWiderDataRange d then some (if dataRangeHasAtLeast d n then .top else .bottom) else none
    else some (.dataMin n dp d)
  | .dataMax n dp d =>
    if isTopData dp then
      if isWiderDataRange d then
        some (if dataRangeHasAtLeast d (n + 1) then .bottom else .top)
      else none
    else some (.dataMax n dp d)
  | c => some c

def lowerInclusion? (q : Inclusion) : Option Inclusion :=
  (lowerTopDataConcept? q.sub).bind fun s1 =>
    (lowerTopDataConcept? q.sup).map fun s2 => ⟨s1, s2⟩

def lowerKey? (k : KeyAxiom) : Option KeyAxiom :=
  (lowerTopDataConcept? k.cls).map fun c' =>
    { k with cls := c', dataProps := k.dataProps.filter (!isTopData ·) }

def lowerClassAssertion? (ac : Individual × Concept) : Option (Individual × Concept) :=
  (lowerTopDataConcept? ac.2).map fun c' => (ac.1, c')

def lowerTopDataDirect? (p : Problem) : Option Problem :=
  let topRangeGCIs : List Inclusion :=
    p.dataRanges.filterMap fun (dp, d) =>
      if isTopData dp then some ⟨.top, .dataAll topDataProperty d⟩ else none
  let otherDataRanges := p.dataRanges.filter fun (dp, _) => !isTopData dp
  let tboxIn := p.tbox ++ topRangeGCIs
  (tboxIn.mapM lowerInclusion?).bind fun tbox' =>
  (p.keys.mapM lowerKey?).bind fun keys' =>
  (p.classAssertions.mapM lowerClassAssertion?).bind fun classAssertions' =>
  (lowerTopDataConcept? p.root).map fun root' =>
    let disjForbids : List Concept := p.disjointData.filterMap fun (r, s) =>
      if isTopData r && isTopData s then some .top
      else if isTopData r then some (.dataSome s (.datatype literalDatatype))
      else if isTopData s then some (.dataSome r (.datatype literalDatatype))
      else none
    let funcForbids : List Concept := p.funcData.filterMap fun r =>
      if isTopData r then some .top else none
    let negAssertForbids : List Concept := p.negDataAssertions.filterMap fun (r, _, _) =>
      if isTopData r then some .top else none
    let extra := (disjForbids ++ funcForbids ++ negAssertForbids).map (fun c => ⟨c, .bottom⟩)
    { p with
      tbox := tbox' ++ extra
      subData := p.subData.filter fun (r, s) => !isTopData r && !isTopData s
      disjointData := p.disjointData.filter fun (r, s) => !isTopData r && !isTopData s
      funcData := p.funcData.filter (!isTopData ·)
      dataRanges := otherDataRanges
      keys := keys'
      classAssertions := classAssertions'
      dataAssertions := p.dataAssertions.filter fun (r, _, _) => !isTopData r
      negDataAssertions := p.negDataAssertions.filter fun (r, _, _) => !isTopData r
      root := root' }

def hasTopDataConcept : Concept → Bool
  | .conj a b | .disj a b => hasTopDataConcept a || hasTopDataConcept b
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => hasTopDataConcept c
  | .dataSome dp _ | .dataAll dp _ | .dataValue dp _ _ | .dataMin _ dp _ | .dataMax _ dp _ =>
    isTopData dp
  | _ => false

/-- Check whether a normalized problem mentions `owl:topDataProperty` anywhere. -/
def usesTopData (p : Problem) : Bool :=
  hasTopDataConcept p.root ||
  p.tbox.any (fun q => hasTopDataConcept q.sub || hasTopDataConcept q.sup) ||
  p.subData.any (fun (r, s) => isTopData r || isTopData s) ||
  p.disjointData.any (fun (r, s) => isTopData r || isTopData s) ||
  p.funcData.any isTopData ||
  p.dataRanges.any (fun (r, _) => isTopData r) ||
  p.keys.any (fun k => hasTopDataConcept k.cls || k.dataProps.any isTopData) ||
  p.classAssertions.any (fun (_, c) => hasTopDataConcept c) ||
  p.dataAssertions.any (fun (r, _, _) => isTopData r) ||
  p.negDataAssertions.any (fun (r, _, _) => isTopData r)

/-- Eliminate `owl:topDataProperty` (and every data property forced universal by
`subData`) from a normalized problem. Returns `some p` immediately with zero
overhead when `owl:topDataProperty` does not occur. -/
def lowerTopData? (p : Problem) : Option Problem :=
  if !usesTopData p then some p
  else lowerTopDataDirect? (collapseUnivDataProps p)

end Sabrina.OWL2.SROIQD.Termination.WiderData
