import Sabrina.Services.Rules.SWRLReduction.FastCheckSound

/-!
# Range lemmas for violated data rules

A violated rule instance speaks about the data values one model chose. Refuting it value by value
does not end when a value is only bounded (`age ≥ 18`): the next model picks the next value. The
rules built here follow from the instance and speak about whole ranges instead.

* `cutRule`: `v > w` follows from `v ≥ c` and `c > w`, so a rule that compares two data values
  gives rules that compare each with the constant `c` (`realBuiltinSem_cut`).
* `widenHead`: a head atom `q(y, v)` with `v` in a range `D` gives `y : ∃q.D`. `D` is the region of
  the chosen value: the ranges of the ontology that contain it and the complements of those that
  do not.
* `rollGround` and `tightenRule`: the compared variables then occur in one data atom each and roll
  up into restrictions, over integers when the chosen values are integers.

Every step weakens the rule (`GHolds`), so the lemmas hold wherever the rules do
(`mem_openLemmas_holds`).
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

/-! ## 1. Cutting comparisons -/

/-- Replace a comparison of two data variables by two comparisons with the value of one of them. -/
def cutAtom (lit : IRI → Option Literal) (first : Bool) : SWRLAtom → List SWRLAtom
  | .builtinAtom b [.var v, .var w] =>
    match weakOrderBuiltin? b, lit (if first then v else w) with
    | some wk, some l =>
      match decodeLiteral l with
      | some (.number _) =>
        if first then [.builtinAtom wk [.var v, .lit l], .builtinAtom b [.lit l, .var w]]
        else [.builtinAtom b [.var v, .lit l], .builtinAtom wk [.lit l, .var w]]
      | _ => [.builtinAtom b [.var v, .var w]]
    | _, _ => [.builtinAtom b [.var v, .var w]]
  | a => [a]

def cutRule (lit : IRI → Option Literal) (first : Bool) (r : SWRLRule) : SWRLRule :=
  { r with body := r.body.flatMap (cutAtom lit first) }

/-! ## 2. Widening head values to their region -/

def widenAtom (region : IRI → Option DataRange) : SWRLAtom → SWRLAtom
  | .dataPropertyAtom q y (.var v) =>
    match region v with
    | some d => .classAtom (.dataSome q d) y
    | none => .dataPropertyAtom q y (.var v)
  | a => a

def widenHead (region : IRI → Option DataRange) (r : SWRLRule) : SWRLRule :=
  { body := r.body ++ r.headDVars.filterMap fun v => (region v).map fun d => .dataRangeAtom d (.var v)
    head := r.head.map (widenAtom region) }

/-- Drop repeated body atoms: grounding two variables to one individual repeats its atoms, and
    only a data variable in a single data atom rolls up. -/
def dedupBody (r : SWRLRule) : SWRLRule := { r with body := r.body.eraseDups }

def rollGround (r : SWRLRule) : SWRLRule :=
  let r' := rollupLocalDataVars r
  if r.iVars.isEmpty && r'.iVars.isEmpty then r' else r

def tightenAtom : SWRLAtom → SWRLAtom
  | .classAtom (.dataSome p d) x => .classAtom (.dataSome p (DataModelCheck.tightenRealToInt d)) x
  | a => a

def tightenRule (r : SWRLRule) : SWRLRule := { r with body := r.body.map tightenAtom }

/-! ## 4. The ranges of the ontology -/

def classRanges : ClassExpr → List DataRange
  | .complement c | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c
  | .objectExact _ _ c => classRanges c
  | .intersection a b | .union a b => classRanges a ++ classRanges b
  | .dataSome _ d | .dataAll _ d | .dataMin _ _ d | .dataMax _ _ d | .dataExact _ _ d => [d]
  | .dataValue _ l => [.oneOf [l]]
  | .named _ | .oneOf _ | .objectValue .. | .objectSelf _ => []

def axiomRanges : Axiom → List DataRange
  | .subClassOf a b => classRanges a ++ classRanges b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap classRanges
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .hasKey c _ _ | .classAssertion c _ => classRanges c
  | .dataPropertyRange _ d => [d]
  | .negativeDataAssertion _ _ l => [.oneOf [l]]
  | _ => []

/-- Up to `cap` data ranges of the ontology that the range solver decides. -/
def ontologyRanges (o : Ontology) (cap : Nat := 32) : List DataRange :=
  ((o.flatMap axiomRanges).filter fun d => d.realFree && d.isSROIQD).eraseDups.take cap

/-- The region of `v`: the ranges that contain it and the complements of the others. -/
def regionOf (rs : List DataRange) (v : Value) : DataRange :=
  DataModelCheck.combineRanges (rs.map fun d =>
    if SROIQD.Termination.evalDataRange d v then d else .complement d)

/-! ## 5. The lemmas of a violated instance -/

/-- Range lemmas of the ground instance `r1` for the violating data values `envD`. A candidate is
    used only when its body holds in the model, which `buildViolatedDataRules` needs. -/
def instanceLemmas (m : SROIQDModel) (rs : List DataRange) (r1 : SWRLRule)
    (envD : List (IRI × Value)) : List SWRLRule :=
  let lit := fun v => (envD.lookup v).bind DataModelCheck.valueToLiteralChecked?
  let region := fun v => (envD.lookup v).map (regionOf rs)
  let ints := envD.all fun p => DataModelCheck.isIntVal p.2
  let finish := fun r =>
    let r' := rollGround (widenHead region (dedupBody r))
    if ints then tightenRule r' else r'
  ([cutRule lit true r1, cutRule lit false r1].map finish).eraseDups.flatMap fun r' =>
    if DataModelCheck.dataBodyStatus m (evalGroundAtomInModel m) envD r'.body == some true then
      (DataModelCheck.buildViolatedDataRules r' envD).getD []
    else []

/-- Range lemmas of every violated data-rule instance of `m`, those with fewer conditions first: a
    case that one of them refutes is then closed before the others split it. -/
def openLemmas (m : SROIQDModel) (rs : List DataRange) (N : List IRI) (rules : List SWRLRule) :
    List SWRLRule :=
  (((rules.filter SWRLRule.hasDVars).flatMap fun r =>
    (filteredVarAssignments m N r.body r.iVars).flatMap fun env =>
      let r1 := groundInstance r env
      ((DataModelCheck.enumDataEnvs m r1.body r1.dVars).getD []).flatMap fun envD =>
        if DataModelCheck.checkDataRule m (evalGroundAtomInModel m) r1 envD == .violated then
          instanceLemmas m rs r1 envD
        else []).eraseDups).mergeSort fun a b => a.body.length ≤ b.body.length

end Sabrina.OWL2.SWRL
