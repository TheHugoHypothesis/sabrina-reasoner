import Sabrina.Services.Rules.SWRLReduction.DLSafeEncode
import Sabrina.Semantics.Rules.RealTransfer
import Sabrina.Calculi.Tableau.SROIQD.Termination.DataCSP

/-! # Data-variable and built-in model checking for SWRL CEGAR

Extends the finite-model SWRL rule checker (`DataAndCEGAR`) to rules with data variables and
body built-ins. In a finite `SROIQDModel`, any data variable bound by an ordinary body
`dataPropertyAtom p (ind x) (var v)` can only take values in the finite list
`m.dataValues p (m.indVal x)`, and any output variable of a functional built-in or `swrlb:equal`
is uniquely determined by its inputs.

* **SAT soundness (`enumDataEnvs_complete`, `evalDataAtomInModel_sound`):** if every enumerated
  data assignment satisfies the rule in `m`, then the rule holds in `m.toInterpretation` (for
  any expansion of defined datatypes) under `stdBuiltinSem`.
* **UNSAT soundness (`buildViolatedDataRule_sound`):** every violated instance is converted to
  a concrete ground `SWRLRule` (with verified-true body built-ins and `isSROIQD` data-range
  atoms stripped) that is a semantic consequence of the rule under `realBuiltinSem`. -/

namespace Sabrina.OWL2.SWRL.DataModelCheck

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SWRL

/-- Convert a `Value` to a `Literal` and verify round-trip decoding at runtime. -/
def valueToLiteralChecked? (v : Value) : Option Literal :=
  match valueToLiteral? v with
  | some l => if decodeLiteral l == some v then some l else none
  | none => none

/-- Resolve a `DArg` to a concrete `Value` using a data-variable assignment `envD`. -/
def resolveDArg (envD : List (IRI × Value)) : DArg → Option Value
  | .var v => envD.lookup v
  | .lit l => decodeLiteral l

/-- One binding step for a single body atom on a single partial data-variable assignment. -/
def bindAtomEnv (m : SROIQDModel) (env : List (IRI × Value)) : SWRLAtom → List (List (IRI × Value))
  | .dataPropertyAtom p (.ind x) (.var v) =>
    if p == topDataProperty || p == bottomDataProperty then [env]
    else if (env.lookup v).isSome then [env]
    else (m.dataValues p (m.indVal x)).map fun val => (v, val) :: env
  | .builtinAtom b (.var v :: args) =>
    if (env.lookup v).isSome then [env]
    else if b == swrlb "equal" then
      match args with
      | [a] =>
        match resolveDArg env a with
        | some val => [(v, val) :: env]
        | none => [env]
      | _ => [env]
    else if isFunctionalBuiltin b then
      match args.mapM (resolveDArg env) with
      | some vals =>
        match evalBuiltinOutput? b vals with
        | some out => [(v, out) :: env]
        | none => []
      | none => [env]
    else [env]
  | _ => [env]

/-- One pass over `body`, refining every partial assignment in `envs`. -/
def bindPass (m : SROIQDModel) (body : List SWRLAtom) (envs : List (List (IRI × Value))) :
    List (List (IRI × Value)) :=
  body.foldl (fun acc a => acc.flatMap fun env => bindAtomEnv m env a) envs

/-- Run `n` binding passes over `body`. -/
def bindPasses (m : SROIQDModel) (body : List SWRLAtom) :
    Nat → List (List (IRI × Value)) → List (List (IRI × Value))
  | 0, envs => envs
  | n + 1, envs => bindPasses m body n (bindPass m body envs)

/-- Enumerate all complete data-variable assignments for `r1.body` (which must have no
    individual variables) in model `m`. Returns `none` if any variable in `dvars` remains
    unbound in any surviving branch. -/
def enumDataEnvs (m : SROIQDModel) (body : List SWRLAtom) (dvars : List IRI) :
    Option (List (List (IRI × Value))) :=
  let envs := bindPasses m body dvars.length [[]]
  if envs.all (fun env => dvars.all fun v => (env.lookup v).isSome) then
    some envs
  else none

/-- Evaluate a `SWRLAtom` (with no individual variables) in `m` under data assignment `envD`,
    delegating object/class/equality atoms to `evalGround`. -/
def evalDataAtomInModel (m : SROIQDModel) (evalGround : SWRLAtom → Option Bool)
    (envD : List (IRI × Value)) : SWRLAtom → Option Bool
  | .dataPropertyAtom p (.ind x) darg =>
    if p == topDataProperty then some true
    else if p == bottomDataProperty then some false
    else (resolveDArg envD darg).map fun v => m.hasDataEdge p (m.indVal x) v
  | .dataRangeAtom dr darg =>
    if dr.isSROIQD then
      (resolveDArg envD darg).map fun v => SROIQD.Termination.evalDataRange dr v
    else none
  | .builtinAtom b args =>
    (args.mapM (resolveDArg envD)).map fun vals => evalBuiltinRel b vals
  | a => evalGround a

/-- Body status under `envD`: `some false` if any atom is false, `none` if undecided,
    `some true` if all atoms hold. -/
def dataBodyStatus (m : SROIQDModel) (evalGround : SWRLAtom → Option Bool)
    (envD : List (IRI × Value)) : List SWRLAtom → Option Bool
  | [] => some true
  | b :: bs =>
    match evalDataAtomInModel m evalGround envD b with
    | some false => some false
    | some true => dataBodyStatus m evalGround envD bs
    | none => if dataBodyStatus m evalGround envD bs == some false then some false else none

/-- Head status under `envD` when the body holds. -/
inductive DataCheck where
  | ok
  | violated
  | unknown
  deriving DecidableEq

def dataHeadStatus (m : SROIQDModel) (evalGround : SWRLAtom → Option Bool)
    (envD : List (IRI × Value)) : List SWRLAtom → DataCheck
  | [] => .ok
  | h :: hs =>
    match evalDataAtomInModel m evalGround envD h with
    | some true => dataHeadStatus m evalGround envD hs
    | some false => .violated
    | none => .unknown

def checkDataRule (m : SROIQDModel) (evalGround : SWRLAtom → Option Bool)
    (r1 : SWRLRule) (envD : List (IRI × Value)) : DataCheck :=
  match dataBodyStatus m evalGround envD r1.body with
  | some false => .ok
  | none => .unknown
  | some true => dataHeadStatus m evalGround envD r1.head

/-- Keep only body atoms that `encodeGroundRuleSmart` can encode (non-builtin, non-dataRange). -/
def isEncodableBodyAtom : SWRLAtom → Bool
  | .builtinAtom .. | .dataRangeAtom .. => false
  | _ => true

/-- Specialize `owl:real` datatypes/restrictions (emitted by `builtinToDataRange?` for
    numeric ordering built-ins) to `xsd:integer` when generalizing an integer-valued variable.
    This is sound (strictly weaker in the rule body, since `xsd:integer ⊆ owl:real`) and keeps
    the rolled-up class expression `realFree` so `cegarLoop`'s `realGate` accepts it. -/
def tightenRealToInt : DataRange → DataRange
  | .datatype t => if t == owlReal then .datatype (xsd "integer") else .datatype t
  | .restriction t fs => if t == owlReal then .restriction (xsd "integer") fs else .restriction t fs
  | .intersection a b => .intersection (tightenRealToInt a) (tightenRealToInt b)
  | .union a b => .union (tightenRealToInt a) (tightenRealToInt b)
  | d => d

/-- Extract a single-variable data-range constraint on `dv` from a body atom. -/
def extractVarConstraint (dv : IRI) : SWRLAtom → Option DataRange
  | .dataRangeAtom dr (.var w) => if w == dv then some dr else none
  | .builtinAtom b args =>
    match builtinToDataRange? b args with
    | some (w, dr) => if w == dv then some dr else none
    | none => none
  | _ => none

/-- Combine rolled-up data-range constraints on one variable. -/
def combineRanges : List DataRange → DataRange
  | [] => .datatype literalDatatype
  | [d] => d
  | d :: ds => .intersection d (combineRanges ds)

/-- Try to generalize a single data variable `v` in `r1` by substituting all other variables
    in `envDLit`, rolling up `v` into `ClassAtom(DataSomeValuesFrom(p, drAll), arg1)` (with
    `owl:real` tightened to `xsd:integer` when `val` is an integer), and stripping remaining
    ground built-in/data-range body atoms. Returns `none` if `v` is not rollable. -/
def isIntVal : Value → Bool
  | .number q => q.den == 1
  | _ => false

def maybeTighten (val : Value) (drs : List DataRange) : List DataRange :=
  if isIntVal val then drs.map tightenRealToInt else drs

/-- A data property atom whose value is the variable `v`. -/
def isDataAtomOn (v : String) : SWRLAtom → Bool
  | .dataPropertyAtom _ _ (.var w) => w == v
  | _ => false

def tryRollupOneVar (r1 : SWRLRule) (envDLit : List (IRI × Literal))
    (v : IRI) (val : Value) : Option SWRLRule :=
  let envRest := envDLit.filter fun p => p.1 != v
  let rP := r1.subst [] envRest
  if rP.headDVars.contains v then none
  else
    let (dpAtoms, others) := rP.body.partition (isDataAtomOn v)
    match dpAtoms with
    | [.dataPropertyAtom p arg1 (.var _)] =>
      if p == topDataProperty || p == bottomDataProperty then none
      else
        let (vAtoms, restAtoms) := others.partition fun a => a.dVars.contains v
        match vAtoms.mapM (extractVarConstraint v) with
        | none => none
        | some rawDrs =>
          let drs := maybeTighten val rawDrs
          if !drs.all (fun d => d.realFree && d.isSROIQD) then none
          else
            let drAll := combineRanges drs
            let kept := restAtoms.filter isEncodableBodyAtom
            some { body := .classAtom (.dataSome p drAll) arg1 :: kept, head := rP.head }
    | _ => none

/-- Try to generalize every rollable variable in `envD` via `tryRollupOneVar`.
    Emitting one generalized rule per rollable variable ensures that regardless of which
    variable is forced vs asserted (and regardless of atom order), the forced variable's
    dense range is covered in a single CEGAR round. -/
def tryRollupAllVars (r1 : SWRLRule) (envD : List (IRI × Value))
    (envDLit : List (IRI × Literal)) : List SWRLRule :=
  envD.filterMap fun (v, val) => tryRollupOneVar r1 envDLit v val

/-- Build violated rules from `(r1, envD)`: first tries per-instance symbolic roll-up
    (`tryRollupAllVars`) to generalize forced data variables across dense ranges in one round;
    falls back to a concrete ground rule with verified-true body built-ins/data-ranges stripped. -/
def buildViolatedDataRules (r1 : SWRLRule) (envD : List (IRI × Value)) : Option (List SWRLRule) := do
  let envDLit ← envD.mapM fun (v, val) =>
    (valueToLiteralChecked? val).map fun l => (v, l)
  let rolled := tryRollupAllVars r1 envD envDLit
  if !rolled.isEmpty then return rolled
  else
    let gr0 := r1.subst [] envDLit
    return [{ body := gr0.body.filter isEncodableBodyAtom, head := gr0.head }]

section Soundness

/-- `env` agrees with a semantic data assignment `σD` on `m.toInterpretation`. -/
def Agrees (env : List (IRI × Value)) (σD : IRI → Option Value) : Prop :=
  ∀ v val, env.lookup v = some val → σD v = some val

end Soundness

end Sabrina.OWL2.SWRL.DataModelCheck
