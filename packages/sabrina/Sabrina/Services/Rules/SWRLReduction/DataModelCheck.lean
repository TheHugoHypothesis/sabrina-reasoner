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

theorem decodeLiteral_of_valueToLiteralChecked? {v : Value} {l : Literal}
    (h : valueToLiteralChecked? v = some l) : decodeLiteral l = some v := by
  unfold valueToLiteralChecked? at h
  cases hv : valueToLiteral? v with
  | none => simp [hv] at h
  | some l' =>
    simp only [hv] at h
    split at h
    · rename_i hdec
      cases h
      exact beq_iff_eq.mp hdec
    · cases h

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

def tryRollupOneVar (r1 : SWRLRule) (envDLit : List (IRI × Literal))
    (v : IRI) (val : Value) : Option SWRLRule :=
  let envRest := envDLit.filter fun p => p.1 != v
  let rP := r1.subst [] envRest
  if rP.headDVars.contains v then none
  else
    let (dpAtoms, others) := rP.body.partition fun
      | .dataPropertyAtom _ _ (.var w) => w == v
      | _ => false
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

/-! ### Soundness of data-assignment enumeration and evaluation -/

section Soundness

/-- `env` agrees with a semantic data assignment `σD` on `m.toInterpretation`. -/
def Agrees (env : List (IRI × Value)) (σD : IRI → Option Value) : Prop :=
  ∀ v val, env.lookup v = some val → σD v = some val

theorem agrees_nil (σD : IRI → Option Value) : Agrees [] σD := by
  intro v val h; cases h

theorem agrees_cons {env : List (IRI × Value)} {σD : IRI → Option Value} {v : IRI} {val : Value}
    (ha : Agrees env σD) (hv : σD v = some val) : Agrees ((v, val) :: env) σD := by
  intro u w h
  simp only [List.lookup] at h
  split at h
  · rename_i heq
    have : u = v := beq_iff_eq.mp heq
    subst this; cases h; exact hv
  · exact ha u w h

theorem resolveDArg_sound (defs : Normalize.DatatypeDefs) (m : SROIQDModel)
    (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none)
    {env : List (IRI × Value)} {σD : IRI → Option Value}
    (ha : Agrees env σD) {arg : DArg} {val : Value}
    (h : resolveDArg env arg = some val) :
    evalDArg (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) σD arg = some val := by
  cases arg with
  | var v => exact ha v val h
  | lit l =>
    simp only [resolveDArg] at h
    simpa [evalDArg, Normalize.withExpandedDefs, SROIQDModel.toInterpretation] using h

theorem mapM_resolveDArg_sound (defs : Normalize.DatatypeDefs) (m : SROIQDModel)
    (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none)
    {env : List (IRI × Value)} {σD : IRI → Option Value}
    (ha : Agrees env σD) : ∀ {args : List DArg} {vals : List Value},
    args.mapM (resolveDArg env) = some vals →
    args.map (evalDArg (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) σD) =
      vals.map (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi).embedValue
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | a :: as, vals, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    simp only [List.map_cons]
    rw [resolveDArg_sound defs m hlit hbi ha hv, mapM_resolveDArg_sound defs m hlit hbi ha hvs]
    rfl

theorem bindAtomEnv_complete {defs : Normalize.DatatypeDefs} {m : SROIQDModel}
    {hlit : defs.lookup literalDatatype = none}
    {hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none}
    {σI : IRI → m.graph.World} {σD : IRI → Option Value}
    {env : List (IRI × Value)} (ha : Agrees env σD) {a : SWRLAtom}
    (hhold : atomHolds stdBuiltinSem (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) σI σD a) :
    ∃ env' ∈ bindAtomEnv m env a, Agrees env' σD := by
  let j := Normalize.withExpandedDefs m.toInterpretation defs hlit hbi
  cases a with
  | dataPropertyAtom p arg1 arg2 =>
    cases arg1 with
    | var _ => exact ⟨env, by simp [bindAtomEnv], ha⟩
    | ind x =>
      cases arg2 with
      | lit _ => exact ⟨env, by simp [bindAtomEnv], ha⟩
      | var v =>
        simp only [bindAtomEnv]
        split
        · exact ⟨env, by simp, ha⟩
        · rename_i hnot
          split
          · exact ⟨env, by simp, ha⟩
          · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnot
            obtain ⟨htop, hbot⟩ := hnot
            simp only [atomHolds, evalIArg, evalDArg, htop, hbot, ↓reduceIte] at hhold
            obtain ⟨val, hσ, hedge⟩ := hhold
            refine ⟨(v, val) :: env, ?_, agrees_cons ha hσ⟩
            have hmem : val ∈ m.dataValues p (m.indVal x) := by
              simp only [SROIQDModel.hasDataEdge, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hedge
              obtain ⟨⟨dp', w', v'⟩, hde, ⟨rfl, rfl⟩, rfl⟩ := hedge
              simp only [SROIQDModel.dataValues]
              exact List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨(dp', m.indVal x, v'), hde, by simp⟩)
            exact List.mem_map.mpr ⟨val, hmem, rfl⟩
  | builtinAtom b args =>
    cases args with
    | nil => exact ⟨env, by simp [bindAtomEnv], ha⟩
    | cons a0 rest =>
      cases a0 with
      | lit _ => exact ⟨env, by simp [bindAtomEnv], ha⟩
      | var v =>
        simp only [bindAtomEnv]
        split
        · exact ⟨env, by simp, ha⟩
        · split
          · rename_i heq
            cases rest with
            | cons a1 rest' =>
              cases rest' with
              | nil =>
                cases hr : resolveDArg env a1 with
                | none => exact ⟨env, by simp [hr], ha⟩
                | some val =>
                  have ha1 := resolveDArg_sound defs m hlit hbi ha hr
                  have hb : b = swrlb "equal" := beq_iff_eq.mp heq
                  subst hb
                  simp only [atomHolds, List.map_cons, List.map_nil, stdBuiltinSem,
                    beq_self_eq_true, ↓reduceIte] at hhold
                  rw [ha1] at hhold
                  exact ⟨(v, val) :: env, by simp [hr], agrees_cons ha hhold⟩
              | cons _ _ => exact ⟨env, by simp, ha⟩
            | nil => exact ⟨env, by simp, ha⟩
          · rename_i hne_eq
            split
            · rename_i hfunc
              cases hr : rest.mapM (resolveDArg env) with
              | none => exact ⟨env, by simp, ha⟩
              | some vals =>
                have hrest := mapM_resolveDArg_sound defs m hlit hbi ha hr
                have hpred := isPredicateBuiltin_of_functional hfunc
                have hne_ne : (b == swrlb "notEqual") = false := by
                  cases h : (b == swrlb "notEqual")
                  · rfl
                  · exfalso
                    have hb : b = swrlb "notEqual" := beq_iff_eq.mp h
                    subst hb; simp [isFunctionalBuiltin, swrlb] at hfunc
                simp only [atomHolds, List.map_cons, stdBuiltinSem, hne_eq, hne_ne,
                  Bool.false_eq_true, ↓reduceIte] at hhold
                rw [hrest] at hhold
                obtain ⟨ws, hws, hrel⟩ := hhold
                cases ws with
                | nil => cases hws
                | cons out ws' =>
                  simp only [List.map] at hws
                  injection hws with h1 h2
                  have hvals : ws' = vals := by
                    clear h1 hrel hrest hr
                    induction vals generalizing ws' with
                    | nil => cases ws' <;> simp [List.map] at h2 ⊢
                    | cons x xs ih =>
                      cases ws' with
                      | nil => simp [List.map] at h2
                      | cons y ys =>
                        simp only [List.map] at h2
                        injection h2 with hxy htl
                        rw [(Option.some.inj hxy).symm, ih ys htl]
                  subst hvals
                  have hout : evalBuiltinOutput? b ws' = some out :=
                    (evalBuiltinRel_output_iff hpred).mp hrel
                  exact ⟨(v, out) :: env, by simp [hout], agrees_cons ha h1⟩
            · exact ⟨env, by simp, ha⟩
  | classAtom _ _ | dataRangeAtom _ _ | objectPropertyAtom _ _ _
  | sameIndividualAtom _ _ | differentIndividualsAtom _ _ =>
    exact ⟨env, by simp [bindAtomEnv], ha⟩

theorem bindPass_complete {defs : Normalize.DatatypeDefs} {m : SROIQDModel}
    {hlit : defs.lookup literalDatatype = none}
    {hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none}
    {σI : IRI → m.graph.World} {σD : IRI → Option Value}
    {body : List SWRLAtom}
    (hbody : ∀ a ∈ body, atomHolds stdBuiltinSem
      (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) σI σD a)
    {envs : List (List (IRI × Value))} (hex : ∃ env ∈ envs, Agrees env σD) :
    ∃ env' ∈ bindPass m body envs, Agrees env' σD := by
  unfold bindPass
  have key : ∀ (as : List SWRLAtom) (acc : List (List (IRI × Value))),
      (∀ a ∈ as, atomHolds stdBuiltinSem
        (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) σI σD a) →
      (∃ env ∈ acc, Agrees env σD) →
      ∃ env' ∈ as.foldl (fun acc a => acc.flatMap fun env => bindAtomEnv m env a) acc,
        Agrees env' σD := by
    intro as
    induction as with
    | nil => intro acc _ h; exact h
    | cons a rest ih =>
      intro acc has ⟨env, henv, ha⟩
      apply ih _ (fun b hb => has b (List.mem_cons_of_mem _ hb))
      obtain ⟨env', henv', ha'⟩ := bindAtomEnv_complete ha (has a (List.mem_cons_self ..))
      exact ⟨env', List.mem_flatMap.mpr ⟨env, henv, henv'⟩, ha'⟩
  exact key body envs hbody hex

theorem bindPasses_complete {defs : Normalize.DatatypeDefs} {m : SROIQDModel}
    {hlit : defs.lookup literalDatatype = none}
    {hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none}
    {σI : IRI → m.graph.World} {σD : IRI → Option Value}
    {body : List SWRLAtom}
    (hbody : ∀ a ∈ body, atomHolds stdBuiltinSem
      (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) σI σD a) :
    ∀ (n : Nat) (envs : List (List (IRI × Value))),
      (∃ env ∈ envs, Agrees env σD) →
      ∃ env' ∈ bindPasses m body n envs, Agrees env' σD
  | 0, envs, hex => hex
  | n + 1, envs, hex => bindPasses_complete hbody n _ (bindPass_complete hbody hex)

theorem enumDataEnvs_complete {defs : Normalize.DatatypeDefs} {m : SROIQDModel}
    {hlit : defs.lookup literalDatatype = none}
    {hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none}
    {σI : IRI → m.graph.World} {σD : IRI → Option Value}
    {body : List SWRLAtom} {dvars : List IRI} {envs : List (List (IRI × Value))}
    (he : enumDataEnvs m body dvars = some envs)
    (hbody : ∀ a ∈ body, atomHolds stdBuiltinSem
      (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) σI σD a) :
    ∃ env ∈ envs, Agrees env σD := by
  unfold enumDataEnvs at he
  dsimp only at he
  split at he
  · cases he
    exact bindPasses_complete hbody dvars.length [[]] ⟨[], by simp, agrees_nil σD⟩
  · cases he

theorem evalDataAtomInModel_sound {defs : Normalize.DatatypeDefs} {m : SROIQDModel}
    {hlit : defs.lookup literalDatatype = none}
    {hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none}
    {evalGround : SWRLAtom → Option Bool}
    (hground : ∀ a res σI σD, evalGround a = some res →
      (res = true ↔ atomHolds stdBuiltinSem
        (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) σI σD a))
    {env : List (IRI × Value)} {σI : IRI → m.graph.World} {σD : IRI → Option Value}
    (ha : Agrees env σD) {a : SWRLAtom} {res : Bool}
    (he : evalDataAtomInModel m evalGround env a = some res) :
    res = true ↔ atomHolds stdBuiltinSem
      (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) σI σD a := by
  let j := Normalize.withExpandedDefs m.toInterpretation defs hlit hbi
  cases a with
  | dataPropertyAtom p arg1 arg2 =>
    cases arg1 with
    | var _ => exact hground _ res σI σD he
    | ind x =>
      simp only [evalDataAtomInModel] at he
      split at he
      · rename_i htop
        have hteq : p = topDataProperty := beq_iff_eq.mp htop
        cases he; subst hteq
        simp [atomHolds]
      · rename_i htop
        split at he
        · rename_i hbot
          have hbeq : p = bottomDataProperty := beq_iff_eq.mp hbot
          cases he; subst hbeq
          have hne : bottomDataProperty ≠ topDataProperty := by decide
          simp [atomHolds, hne]
        · rename_i hbot
          obtain ⟨val, hres, rfl⟩ := Option.map_eq_some_iff.mp he
          have hval := resolveDArg_sound defs m hlit hbi ha hres
          have hnt : p ≠ topDataProperty := fun h => htop (beq_iff_eq.mpr h)
          have hnb : p ≠ bottomDataProperty := fun h => hbot (beq_iff_eq.mpr h)
          simp only [atomHolds, evalIArg, hval, Normalize.withExpandedDefs,
            SROIQDModel.toInterpretation, hnt, hnb, ↓reduceIte]
          exact ⟨fun hm => ⟨val, rfl, hm⟩, fun ⟨w, hw, hm⟩ => (Option.some.inj hw) ▸ hm⟩
  | dataRangeAtom dr darg =>
    simp only [evalDataAtomInModel] at he
    split at he
    · rename_i hsroiqd
      obtain ⟨val, hres, rfl⟩ := Option.map_eq_some_iff.mp he
      have hval := resolveDArg_sound defs m hlit hbi ha hres
      simp only [atomHolds, hval]
      exact SROIQD.Termination.evalDataRange_iff hsroiqd j val
    · cases he
  | builtinAtom b args =>
    simp only [evalDataAtomInModel] at he
    obtain ⟨vals, hres, rfl⟩ := Option.map_eq_some_iff.mp he
    have hvals := mapM_resolveDArg_sound defs m hlit hbi ha hres
    simp only [atomHolds, hvals]
    exact (stdBuiltinSem_values_iff j b vals).symm
  | classAtom _ _ | objectPropertyAtom _ _ _
  | sameIndividualAtom _ _ | differentIndividualsAtom _ _ =>
    exact hground _ res σI σD he

theorem dataBodyStatus_false {m : SROIQDModel} {evalGround : SWRLAtom → Option Bool}
    {env : List (IRI × Value)} : ∀ {bs : List SWRLAtom},
    dataBodyStatus m evalGround env bs = some false →
    ∃ b ∈ bs, evalDataAtomInModel m evalGround env b = some false
  | [], h => by simp [dataBodyStatus] at h
  | b :: bs, h => by
    unfold dataBodyStatus at h
    cases he : evalDataAtomInModel m evalGround env b with
    | some v =>
      cases v with
      | false => exact ⟨b, List.mem_cons_self .., he⟩
      | true =>
        simp only [he] at h
        obtain ⟨x, hx, hf⟩ := dataBodyStatus_false h
        exact ⟨x, List.mem_cons_of_mem _ hx, hf⟩
    | none =>
      simp only [he] at h
      split at h
      · rename_i hrest
        obtain ⟨x, hx, hf⟩ := dataBodyStatus_false (beq_iff_eq.mp hrest)
        exact ⟨x, List.mem_cons_of_mem _ hx, hf⟩
      · cases h

theorem dataBodyStatus_true {m : SROIQDModel} {evalGround : SWRLAtom → Option Bool}
    {env : List (IRI × Value)} : ∀ {bs : List SWRLAtom},
    dataBodyStatus m evalGround env bs = some true →
    ∀ b ∈ bs, evalDataAtomInModel m evalGround env b = some true
  | [], _ => fun _ h => by cases h
  | b :: bs, h => by
    unfold dataBodyStatus at h
    cases he : evalDataAtomInModel m evalGround env b with
    | some v =>
      cases v with
      | false => simp [he] at h
      | true =>
        simp only [he] at h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact he
        · exact dataBodyStatus_true h x hx
    | none =>
      simp only [he] at h
      split at h <;> cases h

theorem dataHeadStatus_ok {m : SROIQDModel} {evalGround : SWRLAtom → Option Bool}
    {env : List (IRI × Value)} : ∀ {hs : List SWRLAtom},
    dataHeadStatus m evalGround env hs = .ok →
    ∀ a ∈ hs, evalDataAtomInModel m evalGround env a = some true
  | [], _ => fun _ h => by cases h
  | a :: hs, h => by
    unfold dataHeadStatus at h
    cases he : evalDataAtomInModel m evalGround env a with
    | some v =>
      cases v with
      | true =>
        simp only [he] at h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact he
        · exact dataHeadStatus_ok h x hx
      | false => simp [he] at h
    | none => simp [he] at h

/-- If `enumDataEnvs` succeeds and every enumerated assignment passes `checkDataRule = .ok`,
    then `r1` holds for every data assignment `σD` in `modelInterp m defs hlit hbi`. -/
theorem dataRule_ok_sound {defs : Normalize.DatatypeDefs} {m : SROIQDModel}
    {hlit : defs.lookup literalDatatype = none}
    {hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none}
    {evalGround : SWRLAtom → Option Bool}
    (hground : ∀ a res σI σD, evalGround a = some res →
      (res = true ↔ atomHolds stdBuiltinSem
        (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) σI σD a))
    {r1 : SWRLRule} {envs : List (List (IRI × Value))}
    (henum : enumDataEnvs m r1.body r1.dVars = some envs)
    (hok : ∀ env ∈ envs, checkDataRule m evalGround r1 env = .ok)
    (σI : IRI → m.graph.World) (σD : IRI → Option Value)
    (hbody : ∀ a ∈ r1.body, atomHolds stdBuiltinSem
      (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) σI σD a) :
    ∀ a ∈ r1.head, atomHolds stdBuiltinSem
      (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) σI σD a := by
  obtain ⟨env, henv, ha⟩ := enumDataEnvs_complete henum hbody
  have hck := hok env henv
  unfold checkDataRule at hck
  cases hb : dataBodyStatus m evalGround env r1.body with
  | none => simp [hb] at hck
  | some bb =>
    cases bb with
    | false =>
      obtain ⟨b, hbm, hbf⟩ := dataBodyStatus_false hb
      have := (evalDataAtomInModel_sound hground ha hbf).mpr (hbody b hbm)
      cases this
    | true =>
      simp only [hb] at hck
      have hh := dataHeadStatus_ok hck
      intro a hmem
      exact (evalDataAtomInModel_sound hground ha (hh a hmem)).mp rfl

/-! ### Soundness of violated ground rule extraction under `realBuiltinSem` -/

private theorem realFree_of_isExactAtomic' {d : DataRange}
    (h : isExactAtomicDataRange d = true) : d.realFree = true := by
  cases d with
  | datatype t =>
    simp only [DataRange.realFree, bne_iff_ne, ne_eq]
    intro heq; subst heq; exact absurd h (by decide)
  | restriction t fs =>
    simp only [DataRange.realFree, bne_iff_ne, ne_eq]
    intro heq; subst heq
    simp only [isExactAtomicDataRange, Bool.and_eq_true] at h
    exact absurd h.1 (by decide)
  | oneOf _ => rfl
  | complement _ | intersection _ _ | union _ _ => cases h

private theorem realFree_of_isSROIQD' {d : DataRange} (h : d.isSROIQD = true) :
    d.realFree = true := by
  induction d with
  | complement r ih => exact ih h
  | intersection a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨iha ha, ihb hb⟩
  | union a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨iha ha, ihb hb⟩
  | datatype _ | restriction _ _ | oneOf _ => exact realFree_of_isExactAtomic' h

private theorem lookup_mapM_checked {envD : List (IRI × Value)} {envDLit : List (IRI × Literal)}
    (hmap : envD.mapM (fun (v, val) => (valueToLiteralChecked? val).map fun l => (v, l)) = some envDLit)
    {v : IRI} {val : Value} (hlook : envD.lookup v = some val) :
    ∃ l, envDLit.lookup v = some l ∧ decodeLiteral l = some val := by
  induction envD generalizing envDLit with
  | nil => cases hlook
  | cons p rest ih =>
    obtain ⟨u, w⟩ := p
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hmap
    obtain ⟨p', hp', rest', hrest', rfl⟩ := hmap
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hp'
    simp only [List.lookup] at hlook ⊢
    split at hlook
    · cases hlook
      exact ⟨l, rfl, decodeLiteral_of_valueToLiteralChecked? hl⟩
    · exact ih hrest' hlook

private theorem resolveDArg_real_lit {envD : List (IRI × Value)} {envDLit : List (IRI × Literal)}
    (hmap : envD.mapM (fun (v, val) => (valueToLiteralChecked? val).map fun l => (v, l)) = some envDLit)
    (j : Interpretation realDatatypeMap) (σD : IRI → j.Data)
    {arg : DArg} {val : Value} (hres : resolveDArg envD arg = some val) :
    evalDArg j σD (arg.subst envDLit) = j.embedValue (.inl val) ∧ val.proper := by
  cases arg with
  | var v =>
    obtain ⟨l, hl, hdec⟩ := lookup_mapM_checked hmap hres
    simp only [DArg.subst, hl, evalDArg]
    exact ⟨j.lexicalAgreement l (.inl val) (realDatatypeMap_lexical l val hdec),
      ⟨decodeLiteral_not_witness hdec, _, (datatypeMap.lexical_typed l val hdec).2⟩⟩
  | lit l =>
    simp only [resolveDArg] at hres
    simp only [DArg.subst, evalDArg]
    exact ⟨j.lexicalAgreement l (.inl val) (realDatatypeMap_lexical l val hres),
      ⟨decodeLiteral_not_witness hres, _, (datatypeMap.lexical_typed l val hres).2⟩⟩

private theorem mapM_resolveDArg_real_lit {envD : List (IRI × Value)} {envDLit : List (IRI × Literal)}
    (hmap : envD.mapM (fun (v, val) => (valueToLiteralChecked? val).map fun l => (v, l)) = some envDLit)
    (j : Interpretation realDatatypeMap) (σD : IRI → j.Data) :
    ∀ {args : List DArg} {vals : List Value},
    args.mapM (resolveDArg envD) = some vals →
    (args.map (DArg.subst envDLit)).map (evalDArg j σD) =
      vals.map (fun v => j.embedValue (.inl v)) ∧
    (∀ v ∈ vals, ∃ t, valueSpace t v)
  | [], [], _ => ⟨rfl, fun _ h => by cases h⟩
  | [], _ :: _, h => by simp at h
  | a :: as, vals, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    obtain ⟨h1, hprop⟩ := resolveDArg_real_lit hmap j σD hv
    obtain ⟨h2, hts⟩ := mapM_resolveDArg_real_lit hmap j σD hvs
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons]
      rw [h1, h2]
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hprop.2
      · exact hts w hw

private theorem valueSpace_int_to_real {v : Value} (h : valueSpace (xsd "integer") v) :
    valueSpace owlReal v := by
  obtain ⟨z, rfl⟩ := (valueSpace_integer_iff v).mp h
  exact (valueSpace_real_iff _).mpr (.inl ⟨z, rfl⟩)

private theorem realValueSpace_int_to_real {v : RealValue}
    (h : realValueSpace (xsd "integer") v) : realValueSpace owlReal v := by
  cases v with
  | inl v => exact ⟨h.1, valueSpace_int_to_real h.2⟩
  | inr _ => exact rfl

private theorem realFacetSpace_int_to_real {f : IRI} {b v : RealValue}
    (h : realFacetSpace (xsd "integer") f b v) : realFacetSpace owlReal f b v := by
  have notInt : ∀ {w : Value}, valueSpace (xsd "integer") w → ∃ q, w = .number q := by
    intro w hw; obtain ⟨z, rfl⟩ := (valueSpace_integer_iff w).mp hw; exact ⟨z, rfl⟩
  cases b with
  | inl b =>
    cases v with
    | inl v =>
      obtain ⟨hnw, hfs⟩ := h
      refine ⟨hnw, ?_⟩
      cases b with
      | number b =>
        cases v with
        | number v => exact ⟨valueSpace_int_to_real hfs.1, hfs.2⟩
        | irrational _ => exact ⟨valueSpace_int_to_real hfs.1, hfs.2⟩
        | plainLiteral _ _ | anyURI _ | hexBinary _ | base64Binary _ =>
          obtain ⟨_, hv⟩ := notInt hfs.2.2.1; cases hv
        | boolean _ | float _ | double _ | dateTime _ | xmlLiteral _ => exact False.elim hfs
      | float _ =>
        cases v with
        | float _ => obtain ⟨_, hv⟩ := notInt hfs.1; cases hv
        | _ => exact False.elim hfs
      | double _ =>
        cases v with
        | double _ => obtain ⟨_, hv⟩ := notInt hfs.1; cases hv
        | _ => exact False.elim hfs
      | dateTime _ =>
        cases v with
        | dateTime _ => obtain ⟨_, hv⟩ := notInt hfs.1; cases hv
        | _ => exact False.elim hfs
      | plainLiteral _ _ =>
        cases v with
        | plainLiteral _ _ | anyURI _ => obtain ⟨_, hv⟩ := notInt hfs.2.1; cases hv
        | _ => simp [facetSpace] at hfs
      | boolean _ | anyURI _ | hexBinary _ | base64Binary _ | xmlLiteral _ | irrational _ =>
        cases v <;> exact False.elim hfs
    | inr c =>
      cases b <;> simp only [realFacetSpace] at h
      exact absurd h.1 (by decide)
  | inr c =>
    cases v with
    | inl v =>
      cases v <;> simp only [realFacetSpace] at h
      exact absurd h.1 (by decide)
    | inr c' =>
      simp only [realFacetSpace] at h
      exact absurd h.1 (by decide)

private theorem tightenRealToInt_imp (j : Interpretation realDatatypeMap) :
    ∀ (d : DataRange) (y : j.Data), dataHolds j y (tightenRealToInt d) → dataHolds j y d
  | .datatype t, y, h => by
    simp only [tightenRealToInt] at h
    split at h
    · rename_i ht
      have hteq : t = owlReal := beq_iff_eq.mp ht
      subst hteq
      have hbi_int : realDatatypeMap.builtin (xsd "integer") := by
        show supportedDatatype (xsd "integer") = true; decide
      have hbi_real : realDatatypeMap.builtin owlReal := by
        show supportedDatatype owlReal = true; decide
      obtain ⟨v, hv, rfl⟩ := (j.datatypeAgreement (xsd "integer") hbi_int y).mp h
      exact (j.datatypeAgreement owlReal hbi_real _).mpr ⟨v, realValueSpace_int_to_real hv, rfl⟩
    · exact h
  | .restriction t fs, y, h => by
    simp only [tightenRealToInt] at h
    split at h
    · rename_i ht
      have hteq : t = owlReal := beq_iff_eq.mp ht
      subst hteq
      have hbi_int : realDatatypeMap.builtin (xsd "integer") := by
        show supportedDatatype (xsd "integer") = true; decide
      have hbi_real : realDatatypeMap.builtin owlReal := by
        show supportedDatatype owlReal = true; decide
      obtain ⟨hdt, hfs⟩ := h
      obtain ⟨v, hv, rfl⟩ := (j.datatypeAgreement (xsd "integer") hbi_int y).mp hdt
      refine ⟨(j.datatypeAgreement owlReal hbi_real _).mpr ⟨v, realValueSpace_int_to_real hv, rfl⟩, ?_⟩
      intro f hf
      obtain ⟨bv, w, hlex, hrel, heq⟩ := hfs f hf
      exact ⟨bv, w, hlex, realFacetSpace_int_to_real hrel, heq⟩
    · exact h
  | .intersection a b, y, h =>
    ⟨tightenRealToInt_imp j a y h.1, tightenRealToInt_imp j b y h.2⟩
  | .union a b, y, h =>
    h.elim (fun ha => .inl (tightenRealToInt_imp j a y ha))
      (fun hb => .inr (tightenRealToInt_imp j b y hb))
  | .complement _, _, h => h
  | .oneOf _, _, h => h

private theorem extractVarConstraint_real_sound (j : Interpretation realDatatypeMap)
    (σI : IRI → j.Object) (σD : IRI → j.Data) {v : IRI} {a : SWRLAtom} {dr : DataRange}
    (he : extractVarConstraint v a = some dr) (hd : dataHolds j (σD v) dr) :
    atomHolds realBuiltinSem j σI σD a := by
  cases a with
  | dataRangeAtom dr' darg =>
    cases darg with
    | lit _ => simp [extractVarConstraint] at he
    | var w =>
      simp only [extractVarConstraint] at he
      split at he
      · rename_i hw
        have hweq : w = v := beq_iff_eq.mp hw
        cases he; subst hweq
        exact hd
      · cases he
  | builtinAtom b args =>
    simp only [extractVarConstraint] at he
    cases hb : builtinToDataRange? b args with
    | none => simp [hb] at he
    | some p =>
      obtain ⟨w, dr'⟩ := p
      simp only [hb] at he
      split at he
      · rename_i hw
        have hweq : w = v := beq_iff_eq.mp hw
        cases he; subst hweq
        exact (builtinToDataRange_real_iff j σI σD hb).mpr hd
      · cases he
  | classAtom _ _ | objectPropertyAtom _ _ _ | dataPropertyAtom _ _ _
  | sameIndividualAtom _ _ | differentIndividualsAtom _ _ =>
    simp [extractVarConstraint] at he

private theorem combineRanges_holds (j : Interpretation realDatatypeMap) (y : j.Data) :
    ∀ {drs : List DataRange}, dataHolds j y (combineRanges drs) → ∀ d ∈ drs, dataHolds j y d
  | [], _, _, hd => by cases hd
  | [d], h, d', hd' => by
    simp only [List.mem_singleton] at hd'; subst hd'; exact h
  | d :: d2 :: rest, h, d', hd' => by
    simp only [combineRanges, dataHolds] at h
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact h.1
    · exact combineRanges_holds j y h.2 d' hd'

private theorem atomHolds_dVars_irrel {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (j : Interpretation dm) (σI : IRI → j.Object) (σD₁ σD₂ : IRI → j.Data)
    {a : SWRLAtom} (h : ∀ u ∈ a.dVars, σD₁ u = σD₂ u) :
    atomHolds bSem j σI σD₁ a ↔ atomHolds bSem j σI σD₂ a := by
  have hdarg : ∀ (d : DArg), (∀ u ∈ d.vars, σD₁ u = σD₂ u) → evalDArg j σD₁ d = evalDArg j σD₂ d := by
    intro d hd
    cases d with
    | lit _ => rfl
    | var u => exact hd u (by simp [DArg.vars])
  cases a with
  | classAtom _ _ | objectPropertyAtom _ _ _ | sameIndividualAtom _ _ | differentIndividualsAtom _ _ =>
    rfl
  | dataRangeAtom dr darg =>
    simp only [atomHolds, hdarg darg h]
  | dataPropertyAtom p arg1 darg =>
    simp only [atomHolds, hdarg darg h]
  | builtinAtom b args =>
    have hmap : args.map (evalDArg j σD₁) = args.map (evalDArg j σD₂) := by
      apply List.map_congr_left
      intro d hd
      apply hdarg d
      intro u hu
      apply h u
      simp only [SWRLAtom.dVars, List.mem_eraseDups, List.mem_flatMap]
      exact ⟨d, hd, hu⟩
    simp only [atomHolds, hmap]

private theorem lookup_filter_ne {α : Type} (l : List (IRI × α)) (v u : IRI) (hne : u ≠ v) :
    (l.filter fun p => p.1 != v).lookup u = l.lookup u := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, val⟩ := p
    simp only [List.filter_cons]
    by_cases hkv : k = v
    · subst hkv
      have hbf : (k != k) = false := by simp
      have hne' : (u == k) = false := beq_false_of_ne hne
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.lookup, hne']
      exact ih
    · have hbt : (k != v) = true := bne_iff_ne.mpr hkv
      simp only [hbt, ↓reduceIte, List.lookup]
      split
      · rfl
      · exact ih

private theorem darg_subst_filter_ne (env : List (IRI × Literal)) (v : IRI) (d : DArg)
    (hnot : v ∉ d.vars) :
    d.subst (env.filter fun p => p.1 != v) = d.subst env := by
  cases d with
  | lit _ => rfl
  | var u =>
    have hne : u ≠ v := fun h => hnot (by simp [DArg.vars, h])
    simp only [DArg.subst, lookup_filter_ne env v u hne]

private theorem atom_subst_filter_ne (env : List (IRI × Literal)) (v : IRI) (a : SWRLAtom)
    (hnot : v ∉ a.dVars) :
    a.subst [] (env.filter fun p => p.1 != v) = a.subst [] env := by
  cases a with
  | classAtom _ _ | objectPropertyAtom _ _ _ | sameIndividualAtom _ _ | differentIndividualsAtom _ _ =>
    rfl
  | dataRangeAtom dr darg =>
    simp only [SWRLAtom.subst, darg_subst_filter_ne env v darg hnot]
  | dataPropertyAtom p arg1 darg =>
    simp only [SWRLAtom.subst, darg_subst_filter_ne env v darg hnot]
  | builtinAtom b args =>
    simp only [SWRLAtom.subst]
    congr 1
    apply List.map_congr_left
    intro d hd
    apply darg_subst_filter_ne env v d
    intro hv
    apply hnot
    simp only [SWRLAtom.dVars, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨d, hd, hv⟩

private theorem darg_not_mem_subst_of_not_mem {env : List (IRI × Literal)} {v : IRI} {d : DArg}
    (hnot : v ∉ (d.subst env).vars) (hself : env.lookup v = none) : v ∉ d.vars := by
  cases d with
  | lit _ => simp [DArg.vars]
  | var u =>
    intro hu
    have heq : v = u := by simpa [DArg.vars] using hu
    subst heq
    simp [DArg.subst, hself, DArg.vars] at hnot

private theorem atom_not_mem_subst_of_not_mem {env : List (IRI × Literal)} {v : IRI} {a : SWRLAtom}
    (hnot : v ∉ (a.subst [] env).dVars) (hself : env.lookup v = none) : v ∉ a.dVars := by
  cases a with
  | classAtom _ _ | objectPropertyAtom _ _ _ | sameIndividualAtom _ _ | differentIndividualsAtom _ _ =>
    simp [SWRLAtom.dVars]
  | dataRangeAtom dr darg =>
    exact darg_not_mem_subst_of_not_mem hnot hself
  | dataPropertyAtom p arg1 darg =>
    exact darg_not_mem_subst_of_not_mem hnot hself
  | builtinAtom b args =>
    intro hv
    simp only [SWRLAtom.dVars, List.mem_eraseDups, List.mem_flatMap] at hv
    obtain ⟨d, hd, hvd⟩ := hv
    have hnotd : v ∉ (d.subst env).vars := fun h => by
      apply hnot
      simp only [SWRLAtom.subst, SWRLAtom.dVars, List.mem_eraseDups, List.mem_flatMap]
      exact ⟨d.subst env, List.mem_map_of_mem hd, h⟩
    exact darg_not_mem_subst_of_not_mem hnotd hself hvd

private theorem lookup_filter_self_none {α : Type} (l : List (IRI × α)) (v : IRI) :
    (l.filter fun p => p.1 != v).lookup v = none := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, val⟩ := p
    simp only [List.filter_cons]
    by_cases hkv : k = v
    · subst hkv; simp [ih]
    · have hbt : (k != v) = true := bne_iff_ne.mpr hkv
      have hbf : (v == k) = false := beq_false_of_ne (Ne.symm hkv)
      simp only [hbt, ↓reduceIte, List.lookup, hbf]
      exact ih

private theorem mapM_mem_of_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], [], _, _, hx => by cases hx
  | [], _ :: _, h, _, _ => by simp at h
  | x0 :: xs, ys, h, x, hx => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y0, hy0, ys', hys', rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y0, List.mem_cons_self .., hy0⟩
    · obtain ⟨y, hy, hfx⟩ := mapM_mem_of_mem hys' x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hfx⟩

private theorem findSome?_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {y : β}, xs.findSome? f = some y → ∃ x ∈ xs, f x = some y
  | [], _, h => by simp at h
  | x :: xs, y, h => by
    simp only [List.findSome?] at h
    cases hf : f x with
    | some z =>
      simp only [hf, Option.some.injEq] at h
      subst h; exact ⟨x, List.mem_cons_self .., hf⟩
    | none =>
      simp only [hf] at h
      obtain ⟨x', hx', hfx'⟩ := findSome?_mem h
      exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩

private theorem tryRollupOneVar_sound {m : SROIQDModel} {evalGround : SWRLAtom → Option Bool}
    {r1 gr : SWRLRule} {envD : List (IRI × Value)} {envDLit : List (IRI × Literal)}
    {v : IRI} {val : Value}
    (hmap : envD.mapM (fun (u, w) => (valueToLiteralChecked? w).map fun l => (u, l)) = some envDLit)
    (hbody : dataBodyStatus m evalGround envD r1.body = some true)
    (hroll : tryRollupOneVar r1 envDLit v val = some gr)
    (j : Interpretation realDatatypeMap)
    (hr1 : ∀ σI σD, (∀ a ∈ r1.body, atomHolds realBuiltinSem j σI σD a) →
      ∀ a ∈ r1.head, atomHolds realBuiltinSem j σI σD a) :
    ∀ σI σD, (∀ a ∈ gr.body, atomHolds realBuiltinSem j σI σD a) →
      ∀ a ∈ gr.head, atomHolds realBuiltinSem j σI σD a := by
  unfold tryRollupOneVar at hroll
  dsimp only at hroll
  let envRest := envDLit.filter fun p => p.1 != v
  let rP := r1.subst [] envRest
  by_cases hhd : rP.headDVars.contains v = true
  · simp at hroll; exact absurd (List.contains_iff_mem.mp hhd) hroll.1
  simp only [show (r1.subst [] (envDLit.filter fun p => p.1 != v)).headDVars.contains v = false from
    Bool.eq_false_iff.mpr hhd, Bool.false_eq_true, ↓reduceIte] at hroll
  split at hroll
  · rename_i p arg1 w' hdpEq
    split at hroll
    · simp at hroll
    rename_i hpb
    cases hraw : (((r1.subst [] (envDLit.filter fun p => p.1 != v)).body.partition fun
        | .dataPropertyAtom _ _ (.var w) => w == v | _ => false).2.partition
        fun a => a.dVars.contains v).1.mapM (extractVarConstraint v) with
    | none => simp only [hraw] at hroll; cases hroll
    | some rawDrs =>
      simp only [hraw] at hroll
      split at hroll
      · simp at hroll
      rename_i hdrsOk
      cases hroll
      intro σI σD hgrBody a ha
      have hds : atomHolds realBuiltinSem j σI σD (.classAtom (.dataSome p (combineRanges
          (maybeTighten val rawDrs))) arg1) :=
        hgrBody _ (List.mem_cons_self ..)
      obtain ⟨y, hyProp, hyRange⟩ := hds
      let σD' : IRI → j.Data := fun u => if u == v then y else σD u
      have hheadIrrel : ∀ b ∈ rP.head, atomHolds realBuiltinSem j σI σD' b ↔
          atomHolds realBuiltinSem j σI σD b := by
        intro b hb
        apply atomHolds_dVars_irrel
        intro u hu
        have hne : u ≠ v := by
          intro heq; subst heq
          apply hhd
          simp only [List.contains_iff_mem, SWRLRule.headDVars, List.mem_eraseDups, List.mem_flatMap]
          exact ⟨b, hb, hu⟩
        simp [σD', hne]
      rw [← hheadIrrel a ha]
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
      rw [atomHolds_subst_iff]
      apply hr1 (applyEnvI j [] σI) (applyEnvD j envRest σD') _ a0 ha0
      intro b0 hb0
      rw [← atomHolds_subst_iff]
      have hbP : b0.subst [] envRest ∈ rP.body := List.mem_map_of_mem hb0
      have hpart1 : b0.subst [] envRest ∈ (rP.body.partition fun
          | .dataPropertyAtom _ _ (.var w) => w == v | _ => false).1 ∨
        b0.subst [] envRest ∈ (rP.body.partition fun
          | .dataPropertyAtom _ _ (.var w) => w == v | _ => false).2 := by
        simp only [List.partition_eq_filter_filter, List.mem_filter]
        by_cases hc : (match b0.subst [] envRest with
          | .dataPropertyAtom _ _ (.var w) => w == v | _ => false) = true
        · exact .inl ⟨hbP, hc⟩
        · exact .inr ⟨hbP, by simpa using hc⟩
      rcases hpart1 with hdp | hoth
      · rw [hdpEq] at hdp
        simp only [List.mem_singleton] at hdp
        have hwEq : w' = v := by
          have hmem : SWRLAtom.dataPropertyAtom p arg1 (.var w') ∈
              (rP.body.partition fun | .dataPropertyAtom _ _ (.var w) => w == v | _ => false).1 := by
            rw [hdpEq]; exact List.mem_singleton_self _
          simp only [List.partition_eq_filter_filter, List.mem_filter] at hmem
          exact beq_iff_eq.mp hmem.2
        rw [hdp, hwEq]
        simp only [atomHolds, evalDArg, σD', beq_self_eq_true, ↓reduceIte]
        exact hyProp
      · by_cases hvMem : (b0.subst [] envRest).dVars.contains v = true
        · have hvIn : b0.subst [] envRest ∈ ((rP.body.partition fun
              | .dataPropertyAtom _ _ (.var w) => w == v | _ => false).2.partition
              fun a => a.dVars.contains v).1 := by
            rw [List.partition_eq_filter_filter]
            exact List.mem_filter.mpr ⟨hoth, hvMem⟩
          obtain ⟨dr, hdrIn, hdrEx⟩ := mapM_mem_of_mem hraw _ hvIn
          have hdrHold : dataHolds j y dr := by
            unfold maybeTighten at hyRange
            by_cases hint : isIntVal val = true
            · simp only [hint, ↓reduceIte] at hyRange
              exact tightenRealToInt_imp j dr y
                (combineRanges_holds j y hyRange _ (List.mem_map_of_mem hdrIn))
            · simp only [hint, Bool.false_eq_true, ↓reduceIte] at hyRange
              exact combineRanges_holds j y hyRange dr hdrIn
          have hyEq : σD' v = y := by simp [σD']
          exact extractVarConstraint_real_sound j σI σD' hdrEx (hyEq ▸ hdrHold)
        · have hnotV : v ∉ (b0.subst [] envRest).dVars := fun h => hvMem (List.contains_iff_mem.mpr h)
          have hrestIn : b0.subst [] envRest ∈ ((rP.body.partition fun
              | .dataPropertyAtom _ _ (.var w) => w == v | _ => false).2.partition
              fun a => a.dVars.contains v).2 := by
            rw [List.partition_eq_filter_filter]
            exact List.mem_filter.mpr ⟨hoth, by simpa using hvMem⟩
          have hirrel : atomHolds realBuiltinSem j σI σD' (b0.subst [] envRest) ↔
              atomHolds realBuiltinSem j σI σD (b0.subst [] envRest) := by
            apply atomHolds_dVars_irrel
            intro u hu
            have hne : u ≠ v := fun heq => hnotV (heq ▸ hu)
            simp [σD', hne]
          rw [hirrel]
          by_cases henc : isEncodableBodyAtom (b0.subst [] envRest) = true
          · exact hgrBody _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hrestIn, henc⟩))
          · have hnotV0 : v ∉ b0.dVars :=
              atom_not_mem_subst_of_not_mem hnotV (lookup_filter_self_none envDLit v)
            rw [atom_subst_filter_ne envDLit v b0 hnotV0]
            have hbeval := dataBodyStatus_true hbody b0 hb0
            cases b0 with
            | builtinAtom bi args =>
              simp only [evalDataAtomInModel] at hbeval
              obtain ⟨vals, hres, hrel⟩ := Option.map_eq_some_iff.mp hbeval
              obtain ⟨heval, hts⟩ := mapM_resolveDArg_real_lit hmap j σD hres
              simp only [SWRLAtom.subst, atomHolds, heval]
              exact (realBuiltinSem_values_iff j bi vals hts).mpr hrel
            | dataRangeAtom dr darg =>
              simp only [evalDataAtomInModel] at hbeval
              split at hbeval
              · rename_i hsroiqd
                obtain ⟨val0, hres, hev⟩ := Option.map_eq_some_iff.mp hbeval
                obtain ⟨heval, hprop⟩ := resolveDArg_real_lit hmap j σD hres
                simp only [SWRLAtom.subst, atomHolds, heval]
                have h1 := (SROIQD.Termination.evalDataRange_iff hsroiqd j.ofReal val0).mp hev
                have h2 := j.ofRealSim.dataHolds_iff dr (realFree_of_isSROIQD' hsroiqd) (j.embedValue (.inl val0))
                have h3 := j.ofReal_embedValue_of_proper hprop
                rw [h3] at h1
                exact h2.mp h1
              · cases hbeval
            | classAtom _ _ | objectPropertyAtom _ _ _ | dataPropertyAtom _ _ _
            | sameIndividualAtom _ _ | differentIndividualsAtom _ _ =>
              simp [SWRLAtom.subst, isEncodableBodyAtom] at henc
  · simp at hroll

/-- Every rule returned by `buildViolatedDataRules` when `dataBodyStatus = some true`
    is a semantic consequence of `r1` under `realBuiltinSem`. -/
theorem buildViolatedDataRules_sound {m : SROIQDModel} {evalGround : SWRLAtom → Option Bool}
    {r1 gr : SWRLRule} {grs : List SWRLRule} {envD : List (IRI × Value)}
    (hbody : dataBodyStatus m evalGround envD r1.body = some true)
    (hbuild : buildViolatedDataRules r1 envD = some grs)
    (hmem : gr ∈ grs)
    (j : Interpretation realDatatypeMap)
    (hr1 : ∀ σI σD, (∀ a ∈ r1.body, atomHolds realBuiltinSem j σI σD a) →
      ∀ a ∈ r1.head, atomHolds realBuiltinSem j σI σD a) :
    ∀ σI σD, (∀ a ∈ gr.body, atomHolds realBuiltinSem j σI σD a) →
      ∀ a ∈ gr.head, atomHolds realBuiltinSem j σI σD a := by
  unfold buildViolatedDataRules at hbuild
  simp only [bind, Option.bind_eq_some_iff, pure] at hbuild
  obtain ⟨envDLit, hmap, hrest⟩ := hbuild
  split at hrest
  · simp only [Option.some.injEq] at hrest
    subst hrest
    obtain ⟨⟨v, val⟩, _, htry⟩ := List.mem_filterMap.mp hmem
    exact tryRollupOneVar_sound hmap hbody htry j hr1
  · simp only [Option.some.injEq] at hrest
    subst hrest
    simp only [List.mem_singleton] at hmem
    subst hmem
    intro σI σD hgrBody a ha
    have hsubstHead : a ∈ (r1.subst [] envDLit).head := ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp hsubstHead
    rw [atomHolds_subst_iff]
    apply hr1 (applyEnvI j [] σI) (applyEnvD j envDLit σD) _ a0 ha0
    intro b hb
    rw [← atomHolds_subst_iff]
    have hbeval := dataBodyStatus_true hbody b hb
    by_cases henc : isEncodableBodyAtom (b.subst [] envDLit) = true
    · exact hgrBody (b.subst [] envDLit) (List.mem_filter.mpr ⟨List.mem_map_of_mem hb, henc⟩)
    · cases b with
      | builtinAtom bi args =>
        simp only [evalDataAtomInModel] at hbeval
        obtain ⟨vals, hres, hrel⟩ := Option.map_eq_some_iff.mp hbeval
        obtain ⟨heval, hts⟩ := mapM_resolveDArg_real_lit hmap j σD hres
        simp only [SWRLAtom.subst, atomHolds, heval]
        exact (realBuiltinSem_values_iff j bi vals hts).mpr hrel
      | dataRangeAtom dr darg =>
        simp only [evalDataAtomInModel] at hbeval
        split at hbeval
        · rename_i hsroiqd
          obtain ⟨val, hres, hev⟩ := Option.map_eq_some_iff.mp hbeval
          obtain ⟨heval, hprop⟩ := resolveDArg_real_lit hmap j σD hres
          simp only [SWRLAtom.subst, atomHolds, heval]
          have h1 := (SROIQD.Termination.evalDataRange_iff hsroiqd j.ofReal val).mp hev
          have h2 := j.ofRealSim.dataHolds_iff dr (realFree_of_isSROIQD' hsroiqd) (j.embedValue (.inl val))
          have h3 := j.ofReal_embedValue_of_proper hprop
          rw [h3] at h1
          exact h2.mp h1
        · cases hbeval
      | classAtom _ _ | objectPropertyAtom _ _ _ | dataPropertyAtom _ _ _
      | sameIndividualAtom _ _ | differentIndividualsAtom _ _ =>
        simp [SWRLAtom.subst, isEncodableBodyAtom] at henc

private theorem iarg_subst_nil (x : IArg) : x.subst [] = x := by
  cases x <;> rfl

private theorem atom_subst_nil_iVars (envD : List (IRI × Literal)) (a : SWRLAtom) :
    (a.subst [] envD).iVars = a.iVars := by
  cases a <;> simp [SWRLAtom.subst, SWRLAtom.iVars, iarg_subst_nil]

/-- `buildViolatedDataRules` preserves `iVars = []`. -/
theorem buildViolatedDataRules_iVars {r1 gr : SWRLRule} {grs : List SWRLRule} {envD : List (IRI × Value)}
    (hi : r1.iVars = []) (hb : buildViolatedDataRules r1 envD = some grs) (hmem : gr ∈ grs) :
    gr.iVars = [] := by
  have noIVar : ∀ a, (a ∈ r1.body ∨ a ∈ r1.head) → a.iVars = [] := by
    intro a ha
    refine List.eq_nil_iff_forall_not_mem.mpr fun u hu => ?_
    have hm : u ∈ r1.iVars := by
      simp only [SWRLRule.iVars, SWRLRule.bodyIVars, SWRLRule.headIVars,
        List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      rcases ha with ha | ha
      · exact .inl ⟨a, ha, hu⟩
      · exact .inr ⟨a, ha, hu⟩
    rw [hi] at hm; cases hm
  have finish : (∀ a ∈ gr.body, a.iVars = []) → (∀ a ∈ gr.head, a.iVars = []) → gr.iVars = [] := by
    intro hb' hh'
    refine List.eq_nil_iff_forall_not_mem.mpr fun u hu => ?_
    simp only [SWRLRule.iVars, SWRLRule.bodyIVars, SWRLRule.headIVars,
      List.mem_eraseDups, List.mem_append, List.mem_flatMap] at hu
    rcases hu with ⟨a, ha, hu⟩ | ⟨a, ha, hu⟩
    · rw [hb' a ha] at hu; cases hu
    · rw [hh' a ha] at hu; cases hu
  unfold buildViolatedDataRules at hb
  simp only [bind, Option.bind_eq_some_iff, pure] at hb
  obtain ⟨envDLit, _, hrest⟩ := hb
  split at hrest
  · simp only [Option.some.injEq] at hrest
    subst hrest
    obtain ⟨⟨v, val⟩, _, htry⟩ := List.mem_filterMap.mp hmem
    unfold tryRollupOneVar at htry
    dsimp only at htry
    split at htry
    · simp at htry
    split at htry
    · rename_i p arg1 w' hdpEq
      split at htry
      · simp at htry
      split at htry
      · simp at htry
      · rename_i rawDrs
        split at htry
        · simp at htry
        · simp only [Option.some.injEq] at htry
          subst htry
          apply finish
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · have hmem : SWRLAtom.dataPropertyAtom p arg1 (.var w') ∈
                  (r1.subst [] (envDLit.filter fun p => p.1 != v)).body := by
                have h1 : SWRLAtom.dataPropertyAtom p arg1 (.var w') ∈
                    ((r1.subst [] (envDLit.filter fun p => p.1 != v)).body.partition fun
                      | .dataPropertyAtom _ _ (.var w) => w == v | _ => false).1 := by
                  rw [hdpEq]; exact List.mem_singleton_self _
                simp only [List.partition_eq_filter_filter, List.mem_filter] at h1
                exact h1.1
              obtain ⟨a0, ha0, heq⟩ := List.mem_map.mp hmem
              have h0 := noIVar a0 (.inl ha0)
              rw [← atom_subst_nil_iVars (envDLit.filter fun p => p.1 != v) a0, heq] at h0
              simpa [SWRLAtom.iVars] using h0
            · obtain ⟨hrestIn, _⟩ := List.mem_filter.mp ha
              simp only [List.partition_eq_filter_filter, List.mem_filter] at hrestIn
              obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp hrestIn.1.1
              rw [atom_subst_nil_iVars]
              exact noIVar a0 (.inl ha0)
          · intro a ha
            obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
            rw [atom_subst_nil_iVars]
            exact noIVar a0 (.inr ha0)
    · simp at htry
  · simp only [Option.some.injEq] at hrest
    subst hrest
    simp only [List.mem_singleton] at hmem
    subst hmem
    apply finish
    · intro a ha
      obtain ⟨hmap, _⟩ := List.mem_filter.mp ha
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp hmap
      rw [atom_subst_nil_iVars]
      exact noIVar a0 (.inl ha0)
    · intro a ha
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
      rw [atom_subst_nil_iVars]
      exact noIVar a0 (.inr ha0)

theorem buildViolatedDataRules_ne_nil {r1 : SWRLRule} {envD : List (IRI × Value)} {grs : List SWRLRule}
    (hb : buildViolatedDataRules r1 envD = some grs) : grs ≠ [] := by
  unfold buildViolatedDataRules at hb
  simp only [bind, Option.bind_eq_some_iff, pure] at hb
  obtain ⟨_, _, hrest⟩ := hb
  split at hrest
  · rename_i hne
    simp only [Option.some.injEq] at hrest
    subst hrest
    intro h; simp [h] at hne
  · simp only [Option.some.injEq] at hrest
    subst hrest
    simp

end Soundness

end Sabrina.OWL2.SWRL.DataModelCheck
