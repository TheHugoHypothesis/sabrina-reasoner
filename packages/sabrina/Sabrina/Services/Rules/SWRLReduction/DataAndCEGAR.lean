import Sabrina.Semantics.Rules.RealTransferGround
import Sabrina.Services.Rules.SWRLReduction.DLSafeEncode
import Sabrina.Services.Rules.SWRLReduction.DataModelCheck
import Sabrina.Semantics.Rules.RealTransfer

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SWRL.DataModelCheck (extractVarConstraint)

/-! ### 5. Local Data-Variable Roll-Up (`rollupLocalDataVars`) -/

/-- Combine rolled-up data-range constraints on a single local data variable. -/
def rollupDataRange : List DataRange → DataRange
  | [] => .datatype literalDatatype
  | [d] => d
  | ds => DataRange.intersect ds

/-- Attempt to roll up a single local data variable `dv` in `r`:
    succeeds when `dv` does not occur in `r.head`, occurs in exactly one
    `dataPropertyAtom p arg1 (.var dv)` in `r.body`, and every other body atom
    mentioning `dv` is a `dataRangeAtom` or facet-reducible built-in on `dv`. -/
def rollupOneDataVar (r : SWRLRule) (dv : IRI) : Option SWRLRule :=
  if r.headDVars.contains dv then none
  else
    let mentioning := r.body.filter fun a => a.dVars.contains dv
    let others := r.body.filter fun a => !a.dVars.contains dv
    let dpAtoms := mentioning.filterMap fun
      | .dataPropertyAtom p arg1 (.var w) => if w == dv then some (p, arg1) else none
      | _ => none
    let nonDpAtoms := mentioning.filter fun
      | .dataPropertyAtom _ _ (.var w) => !(w == dv)
      | _ => true
    match dpAtoms with
    | [(p, arg1)] =>
      match nonDpAtoms.mapM (extractVarConstraint dv) with
      | some drs =>
        some { r with body := .classAtom (.dataSome p (rollupDataRange drs)) arg1 :: others }
      | none => none
    | _ => none

/-- Iteratively roll up all local data variables in `r` into existential data restrictions. -/
def rollupLocalDataVars (r : SWRLRule) : SWRLRule :=
  r.bodyDVars.foldl (fun cur dv => (rollupOneDataVar cur dv).getD cur) r

def evalDataRangeOnLit (dr : DataRange) (l : Literal) : Option Bool :=
  match decodeLiteral l with
  | none => none
  | some v => some (go dr v)
where
  go : DataRange → Value → Bool
  | .datatype t, v => if t == literalDatatype then true else checkValue t v
  | .complement d, v => !go d v
  | .intersection a b, v => go a v && go b v
  | .union a b, v => go a v || go b v
  | .oneOf ls, v =>
    match ls.mapM decodeLiteral with
    | some vs => vs.contains v
    | none => false
  | .restriction t fs, v =>
    checkValue t v && fs.all fun f =>
      match decodeLiteral f.bound with
      | some bv => checkFacet t f.name bv v
      | none => false

def evalDArgWithEnv (envD : List (IRI × Literal)) : DArg → Option BuiltinValue
  | .lit l => decodeBuiltinLiteral? l
  | .var v => (envD.lookup v).bind decodeBuiltinLiteral?

/-- What propagation does with one body atom. -/
inductive PropOut where
  /-- A built-in or data range is false: the instance is refuted. -/
  | refuted
  /-- The atom stays in the body. -/
  | keep
  /-- The atom is true and leaves the body, possibly binding an output variable. -/
  | drop (bind : Option (IRI × Literal))

/-- Evaluate one body atom under the partial data-variable binding `curEnv`. -/
def propAtom (curEnv : List (IRI × Literal)) : SWRLAtom → Except String PropOut
  | .builtinAtom b args =>
    if !isSupportedConcreteBuiltin b then .ok .keep
    else
      match args.mapM (evalDArgWithEnv curEnv) with
      | some vals =>
        -- All arguments are bound: evaluate the built-in predicate directly
        if requireConcreteBuiltinOutput b && (evalConcreteBuiltinOutput? b vals.tail).isNone then
          .error s!"SWRL built-in '{b}' is outside the supported exact concrete-value fragment"
        else if evalConcreteBuiltinRel b vals then .ok (.drop none)
        else .ok .refuted
      | none =>
        -- Check if functional built-in with unbound output `args[0]` and all inputs bound
        match args with
        | .var outVar :: inArgs =>
          if isConcreteFunctionalBuiltin b && (curEnv.lookup outVar).isNone then
            match inArgs.mapM (evalDArgWithEnv curEnv) with
            | some inVals =>
              match evalConcreteBuiltinOutput? b inVals with
              | some outVal =>
                match builtinValueToLiteral? outVal with
                | some outLit =>
                  if decodeBuiltinLiteral? outLit == some outVal then .ok (.drop (some (outVar, outLit)))
                  else .ok .keep
                | none => .ok .keep
              | none =>
                if requireConcreteBuiltinOutput b then
                  .error s!"SWRL built-in '{b}' is outside the supported exact concrete-value fragment"
                else .ok .refuted
            | none => .ok .keep
          else .ok .keep
        | _ => .ok .keep
  | .dataRangeAtom dr arg =>
    match arg.subst curEnv with
    | .lit l =>
      match evalDataRangeOnLit dr l with
      | some true => .ok (.drop none)
      | some false => .ok .refuted
      | none => .ok .keep
    | .var _ => .ok .keep
  | _ => .ok .keep

/-- One propagation pass over a body: the new binding, whether an atom left the body, and the
    kept atoms (reversed); `none` if an atom is refuted. -/
def propPass : List (IRI × Literal) → Bool → List SWRLAtom → List SWRLAtom →
    Except String (Option (List (IRI × Literal) × Bool × List SWRLAtom))
  | env, changed, kept, [] => .ok (some (env, changed, kept))
  | env, changed, kept, a :: as => do
    match ← propAtom env a with
    | .refuted => return none
    | .keep => propPass env changed (a :: kept) as
    | .drop none => propPass env true kept as
    | .drop (some bnd) => propPass (bnd :: env) true kept as

/-- Propagate functional `swrlb:*` built-ins and check ground predicate built-ins
    under a partial data-variable binding `envD`.
    Returns `some (envD', remainingBody)` if consistent, or `none` if a built-in is refuted. -/
def propagateBuiltinsAux :
    Nat → List (IRI × Literal) → List SWRLAtom →
      Except String (Option (List (IRI × Literal) × List SWRLAtom))
  | 0, envD, body => .ok (some (envD, body))
  | fuel + 1, envD, body => do
    match ← propPass envD false [] body with
    | none => return none
    | some (env, changed, kept) =>
      if changed then propagateBuiltinsAux fuel env kept.reverse
      else return some (env, kept.reverse)

/-- Literal candidates are tracked by property. Ground rule bodies still test
    each concrete assertion, so an alias or a potential rule head only adds
    candidates and never asserts a new fact on its own. -/
abbrev DataCandidates := List (IRI × Literal)

def dataCandidateSeed (o : Ontology) : DataCandidates :=
  o.flatMap fun a =>
    (Profile.axiomSig a).data.flatMap fun p => (axiomLiterals a).map (p, ·)

def dataPropertyClosure (o : Ontology) : List (IRI × IRI) :=
  Sabrina.ALCH.closeIndexed (o.flatMap fun
    | .subDataProperty p q => [(p, q)]
    | .equivalentDataProperties ps => ps.flatMap fun p => ps.map (p, ·)
    | _ => [])

def sourceProperties (r : SWRLRule) (dv : IRI) : List IRI :=
  (r.body.filterMap fun
    | .dataPropertyAtom p _ (.var v) =>
      if v == dv && p != topDataProperty then some p else none
    | _ => none).eraseDups

def headDataCandidates (r : SWRLRule) : DataCandidates :=
  r.head.filterMap fun
    | .dataPropertyAtom p _ (.lit l) => some (p, l)
    | _ => none

def expandDataCandidates (sub : List (IRI × IRI)) (facts : DataCandidates) :
    DataCandidates :=
  (facts.flatMap fun (p, l) => (p, l) ::
    (sub.filterMap fun (q, r) => if q == p then some (r, l) else none)).eraseDups

/-- The candidate literals of data variable `dv`: values of its first source property that
    every other source property also has. -/
def candidateLits (facts : DataCandidates) (r : SWRLRule) (dv : IRI) :
    Except String (List Literal) :=
  match sourceProperties r dv with
  | [] => .error s!"SWRL data variable '{dv}' needs a finite concrete data-property source"
  | p :: ps =>
    .ok (facts.filterMap fun (q, l) =>
      if p == q && ps.all (fun prop => facts.any fun (target, other) =>
        prop == target && decodeLiteral l == decodeLiteral other) then some l else none).eraseDups

/-- All bindings of the data variables `dvs` to candidates; `none` if one has no candidate. -/
def dataEnvs (facts : DataCandidates) (r : SWRLRule) :
    List (List (IRI × Literal)) → List IRI → Except String (Option (List (List (IRI × Literal))))
  | envs, [] => .ok (some envs)
  | envs, dv :: dvs => do
    let lits ← candidateLits facts r dv
    if lits.isEmpty then return none
    dataEnvs facts r (lits.flatMap fun l => envs.map fun env => (dv, l) :: env) dvs

/-- Ground one instance: propagate its built-ins, check it is data-variable free, and encode it.
    Returns its axioms and the property/literal pairs of its head. -/
def groundConcreteInstance (emitAxioms : Bool) (rI : SWRLRule) (envD : List (IRI × Literal)) :
    Except String (List Axiom × DataCandidates) := do
  match ← propagateBuiltinsAux (rI.body.length + 2) envD rI.body with
  | none => return ([], [])
  | some (env, remBody) =>
    let gr : SWRLRule := ⟨remBody.map (SWRLAtom.subst [] env), rI.head.map (SWRLAtom.subst [] env)⟩
    if !gr.dVars.isEmpty || gr.hasBuiltins then
      throw "SWRL rule contains data variables or functional built-ins not bound by concrete data values"
    if (gr.body ++ gr.head).any (fun
      | .dataPropertyAtom _ _ (.lit l) => (decodeLiteral l).isNone
      | _ => false) then
      throw "SWRL data property uses a value outside the supported OWL 2 datatype map"
    let axs ← if emitAxioms then
        match encodeSingleIndGroundRule gr <|> encodeGroundRule gr with
        | some axs => pure axs
        | none => throw "failed to encode grounded SWRL rule into OWL 2 DL"
      else pure []
    return (axs, headDataCandidates gr)

/-- Ground only body-variable bindings with a finite concrete data-property
    source. The source signatures are tested before enumerating individuals. -/
def groundConcreteRule (facts : DataCandidates) (namedInds : List IRI)
    (r : SWRLRule) (emitAxioms : Bool := true) :
    Except String (List Axiom × DataCandidates) := do
  if let some b := r.body.findSome? (fun
      | .builtinAtom b _ => if !isSupportedConcreteBuiltin b then some b else none
      | _ => none) then
    throw s!"unsupported SWRL built-in '{b}'"
  let some envsD ← dataEnvs facts r [[]] r.bodyNonBuiltinDVars | return ([], [])
  let vars := r.iVars
  if namedInds.isEmpty && !vars.isEmpty then return ([], [])
  -- Individual bindings affect encoding, but neither built-in evaluation
  -- nor the property/literal pairs collected from the head.
  let assignments := if emitAxioms then allVarAssignments namedInds vars else [[]]
  let outs ← (assignments.flatMap fun envI => envsD.map fun envD => (envI, envD)).mapM
    fun (envI, envD) =>
      groundConcreteInstance emitAxioms (r.subst (envI.map fun (v, x) => (v, Individual.named x)) []) envD
  return ((outs.flatMap (·.1)).eraseDups, (outs.flatMap (·.2)).eraseDups)

def needsConcreteGrounding (r : SWRLRule) : Bool := r.hasDVars || r.hasBuiltins

abbrev ConcreteRuleInput := SWRLRule × SWRLRule × List IRI

/-- Select rules for a cheap candidate-only preflight. Edges overapproximate
    how data values can move through rule heads and OWL data property inclusions.
    A cycle selects the preflight; it does not establish divergence. -/
def hasGeneratedValueFeedback (sub : List (IRI × IRI))
    (inputs : List ConcreteRuleInput) : Bool := Id.run do
  let mut flows := sub
  let mut generated := []
  for (_, r, props) in inputs do
    let bound := r.bodyNonBuiltinDVars
    for atom in r.head do
      if let .dataPropertyAtom target _ (.var v) := atom then
        if bound.contains v then
          flows := flows ++ (sourceProperties r v).map (·, target)
        else if r.body.any (fun
          | .builtinAtom b (.var out :: _) => out == v && isConcreteFunctionalBuiltin b
          | _ => false) then
          generated := generated ++ props.map (·, target)
  if generated.isEmpty then return false
  let reachable := Sabrina.ALCH.closeIndexed (flows ++ generated)
  return generated.any fun (source, target) =>
    source == target || reachable.contains (target, source)

/-- The grounding rounds: ground the pending rules on the current candidates, add the new
    candidates their heads produce, and stop when none is new. -/
def groundRoundsAux (sub : List (IRI × IRI)) (namedInds : List IRI)
    (inputs : List ConcreteRuleInput) (keep : IRI × Literal → Bool) (emitAxioms : Bool) :
    Nat → DataCandidates → List ConcreteRuleInput → List (Axiom × SWRLRule) →
      Except String (List (Axiom × SWRLRule))
  | 0, _, _, _ =>
    throw "SWRL concrete-value grounding did not reach a finite fixpoint within the configured round bound"
  | n + 1, facts, pending, lowered => do
    let res ← pending.mapM fun (original, r, _) => do
      let (axs, outputs) ← groundConcreteRule facts namedInds r emitAxioms
      pure (axs.map (·, original), outputs)
    let lowered := lowered ++ res.flatMap (·.1)
    let delta := (expandDataCandidates sub (res.flatMap (·.2))).filter fun fact =>
      keep fact && !facts.contains fact
    if delta.isEmpty then return lowered.eraseDups
    -- Continued growth beyond this budget can also occur in a finite chain.
    if facts.length > 32 then
      throw "SWRL concrete-value grounding exceeded its candidate growth budget before reaching a fixpoint"
    let changed := (delta.map Prod.fst).eraseDups
    groundRoundsAux sub namedInds inputs keep emitAxioms n (facts ++ delta)
      (inputs.filter fun (_, _, props) => props.any changed.contains) lowered

def groundConcreteRounds (sub : List (IRI × IRI)) (namedInds : List IRI)
    (inputs : List ConcreteRuleInput) (seed : DataCandidates) (emitAxioms : Bool) :
    Except String (List (Axiom × SWRLRule)) :=
  let needed := (inputs.flatMap fun (_, _, props) => props).eraseDups
  let keep := fun ((p, _) : IRI × Literal) => needed.contains p
  groundRoundsAux sub namedInds inputs keep emitAxioms (inputs.length + 64)
    ((expandDataCandidates sub seed).filter keep) inputs []

def groundConcreteRules (o : Ontology) (namedInds : List IRI)
    (rules : List (SWRLRule × SWRLRule)) (seedHeads : DataCandidates) :
    Except String (List (Axiom × SWRLRule)) := do
  if rules.isEmpty then return []
  let sub := dataPropertyClosure o
  let inputs := rules.map fun (original, r) =>
    (original, r, (r.bodyNonBuiltinDVars.flatMap (sourceProperties r)).eraseDups)
  let seed := dataCandidateSeed o ++ seedHeads
  if hasGeneratedValueFeedback sub inputs then
    let _ ← groundConcreteRounds sub namedInds inputs seed false
  groundConcreteRounds sub namedInds inputs seed true

/-! ### Closed data sources

Concrete grounding binds a rule's data variables only to candidate literals. That is complete
when the properties the variables read from (`concreteSourceProps`) never get a value that is not
asserted: such a value comes only from a data restriction that forces one (`DataSomeValuesFrom`,
`DataMinCardinality` or `DataExactCardinality` where it holds, `DataAllValuesFrom` or
`DataMaxCardinality` where it fails) or is lost by keys. `concreteDataClosed` checks this. -/

/-- The data properties concrete rules read from, closed downward under data property inclusion. -/
def concreteSourceProps (o : Ontology) (rules : List SWRLRule) : List IRI :=
  let concrete := (rules.map rollupLocalDataVars).filter needsConcreteGrounding
  let srcs := (concrete.flatMap fun r => r.bodyNonBuiltinDVars.flatMap (sourceProperties r)).eraseDups
  if srcs.isEmpty then []
  else (srcs ++ (dataPropertyClosure o).filterMap fun (p, q) =>
    if srcs.contains q then some p else none).eraseDups

/-- `c` at polarity `pos` can force a value of a property in `P` that is not asserted. -/
def dataOpenIn (P : List IRI) : Bool → ClassExpr → Bool
  | pos, .complement c => dataOpenIn P (!pos) c
  | pos, .intersection a b | pos, .union a b => dataOpenIn P pos a || dataOpenIn P pos b
  | pos, .objectSome _ c | pos, .objectAll _ c | pos, .objectMin _ _ c => dataOpenIn P pos c
  | pos, .objectMax _ _ c => dataOpenIn P (!pos) c
  | _, .objectExact _ _ c => dataOpenIn P true c || dataOpenIn P false c
  | pos, .dataSome p _ | pos, .dataMin _ p _ => pos && P.contains p
  | pos, .dataAll p _ | pos, .dataMax _ p _ => !pos && P.contains p
  | _, .dataExact _ p _ => P.contains p
  | _, _ => false

/-- `c` can force such a value at either polarity. -/
def dataOpenBoth (P : List IRI) (c : ClassExpr) : Bool := dataOpenIn P true c || dataOpenIn P false c

/-- The axiom can force a value of a property in `P` that is not asserted. -/
def axiomDataOpen (P : List IRI) : Axiom → Bool
  | .subClassOf a b => dataOpenIn P false a || dataOpenIn P true b
  | .equivalentClasses cs => cs.any (dataOpenBoth P)
  | .disjointClasses cs => cs.any (dataOpenIn P false)
  | .disjointUnion _ cs => cs.any (dataOpenBoth P)
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .classAssertion c _ => dataOpenIn P true c
  | .hasKey c _ dps => dps.any P.contains || dataOpenBoth P c
  | _ => false

/-- A query axiom can force such a value when asserted or negated (entailment checks add the
    negation). -/
def queryDataOpen (P : List IRI) : Axiom → Bool
  | .classAssertion c _ => dataOpenBoth P c
  | .subClassOf a b => dataOpenBoth P a || dataOpenBoth P b
  | a => axiomDataOpen P a

/-- The rule atom can force such a value: class atoms in heads, at either polarity in bodies. -/
def atomDataOpen (P : List IRI) (head : Bool) : SWRLAtom → Bool
  | .classAtom c _ => dataOpenIn P head c
  | _ => false

/-- `c` mentions `DataHasValue(p l)` for some `p` in `P`. -/
def dataValueOn (P : List IRI) : ClassExpr → Bool
  | .complement c => dataValueOn P c
  | .intersection a b | .union a b => dataValueOn P a || dataValueOn P b
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c
  | .objectMax _ _ c | .objectExact _ _ c => dataValueOn P c
  | .dataValue p _ => P.contains p
  | _ => false

/-- A rule atom whose literals the candidates may miss: a class atom with `DataHasValue` on `P`, or
    a head data property atom on `P` whose literal does not decode. -/
def atomValueOpen (P : List IRI) : SWRLAtom → Bool
  | .classAtom c _ => dataValueOn P c
  | .dataPropertyAtom p _ (.lit l) => P.contains p && (decodeLiteral l).isNone
  | _ => false

/-- Concrete grounding is complete for `o` and `rules`: no axiom and no rule can give a source
    property of a data variable a value that is not asserted, `owl:topDataProperty` is not a
    source, and the literals that seed the candidates of a source decode. -/
def concreteDataClosed (o : Ontology) (rules : List SWRLRule) : Bool :=
  let P := concreteSourceProps o rules
  P.isEmpty || (!P.contains topDataProperty && !o.any (axiomDataOpen P) &&
    o.all (fun a => !(Profile.axiomSig a).data.any P.contains ||
      (axiomLiterals a).all fun l => (decodeLiteral l).isSome) &&
    (rules.map rollupLocalDataVars).all fun r =>
      !r.body.any (atomDataOpen P false) && !r.head.any (atomDataOpen P true) &&
        !(r.body ++ r.head).any (atomValueOpen P))

/-- The rule uses a temporal built-in (`swrlb:addDayTimeDurationToDate`, …). The engine evaluates
    these on `xsd:date`, `xsd:time` and duration literals, which are outside the OWL 2 datatype
    map, and the official built-in semantics `realBuiltinSem` does not define them. -/
def SWRLRule.hasTemporalBuiltin (r : SWRLRule) : Bool :=
  (r.body ++ r.head).any fun | .builtinAtom b _ => isTemporalBuiltin b | _ => false

/-- A body atom of a concrete rule the proofs cover: a built-in that is not temporal and whose
    literals decode to OWL values, or an atom propagation keeps. Data range atoms are excluded. -/
def SWRLAtom.concreteOK : SWRLAtom → Bool
  | .builtinAtom b args => !isTemporalBuiltin b && args.all fun
    | .lit l => match decodeBuiltinLiteral? l with | some (.owl _) => true | _ => false
    | .var _ => true
  | .dataRangeAtom _ _ => false
  | _ => true

/-- Concrete grounding gives exact answers: the data sources are closed
    (`concreteDataClosed`), no rule uses a temporal built-in, and the body atoms of the rules
    that are grounded concretely are covered (`SWRLAtom.concreteOK`). -/
def concreteGroundingExact (o : Ontology) (rules : List SWRLRule) : Bool :=
  concreteDataClosed o rules && !rules.any SWRLRule.hasTemporalBuiltin &&
    ((rules.map rollupLocalDataVars).filter needsConcreteGrounding).all
      (·.body.all SWRLAtom.concreteOK)

/-- Lower the rule set together so functional outputs can become candidate
    inputs of later rules. Uses Motik–Sattler–Studer auxiliary-guard encoding
    (`groundAllRulesWithGuard`) when `namedInds.length > 8` to avoid repeated
    `ObjectOneOf(namedInds)` AST blowups and `owl:topObjectProperty`.
    Returns `(guardCls?, guardAssertions, loweredRuleProvenance)`. -/
def lowerSWRLRulesGuardedWithProvenance (o : Ontology) (namedInds : List IRI)
    (rules : List SWRLRule) (extraForbidden : List IRI := []) :
    Except String (Option IRI × List Axiom × List (Axiom × SWRLRule)) := do
  if let some err := diagnoseDLSafeRules rules then throw err
  let rolled := rules.map fun r => (r, rollupLocalDataVars r)
  let (concrete, static) := rolled.partition (fun (_, r) => needsConcreteGrounding r)
  let useAuxGuard := namedInds.length > 1 && static.any (fun (_, r) => !r.iVars.isEmpty)
  let guardCls? : Option IRI :=
    if useAuxGuard then some (freshGuardClass o rules extraForbidden) else none
  let guardExpr : ClassExpr :=
    match guardCls? with
    | some g => .named g
    | none => .oneOf (namedInds.map Individual.named)
  let guardAxs : List Axiom :=
    match guardCls? with
    | some g => dlSafeGuardAssertions g namedInds
    | none => []
  let staticAxs ← static.flatMapM fun (original, r) => do
    let some axs := encodeDLSafeRuleWithGuard namedInds guardExpr r
      | throw s!"SWRL rule grounding exceeded budget ({defaultSWRLGroundingBudget} axioms) or could not be encoded into OWL 2 DL"
    return axs.map (·, original)
  let more ← groundConcreteRules o namedInds concrete (static.flatMap fun (_, r) => headDataCandidates r)
  return (guardCls?, guardAxs, staticAxs ++ more)

/-- Lower the rule set together so functional outputs can become candidate
    inputs of later rules. Retain the source rule for explanation rendering. -/
def lowerSWRLRulesWithProvenance (o : Ontology) (namedInds : List IRI)
    (rules : List SWRLRule) : Except String (List (Axiom × SWRLRule)) := do
  if let some err := diagnoseDLSafeRules rules then throw err
  let rolled := rules.map fun r => (r, rollupLocalDataVars r)
  let (concrete, static) := rolled.partition (fun (_, r) => needsConcreteGrounding r)
  let guardExpr := ClassExpr.oneOf (namedInds.map Individual.named)
  let staticAxs ← static.flatMapM fun (original, r) => do
    let some axs := encodeDLSafeRuleWithGuard namedInds guardExpr r
      | throw s!"SWRL rule grounding exceeded budget ({defaultSWRLGroundingBudget} axioms) or could not be encoded into OWL 2 DL"
    return axs.map (·, original)
  let more ← groundConcreteRules o namedInds concrete (static.flatMap fun (_, r) => headDataCandidates r)
  return staticAxs ++ more

def lowerSWRLRules (o : Ontology) (namedInds : List IRI) (rules : List SWRLRule) :
    Except String (List Axiom) :=
  (lowerSWRLRulesWithProvenance o namedInds rules).map (List.map Prod.fst)

/-! ### 7. Verified Exact Decision & Lazy CEGAR Loop -/

/-- Exact, kernel-verified decision procedure for OWL 2 DL + data-variable-free DL-Safe SWRL
    under Dedekind-cut `realDatatypeMap`. -/
def decideRealWithSWRL? (o : Ontology) (namedInds : List IRI) (rules : List SWRLRule) : Option Bool :=
  (groundAllRules namedInds rules).bind fun ruleAxs =>
    decideRealOntology? (o ++ ruleAxs)

/-- The name of an object property expression. -/
def atomRoleIRI : ObjectProperty → IRI
  | .named r | .inverse r => r

/-- Whether `r` links `x` to `y` in a finite model, for a property other than the built-in ones. -/
def roleEdge (m : SROIQDModel) : ObjectProperty → m.graph.World → m.graph.World → Bool
  | .named r, x, y => m.graph.edge r x y
  | .inverse r, x, y => m.graph.edge r y x

/-- `f` at every `r`-successor of `w` and `dflt` at every other world, or `none` when `r` is a
    built-in property or `f` is undecided at a successor. -/
def succFlags (m : SROIQDModel) (r : ObjectProperty) (w : m.graph.World)
    (f : m.graph.World → Option Bool) (dflt : Bool) : Option (List Bool) :=
  if atomRoleIRI r == topObjectProperty || atomRoleIRI r == bottomObjectProperty then none
  else m.graph.worlds.mapM fun y => if roleEdge m r w y then f y else some dflt

/-- The number of `dp`-values of `w` in the range `dr`. -/
def countValues (m : SROIQDModel) (w : m.graph.World) (dp : IRI) (dr : DataRange) : Option Nat :=
  if dp == topDataProperty || dp == bottomDataProperty then none
  else (DataRanges.compile dr).map fun c => ((m.dataValues dp w).filter c.holds).length

/-- Evaluate an OWL 2 `ClassExpr` at world `w` in a finite `SROIQDModel`. -/
def evalClassExprInModel (m : SROIQDModel) (w : m.graph.World) : ClassExpr → Option Bool
  | .named c =>
    if c == thing then some true
    else if c == nothing then some false
    else some (m.graph.atom c w)
  | .complement c => (evalClassExprInModel m w c).map (!·)
  | .intersection a b => do
    return (← evalClassExprInModel m w a) && (← evalClassExprInModel m w b)
  | .union a b => do
    return (← evalClassExprInModel m w a) || (← evalClassExprInModel m w b)
  | .oneOf inds => some (inds.any fun ind => m.indVal ind == w)
  | .objectValue (.named r) ind =>
    if r == topObjectProperty then some true
    else if r == bottomObjectProperty then some false
    else some (m.graph.edge r w (m.indVal ind))
  | .objectValue (.inverse r) ind =>
    if r == topObjectProperty then some true
    else if r == bottomObjectProperty then some false
    else some (m.graph.edge r (m.indVal ind) w)
  | .objectSelf (.named r) =>
    if r == topObjectProperty then some true
    else if r == bottomObjectProperty then some false
    else some (m.graph.edge r w w)
  | .objectSelf (.inverse r) =>
    if r == topObjectProperty then some true
    else if r == bottomObjectProperty then some false
    else some (m.graph.edge r w w)
  | .dataValue dp l =>
    if dp == topDataProperty then some true
    else if dp == bottomDataProperty then some false
    else (decodeLiteral l).map fun v => m.hasDataEdge dp w v
  | .dataSome dp dr =>
    if dp == topDataProperty || dp == bottomDataProperty then none
    else (DataRanges.compile dr).map fun c => (m.dataValues dp w).any c.holds
  | .dataAll dp dr =>
    if dp == topDataProperty || dp == bottomDataProperty then none
    else (DataRanges.compile dr).map fun c => (m.dataValues dp w).all c.holds
  | .dataMin n dp dr => (countValues m w dp dr).map fun k => decide (n ≤ k)
  | .dataMax n dp dr => (countValues m w dp dr).map fun k => !decide (n + 1 ≤ k)
  | .dataExact n dp dr =>
    (countValues m w dp dr).map fun k => decide (n ≤ k) && !decide (n + 1 ≤ k)
  | .objectSome r c =>
    (succFlags m r w (fun y => evalClassExprInModel m y c) false).map (·.any id)
  | .objectAll r c =>
    (succFlags m r w (fun y => evalClassExprInModel m y c) true).map (·.all id)
  | .objectMin n r c =>
    (succFlags m r w (fun y => evalClassExprInModel m y c) false).map fun bs =>
      decide (n ≤ (bs.filter id).length)
  | .objectMax n r c =>
    (succFlags m r w (fun y => evalClassExprInModel m y c) false).map fun bs =>
      !decide (n + 1 ≤ (bs.filter id).length)
  | .objectExact n r c =>
    (succFlags m r w (fun y => evalClassExprInModel m y c) false).map fun bs =>
      decide (n ≤ (bs.filter id).length) && !decide (n + 1 ≤ (bs.filter id).length)

/-- Evaluate whether a ground SWRL atom holds in a finite `SROIQDModel`. -/
def evalGroundAtomInModel (m : SROIQDModel) : SWRLAtom → Option Bool
  | .classAtom c (.ind x) => evalClassExprInModel m (m.indVal x) c
  | .objectPropertyAtom (.named r) (.ind x) (.ind y) =>
    if r == topObjectProperty then some true
    else if r == bottomObjectProperty then some false
    else some (m.graph.edge r (m.indVal x) (m.indVal y))
  | .objectPropertyAtom (.inverse r) (.ind x) (.ind y) =>
    if r == topObjectProperty then some true
    else if r == bottomObjectProperty then some false
    else some (m.graph.edge r (m.indVal y) (m.indVal x))
  | .dataPropertyAtom p (.ind x) (.lit l) =>
    if p == topDataProperty then some true
    else if p == bottomDataProperty then some false
    else (decodeLiteral l).map fun v => m.hasDataEdge p (m.indVal x) v
  | .sameIndividualAtom (.ind x) (.ind y) =>
    some (m.indVal x == m.indVal y)
  | .differentIndividualsAtom (.ind x) (.ind y) =>
    some (m.indVal x != m.indVal y)
  | _ => none

/-- `evalGroundAtomInModel` through the hash indexes of the model. -/
def evalGroundAtomIdx {m : SROIQDModel} (idx : ModelIndex m) : SWRLAtom → Option Bool
  | .classAtom c (.ind x) =>
    match c with
    | .named c =>
      if c == thing then some true
      else if c == nothing then some false
      else some (idx.atomSet.containsAt (idx.indVal x) c)
    | c => evalClassExprInModel m (idx.indVal x) c
  | .objectPropertyAtom (.named r) (.ind x) (.ind y) =>
    if r == topObjectProperty then some true
    else if r == bottomObjectProperty then some false
    else some (idx.edgeSet.containsAt (idx.indVal x, idx.indVal y) r)
  | .objectPropertyAtom (.inverse r) (.ind x) (.ind y) =>
    if r == topObjectProperty then some true
    else if r == bottomObjectProperty then some false
    else some (idx.edgeSet.containsAt (idx.indVal y, idx.indVal x) r)
  | .sameIndividualAtom (.ind x) (.ind y) => some (idx.indVal x == idx.indVal y)
  | .differentIndividualsAtom (.ind x) (.ind y) => some (idx.indVal x != idx.indVal y)
  | a => evalGroundAtomInModel m a

/-- Narrow candidate individuals for variable `v` using unary `ClassAtom` and
    `ObjectPropertyAtom` edge incidence in `m`, avoiding $O(|I|^k)$ Cartesian enumeration. -/
def candidateIndsForVar (m : SROIQDModel) (namedInds : List IRI)
    (body : List SWRLAtom) (v : IRI) : List IRI :=
  let hasOut (p : IRI) (w : m.graph.World) : Bool :=
    p == topObjectProperty || (p != bottomObjectProperty &&
      m.graph.edges.any fun (ep, src, _) => ep == p && src == w)
  let hasIn (p : IRI) (w : m.graph.World) : Bool :=
    p == topObjectProperty || (p != bottomObjectProperty &&
      m.graph.edges.any fun (ep, _, dst) => ep == p && dst == w)
  namedInds.filter fun a =>
    let w := m.indVal (.named a)
    body.all fun atom =>
      match atom with
      | .classAtom c (.var u) =>
        if u == v then evalClassExprInModel m w c != some false else true
      | .objectPropertyAtom (.named p) (.var u1) (.var u2) =>
        (if u1 == v then hasOut p w else true) && (if u2 == v then hasIn p w else true)
      | .objectPropertyAtom (.inverse p) (.var u1) (.var u2) =>
        (if u1 == v then hasIn p w else true) && (if u2 == v then hasOut p w else true)
      | .objectPropertyAtom (.named p) (.var u) (.ind b) =>
        if u == v then
          p == topObjectProperty || (p != bottomObjectProperty && m.graph.edge p w (m.indVal b))
        else true
      | .objectPropertyAtom (.named p) (.ind b) (.var u) =>
        if u == v then
          p == topObjectProperty || (p != bottomObjectProperty && m.graph.edge p (m.indVal b) w)
        else true
      | .objectPropertyAtom (.inverse p) (.var u) (.ind b) =>
        if u == v then
          p == topObjectProperty || (p != bottomObjectProperty && m.graph.edge p (m.indVal b) w)
        else true
      | .objectPropertyAtom (.inverse p) (.ind b) (.var u) =>
        if u == v then
          p == topObjectProperty || (p != bottomObjectProperty && m.graph.edge p w (m.indVal b))
        else true
      | _ => true

def filteredVarAssignments (m : SROIQDModel) (namedInds : List IRI)
    (body : List SWRLAtom) : List IRI → List (List (IRI × IRI))
  | [] => [[]]
  | v :: vs =>
    let cands := candidateIndsForVar m namedInds body v
    if cands.isEmpty then []
    else
      let rest := filteredVarAssignments m namedInds body vs
      cands.flatMap fun a => rest.map fun env => (v, a) :: env

/-- Outcome of checking one ground rule instance in a finite model. -/
inductive GroundCheck where
  | ok
  | violated
  | unknown
  deriving DecidableEq

/-- The body of a ground instance: `some false` if an atom is false, otherwise `none` if an atom
    cannot be evaluated, otherwise `some true`. -/
def groundBodyStatus (ev : SWRLAtom → Option Bool) : List SWRLAtom → Option Bool
  | [] => some true
  | b :: bs =>
    match ev b with
    | some false => some false
    | some true => groundBodyStatus ev bs
    | none => if groundBodyStatus ev bs == some false then some false else none

/-- The head of a ground instance whose body holds: the first atom that is not true decides. -/
def groundHeadStatus (ev : SWRLAtom → Option Bool) : List SWRLAtom → GroundCheck
  | [] => .ok
  | h :: hs =>
    match ev h with
    | some true => groundHeadStatus ev hs
    | some false => .violated
    | none => .unknown

/-- Check one ground rule instance; `ev` evaluates its atoms. -/
def checkGroundRule (ev : SWRLAtom → Option Bool) (gr : SWRLRule) : GroundCheck :=
  match groundBodyStatus ev gr.body with
  | some false => .ok
  | none => .unknown
  | some true => groundHeadStatus ev gr.head

/-- The ground instance of `r` for an assignment of its variables to named individuals. -/
def groundInstance (r : SWRLRule) (env : List (IRI × IRI)) : SWRLRule :=
  r.subst (env.map fun (v, a) => (v, Individual.named a)) []

inductive ScanResult where
  | abort
  | full (acc : List SWRLRule)
  | cont (acc : List SWRLRule)

/-- Check the instances of `r` for `envs`, collecting violated ones (newest first) in `acc`. -/
def scanInstances (ev : SWRLAtom → Option Bool) (maxBatch : Nat) (r : SWRLRule) :
    List (List (IRI × IRI)) → List SWRLRule → ScanResult
  | [], acc => .cont acc
  | env :: envs, acc =>
    let gr := groundInstance r env
    match checkGroundRule ev gr with
    | .ok => scanInstances ev maxBatch r envs acc
    | .unknown => .abort
    | .violated =>
      if (gr :: acc).length ≥ maxBatch then .full (gr :: acc)
      else scanInstances ev maxBatch r envs (gr :: acc)

/-- Check the data assignments of a data-variable/built-in rule instance `r1` (no individual
    variables) in `m`, collecting violated concrete ground rules (newest first) in `acc`. -/
def scanDataEnvs (m : SROIQDModel) (maxBatch : Nat) (r1 : SWRLRule) :
    List (List (IRI × Value)) → List SWRLRule → ScanResult
  | [], acc => .cont acc
  | envD :: envsD, acc =>
    match DataModelCheck.checkDataRule m (evalGroundAtomInModel m) r1 envD with
    | .ok => scanDataEnvs m maxBatch r1 envsD acc
    | .unknown => .abort
    | .violated =>
      match DataModelCheck.buildViolatedDataRules r1 envD with
      | none => .abort
      | some grs =>
        let acc' := grs ++ acc
        if acc'.length ≥ maxBatch then .full acc'
        else scanDataEnvs m maxBatch r1 envsD acc'

/-- Check the instances of a rule `r` with data variables or built-ins for individual
    assignments `envsI`, enumerating model data values per instance. -/
def scanDataInstances (m : SROIQDModel) (maxBatch : Nat) (r : SWRLRule) :
    List (List (IRI × IRI)) → List SWRLRule → ScanResult
  | [], acc => .cont acc
  | env :: envs, acc =>
    let r1 := groundInstance r env
    match DataModelCheck.enumDataEnvs m r1.body r1.dVars with
    | none => .abort
    | some envsD =>
      match scanDataEnvs m maxBatch r1 envsD acc with
      | .abort => .abort
      | .full acc' => .full acc'
      | .cont acc' => scanDataInstances m maxBatch r envs acc'

/-- Some atom among `atoms` is false under the assignment `env`, which may be partial. -/
def deadUnder (ev : SWRLAtom → Option Bool) (atoms : List SWRLAtom) (env : List (IRI × IRI)) : Bool :=
  let sub := env.map fun (v, a) => (v, Individual.named a)
  atoms.any fun a => ev (a.subst sub []) == some false

/-- The assignments of `vars` to `cands` under which no atom of `body` is false, in the order of
    `filteredVarAssignments`. A partial assignment is dropped as soon as an atom is false, so a rule that joins
    its variables by properties costs what the join holds, not the product of the candidates. -/
def joinVarAssignments (ev : SWRLAtom → Option Bool) (cands : IRI → List IRI) (body : List SWRLAtom) :
    List IRI → List (List (IRI × IRI))
  | [] => [[]]
  | v :: vs =>
    let atoms := body.filter fun a => a.iVars.contains v
    let rest := joinVarAssignments ev cands body vs
    (cands v).flatMap fun a => rest.filterMap fun env =>
      if deadUnder ev atoms ((v, a) :: env) then none else some ((v, a) :: env)

/-- Check the instances of a rule without data variables over the assignments that can make its body true. -/
def scanJoined (m : SROIQDModel) (ev : SWRLAtom → Option Bool) (namedInds : List IRI) (maxBatch : Nat)
    (r : SWRLRule) (acc : List SWRLRule) : ScanResult :=
  scanInstances ev maxBatch r (if r.iVars.Nodup then
      joinVarAssignments ev (candidateIndsForVar m namedInds r.body) r.body r.iVars
    else filteredVarAssignments m namedInds r.body r.iVars) acc

/-- Check every rule in turn; `scan` checks the instances of one without data variables or built-ins. -/
def scanRules (m : SROIQDModel) (scan : SWRLRule → List SWRLRule → ScanResult) (namedInds : List IRI)
    (maxBatch : Nat) : List SWRLRule → List SWRLRule → Option (List SWRLRule)
  | [], acc => some acc.reverse
  | r :: rs, acc =>
    let res :=
      if r.hasDVars || r.hasBuiltins then
        scanDataInstances m maxBatch r (filteredVarAssignments m namedInds r.body r.iVars) acc
      else scan r acc
    match res with
    | .abort => none
    | .full acc => some acc.reverse
    | .cont acc => scanRules m scan namedInds maxBatch rs acc

/-- Find violated ground instances of multi-variable SWRL rules in a verified finite model `m`
    (batched up to `maxBatch` per CEGAR round).
    Returns `some []` if all groundings are verified satisfied in `m`,
    `some grs` (non-empty) if violated ground instances are found, or `none` if uncertain.
    `some []` is proved sound by `findViolatedGroundRules_sound`. -/
def findViolatedGroundRules (m : SROIQDModel) (namedInds : List IRI)
    (rules : List SWRLRule) (maxBatch : Nat := 64) : Option (List SWRLRule) :=
  let idx := ModelIndex.build m
  scanRules m (scanJoined m (evalGroundAtomIdx idx) namedInds maxBatch) namedInds maxBatch rules []

/-- Scan every candidate assignment: the plain form of `scanJoined`. -/
def scanAll (m : SROIQDModel) (namedInds : List IRI) (maxBatch : Nat) (r : SWRLRule)
    (acc : List SWRLRule) : ScanResult :=
  scanInstances (evalGroundAtomInModel m) maxBatch r (filteredVarAssignments m namedInds r.body r.iVars) acc

/-- Replace occurrences of a specific named individual `ind` with a fresh variable `v` in an `IArg`. -/
def abstractIndIArg (ind v : IRI) : IArg → IArg
  | .ind (.named x) => if x == ind then .var v else .ind (.named x)
  | a => a

def abstractIndAtom (ind v : IRI) : SWRLAtom → SWRLAtom
  | .classAtom c a => .classAtom c (abstractIndIArg ind v a)
  | .objectPropertyAtom r a1 a2 => .objectPropertyAtom r (abstractIndIArg ind v a1) (abstractIndIArg ind v a2)
  | .dataPropertyAtom p a1 a2 => .dataPropertyAtom p (abstractIndIArg ind v a1) a2
  | .sameIndividualAtom a1 a2 => .sameIndividualAtom (abstractIndIArg ind v a1) (abstractIndIArg ind v a2)
  | .differentIndividualsAtom a1 a2 => .differentIndividualsAtom (abstractIndIArg ind v a1) (abstractIndIArg ind v a2)
  | a => a

/-- Fold a single-head connected ground SWRL rule into a `topObjectProperty`-free
    single-anchor axiom by rolling up all non-anchor body individuals via singleton
    nominal guards `{a}` (keeping head individuals concrete) before applying
    `encodeSingleIndGroundRule`, falling back to `encodeGroundRule` if disconnected. -/
def encodeSingleHeadGroundRuleSmart (gr : SWRLRule) : Option (List Axiom) :=
  match encodeSingleIndGroundRule gr with
  | some axs => some axs
  | none =>
    let headInds := (gr.head.flatMap SWRLAtom.namedIndividuals).eraseDups
    let anchor? := headInds.head?
    let bodyInds := (gr.body.flatMap SWRLAtom.namedIndividuals).eraseDups
    let toRoll := match anchor? with
      | some anc => bodyInds.filter (· != anc)
      | none => bodyInds
    let rollPass (cur : SWRLRule) : SWRLRule :=
      toRoll.foldl (fun acc a =>
        let v := "urn:swrl:ground#" ++ a
        let absRule : SWRLRule := {
          body := acc.body.map (abstractIndAtom a v),
          head := acc.head
        }
        match rollupOneIndVar [a] absRule v with
        | some rolled => rolled
        | none => acc) cur
    let folded := rollPass (rollPass gr)
    encodeSingleIndGroundRule folded <|> encodeGroundRule gr

/-- Fold a connected ground SWRL rule into `topObjectProperty`-free single-anchor axioms
    by splitting multi-atom heads and rolling up non-anchor body individuals. -/
def encodeGroundRuleSmart (gr : SWRLRule) : Option (List Axiom) :=
  if gr.head.length ≤ 1 then
    encodeSingleHeadGroundRuleSmart gr
  else
    (gr.head.mapM fun h => encodeSingleHeadGroundRuleSmart { body := gr.body, head := [h] }).map List.flatten

/-- A model found by the fast check's CEGAR loop: `model` passed `checkModel` for the normalized
    `ontology` (the input ontology, the statically encoded rules and the ground rule instances the
    loop added) and satisfies every ground instance of `lazyRules` over `namedInds` (`rulesOk`).
    `roleRules` / `chains` are the normalized RBox, `closed` its role closure and `simpleRoles`
    the roles already checked simple against it. -/
structure FastWitness where
  ontology : Ontology
  model : SROIQDModel
  namedInds : List IRI
  lazyRules : List SWRLRule
  rulesOk : findViolatedGroundRules model namedInds lazyRules = some []
  roleRules : Sabrina.ALC.RoleTheory
  chains : List Sabrina.RoleChains.Chain
  closed : Sabrina.ALC.RoleTheory
  simpleRoles : List Sabrina.ALC.OrientedRole

/-- Encode the static rules: each is lowered directly (unary encoding of its roll-up, or the
    DL-safe encoding when small), or kept for lazy instantiation. Returns the axioms and the
    lazy rules. -/
def staticPass (namedInds : List IRI) :
    List SWRLRule → List Axiom → List SWRLRule → Except String (List Axiom × List SWRLRule)
  | [], axs, lazy => .ok (axs, lazy)
  | r :: rs, axs, lazy =>
    if namedInds.length > 1 && !r.iVars.isEmpty then
      -- Use verified lazy CEGAR when > 1 named individual to avoid `oneOf(N)` GCI branching
      staticPass namedInds rs axs (lazy ++ [r])
    else
      let rInd := rollupLocalIndVars namedInds r
      match encodeUnaryRule namedInds rInd with
      | some a => staticPass namedInds rs (axs ++ a) lazy
      | none =>
        let estSize := namedInds.length ^ rInd.iVars.length
        if rInd.iVars.isEmpty || estSize ≤ 64 then
          match encodeDLSafeRule namedInds rInd with
          | some a => staticPass namedInds rs (axs ++ a) lazy
          | none => throw "failed to encode DL-safe SWRL rule"
        else staticPass namedInds rs axs (lazy ++ [rInd])

/-- `owl:real` atoms or built-in data properties in a normalized problem: the CEGAR loop then
    stops, since its finite models are `datatypeMap` models. -/
def problemHasRealOrBuiltIn (p : Problem) : Bool :=
  p.allDataAtoms.any (fun | .datatype t | .restriction t _ => t == owlReal | _ => false) ||
  p.allDataProps.any (fun dp => dp == topDataProperty || dp == bottomDataProperty)

/-- Evidence about `p` from the tableau, or when `quick` only a model found without a search. -/
def proposeEvidence (quick : Bool) (p : Problem) (limits : SROIQD.Limits) :
    Option SROIQD.Evidence :=
  if quick then do
    let s ← SROIQD.initial p
    let m ← SROIQD.tryCanonicalModel p (SROIQD.buildStaticIndex p) s
    return .model m.val
  else SROIQD.propose p limits

/-- The lazy CEGAR loop: decide `baseOnt ++ activeAxs` with the tableau; on a model, check the
    lazy rules' ground instances in it and add the encodings of the violated ones. `none` means
    the loop stopped without an answer (out of rounds, no evidence, or nothing to add).
    `realGate` is checked on `activeAxs` each round: when the input is certified for the official
    semantics, the loop answers only while the condition of the transfer between the two datatype
    maps holds. When `quick`, it stops where a model takes a search. -/
def cegarLoop (quick : Bool) (baseOnt : Ontology) (namedInds : List IRI)
    (lazyRules : List SWRLRule) (realGate : Ontology → Bool) :
    Nat → List Axiom → Option (Option Bool × Option FastWitness)
  | 0, _ => none
  | n + 1, activeAxs =>
    let curOnt := baseOnt ++ activeAxs
    if !realGate activeAxs then none else
    match Normalize.normalizeWithDefs curOnt with
    | some (_, p) =>
      -- Only trust finite `datatypeMap` countermodels when `owl:real` / built-in data props aren't in play
      if problemHasRealOrBuiltIn p then none else
      let fallbackUnsat (_ : Unit) : Option (Option Bool × Option FastWitness) :=
        if Classification.fastConsistencyCheck curOnt == some false then some (some false, none)
        else none
      let limits := SROIQD.Limits.forProblem p
      match proposeEvidence quick p limits with
      | some ev =>
        if SROIQD.checkEvidence p limits.worlds ev then
          match ev with
          | .model m =>
            match hRules : findViolatedGroundRules m namedInds lazyRules with
            | some [] => -- Verified model satisfies all SWRL rules!
              let w : FastWitness := {
                ontology := curOnt
                model := m
                namedInds := namedInds
                lazyRules := lazyRules
                rulesOk := hRules
                roleRules := p.rules
                chains := p.chains
                closed := Sabrina.ALC.roleClosure p.rules
                simpleRoles := p.simpleRoles }
              some (some true, some w)
            | some grs =>
              let added := grs.filterMap encodeGroundRuleSmart
              if added.isEmpty then none
              else cegarLoop quick baseOnt namedInds lazyRules realGate n (activeAxs ++ added.flatten)
            | none => none
          -- Sound UNSAT: every axiom in `activeAxs` is a proved consequence of `lazyRules`
          | .refutation _ _ => some (some false, none)
        else fallbackUnsat ()
      | none => if quick then none else fallbackUnsat ()
    | none => none

/-- `fastConsistencyCheck`, then the exact `owl:real` tableau `decideRealOntology?`. Both are exact
    under the official semantics on every rule-free ontology. -/
def exactConsistency (x : Ontology) : Option Bool :=
  Classification.fastConsistencyCheck x <|> decideRealOntology? x

/-- Fast verified CEGAR consistency solver for OWL 2 DL + DL-Safe SWRL rules:
    - Small rules (≤ 8 named individuals and compact unary/rolled-up form) are lowered directly.
    - Larger ABoxes (`namedInds.length > 8`) or multi-variable rules are instantiated lazily via
      verified CEGAR only when violated by a kernel-verified countermodel `m`, falling back to
      exact smart encoding + `fastConsistencyCheck` if limits are reached (preserving soundness,
      completeness, and termination).
    A satisfiable verdict reached by the CEGAR loop also returns its verified model
    (`FastWitness`), which later checks can reuse.
    The lazy rules of an exact grounding have no data variables, so a `datatypeMap` model of them is
    a model under the official semantics for every ontology (`rulesDataGround`). -/
-- Pure data-aware CEGAR consistency check for open-data-source SWRL rules: runs `cegarLoop`
-- directly on rolled-up rules without incomplete concrete grounding.
def decideWithSWRLDataCegar? (o : Ontology) (namedInds : List IRI) (rules : List SWRLRule) :
    Except String (Option Bool × Option FastWitness) := do
  if rules.isEmpty then
    return (Classification.fastConsistencyCheck o, none)
  if let some err := diagnoseDLSafeRules rules then
    throw err
  let cert := o.realFree && rulesRealSafeBuiltins rules
  let rolled := rules.map fun r => (r, rollupLocalDataVars r)
  let (concrete, static) := rolled.partition (fun (_, r) => needsConcreteGrounding r)
  let (staticAxs, lazyObj) ← staticPass namedInds (static.map Prod.snd) [] []
  let lazyAll := lazyObj ++ concrete.map Prod.snd
  let baseOnt := o ++ staticAxs
  if lazyAll.isEmpty then
    return (exactConsistency baseOnt, none)
  if !cert || (baseOnt.realFree && rulesRealSafeBuiltins lazyAll) then
    if let some res := cegarLoop false baseOnt namedInds lazyAll
        (fun active => !cert || active.realFree) 32 [] then
      return res
  return (none, none)

def decideWithSWRLFastWitness? (o : Ontology) (namedInds : List IRI) (rules : List SWRLRule) :
    Except String (Option Bool × Option FastWitness) := do
  if rules.isEmpty then
    return (Classification.fastConsistencyCheck o, none)
  if let some err := diagnoseDLSafeRules rules then
    throw err
  let rolled := rules.map fun r => (r, rollupLocalDataVars r)
  let (concrete, static) := rolled.partition (fun (_, r) => needsConcreteGrounding r)
  -- C.1 Tier 1: when concrete grounding is not exact on open data sources, try exact
  -- data-aware CEGAR first before falling back to incomplete concrete grounding.
  if !concreteGroundingExact o rules && !concrete.isEmpty && rulesRealSafeBuiltins rules &&
      !rules.any SWRLRule.hasTemporalBuiltin then
    if let .ok (some b, w) := decideWithSWRLDataCegar? o namedInds rules then
      return (some b, w)
  let grounded ← groundConcreteRules o namedInds concrete (static.flatMap fun (_, r) => headDataCandidates r)
  let (staticAxs, lazyRules) ← staticPass namedInds (static.map Prod.snd) (grounded.map Prod.fst) []
  let baseOnt := o ++ staticAxs
  if lazyRules.isEmpty then
    return (exactConsistency baseOnt, none)
  -- Verified lazy CEGAR loop for larger ABoxes / multi-variable rules
  if let some res := cegarLoop false baseOnt namedInds lazyRules
      (fun _ => rulesDataGround lazyRules) 32 [] then
    return res
  -- Fallback: guarded nominal-anchored exact encoding + fast/exact decision
  -- (guarantees completeness & termination without `ObjectOneOf(namedInds)` blowup)
  let useAuxGuard := namedInds.length > 1
  let guardCls? :=
    if useAuxGuard then
      let g := freshGuardClass baseOnt lazyRules
      if g != thing && g != nothing && !ontologyHasClass g baseOnt && !rulesHaveClass g lazyRules then
        some g
      else none
    else none
  let guardExpr : ClassExpr := match guardCls? with
    | some g => .named g
    | none => .oneOf (namedInds.map Individual.named)
  let guardAxs : List Axiom := match guardCls? with
    | some g => dlSafeGuardAssertions g namedInds
    | none => []
  match groundAllRulesWithGuard namedInds guardExpr lazyRules with
  | some ruleAxs => return (exactConsistency (baseOnt ++ (guardAxs ++ ruleAxs)), none)
  | none => throw "failed to encode DL-safe SWRL rule"

/-- The conditions the CEGAR loop puts on a normalized problem before trusting a model of it:
    no `owl:real` or built-in data properties, and simple roles. Simplicity is checked from the
    cached closure when the RBox is unchanged, since it depends only on the RBox; then only roles
    not checked before are checked. -/
def FastWitness.problemOk (w : FastWitness) (p : Problem) : Bool :=
  let hasRealOrBuiltIn :=
    p.allDataAtoms.any (fun | .datatype t | .restriction t _ => t == owlReal | _ => false) ||
    p.allDataProps.any (fun dp => dp == topDataProperty || dp == bottomDataProperty)
  let simple :=
    if p.rules == w.roleRules && p.chains == w.chains then
      (p.simpleRoles.filter (!w.simpleRoles.contains ·)).all fun r =>
        (Sabrina.RoleChains.SimpleRoles.firstComposite w.closed w.chains r).isNone
    else p.checkSimple
  !hasRealOrBuiltIn && simple

/-- Whether the witness model also satisfies `extra`: the same checks the CEGAR loop used to
    accept it (`checkModel` on the normalized ontology, now with `extra`, simple roles, no
    `owl:real` or built-in data properties; every ground rule instance is satisfied by `rulesOk`). A `true`
    answer shows `ontology ++ extra` satisfiable with the rules, on the same basis as the fast
    check's own satisfiable verdict. `extra` may only name individuals the rules range over. -/
def FastWitness.satisfies (w : FastWitness) (extra : List Axiom) : Bool :=
  (extra.flatMap axiomNamedInds).all (w.namedInds.contains ·) &&
  match Normalize.normalizeWithDefs (w.ontology ++ extra) with
  | some (_, p) =>
    -- The rules need no new check: `model`, `namedInds` and `lazyRules` are unchanged (`rulesOk`).
    w.problemOk p && checkModel p w.model
  | none => false

/-- Whether `s` occurs as a class or property name anywhere in `c`. -/
private def classExprMentions (s : IRI) : ClassExpr → Bool
  | .named c => c == s
  | .complement c => classExprMentions s c
  | .intersection a b | .union a b => classExprMentions s a || classExprMentions s b
  | .oneOf _ => false
  | .objectSome r c | .objectAll r c | .objectMin _ r c | .objectMax _ r c | .objectExact _ r c =>
    atomRoleIRI r == s || classExprMentions s c
  | .objectValue r _ | .objectSelf r => atomRoleIRI r == s
  | .dataSome p _ | .dataAll p _ | .dataValue p _ | .dataMin _ p _ | .dataMax _ p _
  | .dataExact _ p _ => p == s

def atomMentions (s : IRI) : SWRLAtom → Bool
  | .classAtom c _ => classExprMentions s c
  | .objectPropertyAtom r _ _ => atomRoleIRI r == s
  | .dataPropertyAtom p _ _ => p == s
  | .dataRangeAtom .. | .sameIndividualAtom .. | .differentIndividualsAtom .. | .builtinAtom .. => false

def ruleMentions (s : IRI) (r : SWRLRule) : Bool :=
  r.body.any (atomMentions s) || r.head.any (atomMentions s)

def modelWithGraph (m : SROIQDModel) (atoms : List (String × m.graph.World))
    (edges : List (String × m.graph.World × m.graph.World))
    (dataEdges : List (String × m.graph.World × Value) := m.dataEdges) : SROIQDModel :=
  { graph := { additionalWorlds := m.graph.additionalWorlds, atoms, edges }
    nominals := m.nominals, anons := m.anons, dataEdges }

/-- Reflexive-transitive closure of told named `SubClassOf` / `EquivalentClasses` in `o`:
    when `up = true`, returns `c` and all told superclasses of `c`; when `up = false`,
    returns `c` and all told subclasses of `c` (excluding `owl:Thing` and `owl:Nothing`). -/
def toldClassClosure (o : Ontology) (up : Bool) (c : IRI) : List IRI := Id.run do
  let mut adj : Std.HashMap IRI (Array IRI) := {}
  let addEdge (adj : Std.HashMap IRI (Array IRI)) (u v : IRI) : Std.HashMap IRI (Array IRI) :=
    if u == thing || u == nothing || v == thing || v == nothing then adj
    else adj.alter u fun prev => some ((prev.getD #[]).push v)
  for ax in o do
    match ax with
    | .subClassOf (.named a) (.named b) =>
      adj := if up then addEdge adj a b else addEdge adj b a
    | .equivalentClasses cs =>
      let named := cs.filterMap fun | .named x => some x | _ => none
      match named with
      | a :: rest =>
        for b in rest do
          adj := addEdge (addEdge adj a b) b a
      | [] => pure ()
    | _ => pure ()
  let mut visited : Std.HashSet IRI := ({} : Std.HashSet IRI).insert c
  let mut queue : Array IRI := #[c]
  let mut head : Nat := 0
  while head < queue.size do
    let cur := queue[head]!
    head := head + 1
    for nxt in adj.getD cur #[] do
      if !visited.contains nxt then
        visited := visited.insert nxt
        queue := queue.push nxt
  return queue.toList

/-- Reflexive-transitive closure of told `SubDataPropertyOf` / `EquivalentDataProperties` in `o`:
    when `up = true`, returns `dp` and all told super-properties; when `up = false`,
    returns `dp` and all told sub-properties (excluding `topDataProperty` / `bottomDataProperty`). -/
def toldDataPropClosure (o : Ontology) (up : Bool) (dp : IRI) : List IRI := Id.run do
  let mut adj : Std.HashMap IRI (Array IRI) := {}
  let addEdge (adj : Std.HashMap IRI (Array IRI)) (u v : IRI) : Std.HashMap IRI (Array IRI) :=
    if u == topDataProperty || u == bottomDataProperty ||
       v == topDataProperty || v == bottomDataProperty then adj
    else adj.alter u fun prev => some ((prev.getD #[]).push v)
  for ax in o do
    match ax with
    | .subDataProperty a b =>
      adj := if up then addEdge adj a b else addEdge adj b a
    | .equivalentDataProperties dps =>
      match dps with
      | a :: rest =>
        for b in rest do
          adj := addEdge (addEdge adj a b) b a
      | [] => pure ()
    | _ => pure ()
  let mut visited : Std.HashSet IRI := ({} : Std.HashSet IRI).insert dp
  let mut queue : Array IRI := #[dp]
  let mut head : Nat := 0
  while head < queue.size do
    let cur := queue[head]!
    head := head + 1
    for nxt in adj.getD cur #[] do
      if !visited.contains nxt then
        visited := visited.insert nxt
        queue := queue.push nxt
  return queue.toList

/-- The edges an object fact `r(a, b)` forces through the role hierarchy `closed`: one per
    super-role of `r` (for an addition) or sub-role (for a removal), oriented by inverses. -/
def hierarchyEdges (m : SROIQDModel) (closed : Sabrina.ALC.RoleTheory) (up : Bool)
    (r : ObjectProperty) (a b : IRI) : List (String × m.graph.World × m.graph.World) :=
  let base : Sabrina.ALC.OrientedRole := match r with
    | .named n => (n, false)
    | .inverse n => (n, true)
  let related := base :: closed.filterMap fun (x, y) =>
    if up then (if x == base then some y else none) else (if y == base then some x else none)
  related.filterMap fun (n, inv) =>
    if n == topObjectProperty || n == bottomObjectProperty then none
    else some (if inv then (n, m.nomVal b, m.nomVal a) else (n, m.nomVal a, m.nomVal b))

/-- The model with one class assertion added with its told superclasses (or removed with its told
    subclasses), one object fact added/removed with its role-hierarchy closure, or one data
    assertion added/removed with its data-property hierarchy closure; and the names that changed. -/
def patchModel (o : Ontology) (m : SROIQDModel) (closed : Sabrina.ALC.RoleTheory) :
    Axiom → Option (SROIQDModel × List IRI)
  | .classAssertion (.named c) (.named a) =>
    if c == thing || c == nothing then none
    else
      let cs := toldClassClosure o true c
      let added := cs.map fun d => (d, m.nomVal a)
      some (modelWithGraph m (added ++ m.graph.atoms) m.graph.edges m.dataEdges, cs)
  | .classAssertion (.complement (.named c)) (.named a) =>
    if c == thing || c == nothing then none
    else
      let cs := toldClassClosure o false c
      let removed := cs.map fun d => (d, m.nomVal a)
      some (modelWithGraph m (m.graph.atoms.filter (!removed.contains ·)) m.graph.edges m.dataEdges, cs)
  | .objectAssertion r (.named a) (.named b) =>
    if atomRoleIRI r == topObjectProperty || atomRoleIRI r == bottomObjectProperty then none
    else
      let es := hierarchyEdges m closed true r a b
      some (modelWithGraph m m.graph.atoms (es ++ m.graph.edges) m.dataEdges, es.map (·.1))
  | .negativeObjectAssertion r (.named a) (.named b) =>
    if atomRoleIRI r == topObjectProperty || atomRoleIRI r == bottomObjectProperty then none
    else
      let es := hierarchyEdges m closed false r a b
      some (modelWithGraph m m.graph.atoms (m.graph.edges.filter (!es.contains ·)) m.dataEdges, es.map (·.1))
  | .dataAssertion dp (.named a) lit =>
    if dp == topDataProperty || dp == bottomDataProperty then none
    else match decodeLiteral lit with
      | none => none
      | some v =>
        let ps := toldDataPropClosure o true dp
        let added := ps.map fun p => (p, m.nomVal a, v)
        some (modelWithGraph m m.graph.atoms m.graph.edges (added ++ m.dataEdges), ps)
  | .negativeDataAssertion dp (.named a) lit =>
    if dp == topDataProperty || dp == bottomDataProperty then none
    else match decodeLiteral lit with
      | none => none
      | some v =>
        let ps := toldDataPropClosure o false dp
        let removed := ps.map fun p => (p, m.nomVal a, v)
        some (modelWithGraph m m.graph.atoms m.graph.edges (m.dataEdges.filter (!removed.contains ·)), ps)
  | _ => none

/-- Whether a one-fact change of the witness model satisfies `ontology ++ [ax]`, for a class,
    object property, or data property assertion (or its negation) `ax` on named individuals: the
    changed model passes `checkModel` on the normalized ontology with `ax`, and every ground
    instance of the rules that mention a changed name holds in it. Instances of the other rules
    evaluate as in the original model, where `rulesOk` showed them all satisfied. A `true` answer
    shows `ontology ++ [ax]` satisfiable with the rules, on the same basis as `satisfies`. -/
def FastWitness.satisfiesPatched (w : FastWitness) (ax : Axiom) : Bool :=
  (axiomNamedInds ax).all (w.namedInds.contains ·) &&
  match patchModel w.ontology w.model w.closed ax with
  | none => false
  | some (m', changed) =>
    match Normalize.normalizeWithDefs (w.ontology ++ [ax]) with
    | none => false
    | some (_, p) =>
      w.problemOk p && checkModel p m' &&
        findViolatedGroundRules m' w.namedInds
          (w.lazyRules.filter fun r => changed.any (ruleMentions · r) || r.hasDVars || r.hasBuiltins) == some []

/-- `decideWithSWRLFastWitness?` without the model. -/
def decideWithSWRLFast? (o : Ontology) (namedInds : List IRI) (rules : List SWRLRule) :
    Except String (Option Bool) :=
  (·.1) <$> decideWithSWRLFastWitness? o namedInds rules

/-- Result of probing a candidate model for `(ont, lazyRules)` during lazy CEGAR classification. -/
inductive CEGARProbeResult where
  | verifiedModel (m : SROIQDModel)
  | violated (newAxioms : List Axiom)
  | refuted
  | unknown

/-- Check whether a verified `SROIQDModel` witnesses satisfiability of class `a`. -/
def modelWitnessesClassSat (m : SROIQDModel) (a : IRI) : Bool :=
  m.graph.worlds.any fun w => m.graph.atom a w

/-- Check whether a verified `SROIQDModel` witnesses non-subsumption `a ⋢ b`. -/
def modelWitnessesNonSub (m : SROIQDModel) (a b : IRI) : Bool :=
  m.graph.worlds.any fun w => m.graph.atom a w && !m.graph.atom b w

/-! ### 8a. Elimination of Inert Head-Object-Property DL-Safe Rules -/

def objPropMentions (s : IRI) : ObjectProperty → Bool
  | .named r | .inverse r => r == s

def classExprHasObjProp (s : IRI) : ClassExpr → Bool
  | .named _ | .oneOf _ | .dataSome .. | .dataAll .. | .dataValue ..
  | .dataMin .. | .dataMax .. | .dataExact .. => false
  | .complement c => classExprHasObjProp s c
  | .intersection a b | .union a b => classExprHasObjProp s a || classExprHasObjProp s b
  | .objectSome r c | .objectAll r c | .objectMin _ r c | .objectMax _ r c | .objectExact _ r c =>
    objPropMentions s r || classExprHasObjProp s c
  | .objectValue r _ | .objectSelf r => objPropMentions s r

def axiomHasObjProp (s : IRI) : Axiom → Bool
  | .subClassOf a b => classExprHasObjProp s a || classExprHasObjProp s b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.any (classExprHasObjProp s)
  | .subObjectProperty a b | .inverseObjectProperties a b => objPropMentions s a || objPropMentions s b
  | .subObjectPropertyChain bs sup => bs.any (objPropMentions s) || objPropMentions s sup
  | .equivalentObjectProperties rs | .disjointObjectProperties rs => rs.any (objPropMentions s)
  | .objectPropertyDomain r c | .objectPropertyRange r c => objPropMentions s r || classExprHasObjProp s c
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r | .reflexiveObjectProperty r
  | .irreflexiveObjectProperty r | .symmetricObjectProperty r | .asymmetricObjectProperty r
  | .transitiveObjectProperty r => objPropMentions s r
  | .dataPropertyDomain _ c | .classAssertion c _ => classExprHasObjProp s c
  | .hasKey c rs _ => classExprHasObjProp s c || rs.any (objPropMentions s)
  | .objectAssertion r _ _ | .negativeObjectAssertion r _ _ => objPropMentions s r
  | .subDataProperty .. | .equivalentDataProperties .. | .disjointDataProperties ..
  | .dataPropertyRange .. | .functionalDataProperty .. | .datatypeDefinition ..
  | .sameIndividuals .. | .differentIndividuals .. | .dataAssertion .. | .negativeDataAssertion .. => false

def atomHasObjProp (s : IRI) : SWRLAtom → Bool
  | .classAtom c _ => classExprHasObjProp s c
  | .objectPropertyAtom r _ _ => objPropMentions s r
  | _ => false

def ruleHasObjProp (s : IRI) (r : SWRLRule) : Bool :=
  r.body.any (atomHasObjProp s) || r.head.any (atomHasObjProp s)

def bodyImpliesClass (o : Ontology) (body : List SWRLAtom) (v : IRI) (c : ClassExpr) : Bool :=
  body.any fun
    | .classAtom c' (.var v') => v' == v && c' == c
    | .objectPropertyAtom p a1 a2 =>
      (a1 == .var v && o.any (fun | .objectPropertyDomain p' c' => p' == p && c' == c | _ => false)) ||
      (a2 == .var v && o.any (fun | .objectPropertyRange p' c' => p' == p && c' == c | _ => false))
    | _ => false

/-- True when a DL-safe rule `body → s(vx, vz)` writes exclusively to a fresh/inert object
    property `s` that is never read by any rule or negatively constrained in `o` (allowing
    positive assertions and `ObjectPropertyDomain`/`ObjectPropertyRange` axioms already
    implied by `body`). Such rules can be eliminated without changing consistency or any
    class-expression entailment not mentioning `s`. -/
def isInertHeadObjPropRule (o : Ontology) (rules : List SWRLRule) (r : SWRLRule) : Bool :=
  match r.head with
  | [.objectPropertyAtom (.named s) (.var vx) (.var vz)] =>
    s != topObjectProperty && s != bottomObjectProperty &&
    !r.body.any (atomHasObjProp s) &&
    rules.all (fun r' => r' == r || !ruleHasObjProp s r') &&
    o.all fun ax =>
      !axiomHasObjProp s ax ||
      match ax with
      | .objectPropertyDomain (.named s') d =>
        s' == s && !classExprHasObjProp s d && bodyImpliesClass o r.body vx d
      | .objectPropertyRange (.named s') d =>
        s' == s && !classExprHasObjProp s d && bodyImpliesClass o r.body vz d
      | .objectAssertion (.named s') _ _ => s' == s
      | _ => false
  | _ => false

def extendObjProp {dm : DatatypeMap} (i : Interpretation dm) (s : IRI)
    (hsTop : s ≠ topObjectProperty) (hsBot : s ≠ bottomObjectProperty)
    (extra : i.Object → i.Object → Prop) : Interpretation dm where
  Object := i.Object
  objectNonempty := i.objectNonempty
  Data := i.Data
  dataNonempty := i.dataNonempty
  embedValue := i.embedValue
  embedValue_injective := i.embedValue_injective
  classes := i.classes
  objectProperties := fun p x y => if p = s then i.objectProperties s x y ∨ extra x y else i.objectProperties p x y
  dataProperties := i.dataProperties
  individuals := i.individuals
  datatypes := i.datatypes
  literalValue := i.literalValue
  lexicalAgreement := i.lexicalAgreement
  named := i.named
  namedIndividual := i.namedIndividual
  thingExt := i.thingExt
  nothingExt := i.nothingExt
  topObjectExt := fun x y => by simp [Ne.symm hsTop, i.topObjectExt]
  bottomObjectExt := fun x y => by simp [Ne.symm hsBot, i.bottomObjectExt]
  topDataExt := i.topDataExt
  bottomDataExt := i.bottomDataExt
  literalDatatypeExt := i.literalDatatypeExt
  datatypeAgreement := i.datatypeAgreement

/-- Eliminate all head-property-inert DL-safe rules from `rules`. -/
def dropInertHeadObjPropRules (o : Ontology) (rules : List SWRLRule) : List SWRLRule :=
  rules.filter fun r => !isInertHeadObjPropRule o rules r

/-- Split rules into eagerly encoded axioms and lazy rules: a rule whose individual roll-up keeps
    two or more variables on a larger ABox, or whose encoding exceeds `eagerBudget`, stays lazy. -/
def splitEagerLazy (namedInds : List IRI) (guardExpr : ClassExpr) (eagerBudget : Nat) :
    List SWRLRule → List Axiom × List SWRLRule
  | [] => ([], [])
  | r :: rs =>
    let (e, l) := splitEagerLazy namedInds guardExpr eagerBudget rs
    if (rollupLocalIndVarsWithGuard guardExpr r).iVars.length ≥ 2 && namedInds.length > 1 then
      (e, r :: l)
    else
      match encodeDLSafeRuleWithGuard namedInds guardExpr r eagerBudget with
      | some axs => (axs ++ e, l)
      | none => (e, r :: l)

/-- Partition DL-safe SWRL rules into eagerly lowered axioms (rules that encode compactly
    within `eagerBudget`) and remaining `lazyRules` to be instantiated on demand via CEGAR. -/
def partitionSWRLRulesForCEGAR (o : Ontology) (namedInds : List IRI)
    (rules : List SWRLRule) (extraForbidden : List IRI := [])
    (eagerBudget : Nat := 512) :
    Except String (Option IRI × List Axiom × List Axiom × List SWRLRule) := do
  if let some err := diagnoseDLSafeRules rules then throw err
  let activeRules := dropInertHeadObjPropRules o rules
  let rolled := activeRules.map fun r => (r, rollupLocalDataVars r)
  let (concrete, static) := rolled.partition (fun (_, r) => needsConcreteGrounding r)
  let useAuxGuard := namedInds.length > 1 && static.any (fun (_, r) => !r.iVars.isEmpty)
  let guardCls? : Option IRI :=
    if useAuxGuard then some (freshGuardClass o activeRules extraForbidden) else none
  let guardExpr : ClassExpr :=
    match guardCls? with
    | some g => .named g
    | none => .oneOf (namedInds.map Individual.named)
  let guardAxs : List Axiom :=
    match guardCls? with
    | some g => dlSafeGuardAssertions g namedInds
    | none => []
  let (eagerAxs, lazyRules) := splitEagerLazy namedInds guardExpr eagerBudget (static.map Prod.snd)
  let more ← groundConcreteRules o namedInds concrete (static.flatMap fun (_, r) => headDataCandidates r)
  return (guardCls?, guardAxs, eagerAxs ++ more.map Prod.fst, lazyRules)

/-- Propose and kernel-verify a finite `SROIQDModel` for `ont`, then check it against
    `lazyRules` on `namedInds`. Returns `.verifiedModel m` if `m` satisfies all `lazyRules`,
    `.violated newAxs` with encoded ground-rule axioms for violated instances, `.refuted`
    if `ont` is provably unsatisfiable, or `.unknown` if finite verification cannot decide. -/
def proposeAndVerifyModelForCEGAR (ont : Ontology) (namedInds : List IRI)
    (lazyRules : List SWRLRule) (maxBatch : Nat := 64) : CEGARProbeResult :=
  match Normalize.normalizeWithDefs ont with
  | none => .unknown
  | some (_, p) =>
    let hasRealOrBuiltIn :=
      p.allDataAtoms.any (fun | .datatype t | .restriction t _ => t == owlReal | _ => false) ||
      p.allDataProps.any (fun dp => dp == topDataProperty || dp == bottomDataProperty)
    if hasRealOrBuiltIn then .unknown
    else
      let limits := SROIQD.Limits.forProblem p
      match SROIQD.propose p limits with
      | none => .unknown
      | some ev =>
        if !(p.checkSimple && SROIQD.checkEvidence p limits.worlds ev) then .unknown
        else if !ev.isModel then .refuted
        else
          match ev with
          | .refutation _ _ => .refuted
          | .model m =>
            match findViolatedGroundRules m namedInds lazyRules maxBatch with
            | some [] => .verifiedModel m
            | some grs =>
              let newAxs := grs.foldl (fun acc gr =>
                match encodeGroundRuleSmart gr with
                | some gAxs => acc ++ gAxs
                | none => acc) []
              if newAxs.isEmpty then .unknown else .violated newAxs
            | none => .unknown

/-! ### 9. Soundness of the ground rule check

`findViolatedGroundRules m namedInds rules = some []` means every DL-safe rule in `rules` holds
in the interpretation of `m` (`findViolatedGroundRules_sound`). With `checkModel` on the
normalized ontology this gives satisfiability with the rules
(`satisfiableWithRules_of_checkModel`), which backs the verdicts of `FastWitness.satisfies`
and `FastWitness.satisfiesPatched`. The interpretation is `m.toInterpretation` with the defined
datatypes of the ontology reinterpreted (`Normalize.withExpandedDefs`), so that it also models
the ontology before datatype unfolding. -/

/-- The interpretation of a finite model, with the defined datatypes `defs` expanded. -/
abbrev modelInterp (m : SROIQDModel) (defs : Normalize.DatatypeDefs)
    (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none) : Interpretation datatypeMap :=
  Normalize.withExpandedDefs m.toInterpretation defs hlit hbi

section GroundCheckSoundness

variable (m : SROIQDModel) (defs : Normalize.DatatypeDefs)
  (hlit : defs.lookup literalDatatype = none)
  (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none)

def ruleCheckedOk (m : SROIQDModel) (namedInds : List IRI) (r : SWRLRule) : Prop :=
  ∀ env ∈ filteredVarAssignments m namedInds r.body r.iVars,
    if r.hasDVars || r.hasBuiltins then
      ∃ envsD, DataModelCheck.enumDataEnvs m (groundInstance r env).body (groundInstance r env).dVars = some envsD ∧
        ∀ envD ∈ envsD,
          DataModelCheck.checkDataRule m (evalGroundAtomInModel m) (groundInstance r env) envD = .ok
    else
      checkGroundRule (evalGroundAtomInModel m) (groundInstance r env) = .ok

end GroundCheckSoundness

section PatchSoundness

private theorem mem_iff_of_filter_eq {β : Type} {l l' : List β} {key : β → String} {s : String}
    (hf : l.filter (fun e => key e == s) = l'.filter (fun e => key e == s)) {e : β}
    (hk : key e = s) : e ∈ l ↔ e ∈ l' := by
  have h : ∀ k : List β, e ∈ k ↔ e ∈ k.filter (fun e => key e == s) := fun k => by
    simp [List.mem_filter, hk]
  rw [h l, h l', hf]

private theorem contains_filter_fst {α : Type} [BEq α] (s : String) (x : α) :
    ∀ k : List (String × α), k.contains (s, x) = (k.filter (fun e => e.1 == s)).contains (s, x)
  | [] => rfl
  | (k0, y) :: rest => by
    have ih := contains_filter_fst s x rest
    by_cases hk : k0 = s
    · subst hk
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.contains_cons, ih]
    · have hne : (k0 == s) = false := by simpa using hk
      have hb : ((s, x) == (k0, y)) = false := by
        show (s == k0 && x == y) = false
        have : (s == k0) = false := by
          cases h : s == k0
          · rfl
          · exact absurd (beq_iff_eq.mp h).symm hk
        simp [this]
      simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte, List.contains_cons, hb,
        Bool.false_or, ih]

private theorem contains_eq_of_filter_eq {α : Type} [BEq α] {l l' : List (String × α)} {s : String}
    (hf : l.filter (fun e => e.1 == s) = l'.filter (fun e => e.1 == s)) (x : α) :
    l.contains (s, x) = l'.contains (s, x) := by
  rw [contains_filter_fst s x l, contains_filter_fst s x l', hf]

private theorem any_eq_of_filter_eq {β : Type} {l l' : List β} {key : β → String} {s : String}
    (hf : l.filter (fun e => key e == s) = l'.filter (fun e => key e == s)) {g : β → Bool}
    (hg : ∀ e, g e = true → key e = s) : l.any g = l'.any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨e, he, hge⟩; exact ⟨e, (mem_iff_of_filter_eq hf (hg e hge)).mp he, hge⟩
  · rintro ⟨e, he, hge⟩; exact ⟨e, (mem_iff_of_filter_eq hf (hg e hge)).mpr he, hge⟩

private theorem filterMap_eq_of_filter_eq {β γ : Type} {l l' : List β} {key : β → String} {s : String}
    (hf : l.filter (fun e => key e == s) = l'.filter (fun e => key e == s)) {f : β → Option γ}
    (hnone : ∀ e, key e ≠ s → f e = none) : l.filterMap f = l'.filterMap f := by
  have h1 : ∀ xs : List β, xs.filterMap f = (xs.filter (fun e => key e == s)).filterMap f := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases hk : key x = s
      · simp only [List.filter_cons, List.filterMap_cons, hk, beq_self_eq_true, ↓reduceIte, ih]
      · have hbe : (key x == s) = false := by simpa using hk
        simp only [List.filter_cons, List.filterMap_cons, hbe, Bool.false_eq_true, ↓reduceIte, hnone x hk, ih]
  rw [h1 l, h1 l', hf]

variable {m : SROIQDModel} {atoms : List (String × m.graph.World)}
  {edges : List (String × m.graph.World × m.graph.World)}
  {dataEdges : List (String × m.graph.World × Value)} {changed : List IRI}
  (hA : ∀ s, s ∉ changed → atoms.filter (fun e => e.1 == s) = m.graph.atoms.filter (fun e => e.1 == s))
  (hE : ∀ s, s ∉ changed → edges.filter (fun e => e.1 == s) = m.graph.edges.filter (fun e => e.1 == s))
  (hD : ∀ s, s ∉ changed → dataEdges.filter (fun e => e.1 == s) = m.dataEdges.filter (fun e => e.1 == s))

private theorem indVal_patched (i : Individual) :
    (modelWithGraph m atoms edges dataEdges).indVal i = m.indVal i := rfl

include hA in
private theorem atom_patched {s : IRI} (hs : s ∉ changed) (x : m.graph.World) :
    (modelWithGraph m atoms edges dataEdges).graph.atom s x = m.graph.atom s x :=
  contains_eq_of_filter_eq (hA s hs) x

include hE in
private theorem edge_patched {s : IRI} (hs : s ∉ changed) (x y : m.graph.World) :
    (modelWithGraph m atoms edges dataEdges).graph.edge s x y = m.graph.edge s x y :=
  contains_eq_of_filter_eq (hE s hs) (x, y)

include hE in
private theorem out_patched {s : IRI} (hs : s ∉ changed) (x : m.graph.World) :
    ((modelWithGraph m atoms edges dataEdges).graph.edges.any fun (ep, src, _) => ep == s && src == x) =
      (m.graph.edges.any fun (ep, src, _) => ep == s && src == x) := by
  simp only [modelWithGraph]
  exact any_eq_of_filter_eq (key := fun e => e.1) (hE s hs) fun e he => by
    simp only [Bool.and_eq_true, beq_iff_eq] at he; exact he.1

include hE in
private theorem in_patched {s : IRI} (hs : s ∉ changed) (x : m.graph.World) :
    ((modelWithGraph m atoms edges dataEdges).graph.edges.any fun (ep, _, dst) => ep == s && dst == x) =
      (m.graph.edges.any fun (ep, _, dst) => ep == s && dst == x) := by
  simp only [modelWithGraph]
  exact any_eq_of_filter_eq (key := fun e => e.1) (hE s hs) fun e he => by
    simp only [Bool.and_eq_true, beq_iff_eq] at he; exact he.1

include hD in
private theorem hasDataEdge_patched {s : IRI} (hs : s ∉ changed) (x : m.graph.World) (v : Value) :
    (modelWithGraph m atoms edges dataEdges).hasDataEdge s x v = m.hasDataEdge s x v := by
  simp only [SROIQDModel.hasDataEdge, modelWithGraph]
  exact any_eq_of_filter_eq (key := fun e => e.1) (hD s hs) fun e he => by
    simp only [Bool.and_eq_true, beq_iff_eq] at he; exact he.1.1

include hD in
private theorem dataValues_patched {s : IRI} (hs : s ∉ changed) (x : m.graph.World) :
    (modelWithGraph m atoms edges dataEdges).dataValues s x = m.dataValues s x := by
  simp only [SROIQDModel.dataValues, modelWithGraph]
  congr 1
  exact filterMap_eq_of_filter_eq (key := fun e => e.1) (hD s hs) fun e hne => by
    have hbe : (e.1 == s) = false := by simpa using hne
    simp [hbe]

include hE in
private theorem roleEdge_patched {r : ObjectProperty} (hr : atomRoleIRI r ∉ changed)
    (x y : m.graph.World) :
    roleEdge (modelWithGraph m atoms edges dataEdges) r x y = roleEdge m r x y := by
  cases r <;> exact edge_patched hE hr _ _

include hE in
private theorem succFlags_patched {r : ObjectProperty} (hr : atomRoleIRI r ∉ changed)
    (w : m.graph.World) {f g : m.graph.World → Option Bool} (hfg : ∀ y, f y = g y) (d : Bool) :
    succFlags (modelWithGraph m atoms edges dataEdges) r w f d = succFlags m r w g d := by
  obtain rfl : f = g := funext hfg
  have he : roleEdge (modelWithGraph m atoms edges dataEdges) r w = roleEdge m r w :=
    funext (roleEdge_patched hE hr w)
  unfold succFlags
  split
  · rfl
  · exact congrArg (fun e : m.graph.World → Bool =>
      m.graph.worlds.mapM fun y => if e y then f y else some d) he

include hD in
private theorem countValues_patched {dp : IRI} (hdp : dp ∉ changed) (w : m.graph.World)
    (dr : DataRange) :
    countValues (modelWithGraph m atoms edges dataEdges) w dp dr = countValues m w dp dr := by
  simp only [countValues, dataValues_patched hD hdp]

private theorem notMem_restriction {changed : List IRI} {r : ObjectProperty} {c : ClassExpr}
    (h : ∀ t ∈ changed, (atomRoleIRI r == t || classExprMentions t c) = false) :
    atomRoleIRI r ∉ changed ∧ ∀ t ∈ changed, classExprMentions t c = false :=
  ⟨fun hc => by have := h _ hc; simp at this, fun t ht => (Bool.or_eq_false_iff.mp (h t ht)).2⟩

private theorem notMem_data {changed : List IRI} {dp : IRI}
    (h : ∀ t ∈ changed, (dp == t) = false) : dp ∉ changed := fun hc => by
  have := h _ hc; simp at this

private theorem notMem_named {changed : List IRI} {c : IRI}
    (h : ∀ t ∈ changed, classExprMentions t (.named c) = false) : c ∉ changed := by
  intro hc; have := h c hc; simp [classExprMentions] at this

include hA hE hD in
private theorem evalClassExprInModel_patched :
    ∀ (c : ClassExpr) (w : m.graph.World), (∀ t ∈ changed, classExprMentions t c = false) →
      evalClassExprInModel (modelWithGraph m atoms edges dataEdges) w c = evalClassExprInModel m w c
  | .named c, w, h => by
    simp only [evalClassExprInModel, atom_patched hA (notMem_named h)]
  | .complement c, w, h => by
    simp only [evalClassExprInModel]
    rw [evalClassExprInModel_patched c w (fun t ht => by simpa [classExprMentions] using h t ht)]
  | .intersection c d, w, h => by
    have hc : ∀ t ∈ changed, classExprMentions t c = false := fun t ht => by
      have := h t ht; simp only [classExprMentions, Bool.or_eq_false_iff] at this; exact this.1
    have hd : ∀ t ∈ changed, classExprMentions t d = false := fun t ht => by
      have := h t ht; simp only [classExprMentions, Bool.or_eq_false_iff] at this; exact this.2
    simp only [evalClassExprInModel]
    rw [evalClassExprInModel_patched c w hc, evalClassExprInModel_patched d w hd]
  | .union c d, w, h => by
    have hc : ∀ t ∈ changed, classExprMentions t c = false := fun t ht => by
      have := h t ht; simp only [classExprMentions, Bool.or_eq_false_iff] at this; exact this.1
    have hd : ∀ t ∈ changed, classExprMentions t d = false := fun t ht => by
      have := h t ht; simp only [classExprMentions, Bool.or_eq_false_iff] at this; exact this.2
    simp only [evalClassExprInModel]
    rw [evalClassExprInModel_patched c w hc, evalClassExprInModel_patched d w hd]
  | .oneOf _, _, _ => rfl
  | .objectValue (.named r) ind, w, h => by
    have hr : r ∉ changed := by
      intro hm; have := h r hm; simp [classExprMentions, atomRoleIRI] at this
    simp only [evalClassExprInModel, indVal_patched, edge_patched hE hr]
  | .objectValue (.inverse r) ind, w, h => by
    have hr : r ∉ changed := by
      intro hm; have := h r hm; simp [classExprMentions, atomRoleIRI] at this
    simp only [evalClassExprInModel, indVal_patched, edge_patched hE hr]
  | .objectSelf (.named r), w, h => by
    have hr : r ∉ changed := by
      intro hm; have := h r hm; simp [classExprMentions, atomRoleIRI] at this
    simp only [evalClassExprInModel, edge_patched hE hr]
  | .objectSelf (.inverse r), w, h => by
    have hr : r ∉ changed := by
      intro hm; have := h r hm; simp [classExprMentions, atomRoleIRI] at this
    simp only [evalClassExprInModel, edge_patched hE hr]
  | .dataValue dp l, w, h => by
    have hdp : dp ∉ changed := by
      intro hm; have := h dp hm; simp [classExprMentions] at this
    simp only [evalClassExprInModel, hasDataEdge_patched hD hdp]
  | .dataSome dp dr, w, h => by
    have hdp : dp ∉ changed := by
      intro hm; have := h dp hm; simp [classExprMentions] at this
    simp only [evalClassExprInModel, dataValues_patched hD hdp]
  | .objectSome r c, w, h | .objectAll r c, w, h | .objectMin _ r c, w, h
  | .objectMax _ r c, w, h | .objectExact _ r c, w, h => by
    obtain ⟨hr, hc⟩ := notMem_restriction h
    simp only [evalClassExprInModel]
    exact congrArg (Option.map _)
      (succFlags_patched hE hr w (fun y => evalClassExprInModel_patched c y hc) _)
  | .dataAll dp dr, w, h => by
    simp only [evalClassExprInModel, dataValues_patched hD (notMem_data h)]
  | .dataMin _ dp dr, w, h | .dataMax _ dp dr, w, h | .dataExact _ dp dr, w, h => by
    simp only [evalClassExprInModel, countValues_patched hD (notMem_data h)]

include hA hE hD in
private theorem evalGroundAtomInModel_patched :
    ∀ (a : SWRLAtom), (∀ t ∈ changed, atomMentions t a = false) →
      evalGroundAtomInModel (modelWithGraph m atoms edges dataEdges) a = evalGroundAtomInModel m a
  | .classAtom c (.ind x), h => by
    simp only [evalGroundAtomInModel]
    exact evalClassExprInModel_patched hA hE hD c _ (fun t ht => by simpa [atomMentions] using h t ht)
  | .objectPropertyAtom (.named r) (.ind x) (.ind y), h => by
    have hr : r ∉ changed := by
      intro hm; have := h r hm; simp [atomMentions, atomRoleIRI] at this
    simp only [evalGroundAtomInModel, indVal_patched, edge_patched hE hr]
  | .objectPropertyAtom (.inverse r) (.ind x) (.ind y), h => by
    have hr : r ∉ changed := by
      intro hm; have := h r hm; simp [atomMentions, atomRoleIRI] at this
    simp only [evalGroundAtomInModel, indVal_patched, edge_patched hE hr]
  | .dataPropertyAtom dp (.ind x) (.lit l), h => by
    have hdp : dp ∉ changed := by
      intro hm; have := h dp hm; simp [atomMentions] at this
    simp only [evalGroundAtomInModel, indVal_patched, hasDataEdge_patched hD hdp]
  | .sameIndividualAtom (.ind _) (.ind _), _ => rfl
  | .differentIndividualsAtom (.ind _) (.ind _), _ => rfl
  | .classAtom _ (.var _), _ | .dataRangeAtom .., _
  | .objectPropertyAtom (.named _) (.var _) _, _
  | .objectPropertyAtom (.named _) (.ind _) (.var _), _
  | .objectPropertyAtom (.inverse _) (.var _) _, _
  | .objectPropertyAtom (.inverse _) (.ind _) (.var _), _
  | .dataPropertyAtom _ (.var _) _, _ | .dataPropertyAtom _ (.ind _) (.var _), _
  | .sameIndividualAtom (.var _) _, _ | .sameIndividualAtom (.ind _) (.var _), _
  | .differentIndividualsAtom (.var _) _, _
  | .differentIndividualsAtom (.ind _) (.var _), _ | .builtinAtom .., _ => rfl

private theorem list_all_congr {β : Type} {P Q : β → Bool} :
    ∀ (l : List β), (∀ x ∈ l, P x = Q x) → l.all P = l.all Q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x (List.mem_cons_self ..),
      list_all_congr xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

include hA hE hD in
private theorem candidateIndsForVar_patched {namedInds : List IRI} {body : List SWRLAtom} {v : IRI}
    (hb : ∀ t ∈ changed, ∀ a ∈ body, atomMentions t a = false) :
    candidateIndsForVar (modelWithGraph m atoms edges dataEdges) namedInds body v =
      candidateIndsForVar m namedInds body v := by
  unfold candidateIndsForVar
  apply List.filter_congr
  intro a _
  apply list_all_congr
  intro atom hat
  have hm : ∀ t ∈ changed, atomMentions t atom = false := fun t ht => hb t ht atom hat
  have hrole : ∀ (r : ObjectProperty) x y, atom = .objectPropertyAtom r x y → atomRoleIRI r ∉ changed :=
    fun r x y he hc => by have := hm _ hc; subst he; simp [atomMentions] at this
  rcases atom with ⟨c, x⟩ | ⟨_, _⟩ | ⟨r, x, y⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · cases x with
    | ind _ => rfl
    | var u =>
      simp only [indVal_patched,
        evalClassExprInModel_patched hA hE hD c _ (fun t ht => by simpa [atomMentions] using hm t ht)]
  · rfl
  · have hr := hrole r x y rfl
    cases r with
    | named p =>
      simp only [atomRoleIRI] at hr
      cases x <;> cases y <;> simp only [indVal_patched, out_patched hE hr, in_patched hE hr, edge_patched hE hr]
    | inverse p =>
      simp only [atomRoleIRI] at hr
      cases x <;> cases y <;> simp only [indVal_patched, out_patched hE hr, in_patched hE hr, edge_patched hE hr]
  all_goals rfl

include hA hE hD in
theorem filteredVarAssignments_patched {namedInds : List IRI} {body : List SWRLAtom}
    (hb : ∀ t ∈ changed, ∀ a ∈ body, atomMentions t a = false) : ∀ vars : List IRI,
    filteredVarAssignments (modelWithGraph m atoms edges dataEdges) namedInds body vars =
      filteredVarAssignments m namedInds body vars
  | [] => rfl
  | v :: vs => by
    simp only [filteredVarAssignments, candidateIndsForVar_patched hA hE hD hb,
      filteredVarAssignments_patched hb vs]

include hA hE hD in
theorem groundBodyStatus_patched :
    ∀ (body : List SWRLAtom), (∀ t ∈ changed, ∀ a ∈ body, atomMentions t a = false) →
      groundBodyStatus (evalGroundAtomInModel (modelWithGraph m atoms edges dataEdges)) body = groundBodyStatus (evalGroundAtomInModel m) body
  | [], _ => rfl
  | b :: bs, h => by
    have hrest := groundBodyStatus_patched bs (fun t ht a ha => h t ht a (List.mem_cons_of_mem _ ha))
    simp only [groundBodyStatus, hrest,
      evalGroundAtomInModel_patched hA hE hD b (fun t ht => h t ht b (List.mem_cons_self ..))]

include hA hE hD in
theorem groundHeadStatus_patched :
    ∀ (head : List SWRLAtom), (∀ t ∈ changed, ∀ a ∈ head, atomMentions t a = false) →
      groundHeadStatus (evalGroundAtomInModel (modelWithGraph m atoms edges dataEdges)) head = groundHeadStatus (evalGroundAtomInModel m) head
  | [], _ => rfl
  | b :: bs, h => by
    have hrest := groundHeadStatus_patched bs (fun t ht a ha => h t ht a (List.mem_cons_of_mem _ ha))
    simp only [groundHeadStatus, hrest,
      evalGroundAtomInModel_patched hA hE hD b (fun t ht => h t ht b (List.mem_cons_self ..))]

end PatchSoundness

end Sabrina.OWL2.SWRL
