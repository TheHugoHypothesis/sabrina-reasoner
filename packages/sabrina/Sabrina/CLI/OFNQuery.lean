import Sabrina.CLI.Response
import Sabrina.CLI.SQWRL
import Sabrina.CLI.SWRLProfiles
import Sabrina.Frontend.IO.FunctionalSyntax
import Sabrina.Frontend.IO.RDF.OWLMapping
import Sabrina.Frontend.IO.RDF.StreamingXML
import Sabrina.Frontend.Preprocess.Normalize
import Sabrina.Procedures.Validation.StrictOWL2DL
import Sabrina.Semantics.OWL2.StrictTyping
import Sabrina.Semantics.OWL2.Profile
import Sabrina.Semantics.Rules.QueryEntailment
import Sabrina.Frontend.Preprocess.Locality
import Sabrina.Calculi.Saturation.EL
import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Strategy.Pipeline.Runtime
import Sabrina.Strategy.Pipeline.ELCoreModular
import Sabrina.Services.ABox.Materialize
import Sabrina.Services.ABox.CoupledMaterialize
import Sabrina.Services.ABox.ABoxAbstraction
import Sabrina.Services.ABox.MaterializeComplete
import Sabrina.Services.ABox.SWRLMaterialize
import Sabrina.Services.ABox.MaterializeCertify
import Sabrina.Services.Explain.Justification
import Sabrina.Services.Rules.SWRLReduction
import Sabrina.Services.Rules.SWRLReduction.FastQuery
import Sabrina.Services.Rules.SWRLReduction.RuleClassify
import Sabrina.Services.Rules.SWRLBoundedAdmission
import Sabrina.Calculi.Tableau.SROIQD.Termination.SourceImportConformance
import Sabrina.Calculi.Tableau.SROIQD.Termination.ExactQueryDecision
import Sabrina.Calculi.Tableau.SROIQD.Termination.ExtendedQueryDecision
import Sabrina.Procedures.Validation.StrictTypedOWL2DL
import Sabrina.Calculi.Tableau.SROIQD.OntologyQueries
import Sabrina.Semantics.OWL2.ConclusionEntailment

/-! CLI JSON wire interface (`sabrina-ofn-query-v1`) accepting W3C OWL 2
    Functional-Style Syntax (`.ofn`) documents, optional multi-document
    `Import(...)` libraries, and standalone query axioms.

    At runtime, extracts the syntactically ⊥-local module (`Profile.extractBotModule`,
    proved conservative via `extractBotModule_entails_iff`), profiles both the full
    ontology and the minimal module into the least sufficient OWL 2 DL fragment,
    and dispatches to the fastest verified engine (`el-polynomial` for EL++ modules,
    `sroiqd-tableau` for ranked expressive problems). Consistency checks can
    also use verified grounding or ranked bounds on unranked object hierarchies. -/

namespace Sabrina.CLI.OFNQuery

open Sabrina.CLI (response dropSQWRLQueries responseSQWRL profileScopeFields requestProfiles prepareSWRLProfile withQueryRealSemantics withWiderRealSemantics withExactRealSemantics)

open Lean Sabrina.OWL2 Sabrina.OWL2.FunctionalSyntax Sabrina.OWL2.Normalize
open Sabrina.OWL2.SROIQD Sabrina.OWL2.Datatypes Sabrina.OWL2.Profile Sabrina.OWL2.EL
open Sabrina.ALC (InclusionVerdict roleClosure)

def requestFormat     := "sabrina-ofn-query-v1"
def classifyFormat    := "sabrina-classify-v1"
def realizeFormat     := "sabrina-realize-v1"
def materializeFormat := "sabrina-materialize-v1"
def explainFormat     := "sabrina-explain-v1"

private def encodeFloatVal : FloatVal → Json
  | .negInf => toJson "-INF"
  | .posInf => toJson "INF"
  | .nan => toJson "NaN"
  | .negZero => toJson "-0.0"
  | .posZero => toJson "0.0"
  | .finite q => toJson s!"{q.num}/{q.den}"

private def encodeValue : Value → Json
  | .boolean b => toJson [toJson "boolean", toJson b]
  | .number q => toJson [toJson "number", toJson s!"{q.num}/{q.den}"]
  | .irrational q => toJson [toJson "irrational-witness", toJson s!"{q.num}/{q.den}"]
  | .float fv => toJson [toJson "float", encodeFloatVal fv]
  | .double fv => toJson [toJson "double", encodeFloatVal fv]
  | .plainLiteral s "" => toJson [toJson "string", toJson s]
  | .plainLiteral s lang => toJson [toJson "plain-literal", toJson s, toJson lang]
  | .anyURI s => toJson [toJson "anyURI", toJson s]
  | .hexBinary bs => toJson [toJson "hexBinary", toJson (bs.map fun b => toJson b.toNat)]
  | .base64Binary bs => toJson [toJson "base64Binary", toJson (bs.map fun b => toJson b.toNat)]
  | .dateTime dt => toJson [toJson "dateTime", toJson s!"{dt.epochSeconds.num}/{dt.epochSeconds.den}", toJson dt.hasTimezone, toJson dt.timezoneOffset]
  | .xmlLiteral s => toJson [toJson "xmlLiteral", toJson s]

private def encodeEvidence (limits : Limits) : Evidence → Json
  | .model m =>
    let base := [
      ("kind", toJson "model"),
      ("worlds", toJson (m.graph.additionalWorlds + 1)),
      ("atoms", toJson (m.graph.atoms.map fun (p, x) => #[toJson p, toJson x.val])),
      ("edges", toJson (m.graph.edges.map fun (r, x, y) => #[toJson r, toJson x.val, toJson y.val]))]
    let withNoms := if m.nominals.isEmpty then base
      else base ++ [("nominals", toJson (m.nominals.map fun (a, x) => #[toJson a, toJson x.val]))]
    let withAnons := if m.anons.isEmpty then withNoms
      else withNoms ++ [("anons", toJson (m.anons.map fun ((d, l), x) => #[toJson s!"{d}#_:{l}", toJson x.val]))]
    let withData := if m.dataEdges.isEmpty then withAnons
      else withAnons ++ [("data_edges", toJson (m.dataEdges.map fun (dp, x, v) => #[toJson dp, toJson x.val, encodeValue v]))]
    Json.mkObj withData
  | .refutation depth succFirst =>
    Json.mkObj [("kind", toJson "refutation"), ("basis", toJson "sroiqd-tableau-v1"),
      ("depth", toJson depth), ("successors_first", toJson succFirst), ("world_limit", toJson limits.worlds)]

private def verdictName : InclusionVerdict → String
  | .entailed => "ENTAILED"
  | .refuted => "REFUTED"
  | .independent => "SENTENCE_INDEPENDENT"
  | .inconsistent => "INCONSISTENT_ONTOLOGY"

private def checkRoleRestrictions (p : Problem) : Option String := Id.run do
  let closed := roleClosure p.rules
  for r in p.simpleRoles do
    if let some src := RoleChains.SimpleRoles.firstComposite closed p.chains r then
      let orient := if src.2 then "inverse of " else ""
      return some s!"non-simple role {r.1} used where a simple role is required; composite subrole: {orient}{src.1}"
  if !RoleChains.checkInferredRank p.rules p.chains then
    return some "no validated rank for this role hierarchy"
  return none

private def parseImportsObj (j : Json) : Except String (List (IRI × String)) := do
  let obj ← j.getObj?
  let mut out : List (IRI × String) := []
  for (k, v) in obj.toList do
    let text ← v.getStr?
    out := (k, text) :: out
  return out.reverse

private structure QueryOptions where
  limits : Limits := {}
  hasAbsoluteWorldLimit : Bool := false
  hasCustomLimits : Bool := false
  strictOwl2DL : Bool := false
  swrlProfile : SWRLProfile := .dlSafe

private def QueryOptions.limitsForProblem (opts : QueryOptions) (p : Problem) : Limits :=
  if opts.hasAbsoluteWorldLimit then opts.limits else Limits.forProblem p opts.limits

private def parseOptionsObj (j : Json) (cliStrict : Bool := false)
    (cliSWRL : SWRLProfile := .dlSafe) : Except String QueryOptions := do
  let obj ← j.getObj?
  let mut limits : Limits := {}
  let mut hasCustomLimits := false
  let mut strictOwl2DL := cliStrict
  if let some v := obj.get? "max_worlds" then
    limits := { limits with worlds := ← v.getNat? }
    hasCustomLimits := true
  if let some v := obj.get? "max_depth" then
    limits := { limits with depth := ← v.getNat? }
    hasCustomLimits := true
  if let some v := obj.get? "max_visits" then
    limits := { limits with visits := ← v.getNat? }
    hasCustomLimits := true
  else if let some v := obj.get? "max_steps" then
    limits := { limits with visits := ← v.getNat? }
    hasCustomLimits := true
  if let some v := obj.get? "strict_owl2dl" then
    let b ← v.getBool?
    strictOwl2DL := strictOwl2DL || b
  let (dl?, swrl?) ← requestProfiles (.arr #[j])
  strictOwl2DL := strictOwl2DL || dl?.any DLProfile.isStrict
  return { limits, hasAbsoluteWorldLimit := obj.contains "max_worlds", hasCustomLimits, strictOwl2DL,
           swrlProfile := swrl?.getD cliSWRL }

private def encodeLimits (limits : Limits) : Json :=
  Json.mkObj [
    ("worlds", toJson limits.worlds),
    ("depth", toJson limits.depth),
    ("visits", toJson limits.visits)]

private def isOptionsObj (j : Json) : Bool :=
  match j.getObj? with
  | .ok obj =>
    obj.contains "max_worlds" || obj.contains "max_depth" ||
    obj.contains "max_visits" || obj.contains "max_steps" ||
    obj.contains "strict_owl2dl" || obj.contains "strategy" ||
    obj.contains "dl_profile" || obj.contains "swrl_profile"
  | .error _ => false

/-- The `"strategy"` object of a service request (in its options object), else the default. -/
def requestStrategy (j : Json) : Except String Strategy := do
  let fields ← j.getArr?
  let mut s : Strategy := {}
  for f in fields do
    if let .ok sj := f.getObjVal? "strategy" then
      s ← Strategy.ofJson sj
  return s

/-- Report a non-default strategy in a response object (`"strategy"`, see `Strategy.json`). -/
def withStrategy (s : Strategy) (j : Json) : Json :=
  if s == ({} : Strategy) then j
  else match j.getObj? with
    | .ok obj => Json.mkObj (obj.toList ++ [("strategy", s.json)])
    | .error _ => j

private def encodeProfile (qp : QueryProfile) (engine : String) : Json :=
  Json.mkObj [
    ("full_fragment", toJson qp.fullFragment.name),
    ("module_fragment", toJson qp.moduleFragment.name),
    ("full_axioms", toJson qp.fullAxiomCount),
    ("module_axioms", toJson qp.moduleAxiomCount),
    ("engine_used", toJson engine),
    ("full_features", toJson qp.fullFeatures.activeNames),
    ("module_features", toJson qp.moduleFeatures.activeNames)]

private def elProofSize : ELProof → Nat
  | .refl _ | .top _ | .crRefl _ _ => 1
  | .bot _ _ p | .cr1 _ _ _ p | .cr3 _ _ _ _ p | .cr10 _ _ _ _ p => 1 + elProofSize p
  | .cr2 _ _ _ _ p1 p2 | .cr4 _ _ _ _ _ p1 p2 | .cr5 _ _ _ p1 p2 | .cr11 _ _ _ _ _ _ p1 p2 =>
    1 + elProofSize p1 + elProofSize p2

private def encodeELModel (m : ELModel) : Json :=
  Json.mkObj [
    ("kind", toJson "model"),
    ("basis", toJson "el-canonical-model-v1"),
    ("worlds", toJson m.nodes.length),
    ("nodes", toJson m.nodes),
    ("atoms", toJson (m.clsFacts.map fun (c, u) => #[toJson c, toJson u])),
    ("edges", toJson (m.edges.map fun (r, u, v) => #[toJson r, toJson u, toJson v]))]

private def encodeELProof (pf : ELProof) : Json :=
  Json.mkObj [
    ("kind", toJson "refutation"),
    ("basis", toJson "el-proof-v1"),
    ("steps", toJson (elProofSize pf))]

private def elVerdictToResult : ELVerdict → String × Json
  | .inconsistent pf => ("INCONSISTENT_ONTOLOGY", encodeELProof pf)
  | .entailed pf => ("ENTAILED", encodeELProof pf)
  | .refuted cm pf => ("REFUTED", Json.mkObj [("counterexample", encodeELModel cm), ("inclusion", encodeELProof pf)])
  | .independent cm inc => ("SENTENCE_INDEPENDENT", Json.mkObj [("counterexample", encodeELModel cm), ("inclusion", encodeELModel inc)])

private def elVerdictKind : ELVerdict → InclusionVerdict
  | .inconsistent _ => .inconsistent
  | .entailed _ => .entailed
  | .refuted _ _ => .refuted
  | .independent _ _ => .independent

private def checkELRoleRegularity (axs : List ELAxiom) : Option String := Id.run do
  let mut rules : Sabrina.ALC.RoleTheory := []
  let mut chains : List RoleChains.Chain := []
  for ax in axs do
    match ax with
    | .roleSub r s => rules := ⟨(r, false), (s, false)⟩ :: rules
    | .roleChain r1 r2 s => chains := RoleChains.Chain.named [r1, r2] s :: chains
    | _ => pure ()
  if !RoleChains.checkInferredRank rules chains then
    return some "no validated rank for this role hierarchy"
  return none

private def tryObjectConsistency (ofnText : String) (lib : List (IRI × String))
    (qp : QueryProfile) (context : List (String × Json)) : Option (UInt32 × Json) := do
  let (basis, (_, sat)) ←
    (SROIQD.Termination.SourceImport.decideUniversalSourceClosure? ofnText lib).map (("universal-grounding", ·)) <|>
    (SROIQD.Termination.SourceImport.decideObjectSourceClosure? ofnText lib).map (("ranked-role-bounds", ·))
  let verdict := if sat then "SATISFIABLE" else "INCONSISTENT_ONTOLOGY"
  return (0, response verdict true
    (("decision_basis", toJson (basis ++ "-v1")) ::
      ("profile", encodeProfile qp basis) :: context))

/-- Above this many module axioms, the classification engines go before the bounded search even
    when a dedicated data reduction applies. Both routes return certified answers, so this
    only chooses speed: the bounded search scales poorly, the engines decide large inputs fast. -/
private def enginesFirstAxioms : Nat := 64

private def usesReal (p : Problem) : Bool :=
  p.allDataAtoms.any fun
    | .datatype t | .restriction t _ => t == owlReal
    | _ => false

def declaredNamedInds (decls : List EntityDecl) : List IRI :=
  SWRL.declaredInds decls

/-- Consistency where the rules' concrete grounding is inexact. `none`: grounding is exact, or
    the profile is `bounded-successor` or a rule has a temporal built-in (no official semantics),
    so the lowering's verdict stands. Otherwise the data-value CEGAR check's answer
    (`decideWithSWRLDataCegar_sound`): `some (some b)` decided, `some none` undecided. The lowering
    grounds data variables only on candidate literals, so its inconsistent verdicts hold but a
    consistent one is unproved. -/
def inexactConsistency (closure : ResolvedOFNClosure) (swrlProfile : SWRLProfile) :
    Option (Option Bool) :=
  if closure.rules.isEmpty || swrlProfile == .boundedSuccessor ||
      SWRL.concreteGroundingExact closure.ontology closure.rules ||
      closure.rules.any SWRL.SWRLRule.hasTemporalBuiltin then none
  else if !SWRL.rulesRealSafeBuiltins closure.rules then some none
  else some (Observability.timed "consistency.swrl_data_cegar"
    (fun _ => match SWRL.decideWithSWRLDataCegar? closure.ontology
        (SWRL.collectNamedIndividuals closure.ontology closure.rules
          (declaredNamedInds closure.declarations)) closure.rules with
      | .ok (some b, _) => some b
      | _ => none)
    (fun r => [("decided", .bool r.isSome)]))

/-- Whether a consistent verdict of the lowering must give way to `UNKNOWN`: DL-safe rules,
    inexact grounding, and the data-value CEGAR check left consistency undecided. -/
def consistencyUnproved (swrlProfile : SWRLProfile) (ic : Option (Option Bool)) : Bool :=
  swrlProfile == .dlSafe && ic == some none

/-- The reason given with `UNKNOWN` when `consistencyUnproved` holds. -/
def consistencyUnprovedReason : String :=
  "the concrete grounding of the rules is not exact and the data-value check did not decide consistency"

/-- Whether the data-value CEGAR check proves the closure inconsistent, where concrete grounding
    is inexact. The services decide over a lowering that grounds data variables only on candidate
    literals; it can miss rule instances, so its consistent verdicts are unproved there, while
    `decideWithSWRLDataCegar_sound` makes this answer exact. -/
def cegarRefutesInexact (closure : ResolvedOFNClosure) (swrlProfile : SWRLProfile) : Bool :=
  inexactConsistency closure swrlProfile == some (some false)

def lowerClosureSWRL (closure : ResolvedOFNClosure) (extraInds : List IRI := [])
    (extraForbidden : List IRI := []) :
    Except String (Ontology × List (Axiom × SWRL.SWRLRule) × Option IRI) := do
  if closure.rules.isEmpty then
    return (closure.ontology, [], none)
  let inds := SWRL.collectNamedIndividuals closure.ontology closure.rules
    (declaredNamedInds closure.declarations ++ extraInds)
  let (guardCls?, guardAxs, prov) ←
    SWRL.lowerSWRLRulesGuardedWithProvenance closure.ontology inds closure.rules extraForbidden
  return (closure.ontology ++ guardAxs ++ prov.map Prod.fst, prov, guardCls?)

def renderJustificationWithRules (prov : List (Axiom × SWRL.SWRLRule))
    (guardCls? : Option IRI) (J : Ontology) : List String :=
  (J.filterMap fun ax =>
    if let some g := guardCls? then
      if SWRL.axiomHasClass g ax then
        (prov.lookup ax).map renderSWRLRule
      else
        some (match prov.lookup ax with | some r => renderSWRLRule r | none => renderAxiom ax)
    else
      some (match prov.lookup ax with | some r => renderSWRLRule r | none => renderAxiom ax)).eraseDups

/-- Rule-aware classification with verification status (`SWRL.classifyWithRulesV`).
    Exact under `realDatatypeMap` and `realBuiltinSem` whenever `verified = true`
    (`SWRL.classifyWithRulesV_correct` and `SWRL.classifyWithRulesV_unrestricted_correct`). -/
def classifyResolvedWithRulesV (closure : ResolvedOFNClosure) (numWorkers : Nat := 8)
    (profilePairs : Bool := false) (strategy : Strategy := {})
    (swrlProfile : SWRLProfile := .dlSafe) (outputClasses? : Option (List IRI) := none) :
    Except String (Classification.ClassHierarchy × String × Bool) :=
  SWRL.classifyWithRulesV closure.ontology closure.declarations closure.rules numWorkers
    profilePairs strategy swrlProfile outputClasses?

/-- Rule-aware classification shared by `--classify` and `sabrina-session`
    (`SWRL.classifyWithRules`). `closure` must already have its SWRL profile applied
    (`prepareSWRLProfile`). Returns the hierarchy and the engine name. -/
def classifyResolvedWithRules (closure : ResolvedOFNClosure) (numWorkers : Nat := 8)
    (profilePairs : Bool := false) (strategy : Strategy := {})
    (swrlProfile : SWRLProfile := .dlSafe) (outputClasses? : Option (List IRI) := none) :
    Except String (Classification.ClassHierarchy × String) :=
  SWRL.classifyWithRules closure.ontology closure.declarations closure.rules numWorkers
    profilePairs strategy swrlProfile outputClasses?

/-- Rule-aware consistency: `classifyResolvedWithRules` with an empty output signature.
    Decides `SatisfiableWithRules` for rule-bearing closures and `Satisfiable` otherwise. -/
def decideResolvedWithRules (closure : ResolvedOFNClosure) (numWorkers : Nat := 8)
    (strategy : Strategy := {}) (swrlProfile : SWRLProfile := .dlSafe) :
    Except String (Bool × String) :=
  (classifyResolvedWithRules closure numWorkers false strategy swrlProfile (outputClasses? := some [])).map
    fun (h, engine) => (h.consistent, engine)

/-- Rule-aware entailment by consistency (`SWRL.entailsWithRulesClassify`). Returns the verdict,
    the engine and whether the verdict is verified (exact under the official semantics by
    `SWRL.entailsWithRulesClassify_sound`). -/
def entailsResolvedWithRulesV (closure : ResolvedOFNClosure) (qAx : Axiom) (numWorkers : Nat := 8)
    (strategy : Strategy := {}) (swrlProfile : SWRLProfile := .dlSafe) :
    Except String (InclusionVerdict × String × Bool) :=
  SWRL.entailsWithRulesClassify closure.ontology closure.declarations closure.rules qAx numWorkers
    strategy swrlProfile

/-- `entailsResolvedWithRulesV` without the verification status. -/
def entailsResolvedWithRules (closure : ResolvedOFNClosure) (qAx : Axiom) (numWorkers : Nat := 8)
    (strategy : Strategy := {}) (swrlProfile : SWRLProfile := .dlSafe) :
    Except String (InclusionVerdict × String) :=
  (entailsResolvedWithRulesV closure qAx numWorkers strategy swrlProfile).map fun (v, e, _) => (v, e)

/-- Consistency of the closure by the fast DL-safe check (`SWRL.decideWithSWRLFastWitness?`);
    `none` when it is undecided. A satisfiable verdict from the CEGAR loop comes with its model. -/
def consistentBySWRLFastWitness? (closure : ResolvedOFNClosure) :
    Option Bool × Option SWRL.FastWitness :=
  let o := closure.ontology
  let inds := SWRL.collectNamedIndividuals o closure.rules (declaredNamedInds closure.declarations)
  match SWRL.decideWithSWRLFastWitness? o inds closure.rules with
  | .ok r => r
  | .error _ => (none, none)

/-- Rule-aware entailment by consistency through the fast DL-safe check that consistency
    requests use (`SWRL.entailsFast?`, exact under the official semantics on certified inputs by
    `SWRL.entailsFast_sound`). Named subsumptions the TBox alone entails are answered first
    (`SWRL.tboxEntails`, `SWRL.tboxEntails_sound`). `none` when any check is undecided, so the
    caller falls back to the classification engines. -/
def entailsBySWRLFastPool? (closure : ResolvedOFNClosure) (qAx : Axiom)
    (knownConsistent : Bool := false) (witnesses : List SWRL.FastWitness := []) :
    Option InclusionVerdict × List SWRL.FastWitness :=
  SWRL.entailsFastPool? closure.ontology closure.rules (declaredNamedInds closure.declarations) qAx
    knownConsistent witnesses (lowerBound := SWRL.tboxEntails closure.ontology)

def entailsBySWRLFast? (closure : ResolvedOFNClosure) (qAx : Axiom)
    (knownConsistent : Bool := false) (witness? : Option SWRL.FastWitness := none) :
    Option InclusionVerdict :=
  (entailsBySWRLFastPool? closure qAx knownConsistent witness?.toList).1

/-- Lowering for realize, materialize and explain. Guarded eager grounding first; the
    bounded-successor reduction under that profile, or when grounding fails on successor rules.
    The reduction keeps the original signature and has exactly the rule-aware data-free
    entailments (`ValueBounds.lowerBounded_query_entails_iff`). Returns the lowered ontology,
    rule provenance, guard class, and whether the bounded reduction was used. -/
def lowerClosureForServices (closure : ResolvedOFNClosure) (swrlProfile : SWRLProfile)
    (extraInds : List IRI := []) (extraForbidden : List IRI := []) :
    Except String (Ontology × List (Axiom × SWRL.SWRLRule) × Option IRI × Bool) := do
  let names := SWRL.collectNamedIndividuals closure.ontology closure.rules
    (declaredNamedInds closure.declarations ++ extraInds)
  let bounded := fun (_ : Unit) => SWRL.ValueBounds.lowerBounded closure.ontology closure.rules names
  if !closure.rules.isEmpty && swrlProfile == .boundedSuccessor then
    match bounded () with
    | some (_, out) => return (out, [], none, true)
    | none =>
      let why := match SWRL.ValueBounds.admitInput closure.ontology closure.rules names with
        | .error e => e
        | .ok _ => "its literal table could not be encoded"
      throw s!"outside the bounded-successor SWRL profile: {why}"
  match lowerClosureSWRL closure extraInds extraForbidden with
  | .ok (o, prov, g) => return (o, prov, g, false)
  | .error err =>
    if closure.rules.any (fun r => (SWRL.ValueBounds.successorAtoms r).any Option.isSome) then
      if let some (_, out) := bounded () then return (out, [], none, true)
    throw err

/-- Inferred axioms of a bounded-reduced ontology that `lowerBounded_query_entails_iff` (or the
    subsumption / object-property variants) transfers without a further check. -/
def boundedTransfers (ax : Axiom) : Bool :=
  match ax with
  | .subObjectProperty .. => true
  | .equivalentClasses cs => cs.all fun | .named _ => true | _ => false
  | _ => SWRL.ValueBounds.transferable ax &&
      (Sabrina.OWL2.SROIQD.Termination.ExactQuery.negateQueryAxiom ax).isSome

/-- One justification over the original axioms and rules: start from `seed` (or everything when
    the seed does not suffice) and delete each element whose removal keeps `holds`. Every
    `holds` call is a complete rule-aware decision, so the result is a minimal subset among
    those the SWRL profile admits: a subset the profile rejects keeps the element. -/
def shrinkJustification (closure : ResolvedOFNClosure) (seed : List Axiom)
    (holds : ResolvedOFNClosure → Except String Bool) :
    Except String (List Axiom × List SWRL.SWRLRule) := do
  let holdsOrKeep := fun c => match holds c with | .ok b => b | .error _ => false
  -- The full closure must hold; it is the one the verdict was decided on.
  unless ← holds closure do throw "justification search: the full closure does not hold"
  let mut axs := if holdsOrKeep { closure with ontology := seed } then seed else closure.ontology
  let mut rs := closure.rules
  for a in axs do
    let rest := axs.erase a
    if holdsOrKeep { closure with ontology := rest, rules := rs } then axs := rest
  for r in rs do
    let rest := rs.erase r
    if holdsOrKeep { closure with ontology := axs, rules := rest } then rs := rest
  return (axs, rs)

private def runConsistency (id ofnText : String) (lib : List (IRI × String))
    (opts : QueryOptions) : UInt32 × Json := Id.run do
  let strictOwl2DL := opts.strictOwl2DL
  let allowExact := !opts.hasCustomLimits
  if id.isEmpty then return (2, response "UNSUPPORTED" false [("reason", toJson "empty ontology ID")])
  let scope := Json.mkObj ([("semantics", toJson "owl2-ofn-sroiqd"), ("id", toJson id)] ++
    profileScopeFields opts.strictOwl2DL opts.swrlProfile)
  let baseContext := [("scope", scope)]
  let closure ← match RDF.StreamingXML.resolveImportClosureAutoFast ofnText lib strictOwl2DL with
    | .ok r => pure r
    | .error err => return (2, response "UNSUPPORTED" false (("reason", toJson s!"parse/import error: {err}") :: baseContext))
  -- SQWRL queries are not axioms: drop them and report the count in every later response.
  let (closure, nSQWRL) := dropSQWRLQueries closure
  let (closure, profileFields) ← match prepareSWRLProfile opts.swrlProfile closure 8 with
    | .ok r => pure r
    | .error err => return (2, responseSQWRL nSQWRL "UNSUPPORTED" false (("reason", toJson err) :: baseContext))
  let profileFields := withWiderRealSemantics profileFields closure
  let response := fun verdict verified fields => responseSQWRL nSQWRL verdict verified (fields ++ profileFields)
  let ont := closure.ontology
  if strictOwl2DL then
    if let some err := Observability.timed "strict_typing"
        (fun _ => StrictTyping.diagnoseStrictTypedOWL2DLWithRules closure.declarations closure.annotationAxioms ont closure.rules)
        (fun r => [("ok", .bool r.isNone)]) then
      return (2, response "UNSUPPORTED" false
        (("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson false) :: ("reason", toJson err) :: baseContext))
  let context := if strictOwl2DL then
      ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: baseContext
    else baseContext
  if !closure.rules.isEmpty then
    let swrlCtx := ("swrl_rules", toJson closure.rules.length) :: context
    let inds := SWRL.collectNamedIndividuals ont closure.rules (declaredNamedInds closure.declarations)
    -- When the fast check cannot decide, rule-aware classification decides consistency.
    let classifyFallback := fun (why : String) =>
      match SWRL.decideWithRulesClassify ont closure.declarations closure.rules 8 {}
          opts.swrlProfile [] with
      | .ok (sat, engine, verified) =>
        ((0 : UInt32), response (if sat then "SATISFIABLE" else "INCONSISTENT_ONTOLOGY") true
          (("decision_basis", toJson "rule-aware-classification-v1") :: ("engine", toJson engine) ::
            swrlCtx ++ (if verified then [] else [("lean_verified", toJson false)])))
      | .error err =>
        (2, response "UNSUPPORTED" false
          (("reason", toJson err) :: ("first_attempt", toJson s!"fast SWRL check: {why}") :: swrlCtx))
    -- `bounded-successor` is decided only by its reduction, which runs inside classification.
    if opts.swrlProfile == .boundedSuccessor then return classifyFallback "not used under bounded-successor"
    if !SWRL.concreteGroundingExact ont closure.rules &&
        SWRL.rulesRealSafeBuiltins closure.rules &&
        !closure.rules.any SWRL.SWRLRule.hasTemporalBuiltin then
      if let .ok (some sat, _) := SWRL.decideWithSWRLDataCegar? ont inds closure.rules then
        let verdict := if sat then "SATISFIABLE" else "INCONSISTENT_ONTOLOGY"
        let exactProf := withDataCegarExact profileFields closure
        return (0, responseSQWRL nSQWRL verdict true
          ((("decision_basis", toJson "sroiqd-swrl-data-cegar-v1") :: swrlCtx) ++ exactProf))
    match SWRL.decideWithSWRLFast? ont inds closure.rules with
    | .error err => return classifyFallback err
    | .ok (some sat) =>
      let verdict := if sat then "SATISFIABLE" else "INCONSISTENT_ONTOLOGY"
      return (0, response verdict true (("decision_basis", toJson "sroiqd-swrl-dl-safe-v1") :: swrlCtx))
    | .ok none => return classifyFallback "undecided within its limits"
  let qp := Observability.timed "consistency.profile" (fun _ => ModuleExtraction.profileQueryFast ont none)
    (fun _ => [])
  -- The classification engines. Their certificates are sound without simple roles or regular
  -- role hierarchies (`checkModel_sound`, `checkEvidence_sound`, `normalizeWithDefs_sat_iff`), so
  -- the lenient profile also uses them where OWL 2 DL role restrictions are violated.
  let byClassification := fun (_ : Unit) =>
    match decideResolvedWithRules closure 8 {} opts.swrlProfile with
    | .ok (sat, engine) =>
      some ((0 : UInt32), response (if sat then "SATISFIABLE" else "INCONSISTENT_ONTOLOGY") true
        (("decision_basis", toJson "classification-consistency-v1") :: ("engine", toJson engine) ::
          ("profile", encodeProfile qp "classification-pipeline") :: context))
    | .error _ => none
  -- Fast path: polynomial EL++ consequence-based classifier
  if qp.moduleFragment == .el then
    if let some elAxs := Observability.timed "consistency.normalize_el" (fun _ => normalizeEL ont)
        (fun r => [("el", .bool r.isSome)]) then
      if let some err := checkELRoleRegularity elAxs then
        if !strictOwl2DL then
          if let some r := byClassification () then return r
          if let some verdict := tryObjectConsistency ofnText lib qp context then return verdict
        return (2, response "UNSUPPORTED" false (("reason", toJson err) :: ("profile", encodeProfile qp "el-polynomial") :: context))
      if let some res := Observability.timed "consistency.el" (fun _ => decideELConsistency elAxs)
          (fun r => [("answered", .bool r.isSome)]) then
        let ctx := ("profile", encodeProfile qp "el-polynomial") :: context
        match res with
        | .inl m => return (0, response "SATISFIABLE" true (("certificate", encodeELModel m) :: ctx))
        | .inr pf => return (0, response "INCONSISTENT_ONTOLOGY" true (("certificate", encodeELProof pf) :: ctx))
  let ctx := ("profile", encodeProfile qp "sroiqd-tableau") :: context
  let some (_, p) := Observability.timed "consistency.normalize" (fun _ => normalizeWithDefs ont)
      (fun r => [("ok", .bool r.isSome)]) | return (2, response "UNSUPPORTED" false
    (("reason", toJson "ontology contains cyclic datatype definitions or constructors outside the normalized SROIQ(D) fragment") :: ctx))
  let limits := opts.limitsForProblem p
  let hasReal := usesReal p
  let hasOrderedData := p.allDataAtoms.any SROIQD.Termination.WiderData.isOrderedExactAtom
  let hasStringFacets := p.allDataAtoms.any SROIQD.Termination.WiderData.isStringFacetExtraAtom
  let hasBuiltInDataProp := p.allDataProps.any fun dp => dp == topDataProperty || dp == bottomDataProperty
  let widerAdmissibleForReal : Bool :=
    !hasReal ||
    (p.allDataLiterals.all (fun l => (Datatypes.decodeLiteral l).isSome) &&
     SROIQD.Termination.WiderData.widerAtomsAdmissible (.oneOf p.allDataLiterals :: p.allDataAtoms))
  let exactBasis? : Option String :=
    if hasReal then some "sroiqd-real-reduction"
    else if hasOrderedData then some "sroiqd-ordered-data"
    else if hasStringFacets then some "sroiqd-string-facets"
    else if hasBuiltInDataProp then some "sroiqd-builtin-data-prop"
    else none
  if allowExact && (hasBuiltInDataProp || !widerAdmissibleForReal) then
    let exactSat :=
      (SROIQD.Termination.SourceImport.decideRealSourceClosure? ofnText lib).map Prod.snd <|>
      SROIQD.Termination.WiderData.decideRealOntology? ont
    if let some sat := exactSat then
      let basis := exactBasis?.getD "sroiqd-exact-consistency"
      let verdict := if sat then "SATISFIABLE" else "INCONSISTENT_ONTOLOGY"
      return (0, response verdict true
        (("decision_basis", toJson (basis ++ "-v1")) ::
          ("profile", encodeProfile qp basis) :: context))
  if let some err := Observability.timed "consistency.role_check" (fun _ => checkRoleRestrictions p)
      (fun r => [("ok", .bool r.isNone)]) then
    if !strictOwl2DL then
      if let some r := byClassification () then return r
      if let some verdict := tryObjectConsistency ofnText lib qp context then return verdict
    return (2, response "UNSUPPORTED" false (("reason", toJson err) :: ctx))
  -- Without custom limits, the classification engines (the ones `--classify` uses) decide
  -- consistency; the bounded search below runs only when they cannot or limits were given.
  -- Data features with a dedicated exact reduction keep it first, so its basis is reported.
  if allowExact && (exactBasis?.isNone || qp.fullAxiomCount > enginesFirstAxioms) then
    if let some r := byClassification () then return r
  let (ev?, visits) := Observability.timed "consistency.propose" (fun _ => proposeCheckedWithVisits p limits)
    (fun r => [("visits", .nat r.2), ("answered", .bool r.1.isSome)])
  let some ⟨ev, _⟩ := ev? | do
    if allowExact then
      let exactSat :=
        (SROIQD.Termination.SourceImport.decideRealSourceClosure? ofnText lib).map Prod.snd <|>
        SROIQD.Termination.WiderData.decideRealOntology? ont
      if let some sat := exactSat then
        let basis := exactBasis?.getD "sroiqd-exact-consistency"
        let verdict := if sat then "SATISFIABLE" else "INCONSISTENT_ONTOLOGY"
        return (0, response verdict true
          (("decision_basis", toJson (basis ++ "-v1")) ::
            ("profile", encodeProfile qp basis) :: context))
      if (exactBasis?.isSome && qp.fullAxiomCount ≤ enginesFirstAxioms) then
        if let some r := byClassification () then return r
    return (2, response "UNKNOWN" false
      (("reason", toJson "SROIQ(D) search could not certify consistency within interactive limits") ::
       ("limits", encodeLimits limits) :: ctx))
  if !Observability.timed "consistency.check" (fun _ => p.checkSimple && (p.root == .top)) (fun _ => []) then
    return (1, response "REJECTED" false (("reason", toJson "SROIQ(D) evidence failed checking") :: ctx))
  let verdict := if ev.isModel then "SATISFIABLE" else "INCONSISTENT_ONTOLOGY"
  let basisFields := match exactBasis? with
    | some basis => [("decision_basis", toJson (basis ++ "-v1"))]
    | none => []
  return (0, response verdict true (basisFields ++ ("certificate", encodeEvidence limits ev) ::
    ("tableau_visits", toJson visits) :: ctx))

private def tryELQuery (elAxs : List ELAxiom) (qAx : Axiom) : Option (String × Json) :=
  match qAx with
  | .subClassOf (.named a) (.named b) =>
    (decideELSub elAxs a b).map elVerdictToResult
  | .disjointClasses [.named a, .named b] =>
    let aux := s!"{elAuxPrefix}query_disj"
    let axs' := .sub2 a b aux :: .sub1 aux a :: .sub1 aux b :: elAxs
    (decideELSub axs' aux nothing).map elVerdictToResult
  | .equivalentClasses [.named a, .named b] => do
    let v1 ← decideELSub elAxs a b
    let v2 ← decideELSub elAxs b a
    let (_, c1) := elVerdictToResult v1
    let (_, c2) := elVerdictToResult v2
    let k := match elVerdictKind v1, elVerdictKind v2 with
      | .inconsistent, _ | _, .inconsistent => InclusionVerdict.inconsistent
      | .entailed, .entailed => .entailed
      | .refuted, _ | _, .refuted => .refuted
      | _, _ => .independent
    some (verdictName k, Json.mkObj [("forward", c1), ("backward", c2)])
  | _ => none

private def tryObjectSubclass (ofnText queryText : String) (lib : List (IRI × String))
    (qp : QueryProfile) (context : List (String × Json)) : Option (UInt32 × Json) := do
  let (basis, (_, _, verdict)) ←
    (SROIQD.Termination.SourceImport.decideUniversalSourceSubclass? ofnText queryText lib).map (("universal-grounding", ·)) <|>
    (SROIQD.Termination.SourceImport.decideObjectSourceSubclass? ofnText queryText lib).map (("ranked-role-bounds", ·))
  return (0, response (verdictName verdict) true
    (("decision_basis", toJson (basis ++ "-v1")) ::
      ("profile", encodeProfile qp basis) :: context))

private def tryExactQuery (ofnText queryText : String) (lib : List (IRI × String))
    (ont : Ontology) (qAx : Axiom)
    (qp : QueryProfile) (context : List (String × Json)) (basis : String)
    (hasRules : Bool := false) : Option (UInt32 × Json) := do
  let verdict ←
    if hasRules then
      SROIQD.Termination.ExtendedQuery.classifyExtendedQueryWith Classification.fastConsistencyCheck ont qAx <|>
      SROIQD.Termination.ExtendedQuery.decideRealExtendedQuery? ont qAx
    else
      ((SROIQD.Termination.ExactQuery.decideRealSourceQuery? ofnText queryText lib).map fun (_, _, v) => v) <|>
      SROIQD.Termination.ExtendedQuery.decideRealExtendedQuery? ont qAx
  return (0, response (verdictName verdict) true
    (("decision_basis", toJson (basis ++ "-v1")) ::
      ("profile", encodeProfile qp basis) :: context))

private def runQuery (id ofnText queryText : String) (lib : List (IRI × String))
    (opts : QueryOptions) : UInt32 × Json := Id.run do
  let strictOwl2DL := opts.strictOwl2DL
  let allowExact := !opts.hasCustomLimits
  if id.isEmpty then return (2, response "UNSUPPORTED" false [("reason", toJson "empty ontology ID")])
  let scope := Json.mkObj ([("semantics", toJson "owl2-ofn-sroiqd"), ("id", toJson id)] ++
    profileScopeFields opts.strictOwl2DL opts.swrlProfile)
  let baseContext := [("scope", scope), ("query", toJson queryText)]
  let closure ← match RDF.StreamingXML.resolveImportClosureAutoFast ofnText lib strictOwl2DL with
    | .ok r => pure r
    | .error err => return (2, response "UNSUPPORTED" false (("reason", toJson s!"parse/import error: {err}") :: baseContext))
  -- SQWRL queries are not axioms: drop them and report the count in every later response.
  let (closure, nSQWRL) := dropSQWRLQueries closure
  let (closure, profileFields) ← match prepareSWRLProfile opts.swrlProfile closure 8 with
    | .ok r => pure r
    | .error err => return (2, responseSQWRL nSQWRL "UNSUPPORTED" false (("reason", toJson err) :: baseContext))
  let response := fun verdict verified fields => responseSQWRL nSQWRL verdict verified (fields ++ profileFields)
  let prefixes := closure.prefixes
  let rawOnt := closure.ontology
  let qAx ← match parseQueryAxiom prefixes queryText with
    | .ok a => pure a
    | .error err => return (2, response "UNSUPPORTED" false (("reason", toJson s!"OFN query parse error: {err}") :: baseContext))
  let profileFields := withQueryRealSemantics profileFields closure qAx
  let response := fun verdict verified fields => responseSQWRL nSQWRL verdict verified (fields ++ profileFields)
  -- Helpers below build their own responses; add the profile fields to them.
  let withProfile := fun (r : UInt32 × Json) =>
    (r.1, profileFields.foldl (fun j (kv : String × Json) => j.setObjVal! kv.1 kv.2) r.2)
  -- Routes exact under the official semantics on every rule-free input: the `decideReal*`
  -- engines, and extended queries through `fastConsistencyCheck`
  -- (`Classification.classifyExtendedQuery_fast_exact`).
  let exactFields := withExactRealSemantics profileFields closure
  let withExact := fun (r : UInt32 × Json) =>
    (r.1, exactFields.foldl (fun j (kv : String × Json) => j.setObjVal! kv.1 kv.2) r.2)
  if strictOwl2DL then
    if let some err := Observability.timed "strict_typing"
        (fun _ => StrictTyping.diagnoseStrictTypedOWL2DLQuery closure.declarations closure.annotationAxioms rawOnt qAx <|>
          StrictTyping.diagnoseRuleTyping closure.declarations closure.annotationAxioms rawOnt closure.rules)
        (fun r => [("ok", .bool r.isNone)]) then
      return (2, response "UNSUPPORTED" false
        (("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson false) :: ("reason", toJson err) :: baseContext))
  let hasRules := !closure.rules.isEmpty
  let strictCtx := if strictOwl2DL then
      ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: baseContext
    else baseContext
  let context := if hasRules then ("swrl_rules", toJson closure.rules.length) :: strictCtx else strictCtx
  if hasRules then
    if let some err := SWRL.diagnoseDLSafeRules closure.rules then
      return (2, response "UNSUPPORTED" false (("reason", toJson err) :: baseContext))
    if Classifiers.isOntologyInconsistentBySat rawOnt then
      return (0, response "INCONSISTENT_ONTOLOGY" true
        (("decision_basis", toJson "base-saturation-inconsistent-v1") :: context))
  -- With rules, a verdict below is proved exact when it is verified
  -- (`SWRL.entailsWithRulesClassify_sound`).
  let ruleCert := fun (verified : Bool) =>
    if hasRules && !verified then [("lean_verified", toJson false)] else []
  -- Complete fallback: entailment by rule-aware consistency (bounded-successor reduction,
  -- guarded grounding, lazy CEGAR; the classification engines without rules).
  let fallback := fun (why : String) (ctx : List (String × Json)) =>
    match entailsResolvedWithRulesV closure qAx 8 {} opts.swrlProfile with
    | .ok (v, engine, verified) =>
      ((0 : UInt32), response (verdictName v) true
        (("decision_basis", toJson "consistency-reduction-v1") :: ("engine", toJson engine) ::
          ctx ++ ruleCert verified))
    | .error err =>
      let first := if why.isEmpty then [] else [("first_attempt", toJson why)]
      (2, response "UNSUPPORTED" false (("reason", toJson err) :: first ++ ctx))
  -- Primary engine without custom limits; also the lenient profile's engine where OWL 2 DL role
  -- restrictions are violated (its certificates do not need simple roles). Rule-free queries use the ⊥-module, which preserves
  -- entailment (`Profile.extractBotModule_entails_iff`); rules need the whole ontology.
  let primary := fun (_ : List (String × Json)) (qp : QueryProfile) =>
    let target := if hasRules then closure else { closure with ontology := qp.extractedModule }
    match entailsResolvedWithRulesV target qAx 8 {} opts.swrlProfile with
    | .ok (v, engine, verified) =>
      -- On rule-free queries, if the ⊥-module itself passes `queryWiderCertified` (which now
      -- covers `owl:real`, `owl:topDataProperty`, and `owl:bottomDataProperty`), upgrade
      -- `real_semantics_certified` via `extractBotModule_entails_iff` + `queryVerdictClaim_real_iff_of_wider`.
      let modCert := !hasRules &&
        SROIQD.Termination.ExtendedQuery.queryWiderCertified qp.extractedModule qAx
      let baseFields := ("decision_basis", toJson "consistency-reduction-v1") :: ("engine", toJson engine) ::
        ("profile", encodeProfile qp "classification-pipeline") :: context ++ ruleCert verified
      let respJson := if modCert then
          responseSQWRL nSQWRL (verdictName v) true (baseFields ++ exactFields)
        else
          response (verdictName v) true baseFields
      some ((0 : UInt32), respJson)
    | .error _ => none
  if hasRules && opts.swrlProfile == .boundedSuccessor then
    return fallback "" context
  -- Rules without limits: when concrete grounding is not exact on open data sources, try
  -- pure data-aware CEGAR first (`entailsFastDataCegar_sound`, no `concreteGroundingExact` needed).
  if hasRules && allowExact &&
      !SWRL.concreteGroundingExact rawOnt closure.rules &&
      SWRL.rulesRealSafeBuiltins closure.rules &&
      !closure.rules.any SWRL.SWRLRule.hasTemporalBuiltin then
    if let some v := Observability.timed "query.swrl_data_cegar"
        (fun _ => SWRL.entailsFastDataCegar? rawOnt closure.rules (declaredNamedInds closure.declarations) qAx)
        (fun r => [("decided", .bool r.isSome)]) then
      let exactProf := withDataCegarExact profileFields closure qAx.realFree
      return (0, responseSQWRL nSQWRL (verdictName v) true
        ((("decision_basis", toJson "sroiqd-swrl-data-cegar-v1") :: context) ++ exactProf))
    -- Undecided: the routes below ground data variables on candidate literals and can miss an
    -- inconsistency, so rule it out with the exact consistency check first.
    let ic := inexactConsistency closure opts.swrlProfile
    if ic == some (some false) then
      return (0, responseSQWRL nSQWRL "INCONSISTENT_ONTOLOGY" true
        ((("decision_basis", toJson "sroiqd-swrl-data-cegar-v1") :: context) ++
          withDataCegarExact profileFields closure qAx.realFree))
    -- Consistency undecided: only the lowering's positive verdicts hold (fewer rule instances
    -- only weaken the ontology); a negative one becomes `UNKNOWN`.
    if consistencyUnproved opts.swrlProfile ic then
      let r := fallback "" context
      let v := (r.2.getObjValAs? String "verdict").toOption.getD ""
      if v == "ENTAILED" || v == "INCONSISTENT_ONTOLOGY" then return r
      return (2, response "UNKNOWN" false (("reason", toJson consistencyUnprovedReason) :: context))
  -- Rules without limits: the fast DL-safe check decides each consistency of the reduction
  -- exactly as for consistency requests; the full pipeline runs only when it is undecided.
  if hasRules && allowExact then
    if let some v := Observability.timed "query.swrl_fast" (fun _ => entailsBySWRLFast? closure qAx)
        (fun r => [("decided", .bool r.isSome)]) then
      return (0, response (verdictName v) true
        (("decision_basis", toJson "sroiqd-swrl-dl-safe-reduction-v1") :: context))
  let (ont, _, _) ← match lowerClosureSWRL closure (SWRL.axiomNamedInds qAx) (StrictTyping.axiomClasses qAx) with
    | .ok r => pure r
    | .error _ => return fallback "" context
  let qp := ModuleExtraction.profileQueryFast ont (some qAx)
  let tryGrounding := fun () =>
    if strictOwl2DL || hasRules then none else tryObjectSubclass ofnText queryText lib qp context
  -- Validate global OWL 2 DL structural/role restrictions on the full ontology
  -- (skipped only when full ontology is pure EL++, where regularity is checked directly in O(|RBox|))
  let fullCheck : Option (DatatypeDefs × Problem) ←
    if qp.fullFragment == .el then
      pure none
    else
      match normalizeWithDefs ont with
      | none => return (2, response "UNSUPPORTED" false
          (("reason", toJson "ontology contains cyclic datatype definitions or constructors outside the normalized SROIQ(D) fragment") ::
           ("profile", encodeProfile qp "sroiqd-tableau") :: context))
      | some dp =>
        if let some err := checkRoleRestrictions dp.2 then
          if !strictOwl2DL then if let some r := primary [] qp then return r
          if let some verdict := tryGrounding () then return withProfile verdict
          return (2, response "UNSUPPORTED" false
            (("reason", toJson err) :: ("profile", encodeProfile qp "sroiqd-tableau") :: context))
        pure (some dp)
  -- Fast path: polynomial EL++ consequence-based classifier on the extracted ⊥-local module
  if qp.moduleFragment == .el then
    if let some elAxs := normalizeEL qp.extractedModule then
      if let some err := checkELRoleRegularity elAxs then
        if !strictOwl2DL then if let some r := primary [] qp then return r
        if let some verdict := tryGrounding () then return withProfile verdict
        return (2, response "UNSUPPORTED" false
          (("reason", toJson err) :: ("profile", encodeProfile qp "el-polynomial") :: context))
      if let some (verdict, cert) := tryELQuery elAxs qAx then
        let ctx := ("profile", encodeProfile qp "el-polynomial") :: context
        let r := (0, response verdict true (("certificate", cert) :: ctx))
        return if hasRules then r else withExact r
  -- General SROIQ(D) path on the extracted ⊥-local module (provably conservative via Profile.extractBotModule_entails_iff)
  let ctx := ("profile", encodeProfile qp "sroiqd-tableau") :: context
  let (defs, p) ← match normalizeWithDefs qp.extractedModule with
    | some dp => pure dp
    | none =>
      match fullCheck with
      | some dp => pure dp
      | none => return (2, response "UNSUPPORTED" false
          (("reason", toJson "ontology contains cyclic datatype definitions or constructors outside the normalized SROIQ(D) fragment") :: ctx))
  let limits := opts.limitsForProblem p
  let some incs := queryToInclusions defs qAx | do
    if allowExact then
      if let some verdict := SROIQD.Termination.ExtendedQuery.classifyExtendedQueryWith
          Classification.fastConsistencyCheck ont qAx then
        return withExact (0, response (verdictName verdict) true
          (("decision_basis", toJson "sroiqd-extended-query-v1") ::
           ("profile", encodeProfile qp "sroiqd-extended-query") :: context))
    return (2, response "UNSUPPORTED" false
      (("reason", toJson "query axiom form is outside the supported exact query language") :: ctx))
  -- Route wider datatypes, string/URI facets, and built-in data properties through
  -- the kernel-verified exact real/wider query solver before bounded search.
  let probeProblems : List Problem :=
    { p with tbox := incs ++ p.tbox } :: fullCheck.toList.map Prod.snd
  let hasReal := probeProblems.any usesReal
  let hasOrderedData := probeProblems.any fun pr =>
    pr.allDataAtoms.any SROIQD.Termination.WiderData.isOrderedExactAtom
  let hasStringFacets := probeProblems.any fun pr =>
    pr.allDataAtoms.any SROIQD.Termination.WiderData.isStringFacetExtraAtom
  let hasBuiltInDataProp := probeProblems.any fun pr =>
    pr.allDataProps.any fun dp => dp == topDataProperty || dp == bottomDataProperty
  let widerAdmissibleForReal : Bool :=
    !hasReal ||
    probeProblems.all fun pr =>
      pr.allDataLiterals.all (fun l => (Datatypes.decodeLiteral l).isSome) &&
      SROIQD.Termination.WiderData.widerAtomsAdmissible (.oneOf pr.allDataLiterals :: pr.allDataAtoms)
  let exactBasis? : Option String :=
    if hasReal then some "sroiqd-real-query"
    else if hasOrderedData then some "sroiqd-ordered-data-query"
    else if hasStringFacets then some "sroiqd-string-facets-query"
    else if hasBuiltInDataProp then some "sroiqd-builtin-data-prop-query"
    else none
  let basisFields : List (String × Json) := match exactBasis? with
    | some b => [("decision_basis", toJson (b ++ "-v1"))]
    | none => []
  if allowExact && (hasBuiltInDataProp || !widerAdmissibleForReal) then
    if let some res := tryExactQuery ofnText queryText lib ont qAx qp context (exactBasis?.getD "sroiqd-exact-query") hasRules then
      return withExact res
  match incs with
  | [q] =>
    if let some err := checkRoleRestrictions (inclusionProblem p q) then
      if !strictOwl2DL then if let some r := primary [] qp then return r
      if let some verdict := tryGrounding () then return withProfile verdict
      return (2, response "UNSUPPORTED" false (("reason", toJson err) :: ctx))
    if allowExact && (exactBasis?.isNone || qp.moduleAxiomCount > enginesFirstAxioms) then
      if let some r := primary ctx qp then return r
    let pair := do
      let a ← propose (counterProblem p q) limits
      let b ← propose (inclusionProblem p q) limits
      return (⟨a, b⟩ : InclusionEvidence)
    let some ev := pair | do
      if allowExact then
        if let some res := tryExactQuery ofnText queryText lib ont qAx qp context (exactBasis?.getD "sroiqd-exact-query") hasRules then
          return withExact res
      if allowExact && (exactBasis?.isSome && qp.moduleAxiomCount ≤ enginesFirstAxioms) then
        if let some r := primary ctx qp then return r
      return (2, response "UNKNOWN" false
        (("reason", toJson "SROIQ(D) search could not produce both certificates within interactive limits") ::
         ("limits", encodeLimits limits) :: ctx))
    if !checkInclusion p q limits.worlds ev then
      return (1, response "REJECTED" false (("reason", toJson "SROIQ(D) inclusion evidence failed checking") :: ctx))
    let cert := Json.mkObj [
      ("counterexample", encodeEvidence limits ev.counterexample),
      ("inclusion", encodeEvidence limits ev.inclusion)]
    return (0, response (verdictName ev.verdict) true (basisFields ++ ("certificate", cert) :: ctx))
  | [q1, q2] =>
    for q in [q1, q2] do
      if let some err := checkRoleRestrictions (inclusionProblem p q) then
        if !strictOwl2DL then if let some r := primary [] qp then return r
        return (2, response "UNSUPPORTED" false (("reason", toJson err) :: ctx))
    if allowExact && (exactBasis?.isNone || qp.moduleAxiomCount > enginesFirstAxioms) then
      if let some r := primary ctx qp then return r
    let pair1 := do
      return (⟨← propose (counterProblem p q1) limits, ← propose (inclusionProblem p q1) limits⟩ : InclusionEvidence)
    let pair2 := do
      return (⟨← propose (counterProblem p q2) limits, ← propose (inclusionProblem p q2) limits⟩ : InclusionEvidence)
    let (some ev1, some ev2) := (pair1, pair2) | do
      if allowExact then
        if let some res := tryExactQuery ofnText queryText lib ont qAx qp context (exactBasis?.getD "sroiqd-exact-query") hasRules then
          return withExact res
      if allowExact && (exactBasis?.isSome && qp.moduleAxiomCount ≤ enginesFirstAxioms) then
        if let some r := primary ctx qp then return r
      return (2, response "UNKNOWN" false
        (("reason", toJson "SROIQ(D) search could not certify equivalence within interactive limits") ::
         ("limits", encodeLimits limits) :: ctx))
    if !checkInclusion p q1 limits.worlds ev1 || !checkInclusion p q2 limits.worlds ev2 then
      return (1, response "REJECTED" false (("reason", toJson "SROIQ(D) equivalence evidence failed checking") :: ctx))
    let cert := Json.mkObj [
      ("forward", Json.mkObj [("counterexample", encodeEvidence limits ev1.counterexample),
                              ("inclusion", encodeEvidence limits ev1.inclusion)]),
      ("backward", Json.mkObj [("counterexample", encodeEvidence limits ev2.counterexample),
                               ("inclusion", encodeEvidence limits ev2.inclusion)])]
    let verdict := verdictName (equivVerdict ev1 ev2)
    return (0, response verdict true (("certificate", cert) :: ctx))
  | _ => return (2, response "UNSUPPORTED" false (("reason", toJson "unsupported query reduction arity") :: ctx))


/-- A query given as a whole ontology document (a W3C entailment test's conclusion) rather
    than one axiom. -/
private def isDocumentQuery (t : String) : Bool :=
  let s := t.trimAsciiStart.toString
  s.startsWith "<" || s.startsWith "@" || s.startsWith "PREFIX" || s.startsWith "BASE" ||
    (s.splitOn "Ontology(").length > 1 || (s.splitOn "Ontology (").length > 1

private def strField (j : Json) (k : String) : String :=
  (j.getObjValAs? String k).toOption.getD ""

private def boolField (j : Json) (k : String) : Bool :=
  (j.getObjValAs? Bool k).toOption.getD false

/-- Entailment of a conclusion ontology (OWL 2 Direct Semantics §2.5). The logical axioms of
    the conclusion are split into groups that share no anonymous individual; the split is
    accepted by `ConclusionEntailment.splitChecked`, and `entails_iff_groups` makes the
    conclusion entailed exactly when every group is. A group of one axiom is that axiom; a
    larger group (assertions about a tree of anonymous individuals) is rolled up into one
    existential class assertion, which no theorem covers yet, so its answer is unverified.
    Each group is decided as a single-axiom query by `runQuery`. -/
private def runConclusionQuery (id ofnText conclText : String) (lib : List (IRI × String))
    (opts : QueryOptions) : UInt32 × Json := Id.run do
  let scope := Json.mkObj ([("semantics", toJson "owl2-ofn-sroiqd"), ("id", toJson id)] ++
    profileScopeFields opts.strictOwl2DL opts.swrlProfile)
  let basis := ("decision_basis", toJson "conclusion-ontology-v1")
  let concl ← match RDF.StreamingXML.resolveImportClosureAutoFast conclText lib false with
    | .ok r => pure r
    | .error err => return (2, response "UNSUPPORTED" false
        [("reason", toJson s!"conclusion parse/import error: {err}"), basis, ("scope", scope)])
  if !concl.rules.isEmpty then
    return (2, response "UNSUPPORTED" false
      [("reason", toJson "conclusion contains SWRL rules"), basis, ("scope", scope)])
  let q := concl.ontology.eraseDups
  let gs := ConclusionEntailment.groupByAnonymous q
  if !ConclusionEntailment.splitChecked q gs then
    return (2, response "UNSUPPORTED" false
      [("reason", toJson "conclusion split failed checking"), basis, ("scope", scope)])
  -- A conclusion without logical axioms is entailed by every consistent premise.
  if gs.isEmpty then
    let (code, r) := runConsistency id ofnText lib opts
    let v := strField r "verdict"
    let r := r.setObjVal! "conclusion_axioms" (toJson (0 : Nat)) |>.setObjVal! "decision_basis" (toJson "conclusion-ontology-v1")
    return if v == "SATISFIABLE" then (code, r.setObjVal! "verdict" (toJson "ENTAILED")) else (code, r)
  let mut groups : Array Json := #[]
  let mut answers : Array (String × Bool × Json) := #[]
  for g in gs do
    let (qAx?, rolled) := match g with
      | [ax] => (some ax, false)
      | _ => (ConclusionEntailment.rollUpGroup? g, true)
    match qAx? with
    | none =>
      groups := groups.push (Json.mkObj [("axioms", toJson (g.map renderAxiom)),
        ("verdict", toJson "UNSUPPORTED"),
        ("reason", toJson "anonymous individuals of the conclusion do not form a tree of assertions")])
      answers := answers.push ("UNSUPPORTED", false, Json.null)
    | some ax =>
      let text := renderAxiom ax
      let (_, r) := runQuery id ofnText text lib opts
      let v := strField r "verdict"
      let verified := boolField r "lean_verified" && !rolled
      groups := groups.push (Json.mkObj ([("query", toJson text), ("verdict", toJson v),
        ("lean_verified", toJson verified)] ++
        (if rolled then [("rolled_up", toJson true)] else []) ++
        (match r.getObjVal? "reason" with | .ok why => [("reason", why)] | .error _ => [])))
      answers := answers.push (v, verified, r)
  let fields := [basis, ("conclusion_axioms", toJson q.length),
    ("conclusion_groups", Json.arr groups), ("scope", scope)]
  let find := fun (v : String) => answers.toList.find? fun (w, _, _) => w == v
  -- An inconsistent premise entails every conclusion.
  if let some (_, verified, r) := find "INCONSISTENT_ONTOLOGY" then
    return (0, response "INCONSISTENT_ONTOLOGY" verified
      (fields ++ (match r.getObjVal? "decision_basis" with | .ok b => [("group_decision_basis", b)] | .error _ => [])))
  -- One group inconsistent with the premise: the conclusion is too (`not_satisfiable_of_subset`).
  if let some (_, verified, _) := find "REFUTED" then
    return (0, response "REFUTED" verified fields)
  -- One group not entailed: neither is the conclusion (`not_entails_of_subset`). With more than
  -- one group the conclusion may still be inconsistent with the premise, so the verdict only
  -- says that it is not entailed.
  if let some (_, verified, _) := find "SENTENCE_INDEPENDENT" then
    let v := if gs.length == 1 then "SENTENCE_INDEPENDENT" else "NOT_ENTAILED"
    return (0, response v verified fields)
  if answers.all (fun (w, _, _) => w == "ENTAILED") then
    return (0, response "ENTAILED" (answers.all (fun (_, ok, _) => ok))
      (("theorem", toJson "ConclusionEntailment.entails_iff_groups") :: fields))
  return (2, response "UNSUPPORTED" false
    (("reason", toJson "some groups of the conclusion were not decided") :: fields))

private def runQueryAny (id ofnText queryText : String) (lib : List (IRI × String))
    (opts : QueryOptions) : UInt32 × Json :=
  if isDocumentQuery queryText then runConclusionQuery id ofnText queryText lib opts
  else runQuery id ofnText queryText lib opts

def run (j : Json) (cliStrict : Bool := false)
    (extraLib : List (IRI × String) := []) (cliSWRL : SWRLProfile := .dlSafe) : UInt32 × Json := Id.run do
  let .ok fields := j.getArr? | return (2, response "UNSUPPORTED" false
    [("reason", toJson "expected JSON array [\"sabrina-ofn-query-v1\", ontologyID, ofnText, (optional queryOfn), (optional importsObj), (optional optionsObj)]")])
  match fields.toList with
  | [.str _, .str id, .str ofnText] =>
    return runConsistency id ofnText extraLib { strictOwl2DL := cliStrict, swrlProfile := cliSWRL }
  | [.str _, .str id, .str ofnText, .str queryText] =>
    return runQueryAny id ofnText queryText extraLib { strictOwl2DL := cliStrict, swrlProfile := cliSWRL }
  | [.str _, .str id, .str ofnText, obj@(.obj _)] =>
    if isOptionsObj obj then
      match parseOptionsObj obj cliStrict cliSWRL with
      | .ok opts => return runConsistency id ofnText extraLib opts
      | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson s!"invalid options: {err}")])
    else
      match parseImportsObj obj with
      | .ok lib => return runConsistency id ofnText (lib ++ extraLib) { strictOwl2DL := cliStrict, swrlProfile := cliSWRL }
      | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson s!"invalid imports map: {err}")])
  | [.str _, .str id, .str ofnText, impJson@(.obj _), optJson@(.obj _)] =>
    match parseImportsObj impJson, parseOptionsObj optJson cliStrict cliSWRL with
    | .ok lib, .ok opts => return runConsistency id ofnText (lib ++ extraLib) opts
    | .error err, _ => return (2, response "UNSUPPORTED" false [("reason", toJson s!"invalid imports map: {err}")])
    | _, .error err => return (2, response "UNSUPPORTED" false [("reason", toJson s!"invalid options: {err}")])
  | [.str _, .str id, .str ofnText, .str queryText, obj@(.obj _)] =>
    if isOptionsObj obj then
      match parseOptionsObj obj cliStrict cliSWRL with
      | .ok opts => return runQueryAny id ofnText queryText extraLib opts
      | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson s!"invalid options: {err}")])
    else
      match parseImportsObj obj with
      | .ok lib => return runQueryAny id ofnText queryText (lib ++ extraLib) { strictOwl2DL := cliStrict, swrlProfile := cliSWRL }
      | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson s!"invalid imports map: {err}")])
  | [.str _, .str id, .str ofnText, .str queryText, impJson@(.obj _), optJson@(.obj _)] =>
    match parseImportsObj impJson, parseOptionsObj optJson cliStrict cliSWRL with
    | .ok lib, .ok opts => return runQueryAny id ofnText queryText (lib ++ extraLib) opts
    | .error err, _ => return (2, response "UNSUPPORTED" false [("reason", toJson s!"invalid imports map: {err}")])
    | _, .error err => return (2, response "UNSUPPORTED" false [("reason", toJson s!"invalid options: {err}")])
  | _ => return (2, response "UNSUPPORTED" false
    [("reason", toJson "expected [\"sabrina-ofn-query-v1\", id, ofnText, (optional queryOfn), (optional importsObj), (optional optionsObj)]")])

private def encodeClassHierarchy (h : Classification.ClassHierarchy) : Json :=
  Json.mkObj [
    ("consistent", toJson h.consistent),
    ("classes", toJson h.classes),
    ("unsatisfiable", toJson h.unsatisfiable),
    ("subsumptions", toJson (h.subsumptions.map fun (a, b) => #[toJson a, toJson b])),
    ("equivalences", toJson h.equivalences),
    ("direct_parents", Json.mkObj (h.directParents.map fun (c, ps) => (c, toJson ps)))]

private def encodeRealization (r : Classification.RealizationResult) : Json :=
  Json.mkObj [
    ("consistent", toJson r.consistent),
    ("individuals", toJson r.individuals),
    ("entries", toJson (r.entries.map fun e => Json.mkObj [
      ("individual", toJson e.individual),
      ("all_types", toJson e.allTypes),
      ("direct_types", toJson e.directTypes)]))]

private def parseServiceRequest (j : Json) (cliStrict : Bool) (extraLib : List (IRI × String)) :
    Except String (String × String × List (IRI × String) × Bool) := do
  let fields ← j.getArr?
  match fields.toList with
  | [.str _, .str id, .str docText] => return (id, docText, extraLib, cliStrict)
  | [.str _, .str id, .str docText, obj@(.obj _)] =>
    if isOptionsObj obj then
      let opts ← parseOptionsObj obj cliStrict
      return (id, docText, extraLib, opts.strictOwl2DL)
    else
      let lib ← parseImportsObj obj
      return (id, docText, lib ++ extraLib, cliStrict)
  | [.str _, .str id, .str docText, impJson@(.obj _), optJson@(.obj _)] =>
    let lib ← parseImportsObj impJson
    let opts ← parseOptionsObj optJson cliStrict
    return (id, docText, lib ++ extraLib, opts.strictOwl2DL)
  | _ => throw "expected [format, id, ontologyText, (optional importsObj), (optional optionsObj)]"

/-- Classify an OWL 2 document (FSS, RDF/XML, or Turtle) directly from CLI `--classify`.
    When `summaryOnly = true`, uses the compact parallel $\mathcal{EL}^{++}$ engine
    when applicable and outputs compact counts without serializing millions of JSON strings. -/
private def runClassifyDocumentCore (id docText : String) (lib : List (IRI × String))
    (strict : Bool) (numWorkers : Nat) (summaryOnly : Bool)
    (profilePairs : Bool) (strategy : Strategy) (swrlProfile : SWRLProfile := .dlSafe) :
    UInt32 × Json := Id.run do
  let scope := Json.mkObj ([("semantics", toJson "owl2-classify-v1"), ("id", toJson id)] ++
    profileScopeFields strict swrlProfile)
  let closure ← match Observability.timed "parse"
      (fun _ => RDF.StreamingXML.resolveImportClosureAutoFast docText lib strict strict numWorkers)
      (fun r => match r with | .ok c => [("axioms", .nat c.ontology.length)] | .error _ => []) with
    | .ok r => pure r
    | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson s!"parse/import error: {err}"), ("scope", scope)])
  -- SQWRL queries are not axioms: drop them and report the count in every later response.
  let (closure, nSQWRL) := dropSQWRLQueries closure
  let (closure, profileFields) ← match prepareSWRLProfile swrlProfile closure numWorkers with
    | .ok r => pure r
    | .error err => return (2, responseSQWRL nSQWRL "UNSUPPORTED" false [("reason", toJson err), ("scope", scope)])
  let profileFields := withWiderRealSemantics profileFields closure
  let response := fun verdict verified fields => responseSQWRL nSQWRL verdict verified (fields ++ profileFields)
  if strict then
    if let some err := Observability.timed "strict_typing"
        (fun _ => StrictTyping.diagnoseStrictTypedOWL2DLWithRules closure.declarations closure.annotationAxioms closure.ontology closure.rules)
        (fun r => [("ok", .bool r.isNone)]) then
      return (2, response "UNSUPPORTED" false [
        ("strict_owl2dl", toJson true), ("owl2dl_valid", toJson false),
        ("reason", toJson err), ("scope", scope)])
  let encodeWith := fun (prof : List (String × Json)) (hier : Classification.ClassHierarchy)
      (engine : String) =>
    let verdict := if hier.consistent then "CLASSIFIED" else "INCONSISTENT_ONTOLOGY"
    let base := if summaryOnly then
        let summary := Json.mkObj [
          ("consistent", toJson hier.consistent),
          ("engine", toJson engine),
          ("workers", toJson numWorkers),
          ("class_count", toJson hier.classes.length),
          ("unsatisfiable_count", toJson hier.unsatisfiable.length),
          -- Subsumption count: entailed (sub, sup) pairs excluding those from unsatisfiable classes.
          -- Matches the `CompactELHierarchy.superClasses` convention of `fast-el-parallel`.
          ("subsumption_count", toJson (
            let unsat := hier.unsatisfiable.foldl (fun acc c => acc.insert c) ({} : Std.HashSet IRI)
            hier.subsumptions.foldl (fun acc (a, _) => if unsat.contains a then acc else acc + 1) 0)),
          ("equivalence_count", toJson hier.equivalences.length),
          ("direct_parent_edges", toJson (hier.directParents.foldl (fun acc (_, ps) => acc + ps.length) 0))]
        [("classification_summary", summary), ("scope", scope)]
      else
        [("classification", encodeClassHierarchy hier), ("scope", scope)]
    let baseWithSWRL := if closure.rules.isEmpty then base else ("swrl_rules", toJson closure.rules.length) :: base
    let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: baseWithSWRL else baseWithSWRL
    ((0 : UInt32), responseSQWRL nSQWRL verdict true (fields ++ prof))
  let encode := encodeWith profileFields
  if !closure.rules.isEmpty then
    match classifyResolvedWithRulesV closure numWorkers profilePairs strategy swrlProfile with
    | .ok (hier, engine, verified) =>
      -- Grounding the data variables only on candidate literals can miss rule instances, so a
      -- consistent verdict is unproved; the data-value CEGAR check decides consistency exactly
      -- (`decideWithSWRLDataCegar_sound`). An inconsistent verdict needs no check: fewer rule
      -- instances only weaken the ontology.
      if hier.consistent then
        let ic := inexactConsistency closure swrlProfile
        if ic == some (some false) then
          let cls := Classification.collectNamedClasses closure.ontology closure.declarations
          return encodeWith (withDataCegarExact profileFields closure) (SWRL.inconsistentOver cls)
            "swrl-data-cegar"
        if consistencyUnproved swrlProfile ic then
          return (2, response "UNKNOWN" false
            [("reason", toJson consistencyUnprovedReason), ("swrl_rules", toJson closure.rules.length),
              ("scope", scope)])
      let (rc, json) := encode hier engine
      if verified then return (rc, json)
      else
        -- If certified classification fell back to the unchecked path, withdraw `real_semantics_certified`.
        let verdict := if hier.consistent then "CLASSIFIED" else "INCONSISTENT_ONTOLOGY"
        let base :=
          if summaryOnly then
            let summary := Json.mkObj [
              ("consistent", toJson hier.consistent),
              ("engine", toJson engine),
              ("workers", toJson numWorkers),
              ("class_count", toJson hier.classes.length),
              ("unsatisfiable_count", toJson hier.unsatisfiable.length),
              -- Subsumption count: entailed (sub, sup) pairs excluding those from unsatisfiable classes.
          -- Matches the `CompactELHierarchy.superClasses` convention of `fast-el-parallel`.
          ("subsumption_count", toJson (
            let unsat := hier.unsatisfiable.foldl (fun acc c => acc.insert c) ({} : Std.HashSet IRI)
            hier.subsumptions.foldl (fun acc (a, _) => if unsat.contains a then acc else acc + 1) 0)),
              ("equivalence_count", toJson hier.equivalences.length),
              ("direct_parent_edges", toJson (hier.directParents.foldl (fun acc (_, ps) => acc + ps.length) 0))]
            [("classification_summary", summary), ("scope", scope)]
          else
            [("classification", encodeClassHierarchy hier), ("scope", scope)]
        let baseWithSWRL := ("swrl_rules", toJson closure.rules.length) :: base
        let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: baseWithSWRL else baseWithSWRL
        let downgraded := profileFields.map fun (k, v) =>
          if k == CLI.realSemanticsKey then (k, toJson false) else (k, v)
        return (0, responseSQWRL nSQWRL verdict true (fields ++ downgraded))
    | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err), ("scope", scope)])
  let ont := closure.ontology
  if summaryOnly && strategy.useParallelEL then
    if let some ch := Classifiers.classifyOntologyCompactELRuntime ont closure.declarations numWorkers then
      let verdict := if ch.consistent then "CLASSIFIED" else "INCONSISTENT_ONTOLOGY"
      let subCount := ch.superClasses.foldl (fun acc arr => acc + arr.size) 0
      let dpCount := ch.directParents.foldl (fun acc arr => acc + if arr.isEmpty then 1 else arr.size) 0
      let summary := Json.mkObj [
        ("consistent", toJson ch.consistent),
        ("engine", toJson "fast-el-parallel"),
        ("workers", toJson numWorkers),
        ("class_count", toJson ch.classes.size),
        ("unsatisfiable_count", toJson ch.unsatisfiable.size),
        ("subsumption_count", toJson subCount),
        ("equivalence_count", toJson ch.equivalences.size),
        ("direct_parent_edges", toJson dpCount)]
      let base := [("classification_summary", summary), ("scope", scope)]
      let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: base else base
      return (0, response verdict true fields)
    -- Very large ontologies (over 2M axioms) skip el-core-modular: `classifyParallelELCore` on the
    -- whole TBox can stall there (ore_ont_8737: 2.5M axioms, 136k classes); hybrid-fast decides it.
    if strategy.useCoupled && ont.length ≥ 50000 && ont.length < 2000000 then
      let namedClasses := Classification.collectNamedClasses ont closure.declarations
      if let some ch := ELCoreModular.classifyELCoreModularCompact ont namedClasses numWorkers
          (fun mRes resOutCls => Classifiers.classifyOntologyFastWithModelRuntime mRes closure.declarations
            numWorkers none none profilePairs strategy (some resOutCls)) then
        let verdict := if ch.consistent then "CLASSIFIED" else "INCONSISTENT_ONTOLOGY"
        let subCount := ch.superClasses.foldl (fun acc arr => acc + arr.size) 0
        let dpCount := ch.directParents.foldl (fun acc arr => acc + if arr.isEmpty then 1 else arr.size) 0
        let summary := Json.mkObj [
          ("consistent", toJson ch.consistent),
          ("engine", toJson "el-core-modular"),
          ("workers", toJson numWorkers),
          ("class_count", toJson ch.classes.size),
          ("unsatisfiable_count", toJson ch.unsatisfiable.size),
          ("subsumption_count", toJson subCount),
          ("equivalence_count", toJson ch.equivalences.size),
          ("direct_parent_edges", toJson dpCount)]
        let base := [("classification_summary", summary), ("scope", scope)]
        let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: base else base
        return (0, response verdict true fields)
  if strategy.useCoupled && ont.length ≥ 500000 then
    if let some h := ABoxAbstraction.classifyWithAbstractionRuntime ont closure.declarations numWorkers none strategy 100000 6 then
      return encode h "abox-abstraction"
  match Classifiers.classifyOntologyFastRuntime ont closure.declarations numWorkers none profilePairs strategy with
  | some h => return encode h "hybrid-fast"
  | none =>
    return (2, response "UNSUPPORTED" false [("reason", toJson "ontology outside exact classification fragment"), ("scope", scope)])

/-- Classify an OWL 2 document (FSS, RDF/XML, or Turtle) directly from CLI `--classify`.
    When `summaryOnly = true`, uses the compact parallel $\mathcal{EL}^{++}$ engine
    when applicable and outputs compact counts without serializing millions of JSON strings.
    `strategy` chooses engines and search parameters; it never changes the answer. -/
def runClassifyDocument (id docText : String) (lib : List (IRI × String))
    (strict : Bool) (numWorkers : Nat := 8) (summaryOnly : Bool := false)
    (profilePairs : Bool := false) (strategy : Strategy := {})
    (swrlProfile : SWRLProfile := .dlSafe) : UInt32 × Json :=
  let (code, j) := runClassifyDocumentCore id docText lib strict numWorkers summaryOnly profilePairs strategy
    swrlProfile
  (code, withStrategy strategy j)

/-- Certified full TBox classification CLI handler (`sabrina-classify-v1`). -/
def runClassify (j : Json) (cliStrict : Bool := false)
    (extraLib : List (IRI × String) := []) (cliSWRL : SWRLProfile := .dlSafe) : UInt32 × Json := Id.run do
  let (dl?, swrl?) ← match requestProfiles j with
    | .ok r => pure r
    | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err)])
  let cliStrict := cliStrict || dl?.any DLProfile.isStrict
  let swrlProfile := swrl?.getD cliSWRL
  let (id, docText, lib, strict) ← match parseServiceRequest j cliStrict extraLib with
    | .ok r => pure r
    | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err)])
  let strategy ← match requestStrategy j with
    | .ok s => pure s
    | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err)])
  return runClassifyDocument id docText lib strict 8 false false strategy swrlProfile

/-- Summary refinement loop for DL-safe SWRL ontologies: abstracts `(closure.ontology, closure.rules)`
    *before* rule lowering (`lowerClosureForServices`) so rule-grounding nominals are only introduced
    for the small summary ABox, certified by `pullbackInd_satisfiesDLSafeRule_iff`. -/
private def refineAndSolveSWRLSummary (closure : ResolvedOFNClosure)
    (swrlProfile : SWRLProfile) (namedClasses : List IRI)
    (numWorkers : Nat := 8) (strategy : Strategy := {})
    (minInds : Nat := 64) (maxRounds : Nat := 6) :
    Option (ABoxAbstraction.SummaryPartition × Ontology × List EntityDecl × Option IRI ×
      Classification.ClassHierarchy × Classification.RealizationResult) :=
  let part0 := Observability.timed "abox_abs.build"
    (fun _ => ABoxAbstraction.buildInitialSummary closure.ontology closure.declarations closure.rules)
    (fun p => [("named_inds", .nat p.namedInds.length), ("summary_inds", .nat p.summaryInds.length)])
  if part0.namedInds.length < minInds || part0.summaryInds.length * 2 > part0.namedInds.length then
    none
  else
    let partPre := Observability.timed "abox_abs.pre_refine_rl"
      (fun _ => ABoxAbstraction.preRefineRL closure.ontology closure.rules maxRounds part0)
      (fun p => [("summary_inds", .nat p.summaryInds.length)])
    go maxRounds partPre
where
  go : Nat → ABoxAbstraction.SummaryPartition →
      Option (ABoxAbstraction.SummaryPartition × Ontology × List EntityDecl × Option IRI ×
        Classification.ClassHierarchy × Classification.RealizationResult)
    | 0, _ => none
    | n + 1, part =>
      if part.summaryInds.length * 2 > part.namedInds.length then none
      else if !ABoxAbstraction.checkSummaryValid part.apply closure.ontology closure.rules then none
      else
        let oS := ABoxAbstraction.abstractOntologyDedup part.apply closure.ontology
        let declsS := ABoxAbstraction.abstractDeclarations part closure.declarations
        let closureS : ResolvedOFNClosure :=
          { closure with ontology := oS, declarations := declsS }
        match lowerClosureForServices closureS swrlProfile with
        | .error _ => none
        | .ok (ontS, _, guardClsS?, _) =>
          match Observability.timed "abox_abs.summary_classify"
              (fun _ => Classifiers.classifyOntologyFastWithModelRuntime ontS declsS numWorkers
                none guardClsS? (strategy := strategy) (outputClasses? := some namedClasses))
              (fun h => [("summary_inds", .nat part.summaryInds.length),
                         ("consistent", .bool (h.map (·.consistent) |>.getD false))]) with
          | none => none
          | some hierS =>
            if !hierS.consistent then
              match Observability.timed "abox_abs.refine"
                  (fun _ => ABoxAbstraction.refineSummary closure.ontology closure.rules part)
                  (fun r => [("refined", .bool (match r with | .refined _ => true | _ => false))]) with
              | .refined part' => go n part'
              | .genuineInconsistent | .exhausted => none
            else
              match Observability.timed "abox_abs.summary_realize"
                  (fun _ => Classifiers.realizeFromHierarchyWithModelRuntime ontS declsS hierS
                    numWorkers none guardClsS? none)
                  (fun r => [("answered", .bool r.isSome)]) with
              | none => none
              | some realS =>
                if realS.consistent then some (part, ontS, declsS, guardClsS?, hierS, realS)
                else none

private def realizeSWRLWithAbstraction (closure : ResolvedOFNClosure)
    (ont : Ontology) (guardCls? : Option IRI) (swrlProfile : SWRLProfile)
    (numWorkers : Nat := 8) (strategy : Strategy := {}) :
    Option Classification.RealizationResult := do
  let namedClasses := Classifiers.collectOutputClasses ont closure.declarations guardCls?
  let (part, ontS, declsS, guardClsS?, hierS, realS) ←
    refineAndSolveSWRLSummary closure swrlProfile namedClasses numWorkers strategy
  let tbox := ABoxAbstraction.tboxOf closure.ontology
  let tboxHier ← Observability.timed "abox_abs.tbox_classify"
    (fun _ => Classifiers.classifyOntologyFastWithModelRuntime tbox closure.declarations numWorkers
      none guardCls? (strategy := strategy) (outputClasses? := some namedClasses))
    (fun r => [("answered", .bool r.isSome)])
  let idx := ModuleExtraction.LocalityIndex.build ont
  let exactHier ← ABoxAbstraction.classifyFromSummary ont namedClasses hierS tboxHier idx numWorkers
  let realSClasses : Std.HashSet IRI :=
    (Classifiers.collectOutputClasses ontS declsS guardClsS?).foldl (fun s c => s.insert c) {}
  ABoxAbstraction.realizeFromSummary ont closure.declarations part exactHier realS realSClasses
    numWorkers guardCls? (some idx)

private def materializeSWRLWithAbstraction (closure : ResolvedOFNClosure)
    (ont : Ontology) (guardCls? : Option IRI) (swrlProfile : SWRLProfile)
    (opts : Materialize.MaterializeOptions) (numWorkers : Nat := 8) (strategy : Strategy := {}) :
    Option Materialize.MaterializeResult := do
  let namedClasses := Classifiers.collectOutputClasses ont closure.declarations guardCls?
  let (part, ontS, declsS, guardClsS?, hierS, realS) ←
    refineAndSolveSWRLSummary closure swrlProfile namedClasses numWorkers strategy
  let tbox := ABoxAbstraction.tboxOf closure.ontology
  let tboxHier ← Observability.timed "abox_abs.tbox_classify"
    (fun _ => Classifiers.classifyOntologyFastWithModelRuntime tbox closure.declarations numWorkers
      none guardCls? (strategy := strategy) (outputClasses? := some namedClasses))
    (fun r => [("answered", .bool r.isSome)])
  let idx := ModuleExtraction.LocalityIndex.build ont
  let exactHier ← ABoxAbstraction.classifyFromSummary ont namedClasses hierS tboxHier idx numWorkers
  let realSClasses : Std.HashSet IRI :=
    (Classifiers.collectOutputClasses ontS declsS guardClsS?).foldl (fun s c => s.insert c) {}
  let inds := Classification.collectNamedIndividuals ont closure.declarations
  let egoIdx? : Option Classifiers.ABoxEgoIndex :=
    if inds.length ≥ 32 then some (Classifiers.ABoxEgoIndex.build ont) else none
  let exactReal ← ABoxAbstraction.realizeFromSummary ont closure.declarations part exactHier realS
    realSClasses numWorkers guardCls? (some idx) egoIdx?
  let needExtra := opts.includeSubObjectProperties || opts.includeObjectPropertyAssertions ||
    opts.includeSameIndividuals || opts.includeDataPropertyAssertions
  let summaryAxs? ← if !needExtra then some none else
    let propsS := if opts.includeSubObjectProperties || opts.includeObjectPropertyAssertions then
      Materialize.collectNamedObjectProperties ontS declsS else []
    let vmS? := Classifiers.proposeVerifiedModel ontS
    (Observability.timed "abox_abs.summary_extra"
      (fun _ => Materialize.materializeExtraRuntime ontS declsS propsS realS.individuals hierS opts vmS? numWorkers)
      (fun r => [("answered", .bool r.isSome)])).map fun extraS => some (extraS ++ ontS)
  ABoxAbstraction.materializeFromSummary ont closure.declarations part exactHier exactReal summaryAxs?
    opts numWorkers (some idx) egoIdx?

/-- Certified ABox realization CLI handler (`sabrina-realize-v1`). -/
def runRealize (j : Json) (cliStrict : Bool := false)
    (extraLib : List (IRI × String) := []) (cliSWRL : SWRLProfile := .dlSafe) : UInt32 × Json := Id.run do
  let (id, docText, lib, strict) ← match parseServiceRequest j cliStrict extraLib with
    | .ok r => pure r
    | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err)])
  let (dl?, swrl?) ← match requestProfiles j with
    | .ok r => pure r
    | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err)])
  let strict := strict || dl?.any DLProfile.isStrict
  let swrlProfile := swrl?.getD cliSWRL
  let scope := Json.mkObj ([("semantics", toJson "owl2-realize-v1"), ("id", toJson id)] ++
    profileScopeFields strict swrlProfile)
  let closure ← match RDF.StreamingXML.resolveImportClosureAutoFast docText lib strict with
    | .ok r => pure r
    | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson s!"parse/import error: {err}"), ("scope", scope)])
  -- SQWRL queries are not axioms: drop them and report the count in every later response.
  let (closure, nSQWRL) := dropSQWRLQueries closure
  let (closure, profileFields) ← match prepareSWRLProfile swrlProfile closure 8 with
    | .ok r => pure r
    | .error err => return (2, responseSQWRL nSQWRL "UNSUPPORTED" false [("reason", toJson err), ("scope", scope)])
  let profileFields := withWiderRealSemantics profileFields closure
  let response := fun verdict verified fields => responseSQWRL nSQWRL verdict verified (fields ++ profileFields)
  if strict then
    if let some err := Observability.timed "strict_typing"
        (fun _ => StrictTyping.diagnoseStrictTypedOWL2DLWithRules closure.declarations closure.annotationAxioms closure.ontology closure.rules)
        (fun r => [("ok", .bool r.isNone)]) then
      return (2, response "UNSUPPORTED" false [
        ("strict_owl2dl", toJson true), ("owl2dl_valid", toJson false),
        ("reason", toJson err), ("scope", scope)])
  if !closure.rules.isEmpty then
    if let some err := SWRL.diagnoseDLSafeRules closure.rules then
      return (2, response "UNSUPPORTED" false [("reason", toJson err), ("scope", scope)])
    if Classifiers.isOntologyInconsistentBySat closure.ontology then
      let real : Classification.RealizationResult := {
        consistent := false
        individuals := []
        entries := []
      }
      let base := [("realization", encodeRealization real), ("scope", scope)]
      let baseWithSWRL := ("swrl_rules", toJson closure.rules.length) :: base
      let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: baseWithSWRL else baseWithSWRL
      return (0, response "INCONSISTENT_ONTOLOGY" true fields)
  let (ont, _, guardCls?, bounded) ← match lowerClosureForServices closure swrlProfile with
    | .ok r => pure r
    | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err), ("scope", scope)])
  let absReal? :=
    if closure.rules.isEmpty then
      ABoxAbstraction.realizeWithAbstractionRuntime ont closure.declarations 8 guardCls?
    else
      realizeSWRLWithAbstraction closure ont guardCls? swrlProfile 8
  let real? := match absReal? with
    | some r => some r
    | none => Classifiers.realizeOntologyFastRuntime ont closure.declarations (auxiliaryClass? := guardCls?)
  match real? with
  | some real =>
    let ic := if real.consistent then inexactConsistency closure swrlProfile else none
    if consistencyUnproved swrlProfile ic then
      return (2, response "UNKNOWN" false
        [("reason", toJson consistencyUnprovedReason), ("swrl_rules", toJson closure.rules.length),
          ("scope", scope)])
    if ic == some (some false) then
      let real : Classification.RealizationResult := { consistent := false, individuals := [], entries := [] }
      let base := [("realization", encodeRealization real), ("swrl_rules", toJson closure.rules.length),
        ("scope", scope)]
      let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: base else base
      return (0, responseSQWRL nSQWRL "INCONSISTENT_ONTOLOGY" true
        (fields ++ withDataCegarExact profileFields closure))
    let verdict := if real.consistent then "REALIZED" else "INCONSISTENT_ONTOLOGY"
    let base := [("realization", encodeRealization real), ("scope", scope)]
    let baseWithSWRL := if closure.rules.isEmpty then base else ("swrl_rules", toJson closure.rules.length) :: base
    -- Class assertions transfer from the bounded reduction (`lowerBounded_query_entails_iff`).
    let baseWithSWRL := if bounded then ("rule_reduction", toJson "bounded-successor") :: baseWithSWRL else baseWithSWRL
    let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: baseWithSWRL else baseWithSWRL
    return (0, response verdict true fields)
  | none =>
    return (2, response "UNSUPPORTED" false [("reason", toJson "ontology outside exact realization fragment"), ("scope", scope)])

/-- Materialize an OWL 2 document (FSS, RDF/XML, or Turtle) and render the
    inferred ontology in `.ofn`, `.ttl`, or `.owl` (RDF/XML). -/
def runMaterializeDocument (id docText : String) (lib : List (IRI × String))
    (strict : Bool) (fmt : Materialize.OutputFormat)
    (opts : Materialize.MaterializeOptions := {}) (numWorkers : Nat := 8)
    (strategy : Strategy := {}) (swrlProfile : SWRLProfile := .dlSafe) :
    UInt32 × Json × Option String := Id.run do
  let scope := Json.mkObj ([("semantics", toJson "owl2-materialize-v1"), ("id", toJson id)] ++
    profileScopeFields strict swrlProfile)
  let closure ← match Observability.timed "parse"
      (fun _ => RDF.StreamingXML.resolveImportClosureAutoFast docText lib strict true numWorkers)
      (fun r => match r with | .ok c => [("axioms", .nat c.ontology.length)] | .error _ => []) with
    | .ok r => pure r
    | .error err =>
      return (2, response "UNSUPPORTED" false [("reason", toJson s!"parse/import error: {err}"), ("scope", scope)], none)
  -- SQWRL queries are not axioms: drop them and report the count in every later response.
  let (closure, nSQWRL) := dropSQWRLQueries closure
  let (closure, profileFields) ← match prepareSWRLProfile swrlProfile closure numWorkers with
    | .ok r => pure r
    | .error err => return (2, responseSQWRL nSQWRL "UNSUPPORTED" false [("reason", toJson err), ("scope", scope)], none)
  let profileFields := withWiderRealSemantics profileFields closure
  let response := fun verdict verified fields => responseSQWRL nSQWRL verdict verified (fields ++ profileFields)
  if strict then
    if let some err := Observability.timed "strict_typing"
        (fun _ => StrictTyping.diagnoseStrictTypedOWL2DLWithRules closure.declarations closure.annotationAxioms closure.ontology closure.rules)
        (fun r => [("ok", .bool r.isNone)]) then
      return (2, response "UNSUPPORTED" false [
        ("strict_owl2dl", toJson true), ("owl2dl_valid", toJson false),
        ("reason", toJson err), ("scope", scope)], none)
  if !closure.rules.isEmpty then
    if let some err := SWRL.diagnoseDLSafeRules closure.rules then
      return (2, response "UNSUPPORTED" false [("reason", toJson err), ("scope", scope)], none)
    if Classifiers.isOntologyInconsistentBySat closure.ontology then
      let base := [("consistent", toJson false), ("swrl_rules", toJson closure.rules.length), ("scope", scope)]
      let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: base else base
      return (1, response "INCONSISTENT_ONTOLOGY" true fields, none)
  -- DL-safe rules: the proved pipeline over the guarded lowering
  -- (`Materialize.materializeDLSafeSWRL_sound_complete`); the route below when it declines.
  if !closure.rules.isEmpty && swrlProfile == .dlSafe then
    if let some res := Observability.timed "materialize.swrl_proved"
        (fun _ => Materialize.materializeDLSafeSWRLPipeline closure.ontology closure.declarations
          closure.rules opts numWorkers strategy)
        (fun r => [("answered", .bool r.isSome)]) then
      if !res.consistent then
        let base := [("consistent", toJson false), ("swrl_rules", toJson closure.rules.length),
          ("scope", scope)]
        let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: base else base
        return (1, response "INCONSISTENT_ONTOLOGY" true fields, none)
      let finalOnt := if opts.includeAsserted then closure.ontology ++ res.inferredAxioms else res.inferredAxioms
      let finalRules := if opts.includeAsserted then closure.rules else []
      let rendered? := Observability.timed "render" (fun _ => Materialize.renderMaterialized fmt
        closure.declarations closure.annotationAxioms finalOnt closure.prefixes
        closure.ontologyIRI closure.versionIRI finalRules)
        (fun t => [("bytes", .nat (match t with | .ok r => r.utf8ByteSize | .error _ => 0))])
      -- RDF/XML cannot express some IRIs and literals (`Serialize.rdfxmlUnwritable`).
      let rendered ← match rendered? with
        | .ok r => pure r
        | .error e => return (2, response "UNSUPPORTED" false [("reason", toJson e), ("scope", scope)], none)
      let base := [
        ("consistent", toJson true),
        ("output_format", toJson fmt.name),
        ("asserted_axioms", toJson closure.ontology.length),
        ("inferred_axioms", toJson res.inferredAxioms.length),
        ("total_axioms", toJson finalOnt.length),
        ("assertions_complete", toJson res.assertionsComplete),
        -- `Materialize.materializeDLSafeSWRL_sound_complete` (`SWRLCoreComplete`).
        ("core_complete", toJson true),
        ("swrl_rules", toJson closure.rules.length),
        ("scope", scope)]
      let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: base else base
      return (0, withStrategy strategy (response "MATERIALIZED" true fields), some rendered)
    -- Any concrete grounding: the certified CEGAR materialization
    -- (`MaterializeCertify.materializeCertified_sound_complete`).
    if let some res := Observability.timed "materialize.swrl_certified"
        (fun _ => MaterializeCertify.materializeCertified closure.ontology closure.declarations
          closure.rules opts numWorkers strategy)
        (fun r => [("answered", .bool r.isSome)]) then
      let finalOnt := if opts.includeAsserted then closure.ontology ++ res.inferredAxioms else res.inferredAxioms
      let finalRules := if opts.includeAsserted then closure.rules else []
      let rendered? := Observability.timed "render" (fun _ => Materialize.renderMaterialized fmt
        closure.declarations closure.annotationAxioms finalOnt closure.prefixes
        closure.ontologyIRI closure.versionIRI finalRules)
        (fun t => [("bytes", .nat (match t with | .ok r => r.utf8ByteSize | .error _ => 0))])
      -- RDF/XML cannot express some IRIs and literals (`Serialize.rdfxmlUnwritable`).
      let rendered ← match rendered? with
        | .ok r => pure r
        | .error e => return (2, response "UNSUPPORTED" false [("reason", toJson e), ("scope", scope)], none)
      let base := [
        ("consistent", toJson true),
        ("output_format", toJson fmt.name),
        ("asserted_axioms", toJson closure.ontology.length),
        ("inferred_axioms", toJson res.inferredAxioms.length),
        ("total_axioms", toJson finalOnt.length),
        ("assertions_complete", toJson false),
        ("core_complete", toJson true),
        ("rule_reduction", toJson "certified-cegar"),
        ("swrl_rules", toJson closure.rules.length),
        ("scope", scope)]
      let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: base else base
      return (0, withStrategy strategy (response "MATERIALIZED" true fields), some rendered)
  let (ont, _, guardCls?, bounded) ← match lowerClosureForServices closure swrlProfile with
    | .ok r => pure r
    | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err), ("scope", scope)], none)
  let absMat? :=
    if closure.rules.isEmpty then
      Observability.timed "materialize.abox_abs"
        (fun _ => ABoxAbstraction.materializeWithAbstractionRuntime ont closure.declarations opts
          numWorkers guardCls? strategy)
        (fun r => [("answered", .bool r.isSome)])
    else
      Observability.timed "materialize.abox_abs_swrl"
        (fun _ => materializeSWRLWithAbstraction closure ont guardCls? swrlProfile opts numWorkers strategy)
        (fun r => [("answered", .bool r.isSome)])
  let coupledRes? := if absMat?.isNone && guardCls?.isNone && strategy.useCoupled && closure.ontology.realFreeUnfolded then
      Observability.timed "materialize.coupled"
        (fun _ => (CoupledMaterialize.coupledMaterializeWith ont closure.declarations opts numWorkers strategy.coupled).map (·.2))
        (fun r => [("answered", .bool r.isSome)])
    else none
  let res? := match absMat? with
    | some r => some r
    | none => match coupledRes? with
      | some r => some r
      | none => Observability.timed "materialize.runtime"
          (fun _ => Materialize.materializeOntologyRuntime ont closure.declarations opts numWorkers
            (auxiliaryClass? := guardCls?)
            -- The coupled engine already ran above when `coupledRes?` was tried; don't repeat it.
            (strategy := if guardCls?.isNone && strategy.useCoupled then
              { strategy with useCoupled := false } else strategy))
          (fun r => [("answered", .bool r.isSome)])
  match res? with
  | none =>
    return (2, response "UNSUPPORTED" false [
      ("reason", toJson "ontology outside exact materialization fragment"), ("scope", scope)], none)
  | some res =>
    if !res.consistent then
      let base := [("consistent", toJson false), ("scope", scope)]
      let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: base else base
      return (1, response "INCONSISTENT_ONTOLOGY" true fields, none)
    let ic := inexactConsistency closure swrlProfile
    if consistencyUnproved swrlProfile ic then
      return (2, response "UNKNOWN" false
        [("reason", toJson consistencyUnprovedReason), ("swrl_rules", toJson closure.rules.length),
          ("scope", scope)], none)
    if ic == some (some false) then
      let base := [("consistent", toJson false), ("swrl_rules", toJson closure.rules.length),
        ("scope", scope)]
      let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: base else base
      return (1, responseSQWRL nSQWRL "INCONSISTENT_ONTOLOGY" true
        (fields ++ withDataCegarExact profileFields closure), none)
    -- Sub-data-property axioms come from one pass over the lowered ontology, whatever engine
    -- answered above (`materializeSubDataProps_sound`, `materializeSubDataProps_complete`);
    -- a pair a module check leaves open goes to the rule-aware decision.
    let subData ← if !opts.includeSubDataProperties then pure [] else
      match Observability.timed "materialize.sub_data_properties"
          (fun _ =>
            let tctx? := if (Materialize.namedDataProperties ont closure.declarations).length < 2 then none
              else (Normalize.normalizeWithDefs ont).bind fun (_, p) => Classifiers.buildTBoxFastCtx ont p
            Materialize.materializeSubDataProps ont closure.declarations numWorkers tctx?)
          (fun r => [("answered", .bool r.isSome)]) with
      | some sd => pure sd
      | none =>
        -- Rule-free: every pair by a verified decision (`Materialize.subDataFallback_spec`).
        if closure.rules.isEmpty then
          match Materialize.subDataFallback ont closure.declarations numWorkers strategy with
          | some sd => pure sd
          | none => return (2, response "UNSUPPORTED" false
              [("reason", toJson "sub-data-property pair without a verified decision"), ("scope", scope)], none)
        else
          let props := Materialize.namedDataProperties ont closure.declarations
          let cands := props.flatMap fun r => (props.filter (· != r)).map fun s => Axiom.subDataProperty r s
          match cands.filterM (fun ax =>
              (entailsResolvedWithRules closure ax numWorkers strategy swrlProfile).map
                (fun (v, _) => v == .entailed)) with
          | .ok sd => pure sd
          | .error err =>
            return (2, response "UNSUPPORTED" false [("reason", toJson err), ("scope", scope)], none)
    let keepGuard : Axiom → Bool := fun ax =>
      match guardCls? with | some g => !SWRL.axiomHasClass g ax | none => true
    let freshInferred := Materialize.filterFreshInferred closure.ontology (res.inferredAxioms ++ subData) keepGuard
    -- From the bounded reduction, data-free facts transfer (`lowerBounded_query_entails_iff`);
    -- every other inferred axiom is kept only if rule-aware entailment confirms it.
    let freshInferred ← if !bounded then pure freshInferred else
      match freshInferred.filterM (fun ax =>
          if boundedTransfers ax then pure true
          else (entailsResolvedWithRules closure ax numWorkers strategy swrlProfile).map
            (fun (v, _) => v == .entailed)) with
      | .ok r => pure r
      | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err), ("scope", scope)], none)
    -- Like `SubClassOf`, only direct sub-properties unless the full closure is asked for; the
    -- asserted and written axioms entail the rest (`Materialize.selectSubProperties_entails`).
    let freshInferred := Materialize.selectSubProperties opts closure.ontology freshInferred
    let finalOnt := if opts.includeAsserted then closure.ontology ++ freshInferred else freshInferred
    let finalRules := if opts.includeAsserted then closure.rules else []
    let rendered? := Observability.timed "render" (fun _ => Materialize.renderMaterialized fmt closure.declarations
      closure.annotationAxioms finalOnt closure.prefixes
      closure.ontologyIRI closure.versionIRI finalRules)
      (fun t => [("bytes", .nat (match t with | .ok r => r.utf8ByteSize | .error _ => 0))])
    -- RDF/XML cannot express some IRIs and literals (`Serialize.rdfxmlUnwritable`).
    let rendered ← match rendered? with
      | .ok r => pure r
      | .error e => return (2, response "UNSUPPORTED" false [("reason", toJson e), ("scope", scope)], none)
    let base := [
      ("consistent", toJson true),
      ("output_format", toJson fmt.name),
      ("asserted_axioms", toJson closure.ontology.length),
      ("inferred_axioms", toJson freshInferred.length),
      ("total_axioms", toJson finalOnt.length),
      -- Proved complete property assertions (`CoupledMaterialize.coupledMatChecked_complete`).
      -- With rules this route has no completeness theorem: the engines ran on the lowering.
      ("assertions_complete", toJson (res.assertionsComplete && closure.rules.isEmpty)),
      -- Without rules: `Materialize.materializeRuleFreePipeline_sound_complete`. With rules the
      -- proved pipeline declined (or the profile has none), so completeness is unproved.
      ("core_complete", toJson closure.rules.isEmpty),
      ("scope", scope)]
    let base := if closure.rules.isEmpty then base else
      let why := if swrlProfile == .dlSafe then
          Materialize.swrlPipelineDeclineReason closure.ontology closure.declarations closure.rules
        else s!"the {swrlProfile.name} rule profile has no completeness proof"
      ("completeness_unproved", toJson why) :: base
    let baseWithSWRL := if closure.rules.isEmpty then base else ("swrl_rules", toJson closure.rules.length) :: base
    let baseWithSWRL := if bounded then ("rule_reduction", toJson "bounded-successor") :: baseWithSWRL else baseWithSWRL
    let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: baseWithSWRL else baseWithSWRL
    return (0, withStrategy strategy (response "MATERIALIZED" true fields), some rendered)

private def isMaterializeOptionsObj (j : Json) : Bool :=
  match j.getObj? with
  | .ok obj =>
    isOptionsObj j || obj.contains "format" || obj.contains "include_asserted" ||
    obj.contains "all_subclasses" || obj.contains "all_types" || obj.contains "all_inferred" ||
    obj.contains "include_sub_object_properties" || obj.contains "all_sub_object_properties" ||
    obj.contains "include_sub_data_properties" || obj.contains "all_sub_data_properties" ||
    obj.contains "include_object_property_assertions" ||
    obj.contains "include_data_property_assertions" || obj.contains "include_same_individuals"
  | .error _ => false

private def parseMaterializeOptsObj (j : Json) (cliStrict : Bool) :
    Except String (Materialize.OutputFormat × Materialize.MaterializeOptions × Bool) := do
  let obj ← j.getObj?
  let mut fmt : Materialize.OutputFormat := .ofn
  let mut opts : Materialize.MaterializeOptions := {}
  let mut strict := cliStrict
  if let some v := obj.get? "strict_owl2dl" then
    strict := strict || (← v.getBool?)
  if let some v := obj.get? "format" then
    let s ← v.getStr?
    match Materialize.OutputFormat.ofString? s with
    | some f => fmt := f
    | none => throw s!"unsupported output format '{s}' (expected ofn, ttl, or rdfxml)"
  if let some v := obj.get? "include_asserted" then
    opts := { opts with includeAsserted := ← v.getBool? }
  if let some v := obj.get? "all_inferred" then
    if ← v.getBool? then
      opts := { opts with includeAllSubClass := true, includeAllTypes := true,
                          includeAllSubObjectProperties := true,
                          includeAllSubDataProperties := true }
  if let some v := obj.get? "all_subclasses" then
    opts := { opts with includeAllSubClass := ← v.getBool? }
  if let some v := obj.get? "all_types" then
    opts := { opts with includeAllTypes := ← v.getBool? }
  if let some v := obj.get? "all_sub_object_properties" then
    opts := { opts with includeAllSubObjectProperties := ← v.getBool? }
  if let some v := obj.get? "include_sub_object_properties" then
    opts := { opts with includeSubObjectProperties := ← v.getBool? }
  if let some v := obj.get? "all_sub_data_properties" then
    opts := { opts with includeAllSubDataProperties := ← v.getBool? }
  if let some v := obj.get? "include_sub_data_properties" then
    opts := { opts with includeSubDataProperties := ← v.getBool? }
  if let some v := obj.get? "include_object_property_assertions" then
    opts := { opts with includeObjectPropertyAssertions := ← v.getBool? }
  if let some v := obj.get? "include_data_property_assertions" then
    opts := { opts with includeDataPropertyAssertions := ← v.getBool? }
  if let some v := obj.get? "include_same_individuals" then
    opts := { opts with includeSameIndividuals := ← v.getBool? }
  return (fmt, opts, strict)

/-- Certified OWL 2 materialization CLI handler (`sabrina-materialize-v1`). -/
def runMaterialize (j : Json) (cliStrict : Bool := false)
    (extraLib : List (IRI × String) := []) (cliSWRL : SWRLProfile := .dlSafe) : UInt32 × Json := Id.run do
  let (dl?, swrl?) ← match requestProfiles j with
    | .ok r => pure r
    | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err)])
  let cliStrict := cliStrict || dl?.any DLProfile.isStrict
  let swrlProfile := swrl?.getD cliSWRL
  let .ok fields := j.getArr? | return (2, response "UNSUPPORTED" false
    [("reason", toJson "expected [\"sabrina-materialize-v1\", id, ontologyText, (optional importsObj), (optional optionsObj)]")])
  let parsed : Except String (String × String × List (IRI × String) × Materialize.OutputFormat × Materialize.MaterializeOptions × Bool) :=
    match fields.toList with
    | [.str _, .str id, .str docText] => .ok (id, docText, extraLib, .ofn, {}, cliStrict)
    | [.str _, .str id, .str docText, obj@(.obj _)] =>
      if isMaterializeOptionsObj obj then
        match parseMaterializeOptsObj obj cliStrict with
        | .ok (fmt, opts, strict) => .ok (id, docText, extraLib, fmt, opts, strict)
        | .error e => .error e
      else
        match parseImportsObj obj with
        | .ok lib => .ok (id, docText, lib ++ extraLib, .ofn, {}, cliStrict)
        | .error e => .error e
    | [.str _, .str id, .str docText, impJson@(.obj _), optJson@(.obj _)] =>
      match parseImportsObj impJson, parseMaterializeOptsObj optJson cliStrict with
      | .ok lib, .ok (fmt, opts, strict) => .ok (id, docText, lib ++ extraLib, fmt, opts, strict)
      | .error e, _ => .error e
      | _, .error e => .error e
    | _ => .error "expected [\"sabrina-materialize-v1\", id, ontologyText, (optional importsObj), (optional optionsObj)]"
  match parsed with
  | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err)])
  | .ok (id, docText, lib, fmt, opts, strict) =>
    let strategy ← match requestStrategy j with
      | .ok s => pure s
      | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err)])
    let (code, metaJson, rendered?) := runMaterializeDocument id docText lib strict fmt opts 8 strategy swrlProfile
    match rendered?, metaJson.getObj? with
    | some txt, .ok obj =>
      return (code, Json.mkObj (("output", toJson txt) :: obj.toList))
    | _, _ => return (code, metaJson)

private def encodeJustifications (justs : List Ontology)
    (prov : List (Axiom × SWRL.SWRLRule) := []) (guardCls? : Option IRI := none) : Json :=
  if prov.isEmpty then
    toJson (justs.map fun J => toJson (J.map renderAxiom))
  else
    toJson (justs.map fun J => toJson (renderJustificationWithRules prov guardCls? J))

/-- Explain inconsistency (`queryText? = none`) or entailment (`queryText? = some q`)
    with kernel-verified minimal justifications (Horridge–Kalyanpur–Parsia + Reiter HST). -/
def runExplainDocument (id docText : String) (queryText? : Option String)
    (lib : List (IRI × String)) (strict : Bool) (maxJusts : Nat := 5)
    (swrlProfile : SWRLProfile := .dlSafe) : UInt32 × Json := Id.run do
  let baseScope := [("semantics", toJson "owl2-explain-v1"), ("id", toJson id)] ++
    profileScopeFields strict swrlProfile
  let scope := Json.mkObj baseScope
  let closure ← match RDF.StreamingXML.resolveImportClosureAutoFast docText lib strict with
    | .ok r => pure r
    | .error err =>
      return (2, response "UNSUPPORTED" false [("reason", toJson s!"parse/import error: {err}"), ("scope", scope)])
  -- SQWRL queries are not axioms: drop them and report the count in every later response.
  let (closure, nSQWRL) := dropSQWRLQueries closure
  let (closure, profileFields) ← match prepareSWRLProfile swrlProfile closure 8 with
    | .ok r => pure r
    | .error err => return (2, responseSQWRL nSQWRL "UNSUPPORTED" false [("reason", toJson err), ("scope", scope)])
  let profileFields := withExactRealSemantics profileFields closure
  let response := fun verdict verified fields => responseSQWRL nSQWRL verdict verified (fields ++ profileFields)
  -- After the bounded reduction, justifications are searched over the original axioms and
  -- rules against complete rule-aware decisions (`shrinkJustification`).
  let shrunk := fun (seed : List Axiom) (holds : ResolvedOFNClosure → Except String Bool) =>
    (shrinkJustification closure seed holds).map fun (axs, rs) =>
      toJson [toJson (axs.map renderAxiom ++ rs.map renderSWRLRule)]
  let seedOf := fun (justs : List Ontology) =>
    (justs.head?.getD []).filter fun ax => closure.ontology.contains ax
  match queryText? with
  | none =>
    if strict then
      if let some err := Observability.timed "strict_typing"
          (fun _ => StrictTyping.diagnoseStrictTypedOWL2DLWithRules closure.declarations closure.annotationAxioms closure.ontology closure.rules)
          (fun r => [("ok", .bool r.isNone)]) then
        return (2, response "UNSUPPORTED" false [
          ("strict_owl2dl", toJson true), ("owl2dl_valid", toJson false),
          ("reason", toJson err), ("scope", scope)])
    let (ont, prov, guardCls?, bounded) ← match lowerClosureForServices closure swrlProfile with
      | .ok r => pure r
      | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err), ("scope", scope)])
    match Justification.explainInconsistencyRuntime ont maxJusts with
    | none =>
      return (2, response "UNSUPPORTED" false [("reason", toJson "ontology outside exact justification fragment"), ("scope", scope)])
    | some res =>
      -- The lowering found no inconsistency, but the exact check does: shrink against it.
      let ic := if res.inconsistent then none else inexactConsistency closure swrlProfile
      if consistencyUnproved swrlProfile ic then
        return (2, response "UNKNOWN" false
          [("reason", toJson consistencyUnprovedReason), ("swrl_rules", toJson closure.rules.length),
            ("scope", scope)])
      if ic == some (some false) then
        let refuted := fun (c : ResolvedOFNClosure) =>
          match SWRL.decideWithSWRLDataCegar? c.ontology
              (SWRL.collectNamedIndividuals c.ontology c.rules (declaredNamedInds c.declarations))
              c.rules with
          | .ok (some false, _) => Except.ok true
          | .ok _ => .ok false
          | .error e => .error e
        match shrunk closure.ontology refuted with
        | .ok j =>
          let base := [("kind", toJson "inconsistency"), ("inconsistent", toJson true),
            ("justification_count", toJson 1), ("justifications", j),
            ("swrl_rules", toJson closure.rules.length), ("scope", scope)]
          let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: base else base
          return (0, responseSQWRL nSQWRL "EXPLAINED" true
            (fields ++ withDataCegarExact profileFields closure))
        | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err), ("scope", scope)])
      let verdict := if res.inconsistent then "EXPLAINED" else "SATISFIABLE"
      let (count, justs) ← if !(bounded && res.inconsistent) then
          pure (res.justifications.length, encodeJustifications res.justifications prov guardCls?)
        else
          match shrunk (seedOf res.justifications) (fun c =>
              (decideResolvedWithRules c 8 {} swrlProfile).map fun (sat, _) => !sat) with
          | .ok j => pure (1, j)
          | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err), ("scope", scope)])
      let base := [
        ("kind", toJson "inconsistency"),
        ("inconsistent", toJson res.inconsistent),
        ("justification_count", toJson count),
        ("justifications", justs),
        ("scope", scope)]
      let base := if bounded then ("rule_reduction", toJson "bounded-successor") :: base else base
      let baseWithSWRL := if closure.rules.isEmpty then base else ("swrl_rules", toJson closure.rules.length) :: base
      let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: baseWithSWRL else baseWithSWRL
      return (0, response verdict true fields)
  | some qText =>
    let qAx ← match parseQueryAxiom closure.prefixes qText with
      | .ok a => pure a
      | .error err =>
        return (2, response "UNSUPPORTED" false [("reason", toJson s!"OFN query parse error: {err}"), ("query", toJson qText), ("scope", scope)])
    let profileFields := withExactRealSemantics (withQueryRealSemantics profileFields closure qAx) closure
    let response := fun verdict verified fields => responseSQWRL nSQWRL verdict verified (fields ++ profileFields)
    if strict then
      if let some err := Observability.timed "strict_typing"
          (fun _ => StrictTyping.diagnoseStrictTypedOWL2DLQuery closure.declarations closure.annotationAxioms closure.ontology qAx <|>
            StrictTyping.diagnoseRuleTyping closure.declarations closure.annotationAxioms closure.ontology closure.rules)
          (fun r => [("ok", .bool r.isNone)]) then
        return (2, response "UNSUPPORTED" false [
          ("strict_owl2dl", toJson true), ("owl2dl_valid", toJson false),
          ("reason", toJson err), ("query", toJson qText), ("scope", scope)])
    let (ont, prov, guardCls?, bounded) ← match lowerClosureForServices closure swrlProfile
        (SWRL.axiomNamedInds qAx) (StrictTyping.axiomClasses qAx) with
      | .ok r => pure r
      | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err), ("query", toJson qText), ("scope", scope)])
    match Justification.explainEntailmentRuntime ont qAx maxJusts with
    | none =>
      return (2, response "UNSUPPORTED" false [("reason", toJson "query/ontology outside exact justification fragment"), ("query", toJson qText), ("scope", scope)])
    | some res =>
      let entailsQ := fun (c : ResolvedOFNClosure) =>
        (entailsResolvedWithRules c qAx 8 {} swrlProfile).map fun (v, _) => v == .entailed
      -- After the bounded reduction, the verdict is the rule-aware one.
      let entailed ← if !bounded then pure res.entailed else
        match entailsQ closure with
        | .ok e => pure e
        | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err), ("query", toJson qText), ("scope", scope)])
      -- Not entailed by the lowering, with consistency undecided: the ontology may be inconsistent.
      if !entailed && consistencyUnproved swrlProfile (inexactConsistency closure swrlProfile) then
        return (2, response "UNKNOWN" false [("reason", toJson consistencyUnprovedReason),
          ("query", toJson qText), ("scope", scope)])
      let verdict := if entailed then "EXPLAINED" else "NOT_ENTAILED"
      let (count, justs) ← if !bounded then
          pure (res.justifications.length, encodeJustifications res.justifications prov guardCls?)
        else if !entailed then pure (0, toJson ([] : List Json))
        else
          match shrunk (seedOf res.justifications) entailsQ with
          | .ok j => pure (1, j)
          | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err), ("query", toJson qText), ("scope", scope)])
      let base := [
        ("kind", toJson "entailment"),
        ("query", toJson qText),
        ("entailed", toJson entailed),
        ("justification_count", toJson count),
        ("justifications", justs),
        ("scope", scope)]
      let base := if bounded then ("rule_reduction", toJson "bounded-successor") :: base else base
      let baseWithSWRL := if closure.rules.isEmpty then base else ("swrl_rules", toJson closure.rules.length) :: base
      let fields := if strict then ("strict_owl2dl", toJson true) :: ("owl2dl_valid", toJson true) :: baseWithSWRL else baseWithSWRL
      return (0, response verdict true fields)

private def isExplainOptionsObj (j : Json) : Bool :=
  match j.getObj? with
  | .ok obj => isOptionsObj j || obj.contains "max_justifications"
  | .error _ => false

private def parseExplainOptsObj (j : Json) (cliStrict : Bool) : Except String (Nat × Bool) := do
  let obj ← j.getObj?
  let mut maxJ : Nat := 5
  let mut strict := cliStrict
  if let some v := obj.get? "strict_owl2dl" then
    strict := strict || (← v.getBool?)
  if let some v := obj.get? "max_justifications" then
    maxJ ← v.getNat?
  return (maxJ, strict)

/-- Certified minimal justification CLI handler (`sabrina-explain-v1`). -/
def runExplain (j : Json) (cliStrict : Bool := false)
    (extraLib : List (IRI × String) := []) (cliSWRL : SWRLProfile := .dlSafe) : UInt32 × Json := Id.run do
  let (dl?, swrl?) ← match requestProfiles j with
    | .ok r => pure r
    | .error err => return (2, response "UNSUPPORTED" false [("reason", toJson err)])
  let cliStrict := cliStrict || dl?.any DLProfile.isStrict
  let swrlProfile := swrl?.getD cliSWRL
  let .ok fields := j.getArr? | return (2, response "UNSUPPORTED" false
    [("reason", toJson "expected [\"sabrina-explain-v1\", id, ontologyText, (optional queryOfn), (optional importsObj), (optional optionsObj)]")])
  match fields.toList with
  | [.str _, .str id, .str docText] =>
    return runExplainDocument id docText none extraLib cliStrict 5 swrlProfile
  | [.str _, .str id, .str docText, .str qText] =>
    return runExplainDocument id docText (some qText) extraLib cliStrict 5 swrlProfile
  | [.str _, .str id, .str docText, obj@(.obj _)] =>
    if isExplainOptionsObj obj then
      match parseExplainOptsObj obj cliStrict with
      | .ok (maxJ, strict) => return runExplainDocument id docText none extraLib strict maxJ swrlProfile
      | .error e => return (2, response "UNSUPPORTED" false [("reason", toJson e)])
    else
      match parseImportsObj obj with
      | .ok lib => return runExplainDocument id docText none (lib ++ extraLib) cliStrict 5 swrlProfile
      | .error e => return (2, response "UNSUPPORTED" false [("reason", toJson e)])
  | [.str _, .str id, .str docText, impJson@(.obj _), optJson@(.obj _)] =>
    match parseImportsObj impJson, parseExplainOptsObj optJson cliStrict with
    | .ok lib, .ok (maxJ, strict) => return runExplainDocument id docText none (lib ++ extraLib) strict maxJ swrlProfile
    | .error e, _ | _, .error e => return (2, response "UNSUPPORTED" false [("reason", toJson e)])
  | [.str _, .str id, .str docText, .str qText, obj@(.obj _)] =>
    if isExplainOptionsObj obj then
      match parseExplainOptsObj obj cliStrict with
      | .ok (maxJ, strict) => return runExplainDocument id docText (some qText) extraLib strict maxJ swrlProfile
      | .error e => return (2, response "UNSUPPORTED" false [("reason", toJson e)])
    else
      match parseImportsObj obj with
      | .ok lib => return runExplainDocument id docText (some qText) (lib ++ extraLib) cliStrict 5 swrlProfile
      | .error e => return (2, response "UNSUPPORTED" false [("reason", toJson e)])
  | [.str _, .str id, .str docText, .str qText, impJson@(.obj _), optJson@(.obj _)] =>
    match parseImportsObj impJson, parseExplainOptsObj optJson cliStrict with
    | .ok lib, .ok (maxJ, strict) => return runExplainDocument id docText (some qText) (lib ++ extraLib) strict maxJ swrlProfile
    | .error e, _ | _, .error e => return (2, response "UNSUPPORTED" false [("reason", toJson e)])
  | _ => return (2, response "UNSUPPORTED" false
    [("reason", toJson "expected [\"sabrina-explain-v1\", id, ontologyText, (optional queryOfn), (optional importsObj), (optional optionsObj)]")])

end Sabrina.CLI.OFNQuery
