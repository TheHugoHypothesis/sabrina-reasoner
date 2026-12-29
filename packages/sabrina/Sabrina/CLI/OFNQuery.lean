import Sabrina.CLI.Decide
import Sabrina.CLI.Response
import Sabrina.CLI.SQWRL
import Sabrina.CLI.Reading
import Sabrina.CLI.SWRLProfiles
import Sabrina.Frontend.IO.FunctionalSyntax
import Sabrina.Frontend.IO.RDF.StreamingXML
import Sabrina.Procedures.Validation.StrictTypedOWL2DL
import Proofs.CLI.Routes
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQOps.LocalOps
import Proofs.Services.ABox.MaterializeSound
import Sabrina.CLI.Common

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

open Lean Sabrina.OWL2 Sabrina.OWL2.FunctionalSyntax Sabrina.OWL2.Normalize
open Sabrina.OWL2.SROIQD Sabrina.OWL2.Datatypes Sabrina.OWL2.Profile Sabrina.OWL2.EL
open Sabrina.ALC (InclusionVerdict roleClosure)
open Sabrina.CLI.Common (encodeFloatVal encodeValue checkRoleRestrictions)
open Sabrina.OWL2.Classifiers (problemUsesOwlReal)

def requestFormat     := "sabrina-ofn-query-v1"

def classifyFormat    := "sabrina-classify-v1"

def realizeFormat     := "sabrina-realize-v1"

def materializeFormat := "sabrina-materialize-v1"

def explainFormat     := "sabrina-explain-v1"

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

private def elVerdictToResult : ELVerdict → InclusionVerdict × Json
  | .inconsistent pf => (.inconsistent, encodeELProof pf)
  | .entailed pf => (.entailed, encodeELProof pf)
  | .refuted cm pf => (.refuted, Json.mkObj [("counterexample", encodeELModel cm), ("inclusion", encodeELProof pf)])
  | .independent cm inc => (.independent, Json.mkObj [("counterexample", encodeELModel cm), ("inclusion", encodeELModel inc)])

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

/-! ## Replies -/

/-- An answer with the fields printed beside it, or a response without one. -/
inductive Reply (A : Type) where
  | answered (a : A) (fields : List (String × Json))
  | declined (code : UInt32) (verdict : String) (fields : List (String × Json))

private def Reply.unsupported {A : Type} (reason : String) (fields : List (String × Json) := []) :
    Reply A := .declined 2 "UNSUPPORTED" (("reason", toJson reason) :: fields)

private def Reply.unknown {A : Type} (reason : String) (fields : List (String × Json) := []) :
    Reply A := .declined 2 "UNKNOWN" (("reason", toJson reason) :: fields)

private def basisField (basis : String) : String × Json := ("decision_basis", toJson basis)

/-- The reply of an outcome, with the decision basis `basis`. -/
private def Outcome.reply {A : Type} (basis : String) (fields : List (String × Json) := []) :
    Outcome A → Reply A
  | .answered a engine => .answered a (basisField basis ::
      (if engine.isEmpty then [] else [("engine", toJson engine)]) ++ fields)
  | .unknown reason => .unknown reason fields
  | .unsupported reason => .unsupported reason fields

/-- A document as the commands reason over it: SQWRL queries dropped, SWRL profile applied, restrictions that OWL 2 does
    not allow read as unknown datatypes. When the input was a self-contained `.ofn` document and
    none of those rewrites changed it, `textProof` ties the closure back to `docText` via `Reads`. -/
private structure Loaded where
  docText : String
  closure : ResolvedOFNClosure
  textProof : Proved (ReadsText docText closure)
  nSQWRL : Nat
  unread : Unread
  originals : Originals
  profileFields : List (String × Json)

private def loadDoc (strict : Bool) {docText : String} (parsed : Except String (ParsedClosure docText))
    (prof : SWRLProfile) (w : Nat) (context : List (String × Json)) : Except Json Loaded :=
  match parsed with
  | .error err => .error (decline "UNSUPPORTED"
      (("reason", toJson s!"parse/import error: {err}") :: context))
  | .ok pc =>
    let closure0 := pc.closure
    let sq := dropSQWRLQueries closure0
    let closure1 := sq.1
    let n := sq.2
    let tp1 : Proved (ReadsText docText closure1) :=
      if hn : n = 0 then pc.textProof.imp fun h => by
        show ReadsText docText (dropSQWRLQueries closure0).1
        rw [dropSQWRLQueries_eq_of_zero hn]; exact h
      else .no
    let rd := Observability.timed "read_restrictions"
      (fun _ => readDocumentWithOriginals strict closure1)
      (fun r => [("unread", .nat r.2.1.length)])
    let closure2 := rd.1
    let unread := rd.2.1
    let originals := rd.2.2
    let tp2 : Proved (ReadsText docText closure2) :=
      if hu : unread = [] then
        tp1.imp fun h => by
          show ReadsText docText (readDocumentWithOriginals strict closure1).1
          rw [readDocumentWithOriginals_eq_of_empty hu]; exact h
      else .no
    match hprep : prepareSWRLProfile prof closure2 w with
    | .ok (closure3, fields) =>
      let tp3 : Proved (ReadsText docText closure3) :=
        if hno : (!(prof == .swrltab && closure2.rules.any SWRL.SWRLTab.hasMetaBuiltin)) = true then
          tp2.imp fun h => (prepareSWRLProfile_eq hno hprep).symm ▸ h
        else .no
      .ok ⟨docText, closure3, tp3, n, unread, originals, fields⟩
    | .error err => .error (declineSQWRL n "UNSUPPORTED" (("reason", toJson err) :: context))

private def Loaded.answer (d : Loaded) (cl : Claim) (p : Proved cl.Holds)
    (fields : List (String × Json)) (hcl : cl.closure? = some d.closure := by rfl) : Json :=
  let extra := fields ++ d.profileFields ++ unreadFields d.unread
  if d.unread.isEmpty && d.textProof.verified then
    answerSQWRL d.nSQWRL (.ofText d.docText cl)
      ((d.textProof.and p).imp fun ⟨htxt, h⟩ => ⟨⟨d.closure, hcl, htxt⟩, h⟩) extra
  else answerSQWRL d.nSQWRL cl p extra

private def Loaded.decline (d : Loaded) (verdict : String) (fields : List (String × Json)) : Json :=
  declineSQWRL d.nSQWRL verdict (fields ++ d.profileFields ++ unreadFields d.unread)

/-- The reading of a question about the document, whose answer then carries its warnings too. -/
private def Loaded.read (d : Loaded) (strict : Bool) (q : Axiom) : Loaded × Axiom :=
  let (q, bad) := readAxiom strict q
  ({ d with unread := d.unread ++ bad }, q)

/-- The strict profile's refusal of the document, or of the document with the query `q?`. -/
private def strictError? (strict : Bool) (c : ResolvedOFNClosure) (q? : Option Axiom := none) :
    Option String :=
  if !strict then none else
    Observability.timed "strict_typing"
      (fun _ => match q? with
        | none => StrictTyping.diagnoseStrictTypedOWL2DLWithRules c.declarations c.annotationAxioms
            c.ontology c.rules
        | some q => StrictTyping.diagnoseStrictTypedOWL2DLQuery c.declarations c.annotationAxioms
              c.ontology q <|>
            StrictTyping.diagnoseRuleTyping c.declarations c.annotationAxioms c.ontology c.rules)
      (fun r => [("ok", .bool r.isNone)])

private def strictRefusal (err : String) : List (String × Json) :=
  [("strict_owl2dl", toJson true), ("owl2dl_valid", toJson false), ("reason", toJson err)]

private def strictFields (strict : Bool) : List (String × Json) :=
  if strict then [("strict_owl2dl", toJson true), ("owl2dl_valid", toJson true)] else []

private def ruleFields (c : ResolvedOFNClosure) : List (String × Json) :=
  if c.rules.isEmpty then [] else [("swrl_rules", toJson c.rules.length)]

/-- Above this many module axioms, the classification engines go before the bounded search even
    when a dedicated data reduction applies. Both routes return certified answers, so this
    only chooses speed: the bounded search scales poorly, the engines decide large inputs fast. -/
private def enginesFirstAxioms : Nat := 64

/-- What the data of `ps` needs: the name of the dedicated exact reduction, if any, and whether
    it must go before every other engine. -/
private def exactReduction (ps : List Problem) : Option String × Bool :=
  let hasReal := ps.any problemUsesOwlReal
  let builtIn := ps.any fun p =>
    p.allDataProps.any fun dp => dp == topDataProperty || dp == bottomDataProperty
  let basis? :=
    if hasReal then some "real"
    else if ps.any (·.allDataAtoms.any SROIQD.Termination.WiderData.isOrderedExactAtom) then
      some "ordered-data"
    else if ps.any (·.allDataAtoms.any SROIQD.Termination.WiderData.isStringFacetExtraAtom) then
      some "string-facets"
    else if builtIn then some "builtin-data-prop"
    else none
  let admissible := !hasReal || ps.all fun p =>
    p.allDataLiterals.all (fun l => (Datatypes.decodeLiteral l).isSome) &&
    SROIQD.Termination.WiderData.widerAtomsAdmissible (.oneOf p.allDataLiterals :: p.allDataAtoms)
  (basis?, builtIn || !admissible)

private def outsideFragment : String :=
  "ontology contains cyclic datatype definitions or constructors outside the normalized SROIQ(D) fragment"

/-! ## Consistency -/

private def consistencyRuled (c : ResolvedOFNClosure) (opts : QueryOptions) :
    Reply (ConsAnswer c) :=
  let prof := opts.swrlProfile
  -- When the fast check cannot decide, rule-aware classification decides consistency.
  let fallback := fun (why : String) => match consRules c 8 {} prof with
    | .ok (a, engine) =>
      Outcome.reply "rule-aware-classification-v1" [] (settleConsistency prof a engine)
    | .error err => .unsupported err [("first_attempt", toJson s!"fast SWRL check: {why}")]
  -- `bounded-successor` is decided only by its reduction, which runs inside classification.
  if prof == .boundedSuccessor then fallback "not used under bounded-successor" else
  match consUnasserted c prof with
  | some a => .answered a [basisField "sroiqd-swrl-data-cegar-v1"]
  | none => match consFast c with
    | .error err => fallback err
    | .ok none => fallback "undecided within its limits"
    | .ok (some (a, _)) => Outcome.reply "sroiqd-swrl-dl-safe-v1" [] (settleConsistency prof a "")

private def consistencyFree (c : ResolvedOFNClosure) (hr : c.rules = []) (opts : QueryOptions) :
    Reply (ConsAnswer c) := Id.run do
  let allowExact := !opts.hasCustomLimits
  let qp := Observability.timed "consistency.profile"
    (fun _ => ModuleExtraction.profileQueryFast c.ontology none) (fun _ => [])
  let profile := fun (engine : String) => ("profile", encodeProfile qp engine)
  -- The classification engines. Their certificates are sound without simple roles or regular
  -- role hierarchies (`checkModel_sound`, `checkEvidence_sound`, `normalizeWithDefs_sat_iff`), so
  -- the lenient profile also uses them where OWL 2 DL role restrictions are violated.
  let byClassification := fun (_ : Unit) => (consClassify c hr 8 {}).map fun a =>
    Reply.answered a [basisField "classification-consistency-v1", ("engine", toJson "hybrid-fast"),
      profile "classification-pipeline"]
  let byObject := fun (_ : Unit) => (consObject c hr).map fun (basis, a) =>
    Reply.answered a [basisField (basis ++ "-v1"), profile basis]
  -- Fast path: polynomial EL++ consequence-based classifier
  if qp.moduleFragment == .el then
    if let some ⟨elAxs, hn⟩ := Observability.timed "consistency.normalize_el"
        (fun _ => withEq (normalizeEL c.ontology)) (fun r => [("el", .bool r.isSome)]) then
      if let some err := checkELRoleRegularity elAxs then
        if !opts.strictOwl2DL then
          if let some r := byClassification () <|> byObject () then return r
        return .unsupported err [profile "el-polynomial"]
      if let some (a, ev) := Observability.timed "consistency.el" (fun _ => consEL c hr hn)
          (fun r => [("answered", .bool r.isSome)]) then
        let cert := match ev with | .inl m => encodeELModel m | .inr pf => encodeELProof pf
        return .answered a [("certificate", cert), profile "el-polynomial"]
  let tableau := profile "sroiqd-tableau"
  let some ⟨(_, p), hn⟩ := Observability.timed "consistency.normalize"
      (fun _ => withEq (normalizeWithDefs c.ontology)) (fun r => [("ok", .bool r.isSome)])
    | return .unsupported outsideFragment [tableau]
  let limits := opts.limitsForProblem p
  let (reduction?, exactFirst) := exactReduction [p]
  let byReal := fun (_ : Unit) => (consReal c hr).map fun a =>
    let basis := match reduction? with
      | some "real" => "sroiqd-real-reduction"
      | some r => "sroiqd-" ++ r
      | none => "sroiqd-exact-consistency"
    Reply.answered a [basisField (basis ++ "-v1"), profile basis]
  if allowExact && exactFirst then
    if let some r := byReal () then return r
  if let some err := Observability.timed "consistency.role_check" (fun _ => checkRoleRestrictions p)
      (fun r => [("ok", .bool r.isNone)]) then
    if !opts.strictOwl2DL then
      if let some r := byClassification () <|> byObject () then return r
    return .unsupported err [tableau]
  -- Without custom limits, the classification engines (the ones `--classify` uses) decide
  -- consistency; the bounded search below runs only when they cannot or limits were given.
  -- Data features with a dedicated exact reduction keep it first, so its basis is reported.
  let enginesFirst := reduction?.isNone || qp.fullAxiomCount > enginesFirstAxioms
  if allowExact && enginesFirst then
    if let some r := byClassification () then return r
  let (ev?, visits) := Observability.timed "consistency.propose" (fun _ => proposeCheckedWithVisits p limits)
    (fun r => [("visits", .nat r.2), ("answered", .bool r.1.isSome)])
  let some ⟨ev, hev⟩ := ev? | do
    if allowExact then
      if let some r := byReal () then return r
      if !enginesFirst then
        if let some r := byClassification () then return r
    return .unknown "SROIQ(D) search could not certify consistency within interactive limits"
      [("limits", encodeLimits limits), tableau]
  let basisFields := match reduction? with
    | some "real" => [basisField "sroiqd-real-reduction-v1"]
    | some r => [basisField s!"sroiqd-{r}-v1"]
    | none => []
  return .answered ⟨ev.isModel, .yes (consistency_evidence hr hn hev)⟩
    (basisFields ++ [("certificate", encodeEvidence limits ev), ("tableau_visits", toJson visits), tableau])

private def consistencyOn (c : ResolvedOFNClosure) (opts : QueryOptions) : Reply (ConsAnswer c) :=
  if hr : c.rules.isEmpty = true then consistencyFree c (isEmpty_nil hr) opts
  else consistencyRuled c opts

private def requestScope (id : String) (opts : QueryOptions) : String × Json :=
  ("scope", Json.mkObj ([("semantics", toJson "owl2-ofn-sroiqd"), ("id", toJson id)] ++
    profileScopeFields opts.strictOwl2DL opts.swrlProfile))

private def runConsistency (id ofnText : String) (lib : List (IRI × String))
    (opts : QueryOptions) : UInt32 × Json := Id.run do
  if id.isEmpty then return (2, decline "UNSUPPORTED" [("reason", toJson "empty ontology ID")])
  let context := [requestScope id opts]
  let d ← match loadDoc opts.strictOwl2DL (parseClosureWithTextProof ofnText lib opts.strictOwl2DL)
      opts.swrlProfile 8 context with
    | .ok d => pure d
    | .error r => return (2, r)
  if let some err := strictError? opts.strictOwl2DL d.closure then
    return (2, d.decline "UNSUPPORTED" (strictRefusal err ++ context))
  let context := ruleFields d.closure ++ strictFields opts.strictOwl2DL ++ context
  match consistencyOn d.closure opts with
  | .answered ⟨sat, p⟩ fields => return (0, d.answer (.consistency d.closure sat) p (fields ++ context))
  | .declined code v fields => return (code, d.decline v (fields ++ context))

/-! ## Queries -/

private def tryELQuery (elAxs : List ELAxiom) (qAx : Axiom) : Option (InclusionVerdict × Json) :=
  match qAx with
  | .subClassOf (.named a) (.named b) =>
    (decideELSub elAxs a b).map elVerdictToResult
  | .disjointClasses [.named a, .named b] =>
    let aux := s!"{elAuxPrefix}query_disj"
    let axs' := .sub2 a b aux :: .sub1 aux a :: .sub1 aux b :: elAxs
    (decideELSub axs' aux nothing).map elVerdictToResult
  | .equivalentClasses [.named a, .named b] => do
    let (v1, c1) := elVerdictToResult (← decideELSub elAxs a b)
    let (v2, c2) := elVerdictToResult (← decideELSub elAxs b a)
    let v ← match v1, v2 with
      | .inconsistent, _ | _, .inconsistent => some InclusionVerdict.inconsistent
      | .entailed, .entailed => some .entailed
      | .refuted, _ | _, .refuted => some .refuted
      -- Each half can hold alone while both together cannot.
      | _, _ => none
    some (v, Json.mkObj [("forward", c1), ("backward", c2)])
  | _ => none

private def encodeInclusion (limits : Limits) (ev : InclusionEvidence) : Json :=
  Json.mkObj [("counterexample", encodeEvidence limits ev.counterexample),
    ("inclusion", encodeEvidence limits ev.inclusion)]

private def queryFree (c : ResolvedOFNClosure) (hr : c.rules = []) (q : Axiom)
    (opts : QueryOptions) : Reply (QueryAnswer c q) := Id.run do
  let allowExact := !opts.hasCustomLimits
  let qp := ModuleExtraction.profileQueryFast c.ontology (some q)
  let hm := profileQueryFast_module c.ontology q
  let profile := fun (engine : String) => ("profile", encodeProfile qp engine)
  let tableau := profile "sroiqd-tableau"
  -- Primary engine without custom limits; also the lenient profile's engine where OWL 2 DL role
  -- restrictions are violated (its certificates do not need simple roles). It decides on the
  -- ⊥-module, which preserves entailment (`claimWith_module`).
  let byModule := fun (_ : Unit) => (queryModule c hr q qp.extractedModule hm 8 {}).toOption
  let primary := fun (_ : Unit) => (byModule ()).map fun (a, engine) =>
    Reply.answered a [basisField "consistency-reduction-v1", ("engine", toJson engine),
      profile "classification-pipeline"]
  let byObject := fun (_ : Unit) => (queryObject c hr q).map fun (basis, a) =>
    Reply.answered a [basisField (basis ++ "-v1"), profile basis]
  -- Validate global OWL 2 DL structural/role restrictions on the full ontology
  -- (skipped only when full ontology is pure EL++, where regularity is checked directly in O(|RBox|))
  let fullCheck : Option Problem ←
    if qp.fullFragment == .el then
      pure none
    else
      match normalizeWithDefs c.ontology with
      | none => return .unsupported outsideFragment [tableau]
      | some (_, p) =>
        if let some err := checkRoleRestrictions p then
          if !opts.strictOwl2DL then
            if let some r := primary () <|> byObject () then return r
          return .unsupported err [tableau]
        pure (some p)
  -- Fast path: polynomial EL++ consequence-based classifier on the extracted ⊥-local module
  if qp.moduleFragment == .el then
    if let some elAxs := normalizeEL qp.extractedModule then
      if let some err := checkELRoleRegularity elAxs then
        if !opts.strictOwl2DL then
          if let some r := primary () <|> byObject () then return r
        return .unsupported err [profile "el-polynomial"]
      if let some (v, cert) := tryELQuery elAxs q then
        -- The EL certificate is printed; the proof is that of the classification pipeline.
        match byModule () with
        | some (a, engine) =>
          if a.1 == v then return .answered a [("certificate", cert), profile "el-polynomial"]
          return .answered a [basisField "consistency-reduction-v1", ("engine", toJson engine),
            profile "classification-pipeline"]
        | none => return .answered ⟨v, .no⟩ [("certificate", cert), profile "el-polynomial"]
  -- General SROIQ(D) path on the extracted ⊥-local module
  let some ⟨(defs, p), hn⟩ := withEq (normalizeWithDefs qp.extractedModule)
    | return .unsupported outsideFragment [tableau]
  let some ⟨incs, hq⟩ := withEq (queryToInclusions defs q) | do
    if allowExact then
      if let some a := queryExtended c hr q then
        return .answered a [basisField "sroiqd-extended-query-v1", profile "sroiqd-extended-query"]
    return .unsupported "query axiom form is outside the supported exact query language" [tableau]
  -- Wider datatypes, string/URI facets and built-in data properties have a dedicated exact
  -- reduction, tried before the bounded search.
  let (reduction?, exactFirst) := exactReduction ({ p with tbox := incs ++ p.tbox } :: fullCheck.toList)
  let byReal := fun (_ : Unit) => (queryReal c hr q).map fun a =>
    let basis := match reduction? with
      | some r => s!"sroiqd-{r}-query"
      | none => "sroiqd-exact-query"
    Reply.answered a [basisField (basis ++ "-v1"), profile basis]
  if allowExact && exactFirst then
    if let some r := byReal () then return r
  for i in incs do
    if let some err := checkRoleRestrictions (inclusionProblem p i) then
      if !opts.strictOwl2DL then
        if let some r := primary () <|> byObject () then return r
      return .unsupported err [tableau]
  let enginesFirst := reduction?.isNone || qp.moduleAxiomCount > enginesFirstAxioms
  if allowExact && enginesFirst then
    if let some r := primary () then return r
  let limits := opts.limitsForProblem p
  match searchQuery hr hm hn incs hq limits with
  | .found a evidence =>
    let cert := match evidence with
      | [e1, e2] => Json.mkObj [("forward", encodeInclusion limits e1), ("backward", encodeInclusion limits e2)]
      | _ => toJson (evidence.head?.map (encodeInclusion limits))
    let basisFields := match reduction? with
      | some r => [basisField s!"sroiqd-{r}-query-v1"]
      | none => []
    return .answered a (basisFields ++ [("certificate", cert), tableau])
  | .undecided =>
    if allowExact then
      if let some r := byReal () then return r
      if !enginesFirst then
        if let some r := primary () then return r
    return .unknown "SROIQ(D) search could not produce the certificates within interactive limits"
      [("limits", encodeLimits limits), tableau]
  | .rejected =>
    return .declined 1 "REJECTED" [("reason", toJson "SROIQ(D) inclusion evidence failed checking"), tableau]
  | .outside => return .unsupported "unsupported query reduction arity" [tableau]

private def lowerClosureSWRL (c : ResolvedOFNClosure) (extraInds extraForbidden : List IRI) :
    Except String (Ontology × List (Axiom × SWRL.SWRLRule) × Option IRI) := do
  let (guard?, guardAxs, prov) ← SWRL.lowerSWRLRulesGuardedWithProvenance c.ontology
    (ruleInds c extraInds) c.rules extraForbidden
  return (c.ontology ++ guardAxs ++ prov.map Prod.fst, prov, guard?)

private def queryRuled (c : ResolvedOFNClosure) (q : Axiom) (opts : QueryOptions) :
    Reply (QueryAnswer c q) := Id.run do
  let prof := opts.swrlProfile
  if let some err := SWRL.diagnoseDLSafeRules c.rules then return .unsupported err
  let inconsistent := fun (p : Proved (Claim.consistency c false).Holds) (basis : String) =>
    Reply.answered (⟨.inconsistent, p.imp fun h => query_inconsistent (not_satC h)⟩ : QueryAnswer c q)
      [basisField basis]
  if let some p := baseInconsistent c then return inconsistent p "base-saturation-inconsistent-v1"
  -- Complete fallback: entailment by rule-aware consistency (bounded-successor reduction,
  -- guarded grounding, lazy CEGAR).
  let fallback := fun (consistent : Bool) =>
    Outcome.reply "consistency-reduction-v1" [] (queryByRules c q 8 {} prof consistent)
  if prof == .boundedSuccessor then return fallback false
  if opts.hasCustomLimits then
    -- The bounded search on the grounded document; no theorem covers its verdicts.
    let .ok (ont, _, _) := lowerClosureSWRL c (SWRL.axiomNamedInds q) (StrictTyping.axiomClasses q)
      | return fallback false
    match queryFree { c with ontology := ont, rules := [] } rfl q opts with
    | .answered a fields => return match settleQuery prof false (⟨a.1, .no⟩ : QueryAnswer c q) "" with
      | .answered a _ => .answered a fields
      | .unknown reason => .unknown reason
      | .unsupported reason => .unsupported reason
    | .declined code v fields =>
      if v == "UNSUPPORTED" && !opts.strictOwl2DL then return fallback false
      return .declined code v fields
  -- Rules that read unasserted data values: the exact search. The fast check below would repeat
  -- the same search over the grounding, so an undecided query goes on to classification.
  if openEligible c prof then
    if let some a := Observability.timed "query.swrl_data_cegar" (fun _ => queryOpen c q)
        (fun r => [("decided", .bool r.isSome)]) then
      return .answered a [basisField "sroiqd-swrl-data-cegar-v1"]
    match consUnasserted c prof with
    | some ⟨false, p⟩ => return inconsistent p "sroiqd-swrl-data-cegar-v1"
    | cons? => return fallback cons?.isSome
  -- The fast DL-safe check decides each consistency of the reduction exactly as for consistency
  -- requests; the full pipeline runs only when it is undecided.
  if let some a := Observability.timed "query.swrl_fast" (fun _ => (queryFast c q).1)
      (fun r => [("decided", .bool r.isSome)]) then
    return Outcome.reply "sroiqd-swrl-dl-safe-reduction-v1" [] (settleQuery prof false a "")
  return fallback false

private def queryOn (c : ResolvedOFNClosure) (q : Axiom) (opts : QueryOptions) :
    Reply (QueryAnswer c q) :=
  if hr : c.rules.isEmpty = true then queryFree c (isEmpty_nil hr) q opts
  else queryRuled c q opts

private def runQuery (id ofnText queryText : String) (lib : List (IRI × String))
    (opts : QueryOptions) : UInt32 × Json := Id.run do
  if id.isEmpty then return (2, decline "UNSUPPORTED" [("reason", toJson "empty ontology ID")])
  let context := [requestScope id opts, ("query", toJson queryText)]
  let d ← match loadDoc opts.strictOwl2DL (parseClosureWithTextProof ofnText lib opts.strictOwl2DL)
      opts.swrlProfile 8 context with
    | .ok d => pure d
    | .error r => return (2, r)
  let q ← match parseQueryAxiom d.closure.prefixes queryText with
    | .ok a => pure a
    | .error err => return (2, d.decline "UNSUPPORTED"
        (("reason", toJson s!"OFN query parse error: {err}") :: context))
  if let some err := strictError? opts.strictOwl2DL d.closure (some q) then
    return (2, d.decline "UNSUPPORTED" (strictRefusal err ++ context))
  let (d, q) := d.read opts.strictOwl2DL q
  let context := ruleFields d.closure ++ strictFields opts.strictOwl2DL ++ context
  match queryOn d.closure q opts with
  | .answered ⟨v, p⟩ fields => return (0, d.answer (.query d.closure q v) p (fields ++ context))
  | .declined code v fields => return (code, d.decline v (fields ++ context))

/-- A query given as a whole ontology document (a W3C entailment test's conclusion) rather
    than one axiom. -/
private def isDocumentQuery (t : String) : Bool :=
  let s := t.trimAsciiStart.toString
  s.startsWith "<" || s.startsWith "@" || s.startsWith "PREFIX" || s.startsWith "BASE" ||
    (s.splitOn "Ontology(").length > 1 || (s.splitOn "Ontology (").length > 1

/-- Entailment of a conclusion ontology (OWL 2 Direct Semantics §2.5). The logical axioms of
    the conclusion are split into groups that share no anonymous individual; the split is
    accepted by `ConclusionEntailment.splitChecked`, and `models_iff_groups` makes a model satisfy
    the conclusion exactly when it satisfies every group. A group of one axiom is that axiom; a
    larger group (assertions about a tree of anonymous individuals) is rolled up into one
    existential class assertion with the same models (`rollUpGroup?_models`). Each group is decided
    as a single-axiom query; rules apply to the named individuals of the whole conclusion in every
    group (`withInds`). `combineGroups` puts the answers together. -/
private def runConclusionQuery (id ofnText conclText : String) (lib : List (IRI × String))
    (opts : QueryOptions) : UInt32 × Json := Id.run do
  if id.isEmpty then return (2, decline "UNSUPPORTED" [("reason", toJson "empty ontology ID")])
  let context := [basisField "conclusion-ontology-v1", requestScope id opts]
  let concl ← match RDF.StreamingXML.resolveImportClosureAutoFast conclText lib false with
    | .ok r => pure r
    | .error err => return (2, decline "UNSUPPORTED"
        (("reason", toJson s!"conclusion parse/import error: {err}") :: context))
  if !concl.rules.isEmpty then
    return (2, decline "UNSUPPORTED" (("reason", toJson "conclusion contains SWRL rules") :: context))
  let d ← match loadDoc opts.strictOwl2DL (parseClosureWithTextProof ofnText lib opts.strictOwl2DL)
      opts.swrlProfile 8 context with
    | .ok d => pure d
    | .error r => return (2, r)
  let (concl, bad) := readDocument opts.strictOwl2DL concl
  let d := { d with unread := d.unread ++ bad }
  let c := d.closure
  let q := concl.ontology.eraseDups
  let context := ("conclusion_axioms", toJson q.length) :: ruleFields c ++ context
  let c' := withInds c (q.flatMap SWRL.axiomNamedInds)
  let gs := ConclusionEntailment.groupByAnonymous q
  if hs : ConclusionEntailment.splitChecked q gs = true then
    -- A conclusion without logical axioms is entailed by every consistent premise.
    if he : gs = [] then
      if let some err := strictError? opts.strictOwl2DL c then
        return (2, d.decline "UNSUPPORTED" (strictRefusal err ++ context))
      match consistencyOn c' opts with
      | .answered a fields =>
        let ⟨v, p⟩ := conclusionEmpty (he ▸ hs) a
        return (0, d.answer (.conclusion c q v) p (context ++ fields.filter (·.1 != "decision_basis")))
      | .declined code v fields =>
        return (code, d.decline v (context ++ fields.filter (·.1 != "decision_basis")))
    let mut groups : Array Json := #[]
    let mut answers : List (GroupAnswer c q) := []
    let mut undecided := false
    for g in gs do
      match Group.of? q g with
      | none =>
        groups := groups.push (Json.mkObj (("axioms", toJson (g.map renderAxiom)) ::
          ("reason", toJson "anonymous individuals of the conclusion do not form a tree of assertions") ::
          declinedFields "UNSUPPORTED"))
      | some group =>
        let shown := ("query", toJson (renderAxiom group.query)) ::
          (if group.rolled then [("rolled_up", toJson true)] else [])
        let reply : Reply (QueryAnswer c' group.query) :=
          match strictError? opts.strictOwl2DL c (some group.query) with
          | some err => .unsupported err
          | none => queryOn c' group.query opts
        match reply with
        | .answered a fields =>
          answers := ⟨group, a⟩ :: answers
          groups := groups.push (Json.mkObj (shown ++ verdictFields (.query c' group.query a.1) a.2 ++
            fields.filter (·.1 == "decision_basis")))
        | .declined _ v fields =>
          if v == "UNKNOWN" then undecided := true
          groups := groups.push (Json.mkObj (shown ++ declinedFields v ++
            fields.filter (·.1 == "reason")))
    let context := ("conclusion_groups", Json.arr groups) :: context
    match combineGroups hs answers.reverse with
    | some ⟨v, p⟩ => return (0, d.answer (.conclusion c q v) p context)
    | none => return (2, d.decline (if undecided then "UNKNOWN" else "UNSUPPORTED")
        (("reason", toJson "some groups of the conclusion were not decided") :: context))
  else
    return (2, d.decline "UNSUPPORTED" (("reason", toJson "conclusion split failed checking") :: context))

private def runQueryAny (id ofnText queryText : String) (lib : List (IRI × String))
    (opts : QueryOptions) : UInt32 × Json :=
  if isDocumentQuery queryText then runConclusionQuery id ofnText queryText lib opts
  else runQuery id ofnText queryText lib opts

def run (j : Json) (cliStrict : Bool := false)
    (extraLib : List (IRI × String) := []) (cliSWRL : SWRLProfile := .dlSafe) : UInt32 × Json := Id.run do
  let .ok fields := j.getArr? | return (2, decline "UNSUPPORTED"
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
      | .error err => return (2, decline "UNSUPPORTED" [("reason", toJson s!"invalid options: {err}")])
    else
      match parseImportsObj obj with
      | .ok lib => return runConsistency id ofnText (lib ++ extraLib) { strictOwl2DL := cliStrict, swrlProfile := cliSWRL }
      | .error err => return (2, decline "UNSUPPORTED" [("reason", toJson s!"invalid imports map: {err}")])
  | [.str _, .str id, .str ofnText, impJson@(.obj _), optJson@(.obj _)] =>
    match parseImportsObj impJson, parseOptionsObj optJson cliStrict cliSWRL with
    | .ok lib, .ok opts => return runConsistency id ofnText (lib ++ extraLib) opts
    | .error err, _ => return (2, decline "UNSUPPORTED" [("reason", toJson s!"invalid imports map: {err}")])
    | _, .error err => return (2, decline "UNSUPPORTED" [("reason", toJson s!"invalid options: {err}")])
  | [.str _, .str id, .str ofnText, .str queryText, obj@(.obj _)] =>
    if isOptionsObj obj then
      match parseOptionsObj obj cliStrict cliSWRL with
      | .ok opts => return runQueryAny id ofnText queryText extraLib opts
      | .error err => return (2, decline "UNSUPPORTED" [("reason", toJson s!"invalid options: {err}")])
    else
      match parseImportsObj obj with
      | .ok lib => return runQueryAny id ofnText queryText (lib ++ extraLib) { strictOwl2DL := cliStrict, swrlProfile := cliSWRL }
      | .error err => return (2, decline "UNSUPPORTED" [("reason", toJson s!"invalid imports map: {err}")])
  | [.str _, .str id, .str ofnText, .str queryText, impJson@(.obj _), optJson@(.obj _)] =>
    match parseImportsObj impJson, parseOptionsObj optJson cliStrict cliSWRL with
    | .ok lib, .ok opts => return runQueryAny id ofnText queryText (lib ++ extraLib) opts
    | .error err, _ => return (2, decline "UNSUPPORTED" [("reason", toJson s!"invalid imports map: {err}")])
    | _, .error err => return (2, decline "UNSUPPORTED" [("reason", toJson s!"invalid options: {err}")])
  | _ => return (2, decline "UNSUPPORTED"
    [("reason", toJson "expected [\"sabrina-ofn-query-v1\", id, ofnText, (optional queryOfn), (optional importsObj), (optional optionsObj)]")])

private def encodeClassHierarchy (h : Classification.ClassHierarchy) : Json :=
  Json.mkObj [
    ("consistent", toJson h.consistent),
    ("classes", toJson h.classes),
    ("unsatisfiable", toJson h.unsatisfiable),
    ("subsumptions", toJson (h.satSubsumptions.map fun (a, b) => #[toJson a, toJson b])),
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

private def serviceScope (semantics id : String) (strict : Bool) (prof : SWRLProfile) :
    List (String × Json) :=
  [("scope", Json.mkObj ([("semantics", toJson semantics), ("id", toJson id)] ++
    profileScopeFields strict prof))]

/-- Classify an OWL 2 document (FSS, RDF/XML, or Turtle) directly from CLI `--classify`.
    When `summaryOnly = true`, uses the compact parallel $\mathcal{EL}^{++}$ engine
    when applicable and outputs compact counts without serializing millions of JSON strings. -/
private def runClassifyDocumentCore (id docText : String) (lib : List (IRI × String))
    (strict : Bool) (numWorkers : Nat) (summaryOnly : Bool)
    (profilePairs : Bool) (strategy : Strategy) (swrlProfile : SWRLProfile := .dlSafe) :
    UInt32 × Json := Id.run do
  let context := serviceScope "owl2-classify-v1" id strict swrlProfile
  let parsed := Observability.timed "parse"
      (fun _ => parseClosureWithTextProof docText lib strict strict numWorkers)
      (fun r => match r with | .ok pc => [("axioms", .nat pc.closure.ontology.length)] | .error _ => [])
  let d ← match loadDoc strict parsed swrlProfile numWorkers context with
    | .ok d => pure d
    | .error r => return (2, r)
  let c := d.closure
  if let some err := strictError? strict c then
    return (2, d.decline "UNSUPPORTED" (strictRefusal err ++ context))
  let context := ruleFields c ++ strictFields strict ++ context
  let summaryField := fun (consistent : Bool) (engine : String)
      (classes unsatisfiable subsumptions equivalences parents : Nat) =>
    ("classification_summary", Json.mkObj [
      ("consistent", toJson consistent), ("engine", toJson engine), ("workers", toJson numWorkers),
      ("class_count", toJson classes), ("unsatisfiable_count", toJson unsatisfiable),
      -- Entailed (sub, sup) pairs with a satisfiable subclass.
      ("subsumption_count", toJson subsumptions), ("equivalence_count", toJson equivalences),
      ("direct_parent_edges", toJson parents)])
  -- Everything printed is part of the answer the claim is about.
  let emit := fun (a : ClassesAnswer c) (engine : String) =>
    let hier := a.1.hier
    let shown := if summaryOnly then
        summaryField hier.consistent engine hier.classes.length hier.unsatisfiable.length
          a.1.subsumptionCount hier.equivalences.length
          (hier.directParents.foldl (fun acc (_, ps) => acc + ps.length) 0)
      else ("classification", encodeClassHierarchy hier)
    ((0 : UInt32), d.answer (.classification c a.1) a.2 (shown :: context))
  let emitCompact := fun (r : CompactResult c) (engine : String) =>
    let h := r.1
    ((0 : UInt32), d.answer (.compact c h) r.2 (summaryField h.consistent engine h.classes.size
      h.unsatisfiable.size h.subsumptionCount h.equivalences.size h.directParentEdges :: context))
  if hr : c.rules.isEmpty = true then
    have hr := isEmpty_nil hr
    if summaryOnly && strategy.useParallelEL then
      if let some r := compactEL c hr numWorkers then return emitCompact r "fast-el-parallel"
      -- Very large ontologies (over 2M axioms) skip el-core-modular: `classifyParallelELCore` on the
      -- whole TBox can stall there (ore_ont_8737: 2.5M axioms, 136k classes); hybrid-fast decides it.
      if strategy.useCoupled && c.ontology.length ≥ 50000 && c.ontology.length < 2000000 then
        if let some r := compactModular c hr numWorkers profilePairs strategy then
          return emitCompact r "el-core-modular"
    if strategy.useCoupled && c.ontology.length ≥ 500000 then
      if let some a := classesAbstraction c hr numWorkers strategy 100000 6 then
        return emit a "abox-abstraction"
    match classesFast c hr numWorkers profilePairs strategy with
    | some a => return emit a "hybrid-fast"
    | none => return (2, d.decline "UNSUPPORTED"
        (("reason", toJson "ontology outside exact classification fragment") :: context))
  else
    match classifyRuled c (fun h => hr (by simp [h])) numWorkers profilePairs strategy swrlProfile with
    | .answered a engine => return emit a engine
    | .unknown reason => return (2, d.decline "UNKNOWN" (("reason", toJson reason) :: context))
    | .unsupported reason => return (2, d.decline "UNSUPPORTED" (("reason", toJson reason) :: context))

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
    | .error err => return (2, decline "UNSUPPORTED" [("reason", toJson err)])
  let cliStrict := cliStrict || dl?.any DLProfile.isStrict
  let swrlProfile := swrl?.getD cliSWRL
  let (id, docText, lib, strict) ← match parseServiceRequest j cliStrict extraLib with
    | .ok r => pure r
    | .error err => return (2, decline "UNSUPPORTED" [("reason", toJson err)])
  let strategy ← match requestStrategy j with
    | .ok s => pure s
    | .error err => return (2, decline "UNSUPPORTED" [("reason", toJson err)])
  return runClassifyDocument id docText lib strict 8 false false strategy swrlProfile

/-- Certified ABox realization CLI handler (`sabrina-realize-v1`). -/
def runRealize (j : Json) (cliStrict : Bool := false)
    (extraLib : List (IRI × String) := []) (cliSWRL : SWRLProfile := .dlSafe) : UInt32 × Json := Id.run do
  let (id, docText, lib, strict) ← match parseServiceRequest j cliStrict extraLib with
    | .ok r => pure r
    | .error err => return (2, decline "UNSUPPORTED" [("reason", toJson err)])
  let (dl?, swrl?) ← match requestProfiles j with
    | .ok r => pure r
    | .error err => return (2, decline "UNSUPPORTED" [("reason", toJson err)])
  let strict := strict || dl?.any DLProfile.isStrict
  let swrlProfile := swrl?.getD cliSWRL
  let context := serviceScope "owl2-realize-v1" id strict swrlProfile
  let d ← match loadDoc strict (parseClosureWithTextProof docText lib strict)
      swrlProfile 8 context with
    | .ok d => pure d
    | .error r => return (2, r)
  let c := d.closure
  if let some err := strictError? strict c then
    return (2, d.decline "UNSUPPORTED" (strictRefusal err ++ context))
  let context := ruleFields c ++ strictFields strict ++ context
  match realizeDoc c 8 {} swrlProfile with
  | .answered (a, bounded) engine =>
    let fields := ("realization", encodeRealization a.1) ::
      (if bounded then [("rule_reduction", toJson "bounded-successor")] else []) ++
      (if engine == "open-data-search" then [("engine", toJson engine)] else [])
    return (0, d.answer (.realization c a.1) a.2 (fields ++ context))
  | .unknown reason => return (2, d.decline "UNKNOWN" (("reason", toJson reason) :: context))
  | .unsupported reason => return (2, d.decline "UNSUPPORTED" (("reason", toJson reason) :: context))

/-- Sub-data-property axioms over the lowered ontology, in one pass; a pair a module check leaves
    open goes to the rule-aware decision, without a theorem. -/
private def loweredSubData (c : ResolvedOFNClosure) (ont : Ontology)
    (opts : Materialize.MaterializeOptions) (w : Nat) (entailed : Axiom → Except String Bool) :
    Except String { r : List Axiom × Bool // r.2 = true → Satisfiable realDatatypeMap ont →
      ∀ ax ∈ r.1, Entails realDatatypeMap ont [ax] } :=
  if !opts.includeSubDataProperties then .ok ⟨([], true), fun _ _ _ h => nomatch h⟩ else
  let props := Materialize.namedDataProperties ont (allDecls c)
  let fallback := fun (_ : Unit) =>
    let cands := props.flatMap fun r => (props.filter (· != r)).map fun s => Axiom.subDataProperty r s
    (cands.filterM entailed).map fun sd => ⟨(sd, false), fun h => nomatch h⟩
  if props.length < 2 then .ok ⟨([], true), fun _ _ _ h => nomatch h⟩ else
  let run := fun (tctx? : Option Classifiers.TBoxFastCtx) (ht : Materialize.TctxOK ont tctx?) =>
    match withEq (Materialize.materializeSubDataProps ont (allDecls c) w tctx?) with
    | some ⟨sd, h⟩ => .ok ⟨(sd, true), fun _ _ ax hax =>
        (Materialize.materializeSubDataProps_sound ht h ax hax).1⟩
    | none => fallback ()
  match normalizeWithDefs ont with
  | some (_, p) => run (Classifiers.buildTBoxFastCtx ont p) Materialize.tctxOK_build
  | none => run none fun _ h => nomatch h

/-- The rules without data variables would lower to more than 2,500 axioms: one for each choice of all their
    variables but one, which the lowering rolls up. -/
def largeGrounding (c : ResolvedOFNClosure) : Bool :=
  let n := (ruleInds c).length
  (c.rules.filter fun r => !SWRL.needsConcreteGrounding r).foldl
    (fun acc r => acc + n ^ (min (r.iVars.length - 1) 8)) 0 > 2500

/-- Materialize an OWL 2 document (FSS, RDF/XML, or Turtle) and render the
    inferred ontology in `.ofn`, `.ttl`, or `.owl` (RDF/XML). -/
def runMaterializeDocument (id docText : String) (lib : List (IRI × String))
    (strict : Bool) (fmt : Materialize.OutputFormat)
    (opts : Materialize.MaterializeOptions := {}) (numWorkers : Nat := 8)
    (strategy : Strategy := {}) (swrlProfile : SWRLProfile := .dlSafe) :
    UInt32 × Json × Option String := Id.run do
  let context := serviceScope "owl2-materialize-v1" id strict swrlProfile
  let parsed := Observability.timed "parse"
      (fun _ => parseClosureWithTextProof docText lib strict true numWorkers)
      (fun r => match r with | .ok pc => [("axioms", .nat pc.closure.ontology.length)] | .error _ => [])
  let d ← match loadDoc strict parsed swrlProfile numWorkers context with
    | .ok d => pure d
    | .error r => return (2, r, none)
  let c := d.closure
  if let some err := strictError? strict c then
    return (2, d.decline "UNSUPPORTED" (strictRefusal err ++ context), none)
  let context := ruleFields c ++ strictFields strict ++ context
  let refuse := fun (verdict reason : String) =>
    ((2 : UInt32), d.decline verdict (("reason", toJson reason) :: context), (none : Option String))
  let emit := fun (m : MatAnswer c opts) (extra : List (String × Json)) => match m with
    | .inconsistent p =>
      ((1 : UInt32), d.answer (.consistency c false) p (("consistent", toJson false) :: extra ++ context), none)
    | .facts axs core assertions p =>
      let finalOnt := if opts.includeAsserted then c.ontology ++ axs else axs
      let finalRules := if opts.includeAsserted then c.rules else []
      match Observability.timed "render" (fun _ => Materialize.renderMaterialized fmt
          c.declarations c.annotationAxioms finalOnt c.prefixes c.ontologyIRI c.versionIRI finalRules)
          (fun t => [("bytes", .nat (match t with | .ok r => r.utf8ByteSize | .error _ => 0))]) with
      -- RDF/XML cannot express some IRIs and literals (`Serialize.rdfxmlUnwritable`).
      | .error e => refuse "UNSUPPORTED" e
      | .ok rendered =>
        let shown := [
          ("consistent", toJson true),
          ("output_format", toJson fmt.name),
          ("asserted_axioms", toJson c.ontology.length),
          ("inferred_axioms", toJson axs.length),
          ("total_axioms", toJson finalOnt.length),
          ("assertions_complete", toJson assertions),
          ("core_complete", toJson core)]
        (0, withStrategy strategy (d.answer (.materialization c opts axs core assertions) p
          (shown ++ extra ++ context)), some rendered)
  if hr : c.rules.isEmpty = true then
    match Observability.timed "materialize.rule_free"
        (fun _ => matFree c (isEmpty_nil hr) opts numWorkers strategy)
        (fun r => [("answered", .bool r.isSome)]) with
    | some m => return emit m.fill []
    | none => return refuse "UNSUPPORTED" "ontology outside exact materialization fragment"
  if let some err := SWRL.diagnoseDLSafeRules c.rules then return refuse "UNSUPPORTED" err
  if let some p := baseInconsistent c then return emit (.inconsistent p) []
  -- DL-safe rules: the proved pipeline over the guarded lowering, then the case search for data
  -- values nobody asserted, then the certified CEGAR materialization; the route below when all
  -- decline.
  if swrlProfile == .dlSafe then
    -- A large grounding is decided one fact at a time over all its instances; the certified route adds only the
    -- violated ones, with the same guarantees.
    let certified := fun (_ : Unit) => Observability.timed "materialize.swrl_certified"
      (fun _ => matCertified c opts numWorkers strategy) (fun r => [("answered", .bool r.isSome)])
    let large := largeGrounding c
    if large then
      if let some m := certified () then return emit m.fill [("rule_reduction", toJson "certified-cegar")]
    if let some m := Observability.timed "materialize.swrl_proved"
        (fun _ => matSafe c opts numWorkers strategy) (fun r => [("answered", .bool r.isSome)]) then
      return emit m.fill []
    if openServicesApply c swrlProfile then
      if let some m := Observability.timed "materialize.open_data"
          (fun _ => matOpen c opts numWorkers strategy) (fun r => [("answered", .bool r.isSome)]) then
        return emit m.fill [("rule_reduction", toJson "open-data-search")]
    if !large then
      if let some m := certified () then return emit m.fill [("rule_reduction", toJson "certified-cegar")]
  let L ← match lower c (swrlProfile == .boundedSuccessor) with
    | .ok L => pure L
    | .error err => return refuse "UNSUPPORTED" err
  -- From the bounded reduction, data-free facts transfer (`lowerBounded_query_entails_iff`);
  -- every other inferred axiom is kept only if rule-aware entailment confirms it.
  let entailed := fun (ax : Axiom) => (SWRL.entailsWithRulesClassify c.ontology c.declarations
    c.rules ax numWorkers strategy swrlProfile).map fun (v, _) => v == .entailed
  let result := Observability.timed "materialize.swrl_lowered"
    (fun _ => matLowered L opts numWorkers strategy
      (fun _ => loweredSubData c L.ont opts numWorkers entailed) entailed)
    (fun r => [("answered", .bool r.isSome)])
  match result with
  | none => return refuse "UNSUPPORTED" "ontology outside exact materialization fragment"
  | some (.error err) => return refuse "UNSUPPORTED" err
  | some (.ok (.inconsistent p)) => return emit (.inconsistent p) []
  | some (.ok (.facts axs core assertions p)) =>
    match consUnasserted c swrlProfile with
    | some ⟨false, p⟩ => return emit (.inconsistent p) []
    | cons? =>
      -- The facts follow from fewer rule instances, so they hold; that the document is
      -- consistent must be known.
      if cons?.isNone && inexactGrounding c swrlProfile then return refuse "UNKNOWN" unprovedReason
      let why := if swrlProfile == .dlSafe then
          Materialize.swrlPipelineDeclineReason c.ontology (allDecls c) c.rules
        else s!"the {swrlProfile.name} rule profile has no completeness proof"
      return emit (.facts axs core assertions p) (("completeness_unproved", toJson why) ::
        if L.bounded then [("rule_reduction", toJson "bounded-successor")] else [])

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
    | .error err => return (2, decline "UNSUPPORTED" [("reason", toJson err)])
  let cliStrict := cliStrict || dl?.any DLProfile.isStrict
  let swrlProfile := swrl?.getD cliSWRL
  let .ok fields := j.getArr? | return (2, decline "UNSUPPORTED"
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
  | .error err => return (2, decline "UNSUPPORTED" [("reason", toJson err)])
  | .ok (id, docText, lib, fmt, opts, strict) =>
    let strategy ← match requestStrategy j with
      | .ok s => pure s
      | .error err => return (2, decline "UNSUPPORTED" [("reason", toJson err)])
    let (code, metaJson, rendered?) := runMaterializeDocument id docText lib strict fmt opts 8 strategy swrlProfile
    match rendered?, metaJson.getObj? with
    | some txt, .ok obj =>
      return (code, Json.mkObj (("output", toJson txt) :: obj.toList))
    | _, _ => return (code, metaJson)

/-- Explain inconsistency (`queryText? = none`) or entailment (`queryText? = some q`) with minimal
    justifications: at most `maxJusts`, or every one without a limit. `justifications_complete`
    says whether all are listed. With rules, the search runs over the axioms and the source
    rules. Where that search is undecided, justifications come from the lowered rule instances;
    they need not be minimal in source rules, so the answer is not verified. -/
def runExplainDocument (id docText : String) (queryText? : Option String)
    (lib : List (IRI × String)) (strict : Bool) (maxJusts : Option Nat := some 5)
    (swrlProfile : SWRLProfile := .dlSafe) : UInt32 × Json := Id.run do
  let context := serviceScope "owl2-explain-v1" id strict swrlProfile ++
    (queryText?.toList.map fun t => ("query", toJson t))
  let d ← match loadDoc strict (parseClosureWithTextProof docText lib strict)
      swrlProfile 8 context with
    | .ok d => pure d
    | .error r => return (2, r)
  let c := d.closure
  let q? ← match queryText?.mapM (parseQueryAxiom c.prefixes) with
    | .ok q? => pure q?
    | .error err => return (2, d.decline "UNSUPPORTED"
        (("reason", toJson s!"OFN query parse error: {err}") :: context))
  if let some err := strictError? strict c q? then
    return (2, d.decline "UNSUPPORTED" (strictRefusal err ++ context))
  let bad : Unread := match q? with
    | some q => (readAxiom strict q).2
    | none => []
  let q? : Option Axiom := q?.map fun q => (readAxiom strict q).1
  let d := { d with unread := d.unread ++ bad }
  let context := ruleFields c ++ strictFields strict ++ context
  let shown := fun {A : Type} (s : Shown A) => [
    ("justification_count", toJson s.count), ("justifications", s.justifications),
    ("justifications_complete", toJson s.complete)] ++
    (if s.bounded then [("rule_reduction", toJson "bounded-successor")] else []) ++ context
  match q? with
  | none =>
    let context := ("kind", toJson "inconsistency") :: context
    match explainInconsistencyDoc c maxJusts 8 {} swrlProfile d.originals with
    | .answered s _ => return (0, d.answer (.explainInconsistency c s.answer.1) s.answer.2
        (("kind", toJson "inconsistency") :: ("inconsistent", toJson s.answer.1.holds) :: shown s))
    | .unknown reason => return (2, d.decline "UNKNOWN" (("reason", toJson reason) :: context))
    | .unsupported reason => return (2, d.decline "UNSUPPORTED" (("reason", toJson reason) :: context))
  | some q =>
    let context := ("kind", toJson "entailment") :: context
    match explainEntailmentDoc c q maxJusts 8 {} swrlProfile d.originals with
    | .answered s _ => return (0, d.answer (.explainEntailment c q s.answer.1) s.answer.2
        (("kind", toJson "entailment") :: ("entailed", toJson s.answer.1.holds) :: shown s))
    | .unknown reason => return (2, d.decline "UNKNOWN" (("reason", toJson reason) :: context))
    | .unsupported reason => return (2, d.decline "UNSUPPORTED" (("reason", toJson reason) :: context))

private def isExplainOptionsObj (j : Json) : Bool :=
  match j.getObj? with
  | .ok obj => isOptionsObj j || obj.contains "max_justifications"
  | .error _ => false

/-- A `max_justifications` value: a number, or `"all"` for no limit. -/
def parseMaxJustifications (v : Json) : Except String (Option Nat) :=
  match v with
  | .str "all" => .ok none
  | v => match v.getNat? with
    | .ok n => .ok (some n)
    | .error _ => .error "max_justifications must be a natural number or \"all\""

private def parseExplainOptsObj (j : Json) (cliStrict : Bool) :
    Except String (Option Nat × Bool) := do
  let obj ← j.getObj?
  let mut maxJ : Option Nat := some 5
  let mut strict := cliStrict
  if let some v := obj.get? "strict_owl2dl" then
    strict := strict || (← v.getBool?)
  if let some v := obj.get? "max_justifications" then
    maxJ ← parseMaxJustifications v
  return (maxJ, strict)

/-- Certified minimal justification CLI handler (`sabrina-explain-v1`). -/
def runExplain (j : Json) (cliStrict : Bool := false)
    (extraLib : List (IRI × String) := []) (cliSWRL : SWRLProfile := .dlSafe) : UInt32 × Json := Id.run do
  let (dl?, swrl?) ← match requestProfiles j with
    | .ok r => pure r
    | .error err => return (2, decline "UNSUPPORTED" [("reason", toJson err)])
  let cliStrict := cliStrict || dl?.any DLProfile.isStrict
  let swrlProfile := swrl?.getD cliSWRL
  let .ok fields := j.getArr? | return (2, decline "UNSUPPORTED"
    [("reason", toJson "expected [\"sabrina-explain-v1\", id, ontologyText, (optional queryOfn), (optional importsObj), (optional optionsObj)]")])
  match fields.toList with
  | [.str _, .str id, .str docText] =>
    return runExplainDocument id docText none extraLib cliStrict (some 5) swrlProfile
  | [.str _, .str id, .str docText, .str qText] =>
    return runExplainDocument id docText (some qText) extraLib cliStrict (some 5) swrlProfile
  | [.str _, .str id, .str docText, obj@(.obj _)] =>
    if isExplainOptionsObj obj then
      match parseExplainOptsObj obj cliStrict with
      | .ok (maxJ, strict) => return runExplainDocument id docText none extraLib strict maxJ swrlProfile
      | .error e => return (2, decline "UNSUPPORTED" [("reason", toJson e)])
    else
      match parseImportsObj obj with
      | .ok lib => return runExplainDocument id docText none (lib ++ extraLib) cliStrict (some 5) swrlProfile
      | .error e => return (2, decline "UNSUPPORTED" [("reason", toJson e)])
  | [.str _, .str id, .str docText, impJson@(.obj _), optJson@(.obj _)] =>
    match parseImportsObj impJson, parseExplainOptsObj optJson cliStrict with
    | .ok lib, .ok (maxJ, strict) => return runExplainDocument id docText none (lib ++ extraLib) strict maxJ swrlProfile
    | .error e, _ | _, .error e => return (2, decline "UNSUPPORTED" [("reason", toJson e)])
  | [.str _, .str id, .str docText, .str qText, obj@(.obj _)] =>
    if isExplainOptionsObj obj then
      match parseExplainOptsObj obj cliStrict with
      | .ok (maxJ, strict) => return runExplainDocument id docText (some qText) extraLib strict maxJ swrlProfile
      | .error e => return (2, decline "UNSUPPORTED" [("reason", toJson e)])
    else
      match parseImportsObj obj with
      | .ok lib => return runExplainDocument id docText (some qText) (lib ++ extraLib) cliStrict (some 5) swrlProfile
      | .error e => return (2, decline "UNSUPPORTED" [("reason", toJson e)])
  | [.str _, .str id, .str docText, .str qText, impJson@(.obj _), optJson@(.obj _)] =>
    match parseImportsObj impJson, parseExplainOptsObj optJson cliStrict with
    | .ok lib, .ok (maxJ, strict) => return runExplainDocument id docText (some qText) (lib ++ extraLib) strict maxJ swrlProfile
    | .error e, _ | _, .error e => return (2, decline "UNSUPPORTED" [("reason", toJson e)])
  | _ => return (2, decline "UNSUPPORTED"
    [("reason", toJson "expected [\"sabrina-explain-v1\", id, ontologyText, (optional queryOfn), (optional importsObj), (optional optionsObj)]")])

end Sabrina.CLI.OFNQuery
