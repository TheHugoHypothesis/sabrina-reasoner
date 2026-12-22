import Lean.Data.Json
import Sabrina.Frontend.IO.FunctionalSyntax
import Sabrina.CLI.SQWRL
import Sabrina.CLI.SWRLProfiles
import Sabrina.CLI.OFNQuery
import Sabrina.Procedures.Validation.StrictTypedOWL2DL
import Sabrina.Frontend.IO.RDF.OWLMapping
import Sabrina.Frontend.IO.RDF.StreamingXML
import Sabrina.Frontend.Preprocess.Normalize
import Sabrina.Semantics.OWL2.Profile
import Sabrina.Frontend.Preprocess.Locality
import Sabrina.Calculi.Saturation.EL
import Sabrina.Services.ABox.IncrementalABox
import Sabrina.Services.ABox.IncrementalRL
import Sabrina.Services.ABox.ABoxAbstraction
import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Strategy.Pipeline.Runtime
import Sabrina.Services.Explain.Justification
import Sabrina.Services.Explain.RuleExplain
import Sabrina.Services.Rules.SWRLReduction
import Sabrina.Calculi.Tableau.SROIQD.Termination.ExtendedQueryDecision

/-! Persistent JSON-lines session server (`sabrina-session`) for incremental
    ABox inference over a compiled TBox/RBox.

    Protocol (one JSON object per stdin line, one JSON object per stdout line):
      * `{"cmd": "load_tbox", "id": "...", "ofn": "...", "imports": {...},
          "dl_profile": "owl2-dl", "swrl_profile": "dl-safe", "workers": 8, "strategy": {...}}`
      * `{"cmd": "assert", "id": "f1", "ofn": "ClassAssertion(...)"}`
      * `{"cmd": "retract", "id": "f1"}`
      * `{"cmd": "query", "ofn": "ClassAssertion(...)"}`
      * `{"cmd": "check_consistency"}`
      * `{"cmd": "classify"}`, `{"cmd": "realize"}`
      * `{"cmd": "explain"}` (inconsistency) or `{"cmd": "explain", "ofn": "..."}` (entailment)
      * `{"cmd": "status"}`
      * `{"cmd": "quit"}`

    SWRL rules go through the same profile preparation (`prepareSWRLProfile`), guarded
    grounding (`OFNQuery.lowerClosureSWRL`) and rule-aware classification
    (`OFNQuery.classifyResolvedWithRules`) as the one-shot `sabrina-query`.

    Runs in `el-incremental` mode (true incremental delta propagation + DRed
    justification-tracked retraction) whenever the compiled TBox is in `EL++`
    and active assertions are ground `ABoxFact`s, and seamlessly uses cached
    TBox/RBox + ⊥-locality module extraction (`sroiqd-cached` mode) for full
    `SROIQ(D)` ontologies/assertions. -/

namespace Sabrina.CLI.SessionMain

open Lean Sabrina.OWL2 Sabrina.OWL2.FunctionalSyntax Sabrina.OWL2.Normalize
open Sabrina.OWL2.SROIQD Sabrina.OWL2.Profile Sabrina.OWL2.EL Sabrina.OWL2.IncrementalABox
open Sabrina.ALC (InclusionVerdict roleClosure)

private structure SessionState where
  loaded : Bool := false
  tboxId : String := ""
  prefixes : PrefixMap := []
  declarations : List EntityDecl := []
  baseOnt : Ontology := []
  rules : List SWRL.SWRLRule := []
  baseIndex : Option ModuleExtraction.LocalityIndex := none
  fullFragment : Fragment := .el
  elState : Option IncrementalState := none
  rlState : Option IncrementalRL.RLDRedState := none
  -- Active ABox assertions stored by caller string ID → (numeric Tag, Axiom)
  nextTag : Nat := 1
  aboxByName : List (String × Nat × Axiom) := []
  sroiqdOnlyCount : Nat := 0
  strict : Bool := false
  swrlProfile : SWRLProfile := .dlSafe
  workers : Nat := 8
  strategy : Strategy := {}
  -- Caches for the active state, rebuilt by `refreshCaches` at load, assert and retract:
  -- the closure with the SWRL profile applied, and its consistency by the fast DL-safe check
  -- (filled by the first query or consistency request that needs it; `none` = not known).
  prepared : Option ResolvedOFNClosure := none
  consistent : Option Bool := none
  consistentByDataCegar : Bool := false
  -- `consistent` came from a classification whose proof checks failed: answers that reuse it
  -- are not `lean_verified`.
  consistentUnproved : Bool := false
  -- Pool of earlier verified CEGAR models for the active state (capped at 8).
  witnesses : List SWRL.FastWitness := []

private def toABoxFact? : Axiom → Option ABoxFact
  | .classAssertion (.named c) (.named a) => some (.cls c a)
  | .objectAssertion (.named r) (.named a) (.named b) =>
    if r == topObjectProperty || r == bottomObjectProperty then none else some (.obj r a b)
  | .negativeObjectAssertion (.named r) (.named a) (.named b) =>
    if r == topObjectProperty || r == bottomObjectProperty then none else some (.negObj r a b)
  | _ => none

private def checkRoleRestrictions (p : Problem) : Option String := Id.run do
  let closed := roleClosure p.rules
  for r in p.simpleRoles do
    if let some src := RoleChains.SimpleRoles.firstComposite closed p.chains r then
      let orient := if src.2 then "inverse of " else ""
      return some s!"non-simple role {r.1} used where a simple role is required; composite subrole: {orient}{src.1}"
  if !RoleChains.checkInferredRank p.rules p.chains then
    return some "no validated rank for this role hierarchy"
  return none

private def parseImportsField (obj : Std.TreeMap.Raw String Json compare) :
    Except String (List (IRI × String)) := do
  match obj.get? "imports" with
  | none | some .null => return []
  | some j =>
    let impObj ← j.getObj?
    let mut out : List (IRI × String) := []
    for (k, v) in impObj.toList do
      out := (k, ← v.getStr?) :: out
    return out.reverse

private def parseLimitsField (obj : Std.TreeMap.Raw String Json compare) (p : Problem) : Limits := Id.run do
  let mut limits := Limits.forProblem p
  if let some (.num n) := obj.get? "max_worlds" then
    if n.mantissa > 0 && n.exponent == 0 then limits := { limits with worlds := n.mantissa.toNat }
  if let some (.num n) := obj.get? "max_steps" then
    if n.mantissa > 0 && n.exponent == 0 then limits := { limits with visits := n.mantissa.toNat }
  return limits

private def currentMode (st : SessionState) : String :=
  if st.elState.isSome && st.sroiqdOnlyCount == 0 && st.rules.isEmpty then "el-incremental" else "sroiqd-cached"

private def activeABox (st : SessionState) : Ontology :=
  st.aboxByName.map (fun (_, _, ax) => ax)

private def activeOnt (st : SessionState) : Ontology :=
  st.baseOnt ++ activeABox st

/-- The active ontology and rules as a resolved closure, for the shared CLI pipeline. -/
private def activeClosure (st : SessionState) : ResolvedOFNClosure :=
  { prefixes := st.prefixes, declarations := st.declarations, annotationAxioms := [],
    ontology := activeOnt st, rules := st.rules }

/-- The active closure with the session's SWRL profile applied (SWRLTab expansion uses the
    active ontology as its base). -/
private def computePreparedClosure (st : SessionState) :
    Except String ResolvedOFNClosure :=
  (Sabrina.CLI.prepareSWRLProfile st.swrlProfile (activeClosure st) st.workers).map (·.1)

/-- The prepared closure, from the cache when it is filled. -/
private def preparedClosure (st : SessionState) : Except String ResolvedOFNClosure :=
  match st.prepared with
  | some c => .ok c
  | none => computePreparedClosure st

/-- Invalidate derived caches after the active ontology changed; `prepared` is rebuilt lazily on
    the next reasoning request so batched `assert`/`retract` sequences pay zero rebuild cost. -/
private def refreshCaches (st : SessionState) : SessionState :=
  { st with prepared := none, consistent := none, consistentByDataCegar := false,
            consistentUnproved := false, witnesses := [] }

/-- Ensure `st.prepared` is populated, caching the result in `SessionState`. -/
private def ensurePrepared (st : SessionState) : SessionState × Except String ResolvedOFNClosure :=
  match st.prepared with
  | some c => (st, .ok c)
  | none =>
    match computePreparedClosure st with
    | .ok c => ({ st with prepared := some c }, .ok c)
    | .error err => (st, .error err)

/-- Active ontology with rules lowered exactly as `sabrina-query` lowers them; returns the
    lowered ontology, the rule provenance of each lowered axiom and the auxiliary guard class. -/
private def activeOntWithRules (st : SessionState) (extraInds : List IRI := [])
    (extraForbidden : List IRI := []) :
    Except String (Ontology × List (Axiom × SWRL.SWRLRule) × Option IRI) := do
  if st.rules.isEmpty then return (activeOnt st, [], none)
  let c ← preparedClosure st
  OFNQuery.lowerClosureSWRL c extraInds extraForbidden

/-- Lowering for realize and explain (`OFNQuery.lowerClosureForServices`): guarded grounding,
    or the bounded-successor reduction. Also returns the prepared closure and whether the
    bounded reduction was used. -/
private def activeOntForServices (st : SessionState) (extraInds : List IRI := []) :
    Except String (Ontology × List (Axiom × SWRL.SWRLRule) × Option IRI × Bool × ResolvedOFNClosure) := do
  let c ← preparedClosure st
  if c.rules.isEmpty then return (activeOnt st, [], none, false, c)
  let (o, prov, g, bounded) ← OFNQuery.lowerClosureForServices c st.swrlProfile extraInds
  return (o, prov, g, bounded, c)

private def profileFields (st : SessionState) : List (String × Json) :=
  Sabrina.CLI.profileScopeFields st.strict st.swrlProfile ++
    [Sabrina.CLI.realSemanticsField st.swrlProfile (activeClosure st)] ++
    Sabrina.CLI.dataClosedFields (activeClosure st)

/-- The semantics fields of one answer on the active ontology, chosen as the one-shot CLI
    chooses them: consistency, classification and realization as `runConsistency` and
    `runClassifyDocumentCore`; queries by the query axiom (`withQueryRealSemantics`); and
    explanations by the explanation theorems (`withExactRealSemantics`). -/
private def answerSemantics (st : SessionState) (cmd : String)
    (obj : Std.TreeMap.Raw String Json compare) (isDataCegar : Bool := false) : List (String × Json) :=
  let c := activeClosure st
  let base := [Sabrina.CLI.realSemanticsField st.swrlProfile c] ++ Sabrina.CLI.dataClosedFields c
  let q? : Option Axiom := match obj.get? "ofn" with
    | some (.str t) => (parseQueryAxiom st.prefixes t).toOption
    | _ => none
  if isDataCegar then
    match cmd, q? with
    | "query", some q => Sabrina.CLI.withDataCegarExact base c q.realFree
    | _, _ => Sabrina.CLI.withDataCegarExact base c
  else
    match cmd, q? with
    | "query", some q => Sabrina.CLI.withQueryRealSemantics base c q
    | "query", none => []
    | "explain", some q => Sabrina.CLI.withExactRealSemantics (Sabrina.CLI.withQueryRealSemantics base c q) c
    | "explain", none => Sabrina.CLI.withExactRealSemantics base c
    | _, _ => Sabrina.CLI.withWiderRealSemantics base c

/-- The mode of answers from the search over source rules, exact with or without exact grounding. -/
private def sourceSearchMode : String := "source-rule-search"

/-- Add the answer's semantics fields to a response that carries a verdict. They come last, so
    `dataClosedFields` can withdraw `lean_verified` as in the one-shot CLI. -/
private def withAnswerSemantics (st : SessionState) (cmd : String)
    (obj : Std.TreeMap.Raw String Json compare) (resp : Json) : Json :=
  if (resp.getObjValAs? String "verdict").toOption.isNone then resp
  else if (resp.getObjValAs? String "mode").toOption == some "rl-incremental" then
    let extra : List (String × Json) :=
      if st.rules.isEmpty then [("real_semantics_certified", toJson true)]
      else [("real_semantics_certified", toJson true), ("swrl_grounding_exact", toJson true)]
    resp.mergeObj (Json.mkObj extra)
  else
    let mode? := (resp.getObjValAs? String "mode").toOption
    let isDataCegar := mode? == some "sroiqd-swrl-data-cegar" || mode? == some sourceSearchMode
    let verdict := (resp.getObjValAs? String "verdict").toOption.getD ""
    -- A verdict that needs a consistent ontology, from the lowering, while consistency is
    -- undecided under inexact grounding (`OFNQuery.consistencyUnproved`): no answer.
    if !isDataCegar &&
        ["SATISFIABLE", "REFUTED", "SENTENCE_INDEPENDENT", "NOT_ENTAILED"].contains verdict &&
        OFNQuery.consistencyUnproved st.swrlProfile
          (OFNQuery.inexactConsistency (activeClosure st) st.swrlProfile) then
      Json.mkObj ([("ok", toJson true), ("cmd", toJson cmd), ("verdict", toJson "UNKNOWN"),
        ("reason", toJson OFNQuery.consistencyUnprovedReason)] ++
        (match obj.get? "ofn" with | some q => [("query", q)] | none => []) ++
        answerSemantics st cmd obj false ++ [("lean_verified", toJson false)])
    else
    resp.mergeObj (Json.mkObj (answerSemantics st cmd obj isDataCegar))

private def renderSessionJust (prov : List (Axiom × SWRL.SWRLRule)) (guardCls? : Option IRI)
    (J : Ontology) : List String :=
  if prov.isEmpty then J.map renderAxiom
  else OFNQuery.renderJustificationWithRules prov guardCls? J

private def verdictName : InclusionVerdict → String
  | .entailed => "ENTAILED"
  | .refuted => "REFUTED"
  | .independent => "SENTENCE_INDEPENDENT"
  | .inconsistent => "INCONSISTENT_ONTOLOGY"

/-- No `max_worlds` / `max_steps` in the request: the complete engines may decide. -/
private def noCustomLimits (obj : Std.TreeMap.Raw String Json compare) : Bool :=
  (obj.get? "max_worlds").isNone && (obj.get? "max_steps").isNone

/-- Consistency by the classification engines on the prepared active closure. -/
private def consistencyByClassification (st : SessionState) : SessionState × Json :=
  let (st, cRes) := ensurePrepared st
  match cRes with
  | .error err => (st, Json.mkObj [("ok", toJson false), ("cmd", toJson "check_consistency"),
      ("verdict", toJson "UNSUPPORTED"), ("lean_verified", toJson false), ("reason", toJson err)])
  | .ok c =>
    match OFNQuery.classifyResolvedWithRulesV c st.workers false st.strategy st.swrlProfile
        (outputClasses? := some []) with
    | .ok (h, engine, verified) =>
      let sat := h.consistent
      let proved := OFNQuery.classificationProved c verified
      ({ st with consistent := some sat, consistentUnproved := !proved },
        Json.mkObj [("ok", toJson true), ("cmd", toJson "check_consistency"),
          ("verdict", toJson (if sat then "SATISFIABLE" else "INCONSISTENT_ONTOLOGY")),
          ("lean_verified", toJson proved), ("mode", toJson "classification-consistency"),
          ("engine", toJson engine)])
    | .error err => (st, Json.mkObj [("ok", toJson false), ("cmd", toJson "check_consistency"),
        ("verdict", toJson "UNSUPPORTED"), ("lean_verified", toJson false), ("reason", toJson err)])

/-- Entailment by consistency (`OFNQuery.entailsResolvedWithRulesV`). Rule-free queries may pass
    the ⊥-module, which preserves entailment; with rules the whole active closure is used. -/
private def queryByConsistency (st : SessionState) (qText : String) (qAx : Axiom)
    (module? : Option Ontology := none) : Except String Json := do
  let c ← preparedClosure st
  let c := match module? with
    | some m => if c.rules.isEmpty then { c with ontology := m } else c
    | none => c
  let (v, engine, verified) ← OFNQuery.entailsResolvedWithRulesV c qAx st.workers st.strategy st.swrlProfile
  let lv := OFNQuery.classificationProved c verified
  return Json.mkObj [
    ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
    ("verdict", toJson (verdictName v)), ("lean_verified", toJson lv),
    ("mode", toJson "consistency-reduction"), ("engine", toJson engine)]

private def encodeABoxModel (m : ABoxModel) : Json :=
  Json.mkObj [
    ("kind", toJson "model"),
    ("basis", toJson "el-abox-model-v1"),
    ("worlds", toJson m.base.nodes.length),
    ("individuals", toJson (m.indMap.map fun (a, u) => #[toJson a, toJson u])),
    ("atoms", toJson (m.base.clsFacts.map fun (c, u) => #[toJson c, toJson u])),
    ("edges", toJson (m.base.edges.map fun (r, u, v) => #[toJson r, toJson u, toJson v]))]

private def encodeABoxProof (pf : ABoxProof) : Json :=
  Json.mkObj [
    ("kind", toJson "refutation"),
    ("basis", toJson "el-abox-proof-v1"),
    ("steps", toJson pf.size)]

private def encodeSROIQDEvidence (limits : Limits) : Evidence → Json
  | .model m =>
    Json.mkObj [
      ("kind", toJson "model"),
      ("basis", toJson "sroiqd-model-v1"),
      ("worlds", toJson (m.graph.additionalWorlds + 1)),
      ("atoms", toJson (m.graph.atoms.map fun (p, x) => #[toJson p, toJson x.val])),
      ("edges", toJson (m.graph.edges.map fun (r, x, y) => #[toJson r, toJson x.val, toJson y.val]))]
  | .refutation depth succFirst =>
    Json.mkObj [
      ("kind", toJson "refutation"),
      ("basis", toJson "sroiqd-tableau-v1"),
      ("depth", toJson depth),
      ("successors_first", toJson succFirst),
      ("world_limit", toJson limits.worlds)]

private def handleLoadTBox (obj : Std.TreeMap.Raw String Json compare) : SessionState × Json := Id.run do
  let id := match obj.get? "id" with | some (.str s) => s | _ => "session-tbox"
  let ofnText ← match obj.get? "ofn", obj.get? "ontology" with
    | some (.str s), _ => pure s
    | _, some (.str s) => pure s
    | _, _ => return ({}, Json.mkObj [
      ("ok", toJson false), ("error", toJson "load_tbox requires string field 'ofn' or 'ontology'")])
  let lib ← match parseImportsField obj with
    | .ok l => pure l
    | .error err => return ({}, Json.mkObj [("ok", toJson false), ("error", toJson s!"invalid imports: {err}")])
  let fail := fun (err : String) => (({} : SessionState), Json.mkObj [
    ("ok", toJson false), ("cmd", toJson "load_tbox"), ("error", toJson err)])
  let (dl?, swrl?) ← match Sabrina.CLI.requestProfiles (.arr #[.obj obj]) with
    | .ok r => pure r
    | .error err => return fail err
  let strictFlag := match obj.get? "strict_owl2dl" with | some (.bool b) => b | _ => false
  let strict := strictFlag || dl?.any DLProfile.isStrict
  let swrlProfile := swrl?.getD .dlSafe
  let workers := match obj.get? "workers" with
    | some (.num n) => if n.mantissa > 0 && n.exponent == 0 then n.mantissa.toNat else 8
    | _ => 8
  let strategy ← match obj.get? "strategy" with
    | none | some .null => pure ({} : Strategy)
    | some sj => match Strategy.ofJson sj with
      | .ok s => pure s
      | .error err => return fail s!"invalid strategy: {err}"
  let closure ← match RDF.StreamingXML.resolveImportClosureAutoFast ofnText lib strict strict workers with
    | .ok r => pure r
    | .error err => return fail s!"parse/import error: {err}"
  -- SQWRL queries are not axioms (see `Sabrina.CLI.SQWRL`).
  let (closure, nSQWRL) := Sabrina.CLI.dropSQWRLQueries closure
  if strict then
    if let some err := Sabrina.Observability.timed "strict_typing"
        (fun _ => StrictTyping.diagnoseStrictTypedOWL2DLWithRules closure.declarations
          closure.annotationAxioms closure.ontology closure.rules)
        (fun r => [("ok", .bool r.isNone)]) then
      return fail err
  let prefixes := closure.prefixes
  let ont := closure.ontology
  if !closure.rules.isEmpty then
    if let some err := SWRL.diagnoseDLSafeRules closure.rules then
      return fail err
    -- Reject built-ins without semantics in the chosen profile now, not at the first query.
    if let .error err := Sabrina.CLI.prepareSWRLProfile swrlProfile closure workers then
      return fail err
  let fp := profileOntology ont
  let frag := fp.leastFragment
  -- Validate global restrictions once at TBox load time
  let mut elState : Option IncrementalState := none
  if frag == .el && closure.rules.isEmpty then
    if let some elAxs := normalizeEL ont then
      let mut rules : Sabrina.ALC.RoleTheory := []
      let mut chains : List RoleChains.Chain := []
      for ax in elAxs do
        match ax with
        | .roleSub r s => rules := ⟨(r, false), (s, false)⟩ :: rules
        | .roleChain r1 r2 s => chains := RoleChains.Chain.named [r1, r2] s :: chains
        | _ => pure ()
      if !RoleChains.checkInferredRank rules chains then
        return ({}, Json.mkObj [("ok", toJson false), ("error", toJson "no validated rank for this role hierarchy")])
      elState := some (IncrementalState.init (compileEL elAxs))
  else
    match normalizeWithDefs ont with
    | none => return ({}, Json.mkObj [("ok", toJson false), ("error", toJson "unsupported constructors or cyclic datatype definitions")])
    | some (_, p) =>
      if let some err := checkRoleRestrictions p then
        return ({}, Json.mkObj [("ok", toJson false), ("error", toJson err)])
  -- Build incremental OWL 2 RL + SWRL DRed state for non-EL++ / rule sessions
  let mut rlState : Option IncrementalRL.RLDRedState := none
  if elState.isNone then
    let mut rl := IncrementalRL.RLDRedState.init (IncrementalRL.compileRL ont closure.rules)
    for ax in ont do
      if let some rf := IncrementalRL.RLFact.ofAxiom? ax then
        let (rl', _) := rl.assertFact 0 rf
        rl := rl'
    rlState := some rl
  let st : SessionState := refreshCaches {
    loaded := true
    tboxId := id
    prefixes := prefixes
    declarations := closure.declarations
    baseOnt := ont
    rules := closure.rules
    baseIndex := some (ModuleExtraction.LocalityIndex.build ont)
    fullFragment := frag
    elState := elState
    rlState := rlState
    nextTag := 1
    aboxByName := []
    sroiqdOnlyCount := 0
    strict := strict
    swrlProfile := swrlProfile
    workers := workers
    strategy := strategy
  }
  let res := Json.mkObj [
    ("ok", toJson true),
    ("cmd", toJson "load_tbox"),
    ("id", toJson id),
    ("tbox_axioms", toJson ont.length),
    ("swrl_rules", toJson closure.rules.length),
    ("fragment", toJson frag.name),
    ("mode", toJson (currentMode st)),
    ("ignored_sqwrl_queries", toJson nSQWRL)] |>.mergeObj (Json.mkObj (profileFields st))
  return (st, res)

private def handleAssert (st : SessionState) (obj : Std.TreeMap.Raw String Json compare) : SessionState × Json := Id.run do
  if !st.loaded then
    return (st, Json.mkObj [("ok", toJson false), ("error", toJson "no TBox loaded; call load_tbox first")])
  let some (.str ofnText) := obj.get? "ofn" | return (st, Json.mkObj [
    ("ok", toJson false), ("error", toJson "assert requires string field 'ofn'")])
  let ax ← match parseQueryAxiom st.prefixes ofnText with
    | .ok a => pure a
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("error", toJson s!"OFN assertion parse error: {err}")])
  let tag := st.nextTag
  let name := match obj.get? "id" with | some (.str s) => s | _ => s!"a{tag}"
  -- If an assertion with the same name already exists, reject to keep provenance unique
  if st.aboxByName.any (fun (n, _, _) => n == name) then
    return (st, Json.mkObj [("ok", toJson false), ("error", toJson s!"assertion id '{name}' already exists; retract it first")])
  let aboxByName := (name, tag, ax) :: st.aboxByName
  let mut st' := { st with nextTag := tag + 1, aboxByName }
  let mut deltaDerived : Nat := 0
  let mut consistentOpt : Option Bool := none
  match st'.elState, toABoxFact? ax with
  | some inc, some fact =>
    let (inc', d) := inc.assertFact tag fact
    deltaDerived := d
    consistentOpt := some inc'.clashProof.isNone
    st' := { st' with elState := some inc' }
  | _, _ =>
    st' := { st' with sroiqdOnlyCount := st'.sroiqdOnlyCount + 1 }
    if let some rl := st'.rlState then
      if let some rf := IncrementalRL.RLFact.ofAxiom? ax then
        let (rl', d) := rl.assertFact tag rf
        deltaDerived := d
        if rl'.clashProof.isSome then consistentOpt := some false
        st' := { st' with rlState := some rl' }
  st' := refreshCaches st'
  let res := Json.mkObj [
    ("ok", toJson true),
    ("cmd", toJson "assert"),
    ("id", toJson name),
    ("mode", toJson (currentMode st')),
    ("active_abox_count", toJson st'.aboxByName.length),
    ("delta_derived_count", toJson deltaDerived),
    ("consistent_hint", match consistentOpt with | some b => toJson b | none => Json.null)]
  return (st', res)

private def handleRetract (st : SessionState) (obj : Std.TreeMap.Raw String Json compare) : SessionState × Json := Id.run do
  if !st.loaded then
    return (st, Json.mkObj [("ok", toJson false), ("error", toJson "no TBox loaded; call load_tbox first")])
  let some (.str name) := obj.get? "id" | return (st, Json.mkObj [
    ("ok", toJson false), ("error", toJson "retract requires string field 'id'")])
  let some (_, tag, ax) := st.aboxByName.find? (fun (n, _, _) => n == name) | return (st, Json.mkObj [
    ("ok", toJson false), ("error", toJson s!"assertion id '{name}' not found")])
  let remaining := st.aboxByName.filter (fun (n, _, _) => n != name)
  let mut st' := { st with aboxByName := remaining }
  let mut invalidated : Nat := 0
  let mut rederived : Nat := 0
  let mut consistentOpt : Option Bool := none
  match st'.elState, toABoxFact? ax with
  | some inc, some _ =>
    let (inc', inv, red) := inc.retractId tag
    invalidated := inv
    rederived := red
    consistentOpt := some inc'.clashProof.isNone
    st' := { st' with elState := some inc' }
  | _, _ =>
    st' := { st' with sroiqdOnlyCount := st'.sroiqdOnlyCount - 1 }
    if let some rl := st'.rlState then
      if (IncrementalRL.RLFact.ofAxiom? ax).isSome then
        let (rl', inv, red) := rl.retractId tag
        invalidated := inv
        rederived := red
        if rl'.clashProof.isSome then consistentOpt := some false
        st' := { st' with rlState := some rl' }
  st' := refreshCaches st'
  let res := Json.mkObj [
    ("ok", toJson true),
    ("cmd", toJson "retract"),
    ("id", toJson name),
    ("mode", toJson (currentMode st')),
    ("active_abox_count", toJson st'.aboxByName.length),
    ("invalidated_count", toJson invalidated),
    ("rederived_count", toJson rederived),
    ("consistent_hint", match consistentOpt with | some b => toJson b | none => Json.null)]
  return (st', res)

private def handleCheckConsistency (st : SessionState) (obj : Std.TreeMap.Raw String Json compare)
    (skipFastCheck : Bool := false) : SessionState × Json := Id.run do
  if !st.loaded then
    return (st, Json.mkObj [("ok", toJson false), ("error", toJson "no TBox loaded; call load_tbox first")])
  if st.sroiqdOnlyCount == 0 then
    if let some inc := st.elState then
      if let some res := inc.checkConsistency then
        match res with
        | .inl m =>
          return ({ st with consistent := some true }, Json.mkObj [
            ("ok", toJson true), ("cmd", toJson "check_consistency"),
            ("verdict", toJson "SATISFIABLE"), ("lean_verified", toJson true),
            ("mode", toJson "el-incremental"), ("certificate", encodeABoxModel m)])
        | .inr pf =>
          return ({ st with consistent := some false }, Json.mkObj [
            ("ok", toJson true), ("cmd", toJson "check_consistency"),
            ("verdict", toJson "INCONSISTENT_ONTOLOGY"), ("lean_verified", toJson true),
            ("mode", toJson "el-incremental"), ("certificate", encodeABoxProof pf)])
  if let some rl := st.rlState then
    if rl.checkClash.isSome then
      return ({ st with consistent := some false }, Json.mkObj [
        ("ok", toJson true), ("cmd", toJson "check_consistency"),
        ("verdict", toJson "INCONSISTENT_ONTOLOGY"), ("lean_verified", toJson true),
        ("mode", toJson "rl-incremental")])
  -- Cached SROIQ(D) path: extract ⊥-local module (provably equisatisfiable via ModuleExtraction.extractBotModuleWithIndex_sat_iff)
  if !st.rules.isEmpty then
    let classifyFallback := fun (s : SessionState) => consistencyByClassification s
    -- `bounded-successor` is decided only by its reduction, which runs inside classification.
    if st.swrlProfile == .boundedSuccessor then return classifyFallback st
    if skipFastCheck then return classifyFallback st
    let (st, cRes) := ensurePrepared st
    let c ← match cRes with
      | .ok c => pure c
      | .error err => return (st, Json.mkObj [("ok", toJson false), ("cmd", toJson "check_consistency"),
          ("verdict", toJson "UNSUPPORTED"), ("lean_verified", toJson false), ("reason", toJson err)])
    if Classifiers.isOntologyInconsistentBySat c.ontology then
      return ({ st with consistent := some false }, Json.mkObj [
        ("ok", toJson true), ("cmd", toJson "check_consistency"),
        ("verdict", toJson "INCONSISTENT_ONTOLOGY"), ("lean_verified", toJson true),
        ("mode", toJson "base-saturation-inconsistent")])
    let declInds := st.declarations.filterMap fun d =>
      if d.kind == .namedIndividual then some d.iri else none
    let inds := SWRL.collectNamedIndividuals c.ontology c.rules declInds
    if !SWRL.concreteGroundingExact c.ontology c.rules &&
        SWRL.rulesRealSafeBuiltins c.rules &&
        !c.rules.any SWRL.SWRLRule.hasTemporalBuiltin then
      if let .ok (some sat, _) := SWRL.decideOpenRules? c.ontology inds c.rules then
        let verdict := if sat then "SATISFIABLE" else "INCONSISTENT_ONTOLOGY"
        return ({ st with consistent := some sat, consistentByDataCegar := true }, Json.mkObj [
          ("ok", toJson true), ("cmd", toJson "check_consistency"),
          ("verdict", toJson verdict), ("lean_verified", toJson true),
          ("mode", toJson "sroiqd-swrl-data-cegar")])
    match SWRL.decideWithSWRLFast? c.ontology inds c.rules with
    | .ok (some sat) =>
      let verdict := if sat then "SATISFIABLE" else "INCONSISTENT_ONTOLOGY"
      return ({ st with consistent := some sat }, Json.mkObj [
        ("ok", toJson true), ("cmd", toJson "check_consistency"),
        ("verdict", toJson verdict), ("lean_verified", toJson true),
        ("mode", toJson "sroiqd-swrl")])
    -- The fast check could not decide: classification decides consistency completely.
    | .ok none | .error _ => return classifyFallback st
  let ont := activeOnt st
  let mod := match st.baseIndex with
    | some baseIdx =>
      let idx := if st.aboxByName.isEmpty then baseIdx else baseIdx.extend (activeABox st)
      (ModuleExtraction.extractBotModuleWithIndex idx ont Sig.empty).1
    | none => (ModuleExtraction.extractBotModuleFast ont Sig.empty).1
  let some (_, p) := normalizeWithDefs mod | return (st, Json.mkObj [
    ("ok", toJson false), ("verdict", toJson "UNSUPPORTED"), ("lean_verified", toJson false),
    ("reason", toJson "active ontology outside normalized SROIQ(D)")])
  if let some err := checkRoleRestrictions p then
    -- Lenient profile: the classification engines' certificates do not need simple roles.
    if !st.strict then
      let (st', r) := consistencyByClassification st
      if (r.getObjValAs? Bool "lean_verified").toOption == some true then return (st', r)
    return (st, Json.mkObj [("ok", toJson false), ("verdict", toJson "UNSUPPORTED"), ("lean_verified", toJson false), ("reason", toJson err)])
  -- Without custom limits, the classification engines decide; the bounded search is the fallback.
  if noCustomLimits obj then
    let (st', r) := consistencyByClassification st
    if (r.getObjValAs? Bool "lean_verified").toOption == some true then return (st', r)
  let limits := parseLimitsField obj p
  let some ev := propose p limits | return (st, Json.mkObj [
    ("ok", toJson true), ("cmd", toJson "check_consistency"),
    ("verdict", toJson "UNKNOWN"), ("lean_verified", toJson false),
    ("mode", toJson "sroiqd-cached"), ("reason", toJson "SROIQ(D) consistency search hit limits")])
  if !checkConsistency p limits.worlds ev then
    return (st, Json.mkObj [("ok", toJson false), ("verdict", toJson "REJECTED"), ("lean_verified", toJson false)])
  let verdict := if ev.isModel then "SATISFIABLE" else "INCONSISTENT_ONTOLOGY"
  return ({ st with consistent := some ev.isModel }, Json.mkObj [
    ("ok", toJson true), ("cmd", toJson "check_consistency"),
    ("verdict", toJson verdict), ("lean_verified", toJson true),
    ("mode", toJson "sroiqd-cached"), ("certificate", encodeSROIQDEvidence limits ev)])

private def handleQuery (st : SessionState) (obj : Std.TreeMap.Raw String Json compare) : Json := Id.run do
  if !st.loaded then
    return Json.mkObj [("ok", toJson false), ("error", toJson "no TBox loaded; call load_tbox first")]
  let some (.str qText) := obj.get? "ofn" | return Json.mkObj [
    ("ok", toJson false), ("error", toJson "query requires string field 'ofn'")]
  let qAx ← match parseQueryAxiom st.prefixes qText with
    | .ok a => pure a
    | .error err => return Json.mkObj [("ok", toJson false), ("error", toJson s!"OFN query parse error: {err}")]
  -- Fast path: live EL++ incremental ABox state
  if st.sroiqdOnlyCount == 0 then
    if let some inc := st.elState then
      match qAx with
      | .classAssertion (.named c) (.named a) =>
        if let some res := inc.queryClassAssertion c a then
          match res with
          | .inl (.inl pf) =>
            return Json.mkObj [
              ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
              ("verdict", toJson "INCONSISTENT_ONTOLOGY"), ("lean_verified", toJson true),
              ("mode", toJson "el-incremental"), ("certificate", encodeABoxProof pf)]
          | .inl (.inr pf) =>
            return Json.mkObj [
              ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
              ("verdict", toJson "ENTAILED"), ("lean_verified", toJson true),
              ("mode", toJson "el-incremental"), ("certificate", encodeABoxProof pf)]
          | .inr cm =>
            -- Check if asserting ClassAssertion(c, a) causes inconsistency → REFUTED vs SENTENCE_INDEPENDENT
            let (incPlus, _) := inc.assertFact 0 (.cls c a)
            if let some pfClash := incPlus.clashProof then
              if checkABoxProof incPlus.compiled.tbox incPlus.activeFacts pfClash .clash then
                return Json.mkObj [
                  ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
                  ("verdict", toJson "REFUTED"), ("lean_verified", toJson true),
                  ("mode", toJson "el-incremental"),
                  ("certificate", Json.mkObj [("counterexample", encodeABoxModel cm), ("inclusion", encodeABoxProof pfClash)])]
            let mPlus := incPlus.extractModel [a]
            if checkABoxModel incPlus.compiled.tbox incPlus.activeFacts mPlus then
              return Json.mkObj [
                ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
                ("verdict", toJson "SENTENCE_INDEPENDENT"), ("lean_verified", toJson true),
                ("mode", toJson "el-incremental"),
                ("certificate", Json.mkObj [("counterexample", encodeABoxModel cm), ("inclusion", encodeABoxModel mPlus)])]
      | .objectAssertion (.named r) (.named a) (.named b) =>
        if let some pf := inc.clashProof then
          if checkABoxProof inc.compiled.tbox inc.activeFacts pf .clash then
            return Json.mkObj [
              ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
              ("verdict", toJson "INCONSISTENT_ONTOLOGY"), ("lean_verified", toJson true),
              ("mode", toJson "el-incremental"), ("certificate", encodeABoxProof pf)]
        else if let some pf := inc.derivedRel.get? (r, a, b) then
          if checkABoxProof inc.compiled.tbox inc.activeFacts pf (.edge r a b) then
            return Json.mkObj [
              ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
              ("verdict", toJson "ENTAILED"), ("lean_verified", toJson true),
              ("mode", toJson "el-incremental"), ("certificate", encodeABoxProof pf)]
      | _ => pure ()
  -- Fast lower-bound path: live OWL 2 RL + SWRL incremental DRed state
  if let some rl := st.rlState then
    if rl.checkClash.isSome then
      return Json.mkObj [
        ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
        ("verdict", toJson "INCONSISTENT_ONTOLOGY"), ("lean_verified", toJson true),
        ("mode", toJson "rl-incremental")]
    else if st.consistent == some true then
      if let some rf := IncrementalRL.RLFact.ofAxiom? qAx then
        if (rl.queryFact rf).isSome then
          return Json.mkObj [
            ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
            ("verdict", toJson "ENTAILED"), ("lean_verified", toJson true),
            ("mode", toJson "rl-incremental")]
  -- General cached SROIQ(D) path over ⊥-local module of (baseOnt ++ activeABox ++ loweredRules)
  let unsupported := fun (err : String) =>
    Json.mkObj [("ok", toJson false), ("verdict", toJson "UNSUPPORTED"), ("lean_verified", toJson false), ("reason", toJson err)]
  -- Complete fallback: entailment by rule-aware consistency.
  let byConsistency := fun (module? : Option Ontology) (why : String) =>
    match queryByConsistency st qText qAx module? with
    | .ok r => r
    | .error err => unsupported (if why.isEmpty then err else s!"{err} (first attempt: {why})")
  if !st.rules.isEmpty && (st.swrlProfile == .boundedSuccessor || noCustomLimits obj) then
    return byConsistency none ""
  let (ont, _, _) ← match activeOntWithRules st (SWRL.axiomNamedInds qAx) (StrictTyping.axiomClasses qAx) with
    | .ok r => pure r
    | .error _ => return byConsistency none ""
  let qp :=
    if !st.rules.isEmpty then ModuleExtraction.profileQueryFast ont (some qAx)
    else match st.baseIndex with
      | some baseIdx =>
        let idx := if st.aboxByName.isEmpty then baseIdx else baseIdx.extend (activeABox st)
        ModuleExtraction.profileQueryWithIndex idx ont (some qAx)
      | none => ModuleExtraction.profileQueryFast ont (some qAx)
  let some (defs, p) := normalizeWithDefs qp.extractedModule | return Json.mkObj [
    ("ok", toJson false), ("verdict", toJson "UNSUPPORTED"), ("lean_verified", toJson false),
    ("reason", toJson "active ontology outside normalized SROIQ(D)")]
  let some incs := queryToInclusions defs qAx | return byConsistency (some qp.extractedModule) ""
  let limits := parseLimitsField obj p
  match incs with
  | [q] =>
    if let some err := checkRoleRestrictions (inclusionProblem p q) then
      if !st.strict then
        if let .ok r := queryByConsistency st qText qAx (some qp.extractedModule) then return r
      return Json.mkObj [("ok", toJson false), ("verdict", toJson "UNSUPPORTED"), ("lean_verified", toJson false), ("reason", toJson err)]
    if noCustomLimits obj then
      if let .ok r := queryByConsistency st qText qAx (some qp.extractedModule) then return r
    let pair := do
      let a ← propose (counterProblem p q) limits
      let b ← propose (inclusionProblem p q) limits
      return (⟨a, b⟩ : InclusionEvidence)
    let some ev := pair | return Json.mkObj [
      ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
      ("verdict", toJson "UNKNOWN"), ("lean_verified", toJson false),
      ("mode", toJson "sroiqd-cached"), ("reason", toJson "SROIQ(D) search hit limits")]
    if !checkInclusion p q limits.worlds ev then
      return Json.mkObj [("ok", toJson false), ("verdict", toJson "REJECTED"), ("lean_verified", toJson false)]
    let cert := Json.mkObj [
      ("counterexample", encodeSROIQDEvidence limits ev.counterexample),
      ("inclusion", encodeSROIQDEvidence limits ev.inclusion)]
    return Json.mkObj [
      ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
      ("verdict", toJson (verdictName ev.verdict)), ("lean_verified", toJson true),
      ("mode", toJson "sroiqd-cached"),
      ("module_axioms", toJson qp.moduleAxiomCount),
      ("certificate", cert)]
  | qs =>
    for q in qs do
      if let some err := checkRoleRestrictions (inclusionProblem p q) then
        if !st.strict then
          if let .ok r := queryByConsistency st qText qAx (some qp.extractedModule) then return r
        return unsupported err
    return byConsistency (some qp.extractedModule) ""

private def handleClassify (st : SessionState) : Json :=
  if !st.loaded then
    Json.mkObj [("ok", toJson false), ("error", toJson "no TBox loaded; call load_tbox first")]
  else
    match preparedClosure st with
    | .error err =>
      Json.mkObj [("ok", toJson false), ("cmd", toJson "classify"), ("lean_verified", toJson false), ("error", toJson err)]
    | .ok c =>
      let open? := OFNQuery.classifyOpenData? c st.workers st.strategy st.swrlProfile
      let result := match open? with
        | some h => Except.ok (h, "open-data-search", true)
        | none => OFNQuery.classifyResolvedWithRulesV c st.workers false st.strategy st.swrlProfile
      match result with
      | .ok (h, engine, verified) =>
        let ic := if h.consistent && open?.isNone then OFNQuery.inexactConsistency c st.swrlProfile
          else none
        if OFNQuery.consistencyUnproved st.swrlProfile ic then
        Json.mkObj [("ok", toJson true), ("cmd", toJson "classify"), ("verdict", toJson "UNKNOWN"),
          ("lean_verified", toJson false), ("reason", toJson OFNQuery.consistencyUnprovedReason)]
        else
        let refuted := ic == some (some false)
        let (h, engine) := if refuted then
            (SWRL.inconsistentOver (Classification.collectNamedClasses c.ontology c.declarations),
              "swrl-data-cegar")
          else (h, engine)
        -- Exact whenever the decided pairs are: `HierarchyCorrect.answer`.
        let h := (h.answer (fun _ => OFNQuery.classifiedClasses c) st.workers).hier
        Json.mkObj ((if refuted || open?.isSome then [("mode", toJson "sroiqd-swrl-data-cegar")] else []) ++ [
          ("ok", toJson true), ("cmd", toJson "classify"),
          ("verdict", toJson (if h.consistent then "CLASSIFIED" else "INCONSISTENT_ONTOLOGY")),
          -- A refutation by the data-value check and an answer of the case search are proved on
          -- their own.
          ("lean_verified", toJson (refuted || open?.isSome || OFNQuery.classificationProved c verified)),
          ("engine", toJson engine),
          ("consistent", toJson h.consistent),
          ("classes", toJson h.classes),
          ("unsatisfiable", toJson h.unsatisfiable),
          ("subsumptions", toJson (h.subsumptions.map fun (a, b) => #[toJson a, toJson b])),
          ("equivalences", toJson h.equivalences),
          ("direct_parents", Json.mkObj (h.directParents.map fun (c, ps) => (c, toJson ps)))])
      | .error err =>
        Json.mkObj [("ok", toJson false), ("cmd", toJson "classify"), ("lean_verified", toJson false),
          ("error", toJson err)]

private def handleRealize (st : SessionState) : Json :=
  if !st.loaded then
    Json.mkObj [("ok", toJson false), ("error", toJson "no TBox loaded; call load_tbox first")]
  else
    match activeOntForServices st with
    | .error err =>
      Json.mkObj [("ok", toJson false), ("cmd", toJson "realize"), ("lean_verified", toJson false), ("error", toJson err)]
    | .ok (ont, _, guardCls?, bounded, c) =>
      let entries := fun (r : Classification.RealizationResult) =>
        [("consistent", toJson r.consistent), ("individuals", toJson r.individuals),
          ("entries", toJson (r.entries.map fun e => Json.mkObj [
            ("individual", toJson e.individual),
            ("all_types", toJson e.allTypes),
            ("direct_types", toJson e.directTypes)]))]
      if let some r := OFNQuery.realizeOpenData? c st.workers st.strategy st.swrlProfile then
        Json.mkObj ([
          ("ok", toJson true), ("cmd", toJson "realize"),
          ("verdict", toJson (if r.consistent then "REALIZED" else "INCONSISTENT_ONTOLOGY")),
          ("lean_verified", toJson true), ("mode", toJson "sroiqd-swrl-data-cegar"),
          ("engine", toJson "open-data-search")] ++ entries r)
      else
      let ic := OFNQuery.inexactConsistency c st.swrlProfile
      if ic == some (some false) then
        Json.mkObj [
          ("ok", toJson true), ("cmd", toJson "realize"),
          ("verdict", toJson "INCONSISTENT_ONTOLOGY"), ("lean_verified", toJson true),
          ("mode", toJson "sroiqd-swrl-data-cegar"), ("consistent", toJson false),
          ("individuals", toJson ([] : List IRI)), ("entries", toJson ([] : List Json))]
      else
      -- Exact for the ontology with its rules when `exact` holds
      -- (`Materialize.realizeLowered_correct`).
      let exact := Materialize.loweringExact c.ontology c.rules guardCls? bounded
      let real? := Materialize.realizeLowered c.ontology c.declarations c.rules ont guardCls?
        (st.swrlProfile == .boundedSuccessor) bounded st.workers st.strategy
      match real? with
      | some r =>
        if r.consistent && OFNQuery.consistencyUnproved st.swrlProfile ic then
        Json.mkObj [("ok", toJson true), ("cmd", toJson "realize"), ("verdict", toJson "UNKNOWN"),
          ("lean_verified", toJson false), ("reason", toJson OFNQuery.consistencyUnprovedReason)]
        else
        Json.mkObj ([
          ("ok", toJson true), ("cmd", toJson "realize"),
          ("verdict", toJson (if r.consistent then "REALIZED" else "INCONSISTENT_ONTOLOGY")),
          ("lean_verified", toJson exact)] ++ entries r)
      | none =>
        Json.mkObj [("ok", toJson false), ("cmd", toJson "realize"), ("lean_verified", toJson false),
          ("error", toJson "active ontology outside exact realization fragment")]

/-- One justification over the original axioms and rules after the bounded reduction. -/
private def boundedJustification (c : ResolvedOFNClosure) (justs : List Ontology)
    (holds : ResolvedOFNClosure → Except String Bool) : Except String Json :=
  let seed := (justs.head?.getD []).filter fun ax => c.ontology.contains ax
  (OFNQuery.shrinkJustification c seed holds).map fun (axs, rs) =>
    toJson [toJson (axs.map renderAxiom ++ rs.map renderSWRLRule)]

private def handleExplain (st : SessionState) (obj : Std.TreeMap.Raw String Json compare) : Json := Id.run do
  if !st.loaded then
    return Json.mkObj [("ok", toJson false), ("error", toJson "no TBox loaded; call load_tbox first")]
  let maxJ : Option Nat := match obj.get? "max_justifications" with
    | some (.str "all") => none
    | some (.num n) => some (if n.mantissa > 0 && n.exponent == 0 then n.mantissa.toNat else 5)
    | _ => some 5
  -- A justification search over the axioms and source rules
  -- (`Justification.explainRuleInconsistency_correct`, `Justification.explainRuleEntailment_correct`).
  let sourceAnswer := fun (kind holdsKey ifNot : String) (extra : List (String × Json))
      (res : Justification.Explained Justification.Source) =>
    Json.mkObj ([
      ("ok", toJson true), ("cmd", toJson "explain"), ("kind", toJson kind),
      ("verdict", toJson (if res.holds then "EXPLAINED" else ifNot)), ("lean_verified", toJson true),
      ("mode", toJson sourceSearchMode), (holdsKey, toJson res.holds),
      ("justification_count", toJson res.minimal.length),
      ("justifications", OFNQuery.encodeSourceJustifications res.minimal),
      ("justifications_complete", toJson res.complete)] ++ extra)
  match obj.get? "ofn" with
  | none | some .null =>
    let (ont, prov, guardCls?, bounded, c) ← match activeOntForServices st with
      | .ok r => pure r
      | .error err => return Json.mkObj [("ok", toJson false), ("cmd", toJson "explain"), ("lean_verified", toJson false), ("error", toJson err)]
    if !c.rules.isEmpty then
      if let some res := Justification.explainRuleInconsistency c.ontology c.declarations c.rules
          maxJ st.workers then
        return sourceAnswer "inconsistency" "inconsistent" "SATISFIABLE" [] res
    match Justification.explainInconsistencyRuntime ont maxJ with
    | some res =>
      -- The lowering found no inconsistency, but the exact check does: shrink against it.
      let ic := if res.holds then none else OFNQuery.inexactConsistency c st.swrlProfile
      if OFNQuery.consistencyUnproved st.swrlProfile ic then
        return Json.mkObj [("ok", toJson true), ("cmd", toJson "explain"), ("verdict", toJson "UNKNOWN"),
          ("lean_verified", toJson false), ("reason", toJson OFNQuery.consistencyUnprovedReason)]
      if ic == some (some false) then
        let refuted := fun (c' : ResolvedOFNClosure) =>
          match SWRL.decideOpenRules? c'.ontology
              (SWRL.collectNamedIndividuals c'.ontology c'.rules (SWRL.declaredInds c'.declarations))
              c'.rules with
          | .ok (some false, _) => Except.ok true
          | .ok _ => .ok false
          | .error e => .error e
        match boundedJustification c [c.ontology] refuted with
        | .ok j =>
          return Json.mkObj [
            ("ok", toJson true), ("cmd", toJson "explain"), ("kind", toJson "inconsistency"),
            ("verdict", toJson "EXPLAINED"), ("lean_verified", toJson false),
            ("mode", toJson "sroiqd-swrl-data-cegar"), ("inconsistent", toJson true),
            ("justification_count", toJson 1), ("justifications", j),
            ("justifications_complete", toJson false)]
        | .error err => return Json.mkObj [("ok", toJson false), ("cmd", toJson "explain"),
            ("lean_verified", toJson false), ("error", toJson err)]
      let verdict := if res.holds then "EXPLAINED" else "SATISFIABLE"
      let (count, justs) ← if !(bounded && res.holds) then
          pure (res.minimal.length,
            toJson (res.minimal.map fun J => toJson (renderSessionJust prov guardCls? J)))
        else
          match boundedJustification c res.minimal (fun c' =>
              (OFNQuery.decideResolvedWithRules c' st.workers st.strategy st.swrlProfile).map
                fun (sat, _) => !sat) with
          | .ok j => pure (1, j)
          | .error err => return Json.mkObj [("ok", toJson false), ("cmd", toJson "explain"), ("lean_verified", toJson false), ("error", toJson err)]
      return Json.mkObj [
        ("ok", toJson true), ("cmd", toJson "explain"), ("kind", toJson "inconsistency"),
        ("verdict", toJson verdict), ("lean_verified", toJson (c.rules.isEmpty || !res.holds)),
        ("inconsistent", toJson res.holds),
        ("justification_count", toJson count),
        ("justifications", justs),
        ("justifications_complete", toJson (res.complete && (c.rules.isEmpty || !res.holds)))]
    | none =>
      return Json.mkObj [("ok", toJson false), ("cmd", toJson "explain"), ("lean_verified", toJson false),
        ("error", toJson "active ontology outside exact justification fragment")]
  | some (.str qText) =>
    let qAx ← match parseQueryAxiom st.prefixes qText with
      | .ok a => pure a
      | .error err => return Json.mkObj [("ok", toJson false), ("error", toJson s!"OFN query parse error: {err}")]
    let (ont, prov, guardCls?, bounded, c) ← match activeOntForServices st (SWRL.axiomNamedInds qAx) with
      | .ok r => pure r
      | .error err => return Json.mkObj [("ok", toJson false), ("cmd", toJson "explain"), ("lean_verified", toJson false), ("error", toJson err)]
    if !c.rules.isEmpty then
      if let some res := Justification.explainRuleEntailment c.ontology c.declarations c.rules qAx
          maxJ st.workers then
        return sourceAnswer "entailment" "entailed" "NOT_ENTAILED" [("query", toJson qText)] res
    match Justification.explainEntailmentRuntime ont qAx maxJ with
    | some res =>
      let fail := fun (err : String) => Json.mkObj [("ok", toJson false), ("cmd", toJson "explain"), ("lean_verified", toJson false), ("error", toJson err)]
      let entailsQ := fun (c' : ResolvedOFNClosure) =>
        (OFNQuery.entailsResolvedWithRules c' qAx st.workers st.strategy st.swrlProfile).map
          fun (v, _) => v == .entailed
      -- After the bounded reduction, the verdict is the rule-aware one.
      let entailed ← if !bounded then pure res.holds else
        match entailsQ c with
        | .ok e => pure e
        | .error err => return fail err
      let verdict := if entailed then "EXPLAINED" else "NOT_ENTAILED"
      let (count, justs) ← if !bounded then
          pure (res.minimal.length,
            toJson (res.minimal.map fun J => toJson (renderSessionJust prov guardCls? J)))
        else if !entailed then pure (0, toJson ([] : List Json))
        else
          match boundedJustification c res.minimal entailsQ with
          | .ok j => pure (1, j)
          | .error err => return fail err
      return Json.mkObj [
        ("ok", toJson true), ("cmd", toJson "explain"), ("kind", toJson "entailment"),
        ("query", toJson qText), ("verdict", toJson verdict), ("lean_verified", toJson (c.rules.isEmpty || !entailed)),
        ("entailed", toJson entailed),
        ("justification_count", toJson count),
        ("justifications", justs),
        ("justifications_complete", toJson (res.complete && (c.rules.isEmpty || !entailed)))]
    | none =>
      return Json.mkObj [("ok", toJson false), ("cmd", toJson "explain"), ("lean_verified", toJson false),
        ("error", toJson "query/ontology outside exact justification fragment")]
  | some _ =>
    return Json.mkObj [("ok", toJson false), ("error", toJson "explain field 'ofn' must be a string")]

/-- Whether the fast DL-safe check applies: rules present, a profile other than
    `bounded-successor` (decided only by its reduction) and no custom search limits. -/
private def fastPathApplies (st : SessionState) (obj : Std.TreeMap.Raw String Json compare) : Bool :=
  st.loaded && !st.rules.isEmpty && st.swrlProfile != .boundedSuccessor && noCustomLimits obj

/-- The cached consistency of the active state, computing and storing it when unknown. -/
private def ensureConsistent (st : SessionState) : SessionState × Option Bool × Bool :=
  match st.consistent with
  | some b => (st, some b, st.consistentByDataCegar)
  | none =>
    let (st, cRes) := ensurePrepared st
    match cRes with
    | .error _ => (st, none, false)
    | .ok c =>
      if Classifiers.isOntologyInconsistentBySat c.ontology then
        ({ st with consistent := some false, consistentByDataCegar := false, witnesses := [] }, some false, false)
      else if !SWRL.concreteGroundingExact c.ontology c.rules &&
          SWRL.rulesRealSafeBuiltins c.rules &&
          !c.rules.any SWRL.SWRLRule.hasTemporalBuiltin then
        let declInds := c.declarations.filterMap fun d =>
          if d.kind == .namedIndividual then some d.iri else none
        let inds := SWRL.collectNamedIndividuals c.ontology c.rules declInds
        match SWRL.decideOpenRules? c.ontology inds c.rules with
        | .ok (some sat, _) => ({ st with consistent := some sat, consistentByDataCegar := true, witnesses := [] }, some sat, true)
        | _ =>
          let (r, w) := OFNQuery.consistentBySWRLFastWitness? c
          ({ st with consistent := r, consistentByDataCegar := false, witnesses := w.toList }, r, false)
      else
        let (r, w) := OFNQuery.consistentBySWRLFastWitness? c
        ({ st with consistent := r, consistentByDataCegar := false, witnesses := w.toList }, r, false)

/-- `query` with the fast DL-safe reduction on the cached prepared closure and consistency, as
    `sabrina-query` decides rule ontologies; the general path runs when it is undecided. -/
private def handleQueryCached (st : SessionState) (obj : Std.TreeMap.Raw String Json compare) :
    SessionState × Json := Id.run do
  -- Fast certified lower bound from RL + SWRL incremental DRed state
  if let some rl := st.rlState then
    if let some (.str qText) := obj.get? "ofn" then
      if let .ok qAx := parseQueryAxiom st.prefixes qText then
        if rl.checkClash.isSome then
          return ({ st with consistent := some false }, Json.mkObj [
            ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
            ("verdict", toJson "INCONSISTENT_ONTOLOGY"), ("lean_verified", toJson true),
            ("mode", toJson "rl-incremental")])
        else if st.consistent == some true then
          if let some rf := IncrementalRL.RLFact.ofAxiom? qAx then
            if (rl.queryFact rf).isSome then
              return (st, Json.mkObj [
                ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
                ("verdict", toJson "ENTAILED"), ("lean_verified", toJson true),
                ("mode", toJson "rl-incremental")])
  if !fastPathApplies st obj then return (st, handleQuery st obj)
  let some (.str qText) := obj.get? "ofn" | return (st, handleQuery st obj)
  let .ok qAx := parseQueryAxiom st.prefixes qText | return (st, handleQuery st obj)
  let (st, cRes) := ensurePrepared st
  let .ok c := cRes | return (st, handleQuery st obj)
  -- Open data sources: route through data-aware CEGAR (`entailsFastDataCegar_sound`).
  if !SWRL.concreteGroundingExact c.ontology c.rules &&
      SWRL.rulesRealSafeBuiltins c.rules &&
      !c.rules.any SWRL.SWRLRule.hasTemporalBuiltin then
    let declInds := c.declarations.filterMap fun d =>
      if d.kind == .namedIndividual then some d.iri else none
    if let some v := SWRL.entailsFastDataCegar? c.ontology c.rules declInds qAx then
      let st' := match v with
        | .inconsistent => { st with consistent := some false, consistentByDataCegar := true }
        | _ => { st with consistent := some true, consistentByDataCegar := true }
      return (st', Json.mkObj [
        ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
        ("verdict", toJson (verdictName v)), ("lean_verified", toJson true),
        ("mode", toJson "sroiqd-swrl-data-cegar"),
        ("decision_basis", toJson "sroiqd-swrl-data-cegar-v1")])
  let (st, cons?, isDC) := ensureConsistent st
  let fast := fun (v : InclusionVerdict) => Json.mkObj [
    ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
    ("verdict", toJson (verdictName v)), ("lean_verified", toJson !st.consistentUnproved),
    ("mode", toJson (if isDC then "sroiqd-swrl-data-cegar" else "sroiqd-swrl-fast")),
    ("decision_basis", toJson (if isDC then "sroiqd-swrl-data-cegar-v1" else "sroiqd-swrl-dl-safe-reduction-v1"))]
  match cons? with
  | some false => return (st, fast .inconsistent)
  | some true =>
    if let some rl := st.rlState then
      if let some rf := IncrementalRL.RLFact.ofAxiom? qAx then
        if (rl.queryFact rf).isSome then
          return (st, Json.mkObj [
            ("ok", toJson true), ("cmd", toJson "query"), ("query", toJson qText),
            ("verdict", toJson "ENTAILED"), ("lean_verified", toJson true),
            ("mode", toJson "rl-incremental")])
    let (v?, newWs) := OFNQuery.entailsBySWRLFastPool? c qAx (knownConsistent := true) (witnesses := st.witnesses)
    let st' := if newWs.isEmpty then st else { st with witnesses := (newWs ++ st.witnesses).take 8 }
    if let some v := v? then
      return (st', fast v)
    return (st', handleQuery st' obj)
  | none => return (st, handleQuery st obj)

/-- `check_consistency` answered from the cache when the fast check has decided it. -/
private def handleCheckConsistencyCached (st : SessionState)
    (obj : Std.TreeMap.Raw String Json compare) : SessionState × Json :=
  if let some rl := st.rlState then
    if rl.checkClash.isSome then
      ({ st with consistent := some false }, Json.mkObj [
        ("ok", toJson true), ("cmd", toJson "check_consistency"),
        ("verdict", toJson "INCONSISTENT_ONTOLOGY"), ("lean_verified", toJson true),
        ("mode", toJson "rl-incremental")])
    else if !fastPathApplies st obj then handleCheckConsistency st obj else
      match ensureConsistent st with
      | (st', some sat, isDC) => (st', Json.mkObj [
          ("ok", toJson true), ("cmd", toJson "check_consistency"),
          ("verdict", toJson (if sat then "SATISFIABLE" else "INCONSISTENT_ONTOLOGY")),
          ("lean_verified", toJson !st'.consistentUnproved),
          ("mode", toJson (if isDC then "sroiqd-swrl-data-cegar" else "sroiqd-swrl"))])
      | (st', none, _) => handleCheckConsistency st' obj (skipFastCheck := true)
  else if !fastPathApplies st obj then handleCheckConsistency st obj else
  match ensureConsistent st with
  | (st', some sat, isDC) => (st', Json.mkObj [
      ("ok", toJson true), ("cmd", toJson "check_consistency"),
      ("verdict", toJson (if sat then "SATISFIABLE" else "INCONSISTENT_ONTOLOGY")),
      ("lean_verified", toJson !st'.consistentUnproved),
      ("mode", toJson (if isDC then "sroiqd-swrl-data-cegar" else "sroiqd-swrl"))])
  | (st', none, _) => handleCheckConsistency st' obj (skipFastCheck := true)

private def handleStatus (st : SessionState) : Json :=
  let (dCls, dRel) := match st.elState with
    | some inc => (inc.derivedCls.size, inc.derivedRel.size)
    | none => (0, 0)
  Json.mkObj [
    ("ok", toJson true),
    ("cmd", toJson "status"),
    ("loaded", toJson st.loaded),
    ("id", toJson st.tboxId),
    ("mode", toJson (currentMode st)),
    ("tbox_axioms", toJson st.baseOnt.length),
    ("active_abox_count", toJson st.aboxByName.length),
    ("derived_cls_count", toJson dCls),
    ("derived_rel_count", toJson dRel),
    ("swrl_rules", toJson st.rules.length),
    ("consistency_cached", match st.consistent with | some b => toJson b | none => Json.null),
    ("model_cached", toJson !st.witnesses.isEmpty),
    ("witness_pool_size", toJson st.witnesses.length),
    ("workers", toJson st.workers)] |>.mergeObj (Json.mkObj (profileFields st))

def run (_args : List String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut st : SessionState := {}
  repeat do
    let line ← stdin.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then continue
    let j ← match Json.parse trimmed with
      | .ok v => pure v
      | .error err =>
        stdout.putStrLn (Json.mkObj [("ok", toJson false), ("error", toJson s!"JSON parse error: {err}")]).compress
        stdout.flush
        continue
    let obj ← match j.getObj? with
      | .ok o => pure o
      | .error err =>
        stdout.putStrLn (Json.mkObj [("ok", toJson false), ("error", toJson s!"expected JSON object: {err}")]).compress
        stdout.flush
        continue
    let cmd := match obj.get? "cmd" with | some (.str s) => s | _ => ""
    match cmd with
    | "quit" | "exit" =>
      stdout.putStrLn (Json.mkObj [("ok", toJson true), ("cmd", toJson "quit")]).compress
      stdout.flush
      break
    | "load_tbox" =>
      let (st', resp) := handleLoadTBox obj
      -- A failed load keeps the previously loaded session.
      if resp.getObjValAs? Bool "ok" |>.toOption |>.getD false then st := st'
      stdout.putStrLn resp.compress
      stdout.flush
    | "assert" =>
      let (st', resp) := handleAssert st obj
      st := st'
      stdout.putStrLn resp.compress
      stdout.flush
    | "retract" =>
      let (st', resp) := handleRetract st obj
      st := st'
      stdout.putStrLn resp.compress
      stdout.flush
    | "query" =>
      let (st', resp) := handleQueryCached st obj
      st := st'
      stdout.putStrLn (withAnswerSemantics st "query" obj resp).compress
      stdout.flush
    | "check_consistency" =>
      let (st', resp) := handleCheckConsistencyCached st obj
      st := st'
      stdout.putStrLn (withAnswerSemantics st "check_consistency" obj resp).compress
      stdout.flush
    | "classify" =>
      stdout.putStrLn (withAnswerSemantics st "classify" obj (handleClassify st)).compress
      stdout.flush
    | "realize" =>
      stdout.putStrLn (withAnswerSemantics st "realize" obj (handleRealize st)).compress
      stdout.flush
    | "explain" =>
      stdout.putStrLn (withAnswerSemantics st "explain" obj (handleExplain st obj)).compress
      stdout.flush
    | "status" =>
      stdout.putStrLn (handleStatus st).compress
      stdout.flush
    | other =>
      stdout.putStrLn (Json.mkObj [("ok", toJson false), ("error", toJson s!"unknown command '{other}'")]).compress
      stdout.flush
  return 0

end Sabrina.CLI.SessionMain
