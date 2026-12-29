import Sabrina.CLI.Decide
import Sabrina.CLI.MemoryLimit
import Sabrina.CLI.LiveRoutes
import Sabrina.CLI.SQWRL
import Sabrina.CLI.Reading
import Sabrina.CLI.SWRLProfiles
import Sabrina.CLI.OFNQuery
import Sabrina.Frontend.IO.RDF.StreamingXML
import Sabrina.Procedures.Validation.StrictTypedOWL2DL
import Proofs.CLI.Routes
import Proofs.Services.Explain.Justification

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

    SWRL rules go through the same profile preparation (`prepareSWRLProfile`) and decision routes
    (`Sabrina.CLI.Decide`) as the one-shot `sabrina-query`. Answers of the two live engines are
    checked again against the active document (`Sabrina.CLI.LiveRoutes`).

    Runs in `el-incremental` mode (true incremental delta propagation + DRed
    justification-tracked retraction) whenever the compiled TBox is in `EL++`
    and active assertions are ground `ABoxFact`s, and seamlessly uses cached
    TBox/RBox + ⊥-locality module extraction (`sroiqd-cached` mode) for full
    `SROIQ(D)` ontologies/assertions. -/

namespace Sabrina.CLI.SessionMain

open Lean Sabrina.OWL2 Sabrina.OWL2.FunctionalSyntax Sabrina.OWL2.Normalize
open Sabrina.OWL2.SROIQD Sabrina.OWL2.Profile Sabrina.OWL2.EL Sabrina.OWL2.IncrementalABox
open Sabrina.ALC (InclusionVerdict roleClosure)
open Sabrina.CLI.Common (checkRoleRestrictions)

/-- What is cached for the active document, rebuilt after every assert and retract. It keeps the
    split into loaded axioms and assertions, so that answers of the live engines apply to it. -/
private structure Prepared (base : Ontology) (tboxText : String) where
  /-- The active document with the session's SWRL profile applied. -/
  c : ResolvedOFNClosure
  abox : List Asserted
  ontology_eq : c.ontology = base ++ assertedAxioms abox
  /-- When the active document is still the unchanged self-contained `.ofn` TBox text, a proof of
      `ReadsText tboxText c`. -/
  textProof : Proved (ReadsText tboxText c) := .no
  /-- Computed by the first answer of the live RL engine. -/
  names : Thunk { l : List IRI // l = rlNames c }
  /-- Consistency, once a request needed it, with the mode of the route that decided it. -/
  consistent : Option (ConsAnswer c × String) := none
  /-- Pool of models found by the fast rule check (capped at 8). -/
  models : List (KeptModel c) := []

private def baseClosure (decls : List EntityDecl) (ont : Ontology) (rules : List SWRL.SWRLRule) :
    ResolvedOFNClosure :=
  { prefixes := [], declarations := decls, annotationAxioms := [], ontology := ont, rules := rules }

private structure SessionState where
  loaded : Bool := false
  tboxId : String := ""
  tboxText : String := ""
  prefixes : PrefixMap := []
  declarations : List EntityDecl := []
  baseOnt : Ontology := []
  rules : List SWRL.SWRLRule := []
  tboxTextProof : Proved (ReadsText tboxText (baseClosure declarations baseOnt rules)) := .no
  baseIndex : Option ModuleExtraction.LocalityIndex := none
  elBase : Option (ELBase baseOnt) := none
  elState : Option IncrementalState := none
  rlState : Option IncrementalRL.RLDRedState := none
  -- Active ABox assertions stored by caller string ID → (numeric Tag, Axiom)
  nextTag : Nat := 1
  aboxByName : List Asserted := []
  /-- Assertions the EL engine does not hold. -/
  sroiqdOnlyCount : Nat := 0
  strict : Bool := false
  swrlProfile : SWRLProfile := .dlSafe
  workers : Nat := 8
  strategy : Strategy := {}
  /-- What was read as an unknown datatype, in the document, the assertions and the current question. -/
  unread : Unread := []
  /-- Original axioms and rules before rewriting invalid datatype restrictions, for `explain`. -/
  originals : Originals := {}
  /-- Emptied when the active document changes and rebuilt by the next request, so a batch of
      asserts and retracts costs nothing here. -/
  prepared : Option (Prepared baseOnt tboxText) := none

private def SessionState.setPrepared (st : SessionState) (p : Prepared st.baseOnt st.tboxText) : SessionState :=
  { st with prepared := some p }

/-- The EL engine holds this assertion: a plain fact without auxiliary names. -/
private def elFact? (st : SessionState) (ax : Axiom) : Option ABoxFact :=
  match st.elBase with
  | some B => (aboxFact? ax).filter (plainFact B)
  | none => none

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

private def natField (obj : Std.TreeMap.Raw String Json compare) (key : String) : Option Nat :=
  match obj.get? key with
  | some (.num n) => if n.mantissa > 0 && n.exponent == 0 then some n.mantissa.toNat else none
  | _ => none

private def parseLimitsField (obj : Std.TreeMap.Raw String Json compare) (p : Problem) : Limits :=
  let limits := Limits.forProblem p
  { limits with
    worlds := (natField obj "max_worlds").getD limits.worlds
    visits := (natField obj "max_steps").getD limits.visits }

private def currentMode (st : SessionState) : String :=
  if st.elState.isSome && st.sroiqdOnlyCount == 0 && st.rules.isEmpty then "el-incremental" else "sroiqd-cached"

/-- The active ontology and rules as a resolved closure, for the shared CLI pipeline. -/
private def activeClosure (st : SessionState) : ResolvedOFNClosure :=
  { prefixes := st.prefixes, declarations := st.declarations, annotationAxioms := [],
    ontology := st.baseOnt ++ assertedAxioms st.aboxByName, rules := st.rules }

/-- The prepared document, from the cache when it is filled (SWRLTab expansion uses the active
    ontology as its base). -/
private def prepare (st : SessionState) : Except String (Prepared st.baseOnt st.tboxText) :=
  match st.prepared with
  | some p => .ok p
  | none => match hprep : prepareSWRLProfile st.swrlProfile (activeClosure st) st.workers with
    | .error err => .error err
    | .ok (c, _) =>
      if h : c.ontology = st.baseOnt ++ assertedAxioms st.aboxByName then
        let textProof : Proved (ReadsText st.tboxText c) :=
          if hab : st.aboxByName.isEmpty = true then
            if hno : (!(st.swrlProfile == .swrltab && (activeClosure st).rules.any SWRL.SWRLTab.hasMetaBuiltin)) = true then
              st.tboxTextProof.imp fun htxt => by
                have hceq := prepareSWRLProfile_eq hno hprep
                have hnil := List.isEmpty_iff.mp hab
                rcases htxt with ⟨doc, hr, himp, ho, hru, hd⟩
                refine ⟨doc, hr, himp, ?_, ?_, ?_⟩
                · rw [hceq]; simp [activeClosure, baseClosure, hnil, assertedAxioms, ho]
                · rw [hceq]; exact hru
                · rw [hceq]; exact hd
            else .no
          else .no
        .ok { c, abox := st.aboxByName, ontology_eq := h, textProof, names := .mk fun _ => ⟨_, rfl⟩ }
      else .error "the SWRL profile changed the ontology"

private def profileFields (st : SessionState) : List (String × Json) :=
  profileScopeFields st.strict st.swrlProfile ++
    [realSemanticsField st.swrlProfile (activeClosure st)] ++ dataClosedFields (activeClosure st)

/-! ## Responses -/

private def said (cmd : String) (fields : List (String × Json)) : List (String × Json) :=
  ("ok", toJson true) :: ("cmd", toJson cmd) :: fields

/-- An answer about the document `c`: the verdict and the label come from the claim. -/
private def answerJson (st : SessionState) (c : ResolvedOFNClosure)
    (textProof : Proved (ReadsText st.tboxText c)) (cmd : String) (cl : Claim)
    (p : Proved cl.Holds) (fields : List (String × Json))
    (hcl : cl.closure? = some c := by rfl) : Json :=
  let ⟨cl', p'⟩ : (cl' : Claim) × Proved cl'.Holds :=
    if st.unread.isEmpty && textProof.verified then
      ⟨.ofText st.tboxText cl, (textProof.and p).imp fun ⟨htxt, h⟩ => ⟨⟨c, hcl, htxt⟩, h⟩⟩
    else ⟨cl, p⟩
  Json.mkObj (said cmd (verdictFields cl' p' ++ answerFields p'.verified
    (fields ++ realSemanticsField st.swrlProfile c :: dataClosedFields c ++
      documentValidityFields c ++ unreadFields st.unread)))

private def unknownJson (cmd reason : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (said cmd (declinedFields "UNKNOWN" ++ ("reason", toJson reason) :: fields))

private def unsupportedJson (cmd reason : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("ok", toJson false) :: ("cmd", toJson cmd) :: declinedFields "UNSUPPORTED" ++
    ("reason", toJson reason) :: fields)

/-- A service request that could not be served. -/
private def errorJson (cmd err : String) : Json :=
  Json.mkObj [("ok", toJson false), ("cmd", toJson cmd), withdrawn, ("error", toJson err)]

private def notLoaded : Json :=
  Json.mkObj [("ok", toJson false), ("error", toJson "no TBox loaded; call load_tbox first")]

/-- No `max_worlds` / `max_steps` in the request: the complete engines may decide. -/
private def noCustomLimits (obj : Std.TreeMap.Raw String Json compare) : Bool :=
  (obj.get? "max_worlds").isNone && (obj.get? "max_steps").isNone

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
  let pc ← match parseClosureWithTextProof ofnText lib strict strict workers with
    | .ok r => pure r
    | .error err => return fail s!"parse/import error: {err}"
  -- SQWRL queries are not axioms (see `Sabrina.CLI.SQWRL`).
  let sq := Sabrina.CLI.dropSQWRLQueries pc.closure
  let closure1 := sq.1
  let nSQWRL := sq.2
  let tp1 : Proved (ReadsText ofnText closure1) :=
    if hn : nSQWRL = 0 then pc.textProof.imp fun h => by
      show ReadsText ofnText (Sabrina.CLI.dropSQWRLQueries pc.closure).1
      rw [dropSQWRLQueries_eq_of_zero hn]; exact h
    else .no
  if strict then
    if let some err := Sabrina.Observability.timed "strict_typing"
        (fun _ => StrictTyping.diagnoseStrictTypedOWL2DLWithRules closure1.declarations
          closure1.annotationAxioms closure1.ontology closure1.rules)
        (fun r => [("ok", .bool r.isNone)]) then
      return fail err
  let rd := readDocumentWithOriginals strict closure1
  let closure := rd.1
  let unread := rd.2.1
  let originals := rd.2.2
  let tp2 : Proved (ReadsText ofnText closure) :=
    if hu : unread = [] then
      tp1.imp fun h => by
        show ReadsText ofnText (readDocumentWithOriginals strict closure1).1
        rw [readDocumentWithOriginals_eq_of_empty hu]; exact h
    else .no
  let prefixes := closure.prefixes
  let ont := closure.ontology
  let tboxTP : Proved (ReadsText ofnText (baseClosure closure.declarations ont closure.rules)) :=
    tp2.imp fun ⟨doc, hr, himp, ho, hru, hd⟩ => ⟨doc, hr, himp, ho, hru, hd⟩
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
  let mut elBase : Option (ELBase ont) := none
  if frag == .el && closure.rules.isEmpty then
    if let some B := ELBase.build ont then
      let mut rules : Sabrina.ALC.RoleTheory := []
      let mut chains : List RoleChains.Chain := []
      for ax in B.axs do
        match ax with
        | .roleSub r s => rules := ⟨(r, false), (s, false)⟩ :: rules
        | .roleChain r1 r2 s => chains := RoleChains.Chain.named [r1, r2] s :: chains
        | _ => pure ()
      if !RoleChains.checkInferredRank rules chains then
        return ({}, Json.mkObj [("ok", toJson false), ("error", toJson "no validated rank for this role hierarchy")])
      elBase := some B
      elState := some (IncrementalState.init (compileEL B.axs))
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
  let st : SessionState := {
    loaded := true
    tboxId := id
    tboxText := ofnText
    prefixes := prefixes
    declarations := closure.declarations
    baseOnt := ont
    rules := closure.rules
    tboxTextProof := tboxTP
    baseIndex := some (ModuleExtraction.LocalityIndex.build ont)
    elBase := elBase
    elState := elState
    rlState := rlState
    nextTag := 1
    aboxByName := []
    sroiqdOnlyCount := 0
    strict := strict
    swrlProfile := swrlProfile
    workers := workers
    strategy := strategy
    unread := unread
    originals := originals
  }
  let res := Json.mkObj [
    ("ok", toJson true),
    ("cmd", toJson "load_tbox"),
    ("id", toJson id),
    ("tbox_axioms", toJson ont.length),
    ("swrl_rules", toJson closure.rules.length),
    ("fragment", toJson frag.name),
    ("mode", toJson (currentMode st)),
    ("ignored_sqwrl_queries", toJson nSQWRL)] |>.mergeObj
      (Json.mkObj (profileFields st ++ (unreadFields unread).filter (·.1 == "warnings")))
  return (st, res)

private def handleAssert (st : SessionState) (obj : Std.TreeMap.Raw String Json compare) : SessionState × Json := Id.run do
  if !st.loaded then
    return (st, Json.mkObj [("ok", toJson false), ("error", toJson "no TBox loaded; call load_tbox first")])
  let some (.str ofnText) := obj.get? "ofn" | return (st, Json.mkObj [
    ("ok", toJson false), ("error", toJson "assert requires string field 'ofn'")])
  let ax ← match parseQueryAxiom st.prefixes ofnText with
    | .ok a => pure a
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("error", toJson s!"OFN assertion parse error: {err}")])
  let origAx := ax
  let (ax, bad) := readAxiom st.strict origAx
  let tag := st.nextTag
  let name := match obj.get? "id" with | some (.str s) => s | _ => s!"a{tag}"
  -- If an assertion with the same name already exists, reject to keep provenance unique
  if st.aboxByName.any (fun (n, _, _) => n == name) then
    return (st, Json.mkObj [("ok", toJson false), ("error", toJson s!"assertion id '{name}' already exists; retract it first")])
  let aboxByName := (name, tag, ax) :: st.aboxByName
  let mut st' := { st with
    nextTag := tag + 1, aboxByName, unread := st.unread ++ bad,
    originals := st.originals.addAxiom ax origAx }
  let mut deltaDerived : Nat := 0
  let mut consistentOpt : Option Bool := none
  match st'.elState, elFact? st' ax with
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
  st' := { st' with prepared := none }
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
  match st'.elState, elFact? st' ax with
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
        -- Retraction keeps individuals the fact introduced; a contradiction derived from them is
        -- recomputed from the remaining facts.
        let (rl', inv, red) := rl.retractId tag
        let rl' := if rl'.clashProof.isNone then rl' else
          rlRebuild (activeClosure st') st'.baseOnt remaining
        invalidated := inv
        rederived := red
        if rl'.clashProof.isSome then consistentOpt := some false
        st' := { st' with rlState := some rl' }
  st' := { st' with prepared := none }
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

/-! ## Consistency and queries -/

/-- Contradictions of the live RL engine, checked for the active document. A stored proof that no
    longer checks is ignored. -/
private def liveClash (st : SessionState) (p : Prepared st.baseOnt st.tboxText) :
    Option (Proved (Claim.consistency p.c false).Holds) :=
  st.rlState.bind fun rl => rlClash p.names.get p.ontology_eq rl

/-- Consistency by the live engines, with the mode and the certificate. -/
private def liveConsistency (st : SessionState) (p : Prepared st.baseOnt st.tboxText) :
    Option (ConsAnswer p.c × String × List (String × Json)) :=
  let el? := if st.sroiqdOnlyCount != 0 then none else
    if hr : p.c.rules.isEmpty = true then
      match st.elBase, st.elState with
      | some B, some inc => (elConsistency (isEmpty_nil hr) p.ontology_eq B inc).map fun (a, ev) =>
          (a, "el-incremental", [("certificate", match ev with
            | .inl m => encodeABoxModel m
            | .inr pf => encodeABoxProof pf)])
      | _, _ => none
    else none
  el? <|> (liveClash st p).map fun h => (⟨false, h⟩, "rl-incremental", [])

/-- Consistency of a document with rules: saturation of the ontology alone, the search over
    unasserted data values, the fast rule check, and classification when that is undecided. Also
    the models found. -/
private def consistencyRuled (st : SessionState) (c : ResolvedOFNClosure) :
    Outcome (ConsAnswer c) × List (KeptModel c) :=
  let prof := st.swrlProfile
  let fallback := fun (_ : Unit) => match consRules c st.workers st.strategy prof with
    | .ok (a, _) => (settleConsistency prof a "classification-consistency", [])
    | .error err => (.unsupported err, [])
  -- `bounded-successor` is decided only by its reduction, which runs inside classification.
  if prof == .boundedSuccessor then fallback () else
  match baseInconsistent c with
  | some h => (.answered ⟨false, h⟩ "base-saturation-inconsistent", [])
  | none => match consUnasserted c prof with
    | some a => (.answered a "sroiqd-swrl-data-cegar", [])
    | none => match consFast c with
      | .ok (some (a, models)) => (settleConsistency prof a "sroiqd-swrl", models)
      | _ => fallback ()

/-- Consistency of a document without rules: the classification engines, and the bounded search
    when they cannot decide or the request sets limits. The last component is a declined reply. -/
private def consistencyFree (st : SessionState) (p : Prepared st.baseOnt st.tboxText) (hr : p.c.rules = [])
    (obj : Std.TreeMap.Raw String Json compare) :
    Except Json (ConsAnswer p.c × String × List (String × Json)) := Id.run do
  let cmd := "check_consistency"
  let some ⟨(_, prob), hn⟩ := withEq (normalizeWithDefs p.c.ontology)
    | return .error (unsupportedJson cmd "active ontology outside normalized SROIQ(D)")
  let byClassification := fun (_ : Unit) => (consClassify p.c hr st.workers st.strategy).map
    fun a => (a, "classification-consistency", [("engine", toJson "hybrid-fast")])
  if let some err := checkRoleRestrictions prob then
    -- Lenient profile: the classification engines' certificates do not need simple roles.
    if !st.strict then if let some r := byClassification () then return .ok r
    return .error (unsupportedJson cmd err)
  if noCustomLimits obj then if let some r := byClassification () then return .ok r
  let limits := parseLimitsField obj prob
  match (proposeCheckedWithVisits prob limits).1 with
  | some ⟨ev, hev⟩ => return .ok (⟨ev.isModel, .yes (consistency_evidence hr hn hev)⟩,
      "sroiqd-cached", [("certificate", encodeSROIQDEvidence limits ev)])
  | none => return .error (unknownJson cmd "SROIQ(D) consistency search hit limits"
      [("mode", toJson "sroiqd-cached")])

private def handleCheckConsistency (st : SessionState)
    (obj : Std.TreeMap.Raw String Json compare) : SessionState × Json := Id.run do
  if !st.loaded then return (st, notLoaded)
  let cmd := "check_consistency"
  let p ← match prepare st with
    | .ok p => pure p
    | .error err => return (st, unsupportedJson cmd err)
  let reply := fun (a : ConsAnswer p.c) (mode : String) (extra : List (String × Json))
      (models : List (KeptModel p.c)) =>
    (st.setPrepared { p with consistent := some (a, mode), models := models },
      answerJson st p.c p.textProof cmd (.consistency p.c a.1) a.2 (("mode", toJson mode) :: extra))
  if let some (a, mode, extra) := liveConsistency st p then return reply a mode extra p.models
  if hr : p.c.rules.isEmpty = true then
    match consistencyFree st p (isEmpty_nil hr) obj with
    | .ok (a, mode, extra) => return reply a mode extra p.models
    | .error r => return (st.setPrepared p, r)
  else
    if let some (a, mode) := p.consistent then return reply a mode [] p.models
    match consistencyRuled st p.c with
    | (.answered a mode, models) => return reply a mode [] (models ++ p.models)
    | (.unknown reason, _) => return (st.setPrepared p, unknownJson cmd reason)
    | (.unsupported reason, _) => return (st.setPrepared p, unsupportedJson cmd reason)

/-- A query on a document without rules: the live EL state, then the ⊥-module. -/
private def queryFree (st : SessionState) (p : Prepared st.baseOnt st.tboxText) (hr : p.c.rules = [])
    (q : Axiom) (shown : String × Json) (obj : Std.TreeMap.Raw String Json compare) : Json := Id.run do
  let cmd := "query"
  let say := fun (a : QueryAnswer p.c q) (mode : String) (extra : List (String × Json)) =>
    answerJson st p.c p.textProof cmd (.query p.c q a.1) a.2 (shown :: ("mode", toJson mode) :: extra)
  if st.sroiqdOnlyCount == 0 then
    if let (some B, some inc) := (st.elBase, st.elState) then
      match elQuery hr p.ontology_eq B inc q with
      | some (.inconsistent a pf) => return say a "el-incremental" [("certificate", encodeABoxProof pf)]
      | some (.refuted a cm pf) => return say a "el-incremental" [("certificate",
          Json.mkObj [("counterexample", encodeABoxModel cm), ("inclusion", encodeABoxProof pf)])]
      | some (.independent a cm m) => return say a "el-incremental" [("certificate",
          Json.mkObj [("counterexample", encodeABoxModel cm), ("inclusion", encodeABoxModel m)])]
      | some (.entailed h pf) =>
        let extra := [("certificate", encodeABoxProof pf)]
        -- `ENTAILED` says that the document is consistent too, once that is known.
        match p.consistent with
        | some (⟨true, hs⟩, _) => return say ⟨.entailed, (h.and hs).imp fun h =>
            ⟨(satC_free hr _ []).mpr ((satC_free hr [] []).mp (h.2.mp rfl)), h.1⟩⟩ "el-incremental" extra
        | _ =>
          let fields := shown :: ("mode", toJson "el-incremental") ::
            ("consistency_checked", toJson false) :: extra
          return answerJson st p.c p.textProof cmd (.entailment p.c q) h fields
      | none => pure ()
  if let some h := liveClash st p then
    return say ⟨.inconsistent, h.imp fun h => query_inconsistent (not_satC h)⟩ "rl-incremental" []
  if let (some rl, some (⟨true, hs⟩, _)) := (st.rlState, p.consistent) then
    if let some a := rlEntailed p.names.get p.ontology_eq rl q (hs.imp fun h => h.mp rfl) then
      return say a "rl-incremental" []
  -- The ⊥-local module of the active ontology for the query
  let ⟨qp, hm⟩ : { x : QueryProfile × Sig //
      ModuleExtraction.ValidBotModule p.c.ontology (axiomSig q) x.1.extractedModule x.2 } :=
    match st.baseIndex with
    | some baseIdx =>
      let idx := if p.abox.isEmpty then baseIdx else baseIdx.extend (assertedAxioms p.abox)
      ⟨(_, _), profileQueryWithIndex_module idx p.c.ontology q⟩
    | none => ⟨(_, _), profileQueryFast_module p.c.ontology q⟩
  let byModule := fun (_ : Unit) =>
    (queryModule p.c hr q qp.1.extractedModule hm st.workers st.strategy).map fun (a, engine) =>
      say a "consistency-reduction" [("engine", toJson engine)]
  let orUnsupported := fun (r : Except String Json) => match r with
    | .ok r => r
    | .error err => unsupportedJson cmd err [shown]
  let some ⟨(defs, prob), hn⟩ := withEq (normalizeWithDefs qp.1.extractedModule)
    | return unsupportedJson cmd "active ontology outside normalized SROIQ(D)" [shown]
  let some ⟨incs, hq⟩ := withEq (queryToInclusions defs q) | return orUnsupported (byModule ())
  for i in incs do
    if let some err := checkRoleRestrictions (inclusionProblem prob i) then
      if !st.strict then if let .ok r := byModule () then return r
      return unsupportedJson cmd err [shown]
  if noCustomLimits obj then if let .ok r := byModule () then return r
  let limits := parseLimitsField obj prob
  match searchQuery hr hm hn incs hq limits with
  | .found a evidence =>
    let encode := fun (ev : InclusionEvidence) => Json.mkObj [
      ("counterexample", encodeSROIQDEvidence limits ev.counterexample),
      ("inclusion", encodeSROIQDEvidence limits ev.inclusion)]
    let cert := match evidence with
      | [e1, e2] => Json.mkObj [("forward", encode e1), ("backward", encode e2)]
      | _ => toJson (evidence.head?.map encode)
    return say a "sroiqd-cached" [("module_axioms", toJson qp.1.moduleAxiomCount), ("certificate", cert)]
  | .undecided => return unknownJson cmd "SROIQ(D) search hit limits" [shown, ("mode", toJson "sroiqd-cached")]
  | .rejected => return Json.mkObj (("ok", toJson false) :: shown :: declinedFields "REJECTED")
  | .outside => return orUnsupported (byModule ())

private def queryJson {c : ResolvedOFNClosure} {q : Axiom} (st : SessionState)
    (tp : Proved (ReadsText st.tboxText c)) (a : QueryAnswer c q)
    (shown : String × Json) (mode : String) (extra : List (String × Json) := []) : Json :=
  answerJson st c tp "query" (.query c q a.1) a.2 (shown :: ("mode", toJson mode) :: extra)

private def settledJson {c : ResolvedOFNClosure} {q : Axiom} (st : SessionState)
    (tp : Proved (ReadsText st.tboxText c)) (consistent : Bool)
    (a : QueryAnswer c q) (shown : String × Json) (mode : String) (extra : List (String × Json)) :
    Json :=
  match settleQuery st.swrlProfile consistent a mode with
  | .answered a mode => queryJson st tp a shown mode extra
  | .unknown reason => unknownJson "query" reason [shown]
  | .unsupported reason => unsupportedJson "query" reason [shown]

private def inconsistentAnswer {c : ResolvedOFNClosure} (q : Axiom)
    (h : Proved (Claim.consistency c false).Holds) : QueryAnswer c q :=
  ⟨.inconsistent, h.imp fun h => query_inconsistent (not_satC h)⟩

/-- Entailment by rule-aware consistency. -/
private def queryByConsistency (st : SessionState) (c : ResolvedOFNClosure)
    (tp : Proved (ReadsText st.tboxText c)) (q : Axiom)
    (shown : String × Json) (consistent : Bool) : Json :=
  match queryByRules c q st.workers st.strategy st.swrlProfile consistent with
  | .answered a engine =>
    queryJson st tp a shown "consistency-reduction" [("engine", toJson engine)]
  | .unknown reason => unknownJson "query" reason [shown]
  | .unsupported reason => unsupportedJson "query" reason [shown]

/-- A query on a document with rules, after its consistency was decided as far as possible;
    reuses the models found so far. -/
private def queryKnown (st : SessionState) (p : Prepared st.baseOnt st.tboxText) (q : Axiom)
    (shown : String × Json) : SessionState × Json :=
  match p.consistent with
  | some (⟨false, h⟩, mode) =>
    (st.setPrepared p, queryJson st p.textProof (inconsistentAnswer q h) shown mode)
  | none => (st.setPrepared p, queryByConsistency st p.c p.textProof q shown false)
  | some (⟨true, h⟩, _) =>
    let hs : Proved (SatC p.c) := h.imp fun h => h.mp rfl
    match st.rlState.bind fun rl => rlEntailed p.names.get p.ontology_eq rl q hs with
    | some a => (st.setPrepared p, queryJson st p.textProof a shown "rl-incremental")
    | none =>
      -- The exact search has run already (`queryRuled`); the fast check would repeat it.
      if openEligible p.c st.swrlProfile then
        (st.setPrepared p, queryByConsistency st p.c p.textProof q shown true) else
      let (a?, models) := queryFast p.c q (some hs) p.models
      let st' := st.setPrepared { p with models := (models ++ p.models).take 8 }
      match a? with
      | some a => (st', settledJson st p.textProof true a shown "sroiqd-swrl-fast"
          [("decision_basis", toJson "sroiqd-swrl-dl-safe-reduction-v1")])
      | none => (st', queryByConsistency st p.c p.textProof q shown true)

private def queryRuled (st : SessionState) (p : Prepared st.baseOnt st.tboxText) (q : Axiom)
    (shown : String × Json) : SessionState × Json :=
  if st.swrlProfile == .boundedSuccessor then
    (st.setPrepared p, queryByConsistency st p.c p.textProof q shown false)
  else match liveClash st p with
  | some h => queryKnown st { p with consistent := some (⟨false, h⟩, "rl-incremental") } q shown
  | none =>
    match if openEligible p.c st.swrlProfile then queryOpen p.c q else none with
    | some a => (st.setPrepared p, queryJson st p.textProof a shown "sroiqd-swrl-data-cegar"
        [("decision_basis", toJson "sroiqd-swrl-data-cegar-v1")])
    | none =>
      if p.consistent.isSome then queryKnown st p q shown else
      match consistencyRuled st p.c with
      | (.answered a mode, models) =>
        queryKnown st { p with consistent := some (a, mode), models := models ++ p.models } q shown
      | _ => queryKnown st p q shown

private def handleQuery (st : SessionState) (obj : Std.TreeMap.Raw String Json compare) :
    SessionState × Json := Id.run do
  if !st.loaded then return (st, notLoaded)
  let some (.str qText) := obj.get? "ofn" | return (st, Json.mkObj [
    ("ok", toJson false), ("error", toJson "query requires string field 'ofn'")])
  let q ← match parseQueryAxiom st.prefixes qText with
    | .ok a => pure a
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("error", toJson s!"OFN query parse error: {err}")])
  let shown := ("query", toJson qText)
  let (q, bad) := readAxiom st.strict q
  let known := st.unread
  let st := { st with unread := known ++ bad }
  let (st, resp) := match prepare st with
    | .error err => (st, unsupportedJson "query" err [shown])
    | .ok p =>
      if hr : p.c.rules.isEmpty = true then
        (st.setPrepared p, queryFree st p (isEmpty_nil hr) q shown obj)
      else queryRuled st p q shown
  return ({ st with unread := known }, resp)

/-! ## Services -/

private def handleClassify (st : SessionState) (_ : Std.TreeMap.Raw String Json compare) :
    SessionState × Json := Id.run do
  if !st.loaded then return (st, notLoaded)
  let cmd := "classify"
  let p ← match prepare st with
    | .ok p => pure p
    | .error err => return (st, errorJson cmd err)
  let c := p.c
  let result : Outcome (ClassesAnswer c) :=
    if hr : c.rules.isEmpty = true then
      match classesFast c (isEmpty_nil hr) st.workers false st.strategy with
      | some a => .answered a "hybrid-fast"
      | none => .unsupported "ontology outside exact classification fragment"
    else classifyRuled c (fun h => hr (by simp [h])) st.workers false st.strategy st.swrlProfile
  let resp := match result with
    | .answered a engine =>
      let h := a.1.hier
      answerJson st c p.textProof cmd (.classification c a.1) a.2 [
        ("engine", toJson engine),
        ("consistent", toJson h.consistent),
        ("classes", toJson h.classes),
        ("unsatisfiable", toJson h.unsatisfiable),
        ("subsumptions", toJson (h.satSubsumptions.map fun (a, b) => #[toJson a, toJson b])),
        ("equivalences", toJson h.equivalences),
        ("direct_parents", Json.mkObj (h.directParents.map fun (c, ps) => (c, toJson ps)))]
    | .unknown reason => unknownJson cmd reason
    | .unsupported reason => errorJson cmd reason
  return (st.setPrepared p, resp)

private def handleRealize (st : SessionState) (_ : Std.TreeMap.Raw String Json compare) :
    SessionState × Json := Id.run do
  if !st.loaded then return (st, notLoaded)
  let cmd := "realize"
  let p ← match prepare st with
    | .ok p => pure p
    | .error err => return (st, errorJson cmd err)
  let resp := match realizeDoc p.c st.workers st.strategy st.swrlProfile with
    | .answered (a, bounded) engine =>
      let r := a.1
      answerJson st p.c p.textProof cmd (.realization p.c r) a.2 ([
        ("engine", toJson engine),
        ("consistent", toJson r.consistent), ("individuals", toJson r.individuals),
        ("entries", toJson (r.entries.map fun e => Json.mkObj [
          ("individual", toJson e.individual),
          ("all_types", toJson e.allTypes),
          ("direct_types", toJson e.directTypes)]))] ++
        if bounded then [("rule_reduction", toJson "bounded-successor")] else [])
    | .unknown reason => unknownJson cmd reason
    | .unsupported reason => errorJson cmd reason
  return (st.setPrepared p, resp)

private def handleExplain (st : SessionState) (obj : Std.TreeMap.Raw String Json compare) :
    SessionState × Json := Id.run do
  if !st.loaded then return (st, notLoaded)
  let cmd := "explain"
  let maxJ : Option Nat := match obj.get? "max_justifications" with
    | some (.str "all") => none
    | _ => some ((natField obj "max_justifications").getD 5)
  let q? ← match obj.get? "ofn" with
    | none | some .null => pure none
    | some (.str text) => match parseQueryAxiom st.prefixes text with
      | .ok q => pure (some (q, text))
      | .error err => return (st, Json.mkObj [("ok", toJson false), ("error", toJson s!"OFN query parse error: {err}")])
    | some _ => return (st, Json.mkObj [("ok", toJson false), ("error", toJson "explain field 'ofn' must be a string")])
  let bad : Unread := (q?.map fun (q, _) => (readAxiom st.strict q).2).getD []
  let q? := q?.map fun (q, text) => ((readAxiom st.strict q).1, text)
  let known := st.unread
  let st := { st with unread := known ++ bad }
  let p ← match prepare st with
    | .ok p => pure p
    | .error err => return ({ st with unread := known }, errorJson cmd err)
  let c := p.c
  let shown := fun {A : Type} (s : Shown A) (engine : String) => [
    ("engine", toJson engine), ("justification_count", toJson s.count),
    ("justifications", s.justifications), ("justifications_complete", toJson s.complete)] ++
    (if s.bounded then [("rule_reduction", toJson "bounded-successor")] else [])
  let resp := match q? with
    | none => match explainInconsistencyDoc c maxJ st.workers st.strategy st.swrlProfile st.originals with
      | .answered s engine => answerJson st c p.textProof cmd (.explainInconsistency c s.answer.1) s.answer.2
          (("kind", toJson "inconsistency") :: ("inconsistent", toJson s.answer.1.holds) :: shown s engine)
      | .unknown reason => unknownJson cmd reason
      | .unsupported reason => errorJson cmd reason
    | some (q, text) => match explainEntailmentDoc c q maxJ st.workers st.strategy st.swrlProfile st.originals with
      | .answered s engine => answerJson st c p.textProof cmd (.explainEntailment c q s.answer.1) s.answer.2
          (("kind", toJson "entailment") :: ("query", toJson text) ::
            ("entailed", toJson s.answer.1.holds) :: shown s engine)
      | .unknown reason => unknownJson cmd reason [("query", toJson text)]
      | .unsupported reason => errorJson cmd reason
  return ({ st.setPrepared p with unread := known }, resp)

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
    ("consistency_cached", match st.prepared with
      | some { consistent := some (⟨b, _⟩, _), .. } => toJson b
      | _ => Json.null),
    ("model_cached", toJson ((st.prepared.map (·.models.length)).getD 0 != 0)),
    ("witness_pool_size", toJson ((st.prepared.map (·.models.length)).getD 0)),
    ("workers", toJson st.workers)] |>.mergeObj (Json.mkObj (profileFields st))

/-- Answer one request line; the flag says that the session goes on. -/
private def respond (st : SessionState) (line : String) : SessionState × Json × Bool :=
  let fail := fun (err : String) =>
    (st, Json.mkObj [("ok", toJson false), ("error", toJson err)], true)
  match Json.parse line with
  | .error err => fail s!"JSON parse error: {err}"
  | .ok j => match j.getObj? with
    | .error err => fail s!"expected JSON object: {err}"
    | .ok obj =>
      let go := fun (r : SessionState × Json) => (r.1, r.2, true)
      match obj.get? "cmd" with
      | some (.str "quit") | some (.str "exit") =>
        (st, Json.mkObj [("ok", toJson true), ("cmd", toJson "quit")], false)
      | some (.str "load_tbox") =>
        let (st', resp) := handleLoadTBox obj
        -- A failed load keeps the previously loaded session.
        let ok := (resp.getObjValAs? Bool "ok").toOption.getD false
        (if ok then st' else st, resp, true)
      | some (.str "assert") => go (handleAssert st obj)
      | some (.str "retract") => go (handleRetract st obj)
      | some (.str "query") => go (handleQuery st obj)
      | some (.str "check_consistency") => go (handleCheckConsistency st obj)
      | some (.str "classify") => go (handleClassify st obj)
      | some (.str "realize") => go (handleRealize st obj)
      | some (.str "explain") => go (handleExplain st obj)
      | some (.str "status") => (st, handleStatus st, true)
      | some (.str other) => fail s!"unknown command '{other}'"
      | _ => fail "unknown command ''"

/-- The responses of a new session to `lines`. -/
def replies (lines : List String) : List Json :=
  let rec go (st : SessionState) : List String → List Json
    | [] => []
    | line :: rest => match respond st line with
      | (st, resp, true) => resp :: go st rest
      | (_, resp, false) => [resp]
  go {} lines

/-- One request per line, one answer per line. `--memory <size|none>` sets the memory budget of the process; when it is
used up, the request gets the answer `UNKNOWN` and the session ends. -/
def run (args : List String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let say := fun (code : UInt32) (answer : Json) => do
    let answer ← MemoryLimit.note code answer
    Sabrina.Observability.beginAnswer
    stdout.putStrLn answer.compress
    stdout.flush
    Sabrina.Observability.endAnswer
  match args with
  | [] => MemoryLimit.watch none
  | ["--memory", size] => match MemoryLimit.parse size with
    | .ok n => MemoryLimit.watch (some n)
    | .error err => say 2 (decline "UNSUPPORTED" [("reason", toJson err)]); return 2
  | _ =>
    say 2 (decline "UNSUPPORTED" [("reason", toJson "unknown or incomplete CLI flag (supported: --memory <size|none>)")])
    return 2
  let mut st : SessionState := {}
  repeat do
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    let (st', resp, more) := respond st line
    st := st'
    say (if isUnknown resp then 2 else 0) resp
    if !more then break
  return 0

end Sabrina.CLI.SessionMain
