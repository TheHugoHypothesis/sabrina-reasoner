import Sabrina.CLI.Response
import Sabrina.CLI.MemoryLimit
import Sabrina.CLI.DataQuery
import Sabrina.CLI.SROIQDQuery
import Sabrina.CLI.OFNQuery
import Sabrina.CLI.ImportCatalog
import Sabrina.Frontend.IO.RDF.StreamingXML
import Sabrina.Engines.Saturation.Run
import Sabrina.Kernel.SaturationCompleteness
import Sabrina.Observability.Trace
import Sabrina.Observability.Memory
import Sabrina.Procedures.Validation.StrictTypedOWL2DL

namespace Sabrina.CLI.Query

open Lean
private def solveJSON (j : Json) (cliStrict : Bool := false)
    (extraLib : List (Sabrina.OWL2.IRI × String) := [])
    (cliSWRL : Sabrina.OWL2.SWRLProfile := .dlSafe) : UInt32 × Json :=
  let version : Option Json := j.getArr?.toOption.bind fun fields => fields[0]?
  match version with
  | some (.str format) =>
    if format == DataQuery.requestFormat then DataQuery.run j
    else if format == SROIQDQuery.requestFormat then SROIQDQuery.run j
    else if format == OFNQuery.requestFormat then OFNQuery.run j cliStrict extraLib cliSWRL
    else if format == OFNQuery.classifyFormat then OFNQuery.runClassify j cliStrict extraLib cliSWRL
    else if format == OFNQuery.realizeFormat then OFNQuery.runRealize j cliStrict extraLib cliSWRL
    else if format == OFNQuery.materializeFormat then OFNQuery.runMaterialize j cliStrict extraLib cliSWRL
    else if format == OFNQuery.explainFormat then OFNQuery.runExplain j cliStrict extraLib cliSWRL
    else (2, decline "UNSUPPORTED" [("reason", toJson s!"unsupported request format: {format}")])
  | _ => (2, decline "UNSUPPORTED" [("reason", toJson "expected a JSON array starting with a request format")])

private structure CliConfig where
  strictOwl2DL : Bool := false
  swrlProfile : Sabrina.OWL2.SWRLProfile := .dlSafe
  extraLib : List (Sabrina.OWL2.IRI × String) := []
  classifyInput : Option String := none
  summaryOnly : Bool := false
  profilePairs : Bool := false
  workers : Nat := 8
  materializeInput : Option String := none
  explainInput : Option String := none
  explainQuery : Option String := none
  maxJustifications : Option Nat := some 5
  outputPath : Option String := none
  outputFormat : Option Sabrina.OWL2.Materialize.OutputFormat := none
  matOpts : Sabrina.OWL2.Materialize.MaterializeOptions := {}
  saturationInput : Option String := none
  strategy : Sabrina.Strategy := {}
  trace : Bool := false
  /-- The memory budget in bytes: `none` for nearly all that is free, `some 0` for no budget. -/
  memory : Option Nat := none

private def parseCliArgs (args : List String) : IO (Except String CliConfig) := do
  let mut cfg : CliConfig := {}
  let mut rest := args
  -- `--strategy` picks the base preset and `--budget` items apply on top, in any flag order.
  let mut preset : Sabrina.Strategy := {}
  let mut budgets : List String := []
  while !rest.isEmpty do
    match rest with
    | "--strict-owl2dl" :: tail =>
      cfg := { cfg with strictOwl2DL := true }
      rest := tail
    | "--dl-profile" :: name :: tail =>
      match Sabrina.OWL2.DLProfile.ofName? name with
      | some p => cfg := { cfg with strictOwl2DL := p.isStrict }
      | none => return .error s!"unknown --dl-profile '{name}' (expected one of {Sabrina.OWL2.DLProfile.names})"
      rest := tail
    | "--swrl-profile" :: name :: tail =>
      match Sabrina.OWL2.SWRLProfile.ofName? name with
      | some p => cfg := { cfg with swrlProfile := p }
      | none => return .error s!"unknown --swrl-profile '{name}' (expected one of {Sabrina.OWL2.SWRLProfile.names})"
      rest := tail
    | "--catalog" :: path :: tail =>
      match ← ImportCatalog.loadOasisCatalog (System.FilePath.mk path) with
      | .ok lib => cfg := { cfg with extraLib := cfg.extraLib ++ lib }
      | .error err => return .error err
      rest := tail
    | "--import-dir" :: dir :: tail =>
      match ← ImportCatalog.loadImportDir (System.FilePath.mk dir) with
      | .ok lib => cfg := { cfg with extraLib := cfg.extraLib ++ lib }
      | .error err => return .error err
      rest := tail
    | "--classify" :: path :: tail =>
      cfg := { cfg with classifyInput := some path }
      rest := tail
    | "--saturation-report" :: path :: tail =>
      cfg := { cfg with saturationInput := some path }
      rest := tail
    | "--summary-only" :: tail =>
      cfg := { cfg with summaryOnly := true }
      rest := tail
    | "--profile-pairs" :: tail =>
      cfg := { cfg with profilePairs := true }
      rest := tail
    | "--workers" :: nStr :: tail =>
      match nStr.toNat? with
      | some n => cfg := { cfg with workers := max 1 n }
      | none => return .error s!"expected natural number for --workers, got '{nStr}'"
      rest := tail
    | "--materialize" :: path :: tail =>
      cfg := { cfg with materializeInput := some path }
      rest := tail
    | "--explain" :: path :: tail =>
      cfg := { cfg with explainInput := some path }
      rest := tail
    | "--query" :: qText :: tail =>
      cfg := { cfg with explainQuery := some qText }
      rest := tail
    | "--max-justifications" :: nStr :: tail =>
      match nStr, nStr.toNat? with
      | "all", _ => cfg := { cfg with maxJustifications := none }
      | _, some n => cfg := { cfg with maxJustifications := some n }
      | _, none => return .error s!"expected natural number or 'all' for --max-justifications, got '{nStr}'"
      rest := tail
    | "-o" :: path :: tail | "--output" :: path :: tail =>
      cfg := { cfg with outputPath := some path }
      rest := tail
    | "--format" :: fmtStr :: tail =>
      match Sabrina.OWL2.Materialize.OutputFormat.ofString? fmtStr with
      | some f => cfg := { cfg with outputFormat := some f }
      | none => return .error s!"unsupported --format '{fmtStr}' (expected: ofn, ttl, rdfxml)"
      rest := tail
    | "--inferred-only" :: tail =>
      cfg := { cfg with matOpts := { cfg.matOpts with includeAsserted := false } }
      rest := tail
    | "--types-only" :: tail =>
      cfg := { cfg with matOpts := { cfg.matOpts with
        includeObjectPropertyAssertions := false, includeDataPropertyAssertions := false } }
      rest := tail
    | "--strategy" :: name :: tail =>
      match Sabrina.Strategy.preset? name with
      | some s => preset := s
      | none => return .error s!"unknown --strategy '{name}' (expected one of: {", ".intercalate Sabrina.Strategy.presetNames})"
      rest := tail
    | "--memory" :: size :: tail =>
      match MemoryLimit.parse size with
      | .ok n => cfg := { cfg with memory := some n }
      | .error err => return .error err
      rest := tail
    | "--trace" :: tail =>
      cfg := { cfg with trace := true }
      rest := tail
    | "--budget" :: spec :: tail =>
      budgets := budgets ++ [spec]
      rest := tail
    | "--all-inferred" :: tail =>
      cfg := { cfg with matOpts := { cfg.matOpts with includeAllSubClass := true, includeAllTypes := true,
                                                        includeAllSubObjectProperties := true,
                                                        includeAllSubDataProperties := true } }
      rest := tail
    | flag :: _ =>
      return .error s!"unknown or incomplete CLI flag: {flag} (supported: --dl-profile <owl2-dl|owl2-dl-strict>, --strict-owl2dl, --swrl-profile <dl-safe|bounded-successor|swrltab>, --catalog <path>, --import-dir <dir>, --classify <in>, --saturation-report <in>, --summary-only, --profile-pairs, --workers <n>, --materialize <in>, --explain <in>, --query <ofn>, --max-justifications <n|all>, -o <out>, --format <ofn|ttl|rdfxml>, --inferred-only, --all-inferred, --types-only, --strategy <preset>, --budget <key=value,...>, --memory <size|none>, --trace)"
    | [] => break
  let mut strategy := preset
  for spec in budgets do
    match strategy.applyBudgets spec with
    | .ok s => strategy := s
    | .error err => return .error err
  return .ok { cfg with strategy }

/-- Diagnostic for the saturation graph (untrusted, not used for answers): saturate every named
    class of the normalized ontology and report how many are neither critical nor clashed.
    With `-o`, write `class<TAB>status<TAB>subsumers` lines for comparison with a reference
    classification. -/
private def runSaturationReport (inPath : String) (cfg : CliConfig) : IO UInt32 := do
  let tStart ← IO.monoMsNow
  let docText ← try
      IO.FS.readFile (System.FilePath.mk inPath)
    catch e =>
      return ← MemoryLimit.say 2 (decline "UNSUPPORTED" [("reason", toJson s!"failed to read '{inPath}': {e}")])
  let tRead ← IO.monoMsNow
  let closure ← match Sabrina.OWL2.RDF.StreamingXML.resolveImportClosureAutoFast docText cfg.extraLib cfg.strictOwl2DL cfg.strictOwl2DL cfg.workers with
    | .ok r => pure r
    | .error err =>
      return ← MemoryLimit.say 2 (decline "UNSUPPORTED" [("reason", toJson s!"parse/import error: {err}")])
  if cfg.strictOwl2DL then
    if let some err := Sabrina.Observability.timed "strict_typing"
        (fun _ => Sabrina.OWL2.StrictTyping.diagnoseStrictTypedOWL2DLWithRules
          closure.declarations closure.annotationAxioms closure.ontology closure.rules)
        (fun r => [("ok", .bool r.isNone)]) then
      return ← MemoryLimit.say 2 (decline "UNSUPPORTED" [("reason", toJson err)])
  let classes := Sabrina.OWL2.Classification.collectNamedClasses closure.ontology closure.declarations
  let signature : Std.HashSet Sabrina.OWL2.IRI := classes.foldl (·.insert ·) {}
  let t0 ← IO.monoMsNow
  let absorbed := Sabrina.OWL2.RoleAbsorption.absorbOntology closure.ontology
  let some (_, prob) := Sabrina.OWL2.Normalize.normalizeWithDefs absorbed
    | return ← MemoryLimit.say 2 (decline "UNSUPPORTED" [("reason", toJson "normalization failed")])
  let t1 ← IO.monoMsNow
  let abox := Sabrina.OWL2.SatGraph.aboxSeeds prob
  let core := Sabrina.OWL2.Interned.CoreTBox.build prob
    (.top :: classes.map (fun a => .lit a true) ++ abox.concepts)
  let nConcepts := core.table.concepts.size
  let t2 ← IO.monoMsNow
  let (named, res, aboxStatus) := Sabrina.OWL2.SatGraph.runWithABox core classes abox
  let nNodes := res.state.rep.size
  let t3 ← IO.monoMsNow
  let blockers := Sabrina.OWL2.SatGraph.completenessBlockers prob ++
    (if closure.rules.isEmpty then [] else ["swrl_rules"]) ++
    (if aboxStatus.incomplete && !aboxStatus.inconsistent then ["individuals_not_certified"] else [])
  let certCore :=
    if blockers.isEmpty && !aboxStatus.inconsistent then
      Sabrina.OWL2.SatGraph.Verification.certifyCoreProblem core
    else false
  let certClosed :=
    if blockers.isEmpty && !aboxStatus.inconsistent then
      Sabrina.OWL2.SatGraph.Verification.certifySatClosedStrict core res.state res.critical
    else false
  let t4 ← IO.monoMsNow
  let mut nonCritical := 0
  let mut clashed := 0
  let mut unrepresented := 0
  let mut lines : Array String := #[]
  for (a, i?) in named do
    let some (i, v) := i?.bind (fun i => res.state.nodeOf[i]?.map (i, ·))
      | unrepresented := unrepresented + 1
        if cfg.outputPath.isSome then lines := lines.push s!"{a}\tunrepresented\t"
        continue
    -- An inconsistent knowledge base makes every class unsatisfiable.
    let isClash := res.state.clashed.getD v false || aboxStatus.inconsistent
    -- Without a consistent, fully handled knowledge base no node is complete.
    let isCrit := res.critical.getD v false || !blockers.isEmpty
    if isClash then clashed := clashed + 1
    else if !isCrit then nonCritical := nonCritical + 1
    if cfg.outputPath.isSome then
      let st := if isClash then "clashed" else if isCrit then "critical" else "complete"
      let subs := Sabrina.OWL2.SatGraph.subsumers core res signature i
      lines := lines.push s!"{a}\t{st}\t{" ".intercalate (subs.toList.mergeSort (· ≤ ·))}"
  if let some outP := cfg.outputPath then
    IO.FS.writeFile (System.FilePath.mk outP) ("\n".intercalate lines.toList ++ "\n")
  let t5 ← IO.monoMsNow
  MemoryLimit.say 0 (Json.mkObj [
    ("format", toJson "sabrina-saturation-report-v1"),
    ("classes", toJson named.size), ("non_critical", toJson nonCritical),
    ("clashed", toJson clashed), ("unrepresented", toJson unrepresented),
    ("saturation_certified", toJson (certCore && certClosed)), ("certified_core", toJson certCore),
    ("certified_closed", toJson certClosed),
    ("ignored_problem_features", toJson (Sabrina.OWL2.SatGraph.omittedFeatures prob ++
      (if closure.rules.isEmpty then [] else ["swrl_rules"]))), ("concepts", toJson nConcepts), ("nodes", toJson nNodes),
    ("completeness_blocked_by", toJson blockers),
    ("inconsistent", toJson aboxStatus.inconsistent), ("individuals", toJson abox.individuals.size),
    ("critical_individuals_by_reason", toJson (aboxStatus.criticalReasons.map fun (k, m) => s!"{k}:{m}")),
    ("ms_read", toJson (tRead - tStart)), ("ms_parse", toJson (t0 - tRead)),
    ("ms_normalize", toJson (t1 - t0)), ("ms_intern", toJson (t2 - t1)),
    ("ms_saturate", toJson (t3 - t2)), ("ms_certify", toJson (t4 - t3)),
    ("ms_write", toJson (t5 - t4)), ("ms_total", toJson (t5 - tStart)),
    ("scoped_witnesses", toJson res.state.scopedNodes.size),
    ("direct_critical_by_reason", toJson res.reasons),
    ("direct_critical_detail", toJson (Id.run do
      let mut byRsn : Std.HashMap Nat Nat := {}
      for r in res.directReason do
        if r != 99 then byRsn := byRsn.alter r (fun o => some (o.getD 0 + 1))
      return ((byRsn.toList.toArray.qsort (fun a b => a.2 > b.2)).toList).map
        fun (r, k) => s!"{r}:{k}")),
    ("open_disjunction_shapes", toJson (Id.run do
      let mut byShape : Std.HashMap String Nat := {}
      for (d, k) in res.openDisjunctions.toList do
        let sh := Sabrina.OWL2.SatGraph.shape (core.table.concepts.getD d .top)
        byShape := byShape.alter sh (fun o => some (o.getD 0 + k))
      return ((byShape.toList.toArray.qsort (fun a b => a.2 > b.2)).toList.take 6).map
        fun (sh, k) => s!"{k} {sh}"))])

def run (args : List String) : IO UInt32 := do
  let cfg ← match ← parseCliArgs args with
    | .ok res => pure res
    | .error err =>
      return ← MemoryLimit.say 2 (decline "UNSUPPORTED" [("reason", toJson err)])
  if cfg.trace then Sabrina.Observability.setEnabled true
  MemoryLimit.watch cfg.memory
  Sabrina.Observability.setOneShot
  if let some inPath := cfg.saturationInput then
    return ← runSaturationReport inPath cfg
  if let some inPath := cfg.classifyInput then
    let docText ← try
        Sabrina.Observability.stageIO "read" (IO.FS.readFile (System.FilePath.mk inPath))
          (fun t => [("bytes", .nat t.utf8ByteSize)])
      catch e =>
        return ← MemoryLimit.say 2 (decline "UNSUPPORTED" [("reason", toJson s!"failed to read '{inPath}': {e}")])
    let (code, outJson) := OFNQuery.runClassifyDocument inPath docText
      cfg.extraLib cfg.strictOwl2DL cfg.workers cfg.summaryOnly cfg.profilePairs cfg.strategy
      cfg.swrlProfile
    return ← MemoryLimit.say code outJson
  if let some inPath := cfg.explainInput then
    let docText ← try
        Sabrina.Observability.stageIO "read" (IO.FS.readFile (System.FilePath.mk inPath))
          (fun t => [("bytes", .nat t.utf8ByteSize)])
      catch e =>
        return ← MemoryLimit.say 2 (decline "UNSUPPORTED" [("reason", toJson s!"failed to read '{inPath}': {e}")])
    let (code, outJson) := OFNQuery.runExplainDocument inPath docText cfg.explainQuery
      cfg.extraLib cfg.strictOwl2DL cfg.maxJustifications cfg.swrlProfile
    return ← MemoryLimit.say code outJson
  if let some inPath := cfg.materializeInput then
    let docText ← try
        Sabrina.Observability.stageIO "read" (IO.FS.readFile (System.FilePath.mk inPath))
          (fun t => [("bytes", .nat t.utf8ByteSize)])
      catch e =>
        return ← MemoryLimit.say 2 (decline "UNSUPPORTED" [("reason", toJson s!"failed to read '{inPath}': {e}")])
    let fmt := match cfg.outputFormat, cfg.outputPath with
      | some f, _ => f
      | none, some outP => Sabrina.OWL2.Materialize.OutputFormat.fromPath outP
      | none, none => Sabrina.OWL2.Materialize.OutputFormat.fromPath inPath
    let (code, metaJson, rendered?) :=
      OFNQuery.runMaterializeDocument inPath docText cfg.extraLib cfg.strictOwl2DL fmt cfg.matOpts cfg.workers
        cfg.strategy cfg.swrlProfile
    match rendered?, cfg.outputPath with
    | some txt, some outP =>
      try
        IO.FS.writeFile (System.FilePath.mk outP) txt
      catch e =>
        return ← MemoryLimit.say 2 (decline "UNSUPPORTED" [("reason", toJson s!"failed to write '{outP}': {e}")])
      let outJson := match metaJson.getObj? with
        | .ok obj => Json.mkObj (("output_path", toJson outP) :: obj.toList)
        | .error _ => metaJson
      return ← MemoryLimit.say code outJson
    | some txt, none =>
      Sabrina.Observability.beginAnswer
      IO.print txt
      return code
    | none, _ =>
      return ← MemoryLimit.say code metaJson
  let input ← (← IO.getStdin).readToEnd
  let (code, result) := match Json.parse input with
    | .ok j => solveJSON j cfg.strictOwl2DL cfg.extraLib cfg.swrlProfile
    | .error reason => (2, decline "UNSUPPORTED" [("reason", toJson reason)])
  MemoryLimit.say code result

end Sabrina.CLI.Query
