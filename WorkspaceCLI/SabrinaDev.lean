import Sabrina.CLI.Query
import Sabrina.Procedures.Classification.CoupledClassifier
import Sabrina.Observability.Trace

/-!
# `sabrina-dev`: developer diagnostics

Nothing here produces answers. Each mode either drives the normal certified pipeline with
tracing on, or runs the untrusted saturation-coupled search on one class to show why it does
or does not finish.

```
sabrina-dev stages <file> [sabrina-query flags]   stage timings of a classification (JSON lines on stderr)
sabrina-dev materialize <file> [flags]            same for --materialize (output discarded unless -o)
sabrina-dev saturation <file> [-o <tsv>]          global saturation report (critical classes, timings)
sabrina-dev critical <file> [--limit n]           named classes the saturation leaves critical
sabrina-dev class <file> <class IRI> [--steps n]  coupled search for one class at escalating budgets
sabrina-dev certify <file>                         which closure checks reject the base saturation
sabrina-dev critabox <file>                        critical-ABox model candidates and why their grafts fail
sabrina-dev pair <file> <A IRI> <B IRI>            SAT search and refutation prover on A ⊓ ¬B at growing budgets
sabrina-dev concepts <file> <id>...                print interned concepts by id
sabrina-dev paths <file> [--sat]                   role-chain automaton and path-fact diagnostics
sabrina-dev realfree <file> [catalog]              axioms that keep answers from carrying over to owl:real semantics
sabrina-dev elnorm <file>                          EL++ normalization of the EL axioms: fold vs. freshness-check time
sabrina-dev parse <file> [options]                 the parsed document in a canonical sorted form (parser tests)
sabrina-dev graph <file> [options]                 the RDF graph of a Turtle or RDF/XML document as N-Triples
sabrina-dev render <file> --to ofn|ttl|rdfxml|nt   read with the CLI's reader, write with the --materialize writer
```

`parse` and `graph` take `--format auto|ofn|rdfxml|turtle` (default `auto`) and `--base <IRI>`
(the IRI relative IRIs resolve against, for RDF). `parse` also takes `--reader fast|reference`:
`fast` (default) is the reader the CLI uses (`resolveImportClosureAutoFast`, lenient, with the
streaming RDF/XML decoder); `reference` is `parseDocument` for OFN and the reference RDF reader
plus `mapRDFGraph` for RDF; `--annotations` adds annotation axioms. Neither touches a reasoner.
An input the reader rejects prints `ERROR <message>` and exits with 1.

`critabox` reads optional environment variables: `SABRINA_DEV_INDS="a;b"` (individuals' nodes and
nominal labels in the grafted model), `SABRINA_DEV_PAIRS="A|B;C|D"` (pair queries on the grafted
base) and `SABRINA_DEV_CLASSES="A;B"` (single classes at growing budgets on the grafted base; when
set, the seeded models and the full per-class run are skipped).
-/

namespace Sabrina.Dev

open Lean
open Sabrina.OWL2
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.RoleAbsorption
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification
open Sabrina.OWL2.SatGraph.Coupled
open Sabrina.OWL2.Classifiers

private def usage : String :=
  "usage:\n" ++
  "  sabrina-dev stages <file> [sabrina-query flags]\n" ++
  "  sabrina-dev materialize <file> [sabrina-query flags]\n" ++
  "  sabrina-dev saturation <file> [-o <tsv>]\n" ++
  "  sabrina-dev elnorm <file>\n" ++
  "  sabrina-dev critical <file> [--limit <n>]\n" ++
  "  sabrina-dev class <file> <class IRI> [--steps <n>]\n" ++
  "  sabrina-dev certify <file>\n" ++
  "  sabrina-dev critabox <file>\n" ++
  "  sabrina-dev pair <file> <A IRI> <B IRI>\n" ++
  "  sabrina-dev concepts <file> <id>...\n" ++
  "  sabrina-dev paths <file> [--sat]\n" ++
  "  sabrina-dev parse <file> [--reader fast|reference] [--format auto|ofn|rdfxml|turtle] [--base <IRI>] [--annotations]\n" ++
  "  sabrina-dev graph <file> [--format auto|rdfxml|turtle] [--base <IRI>]"

/-- Print one diagnostic event as a JSON line on stdout. -/
private def line (name : String) (fields : List (String × Json)) : IO Unit := do
  IO.println (Json.mkObj (("dev", Json.str name) :: fields)).compress
  (← IO.getStdout).flush

private def timedIO {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure f
  let t1 ← IO.monoMsNow
  return (r, t1 - t0)

private def satStr : SatSearchRes → String
  | .sat g => s!"sat ({g.rep.size} local nodes)"
  | .clashed => "clashed"
  | .incomplete => "incomplete"

/-- Parse `path`, normalize it and run the global saturation as the coupled classifier does,
    report its size and timings, and continue with the named classes, core and saturation. -/
private def withSaturated (path : String)
    (k : {p : SROIQD.Problem} → List IRI → CoreTBox p → Result → IO UInt32) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let closure ← match RDF.StreamingXML.resolveImportClosureAutoFast text [] false with
    | .ok c => pure c
    | .error e => IO.eprintln s!"parse error: {e}"; return 2
  let o := closure.ontology
  let named := Classification.collectNamedClasses o closure.declarations
  let some (_, p0) := normalizeWithDefs (absorbOntology o)
    | IO.eprintln "normalization failed (outside the coupled classifier's fragment)"; return 2
  let p := coupledNormalizeData p0
  let abox := aboxSeeds p
  let (core, msCore) ← timedIO fun _ => CoreTBox.build p (coupledCoreSeeds p named abox)
  let ((_, res, aboxStatus), msSat) ← timedIO fun _ => runWithABox core named abox
  line "saturation" [("ms_core_build", toJson msCore), ("ms_saturate", toJson msSat),
    ("nodes", toJson res.state.rep.size), ("classes", toJson named.length),
    ("inconsistent", toJson aboxStatus.inconsistent)]
  k named core res

/-- List the named classes whose saturation node is critical (they go to the coupled search). -/
private def criticalMode (path : String) (limit : Nat) : IO UInt32 :=
  withSaturated path fun named core res => do
  let crit := named.filter fun a =>
    match classStatusAt core res a with
    | some (_, _, clashed, c) => c && !clashed
    | none => false
  line "critical_count" [("critical", toJson crit.length)]
  for a in crit.take limit do line "critical" [("iri", toJson a)]
  return 0

/-- Run the untrusted SAT and UNSAT searches for one class at escalating budgets (×4 budget,
    ×2 local-node cap per step), as the classifier would, and report each attempt. -/
private def classMode (path cls : String) (steps : Nat) : IO UInt32 :=
  withSaturated path fun named core res => do
  unless named.contains cls do
    IO.eprintln s!"class not found: {cls}"; return 2
  let some (idx, v, clashed, crit) := classStatusAt core res cls
    | line "class" [("iri", toJson cls), ("status", toJson "no saturation node")]; return 0
  line "class" [("iri", toJson cls), ("concept", toJson idx), ("node", toJson v),
    ("clashed", toJson clashed), ("critical", toJson crit)]
  if clashed || !crit then
    line "verdict" [("decided_by", toJson "saturation")]
    return 0
  let ix := core.index
  let ctx := buildLocalCertCtx core ix res.state res.critical
  let base := buildCoupledSearchCtx core ix res.state res.critical ctx
  let params : CoupledParams := {}
  let mut budget := params.satBudget
  let mut nodes := params.maxLocalNodes
  for step in [0:steps] do
    let (r, ms) ← timedIO fun _ => searchSatCoupled core { base with maxLocalNodes := nodes } #[idx] {} budget 0
    line "sat" [("step", toJson step), ("budget", toJson budget), ("nodes", toJson nodes),
      ("result", toJson (satStr r)), ("ms", toJson ms)]
    if let .sat _ := r then
      line "verdict" [("decided_by", toJson "local model (certified by checkLocalModel)")]
      return 0
    budget := budget * 4
    nodes := nodes * 2
  let mut unsatBudget := params.unsatBudget
  for step in [0:steps] do
    let (r, ms) ← timedIO fun _ => proveUnsatCoupled core base #[idx] unsatBudget
    line "unsat" [("step", toJson step), ("budget", toJson unsatBudget),
      ("result", toJson (if r.isSome then "refuted (certified)" else "no refutation")), ("ms", toJson ms)]
    if r.isSome then
      line "verdict" [("decided_by", toJson "refutation tree (certified by checkIntRefute)")]
      return 0
    unsatBudget := unsatBudget * 4
  line "verdict" [("decided_by", toJson "undecided within the given steps")]
  return 0

/-- Which checks of `certifySatClosed` and `certLocalCertCtx` reject the base saturation. -/
private def certifyMode (path : String) : IO UInt32 :=
  withSaturated path fun _ core res => do
  line "certify_core" [("ok", toJson (certifyCoreProblem core))]
  for (n, b) in certifySatClosedParts core res.state res.critical do
    line "sat_closed" [("part", toJson n), ("ok", toJson b)]
  let ix := core.index
  let ctx := buildLocalCertCtx core ix res.state res.critical
  line "certify_ctx" [("ok", toJson (certLocalCertCtx core ix res.state res.critical ctx))]
  return 0

/-- Report a grafted ABox model: which closure checks reject it. -/
private def reportGraft {p : SROIQD.Problem} (core : CoreTBox p) (res : Result) (tag : String)
    (g : LocalGraph) : IO Unit := do
  let ix := core.index
  let (st1, crit1) := graftStateWithNodeOf res.state res.critical g
  let bad := (certifySatClosedParts core st1 crit1).filterMap fun (n, b) => if b then none else some n
  let ctx1 := buildLocalCertCtx core ix st1 crit1
  let (ctxOk, msV) ← timedIO fun _ => certLocalCertCtx core ix st1 crit1 ctx1
  line "graft" [("model", toJson tag), ("local_nodes", toJson g.rep.size),
    ("sat_closed_failed", toJson bad), ("ctx_ok", toJson ctxOk), ("ms_cert_ctx", toJson msV)]
  for (v, j, w) in certNominalsFailures core st1 crit1 8 do
    line "nominals_fail" [("node", toJson v), ("local", toJson (decide (v ≥ res.state.rep.size))),
      ("label", toJson j), ("why", toJson w)]
    let noms := fun (x : Nat) => (st1.labelList.getD x #[]).filter fun k =>
      match core.table.nodes.getD k .top with | .atom (.nom _ true) => true | _ => false
    let nomCanonOf := fun (x : Nat) => (noms x).map fun k => (k, st1.nodeOf[k]?)
    line "node_noms" [("node", toJson v), ("noms_nodeOf", toJson (nomCanonOf v |>.map fun (k, r) => s!"{k}->{r}"))]
    for (rIn, uIn) in st1.inn.getD v #[] do
      let invR := ix.inverse.getD rIn rIn
      let invSups := ix.superRoles.getD invR #[]
      let dOpt : Option Nat := match core.table.nodes.getD j .top with | .max _ _ d => some d | _ => none
      let hasD := match dOpt with | some d => (st1.labels.getD uIn {}).contains d | none => false
      let hasDualD := match dOpt with
        | some d => (st1.labelList.getD uIn #[]).any fun k => decide (core.concept k == (core.concept d).dual)
        | none => false
      line "inc" [("to", toJson v), ("role", toJson rIn), ("invSups", toJson invSups), ("from", toJson uIn),
        ("from_active", toJson (!crit1.getD uIn false && !st1.clashed.getD uIn false)),
        ("from_noms", toJson (noms uIn)), ("from_has_d", toJson hasD), ("from_has_dual_d", toJson hasDualD)]
    for e in st1.out.getD v #[] do
      line "edge" [("from", toJson v), ("role", toJson e.role), ("target", toJson e.target),
        ("count", toJson e.count), ("filler", toJson e.filler), ("group", toJson e.group),
        ("target_noms", toJson (noms e.target))]
  if bad.contains "tbox" then
    for (v, j, w) in certTBoxFailures core st1 crit1 12 do
      line "tbox_fail" [("node", toJson v), ("local", toJson (decide (v ≥ res.state.rep.size))),
        ("label", toJson j), ("why", toJson w)]
      if v ≥ res.state.rep.size then
        let i := v - res.state.rep.size
        line "tbox_fail_src" [("local_index", toJson i), ("graph_edges", toJson ((g.out.getD i #[]).map fun e =>
          s!"{e.role}->{match e.target with | .localNode w => s!"L{w}(st {w + res.state.rep.size})" | .satNode w => s!"S{w}"}"))]
  for (v, j, w) in certLabelsBasicFailures core st1 crit1 8 do
    line "labels_basic_fail" [("node", toJson v), ("local", toJson (decide (v ≥ res.state.rep.size))),
      ("label", toJson j), ("why", toJson w)]
    let noms := fun (x : Nat) => (st1.labelList.getD x #[]).filter fun k =>
      match core.table.nodes.getD k .top with | .atom (.nom _ true) => true | _ => false
    for e in st1.out.getD v #[] do
      line "edge" [("from", toJson v), ("role", toJson e.role), ("target", toJson e.target),
        ("count", toJson e.count), ("filler", toJson e.filler), ("target_noms", toJson (noms e.target)),
        ("target_active", toJson (!crit1.getD e.target false && !st1.clashed.getD e.target false))]
  for (v, why) in certLabelsChainMaxFailures core st1 crit1 10 do
    line "chain_max_fail" [("node", toJson v), ("local", toJson (decide (v ≥ res.state.rep.size))), ("why", toJson why)]
  -- ABox label assertions the graft violates (mirrors certABox's labelsOk).
  let n := res.state.rep.size
  let act := fun v => decide (v < st1.rep.size) && !crit1.getD v false && !st1.clashed.getD v false
  let mut shown := 0
  let mut total := 0
  for ac in (aboxSeeds p).labels do
    match core.table.lookup (.nom ac.1 true), core.table.lookup ac.2 with
    | some j, some l =>
      let why := match st1.nodeOf[j]? with
        | none => some "no node"
        | some v =>
          if !act v then some s!"node {v} inactive (local={decide (v ≥ n)}, crit={crit1.getD v false})"
          else if !(st1.labels.getD v {}).contains l then some s!"node {v} (local={decide (v ≥ n)}) lacks label"
          else none
      if let some w := why then
        total := total + 1
        if shown < 6 then
          shown := shown + 1
          line "abox_fail" [("ind", toJson s!"{repr ac.1}"), ("concept", toJson l), ("why", toJson w)]
    | _, _ => total := total + 1
  line "abox_fail_total" [("labels", toJson total), ("assertions", toJson (aboxSeeds p).labels.length)]

/-- Mirror `coupledCritABoxBase`: the seeded shared models, then `buildCritABoxModel`, with
    timings and the checks that reject each graft. -/
private def critABoxMode (path : String) (budget? : Option Nat := none) : IO UInt32 :=
  withSaturated path fun named core res => do
  let ix := core.index
  let params : CoupledParams := {}
  let ctx0 := buildLocalCertCtx core ix res.state res.critical
  let sctx0 := { buildCoupledSearchCtx core ix res.state res.critical ctx0 with
    maxLocalNodes := params.maxLocalNodes }
  let critCount := res.critical.foldl (fun acc b => if b then acc + 1 else acc) 0
  let seeds := if (← IO.getEnv "SABRINA_DEV_CLASSES").isSome || critCount > 512 then [] else params.critABoxSeeds
  for seed in seeds do
    let (g?, ms) ← timedIO fun _ => buildSharedLocalModel core sctx0 seed true
    line "seeded_model" [("seed", toJson seed), ("ms", toJson ms), ("found", toJson g?.isSome)]
    if let some g := g? then reportGraft core res s!"seed {seed}" g
  let budget := budget?.getD params.critABoxBudget
  let (g?, ms) ← timedIO fun _ => buildCritABoxModel core sctx0 budget 0
  line "crit_abox_model" [("budget", toJson budget), ("ms", toJson ms), ("found", toJson g?.isSome)]
  if let some g := g? then
    let only := (← IO.getEnv "SABRINA_DEV_CLASSES").isSome
    reportGraft core res "crit_abox" g
    -- Per-class SAT search against the grafted base, for classes the base does not decide.
    let (st1, crit1) := graftStateWithNodeOf res.state res.critical g
    let ctx1 := buildLocalCertCtx core ix st1 crit1
    if certLocalCertCtx core ix st1 crit1 ctx1 then
      let sctx1 := { buildCoupledSearchCtx core ix st1 crit1 ctx1 (some res.state.rep.size) (some res.state.nodeOf)
        with maxLocalNodes := params.maxLocalNodes }
      let mut tally : Std.HashMap String Nat := {}
      for a in (if only then [] else named) do
        let some idx := core.table.lookup (.lit a true) | continue
        let some v := res.state.nodeOf[idx]? | continue
        let decided := v < st1.rep.size && !crit1.getD v false && !st1.clashed.getD v false && rootOkB core ix st1 crit1 v
        if decided || res.state.clashed.getD v false then
          tally := tally.alter "decided_by_base" (fun o => some (o.getD 0 + 1)); continue
        let (r, ms) ← timedIO fun _ => searchSatCoupled core sctx1 #[idx] {} params.satBudget params.satLevels
        let k := ((satStr r).splitOn " ").headD ""
        tally := tally.alter k (fun o => some (o.getD 0 + 1))
        if k != "sat" || ms > 100 then
          line "class" [("iri", toJson a), ("result", toJson (satStr r)), ("ms", toJson ms)]
      line "per_class_tally" (tally.toList.map fun (k, n) => (k, toJson n))
      for ind in ((← IO.getEnv "SABRINA_DEV_INDS").getD "").splitOn ";" do
        if let some j := core.table.lookup (.nom (.named ind) true) then
          let v := st1.nodeOf.getD j 0
          line "individual" [("iri", toJson ind), ("node", toJson v), ("local", toJson (decide (v ≥ res.state.rep.size))),
            ("crit_in_base", toJson (res.critical.getD (res.state.nodeOf.getD j 0) false)),
            ("labels", toJson (st1.labelList.getD v #[]).size),
            ("pos_noms", toJson ((st1.labelList.getD v #[]).filterMap fun k =>
              match core.concept k with | .nom (.named b) true => some (b.splitOn "#").getLast! | _ => none)),
            ("neg_interned", toJson (core.table.lookup (.nom (.named ind) false)).isSome),
            ("neg_noms", toJson ((st1.labelList.getD v #[]).filterMap fun k =>
              match core.concept k with | .nom (.named b) false => some (b.splitOn "#").getLast! | _ => none))]
      -- Optional pair queries `A ⊓ ¬B` on the grafted base (`SABRINA_DEV_PAIRS="A|B;A|B"`).
      let pairs := ((← IO.getEnv "SABRINA_DEV_PAIRS").getD "").splitOn ";"
      for pr in pairs do
        match pr.splitOn "|" with
        | [a, b] =>
          match core.table.lookup (.lit a true), core.table.lookup (.lit b false) with
          | some ia, some inb =>
            let (r, ms) ← timedIO fun _ => searchSatCoupled core sctx1 #[ia, inb] {} params.satBudget params.satLevels
            line "grafted_pair" [("a", toJson a), ("b", toJson b), ("result", toJson (satStr r)), ("ms", toJson ms)]
          | _, _ => line "grafted_pair" [("a", toJson a), ("missing", toJson true)]
        | _ => pure ()
      -- Optional single classes at growing budgets on the grafted base (`SABRINA_DEV_CLASSES="A;B"`).
      for a in ((← IO.getEnv "SABRINA_DEV_CLASSES").getD "").splitOn ";" do
        let some ia := core.table.lookup (.lit a true) | continue
        let mut bud := params.satBudget
        Observability.setEnabled true
        for step in [0:4] do
          let (r, ms) ← timedIO fun _ => searchSatCoupled core sctx1 #[ia] {} bud params.satLevels
          line "grafted_class" [("a", toJson a), ("step", toJson step), ("budget", toJson bud),
            ("result", toJson (satStr r)), ("ms", toJson ms)]
          if let .sat _ := r then break
          bud := bud * 4
  return 0

/-- Decide `A ⊑ B` as the per-class phase does: the SAT search on `A ⊓ ¬B` and the refutation
    prover on it, at growing budgets (on the base saturation, without critical-ABox grafting). -/
private def pairMode (path a b : String) (steps : Nat) : IO UInt32 :=
  withSaturated path fun _ core res => do
  let some ia := core.table.lookup (.lit a true) | IO.eprintln s!"no concept for {a}"; return 2
  let some inb := core.table.lookup (.lit b false) | IO.eprintln s!"no negated concept for {b}"; return 2
  let ix := core.index
  let ctx := buildLocalCertCtx core ix res.state res.critical
  let base := buildCoupledSearchCtx core ix res.state res.critical ctx
  let params : CoupledParams := {}
  let mut budget := params.satBudget
  let mut ub := params.unsatBudget
  for step in [0:steps] do
    let (r, ms) ← timedIO fun _ => searchSatCoupled core base #[ia, inb] {} budget params.satLevels
    line "pair_sat" [("step", toJson step), ("budget", toJson budget), ("result", toJson (satStr r)), ("ms", toJson ms)]
    if let .sat _ := r then return 0
    let (u, ms2) ← timedIO fun _ => proveUnsatCoupled core base #[ia, inb] ub
    line "pair_unsat" [("step", toJson step), ("budget", toJson ub), ("refuted", toJson u.isSome), ("ms", toJson ms2)]
    if u.isSome then return 0
    budget := budget * 4
    ub := ub * 4
  return 0

/-- Print role-chain automaton and `PathConsequences` statistics (and optional saturation breakdown). -/
private def pathsMode (path : String) (runSat : Bool) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let (closure, msParse) ← timedIO fun _ => RDF.StreamingXML.resolveImportClosureAutoFast text [] false
  let closure ← match closure with
    | .ok c => pure c
    | .error e => IO.eprintln s!"parse error: {e}"; return 2
  let o := closure.ontology
  let named := Classification.collectNamedClasses o closure.declarations
  let (normOpt, msNorm) ← timedIO fun _ => normalizeWithDefs (absorbOntology o)
  let some (_, p0) := normOpt | IO.eprintln "norm failed"; return 2
  let p := coupledNormalizeData p0
  let abox := aboxSeeds p
  let (core, msCore) ← timedIO fun _ => CoreTBox.build p (coupledCoreSeeds p named abox)
  let ix := core.index
  let (rawAuto?, msRawAuto) ← timedIO fun _ => RoleAuto.buildWithWitness core ix
  let (auto?, msAuto) ← timedIO fun _ => buildCertifiedRoleAuto core ix
  let disj := DisjunctionIndex.build core
  let wit := witnessedRestrictions core disj
  let aff := chainRoles core ix
  let mut exAffCount := 0
  let mut univAffCount := 0
  for f in [0:wit.size] do
    for (r, ids) in wit[f]! do
      if r < core.table.roles.size && aff.contains r then
        exAffCount := exAffCount + ids.size
  for i in [0:core.table.nodes.size] do
    if let .all rInv _ := core.table.nodes[i]! then
      if rInv < core.table.roles.size then
        let r := ix.inverse.getD rInv rInv
        if r < core.table.roles.size && aff.contains r then
          univAffCount := univAffCount + 1
  let (paths, msPaths) ← timedIO fun _ => PathConsequences.build core ix
  let mut seedConcepts := 0
  let mut totalSeeds := 0
  for arr in paths.seeds do
    if !arr.isEmpty then
      seedConcepts := seedConcepts + 1
      totalSeeds := totalSeeds + arr.size
  let mut revEntries := 0
  let mut revDests : Std.HashSet Nat := {}
  let mut revSources : Std.HashSet Nat := {}
  let mut revRoles : Std.HashSet Nat := {}
  for ((r, after), befores) in paths.reverseStep do
    revEntries := revEntries + befores.size
    revSources := revSources.insert after
    revRoles := revRoles.insert r
    for b in befores do revDests := revDests.insert b
  let mut deadEndStates := 0
  for b in revDests do
    if !revSources.contains b then deadEndStates := deadEndStates + 1
  let autoStates := match auto? with | some a => a.numStates | none => 0
  -- Count active edge roles (roles that can actually appear on `st.inn` or `st.loops`)
  -- and how much of `auto` survives active-role forward-reachability + co-accessibility pruning!
  let mut activeRoles : Std.HashSet Nat := {}
  for i in [0:core.table.nodes.size] do
    match core.table.nodes[i]! with
    | .some r _ => activeRoles := activeRoles.insert r
    | .min n r _ => if n > 0 then activeRoles := activeRoles.insert r
    | .atom (.self r true) =>
      if let some rid := core.table.lookupRole r then
        let inv := ix.inverse.getD rid rid
        for s in (ix.superRoles.getD rid #[]) ++ (ix.superRoles.getD inv #[]) do
          activeRoles := activeRoles.insert s
    | _ => pure ()
  let (actStates, actRevEntries, actLiveRoles, actDeadRoles) := match auto? with
    | none => (0, 0, 0, 0)
    | some (auto : RoleAuto) => Id.run do
      let mut totalSt := 0
      let mut totalRev := 0
      let mut liveR := 0
      let mut deadR := 0
      let mut seenQ : Std.HashSet Nat := {}
      for r in [0:core.table.roles.size] do
        if !aff.contains r then continue
        let q0 := auto.init.getD r 0
        if q0 ≥ auto.numStates then continue
        -- Forward BFS from q0 using ONLY `activeRoles`
        let mut fwd : Std.HashSet Nat := ({} : Std.HashSet Nat).insert q0
        let mut fq : Array Nat := #[q0]
        let mut fh := 0
        let mut bwdAdj : Std.HashMap Nat (Array (Nat × Nat)) := {}
        while fh < fq.size do
          let q := fq[fh]!; fh := fh + 1
          for (a, q') in auto.stepList.getD q #[] do
            if activeRoles.contains a && q' < auto.numStates then
              bwdAdj := bwdAdj.alter q' fun o => some ((o.getD #[]).push (a, q))
              if !fwd.contains q' then
                fwd := fwd.insert q'; fq := fq.push q'
        -- Backward BFS from nullable states in `fwd`
        let mut live : Std.HashSet Nat := {}
        let mut bq : Array Nat := #[]
        for q in fq do
          if auto.nullable.getD q false then
            live := live.insert q; bq := bq.push q
        let mut bh := 0
        while bh < bq.size do
          let q' := bq[bh]!; bh := bh + 1
          for (_, q) in bwdAdj.getD q' #[] do
            if !live.contains q then
              live := live.insert q; bq := bq.push q
        if live.contains q0 then
          liveR := liveR + 1
          for q in bq do
            if !seenQ.contains q then
              seenQ := seenQ.insert q
              totalSt := totalSt + 1
              for (a, q') in auto.stepList.getD q #[] do
                if activeRoles.contains a && live.contains q' then
                  totalRev := totalRev + 1
        else deadR := deadR + 1
      return (totalSt, totalRev, liveR, deadR)
  line "paths_build" [
    ("ms_parse", toJson msParse), ("ms_norm", toJson msNorm), ("ms_core", toJson msCore),
    ("ms_raw_auto", toJson msRawAuto), ("raw_auto_ok", toJson rawAuto?.isSome),
    ("ex_aff", toJson exAffCount), ("univ_aff", toJson univAffCount),
    ("ms_auto", toJson msAuto), ("ms_paths", toJson msPaths),
    ("roles", toJson core.table.roles.size), ("active_edge_roles", toJson activeRoles.size),
    ("act_states", toJson actStates), ("act_rev_entries", toJson actRevEntries),
    ("act_live_roles", toJson actLiveRoles), ("act_dead_roles", toJson actDeadRoles),
    ("chains", toJson p.chains.length),
    ("concepts", toJson core.table.concepts.size),
    ("auto_ok", toJson auto?.isSome), ("auto_states", toJson autoStates),
    ("seed_concepts", toJson seedConcepts), ("total_seeds", toJson totalSeeds),
    ("rev_keys", toJson paths.reverseStep.size), ("rev_entries", toJson revEntries),
    ("rev_roles", toJson revRoles.size), ("rev_dest_states", toJson revDests.size),
    ("rev_src_states", toJson revSources.size), ("dead_end_states", toJson deadEndStates),
    ("concl_keys", toJson paths.conclusions.size)]
  if runSat then
    let seeds := ((named.toArray.map fun a => core.table.lookup (.lit a true)).filterMap id) ++
      ((abox.individuals.map fun a => core.table.lookup (.nom a true)).filterMap id)
    let rel := Relevance.build core ix
    let cfg := SatConfig.build core ix
    let lt := LogTables.build core ix paths.conclMeta
    let mut st0 : State := {}
    let mut log0 : Array SatCheck.SatStep := #[]
    for s in seeds do
      let (_, st', log') := st0.ensureWitness lt s #[] cfg.initial log0
      st0 := st'
      log0 := log'
    let budget := max 20_000_000 (core.table.concepts.size * core.table.concepts.size * 16)
    let ((st1, log1), msLoop) ← timedIO fun _ =>
      satLoop core ix paths rel cfg lt budget { st := st0, qi := 0, pi := 0, forward := {}, clashDirty := true, log := log0 }
    let initSet : Std.HashSet Nat := cfg.initial.foldl (·.insert ·) {}
    let mut totalPF := 0
    let mut deadPF := 0
    let mut exPF := 0
    let mut univPFGlobal := 0
    let mut univPFLocal := 0
    let mut maxPF := 0
    let mut qCounts : Std.HashMap Nat Nat := {}
    let mut fCounts : Std.HashMap Nat Nat := {}
    let mut localFCounts : Std.HashMap Nat Nat := {}
    for pf in st1.pathFacts do
      totalPF := totalPF + pf.size
      if pf.size > maxPF then maxPF := pf.size
      for k in pf do
        let q := unpackPathQ k
        let f := unpackPathF k
        if !revSources.contains q then deadPF := deadPF + 1
        if f < core.table.nodes.size then
          exPF := exPF + 1
        else
          let u := f - core.table.nodes.size
          if initSet.contains u then univPFGlobal := univPFGlobal + 1
          else
            univPFLocal := univPFLocal + 1
            localFCounts := localFCounts.alter u fun old => some (old.getD 0 + 1)
        qCounts := qCounts.alter q fun old => some (old.getD 0 + 1)
        fCounts := fCounts.alter f fun old => some (old.getD 0 + 1)
    let topLocal := ((localFCounts.toList.mergeSort fun a b => a.2 ≥ b.2).take 8).map fun (u, cnt) =>
      s!"u({u}):{(reprStr (core.concept u)).take 90}={cnt}"
    let nonSimpleChar :=
      (((p.chars.irreflexive ++ p.chars.asymmetric).map (·, false) ++
        p.chars.disjoint.flatMap (fun (r, s) => [r, s])).toArray.filterMap (core.table.lookupRole ·)).any
        aff.contains ||
      selfCharAffected core aff.contains
    let mut totalEdges := 0
    let mut totalLabels := 0
    for v in [0:st1.rep.size] do
      totalEdges := totalEdges + (st1.out.getD v #[]).size
      totalLabels := totalLabels + (st1.labelList.getD v #[]).size
    let ((st2, _), msWeaken) ← timedIO fun _ =>
      allWeakenRounds core ix paths rel cfg lt (allWeakenCands core) budget 8 st1 log1
    let (res, msStatus) ← timedIO fun _ => statusWithPaths core ix paths st2
    line "paths_sat" [
      ("ms_loop", toJson msLoop), ("ms_weaken", toJson msWeaken), ("ms_status", toJson msStatus),
      ("nodes", toJson st1.rep.size), ("edges", toJson totalEdges), ("labels", toJson totalLabels),
      ("init_size", toJson cfg.initial.size), ("non_simple_char", toJson nonSimpleChar),
      ("path_queue", toJson st1.pathQueue.size), ("total_pf", toJson totalPF),
      ("ex_pf", toJson exPF), ("univ_pf_global", toJson univPFGlobal),
      ("univ_pf_local", toJson univPFLocal),
      ("distinct_q", toJson qCounts.size), ("distinct_f", toJson fCounts.size),
      ("distinct_local_u", toJson localFCounts.size),
      ("dead_end_pf", toJson deadPF), ("max_pf_node", toJson maxPF),
      ("top_local_u", toJson topLocal),
      ("crit_count", toJson (res.critical.foldl (fun n b => if b then n + 1 else n) 0))]
  return 0

/-- Print the interned table entries `ids` (node shape and concept). -/
private def conceptsMode (path : String) (ids : List Nat) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let .ok closure := RDF.StreamingXML.resolveImportClosureAutoFast text [] false | do
    IO.eprintln s!"parse failed: {path}"; return 1
  let o := closure.ontology
  let named := Classification.collectNamedClasses o closure.declarations
  let some (_, p0) := normalizeWithDefs (absorbOntology o) | do
    IO.eprintln "norm failed"; return 1
  let p := coupledNormalizeData p0
  let abox := aboxSeeds p
  let core := CoreTBox.build p (coupledCoreSeeds p named abox)
  for j in ids do
    let shown := if j < core.table.concepts.size then (reprStr (core.concept j)).take 300 else "-"
    line "concept" [("id", toJson j), ("concept", toJson shown)]
  return 0

/-- Which axioms fail `Ontology.realFree`, the runtime check under which `datatypeMap` answers
    are answers under `realDatatypeMap`. -/
private def realFreeMode (path : String) (catalog : Option String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let lib ← match catalog with
    | none => pure []
    | some c => match ← Sabrina.CLI.ImportCatalog.loadOasisCatalog (System.FilePath.mk c) with
      | .ok l => pure l
      | .error e => IO.eprintln e; return 2
  let closure ← match RDF.StreamingXML.resolveImportClosureAutoFast text lib false with
    | .ok c => pure c
    | .error e => IO.eprintln s!"parse error: {e}"; return 2
  -- As at runtime: SQWRL queries are not rules.
  let (closure, nSQWRL) := Sabrina.CLI.dropSQWRLQueries closure
  let o := closure.ontology
  let (rf, ms) ← timedIO fun _ => o.realFree
  let (rfu, msu) ← timedIO fun _ => o.realFreeUnfolded
  let (rw, msw) ← timedIO fun _ => if rfu then false else o.realWider
  let bad := o.filter (fun a => !a.realFree)
  line "realfree" [("real_wider", toJson rw), ("wider_ms", toJson msw),
    ("wider_certified", toJson (closure.rules.isEmpty && rw)),("axioms", toJson o.length), ("swrl_rules", toJson closure.rules.length),
    ("rules_real_free", toJson (Sabrina.OWL2.SWRL.rulesRealFree closure.rules)),
    ("rules_real_safe", toJson (Sabrina.OWL2.SWRL.rulesRealSafe closure.rules)),
    ("rules_real_safe_builtins", toJson (Sabrina.OWL2.SWRL.rulesRealSafeBuiltins closure.rules)),
    ("sqwrl_queries", toJson nSQWRL),
    ("certified", (Sabrina.CLI.realSemanticsField .dlSafe closure).2),
    ("real_free", toJson rf), ("ms", toJson ms), ("real_free_unfolded", toJson rfu),
    ("unfolded_ms", toJson msu), ("failing", toJson bad.length),
    ("first", toJson ((bad.take 10).map fun a => (reprStr a).take 300))]
  return 0

private def elNormMode (path : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let closure ← match RDF.StreamingXML.resolveImportClosureAutoFast text [] false with
    | .ok c => pure c
    | .error e => IO.eprintln s!"parse error: {e}"; return 2
  let o := closure.ontology.filter fun a => (EL.normAxiom a {}).isSome
  let (st?, msFold) ← timedIO fun _ => o.foldlM (fun acc a => EL.normAxiom a acc) {}
  let some st := st? | do line "elnorm" [("axioms", toJson o.length), ("fold", toJson false)]; return 1
  let (fresh, msFresh) ← timedIO fun _ => EL.auxNamesFresh o st
  line "elnorm" [("axioms", toJson o.length), ("el_axioms", toJson st.axs.length),
    ("aux_classes", toJson st.clsDefs.length), ("aux_roles", toJson st.roleDefs.length),
    ("fold_ms", toJson msFold), ("fresh_ms", toJson msFresh), ("fresh", toJson fresh)]
  return 0

/-! ### Parser harness (ROADMAP "Parser assurance") -/

private structure ParseOpts where
  reader : String := "fast"
  format : String := "auto"
  base : Option String := none
  annotations : Bool := false
  countOnly : Bool := false

private def parseOpts : List String → Except String ParseOpts
  | [] => .ok {}
  | "--reader" :: r :: rest => do
    unless r == "fast" || r == "reference" do throw s!"unknown reader {r}"
    return { (← parseOpts rest) with reader := r }
  | "--format" :: f :: rest => do
    unless ["auto", "ofn", "rdfxml", "turtle"].contains f do throw s!"unknown format {f}"
    return { (← parseOpts rest) with format := f }
  | "--base" :: b :: rest => return { (← parseOpts rest) with base := some b }
  | "--annotations" :: rest => return { (← parseOpts rest) with annotations := true }
  | "--count-only" :: rest => return { (← parseOpts rest) with countOnly := true }
  | a :: _ => .error s!"unknown option {a}"

private def formatOf (opts : ParseOpts) (txt : String) : String :=
  if opts.format != "auto" then opts.format else
  match RDF.OWLMapping.detectSyntax txt with
  | .fss => "ofn" | .rdfxml => "rdfxml" | .turtle => "turtle"

private def rdfGraphOf (fmt : String) (base : Option String) (txt : String) :
    Except String RDF.RDFGraph :=
  if fmt == "turtle" then RDF.Turtle.parseTurtle txt base else RDF.XML.parseRDFXML txt base

/-- One line per item: `\`, line feed and carriage return (only possible inside literals) are
    written `\\`, `\n` and `\r`. -/
private def oneLine (s : String) : String :=
  if !s.any (fun c => c == '\\' || c == '\n' || c == '\r') then s else
  s.foldl (fun acc c => acc ++ match c with
    | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r" | c => c.toString) ""

/-- One line per item, sorted: the header, then declarations, axioms, rules and (optionally)
    annotation axioms, all in Functional-Style Syntax, and the count of unmapped triples. -/
private def canonicalLines (ontIRI verIRI : Option IRI) (imports : List IRI)
    (decls : List FunctionalSyntax.EntityDecl) (axs : Ontology) (rules : List SWRL.SWRLRule)
    (annots : List FunctionalSyntax.AnnotationAxiom) (unmapped : Nat) : List String :=
  let hdr := (ontIRI.toList.map (s!"ontology <{·}>")) ++ (verIRI.toList.map (s!"version <{·}>")) ++
    imports.map (s!"import <{·}>")
  -- An ontology is a set: a repeated item is listed once, so a document repeating one long axiom
  -- costs one line, not one per copy. Each item is rendered inside the fold, so the copies are
  -- never all held at once.
  let add (st : Std.HashSet String × Array String) (item : String) :=
    let l := oneLine item
    if st.1.contains l then st else (st.1.insert l, st.2.push l)
  let st : Std.HashSet String × Array String := ({}, #[])
  let st := decls.foldl (fun st d => add st ("decl " ++ FunctionalSyntax.renderEntityDecl d)) st
  let st := axs.foldl (fun st a => add st ("axiom " ++ FunctionalSyntax.renderAxiom a)) st
  let st := rules.foldl (fun st r => add st ("rule " ++ FunctionalSyntax.renderSWRLRule r)) st
  let st := annots.foldl (fun st a => add st ("annotation " ++ FunctionalSyntax.renderAnnotationAxiom a)) st
  let lines := st.2
  hdr ++ (lines.mergeSort (fun a b => !(b < a))).toList ++ [s!"unmapped {unmapped}"]

private def countLines (ontIRI verIRI : Option IRI) (imports : List IRI)
    (decls : List FunctionalSyntax.EntityDecl) (axs : Ontology) (rules : List SWRL.SWRLRule)
    (annots : List FunctionalSyntax.AnnotationAxiom) (unmapped : Nat) : List String :=
  [s!"ontology {if ontIRI.isSome then 1 else 0}",
   s!"version {if verIRI.isSome then 1 else 0}",
   s!"imports {imports.length}",
   s!"decls {decls.length}",
   s!"axioms {axs.length}",
   s!"rules {rules.length}",
   s!"annotations {annots.length}",
   s!"unmapped {unmapped}"]

private def parseMode (file : String) (rest : List String) : IO UInt32 := do
  let opts ← match parseOpts rest with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 2
  let txt ← IO.FS.readFile file
  let fmt := formatOf opts txt
  let formatOut := if opts.countOnly then countLines else canonicalLines
  let res : Except String (List String) :=
    if opts.reader == "fast" then
      (RDF.StreamingXML.resolveImportClosureAutoFast txt [] false opts.annotations).map fun c =>
        formatOut c.ontologyIRI c.versionIRI [] c.declarations c.ontology c.rules
          (if opts.annotations then c.annotationAxioms else []) c.unmappedTriples
    else
      let doc? : Except String FunctionalSyntax.ParsedDocument :=
        if fmt == "ofn" then FunctionalSyntax.parseDocument txt
        else (rdfGraphOf fmt opts.base txt).bind (RDF.OWLMapping.mapRDFGraph "doc:0" · false)
      doc?.map fun d =>
        formatOut d.ontologyIRI d.versionIRI d.imports d.declarations d.ontology d.rules
          (if opts.annotations then d.annotationAxioms else []) d.unmappedTriples
  match res with
  | .ok ls => IO.println ("\n".intercalate ls); return 0
  | .error e => IO.println s!"ERROR {e}"; return 1

/-- N-Triples escaping (RDF 1.1 N-Triples §2.4 and §8): `\` `"` and line breaks in literals;
    in IRIs, characters N-Triples forbids become `\uXXXX`. -/
private def ntLiteral (s : String) : String :=
  s.foldl (fun acc c => acc ++ match c with
    | '\\' => "\\\\" | '"' => "\\\"" | '\n' => "\\n" | '\r' => "\\r"
    | c => c.toString) ""

private def hex4 (n : Nat) : String :=
  let h := (String.ofList (Nat.toDigits 16 n)).toUpper
  "".pushn '0' (4 - h.length) ++ h

private def ntIRI (s : String) : String :=
  "<" ++ s.foldl (fun acc c =>
    acc ++ if c.toNat ≤ 0x20 || "<>\"{}|^`\\".contains c then "\\u" ++ hex4 c.toNat else c.toString) "" ++ ">"

private def ntTerm (bn : Std.HashMap String Nat) : RDF.RDFTerm → String
  | .iri i => ntIRI i
  | .bnode id => s!"_:b{bn.getD id 0}"
  | .literal lex dt lang =>
    let q := "\"" ++ ntLiteral lex ++ "\""
    match lang with
    | some l => q ++ "@" ++ l
    | none => if dt == RDF.xsdString then q else q ++ "^^" ++ ntIRI dt

private def graphMode (file : String) (rest : List String) : IO UInt32 := do
  let opts ← match parseOpts rest with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 2
  let txt ← IO.FS.readFile file
  let fmt := formatOf opts txt
  if fmt == "ofn" then IO.eprintln "graph: an RDF document (Turtle or RDF/XML) is required"; return 2
  match rdfGraphOf fmt opts.base txt with
  | .error e => IO.println s!"ERROR {e}"; return 1
  | .ok g =>
    -- Blank nodes are renumbered in order of first use, so labels never clash with N-Triples syntax.
    let bn := g.triples.foldl (fun (m : Std.HashMap String Nat) t =>
      [t.subject, t.object].foldl (fun m x => match x with
        | .bnode id => if m.contains id then m else m.insert id m.size
        | _ => m) m) {}
    for t in g.triples do
      IO.println s!"{ntTerm bn t.subject} {ntIRI t.predicate} {ntTerm bn t.object} ."
    return 0

/-- An internal `"text@lang"^^rdf:PlainLiteral` as the RDF literal it denotes (OWL 2 RDF mapping
    §2.1: `"text"@lang`, or `"text"` for an empty tag), as the Turtle and RDF/XML writers write it. -/
private def plainLiteralTerm : RDF.RDFTerm → RDF.RDFTerm
  | .literal lex dt none =>
    if dt != RDF.rdfPlainLiteral then .literal lex dt none else
    let parts := lex.splitOn "@"
    if parts.length < 2 then .literal lex RDF.xsdString none else
    let tag := parts.getLast!
    let txt := "@".intercalate parts.dropLast
    if tag.isEmpty then .literal txt RDF.xsdString none else .literal txt dt (some tag)
  | t => t

/-- `render FILE --to ofn|ttl|rdfxml|nt`: read with the CLI's reader and write with the writer
    `--materialize --format` uses (`Materialize.renderMaterialized`), for round-trip tests;
    `nt` prints the RDF graph those writers serialize. -/
private def renderMode (file : String) (rest : List String) : IO UInt32 := do
  let (fmt, rest) ← match rest with
    | "--to" :: "ofn" :: r => pure (some Materialize.OutputFormat.ofn, r)
    | "--to" :: "ttl" :: r => pure (some Materialize.OutputFormat.ttl, r)
    | "--to" :: "rdfxml" :: r => pure (some Materialize.OutputFormat.rdfxml, r)
    | "--to" :: "nt" :: r => pure (none, r)
    | _ => IO.eprintln "render: --to ofn|ttl|rdfxml|nt is required first"; return 2
  let opts ← match parseOpts rest with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 2
  let txt ← IO.FS.readFile file
  match RDF.StreamingXML.resolveImportClosureAutoFast txt [] false opts.annotations with
  | .error e => IO.println s!"ERROR {e}"; return 1
  | .ok c =>
    let annots := if opts.annotations then c.annotationAxioms else []
    match fmt with
    | some f =>
      match Materialize.renderMaterialized f c.declarations annots c.ontology c.prefixes
          c.ontologyIRI c.versionIRI c.rules with
      | .ok out => IO.print out
      | .error e => IO.println s!"ERROR {e}"; return 1
    | none =>
      -- The graph the Turtle and RDF/XML writers are given, as N-Triples.
      let g := RDF.OWLMapping.encodeOntologyRDF c.declarations c.ontology c.ontologyIRI
        c.versionIRI [] c.rules
      let triples := (g.triples ++ annots.map Materialize.annotationAxiomTriple).map fun t =>
        { t with object := plainLiteralTerm t.object }
      let bn := triples.foldl (fun (m : Std.HashMap String Nat) t =>
        [t.subject, t.object].foldl (fun m x => match x with
          | .bnode id => if m.contains id then m else m.insert id m.size
          | _ => m) m) {}
      for t in triples do
        IO.println s!"{ntTerm bn t.subject} {ntIRI t.predicate} {ntTerm bn t.object} ."
    return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "parse" :: file :: rest => parseMode file rest
  | "graph" :: file :: rest => graphMode file rest
  | "render" :: file :: rest => renderMode file rest
  | ["elnorm", file] => elNormMode file
  | ["realfree", file] => realFreeMode file none
  | ["realfree", file, cat] => realFreeMode file (some cat)
  | "concepts" :: file :: ids => conceptsMode file (ids.filterMap String.toNat?)
  | ["paths", file] => pathsMode file false
  | ["paths", file, "--sat"] => pathsMode file true
  | ["pair", file, a, b] => pairMode file a b 4
  | ["certify", file] => certifyMode file
  | ["critabox", file] => critABoxMode file
  | ["critabox", file, b] => critABoxMode file b.toNat?
  | "stages" :: file :: rest =>
    Sabrina.CLI.Query.run (["--trace", "--classify", file, "--summary-only"] ++ rest)
  | "materialize" :: file :: rest =>
    let rest := if rest.contains "-o" then rest else rest ++ ["-o", if System.Platform.isWindows then "NUL" else "/dev/null"]
    Sabrina.CLI.Query.run (["--trace", "--materialize", file] ++ rest)
  | "saturation" :: file :: rest =>
    Sabrina.CLI.Query.run (["--trace", "--saturation-report", file] ++ rest)
  | ["critical", file] => criticalMode file 20
  | ["critical", file, "--limit", n] => criticalMode file (n.toNat?.getD 20)
  | ["class", file, cls] => classMode file cls 5
  | ["class", file, cls, "--steps", n] => classMode file cls (n.toNat?.getD 5)
  | _ => IO.eprintln usage; return 2

end Sabrina.Dev

/-- It ends with `exit`: the end of a `main` waits for every thread, and the one that watches the memory never ends. -/
def main (args : List String) : IO Unit := do
  IO.Process.exit (← Sabrina.Dev.main args).toUInt8
