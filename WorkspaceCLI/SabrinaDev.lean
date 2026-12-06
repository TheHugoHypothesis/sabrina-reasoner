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
```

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
  "  sabrina-dev critical <file> [--limit <n>]\n" ++
  "  sabrina-dev class <file> <class IRI> [--steps <n>]\n" ++
  "  sabrina-dev certify <file>\n" ++
  "  sabrina-dev critabox <file>\n" ++
  "  sabrina-dev pair <file> <A IRI> <B IRI>\n" ++
  "  sabrina-dev concepts <file> <id>..."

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
    match coupledClassStatusAt core res a with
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
  let some (idx, v, clashed, crit) := coupledClassStatusAt core res cls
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

/-- Print the interned table entries `ids` (node shape and concept). -/
private def conceptsMode (path : String) (ids : List Nat) : IO UInt32 :=
  withSaturated path fun _ core _ => do
  for j in ids do
    let shown := if j < core.table.concepts.size then (reprStr (core.concept j)).take 300 else "-"
    line "concept" [("id", toJson j), ("concept", toJson shown)]
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "concepts" :: file :: ids => conceptsMode file (ids.filterMap String.toNat?)
  | ["pair", file, a, b] => pairMode file a b 4
  | ["certify", file] => certifyMode file
  | ["critabox", file] => critABoxMode file
  | ["critabox", file, b] => critABoxMode file b.toNat?
  | "stages" :: file :: rest =>
    Sabrina.CLI.Query.run (["--trace", "--classify", file, "--summary-only"] ++ rest)
  | "materialize" :: file :: rest =>
    let rest := if rest.contains "-o" then rest else rest ++ ["-o", "/dev/null"]
    Sabrina.CLI.Query.run (["--trace", "--materialize", file] ++ rest)
  | "saturation" :: file :: rest =>
    Sabrina.CLI.Query.run (["--trace", "--saturation-report", file] ++ rest)
  | ["critical", file] => criticalMode file 20
  | ["critical", file, "--limit", n] => criticalMode file (n.toNat?.getD 20)
  | ["class", file, cls] => classMode file cls 5
  | ["class", file, cls, "--steps", n] => classMode file cls (n.toNat?.getD 5)
  | _ => IO.eprintln usage; return 2

end Sabrina.Dev

def main (args : List String) : IO UInt32 := Sabrina.Dev.main args
