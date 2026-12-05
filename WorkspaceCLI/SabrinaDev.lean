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
```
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
  "  sabrina-dev class <file> <class IRI> [--steps <n>]"

/-- Print one diagnostic event as a JSON line on stdout. -/
private def line (name : String) (fields : List (String × Json)) : IO Unit :=
  IO.println (Json.mkObj (("dev", Json.str name) :: fields)).compress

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

def main (args : List String) : IO UInt32 := do
  match args with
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
