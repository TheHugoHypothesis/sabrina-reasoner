import Sabrina.Engines.V5.Params
import Lean.Data.Json

/-!
# Strategy record

Every knob that decides *how* SABRINA answers, in one place: which engines the classification
pipeline may try, the V5 search parameters, worker counts and thresholds. See ARCHITECTURE.md
(layer 5) and ROADMAP item W.2.

Correctness never depends on a strategy. Engines are either proved or certified by the Kernel,
and the exact SROIQ(D) tableau is always the last, complete fallback. So a strategy can only
change speed, never the answer, and it never gives up early: disabling an engine passes the query
to the next one; it does not turn the query into `UNSUPPORTED`.

Defaults are exactly the constants used up to v1.3.0 (`default` preset).
-/

namespace Sabrina

open Sabrina.OWL2.SatGraph.V5

structure Strategy where
  /-- Parallel $\mathcal{EL}^{++}$ classifier for ontologies in the EL profile. -/
  useFastEL : Bool := true
  /-- Global saturation plus V5 tableau for critical classes (`classifyV5`), and the V5
      materializer for `--materialize`. -/
  useV5 : Bool := true
  /-- Classification read directly off the certified saturation when it decides every class. -/
  useSaturation : Bool := true
  /-- Horn-$\mathcal{SHIQ}$ consequence-based classifier (FastCB). -/
  useHorn : Bool := true
  /-- Skip FastCB when the certified saturation leaves at most `1 / hornCriticalRatio` of the
      classes critical (the tableau then finishes them faster). -/
  hornCriticalRatio : Nat := 4
  /-- Largest ontology (in axioms) for which a global verified model is proposed to seed the
      tableau classifier. -/
  modelSeedMaxAxioms : Nat := 10000
  /-- V5 search parameters. -/
  v5 : V5Params := {}
  deriving Repr, Inhabited, BEq

namespace Strategy

/-- Names accepted by `--strategy`. -/
def presetNames : List String :=
  ["default", "horn-only", "saturation-only", "v5-only", "tableau-only"]

/-- Named presets. Each keeps the tableau as the final complete fallback. -/
def preset? : String → Option Strategy
  | "default" => some {}
  | "horn-only" => some { useFastEL := false, useV5 := false, useSaturation := false }
  | "saturation-only" => some { useFastEL := false, useV5 := false, useHorn := false }
  | "v5-only" => some { useFastEL := false, useSaturation := false, useHorn := false }
  | "tableau-only" =>
    some { useFastEL := false, useV5 := false, useSaturation := false, useHorn := false }
  | _ => none

/-- Set one budget from a `key=value` item of `--budget`. Unknown keys and non-numeric values
    are rejected so typos never pass silently. -/
def setBudget (s : Strategy) (key : String) (v : Nat) : Option Strategy :=
  match key with
  | "sat" => some { s with v5 := { s.v5 with satBudget := v } }
  | "sat-levels" => some { s with v5 := { s.v5 with satLevels := v } }
  | "nodes" => some { s with v5 := { s.v5 with maxLocalNodes := v } }
  | "unsat" => some { s with v5 := { s.v5 with unsatBudget := v } }
  | "crit-abox" => some { s with v5 := { s.v5 with critABoxBudget := v } }
  | "abox-refute" => some { s with v5 := { s.v5 with aboxRefuteBudget := v } }
  | "abox-refute-tries" => some { s with v5 := { s.v5 with aboxRefuteTries := v } }
  | "warm-cache" => some { s with v5 := { s.v5 with warmCacheNodes := v } }
  | "tasks-per-worker" => some { s with v5 := { s.v5 with tasksPerWorker := max 1 v } }
  | "horn-critical-ratio" => some { s with hornCriticalRatio := v }
  | "model-seed-max-axioms" => some { s with modelSeedMaxAxioms := v }
  | _ => none

def budgetKeys : List String :=
  ["sat", "sat-levels", "nodes", "unsat", "crit-abox", "abox-refute", "abox-refute-tries",
   "warm-cache", "tasks-per-worker", "horn-critical-ratio", "model-seed-max-axioms"]

private def parseSeeds (v : String) : Option (List Nat) :=
  (v.splitOn ":").mapM String.toNat?

/-- Apply a comma-separated `--budget` value such as `sat=6000,nodes=192,shared-seeds=0:1:2`. -/
def applyBudgets (s : Strategy) (spec : String) : Except String Strategy :=
  (spec.splitOn ",").foldlM (init := s) fun s item =>
    if item.isEmpty then .ok s else
    match item.splitOn "=" with
    | [k, v] =>
      if k == "shared-seeds" || k == "crit-abox-seeds" then
        match parseSeeds v with
        | some seeds =>
          if k == "shared-seeds" then .ok { s with v5 := { s.v5 with sharedSeeds := seeds } }
          else .ok { s with v5 := { s.v5 with critABoxSeeds := seeds } }
        | none => .error s!"--budget {k}: expected colon-separated numbers, got '{v}'"
      else
        match v.toNat? with
        | none => .error s!"--budget {k}: expected a number, got '{v}'"
        | some n =>
          match s.setBudget k n with
          | some s' => .ok s'
          | none => .error s!"--budget: unknown key '{k}' (known: {", ".intercalate (budgetKeys ++ ["shared-seeds", "crit-abox-seeds"])})"
    | _ => .error s!"--budget: expected key=value, got '{item}'"

open Lean in
/-- JSON echo of the effective strategy, reported in `sabrina-result-v1` responses. -/
def json (s : Strategy) : Json :=
  Json.mkObj [
    ("engines", Json.mkObj [
      ("fast_el", toJson s.useFastEL), ("v5", toJson s.useV5),
      ("saturation", toJson s.useSaturation), ("horn", toJson s.useHorn),
      ("tableau", toJson true)]),
    ("horn_critical_ratio", toJson s.hornCriticalRatio),
    ("model_seed_max_axioms", toJson s.modelSeedMaxAxioms),
    ("v5", Json.mkObj [
      ("sat", toJson s.v5.satBudget), ("sat_levels", toJson s.v5.satLevels),
      ("nodes", toJson s.v5.maxLocalNodes), ("unsat", toJson s.v5.unsatBudget),
      ("crit_abox", toJson s.v5.critABoxBudget), ("abox_refute", toJson s.v5.aboxRefuteBudget),
      ("abox_refute_tries", toJson s.v5.aboxRefuteTries),
      ("warm_cache", toJson s.v5.warmCacheNodes),
      ("shared_seeds", toJson s.v5.sharedSeeds), ("crit_abox_seeds", toJson s.v5.critABoxSeeds),
      ("tasks_per_worker", toJson s.v5.tasksPerWorker)])]

private def getNat? (j : Lean.Json) (k : String) : Option Nat :=
  (j.getObjValAs? Nat k).toOption

private def getBool? (j : Lean.Json) (k : String) : Option Bool :=
  (j.getObjValAs? Bool k).toOption

/-- Read a `"strategy"` JSON object (as in session/query requests). Fields are optional and use
    the names of `toJson`; `"preset"` selects the starting preset. -/
def ofJson (j : Lean.Json) : Except String Strategy := do
  let base ← match (j.getObjValAs? String "preset").toOption with
    | some n => match preset? n with
      | some s => pure s
      | none => throw s!"strategy.preset: unknown preset '{n}'"
    | none => pure ({} : Strategy)
  let eng := (j.getObjVal? "engines").toOption.getD Lean.Json.null
  let v := (j.getObjVal? "v5").toOption.getD Lean.Json.null
  let seeds (k : String) (d : List Nat) : List Nat := ((v.getObjValAs? (List Nat) k).toOption).getD d
  pure {
    useFastEL := (getBool? eng "fast_el").getD base.useFastEL
    useV5 := (getBool? eng "v5").getD base.useV5
    useSaturation := (getBool? eng "saturation").getD base.useSaturation
    useHorn := (getBool? eng "horn").getD base.useHorn
    hornCriticalRatio := (getNat? j "horn_critical_ratio").getD base.hornCriticalRatio
    modelSeedMaxAxioms := (getNat? j "model_seed_max_axioms").getD base.modelSeedMaxAxioms
    v5 := {
      satBudget := (getNat? v "sat").getD base.v5.satBudget
      satLevels := (getNat? v "sat_levels").getD base.v5.satLevels
      maxLocalNodes := (getNat? v "nodes").getD base.v5.maxLocalNodes
      unsatBudget := (getNat? v "unsat").getD base.v5.unsatBudget
      critABoxBudget := (getNat? v "crit_abox").getD base.v5.critABoxBudget
      aboxRefuteBudget := (getNat? v "abox_refute").getD base.v5.aboxRefuteBudget
      aboxRefuteTries := (getNat? v "abox_refute_tries").getD base.v5.aboxRefuteTries
      warmCacheNodes := (getNat? v "warm_cache").getD base.v5.warmCacheNodes
      sharedSeeds := seeds "shared_seeds" base.v5.sharedSeeds
      critABoxSeeds := seeds "crit_abox_seeds" base.v5.critABoxSeeds
      tasksPerWorker := max 1 ((getNat? v "tasks_per_worker").getD base.v5.tasksPerWorker) } }

end Strategy

end Sabrina
