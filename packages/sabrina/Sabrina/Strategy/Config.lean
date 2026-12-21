import Sabrina.Engines.Coupled.Params
import Lean.Data.Json

/-!
# Strategy record

Every knob that decides *how* SABRINA answers, in one place: which engines the classification
pipeline may try, the coupled-search parameters, worker counts and thresholds. See ARCHITECTURE.md,
"Strategy".

Correctness never depends on a strategy. Engines are either proved or certified by the Kernel,
and the exact SROIQ(D) tableau is always the last, complete fallback. So a strategy can only
change speed, never the answer, and it never gives up early: disabling an engine passes the query
to the next one; it does not turn the query into `UNSUPPORTED`.

Defaults are exactly the constants used up to v1.3.0 (`default` preset).
-/

namespace Sabrina

open Sabrina.OWL2.SatGraph.Coupled

structure Strategy where
  /-- Parallel $\mathcal{EL}^{++}$ classifier for ontologies in the EL profile. -/
  useParallelEL : Bool := true
  /-- Global saturation plus the coupled tableau search for critical classes (`classifyCoupled`), and the coupled
      materializer for `--materialize`. -/
  useCoupled : Bool := true
  /-- P-ABS2 binary absorption preprocessor (`BinaryAbsorption.binaryAbsorb`) after role absorption
      in the coupled pipeline. Off by default (`Coupled` already indexes binary `.conj` natively). -/
  useBinaryAbsorption : Bool := false
  /-- P-ABSN nominal absorption preprocessor (`NominalAbsorption.nominalAbsorb`) after role
      absorption in the coupled pipeline. Off by default while benchmarking. -/
  useNominalAbsorption : Bool := false
  /-- Classification read directly off the certified saturation when it decides every class. -/
  useSaturation : Bool := true
  /-- Horn-$\mathcal{SHIQ}$ consequence-based classifier (HornCB). -/
  useHorn : Bool := true
  /-- Skip HornCB when the certified saturation leaves at most `1 / hornCriticalRatio` of the
      classes critical (the tableau then finishes them faster). -/
  hornCriticalRatio : Nat := 4
  /-- Largest ontology (in axioms) for which a global verified model is proposed to seed the
      tableau classifier. -/
  modelSeedMaxAxioms : Nat := 10000
  /-- Parameters of the saturation-coupled search. -/
  coupled : CoupledParams := {}
  deriving Repr, Inhabited, BEq

namespace Strategy

/-- Names accepted by `--strategy`. -/
def presetNames : List String :=
  ["default", "horn-only", "saturation-only", "coupled-only", "tableau-only"]

/-- Named presets. Each keeps the tableau as the final complete fallback. -/
def preset? : String → Option Strategy
  | "default" => some {}
  | "horn-only" => some { useParallelEL := false, useCoupled := false, useSaturation := false }
  | "saturation-only" => some { useParallelEL := false, useCoupled := false, useHorn := false }
  | "coupled-only" => some { useParallelEL := false, useSaturation := false, useHorn := false }
  | "tableau-only" =>
    some { useParallelEL := false, useCoupled := false, useSaturation := false, useHorn := false }
  | _ => none

/-- Set one budget from a `key=value` item of `--budget`. Unknown keys and non-numeric values
    are rejected so typos never pass silently. -/
def setBudget (s : Strategy) (key : String) (v : Nat) : Option Strategy :=
  match key with
  | "sat" => some { s with coupled := { s.coupled with satBudget := v } }
  | "sat-levels" => some { s with coupled := { s.coupled with satLevels := v } }
  | "nodes" => some { s with coupled := { s.coupled with maxLocalNodes := v } }
  | "unsat" => some { s with coupled := { s.coupled with unsatBudget := v } }
  | "crit-abox" => some { s with coupled := { s.coupled with critABoxBudget := v } }
  | "abox-refute" => some { s with coupled := { s.coupled with aboxRefuteBudget := v } }
  | "abox-refute-tries" => some { s with coupled := { s.coupled with aboxRefuteTries := v } }
  | "warm-cache" => some { s with coupled := { s.coupled with warmCacheNodes := v } }
  | "tasks-per-worker" => some { s with coupled := { s.coupled with tasksPerWorker := max 1 v } }
  | "horn-critical-ratio" => some { s with hornCriticalRatio := v }
  | "model-seed-max-axioms" => some { s with modelSeedMaxAxioms := v }
  | "binary-absorption" => some { s with useBinaryAbsorption := v != 0 }
  | "nominal-absorption" => some { s with useNominalAbsorption := v != 0 }
  | _ => none

def budgetKeys : List String :=
  ["sat", "sat-levels", "nodes", "unsat", "crit-abox", "abox-refute", "abox-refute-tries",
   "warm-cache", "tasks-per-worker", "horn-critical-ratio", "model-seed-max-axioms",
   "binary-absorption", "nominal-absorption"]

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
          if k == "shared-seeds" then .ok { s with coupled := { s.coupled with sharedSeeds := seeds } }
          else .ok { s with coupled := { s.coupled with critABoxSeeds := seeds } }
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
      ("parallel_el", toJson s.useParallelEL), ("coupled", toJson s.useCoupled),
      ("saturation", toJson s.useSaturation), ("horn", toJson s.useHorn),
      ("tableau", toJson true)]),
    ("binary_absorption", toJson s.useBinaryAbsorption),
    ("nominal_absorption", toJson s.useNominalAbsorption),
    ("horn_critical_ratio", toJson s.hornCriticalRatio),
    ("model_seed_max_axioms", toJson s.modelSeedMaxAxioms),
    ("coupled", Json.mkObj [
      ("sat", toJson s.coupled.satBudget), ("sat_levels", toJson s.coupled.satLevels),
      ("nodes", toJson s.coupled.maxLocalNodes), ("unsat", toJson s.coupled.unsatBudget),
      ("crit_abox", toJson s.coupled.critABoxBudget), ("abox_refute", toJson s.coupled.aboxRefuteBudget),
      ("abox_refute_tries", toJson s.coupled.aboxRefuteTries),
      ("warm_cache", toJson s.coupled.warmCacheNodes),
      ("shared_seeds", toJson s.coupled.sharedSeeds), ("crit_abox_seeds", toJson s.coupled.critABoxSeeds),
      ("tasks_per_worker", toJson s.coupled.tasksPerWorker)])]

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
  let v := (j.getObjVal? "coupled").toOption.getD Lean.Json.null
  let seeds (k : String) (d : List Nat) : List Nat := ((v.getObjValAs? (List Nat) k).toOption).getD d
  pure {
    useParallelEL := (getBool? eng "parallel_el").getD base.useParallelEL
    useCoupled := (getBool? eng "coupled").getD base.useCoupled
    useSaturation := (getBool? eng "saturation").getD base.useSaturation
    useHorn := (getBool? eng "horn").getD base.useHorn
    useBinaryAbsorption := (getBool? j "binary_absorption").getD base.useBinaryAbsorption
    useNominalAbsorption := (getBool? j "nominal_absorption").getD base.useNominalAbsorption
    hornCriticalRatio := (getNat? j "horn_critical_ratio").getD base.hornCriticalRatio
    modelSeedMaxAxioms := (getNat? j "model_seed_max_axioms").getD base.modelSeedMaxAxioms
    coupled := {
      satBudget := (getNat? v "sat").getD base.coupled.satBudget
      satLevels := (getNat? v "sat_levels").getD base.coupled.satLevels
      maxLocalNodes := (getNat? v "nodes").getD base.coupled.maxLocalNodes
      unsatBudget := (getNat? v "unsat").getD base.coupled.unsatBudget
      critABoxBudget := (getNat? v "crit_abox").getD base.coupled.critABoxBudget
      aboxRefuteBudget := (getNat? v "abox_refute").getD base.coupled.aboxRefuteBudget
      aboxRefuteTries := (getNat? v "abox_refute_tries").getD base.coupled.aboxRefuteTries
      warmCacheNodes := (getNat? v "warm_cache").getD base.coupled.warmCacheNodes
      sharedSeeds := seeds "shared_seeds" base.coupled.sharedSeeds
      critABoxSeeds := seeds "crit_abox_seeds" base.coupled.critABoxSeeds
      tasksPerWorker := max 1 ((getNat? v "tasks_per_worker").getD base.coupled.tasksPerWorker) } }

end Strategy

end Sabrina
