import Sabrina.Strategy.Pipeline.Runtime
import Proofs.Strategy.Pipeline.Runtime

/-! # Strategy record tests

    The default strategy reproduces the v1.3.0 constants, presets and `--budget` parsing behave
    as documented, and the classification answer does not depend on the strategy. -/

namespace SabrinaTests.StrategyTests

open Sabrina
open Sabrina.OWL2
open Sabrina.OWL2.Classification
open Sabrina.OWL2.Classifiers

-- Defaults equal the constants used up to v1.3.0.
#guard
  let s : Strategy := {}
  s.useParallelEL && s.useCoupled && s.useSaturation && s.useHorn &&
  s.hornCriticalRatio == 4 && s.modelSeedMaxAxioms == 10000 &&
  s.coupled.satBudget == 1500 && s.coupled.satLevels == 2 && s.coupled.maxLocalNodes == 96 &&
  s.coupled.unsatBudget == 20000 && s.coupled.critABoxBudget == 200000 &&
  s.coupled.aboxRefuteBudget == 400000 && s.coupled.aboxRefuteTries == 8 && s.coupled.warmCacheNodes == 512 &&
  s.coupled.sharedSeeds == [0, 1] && s.coupled.critABoxSeeds == [0, 1, 2, 3] && s.coupled.tasksPerWorker == 64

-- Every documented preset exists; `default` is the default record.
#guard Strategy.presetNames.all fun n => (Strategy.preset? n).isSome
#guard Strategy.preset? "default" == some {}
#guard (Strategy.preset? "nope").isNone

-- `--budget` parsing.
#guard match ({} : Strategy).applyBudgets "sat=6000,nodes=192,shared-seeds=0:1:2" with
  | .ok s => s.coupled.satBudget == 6000 && s.coupled.maxLocalNodes == 192 && s.coupled.sharedSeeds == [0, 1, 2]
  | .error _ => false
#guard match ({} : Strategy).applyBudgets "bogus=1" with
  | .ok _ => false
  | .error _ => true
#guard match ({} : Strategy).applyBudgets "sat=x" with
  | .ok _ => false
  | .error _ => true

-- JSON round trip of every field through `json` / `ofJson`.
private def sample : Strategy :=
  { useHorn := false, hornCriticalRatio := 3,
    coupled := { satBudget := 7, sharedSeeds := [5], tasksPerWorker := 2 } }

#guard match Strategy.ofJson sample.json with
  | .ok s' => s' == sample
  | .error _ => false

-- The answer does not depend on the strategy (only the engine that finds it does).
private def n (s : String) : ClassExpr := .named ("urn:st:" ++ s)
private def r : ObjectProperty := .named "urn:st:r"
private def ont : Ontology := [
  .subClassOf (n "A") (.union (n "B") (n "C")),
  .subClassOf (n "B") (n "D"),
  .subClassOf (n "C") (n "D"),
  .subClassOf (n "E") (.objectSome r (n "A")),
  .subClassOf (.objectSome r (n "D")) (n "F")]

private def sameHierarchy (h₁ h₂ : ClassHierarchy) : Bool :=
  h₁.consistent == h₂.consistent &&
  h₁.unsatisfiable.all h₂.unsatisfiable.contains && h₂.unsatisfiable.all h₁.unsatisfiable.contains &&
  h₁.subsumptions.all h₂.subsumptions.contains && h₂.subsumptions.all h₁.subsumptions.contains

#guard match classifyOntologyFastRuntime ont [] 2 with
  | some h₀ =>
    h₀.subsumptions.contains ("urn:st:E", "urn:st:F") &&
    Strategy.presetNames.all fun name =>
      match Strategy.preset? name with
      | some s => match classifyOntologyFastRuntime ont [] 2 none false s with
        | some h => sameHierarchy h₀ h
        | none => false
      | none => false
  | none => false

end SabrinaTests.StrategyTests
