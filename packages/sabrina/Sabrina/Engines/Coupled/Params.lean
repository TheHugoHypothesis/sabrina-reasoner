/-!
# Coupled search parameters

Knobs of the untrusted Coupled search (`Engines/Coupled/Search.lean`) and of the Coupled classifier that drives
it. They only steer search: every answer is still certified by the Kernel, so no value can make an
answer wrong; a too-small value only makes a procedure fall back to the next engine.

Defaults are exactly the constants used up to v1.3.0. The `Strategy` record (layer 5,
`Strategy/Config.lean`) owns an instance of this record and passes it down.
-/

namespace Sabrina.OWL2.SatGraph.Coupled

structure CoupledParams where
  /-- Call budget of the first local completion-graph search per query (`searchSatCoupled`). -/
  satBudget : Nat := 1500
  /-- Escalation levels after an `.incomplete` search: each level multiplies the budget by 4 and
      the local-node cap by 2. -/
  satLevels : Nat := 2
  /-- Initial cap on local completion-graph nodes per query. -/
  maxLocalNodes : Nat := 96
  /-- Work of the refutation search (`refuteCoupled`) and of the hypertableau in their first turn
      (`takeTurns`): each further turn has four times as much. -/
  unsatBudget : Nat := 20000
  /-- Budget of the critical-ABox model search (`buildCritABoxModel`). -/
  critABoxBudget : Nat := 200000
  /-- Work of each attempt to refute a critical individual (inconsistent ABox). -/
  aboxRefuteBudget : Nat := 400000
  /-- Number of critical individuals tried when refuting the ABox. -/
  aboxRefuteTries : Nat := 8
  /-- Number of critical saturation nodes pre-solved when warming the sub-graph cache. -/
  warmCacheNodes : Nat := 512
  /-- Disjunct-choice seeds of the shared multi-root models built before the per-class phase. -/
  sharedSeeds : List Nat := [0, 1]
  /-- Seeds of the shared models tried for critical ABox individuals before `buildCritABoxModel`. -/
  critABoxSeeds : List Nat := [0, 1, 2, 3]
  /-- Parallel tasks spawned per worker in the per-class phase (work granularity). -/
  tasksPerWorker : Nat := 64
  deriving Repr, Inhabited, BEq

end Sabrina.OWL2.SatGraph.Coupled
