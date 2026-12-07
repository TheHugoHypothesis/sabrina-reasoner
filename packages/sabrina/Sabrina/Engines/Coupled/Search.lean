import Sabrina.Engines.Coupled.Context
import Sabrina.Engines.Coupled.SatState
import Sabrina.Engines.Coupled.SatSearch
import Sabrina.Engines.Coupled.UnsatProof
import Sabrina.Engines.Coupled.SharedModel

/-! # Saturation-coupled tableau search (untrusted)

Umbrella module re-exporting the coupled search engine:
- `Context`: immutable precomputed `CoupledSearchCtx` and `CoupledSubGraphCache`.
- `SatState`: mutable local completion-graph state, deterministic propagation, and graph export.
- `SatSearch`: backtracking satisfiability search (`searchSatCoupled`) and `buildCritABoxModel`.
- `UnsatProof`: proof-producing UNSAT tableau (`proveUnsatCoupled`).
- `SharedModel`: shared multi-root local completion graphs (`buildSharedLocalModel`, hub slicing).

This file also provides the unified entry point `solveCoupled` and cache warm-up `warmCoupledCache`.
-/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-! ### 5. Unified Entry Point & Cache Warm-Up -/

/-- Solve a query `premises` over `(c, sctx)` with certified output:
    - `.sat g` implies `checkLocalModel c sctx.ix sctx.st sctx.crit sctx.ctx g = true`
    - `.unsat pf` implies `checkIntRefuteRoot c sctx.ix sctx.st premises pf = true`
    - `.unknown` means neither succeeded within budget (caller falls back safely). -/
def solveCoupled (c : CoreTBox p) (sctx : CoupledSearchCtx) (premises : Array Nat)
    (cache : CoupledSubGraphCache := {}) (satBudget : Nat := 1500) (unsatBudget : Nat := 1500) : CoupledResult :=
  match searchSatCoupled c sctx premises cache satBudget with
  | .sat g => .sat g
  | .clashed | .incomplete =>
    match proveUnsatCoupled c sctx premises unsatBudget with
    | some pf => .unsat pf
    | none => .unknown

/-- Warm `CoupledSubGraphCache` by pre-solving directly critical saturation nodes bottom-up
    (and recording winning disjunct preferences). Tracks failed nodes across passes so they
    are not redundantly retried. Accepts a caller-supplied `mapFn` (e.g. `mapParallel`) so
    ready nodes in each pass can be solved in parallel while keeping worker-count invariance. -/
def warmCoupledCache (c : CoreTBox p) (sctx : CoupledSearchCtx) (maxNodes : Nat := 512)
    (skipNode : Nat → Bool := fun _ => false)
    (mapFn : (Nat → Nat × Option LocalGraph) → List Nat → List (Nat × Option LocalGraph) :=
      fun f xs => xs.map f) : CoupledSubGraphCache := Id.run do
  if sctx.ctx.unsupTBox.size > 128 then return {}
  let n := sctx.st.rep.size
  let t := c.table
  let mut cache : CoupledSubGraphCache := {}
  let mut failed : Std.HashSet Nat := {}
  let mut solvedCount := 0
  for pass in [0:4] do
    let mut progress := false
    let need := maxNodes - (solvedCount + failed.size)
    if need == 0 then break
    let cap := if pass == 0 then min need 64 else need
    let mut readyNodes : Array Nat := #[]
    for v in [0:n] do
      if readyNodes.size ≥ cap then break
      if !sctx.crit.getD v false || sctx.st.clashed.getD v false ||
         skipNode v || cache.byNode.contains v || failed.contains v then continue
      -- Passes 0..2: solve nodes whose critical children are already cached; pass 3: solve remaining roots
      let ready := pass == 3 || !(sctx.st.out.getD v #[]).any fun e =>
        sctx.crit.getD e.target false && !sctx.st.clashed.getD e.target false && !cache.byNode.contains e.target
      if !ready then continue
      let repJ := sctx.st.rep.getD v 0
      -- Skip nominal nodes and any node whose concept `repJ` already has an active node in
      -- `sctx.st` (e.g. overridden/deactivated critical ABox roots already resolved in `stBase`).
      if (match t.nodes.getD repJ .top with | .atom (.nom _ true) => true | _ => false) then continue
      let alreadyActive := match sctx.st.nodeOf[repJ]? with
        | some w => w < n && !sctx.crit.getD w false && !sctx.st.clashed.getD w false
        | none => false
      if alreadyActive then continue
      readyNodes := readyNodes.push v
    if !readyNodes.isEmpty then
      let cacheSnap := cache
      let results := mapFn (fun v =>
        let repJ := sctx.st.rep.getD v 0
        let seed := sctx.st.labelList.getD v #[]
        let premises := if seed.isEmpty then #[repJ] else seed
        let res := match searchSatCoupled c sctx premises cacheSnap 300 0 with
          | .sat g => some g
          | _ => none
        (v, res)) readyNodes.toList
      for (v, g?) in results do
        match g? with
        | some g =>
          let lab0 := g.labels.getD 0 {}
          let mut pref := cache.disjPrefRight
          for j in g.labelList.getD 0 #[] do
            if let .disj l r := t.nodes.getD j .top then
              if !pref.contains j then
                if lab0.contains r && !lab0.contains l then
                  pref := pref.insert j true
                else if lab0.contains l then
                  pref := pref.insert j false
          let byN := if g.rep.size ≤ 64 then cache.byNode.insert v g else cache.byNode
          cache := { byNode := byN, disjPrefRight := pref }
          solvedCount := solvedCount + 1
          progress := true
        | none =>
          failed := failed.insert v
    if !progress || solvedCount + failed.size ≥ maxNodes then break
  return cache


end Sabrina.OWL2.SatGraph.Coupled
