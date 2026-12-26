import Sabrina.Engines.Coupled.Shared.Hygiene
import Sabrina.Engines.Coupled.Shared.Individuals

/-! Turning a finished shared state into a local model. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- The surviving nodes, renumbered, with their old numbers. -/
def SharedState.compact (s : SharedState) : LocalGraph × Array Nat := Id.run do
  let mut newOf : Array Nat := Array.replicate s.rep.size 0
  let mut kept : Array Nat := #[]
  for u in [0:s.rep.size] do
    if !s.bad.getD u true then
      newOf := newOf.set! u kept.size
      kept := kept.push u
  let graph : LocalGraph := {
    rep := kept.map (s.rep[·]!)
    labels := kept.map (s.labels[·]!)
    labelList := kept.map (s.labelList[·]!)
    loops := kept.map (s.loops[·]!)
    out := kept.map fun u => (s.out[u]!).map fun e => match e.target with
      | .localNode w => { e with target := .localNode newOf[w]! }
      | .satNode _ => e
    leaning := s.leaning.fold (init := {}) fun acc u => if s.bad.getD u true then acc else acc.insert newOf[u]! }
  return (graph, kept)

/-- Let local node `u` replace saturation node `r`, for each `(r, u)`. A node that replaces several is repeated once
for each, as it stands for the same individual under all their names. -/
def addOverrides (sctx : CoupledSearchCtx) (graph : LocalGraph) (overrides : Array (Nat × Nat)) : LocalGraph := Id.run do
  let mut graph := graph
  let mut used : Std.HashSet Nat := {}
  for (r, u) in overrides do
    let name := sctx.st.rep.getD r 0
    if !used.contains u then
      used := used.insert u
      graph := { graph with
        rep := graph.rep.set! u name
        nomOverrides := graph.nomOverrides.push (r, u) }
    else
      graph := { graph with
        nomOverrides := graph.nomOverrides.push (r, graph.rep.size)
        rep := graph.rep.push name
        labels := graph.labels.push graph.labels[u]!
        labelList := graph.labelList.push graph.labelList[u]!
        out := graph.out.push graph.out[u]!
        loops := graph.loops.push graph.loops[u]! }
  return graph

/-- Drop the nodes that fail a check, and all that depend on them, and pack the rest. -/
def SharedState.finish (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState) :
    Option LocalGraph := Id.run do
  let (s, overrides, unused) := ((s0.checkData c sctx).checkNodes c sctx g).keepIndividuals c sctx
  let (graph, kept) := s.compact
  if kept.isEmpty then return none
  let newOf : Std.HashMap Nat Nat := (kept.zipIdx).foldl (fun m x => m.insert x.1 x.2) {}
  return some { addOverrides sctx graph (overrides.map fun x => (x.1, newOf.getD x.2 0)) with nomDeact := unused }

end Sabrina.OWL2.SatGraph.Coupled
