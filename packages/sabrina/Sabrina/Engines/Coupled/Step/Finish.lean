import Sabrina.Engines.Coupled.Step.Basic

/-! Closing a graph without open obligations: certification and repair. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- The search state of a finished graph, so that its open obligations can be propagated again. -/
def stateOfGraph (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : LocalGraph) : SatState := Id.run do
  let mut st := SatState.empty
  for u in [0:g.rep.size] do
    let (_, st1) := st.allocNode c sctx (g.rep.getD u 0)
    st := st1
  for u in [0:g.rep.size] do
    for k in g.labelList.getD u #[] do
      st := st.addLabel c sctx u k
      if st.clashed then return st
    for ρ in g.loops.getD u {} do
      st := st.addLoop sctx u ρ
      if st.clashed then return st
  for u in [0:g.rep.size] do
    for e in g.out.getD u #[] do
      st := st.addEdge c sctx u e.role e.filler e.count e.target (some e.group)
      if st.clashed then return st
  return st.propagate c sctx true

/-- Every obligation is satisfied: certify the graph with `checkLocalModel`. A graph rejected because of
nominal neighbours that had to be cloned is searched once more with the clones as nodes. -/
def finishGraph (c : CoreTBox p) (sctx : CoupledSearchCtx) (search : SearchFn) (s : SatState)
    (repairFuel rem : Nat) : SatStepRes × Nat := Id.run do
  let g := s.toLocalGraphWithOverrides c sctx
  if g.rep.isEmpty then
    return (.incomplete, 0)
  if checkLocalModel c sctx.ix sctx.st sctx.crit sctx.ctx g then
    return (.sat g, rem)
  else if repairFuel > 0 && !g.nomOverrides.isEmpty && g.rep.size ≤ 256 && g.rep.size * 4 < sctx.st.rep.size then
    -- Re-import the override-cloned graph into `SatState` so any `.all` / `existByRole` / chain
    -- obligations triggered across the newly cloned nominal neighbors are propagated and closed.
    let sRep := stateOfGraph c sctx g
    if sRep.clashed then return (.incomplete, rem)
    let sctxRep := { sctx with maxLocalNodes := max sctx.maxLocalNodes (g.rep.size + 64) }
    let (rRep, remRep) := search sctxRep (min rem 64) sRep 0
    match rRep with
    | .sat g' => return (.sat g', remRep)
    | .satCrit sc => return (.satCrit sc, remRep)
    | _ =>
      if g.nomOverrides.size ≥ 32 && sctx.st.rep.size > 4096 then return (.incomplete, 0)
      else return (.incomplete, remRep)
  else if !g.nomOverrides.isEmpty && !sctx.negObjByRole.isEmpty && sctx.st.rep.size ≤ 2000 && g.rep.size * 4 ≥ sctx.st.rep.size then
    return (.clashed, 0)
  else if !g.nomOverrides.isEmpty && g.nomOverrides.size ≥ 32 && sctx.st.rep.size > 4096 then
    return (.incomplete, 0)
  else
    return (.incomplete, rem)

end Sabrina.OWL2.SatGraph.Coupled
