import Sabrina.Engines.Coupled.Shared.Init
import Sabrina.Engines.Coupled.Shared.ChainUniversals
import Sabrina.Engines.Coupled.Shared.ChainExistentials

/-! Step 6 of a round: role chains. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Draw what local node `w`, which stands for saturation node `v`, implies on its `ρ`-predecessor `u` beyond `v`. -/
def SharedState.drawBackExtra (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) (u ρ v w : Nat) :
    SharedState :=
  if (s.labelList[w]!).size > (sctx.st.labelList.getD v #[]).size then s.drawBack c sctx u ρ w else s

/-- The local node that stands for saturation node `v`, or for an individual that `v` names. -/
def SharedState.localOf? (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) (v : Nat) : Option Nat :=
  let good := fun (r : Nat) => match s.satToLoc[r]? with
    | some w => if s.bad.getD w true then none else some w
    | none => none
  (good v).orElse fun _ =>
    if !sctx.ctx.stHasNom.getD v false then none
    else (sctx.st.labelList.getD v #[]).findSome? fun j => match c.table.nodes.getD j .top with
      | .atom (.nom _ true) => (sctx.st.nodeOf[j]?).bind good
      | _ => none

/-- Append a local copy of saturation node `v`. Its edges go to local copies where there are any. -/
def SharedState.copySatNode (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SharedState) (v : Nat) :
    SharedState := Id.run do
  let mut s := s0
  let t := c.table
  let u := s.rep.size
  let ll := sctx.st.labelList.getD v #[]
  let copyOf? := s0.localOf? c sctx
  let mut edges : Array LocalEdge := #[]
  let mut nextGroup := 0
  for e in sctx.st.out.getD v #[] do
    nextGroup := max nextGroup (e.group + 1)
    edges := edges.push (localEdge e (match copyOf? e.target with
      | some w => .localNode w
      | none => .satNode e.target))
  let mut affAlls : Array (Nat × Nat) := #[]
  for j in ll do
    if sctx.isAffAllArr.getD j false then
      if let .all ρ' g' := t.nodes.getD j .top then affAlls := affAlls.push (ρ', g')
  s := s.pushNode (sctx.st.rep.getD v 0) (sctx.st.labels.getD v {}) ll (sctx.st.loops.getD v {}) edges
    affAlls nextGroup
  s := { s with satToLoc := s.satToLoc.insert v u }
  for j in ll do
    if sctx.isDataId.getD j false then s := s.noteData u
    match t.nodes.getD j .top with
    | .max .. => s := s.noteMax u
    | .atom (.nom _ true) =>
      s := { s with hasNom := s.hasNom.set! u true }
      -- Individuals that are the same share the copy.
      if let some r := sctx.st.nodeOf[j]? then
        if (copyOf? r).isNone then s := { s with satToLoc := s.satToLoc.insert r u }
    | _ => pure ()
  for e in sctx.st.out.getD v #[] do
    if let some w := copyOf? e.target then
      s := { s with inn := s.inn.modify w (·.push (e.role, u)) }
      s := s.drawBackExtra c sctx u e.role e.target w
  return s

/-- Point all edges to the saturation nodes in `copyOf` at their local copies. -/
def SharedState.redirectToCopies (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SharedState) (copyOf : Std.HashMap Nat Nat) : SharedState := Id.run do
  let mut s := s0
  let hit? := fun (e : LocalEdge) => match e.target with
    | .satNode v => (copyOf[v]?).map fun w => (v, w)
    | .localNode _ => none
  for u in [0:s.rep.size] do
    if s.bad.getD u true then continue
    let es := s.out[u]!
    if es.any (hit? · |>.isSome) then
      s := { s with out := s.out.set! u (es.map fun e => match hit? e with
        | some (_, w) => { e with target := .localNode w }
        | none => e) }.touchEdges
      for e in es do
        if let some (v, w) := hit? e then
          s := { s with inn := s.inn.modify w (·.push (e.role, u)) }
          s := s.drawBackExtra c sctx u e.role v w
  return s

/-- Replace the grafts `copies` by local copies, as far as there is room. -/
def SharedState.copyGrafts (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState)
    (copies : Array Nat) : SharedState := Id.run do
  let mut s := s0
  if copies.isEmpty then return s
  let mut copyOf : Std.HashMap Nat Nat := {}
  for v in copies do
    match s.localOf? c sctx v with
    | some w =>
      copyOf := copyOf.insert v w
      s := { s with satToLoc := s.satToLoc.insert v w }
    | none =>
      if s.rep.size < g.maxNodes then
        copyOf := copyOf.insert v s.rep.size
        s := s.copySatNode c sctx v
  return s.redirectToCopies c sctx copyOf

/-- Propagate chain universals and existentials over the whole model, if edges or relevant labels changed.
This waits while labels are still queued, because a chain of witnesses adds one node per round. The
second half of the rounds is left for its results. -/
def propagateChains (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState) :
    SharedState := Id.run do
  let mut s := s0
  if s.qHead < s.queue.size && 2 * s.round < maxRounds then return s
  if !s.step6Dirty then return s
  -- After an edge change all universals run again, else only the new ones.
  let only? := if s.step6aEdgeDirty then none else some s.step6aNewAlls
  s := { s with step6Dirty := false, step6aEdgeDirty := false, step6aNewAlls := {} }
  let some auto := sctx.ctx.auto? | return s
  let m := s.rep.size
  let mut copies : Array Nat := #[]
  let mut copySeen : Std.HashSet Nat := {}
  if (match only? with | some ks => !ks.isEmpty | none => true) then
    let d := Observability.timed "coupled.shared.step6"
      (fun _ => s.chainDemands sctx auto g only?)
      (fun d => [("m", .nat m), ("q", .nat auto.numStates), ("edge", .bool only?.isNone),
                 ("only", .nat (match only? with | some ks => ks.size | none => 0)),
                 ("adds", .nat d.adds.size), ("miss", .nat d.copies.size), ("bad", .nat d.badNodes.size)])
    copies := d.copies
    copySeen := d.copySeen
    for u in d.badNodes do s := s.fail u
    for (u, k) in d.adds do s := s.tryAdd c sctx u k
  if !sctx.ctx.chainExistTriples.isEmpty then
    (s, copies) := s.applyChainExists c sctx g m copies copySeen
  return s.copyGrafts c sctx g copies

end Sabrina.OWL2.SatGraph.Coupled
