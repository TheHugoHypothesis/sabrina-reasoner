import Sabrina.Engines.Coupled.Shared.State

/-! Chain existentials over a whole shared model, followed backwards from their fillers. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Backward search over `(state, filler)` pairs witnessed at the nodes: `at[u]` holds those of `u`, packed
as `state * fStride + filler`. -/
structure ChainWitnesses where
  fStride : Nat
  marks : Array (Std.HashSet Nat)
  /-- The pairs in the order found, as `(node, state, filler)`. -/
  queue : Array (Nat × Nat × Nat) := #[]
  /-- Labels `(node, concept)` that follow in states without predecessors. -/
  adds : Array (Nat × Nat) := #[]

/-- Record that `u` reaches filler `f` from state `q`. -/
def ChainWitnesses.reach (sctx : CoupledSearchCtx) (labels : Array (Std.HashSet Nat)) (w : ChainWitnesses)
    (u q f : Nat) : ChainWitnesses :=
  if (sctx.ctx.revStepMap.getD q {}).isEmpty then
    let ks := sctx.ctx.initToChainAntesF.getD (q, f) #[]
    if ks.isEmpty then w
    else { w with adds := ks.foldl (init := w.adds) fun acc k =>
      if (labels[u]!).contains k then acc else acc.push (u, k) }
  else
    let pk := q * w.fStride + f
    if (w.marks[u]!).contains pk then w
    else { w with marks := w.marks.modify u (·.insert pk), queue := w.queue.push (u, q, f) }

/-- The fillers in the label of `u`, and those that saturation witnesses behind the grafts of `u`. -/
def ChainWitnesses.seed (sctx : CoupledSearchCtx) (s : SharedState) (w0 : ChainWitnesses) (u : Nat) :
    ChainWitnesses := Id.run do
  let mut w := w0
  for f in s.labelList[u]! do
    for q in sctx.ctx.accStatesForFiller.getD f #[] do
      w := w.reach sctx s.labels u q f
  for e in s.out[u]! do
    if let .satNode v := e.target then
      let cv := sctx.ctx.stCanonArr.getD v v
      for (q, q') in sctx.relStepsByRole.getD e.role #[] do
        for f in sctx.ctx.witnessedAt.getD (cv, q') {} do
          w := w.reach sctx s.labels u q f
  return w

/-- All pairs witnessed at the nodes `0 … m-1`. -/
def SharedState.chainWitnesses (sctx : CoupledSearchCtx) (s : SharedState) (numConcepts m : Nat) :
    ChainWitnesses := Id.run do
  let mut w : ChainWitnesses := { fStride := max 1 numConcepts, marks := Array.replicate m {} }
  for u in [0:m] do
    if !s.bad.getD u true then w := w.seed sctx s u
  let mut h := 0
  while h < w.queue.size do
    let (u', q', f) := w.queue[h]!
    h := h + 1
    let back := sctx.ctx.revStepMap.getD q' {}
    for (a, u) in s.inn[u']! do
      if u < m && !s.bad.getD u true then
        for q in back.getD a #[] do w := w.reach sctx s.labels u q f
    for e in s.out[u']! do
      if let .localNode u := e.target then
        if u < m && !s.bad.getD u true then
          for q in back.getD (sctx.ix.inverse.getD e.role e.role) #[] do w := w.reach sctx s.labels u q f
    for a in s.loops[u']! do
      for q in back.getD a #[] do w := w.reach sctx s.labels u' q f
  return w

/-- Whether the pairs `marks` of a node add a label to its graft `v`, seen from `v` over `steps`. -/
def graftGains (sctx : CoupledSearchCtx) (fStride : Nat) (marks : Std.HashSet Nat)
    (steps : Array (Nat × Nat)) (v : Nat) : Bool := Id.run do
  let cv := sctx.ctx.stCanonArr.getD v v
  let lab := sctx.st.labels.getD v {}
  for pk in marks do
    let f := pk % fStride
    for (q, qTo) in steps do
      if qTo == pk / fStride && !(sctx.ctx.witnessedAt.getD (cv, q) {}).contains f then
        if (sctx.ctx.initToChainAntesF.getD (q, f) #[]).any (!lab.contains ·) then return true
  return false

/-- Add a label that a chain existential implies. -/
def SharedState.addFromChain (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) (u k : Nat) :
    SharedState :=
  if (s.labels[u]!).contains k then s
  else if labelClash c sctx (s.labels[u]!) k then s.fail u
  else { s.put u k with step6Dirty := true }

/-- Add the labels that chain existentials imply on the nodes `0 … m-1`. Also returns `copies` extended by
the grafts that gain a label, and so need local copies. -/
def SharedState.applyChainExists (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx)
    (s0 : SharedState) (m : Nat) (copies0 : Array Nat) (seen0 : Std.HashSet Nat) :
    SharedState × Array Nat := Id.run do
  let mut s := s0
  let w := s.chainWitnesses sctx c.table.nodes.size m
  for (u, k) in w.adds do
    if !s.bad.getD u true then s := s.addFromChain c sctx u k
  for (u, q, f) in w.queue do
    if !s.bad.getD u true then
      for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
        s := s.addFromChain c sctx u k
  let mut copies := copies0
  let mut seen := seen0
  for u in [0:m] do
    let marks := w.marks[u]!
    if s.bad.getD u true || marks.isEmpty then continue
    for e in s.out[u]! do
      if let .satNode v := e.target then
        if !sctx.ctx.stHasNom.getD v false && !seen.contains v && s.rep.size + copies.size < g.maxNodes then
          let steps := sctx.relStepsByRole.getD (sctx.ix.inverse.getD e.role e.role) #[]
          if !steps.isEmpty && graftGains sctx w.fStride marks steps v then
            seen := seen.insert v
            copies := copies.push v
  return (s, copies)

end Sabrina.OWL2.SatGraph.Coupled
