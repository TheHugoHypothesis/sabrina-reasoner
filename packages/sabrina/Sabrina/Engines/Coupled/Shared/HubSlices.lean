import Sabrina.Engines.Coupled.SatSearch

/-! Shared models made of a few hub nodes, for very many unsupported axioms. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Prepare the full positive hub and 16 partitioned slice seed inputs when `m0 * unsupTBox > 2M`.
    Returns `some (gFull, sctxSlice, sliceSeeds)` so callers can build slices in parallel. -/
def buildHubSliceInputs (c : CoreTBox p) (sctx : CoupledSearchCtx) :
    Option (LocalGraph × CoupledSearchCtx × Array (Array Nat)) := Id.run do
  if sctx.hasAnyNom || sctx.ctx.unsupTBox.size ≤ 32 then return none
  let n := sctx.st.rep.size
  let mut m0 := 0
  for v in [0:n] do
    if sctx.crit.getD v false && !sctx.st.clashed.getD v false then m0 := m0 + 1
  if m0 == 0 || m0 * sctx.ctx.unsupTBox.size ≤ 2_000_000 then return none
  let some topJ := sctx.topId | return none
  let t := c.table
  let mut seenF : Std.HashSet Nat := {}
  let mut fillers : Array Nat := #[]
  for ds in sctx.unsupDuals do
    for nk in ds do
      if let .some _ f := t.nodes.getD nk .top then
        if !seenF.contains f && sctx.isPoolSafeFiller.getD f false then
          seenF := seenF.insert f
          fillers := fillers.push f
  if fillers.size ≤ 32 then return none
  let fullSeeds := #[topJ] ++ fillers
  let .sat gFull := searchSatCoupledOnce c sctx fullSeeds {} 400 | return none
  if gFull.rep.size > 4 || !gFull.nomOverrides.isEmpty then return none
  if fillers.size < 256 then
    return some (gFull, sctx, #[])
  let (st1, crit1) := graftStateWithNodeOf sctx.st sctx.crit gFull
  let ctx1 := buildLocalCertCtx c sctx.ix st1 crit1
  let sctxSlice : CoupledSearchCtx :=
    { buildCoupledSearchCtx c sctx.ix st1 crit1 ctx1 (some sctx.origNodeCount) (some sctx.origNodeOf) with
      maxLocalNodes := 16, noBatchPool := true }
  -- Build `#[topJ]` (all-RHS / zero-positive-filler hub, which refutes all positive classes for
  -- negated-filler queries in O(1)) plus `2 * numBits` binary bit-slices (≤ 24 slices for ≤ 4096
  -- fillers): any two distinct fillers differ in at least one bit, so for leaf negated-filler
  -- classes the matching slices in `sharedRefs` bulk-refute all non-subsumers in O(1).
  let mut numBits := 1
  while numBits < 12 && (1 <<< numBits) < fillers.size do
    numBits := numBits + 1
  let mut sliceSeeds : Array (Array Nat) := Array.mkEmpty (2 * numBits + 1)
  sliceSeeds := sliceSeeds.push #[topJ]
  for b in [0:numBits] do
    let mut s0 : Array Nat := #[topJ]
    let mut s1 : Array Nat := #[topJ]
    for i in [0:fillers.size] do
      if ((i >>> b) &&& 1) == 0 then s0 := s0.push fillers[i]!
      else s1 := s1.push fillers[i]!
    if s0.size > 1 then sliceSeeds := sliceSeeds.push s0
    if s1.size > 1 then sliceSeeds := sliceSeeds.push s1
  return some (gFull, sctxSlice, sliceSeeds)

/-- Build one partitioned slice hub against `sctxSlice` (with `gFull` temporarily grafted). -/
def buildOneHubSlice (c : CoreTBox p) (sctxSlice : CoupledSearchCtx) (seeds : Array Nat) :
    Option LocalGraph := Id.run do
  if seeds.isEmpty then return none
  let (u0, s0) := SatState.empty.allocNode c sctxSlice seeds[0]!
  let mut sInit := s0
  for i in [1:seeds.size] do
    sInit := sInit.addLabel c sctxSlice u0 seeds[i]!
  if sInit.clashed then return none
  let (rS, _) := searchSatAux c sctxSlice {} true 32 sInit 0
  match rS with
  | .sat gS => if gS.rep.size ≤ 4 && gS.nomOverrides.isEmpty then some gS else none
  | _ => none

/-- Combine `gFull` and any certified slice hubs into one `LocalGraph`, remapping edges that
    pointed to the temporarily-grafted `gFull` (`.satNode (n + u)`) back to `.localNode u`. -/
def packHubSlices (n : Nat) (gFull : LocalGraph) (slices : List (Option LocalGraph)) : LocalGraph := Id.run do
  let parts : Array LocalGraph := #[gFull] ++ (slices.filterMap id).toArray
  if parts.size == 1 then return gFull
  let mut rep : Array Nat := #[]
  let mut labels : Array (Std.HashSet Nat) := #[]
  let mut labelList : Array (Array Nat) := #[]
  let mut out : Array (Array LocalEdge) := #[]
  let mut loops : Array (Std.HashSet Nat) := #[]
  let mut pIdx := 0
  for gP in parts do
    let base := rep.size
    for u in [0:gP.rep.size] do
      rep := rep.push gP.rep[u]!
      labels := labels.push gP.labels[u]!
      labelList := labelList.push gP.labelList[u]!
      let es := (gP.out[u]!).map fun e => match e.target with
        | .localNode x => { e with target := .localNode (base + x) }
        | .satNode v =>
          if pIdx > 0 && v ≥ n then { e with target := .localNode (v - n) }
          else e
      out := out.push es
      loops := loops.push gP.loops[u]!
    pIdx := pIdx + 1
  return { rep, labels, labelList, out, loops }

/-- The model for a very large set of unsupported axioms: a few hubs that together refute them. -/
def buildHubModel (c : CoreTBox p) (sctx : CoupledSearchCtx) : Option LocalGraph := do
  let (gFull, sctxSlice, seeds) ← buildHubSliceInputs c sctx
  return packHubSlices sctx.st.rep.size gFull (seeds.toList.map (buildOneHubSlice c sctxSlice))

end Sabrina.OWL2.SatGraph.Coupled
