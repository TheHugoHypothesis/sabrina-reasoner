import Sabrina.Engines.Coupled.Step.Basic

/-! Witnessing an existential on a local node: seed labels, reuse of existing nodes, fresh nodes. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- The labels a `ρ`-witness of `f` below `u` must start with, sorted. -/
def witnessSeeds (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u ρ f : Nat) : Array Nat := Id.run do
  let t := c.table
  let sup := sctx.ix.superRoles.getD ρ #[]
  let lab := s.labels[u]!
  let invR := sctx.ix.inverse.getD ρ ρ
  let invSups := sctx.ix.superRoles.getD invR #[]
  let mut seedSet : Std.HashSet Nat := ({} : Std.HashSet Nat).insert f
  let uLLD := s.labelList[u]!
  for jj in uLLD do
    if let .all ρ' g' := t.nodes.getD jj .top then
      if sup.contains ρ' then seedSet := seedSet.insert g'
  for r in invSups do
    if !sctx.ctx.affSet.contains r then
      let exR := sctx.ctx.existByRole.getD r #[]
      if !exR.isEmpty then
        if uLLD.size < exR.size then
          for ff in uLLD do
            if sctx.hasExistFiller.getD ff false then
              for kk in sctx.existByRoleFiller.getD (r, ff) #[] do
                seedSet := seedSet.insert kk
        else
          for (ff, kk) in exR do
            if lab.contains ff then seedSet := seedSet.insert kk
  return seedSet.toArray.qsort (· < ·)

/-- The chain states `(pair, state)` that an edge from `u` on `ρ` would inject into its target. -/
def injectedChains (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u ρ : Nat) : Array (Nat × Nat) :=
  let t := c.table
  if sctx.reuseMode ≥ 2 then #[]
  else match sctx.ctx.auto? with
  | none => #[]
  | some auto => Id.run do
    let mut out : Array (Nat × Nat) := #[]
    for (q, pids) in s.chainStatesAtU.getD u #[] do
      if let some q' := (auto.step.getD q {})[ρ]? then
        for pid in pids do
          let (_, g') := s.chainPairs[pid]!
          let isNegOrAll := match t.nodes.getD g' .top with
            | .lit _ false | .all .. => true
            | _ => false
          if isNegOrAll then out := out.push (pid, q')
    return out

/-- Local nodes that may serve as the `ρ`-witness of `f`: the node built from the same seeds, then
nodes carrying all seeds, then nodes for `f` that accept them. Newest first, so stale clashing nodes
never starve newer compatible ones; the self-loop is a candidate when it is safe. -/
def reuseCandidates (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u ρ f cnt : Nat)
    (seedArr : Array Nat) (fromSome hasRelMax : Bool) : Array (Nat × Bool) := Id.run do
  let m := s.rep.size
  let lab := s.labels[u]!
  let edges := s.out[u]!
  let injected := injectedChains c sctx s u ρ
  let chainSubOk := fun (uCand : Nat) =>
    if injected.isEmpty then true
    else
      let stride := max 1 (match sctx.ctx.auto? with | some a => a.numStates | none => 1)
      injected.all fun (pid, q') =>
        (s.chainPairVis.getD pid {}).contains (uCand * stride + q')
  let mut exactCands : Array (Nat × Bool) := #[]
  let mut subRepCands : Array (Nat × Bool) := #[]
  let mut subAnyCands : Array (Nat × Bool) := #[]
  let mut compatRepCands : Array (Nat × Bool) := #[]
  if let some uOldRaw := s.seedToNode[seedArr]? then
    let uR := s.findRoot uOldRaw
    if uR != u && uR < m && (s.mergedInto.getD uR none).isNone && chainSubOk uR then
      exactCands := exactCands.push (uR, false)
  for off in [0:m] do
    let uCand := m - 1 - off
    if (s.mergedInto.getD uCand none).isNone && !exactCands.any (·.1 == uCand) then
      if uCand == u then
        if sctx.reuseMode ≥ 2 && fromSome && cnt == 1 && !hasRelMax && !s.hasNom.getD u false &&
            !edgeHasCharClash sctx ρ false && lab.contains f && seedArr.all lab.contains &&
            chainSubOk u &&
            !edges.any (fun e => e.role == ρ && e.target == .localNode u) then
          subRepCands := subRepCands.push (u, false)
      else
        let labC := s.labels[uCand]!
        if labC.contains f then
          if seedArr.all labC.contains && chainSubOk uCand then
            if s.rep[uCand]! == f then
              if subRepCands.size < 4 then subRepCands := subRepCands.push (uCand, false)
            else if sctx.reuseMode ≥ 2 then
              if subAnyCands.size < 4 then subAnyCands := subAnyCands.push (uCand, false)
        if sctx.reuseMode ≥ 1 && s.rep[uCand]! == f && compatRepCands.size < 4 &&
            !subRepCands.any (·.1 == uCand) && chainSubOk uCand &&
            seedArr.all (s.canAddLabel c sctx uCand) then
          compatRepCands := compatRepCands.push (uCand, true)
  return exactCands ++ subRepCands ++ subAnyCands ++ compatRepCands

/-- Reuse the first candidate that takes the seeds without a clash. A nominal node is reused only
with `allowNom`, for a single witness, when no `ρ`-edge reaches it yet. -/
def reuseNode? {α : Type} (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u ρ f cnt : Nat)
    (seedArr : Array Nat) (fromSome hasRelMax allowNom deferChains : Bool)
    (take : (SatState → SatState) → Option α) : Option α := Id.run do
  let edges := s.out[u]!
  for (uOld, _) in reuseCandidates c sctx s u ρ f cnt seedArr fromSome hasRelMax do
    let nomOk := !s.hasNom.getD uOld false || (allowNom && cnt ≤ 1 &&
      !edges.any (fun e => e.target == .localNode uOld &&
        (sctx.ix.superRoles.getD e.role #[]).contains ρ))
    if uOld < s.rep.size && (s.mergedInto.getD uOld none).isNone && nomOk &&
        s.reuseKeepsPredWitness c sctx u ρ uOld then
      let reuse := fun (s : SatState) => Id.run do
        let mut sR0 := s
        for k in seedArr do
          if !(sR0.labels[uOld]!).contains k then
            sR0 := sR0.addLabel c sctx uOld k
        return (sR0.addEdge c sctx u ρ f cnt (.localNode uOld)).propagate c sctx (!deferChains)
      if let some r := take reuse then return some r
  return none

/-- Reuse only the node built from exactly these seeds. -/
def reuseExact? {α : Type} (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u ρ f cnt : Nat)
    (seedArr : Array Nat) (deferChains : Bool) (take : (SatState → SatState) → Option α) :
    Option α := Id.run do
  let m := s.rep.size
  let edges := s.out[u]!
  if let some uOldRaw := s.seedToNode[seedArr]? then
    let uOld := s.findRoot uOldRaw
    let dupNomReuse := s.hasNom.getD uOld false &&
      edges.any (fun e => e.target == .localNode uOld && (sctx.ix.superRoles.getD e.role #[]).contains ρ)
    if uOld < m && !dupNomReuse && (!s.hasNom.getD uOld false || cnt ≤ 1) &&
        s.reuseKeepsPredWitness c sctx u ρ uOld then
      return take fun s => (s.addEdge c sctx u ρ f cnt (.localNode uOld)).propagate c sctx (!deferChains)
  return none

/-- Allocate a node for `f` carrying the seeds. `remember` records it for reuse. -/
def SatState.allocSeeded (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (f : Nat)
    (seedArr : Array Nat) (remember : Bool) : Nat × SatState := Id.run do
  let (uNew, s1) := s.allocNode c sctx f
  let mut s2 := if remember then { s1 with seedToNode := s1.seedToNode.insert seedArr uNew } else s1
  for k in seedArr do
    s2 := s2.addLabel c sctx uNew k
  return (uNew, s2)

end Sabrina.OWL2.SatGraph.Coupled
