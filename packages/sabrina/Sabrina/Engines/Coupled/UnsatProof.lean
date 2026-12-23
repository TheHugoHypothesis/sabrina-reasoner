import Sabrina.Engines.Coupled.Refute.NominalRules
import Sabrina.Engines.Coupled.Refute.BranchRules

/-! Refutation search with proofs: `proveUnsatCoupled` looks for an `IntRefute` and has the checker accept it. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- The order of nodes for the rules: those connected to the query node `0` first, by distance, and then
the rest, so that unrelated individuals of a large ABox do not take the budget. -/
private def PState.nodeOrder (ps : PState) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert 0
  let mut queue : Array Nat := #[0]
  let mut h := 0
  while h < queue.size do
    let u := queue[h]!
    h := h + 1
    for (_, w) in ps.out u ++ ps.inn u do
      if !seen.contains w then
        seen := seen.insert w
        queue := queue.push w
  let active : Std.HashSet Nat := ps.activeNodes.foldl (·.insert ·) {}
  return queue.filter active.contains ++ ps.activeNodes.filter (!seen.contains ·)

/-- The next move on a branch where no deterministic rule applies. The rules come by priority. In a branch
with individuals, the branching rules finish one node before the next. -/
private def Goal.nextMove? (g : Goal p) : Option Move :=
  let nodes := g.ps.nodeOrder
  let hasIndividuals := !g.ps.nomNodes.isEmpty
  let unitRules : List (Rule p) := [closeRefusedExists, unitDisjunction, unitContraposition, unitUniversal]
  let nominalRules : List (Rule p) :=
    if hasIndividuals then
      [mergeAnyExcess, witnessTooManyNominals, splitExceededMax, splitSuggestedMin, splitDistinctNominals,
       witnessTooFewNominals]
    else []
  let branchRules : List (Rule p) :=
    [enforceMax, splitRefusedUnsup, splitClashingUnsup, splitTowardsUniversal, splitDisjunction, witnessExists,
     splitMissingConjunct, splitLastConjunct, splitLastUnsupConjunct, impliedData]
  let groups := if hasIndividuals then nodes.map (#[·]) else #[nodes]
  ((unitRules ++ nominalRules).findSome? fun rule => rule g nodes).orElse fun _ =>
    groups.findSome? fun group => branchRules.findSome? fun rule => rule g group

/-- Witness existential `j` of `u`, which is `≥cnt ρ.f`, by new nodes with their edges, and give these what `u`
passes on to them. The rest is left to propagation. -/
private def PState.expand (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps0 : PState) (u j ρ f cnt : Nat) :
    PState := Id.run do
  let addEdge := fun (ps : PState) (step : PStep) (r x y : Nat) =>
    if ps.clash.isSome || ps.branch.edges.contains (r, x, y) then ps
    else
      let ps := (ps.addEdgeLocal r x y).logStep step
      { ps with clash := checkEdgeClashes c sctx ps r x y }
  let sup := sctx.ix.superRoles.getD ρ #[]
  let mut ps := { ps0 with
    branch := ps0.branch.addMinWitnesses u ρ f cnt
    expanded := ps0.expanded.insert (u, j)
    log := #[.existsElim u j] }
  for w in [ps0.branch.nextNode : ps0.branch.nextNode + cnt] do
    ps := { ps with
      activeNodes := ps.activeNodes.push w
      labelLists := ps.labelLists.insert w #[f]
      outEdges := ps.outEdges.alter u fun o => some ((o.getD #[]).push (ρ, w))
      inEdges := ps.inEdges.alter w fun o => some ((o.getD #[]).push (ρ, u))
      labelQueue := ps.labelQueue.push (w, f) }
    ps := { ps with clash := checkEdgeClashes c sctx ps ρ u w }
    for s in sup do ps := addEdge ps (.roleSub u w ρ s) s u w
    let invR := sctx.ix.inverse.getD ρ ρ
    let hasInv := ρ < c.table.roles.size
    if hasInv && !ps.branch.edges.contains (invR, w, u) then
      ps := addEdge ps (.roleInv u w ρ) invR w u
      for s in sctx.ix.superRoles.getD invR #[] do ps := addEdge ps (.roleSub w u invR s) s w u
    for k in ps.labels u do
      if let .all r g := c.table.nodes.getD k .top then
        if sup.contains r then ps := ps.derive c sctx (.allElim u w k ρ) w g
    if hasInv then
      for r in sctx.ix.superRoles.getD invR #[] do ps := ps.deriveExists c sctx w u r
    if ps.clash.isSome then return ps
  return ps

private structure RefuteSettings where
  maxAnonNodes : Nat := 128
  chainPrio : Bool := false

/-- How many unit steps in a row are free. -/
private def initialUnitFuel (c : CoreTBox p) (sctx : CoupledSearchCtx) : Nat :=
  if c.table.nodes.size ≤ 4096 then 2048 else if sctx.objAssByNom.isEmpty then 256 else 0

/-- Search for a refutation of the branch `ps0` with at most `budget` calls. Returns also the calls left, and
the hashes of the states that failed. Nothing found means nothing: only refutations are checked. -/
private partial def refute (c : CoreTBox p) (sctx : CoupledSearchCtx) (settings : RefuteSettings)
    (budget : Nat) (ps0 : PState) (failed0 : Std.HashSet UInt64 := {})
    (unitFuel : Nat := initialUnitFuel c sctx) : Option IntRefute × Nat × Std.HashSet UInt64 := Id.run do
  if budget == 0 then return (none, 0, failed0)
  let ps := ps0.propagate c sctx
  if let some cl := ps.clash then return (some (wrapSteps ps.log cl), budget - 1, failed0)
  let stHash := ps.stateHash
  if failed0.contains stHash then return (none, budget - 1, failed0)
  let rem := budget - 1
  let failed := failed0
  let done := fun (pf : IntRefute) (rem : Nat) (failed : Std.HashSet UInt64) =>
    (some (wrapSteps ps.log pf), rem, failed)
  -- Running out of budget says nothing about the state.
  let giveUp := fun (rem : Nat) (failed : Std.HashSet UInt64) =>
    (none, rem, if rem > 0 then failed.insert stHash else failed)
  let holdsHere := checkIntRefute c sctx.ix sctx.st ps.branch
  let g : Goal p := { settings with c, sctx, ps, unitFuel }
  let some move := g.nextMove? | return giveUp rem failed
  match move with
  | .closed pf cost => return done pf (budget - cost) failed
  | .forced u k close =>
    let (pf?, rem, failed) :=
      refute c sctx settings budget (ps.addLabelLocal c sctx u k) failed (unitFuel - 1)
    let some pf := pf? | return giveUp rem failed
    return done (close pf) rem failed
  | .extend u k close =>
    let (pf?, rem, failed) := refute c sctx settings rem (ps.addLabelLocal c sctx u k) failed
    let some pf := pf? | return giveUp rem failed
    return done (if holdsHere pf then pf else close pf) rem failed
  | .split u k₁ k₂ close jump keepUnitFuel =>
    let fuel := if keepUnitFuel then unitFuel else initialUnitFuel c sctx
    let (pf₁?, rem, failed) := refute c sctx settings rem (ps.addLabelLocal c sctx u k₁) failed fuel
    let some pf₁ := pf₁? | return giveUp rem failed
    if jump != .never && holdsHere pf₁ then return done pf₁ rem failed
    let (pf₂?, rem, failed) := refute c sctx settings rem (ps.addLabelLocal c sctx u k₂) failed fuel
    let some pf₂ := pf₂? | return giveUp rem failed
    return done (if jump == .both && holdsHere pf₂ then pf₂ else close pf₁ pf₂) rem failed
  | .expand u j ρ f cnt =>
    if ps.branch.nextNode + cnt > g.nodeCap then return giveUp rem failed
    let ps' := ps.expand c sctx u j ρ f cnt
    if let some cl := ps'.clash then return done (wrapSteps ps'.log cl) rem failed
    let (pf?, rem, failed) := refute c sctx settings rem ps' failed
    let some pf := pf? | return giveUp rem failed
    return done (wrapSteps ps'.log pf) rem failed
  | .merge u j ws rs =>
    let mut merges : List (Nat × Nat × IntRefute) := []
    let mut left := rem
    let mut seen := failed
    for a in [0:ws.size] do
      for b in [a+1:ws.size] do
        let wa := ws[a]!
        let wb := ws[b]!
        if !ps.branch.negs.contains (wa, wb) && !ps.branch.negs.contains (wb, wa) then
          let (pf?, rem', failed') := refute c sctx settings left (ps.applyMerge wa wb) seen
          left := rem'
          seen := failed'
          let some pf := pf? | return giveUp left seen
          merges := (wa, wb, pf) :: merges
    return done (.maxMerge u j ws rs merges) left seen

/-- Run the proof-producing UNSAT tableau and certify the resulting `IntRefute`. -/
def proveUnsatCoupled (c : CoreTBox p) (sctx : CoupledSearchCtx) (premises : Array Nat)
    (budget : Nat := 1500) : Option IntRefute :=
  let ps0 := PState.init premises
  let (pf?, rem, _) := refute c sctx {} budget ps0
  match pf? with
  | some pf =>
    if checkIntRefuteRoot c sctx.ix sctx.st premises pf then some pf
    else Observability.emit "coupled.unsat_fail" (fun _ => [("why", .str "check_rejected"), ("rem", .nat rem)]) fun _ => none
  | none =>
    if rem > 0 && !c.chains.isEmpty then
      let (pf2?, rem2, _) := refute c sctx { maxAnonNodes := 384, chainPrio := true } budget ps0
      match pf2? with
      | some pf2 =>
        if checkIntRefuteRoot c sctx.ix sctx.st premises pf2 then some pf2
        else Observability.emit "coupled.unsat_fail" (fun _ => [("why", .str "check_rejected2"), ("rem", .nat rem2)]) fun _ => none
      | none =>
        Observability.emit "coupled.unsat_fail" (fun _ => [("why", .str (if rem2 == 0 then "budget2" else "exhausted2")), ("rem", .nat rem2)]) fun _ => none
    else
      Observability.emit "coupled.unsat_fail" (fun _ => [("why", .str (if rem == 0 then "budget" else "exhausted")), ("rem", .nat rem)]) fun _ => none

end Sabrina.OWL2.SatGraph.Coupled
