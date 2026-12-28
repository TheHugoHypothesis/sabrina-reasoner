import Sabrina.Engines.Coupled.Refute.NominalRules
import Sabrina.Engines.Coupled.Refute.BranchRules
import Sabrina.Observability.MemoryBudget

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

/-- Search for a refutation of the branch `ps0`. The budget is work: every step costs as much
as the branch has labels and edges, since the rules go through them, and four times that if no unit rule applies:
then all the others are tried. Returns also the budget left, and the hashes of the
states that failed. Nothing found means nothing: only refutations are checked. -/
private partial def refute (c : CoreTBox p) (sctx : CoupledSearchCtx) (settings : RefuteSettings)
    (budget : Nat) (ps0 : PState) (failed0 : Std.HashSet UInt64 := {})
    (unitFuel : Nat := initialUnitFuel c sctx) : Option IntRefute × Nat × Std.HashSet UInt64 := Id.run do
  if budget == 0 || Observability.outOfRoom budget then return (none, 0, failed0)
  let ps := ps0.propagate c sctx
  let size := 1 + ps.labelQueue.size + ps.branch.edges.size
  if let some cl := ps.clash then return (some (wrapSteps ps.log cl), budget - size, failed0)
  let rem := budget - size
  let stHash := ps.stateHash
  if failed0.contains stHash then return (none, rem, failed0)
  let failed := failed0
  let done := fun (pf : IntRefute) (rem : Nat) (failed : Std.HashSet UInt64) =>
    (some (wrapSteps ps.log pf), rem, failed)
  -- Running out of budget says nothing about the state.
  let giveUp := fun (rem : Nat) (failed : Std.HashSet UInt64) =>
    (none, rem, if rem > 0 then failed.insert stHash else failed)
  let holdsHere := checkIntRefute c sctx.ix sctx.st ps.branch
  let g : Goal p := { settings with c, sctx, ps, unitFuel }
  let move? := g.nextMove?
  let rem := match move? with
    | some (.forced ..) | some (.closed ..) => rem
    | _ => rem - 3 * size
  let some move := move? | return giveUp rem failed
  match move with
  | .closed pf cost => return done pf (rem - cost) failed
  | .forced u k close =>
    let (pf?, rem, failed) :=
      refute c sctx settings rem (ps.addLabelLocal c sctx u k) failed (unitFuel - 1)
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

/-- What a refutation search found. Only `outOfBudget` can change with a larger budget. -/
inductive RefuteOutcome where
  | refuted (pf : IntRefute)
  | outOfBudget
  | stuck

/-- Search for a refutation of `premises` that the checker accepts, with `budget` work (see `refute`). The
branches may have twice as many nodes in every further turn: one that is full has no moves left, which says
nothing about larger ones (`ore_ont_10621`). -/
def refuteCoupled (c : CoreTBox p) (sctx : CoupledSearchCtx) (premises : Array Nat) (budget : Nat)
    (turn : Nat := 0) : RefuteOutcome :=
  let fail := fun (why : String) (out : RefuteOutcome) =>
    Observability.emit "coupled.unsat_fail" (fun _ => [("why", .str why), ("budget", .nat budget)]) fun _ => out
  let once := fun (settings : RefuteSettings) (again : Unit → RefuteOutcome) =>
    match refute c sctx settings budget (PState.init premises) with
    | (some pf, _, _) =>
      if checkIntRefuteRoot c sctx.ix sctx.st premises pf then .refuted pf else fail "check_rejected" .stuck
    | (none, 0, _) => fail "budget" .outOfBudget
    | (none, _, _) => again ()
  once { maxAnonNodes := 128 * 2 ^ turn } fun _ =>
    if c.chains.isEmpty then fail "exhausted" .stuck
    else once { maxAnonNodes := 384 * 2 ^ turn, chainPrio := true } fun _ => fail "exhausted2" .stuck

/-- The refutation of `refuteCoupled`, if it finds one. -/
def proveUnsatCoupled (c : CoreTBox p) (sctx : CoupledSearchCtx) (premises : Array Nat) (budget : Nat) :
    Option IntRefute :=
  match refuteCoupled c sctx premises budget with
  | .refuted pf => some pf
  | _ => none

end Sabrina.OWL2.SatGraph.Coupled
