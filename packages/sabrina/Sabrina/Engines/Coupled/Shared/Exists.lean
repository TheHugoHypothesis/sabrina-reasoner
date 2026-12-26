import Sabrina.Engines.Coupled.Shared.AtMost

/-! Step 3 of a round: witnessing existentials. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Detach the nodes that failed since the last round, and witness anew what they stood for, so that a few
failed nodes do not take the whole model down. -/
def SharedState.detachFailed (c : CoreTBox p) (s0 : SharedState) : SharedState := Id.run do
  let mut s := s0
  let t := c.table
  while s.repairedBad.size < s.rep.size do s := { s with repairedBad := s.repairedBad.push false }
  let mut newlyBad : Array Nat := #[]
  for u in [0:s.rep.size] do
    if s.bad.getD u false && !s.repairedBad.getD u true then
      s := { s with repairedBad := s.repairedBad.set! u true }
      newlyBad := newlyBad.push u
  if !newlyBad.isEmpty then
    let mut touchedSrcs : Std.HashSet Nat := {}
    let mut srcList : Array Nat := #[]
    for uBad in newlyBad do
      for (_, pSrc) in s.inn[uBad]! do
        if pSrc < s.rep.size && !s.bad.getD pSrc true && !touchedSrcs.contains pSrc then
          touchedSrcs := touchedSrcs.insert pSrc
          srcList := srcList.push pSrc
      s := { s with inn := s.inn.set! uBad #[] }
    for u in srcList do
      let oldEs := s.out[u]!
      let newEs := oldEs.filter fun e => match e.target with
        | .localNode u' => !s.bad.getD u' true
        | .satNode _ => true
      if newEs.size < oldEs.size then
        s := { s with out := s.out.set! u newEs }
        s := s.touchEdges
        for j in s.labelList[u]! do
          match t.nodes.getD j .top with
          | .some ρ f => s := s.needWitness u ρ f 1
          | .min cnt ρ f => if cnt ≥ 1 then s := s.needWitness u ρ f cnt
          | _ => pure ()
  return s

/-- Whether `u` already has `cnt` distinct `ρ`-neighbours in `f`. -/
def SharedState.isWitnessed (sctx : CoupledSearchCtx) (s : SharedState) (u ρ f cnt : Nat) : Bool :=
  let edges := s.out[u]!
  (cnt == 1 && (s.loops[u]!).contains ρ && (s.labels[u]!).contains f) ||
  (cnt == 1 && edges.any fun e =>
    (sctx.ix.superRoles.getD e.role #[]).contains ρ && s.targetAlive e.target && s.targetHas sctx e.target f) ||
  edges.any (fun e => e.role == ρ && e.filler == f && e.count ≥ cnt && s.targetAlive e.target) ||
  (collectMinWitnesses [] (fun e =>
      s.targetAlive e.target && !s.targetNamed sctx e.target &&
      (sctx.ix.superRoles.getD e.role #[]).contains ρ && s.targetHas sctx e.target f)
    edges.toList).foldl (fun acc e => acc + e.count) 0 ≥ cnt

/-- Whether the at-mosts of `u` on super-roles `sup` are decided in the label `lab` of a new neighbour. -/
def SharedState.maxesDecidedIn (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) (u : Nat)
    (sup : Array Nat) (lab : Std.HashSet Nat) : Bool :=
  (s.labelList[u]!).all fun j => match c.table.nodes.getD j .top with
    | .max _ sRole d => !sup.contains sRole || labelDecides sctx lab d
    | _ => true

/-- Existentials that a neighbour reached from `u` over an edge with inverse super-roles `invSups` gets,
because `u` is the witness. -/
def SharedState.pushedBack (sctx : CoupledSearchCtx) (s : SharedState) (u : Nat) (invSups : Array Nat) :
    Array Nat := Id.run do
  let ll := s.labelList[u]!
  let mut acc : Array Nat := #[]
  for r in invSups do
    if !sctx.ctx.affSet.contains r then
      let exR := sctx.ctx.existByRole.getD r #[]
      if !exR.isEmpty then
        if ll.size < exR.size then
          for ff in ll do
            if sctx.hasExistFiller.getD ff false then
              acc := acc ++ sctx.existByRoleFiller.getD (r, ff) #[]
        else
          for (ff, kk) in exR do
            if (s.labels[u]!).contains ff then acc := acc.push kk
  return acc

/-- The local copy of the saturation node of `f`, if `u` can point at it without adding to its label. -/
def reusableRoot? (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) (u ρ f cnt : Nat) :
    Option Nat := do
  let w ← s.satToLoc[← sctx.st.nodeOf[f]?]?
  guard (w < s.rep.size && !s.bad.getD w true && !s.hasMaxNode.contains w)
  let lab := s.labels[w]!
  let named := s.hasNom.getD w false
  guard (lab.contains f && (!named || cnt ≤ 1) && !edgeHasCharClash sctx ρ named)
  let sup := sctx.ix.superRoles.getD ρ #[]
  guard <| (s.labelList[u]!).all fun j => match c.table.nodes.getD j .top with
    | .all ρ' g' => !sup.contains ρ' || lab.contains g'
    | .max _ sRole d => !sup.contains sRole || labelDecides sctx lab d
    | _ => true
  guard ((s.pushedBack sctx u (sctx.ix.superRoles.getD (sctx.ix.inverse.getD ρ ρ) #[])).all lab.contains)
  return w

/-- Whether `u` can point at `w`, a witness made earlier for the same seeds. -/
def canShareWitness (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) (u ρ cnt w : Nat) : Bool :=
  let named := s.hasNom.getD w false
  let invSups := sctx.ix.superRoles.getD (sctx.ix.inverse.getD ρ ρ) #[]
  -- `u` would be one neighbour too many for an at-most of `w`.
  let countsBack := s.hasMaxNode.contains w && (s.labelList[w]!).any fun j =>
    match c.table.nodes.getD j .top with
    | .max n sRole d => invSups.contains sRole && (named || (s.countQualified sctx w sRole d ≥ n &&
        !((sctx.dualOf.getD d none).any (s.labels[u]!).contains)))
    | _ => false
  !s.bad.getD w true && !countsBack && (!named || cnt ≤ 1) && !edgeHasCharClash sctx ρ named &&
    s.maxesDecidedIn c sctx u (sctx.ix.superRoles.getD ρ #[]) (s.labels[w]!)

/-- The label a witness of `∃ρ.f` for `u` starts with. -/
def SharedState.witnessSeeds (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) (u ρ f : Nat) :
    Array Nat := Id.run do
  let sup := sctx.ix.superRoles.getD ρ #[]
  let mut seeds : Std.HashSet Nat := ({} : Std.HashSet Nat).insert f
  if let some topJ := sctx.topId then seeds := seeds.insert topJ
  for j in s.labelList[u]! do
    if let .all ρ' g' := c.table.nodes.getD j .top then
      if sup.contains ρ' then seeds := seeds.insert g'
  for k in s.pushedBack sctx u (sctx.ix.superRoles.getD (sctx.ix.inverse.getD ρ ρ) #[]) do
    seeds := seeds.insert k
  return seeds.toArray.qsort (· < ·)

/-- Witness `≥cnt ρ.f` on `u` by the witness node of its seed set, made now if there is none. -/
def SharedState.witnessBySeeds (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx)
    (s0 : SharedState) (u ρ f cnt : Nat) : SharedState := Id.run do
  let mut s := s0
  let seeds := s.witnessSeeds c sctx u ρ f
  let bucket := if g.roleInvHitsAff.getD ρ false then sctx.ix.inverse.getD ρ ρ + 1 else 0
  if let some w := (s.seedToNode[(bucket, seeds)]?).map s.whereIs then
    if canShareWitness c sctx s u ρ cnt w then return s.linkTo c sctx u ρ f cnt w
    if s.bad.getD w true then return s.fail u
  if s.rep.size ≥ g.maxNodes then return s.fail u
  let w := s.rep.size
  s := (s.pushFresh sctx f (bucket, seeds)).pushEdge u ρ f cnt (.localNode w)
  for k in seeds do
    s := s.tryAdd c sctx w k
  return s.touchEdges

/-- Witness `≥cnt ρ.f` on `u`: by a graft onto the saturation graph, by a root node, or by a node of its
own. Edges whose inverse takes part in a chain avoid the first two, so that chains in opposite
directions never meet on a shared node. -/
def SharedState.witness (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx)
    (s0 : SharedState) (u ρ f cnt : Nat) : SharedState := Id.run do
  let mut s := s0
  if sctx.ctx.hasNonSimpleChar then return s.fail u
  let isolate := g.roleInvHitsAff.getD ρ false
  if let some v := sctx.st.nodeOf[f]? then
    if !isolate || sctx.ctx.stHasNom.getD v false then
      if let some need := graftNeedsOf? c sctx (s.labels[u]!) (s.labelList[u]!) ρ f cnt v then
        s := s.pushEdge u ρ f cnt (.satNode v)
        for k in need do
          s := s.tryAdd c sctx u k
        s := s.pullExists c sctx u (sctx.ix.superRoles.getD ρ #[]) (sctx.st.labels.getD v {})
          (sctx.st.labelList.getD v #[])
        return s.touchEdges
  if !isolate then
    if let some w := reusableRoot? c sctx s u ρ f cnt then return s.linkTo c sctx u ρ f cnt w
  if edgeHasCharClash sctx ρ false then return s.fail u
  return s.witnessBySeeds c sctx g u ρ f cnt

/-- Witness the existentials that are still open, and those that a new predecessor does not witness. -/
def witnessExists (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState) :
    SharedState := Id.run do
  let mut s := { s0 with leans := #[] }
  for (u, ρ, f) in s0.leans do
    s := s.needWitness u ρ f 1
  while s.eHead < s.newExists.size do
    let (u, ρ, f, cnt) := s.newExists[s.eHead]!
    s := { s with eHead := s.eHead + 1 }
    if u ≥ s.rep.size || s.bad.getD u true then continue
    if s.isWitnessed sctx u ρ f cnt then continue
    if cnt ≤ 1 && s.leansOn sctx g u ρ f then s := { s with leans := s.leans.push (u, ρ, f) }
    else s := s.witness c sctx g u ρ f cnt
  return s

end Sabrina.OWL2.SatGraph.Coupled
