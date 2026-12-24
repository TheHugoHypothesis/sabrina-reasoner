import Sabrina.Engines.Coupled.Refute.State

/-! The deterministic rules of the refutation search. They all log their steps, and do nothing once the
branch has a clash. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

namespace PState

/-- Add the edge `u -ρ→ w` with its super-roles and inverses, and draw what the new edges imply. -/
def addEdgeClosed (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps0 : PState) (ρ u w : Nat) : PState := Id.run do
  let mut ps := ps0
  if ps.clash.isSome then return ps
  let mut added : Array (Nat × Nat × Nat) := #[]
  if !ps.branch.edges.contains (ρ, u, w) then
    ps := ps.addEdgeLocal ρ u w
    added := added.push (ρ, u, w)
  for sup in sctx.ix.superRoles.getD ρ #[] do
    if !ps.branch.edges.contains (sup, u, w) then
      ps := (ps.addEdgeLocal sup u w).logStep (.roleSub u w ρ sup)
      added := added.push (sup, u, w)
  if ρ < c.table.roles.size then
    let invR := sctx.ix.inverse.getD ρ ρ
    if !ps.branch.edges.contains (invR, w, u) then
      ps := (ps.addEdgeLocal invR w u).logStep (.roleInv u w ρ)
      added := added.push (invR, w, u)
      for sup in sctx.ix.superRoles.getD invR #[] do
        if !ps.branch.edges.contains (sup, w, u) then
          ps := (ps.addEdgeLocal sup w u).logStep (.roleSub w u invR sup)
          added := added.push (sup, w, u)
  for (r, x, y) in added do
    if let some cl := checkEdgeClashes c sctx ps r x y then return ps.fail cl
    for j in ps.labels x do
      if let .all ρ' g := c.table.nodes.getD j .top then
        if (sctx.ix.superRoles.getD r #[]).contains ρ' then
          ps := ps.derive c sctx (.allElim x y j r) y g
    if x == y then
      for k in sctx.ctx.selfByRole.getD r #[] do
        ps := ps.derive c sctx (.selfIntro x r k) x k
    ps := ps.deriveExists c sctx x y r
    if ps.clash.isSome then return ps
  return ps

/-- A clash that label `j` of `u` has by itself or with its dual. Premises come without this check. -/
def premiseClash? (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps : PState) (u j : Nat) : Option IntRefute := do
  if let .bottom := c.concept j then return .clashBot u j
  if let some nj := sctx.dualOf.getD j none then
    if ps.has u nj then return .clashDual u j nj
  let v ← sctx.st.nodeOf[j]?
  if v < sctx.st.rep.size && sctx.st.clashed.getD v false then return .clashSat u j
  none

/-- Give `u` all that saturation derives from its label `j`. -/
def transferLabel (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps0 : PState) (u j : Nat) : PState := Id.run do
  let mut ps := ps0
  if ps.transferred.contains (u, j) then return ps
  ps := { ps with transferred := ps.transferred.insert (u, j) }
  let some v := sctx.st.nodeOf[j]? | return ps
  if v ≥ sctx.st.rep.size then return ps
  let ks := (sctx.st.labelList.getD v #[]).filter (!ps.has u ·)
  if !ks.isEmpty then
    ps := ps.logStep (.satTransfer u j ks)
    for k in ks do ps := ps.addLabelLocal c sctx u k
    if ps.clash.isSome then return ps
  -- `L(v) ⊆ L(u)` now, so every `k ∈ L(v)` outside the exceptions is transferred too. The exceptions
  -- are computed over `origNodeOf`, which is `st.nodeOf` when unstacked.
  if sctx.origNodeCount == sctx.st.rep.size then
    if let some opn := sctx.satTransferOpen.getD v none then
      let mut tr := ps.transferred
      ps := { ps with transferred := {} }
      for k in sctx.st.labelList.getD v #[] do
        if !opn.contains k then tr := tr.insert (u, k)
      ps := { ps with transferred := tr }
  return ps

/-- Add the object property assertions about individual `j` at its node. The other individual gets a node
if it has none; in a large ABox only the first few do. -/
def applyObjectAssertions (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps0 : PState) (u j : Nat) :
    PState := Id.run do
  let mut ps := ps0
  let outs := (sctx.objAssByNom.getD j #[]).map fun (r, jb, idx) => (r, jb, idx, true)
  let ins := (sctx.objAssByTgt.getD j #[]).map fun (r, ja, idx) => (r, ja, idx, false)
  for (r, jo, idx, fwd) in outs ++ ins do
    if ps.clash.isSome then return ps
    let .nom a true := c.concept jo | continue
    let known? := (ps.nomNodes[jo]?).filter (ps.has · jo)
    if known?.isNone && c.table.nodes.size > 10000 && ps.nomNodes.size ≥ 16 then continue
    let w := known?.getD ps.branch.nextNode
    if known?.isNone then
      ps := { ps with
        branch := { ps.branch with
          labels := ps.branch.labels.alter w fun o => some ((o.getD {}).insert jo)
          nextNode := w + 1 }
        activeNodes := ps.activeNodes.push w
        labelLists := ps.labelLists.insert w #[jo]
        labelQueue := ps.labelQueue.push (w, jo)
        nomNodes := ps.nomNodes.insert jo w
        log := ps.log.push (.introNom a jo) }
    let (x, y) := if fwd then (u, w) else (w, u)
    if !ps.branch.edges.contains (r, x, y) then
      ps := (ps.logStep (.aboxObj x y idx)).addEdgeClosed c sctx r x y
  return ps

/-- The ABox rules for nominal `j` on `u`. If another node is `j` already, `u` is merged into it and is then
empty. -/
def applyNominal (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps0 : PState) (u j : Nat) : PState := Id.run do
  let mut ps := ps0
  for (jb, idx) in sctx.diffIndByNom.getD j #[] do
    if ps.has u jb then return ps.fail (.clashDiffInd u idx)
  if !sctx.negObjByRole.isEmpty then
    for (r, src) in ps.inn u do
      for (ja, jb, idx) in sctx.negObjByRole.getD r #[] do
        if jb == j && ps.has src ja then return ps.fail (.clashNegObj src u idx)
    for (r, dst) in ps.out u do
      for (ja, jb, idx) in sctx.negObjByRole.getD r #[] do
        if ja == j && ps.has dst jb then return ps.fail (.clashNegObj u dst idx)
  for (k, idx) in sctx.classAssByNom.getD j #[] do ps := ps.derive c sctx (.aboxClass u idx) u k
  for (k, idx) in sctx.sameIndByNom.getD j #[] do ps := ps.derive c sctx (.aboxSame u idx) u k
  for (k, idx, isNeg) in sctx.dataAssByNom.getD j #[] do ps := ps.derive c sctx (.aboxData u idx isNeg) u k
  if ps.clash.isSome then return ps
  match ps.nomNodes[j]? with
  | none => ps := { ps with nomNodes := ps.nomNodes.insert j u }
  | some w => if w != u && ps.has w j then return (ps.logStep (.nomMerge w u j)).applyMerge w u
  let w := (ps.nomNodes[j]?).getD u
  if ps.has w j then ps := ps.applyObjectAssertions c sctx w j
  return ps

/-- What follows from label `j` of `u` by its form. -/
def applyConcept (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps0 : PState) (u j : Nat) : PState := Id.run do
  let mut ps := ps0
  if ps.clash.isSome then return ps
  let t := c.table
  match t.nodes.getD j .top with
  | .conj l r =>
    if !ps.has u l || !ps.has u r then
      ps := ((ps.logStep (.conjElim u j)).addLabelLocal c sctx u l).addLabelLocal c sctx u r
  | .all ρ g =>
    for (r, y) in ps.out u do
      if (sctx.ix.superRoles.getD r #[]).contains ρ then ps := ps.derive c sctx (.allElim u y j r) y g
  | .atom (.self r isPos) =>
    if let some ρ := t.lookupRole r then
      let loop := ps.branch.edges.contains (ρ, u, u)
      if isPos && !loop then ps := (ps.logStep (.selfElim u j ρ)).addEdgeClosed c sctx ρ u u
      else if !isPos && loop then ps := ps.fail (.clashSelfNeg u j ρ)
  | .atom (.nom _ true) => ps := ps.applyNominal c sctx u j
  | _ => pure ()
  return ps

/-- What follows from label `j` of `u` by the TBox, by incoming edges, and by data ranges. -/
def applyAxioms (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps0 : PState) (u j : Nat) : PState := Id.run do
  let mut ps := ps0
  for (rhs, idx) in sctx.tboxByLhs.getD j #[] do ps := ps.derive c sctx (.told u idx) u rhs
  for (r, k) in sctx.ctx.conjByL.getD j #[] do
    if ps.has u r then ps := ps.derive c sctx (.conjIntro u j r k) u k
  for (l, k) in sctx.conjByR.getD j #[] do
    if ps.has u l then ps := ps.derive c sctx (.conjIntro u l j k) u k
  for (k, isR) in sctx.disjByArgDir.getD j #[] do ps := ps.derive c sctx (.disjIntro u j k isR) u k
  if sctx.hasExistFiller.getD j false then
    for (r, src) in ps.inn u do
      for k in sctx.existByRoleFiller.getD (r, j) #[] do
        ps := ps.derive c sctx (.existIntro src u r j k) src k
  if sctx.isDataId.getD j false then
    if let some low := sctx.dataLowerArr.getD j none then
      for k in sctx.ctx.dataAnte do
        if !ps.has u k && dataImplies p low (c.concept k) == some true then
          ps := ps.derive c sctx (.dataImpliesStep u j k) u k
  return ps

/-- Labels and edges that every node has. -/
def seedNodes (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps0 : PState) : PState := Id.run do
  let mut ps := ps0
  if let some topJ := sctx.topId then
    for u in ps.activeNodes do ps := ps.derive c sctx (.addTop u topJ) u topJ
  for u in ps.activeNodes do
    for (r, idx) in sctx.refArr do
      if ps.clash.isNone && !ps.branch.edges.contains (r, u, u) then
        ps := (ps.logStep (.reflexiveEdge u idx)).addEdgeClosed c sctx r u u
  return ps

/-- Compose edges by role chains of length two. Other lengths are not used here. -/
def applyChains (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps0 : PState) : PState := Id.run do
  let mut ps := ps0
  let mut byPair : Std.HashMap (Nat × Nat) (Array (Nat × Nat)) := {}
  let mut firsts : Std.HashSet Nat := {}
  for i in [0:c.chains.size] do
    let ch := c.chains[i]!
    if ch.body.size == 2 then
      let r1 := ch.body[0]!
      firsts := firsts.insert r1
      byPair := byPair.alter (r1, ch.body[1]!) fun o => some ((o.getD #[]).push (ch.head, i))
  if byPair.isEmpty then return ps
  for u in ps.activeNodes do
    for (r1, mid) in ps.out u do
      if !firsts.contains r1 then continue
      for (r2, w) in ps.out mid do
        if let some heads := byPair[(r1, r2)]? then
          for (head, i) in heads do
            if !ps.branch.edges.contains (head, u, w) then
              ps := (ps.logStep (.roleChain #[u, mid, w] #[r1, r2] i)).addEdgeClosed c sctx head u w
              if ps.clash.isSome then return ps
  return ps

/-- Look for a node whose data ranges cannot hold together, among those with new data labels. -/
def checkData (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps0 : PState) : PState := Id.run do
  let mut ps := ps0
  for u in ps.activeNodes do
    let js := (ps.labels u).filter (sctx.isDataId.getD · false)
    if js.size == ps.dataSettled.getD u 0 then continue
    let csp := mkSubjectsDataCSP p [(0, js.toList.map c.concept)] []
    if csp.isSROIQD && (solveDataCSP csp).isNone then return ps.fail (.clashData u js)
    ps := { ps with dataSettled := ps.dataSettled.insert u js.size }
  return ps

/-- Apply the deterministic rules until none is left, or there is a clash. -/
partial def saturate (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps0 : PState) : PState := Id.run do
  let mut ps := ps0.seedNodes c sctx
  while ps.clash.isNone && ps.qHead < ps.labelQueue.size do
    let (u, j) := ps.labelQueue[ps.qHead]!
    ps := { ps with qHead := ps.qHead + 1 }
    if !ps.has u j then continue
    if let some cl := ps.premiseClash? c sctx u j then return ps.fail cl
    ps := (ps.transferLabel c sctx u j).applyConcept c sctx u j
    -- `u` lost its labels if it was merged into another node.
    if ps.has u j then ps := ps.applyAxioms c sctx u j
  if ps.clash.isSome then return ps
  if !c.chains.isEmpty && ps.branch.edges.size > ps.chainsCheckedEdges then
    let numEdges := ps.branch.edges.size
    ps := ps.applyChains c sctx
    if ps.clash.isSome then return ps
    if ps.branch.edges.size > numEdges then return ps.saturate c sctx
    ps := { ps with chainsCheckedEdges := numEdges }
  return ps.checkData c sctx

/-- `saturate` with a log that starts empty. -/
def propagate (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps : PState) : PState :=
  { ps with log := #[] }.saturate c sctx

end PState

end Sabrina.OWL2.SatGraph.Coupled
