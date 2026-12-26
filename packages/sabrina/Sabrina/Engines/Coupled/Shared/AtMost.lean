import Sabrina.Engines.Coupled.Shared.Init

/-! Step 4 of a round: at-most restrictions. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- How many `sRole`-neighbours in `d` node `u` has, by edge groups. -/
def SharedState.countQualified (sctx : CoupledSearchCtx) (s : SharedState) (u sRole d : Nat) : Nat := Id.run do
  let mut grps : Std.HashMap Nat Nat := {}
  for e in s.out[u]! do
    if (sctx.ix.superRoles.getD e.role #[]).contains sRole && s.targetHas sctx e.target d then
      grps := grps.alter e.group fun o => some (max e.count (o.getD 0))
  let selfC := if (s.loops[u]!).contains sRole && (s.labels[u]!).contains d then 1 else 0
  return grps.fold (fun acc _ n => acc + n) selfC

/-- Decide the qualifier `d` of an at-most of `u` on its neighbour `w`: preferably negatively. -/
def SharedState.decideQualifier (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) (u w d : Nat) :
    SharedState :=
  if labelDecides sctx (s.labels[w]!) d then s
  else match sctx.dualOf.getD d none with
    | none => s.fail u
    | some nd =>
      if !labelClash c sctx (s.labels[w]!) nd then s.put w nd
      else if !labelClash c sctx (s.labels[w]!) d then s.put w d
      else s.fail u

/-- Decide the qualifier `d` on every `sRole`-neighbour of `u`. -/
def SharedState.decideQualifiers (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SharedState)
    (u sRole d : Nat) : SharedState := Id.run do
  let mut s := s0
  if (s.loops[u]!).contains sRole then s := s.decideQualifier c sctx u u d
  for e in s.out[u]! do
    if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
      match e.target with
      | .localNode w =>
        if w < s.rep.size && !s.bad.getD w true then s := s.decideQualifier c sctx u w d
      | .satNode v =>
        if !labelDecides sctx (sctx.st.labels.getD v {}) d then s := s.fail u
  return s

/-- Split the edges of `u` that stand for several qualifying neighbours into edges of count one, so that
other witnesses can take the place of single units. -/
def SharedState.splitQualified (sctx : CoupledSearchCtx) (s0 : SharedState) (u sRole d : Nat) :
    SharedState := Id.run do
  let mut s := s0
  let edges := s.out[u]!
  let mut done := false
  let mut es : Array LocalEdge := Array.mkEmpty edges.size
  for e in edges do
    if e.count ≥ 2 && (sctx.ix.superRoles.getD e.role #[]).contains sRole && s.targetHas sctx e.target d then
      es := es.push { e with count := 1 }
      for _ in [1:e.count] do
        let grp := s.nextGroup[u]!
        s := { s with nextGroup := s.nextGroup.set! u (grp + 1) }
        es := es.push { e with count := 1, group := grp }
        if let .localNode w := e.target then
          s := { s with inn := s.inn.modify w (·.push (e.role, u)) }
      done := true
    else es := es.push e
  if !done then return s
  return { s with out := s.out.set! u es }.touchEdges

/-- The edge groups of `u` that count towards `≤ n sRole.d`, with their targets. -/
def SharedState.qualifyingGroups (sctx : CoupledSearchCtx) (s : SharedState) (u sRole d : Nat) :
    Array (Nat × LocalTarget) := Id.run do
  let mut groups : Array (Nat × LocalTarget) := #[]
  let mut seen : Std.HashSet Nat := {}
  for e in s.out[u]! do
    if (sctx.ix.superRoles.getD e.role #[]).contains sRole && s.targetHas sctx e.target d &&
        !seen.contains e.group then
      seen := seen.insert e.group
      groups := groups.push (e.group, e.target)
  return groups

/-- Whether no asymmetric or disjoint roles would meet on one edge if groups `g1` and `g2` merged. -/
def rolesMergeable (sctx : CoupledSearchCtx) (edges : Array LocalEdge) (g1 g2 : Nat) : Bool := Id.run do
  for e1 in edges do
    if e1.group != g1 then continue
    let s1 := sctx.ix.superRoles.getD e1.role #[]
    for e2 in edges do
      if e2.group != g2 then continue
      let s2 := sctx.ix.superRoles.getD e2.role #[]
      for ρ in sctx.ctx.asymIds do
        if s1.contains ρ && s2.contains (sctx.ix.inverse.getD ρ ρ) then return false
      for (a, b) in sctx.ctx.disjIds do
        if s1.contains a && s2.contains b then return false
        if s1.contains (sctx.ix.inverse.getD a a) && s2.contains (sctx.ix.inverse.getD b b) then return false
  return true

/-- The first result of `f` over the pairs of groups. -/
@[specialize] def firstPair? (groups : Array (Nat × LocalTarget))
    (f : Nat → LocalTarget → Nat → LocalTarget → Option α) : Option α := Id.run do
  for aIdx in [0:groups.size] do
    let (g1, t1) := groups.getD aIdx (0, .localNode 0)
    for bIdx in [aIdx+1:groups.size] do
      let (g2, t2) := groups.getD bIdx (0, .localNode 0)
      if let some r := f g1 t1 g2 t2 then return some r
  return none

/-- Whether groups `g1` and `g2` of `u` can merge without breaking an at-least or a role axiom. -/
def SharedState.canMergeGroups (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState)
    (u sRole d g1 g2 : Nat) (sameTarget : Bool) : Bool :=
  mergesBreakMinLevel c sctx (s.labels.getD · {}) s.hasNom s.labelList[u]! (s.out[u]!) sRole d g1 g2 sameTarget == 0 &&
    rolesMergeable sctx (s.out[u]!) g1 g2

/-- Whether `t` meets the fillers of group `g` of `u`. -/
def SharedState.fits (sctx : CoupledSearchCtx) (s : SharedState) (u g : Nat) (t : LocalTarget) : Bool :=
  let lab := s.targetLabels sctx t
  (s.out[u]!).all fun e => e.group != g || lab.contains e.filler

/-- A pair of groups of `u` where the target of one can stand for both, with that target. -/
def SharedState.absorbingPair? (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) (u sRole d : Nat)
    (groups : Array (Nat × LocalTarget)) :
    Option (Nat × LocalTarget × Nat × LocalTarget × LocalTarget) :=
  let edges := s.out[u]!
  firstPair? groups fun g1 t1 g2 t2 =>
    if t1 == t2 || !s.canMergeGroups c sctx u sRole d g1 g2 false then none
    else
      let choice? := if s.fits sctx u g1 t2 then some (g1, t2) else if s.fits sctx u g2 t1 then some (g2, t1) else none
      match choice? with
      | none => none
      | some (gAbs, tKeep) =>
        let accepts := match tKeep with
          | .satNode v => edges.all fun e => e.group != gAbs ||
              graftNeedsOf? c sctx (s.labels[u]!) (s.labelList[u]!) e.role e.filler e.count v == some #[]
          | .localNode w => !s.hasMaxNode.contains w &&
              edges.all fun e => e.group != gAbs || !s.hasNom.getD w false || e.count ≤ 1
        if accepts then some (g1, t1, g2, t2, tKeep) else none

/-- The union of two labels, sorted, unless it clashes. -/
def unionLabel? (c : CoreTBox p) (sctx : CoupledSearchCtx) (ll1 ll2 : Array Nat) : Option (Array Nat) := Id.run do
  let mut lab : Std.HashSet Nat := {}
  for ll in [ll1, ll2] do
    for k in ll do
      if !lab.contains k then
        if labelClash c sctx lab k then return none
        lab := lab.insert k
  return some (lab.toArray.qsort (· < ·))

/-- A pair of groups of `u` whose targets have compatible labels, with the united label, and the node
that already carries it. With `fitting`, one target must meet the fillers of the other group: uniting others
makes one node of two different witnesses, with the obligations of both. -/
def SharedState.unitablePair? (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s : SharedState)
    (u sRole d : Nat) (groups : Array (Nat × LocalTarget)) (fitting : Bool) :
    Option (Nat × LocalTarget × Nat × LocalTarget × Array Nat × Option Nat) :=
  firstPair? groups fun g1 t1 g2 t2 =>
    if t1 == t2 || (fitting && !s.fits sctx u g1 t2 && !s.fits sctx u g2 t1) || !s.canMergeGroups c sctx u sRole d g1 g2 false then none
    else match unionLabel? c sctx (s.targetList sctx t1) (s.targetList sctx t2) with
      | none => none
      | some seeds => match s.seedToNode[(0, seeds)]? with
        | some w => if s.bad.getD w true then none else some (g1, t1, g2, t2, seeds, some w)
        | none => if s.rep.size < g.maxNodes then some (g1, t1, g2, t2, seeds, none) else none

/-- Merge groups `g1` and `g2` of `u`, now on targets `t1` and `t2`, onto the target `t`. -/
def SharedState.mergeGroupsOnto (s0 : SharedState) (u g1 : Nat) (t1 : LocalTarget) (g2 : Nat)
    (t2 t : LocalTarget) : SharedState := Id.run do
  let mut s := s0
  let gMin := min g1 g2
  let es := (s.out[u]!).map fun (e : LocalEdge) =>
    if e.group == g1 || e.group == g2 then { e with group := gMin, target := t } else e
  s := { s with out := s.out.set! u es }
  -- Rebuild the back links of the old targets, and add those of a target that is neither.
  for old in [t1, t2] do
    if let .localNode w := old then
      s := { s with inn := s.inn.modify w (·.filter fun p => p.2 != u) }
      for e in es do
        if e.target == old then s := { s with inn := s.inn.modify w (·.push (e.role, u)) }
  if t != t1 && t != t2 then
    if let .localNode w := t then
      for e in es do
        if e.group == gMin then s := { s with inn := s.inn.modify w (·.push (e.role, u)) }
  return s.touchEdges

/-- Merge one pair of the groups of `u` that count towards `≤ n sRole.d`: a pair with the same target,
else one where a target can stand for both, else onto a node with both labels, if possible of a pair where one
target meets the fillers of both. The flag tells whether
there was such a pair. -/
def SharedState.mergeOnePair (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState)
    (u sRole d : Nat) : SharedState × Bool := Id.run do
  let mut s := s0
  let groups := s.qualifyingGroups sctx u sRole d
  if groups.size ≤ 1 then return (s, false)
  let same? := firstPair? groups fun g1 t1 g2 t2 =>
    if t1 == t2 && s.canMergeGroups c sctx u sRole d g1 g2 true then some (g1, g2) else none
  if let some (g1, g2) := same? then
    let es := (s.out[u]!).map fun (e : LocalEdge) => if e.group == g2 then { e with group := g1 } else e
    return ({ s with out := s.out.set! u es }.touchEdges, true)
  if let some (g1, t1, g2, t2, t) := s.absorbingPair? c sctx u sRole d groups then
    return (s.mergeGroupsOnto u g1 t1 g2 t2 t, true)
  let some (g1, t1, g2, t2, seeds, w?) := s.unitablePair? c sctx g u sRole d groups true
      <|> s.unitablePair? c sctx g u sRole d groups false
    | return (s, false)
  let w := w?.getD s.rep.size
  if w?.isNone then
    let rep := match t1 with
      | .localNode u1 => s.rep.getD u1 d
      | .satNode v1 => sctx.st.rep.getD v1 d
    s := s.pushFresh sctx rep (0, seeds)
    for k in seeds do
      s := s.tryAdd c sctx w k
  return (s.mergeGroupsOnto u g1 t1 g2 t2 (.localNode w), true)

/-- `u` has `mc > cnt` neighbours that count towards `≤ cnt sRole.d`: merge until it has `cnt`. -/
def SharedState.shrinkTo (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState)
    (u cnt sRole d mc : Nat) : SharedState := Id.run do
  let mut s := s0.splitQualified sctx u sRole d
  for _ in [cnt:mc] do
    let (s', merged) := s.mergeOnePair c sctx g u sRole d
    s := s'
    if !merged then
      return if s.round + 3 < maxRounds then s.fail u else s
  return s

/-- `u` already has all neighbours that `≤ n sRole.d` allows, so those that point at it cannot be in `d`. -/
def SharedState.excludeParents (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SharedState)
    (u sRole d : Nat) : SharedState := Id.run do
  let mut s := s0
  let invS := sctx.ix.inverse.getD sRole sRole
  for (rIn, w) in s.inn[u]! do
    if w < s.rep.size && !s.bad.getD w true && (sctx.ix.superRoles.getD rIn #[]).contains invS then
      if (s.labels[w]!).contains d then s := s.fail w
      else match sctx.dualOf.getD d none with
        | some nd => s := s.tryAdd c sctx w nd
        | none => s := s.fail w
  return s

/-- Give the individual `u`, which has an at-most on `sRole`, an edge back to each individual that has it as a neighbour, and
count all edges to one individual once: they go to one node and share a group. -/
def SharedState.tidyNamedEdges (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SharedState) (u sRole : Nat) : SharedState := Id.run do
  let mut s := s0.redirectEdges c sctx u fun v => if sctx.ctx.stHasNom.getD v false then s0.localOf? c sctx v else none
  let over := fun (ρ : Nat) => (sctx.ix.superRoles.getD ρ #[]).contains sRole
  for (rIn, w) in s0.inn[u]! do
    let back := sctx.ix.inverse.getD rIn rIn
    if over back && !s.bad.getD w true && s.hasNom.getD w false &&
        !(s.out[u]!).any (fun e => over e.role && e.target == .localNode w) then
      s := (s.pushEdge u back (s.rep[w]!) 1 (.localNode w)).touchEdges
  let mut kept : Array LocalEdge := #[]
  for e in s.out[u]! do
    if !s.targetNamed sctx e.target then kept := kept.push e
    else match kept.find? (·.target == e.target) with
      | none => kept := kept.push e
      | some first =>
        if !kept.any (fun k => k.target == e.target && k.role == e.role) then kept := kept.push { e with group := first.group }
  if kept != s.out[u]! then s := { s with out := s.out.set! u kept }
  return s

/-- Enforce the at-mosts of all nodes. -/
def enforceShared (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState) :
    SharedState := Id.run do
  let mut s := s0
  let t := c.table
  for u in s.maxNodesArr do
    if u ≥ s.rep.size || s.bad.getD u true then continue
    for j in (s.labelList[u]!).filter (fun j => match t.nodes.getD j .top with | .max .. => true | _ => false) do
      if s.bad.getD u true then break
      if let .max cnt sRole d := t.nodes.getD j .top then
        if sctx.ctx.affSet.contains sRole then
          s := s.fail u; break
        if s.hasNom.getD u false then s := s.tidyNamedEdges c sctx u sRole
        s := s.decideQualifiers c sctx u sRole d
        if s.bad.getD u true then break
        let mc := s.countQualified sctx u sRole d
        if mc > cnt && s.round + 2 < maxRounds then
          s := s.shrinkTo c sctx g u cnt sRole d mc
        else if mc == cnt && !s.hasNom.getD u false then
          s := s.excludeParents c sctx u sRole d
  return s

end Sabrina.OWL2.SatGraph.Coupled
