import Sabrina.Engines.Coupled.Shared.State

/-! Starting a shared model from the critical saturation nodes. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- The conjunct of `k` that saturation supports, used as an index key. -/
def supportedConjunct (t : Table) (isUnsupArr : Array Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
    if decide (k < t.concepts.size) && !isUnsupArr.getD k false then some k
    else if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r =>
        (supportedConjunct t isUnsupArr fuel l).orElse fun _ => supportedConjunct t isUnsupArr fuel r
      | _ => none
    else none

/-- Index the unsupported axioms by a supported conjunct of the antecedent, so a node looks only at the
axioms its labels can trigger. Also collect the consequents that force a positive nominal: refuting
the antecedent is better than collapsing every node onto one nominal. -/
def indexUnsup (c : CoreTBox p) (sctx : CoupledSearchCtx) :
    Std.HashMap Nat (Array (Nat × Nat)) × Array (Nat × Nat) × Std.HashSet Nat := Id.run do
  let t := c.table
  let mut byKey : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut keyless : Array (Nat × Nat) := #[]
  let mut rNom : Std.HashSet Nat := {}
  for (lhs, rhs) in sctx.ctx.unsupTBox do
    match supportedConjunct t sctx.isUnsupArr (t.nodes.size + 1) lhs with
    | some key => byKey := byKey.alter key (fun o => some ((o.getD #[]).push (lhs, rhs)))
    | none => keyless := keyless.push (lhs, rhs)
    if !rNom.contains rhs then
      let isNom := fun k => match t.nodes.getD k .top with
        | .atom (.nom _ true) => true | _ => false
      let forcesNom := isNom rhs ||
        (sctx.ctx.toldMap.getD rhs #[]).any isNom ||
        match sctx.st.nodeOf[rhs]? with
        | some vr => (sctx.st.labelList.getD vr #[]).any isNom
        | none => false
      if forcesNom then rNom := rNom.insert rhs
  return (byKey, keyless, rNom)

/-- The universals, at-mosts and existential fillers in a label, for `graftNeeds?`. -/
def graftFacts (c : CoreTBox p) (sctx : CoupledSearchCtx) (ll : Array Nat) :
    Array (Nat × Nat) × Array (Nat × Nat) × Array Nat := Id.run do
  let t := c.table
  let mut uAlls : Array (Nat × Nat) := #[]
  let mut uMaxes : Array (Nat × Nat) := #[]
  let mut uExistFillers : Array Nat := #[]
  for j in ll do
    match t.nodes.getD j .top with
    | .all ρ' g' => uAlls := uAlls.push (ρ', g')
    | .max _ sRole d => uMaxes := uMaxes.push (sRole, d)
    | _ => pure ()
    if sctx.hasExistFiller.getD j false then
      uExistFillers := uExistFillers.push j
  return (uAlls, uMaxes, uExistFillers)

/-- Whether node `u`, with labels `labU` and `graftFacts` as given, may point at saturation node `v`; the
labels `u` then still needs. -/
def graftNeeds? (c : CoreTBox p) (sctx : CoupledSearchCtx) (labU : Std.HashSet Nat)
    (uAlls uMaxes : Array (Nat × Nat)) (uExistFillers : Array Nat) (ρ f cnt v : Nat) :
    Option (Array Nat) := Id.run do
  let t := c.table
  if !sctx.satActive.getD v false || sctx.ctx.stPredSet.contains v then return none
  let vLab := sctx.st.labels.getD v {}
  let vHasNom := sctx.ctx.stHasNom.getD v false
  if !vLab.contains f || (vHasNom && cnt > 1) || edgeHasCharClash sctx ρ vHasNom then
    return none
  let sup := sctx.ix.superRoles.getD ρ #[]
  let invR := sctx.ix.inverse.getD ρ ρ
  let invSups := sctx.ix.superRoles.getD invR #[]
  for (ρ', g') in uAlls do
    if sup.contains ρ' && !vLab.contains g' then return none
    if sctx.ctx.affSet.contains ρ' then
      if let some auto := sctx.ctx.auto? then
        let q0 := auto.init.getD ρ' 0
        let cv := sctx.ctx.stCanonArr.getD v v
        if let some q' := (auto.step.getD q0 {})[ρ]? then
          if !(sctx.ctx.visByPair.getD (ρ', g') {}).contains (cv, q') then
            return none
  for (sRole, d) in uMaxes do
    if sup.contains sRole then
      let dec := labelDecides sctx vLab d
      if !dec then return none
  for r in invSups do
    if !sctx.ctx.affSet.contains r then
      let exR := sctx.ctx.existByRole.getD r #[]
      if !exR.isEmpty then
        if uExistFillers.size < exR.size then
          for ff in uExistFillers do
            for kk in sctx.existByRoleFiller.getD (r, ff) #[] do
              if !vLab.contains kk then return none
        else
          for (ff, kk) in exR do
            if labU.contains ff && !vLab.contains kk then return none
  if vHasNom then
    for j in sctx.st.labelList.getD v #[] do
      if let .max _ sRole _ := t.nodes.getD j .top then
        if invSups.contains sRole then return none
  let mut backNeed : Array Nat := #[]
  let backMap := sctx.satBackAlls.getD v {}
  if !backMap.isEmpty then
    for r in invSups do
      for g' in backMap.getD r #[] do
        if !labU.contains g' then backNeed := backNeed.push g'
  for (sRole, d) in sctx.ctx.tightList.getD v #[] do
    if sup.contains (sctx.ix.inverse.getD sRole sRole) then
      if labU.contains d then return none
      match sctx.dualOf.getD d none with
      | some nd => if !labU.contains nd then backNeed := backNeed.push nd
      | none => return none
  return some backNeed

/-- `graftNeeds?` from the label list of `u`. -/
def graftNeedsOf? (c : CoreTBox p) (sctx : CoupledSearchCtx) (labU : Std.HashSet Nat) (llU : Array Nat)
    (ρ f cnt v : Nat) : Option (Array Nat) := Id.run do
  -- The cheap conditions of `graftNeeds?` first: collecting the facts reads the whole label.
  if !sctx.satActive.getD v false || sctx.ctx.stPredSet.contains v then return none
  let vLab := sctx.st.labels.getD v {}
  let vHasNom := sctx.ctx.stHasNom.getD v false
  if !vLab.contains f || (vHasNom && cnt > 1) || edgeHasCharClash sctx ρ vHasNom then
    return none
  let (uAlls, uMaxes, uExistFillers) := graftFacts c sctx llU
  return graftNeeds? c sctx labU uAlls uMaxes uExistFillers ρ f cnt v

/-- A saturation edge as an edge of a local model. -/
@[inline] def localEdge (e : WitnessEdge) (target : LocalTarget) : LocalEdge :=
  { role := e.role, filler := e.filler, target, count := e.count, group := e.group }

/-- Append root node `u`, a copy of its saturation node. An edge that cannot stay a graft becomes an
existential to witness. -/
def SharedState.initNode (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState) (u : Nat) : SharedState := Id.run do
  let mut s := s0
  let t := c.table
  let v := g.critNodes[u]!
  let mut lab := sctx.st.labels.getD v {}
  let mut ll := sctx.st.labelList.getD v #[]
  let lo := sctx.st.loops.getD v {}
  s := { s with rep := s.rep.push (sctx.st.rep.getD v 0) }
  let edgesSt := sctx.st.out.getD v #[]
  let mut locEdges : Array LocalEdge := Array.mkEmpty edgesSt.size
  let mut maxGrp := 0
  let mut uCacheReady := false
  let mut uAlls : Array (Nat × Nat) := #[]
  let mut uMaxes : Array (Nat × Nat) := #[]
  let mut uExistFillers : Array Nat := #[]
  for e in edgesSt do
    if e.group + 1 > maxGrp then maxGrp := e.group + 1
    let isolateInv := !sctx.ctx.stHasNom.getD e.target false && g.roleInvHitsAff.getD e.role false
    if isolateInv then
      s := s.needWitness u e.role e.filler e.count
    else match s.satToLoc[e.target]? with
    | some u' =>
      locEdges := locEdges.push (localEdge e (.localNode u'))
    | none =>
      if !uCacheReady then
        (uAlls, uMaxes, uExistFillers) := graftFacts c sctx ll
        uCacheReady := true
      if let some backNeed := graftNeeds? c sctx lab uAlls uMaxes uExistFillers e.role e.filler e.count e.target then
        locEdges := locEdges.push (localEdge e (.satNode e.target))
        for g' in backNeed do
          if !lab.contains g' then
            lab := lab.insert g'; ll := ll.push g'; s := { s with queue := s.queue.push (u, g') }
            match t.nodes.getD g' .top with
            | .all ρ' g2 => uAlls := uAlls.push (ρ', g2)
            | .max _ sRole d => uMaxes := uMaxes.push (sRole, d)
            | _ => pure ()
            if sctx.hasExistFiller.getD g' false then
              uExistFillers := uExistFillers.push g'
      else
        s := s.needWitness u e.role e.filler e.count
  s := { s with
    labels := s.labels.push lab
    labelList := s.labelList.push ll
    loops := s.loops.push lo
    out := s.out.push locEdges
    nextGroup := s.nextGroup.push maxGrp }
  let mut hasOpenDisj := false
  let mut affU : Array (Nat × Nat) := #[]
  for j in ll do
    if sctx.isAffAllArr.getD j false then
      if let .all ρ' g' := t.nodes.getD j .top then
        affU := affU.push (ρ', g')
    if sctx.isDataId.getD j false then s := s.noteData u
    match t.nodes.getD j .top with
    | .disj l r =>
      if !hasOpenDisj &&
         !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
        hasOpenDisj := true
    | .max .. =>
      s := s.noteMax u
    | .atom (.nom _ true) =>
      s := { s with hasNom := s.hasNom.set! u true }
      s := { s with queue := s.queue.push (u, j) }
    | _ => pure ()
  if !affU.isEmpty then s := { s with affAlls := s.affAlls.set! u affU }
  if hasOpenDisj then s := { s with openDisjNodes := s.openDisjNodes.push u }
  return s

/-- The initial state: one root node per critical saturation node, linked among themselves. -/
def initShared (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (satToLoc : Std.HashMap Nat Nat) : SharedState := Id.run do
  let m0 := g.critNodes.size
  let mut s : SharedState := {
    satToLoc
    rep := Array.mkEmpty m0, labels := Array.mkEmpty m0, labelList := Array.mkEmpty m0
    out := Array.mkEmpty m0, loops := Array.mkEmpty m0, nextGroup := Array.mkEmpty m0
    inn := Array.replicate m0 #[], bad := Array.replicate m0 false
    hasNom := Array.replicate m0 false, affAlls := Array.replicate m0 #[]
    unsupClean := Array.replicate m0 false, repairedBad := Array.replicate m0 false }
  for u in [0:m0] do
    s := s.initNode c sctx g u
  for u in [0:m0] do
    for e in s.out[u]! do
      if let .localNode u' := e.target then
        if u' < s.inn.size then
          s := { s with inn := s.inn.modify u' (·.push (e.role, u)) }
  return s

end Sabrina.OWL2.SatGraph.Coupled
