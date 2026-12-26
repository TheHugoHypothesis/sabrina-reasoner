import Sabrina.Engines.Coupled.Shared.Init

/-! Step 2 of a round: the deterministic consequences of new labels. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- `∀ρ'.g'` on `u`: pass `g'` to every neighbour. A graft whose target lacks `g'` is witnessed anew. -/
def applyUniversal (sctx : CoupledSearchCtx) (s0 : SharedState)
    (u ρ' g' : Nat) : SharedState := Id.run do
  let mut s := s0
  if (s.loops[u]!).contains ρ' then
    s := s.pend u g'
  let mut detachSat := false
  for e in s.out[u]! do
    if (sctx.ix.superRoles.getD e.role #[]).contains ρ' then
      match e.target with
      | .localNode u' =>
        if u' < s.rep.size && !s.bad.getD u' true then
          s := s.pend u' g'
      | .satNode v =>
        if !(sctx.st.labels.getD v {}).contains g' then
          detachSat := true
  if detachSat then
    if s.round + 3 < maxRounds then
      let mut keptEs : Array LocalEdge := Array.mkEmpty (s.out[u]!).size
      for e in s.out[u]! do
        match e.target with
        | .satNode v =>
          if (sctx.ix.superRoles.getD e.role #[]).contains ρ' &&
             !(sctx.st.labels.getD v {}).contains g' then
            s := s.needWitness u e.role e.filler e.count
          else keptEs := keptEs.push e
        | .localNode _ => keptEs := keptEs.push e
      s := { s with out := s.out.set! u keptEs }
      s := s.touchEdges
    else
      s := s.fail u
  for (rIn, pSrc) in s.inn[u]! do
    if (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ' then
      if pSrc < s.rep.size && !s.bad.getD pSrc true then
        s := s.pend pSrc g'
  return s

/-- `∃r.Self` on `u`: add the loop, its super-roles and inverses, and what a loop implies. -/
def applySelfLoop (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SharedState) (u ρ : Nat) : SharedState := Id.run do
  let mut s := s0
  let t := c.table
  let mut todo : Array Nat := #[ρ]
  let mut th := 0
  while th < todo.size && !s.bad.getD u true do
    let rLoop := todo[th]!
    th := th + 1
    if (s.loops[u]!).contains rLoop then continue
    if sctx.irrefByRole.contains rLoop || sctx.asymByRole.contains rLoop ||
       (sctx.disjByRole.getD rLoop #[]).any (fun (o, _, _) => (s.loops[u]!).contains o) then
      s := s.fail u
      break
    s := s.addLoop u rLoop
    for sup in sctx.ix.superRoles.getD rLoop #[] do
      if !(s.loops[u]!).contains sup then todo := todo.push sup
    let invL := sctx.ix.inverse.getD rLoop rLoop
    if !(s.loops[u]!).contains invL then todo := todo.push invL
    for k in sctx.ctx.selfByRole.getD rLoop #[] do
      s := s.pend u k
    let llLoop := s.labelList[u]!
    let labLoop := s.labels[u]!
    for supR in sctx.ix.superRoles.getD rLoop #[] do
      let exR := sctx.ctx.existByRole.getD supR #[]
      if !exR.isEmpty then
        if llLoop.size < exR.size then
          for f in llLoop do
            if sctx.hasExistFiller.getD f false then
              for k in sctx.existByRoleFiller.getD (supR, f) #[] do
                s := s.pend u k
        else
          for (f, k) in exR do
            if labLoop.contains f then s := s.pend u k
    for jj in s.labelList[u]! do
      if let .all ra ga := t.nodes.getD jj .top then
        if ra == rLoop then s := s.pend u ga
  return s

/-- Nominal `j` on `u`: share labels and loops with the node of the individual. An individual of the base gets one local
node, where all that the model says about it comes together. -/
def applyNominal (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState) (u j : Nat) : SharedState := Id.run do
  let mut s := s0
  s := { s with hasNom := s.hasNom.set! u true }
  match sctx.st.nodeOf[j]? with
  | some r =>
    for (jb, _) in sctx.diffIndByNom.getD j #[] do
      if (s.labels[u]!).contains jb then s := s.fail u
    if !sctx.satActive.getD r false then
      if g.allowCritNoms then
        match s.satToLoc[r]? with
        | some uR =>
          if uR < s.rep.size && !s.bad.getD uR true then
            if u != uR then
              for k in s.labelList[uR]! do
                s := s.pend u k
              for k in s.labelList[u]! do
                s := s.pend uR k
              for ρ in s.loops[uR]! do
                if !(s.loops[u]!).contains ρ then s := s.addLoop u ρ
              for ρ in s.loops[u]! do
                if !(s.loops[uR]!).contains ρ then s := s.addLoop uR ρ
          else s := s.fail u
        | none => s := s.fail u
      else
        s := s.fail u
    else
      if let some h := s.satToLoc[r]? then
        if h != u && !s.bad.getD h true && !s.bad.getD u true then return s.moveTo c sctx u h
      s := { s with satToLoc := s.satToLoc.insert r u }
      for k in sctx.st.labelList.getD r #[] do
        s := s.pend u k
      for ρ in sctx.st.loops.getD r {} do
        if !(s.loops[u]!).contains ρ then
          s := s.addLoop u ρ
  | none => s := s.fail u
  return s

/-- In an ABox model, pass a new label `j` of `u` on to the root of each critical individual it names. -/
def shareWithCritNominals (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState)
    (u j : Nat) : SharedState := Id.run do
  let mut s := s0
  let t := c.table
  if g.allowCritNoms && !s.bad.getD u true && s.hasNom.getD u false then
    for jn in s.labelList[u]! do
      if let .atom (.nom _ true) := t.nodes.getD jn .top then
        if let some r := sctx.st.nodeOf[jn]? then
          if !sctx.satActive.getD r false then
            if let some uR := s.satToLoc[r]? then
              if uR != u && uR < s.rep.size && !s.bad.getD uR true && !(s.labels[uR]!).contains j then
                s := s.pend uR j
  return s

/-- The consequences of label `j` on `u` that follow from its form. -/
def applyConcept (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState) (u j : Nat) : SharedState := Id.run do
  let mut s := s0
  let t := c.table
  match t.nodes.getD j .top with
  | .conj l r =>
    s := (s.pend u l).pend u r
  | .disj l r =>
    if !labeledAlternative t (s.labels[u]!) t.nodes.size l &&
       !labeledAlternative t (s.labels[u]!) t.nodes.size r then
      s := { s with openDisjNodes := s.openDisjNodes.push u }
  | .some ρ f =>
    s := s.needWitness u ρ f 1
  | .min cnt ρ f =>
    if cnt ≥ 1 then s := s.needWitness u ρ f cnt
  | .max .. =>
    s := s.noteMax u
  | .all ρ' g' => s := applyUniversal sctx s u ρ' g'
  | .atom (.self r true) =>
    if let some ρ := t.lookupRole r then s := applySelfLoop c sctx s u ρ
  | .atom (.self r false) =>
    if let some ρ := t.lookupRole r then
      if (s.loops[u]!).contains ρ then s := s.fail u
  | .atom (.nom _ true) => s := applyNominal c sctx g s u j
  | _ => pure ()
  return s

/-- Label `j` of `u` as the filler of existentials that neighbours, or `u` itself, then have. -/
def applyFiller (sctx : CoupledSearchCtx) (s0 : SharedState) (u j : Nat) : SharedState := Id.run do
  let mut s := s0
  let loU := s.loops[u]!
  if !loU.isEmpty then
    for ρ in loU do
      for supR in sctx.ix.superRoles.getD ρ #[] do
        for k in sctx.existByRoleFiller.getD (supR, j) #[] do
          s := s.pend u k
  for (rIn, pSrc) in s.inn[u]! do
    if pSrc < s.rep.size && !s.bad.getD pSrc true then
      for supR in sctx.ix.superRoles.getD rIn #[] do
        for k in sctx.existByRoleFiller.getD (supR, j) #[] do
          s := s.pend pSrc k
  for e in s.out[u]! do
    let invE := sctx.ix.inverse.getD e.role e.role
    for r in sctx.ix.superRoles.getD invE #[] do
      if !sctx.ctx.affSet.contains r then
        for k in sctx.existByRoleFiller.getD (r, j) #[] do
          match e.target with
          | .localNode u' =>
            if u' < s.rep.size && !s.bad.getD u' true then
              s := s.pend u' k
          | .satNode v =>
            if !(sctx.st.labels.getD v {}).contains k then
              s := s.fail u
  return s

/-- The consequences of label `j` on `u` that follow from the TBox and from data ranges. -/
def applyAxioms (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SharedState) (u j : Nat) : SharedState := Id.run do
  let mut s := s0
  for rhs in sctx.ctx.toldMap.getD j #[] do
    s := s.pend u rhs
  for (r, k) in sctx.ctx.conjByL.getD j #[] do
    if (s.labels[u]!).contains r then s := s.pend u k
  for (l, k) in sctx.conjByR.getD j #[] do
    if (s.labels[u]!).contains l then s := s.pend u k
  for k in sctx.ctx.disjByArg.getD j #[] do
    s := s.pend u k
  if sctx.hasExistFiller.getD j false then s := applyFiller sctx s u j
  if sctx.isDataId.getD j false then
    s := s.noteData u
    if let some low := sctx.dataLowerArr.getD j none then
      for k in sctx.ctx.dataAnte do
        if !(s.labels[u]!).contains k then
          if dataForces p low (c.concept k) then
            s := s.pend u k
  return s

/-- Add the gathered labels. -/
def flushPending (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SharedState) : SharedState := Id.run do
  let mut s := s0
  let t := c.table
  let adds := s.pending
  s := { s with pending := #[] }
  for (uTgt, kAdd) in adds do
    if uTgt ≥ s.rep.size || s.bad.getD uTgt true then continue
    if (s.labels[uTgt]!).contains kAdd then continue
    if labelClash c sctx (s.labels[uTgt]!) kAdd then
      s := s.fail uTgt
    else
      s := { s with labels := s.labels.modify uTgt (·.insert kAdd) }
      s := { s with labelList := s.labelList.modify uTgt (·.push kAdd) }
      if sctx.isDataId.getD kAdd false then s := s.noteData uTgt
      if let .atom (.nom _ true) := t.nodes.getD kAdd .top then
        s := { s with hasNom := s.hasNom.set! uTgt true }
      s := { s with queue := s.queue.push (uTgt, kAdd) }
      s := { s with changed := true }
  return s

/-- Draw the consequences of label `j` on `u`, gathering them in `pending`. -/
def applyLabel (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState) (u j : Nat) : SharedState := Id.run do
  let mut s := s0
  let t := c.table
  if u ≥ s.rep.size || s.bad.getD u true then return s
  s := { s with unsupClean := s.unsupClean.set! u false }
  if sctx.isAffAllArr.getD j false then
    if let .all ρ' g' := t.nodes.getD j .top then
      s := { s with affAlls := s.affAlls.modify u (·.push (ρ', g')) }
      s := { s with step6Dirty := true }
      if !s.step6aEdgeDirty then
        s := { s with step6aNewAlls := s.step6aNewAlls.insert (ρ' * sctx.ctx.visNodeStrideG + g') }
  if !(sctx.ctx.accStatesForFiller.getD j #[]).isEmpty then
    s := { s with step6Dirty := true }
  if let some v := sctx.st.nodeOf[j]? then
    if v < sctx.st.rep.size then
      if sctx.st.clashed.getD v false then
        s := s.fail u
        return { s with pending := #[] }
      for k in sctx.st.labelList.getD v #[] do
        if !(s.labels[u]!).contains k then s := s.pend u k
  s := applyConcept c sctx g s u j
  s := shareWithCritNominals c sctx g s u j
  if s.bad.getD u true then return { s with pending := #[] }
  s := applyAxioms c sctx s u j
  return s

/-- Draw the consequences of the queued labels, of all unless the attempt runs out of work. -/
def propagateLabels (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState) : SharedState := Id.run do
  let mut s := s0
  while s.qHead < s.queue.size && !g.outOfWork s do
    let (u, j) := s.queue[s.qHead]!
    s := flushPending c sctx (applyLabel c sctx g { s with qHead := s.qHead + 1 } u j)
  return s

end Sabrina.OWL2.SatGraph.Coupled
