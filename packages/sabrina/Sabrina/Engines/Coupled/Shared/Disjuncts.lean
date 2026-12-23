import Sabrina.Engines.Coupled.Shared.Init
import Sabrina.Engines.Coupled.PseudoMerge

/-! Step 1 of a round: choosing a disjunct for every open disjunction. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Whether disjunct `d` can join node `u` without a visible clash, judging also by what saturation
derives from it. A nominal must be free to extend, or already claimed by `u`. -/
def leafIsSafe (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (satToLoc : Std.HashMap Nat Nat) (u : Nat)
    (lab : Std.HashSet Nat) (ll : Array Nat) (d : Nat) (claimed : Std.HashMap Nat Nat) : Bool := Id.run do
  let t := c.table
  if labelClash c sctx lab d then return false
  if let .atom (.nom _ true) := t.nodes.getD d .top then
    match sctx.st.nodeOf[d]? with
    | none => return false
    | some r =>
      for (jb, _) in sctx.diffIndByNom.getD d #[] do
        if lab.contains jb then return false
      if !sctx.satActive.getD r false then
        if !g.allowCritNoms || !satToLoc.contains r then return false
      else
        let rLab := sctx.st.labels.getD r {}
        let hasExtra := ll.any fun k => !rLab.contains k
        if hasExtra then
          if !sctx.ctx.stNomCanOverride.getD r false then return false
          match claimed[r]? with
          | some uPrev => if uPrev != u then return false
          | none => pure ()
  if let some vd := sctx.st.nodeOf[d]? then
    if vd < sctx.st.rep.size then
      for k in sctx.st.labelList.getD vd #[] do
        if labelClash c sctx lab k then return false
  return true

/-- Choose a disjunct for every open disjunction, starting at the one `prefSeed` selects. -/
def chooseDisjuncts (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState) : SharedState := Id.run do
  let mut s := s0
  let t := c.table
  let curDisj := s.openDisjNodes
  s := { s with openDisjNodes := #[] }
  for u in curDisj do
    if s.bad.getD u true then continue
    let mut madeChoice := false
    let lenU := (s.labelList[u]!).size
    for idx in [0:lenU] do
      if s.bad.getD u true then break
      let j := (s.labelList[u]!)[idx]!
      if let .disj l r := t.nodes.getD j .top then
        if !labeledAlternative t (s.labels[u]!) t.nodes.size l &&
           !labeledAlternative t (s.labels[u]!) t.nodes.size r then
          let leaves := match s.disjLeavesCache[j]? with
            | some ls => ls
            | none => pmFlattenDisj t (t.nodes.size + 1) j
          s := { s with disjLeavesCache := s.disjLeavesCache.insertIfNew j leaves }
          let kLen := leaves.size
          if kLen == 0 then
            s := s.fail u
            break
          let start := g.prefSeed % kLen
          let mut picked? : Option Nat := none
          for off in [0:kLen] do
            let cand := leaves[(start + off) % kLen]!
            if leafIsSafe c sctx g s.satToLoc u (s.labels[u]!) (s.labelList.getD u #[]) cand s.nomClaimedBy then
              picked? := some cand
              break
          match picked? with
          | some d =>
            if !(s.labels[u]!).contains d then
              s := { s with labels := s.labels.modify u (·.insert d) }
              s := { s with labelList := s.labelList.modify u (·.push d) }
              if let .atom (.nom _ true) := t.nodes.getD d .top then
                s := { s with hasNom := s.hasNom.set! u true }
                if let some r := sctx.st.nodeOf[d]? then
                  let rLab := sctx.st.labels.getD r {}
                  if (s.labelList[u]!).any (fun k => !rLab.contains k) then
                    s := { s with nomClaimedBy := s.nomClaimedBy.insert r u }
              s := { s with queue := s.queue.push (u, d) }
              madeChoice := true
              s := { s with changed := true }
          | none =>
            s := s.fail u
            break
    if madeChoice && !s.bad.getD u true then
      s := { s with openDisjNodes := s.openDisjNodes.push u }
  return s

end Sabrina.OWL2.SatGraph.Coupled
