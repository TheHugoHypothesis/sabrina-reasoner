import Sabrina.Engines.Saturation.Status.State

/-! Reasons for a node to be critical that show in its labels and edges: open disjunctions, at-mosts,
individuals and data. -/

namespace Sabrina.OWL2.SatGraph

open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned

variable {p : Problem}

namespace StatusAcc

/-- Record the nodes with individuals and the tight at-mosts. The other checks need them of all nodes. -/
def findTight (acc : StatusAcc) (x : StatusCtx p) : StatusAcc := Id.run do
  let mut acc := acc
  if !x.hasMax && !x.hasNominals then return acc
  for v in [0:x.numNodes] do
    for j in x.labelList v do
      match x.node j with
      | .atom (.nom _ true) => acc := acc.setHasNominal v
      | .max m s d =>
        let k := mergeCandidates x.c x.ix x.st v s d
        if k == m then acc := acc.addTight v s d
        if k > m then acc := acc.mark v 2
      | _ => pure ()
  return acc

/-- At-most `≤m s.d` of `v`: whether a neighbour is in `d` must be decided. -/
private def checkMax (acc : StatusAcc) (x : StatusCtx p) (v s d : Nat) : StatusAcc :=
  let nd? := x.dual? d
  let undecided := fun (lab : Std.HashSet Nat) => !lab.contains d && !(nd?.map lab.contains).getD false
  let acc := acc.markIf (x.chained.contains s) v 6
  acc.markIf (((x.loops v).contains s && undecided (x.labels v)) ||
    (x.out v).any fun e => x.roleSub e.role s && undecided (x.labels e.target)) v 3

/-- Nominal `j` of `v`: neighbours that the graph does not show may count for its at-mosts, and `v` may not
know more than the node of the individual. -/
private def checkNominal (acc : StatusAcc) (x : StatusCtx p) (v j : Nat) : StatusAcc := Id.run do
  let mut acc := acc.setNomDep v
  let ll := x.labelList v
  let outV := x.out v
  -- This applies to every node of an individual, representative or not.
  for k in ll do
    let .max m r _ := x.node k | continue
    let outCount := outV.foldl (fun n e => if x.roleSub e.role r then n + e.count else n) 0
    let selfCanon := ll.all fun jn => match x.node jn with
      | .atom (.nom _ true) => x.st.nodeOf[jn]? == some v
      | _ => true
    let incoming := (x.inn v).any fun (ρ, u) =>
      x.roleSub (x.inv ρ) r &&
      !(selfCanon && acc.isNominal u && outV.any (fun e => x.roleSub e.role r && e.target == u))
    let loop := (x.loops v).toList.any (x.roleSub · r)
    acc := acc.markIf (incoming || loop || decide (outCount > m)) v 51
  match x.st.nodeOf[j]? with
  | some r => return acc.markIf (r != v && !ll.all (x.labels r).contains) v 52
  | none => return acc.mark v 53

private def checkLabel (acc : StatusAcc) (x : StatusCtx p) (v j : Nat) : StatusAcc :=
  let t := x.c.table
  match x.node j with
  | .disj l r =>
    let lab := x.labels v
    if !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
      (acc.mark v 0).addOpenDisj j
    else acc
  | .all ρ g =>
    let acc := if x.chained.contains ρ && !acc.crit.getD v false then acc.addChainUniv ρ g v else acc
    acc.markIf ((x.out v).any fun e => x.roleSub e.role ρ && !(x.labels e.target).contains g) v 1
  | .max _ s d => acc.checkMax x v s d
  | .atom (.self r false) => acc.markIf ((t.lookupRole r).any x.chained.contains) v 6
  | .atom (.self ..) => acc
  | .atom (.nom _ true) => acc.checkNominal x v j
  | .atom (.nom a false) =>
    let acc := acc.setNomDep v
    match (t.lookup (.nom a true)).bind (x.st.nodeOf[·]?) with
    | some r =>
      if x.st.clashed.getD r false then acc.mark v 53
      else if r != v then acc.addNegNomWatch r v
      else acc
    | none => acc.mark v 53
  | .atom (.dataSome ..) | .atom (.dataAll ..) | .atom (.dataValue ..)
  | .atom (.dataMin ..) | .atom (.dataMax ..) => acc
  | .atom _ => acc.mark v 54
  | _ => acc

/-- Successors of `v` that count `v` for a tight at-most, and several successors that are one individual. -/
private def checkSuccessors (acc : StatusAcc) (x : StatusCtx p) (v : Nat) : StatusAcc := Id.run do
  let mut acc := acc
  let lab := x.labels v
  for e in x.out v do
    let w := e.target
    if acc.isNominal w then
      acc := acc.markIf (decide (e.count > 1)) v 51
    else
      for (s, d) in acc.tightBounds.getD w #[] do
        if x.roleSub e.role (x.inv s) then
          acc := acc.markIf (lab.contains d || !((x.dual? d).map lab.contains).getD false) v 4
  return acc

/-- The checks of every label and every edge. -/
def checkNodes (acc : StatusAcc) (x : StatusCtx p) : StatusAcc := Id.run do
  let mut acc := acc
  for v in [0:x.numNodes] do
    for j in x.labelList v do acc := acc.checkLabel x v j
    if x.hasNominals || x.hasMax then acc := acc.checkSuccessors x v
  return acc

/-- Data ranges outside the decided fragment, and data ranges on the left of axioms that are neither implied
nor excluded. -/
def checkData (acc : StatusAcc) (x : StatusCtx p) : StatusAcc := Id.run do
  let t := x.c.table
  let mut acc := acc
  if !t.concepts.any isDataConcept then return acc
  let supersOf := buildDataSupersMap p
  let antecedents := buildDataAnteByProp t (dataAntecedents x.c x.ix)
  for v in [0:x.numNodes] do
    let ds := nodeData t x.st v
    if ds.isEmpty then continue
    let csp := SROIQD.Termination.mkSubjectsDataCSP p [(0, ds)] []
    acc := acc.markIf (!csp.isSROIQD) v 55
    let lab := x.labels v
    let undecided := ds.any fun d => match dataLower d with
      | none => false
      | some low =>
        let supers := supersOf[low.1]?.getD [low.1]
        supers.any fun dp => (antecedents[dp]?.getD #[]).any fun k =>
          !lab.contains k && t.concepts[k]?.any fun con => (dataImpliesWith supers low con).isNone
    acc := acc.markIf undecided v 56
  return acc

end StatusAcc

end Sabrina.OWL2.SatGraph
