import Sabrina.Calculi.Saturation.State

/-! # The data constraints of a node, group by group

The only axioms between two data properties are that one is below the other and that they are disjoint. So the
properties fall into groups which no axiom connects, and the data constraints of a node hold together exactly if those
of every group do. After a new label only the group of its property needs an answer, which takes a few constraints
instead of all those of the node (`relontor`: 60). Only for searches: the kernel solves the whole node. -/

namespace Sabrina.OWL2.SatGraph

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination

structure DataGroups where
  /-- The group of a data concept, by the number of the concept. -/
  ofConcept : Array (Option Nat) := #[]
  /-- What the axioms say about the properties of each group, for the node `0`. -/
  axioms : Array DataCSP := #[]
  /-- Whether the solver decides all ranges in the axioms. Else the kernel accepts no node with data labels. -/
  readable : Bool := true

private def dataProp? : Concept → Option IRI
  | .dataSome dp _ | .dataAll dp _ | .dataMin _ dp _ | .dataMax _ dp _ | .dataValue dp _ _ => some dp
  | _ => none

def DataGroups.build (p : Problem) (concepts : Array Concept) : DataGroups := Id.run do
  let whole := mkSubjectsDataCSP p [(0, [])] []
  let mut next : Std.HashMap IRI (Array IRI) := {}
  for (r, t) in whole.subData ++ whole.disjointData do
    next := next.alter r fun o => some ((o.getD #[]).push t)
    next := next.alter t fun o => some ((o.getD #[]).push r)
  let mut groupOf : Std.HashMap IRI Nat := {}
  let mut count := 0
  let props := concepts.toList.filterMap dataProp? ++ whole.uppers.map (·.dp) ++
    (whole.subData ++ whole.disjointData).map (·.1)
  for dp in props do
    if groupOf.contains dp then continue
    let mut work := #[dp]
    groupOf := groupOf.insert dp count
    while !work.isEmpty do
      let r := work.back!
      work := work.pop
      for t in next.getD r #[] do
        if !groupOf.contains t then
          groupOf := groupOf.insert t count
          work := work.push t
    count := count + 1
  let mut axioms : Array DataCSP := Array.replicate count {}
  let at' := fun (dp : IRI) => groupOf.getD dp 0
  -- From the last to the first, so every group has its axioms in the order of the problem.
  for x in whole.subData.reverse do axioms := axioms.modify (at' x.1) fun a => { a with subData := x :: a.subData }
  for x in whole.disjointData.reverse do
    axioms := axioms.modify (at' x.1) fun a => { a with disjointData := x :: a.disjointData }
  for x in whole.uppers.reverse do axioms := axioms.modify (at' x.dp) fun a => { a with uppers := x :: a.uppers }
  return { ofConcept := concepts.map fun c => (dataProp? c).map at', axioms, readable := whole.isSROIQD }

/-- Whether the data constraints `ds` of a node, all on properties of group `i`, can hold together. -/
def DataGroups.holds (g : DataGroups) (i : Nat) (ds : List Concept) : Bool :=
  let a := g.axioms.getD i {}
  let csp := { a with
    lowers := ds.filterMap (conceptToLower 0)
    uppers := ds.filterMap (conceptToUpper 0) ++ a.uppers }
  g.readable && csp.isSROIQD && (solveDataCSP csp).isSome

end Sabrina.OWL2.SatGraph
