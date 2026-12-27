import Sabrina.Calculi.Saturation.State

/-! # The data constraints of a node, group by group

The only axioms between two data properties are that one is below the other and that they are disjoint. So the
properties fall into groups which no axiom connects, and the data constraints of a node hold together exactly if those
of every group do. After a new label only the group of its property needs an answer, which takes a few constraints
instead of all those of the node (`relontor`: 60). Only for searches: the kernel solves the whole node.

A search asks about the same few sets of labels on every node and after every step back. So each answer is worked out
once and kept (`Answers`). -/

namespace Sabrina.OWL2.SatGraph

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination

/-- The answers for the sets of labels of a group, each worked out when it is first needed. A set is a path through its
labels in ascending order. -/
inductive Answers where
  | none
  /-- The next label is below `j`, or not. -/
  | split (j : Nat) (below notBelow : Thunk Answers)
  /-- The answer for the labels up to here, and the sets with further labels. -/
  | set (holds : Thunk Bool) (further : Thunk Answers)
  deriving Inhabited

/-- The sets that extend `js` with one of `ids[lo:hi]` and any labels after it. -/
private partial def Answers.extend (solve : List Nat → Bool) (ids : Array Nat) (js : List Nat) (lo hi : Nat) : Answers :=
  if hi ≤ lo then .none
  else if hi == lo + 1 then
    let js := ids[lo]! :: js
    .set (Thunk.mk fun _ => solve js) (Thunk.mk fun _ => extend solve ids js hi ids.size)
  else
    let mid := (lo + hi) / 2
    .split ids[mid]! (Thunk.mk fun _ => extend solve ids js lo mid) (Thunk.mk fun _ => extend solve ids js mid hi)

private partial def Answers.look : Answers → List Nat → Bool
  | .split j below notBelow, k :: js => look (if k < j then below else notBelow).get (k :: js)
  | .set holds _, [_] => holds.get
  | .set _ further, _ :: js => look further.get js
  | _, _ => true

structure DataGroups where
  /-- The group of a data concept, by the number of the concept. -/
  ofConcept : Array (Option Nat) := #[]
  /-- Whether the labels with these numbers, all of the same group, can hold together on a node. -/
  solve : Array (List Nat → Bool) := #[]
  answers : Array Answers := #[]
  /-- The values that individuals are asserted to have. Hardly two individuals have the same ones, so the answers for
  sets with such values are not kept. -/
  asserted : Std.HashSet Nat := {}

private def dataProp? : Concept → Option IRI
  | .dataSome dp _ | .dataAll dp _ | .dataMin _ dp _ | .dataMax _ dp _ | .dataValue dp _ _ => some dp
  | _ => none

def DataGroups.build (p : Problem) (concepts : Array Concept) (asserted : Std.HashSet Nat) : DataGroups := Id.run do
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
  let ofConcept := concepts.map fun c => (dataProp? c).map at'
  let mut ids : Array (Array Nat) := Array.replicate count #[]
  for h : j in [0:ofConcept.size] do
    if let some i := ofConcept[j] then
      if !asserted.contains j then ids := ids.modify i (·.push j)
  -- If the solver does not decide all ranges in the axioms, the kernel accepts no node with data labels.
  let readable := whole.isSROIQD
  let solve := axioms.map fun a js =>
    let ds := js.map (concepts.getD · .top)
    let csp := { a with
      lowers := ds.filterMap (conceptToLower 0)
      uppers := ds.filterMap (conceptToUpper 0) ++ a.uppers }
    readable && csp.isSROIQD && (solveDataCSP csp).isSome
  return { ofConcept, solve, asserted, answers := (solve.zip ids).map fun (f, js) => .extend f js [] 0 js.size }

/-- Whether the labels `js` of a node, all on properties of group `i`, can hold together. -/
def DataGroups.holds (g : DataGroups) (i : Nat) (js : List Nat) : Bool :=
  if js.any g.asserted.contains then (g.solve.getD i fun _ => true) js
  else (g.answers.getD i .none).look (js.mergeSort (· ≤ ·))

end Sabrina.OWL2.SatGraph
