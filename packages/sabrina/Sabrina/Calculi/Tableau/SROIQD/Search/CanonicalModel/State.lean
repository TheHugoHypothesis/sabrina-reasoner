import Sabrina.Calculi.Tableau.SROIQD.Search.MergeAndNext

/-! The state from which `tryCanonicalModel` builds a finite model: nodes with labels, closed edges and data
values, with indexes. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole)
open Sabrina.OWL2.Datatypes (Value decodeLiteral)

open Sabrina.OWL2.DataRanges (compile)

namespace CanonicalModel

scoped instance : Hashable DataRange := ⟨hashDataRange⟩
scoped instance : Hashable Concept := ⟨hashConcept⟩
scoped instance : LawfulHashable DataRange := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩
scoped instance : LawfulHashable Concept := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

/-- Push `v` onto the list of `k`. -/
@[inline] def consAt [BEq K] [Hashable K] (m : Std.HashMap K (List V)) (k : K) (v : V) : Std.HashMap K (List V) :=
  m.alter k fun o => some (v :: o.getD [])

structure State where
  nodes : Array Nat := #[]
  nextNode : Nat := 0
  labels : PackedIndex Nat Concept := PackedIndex.empty
  labelsByNode : Std.HashMap Nat (List Concept) := {}
  /-- Labels that are still to be added. -/
  pending : Array (Nat × Concept) := #[]
  labelsChanged : Bool := true
  /-- The nodes with a new label, edge or value since the axioms were last applied, with repetitions. -/
  touched : Array Nat := #[]
  -- Nodes and labels by the form of the label.
  classNodes : Std.HashMap IRI (List Nat) := {}
  negClassNodes : Std.HashMap IRI (List Nat) := {}
  nomNodes : Std.HashMap (String × String) (List Nat) := {}
  somes : Array (Nat × OrientedRole × Concept) := #[]
  mins : Array (Nat × Nat × OrientedRole × Concept) := #[]
  maxes : Array (Nat × Nat × OrientedRole × Concept) := #[]
  /-- Pairs of nodes that must be one, because both are the same individual. -/
  same : List (Nat × Nat) := []
  alls : Std.HashMap (OrientedRole × Nat) (List Concept) := {}
  disjs : Array (Nat × Concept × Concept) := #[]
  edges : Std.HashSet (IRI × Nat × Nat) := {}
  out : Std.HashMap (IRI × Nat) (List Nat) := {}
  inn : Std.HashMap (IRI × Nat) (List Nat) := {}
  edgesByRole : Std.HashMap IRI (List (Nat × Nat)) := {}
  roleSources : Std.HashMap OrientedRole (List Nat) := {}
  /-- The neighbours of a node by any role, in both directions, with repetitions. -/
  adjacent : Std.HashMap Nat (List Nat) := {}
  edgesChanged : Bool := true
  values : Std.HashMap (IRI × Nat) (List Value) := {}
  /-- The nodes that have something to do with a data property. -/
  dataNodes : Std.HashMap IRI (List Nat) := {}
  dataEdges : List (IRI × Nat × Value) := []
  negDataEdges : List (IRI × Nat × Value) := []
  dataConstraints : List (Nat × IRI × DataRange) := []
  dataConstraintSet : Std.HashSet (Nat × IRI × DataRange) := {}
  /-- The shared witness for a role, a filler and the universals that apply to it. There is a second one
  (`true`), for where an irreflexive or asymmetric role excludes the first. -/
  witnesses : Std.HashMap ((OrientedRole × Concept × List Concept) × Bool) Nat := {}
  /-- For a new node, the node that it was made for, and its first label. -/
  parent : Std.HashMap Nat (Nat × Concept) := {}
  /-- The disjuncts chosen at a node. -/
  choices : Std.HashMap Nat (List Concept) := {}
  clashes : Std.HashSet Nat := {}

namespace State

@[inline] def has (s : State) (x : Nat) (c : Concept) : Bool := s.labels.containsAt x c

@[inline] def nbrs (s : State) (x : Nat) (r : OrientedRole) : List Nat :=
  if r.2 then s.inn.getD (r.1, x) [] else s.out.getD (r.1, x) []

@[inline] def push (s : State) (x : Nat) (c : Concept) : State := { s with pending := s.pending.push (x, c) }

@[inline] def pushNew (s : State) (x : Nat) (c : Concept) : State := if s.has x c then s else s.push x c

@[inline] def clash (s : State) (x : Nat) : State := { s with clashes := s.clashes.insert x }

@[inline] def choose (s : State) (x : Nat) (c : Concept) : State :=
  { s with choices := consAt s.choices x c }.push x c

/-- Whether `x` has a disjunct of `c`. -/
def knows (s : State) (x : Nat) : Concept → Bool
  | .disj a b => s.knows x a || s.knows x b
  | .top => true
  | c => s.has x c

/-- Whether `x` has the disjoint partner of a class. -/
def excludes (s : State) (st : StaticIndex p) (x : Nat) : Concept → Bool
  | .lit a true => (st.disjMap.getD a []).any fun ⟨(other, _), _⟩ => s.has x (.lit other true)
  | _ => false

/-- Add the edge `x -rn→ y`, and what universals say about it. -/
def addEdge (s : State) (rn : IRI) (x y : Nat) : State :=
  if s.edges.contains (rn, x, y) then s
  else
    let s := { s with
      edges := s.edges.insert (rn, x, y)
      out := consAt s.out (rn, x) y
      inn := consAt s.inn (rn, y) x
      edgesByRole := consAt s.edgesByRole rn (x, y)
      roleSources := consAt (consAt s.roleSources (rn, false) x) (rn, true) y
      adjacent := consAt (consAt s.adjacent x y) y x
      touched := (s.touched.push x).push y
      edgesChanged := true }
    let s := (s.alls.getD ((rn, false), x) []).foldl (·.pushNew y ·) s
    (s.alls.getD ((rn, true), y) []).foldl (·.pushNew x ·) s

@[inline] def link (s : State) (x : Nat) (r : OrientedRole) (y : Nat) : State :=
  if r.2 then s.addEdge r.1 y x else s.addEdge r.1 x y

def addConstraint (s : State) (x : Nat) (dp : IRI) (dr : DataRange) : State :=
  if s.dataConstraintSet.contains (x, dp, dr) then s
  else { s with dataConstraintSet := s.dataConstraintSet.insert (x, dp, dr)
                dataConstraints := (x, dp, dr) :: s.dataConstraints }

def addValue (s : State) (dp : IRI) (x : Nat) (v : Value) : State :=
  if (s.values.getD (dp, x) []).contains v then s
  else { s with dataEdges := (dp, x, v) :: s.dataEdges
                values := consAt s.values (dp, x) v
                dataNodes := consAt s.dataNodes dp x
                touched := s.touched.push x }

/-- The state of a branch, whose labels are pending. -/
def ofBranch (b : Branch) : State := Id.run do
  let nodes := b.dataEdges.map (·.2.1) ++ b.noms.map (·.2) ++ b.anons.map (·.2) ++
    b.unequal.flatMap (fun (x, y) => [x, y]) ++ b.negEdges.flatMap (fun (_, x, y) => [x, y]) ++
    b.edges.flatMap (fun (_, x, y) => [x, y]) ++ b.labels.map (·.1)
  let mut seen : Std.HashSet Nat := {}
  let mut s : State := {
    labels := PackedIndex.empty b.labels.length
    pending := b.labels.toArray
    nextNode := nodes.foldl max 0 + 1
    dataEdges := b.dataEdges
    negDataEdges := b.negDataEdges
    dataConstraints := b.dataConstraints
    dataConstraintSet := b.dataConstraints.foldl (·.insert ·) {} }
  for x in nodes do
    if !seen.contains x then
      seen := seen.insert x
      s := { s with nodes := s.nodes.push x }
  for (dp, x, v) in b.dataEdges do
    s := { s with values := consAt s.values (dp, x) v, dataNodes := consAt s.dataNodes dp x }
  for (r, x, y) in b.edges do s := s.addEdge r x y
  return { s with touched := s.nodes }

private def inRange (d : DataRange) (v : Value) : Bool :=
  d == .datatype literalDatatype ||
  match compile d with
  | some comp => comp.holds v
  | none => false

/-- Whether `x` has concept `c`, or what makes it true. Negative concepts and universals count only as
labels. -/
def triggered (s : State) (x : Nat) : Concept → Bool
  | .top => true
  | .bottom => false
  | .self r true => s.has x (.self r true) || s.edges.contains (r.1, x, x)
  | .dataValue dp l true =>
    s.has x (.dataValue dp l true) || (decodeLiteral l).any (s.values.getD (dp, x) []).contains
  | .conj a b => s.triggered x a && s.triggered x b
  | .disj a b => s.triggered x a || s.triggered x b
  | .some r body => s.has x (.some r body) || (s.nbrs x r).any fun y => s.triggered y body
  | .min n r body =>
    n == 0 || s.has x (.min n r body) || ((s.nbrs x r).filter fun y => s.triggered y body).length ≥ n
  | .dataSome dp d => s.has x (.dataSome dp d) || (s.values.getD (dp, x) []).any (inRange d)
  | .dataMin n dp d =>
    n == 0 || s.has x (.dataMin n dp d) || ((s.values.getD (dp, x) []).filter (inRange d)).length ≥ n
  | c => s.has x c

/-- Whether `c` holds at `x` in the model that the state describes. -/
def holds (s : State) (x : Nat) : Concept → Bool
  | .top => true
  | .bottom => false
  | .lit cls sign => s.has x (.lit cls true) == sign
  | .nom ind sign => s.has x (.nom ind true) == sign
  | .self r sign => s.edges.contains (r.1, x, x) == sign
  | .conj a b => s.holds x a && s.holds x b
  | .disj a b => s.holds x a || s.holds x b
  | .some r body => (s.nbrs x r).any fun y => s.holds y body
  | .all r body => (s.nbrs x r).all fun y => s.holds y body
  | .min n r body => ((s.nbrs x r).filter fun y => s.holds y body).length ≥ n
  | .max n r body => ((s.nbrs x r).filter fun y => s.holds y body).length ≤ n
  | c => s.triggered x c

/-- The choices to avoid in the next attempt: those at the nodes with a clash, or else at the nearest node
above that made one. Without any, the last choice of every node. -/
def blame (s : State) : List (Nat × Concept) := Id.run do
  let mut out : List (Nat × Concept) := []
  for x in s.clashes do
    let mut cur := x
    for _ in [:5] do
      let made := s.choices.getD cur []
      if !made.isEmpty then
        out := made.foldl (fun out c => (cur, c) :: out) out
        break
      let some (above, _) := s.parent[cur]? | break
      cur := above
  if out.isEmpty then
    for (x, made) in s.choices do
      if let some c := made.head? then out := (x, c) :: out
  return out

end State

end CanonicalModel

end Sabrina.OWL2.SROIQD
