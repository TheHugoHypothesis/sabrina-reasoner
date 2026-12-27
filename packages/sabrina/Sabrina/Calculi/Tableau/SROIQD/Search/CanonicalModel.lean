import Sabrina.Calculi.Tableau.SROIQD.Search.CanonicalModel.Steps

/-! A quick search for a finite model that reuses witnesses. It is not trusted: `checkModel` decides about
every model. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole)
open Sabrina.OWL2.Datatypes (Value decodeLiteral)

open Sabrina.RoleChains (Graph)

namespace CanonicalModel

/-- The model that a closed state describes. -/
private def State.toModel (s : State) (p : Problem) (b : Branch) : SROIQDModel :=
  let additional := s.nodes.size - 1
  let position : Std.HashMap Nat (Fin (additional + 1)) := Id.run do
    let mut m : Std.HashMap Nat (Fin (additional + 1)) := {}
    for h : i in [0:s.nodes.size] do
      m := m.insert s.nodes[i] ⟨i, by have : i < s.nodes.size := h.upper; omega⟩
    return m
  let index := fun x => position[x]?
  let atoms := s.classNodes.fold (init := []) fun acc cls xs =>
    xs.foldl (init := acc) fun acc x => match index x with
      | some w => (cls, w) :: acc
      | none => acc
  let edges := s.edgesByRole.fold (init := []) fun acc r pairs =>
    pairs.foldl (init := acc) fun acc (x, y) => match index x, index y with
      | some wx, some wy => (r, wx, wy) :: acc
      | _, _ => acc
  let dataLabels := s.labelsByNode.fold (init := []) fun acc x cs =>
    cs.foldl (init := acc) fun acc c => match c with
      | .dataSome .. | .dataMin .. => (x, c) :: acc
      | _ => acc
  let data : Branch := {
    labels := dataLabels, edges := [], negEdges := [], unequal := [], expanded := []
    noms := b.noms, anons := b.anons
    dataEdges := s.dataEdges, negDataEdges := s.negDataEdges, dataConstraints := s.dataConstraints }
  let graph : Graph := ⟨additional, atoms, edges⟩
  ⟨graph,
   b.noms.filterMap fun (a, n) => (index n).map (a, ·),
   b.anons.filterMap fun (a, n) => (index n).map (a, ·),
   completeDataEdges p data index⟩

/-- Why an attempt gave no state, and what to change in the next one. -/
private inductive Failure where
  /-- Choices to avoid. If there are none, there is no next attempt. -/
  | avoid (choices : List (Nat × Concept))
  /-- Pairs of nodes of the branch to merge, and nodes of the branch that are the witness for a filler. -/
  | merge (pairs : List (Nat × Nat)) (settled : List ((Option Nat × Concept) × Nat))

/-- What to merge so that every pair is one node. A new node is no part of the branch, so there the next attempt
takes the other node as witness: at the node that needed it, or everywhere if `always`. -/
private def State.toMerge (s : State) (pairs : List (Nat × Nat)) (always : Bool) : Failure := Id.run do
  let mut old : List (Nat × Nat) := []
  let mut settled : List ((Option Nat × Concept) × Nat) := []
  for (x, y) in pairs do
    match s.parent[x]?, s.parent[y]? with
    | none, none => old := (x, y) :: old
    | none, some (z, c) => settled := ((at? z, c), x) :: settled
    | some (z, c), none => settled := ((at? z, c), y) :: settled
    | _, _ => pure ()
  return .merge old settled
where
  /-- New nodes have other numbers in the next attempt. -/
  at? (z : Nat) : Option Nat := if always || s.parent.contains z then none else some z

/-- Close the state of the branch, choosing disjuncts and sharing witnesses. `hints` are labels to add if
they are safe. -/
private def complete (p : Problem) (env : Env p) (init : State) (hints : List (Nat × Concept)) :
    Except Failure State := Id.run do
  let mut s := init
  let mut hinted := hints.isEmpty
  for _ in [:512] do
    s := s.drain env.st
    if let some (x, _) := s.same.find? env.apart.contains then s := s.clash x
    if !s.clashes.isEmpty then return .error (.avoid s.blame)
    if !s.same.isEmpty then return .error (s.toMerge s.same true)
    if s.edgesChanged then s := s.closeEdges p
    if !s.pending.isEmpty then continue
    if s.labelsChanged then s := s.applyAxioms env
    if !s.pending.isEmpty then continue
    if !hinted then
      hinted := true
      for (x, c) in hints do
        if !s.has x c && s.isSafe env x c then s := s.choose x c
      if !s.pending.isEmpty then continue
    s := s.resolveDisjunctions env
    if !s.clashes.isEmpty then return .error (.avoid s.blame)
    if !s.pending.isEmpty then continue
    let some s' := s.addWitnesses env | return .error (.avoid [])
    s := s'
    if s.pending.isEmpty && !s.edgesChanged then
      s := s.applyNegativeAxioms env
      if s.pending.isEmpty then break
  if !s.pending.isEmpty then return .error (.avoid s.blame)
  let pairs := s.surplus env
  if !pairs.isEmpty then return .error (s.toMerge pairs false)
  for (dp, dr) in p.dataRanges do
    for x in s.dataNodes.getD dp [] do s := s.addConstraint x dp dr
  return .ok s

/-- Where every node goes so that each of `pairs` becomes one node: to the smallest that it is joined with. -/
private def joined (pairs : List (Nat × Nat)) : Std.HashMap Nat Nat := Id.run do
  let mut to : Std.HashMap Nat Nat := {}
  for (x, y) in pairs do
    let x := root to x
    let y := root to y
    if x != y then to := to.insert (max x y) (min x y)
  let mut flat : Std.HashMap Nat Nat := {}
  for (x, _) in to do flat := flat.insert x (root to x)
  return flat
where
  root (to : Std.HashMap Nat Nat) (x : Nat) : Nat := Id.run do
    let mut x := x
    for _ in [:to.size] do
      let some y := to[x]? | break
      x := y
    return x

end CanonicalModel

open CanonicalModel in
/-- A finite model of `p` from branch `b`, by attempts that avoid the choices which failed before and merge nodes
that are the same individual or for which an at-most leaves no room. -/
def tryCanonicalModel (p : Problem) (st : StaticIndex p) (b : Branch)
    (hints : List (Nat × Concept) := []) : Option {m : SROIQDModel // checkModel p m = true} := Id.run do
  let mut b := b
  let mut hints := hints
  let mut init := State.ofBranch b
  if init.nodes.isEmpty then return none
  let mut env := Env.build p st b init.nodes.size
  let mut attempts := if hints.isEmpty then 6 else 12
  -- Every merge leaves the branch with a node less, or settles the witness of one more filler.
  for _ in [:attempts + init.nodes.size + p.tbox.length] do
    match complete p env init hints with
    | .ok s =>
      let m := s.toModel p b
      return if h : checkModel p m = true then some ⟨m, h⟩ else none
    | .error (.avoid choices) =>
      let new := choices.filter (!env.banned.contains ·)
      attempts := attempts - 1
      if new.isEmpty || attempts == 0 then return none
      env := { env with banned := new.foldl (·.insert ·) env.banned }
    | .error (.merge pairs settled) =>
      let new := settled.filter fun (key, _) => !env.settled.contains key
      if pairs.isEmpty && new.isEmpty then return none
      env := { env with settled := new.foldl (fun m (key, x) => m.insert key x) env.settled }
      if !pairs.isEmpty then
        let to := joined pairs
        let move := fun x => to.getD x x
        b := b.rename move
        if b.unequal.any fun (x, y) => x == y then return none
        hints := hints.map fun (x, c) => (move x, c)
        env := env.renamed b move
        init := State.ofBranch b
  return none

end Sabrina.OWL2.SROIQD
