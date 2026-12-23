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

/-- Close the state of the branch, choosing disjuncts and sharing witnesses. The error lists choices to
avoid in the next attempt; if it is empty, there is none. `hints` are labels to add if they are safe. -/
private def complete (p : Problem) (env : Env p) (init : State) (hints : List (Nat × Concept)) :
    Except (List (Nat × Concept)) State := Id.run do
  let mut s := init
  let mut hinted := hints.isEmpty
  for _ in [:512] do
    s := s.drain env.st
    if !s.clashes.isEmpty then return .error s.blame
    if s.edgesChanged then s := s.closeEdges p
    if !s.pending.isEmpty then continue
    if s.labelsChanged then s := s.applyAxioms env.st
    if !s.pending.isEmpty then continue
    if !hinted then
      hinted := true
      for (x, c) in hints do
        if !s.has x c && s.isSafe env x c then s := s.choose x c
      if !s.pending.isEmpty then continue
    s := s.resolveDisjunctions env
    if !s.clashes.isEmpty then return .error s.blame
    if !s.pending.isEmpty then continue
    let some s' := s.addWitnesses env | return .error []
    s := s'
    if s.pending.isEmpty && !s.edgesChanged then
      s := s.applyNegativeAxioms env
      if s.pending.isEmpty then break
  if !s.pending.isEmpty then return .error s.blame
  for (dp, dr) in p.dataRanges do
    for x in s.dataNodes.getD dp [] do s := s.addConstraint x dp dr
  return .ok s

end CanonicalModel

open CanonicalModel in
/-- A finite model of `p` from branch `b`, by attempts that avoid the choices which failed before. -/
def tryCanonicalModel (p : Problem) (st : StaticIndex p) (b : Branch)
    (hints : List (Nat × Concept) := []) : Option {m : SROIQDModel // checkModel p m = true} := Id.run do
  let init := State.ofBranch b
  if init.nodes.isEmpty then return none
  let mut env := Env.build p st b init.nodes.size
  for _ in [:if hints.isEmpty then 6 else 12] do
    match complete p env init hints with
    | .ok s =>
      let m := s.toModel p b
      return if h : checkModel p m = true then some ⟨m, h⟩ else none
    | .error choices =>
      let new := choices.filter (!env.banned.contains ·)
      if new.isEmpty then return none
      env := { env with banned := new.foldl (·.insert ·) env.banned }
  return none

end Sabrina.OWL2.SROIQD
