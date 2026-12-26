import Sabrina.Engines.Coupled.Shared.Chains

/-! Individuals of the base in a shared model.

A class may require more of an individual than the base says ("has the quality `Worthless`" makes `Worthless` a quality of
something). Then a local node replaces the individual, and every node of the base that points at it or names it goes out
of use. The individuals among those are copied into the model, or they would be lost. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- The individuals that the model says more about than the base: the saturation node and the local node of each. -/
def SharedState.extended (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) : Array (Nat × Nat) := Id.run do
  let mut found : Array (Nat × Nat) := #[]
  for u in [0:s.rep.size] do
    if s.bad.getD u true || !s.hasNom.getD u false then continue
    for j in s.labelList[u]! do
      if let .atom (.nom _ true) := c.table.nodes.getD j .top then
        if let some r := sctx.st.nodeOf[j]? then
          if sctx.satActive.getD r false && s.satToLoc[r]? == some u &&
              (s.labelList[u]!).any (fun k => !(sctx.st.labels.getD r {}).contains k) then
            found := found.push (r, u)
  return found

/-- The other saturation nodes that go out of use with those of `start`: what points at one or names it, what these
point at if it needs a predecessor, and so on. -/
def usersOf (sctx : CoupledSearchCtx) (start : Array Nat) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := start.foldl (·.insert ·) {}
  let mut queue := start
  let mut h := 0
  while h < queue.size do
    let v := queue[h]!
    h := h + 1
    for w in sctx.ctx.stNomUsers.getD v #[] ++ (sctx.st.inn.getD v #[]).map (·.2) do
      if sctx.satActive.getD w false && !seen.contains w then
        seen := seen.insert w
        queue := queue.push w
    if h == queue.size then
      for w in sctx.ctx.stPredSet do
        if !seen.contains w && (sctx.st.inn.getD w #[]).all fun q => !sctx.satActive.getD q.2 false || seen.contains q.2 then
          seen := seen.insert w
          queue := queue.push w
  return queue.extract start.size queue.size

/-- All that the saturation nodes `start` point at or name, transitively, and they themselves. -/
def reachedFrom (c : CoreTBox p) (sctx : CoupledSearchCtx) (start : Array Nat) : Std.HashSet Nat := Id.run do
  let mut seen : Std.HashSet Nat := start.foldl (·.insert ·) {}
  let mut queue := start
  let mut h := 0
  while h < queue.size do
    let v := queue[h]!
    h := h + 1
    let named := (sctx.st.labelList.getD v #[]).filterMap fun j => match c.table.nodes.getD j .top with
      | .atom (.nom _ true) => sctx.st.nodeOf[j]?
      | _ => none
    for w in (sctx.st.out.getD v #[]).map (·.target) ++ named do
      if sctx.satActive.getD w false && !seen.contains w then
        seen := seen.insert w
        queue := queue.push w
  return seen

/-- Whether saturation node `v` stands for an individual. -/
def isIndividual (c : CoreTBox p) (sctx : CoupledSearchCtx) (v : Nat) : Bool :=
  match c.table.nodes.getD (sctx.st.rep.getD v 0) .top with
  | .atom (.nom _ true) => true
  | _ => false

/-- Copy the individuals that go out of use because of others that the model extends, and what the model still points at
among the nodes that do or that need the predecessor they have in the base. -/
def replaceIndividuals (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState) :
    SharedState := Id.run do
  let start := (s0.extended c sctx).map (·.1)
  if start.isEmpty then return s0
  let users := usersOf sctx start
  let off : Std.HashSet Nat := (start ++ users).foldl (·.insert ·) {}
  let mut s := s0
  let mut copies := start ++ users.filter (isIndividual c sctx)
  let mut copied : Std.HashSet Nat := {}
  while !copies.isEmpty do
    copied := copies.foldl (·.insert ·) copied
    let size := s.rep.size
    s := s.copyGrafts c sctx g copies
    if s.rep.size > size then s := s.touchEdges
    copies := #[]
    for u in [0:s.rep.size] do
      if s.bad.getD u true then continue
      for e in s.out[u]! do
        if let .satNode v := e.target then
          if (off.contains v || sctx.ctx.stPredSet.contains v) && !copied.contains v then
            copied := copied.insert v
            copies := copies.push v
  return s

/-- Mark every node with an edge to a failed node, and every leaning node without a predecessor, transitively. -/
def SharedState.failBackwards (s0 : SharedState) : SharedState := Id.run do
  let mut s := s0
  let m := s.rep.size
  let mut sources : Array (Array Nat) := Array.replicate m #[]
  let mut queue : Array Nat := #[]
  for u in [0:m] do
    if s.bad.getD u true then queue := queue.push u
    else
      for e in s.out[u]! do
        if let .localNode w := e.target then sources := sources.modify w (·.push u)
  -- How many edges enter each node from nodes that stay.
  let mut entering := sources.map (·.size)
  for u in s.leaning do
    if !s.bad.getD u true && entering[u]! == 0 then
      s := s.fail u
      queue := queue.push u
  let mut h := 0
  while h < queue.size do
    let v := queue[h]!
    h := h + 1
    for u in sources[v]! do
      if !s.bad.getD u true then
        s := s.fail u
        queue := queue.push u
    if s0.bad.getD v true then continue
    for e in s.out[v]! do
      if let .localNode w := e.target then
        entering := entering.modify w (· - 1)
        if entering[w]! == 0 && s.leaning.contains w && !s.bad.getD w true then
          s := s.fail w
          queue := queue.push w
  return s

/-- Drop the replacements that would lose an individual, and what needs them. Returns the other replacements, as the
saturation node and the local node of each, and the rest of the saturation nodes that go out of use. -/
def SharedState.keepIndividuals (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SharedState) :
    SharedState × Array (Nat × Nat) × Array Nat := Id.run do
  let mut s := s0.failBackwards
  -- Every round but the last drops a node.
  for _ in [0:s.rep.size + 1] do
    let extended := s.extended c sctx
    if extended.isEmpty then return (s, #[], #[])
    let start := extended.map (·.1)
    let users := usersOf sctx start
    let (individuals, others) := users.partition (isIndividual c sctx)
    let node? := fun (v : Nat) => match s.satToLoc[v]? with
      | some w => if s.bad.getD w true then none else some w
      | none => none
    let lost := individuals.filter fun v => (node? v).isNone
    let off : Std.HashSet Nat := (start ++ users).foldl (·.insert ·) {}
    let reached := reachedFrom c sctx lost
    let culprits := extended.filter fun x => reached.contains x.1
    let mut dropped := false
    for (_, u) in if culprits.isEmpty && !lost.isEmpty then extended else culprits do
      s := s.fail u
      dropped := true
    for u in [0:s.rep.size] do
      if !s.bad.getD u true && (s.out[u]!).any (fun e => match e.target with
          | .satNode v => off.contains v || sctx.ctx.stPredSet.contains v
          | .localNode _ => false) then
        s := s.fail u
        dropped := true
    if !dropped then
      return (s, extended ++ individuals.filterMap fun v => (node? v).map fun w => (v, w), others)
    s := s.failBackwards
  return (s, #[], #[])

end Sabrina.OWL2.SatGraph.Coupled
