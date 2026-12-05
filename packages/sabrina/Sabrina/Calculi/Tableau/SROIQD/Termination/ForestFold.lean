import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQDecidable

/-!
Fold the open leaf of the exact `SROIQ(D)` search into a finite candidate model.

The forest unraveling (`ForestUnraveling.lean`) proves satisfiability with a possibly
infinite path model. Classification only needs a finite model it can summarize, so this
file folds the forest instead: the worlds are the unblocked nodes, and an edge to a
directly blocked child goes to its blocker. The result is only a candidate. Callers keep
it only when `checkModel` accepts it, so no completeness or soundness proof is needed
here. Folding can fail the check, for example when two children that a `≥ n` restriction
needs to keep apart are blocked by the same node.
-/

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.RoleChains (Rank)

namespace BlockedForest

/-- Nodes kept by the fold: roots and tree nodes with no blocked ancestor. -/
def foldKeeps (b : BlockedForest) (x : b.Node) : Bool :=
  (b.blockedBy x).isNone && !(b.ancestors x).any fun a => (b.blockedBy a).isSome

/-- Fold the forest into a finite graph. Returns `none` only when node 0 is not kept,
    which cannot happen for a valid forest because node 0 is a root. -/
def foldForest (b : BlockedForest) : Option SROIQDModel := Id.run do
  let nodes := List.finRange (b.size + 1)
  let kept := nodes.filter b.foldKeeps
  -- Dense world numbers for kept nodes, in node order, so node 0 becomes world 0.
  let mut index : Array (Option Nat) := Array.replicate (b.size + 1) none
  let mut next := 0
  for x in kept do
    index := index.set! x.val (some next)
    next := next + 1
  if next == 0 || index[0]!.isNone || index[0]! != some 0 then return none
  let additional := next - 1
  let world (x : b.Node) : Option (Fin (additional + 1)) :=
    match index[x.val]! with
    | some k => if h : k < additional + 1 then some ⟨k, h⟩ else none
    | none => none
  -- A child is reached through its blocker when it is directly blocked.
  let reach (c : b.Node) : Option (Fin (additional + 1)) := world (b.target c)
  let mut atoms : Array (IRI × Fin (additional + 1)) := #[]
  let mut edges : Array (IRI × Fin (additional + 1) × Fin (additional + 1)) := #[]
  for x in kept do
    let some wx := world x | continue
    for c in b.labels x do
      if let .lit a true := c then atoms := atoms.push (a, wx)
    for r in b.loops x do
      edges := edges.push (r, wx, wx)
    for (r, y) in b.toRoot x do
      if let some wy := world y then
        edges := edges.push (if r.2 then (r.1, wy, wx) else (r.1, wx, wy))
  -- Tree edges: every child of a kept node, redirected to its blocker when blocked.
  for c in nodes do
    if b.isRoot c then continue
    let x := b.parent c
    if !b.foldKeeps x then continue
    let some wx := world x | continue
    let some wc := reach c | continue
    for r in b.down c do
      edges := edges.push (r, wx, wc)
    for r in b.up c do
      edges := edges.push (r, wc, wx)
  for (r, x, y) in b.rootEdges do
    if let (some wx, some wy) := (world x, world y) then
      edges := edges.push (r, wx, wy)
  let nominals := b.noms.filterMap fun (a, x) => (world x).map (a, ·)
  let anons := b.anons.filterMap fun (k, x) => (world x).map (k, ·)
  return some {
    graph := ⟨additional, atoms.toList, edges.toList⟩
    nominals := nominals
    anons := anons }

/-- `foldForest` with data witnesses. The plain fold has no data edges, so any model that
    needs `∃d.D` or `≥ n d.D` at a kept node fails `checkModel`. The witnesses come from
    the same data CSPs the search uses: the joint root CSP and each kept tree node's CSP.
    The result is still only a candidate for `checkModel`. -/
def foldForestData (b : BlockedForest) (p : Problem) : Option SROIQDModel := do
  let m ← b.foldForest
  let nodes := List.finRange (b.size + 1)
  let kept := nodes.filter b.foldKeeps
  let mut index : Std.HashMap Nat Nat := {}
  let mut next := 0
  for x in kept do
    index := index.insert x.val next
    next := next + 1
  let world (s : Nat) : Option m.graph.World :=
    match index[s]? with
    | some k => if h : k < m.graph.additionalWorlds + 1 then some ⟨k, h⟩ else none
    | none => none
  let rootEdges := (solveDataCSP (b.rootDataCSP p)).getD []
  let treeEdges := kept.flatMap fun x =>
    if b.isRoot x then [] else (solveDataCSP (b.nodeDataCSP p x)).getD []
  let dataEdges := (rootEdges ++ treeEdges).filterMap fun (dp, s, v) => (world s).map (dp, ·, v)
  return { m with dataEdges := dataEdges }

end BlockedForest

/-- Exact decision that also returns a folded candidate model when the problem is
    satisfiable. The `Bool` is the verified verdict of `decideSROIQD`; the model is
    unchecked and must pass `checkModel` before use. -/
def decideSROIQDWithCandidate? (p : Problem) : Option (Bool × Option SROIQDModel) :=
  (RoleChains.findRank p.rules p.chains).bind fun rank =>
    if h : p.isSROIQD rank = true then
      match BlockedForest.decideSROIQD h with
      | .sat leaf => some (true, leaf.forest.foldForestData p)
      | .unsat _ => some (false, none)
    else none

theorem decideSROIQDWithCandidate_iff {p : Problem} {answer : Bool} {m? : Option SROIQDModel}
    (h : decideSROIQDWithCandidate? p = some (answer, m?)) : answer = true ↔ p.Sat := by
  simp only [decideSROIQDWithCandidate?, Option.bind_eq_some_iff] at h
  obtain ⟨rank, _, hdec⟩ := h
  split at hdec
  · rename_i hsroiqd
    rw [← BlockedForest.decideSROIQDBool_iff hsroiqd]
    unfold BlockedForest.decideSROIQDBool
    split at hdec <;> rename_i heq <;> simp only [Option.some.injEq, Prod.mk.injEq] at hdec <;>
      rw [heq] <;> simp [← hdec.1]
  · contradiction

/-- Cached exact decision: `some none` means the problem is refuted with a proof; `some
    (some f)` returns an open forest whose skipped witnesses the caller must supply and check. -/
def decideSROIQDCached? (p : Problem) (skip : Nat → List Concept → OrientedRole → Concept → Bool) (fuel : Nat := 3000) :
    Option (Option BlockedForest) :=
  (RoleChains.findRank p.rules p.chains).bind fun rank =>
    if h : p.isSROIQD rank = true then
      match BlockedForest.decideCached h skip fuel with
      | .unsat _ => some none
      | .opened f => some (some f)
      | .exhausted => none
    else none

theorem decideSROIQDCached_unsat {p : Problem} {skip : Nat → List Concept → OrientedRole → Concept → Bool} {fuel : Nat}
    (h : decideSROIQDCached? p skip fuel = some none) : ¬ p.Sat := by
  simp only [decideSROIQDCached?, Option.bind_eq_some_iff] at h
  obtain ⟨rank, _, hdec⟩ := h
  split at hdec
  · rename_i hsroiqd
    split at hdec
    · rename_i ref heq
      exact BlockedForest.decideCached_unsat heq
    · cases hdec
    · cases hdec
  · cases hdec

#print axioms decideSROIQDCached_unsat
#print axioms decideSROIQDWithCandidate_iff

end Sabrina.OWL2.SROIQD.Termination
