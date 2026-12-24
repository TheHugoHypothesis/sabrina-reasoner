import Sabrina.Engines.Coupled.Context

/-! The branch state of the refutation search, and its elementary updates. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Linear proof step logged during deterministic propagation of a refutation. -/
inductive PStep where
  | satTransfer (u j : Nat) (ks : Array Nat)
  | addTop (u j : Nat)
  | told (u idx : Nat)
  | conjElim (u j : Nat)
  | conjIntro (u l r k : Nat)
  | disjIntro (u j k : Nat) (isRight : Bool)
  | existIntro (u w ρ f k : Nat)
  | selfIntro (u ρ k : Nat)
  | selfElim (u j ρ : Nat)
  | reflexiveEdge (u idx : Nat)
  | roleSub (u w ρ s : Nat)
  | roleInv (u w ρ : Nat)
  | roleChain (nodes roles : Array Nat) (chainIdx : Nat)
  | existsElim (u j : Nat)
  | allElim (u w j ρ : Nat)
  | nomMerge (u w j : Nat)
  | aboxClass (u idx : Nat)
  | aboxObj (u w idx : Nat)
  | introNom (a : Individual) (j : Nat)
  | aboxSame (u idx : Nat)
  | aboxData (u idx : Nat) (isNeg : Bool)
  | dataImpliesStep (u j k : Nat)

/-- The refutation that takes `steps` and then `leaf`. -/
def wrapSteps (steps : Array PStep) (leaf : IntRefute) : IntRefute :=
  steps.foldr (init := leaf) fun step acc =>
    match step with
    | .satTransfer u j ks => .satTransfer u j ks acc
    | .addTop u j => .addTop u j acc
    | .told u idx => .told u idx acc
    | .conjElim u j => .conjElim u j acc
    | .conjIntro u l r k => .conjIntro u l r k acc
    | .disjIntro u j k isR => .disjIntro u j k isR acc
    | .existIntro u w ρ f k => .existIntro u w ρ f k acc
    | .selfIntro u ρ k => .selfIntro u ρ k acc
    | .selfElim u j ρ => .selfElim u j ρ acc
    | .reflexiveEdge u idx => .reflexiveEdge u idx acc
    | .roleSub u w ρ s => .roleSub u w ρ s acc
    | .roleInv u w ρ => .roleInv u w ρ acc
    | .roleChain ns rs ci => .roleChain ns rs ci acc
    | .existsElim u j => .existsElim u j acc
    | .allElim u w j ρ => .allElim u w j ρ acc
    | .nomMerge u w j => .nomMerge u w j acc
    | .aboxClass u idx => .aboxClass u idx acc
    | .aboxObj u w idx => .aboxObj u w idx acc
    | .introNom a j => .introNom a j acc
    | .aboxSame u idx => .aboxSame u idx acc
    | .aboxData u idx isNeg => .aboxData u idx isNeg acc
    | .dataImpliesStep u j k => .dataImpliesStep u j k acc

/-- A branch of the refutation search: the checker's `RBranch` with indexes, and the steps taken since the
branch was last propagated. -/
structure PState where
  branch : RBranch
  labelLists : Std.HashMap Nat (Array Nat) := {}
  /-- Edges `(role, other end)` by source and by target. -/
  outEdges : Std.HashMap Nat (Array (Nat × Nat)) := {}
  inEdges : Std.HashMap Nat (Array (Nat × Nat)) := {}
  activeNodes : Array Nat := #[0]
  /-- Labels whose saturation node was already transferred. -/
  transferred : Std.HashSet (Nat × Nat) := {}
  /-- Existentials that already have witnesses. -/
  expanded : Std.HashSet (Nat × Nat) := {}
  /-- The node of each individual. -/
  nomNodes : Std.HashMap Nat Nat := {}
  labelQueue : Array (Nat × Nat) := #[]
  qHead : Nat := 0
  chainsCheckedEdges : Nat := 0
  /-- How many data labels a node had when its data ranges were last found to hold together. Labels are
  only added along a branch, so the answer stands until there are more. -/
  dataSettled : Std.HashMap Nat Nat := {}
  clash : Option IntRefute := none
  log : Array PStep := #[]

instance : Inhabited PState := ⟨{ branch := {} }⟩

/-- The branch with one node that carries `premises`. -/
def PState.init (premises : Array Nat) : PState := Id.run do
  let b := RBranch.ofPremises premises
  let mut ll : Array Nat := #[]
  let mut q : Array (Nat × Nat) := #[]
  let mut seen : Std.HashSet Nat := {}
  for k in premises do
    if !seen.contains k then
      seen := seen.insert k
      ll := ll.push k
      q := q.push (0, k)
  return {
    branch := b
    labelLists := ({} : Std.HashMap Nat (Array Nat)).insert 0 ll
    activeNodes := #[0]
    labelQueue := q
  }

/-- Add label `k` to `u`, and note a clash that shows at once. -/
def PState.addLabelLocal (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps : PState)
    (u k : Nat) : PState :=
  if ps.clash.isSome || ps.branch.hasLabel u k || u ≥ ps.branch.nextNode then ps
  else
    let b' := ps.branch.addLabel u k
    let ps' : PState := { ps with
      branch := b'
      labelLists := ps.labelLists.alter u fun o => some ((o.getD #[]).push k)
      labelQueue := ps.labelQueue.push (u, k) }
    -- Immediate clash checks
    match c.concept k with
    | .bottom => { ps' with clash := some (.clashBot u k) }
    | _ =>
      match sctx.dualOf.getD k none with
      | some nk =>
        if b'.hasLabel u nk then { ps' with clash := some (.clashDual u k nk) }
        else checkSatClash ps'
      | none => checkSatClash ps'
where
  checkSatClash (ps' : PState) : PState :=
    match sctx.st.nodeOf[k]? with
    | some v =>
      if v < sctx.st.rep.size && sctx.st.clashed.getD v false then
        { ps' with clash := some (.clashSat u k) }
      else ps'
    | none => ps'

def PState.addEdgeLocal (ps : PState) (ρ u w : Nat) : PState :=
  if ps.clash.isSome || ps.branch.edges.contains (ρ, u, w) then ps
  else
    { ps with
      branch := ps.branch.addEdge ρ u w
      outEdges := ps.outEdges.alter u fun o => some ((o.getD #[]).push (ρ, w))
      inEdges := ps.inEdges.alter w fun o => some ((o.getD #[]).push (ρ, u)) }

/-- Merge node `drop` into `keep`, and queue all labels of `keep` again. -/
def PState.applyMerge (ps : PState) (keep drop : Nat) : PState := Id.run do
  let b' := ps.branch.mergeNodes keep drop
  let mut ll : Std.HashMap Nat (Array Nat) := {}
  let mut q : Array (Nat × Nat) := #[]
  for (u, s) in b'.labels do
    let arr := s.toArray
    ll := ll.insert u arr
    if u == keep then
      for k in arr do q := q.push (keep, k)
  let mut outE : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut inE : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for (ρ, u, w) in b'.edges do
    outE := outE.alter u fun o => some ((o.getD #[]).push (ρ, w))
    inE := inE.alter w fun o => some ((o.getD #[]).push (ρ, u))
  let mut clash : Option IntRefute := none
  if b'.negs.contains (keep, keep) then
    clash := some (.clashNeqSelf keep)
  let act := ps.activeNodes.filter (· != drop)
  let mut nomN : Std.HashMap Nat Nat := {}
  for (j, u) in ps.nomNodes do
    nomN := nomN.insert j (if u == drop then keep else u)
  return {
    branch := b', labelLists := ll, outEdges := outE, inEdges := inE,
    activeNodes := act, transferred := ps.transferred, expanded := ps.expanded,
    nomNodes := nomN, labelQueue := q, qHead := 0, clash, log := ps.log
  }

/-- Check edge clashes (`irref`, `asym`, `disj`, `selfNeg`, `negObj`) after adding `(ρ, u, w)`. -/
def checkEdgeClashes (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps : PState)
    (ρ u w : Nat) : Option IntRefute := Id.run do
  if u == w then
    if let some idx := sctx.irrefByRole[ρ]? then
      return some (.clashIrref u idx)
    for j in ps.labelLists.getD u #[] do
      if let .atom (.self r false) := c.table.nodes.getD j .top then
        if c.table.lookupRole r == some ρ then
          return some (.clashSelfNeg u j ρ)
  if let some idx := sctx.asymByRole[ρ]? then
    if ps.branch.edges.contains (ρ, w, u) then
      return some (.clashAsym u w idx)
  for (other, idx, isSecond) in sctx.disjByRole.getD ρ #[] do
    if ps.branch.edges.contains (other, u, w) then
      let _ := isSecond
      return some (.clashDisj u w idx)
  for (ja, jb, idx) in sctx.negObjByRole.getD ρ #[] do
    if ps.branch.hasLabel u ja && ps.branch.hasLabel w jb then
      return some (.clashNegObj u w idx)
  return none

@[inline] def PState.has (ps : PState) (u k : Nat) : Bool := ps.branch.hasLabel u k

@[inline] def PState.labels (ps : PState) (u : Nat) : Array Nat := ps.labelLists.getD u #[]

@[inline] def PState.out (ps : PState) (u : Nat) : Array (Nat × Nat) := ps.outEdges.getD u #[]

@[inline] def PState.inn (ps : PState) (u : Nat) : Array (Nat × Nat) := ps.inEdges.getD u #[]

@[inline] def PState.logStep (ps : PState) (step : PStep) : PState := { ps with log := ps.log.push step }

@[inline] def PState.fail (ps : PState) (leaf : IntRefute) : PState := { ps with clash := some leaf }

/-- Derive label `k` of `u` by `step`, if it is new and the branch is still open. -/
@[inline] def PState.derive (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps : PState) (step : PStep) (u k : Nat) :
    PState :=
  if ps.clash.isSome || ps.has u k then ps else (ps.logStep step).addLabelLocal c sctx u k

/-- Derive `∃r.f` labels of `x` from its `r`-neighbour `y`. -/
def PState.deriveExists (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps0 : PState) (x y r : Nat) :
    PState := Id.run do
  let mut ps := ps0
  let exR := sctx.ctx.existByRole.getD r #[]
  if exR.isEmpty then return ps
  let ll := ps.labels y
  if ll.size < exR.size then
    for f in ll do
      if sctx.hasExistFiller.getD f false then
        for k in sctx.existByRoleFiller.getD (r, f) #[] do
          ps := ps.derive c sctx (.existIntro x y r f k) x k
  else
    for (f, k) in exR do
      if ps.has y f then ps := ps.derive c sctx (.existIntro x y r f k) x k
  return ps

/-- A hash of the labels and edges, for recognising a state that failed before. -/
def PState.stateHash (ps : PState) : UInt64 := Id.run do
  let mut h : UInt64 := hash ps.branch.nextNode
  for u in ps.activeNodes do
    for k in ps.labelLists.getD u #[] do
      h := h ^^^ mixHash (hash u) (hash k)
    for (ρ, w) in ps.outEdges.getD u #[] do
      h := h ^^^ mixHash (hash ρ) (mixHash (hash u) (hash w))
  return h

end Sabrina.OWL2.SatGraph.Coupled
