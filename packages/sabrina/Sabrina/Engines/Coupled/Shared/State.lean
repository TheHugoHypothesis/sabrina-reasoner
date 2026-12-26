import Sabrina.Engines.Coupled.Step.AtMost

/-! The state of a shared multi-root model under construction, and its elementary updates. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- What a shared-model build fixes at the start. -/
structure SharedCtx where
  /-- The critical saturation nodes the model covers; node `u` of the model stands for `critNodes[u]`. -/
  critNodes : Array Nat
  maxNodes : Nat
  /-- Rotates the choice of disjuncts, so models built from different seeds differ. -/
  prefSeed : Nat
  allowCritNoms : Bool
  /-- Roles whose inverse takes part in a chain. Edges on them point to nodes of their own instead of
  polluting the root nodes or shared copies of saturation nodes. -/
  roleInvHitsAff : Array Bool
  /-- Unsupported axioms, by a supported conjunct of their antecedent. -/
  unsupByKey : Std.HashMap Nat (Array (Nat × Nat))
  unsupKeyless : Array (Nat × Nat)
  /-- Consequents of unsupported axioms that force a positive nominal. -/
  rhsImpliesNom : Std.HashSet Nat
  /-- How many labels may be worked off before the attempt is given up. -/
  maxWork? : Option Nat := none

/-- A shared model under construction. The arrays are indexed by local node. -/
structure SharedState where
  /-- Local node standing for a saturation node. -/
  satToLoc : Std.HashMap Nat Nat := {}
  rep : Array Nat := #[]
  labels : Array (Std.HashSet Nat) := #[]
  labelList : Array (Array Nat) := #[]
  out : Array (Array LocalEdge) := #[]
  inn : Array (Array (Nat × Nat)) := #[]
  loops : Array (Std.HashSet Nat) := #[]
  /-- Nodes that clashed; they never recover and are dropped at the end. -/
  bad : Array Bool := #[]
  hasNom : Array Bool := #[]
  /-- Universals of each node on roles that chains lead into. -/
  affAlls : Array (Array (Nat × Nat)) := #[]
  /-- Nodes whose unsupported axioms are settled. -/
  unsupClean : Array Bool := #[]
  nextGroup : Array Nat := #[]
  openDisjNodes : Array Nat := #[]
  maxNodesArr : Array Nat := #[]
  dataNodes : Array Nat := #[]
  hasMaxNode : Std.HashSet Nat := {}
  hasDataNode : Std.HashSet Nat := {}
  /-- Labels `(node, concept)` whose consequences are still to be drawn, read from `qHead`. -/
  queue : Array (Nat × Nat) := #[]
  qHead : Nat := 0
  /-- Existentials `(node, role, filler, count)` still to be witnessed, read from `eHead`. -/
  newExists : Array (Nat × Nat × Nat × Nat) := #[]
  eHead : Nat := 0
  /-- Local node that extends an overridable nominal saturation node. -/
  nomClaimedBy : Std.HashMap Nat Nat := {}
  disjLeavesCache : Std.HashMap Nat (Array Nat) := {}
  /-- Witness nodes by seed set (and by inverse role, when isolated). -/
  seedToNode : Std.HashMap (Nat × Array Nat) Nat := {}
  /-- Chain propagation has to run again; because of an edge; because of these new universals. -/
  step6Dirty : Bool := true
  step6aEdgeDirty : Bool := true
  step6aNewAlls : Std.HashSet Nat := {}
  /-- Clashed nodes whose incoming edges were already detached. -/
  repairedBad : Array Bool := #[]
  /-- Additions gathered while one label is processed. -/
  pending : Array (Nat × Nat) := #[]
  round : Nat := 0
  changed : Bool := false

/-- Whether the attempt has done all the work it may do. -/
def SharedCtx.outOfWork (g : SharedCtx) (s : SharedState) : Bool :=
  match g.maxWork? with
  | some m => s.qHead ≥ m && s.qHead < s.queue.size
  | none => false

/-- Rounds of a shared-model build. The last ones only drain the queue. -/
def maxRounds : Nat := 24

/-- Whether adding `j` to `lab` clashes at once. -/
def labelClash (c : CoreTBox p) (sctx : CoupledSearchCtx) (lab : Std.HashSet Nat) (j : Nat) : Bool :=
  (match c.concept j with | .bottom => true | _ => false) ||
  (match sctx.dualOf.getD j none with | some nj => lab.contains nj | none => false) ||
  (match sctx.st.nodeOf[j]? with
    | some v => v < sctx.st.rep.size && sctx.st.clashed.getD v false
    | none => false)

namespace SharedState

/-- Mark `u` as clashed. -/
@[inline] def fail (s : SharedState) (u : Nat) : SharedState := { s with bad := s.bad.set! u true }

/-- Add label `k` to `u` and queue it. The caller has checked for a clash. -/
def put (s : SharedState) (u k : Nat) : SharedState :=
  { s with
    labels := s.labels.modify u (·.insert k)
    labelList := s.labelList.modify u (·.push k)
    queue := s.queue.push (u, k)
    changed := true }

/-- Add label `k` to `u`, or mark `u` as clashed. -/
def tryAdd (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) (u k : Nat) : SharedState :=
  if s.bad.getD u true || (s.labels[u]!).contains k then s
  else if labelClash c sctx (s.labels[u]!) k then s.fail u
  else s.put u k

@[inline] def pend (s : SharedState) (u k : Nat) : SharedState :=
  { s with pending := s.pending.push (u, k) }

@[inline] def needWitness (s : SharedState) (u ρ f cnt : Nat) : SharedState :=
  { s with newExists := s.newExists.push (u, ρ, f, cnt) }

/-- Record that edges changed. -/
@[inline] def touchEdges (s : SharedState) : SharedState :=
  { s with step6Dirty := true, step6aEdgeDirty := true, changed := true }

def addLoop (s : SharedState) (u ρ : Nat) : SharedState :=
  { s with loops := s.loops.modify u (·.insert ρ), step6Dirty := true, step6aEdgeDirty := true }

def noteMax (s : SharedState) (u : Nat) : SharedState :=
  if s.hasMaxNode.contains u then s
  else { s with hasMaxNode := s.hasMaxNode.insert u, maxNodesArr := s.maxNodesArr.push u }

def noteData (s : SharedState) (u : Nat) : SharedState :=
  if s.hasDataNode.contains u then s
  else { s with hasDataNode := s.hasDataNode.insert u, dataNodes := s.dataNodes.push u }

@[inline] def targetLabels (sctx : CoupledSearchCtx) (s : SharedState) (target : LocalTarget) :
    Std.HashSet Nat :=
  match target with
  | .localNode u => s.labels.getD u {}
  | .satNode v => sctx.st.labels.getD v {}

@[inline] def targetList (sctx : CoupledSearchCtx) (s : SharedState) (target : LocalTarget) : Array Nat :=
  match target with
  | .localNode u => s.labelList.getD u #[]
  | .satNode v => sctx.st.labelList.getD v #[]

@[inline] def targetHas (sctx : CoupledSearchCtx) (s : SharedState) (target : LocalTarget) (f : Nat) : Bool :=
  (s.targetLabels sctx target).contains f

/-- Whether the target of an edge has not clashed. -/
@[inline] def targetAlive (s : SharedState) (target : LocalTarget) : Bool :=
  match target with
  | .localNode u => !s.bad.getD u true
  | .satNode _ => true

@[inline] def targetNamed (sctx : CoupledSearchCtx) (s : SharedState) (target : LocalTarget) : Bool :=
  match target with
  | .localNode u => s.hasNom.getD u false
  | .satNode v => sctx.ctx.stHasNom.getD v false

/-- Add an edge from `u` in a group of its own. -/
def pushEdge (s : SharedState) (u ρ f cnt : Nat) (target : LocalTarget) : SharedState :=
  let grp := s.nextGroup[u]!
  let s := { s with
    nextGroup := s.nextGroup.set! u (grp + 1)
    out := s.out.modify u (·.push { role := ρ, filler := f, target, count := cnt, group := grp }) }
  match target with
  | .localNode w => { s with inn := s.inn.modify w (·.push (ρ, u)) }
  | .satNode _ => s

/-- Append a node. -/
def pushNode (s : SharedState) (rep : Nat) (lab : Std.HashSet Nat) (ll : Array Nat)
    (loops : Std.HashSet Nat) (out : Array LocalEdge) (affAlls : Array (Nat × Nat)) (nextGroup : Nat) :
    SharedState :=
  { s with
    rep := s.rep.push rep
    labels := s.labels.push lab
    labelList := s.labelList.push ll
    loops := s.loops.push loops
    out := s.out.push out
    inn := s.inn.push #[]
    bad := s.bad.push false
    repairedBad := s.repairedBad.push false
    hasNom := s.hasNom.push false
    affAlls := s.affAlls.push affAlls
    unsupClean := s.unsupClean.push false
    nextGroup := s.nextGroup.push nextGroup }

/-- Append a node carrying only the loops of the reflexive roles, remembered under `key`. -/
def pushFresh (sctx : CoupledSearchCtx) (s : SharedState) (rep : Nat) (key : Nat × Array Nat) :
    SharedState := Id.run do
  let uNew := s.rep.size
  let mut lo : Std.HashSet Nat := {}
  for rRef in sctx.ctx.refIds do
    for supR in sctx.ix.superRoles.getD rRef #[] do
      lo := lo.insert supR
      lo := lo.insert (sctx.ix.inverse.getD supR supR)
  let s := s.pushNode rep {} #[] lo #[] #[] 0
  return { s with seedToNode := s.seedToNode.insert key uNew }

/-- Labels that `u` gets from an edge to a node with labels `lab`: existentials over the super-roles
`sup` of the edge that the target witnesses. -/
def pullExists (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SharedState) (u : Nat) (sup : Array Nat)
    (lab : Std.HashSet Nat) (ll : Array Nat) : SharedState := Id.run do
  let mut s := s0
  for r in sup do
    let exR := sctx.ctx.existByRole.getD r #[]
    if !exR.isEmpty then
      if ll.size < exR.size then
        for ff in ll do
          if sctx.hasExistFiller.getD ff false then
            for kk in sctx.existByRoleFiller.getD (r, ff) #[] do
              s := s.tryAdd c sctx u kk
      else
        for (ff, kk) in exR do
          if lab.contains ff then s := s.tryAdd c sctx u kk
  return s

/-- Link `u` to the existing local node `w`, and draw what `w` implies back on `u`. -/
def linkTo (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SharedState) (u ρ f cnt w : Nat) : SharedState := Id.run do
  let sup := sctx.ix.superRoles.getD ρ #[]
  let invSups := sctx.ix.superRoles.getD (sctx.ix.inverse.getD ρ ρ) #[]
  let lab := s0.labels[w]!
  let mut s := s0.pushEdge u ρ f cnt (.localNode w)
  for j in s.labelList[w]! do
    if let .all ρ' g' := c.table.nodes.getD j .top then
      if invSups.contains ρ' then s := s.tryAdd c sctx u g'
  let ll := s.labelList[w]!
  return (s.pullExists c sctx u sup lab ll).touchEdges

end SharedState

end Sabrina.OWL2.SatGraph.Coupled
