import Sabrina.Engines.Coupled.Shared.HubSlices
import Sabrina.Engines.Coupled.Shared.Disjuncts
import Sabrina.Engines.Coupled.Shared.Propagate
import Sabrina.Engines.Coupled.Shared.Exists
import Sabrina.Engines.Coupled.Shared.AtMost
import Sabrina.Engines.Coupled.Shared.Antecedents
import Sabrina.Engines.Coupled.Shared.Chains
import Sabrina.Engines.Coupled.Shared.Individuals
import Sabrina.Engines.Coupled.Shared.Finish

/-! Shared multi-root models: one completion graph that serves many critical classes at once. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- How many of `nodes` have a disjunction in their label with neither side in it. -/
private def countOpenDisj (t : Table) (st : State) (nodes : Array Nat) : Nat :=
  nodes.foldl (init := 0) fun cnt v =>
    let lab := st.labels.getD v {}
    if (st.labelList.getD v #[]).any fun j => match t.nodes.getD j .top with
      | .disj l r => !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r
      | _ => false then cnt + 1 else cnt

/-- Whether edges on role `ρ` get nodes of their own: a chain passes through the inverse of `ρ`. -/
def isolatedRoles (c : CoreTBox p) (sctx : CoupledSearchCtx) : Array Bool :=
  (Array.range c.table.roles.size).map fun ρ =>
    (sctx.ix.superRoles.getD (sctx.ix.inverse.getD ρ ρ) #[]).any sctx.ctx.affSet.contains

/-- Whether critical node `v` is what is left of an individual that has an active node in the base. Nothing refers to it. -/
def isReplaced (c : CoreTBox p) (sctx : CoupledSearchCtx) (v : Nat) : Bool :=
  isIndividual c sctx v && match sctx.st.nodeOf[sctx.st.rep.getD v 0]? with
    | some r => r != v && sctx.satActive.getD r false
    | none => false

/-- What an attempt at a shared model came to. -/
inductive SharedAttempt where
  | built (g : LocalGraph)
  /-- Not with these choices: an ABox model lost an individual. -/
  | failed
  /-- Given up at `SharedCtx.maxWork?`. -/
  | outOfWork

def SharedAttempt.model? : SharedAttempt → Option LocalGraph
  | .built g => some g
  | _ => none

/-- One round over the shared state, or how the attempt ended in it. -/
def SharedState.runRound (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState) :
    Except SharedAttempt SharedState := Id.run do
  let mut s := s0
  let left := maxRounds - s.round
  if left > 2 then s := chooseDisjuncts c sctx g s
  s := propagateLabels c sctx g s
  if g.outOfWork s then return .error .outOfWork
  if s.lostIndividual c sctx g then return .error .failed
  if left > 3 then s := s.detachFailed c
  if left > 2 then s := witnessExists c sctx g s
  s := enforceShared c sctx g s
  s := settleAntecedents c sctx g s
  s := replaceIndividuals c sctx g s
  return .ok (propagateChains c sctx g s)

/-- Build one shared multi-root `LocalGraph` covering as many critical non-clashed saturation nodes as
possible. `prefSeed` rotates the choice of disjuncts, so that several models refute more non-entailed
disjuncts at once. -/
def trySharedLocalModel (c : CoreTBox p) (sctx : CoupledSearchCtx) (prefSeed : Nat) (allowCritNoms : Bool)
    (maxWork? : Option Nat) : SharedAttempt := Id.run do
  let mut critNodes : Array Nat := #[]
  let mut satToLoc : Std.HashMap Nat Nat := {}
  for v in [0:sctx.st.rep.size] do
    if sctx.crit.getD v false && !sctx.st.clashed.getD v false && !isReplaced c sctx v then
      satToLoc := satToLoc.insert v critNodes.size
      critNodes := critNodes.push v
  let m0 := critNodes.size
  if m0 == 0 || m0 * sctx.ctx.visByPair.size > 25_000_000 then return .failed
  if !allowCritNoms && m0 * sctx.ctx.unsupTBox.size > 2_000_000 then
    return match (if prefSeed == 0 then buildHubModel c sctx else none) with
      | some g => .built g
      | none => .failed
  -- Seeds differ only in the sides they choose for open disjunctions. On a large graph with few of
  -- them, a further model would repeat the first one.
  if prefSeed != 0 && !allowCritNoms && m0 > 8000 && sctx.ctx.auto?.isSome &&
      2 * countOpenDisj c.table sctx.st critNodes < m0 then return .failed
  let (unsupByKey, unsupKeyless, rhsImpliesNom) := indexUnsup c sctx
  let g : SharedCtx := {
    critNodes, prefSeed, allowCritNoms, unsupByKey, unsupKeyless, rhsImpliesNom, maxWork?
    maxNodes := m0 + max 16384 (min m0 32768)
    roleInvHitsAff := if allowCritNoms || sctx.ctx.auto?.isNone then #[] else isolatedRoles c sctx }
  let mut s := initShared c sctx g satToLoc
  for round in [0:maxRounds] do
    match { s with round, changed := false }.runRound c sctx g with
    | .error e => return e
    | .ok s' => s := s'
    if !s.changed && s.qHead ≥ s.queue.size && s.eHead ≥ s.newExists.size && s.openDisjNodes.isEmpty then
      break
  return match s.finish c sctx g with
    | some m => .built m
    | none => .failed

/-- `trySharedLocalModel` with all the work it takes. -/
def buildSharedLocalModel (c : CoreTBox p) (sctx : CoupledSearchCtx) (prefSeed : Nat := 0)
    (allowCritNoms : Bool := false) : Option LocalGraph :=
  (trySharedLocalModel c sctx prefSeed allowCritNoms none).model?

end Sabrina.OWL2.SatGraph.Coupled
