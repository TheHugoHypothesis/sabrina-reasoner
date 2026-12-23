import Sabrina.Engines.Coupled.Shared.State

/-! Step 5 of a round: axioms whose antecedent saturation does not support. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- The unsupported axioms `u` violates. -/
def SharedState.violations (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s : SharedState)
    (u : Nat) : Array (Nat × Nat) := Id.run do
  let fuel := c.table.nodes.size + 1
  let lab := s.labels[u]!
  let mut acc : Array (Nat × Nat) := #[]
  for (lhs, rhs) in g.unsupKeyless do
    if !lab.contains rhs && !checkUnsupRefuted c sctx lab fuel lhs then acc := acc.push (lhs, rhs)
  if !g.unsupByKey.isEmpty then
    for k in s.labelList[u]! do
      for (lhs, rhs) in g.unsupByKey.getD k #[] do
        if !lab.contains rhs && !checkUnsupRefuted c sctx lab fuel lhs then acc := acc.push (lhs, rhs)
  return acc

/-- Whether `u` can take the refuting label `k` without new neighbours or merges. -/
def SharedState.refutesFreely (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) (u k : Nat) : Bool :=
  let t := c.table
  let edges := s.out[u]!
  match t.nodes.getD k .top with
  | .some ρ f | .min 1 ρ f =>
    (((s.loops[u]!).contains ρ && (s.labels[u]!).contains f) ||
      edges.any fun e =>
        (sctx.ix.superRoles.getD e.role #[]).contains ρ && s.targetHas sctx e.target f) &&
      !labelClash c sctx (s.labels[u]!) k
  | .min .. => false
  | .max cnt sRole d =>
    let edgeOver := edges.any fun e =>
      e.count > cnt && (sctx.ix.superRoles.getD e.role #[]).contains sRole && s.targetHas sctx e.target d
    let minOver := (s.labelList[u]!).any fun j => match t.nodes.getD j .top with
      | .min n ρ f => n > cnt && (sctx.ix.superRoles.getD ρ #[]).contains sRole && f == d
      | _ => false
    !edgeOver && !minOver && !labelClash c sctx (s.labels[u]!) k
  | _ => !labelClash c sctx (s.labels[u]!) k

/-- Whether `u` can take the existential `k`, which no at-most of `u` counts. With `needAll`, `u` must
also have a universal that reaches the new neighbour. -/
def SharedState.refutesByWitness (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) (u k : Nat)
    (needAll : Bool) : Bool :=
  let t := c.table
  match t.nodes.getD k .top with
  | .some ρ _ | .min 1 ρ _ =>
    let sup := sctx.ix.superRoles.getD ρ #[]
    let counted := (s.labelList[u]!).any fun j => match t.nodes.getD j .top with
      | .max _ sRole _ => sup.contains sRole
      | _ => false
    let reached := !needAll || (s.labelList[u]!).any fun j => match t.nodes.getD j .top with
      | .all ρ' _ => sup.contains ρ'
      | _ => false
    !counted && reached && !labelClash c sctx (s.labels[u]!) k
  | _ => false

/-- The label that settles the violated axiom `lhs ⊑ rhs` on `u`: a refutation of `lhs` that costs
nothing, else `rhs`, else a refutation by a new witness. The witness comes before an `rhs` that would
put every node on one nominal, and on named nodes of an ABox model. -/
def SharedState.settlingLabel? (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s : SharedState)
    (u lhs rhs : Nat) : Option Nat := Id.run do
  let duals := collectUnsupDuals c sctx (c.table.nodes.size + 1) lhs
  if let some k := duals.find? (s.refutesFreely c sctx u) then return some k
  let rhsNom := g.rhsImpliesNom.contains rhs
  if rhsNom || (g.allowCritNoms && s.hasNom.getD u false) then
    if let some k := duals.find? (s.refutesByWitness c sctx u · !rhsNom) then return some k
  if !labelClash c sctx (s.labels[u]!) rhs then return some rhs
  return duals.find? (s.refutesByWitness c sctx u · false)

/-- Settle the unsupported axioms on the nodes that changed. -/
def settleAntecedents (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState) :
    SharedState := Id.run do
  let mut s := s0
  if sctx.ctx.unsupTBox.isEmpty then return s
  for u in [0:s.rep.size] do
    if s.bad.getD u true || s.unsupClean.getD u false then continue
    let mut modified := false
    for (lhs, rhs) in s.violations c sctx g u do
      if s.bad.getD u true then break
      if (s.labels[u]!).contains rhs ||
          checkUnsupRefuted c sctx (s.labels[u]!) (c.table.nodes.size + 1) lhs then continue
      match s.settlingLabel? c sctx g u lhs rhs with
      | some k => s := s.put u k; modified := true
      | none => s := s.fail u
    if !modified && !s.bad.getD u true then
      s := { s with unsupClean := s.unsupClean.set! u true }
  return s

end Sabrina.OWL2.SatGraph.Coupled
