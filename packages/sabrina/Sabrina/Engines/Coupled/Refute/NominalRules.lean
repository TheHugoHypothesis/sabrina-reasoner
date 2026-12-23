import Sabrina.Engines.Coupled.Refute.Move

/-! Rules of the refutation search for branches with individuals. They run over all nodes before the branching
rules, which would otherwise spend the budget on the first node. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

namespace Goal

variable {p : Problem}

/-- A node with more neighbours than one of its at-mosts allows. -/
def mergeAnyExcess : Rule p := fun g nodes =>
  nodes.findSome? fun u => (g.ps.labels u).findSome? fun j => match g.node j with
    | .max cnt ρ d => g.mergeExcess? u j cnt ρ d
    | _ => none

/-- A node whose at-most `≤cnt ρ` faces more than `cnt` different individuals as fillers: witness one of the
existentials, as in `≤1 hasColor`, `∃hasColor.{White}`, `∃hasColor.{Red}`. -/
def witnessTooManyNominals : Rule p := fun g nodes => Id.run do
  for u in nodes do
    let ll := g.ps.labels u
    for j in ll do
      let .max cnt ρ _ := g.node j | continue
      let mut individuals : Array Nat := #[]
      let mut open? : Option Move := none
      for (r, w) in g.ps.out u do
        if (g.sups r).contains ρ then
          for k in g.ps.labels w do
            if g.isNominal k && !individuals.contains k then individuals := individuals.push k
      for k in ll do
        let some (r, f) := (match g.node k with
          | .some r f | .min 1 r f => some (r, f)
          | _ => none : Option (Nat × Nat)) | continue
        if (g.sups r).contains ρ && g.isNominal f then
          if !individuals.contains f then individuals := individuals.push f
          if open?.isNone && (g.openExists? u k).isSome then open? := some (.expand u k r f 1)
      if individuals.size > cnt && open?.isSome then return open?
  return none

/-- A disjunction with an at-most that its node exceeds already. -/
def splitExceededMax : Rule p := fun g nodes =>
  nodes.findSome? fun u => (g.ps.labels u).findSome? fun j => do
    let (l, r) ← g.openDisj? u j
    if g.exceeds u l || g.exceeds u r then return .disj u j l r else none

/-- An axiom whose right side `u` refuses, and whose left side `u` has but for an at-least `≥cnt ρ.f` that
`cnt` edges of `u` already suggest, as in `Wine ⊓ ≥2 madeFromGrape ⊑ Meritage`. -/
def splitSuggestedMin : Rule p := fun g nodes => Id.run do
  if g.sctx.unsupEntries.isEmpty || !g.scanAxioms then return none
  for u in nodes do
    for (_, rhs, leaves) in g.sctx.unsupEntries do
      if g.ps.has u rhs || !leaves.all (fun (k, unsup) => unsup || g.ps.has u k) then continue
      if !g.sctx.negObjByRole.isEmpty && !g.refuses u rhs && !g.saturationRefuses u rhs then continue
      for (k, unsup) in leaves do
        if unsup && !g.ps.has u k then
          if let .min cnt ρ f := g.node k then
            if cnt ≥ 2 && g.countEdges u ρ f ≥ cnt then
              if let some nk := g.openDual? u k then return some (.choose u k nk)
  return none

/-- The smallest disjunction of individuals on a node that must differ from another: a pigeonhole over a
finite set of individuals. -/
def splitDistinctNominals : Rule p := fun g nodes => Id.run do
  let t := g.c.table
  let negs := g.ps.branch.negs
  if negs.isEmpty then return none
  let mut best? : Option (Nat × Move) := none
  for u in nodes do
    if !negs.any (fun (a, b) => a == u || b == u) then continue
    for j in g.ps.labels u do
      let some (l, r) := g.openDisj? u j | continue
      if g.isNominal l || g.isNominal r then
        let size := countDisjuncts t 8 l + countDisjuncts t 8 r
        if best?.all (size < ·.1) then
          best? := some (size, .disj u j l r (rightFirst := !g.isNominal l) (jump := .never) (keepUnitFuel := true))
  return best?.map (·.2)

/-- The individuals of `k`, if it is a disjunction of individuals. -/
private def individualsOf (g : Goal p) : Nat → Nat → Option (Array Nat)
  | 0, _ => none
  | fuel + 1, k => match g.node k with
    | .disj l r => return (← individualsOf g fuel l) ++ (← individualsOf g fuel r)
    | _ => if g.isNominal k then some #[k] else none

/-- An at-least `≥cnt ρ.f` where `f` lists individuals, and negative assertions leave fewer than `cnt`. -/
def witnessTooFewNominals : Rule p := fun g nodes => Id.run do
  let sctx := g.sctx
  if sctx.negObjByRole.isEmpty then return none
  for u in nodes do
    for j in g.ps.labels u do
      let .min cnt ρ f := g.node j | continue
      if cnt < 2 || g.ps.expanded.contains (u, j) || g.ps.branch.nextNode + cnt > g.nodeCap then continue
      let sup := g.sups ρ
      if !sup.any sctx.negObjByRole.contains then continue
      let isDisj := fun k => match g.node k with | .disj .. => true | _ => false
      let list? := if isDisj f then some f
        else (sctx.tboxByLhs.getD f #[]).findSome? fun (rhs, _) => if isDisj rhs then some rhs else none
      let some individuals := list?.bind (individualsOf g 128) | continue
      let blocked := fun k => sup.any fun s =>
        (sctx.negObjByRole.getD s #[]).any fun (ja, jb, _) => jb == k && g.ps.has u ja
      if (individuals.filter (!blocked ·)).size < cnt then return some (.expand u j ρ f cnt)
  return none

end Goal

end Sabrina.OWL2.SatGraph.Coupled
