import Sabrina.Engines.Coupled.Refute.Move

/-! Rules of the refutation search that find a side of a split refuted at once, so that nothing branches. -/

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

/-- An existential of `u` whose filler a universal of `u` refuses. This closes the branch in one step, before
unit rules spend time on other nodes. -/
def closeRefusedExists : Rule p := fun g nodes => Id.run do
  let ps := g.ps
  for u in nodes do
    let ll := ps.labels u
    for j in ll do
      if ps.expanded.contains (u, j) then continue
      let some (ρ, f, cnt) := (match g.node j with
        | .some ρ f => some (ρ, f, 1)
        | .min cnt ρ f => if cnt ≥ 1 then some (ρ, f, cnt) else none
        | _ => none : Option (Nat × Nat × Nat)) | continue
      let some nf := g.dual? f | continue
      let sup := g.sups ρ
      let all? := ll.findSome? fun k => match g.node k with
        | .all r d => if d == nf && sup.contains r then some (k, r) else none
        | _ => none
      let some (k, r) := all? | continue
      if ps.branch.nextNode + cnt > g.nodeCap then continue
      let w := ps.branch.nextNode
      let mut ps' : PState := { ps with
        branch := ps.branch.addMinWitnesses u ρ f cnt
        labelLists := ps.labelLists.insert w #[f]
        log := #[.existsElim u j] }
      for s in sup do
        if !ps'.branch.edges.contains (s, u, w) then
          ps' := (ps'.addEdgeLocal s u w).logStep (.roleSub u w ρ s)
      ps' := (ps'.addLabelLocal g.c g.sctx w nf).logStep (.allElim u w k r)
      if let some cl := ps'.clash then return some (.closed (wrapSteps ps'.log cl))
  return none

/-- Whether adding `k` to `u` clashes in a way that shows without propagation, looking `fuel` levels into `k`. -/
def clashesAtSight (g : Goal p) (fuel u k : Nat) : Bool :=
  let ps := g.ps
  let sctx := g.sctx
  (match g.c.concept k with | .bottom => true | _ => false) ||
  g.refuses u k ||
  (match sctx.st.nodeOf[k]? with
    | some v => v < sctx.st.rep.size && sctx.st.clashed.getD v false
    | none => false) ||
  (g.isNominal k && (
    (match ps.nomNodes[k]? with
      | some w => w != u && ps.has w k && (ps.branch.negs.contains (w, u) || ps.branch.negs.contains (u, w))
      | none => false) ||
    (sctx.diffIndByNom.getD k #[]).any (fun (jb, _) => ps.has u jb) ||
    (!sctx.negObjByRole.isEmpty &&
      ((ps.inn u).any (fun (r, src) => (g.sups r).any fun s =>
          (sctx.negObjByRole.getD s #[]).any fun (ja, jb, _) => jb == k && ps.has src ja) ||
       (ps.out u).any (fun (r, dst) => (g.sups r).any fun s =>
          (sctx.negObjByRole.getD s #[]).any fun (ja, jb, _) => ja == k && ps.has dst jb))))) ||
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match g.node k with
    | .conj l r => clashesAtSight g fuel u l || clashesAtSight g fuel u r
    | .disj l r => clashesAtSight g fuel u l && clashesAtSight g fuel u r
    | .all ρ d =>
      (ps.out u).any (fun (r, w) => (g.sups r).contains ρ && clashesAtSight g fuel w d) ||
      (ps.labels u).any fun j => match g.node j with
        | .some ρ' f | .min (_ + 1) ρ' f => (g.sups ρ').contains ρ && g.dual? f == some d
        | _ => false
    | _ => false

/-- A disjunction with a side that clashes: the other side is forced. -/
def unitDisjunction : Rule p := fun g nodes => Id.run do
  for u in nodes do
    for j in g.ps.labels u do
      let some (l, r) := g.openDisj? u j | continue
      let lClash := g.clashesAtSight 4 u l
      let rClash := g.clashesAtSight 4 u r
      if !lClash && !rClash then continue
      if g.unitFuel > 0 then
        if lClash then
          if let some pfL := g.refuteAtOnce? u l then
            if rClash then
              if let some pfR := g.refuteAtOnce? u r then return some (.closed (.disjElim u j pfL pfR) 0)
            return some (.forced u r (.disjElim u j pfL))
        if rClash then
          if let some pfR := g.refuteAtOnce? u r then return some (.forced u l (.disjElim u j · pfR))
      return some (.disj u j l r (jump := .first) (keepUnitFuel := true))
  return none

/-- `k` on `u` is refuted at once, so its dual `nk` is forced. -/
def forceDual? (g : Goal p) (u k nk : Nat) : Option Move :=
  (g.refuteAtOnce? u k).map fun pf => .forced u nk (.choose u k nk pf)

/-- Whether `nk` on `u` would trigger a universal over an edge, or a further contraposition. -/
def opensEdge (g : Goal p) (u nk : Nat) : Bool :=
  let sctx := g.sctx
  let reaches := fun k => match g.node k with
    | .all ρ _ => (g.ps.out u).any fun (r, _) => (g.sups r).contains ρ
    | _ => false
  sctx.tboxAllByNegFiller.contains nk || sctx.unsupAllByNegFiller.contains nk ||
    sctx.tboxConjByNegRhs.contains nk ||
    match g.node nk with
    | .all .. => reaches nk
    | _ => (sctx.tboxByLhs.getD nk #[]).any fun (rhs, _) => reaches rhs

/-- `u` refuses the right side of a conjunctive axiom and has all conjuncts but one: it refuses that one. -/
def unitContraposition : Rule p := fun g nodes => Id.run do
  let sctx := g.sctx
  let t := g.c.table
  if g.unitFuel == 0 || t.nodes.size > 4096 then return none
  if sctx.tboxConjByNegRhs.isEmpty && sctx.unsupByNegRhs.isEmpty then return none
  for u in nodes do
    for j in g.ps.labels u do
      if !sctx.isNegRhs.getD j false then continue
      for (lhs, rhs) in sctx.unsupByNegRhs.getD j #[] do
        if g.ps.has u rhs then continue
        let some k := g.missingLeaf? u (conjuncts t (t.nodes.size + 1) lhs) | continue
        let some nk := g.openDual? u k | continue
        if let some m := g.forceDual? u k nk then return some m
      for (rhs, leaves) in sctx.tboxConjByNegRhs.getD j #[] do
        if g.ps.has u rhs then continue
        let some k := g.missingLeaf? u leaves | continue
        let some nk := g.openDual? u k | continue
        if g.opensEdge u nk then
          if let some m := g.forceDual? u k nk then return some m
  return none

/-- The absorbed axioms `lhs ⊑ ∀ρ.g` for which a `ρ`-neighbour of `u` refuses `g`, as `(lhs, dual of lhs)`.
Fillers with many axioms are skipped. -/
def refusedUniversals (g : Goal p) (u : Nat) : Array (Nat × Nat) := Id.run do
  let sctx := g.sctx
  let mut acc : Array (Nat × Nat) := #[]
  for (r, w) in g.ps.out u do
    for ng in g.ps.labels w do
      if !sctx.isNegRhs.getD ng false then continue
      let axs := sctx.tboxAllByNegFiller.getD ng #[]
      if axs.size > 64 then continue
      for (lhs, ρ) in axs do
        if (g.sups r).contains ρ && !g.ps.has u lhs then
          if let some nl := g.openDual? u lhs then acc := acc.push (lhs, nl)
  return acc

/-- `lhs ⊑ ∀ρ.g` where a `ρ`-neighbour refuses `g`: `u` refuses `lhs`, if that triggers another axiom. -/
def unitUniversal : Rule p := fun g nodes =>
  if g.unitFuel == 0 || g.c.table.nodes.size > 4096 || g.sctx.tboxAllByNegFiller.isEmpty then none
  else nodes.findSome? fun u => (g.refusedUniversals u).findSome? fun (lhs, nl) =>
    if g.sctx.isNegRhs.getD nl false then g.forceDual? u lhs nl else none

end Goal

end Sabrina.OWL2.SatGraph.Coupled
