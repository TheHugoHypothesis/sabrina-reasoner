import Sabrina.Engines.Coupled.Refute.UnitRules

/-! The branching rules of the refutation search. -/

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

/-- At-mosts: decide the filler on every neighbour, merge neighbours that are too many, and then witness the
existentials that count towards an at-most. -/
def enforceMax : Rule p := fun g nodes => Id.run do
  for u in nodes do
    let ll := g.ps.labels u
    let mut maxRoles : Array Nat := #[]
    for j in ll do
      let .max cnt ρ d := g.node j | continue
      maxRoles := maxRoles.push ρ
      if let some nd := g.dual? d then
        for (r, w) in g.ps.out u do
          if (g.sups r).contains ρ && !g.ps.has w d && !g.ps.has w nd then
            return some (.choose w d nd (jump := .never))
      if let some m := g.mergeExcess? u j cnt ρ d then return some m
    if maxRoles.isEmpty then continue
    for j in ll do
      if let some (ρ, f, cnt) := g.openExists? u j then
        if maxRoles.any (g.sups ρ).contains then return some (.expand u j ρ f cnt)
  return none

/-- An axiom with an unsupported conjunct on the left, whose right side `u` refuses directly, and whose
supported conjuncts `u` has. -/
def splitRefusedUnsup : Rule p := fun g nodes => Id.run do
  let t := g.c.table
  if g.sctx.unsupByNegRhs.isEmpty then return none
  for u in nodes do
    for j in g.ps.labels u do
      for (lhs, rhs) in g.sctx.unsupByNegRhs.getD j #[] do
        if g.ps.has u rhs then continue
        let leaves := conjuncts t (t.nodes.size + 1) lhs
        if leaves.all fun k => g.sctx.isUnsupArr.getD k false || g.ps.has u k then
          for k in leaves do
            if !g.ps.has u k then
              if let some nk := g.openDual? u k then return some (.choose u k nk)
  return none

/-- As `splitRefusedUnsup`, where the right side may also clash through a neighbour, through saturation, or
after propagation. If a supported conjunct is missing, split on one that another such axiom derives. -/
def splitClashingUnsup : Rule p := fun g nodes => Id.run do
  let sctx := g.sctx
  if sctx.unsupEntries.isEmpty || !g.scanAxioms then return none
  for u in nodes do
    for (_, rhs, leaves) in sctx.unsupEntries do
      if g.ps.has u rhs then continue
      let supported := leaves.all fun (k, unsup) => unsup || g.ps.has u k
      let clashes := g.refuses u rhs || g.neighbourRefuses u rhs ||
        (supported && (g.saturationRefuses u rhs ||
          (((sctx.ctx.conjByL.getD rhs #[]).any (fun (r, _) => g.ps.has u r) ||
            (sctx.conjByR.getD rhs #[]).any (fun (l, _) => g.ps.has u l)) &&
           (g.refuteAtOnce? u rhs).isSome)))
      if !clashes then continue
      for (k, unsup) in leaves do
        if !g.ps.has u k && (supported || (!unsup && sctx.ctx.unsupTBox.any (·.2 == k))) then
          if let some nk := g.openDual? u k then return some (.choose u k nk)
  return none

/-- Contraposition over axioms that lead to a universal: the only missing conjunct of a refused axiom, if its
dual triggers one, and `lhs ⊑ ∀ρ.g` where a `ρ`-neighbour refuses `g`. -/
def splitTowardsUniversal : Rule p := fun g nodes => Id.run do
  let sctx := g.sctx
  let ps := g.ps
  for u in nodes do
    if g.scanAxioms && (g.chainPrio || !sctx.unsupAllByNegFiller.isEmpty || !sctx.tboxAllByNegFiller.isEmpty) then
      for j in ps.labels u do
        if !sctx.isNegRhs.getD j false then continue
        for (rhs, leaves) in sctx.tboxConjByNegRhs.getD j #[] do
          if ps.has u rhs then continue
          let some k := g.missingLeaf? u leaves | continue
          let some nk := g.openDual? u k | continue
          let isAll := match g.node nk with | .all .. => true | _ => false
          if (g.chainPrio && isAll) || sctx.unsupAllByNegFiller.contains nk ||
              sctx.tboxAllByNegFiller.contains nk then return some (.choose u k nk)
    if !sctx.tboxAllByNegFiller.isEmpty then
      let inDisj := fun k => (ps.labels u).any fun j => match g.node j with
        | .disj l r => l == k || r == k
        | _ => false
      for (lhs, nl) in g.refusedUniversals u do
        if sctx.isNegRhs.getD nl false || inDisj lhs then return some (.choose u lhs nl)
  return none

/-- The disjunction with the fewest disjuncts, or one with an at-most that is exceeded already. The simpler
side goes first. -/
def splitDisjunction : Rule p := fun g nodes => Id.run do
  let t := g.c.table
  let isDisj := fun k => match g.node k with | .disj .. => true | _ => false
  let mut best? : Option (Nat × Move) := none
  for u in nodes do
    for j in g.ps.labels u do
      let some (l, r) := g.openDisj? u j | continue
      let size := if g.exceeds u l || g.exceeds u r then 1 else countDisjuncts t 4 l + countDisjuncts t 4 r
      if best?.all (size < ·.1) then
        best? := some (size, .disj u j l r (rightFirst := isDisj l && !isDisj r))
      if size == 1 then return best?.map (·.2)
  return best?.map (·.2)

/-- The roles that a universal of `u` reaches over. With `absorbed`, also those of absorbed axioms
`lhs ⊑ ∀ρ.g` that would pass on from `u` when it refuses `g`. -/
private def universalRoles (g : Goal p) (u : Nat) (absorbed : Bool) : Array Nat := Id.run do
  let sctx := g.sctx
  let back := fun ρ => sctx.ix.inverse.getD ρ ρ
  let mut roles : Array Nat := #[]
  for j in g.ps.labels u do
    if let .all ρ _ := g.node j then roles := roles.push ρ
    if absorbed && sctx.isNegRhs.getD j false then
      let axs := sctx.tboxAllByNegFiller.getD j #[]
      if axs.size ≤ 64 then roles := roles ++ axs.map fun (_, ρ) => back ρ
      let unsup := sctx.unsupAllByNegFiller.getD j #[]
      if unsup.size ≤ 64 then roles := roles ++ unsup.map fun (_, ρ, _) => back ρ
  return roles

/-- The roles that lead, by role chains, to one that some universal of the branch reaches over. -/
private def rolesTowardsUniversals (g : Goal p) : Std.HashSet Nat := Id.run do
  let mut roles : Std.HashSet Nat := {}
  if !g.chainPrio || g.c.chains.isEmpty then return roles
  for u in g.ps.activeNodes do
    for ρ in universalRoles g u true do roles := roles.insert ρ
  if roles.isEmpty then return roles
  let mut changed := true
  while changed do
    changed := false
    for ch in g.c.chains do
      if (g.sups ch.head).any roles.contains then
        for r in ch.body do
          if !roles.contains r then
            roles := roles.insert r
            changed := true
  return roles

/-- Witness an existential: one that a universal of its node reaches, else one that can start a chain towards
a universal, else the first. -/
def witnessExists : Rule p := fun g nodes => Id.run do
  if g.ps.branch.nextNode ≥ g.nodeCap then return none
  let chainRoles := rolesTowardsUniversals g
  let mut chain? : Option Move := none
  let mut first? : Option Move := none
  for u in nodes do
    let reached := universalRoles g u g.chainPrio
    for j in g.ps.labels u do
      let some (ρ, f, cnt) := g.openExists? u j | continue
      if g.ps.branch.nextNode + cnt > g.nodeCap then continue
      let move : Move := .expand u j ρ f cnt
      let sup := g.sups ρ
      if sup.any reached.contains then return some move
      if chain?.isNone && !chainRoles.isEmpty && sup.any chainRoles.contains then chain? := some move
      if first?.isNone then first? := some move
  return chain?.or first?

/-- An axiom whose right side clashes and whose left side lacks a supported conjunct: split on that. This
is broad, and so comes only after disjunctions and existentials. -/
def splitMissingConjunct : Rule p := fun g nodes => Id.run do
  if g.sctx.unsupEntries.isEmpty || !g.scanAxioms then return none
  for u in nodes do
    for (_, rhs, leaves) in g.sctx.unsupEntries do
      if g.ps.has u rhs then continue
      if !(g.refuses u rhs || g.neighbourRefuses u rhs || g.saturationRefuses u rhs) then continue
      for (k, unsup) in leaves do
        if !unsup && !g.ps.has u k then
          if let some nk := g.openDual? u k then return some (.choose u k nk)
  return none

/-- The only missing conjunct of a supported axiom whose right side `u` refuses. -/
def splitLastConjunct : Rule p := fun g nodes => Id.run do
  let sctx := g.sctx
  if sctx.tboxConjByNegRhs.isEmpty || !g.scanAxioms then return none
  for u in nodes do
    for j in g.ps.labels u do
      if !sctx.isNegRhs.getD j false then continue
      for (rhs, leaves) in sctx.tboxConjByNegRhs.getD j #[] do
        if g.ps.has u rhs then continue
        let some k := g.missingLeaf? u leaves | continue
        if let some nk := g.openDual? u k then return some (.choose u k nk)
  return none

/-- The only missing conjunct of an unsupported axiom that is still open on `u`. -/
def splitLastUnsupConjunct : Rule p := fun g nodes => Id.run do
  if g.sctx.unsupEntries.isEmpty || !g.scanAxioms then return none
  for u in nodes do
    for (_, rhs, leaves) in g.sctx.unsupEntries do
      if g.ps.has u rhs || leaves.any (fun (k, _) => g.refuses u k) then continue
      let some k := g.missingLeaf? u (leaves.map (·.1)) | continue
      if let some nk := g.openDual? u k then return some (.choose u k nk)
  return none

/-- A data range that the data ranges of `u` imply together: its complement clashes with them. -/
def impliedData : Rule p := fun g nodes => Id.run do
  let sctx := g.sctx
  let c := g.c
  if sctx.dataAnteByProp.isEmpty then return none
  for u in nodes do
    let js := (g.ps.labels u).filter (sctx.isDataId.getD · false)
    let mut props : Std.HashSet IRI := {}
    for j in js do
      if let some (dp, _, _) := sctx.dataLowerArr.getD j none then
        for dp' in sctx.dataSupersMap.getD dp [dp] do props := props.insert dp'
    if props.isEmpty then continue
    let ds := js.toList.map c.concept
    -- One solution shows for most of the antecedents that they are not implied.
    let some sol := solveDataCSP (mkSubjectsDataCSP p [(0, ds)] []) | continue
    for dp in props.toList do
      for k in sctx.dataAnteByProp.getD dp #[] do
        if g.ps.has u k || !isPosDataConcept (c.concept k) || dataSolRefutes (c.concept k) sol then continue
        let some nk := g.openDual? u k | continue
        let csp := mkSubjectsDataCSP p [(0, c.concept nk :: ds)] []
        if csp.isSROIQD && (solveDataCSP csp).isNone then
          return some (.extend u k (.choose u k nk · (.clashData u (js.push nk))))
  return none

end Goal

end Sabrina.OWL2.SatGraph.Coupled
