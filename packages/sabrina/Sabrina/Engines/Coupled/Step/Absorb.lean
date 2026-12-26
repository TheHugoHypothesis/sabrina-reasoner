import Sabrina.Engines.Coupled.Step.Basic

/-! Witnessing an existential on a neighbour that already exists: predecessors, forced and shared
successors, nominal roots. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- An attempt to witness an existential on a neighbour: the step is over, or nothing applied and
`rem` budget is left. -/
inductive Attempt where
  | done (r : SatStepRes × Nat)
  | skip (rem : Nat)

/-- Whether one neighbour cannot be reached both by a role with super-roles `sup` and by one with
super-roles `s2` (asymmetric or disjoint roles). -/
def rolesClash (sctx : CoupledSearchCtx) (sup s2 : Array Nat) : Bool := Id.run do
  for rA in sctx.ctx.asymIds do
    if (sup.contains rA && s2.contains (sctx.ix.inverse.getD rA rA)) ||
       (s2.contains rA && sup.contains (sctx.ix.inverse.getD rA rA)) then
      return true
  for (a, b) in sctx.ctx.disjIds do
    if (sup.contains a && s2.contains b) || (sup.contains b && s2.contains a) ||
       (sup.contains (sctx.ix.inverse.getD a a) && s2.contains (sctx.ix.inverse.getD b b)) ||
       (sup.contains (sctx.ix.inverse.getD b b) && s2.contains (sctx.ix.inverse.getD a a)) then
      return true
  return false

/-- Predecessor witnessing for `.some ρ f` under an at-most on a super-role of
`ρ` (e.g. a functional inverse): add `f` to every local parent instead of spawning a
successor that would overflow the at-most together with the parent. -/
def witnessByPredecessor (c : CoreTBox p) (sctx : CoupledSearchCtx) (search : SearchFn) (s : SatState)
    (u f : Nat) (deferChains : Bool) (repairFuel rem0 : Nat) : Attempt := Id.run do
  let mut rem := rem0
  let inc := s.inn[u]!
  if inc.all (fun (_, pSrc) => (s.labels[pSrc]!).contains f) then return .skip rem
  let mut sP := s
  for (_, pSrc) in inc do
    sP := sP.addLabel c sctx pSrc f
  let sPp := sP.propagate c sctx (!deferChains)
  if !sPp.clashed then
    let (rP, remP) := search sctx rem sPp repairFuel
    rem := remP
    match rP with
    | .sat g => return .done (.sat g, rem)
    | .satCrit sc => return .done (.satCrit sc, rem)
    | .clashed | .incomplete => pure ()
    if rem == 0 then return .done (.incomplete, 0)
  return .skip rem

/-- Whether `u` has at most one neighbour over `eRole` and over the role with super-roles `sup`
together. -/
def functionalOver (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u : Nat) (sup : Array Nat)
    (eRole : Nat) : Bool :=
  let t := c.table
  (s.labelList[u]!).any fun jj =>
    match t.nodes.getD jj .top with
    | .max 1 sRole d =>
      sup.contains sRole && (sctx.ix.superRoles.getD eRole #[]).contains sRole &&
        (match t.nodes.getD d .top with | .top => true | _ => false)
    | _ => false

/-- `u` carries `≤ 1 sRole.⊤` with `ρ ⊑ sRole` and already has a local
`sRole`-successor `u'`. Any `ρ`-witness is `u'`, so `f` goes to `u'`; if that clashes,
no witness exists on this branch.
A saturation successor is first copied into a local node (`materializeSatTarget`). -/
def forcedSuccessor? (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u ρ f : Nat)
    (deferChains : Bool) (repairFuel rem : Nat) : Option (SatStepRes × Nat) := Id.run do
  let sup := sctx.ix.superRoles.getD ρ #[]
  let edges := s.out[u]!
  let funcOn := functionalOver c sctx s u sup
  let forced? : Option LocalEdge := edges.find? fun e =>
    e.target != .localNode u && funcOn e.role
  if let some e := forced? then
    let target? : Option (Nat × SatState) := match e.target with
      | .localNode u' => some (u', s)
      | .satNode v => s.materializeSatTarget c sctx u e.group v
    match target? with
    | none => pure ()
    | some (u', s1) =>
      if s1.clashed then return some (.clashed, rem)
      let hadF := (s1.labels[u']!).contains f
      let mut sF := s1.addLabel c sctx u' f
      if sF.clashed then return some (.clashed, rem)
      let hasRoleInGrp := (sF.out[u]!).any fun e' =>
        e'.group == e.group && (sctx.ix.superRoles.getD e'.role #[]).contains ρ
      let mut addedEdge := false
      if !hasRoleInGrp then
        let charClash := (sF.out[u]!).any fun e' =>
          e'.group == e.group && rolesClash sctx sup (sctx.ix.superRoles.getD e'.role #[])
        if charClash then return some (.clashed, rem)
        let prevSz := (sF.out[u]!).size
        sF := sF.addEdge c sctx u ρ f 1 (.localNode u') (some e.group)
        if sF.clashed then return some (.clashed, rem)
        addedEdge := (sF.out[u]!).size > prevSz
      if !hadF || addedEdge then
        sF := sF.propagate c sctx (!deferChains)
        if sF.clashed then return some (.clashed, rem)
        return some (.tail sF repairFuel, rem)
  return none

/-- On a nominal node `u` (which cannot use predecessor witnessing), if `(rIn, pSrc)` enters `u` with `inv(rIn) ⊑ sRole` under
`≤ 1 sRole.⊤`, then `pSrc` is `u`'s unique `sRole`-neighbor.
Push `f` to `pSrc` and add `u --ρ--> pSrc` (checking role characteristics). -/
def forcedPredecessor? (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u ρ f : Nat)
    (deferChains : Bool) (repairFuel rem : Nat) : Option (SatStepRes × Nat) := Id.run do
  let sup := sctx.ix.superRoles.getD ρ #[]
  let funcOn := functionalOver c sctx s u sup
  let forcedIn? : Option (Nat × Nat) :=
    if !s.hasNom.getD u false then none
    else (s.inn[u]!).find? fun (rIn, pSrc) =>
      pSrc != u && funcOn (sctx.ix.inverse.getD rIn rIn)
  if let some (_, pSrc) := forcedIn? then
    let hadF := (s.labels[pSrc]!).contains f
    let mut sF := s.addLabel c sctx pSrc f
    if sF.clashed then return some (.clashed, rem)
    let hasRoleToP := (sF.out[u]!).any fun e' =>
      e'.target == .localNode pSrc && (sctx.ix.superRoles.getD e'.role #[]).contains ρ
    let mut addedEdge := false
    if !hasRoleToP then
      let existingGrp? := (sF.out[u]!).findSome? fun e' =>
        if e'.target == .localNode pSrc then some e'.group else none
      let charClash :=
        (sF.inn[u]!).any (fun (rIn', p') => p' == pSrc &&
          rolesClash sctx sup (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn' rIn') #[])) ||
        (sF.out[u]!).any (fun e' => e'.target == .localNode pSrc &&
          rolesClash sctx sup (sctx.ix.superRoles.getD e'.role #[]))
      if charClash then return some (.clashed, rem)
      let prevSz := (sF.out[u]!).size
      sF := sF.addEdge c sctx u ρ f 1 (.localNode pSrc) existingGrp?
      if sF.clashed then return some (.clashed, rem)
      addedEdge := (sF.out[u]!).size > prevSz
    if !hadF || addedEdge then
      sF := sF.propagate c sctx (!deferChains)
      if sF.clashed then return some (.clashed, rem)
      return some (.tail sF repairFuel, rem)
  return none

/-- Under an at-most on a super-role of `ρ`, let an existing local `ρ`-successor
absorb `f` instead of spawning a new witness that would overflow the at-most. -/
def absorbInSuccessor (c : CoreTBox p) (sctx : CoupledSearchCtx) (search : SearchFn) (s : SatState)
    (u ρ f : Nat) (deferChains : Bool) (repairFuel rem0 : Nat) : Attempt := Id.run do
  let mut rem := rem0
  for e in s.out[u]! do
    if let .localNode u' := e.target then
      if u' != u && (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
          !(s.labels[u']!).contains f && !hasPosNomList c (s.labelList[u']!) then
        let sR := (s.addLabel c sctx u' f).propagate c sctx (!deferChains)
        if !sR.clashed then
          if rem == 0 then return .done (.incomplete, 0)
          let (rR, remR) := search sctx rem sR repairFuel
          rem := remR
          if let .sat g := rR then return .done (.sat g, rem)
          if let .satCrit sc := rR then return .done (.satCrit sc, rem)
  return .skip rem

/-- For nodes with many existentials on a non-functional role, without nominals:
reuse a self-edge `u --ρ--> u` when `u` already carries `f`, or absorb `f` into an
existing non-nominal local `ρ`-successor so a node with hundreds of `∃ ρ . f` obligations
does not exhaust `maxLocalNodes`. -/
def poolInSuccessor (c : CoreTBox p) (sctx : CoupledSearchCtx) (search : SearchFn) (s : SatState)
    (u ρ f : Nat) (deferChains : Bool) (repairFuel rem0 : Nat) : Attempt := Id.run do
  let mut rem := rem0
  let lab := s.labels[u]!
  let edges := s.out[u]!
  if lab.contains f && !edges.any (fun e => e.role == ρ && e.target == .localNode u) &&
      s.reuseKeepsPredWitness c sctx u ρ u then
    let sSelf := (s.addEdge c sctx u ρ (sctx.topId.getD f) 1 (.localNode u)).propagate c sctx (!deferChains)
    if !sSelf.clashed then
      if rem == 0 then return .done (.incomplete, 0)
      let (rS, remS) := search sctx rem sSelf repairFuel
      rem := remS
      match rS with
      | .sat g => return .done (.sat g, rem)
      | .satCrit sc => return .done (.satCrit sc, rem)
      | .incomplete => return .done (.incomplete, rem)
      | .clashed => if rem == 0 then return .done (.incomplete, 0)
  for e in edges do
    if let .localNode u' := e.target then
      if u' != u && (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
          !(s.labels[u']!).contains f && !s.hasNom.getD u' false then
        let sR := (s.addLabel c sctx u' f).propagate c sctx (!deferChains)
        if !sR.clashed then
          if rem == 0 then return .done (.incomplete, 0)
          let (rR, remR) := search sctx rem sR repairFuel
          rem := remR
          match rR with
          | .sat g => return .done (.sat g, rem)
          | .satCrit sc => return .done (.satCrit sc, rem)
          | .incomplete => return .done (.incomplete, rem)
          | .clashed => if rem == 0 then return .done (.incomplete, 0)
          break
  return .skip rem

/-- In a critical-ABox search, a nominal filler whose saturation node is critical
points to that nominal's local root. -/
def witnessAtNominalRoot? {α : Type} (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u ρ f : Nat)
    (deferChains : Bool) (take : (SatState → SatState) → Option α) : Option α := Id.run do
  let t := c.table
  let m := s.rep.size
  let edges := s.out[u]!
  if let .atom (.nom _ true) := t.nodes.getD f .top then
    if let some r := sctx.st.nodeOf[f]? then
      if let some uRRaw := sctx.critNomRoot[r]? then
        let uR := s.findRoot uRRaw
        -- Skip when `u` already has this edge: `addEdge` would return `s` unchanged and the
        -- search would re-enter the same state until the budget runs out.
        if uR < m && !edges.any (fun e => e.role == ρ && e.target == .localNode uR) then
          let existingGrp? := edges.findSome? fun e =>
            if e.target == .localNode uR then some e.group else none
          return take fun s =>
            (s.addEdge c sctx u ρ f 1 (.localNode uR) existingGrp?).propagate c sctx (!deferChains)
  return none

end Sabrina.OWL2.SatGraph.Coupled
