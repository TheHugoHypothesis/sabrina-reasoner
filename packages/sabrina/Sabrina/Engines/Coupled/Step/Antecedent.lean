import Sabrina.Engines.Coupled.Step.Basic
import Sabrina.Engines.Coupled.Step.Graft

/-! TBox axioms with an unsupported antecedent (priority 4): refute the antecedent or add the consequent. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- The atoms whose negation node `uTgt` carries. -/
def negatedAtoms (c : CoreTBox p) (sctx : CoupledSearchCtx) (st : SatState) (uTgt : Nat) : Std.HashSet Nat := Id.run do
  let t := c.table
  let mut nset : Std.HashSet Nat := {}
  for k in st.labelList[uTgt]! do
    match t.nodes.getD k .top with
    | .lit _ false =>
      if let some pk := sctx.dualOf.getD k none then nset := nset.insert pk
    | _ => pure ()
  return nset

/-- Whether fillers of `ρ` may share one successor of `u`: no nominals, role clashes or at-mosts. -/
def rolePoolSafe (c : CoreTBox p) (sctx : CoupledSearchCtx) (st : SatState) (u ρ : Nat) : Bool :=
  let t := c.table
  !sctx.hasAnyNom && !edgeHasCharClash sctx ρ false &&
  !(st.oblList[u]!).any fun jj =>
    match t.nodes.getD jj .top with
    | .max _ sRole _ => (sctx.ix.superRoles.getD ρ #[]).contains sRole
    | _ => false

/-- Whether filler `f` can join a pooled successor on which the atoms in `negSet` are negated. -/
def safeToPoolNps (sctx : CoupledSearchCtx) (f : Nat) (negSet : Std.HashSet Nat) : Bool :=
  if !sctx.isPoolSafeFiller.getD f false then false
  else if negSet.isEmpty then true
  else if negSet.contains f then false
  else
    match sctx.origNodeOf[f]? with
    | some vf => !(sctx.st.labelList.getD vf #[]).any negSet.contains
    | none => false

/-- `safeToPoolNps`, or the successor carries `f` already. -/
def safeToPool (sctx : CoupledSearchCtx) (st : SatState) (uTgt f : Nat) (negSet : Std.HashSet Nat) : Bool :=
  (st.labels[uTgt]!).contains f || safeToPoolNps sctx f negSet

/-- Graft `u` on `ρ` onto the full hub of the saturation graph, else onto every safe slice of it.
Returns the state and whether it changed; `none` on a clash. -/
def graftHubs (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SatState) (u ρ f : Nat) :
    Option (SatState × Bool) := Id.run do
  let topF := sctx.topId.getD f
  let vFull := sctx.hubSatNodes[0]!
  if hubChainSafe c sctx s0 ρ vFull then
    if let some backNeed := checkSatGraft c sctx s0 u ρ topF 1 vFull then
      if backNeed.isEmpty then
        let s1 := s0.addEdge c sctx u ρ topF 1 (.satNode vFull)
        return if s1.clashed then none else some (s1, true)
  let mut sB := s0
  let mut changed := false
  for hIdx in [1:sctx.hubSatNodes.size] do
    if sB.clashed then return none
    let vH := sctx.hubSatNodes[hIdx]!
    if hubChainSafe c sctx sB ρ vH then
      if let some backNeed := checkSatGraft c sctx sB u ρ topF 1 vH then
        if backNeed.isEmpty then
          sB := sB.addEdge c sctx u ρ topF 1 (.satNode vH)
          if sB.clashed then return none
          changed := true
  if sB.clashed then return none
  return some (sB, changed)

/-- Whether `u` can take the label `k` as far as its data ranges go. The next propagation would find out too, but it
drops the whole pass then (`relontor`: `∃p.¬string` for a property with the range `string`). -/
def dataFits (sctx : CoupledSearchCtx) (s : SatState) (u k : Nat) : Bool :=
  match sctx.dataGroups.ofConcept.getD k none with
  | none => true
  | some i => sctx.dataGroups.holds i ((s.labelList[u]!).foldl (init := [k]) fun js j =>
      if j != k && sctx.dataGroups.ofConcept.getD j none == some i then j :: js else js)

/-- Handle every unsupported axiom of `u` in one pass, pooling existential refutations on one successor
per role (single axioms would recurse quadratically). Returns the state and whether it changed;
`none` when the pass clashes or cannot handle some axiom. -/
def refuteInBatch (c : CoreTBox p) (sctx : CoupledSearchCtx) (allowGraft deferChains : Bool) (s : SatState) (u : Nat) :
    Option (SatState × Bool) := Id.run do
  let t := c.table
  let mut sB := s
  let mut batchChanged := false
  let mut poolByRole : Std.HashMap Nat Nat := {}
  let mut poolNegPos : Std.HashMap Nat (Std.HashSet Nat) := {}
  for e in s.out[u]! do
    if let .localNode u' := e.target then
      if u' != u && !s.hasNom.getD u' false && !poolByRole.contains e.role then
        poolByRole := poolByRole.insert e.role u'
        poolNegPos := poolNegPos.insert u' (negatedAtoms c sctx s u')
  let mut hubTriedRoles : Std.HashSet Nat := {}
  let mut triedRoleNegPos : Std.HashMap Nat (Option (Std.HashSet Nat)) := {}
  for uIdx in [0:sctx.ctx.unsupTBox.size] do
    if sB.clashed then return none
    let (lhs, rhs) := sctx.ctx.unsupTBox[uIdx]!
    if (sB.labels[u]!).contains rhs || checkUnsupRefuted c sctx (sB.labels[u]!) (t.nodes.size + 1) lhs then
      continue
    let duals := sctx.unsupDuals.getD uIdx #[]
    let rhsBlocked := match sctx.dualOf.getD rhs none with
      | some nr => (sB.labels[u]!).contains nr
      | none => false
    let mut handled := false
    -- 1. Prefer already-witnessed `.some` or non-spawning dual (linear `sB` updates!)
    for nk in duals do
      if handled then break
      let okAdd := match t.nodes.getD nk .top with
        | .some ρ f =>
          let alreadyWit := ((sB.loops[u]!).contains ρ && (sB.labels[u]!).contains f) ||
            (sB.out[u]!).any fun e =>
              (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
              sB.targetHas sctx e.target f
          alreadyWit && sB.canAddLabel c sctx u nk
        | .min .. => false
        | _ => sB.canAddLabel c sctx u nk && dataFits sctx sB u nk
      if okAdd then
        sB := sB.addLabel c sctx u nk
        batchChanged := true; handled := true
    -- 2. Try grafting onto stacked hub `.satNode`s (full hub, else safe partitioned slices),
    --    then pooling any leftover fillers onto one local `ρ`-successor.
    if !handled && !sctx.noBatchPool then
      for nk in duals do
        if handled then break
        if let .some ρ f := t.nodes.getD nk .top then
          if rolePoolSafe c sctx sB u ρ && sB.canAddLabel c sctx u nk then
            if allowGraft && !hubTriedRoles.contains ρ && !sctx.hubSatNodes.isEmpty then
              hubTriedRoles := hubTriedRoles.insert ρ
              match graftHubs c sctx sB u ρ f with
              | none => return none
              | some (s', changed) => sB := s'; batchChanged := batchChanged || changed
              let nowWit := (sB.out[u]!).any fun e =>
                (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                sB.targetHas sctx e.target f
              if nowWit && sB.canAddLabel c sctx u nk then
                sB := sB.addLabel c sctx u nk
                batchChanged := true; handled := true
            if !handled then
              match poolByRole[ρ]? with
              | some uP =>
                if safeToPool sctx sB uP f (poolNegPos.getD uP {}) && sB.canAddLabel c sctx uP f then
                  sB := (sB.addLabel c sctx uP f).addLabel c sctx u nk
                  batchChanged := true; handled := true
              | none =>
                let canTryAlloc : Bool := match triedRoleNegPos[ρ]? with
                  | some none => false
                  | some (some nps) => safeToPoolNps sctx f nps
                  | none => true
                if canTryAlloc && sB.rep.size < sctx.maxLocalNodes then
                  let topF := sctx.topId.getD f
                  let (uNew, s1) := sB.allocNode c sctx topF
                  let s2 := (s1.addEdge c sctx u ρ topF 1 (.localNode uNew)).propagate c sctx (!deferChains)
                  if s2.clashed then
                    triedRoleNegPos := triedRoleNegPos.insert ρ none
                  else
                    let nps := negatedAtoms c sctx s2 uNew
                    triedRoleNegPos := triedRoleNegPos.insert ρ (some nps)
                    if safeToPool sctx s2 uNew f nps && s2.canAddLabel c sctx uNew f && s2.canAddLabel c sctx u nk then
                      sB := (s2.addLabel c sctx uNew f).addLabel c sctx u nk
                      poolByRole := poolByRole.insert ρ uNew
                      poolNegPos := poolNegPos.insert uNew nps
                      batchChanged := true; handled := true
    -- 3. Fallback to `rhs` if not blocked
    if !handled && !rhsBlocked && sB.canAddLabel c sctx u rhs then
      sB := sB.addLabel c sctx u rhs
      batchChanged := true; handled := true
    if !handled then
      return none
  return if sB.clashed then none else some (sB, batchChanged)

/-- Whether adding `rhs` to `u` clashes at once with its dual, on `u` or on a neighbour. -/
def consequentBlocked (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u rhs : Nat) : Bool :=
  let t := c.table
  let lab := s.labels[u]!
  (match sctx.dualOf.getD rhs none with
    | some nr => lab.contains nr
    | none => false) ||
    (match t.nodes.getD rhs .top with
     | .all ρ g =>
       match sctx.dualOf.getD g none with
       | some ng =>
         ((s.loops[u]!).contains ρ && lab.contains ng) ||
         (s.out[u]!).any (fun e =>
           (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
           s.targetHas sctx e.target ng) ||
         (s.inn[u]!).any (fun (rIn, pSrc) =>
           (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ &&
           (s.labels[pSrc]!).contains ng)
       | none => false
     | _ => false)

/-- The ways to refute an antecedent on `u`, by cost: `nonSpawn` need no new node, `absorb` puts a filler
`f` on an existing successor `u'` (as `(dual, u', f)`), `spawn` create a successor. -/
structure RefuteChoices where
  nonSpawn : Array Nat
  absorb : Array (Nat × Nat × Nat)
  spawn : Array Nat

def refuteChoices (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u : Nat) (duals : Array Nat) :
    RefuteChoices := Id.run do
  let t := c.table
  let lab := s.labels[u]!
  let edgesU := s.out[u]!
  let mut nonSpawn : Array Nat := #[]
  let mut absorbChoices : Array (Nat × Nat × Nat) := #[]  -- `(nk, u1, f)`
  let mut spawn : Array Nat := #[]
  for nk in duals do
    match t.nodes.getD nk .top with
    | .some ρ f =>
      let alreadyWit := ((s.loops[u]!).contains ρ && lab.contains f) ||
        edgesU.any fun e =>
          (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
          s.targetHas sctx e.target f
      if alreadyWit then
        nonSpawn := nonSpawn.push nk
      else
        let absorbTarget? := edgesU.findSome? fun e =>
          match e.target with
          | .localNode u' =>
            if u' != u && (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                !s.hasNom.getD u' false then some u'
            else none
          | .satNode _ => none
        if let some u' := absorbTarget? then
          absorbChoices := absorbChoices.push (nk, u', f)
        spawn := spawn.push nk
    | .min .. => spawn := spawn.push nk
    | _ => nonSpawn := nonSpawn.push nk
  return { nonSpawn, absorb := absorbChoices, spawn }

/-- Branch on the open axiom `lhs ⊑ rhs` of `u`: refute `lhs`, or add `rhs`. Cheap refutations come
first, new successors last. -/
def branchAntecedent (c : CoreTBox p) (sctx : CoupledSearchCtx) (search : SearchFn) (fastCommit : Bool)
    (s : SatState) (u lhs rhs : Nat) (repairFuel rem0 : Nat) : SatStepRes × Nat := Id.run do
  let mut rem := rem0
  let t := c.table
  let rhsBlocked := consequentBlocked c sctx s u rhs
  let { nonSpawn, absorb, spawn } :=
    refuteChoices c sctx s u (collectUnsupDuals c sctx (t.nodes.size + 1) lhs)
  if rhsBlocked && nonSpawn.isEmpty && spawn.isEmpty && absorb.isEmpty then
    return (.clashed, rem)
  let mut allClashed := true
  -- In critical-ABox search, alternate trying `rhs` vs `nonSpawn` across nodes ONLY for
  -- single-atom negative antecedents (`¬C ⊑ D`, e.g. `¬ConsumableThing ⊑ NonConsumableThing`),
  -- never for conjunctive defined-class antecedents (which would force individuals into
  -- unrelated defined classes and blow up backtracking).
  let clsKey := (s.labelList[u]!).foldl (init := 0) fun acc k =>
    match t.nodes.getD k .top with
    | .lit _ true => acc * 131 + k + 1
    | _ => acc
  let unsupKey := t.nodes.size + (lhs * 65537 + rhs) * 1000003 + clsKey
  let lhsIsAtom := match t.nodes.getD lhs .top with
    | .atom _ | .lit _ _ => true | _ => false
  let useAltU := !sctx.critNomRoot.isEmpty && !rhsBlocked && lhsIsAtom && !nonSpawn.isEmpty && spawn.isEmpty
  let altRhsFirst := if useAltU then s.disjParity.getD unsupKey false else false
  let sU := if useAltU then { s with disjParity := s.disjParity.insert unsupKey (!altRhsFirst) } else s
  let firstChoices := if altRhsFirst then #[rhs] ++ nonSpawn else nonSpawn
  for ch in firstChoices do
    if rem == 0 then return (.incomplete, 0)
    match tryAlt search sctx fastCommit rem (sU.addLabel c sctx u ch) repairFuel with
    | .stop r => return r
    | .failed rem' clashed => rem := rem'; allClashed := allClashed && clashed
  -- Try absorbing a `.some ρ f` refutation into an existing non-nominal local `ρ`-successor
  -- before committing `u` to `rhs` (avoids combinatorial conflicts across defined classes).
  for (nk, u', f) in absorb do
    if rem == 0 then return (.incomplete, 0)
    let sA := ((sU.addLabel c sctx u nk).addLabel c sctx u' f).propagate c sctx
    if !sA.clashed then
      match tryAlt search sctx fastCommit rem sA repairFuel with
      | .stop r => return r
      | .failed rem' clashed => rem := rem'; allClashed := allClashed && clashed
  let preferSpawnNom := !sctx.critNomRoot.isEmpty && s.hasNom.getD u false &&
    spawn.any fun nk => match t.nodes.getD nk .top with
      | .some ρ _ =>
        let supR := sctx.ix.superRoles.getD ρ #[]
        (s.labelList[u]!).any fun k0 => match t.nodes.getD k0 .top with
          | .all ρ' _ => supR.contains ρ'
          | _ => false
      | _ => false
  let tailChoices : Array Nat :=
    if rhsBlocked || altRhsFirst then spawn
    else if preferSpawnNom then spawn.push rhs
    else #[rhs] ++ spawn
  for i in [0:tailChoices.size] do
    if rem == 0 then return (.incomplete, 0)
    let sCh := sU.addLabel c sctx u tailChoices[i]!
    if allClashed && i + 1 == tailChoices.size then return (.last sCh repairFuel, rem)
    match tryAlt search sctx fastCommit rem sCh repairFuel with
    | .stop r => return r
    | .failed rem' clashed => rem := rem'; allClashed := allClashed && clashed
  return (if allClashed then .clashed else .incomplete, rem)

/-- Settle the unsupported axioms on the local nodes `lo ≤ u < hi`: a batch pass when there are many,
otherwise, or when the batch fails, a branch on the first open one. -/
def refuteAntecedents (c : CoreTBox p) (sctx : CoupledSearchCtx) (search : SearchFn)
    (allowGraft deferChains fastCommit : Bool) (lo hi : Nat) (s0 : SatState) (repairFuel rem0 : Nat) :
    Phase := Id.run do
  let mut s := s0
  let mut rem := rem0
  let t := c.table
  let mut pos8 := max lo (s.loOf 4)
  for _ in [pos8:hi] do
    let u := s.nextDirty 4 pos8 (min hi (s.hiOf 4))
    if u ≥ min hi (s.hiOf 4) then break
    pos8 := u + 1
    if (s.mergedInto.getD u none).isSome || (s.nodeDirty.getD u 31 &&& 16) == 0 then continue
    if sctx.ctx.unsupTBox.size > 32 && sctx.critNomRoot.isEmpty then
      match refuteInBatch c sctx allowGraft deferChains s u with
      | some (_, false) =>
        if u < s.nodeDirty.size then
          s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 15) }
        continue
      | some (sB, true) =>
        let sBp := sB.propagate c sctx (!deferChains)
        if !sBp.clashed then
          match tryAlt search sctx false rem sBp repairFuel with
          | .stop r => return .done r
          | .failed rem' _ => rem := rem'
          if rem == 0 then return .done (.incomplete, 0)
      | none => pure ()
      if sctx.noBatchPool then return .done (.clashed, rem)
    let lab := s.labels[u]!
    for (lhs, rhs) in sctx.ctx.unsupTBox do
      if !lab.contains rhs && !checkUnsupRefuted c sctx lab (t.nodes.size + 1) lhs then
        return .done (branchAntecedent c sctx search fastCommit s u lhs rhs repairFuel rem)
    if u < s.nodeDirty.size then
      s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 15) }
  return .next s rem

end Sabrina.OWL2.SatGraph.Coupled
