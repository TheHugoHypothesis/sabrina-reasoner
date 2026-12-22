import Sabrina.Engines.Hypertableau.State

/-! # E-HYP: Certified Saturation-Node Delegation

    Before `E-HYP` allocates fresh local nodes for `(∃ρ.f)(u)`, checks whether the certified
    saturation state `(stSat, critSat, ctxSat)` already has an active, non-critical, non-nominal
    saturation node `v = stSat.nodeOf[f]` that satisfies every `checkLocalModel` graft obligation
    for edge `(ρ, .satNode v)` with **zero** labels required back on `u`.

    Soundness impact:
    - Open models emit `{ role := ρ, filler := f, target := .satNode v, group := m + v }`,
      verified directly by `Kernel.LocalModelCheck.checkLocalModel`.
    - Closed branches (`IntRefute`) never reference `v` or `(u, j)`, remaining 100% proof-valid
      with zero changes to `IntRefute`.
-/

namespace Sabrina.OWL2.Hypertableau

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Coupled

/-- Check whether `(∃ρ.f)(u)` can be safely delegated to an existing active, non-critical,
    non-nominal saturation node `v = stSat.nodeOf[f]` with zero back-propagation onto `u`. -/
def tryDelegateSatNode (cb : ClauseBase) (stSat : State) (critSat : Array Bool)
    (ctxSat : LocalCertCtx) (s : HState) (u ρ f : Nat) : Option Nat := Id.run do
  -- Reject non-simple role characteristics or nominal fillers.
  if ctxSat.hasNonSimpleChar then return none
  if cb.isNom.getD f false then return none
  let some v := stSat.nodeOf[f]? | return none
  if v ≥ stSat.rep.size then return none
  if stSat.clashed.getD v false || critSat.getD v false then return none
  if ctxSat.stHasNom.getD v false then return none
  -- Fast chain-safety precheck before touching hash tables / role loops:
  -- allow delegating even along affected (transitive/chain) roles when:
  --  (a) no chain universals exist on `v` (`stChainAlls`/`visByNode`) and either `ρ`/`invR`
  --      are unaffected OR `ctxSat.visByPair` is empty and `u` has no affected `∀` (handled in §3),
  --  (b) `graftInOk`: every `q ∈ relStates` stepping via `ρ` to `q'` has empty `witnessedAt[(cv, q')]`,
  --  (c) `locWitStepOk`: `invR` has no reverse-step transitions into `cv`.
  let invR := cb.inverseRole.getD ρ ρ
  if let some auto := ctxSat.auto? then
    let cv := ctxSat.stCanonArr.getD v v
    if !(ctxSat.stChainAlls.getD cv #[]).isEmpty || !(ctxSat.visByNode.getD cv #[]).isEmpty then
      return none
    if (ctxSat.affSet.contains ρ || ctxSat.affSet.contains invR) && !ctxSat.visByPair.isEmpty then
      return none
    if !ctxSat.chainExistTriples.isEmpty then
      for q in ctxSat.relStates do
        if let some q' := (auto.step.getD q {})[ρ]? then
          if !(ctxSat.witnessedAt.getD (cv, q') {}).isEmpty then return none
      if ctxSat.revStepMap.any (fun m => m.contains invR) then return none
  -- Must actually carry `f` in `stSat.labels[v]`.
  let vLab := stSat.labels.getD v {}
  if !vLab.contains f then return none
  let uLab := s.labels.getD u {}
  let uLL := s.labelList.getD u #[]
  let uHasNom := s.isNomNode.getD u false || uLL.any (fun k => cb.isNom.getD k false)
  let sup := cb.superRoles.getD ρ #[]
  let invSups := cb.superRoles.getD invR #[]
  -- 1. Role characteristic safety (`edgesOk` / `loopsOk` in `Checker.lean`).
  for rAsym in ctxSat.asymIds do
    if sup.contains rAsym && sup.contains (cb.inverseRole.getD rAsym rAsym) then return none
    if uHasNom && (sup.contains rAsym || sup.contains (cb.inverseRole.getD rAsym rAsym)) then return none
  for (a, b) in ctxSat.disjIds do
    if (sup.contains a && sup.contains b) ||
       (sup.contains (cb.inverseRole.getD a a) && sup.contains (cb.inverseRole.getD b b)) then
      return none
    if uHasNom && (sup.contains a || sup.contains b ||
       sup.contains (cb.inverseRole.getD a a) || sup.contains (cb.inverseRole.getD b b)) then
      return none
  if uHasNom then
    for rIrr in ctxSat.irrefIds do
      if sup.contains rIrr || sup.contains (cb.inverseRole.getD rIrr rIrr) then return none
    for rSelf in ctxSat.selfRoleIds do
      if sup.contains rSelf || sup.contains (cb.inverseRole.getD rSelf rSelf) then return none
  -- 3. `u`'s own universals & at-most constraints along `ρ` (`labelsOk` on `u`):
  --    - Every `(∀ρ'.g') ∈ L(u)` with `ρ ⊑ ρ'` must be non-affected and satisfied in `vLab`.
  --    - Skip delegation if `u` has ANY `(≤cnt s d)` with `ρ ⊑ s` (avoids `maxMerge` interactions).
  for j in uLL do
    match cb.allInfo.getD j none with
    | some (ρ', g') =>
      if sup.contains ρ' then
        if ctxSat.affSet.contains ρ' || !vLab.contains g' then return none
    | none =>
      match cb.maxInfo.getD j none with
      | some (_, sRole, _) =>
        if sup.contains sRole then return none
      | none => pure ()
  -- 4. Forward TBox existentials on `u` (`tboxOk.edges`):
  --    every `r ∈ superRoles[ρ]` and `(f', exId)` with `f' ∈ vLab` must have `exId ∈ uLab`.
  for r in sup do
    for (f', exId, _) in cb.existTriggersByRole.getD r #[] do
      if vLab.contains f' && !uLab.contains exId then return none
  -- 5. Graft obligations on `.satNode v` (`edgesOk` in `Checker.lean:806-824`):
  --    - `allClosedInn`: every `(∀ρ'.g') ∈ stSat[v]` with `inv(ρ) ⊑ ρ'` already has `g' ∈ uLab`.
  for j in stSat.labelList.getD v #[] do
    match cb.allInfo.getD j none with
    | some (ρ', g') =>
      if invSups.contains ρ' && !uLab.contains g' then return none
    | none => pure ()
  --    - `tboxExist` (non-affected `inn` disjunct) on `v`:
  for r in invSups do
    if !ctxSat.affSet.contains r then
      for (f', exId, _) in cb.existTriggersByRole.getD r #[] do
        if uLab.contains f' && !vLab.contains exId then return none
  --    - `maxTightParent` on `v`:
  for (sRole, d) in ctxSat.tightList.getD v #[] do
    if sup.contains (cb.inverseRole.getD sRole sRole) then
      if uLab.contains d then return none
      match ctxSat.dualOf.getD d none with
      | some nd => if !uLab.contains nd then return none
      | none => return none
  return some v

end Sabrina.OWL2.Hypertableau
