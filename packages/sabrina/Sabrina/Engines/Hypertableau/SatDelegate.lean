import Sabrina.Engines.Hypertableau.State

/-! # E-HYP: Certified Saturation-Node Delegation

    Before `E-HYP` allocates fresh local nodes for `(∃ρ.f)(u)`, checks whether the certified
    saturation state `(stSat, critSat, ctxSat)` already has an active, non-critical, non-nominal,
    non-`stPredSet` saturation node `v` carrying `f` that satisfies every `checkLocalModel` graft
    obligation for edge `(ρ, .satNode v)` with **zero** labels required back on `u`.

    Supports:
    - Functional / at-most (`≤cnt s d`) constraints on `u` when `cnt ≥ 1`, `d` is decided on `v`,
      `u` has no conflicting existing/delegated `s`-edge, and no incoming parent edge triggers
      `maxTightParent` on `u`.
    - Fallback candidate lookup via `satCands?` when `stSat.nodeOf[f]` is critical or in `stPredSet`.

    Soundness impact:
    - Open models emit `{ role := ρ, filler := f, target := .satNode v, group := m + es.size }`,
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

/-- Check whether `(∃ρ.f)(u)` (at concept ID `curJ`) can be safely delegated to a specific
    saturation node `v` with zero back-propagation onto `u`. -/
private def checkDelegateNode (cb : ClauseBase) (stSat : State) (critSat : Array Bool)
    (ctxSat : LocalCertCtx) (s : HState) (u curJ ρ f v : Nat)
    (uLab : Std.HashSet Nat) (uLL : Array Nat) (uHasNom : Bool)
    (sup : Array Nat) (invR : Nat) (invSups : Array Nat) : Bool := Id.run do
  if v ≥ stSat.rep.size then return false
  if stSat.clashed.getD v false || critSat.getD v false then return false
  if ctxSat.stHasNom.getD v false || ctxSat.stPredSet.contains v then return false
  -- Fast chain-safety precheck before touching hash tables / role loops:
  if let some auto := ctxSat.auto? then
    let cv := ctxSat.stCanonArr.getD v v
    if !(ctxSat.stChainAlls.getD cv #[]).isEmpty || !(ctxSat.visByNode.getD cv #[]).isEmpty then
      return false
    if (ctxSat.affSet.contains ρ || ctxSat.affSet.contains invR) && !ctxSat.visByPair.isEmpty then
      return false
    if let some chains := ChainAuto.of? cb ctxSat then
      if !(s.chainAt.getD u {}).all (fun x => match (chains.next x ρ).map chains.parts with
          | some (pair, q) => (ctxSat.visByPair.getD pair {}).contains (cv, q)
          | none => true) then
        return false
    if !ctxSat.chainExistTriples.isEmpty then
      for q in ctxSat.relStates do
        if let some q' := (auto.step.getD q {})[ρ]? then
          if !(ctxSat.witnessedAt.getD (cv, q') {}).isEmpty then return false
      if ctxSat.revStepMap.any (fun m => m.contains invR) then return false
  -- Must actually carry `f` in `stSat.labels[v]`.
  let vLab := stSat.labels.getD v {}
  if !vLab.contains f then return false
  -- 3. `u`'s own universals & at-most constraints along `ρ` (`labelsOk` on `u`):
  --    - Every `(∀ρ'.g') ∈ L(u)` with `ρ ⊑ ρ'` must be non-affected and satisfied in `vLab`.
  --    - For `(≤cnt sRole d) ∈ L(u)` with `ρ ⊑ sRole`: allow delegation when `cnt ≥ 1`, `d` is
  --      decided on `vLab`, and if `vLab` qualifies for `d`, `u` has 0 existing/delegated `sRole`
  --      edges and (when `cnt == 1`) no incoming edge on `u` can violate `maxTightParent`.
  for j in uLL do
    match cb.allInfo.getD j none with
    | some (ρ', g') =>
      if sup.contains ρ' then
        if ctxSat.affSet.contains ρ' || !vLab.contains g' then return false
    | none =>
      match cb.maxInfo.getD j none with
      | some (cnt, sRole, d) =>
        if sup.contains sRole then
          if cnt == 0 then return false
          let vQual := vLab.contains d
          let vNotQual := match ctxSat.dualOf.getD d none with
            | some nd => vLab.contains nd
            | none => false
          if !vQual && !vNotQual then return false
          if vQual then
            -- Must have zero existing local edges on `sRole` (including self-loops).
            if (s.outEdges.getD u #[]).any (fun (er, _) => (cb.superRoles.getD er #[]).contains sRole) then
              return false
            -- Must have zero OTHER delegated edges on `u` covering `sRole`.
            let otherDelegConflict := s.delegated.toArray.any fun ((du, dj), (dρ, _, _, _, _)) =>
              du == u && dj != curJ && (cb.superRoles.getD dρ #[]).contains sRole
            if otherDelegConflict then return false
            -- If `cnt == 1`, adding this qualifying edge makes `u` tight for `(sRole, d)`:
            -- guard `maxTightParent` across all incoming edges into `u`.
            if cnt == 1 then
              let invS := cb.inverseRole.getD sRole sRole
              let inBad := (s.inEdges.getD u #[]).any fun (er, src0) =>
                let src := s.find src0
                if src == u then false
                else if !(cb.superRoles.getD er #[]).contains invS then false
                else
                  let sLab := s.labels.getD src {}
                  sLab.contains d || match ctxSat.dualOf.getD d none with
                    | some nd => !sLab.contains nd
                    | none => true
              if inBad then return false
      | none => pure ()
  -- 4. Forward TBox existentials on `u` (`tboxOk.edges`):
  --    every `r ∈ superRoles[ρ]` and `(f', need)` with `f' ∈ vLab` must have `need ∈ uLab`.
  for r in sup do
    for (f', need) in ctxSat.existByRole.getD r #[] do
      if vLab.contains f' && !uLab.contains need then return false
  -- 5. Graft obligations on `.satNode v` (`edgesOk` in `Checker.lean:806-824`):
  --    - `allClosedInn`: every `(∀ρ'.g') ∈ stSat[v]` with `inv(ρ) ⊑ ρ'` already has `g' ∈ uLab`.
  for j in stSat.labelList.getD v #[] do
    match cb.allInfo.getD j none with
    | some (ρ', g') =>
      if invSups.contains ρ' && !uLab.contains g' then return false
    | none => pure ()
  --    - `tboxExist` (non-affected `inn` disjunct) on `v`:
  for r in invSups do
    if !ctxSat.affSet.contains r then
      for (f', need) in ctxSat.existByRole.getD r #[] do
        if uLab.contains f' && !vLab.contains need then return false
  --    - `maxTightParent` on `v`:
  for (sRole, d) in ctxSat.tightList.getD v #[] do
    if sup.contains (cb.inverseRole.getD sRole sRole) then
      if uLab.contains d then return false
      match ctxSat.dualOf.getD d none with
      | some nd => if !uLab.contains nd then return false
      | none => return false
  let _ := uHasNom
  return true

/-- What `u` gives each `ρ`-neighbour by its universals and by the ranges of `ρ`, as saturation keys its scoped nodes. -/
private def givenOver (cb : ClauseBase) (ctxSat : LocalCertCtx) (uLL sup invSups : Array Nat) : Array Nat := Id.run do
  let mut given : Array Nat := #[]
  for j in uLL do
    if let some (ρ', g) := cb.allInfo.getD j none then
      if sup.contains ρ' && !given.contains g then given := given.push g
  if let some top := cb.topId? then
    for r in invSups do
      for (f, need) in ctxSat.existByRole.getD r #[] do
        if f == top && need != top && !given.contains need then given := given.push need
  return (given.toList.mergeSort (· ≤ ·)).toArray

/-- Check whether `(∃ρ.f)(u)` (at concept ID `curJ`) can be safely delegated to an existing
    active, non-critical, non-nominal, non-`stPredSet` saturation node `v` carrying `f` with
    zero back-propagation onto `u`. Tries the node made for `f` with what `u` gives over `ρ`, `stSat.nodeOf[f]`, then up to 4
    fallback candidates from `satCands?` when provided. -/
def tryDelegateSatNode (cb : ClauseBase) (stSat : State) (critSat : Array Bool)
    (ctxSat : LocalCertCtx) (s : HState) (u curJ ρ f : Nat)
    (satCands? : Option (Nat → Array Nat) := none) : Option Nat := Id.run do
  -- Reject non-simple role characteristics or nominal fillers.
  if ctxSat.hasNonSimpleChar then return none
  if cb.isNom.getD f false then return none
  let uLab := s.labels.getD u {}
  let uLL := s.labelList.getD u #[]
  let uHasNom := s.isNomNode.getD u false || uLL.any (fun k => cb.isNom.getD k false)
  let sup := cb.superRoles.getD ρ #[]
  let invR := cb.inverseRole.getD ρ ρ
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
  let given := givenOver cb ctxSat uLL sup invSups
  if !given.isEmpty then
    if let some v := stSat.scopedNodes[(f, given)]? then
      if checkDelegateNode cb stSat critSat ctxSat s u curJ ρ f v uLab uLL uHasNom sup invR invSups then
        return some v
  -- Fast path: `stSat.nodeOf[f]`
  let mut tried0 : Option Nat := none
  if let some v0 := stSat.nodeOf[f]? then
    tried0 := some v0
    if checkDelegateNode cb stSat critSat ctxSat s u curJ ρ f v0 uLab uLL uHasNom sup invR invSups then
      return some v0
  -- Fallback: active non-critical `stSat` nodes carrying `f` (e.g. from stacked `sharedModels[0]`).
  if let some candFn := satCands? then
    let cands := candFn f
    let lim := min cands.size 4
    for idx in [0:lim] do
      let v := cands[idx]!
      if tried0 == some v then continue
      if checkDelegateNode cb stSat critSat ctxSat s u curJ ρ f v uLab uLL uHasNom sup invR invSups then
        return some v
  return none

end Sabrina.OWL2.Hypertableau
