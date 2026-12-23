import Std.Data.HashSet
import Sabrina.Calculi.Saturation.Horn.Certificate

/-! Indexes over the normalized Horn axioms and roles, fixed during saturation. In the arrays, class `0` is
`owl:Thing` and class `1` is `owl:Nothing`. -/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2

/-- The axioms by the class or role that triggers them. The first component is always the axiom index. -/
structure AxiomIndex where
  unarySubs : Array (Array (Nat × Nat))
  /-- `a₀ ⊓ a₁ ⊑ rhs` at each conjunct, as `(axiom, other conjunct, rhs, whether this is a₀)`. -/
  binConjWatch : Array (Array (Nat × Nat × Nat × Bool))
  multiConjWatch : Array (Array Nat)
  /-- All conjunctions a class occurs in. -/
  conjWatch : Array (Array Nat)
  emptySubs : Array (Nat × Nat)
  exRightByA : Array (Array (Nat × Nat × Nat))
  exLeftByA : Array (Array (Nat × Nat × Nat))
  allRightByA : Array (Array (Nat × Nat × Nat))
  /-- Universals on `owl:Thing`, by role, so that ranges are not repeated in every context. -/
  globalAllByRole : Array (Array (Nat × Nat))
  maxOneByA : Array (Array (Nat × Nat × Nat))
  globalMaxByRole : Array (Array (Nat × Nat))
  hasMaxOneOnRole : Array Bool
  isMaxFiller : Array Bool
  hasMaxOne : Bool
  directRoleSub : Array (Array (Nat × Nat))
  rawChains : Array (Nat × Nat × Nat × Nat)
  reflRoleAxs : Array (Nat × Nat)

def AxiomIndex.build (norm : NormResult) : AxiomIndex := Id.run do
  let nCls := norm.table.classes.size
  let nRoles := norm.table.roles.size
  let mut unarySubs : Array (Array (Nat × Nat)) := Array.replicate nCls #[]
  let mut binConjWatch : Array (Array (Nat × Nat × Nat × Bool)) := Array.replicate nCls #[]
  let mut multiConjWatch : Array (Array Nat) := Array.replicate nCls #[]
  let mut conjWatch : Array (Array Nat) := Array.replicate nCls #[]
  let mut emptySubs : Array (Nat × Nat) := #[]
  let mut exRightByA : Array (Array (Nat × Nat × Nat)) := Array.replicate nCls #[]
  let mut exLeftByA : Array (Array (Nat × Nat × Nat)) := Array.replicate nCls #[]
  let mut allRightByA : Array (Array (Nat × Nat × Nat)) := Array.replicate nCls #[]
  let mut globalAllByRole : Array (Array (Nat × Nat)) := Array.replicate nRoles #[]
  let mut maxOneByA : Array (Array (Nat × Nat × Nat)) := Array.replicate nCls #[]
  let mut globalMaxByRole : Array (Array (Nat × Nat)) := Array.replicate nRoles #[]
  let mut hasMaxOneOnRole : Array Bool := Array.replicate nRoles false
  let mut isMaxFiller : Array Bool := Array.replicate nCls false
  let mut hasMaxOne : Bool := false
  let mut directRoleSub : Array (Array (Nat × Nat)) := Array.replicate nRoles #[]
  let mut rawChains : Array (Nat × Nat × Nat × Nat) := #[]
  let mut reflRoleAxs : Array (Nat × Nat) := #[]

  for axIdx in [0:norm.axioms.size] do
    match norm.axioms[axIdx]! with
    | .sub lhs rhs =>
      if lhs.size == 0 then
        emptySubs := emptySubs.push (axIdx, rhs)
      else if lhs.size == 1 then
        let a := lhs[0]!
        if a < nCls then unarySubs := unarySubs.modify a (·.push (axIdx, rhs))
      else if lhs.size == 2 then
        let a0 := lhs[0]!; let a1 := lhs[1]!
        if a0 < nCls then
          conjWatch := conjWatch.modify a0 (·.push axIdx)
          binConjWatch := binConjWatch.modify a0 (·.push (axIdx, a1, rhs, true))
        if a1 < nCls then
          conjWatch := conjWatch.modify a1 (·.push axIdx)
          if a1 != a0 then
            binConjWatch := binConjWatch.modify a1 (·.push (axIdx, a0, rhs, false))
      else
        for a in lhs do
          if a < nCls then
            conjWatch := conjWatch.modify a (·.push axIdx)
            multiConjWatch := multiConjWatch.modify a (·.push axIdx)
    | .existR a r b =>
      if a < nCls then exRightByA := exRightByA.modify a (·.push (axIdx, r, b))
    | .existL s a b =>
      if a < nCls then exLeftByA := exLeftByA.modify a (·.push (axIdx, s, b))
    | .allR a s d =>
      if a == 0 then
        if s < nRoles then globalAllByRole := globalAllByRole.modify s (·.push (axIdx, d))
      else if a < nCls then
        allRightByA := allRightByA.modify a (·.push (axIdx, s, d))
    | .roleSub r s =>
      if r < nRoles && s < nRoles then
        directRoleSub := directRoleSub.modify r (·.push (s, axIdx))
    | .roleChain s1 s2 s =>
      if s1 < nRoles && s2 < nRoles && s < nRoles then
        rawChains := rawChains.push (axIdx, s1, s2, s)
    | .roleRefl r =>
      if r < nRoles then reflRoleAxs := reflRoleAxs.push (axIdx, r)
    | .maxOne a s b =>
      if s < nRoles && b < nCls then
        hasMaxOne := true
        hasMaxOneOnRole := hasMaxOneOnRole.set! s true
        isMaxFiller := isMaxFiller.set! b true
        if a == 0 then
          globalMaxByRole := globalMaxByRole.modify s (·.push (axIdx, b))
        else if a < nCls then
          maxOneByA := maxOneByA.modify a (·.push (axIdx, s, b))
  return { unarySubs, binConjWatch, multiConjWatch, conjWatch, emptySubs, exRightByA, exLeftByA, allRightByA,
           globalAllByRole, maxOneByA, globalMaxByRole, hasMaxOneOnRole, isMaxFiller, hasMaxOne,
           directRoleSub, rawChains, reflRoleAxs }

/-- Universal targets that are pushed into a context only once they complete a conjunction there: `∃r.A`
expressions that occur on the left only inside conjunctions. This keeps inverse definitions
(`C ≡ B ⊓ ∃r⁻.A`) from splitting contexts exponentially, and loses nothing. The second array has, for
each class, the roles whose lazy targets it can complete. -/
def lazyTargets (norm : NormResult) (ax : AxiomIndex) : Array Bool × Array (Array Nat) := Id.run do
  let nCls := norm.table.classes.size
  let nRoles := norm.table.roles.size
  let mut lazyAllTarget : Array Bool := Array.replicate nCls false
  let mut allRolesForD : Array (Array Nat) := Array.replicate nCls #[]
  for axm in norm.axioms do
    if let .allR _ s d := axm then
      if d < nCls && s < nRoles then
        if !(allRolesForD[d]!).contains s then
          allRolesForD := allRolesForD.modify d (·.push s)
  for d in [2:nCls] do
    if !(allRolesForD[d]!).isEmpty && !(ax.conjWatch[d]!).isEmpty &&
        (ax.unarySubs[d]!).isEmpty && (ax.exRightByA[d]!).isEmpty &&
        (ax.exLeftByA[d]!).isEmpty && (ax.allRightByA[d]!).isEmpty &&
        (ax.maxOneByA[d]!).isEmpty && !ax.isMaxFiller[d]! then
      match norm.table.classes[d]? with
      | some (.objectSome _ _) | some (.objectMin 1 _ _) =>
        lazyAllTarget := lazyAllTarget.set! d true
      | _ => pure ()
  let mut lazyCoConjRoles : Array (Array Nat) := Array.replicate nCls #[]
  for d in [2:nCls] do
    if lazyAllTarget[d]! then
      let rolesD := allRolesForD[d]!
      for axIdx in ax.conjWatch[d]! do
        if let .sub lhs _ := norm.axioms[axIdx]! then
          for b in lhs do
            if b != d && b < nCls then
              for s in rolesD do
                if !(lazyCoConjRoles[b]!).contains s then
                  lazyCoConjRoles := lazyCoConjRoles.modify b (·.push s)
  return (lazyAllTarget, lazyCoConjRoles)

/-- The closed role hierarchy. A pair `(role, fact)` names a role and the index of the `RoleFact` for it. -/
structure RoleIndex where
  roleFacts : Array RoleFact
  roleFactMap : Std.HashMap (Nat × Nat) Nat
  roleSups : Array (Array (Nat × Nat))
  roleSubs : Array (Array (Nat × Nat))

/-- The reflexive-transitive closure of the role hierarchy, with justifications. -/
def RoleIndex.build (nRoles : Nat) (directRoleSub : Array (Array (Nat × Nat))) : RoleIndex := Id.run do
  let mut roleFacts : Array RoleFact := #[]
  let mut roleFactMap : Std.HashMap (Nat × Nat) Nat := {}
  let mut roleSups : Array (Array (Nat × Nat)) := Array.replicate nRoles #[]

  for r in [0:nRoles] do
    let reflIdx := roleFacts.size
    roleFacts := roleFacts.push { r := r, s := r, just := .refl }
    roleFactMap := roleFactMap.insert (r, r) reflIdx
    roleSups := roleSups.modify r (·.push (r, reflIdx))

  for r in [0:nRoles] do
    let mut visited : Std.HashSet Nat := ({} : Std.HashSet Nat).insert r
    let mut bfsQueue : Array (Nat × Nat) := #[(r, roleFactMap.getD (r, r) 0)]
    let mut qHead : Nat := 0
    while qHead < bfsQueue.size do
      let (cur, curRfIdx) := bfsQueue[qHead]!
      qHead := qHead + 1
      for (nxt, axIdx) in directRoleSub[cur]! do
        if !visited.contains nxt then
          visited := visited.insert nxt
          let newRfIdx ← do
            match roleFactMap[(r, nxt)]? with
            | some existing => pure existing
            | none =>
              let directIdx ← do
                match roleFactMap[(cur, nxt)]? with
                | some di => pure di
                | none =>
                  let di := roleFacts.size
                  roleFacts := roleFacts.push { r := cur, s := nxt, just := .ax axIdx }
                  roleFactMap := roleFactMap.insert (cur, nxt) di
                  roleSups := roleSups.modify cur (·.push (nxt, di))
                  pure di
              if cur == r then pure directIdx
              else
                let ti := roleFacts.size
                roleFacts := roleFacts.push { r := r, s := nxt, just := .trans curRfIdx directIdx }
                roleFactMap := roleFactMap.insert (r, nxt) ti
                roleSups := roleSups.modify r (·.push (nxt, ti))
                pure ti
          bfsQueue := bfsQueue.push (nxt, newRfIdx)

  let mut roleSubs : Array (Array (Nat × Nat)) := Array.replicate nRoles #[]
  for r in [0:nRoles] do
    for (s, rfIdx) in roleSups[r]! do
      if s < nRoles then roleSubs := roleSubs.modify s (·.push (r, rfIdx))
  return { roleFacts, roleFactMap, roleSups, roleSubs }

/-- Role chains `s₁ ∘ s₂ ⊑ s` by their first and by their second role. -/
structure ChainIndex where
  chainsByS1 : Array (Array (Nat × Nat × Nat))
  chainsByS2 : Array (Array (Nat × Nat × Nat))
  /-- Roles that can trigger another rule, directly or through further chains. -/
  usefulRole : Array Bool

/-- Index the chains. Transitivity `s ∘ s ⊑ s` is left out unless an at-most counts on `s`, because
normalization already expands it for universals and existentials. -/
def ChainIndex.build (norm : NormResult) (rawChains : Array (Nat × Nat × Nat × Nat)) (roles : RoleIndex)
    (hasMaxOneSubRole : Array Bool) : ChainIndex := Id.run do
  let nRoles := norm.table.roles.size
  let ⟨_, _, roleSups, roleSubs⟩ := roles
  let mut chainsByS1 : Array (Array (Nat × Nat × Nat)) := Array.replicate nRoles #[]
  let mut chainsByS2 : Array (Array (Nat × Nat × Nat)) := Array.replicate nRoles #[]
  for (axIdx, s1, s2, s) in rawChains do
    let isPureTrans := s1 == s && s2 == s && !hasMaxOneSubRole[s]!
    if !isPureTrans then
      chainsByS1 := chainsByS1.modify s1 (·.push (axIdx, s2, s))
      chainsByS2 := chainsByS2.modify s2 (·.push (axIdx, s1, s))

  let mut directlyConsumed : Array Bool := Array.replicate nRoles false
  for ax in norm.axioms do
    match ax with
    | .existL r _ _ => if r < nRoles then directlyConsumed := directlyConsumed.set! r true
    | .allR _ r _ =>
      if r < nRoles then directlyConsumed := directlyConsumed.set! r true
      let ri := invRole r
      if ri < nRoles then directlyConsumed := directlyConsumed.set! ri true
    | .maxOne _ r _ =>
      if r < nRoles then directlyConsumed := directlyConsumed.set! r true
      let ri := invRole r
      if ri < nRoles then directlyConsumed := directlyConsumed.set! ri true
    | _ => pure ()
  let mut usefulRole : Array Bool := Array.replicate nRoles false
  for r in [0:nRoles] do
    if (roleSups[r]!).any (fun (s, _) => s < nRoles && directlyConsumed[s]!) then
      usefulRole := usefulRole.set! r true
  let mut uChanged := true
  while uChanged do
    uChanged := false
    for s1 in [0:nRoles] do
      for (_, s2, s) in chainsByS1[s1]! do
        if s < nRoles && usefulRole[s]! then
          for (r1, _) in roleSubs[s1]! do
            if !usefulRole[r1]! then
              usefulRole := usefulRole.set! r1 true
              uChanged := true
          if s2 < nRoles then
            for (r2, _) in roleSubs[s2]! do
              if !usefulRole[r2]! then
                usefulRole := usefulRole.set! r2 true
                uChanged := true
  return { chainsByS1, chainsByS2, usefulRole }

/-- Everything that stays fixed while contexts are saturated. -/
structure HornIndex extends AxiomIndex, RoleIndex, ChainIndex where
  norm : NormResult
  nCls : Nat
  nRoles : Nat
  maxContexts : Nat
  maxCtxSize : Nat
  maxLinks : Nat
  lazyAllTarget : Array Bool
  lazyCoConjRoles : Array (Array Nat)
  /-- Roles below one that an at-most counts on. -/
  hasMaxOneSubRole : Array Bool
  /-- For each role that is reflexive, `(reflexivity axiom, role fact)`. -/
  reflSupWitness : Std.HashMap Nat (Nat × Nat)
  /-- Global universals on reflexive roles, as `(reflexivity axiom, role fact, universal axiom, class)`. -/
  globalReflD : Array (Nat × Nat × Nat × Nat)

def HornIndex.build (norm : NormResult) (maxContexts maxCtxSize maxLinks : Nat) : HornIndex := Id.run do
  let nCls := norm.table.classes.size
  let nRoles := norm.table.roles.size
  let ax := AxiomIndex.build norm
  let (lazyAllTarget, lazyCoConjRoles) := lazyTargets norm ax
  let roles := RoleIndex.build nRoles ax.directRoleSub
  let hasMaxOneSubRole := (Array.range nRoles).map fun r =>
    (roles.roleSups[r]!).any fun (s, _) => s < nRoles && ax.hasMaxOneOnRole[s]!
  let mut reflSupWitness : Std.HashMap Nat (Nat × Nat) := {}
  for (reflAxIdx, r0) in ax.reflRoleAxs do
    for (s, rfIdx) in roles.roleSups[r0]! do
      if !reflSupWitness.contains s then
        reflSupWitness := reflSupWitness.insert s (reflAxIdx, rfIdx)
  let mut globalReflD : Array (Nat × Nat × Nat × Nat) := #[]
  for (s, (reflAxIdx, rfIdx)) in reflSupWitness.toList do
    if s < nRoles then
      for (allAxIdx, d) in ax.globalAllByRole[s]! do
        globalReflD := globalReflD.push (reflAxIdx, rfIdx, allAxIdx, d)
  let chains := ChainIndex.build norm ax.rawChains roles hasMaxOneSubRole
  return { ax, roles, chains with
    norm, nCls, nRoles, maxContexts, maxCtxSize, maxLinks, lazyAllTarget, lazyCoConjRoles,
    hasMaxOneSubRole, reflSupWitness, globalReflD }

/-- Whether role fact `r ⊑* s` holds. -/
@[inline] def HornIndex.isSub (ix : HornIndex) (r s : Nat) : Bool := ix.roleFactMap.contains (r, s)

/-- Whether to push universal target `d` now into a context with the classes `known`: `d` is not lazy, or
it completes a conjunction whose consequence is new. -/
def HornIndex.isUsefulIn (ix : HornIndex) (known : Std.HashMap Nat Nat) (d : Nat) : Bool :=
  if d >= ix.nCls || !ix.lazyAllTarget[d]! then true
  else
    (ix.conjWatch[d]!).any fun axIdx =>
      match ix.norm.axioms[axIdx]! with
      | .sub lhs rhs => !known.contains rhs && lhs.all fun a => a == d || known.contains a
      | _ => false

end Sabrina.OWL2.HornCB
