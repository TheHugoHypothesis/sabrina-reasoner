import Sabrina.Kernel.LocalModelCheck.Graph

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-! ### 3. Precomputed One-Time Saturation Context (`LocalCertCtx`) -/

/-- Check whether a conjunction antecedent `k` is refuted at `lab` (either by an absent positive
    sub-conjunct or by a sub-conjunct whose dual is present in `lab`), reading duals from a
    certified table `dualOf` instead of rebuilding and hashing each dual concept. -/
def conjRefutedLocalD (c : CoreTBox p) (dualOf : Array (Option Nat)) (lab : Std.HashSet Nat) :
    Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if decide (k < c.table.concepts.size) &&
       !isUnsupportedAntecedent c.table (k + 1) k &&
       !lab.contains k then true
    else if decide (k < c.table.concepts.size) && (match dualOf.getD k none with
        | some nk => lab.contains nk
        | none => false) then true
    else if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r => conjRefutedLocalD c dualOf lab fuel l || conjRefutedLocalD c dualOf lab fuel r
      | _ => false
    else false

theorem conjRefutedLocalD_sound (c : CoreTBox p) {dualOf : Array (Option Nat)}
    (hdual : ∀ k, k < c.table.concepts.size → dualOf.getD k none = c.table.lookup (c.concept k).dual)
    {st : State} {v fuel k : Nat}
    (h : conjRefutedLocalD c dualOf (st.labels.getD v {}) fuel k = true) : ConjRefuted c st v k := by
  induction fuel generalizing k with
  | zero => cases h
  | succ fuel ih =>
    unfold conjRefutedLocalD at h
    by_cases h1 : (decide (k < c.table.concepts.size) &&
        !isUnsupportedAntecedent c.table (k + 1) k &&
        !(st.labels.getD v {}).contains k) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      exact .posAbsent h1.1.1 h1.1.2 (fun hm => by rw [Std.HashSet.contains_iff_mem.mpr hm] at h1; cases h1.2)
    · rw [if_neg h1] at h
      by_cases hdual' : (decide (k < c.table.concepts.size) && (match dualOf.getD k none with
          | some nk => (st.labels.getD v {}).contains nk
          | none => false)) = true
      · rw [Bool.and_eq_true, decide_eq_true_eq] at hdual'
        obtain ⟨hk, hd⟩ := hdual'
        rw [hdual k hk] at hd
        cases hlk : c.table.lookup (c.concept k).dual with
        | none => rw [hlk] at hd; cases hd
        | some nk =>
          rw [hlk] at hd
          have hsp := Table.lookup_spec hlk
          exact .dualPresent (Table.lt_of_getElem? hsp) (c.concept_eq_of_getElem? hsp)
            (Std.HashSet.contains_iff_mem.mp hd)
      · rw [if_neg hdual'] at h
        by_cases hkN : k < c.table.nodes.size
        · rw [if_pos hkN] at h
          cases hnd : c.table.nodes.getD k .top with
          | conj l r =>
            rw [hnd] at h; dsimp only at h
            rcases Bool.or_eq_true_iff.mp h with hl | hr
            · exact .conjL hkN hnd (ih hl)
            · exact .conjR hkN hnd (ih hr)
          | _ => rw [hnd] at h; cases h
        · rw [if_neg hkN] at h; cases h

/-- Pack `(ρ', g, q)` into a single unboxed scalar `Nat` for `LocalCertCtx.visByNode`,
    eliminating ~40M boxed `Prod` allocations and `lean_mark_mt` traversals on large chain graphs. -/
@[inline] def packVisNode (strideG strideQ ρ' g q : Nat) : Nat :=
  (ρ' * strideG + g) * strideQ + q

@[inline] def unpackVisNode (strideG strideQ x : Nat) : Nat × Nat × Nat :=
  let q := x % strideQ
  let pg := x / strideQ
  (pg / strideG, pg % strideG, q)

theorem unpackVisNode_packVisNode {strideG strideQ ρ' g q : Nat}
    (hg : g < strideG) (hq : q < strideQ) :
    unpackVisNode strideG strideQ (packVisNode strideG strideQ ρ' g q) = (ρ', g, q) := by
  have hQpos : 0 < strideQ := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  have hGpos : 0 < strideG := Nat.lt_of_le_of_lt (Nat.zero_le _) hg
  unfold unpackVisNode packVisNode
  have hmodQ : ((ρ' * strideG + g) * strideQ + q) % strideQ = q := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq]
  have hdivQ : ((ρ' * strideG + g) * strideQ + q) / strideQ = ρ' * strideG + g := by
    rw [Nat.mul_comm (ρ' * strideG + g) strideQ, Nat.mul_add_div hQpos, Nat.div_eq_of_lt hq, Nat.add_zero]
  have hdivG : (ρ' * strideG + g) / strideG = ρ' := by
    rw [Nat.mul_comm ρ' strideG, Nat.mul_add_div hGpos, Nat.div_eq_of_lt hg, Nat.add_zero]
  have hmodG : (ρ' * strideG + g) % strideG = g := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hg]
  simp only [hmodQ, hdivQ, hdivG, hmodG]

/-- Precomputed, once-per-ontology context enabling O(|g|) verification of local completion graphs
    grafted onto a certified global saturation `(st, crit)`. -/
structure LocalCertCtx where
  posSet : Std.HashSet Nat
  affSet : Std.HashSet Nat
  auto? : Option RoleAuto
  topOpt : Option Nat
  hasNonSimpleChar : Bool
  hasActiveChainAll : Bool
  toldMap : Std.HashMap Nat (Array Nat)
  conjByL : Std.HashMap Nat (Array (Nat × Nat))
  disjByArg : Std.HashMap Nat (Array Nat)
  existByRole : Std.HashMap Nat (Array (Nat × Nat))
  existByRoleFiller : Std.HashMap (Nat × Nat) (Array Nat)
  dualOf : Array (Option Nat)
  chainExistTriples : Array (Nat × Nat × Nat)
  selfByRole : Std.HashMap Nat (Array Nat)
  unsupTBox : Array (Nat × Nat)
  dataAnte : Array Nat
  tightList : Array (Array (Nat × Nat))
  stHasNom : Array Bool
  stIsolated : Array Bool
  -- Chain-universal forward-closure cache on `st` (non-empty only when `hasActiveChainAll = true`).
  stChainAlls : Array (Array (Nat × Nat))
  visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))
  visByNode : Array (Array Nat)
  visNodeStrideG : Nat := 1
  visNodeStrideQ : Nat := 1
  -- Chain-existential backward-closure cache on `st` (non-empty only when `!chainExistTriples.isEmpty`).
  reachByRole : Std.HashMap Nat (Std.HashSet Nat)
  relStates : Std.HashSet Nat
  accStatesForFiller : Std.HashMap Nat (Array Nat)
  revStepMap : Array (Std.HashMap Nat (Array Nat))
  witnessedAt : Std.HashMap (Nat × Nat) (Std.HashSet Nat)
  initToChainAntesF : Std.HashMap (Nat × Nat) (Array Nat)
  -- Nominal-collapse tables for active saturation nodes (non-empty only when `auto?.isSome`).
  stCanonArr : Array Nat
  stNomMembers : Array (Array Nat)
  -- Role-characteristic role-ID lists (for fast O(1) checks on local nodes).
  asymIds : Array Nat
  disjIds : Array (Nat × Nat)
  irrefIds : Array Nat
  refIds : Array Nat
  selfRoleIds : Array Nat
  -- Nominal override eligibility & ABox ID lists for O(1) override checks.
  stNomUsers : Std.HashMap Nat (Array Nat)
  stNoActiveInn : Array Bool
  stNomCanOverride : Array Bool
  /-- Active saturation nodes that fail `rootOkB` (they may rely on predecessor witnessing). -/
  stPredSet : Std.HashSet Nat := {}
  diffIndIds : Array (Nat × Nat)
  negObjIds : Array (Nat × Nat × Nat)

/-- Build the untrusted `LocalCertCtx` once per ontology after global saturation.
    When `baseCtx? = some bctx` (same `CoreTBox`), reuse all problem-only tables (`posSet`,
    `affSet`, `auto?`, `dualOf`, TBox maps, role-characteristic IDs) without rebuilding them. -/
def buildLocalCertCtx (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (baseCtx? : Option LocalCertCtx := none) : LocalCertCtx := Id.run do
  let t := c.table
  let n := st.rep.size
  let (posSet, affSet, auto?, topOpt, hasNonSimpleChar, toldMap, conjByL, disjByArg,
      existByRole, existByRoleFiller, chainExistTriples, dataAnte, dualOf, selfByRole,
      unsupTBox, asymIds, disjIds, irrefIds, refIds, selfRoleIds, diffIndIds, negObjIds) :=
    match baseCtx? with
    | some b =>
      (b.posSet, b.affSet, b.auto?, b.topOpt, b.hasNonSimpleChar, b.toldMap, b.conjByL,
       b.disjByArg, b.existByRole, b.existByRoleFiller, b.chainExistTriples, b.dataAnte,
       b.dualOf, b.selfByRole, b.unsupTBox, b.asymIds, b.disjIds, b.irrefIds, b.refIds,
       b.selfRoleIds, b.diffIndIds, b.negObjIds)
    | none => Id.run do
      let posSet := posSubtermSet c
      let affSet := chainRoles c ix
      let auto? : Option RoleAuto :=
        if p.chains.isEmpty then none
        else match RoleAuto.build c ix with
          | some a => if certifyRoleAuto c a then some a else none
          | none => none
      let topOpt := t.lookup .top
      let hasNonSimpleChar : Bool :=
        p.chars.irreflexive.any (fun r => (t.lookupRole (r, false)).any affSet.contains) ||
        p.chars.asymmetric.any (fun r => (t.lookupRole (r, false)).any affSet.contains) ||
        p.chars.disjoint.any (fun rs => (t.lookupRole rs.1).any affSet.contains ||
          (t.lookupRole rs.2).any affSet.contains) ||
        selfCharAffected c affSet.contains
      let toldMap := c.tbox.foldl (init := ({} : Std.HashMap Nat (Array Nat))) fun m (e : Nat × Nat) => mapPush m e.1 e.2
      let mut conjByL : Std.HashMap Nat (Array (Nat × Nat)) := {}
      let mut disjByArg : Std.HashMap Nat (Array Nat) := {}
      let mut existByRole : Std.HashMap Nat (Array (Nat × Nat)) := {}
      let mut existByRoleFiller : Std.HashMap (Nat × Nat) (Array Nat) := {}
      let mut chainExistTriples : Array (Nat × Nat × Nat) := #[]
      let mut dataAnte : Array Nat := #[]
      for k in posSet do
        if k < t.nodes.size then
          match t.nodes.getD k .top with
          | .conj l r => conjByL := mapPush conjByL l (r, k)
          | .disj l r => disjByArg := mapPush (mapPush disjByArg l k) r k
          | .some r f | .min 1 r f =>
            existByRole := mapPush existByRole r (f, k)
            existByRoleFiller := mapPush existByRoleFiller (r, f) k
            if affSet.contains r then chainExistTriples := chainExistTriples.push (k, r, f)
          | _ => pure ()
        if k < t.concepts.size && isPosDataConcept (c.concept k) then
          dataAnte := dataAnte.push k
      let mut dualOf : Array (Option Nat) := Array.mkEmpty t.concepts.size
      for k in [0:t.concepts.size] do
        dualOf := dualOf.push (t.lookup (c.concept k).dual)
      let mut selfByRole : Std.HashMap Nat (Array Nat) := {}
      for k in [0:t.nodes.size] do
        if let .atom (.self r true) := t.nodes.getD k .top then
          if let some ρ := t.lookupRole r then selfByRole := mapPush selfByRole ρ k
      let unsupTBox := c.tbox.filter fun (e : Nat × Nat) => isUnsupportedAntecedent t (t.nodes.size + 1) e.1
      let asymIds := (p.chars.asymmetric.filterMap fun r => t.lookupRole (r, false)).toArray
      let disjIds := (p.chars.disjoint.filterMap fun (r, s) => do
        return (← t.lookupRole r, ← t.lookupRole s)).toArray
      let irrefIds := (p.chars.irreflexive.filterMap fun r => t.lookupRole (r, false)).toArray
      let refIds := (p.chars.reflexive.filterMap fun r => t.lookupRole (r, false)).toArray
      let mut selfRoleIds : Array Nat := #[]
      for k in [0:t.concepts.size] do
        if let .self r _ := c.concept k then
          if let some ρ := t.lookupRole r then
            if !selfRoleIds.contains ρ then selfRoleIds := selfRoleIds.push ρ
      let diffIndIds := (p.diffInds.filterMap fun (a, b) => do
        return (← t.lookup (.nom a true), ← t.lookup (.nom b true))).toArray
      let negObjIds := (p.negObjAssertions.filterMap fun (r, a, b) => do
        return (← t.lookupRole (r, false), ← t.lookup (.nom a true), ← t.lookup (.nom b true))).toArray
      return (posSet, affSet, auto?, topOpt, hasNonSimpleChar, toldMap, conjByL, disjByArg,
        existByRole, existByRoleFiller, chainExistTriples, dataAnte, dualOf, selfByRole,
        unsupTBox, asymIds, disjIds, irrefIds, refIds, selfRoleIds, diffIndIds, negObjIds)
  let mut tightList : Array (Array (Nat × Nat)) := Array.replicate n #[]
  let mut stHasNom : Array Bool := Array.replicate n false
  let mut stIsolated : Array Bool := Array.replicate n false
  let mut stChainAlls : Array (Array (Nat × Nat)) := Array.replicate n #[]
  let mut rootsByPair : Std.HashMap (Nat × Nat) (Array Nat) := {}
  let mut hasActiveChainAll := false
  let mut stNomUsers : Std.HashMap Nat (Array Nat) := {}
  let mut stNomUsersSet : Std.HashMap Nat (Std.HashSet Nat) := {}
  let mut stNoActiveInn : Array Bool := Array.replicate n false
  let mut stPredSet : Std.HashSet Nat := {}
  let mut hasActive := false
  for v in [0:n] do
    if !isActiveB st crit v then continue
    hasActive := true
    let ll := st.labelList.getD v #[]
    if hasPosNomList c ll then stHasNom := stHasNom.set! v true
    let iso := (st.out.getD v #[]).isEmpty && (st.inn.getD v #[]).isEmpty && (st.loops.getD v {}).isEmpty
    if iso then stIsolated := stIsolated.set! v true
    if (st.inn.getD v #[]).all (fun p => p.2 == v || !isActiveB st crit p.2) then
      stNoActiveInn := stNoActiveInn.set! v true
    if !rootOkB c ix st crit v then stPredSet := stPredSet.insert v
    let mut ts : Array (Nat × Nat) := #[]
    let mut cas : Array (Nat × Nat) := #[]
    for j in ll do
      match t.nodes.getD j .top with
      | .max m s d =>
        if mergeCandidates c ix st v s d == m then ts := ts.push (s, d)
      | .all ρ' g =>
        if affSet.contains ρ' then
          hasActiveChainAll := true
          cas := cas.push (ρ', g)
          if !iso then
            rootsByPair := rootsByPair.alter (ρ', g) fun o => some ((o.getD #[]).push v)
      | .atom (.nom _ true) =>
        if let some r := st.nodeOf[j]? then
          if r != v then
            let seen := stNomUsersSet.getD r {}
            if !seen.contains v then
              stNomUsersSet := stNomUsersSet.insert r (seen.insert v)
              stNomUsers := stNomUsers.alter r fun o => some ((o.getD #[]).push v)
      | _ => pure ()
    if !ts.isEmpty then tightList := tightList.set! v ts
    if !cas.isEmpty then stChainAlls := stChainAlls.set! v cas
  let mut stNomCanOverride : Array Bool := Array.replicate n false
  for v in [0:n] do
    if isActiveB st crit v && stHasNom.getD v false then
      -- Check via bounded backward BFS along `stNomUsers` and active `st.inn` that the
      -- override closure of `v` is small (non-nominals are deactivated, nominals are cloned).
      let mut vis : Std.HashSet Nat := ({} : Std.HashSet Nat).insert v
      let mut q : Array Nat := #[v]
      let mut h : Nat := 0
      let mut ok := true
      while h < q.size && ok do
        let cur := q[h]!
        h := h + 1
        if vis.size > 512 then
          ok := false
          break
        for u in stNomUsers.getD cur #[] do
          if !vis.contains u then
            if !isActiveB st crit u then
              ok := false; break
            vis := vis.insert u
            q := q.push u
        if !ok then break
        for (_, p) in st.inn.getD cur #[] do
          if p != cur && isActiveB st crit p && !vis.contains p then
            vis := vis.insert p
            q := q.push p
      if ok then
        stNomCanOverride := stNomCanOverride.set! v true
  -- Also collect chain-affected `.all ρ' g'` from critical non-clashed nodes that directly border
  -- an active node, so graft edges from local nodes to active `.satNode`s find safe `(v, q')` in
  -- `ctx.visByPair` without running full-graph BFSes over disconnected critical subgraphs.
  let mut critRootsByPair : Std.HashMap (Nat × Nat) (Array Nat) := {}
  if hasActive && auto?.isSome then
    for v in [0:n] do
      if isActiveB st crit v || st.clashed.getD v false then continue
      let touchesActive :=
        (st.out.getD v #[]).any (fun e => isActiveB st crit e.target) ||
        (st.inn.getD v #[]).any (fun p => isActiveB st crit p.2)
      if !touchesActive then continue
      for j in st.labelList.getD v #[] do
        if let .all ρ' g := t.nodes.getD j .top then
          if affSet.contains ρ' then
            hasActiveChainAll := true
            critRootsByPair := critRootsByPair.alter (ρ', g) fun o => some ((o.getD #[]).push v)
  -- Nominal-collapse table for active saturation nodes (only needed when `auto?.isSome`).
  let (stCanonArr, stNomMembers) : Array Nat × Array (Array Nat) := Id.run do
    if auto?.isNone then return (#[], #[])
    let mut cArr : Array Nat := Array.range n
    let mut mems : Array (Array Nat) := Array.replicate n #[]
    for v in [0:n] do
      if !isActiveB st crit v then continue
      let r := canonNom c st crit v
      cArr := cArr.set! v r
      mems := mems.modify r (·.push v)
    return (cArr, mems)
  let stCanonOf (u : Nat) : Nat := stCanonArr.getD u u
  -- Forward BFS for active chain universals on `st` (only when `hasActive`, `hasActiveChainAll`, and `auto? = some auto`).
  let mut visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := {}
  let mut visByNode : Array (Array Nat) := Array.replicate n #[]
  let visNodeStrideG : Nat := max 1 t.nodes.size
  let visNodeStrideQ : Nat := match auto? with | some auto => max 1 auto.numStates | none => 1
  if hasActive && hasActiveChainAll then
    if let some auto := auto? then
      let mut allPairsSet : Std.HashSet (Nat × Nat) := {}
      let mut allPairsArr : Array (Nat × Nat) := #[]
      for (pg, _) in rootsByPair do
        if !allPairsSet.contains pg then
          allPairsSet := allPairsSet.insert pg; allPairsArr := allPairsArr.push pg
      for (pg, _) in critRootsByPair do
        if !allPairsSet.contains pg then
          allPairsSet := allPairsSet.insert pg; allPairsArr := allPairsArr.push pg
      -- Precompute canonical active adjacency once across all `(ρ', g)` pairs.
      let activeAdj : Array (Array (Nat × Nat)) := Id.run do
        let mut adj : Array (Array (Nat × Nat)) := Array.replicate n #[]
        for u in [0:n] do
          if !isActiveB st crit u || stCanonOf u != u then continue
          let mut es : Array (Nat × Nat) := #[]
          for e in st.out.getD u #[] do
            if isActiveB st crit e.target then
              es := es.push (e.role, stCanonOf e.target)
          for w in stNomMembers.getD u #[] do
            for (ρ_in, u') in st.inn.getD w #[] do
              if isActiveB st crit u' then
                es := es.push (ix.inverse.getD ρ_in ρ_in, stCanonOf u')
          for a in st.loops.getD u {} do
            es := es.push (a, u)
          if !es.isEmpty then adj := adj.set! u es
        return adj
      let critAdj : Array (Array (Nat × Nat)) := Id.run do
        let mut adj : Array (Array (Nat × Nat)) := Array.replicate n #[]
        for v in [0:n] do
          if isActiveB st crit v || st.clashed.getD v false then continue
          let mut es : Array (Nat × Nat) := #[]
          for e in st.out.getD v #[] do
            if isActiveB st crit e.target then
              es := es.push (e.role, stCanonOf e.target)
          for (ρ_in, u') in st.inn.getD v #[] do
            if isActiveB st crit u' then
              es := es.push (ix.inverse.getD ρ_in ρ_in, stCanonOf u')
          if !es.isEmpty then adj := adj.set! v es
        return adj
      -- Active canonical nominal nodes referenced by a TBox concept (`.some`/`.min`/`.all`/`.max`/`.conj`/`.disj`),
      -- i.e. nominals a local model can actually graft onto along a chain-affected role.
      let activeTBoxCanonNoms : Array Nat := Id.run do
        let mut nomIds : Std.HashSet Nat := {}
        let addIfNom (s : Std.HashSet Nat) (x : Nat) : Std.HashSet Nat :=
          match t.nodes.getD x .top with
          | .atom (.nom _ true) => s.insert x
          | _ => s
        for k in [0:t.nodes.size] do
          match t.nodes.getD k .top with
          | .some _ f | .min _ _ f | .all _ f | .max _ _ f => nomIds := addIfNom nomIds f
          | .conj l r | .disj l r => nomIds := addIfNom (addIfNom nomIds l) r
          | _ => pure ()
        if nomIds.isEmpty then return #[]
        let mut seen : Std.HashSet Nat := {}
        let mut out : Array Nat := #[]
        for j in nomIds do
          if let some v := st.nodeOf[j]? then
            if isActiveB st crit v then
              let cv := stCanonOf v
              if !seen.contains cv && isActiveB st crit cv then
                seen := seen.insert cv
                out := out.push cv
        return out
      let stride := max 1 auto.numStates
      let stepTargetsByQ0 : Std.HashMap Nat (Array Nat) := Id.run do
        if activeTBoxCanonNoms.isEmpty then return {}
        let mut m : Std.HashMap Nat (Array Nat) := {}
        for (ρ', _) in allPairsArr do
          let q0 := auto.init.getD ρ' 0
          if m.contains q0 then continue
          let mut stTgt : Array Nat := #[]
          let mut qSeen : Std.HashSet Nat := {}
          let mut qTodo : Array Nat := #[]
          for (_, q') in auto.stepList.getD q0 #[] do
            if !qSeen.contains q' then
              qSeen := qSeen.insert q'; qTodo := qTodo.push q'; stTgt := stTgt.push q'
          let mut qH := 0
          while qH < qTodo.size do
            let qc := qTodo[qH]!; qH := qH + 1
            for (_, q') in auto.stepList.getD qc #[] do
              if !qSeen.contains q' then
                qSeen := qSeen.insert q'; qTodo := qTodo.push q'; stTgt := stTgt.push q'
          m := m.insert q0 stTgt
        return m
      let computePairVis := fun (pg : Nat × Nat) => Id.run do
        let (ρ', g) := pg
        let q0 := auto.init.getD ρ' 0
        let step0 := auto.step.getD q0 {}
        if step0.isEmpty then return (none : Option (Std.HashSet (Nat × Nat)))
        let mut bfsVis : Std.HashSet Nat := {}
        let mut queue : Array Nat := #[]
        for v in rootsByPair.getD pg #[] do
          let cv := stCanonOf v
          for (a, cu') in activeAdj.getD cv #[] do
            if let some q' := step0[a]? then
              let pk := cu' * stride + q'
              if !bfsVis.contains pk then
                bfsVis := bfsVis.insert pk; queue := queue.push pk
        for v in critRootsByPair.getD pg #[] do
          for (a, cu') in critAdj.getD v #[] do
            if let some q' := step0[a]? then
              let pk := cu' * stride + q'
              if !bfsVis.contains pk then
                bfsVis := bfsVis.insert pk; queue := queue.push pk
        if !activeTBoxCanonNoms.isEmpty then
          let stepTargets := stepTargetsByQ0.getD q0 #[]
          for v in activeTBoxCanonNoms do
            for q' in stepTargets do
              if !auto.nullable.getD q' false || (st.labels.getD v {}).contains g then
                let pk := v * stride + q'
                if !bfsVis.contains pk then
                  bfsVis := bfsVis.insert pk; queue := queue.push pk
        if queue.isEmpty then return none
        let mut head := 0
        while head < queue.size do
          let pk := queue[head]!
          head := head + 1
          let u := pk / stride
          let q := pk % stride
          let stepQ := auto.step.getD q {}
          if stepQ.isEmpty then continue
          for (a, cu') in activeAdj.getD u #[] do
            if let some q' := stepQ[a]? then
              let pk' := cu' * stride + q'
              if !bfsVis.contains pk' then
                bfsVis := bfsVis.insert pk'; queue := queue.push pk'
        -- Backward-prune unsafe states (missing nullable `g` or stepping outside `bfsVis`).
        let mut revEdges : Std.HashMap Nat (Array Nat) := {}
        let mut bad : Std.HashSet Nat := {}
        let mut badQ : Array Nat := #[]
        for pk in queue do
          let u := pk / stride
          let q := pk % stride
          let mut ok := !auto.nullable.getD q false || (st.labels.getD u {}).contains g
          let stepQ := auto.step.getD q {}
          if ok && !stepQ.isEmpty then
            for (a, cu') in activeAdj.getD u #[] do
              if let some q' := stepQ[a]? then
                let pk' := cu' * stride + q'
                if bfsVis.contains pk' then
                  revEdges := revEdges.alter pk' fun o => some ((o.getD #[]).push pk)
                else ok := false
          if !ok && !bad.contains pk then
            bad := bad.insert pk; badQ := badQ.push pk
        let mut bh := 0
        while bh < badQ.size do
          let pk := badQ[bh]!
          bh := bh + 1
          for prev in revEdges.getD pk #[] do
            if !bad.contains prev then
              bad := bad.insert prev; badQ := badQ.push prev
        let mut vis : Std.HashSet (Nat × Nat) := {}
        for pk in queue do
          if !bad.contains pk then
            vis := vis.insert (pk / stride, pk % stride)
        return if vis.isEmpty then none else some vis
      let runSlice := fun (lo hi : Nat) => Id.run do
        let mut res : Array ((Nat × Nat) × Std.HashSet (Nat × Nat)) := #[]
        for i in [lo:hi] do
          let pg := allPairsArr[i]!
          if let some vis := computePairVis pg then
            res := res.push (pg, vis)
        return res
      let results : Array ((Nat × Nat) × Std.HashSet (Nat × Nat)) :=
        if allPairsArr.size < 64 then runSlice 0 allPairsArr.size
        else Id.run do
          let chunks := 8
          let sz := (allPairsArr.size + chunks - 1) / chunks
          let mut tasks : Array (Task (Array ((Nat × Nat) × Std.HashSet (Nat × Nat)))) := #[]
          for k in [0:chunks] do
            let lo := k * sz
            let hi := min allPairsArr.size (lo + sz)
            if lo < hi then
              tasks := tasks.push (Task.spawn fun _ => runSlice lo hi)
          let mut merged : Array ((Nat × Nat) × Std.HashSet (Nat × Nat)) := #[]
          for tk in tasks do
            for item in tk.get do
              merged := merged.push item
          return merged
      for (pg, vis) in results do
        let (ρ', g) := pg
        visByPair := visByPair.insert pg vis
        for (u, q) in vis do
          if u < n then
            visByNode := visByNode.modify u (·.push (packVisNode visNodeStrideG visNodeStrideQ ρ' g q))
      -- Sort large `stChainAlls` and `visByNode` slots in parallel so `certLocalCertCtx` can use
      -- zero-allocation binary search (`checkArrMemSorted`) instead of building 20M-entry HashSets.
      let sortArr2 (arr : Array (Nat × Nat)) : Array (Nat × Nat) :=
        if arr.size ≤ 16 then arr
        else arr.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
      let sortArrNat (arr : Array Nat) : Array Nat :=
        if arr.size ≤ 16 then arr
        else arr.qsort (· < ·)
      let parSortArr {α : Type} (f : Array α → Array α) (arrs : Array (Array α)) : Array (Array α) :=
        if arrs.size < 2048 then arrs.map f
        else Id.run do
          let chunks := 8
          let sz := (arrs.size + chunks - 1) / chunks
          let mut tasks : Array (Task (Array (Array α))) := #[]
          for k in [0:chunks] do
            let lo := k * sz
            let hi := min arrs.size (lo + sz)
            if lo < hi then
              tasks := tasks.push (Task.spawn fun _ => (arrs.extract lo hi).map f)
          let mut out : Array (Array α) := Array.mkEmpty arrs.size
          for tk in tasks do
            for x in tk.get do out := out.push x
          return out
      stChainAlls := parSortArr sortArr2 stChainAlls
      visByNode := parSortArr sortArrNat visByNode
  -- Backward BFS for chain-affected antecedent existentials on `st` over exact nominal-collapsed steps.
  let mut reachByRole : Std.HashMap Nat (Std.HashSet Nat) := {}
  let mut relStates : Std.HashSet Nat := {}
  let mut accStatesForFiller : Std.HashMap Nat (Array Nat) := {}
  let mut revStepMap : Array (Std.HashMap Nat (Array Nat)) := #[]
  let mut witnessedAt : Std.HashMap (Nat × Nat) (Std.HashSet Nat) := {}
  let mut initToChainAntesF : Std.HashMap (Nat × Nat) (Array Nat) := {}
  if !chainExistTriples.isEmpty then
    if let some auto := auto? then
      for (k, r, f) in chainExistTriples do
        let q0 := auto.init.getD r 0
        initToChainAntesF := initToChainAntesF.alter (q0, f) fun o => some ((o.getD #[]).push k)
        let rset ← match reachByRole[r]? with
          | some s => pure s
          | none =>
            let reach := autoReachableStates auto q0
            let mut s : Std.HashSet Nat := {}
            for q in reach do
              s := s.insert q; relStates := relStates.insert q
            reachByRole := reachByRole.insert r s
            pure s
        for q in rset do
          if auto.nullable.getD q false then
            accStatesForFiller := accStatesForFiller.alter f fun o =>
              let arr := o.getD #[]
              some (if arr.contains q then arr else arr.push q)
      revStepMap := buildAutoRevStepMap auto
      let mut witQ : Array (Nat × Nat × Nat) := #[]
      for u in [0:n] do
        if !isActiveB st crit u || stCanonOf u != u then continue
        for f in st.labelList.getD u #[] do
          for q in accStatesForFiller.getD f #[] do
            if !(witnessedAt.getD (u, q) {}).contains f then
              witnessedAt := witnessedAt.alter (u, q) fun o => some ((o.getD {}).insert f)
              witQ := witQ.push (u, q, f)
      let mut wh := 0
      while wh < witQ.size do
        let (u', q', f) := witQ[wh]!
        wh := wh + 1
        let rmap := revStepMap.getD q' {}
        if rmap.isEmpty then continue
        for w in stNomMembers.getD u' #[] do
          for (a, u) in st.inn.getD w #[] do
            if isActiveB st crit u && stCanonOf u == u then
              for q in rmap.getD a #[] do
                if !(witnessedAt.getD (u, q) {}).contains f then
                  witnessedAt := witnessedAt.alter (u, q) fun o => some ((o.getD {}).insert f)
                  witQ := witQ.push (u, q, f)
        for e in st.out.getD u' #[] do
          if isActiveB st crit e.target then
            let cu := stCanonOf e.target
            let a := ix.inverse.getD e.role e.role
            for q in rmap.getD a #[] do
              if !(witnessedAt.getD (cu, q) {}).contains f then
                witnessedAt := witnessedAt.alter (cu, q) fun o => some ((o.getD {}).insert f)
                witQ := witQ.push (cu, q, f)
        for a in st.loops.getD u' {} do
          for q in rmap.getD a #[] do
            if !(witnessedAt.getD (u', q) {}).contains f then
              witnessedAt := witnessedAt.alter (u', q) fun o => some ((o.getD {}).insert f)
              witQ := witQ.push (u', q, f)
  return {
    posSet, affSet, auto?, topOpt, hasNonSimpleChar, hasActiveChainAll,
    toldMap, conjByL, disjByArg, existByRole, existByRoleFiller, dualOf, chainExistTriples, selfByRole,
    unsupTBox, dataAnte, tightList, stHasNom, stIsolated,
    stChainAlls, visByPair, visByNode, visNodeStrideG, visNodeStrideQ,
    reachByRole, relStates, accStatesForFiller, revStepMap,
    witnessedAt, initToChainAntesF, stCanonArr, stNomMembers,
    asymIds, disjIds, irrefIds, refIds, selfRoleIds,
    stNomUsers, stNoActiveInn, stNomCanOverride, stPredSet, diffIndIds, negObjIds
  }

/-- Helper: check predicate over all `CanonGraphStep`s in `st` from canonical node `u`. -/
@[inline] def allStCanonGraphSteps (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (ctx : LocalCertCtx) (u : Nat) (f : Nat → Nat → Bool) : Bool :=
  allHashSet (st.loops.getD u {}) (fun a => f a u) &&
  (st.out.getD u #[]).all (fun e => !isActiveB st crit e.target || f e.role (ctx.stCanonArr.getD e.target e.target)) &&
  (ctx.stNomMembers.getD u #[]).all (fun w =>
    (st.inn.getD w #[]).all (fun p => f (ix.inverse.getD p.1 p.1) p.2))

theorem allStCanonGraphSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {ctx : LocalCertCtx} {u : Nat} {f : Nat → Nat → Bool}
    (hcan : ∀ v, ActiveNode st crit v → ctx.stCanonArr.getD v v = canonNom c st crit v)
    (hmem : ∀ v, ActiveNode st crit v → v ∈ (ctx.stNomMembers.getD (canonNom c st crit v) #[]).toList)
    (h : allStCanonGraphSteps c.index st crit ctx u f = true)
    {a u' : Nat} (hstep : CanonGraphStep c st crit u a u') :
    f a u' = true := by
  unfold allStCanonGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hloop, hout⟩, hinn⟩
  rcases hstep with ⟨rfl, hlo⟩ | ⟨e, he, htAct, rfl, rfl⟩ | ⟨w, ρ_in, hwAct, hwCan, hin, rfl⟩
  · exact allHashSet_sound hloop a hlo
  · have h1 := array_all_sound hout e he
    rw [isActiveB_iff.mpr htAct, Bool.not_true, Bool.false_or, hcan e.target htAct] at h1
    exact h1
  · have hwMem : w ∈ (ctx.stNomMembers.getD u #[]).toList := hwCan ▸ hmem w hwAct
    exact array_all_sound (array_all_sound hinn w hwMem) (ρ_in, u') hin

/-- Helper: check predicate over all `CanonRevGraphStep`s in `st` from canonical node `u'`. -/
@[inline] private def allStCanonRevGraphSteps (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (ctx : LocalCertCtx) (u' : Nat) (f : Nat → Nat → Bool) : Bool :=
  allHashSet (st.loops.getD u' {}) (fun a => f a u') &&
  (ctx.stNomMembers.getD u' #[]).all (fun w =>
    (st.inn.getD w #[]).all (fun p => f p.1 p.2)) &&
  (st.out.getD u' #[]).all (fun e =>
    !isActiveB st crit e.target || f (ix.inverse.getD e.role e.role) (ctx.stCanonArr.getD e.target e.target))

theorem allStCanonRevGraphSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {ctx : LocalCertCtx} {u' : Nat} {f : Nat → Nat → Bool}
    (hcan : ∀ v, ActiveNode st crit v → ctx.stCanonArr.getD v v = canonNom c st crit v)
    (hmem : ∀ v, ActiveNode st crit v → v ∈ (ctx.stNomMembers.getD (canonNom c st crit v) #[]).toList)
    (h : allStCanonRevGraphSteps c.index st crit ctx u' f = true)
    {a u : Nat} (hstep : CanonRevGraphStep c st crit u' a u) :
    f a u = true := by
  unfold allStCanonRevGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hloop, hinn⟩, hout⟩
  rcases hstep with ⟨rfl, hlo⟩ | ⟨w, hwAct, hwCan, hin⟩ | ⟨e, he, htAct, rfl, rfl⟩
  · exact allHashSet_sound hloop a hlo
  · have hwMem : w ∈ (ctx.stNomMembers.getD u' #[]).toList := hwCan ▸ hmem w hwAct
    exact array_all_sound (array_all_sound hinn w hwMem) (a, u) hin
  · have h1 := array_all_sound hout e he
    rw [isActiveB_iff.mpr htAct, Bool.not_true, Bool.false_or, hcan e.target htAct] at h1
    exact h1

/-- Zero-allocation binary search membership check for sorted `Array α` (used in `certLocalCertCtx`
    for `ctx.stChainAlls` and `ctx.visByNode`, avoiding multi-GB HashSet allocations). Soundness
    does not depend on the array being sorted: it only returns `true` upon an exact `v == x` match. -/
private def binSearchGo {α : Type} [BEq α] (lt : α → α → Bool) (arr : Array α) (x : α) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if lo ≥ hi then false
    else
      let mid := lo + (hi - lo) / 2
      match arr[mid]? with
      | none => false
      | some v =>
        if v == x then true
        else if lt v x then binSearchGo lt arr x fuel (mid + 1) hi
        else binSearchGo lt arr x fuel lo mid

private theorem binSearchGo_sound {α : Type} [BEq α] [LawfulBEq α] {lt : α → α → Bool}
    {arr : Array α} {x : α} {fuel lo hi : Nat}
    (h : binSearchGo lt arr x fuel lo hi = true) : x ∈ arr.toList := by
  induction fuel generalizing lo hi with
  | zero => cases h
  | succ fuel ih =>
    unfold binSearchGo at h
    split at h
    · cases h
    · dsimp only at h
      cases hget : arr[lo + (hi - lo) / 2]? with
      | none => rw [hget] at h; cases h
      | some v =>
        rw [hget] at h; dsimp only at h
        by_cases heq : (v == x) = true
        · have hveq := beq_iff_eq.mp heq; subst hveq
          exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget)
        · rw [ite_eq_right heq] at h
          by_cases hlt : lt v x = true
          · rw [ite_eq_left hlt] at h; exact ih h
          · rw [ite_eq_right hlt] at h; exact ih h

@[inline] def checkArrMemSorted {α : Type} [BEq α] (lt : α → α → Bool)
    (arrs : Array (Array α)) (u : Nat) (x : α) : Bool :=
  let arr := arrs.getD u #[]
  if arr.size ≤ 16 then arr.contains x
  else binSearchGo lt arr x 32 0 arr.size

theorem checkArrMemSorted_sound {α : Type} [BEq α] [LawfulBEq α] {lt : α → α → Bool}
    {arrs : Array (Array α)} {u : Nat} {x : α}
    (h : checkArrMemSorted lt arrs u x = true) :
    x ∈ (arrs.getD u #[]).toList := by
  unfold checkArrMemSorted at h
  dsimp only at h
  by_cases hsz : (arrs.getD u #[]).size ≤ 16
  · rw [ite_eq_left hsz] at h
    exact mem_of_contains_array h
  · rw [ite_eq_right hsz] at h
    exact binSearchGo_sound h

@[inline] def ltPair2 (a b : Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- One-time executable certificate verifying that `ctx` accurately reflects `(c, st, crit)`
    and that `(st, crit)` is `SatClosed` (reusing `ctx`'s precomputed `posSet`, `affSet`, `auto?`,
    nominal-collapse table, and chain-all visibility map without rebuilding them). -/
def certLocalCertCtx (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (ctx : LocalCertCtx) : Bool :=
  let t := c.table
  let n := st.rep.size
  let large := decide (n ≥ 512)
  let nomTbl : NomCanonTable := { canonArr := ctx.stCanonArr, members := ctx.stNomMembers }
  parAnd2 large (fun _ => certifySatClosedWithVisD c st crit ctx.posSet ctx.affSet ctx.auto? nomTbl ctx.visByPair ctx.dualOf) fun _ =>
    let checkMeta : Unit → Bool := fun _ =>
      let posOk := checkPosSetClosed c ctx.posSet
      let affOk := checkAffSetClosed c ix ctx.affSet
      let autoOk := match ctx.auto? with
        | none => true
        | some auto => certifyRoleAuto c auto
      let topOk :=
        ctx.topOpt == t.lookup .top &&
        ctx.dualOf.size == t.concepts.size &&
        parAllRange4 t.concepts.size fun k => ctx.dualOf.getD k none == t.lookup (c.concept k).dual
      let nonSimpleOk := ctx.hasNonSimpleChar ||
        (p.chars.irreflexive.all (fun r => match t.lookupRole (r, false) with | some ρ => !ctx.affSet.contains ρ | none => false) &&
         p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with | some ρ => !ctx.affSet.contains ρ | none => false) &&
         p.chars.disjoint.all (fun rs =>
           (match t.lookupRole rs.1 with | some ρ => !ctx.affSet.contains ρ | none => false) &&
           (match t.lookupRole rs.2 with | some ρ => !ctx.affSet.contains ρ | none => false)) &&
         !selfCharAffected c ctx.affSet.contains)
      let toldOk := c.tbox.all fun e => (ctx.toldMap.getD e.1 #[]).contains e.2
      let chExistSet := arrayContainsSet ctx.chainExistTriples
      let dataAnteSet := arrayContainsSet ctx.dataAnte
      let existByRoleSet : Array (Std.HashSet (Nat × Nat)) :=
        Array.ofFn (n := t.roles.size) fun r => arrayContainsSet (ctx.existByRole.getD r.1 #[])
      let posMapsOk := parAllHashSet ctx.posSet fun k =>
        (if k < t.nodes.size then
          match t.nodes.getD k .top with
          | .conj l r => (ctx.conjByL.getD l #[]).contains (r, k)
          | .disj l r => (ctx.disjByArg.getD l #[]).contains k && (ctx.disjByArg.getD r #[]).contains k
          | .some r f | .min 1 r f =>
            (existByRoleSet.getD r {}).contains (f, k) &&
            (ctx.existByRoleFiller.getD (r, f) #[]).contains k &&
            (!ctx.affSet.contains r || chExistSet.contains (k, r, f))
          | _ => true
        else true) &&
        (!(decide (k < t.concepts.size) && isPosDataConcept (c.concept k)) || dataAnteSet.contains k)
      let selfMapOk := allRange t.nodes.size fun k =>
        match t.nodes.getD k .top with
        | .atom (.self r true) =>
          match t.lookupRole r with | some ρ => (ctx.selfByRole.getD ρ #[]).contains k | none => true
        | _ => true
      let unsupSet := arrayContainsSet ctx.unsupTBox
      let unsupOk := c.tbox.all fun e =>
        !isUnsupportedAntecedent t (t.nodes.size + 1) e.1 || unsupSet.contains e
      let diffSet := arrayContainsSet ctx.diffIndIds
      let charsOk :=
        p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with | some ρ => ctx.asymIds.contains ρ | none => true) &&
        p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
          | some a, some b => ctx.disjIds.contains (a, b) | _, _ => true) &&
        p.chars.irreflexive.all (fun r => match t.lookupRole (r, false) with | some ρ => ctx.irrefIds.contains ρ | none => true) &&
        p.chars.reflexive.all (fun r => match t.lookupRole (r, false) with | some ρ => ctx.refIds.contains ρ | none => true) &&
        allRange t.concepts.size (fun k => match c.concept k with
          | .self r _ => match t.lookupRole r with | some ρ => ctx.selfRoleIds.contains ρ | none => true
          | _ => true) &&
        p.diffInds.all (fun ab => match t.lookup (.nom ab.1 true), t.lookup (.nom ab.2 true) with
          | some ja, some jb => diffSet.contains (ja, jb) | _, _ => true) &&
        p.negObjAssertions.all (fun rab =>
          match t.lookupRole (rab.1, false), t.lookup (.nom rab.2.1 true), t.lookup (.nom rab.2.2 true) with
          | some ρ, some ja, some jb => ctx.negObjIds.contains (ρ, ja, jb) | _, _, _ => true)
      posOk && affOk && autoOk && topOk && nonSimpleOk && toldOk && posMapsOk && selfMapOk && unsupOk && charsOk
    let checkNodesAndChains : Unit → Bool := fun _ =>
      -- Nominal-collapse table verification (when `ctx.auto?.isSome`).
      let stNomCanonOk := match ctx.auto? with
        | none => true
        | some _ => checkNomCanonTable c st crit nomTbl
      let stNodesOkFn : Unit → Bool := fun _ =>
        let stNomUsersBig : Std.HashMap Nat (Std.HashSet Nat) :=
          ctx.stNomUsers.fold (init := {}) fun m r us =>
            if us.size > 16 then m.insert r (arrayContainsSet us) else m
        parAllRange4 n fun v =>
          if !isActiveB st crit v then true
          else
            let ll := st.labelList.getD v #[]
            let nomSync := ctx.stHasNom.getD v false == hasPosNomList c ll
            let isoSync := !ctx.stIsolated.getD v false ||
              ((st.out.getD v #[]).isEmpty && (st.inn.getD v #[]).isEmpty && (st.loops.getD v {}).isEmpty)
            let innSync := (st.inn.getD v #[]).all fun p =>
              decide (p.2 < n) &&
              let lu := st.labels.getD p.2 {}
              let luAct := isActiveB st crit p.2
              let luLL := st.labelList.getD p.2 #[]
              (ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).all fun r =>
                ctx.affSet.contains r ||
                let exR := ctx.existByRole.getD r #[]
                if exR.isEmpty then true
                else if luAct && luLL.size < exR.size then
                  luLL.all fun f => (ctx.existByRoleFiller.getD (r, f) #[]).all (st.labels.getD v {}).contains
                else
                  exR.all fun fk => !lu.contains fk.1 || (st.labels.getD v {}).contains fk.2
            let ovSync :=
              (ll.all fun j => match t.nodes.getD j .top with
                | .atom (.nom _ true) =>
                  match st.nodeOf[j]? with
                  | some r => r == v || (match stNomUsersBig[r]? with
                      | some rs => rs.contains v
                      | none => (ctx.stNomUsers.getD r #[]).contains v)
                  | none => true
                | _ => true) &&
              (!ctx.stNoActiveInn.getD v false ||
                (st.inn.getD v #[]).all fun p => p.2 == v || !isActiveB st crit p.2)
            let labelsSync := ll.all fun j =>
              match t.nodes.getD j .top with
              | .max m s d =>
                mergeCandidates c ix st v s d != m || (ctx.tightList.getD v #[]).contains (s, d)
              | .all ρ' g =>
                if !ctx.affSet.contains ρ' then true
                else
                  ctx.hasActiveChainAll &&
                  match ctx.auto? with
                  | none => false
                  | some auto =>
                    let cv := ctx.stCanonArr.getD v v
                    let q0 := auto.init.getD ρ' 0
                    let vis := ctx.visByPair.getD (ρ', g) {}
                    checkArrMemSorted ltPair2 ctx.stChainAlls cv (ρ', g) &&
                    (!auto.nullable.getD q0 false || (st.labels.getD cv {}).contains g) &&
                    ((ctx.stIsolated.getD v false && !ctx.stHasNom.getD v false) ||
                     allStCanonGraphSteps ix st crit ctx cv fun a u' =>
                       !(isActiveB st crit u' && ctx.stCanonArr.getD u' u' == u') ||
                       match (auto.step.getD q0 {})[a]? with
                       | some q' => vis.contains (u', q')
                       | none => true)
              | _ => true
            let predSync := rootOkB c ix st crit v || ctx.stPredSet.contains v
            predSync && nomSync && isoSync && innSync && ovSync && labelsSync
      -- Forward-closure verification of `ctx.visByPair` (when `hasActiveChainAll = true`).
      let visOk :=
        if !ctx.hasActiveChainAll then allHashMap ctx.visByPair fun _ _ => false
        else match ctx.auto? with
        | none => false
        | some auto =>
          parAllHashMap ctx.visByPair fun pg vis =>
            let g := pg.2
            allHashSet vis fun uq =>
              let (u, q) := uq
              isActiveB st crit u &&
              ctx.stCanonArr.getD u u == u &&
              decide (pg.2 < ctx.visNodeStrideG) &&
              decide (q < ctx.visNodeStrideQ) &&
              checkArrMemSorted (· < ·) ctx.visByNode u (packVisNode ctx.visNodeStrideG ctx.visNodeStrideQ pg.1 pg.2 q) &&
              (!auto.nullable.getD q false || (st.labels.getD u {}).contains g) &&
              allStCanonGraphSteps ix st crit ctx u fun a u' =>
                !(isActiveB st crit u' && ctx.stCanonArr.getD u' u' == u') ||
                match (auto.step.getD q {})[a]? with
                | some q' => vis.contains (u', q')
                | none => true
      -- Backward-closure verification of `ctx.witnessedAt` (when `!chainExistTriples.isEmpty`).
      let ceOk :=
        if ctx.chainExistTriples.isEmpty then true
        else match ctx.auto? with
        | none => false
        | some auto =>
          let reachOk := ctx.chainExistTriples.all fun krf =>
            let r := krf.2.1
            let q0 := auto.init.getD r 0
            let rset := ctx.reachByRole.getD r {}
            rset.contains q0 &&
            allHashSet rset fun q =>
              ctx.relStates.contains q &&
              (auto.stepList.getD q #[]).all fun aq => rset.contains aq.2
          let accMapOk := ctx.chainExistTriples.all fun krf =>
            allHashSet (ctx.reachByRole.getD krf.2.1 {}) fun q =>
              !auto.nullable.getD q false || (ctx.accStatesForFiller.getD krf.2.2 #[]).contains q
          let initMapOk := ctx.chainExistTriples.all fun krf =>
            let q0 := auto.init.getD krf.2.1 0
            (ctx.initToChainAntesF.getD (q0, krf.2.2) #[]).contains krf.1
          let revStepOk := allRange auto.numStates fun q =>
            (auto.stepList.getD q #[]).all fun aq =>
              ((ctx.revStepMap.getD aq.2 {}).getD aq.1 #[]).contains q
          let witBaseOk := parAllRange4 n fun u =>
            if !isActiveB st crit u || ctx.stCanonArr.getD u u != u then true
            else
              (st.labelList.getD u #[]).all fun f =>
                (ctx.accStatesForFiller.getD f #[]).all fun q =>
                  (ctx.witnessedAt.getD (u, q) {}).contains f
          let witStepOk := parAllHashMap ctx.witnessedAt fun uq fs =>
            allStCanonRevGraphSteps ix st crit ctx uq.1 fun a u =>
              !(isActiveB st crit u && ctx.stCanonArr.getD u u == u) ||
              ((ctx.revStepMap.getD uq.2 {}).getD a #[]).all fun q =>
                let dst := ctx.witnessedAt.getD (u, q) {}
                allHashSet fs fun f => dst.contains f
          let witInitOk := parAllHashMap ctx.witnessedAt fun vq fs =>
            !isActiveB st crit vq.1 ||
            allHashSet fs fun f =>
              (ctx.initToChainAntesF.getD (vq.2, f) #[]).all (st.labels.getD vq.1 {}).contains
          reachOk && accMapOk && initMapOk && revStepOk && witBaseOk && witStepOk && witInitOk
      parAnd2 large (fun _ => stNomCanonOk && stNodesOkFn ()) fun _ => visOk && ceOk
    parAnd2 large checkMeta checkNodesAndChains

theorem certLocalCertCtx_satClosed (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx}
    (h : certLocalCertCtx c c.index st crit ctx = true) :
    SatClosed c st crit := by
  unfold certLocalCertCtx at h
  simp only [parAnd2_eq, Bool.and_eq_true] at h
  obtain ⟨hsatOk, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hposOk, haffOk⟩, hautoOk⟩, htopOk⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    ⟨⟨hstNomCanonOk, _⟩, ⟨hvisOk, _⟩⟩⟩ := h
  simp only [beq_iff_eq] at htopOk
  obtain ⟨⟨_, hdualSz⟩, hdualAll⟩ := htopOk
  have hdualEq : ∀ k, k < c.table.concepts.size → ctx.dualOf.getD k none = c.table.lookup (c.concept k).dual :=
    fun k hk => beq_iff_eq.mp (parAllRange4_sound hdualAll k hk)
  have hdualOpt : ∀ k, ctx.dualOf.getD k none = c.table.lookup (c.concept k).dual ∨ ctx.dualOf.getD k none = none := by
    intro k
    by_cases hk : k < c.table.concepts.size
    · exact .inl (hdualEq k hk)
    · right
      have hk' : ¬ k < ctx.dualOf.size := by omega
      simp [Array.getD_eq_getD_getElem?, hk']
  have hautoCert : ∀ auto, ctx.auto? = some auto → RoleAutoCert c auto := by
    intro auto ha; rw [ha] at hautoOk; exact certifyRoleAuto_sound c auto hautoOk
  have hnomTblOk : ∀ auto, ctx.auto? = some auto →
      checkNomCanonTable c st crit { canonArr := ctx.stCanonArr, members := ctx.stNomMembers } = true := by
    intro auto ha; rw [ha] at hstNomCanonOk; exact hstNomCanonOk
  have hvisSound : ∀ auto, ctx.auto? = some auto → ChainAllVisSound c st crit auto ctx.visByPair := by
    intro auto ha ρ' g vis hget u q huq
    cases hha : ctx.hasActiveChainAll with
    | false =>
      rw [hha] at hvisOk; simp only [Bool.not_false, ↓reduceIte] at hvisOk
      exact absurd (allHashMap_sound hvisOk (ρ', g) vis hget) (by decide)
    | true =>
      rw [hha] at hvisOk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha] at hvisOk
      have h1 := allHashSet_sound (parAllHashMap_sound hvisOk (ρ', g) vis hget) (u, q) huq
      simp only [Bool.and_eq_true] at h1
      obtain ⟨hcan, hmem⟩ := checkNomCanonTable_sound c (hnomTblOk auto ha)
      refine ⟨fun hnull => ?_, fun a u' hu'Act hu'Can hcgs q' hstq => ?_⟩
      · have h2 := h1.1.2
        rw [hnull, Bool.not_true, Bool.false_or] at h2
        exact Std.HashSet.contains_iff_mem.mp h2
      · have h2 := allStCanonGraphSteps_sound c hcan hmem h1.2 hcgs
        rw [isActiveB_iff.mpr hu'Act, hcan u' hu'Act, hu'Can, beq_self_eq_true,
          Bool.and_self, Bool.not_true, Bool.false_or, hstq] at h2
        exact Std.HashSet.contains_iff_mem.mp h2
  exact certifySatClosedWithVisD_sound c hcore hdualEq hdualOpt hposOk haffOk hautoCert hnomTblOk hvisSound hsatOk

theorem certLocalCertCtx_rootSomeOk (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx}
    (h : certLocalCertCtx c c.index st crit ctx = true) :
    ∀ v, ActiveNode st crit v → rootOkB c c.index st crit v = true → RootSomeOk c st crit v := by
  have hcl := certLocalCertCtx_satClosed c hcore h
  exact fun _ hv hr => rootSomeOk_of_rootOkB hcl.labelListIff hcl.activeOut hv hr


end Sabrina.OWL2.SatGraph.Coupled
