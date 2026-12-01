import Sabrina.OWL2.Verification.V5LocalModel
import Sabrina.OWL2.Verification.V5Refute

/-! # V5.3 Untrusted Fast Tableau Search over Interned CoreTBox & Global Saturation

    Produces kernel-checkable certificates directly over `CoreTBox p` integer IDs:
    - SAT answers return a `LocalGraph` verified by `checkLocalModel`.
    - UNSAT answers return an `IntRefute` verified by `checkIntRefuteRoot`.

    Key techniques (Steigmiller & Glimm, JAIR 54, 2015; DL 2015):
    1. Saturation label transfer: copy all deterministic consequences from `st.labels[v]`
       on arrival of any concept `j` with `st.nodeOf[j]? = some v`.
    2. Saturation blocking (grafting): emit `.satNode v` edges directly onto active
       non-critical saturation nodes whenever graft checks hold.
    3. Cached completion-graph inlining (`V5SubGraphCache`): pre-solve directly critical
       saturation nodes once and inline their `LocalGraph`s into critical descendants.
    4. Local DAG/cycle reuse (blocking) and disjunct-choice caching.
    5. Clean proof-producing tableau (`proveUnsatV5`) with dependency-directed backjumping
       emitting certified `IntRefute` trees on UNSAT.
-/

namespace Sabrina.OWL2.SatGraph.V5

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-! ### 1. Precomputed Immutable Search Context (`V5SearchCtx`) -/

/-- Read-only search index built once per ontology and shared across parallel workers. -/
structure V5SearchCtx where
  ix : CoreTBox.Index
  st : State
  crit : Array Bool
  ctx : LocalCertCtx
  topId : Option Nat
  dualOf : Array (Option Nat)
  isDataId : Array Bool
  dataLowerArr : Array (Option (IRI × DataRange × Nat))
  tboxByLhs : Std.HashMap Nat (Array (Nat × Nat))        -- lhs ↦ #[(rhs, tboxIdx)]
  conjByR : Std.HashMap Nat (Array (Nat × Nat))          -- r ↦ #[(l, k)]
  disjByArgDir : Std.HashMap Nat (Array (Nat × Bool))    -- arg ↦ #[(k, isRight)]
  irrefByRole : Std.HashMap Nat Nat                      -- r ↦ idx in c.irreflexive
  asymByRole : Std.HashMap Nat Nat                       -- r ↦ idx in c.asymmetric
  disjByRole : Std.HashMap Nat (Array (Nat × Nat × Bool)) -- r ↦ #[(other, idx, isSecond)]
  refArr : Array (Nat × Nat)                             -- #[(r, idx in c.reflexive)]
  classAssByNom : Std.HashMap Nat (Array (Nat × Nat))    -- ja ↦ #[(jc, idx)]
  sameIndByNom : Std.HashMap Nat (Array (Nat × Nat))     -- ja ↦ #[(jb, idx)]
  diffIndByNom : Std.HashMap Nat (Array (Nat × Nat))     -- ja ↦ #[(jb, idx)]
  objAssByNom : Std.HashMap Nat (Array (Nat × Nat × Nat)) -- ja ↦ #[(r, jb, idx)]
  negObjByRole : Std.HashMap Nat (Array (Nat × Nat × Nat)) -- r ↦ #[(ja, jb, idx)]
  dataAssByNom : Std.HashMap Nat (Array (Nat × Nat × Bool)) -- ja ↦ #[(jd, idx, isNeg)]
  satActive : Array Bool                                 -- isActiveB st crit v
  -- Precomputed per-sat-node backward-universal list `(ρ', g')` for fast graft checks
  satBackAlls : Array (Array (Nat × Nat))
  -- Precomputed non-affected existByRole check per `(satNode, invRole)`: computed on demand

private def mapPushArr {α β : Type} [BEq α] [Hashable α]
    (m : Std.HashMap α (Array β)) (k : α) (v : β) : Std.HashMap α (Array β) :=
  m.alter k fun old => some ((old.getD #[]).push v)

/-- Build the read-only `V5SearchCtx` once per ontology. -/
def buildV5SearchCtx (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (ctx : LocalCertCtx) : V5SearchCtx := Id.run do
  let t := c.table
  let csz := t.concepts.size
  let n := st.rep.size
  let mut dualOf : Array (Option Nat) := Array.mkEmpty csz
  let mut isDataId : Array Bool := Array.mkEmpty csz
  let mut dataLowerArr : Array (Option (IRI × DataRange × Nat)) := Array.mkEmpty csz
  for j in [0:csz] do
    let cpt := c.concept j
    dualOf := dualOf.push (t.lookup cpt.dual)
    let isD := isDataConcept cpt
    isDataId := isDataId.push isD
    dataLowerArr := dataLowerArr.push (if isD then dataLower cpt else none)
  let mut tboxByLhs : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for idx in [0:c.tbox.size] do
    let (lhs, rhs) := c.tbox[idx]!
    tboxByLhs := mapPushArr tboxByLhs lhs (rhs, idx)
  let mut conjByR : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut disjByArgDir : Std.HashMap Nat (Array (Nat × Bool)) := {}
  for k in ctx.posSet do
    if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r => conjByR := mapPushArr conjByR r (l, k)
      | .disj l r =>
        disjByArgDir := mapPushArr disjByArgDir l (k, false)
        disjByArgDir := mapPushArr disjByArgDir r (k, true)
      | _ => pure ()
  let mut irrefByRole : Std.HashMap Nat Nat := {}
  for idx in [0:c.irreflexive.size] do
    irrefByRole := irrefByRole.insert c.irreflexive[idx]! idx
  let mut asymByRole : Std.HashMap Nat Nat := {}
  for idx in [0:c.asymmetric.size] do
    asymByRole := asymByRole.insert c.asymmetric[idx]! idx
  let mut disjByRole : Std.HashMap Nat (Array (Nat × Nat × Bool)) := {}
  for idx in [0:c.disjoint.size] do
    let (r₁, r₂) := c.disjoint[idx]!
    disjByRole := mapPushArr disjByRole r₁ (r₂, idx, false)
    disjByRole := mapPushArr disjByRole r₂ (r₁, idx, true)
  let mut refArr : Array (Nat × Nat) := Array.mkEmpty c.reflexive.size
  for idx in [0:c.reflexive.size] do
    refArr := refArr.push (c.reflexive[idx]!, idx)
  let mut classAssByNom : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for idx in [0:c.classAssertions.size] do
    let (ja, jc) := c.classAssertions[idx]!
    classAssByNom := mapPushArr classAssByNom ja (jc, idx)
  let mut sameIndByNom : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for idx in [0:c.sameInds.size] do
    let (ja, jb) := c.sameInds[idx]!
    sameIndByNom := mapPushArr sameIndByNom ja (jb, idx)
  let mut diffIndByNom : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for idx in [0:c.diffInds.size] do
    let (ja, jb) := c.diffInds[idx]!
    diffIndByNom := mapPushArr diffIndByNom ja (jb, idx)
    diffIndByNom := mapPushArr diffIndByNom jb (ja, idx)
  let mut objAssByNom : Std.HashMap Nat (Array (Nat × Nat × Nat)) := {}
  for idx in [0:c.objAssertions.size] do
    let (r, ja, jb) := c.objAssertions[idx]!
    objAssByNom := mapPushArr objAssByNom ja (r, jb, idx)
  let mut negObjByRole : Std.HashMap Nat (Array (Nat × Nat × Nat)) := {}
  for idx in [0:c.negObjAssertions.size] do
    let (r, ja, jb) := c.negObjAssertions[idx]!
    negObjByRole := mapPushArr negObjByRole r (ja, jb, idx)
  let mut dataAssByNom : Std.HashMap Nat (Array (Nat × Nat × Bool)) := {}
  for idx in [0:c.dataAssertions.size] do
    let (ja, jd) := c.dataAssertions[idx]!
    dataAssByNom := mapPushArr dataAssByNom ja (jd, idx, false)
  for idx in [0:c.negDataAssertions.size] do
    let (ja, jd) := c.negDataAssertions[idx]!
    dataAssByNom := mapPushArr dataAssByNom ja (jd, idx, true)
  let mut satActive : Array Bool := Array.mkEmpty n
  let mut satBackAlls : Array (Array (Nat × Nat)) := Array.mkEmpty n
  for v in [0:n] do
    let act := !crit.getD v false && !st.clashed.getD v false
    satActive := satActive.push act
    if act then
      let mut alls : Array (Nat × Nat) := #[]
      for j in st.labelList.getD v #[] do
        if let .all ρ' g' := t.nodes.getD j .top then
          alls := alls.push (ρ', g')
      satBackAlls := satBackAlls.push alls
    else
      satBackAlls := satBackAlls.push #[]
  return {
    ix, st, crit, ctx, topId := ctx.topOpt,
    dualOf, isDataId, dataLowerArr,
    tboxByLhs, conjByR, disjByArgDir,
    irrefByRole, asymByRole, disjByRole, refArr,
    classAssByNom, sameIndByNom, diffIndByNom,
    objAssByNom, negObjByRole, dataAssByNom,
    satActive, satBackAlls
  }

/-! ### 2. Cached Completion-Graph Pool (`V5SubGraphCache`) -/

/-- Pre-solved certified `LocalGraph` cache for directly critical saturation nodes
    and preferred disjunct choices. Immutable once warmed, shared across workers. -/
structure V5SubGraphCache where
  /-- Maps critical saturation node `v` to a certified `LocalGraph` realizing `st.labels[v]`. -/
  byNode : Std.HashMap Nat LocalGraph := {}
  /-- Maps disjunction concept ID `j` to `true` if the right disjunct should be tried first. -/
  disjPrefRight : Std.HashMap Nat Bool := {}

/-- Result of a V5 tableau query. Every `.sat` / `.unsat` is kernel-checked before returning. -/
inductive V5Result where
  | sat (g : LocalGraph)
  | unsat (pf : IntRefute)
  | unknown

/-! ### 3. Fast Local Completion-Graph Search (`searchSatV5`) -/

private structure SatState where
  rep : Array Nat
  labels : Array (Std.HashSet Nat)
  labelList : Array (Array Nat)
  out : Array (Array LocalEdge)
  inn : Array (Array (Nat × Nat))       -- local incoming edges `(role, srcLocalNode)`
  loops : Array (Std.HashSet Nat)
  transferred : Array (Std.HashSet Nat) -- labels `j` already transferred from `st.nodeOf[j]`
  nextGroup : Array Nat
  hasNom : Array Bool
  labelQueue : Array (Nat × Nat)        -- `(u, j)` pending deterministic expansion
  qHead : Nat
  -- Mapping from sorted seed key to local node index for DAG/cycle reuse
  seedToNode : Std.HashMap (Array Nat) Nat
  clashed : Bool

private instance : Inhabited LocalEdge :=
  ⟨{ role := 0, filler := 0, target := .localNode 0 }⟩

private def hasPosNomArr (c : CoreTBox p) (ll : Array Nat) : Bool :=
  ll.any fun j =>
    decide (j < c.table.concepts.size) &&
    match c.concept j with
    | .nom _ true => true
    | _ => false

private def SatState.empty : SatState := {
  rep := #[], labels := #[], labelList := #[], out := #[], inn := #[],
  loops := #[], transferred := #[], nextGroup := #[], hasNom := #[],
  labelQueue := #[], qHead := 0, seedToNode := {}, clashed := false
}

private instance : Inhabited SatState := ⟨SatState.empty⟩

private def SatState.addLabel (c : CoreTBox p) (sctx : V5SearchCtx) (s : SatState)
    (u j : Nat) : SatState :=
  if s.clashed || u ≥ s.rep.size then s
  else if (s.labels[u]!).contains j then s
  else
    -- Immediate clash checks: bottom, dual, or clashed saturation node
    let isBot := match c.concept j with | .bottom => true | _ => false
    if isBot then { s with clashed := true }
    else
      let dualClash := match sctx.dualOf.getD j none with
        | some nj => (s.labels[u]!).contains nj
        | none => false
      if dualClash then { s with clashed := true }
      else
        let satClash := match sctx.st.nodeOf[j]? with
          | some v => v < sctx.st.rep.size && sctx.st.clashed.getD v false
          | none => false
        if satClash then { s with clashed := true }
        else
          let isNom := match c.concept j with | .nom _ true => true | _ => false
          let s := { s with
            labels := s.labels.modify u (·.insert j)
            labelList := s.labelList.modify u (·.push j)
            hasNom := if isNom then s.hasNom.set! u true else s.hasNom
            labelQueue := s.labelQueue.push (u, j) }
          s

private def SatState.addLoop (sctx : V5SearchCtx) (s : SatState) (u ρ : Nat) : SatState := Id.run do
  if s.clashed || u ≥ s.rep.size || ρ ≥ sctx.ix.superRoles.size then return s
  if (s.loops[u]!).contains ρ then return s
  let mut st := s
  let mut todo : Array Nat := #[ρ]
  let mut head := 0
  while head < todo.size do
    let r := todo[head]!
    head := head + 1
    if (st.loops[u]!).contains r then continue
    if ctx_check_loop_clash st sctx u r then
      return { st with clashed := true }
    st := { st with loops := st.loops.modify u (·.insert r) }
    for sup in sctx.ix.superRoles.getD r #[] do
      if !(st.loops[u]!).contains sup then todo := todo.push sup
    let invR := sctx.ix.inverse.getD r r
    if !(st.loops[u]!).contains invR then todo := todo.push invR
  return st
where
  ctx_check_loop_clash (st : SatState) (sctx : V5SearchCtx) (u r : Nat) : Bool :=
    if sctx.irrefByRole.contains r || sctx.asymByRole.contains r then true
    else
      (sctx.disjByRole.getD r #[]).any fun (other, _, _) => (st.loops[u]!).contains other

private def SatState.allocNode (c : CoreTBox p) (sctx : V5SearchCtx) (s : SatState)
    (repId : Nat) : Nat × SatState := Id.run do
  let u := s.rep.size
  let mut st : SatState := { s with
    rep := s.rep.push repId
    labels := s.labels.push {}
    labelList := s.labelList.push #[]
    out := s.out.push #[]
    inn := s.inn.push #[]
    loops := s.loops.push {}
    transferred := s.transferred.push {}
    nextGroup := s.nextGroup.push 0
    hasNom := s.hasNom.push false }
  if let some topJ := sctx.topId then
    st := st.addLabel c sctx u topJ
  for r in sctx.ctx.refIds do
    st := st.addLoop sctx u r
  st := st.addLabel c sctx u repId
  return (u, st)

/-- Check if grafting an edge `(u, role, filler) → .satNode v` satisfies all `checkLocalModel`
    per-edge obligations on `v` (and return any backward-universal fillers `g'` needed at `u`). -/
private def checkSatGraft (c : CoreTBox p) (sctx : V5SearchCtx) (s : SatState)
    (u role filler count v : Nat) : Option (Array Nat) := Id.run do
  if sctx.ctx.hasNonSimpleChar then return none
  if !sctx.satActive.getD v false then return none
  let vLab := sctx.st.labels.getD v {}
  if !vLab.contains filler then return none
  let vHasNom := sctx.ctx.stHasNom.getD v false
  if vHasNom && count > 1 then return none
  let sup := sctx.ix.superRoles.getD role #[]
  -- Check edge role characteristics (asym, disj, nomChar)
  for ρ in sctx.ctx.asymIds do
    if sup.contains ρ && sup.contains (sctx.ix.inverse.getD ρ ρ) then return none
  for (a, b) in sctx.ctx.disjIds do
    if sup.contains a && sup.contains b then return none
    if sup.contains (sctx.ix.inverse.getD a a) && sup.contains (sctx.ix.inverse.getD b b) then return none
  if vHasNom then
    for ρ in sctx.ctx.asymIds do
      if sup.contains ρ || sup.contains (sctx.ix.inverse.getD ρ ρ) then return none
    for (a, b) in sctx.ctx.disjIds do
      if sup.contains a || sup.contains b ||
         sup.contains (sctx.ix.inverse.getD a a) || sup.contains (sctx.ix.inverse.getD b b) then
        return none
    for ρ in sctx.ctx.irrefIds do
      if sup.contains ρ || sup.contains (sctx.ix.inverse.getD ρ ρ) then return none
    for ρ in sctx.ctx.selfRoleIds do
      if sup.contains ρ || sup.contains (sctx.ix.inverse.getD ρ ρ) then return none
  -- Check forward universals on `u` against `vLab`
  let t := c.table
  let uLab := s.labels[u]!
  for j in s.labelList[u]! do
    match t.nodes.getD j .top with
    | .all ρ' g' =>
      if sup.contains ρ' && !vLab.contains g' then return none
    | .max _ sRole d =>
      if sup.contains sRole then
        let dec := vLab.contains d || match sctx.dualOf.getD d none with
          | some nd => vLab.contains nd | none => false
        if !dec then return none
    | _ => pure ()
  -- Check `invSups`: `tboxExist` on `v`, `nomCoLe` on `v`, and collect backward universals from `v`
  let invR := sctx.ix.inverse.getD role role
  let invSups := sctx.ix.superRoles.getD invR #[]
  for r in invSups do
    if !sctx.ctx.affSet.contains r then
      for (_, k) in sctx.ctx.existByRole.getD r #[] do
        if !vLab.contains k then return none
  if vHasNom then
    for j in sctx.st.labelList.getD v #[] do
      if let .max _ sRole _ := t.nodes.getD j .top then
        if invSups.contains sRole then return none
  let mut backNeed : Array Nat := #[]
  for (ρ', g') in sctx.satBackAlls.getD v #[] do
    if invSups.contains ρ' && !uLab.contains g' then
      backNeed := backNeed.push g'
  -- Check `maxTightParent` on `v`
  for (sRole, d) in sctx.ctx.tightList.getD v #[] do
    if sup.contains (sctx.ix.inverse.getD sRole sRole) then
      if uLab.contains d then return none
      match sctx.dualOf.getD d none with
      | some nd =>
        if !uLab.contains nd then backNeed := backNeed.push nd
      | none => return none
  -- Check `stChainAlls[v]` / `visByNode[v]` nominal safety if `v` has active chain universals
  if let some auto := sctx.ctx.auto? then
    if sctx.ctx.stHasNom.getD v false then
      for (ρ', _) in sctx.ctx.stChainAlls.getD v #[] do
        if !(auto.stepList.getD (auto.init.getD ρ' 0) #[]).isEmpty then return none
  return some backNeed

/-- Check if a single edge `(role, target)` has any role-characteristic clash on `u`. -/
private def edgeHasCharClash (sctx : V5SearchCtx) (role : Nat) (tgtHasNom : Bool) : Bool := Id.run do
  if sctx.ctx.hasNonSimpleChar then return true
  let sup := sctx.ix.superRoles.getD role #[]
  for ρ in sctx.ctx.asymIds do
    if sup.contains ρ && sup.contains (sctx.ix.inverse.getD ρ ρ) then return true
  for (a, b) in sctx.ctx.disjIds do
    if sup.contains a && sup.contains b then return true
    if sup.contains (sctx.ix.inverse.getD a a) && sup.contains (sctx.ix.inverse.getD b b) then return true
  if tgtHasNom then
    for ρ in sctx.ctx.asymIds do
      if sup.contains ρ || sup.contains (sctx.ix.inverse.getD ρ ρ) then return true
    for (a, b) in sctx.ctx.disjIds do
      if sup.contains a || sup.contains b ||
         sup.contains (sctx.ix.inverse.getD a a) || sup.contains (sctx.ix.inverse.getD b b) then
        return true
    for ρ in sctx.ctx.irrefIds do
      if sup.contains ρ || sup.contains (sctx.ix.inverse.getD ρ ρ) then return true
    for ρ in sctx.ctx.selfRoleIds do
      if sup.contains ρ || sup.contains (sctx.ix.inverse.getD ρ ρ) then return true
  return false

/-- Add an outgoing edge from local node `u` and propagate immediate edge triggers. -/
private def SatState.addEdge (c : CoreTBox p) (sctx : V5SearchCtx) (s : SatState)
    (u role filler count : Nat) (tgt : LocalTarget) (grp? : Option Nat := none) : SatState := Id.run do
  if s.clashed || u ≥ s.rep.size then return s
  let tgtHasNom := match tgt with
    | .localNode u' => s.hasNom.getD u' false
    | .satNode v => sctx.ctx.stHasNom.getD v false
  if edgeHasCharClash sctx role tgtHasNom then
    return { s with clashed := true }
  if tgtHasNom && count > 1 then
    return { s with clashed := true }
  let grp := match grp? with
    | some g => g
    | none => s.nextGroup.getD u 0
  let edge : LocalEdge := { role, filler, target := tgt, count, group := grp }
  let mut st : SatState := { s with
    out := s.out.modify u (·.push edge)
    nextGroup := match grp? with | some _ => s.nextGroup | none => s.nextGroup.set! u (grp + 1) }
  if let .localNode u' := tgt then
    st := { st with inn := st.inn.modify u' (·.push (role, u)) }
  let t := c.table
  let sup := sctx.ix.superRoles.getD role #[]
  let invR := sctx.ix.inverse.getD role role
  let invSups := sctx.ix.superRoles.getD invR #[]
  -- 1. Forward universals from `u` to `.localNode u'`
  if let .localNode u' := tgt then
    for j in st.labelList[u]! do
      if let .all ρ' g' := t.nodes.getD j .top then
        if sup.contains ρ' then
          st := st.addLabel c sctx u' g'
          if st.clashed then return st
    -- Backward universals from `u'` to `u`
    for j in st.labelList[u']! do
      if let .all ρ' g' := t.nodes.getD j .top then
        if invSups.contains ρ' then
          st := st.addLabel c sctx u g'
          if st.clashed then return st
    -- Incoming `tboxExist` (non-affected) onto `u'`
    for r in invSups do
      if !sctx.ctx.affSet.contains r then
        for (_, k) in sctx.ctx.existByRole.getD r #[] do
          st := st.addLabel c sctx u' k
          if st.clashed then return st
  -- 2. Forward `tboxExist` onto `u` from `tgt`'s existing labels
  let tgtLab := match tgt with
    | .localNode u' => st.labels.getD u' {}
    | .satNode v => sctx.st.labels.getD v {}
  for r in sup do
    for (f, k) in sctx.ctx.existByRole.getD r #[] do
      if tgtLab.contains f then
        st := st.addLabel c sctx u k
        if st.clashed then return st
  return st

/-- Try to inline a cached certified `LocalGraph` `subG` as the target of `(u, role, filler, count)`. -/
private def tryInlineSubGraph (c : CoreTBox p) (sctx : V5SearchCtx) (s : SatState)
    (u role filler count : Nat) (subG : LocalGraph) : Option SatState := Id.run do
  if subG.rep.isEmpty || s.rep.size + subG.rep.size > 64 || sctx.ctx.hasNonSimpleChar then return none
  let rootLab := subG.labels.getD 0 {}
  if !rootLab.contains filler then return none
  let rootLL := subG.labelList.getD 0 #[]
  if hasPosNomArr c rootLL then return none
  if edgeHasCharClash sctx role false then return none
  let t := c.table
  let sup := sctx.ix.superRoles.getD role #[]
  -- Check all forward universals & max-decided on `u` are already satisfied by `subG.labels[0]`
  for j in s.labelList[u]! do
    match t.nodes.getD j .top with
    | .all ρ' g' =>
      if sup.contains ρ' && !rootLab.contains g' then return none
    | .max _ sRole d =>
      if sup.contains sRole then
        let dec := rootLab.contains d || match sctx.dualOf.getD d none with
          | some nd => rootLab.contains nd | none => false
        if !dec then return none
    | _ => pure ()
  -- Check non-affected `tboxExist` on `subG`'s root `0` for `inv(role)`
  let invR := sctx.ix.inverse.getD role role
  let invSups := sctx.ix.superRoles.getD invR #[]
  for r in invSups do
    if !sctx.ctx.affSet.contains r then
      for (_, k) in sctx.ctx.existByRole.getD r #[] do
        if !rootLab.contains k then return none
  -- Check `maxTightParent` on `subG` root `0`: disallow if root `0` has any tight `.max` on `inv(sup)`
  for j in rootLL do
    if let .max _ sRole _ := t.nodes.getD j .top then
      if sup.contains (sctx.ix.inverse.getD sRole sRole) then return none
  -- Collect backward universals from `subG` root `0` to `u`
  let mut backNeed : Array Nat := #[]
  for j in rootLL do
    if let .all ρ' g' := t.nodes.getD j .top then
      if invSups.contains ρ' && !(s.labels[u]!).contains g' then
        backNeed := backNeed.push g'
  -- Inline all nodes of `subG` shifted by `base := s.rep.size`
  let base := s.rep.size
  let k := subG.rep.size
  let shiftTarget : LocalTarget → LocalTarget
    | .localNode x => .localNode (base + x)
    | .satNode v => .satNode v
  let mut st := s
  for i in [0:k] do
    let edgesI := (subG.out.getD i #[]).map fun e => { e with target := shiftTarget e.target }
    let maxGrp := edgesI.foldl (fun acc e => max acc (e.group + 1)) 0
    st := { st with
      rep := st.rep.push (subG.rep.getD i 0)
      labels := st.labels.push (subG.labels.getD i {})
      labelList := st.labelList.push (subG.labelList.getD i #[])
      out := st.out.push edgesI
      inn := st.inn.push #[]
      loops := st.loops.push (subG.loops.getD i {})
      transferred := st.transferred.push (subG.labels.getD i {})
      nextGroup := st.nextGroup.push maxGrp
      hasNom := st.hasNom.push (hasPosNomArr c (subG.labelList.getD i #[])) }
  -- Populate internal `inn` for inlined nodes
  for i in [0:k] do
    for e in st.out[base + i]! do
      if let .localNode tgtU := e.target then
        if tgtU < st.inn.size then
          st := { st with inn := st.inn.modify tgtU (·.push (e.role, base + i)) }
  -- Add the connecting edge `(u, role, filler, count) → .localNode base`
  let grp := st.nextGroup.getD u 0
  let edge : LocalEdge := { role, filler, target := .localNode base, count, group := grp }
  st := { st with
    out := st.out.modify u (·.push edge)
    inn := st.inn.modify base (·.push (role, u))
    nextGroup := st.nextGroup.set! u (grp + 1) }
  for g' in backNeed do
    st := st.addLabel c sctx u g'
    if st.clashed then return none
  -- Forward `tboxExist` onto `u` from `rootLab`
  for r in sup do
    for (f, kk) in sctx.ctx.existByRole.getD r #[] do
      if rootLab.contains f then
        st := st.addLabel c sctx u kk
        if st.clashed then return none
  return some st

/-- Materialize all edges in group `grp` at local node `u` pointing to `.satNode v`
    into a fresh local node `uNew` initialized from `st.labelList[v]` and `st.loops[v]`. -/
private def SatState.materializeSatTarget (c : CoreTBox p) (sctx : V5SearchCtx) (s : SatState)
    (u grp v : Nat) : Option (Nat × SatState) := Id.run do
  if s.rep.size ≥ 96 then return none
  let (uNew, st1) := s.allocNode c sctx (sctx.st.rep.getD v 0)
  let mut st := st1
  for k in sctx.st.labelList.getD v #[] do
    st := st.addLabel c sctx uNew k
    if st.clashed then return some (uNew, st)
  for ρ in sctx.st.loops.getD v {} do
    st := st.addLoop sctx uNew ρ
    if st.clashed then return some (uNew, st)
  -- Redirect all edges of `u` in `grp` pointing to `.satNode v` to `.localNode uNew`
  let edgesU := st.out[u]!
  let mut newEdgesU : Array LocalEdge := Array.mkEmpty edgesU.size
  for e in edgesU do
    if e.group == grp && e.target == .satNode v then
      newEdgesU := newEdgesU.push { e with target := .localNode uNew }
      st := { st with inn := st.inn.modify uNew (·.push (e.role, u)) }
    else
      newEdgesU := newEdgesU.push e
  st := { st with out := st.out.set! u newEdgesU }
  -- Propagate existing forward `.all` from `u` onto `uNew`
  let t := c.table
  for e in newEdgesU do
    if e.target == .localNode uNew then
      let sup := sctx.ix.superRoles.getD e.role #[]
      for j in st.labelList[u]! do
        if let .all ρ' g' := t.nodes.getD j .top then
          if sup.contains ρ' then
            st := st.addLabel c sctx uNew g'
            if st.clashed then return some (uNew, st)
  return some (uNew, st)

/-- Deterministic propagation loop for `SatState` (labels, saturation transfer,
    TBox antecedents, loops, universals, nominals, data CSP & data antecedents,
    and O(|g|) chain-universal + chain-existential propagation). -/
private partial def SatState.propagate (c : CoreTBox p) (sctx : V5SearchCtx) (s0 : SatState) : SatState := Id.run do
  let t := c.table
  let mut st := s0
  while !st.clashed && st.qHead < st.labelQueue.size do
    let (u, j) := st.labelQueue[st.qHead]!
    st := { st with qHead := st.qHead + 1 }
    if u ≥ st.rep.size then continue
    -- 1. Saturation label transfer (if `j` has a saturation node `v` in `st.nodeOf`)
    if !(st.transferred[u]!).contains j then
      st := { st with transferred := st.transferred.modify u (·.insert j) }
      if let some v := sctx.st.nodeOf[j]? then
        if v < sctx.st.rep.size then
          if sctx.st.clashed.getD v false then
            return { st with clashed := true }
          for k in sctx.st.labelList.getD v #[] do
            st := st.addLabel c sctx u k
            if st.clashed then return st
    -- 2. Structural expansion of `j`
    match t.nodes.getD j .top with
    | .conj l r =>
      st := st.addLabel c sctx u l
      if st.clashed then return st
      st := st.addLabel c sctx u r
      if st.clashed then return st
    | .all ρ' g' =>
      if (st.loops[u]!).contains ρ' then
        st := st.addLabel c sctx u g'
        if st.clashed then return st
      let edgesU := st.out[u]!
      for e in edgesU do
        if (sctx.ix.superRoles.getD e.role #[]).contains ρ' then
          match e.target with
          | .localNode u' =>
            st := st.addLabel c sctx u' g'
            if st.clashed then return st
          | .satNode v =>
            if !(sctx.st.labels.getD v {}).contains g' then
              -- Materialize `.satNode v` in-place into a local node instead of clashing!
              match st.materializeSatTarget c sctx u e.group v with
              | some (uNew, st') =>
                st := st'.addLabel c sctx uNew g'
                if st.clashed then return st
              | none =>
                return { st with clashed := true }
      let innU := st.inn[u]!
      for (rIn, pSrc) in innU do
        if (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ' then
          st := st.addLabel c sctx pSrc g'
          if st.clashed then return st
    | .atom (.self r true) =>
      if let some ρ := t.lookupRole r then
        st := st.addLoop sctx u ρ
        if st.clashed then return st
        -- Loop triggers on `u`
        let loU := st.loops[u]!
        for ρ' in loU do
          for k in sctx.ctx.selfByRole.getD ρ' #[] do
            st := st.addLabel c sctx u k
            if st.clashed then return st
          for supR in sctx.ix.superRoles.getD ρ' #[] do
            for (f, k) in sctx.ctx.existByRole.getD supR #[] do
              if (st.labels[u]!).contains f then
                st := st.addLabel c sctx u k
                if st.clashed then return st
          for jj in st.labelList[u]! do
            if let .all ra ga := t.nodes.getD jj .top then
              if ra == ρ' then
                st := st.addLabel c sctx u ga
                if st.clashed then return st
    | .atom (.self r false) =>
      if let some ρ := t.lookupRole r then
        if (st.loops[u]!).contains ρ then
          return { st with clashed := true }
    | .atom (.nom _ true) =>
      match sctx.st.nodeOf[j]? with
      | some r =>
        if !sctx.satActive.getD r false then
          return { st with clashed := true }
        for k in sctx.st.labelList.getD r #[] do
          st := st.addLabel c sctx u k
          if st.clashed then return st
      | none => return { st with clashed := true }
    | _ => pure ()
    -- 3. TBox told / conj / disj triggers from `j`
    for rhs in sctx.ctx.toldMap.getD j #[] do
      st := st.addLabel c sctx u rhs
      if st.clashed then return st
    for (r, k) in sctx.ctx.conjByL.getD j #[] do
      if (st.labels[u]!).contains r then
        st := st.addLabel c sctx u k
        if st.clashed then return st
    for (l, k) in sctx.conjByR.getD j #[] do
      if (st.labels[u]!).contains l then
        st := st.addLabel c sctx u k
        if st.clashed then return st
    for k in sctx.ctx.disjByArg.getD j #[] do
      st := st.addLabel c sctx u k
      if st.clashed then return st
    -- 4. Loop existential trigger for `j` as filler
    let loU := st.loops[u]!
    if !loU.isEmpty then
      for ρ in loU do
        for supR in sctx.ix.superRoles.getD ρ #[] do
          for (f, k) in sctx.ctx.existByRole.getD supR #[] do
            if f == j then
              st := st.addLabel c sctx u k
              if st.clashed then return st
    -- 5. Incoming edge `tboxExist` trigger: `u` got new label `j`, propagate `∃r.j` to parents
    let innU := st.inn[u]!
    for (rIn, pSrc) in innU do
      for supR in sctx.ix.superRoles.getD rIn #[] do
        for (f, k) in sctx.ctx.existByRole.getD supR #[] do
          if f == j then
            st := st.addLabel c sctx pSrc k
            if st.clashed then return st
    -- 6. Positive data antecedent triggers & DataCSP clash check
    if sctx.isDataId.getD j false then
      if let some low := sctx.dataLowerArr.getD j none then
        for k in sctx.ctx.dataAnte do
          if !(st.labels[u]!).contains k then
            if dataImplies p low (c.concept k) == some true then
              st := st.addLabel c sctx u k
              if st.clashed then return st
  if st.clashed then return st
  -- 7. Data CSP check on nodes carrying data concepts
  for u in [0:st.rep.size] do
    let mut ds : List Concept := []
    for j in st.labelList[u]! do
      if sctx.isDataId.getD j false then
        ds := c.concept j :: ds
    if !ds.isEmpty then
      let csp := mkSubjectsDataCSP p [(0, ds)] []
      if !csp.isSROIQD || (solveDataCSP csp).isNone then
        return { st with clashed := true }
  -- 8. O(|g|) chain-universal propagation via indexed `stChainAlls` & `visByNode`
  let mut chainAdded := false
  if let some auto := sctx.ctx.auto? then
    let m := st.rep.size
    let mut queues : Std.HashMap (Nat × Nat) (Array (Nat × Nat)) := {}
    let mut visMap : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := {}
    let mut touchedPairs : Array (Nat × Nat) := #[]
    let enqueuePair := fun (vm : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)))
        (qm : Std.HashMap (Nat × Nat) (Array (Nat × Nat)))
        (tp : Array (Nat × Nat)) (pg : Nat × Nat) (u' q' : Nat) =>
      let vis := vm.getD pg {}
      if vis.contains (u', q') then (vm, qm, tp)
      else
        let tp' := if vm.contains pg then tp else tp.push pg
        (vm.insert pg (vis.insert (u', q')),
         qm.alter pg (fun o => some ((o.getD #[]).push (u', q'))),
         tp')
    for u in [0:m] do
      for j in st.labelList[u]! do
        if let .all ρ' g' := t.nodes.getD j .top then
          if sctx.ctx.affSet.contains ρ' then
            let q0 := auto.init.getD ρ' 0
            if auto.nullable.getD q0 false && !(st.labels[u]!).contains g' then
              st := st.addLabel c sctx u g'
              chainAdded := true
              if st.clashed then return st
            let step0 := auto.step.getD q0 {}
            if !step0.isEmpty then
              for e in st.out[u]! do
                if let .localNode u' := e.target then
                  if let some q' := step0[e.role]? then
                    (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') u' q'
              for (rIn, u') in st.inn[u]! do
                if let some q' := step0[sctx.ix.inverse.getD rIn rIn]? then
                  (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') u' q'
              for a in st.loops[u]! do
                if let some q' := step0[a]? then
                  (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') u q'
      for e in st.out[u]! do
        if let .satNode v := e.target then
          let a := sctx.ix.inverse.getD e.role e.role
          for (ρ', g') in sctx.ctx.stChainAlls.getD v #[] do
            let q0 := auto.init.getD ρ' 0
            if let some q' := (auto.step.getD q0 {})[a]? then
              (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') u q'
          for (ρ', g', q) in sctx.ctx.visByNode.getD v #[] do
            if let some q' := (auto.step.getD q {})[a]? then
              (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') u q'
    for pg in touchedPairs do
      let g' := pg.2
      let mut vis := visMap.getD pg {}
      let mut queue := queues.getD pg #[]
      let mut head := 0
      while head < queue.size do
        let (u, q) := queue[head]!
        head := head + 1
        if u < st.rep.size && auto.nullable.getD q false && !(st.labels[u]!).contains g' then
          st := st.addLabel c sctx u g'
          chainAdded := true
          if st.clashed then return st
        let stepQ := auto.step.getD q {}
        if stepQ.isEmpty || u ≥ st.rep.size then continue
        for e in st.out[u]! do
          if let .localNode u' := e.target then
            if let some q' := stepQ[e.role]? then
              if !vis.contains (u', q') then
                vis := vis.insert (u', q'); queue := queue.push (u', q')
        for (rIn, u') in st.inn[u]! do
          if let some q' := stepQ[sctx.ix.inverse.getD rIn rIn]? then
            if !vis.contains (u', q') then
              vis := vis.insert (u', q'); queue := queue.push (u', q')
        for a in st.loops[u]! do
          if let some q' := stepQ[a]? then
            if !vis.contains (u, q') then
              vis := vis.insert (u, q'); queue := queue.push (u, q')
    -- 9. O(|g|) chain-existential backward propagation (when `!chainExistTriples.isEmpty`)
    if !sctx.ctx.chainExistTriples.isEmpty && !st.clashed then
      let mut hasAnyEdgeOrLoop := false
      for u in [0:m] do
        if !(st.out[u]!).isEmpty || !(st.loops[u]!).isEmpty then
          hasAnyEdgeOrLoop := true; break
      if hasAnyEdgeOrLoop then
        let mut locNomBad : Std.HashSet (Nat × Nat) := {}
        let mut nomQ : Array (Nat × Nat) := #[]
        let mut locWit : Std.HashMap (Nat × Nat) (Std.HashSet Nat) := {}
        let mut witQ : Array (Nat × Nat × Nat) := #[]
        for u in [0:m] do
          if st.hasNom.getD u false then
            for q in sctx.ctx.relStates do
              if !(auto.stepList.getD q #[]).isEmpty && !locNomBad.contains (u, q) then
                locNomBad := locNomBad.insert (u, q); nomQ := nomQ.push (u, q)
          for f in st.labelList[u]! do
            for q in sctx.ctx.accStatesForFiller.getD f #[] do
              if !(locWit.getD (u, q) {}).contains f then
                locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
                witQ := witQ.push (u, q, f)
          for e in st.out[u]! do
            if let .satNode v := e.target then
              for q in sctx.ctx.relStates do
                if let some q' := (auto.step.getD q {})[e.role]? then
                  if sctx.ctx.nomBad.contains (v, q') && !locNomBad.contains (u, q) then
                    locNomBad := locNomBad.insert (u, q); nomQ := nomQ.push (u, q)
                  for f in sctx.ctx.witnessedAt.getD (v, q') {} do
                    if !(locWit.getD (u, q) {}).contains f then
                      locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
                      witQ := witQ.push (u, q, f)
        let mut nh := 0
        while nh < nomQ.size do
          let (u', q') := nomQ[nh]!
          nh := nh + 1
          let rmap := sctx.ctx.revStepMap.getD q' {}
          if rmap.isEmpty then continue
          for (a, u) in st.inn[u']! do
            for q in rmap.getD a #[] do
              if !locNomBad.contains (u, q) then
                locNomBad := locNomBad.insert (u, q); nomQ := nomQ.push (u, q)
          for e in st.out[u']! do
            if let .localNode u := e.target then
              let a := sctx.ix.inverse.getD e.role e.role
              for q in rmap.getD a #[] do
                if !locNomBad.contains (u, q) then
                  locNomBad := locNomBad.insert (u, q); nomQ := nomQ.push (u, q)
          for a in st.loops[u']! do
            for q in rmap.getD a #[] do
              if !locNomBad.contains (u', q) then
                locNomBad := locNomBad.insert (u', q); nomQ := nomQ.push (u', q)
        let mut wh := 0
        while wh < witQ.size do
          let (u', q', f) := witQ[wh]!
          wh := wh + 1
          let rmap := sctx.ctx.revStepMap.getD q' {}
          if rmap.isEmpty then continue
          for (a, u) in st.inn[u']! do
            for q in rmap.getD a #[] do
              if !(locWit.getD (u, q) {}).contains f then
                locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
                witQ := witQ.push (u, q, f)
          for e in st.out[u']! do
            if let .localNode u := e.target then
              let a := sctx.ix.inverse.getD e.role e.role
              for q in rmap.getD a #[] do
                if !(locWit.getD (u, q) {}).contains f then
                  locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
                  witQ := witQ.push (u, q, f)
          for a in st.loops[u']! do
            for q in rmap.getD a #[] do
              if !(locWit.getD (u', q) {}).contains f then
                locWit := locWit.alter (u', q) fun o => some ((o.getD {}).insert f)
                witQ := witQ.push (u', q, f)
        for (u, q) in locNomBad do
          if u < m then
            for k in sctx.ctx.initToChainAntes.getD q #[] do
              if !(st.labels[u]!).contains k then
                st := st.addLabel c sctx u k
                chainAdded := true
                if st.clashed then return st
        for ((u, q), fs) in locWit do
          if u < m then
            for f in fs do
              for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                if !(st.labels[u]!).contains k then
                  st := st.addLabel c sctx u k
                  chainAdded := true
                  if st.clashed then return st
  if chainAdded && !st.clashed then
    st := st.propagate c sctx
  return st

private def SatState.toLocalGraph (s : SatState) : LocalGraph :=
  { rep := s.rep, labels := s.labels, labelList := s.labelList, out := s.out, loops := s.loops }

/-- Merge local node `u2` into `u1` inside `SatState` (redirecting edges/groups). -/
private def SatState.mergeLocalNodes (c : CoreTBox p) (sctx : V5SearchCtx) (s : SatState)
    (u1 u2 : Nat) : SatState := Id.run do
  if s.clashed || u1 == u2 || u1 ≥ s.rep.size || u2 ≥ s.rep.size then return s
  let mut st := s
  -- Copy labels and loops from u2 into u1
  for j in st.labelList[u2]! do
    st := st.addLabel c sctx u1 j
    if st.clashed then return st
  for ρ in st.loops[u2]! do
    st := st.addLoop sctx u1 ρ
    if st.clashed then return st
  -- Copy outgoing edges from u2 into u1
  for e in st.out[u2]! do
    let tgt' := match e.target with
      | .localNode x => if x == u2 then .localNode u1 else .localNode x
      | .satNode v => .satNode v
    st := st.addEdge c sctx u1 e.role e.filler e.count tgt'
    if st.clashed then return st
  -- Redirect all edges pointing to `.localNode u2` to `.localNode u1`
  let mut newOut := st.out
  let mut newInn : Array (Array (Nat × Nat)) := Array.replicate st.rep.size #[]
  for u in [0:st.rep.size] do
    let es := (newOut[u]!).map fun e =>
      match e.target with
      | .localNode x => if x == u2 then { e with target := .localNode u1 } else e
      | .satNode _ => e
    newOut := newOut.set! u es
    for e in es do
      if let .localNode tgtU := e.target then
        if tgtU < newInn.size then
          newInn := newInn.modify tgtU (·.push (e.role, u))
  st := { st with out := newOut, inn := newInn }
  return st

/-- Merge two distinct edge groups `g1`, `g2` at node `u` (unifying their targets and groups). -/
private def SatState.mergeEdgeGroups (c : CoreTBox p) (sctx : V5SearchCtx) (s : SatState)
    (u g1 g2 : Nat) : Option SatState := Id.run do
  let edgesU := s.out[u]!
  let mut tgt1? : Option LocalTarget := none
  let mut tgt2? : Option LocalTarget := none
  for e in edgesU do
    if e.group == g1 then tgt1? := some e.target
    if e.group == g2 then tgt2? := some e.target
  let (some t1, some t2) := (tgt1?, tgt2?) | return none
  let mut st := s
  let unifiedTarget : LocalTarget ← match t1, t2 with
    | .localNode u1, .localNode u2 =>
      if u1 == u2 then pure (.localNode u1)
      else
        st := st.mergeLocalNodes c sctx u1 u2
        if st.clashed then return none
        pure (.localNode u1)
    | .localNode u1, .satNode v =>
      -- Copy satNode v's labels into localNode u1 so unified target is `.localNode u1`
      for j in sctx.st.labelList.getD v #[] do
        st := st.addLabel c sctx u1 j
        if st.clashed then return none
      pure (.localNode u1)
    | .satNode v, .localNode u2 =>
      for j in sctx.st.labelList.getD v #[] do
        st := st.addLabel c sctx u2 j
        if st.clashed then return none
      pure (.localNode u2)
    | .satNode v1, .satNode v2 =>
      if v1 == v2 then pure (.satNode v1)
      else
        -- Materialize a new local node combining v1 and v2
        let (uNew, st1) := st.allocNode c sctx (sctx.st.rep.getD v1 0)
        st := st1
        for j in sctx.st.labelList.getD v1 #[] do
          st := st.addLabel c sctx uNew j
          if st.clashed then return none
        for j in sctx.st.labelList.getD v2 #[] do
          st := st.addLabel c sctx uNew j
          if st.clashed then return none
        pure (.localNode uNew)
  -- Rewrite all edges of `u` in group `g1` or `g2` to `group := min g1 g2, target := unifiedTarget`
  let gMin := min g1 g2
  let newEdgesU := (st.out[u]!).map fun e =>
    if e.group == g1 || e.group == g2 then { e with group := gMin, target := unifiedTarget } else e
  -- Check `groupCharNoConflict` within `gMin`
  for i in [0:newEdgesU.size] do
    let e1 := newEdgesU[i]!
    if e1.group != gMin then continue
    let s1 := sctx.ix.superRoles.getD e1.role #[]
    for j in [i+1:newEdgesU.size] do
      let e2 := newEdgesU[j]!
      if e2.group != gMin || e1 == e2 then continue
      let s2 := sctx.ix.superRoles.getD e2.role #[]
      for ρ in sctx.ctx.asymIds do
        if s1.contains ρ && s2.contains (sctx.ix.inverse.getD ρ ρ) then return none
      for (a, b) in sctx.ctx.disjIds do
        if s1.contains a && s2.contains b then return none
        if s1.contains (sctx.ix.inverse.getD a a) && s2.contains (sctx.ix.inverse.getD b b) then return none
  st := { st with out := st.out.set! u newEdgesU }
  -- Rebuild `inn` for affected targets
  let mut newInn : Array (Array (Nat × Nat)) := Array.replicate st.rep.size #[]
  for x in [0:st.rep.size] do
    for e in st.out[x]! do
      if let .localNode tgtU := e.target then
        if tgtU < newInn.size then
          newInn := newInn.modify tgtU (·.push (e.role, x))
  st := { st with inn := newInn }
  return some st

inductive SatSearchRes where
  | sat (g : LocalGraph)
  | clashed
  | incomplete
  deriving Inhabited

/-- Find the next unsatisfied obligation in `SatState` and branch/expand with a global step budget. -/
private partial def searchSatAux (c : CoreTBox p) (sctx : V5SearchCtx) (cache : V5SubGraphCache)
    (allowGraft : Bool) (budget : Nat) (s0 : SatState) : SatSearchRes × Nat := Id.run do
  if budget == 0 then return (.incomplete, 0)
  let mut rem := budget - 1
  let s := s0.propagate c sctx
  if s.clashed then return (.clashed, rem)
  let t := c.table
  let m := s.rep.size

  -- Priority 1: Open disjunctions on any local node
  for u in [0:m] do
    let lab := s.labels[u]!
    for j in s.labelList[u]! do
      if let .disj l r := t.nodes.getD j .top then
        if !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
          -- Choose order: prefer non-critical / non-clashed / cached-preferred disjunct first
          let prefRight := match cache.disjPrefRight[j]? with
            | some b => b
            | none =>
              let lGood := match sctx.st.nodeOf[l]? with
                | some v => sctx.satActive.getD v false
                | none => false
              let rGood := match sctx.st.nodeOf[r]? with
                | some v => sctx.satActive.getD v false
                | none => false
              !lGood && rGood
          let (first, second) := if prefRight then (r, l) else (l, r)
          let (r1, rem1) := searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx u first)
          match r1 with
          | .sat g => return (.sat g, rem1)
          | _ =>
            let (r2, rem2) := searchSatAux c sctx cache allowGraft rem1 (s.addLabel c sctx u second)
            match r2 with
            | .sat g => return (.sat g, rem2)
            | .clashed =>
              if let .clashed := r1 then return (.clashed, rem2) else return (.incomplete, rem2)
            | .incomplete => return (.incomplete, rem2)

  -- Priority 2: `.max cnt sRole d` qualifier deciding (`d` vs `¬d`) and merging on local nodes
  for u in [0:m] do
    let lab := s.labels[u]!
    let lo := s.loops[u]!
    let edges := s.out[u]!
    for j in s.labelList[u]! do
      if let .max cnt sRole d := t.nodes.getD j .top then
        -- 2a. Loop qualifier choice
        if lo.contains sRole then
          let dec := lab.contains d || match sctx.dualOf.getD d none with
            | some nd => lab.contains nd | none => false
          if !dec then
            if let some nd := sctx.dualOf.getD d none then
              let (r1, rem1) := searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx u nd)
              match r1 with
              | .sat g => return (.sat g, rem1)
              | _ =>
                let (r2, rem2) := searchSatAux c sctx cache allowGraft rem1 (s.addLabel c sctx u d)
                match r2 with
                | .sat g => return (.sat g, rem2)
                | .clashed =>
                  if let .clashed := r1 then return (.clashed, rem2) else return (.incomplete, rem2)
                | .incomplete => return (.incomplete, rem2)
            else return (.incomplete, rem)
        -- 2b. Outgoing edge qualifier choice
        for e in edges do
          if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
            match e.target with
            | .localNode u' =>
              let tLab := s.labels[u']!
              let dec := tLab.contains d || match sctx.dualOf.getD d none with
                | some nd => tLab.contains nd | none => false
              if !dec then
                if let some nd := sctx.dualOf.getD d none then
                  let (r1, rem1) := searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx u' nd)
                  match r1 with
                  | .sat g => return (.sat g, rem1)
                  | _ =>
                    let (r2, rem2) := searchSatAux c sctx cache allowGraft rem1 (s.addLabel c sctx u' d)
                    match r2 with
                    | .sat g => return (.sat g, rem2)
                    | .clashed =>
                      if let .clashed := r1 then return (.clashed, rem2) else return (.incomplete, rem2)
                    | .incomplete => return (.incomplete, rem2)
                else return (.incomplete, rem)
            | .satNode v =>
              let tLab := sctx.st.labels.getD v {}
              let dec := tLab.contains d || match sctx.dualOf.getD d none with
                | some nd => tLab.contains nd | none => false
              if !dec then
                -- Materialize `.satNode v` in-place so we can decide `¬d` vs `d`!
                match s.materializeSatTarget c sctx u e.group v, sctx.dualOf.getD d none with
                | some (uNew, sMat), some nd =>
                  let (r1, rem1) := searchSatAux c sctx cache allowGraft rem (sMat.addLabel c sctx uNew nd)
                  match r1 with
                  | .sat g => return (.sat g, rem1)
                  | _ =>
                    let (r2, rem2) := searchSatAux c sctx cache allowGraft rem1 (sMat.addLabel c sctx uNew d)
                    match r2 with
                    | .sat g => return (.sat g, rem2)
                    | .clashed =>
                      if let .clashed := r1 then return (.clashed, rem2) else return (.incomplete, rem2)
                    | .incomplete => return (.incomplete, rem2)
                | _, _ => return (.incomplete, rem)
        -- 2c. Merge candidates overflow
        let mc := localMergeCandidates sctx.ix sctx.st s.toLocalGraph u sRole d
        if mc > cnt then
          let mut qualGroups : Array Nat := #[]
          for e in edges do
            if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
              let tLab := match e.target with
                | .localNode u' => s.labels[u']!
                | .satNode v => sctx.st.labels.getD v {}
              if tLab.contains d && !qualGroups.contains e.group then
                qualGroups := qualGroups.push e.group
          if qualGroups.size ≤ 1 then
            return (.clashed, rem)
          let mut allClashed := true
          for aIdx in [0:qualGroups.size] do
            for bIdx in [aIdx+1:qualGroups.size] do
              if rem == 0 then return (.incomplete, 0)
              if let some sMerged := s.mergeEdgeGroups c sctx u qualGroups[aIdx]! qualGroups[bIdx]! then
                let (rM, remM) := searchSatAux c sctx cache allowGraft rem sMerged
                rem := remM
                match rM with
                | .sat g => return (.sat g, rem)
                | .clashed => pure ()
                | .incomplete => allClashed := false
          return (if allClashed then .clashed else .incomplete, rem)
        -- 2d. `maxTightParent` on incoming edges to `u` when `mc == cnt`
        if mc == cnt then
          let invS := sctx.ix.inverse.getD sRole sRole
          for (rIn, pSrc) in s.inn[u]! do
            if (sctx.ix.superRoles.getD rIn #[]).contains invS then
              let pLab := s.labels[pSrc]!
              if pLab.contains d then
                if cnt == 0 then return (.clashed, rem)
                -- Try merging two qualifying groups at `u` so `mc < cnt`
                let mut qualGroups : Array Nat := #[]
                for e in edges do
                  if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
                    let tLab := match e.target with
                      | .localNode u' => s.labels[u']!
                      | .satNode v => sctx.st.labels.getD v {}
                    if tLab.contains d && !qualGroups.contains e.group then
                      qualGroups := qualGroups.push e.group
                if qualGroups.size ≥ 2 then
                  for aIdx in [0:qualGroups.size] do
                    for bIdx in [aIdx+1:qualGroups.size] do
                      if rem == 0 then return (.incomplete, 0)
                      if let some sMerged := s.mergeEdgeGroups c sctx u qualGroups[aIdx]! qualGroups[bIdx]! then
                        let (rM, remM) := searchSatAux c sctx cache allowGraft rem sMerged
                        rem := remM
                        if let .sat g := rM then return (.sat g, rem)
                return (.incomplete, rem)
              match sctx.dualOf.getD d none with
              | some nd =>
                if !pLab.contains nd then
                  return searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx pSrc nd)
              | none => return (.incomplete, rem)

  -- Priority 3: Unwitnessed `.some ρ f` and `.min cnt ρ f` on local nodes
  -- Commit deterministically to the best strategy per existential (no 5-way branching blowup).
  for u in [0:m] do
    let lab := s.labels[u]!
    let lo := s.loops[u]!
    let edges := s.out[u]!
    for j in s.labelList[u]! do
      let need? : Option (Nat × Nat × Nat) := match t.nodes.getD j .top with
        | .some ρ f =>
          let sat := (lo.contains ρ && lab.contains f) ||
            edges.any fun e =>
              (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
              (match e.target with
               | .localNode u' => (s.labels[u']!).contains f
               | .satNode v => (sctx.st.labels.getD v {}).contains f)
          if sat then none else some (ρ, f, 1)
        | .min cnt ρ f =>
          if cnt == 0 then none
          else
            let sat :=
              (cnt == 1 && lo.contains ρ && lab.contains f) ||
              (cnt == 1 && edges.any fun e =>
                (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                (match e.target with
                 | .localNode u' => (s.labels[u']!).contains f
                 | .satNode v => (sctx.st.labels.getD v {}).contains f)) ||
              edges.any fun e => e.role == ρ && e.filler == f && e.count ≥ cnt
            if sat then none else some (ρ, f, cnt)
        | _ => none
      if let some (ρ, f, cnt) := need? then
        if allowGraft then
          -- Strategy A: Canonical `.satNode v` graft via `st.nodeOf[f]`
          if let some v := sctx.st.nodeOf[f]? then
            if let some backNeed := checkSatGraft c sctx s u ρ f cnt v then
              let mut s1 := s.addEdge c sctx u ρ f cnt (.satNode v)
              for g' in backNeed do
                s1 := s1.addLabel c sctx u g'
              return searchSatAux c sctx cache allowGraft rem s1
          -- Strategy B: Scoped `.satNode v` graft via `st.out` of any saturation node whose label `u` carries
          let mut scopedTarget? : Option (Nat × Array Nat) := none
          for k in s.labelList[u]! do
            if scopedTarget?.isSome then break
            if let some vk := sctx.st.nodeOf[k]? then
              for eSt in sctx.st.out.getD vk #[] do
                if eSt.role == ρ && eSt.filler == f then
                  if let some backNeed := checkSatGraft c sctx s u ρ f cnt eSt.target then
                    scopedTarget? := some (eSt.target, backNeed)
                    break
          if let some (vSc, backNeed) := scopedTarget? then
            let mut s1 := s.addEdge c sctx u ρ f cnt (.satNode vSc)
            for g' in backNeed do
              s1 := s1.addLabel c sctx u g'
            return searchSatAux c sctx cache allowGraft rem s1
          -- Strategy C: Inline a cached certified `LocalGraph` from `cache.byNode`
          if let some v := sctx.st.nodeOf[f]? then
            if let some subG := cache.byNode[v]? then
              if let some sInlined := tryInlineSubGraph c sctx s u ρ f cnt subG then
                return searchSatAux c sctx cache allowGraft rem sInlined
          for k in s.labelList[u]! do
            if let some vk := sctx.st.nodeOf[k]? then
              for eSt in sctx.st.out.getD vk #[] do
                if eSt.role == ρ && eSt.filler == f then
                  if let some subG := cache.byNode[eSt.target]? then
                    if let some sInlined := tryInlineSubGraph c sctx s u ρ f cnt subG then
                      return searchSatAux c sctx cache allowGraft rem sInlined
        -- Strategy D: Build seed set for a local witness (check local DAG/cycle reuse first!)
        let sup := sctx.ix.superRoles.getD ρ #[]
        let invR := sctx.ix.inverse.getD ρ ρ
        let invSups := sctx.ix.superRoles.getD invR #[]
        let mut seedSet : Std.HashSet Nat := ({} : Std.HashSet Nat).insert f
        for jj in s.labelList[u]! do
          if let .all ρ' g' := t.nodes.getD jj .top then
            if sup.contains ρ' then seedSet := seedSet.insert g'
        for r in invSups do
          if !sctx.ctx.affSet.contains r then
            for (_, kk) in sctx.ctx.existByRole.getD r #[] do
              seedSet := seedSet.insert kk
        let seedArr := seedSet.toArray.qsort (· < ·)
        -- Check local reuse (blocking): only reuse if immediate propagation doesn't clash
        if let some uOld := s.seedToNode[seedArr]? then
          if uOld < m && (!s.hasNom.getD uOld false || cnt ≤ 1) then
            let sReuse := (s.addEdge c sctx u ρ f cnt (.localNode uOld)).propagate c sctx
            if !sReuse.clashed then
              return searchSatAux c sctx cache allowGraft rem sReuse
        -- Allocate fresh local witness node `uNew`
        if m ≥ 96 then return (.incomplete, rem)
        let (uNew, s1) := s.allocNode c sctx f
        let mut s2 := { s1 with seedToNode := s1.seedToNode.insert seedArr uNew }
        for k in seedArr do
          s2 := s2.addLabel c sctx uNew k
        s2 := s2.addEdge c sctx u ρ f cnt (.localNode uNew)
        return searchSatAux c sctx cache allowGraft rem s2

  -- Priority 4: Unsupported TBox antecedents (`ctx.unsupTBox`)
  for u in [0:m] do
    let lab := s.labels[u]!
    for (lhs, rhs) in sctx.ctx.unsupTBox do
      if !lab.contains rhs then
        let refuted := checkUnsupRefuted c lab (t.nodes.size + 1) lhs
        if !refuted then
          return searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx u rhs)

  -- All obligations satisfied: certify with `checkLocalModel`!
  let g := s.toLocalGraph
  if checkLocalModel c sctx.ix sctx.st sctx.crit sctx.ctx g then
    return (.sat g, rem)
  else
    return (.incomplete, rem)
where
  checkUnsupRefuted (c : CoreTBox p) (lab : Std.HashSet Nat) : Nat → Nat → Bool
    | 0, _ => false
    | fuel + 1, k =>
      if decide (k < c.table.concepts.size) &&
         !isUnsupportedAntecedent c.table (k + 1) k &&
         !lab.contains k then true
      else if k < c.table.nodes.size then
        match c.table.nodes.getD k .top with
        | .conj l r => checkUnsupRefuted c lab fuel l || checkUnsupRefuted c lab fuel r
        | _ => false
      else false

/-- Run fast local completion-graph search for `premises` with a bounded total call budget. -/
def searchSatV5 (c : CoreTBox p) (sctx : V5SearchCtx) (premises : Array Nat)
    (cache : V5SubGraphCache := {}) (budget : Nat := 1500) : SatSearchRes := Id.run do
  if premises.isEmpty then return .incomplete
  let (u0, s0) := SatState.empty.allocNode c sctx premises[0]!
  let mut s := s0
  for k in premises do
    s := s.addLabel c sctx u0 k
  let (res1, _) := searchSatAux c sctx cache true budget s
  match res1 with
  | .sat g => return .sat g
  | .clashed => return .clashed
  | .incomplete =>
    -- Retry once without grafting in case a graft target caused a rare chain/tight conflict
    let (res2, _) := searchSatAux c sctx cache false (min budget 500) s
    return res2

/-! ### 4. Proof-Producing UNSAT Tableau (`proveUnsatV5`) -/

/-- Linear proof step logged during deterministic propagation in `proveUnsatV5`. -/
private inductive PStep where
  | satTransfer (u j : Nat) (ks : Array Nat)
  | addTop (u j : Nat)
  | told (u idx : Nat)
  | conjElim (u j : Nat)
  | conjIntro (u l r k : Nat)
  | disjIntro (u j k : Nat) (isRight : Bool)
  | existIntro (u w ρ f k : Nat)
  | selfIntro (u ρ k : Nat)
  | selfElim (u j ρ : Nat)
  | reflexiveEdge (u idx : Nat)
  | roleSub (u w ρ s : Nat)
  | roleInv (u w ρ : Nat)
  | roleChain (nodes roles : Array Nat) (chainIdx : Nat)
  | existsElim (u j : Nat)
  | allElim (u w j ρ : Nat)
  | nomMerge (u w j : Nat)
  | aboxClass (u idx : Nat)
  | aboxObj (u w idx : Nat)
  | aboxSame (u idx : Nat)
  | aboxData (u idx : Nat) (isNeg : Bool)
  | dataImpliesStep (u j k : Nat)

private def wrapPSteps (steps : Array PStep) (leaf : IntRefute) : IntRefute :=
  steps.foldr (init := leaf) fun step acc =>
    match step with
    | .satTransfer u j ks => .satTransfer u j ks acc
    | .addTop u j => .addTop u j acc
    | .told u idx => .told u idx acc
    | .conjElim u j => .conjElim u j acc
    | .conjIntro u l r k => .conjIntro u l r k acc
    | .disjIntro u j k isR => .disjIntro u j k isR acc
    | .existIntro u w ρ f k => .existIntro u w ρ f k acc
    | .selfIntro u ρ k => .selfIntro u ρ k acc
    | .selfElim u j ρ => .selfElim u j ρ acc
    | .reflexiveEdge u idx => .reflexiveEdge u idx acc
    | .roleSub u w ρ s => .roleSub u w ρ s acc
    | .roleInv u w ρ => .roleInv u w ρ acc
    | .roleChain ns rs ci => .roleChain ns rs ci acc
    | .existsElim u j => .existsElim u j acc
    | .allElim u w j ρ => .allElim u w j ρ acc
    | .nomMerge u w j => .nomMerge u w j acc
    | .aboxClass u idx => .aboxClass u idx acc
    | .aboxObj u w idx => .aboxObj u w idx acc
    | .aboxSame u idx => .aboxSame u idx acc
    | .aboxData u idx isNeg => .aboxData u idx isNeg acc
    | .dataImpliesStep u j k => .dataImpliesStep u j k acc

/-- Proof-search branch state mirroring `RBranch` with indexed lookups for fast rule firing. -/
private structure PState where
  branch : RBranch
  labelLists : Std.HashMap Nat (Array Nat) := {}
  outEdges : Std.HashMap Nat (Array (Nat × Nat)) := {}   -- u ↦ #[(ρ, w)]
  inEdges : Std.HashMap Nat (Array (Nat × Nat)) := {}    -- w ↦ #[(ρ, u)]
  activeNodes : Array Nat := #[0]
  transferred : Std.HashSet (Nat × Nat) := {}
  expanded : Std.HashSet (Nat × Nat) := {}
  nomNodes : Std.HashMap Nat Nat := {}                   -- nomId ↦ canonical node u
  labelQueue : Array (Nat × Nat) := #[]
  qHead : Nat := 0
  clash : Option IntRefute := none

private def PState.init (premises : Array Nat) : PState := Id.run do
  let b := RBranch.ofPremises premises
  let mut ll : Array Nat := #[]
  let mut q : Array (Nat × Nat) := #[]
  let mut seen : Std.HashSet Nat := {}
  for k in premises do
    if !seen.contains k then
      seen := seen.insert k
      ll := ll.push k
      q := q.push (0, k)
  return {
    branch := b
    labelLists := ({} : Std.HashMap Nat (Array Nat)).insert 0 ll
    activeNodes := #[0]
    labelQueue := q
  }

private def PState.addLabelLocal (c : CoreTBox p) (sctx : V5SearchCtx) (ps : PState)
    (u k : Nat) : PState :=
  if ps.clash.isSome || ps.branch.hasLabel u k || u ≥ ps.branch.nextNode then ps
  else
    let b' := ps.branch.addLabel u k
    let ps' : PState := { ps with
      branch := b'
      labelLists := ps.labelLists.alter u fun o => some ((o.getD #[]).push k)
      labelQueue := ps.labelQueue.push (u, k) }
    -- Immediate clash checks
    match c.concept k with
    | .bottom => { ps' with clash := some (.clashBot u k) }
    | _ =>
      match sctx.dualOf.getD k none with
      | some nk =>
        if b'.hasLabel u nk then { ps' with clash := some (.clashDual u k nk) }
        else checkSatClash ps'
      | none => checkSatClash ps'
where
  checkSatClash (ps' : PState) : PState :=
    match sctx.st.nodeOf[k]? with
    | some v =>
      if v < sctx.st.rep.size && sctx.st.clashed.getD v false then
        { ps' with clash := some (.clashSat u k) }
      else ps'
    | none => ps'

private def PState.addEdgeLocal (ps : PState) (ρ u w : Nat) : PState :=
  if ps.clash.isSome || ps.branch.edges.contains (ρ, u, w) then ps
  else
    { ps with
      branch := ps.branch.addEdge ρ u w
      outEdges := ps.outEdges.alter u fun o => some ((o.getD #[]).push (ρ, w))
      inEdges := ps.inEdges.alter w fun o => some ((o.getD #[]).push (ρ, u)) }

private def PState.applyMerge (ps : PState) (keep drop : Nat) : PState := Id.run do
  let b' := ps.branch.mergeNodes keep drop
  let mut ll : Std.HashMap Nat (Array Nat) := {}
  let mut q : Array (Nat × Nat) := #[]
  for (u, s) in b'.labels do
    let arr := s.toArray
    ll := ll.insert u arr
    if u == keep then
      for k in arr do q := q.push (keep, k)
  let mut outE : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut inE : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for (ρ, u, w) in b'.edges do
    outE := outE.alter u fun o => some ((o.getD #[]).push (ρ, w))
    inE := inE.alter w fun o => some ((o.getD #[]).push (ρ, u))
  let mut clash : Option IntRefute := none
  if b'.negs.contains (keep, keep) then
    clash := some (.clashNeqSelf keep)
  let act := ps.activeNodes.filter (· != drop)
  let mut nomN : Std.HashMap Nat Nat := {}
  for (j, u) in ps.nomNodes do
    nomN := nomN.insert j (if u == drop then keep else u)
  return {
    branch := b', labelLists := ll, outEdges := outE, inEdges := inE,
    activeNodes := act, transferred := ps.transferred, expanded := ps.expanded,
    nomNodes := nomN, labelQueue := q, qHead := 0, clash
  }

/-- Check edge clashes (`irref`, `asym`, `disj`, `selfNeg`, `negObj`) after adding `(ρ, u, w)`. -/
private def checkEdgeClashes (c : CoreTBox p) (sctx : V5SearchCtx) (ps : PState)
    (ρ u w : Nat) : Option IntRefute := Id.run do
  if u == w then
    if let some idx := sctx.irrefByRole[ρ]? then
      return some (.clashIrref u idx)
    for j in ps.labelLists.getD u #[] do
      if let .atom (.self r false) := c.table.nodes.getD j .top then
        if c.table.lookupRole r == some ρ then
          return some (.clashSelfNeg u j ρ)
  if let some idx := sctx.asymByRole[ρ]? then
    if ps.branch.edges.contains (ρ, w, u) then
      return some (.clashAsym u w idx)
  for (other, idx, isSecond) in sctx.disjByRole.getD ρ #[] do
    if ps.branch.edges.contains (other, u, w) then
      let _ := isSecond
      return some (.clashDisj u w idx)
  for (ja, jb, idx) in sctx.negObjByRole.getD ρ #[] do
    if ps.branch.hasLabel u ja && ps.branch.hasLabel w jb then
      return some (.clashNegObj u w idx)
  return none

private instance : Inhabited PState := ⟨{ branch := {} }⟩

/-- Propagate deterministic rules in `PState`, returning `(newState, loggedSteps)`. -/
private partial def PState.propagate (c : CoreTBox p) (sctx : V5SearchCtx) (ps0 : PState) :
    PState × Array PStep := Id.run do
  let t := c.table
  let mut ps := ps0
  let mut steps : Array PStep := #[]

  -- Helper closure-free edge addition with superRole + inverse closure
  let addEdgeClosed := fun (ps : PState) (steps : Array PStep) (ρ u w : Nat) => Id.run do
    let mut ps := ps
    let mut steps := steps
    if ps.clash.isSome then return (ps, steps)
    let mut newEdges : Array (Nat × Nat × Nat) := #[]
    if !ps.branch.edges.contains (ρ, u, w) then
      ps := ps.addEdgeLocal ρ u w
      newEdges := newEdges.push (ρ, u, w)
    for sup in sctx.ix.superRoles.getD ρ #[] do
      if !ps.branch.edges.contains (sup, u, w) then
        ps := ps.addEdgeLocal sup u w
        steps := steps.push (.roleSub u w ρ sup)
        newEdges := newEdges.push (sup, u, w)
    if ρ < t.roles.size then
      let invR := sctx.ix.inverse.getD ρ ρ
      if !ps.branch.edges.contains (invR, w, u) then
        ps := ps.addEdgeLocal invR w u
        steps := steps.push (.roleInv u w ρ)
        newEdges := newEdges.push (invR, w, u)
        for sup in sctx.ix.superRoles.getD invR #[] do
          if !ps.branch.edges.contains (sup, w, u) then
            ps := ps.addEdgeLocal sup w u
            steps := steps.push (.roleSub w u invR sup)
            newEdges := newEdges.push (sup, w, u)
    -- Check clashes and fire `.all`, `selfIntro`, `existIntro` on all newly added edges
    for (rE, x, y) in newEdges do
      if let some cl := checkEdgeClashes c sctx ps rE x y then
        return ({ ps with clash := some cl }, steps)
      -- Forward `.all` on `x`
      for j in ps.labelLists.getD x #[] do
        if let .all ρ' g' := t.nodes.getD j .top then
          if (sctx.ix.superRoles.getD rE #[]).contains ρ' && !ps.branch.hasLabel y g' then
            ps := ps.addLabelLocal c sctx y g'
            steps := steps.push (.allElim x y j rE)
            if ps.clash.isSome then return (ps, steps)
      -- `selfIntro` when `x == y`
      if x == y then
        for k in sctx.ctx.selfByRole.getD rE #[] do
          if !ps.branch.hasLabel x k then
            ps := ps.addLabelLocal c sctx x k
            steps := steps.push (.selfIntro x rE k)
            if ps.clash.isSome then return (ps, steps)
      -- `existIntro` onto `x` from `y`'s labels
      for (f, k) in sctx.ctx.existByRole.getD rE #[] do
        if ps.branch.hasLabel y f && !ps.branch.hasLabel x k then
          ps := ps.addLabelLocal c sctx x k
          steps := steps.push (.existIntro x y rE f k)
          if ps.clash.isSome then return (ps, steps)
    return (ps, steps)

  -- Seed `top` and reflexive loops on active nodes that don't have them yet
  if let some topJ := sctx.topId then
    for u in ps.activeNodes do
      if !ps.branch.hasLabel u topJ then
        ps := ps.addLabelLocal c sctx u topJ
        steps := steps.push (.addTop u topJ)
        if ps.clash.isSome then return (ps, steps)
  for u in ps.activeNodes do
    for (rRef, idxRef) in sctx.refArr do
      if !ps.branch.edges.contains (rRef, u, u) then
        steps := steps.push (.reflexiveEdge u idxRef)
        let (ps1, steps1) := addEdgeClosed ps steps rRef u u
        ps := ps1; steps := steps1
        if ps.clash.isSome then return (ps, steps)

  while ps.clash.isNone && ps.qHead < ps.labelQueue.size do
    let (u, j) := ps.labelQueue[ps.qHead]!
    ps := { ps with qHead := ps.qHead + 1 }
    if !ps.branch.hasLabel u j then continue

    -- 0. Check clash on initial premises (bot / dual / sat)
    match c.concept j with
    | .bottom => return ({ ps with clash := some (.clashBot u j) }, steps)
    | _ => pure ()
    if let some nj := sctx.dualOf.getD j none then
      if ps.branch.hasLabel u nj then
        return ({ ps with clash := some (.clashDual u j nj) }, steps)
    if let some v := sctx.st.nodeOf[j]? then
      if v < sctx.st.rep.size && sctx.st.clashed.getD v false then
        return ({ ps with clash := some (.clashSat u j) }, steps)

    -- 1. Saturation transfer (`satTransfer`)
    if !ps.transferred.contains (u, j) then
      ps := { ps with transferred := ps.transferred.insert (u, j) }
      if let some v := sctx.st.nodeOf[j]? then
        if v < sctx.st.rep.size then
          let mut ks : Array Nat := #[]
          for k in sctx.st.labelList.getD v #[] do
            if !ps.branch.hasLabel u k then ks := ks.push k
          if !ks.isEmpty then
            steps := steps.push (.satTransfer u j ks)
            for k in ks do
              ps := ps.addLabelLocal c sctx u k
              if ps.clash.isSome then return (ps, steps)

    -- 2. Concept structural rules
    match t.nodes.getD j .top with
    | .conj l r =>
      if !ps.branch.hasLabel u l || !ps.branch.hasLabel u r then
        steps := steps.push (.conjElim u j)
        ps := ps.addLabelLocal c sctx u l
        if ps.clash.isSome then return (ps, steps)
        ps := ps.addLabelLocal c sctx u r
        if ps.clash.isSome then return (ps, steps)
    | .all ρ' g' =>
      for (rE, y) in ps.outEdges.getD u #[] do
        if (sctx.ix.superRoles.getD rE #[]).contains ρ' && !ps.branch.hasLabel y g' then
          steps := steps.push (.allElim u y j rE)
          ps := ps.addLabelLocal c sctx y g'
          if ps.clash.isSome then return (ps, steps)
    | .atom (.self r true) =>
      if let some ρ := t.lookupRole r then
        if !ps.branch.edges.contains (ρ, u, u) then
          steps := steps.push (.selfElim u j ρ)
          let (ps1, steps1) := addEdgeClosed ps steps ρ u u
          ps := ps1; steps := steps1
          if ps.clash.isSome then return (ps, steps)
    | .atom (.self r false) =>
      if let some ρ := t.lookupRole r then
        if ps.branch.edges.contains (ρ, u, u) then
          return ({ ps with clash := some (.clashSelfNeg u j ρ) }, steps)
    | .atom (.nom _ true) =>
      -- ABox rules on nominal `j`
      for (jb, idx) in sctx.diffIndByNom.getD j #[] do
        if ps.branch.hasLabel u jb then
          return ({ ps with clash := some (.clashDiffInd u idx) }, steps)
      for (jc, idx) in sctx.classAssByNom.getD j #[] do
        if !ps.branch.hasLabel u jc then
          steps := steps.push (.aboxClass u idx)
          ps := ps.addLabelLocal c sctx u jc
          if ps.clash.isSome then return (ps, steps)
      for (jb, idx) in sctx.sameIndByNom.getD j #[] do
        if !ps.branch.hasLabel u jb then
          steps := steps.push (.aboxSame u idx)
          ps := ps.addLabelLocal c sctx u jb
          if ps.clash.isSome then return (ps, steps)
      for (jd, idx, isNeg) in sctx.dataAssByNom.getD j #[] do
        if !ps.branch.hasLabel u jd then
          steps := steps.push (.aboxData u idx isNeg)
          ps := ps.addLabelLocal c sctx u jd
          if ps.clash.isSome then return (ps, steps)
      -- Nominal merge if another node already carries `j`
      match ps.nomNodes[j]? with
      | some uPrev =>
        if uPrev != u && ps.branch.hasLabel uPrev j then
          steps := steps.push (.nomMerge uPrev u j)
          ps := ps.applyMerge uPrev u
          if ps.clash.isSome then return (ps, steps)
      | none =>
        ps := { ps with nomNodes := ps.nomNodes.insert j u }
    | _ => pure ()

    -- 3. TBox told / conjIntro / disjIntro
    for (rhs, idx) in sctx.tboxByLhs.getD j #[] do
      if !ps.branch.hasLabel u rhs then
        steps := steps.push (.told u idx)
        ps := ps.addLabelLocal c sctx u rhs
        if ps.clash.isSome then return (ps, steps)
    for (r, k) in sctx.ctx.conjByL.getD j #[] do
      if ps.branch.hasLabel u r && !ps.branch.hasLabel u k then
        steps := steps.push (.conjIntro u j r k)
        ps := ps.addLabelLocal c sctx u k
        if ps.clash.isSome then return (ps, steps)
    for (l, k) in sctx.conjByR.getD j #[] do
      if ps.branch.hasLabel u l && !ps.branch.hasLabel u k then
        steps := steps.push (.conjIntro u l j k)
        ps := ps.addLabelLocal c sctx u k
        if ps.clash.isSome then return (ps, steps)
    for (k, isR) in sctx.disjByArgDir.getD j #[] do
      if !ps.branch.hasLabel u k then
        steps := steps.push (.disjIntro u j k isR)
        ps := ps.addLabelLocal c sctx u k
        if ps.clash.isSome then return (ps, steps)

    -- 4. Incoming-edge `existIntro` when `u` gained label `j`
    for (rIn, pSrc) in ps.inEdges.getD u #[] do
      for (f, k) in sctx.ctx.existByRole.getD rIn #[] do
        if f == j && !ps.branch.hasLabel pSrc k then
          steps := steps.push (.existIntro pSrc u rIn j k)
          ps := ps.addLabelLocal c sctx pSrc k
          if ps.clash.isSome then return (ps, steps)

    -- 5. Positive data antecedent implication
    if sctx.isDataId.getD j false then
      if let some low := sctx.dataLowerArr.getD j none then
        for k in sctx.ctx.dataAnte do
          if !ps.branch.hasLabel u k then
            if dataImplies p low (c.concept k) == some true then
              steps := steps.push (.dataImpliesStep u j k)
              ps := ps.addLabelLocal c sctx u k
              if ps.clash.isSome then return (ps, steps)

  if ps.clash.isSome then return (ps, steps)

  -- 6. Role chains (fire 2-step / k-step chains when edges exist)
  if !c.chains.isEmpty && !ps.branch.edges.isEmpty then
    let mut firedChain := false
    for ci in [0:c.chains.size] do
      let ch := c.chains[ci]!
      if ch.body.size == 2 then
        let r0 := ch.body[0]!
        let r1 := ch.body[1]!
        for u in ps.activeNodes do
          for (e0, mid) in ps.outEdges.getD u #[] do
            if e0 == r0 then
              for (e1, w) in ps.outEdges.getD mid #[] do
                if e1 == r1 && !ps.branch.edges.contains (ch.head, u, w) then
                  steps := steps.push (.roleChain #[u, mid, w] #[r0, r1] ci)
                  let (ps1, steps1) := addEdgeClosed ps steps ch.head u w
                  ps := ps1; steps := steps1
                  firedChain := true
                  if ps.clash.isSome then return (ps, steps)
    if firedChain then
      let (ps2, steps2) := ps.propagate c sctx
      return (ps2, steps ++ steps2)

  -- 7. Data CSP clash check on nodes with data concepts
  for u in ps.activeNodes do
    let mut js : Array Nat := #[]
    for j in ps.labelLists.getD u #[] do
      if sctx.isDataId.getD j false then js := js.push j
    if !js.isEmpty then
      let ds := js.toList.map c.concept
      let csp := mkSubjectsDataCSP p [(0, ds)] []
      if csp.isSROIQD && (solveDataCSP csp).isNone then
        return ({ ps with clash := some (.clashData u js) }, steps)

  return (ps, steps)

/-- Exact proof-producing tableau search for UNSAT (`IntRefute`) with global call budget. -/
private partial def proveUnsatAux (c : CoreTBox p) (sctx : V5SearchCtx)
    (budget : Nat) (ps0 : PState) : Option IntRefute × Nat := Id.run do
  if budget == 0 then return (none, 0)
  let mut rem := budget - 1
  let (ps, steps) := ps0.propagate c sctx
  if let some cl := ps.clash then
    return (some (wrapPSteps steps cl), rem)
  let t := c.table

  -- Priority 1: `.max cnt sRole d` qualifier choice & merge
  for u in ps.activeNodes do
    for j in ps.labelLists.getD u #[] do
      if let .max cnt sRole d := t.nodes.getD j .top then
        let mut sNeighbors : Array (Nat × Nat) := #[]
        let mut seenW : Std.HashSet Nat := {}
        for (rE, w) in ps.outEdges.getD u #[] do
          if (sctx.ix.superRoles.getD rE #[]).contains sRole && !seenW.contains w then
            seenW := seenW.insert w
            sNeighbors := sNeighbors.push (w, rE)
        -- 1a. Decide `d` vs `¬d` on any undecided `sRole`-neighbor
        for (w, _) in sNeighbors do
          let hasD := ps.branch.hasLabel w d
          let hasNegD := match sctx.dualOf.getD d none with
            | some nd => ps.branch.hasLabel w nd | none => false
          if !hasD && !hasNegD then
            if let some nd := sctx.dualOf.getD d none then
              let (pfPos?, rem1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx w d)
              let some pfPos := pfPos? | return (none, rem1)
              let (pfNeg?, rem2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx w nd)
              let some pfNeg := pfNeg? | return (none, rem2)
              return (some (wrapPSteps steps (.choose w d nd pfPos pfNeg)), rem2)
        -- 1b. If `cnt + 1` qualified neighbors exist, apply `maxMerge`
        let mut qualW : Array Nat := #[]
        let mut qualR : Array Nat := #[]
        for (w, rE) in sNeighbors do
          if ps.branch.hasLabel w d then
            qualW := qualW.push w
            qualR := qualR.push rE
        if qualW.size ≥ cnt + 1 then
          let ws := qualW.extract 0 (cnt + 1)
          let rs := qualR.extract 0 (cnt + 1)
          let mut brs : List (Nat × Nat × IntRefute) := []
          for aIdx in [0:ws.size] do
            for bIdx in [aIdx+1:ws.size] do
              let wa := ws[aIdx]!
              let wb := ws[bIdx]!
              if !ps.branch.negs.contains (wa, wb) && !ps.branch.negs.contains (wb, wa) then
                let psM := ps.applyMerge wa wb
                let (pfM?, remM) := proveUnsatAux c sctx rem psM
                rem := remM
                let some pfM := pfM? | return (none, rem)
                brs := (wa, wb, pfM) :: brs
          return (some (wrapPSteps steps (.maxMerge u j ws rs brs)), rem)

  -- Priority 2: Open disjunctions
  for u in ps.activeNodes do
    for j in ps.labelLists.getD u #[] do
      if let .disj l r := t.nodes.getD j .top then
        if !ps.branch.hasLabel u l && !ps.branch.hasLabel u r then
          let (pfL?, rem1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u l)
          let some pfL := pfL? | return (none, rem1)
          -- Dependency-directed backjump: if `pfL` already checks on `ps.branch`, skip `r`!
          if checkIntRefute c sctx.ix sctx.st ps.branch pfL then
            return (some (wrapPSteps steps pfL), rem1)
          let (pfR?, rem2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u r)
          let some pfR := pfR? | return (none, rem2)
          if checkIntRefute c sctx.ix sctx.st ps.branch pfR then
            return (some (wrapPSteps steps pfR), rem2)
          return (some (wrapPSteps steps (.disjElim u j pfL pfR)), rem2)

  -- Priority 3: Unexpanded `.some ρ f` / `.min cnt ρ f`
  for u in ps.activeNodes do
    for j in ps.labelLists.getD u #[] do
      if ps.expanded.contains (u, j) then continue
      let needCnt? : Option (Nat × Nat × Nat) := match t.nodes.getD j .top with
        | .some ρ f =>
          let sat := (ps.outEdges.getD u #[]).any fun (rE, w) =>
            (sctx.ix.superRoles.getD rE #[]).contains ρ && ps.branch.hasLabel w f
          if sat then none else some (ρ, f, 1)
        | .min cnt ρ f =>
          if cnt == 0 then none
          else if cnt == 1 then
            let sat := (ps.outEdges.getD u #[]).any fun (rE, w) =>
              (sctx.ix.superRoles.getD rE #[]).contains ρ && ps.branch.hasLabel w f
            if sat then none else some (ρ, f, 1)
          else some (ρ, f, cnt)
        | _ => none
      if let some (ρ, f, cnt) := needCnt? then
        if ps.branch.nextNode + cnt > 48 then return (none, rem)
        let base := ps.branch.nextNode
        let b' := ps.branch.addMinWitnesses u ρ f cnt
        let mut ps' : PState := { ps with
          branch := b'
          expanded := ps.expanded.insert (u, j) }
        let mut steps' := steps.push (.existsElim u j)
        for idx in [0:cnt] do
          let w := base + idx
          ps' := { ps' with
            activeNodes := ps'.activeNodes.push w
            labelLists := ps'.labelLists.insert w #[f]
            outEdges := ps'.outEdges.alter u fun o => some ((o.getD #[]).push (ρ, w))
            inEdges := ps'.inEdges.alter w fun o => some ((o.getD #[]).push (ρ, u))
            labelQueue := ps'.labelQueue.push (w, f) }
          for sup in sctx.ix.superRoles.getD ρ #[] do
            if !ps'.branch.edges.contains (sup, u, w) then
              ps' := ps'.addEdgeLocal sup u w
              steps' := steps'.push (.roleSub u w ρ sup)
          if ρ < t.roles.size then
            let invR := sctx.ix.inverse.getD ρ ρ
            if !ps'.branch.edges.contains (invR, w, u) then
              ps' := ps'.addEdgeLocal invR w u
              steps' := steps'.push (.roleInv u w ρ)
              for sup in sctx.ix.superRoles.getD invR #[] do
                if !ps'.branch.edges.contains (sup, w, u) then
                  ps' := ps'.addEdgeLocal sup w u
                  steps' := steps'.push (.roleSub w u invR sup)
          for jAll in ps'.labelLists.getD u #[] do
            if let .all ρ' g' := t.nodes.getD jAll .top then
              if (sctx.ix.superRoles.getD ρ #[]).contains ρ' && !ps'.branch.hasLabel w g' then
                ps' := ps'.addLabelLocal c sctx w g'
                steps' := steps'.push (.allElim u w jAll ρ)
                if let some cl := ps'.clash then
                  return (some (wrapPSteps steps' cl), rem)
        let (pf?, rem1) := proveUnsatAux c sctx rem ps'
        return (pf?.map (wrapPSteps steps'), rem1)

  return (none, rem)

/-- Run the proof-producing UNSAT tableau and certify the resulting `IntRefute`. -/
def proveUnsatV5 (c : CoreTBox p) (sctx : V5SearchCtx) (premises : Array Nat)
    (budget : Nat := 1500) : Option IntRefute :=
  let ps0 := PState.init premises
  match (proveUnsatAux c sctx budget ps0).1 with
  | some pf =>
    if checkIntRefuteRoot c sctx.ix sctx.st premises pf then some pf else none
  | none => none

/-! ### 5. Unified Entry Point & Cache Warm-Up -/

/-- Solve a query `premises` over `(c, sctx)` with certified output:
    - `.sat g` implies `checkLocalModel c sctx.ix sctx.st sctx.crit sctx.ctx g = true`
    - `.unsat pf` implies `checkIntRefuteRoot c sctx.ix sctx.st premises pf = true`
    - `.unknown` means neither succeeded within budget (caller falls back safely). -/
def solveV5 (c : CoreTBox p) (sctx : V5SearchCtx) (premises : Array Nat)
    (cache : V5SubGraphCache := {}) (satBudget : Nat := 1500) (unsatBudget : Nat := 1500) : V5Result :=
  match searchSatV5 c sctx premises cache satBudget with
  | .sat g => .sat g
  | .clashed =>
    match proveUnsatV5 c sctx premises unsatBudget with
    | some pf => .unsat pf
    | none => .unknown
  | .incomplete =>
    match proveUnsatV5 c sctx premises unsatBudget with
    | some pf => .unsat pf
    | none => .unknown

/-- Warm `V5SubGraphCache` by pre-solving directly critical saturation nodes bottom-up
    (and recording winning disjunct preferences). Runs up to 4 bottom-up passes so multi-level
    critical DAGs get fully cached for O(1) subgraph inlining. -/
def warmV5Cache (c : CoreTBox p) (sctx : V5SearchCtx) (maxNodes : Nat := 256) : V5SubGraphCache := Id.run do
  let n := sctx.st.rep.size
  let t := c.table
  let mut cache : V5SubGraphCache := {}
  let mut solvedCount := 0
  for pass in [0:4] do
    let mut progress := false
    for v in [0:n] do
      if solvedCount ≥ maxNodes then break
      if !sctx.crit.getD v false || sctx.st.clashed.getD v false || cache.byNode.contains v then continue
      -- Passes 0..2: solve nodes whose critical children are already cached; pass 3: solve remaining roots
      let ready := pass == 3 || !(sctx.st.out.getD v #[]).any fun e =>
        sctx.crit.getD e.target false && !sctx.st.clashed.getD e.target false && !cache.byNode.contains e.target
      if !ready then continue
      let repJ := sctx.st.rep.getD v 0
      let seed := sctx.st.labelList.getD v #[]
      let premises := if seed.isEmpty then #[repJ] else seed
      match searchSatV5 c sctx premises cache 300 with
      | .sat g =>
        let lab0 := g.labels.getD 0 {}
        let mut pref := cache.disjPrefRight
        for j in g.labelList.getD 0 #[] do
          if let .disj l r := t.nodes.getD j .top then
            if !pref.contains j then
              if lab0.contains r && !lab0.contains l then
                pref := pref.insert j true
              else if lab0.contains l then
                pref := pref.insert j false
        let byN := if g.rep.size ≤ 24 then cache.byNode.insert v g else cache.byNode
        cache := { byNode := byN, disjPrefRight := pref }
        solvedCount := solvedCount + 1
        progress := true
      | _ => pure ()
    if !progress || solvedCount ≥ maxNodes then break
  return cache

end Sabrina.OWL2.SatGraph.V5
