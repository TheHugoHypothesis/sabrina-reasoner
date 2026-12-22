import Sabrina.Engines.Hypertableau.SatDelegate
import Sabrina.Observability.Trace

/-! # E-HYP: Hypertableau Search with Backjumping and Proof / Model Emission

    Untrusted HermiT-style hypertableau search over `ClauseBase` and `HState` (`Nat` IDs only):
    - Priority 1: Deterministic propagation (`satTransfer`, `conjElim`, Horn/clash DL-clauses,
      `selfElim`, `roleSub`, `roleInv`, `roleChain`, `allElim`, `nomMerge`, clash checks).
    - Priority 2: Disjunctive DL-clauses and `.disj` nodes (smallest head first) with
      **dependency-directed backjumping** via `DepSet`.
    - Priority 3: Equality/cardinality merges (`≤m ρ.f` pigeonhole → `IntRefute.maxMerge`).
    - Priority 4: Existentials (`∃ρ.f` / `≥n ρ.f`) with **anywhere blocking**.

    Soundness requires ZERO new kernel proofs:
    - Refutations emit `IntRefute` checked by `Kernel.RefutationCheck.checkIntRefuteRoot`.
    - Open blocked completion graphs extract to `LocalGraph` checked by
      `Kernel.LocalModelCheck.checkLocalModel`.
-/

namespace Sabrina.OWL2.Hypertableau

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Coupled

/-! ### 1. Search Result & Budget -/

/-- Outcome of a hypertableau branch. -/
inductive HypResult where
  /-- Closed branch with `IntRefute` proof, clash dependency set, and structural-step dependency set. -/
  | closed (proof : IntRefute) (deps : DepSet) (allocDeps : DepSet := DepSet.empty)
  /-- Open, saturated, anywhere-blocked completion graph extracted as `LocalGraph`. -/
  | openGraph (graph : LocalGraph)
  /-- Budget exhausted or unsupported rule (incomplete, never unsound). -/
  | unknown (reason : String := "") (nodes : Nat := 0) (visits : Nat := 0)
  deriving Inhabited

/-- Search parameters for `E-HYP`. -/
structure HypParams where
  maxNodes : Nat := 512
  maxVisits : Nat := 50000
  pairwiseBlocking : Bool := true
  useSatTransfer : Bool := true
  deriving Inhabited

private structure SearchCtx where
  cb : ClauseBase
  st : State
  stSat : State
  critSat : Array Bool
  ctxSat? : Option LocalCertCtx := none
  satCands? : Option (Nat → Array Nat) := none
  params : HypParams
  hasInverses : Bool

private structure SearchBudget where
  visits : Nat := 0
  disjBranches : Nat := 0
  chooseBranches : Nat := 0
  existSteps : Nat := 0
  backjumps : Nat := 0
  deriving Inhabited

/-! ### 2. Clash Detection -/

/-- O(1) incremental clash check for a newly-popped label `k` on canonical node `ru`. -/
private def checkLabelClash (ctx : SearchCtx) (s : HState) (ru k : Nat) (dK : DepSet) :
    Option (IntRefute × DepSet) := Id.run do
  let cb := ctx.cb
  if cb.isBot.getD k false then
    return some (.clashBot ru k, dK)
  let lset := s.labels.getD ru {}
  match cb.dualOf.getD k none with
  | some dualK =>
    if lset.contains dualK then
      return some (.clashDual ru k dualK, DepSet.union dK (s.labelDep ru dualK))
  | none => pure ()
  match cb.negSelfInfo.getD k none with
  | some ρ =>
    if s.hasEdge ρ ru ru then
      return some (.clashSelfNeg ru k ρ, DepSet.union dK (s.edgeDep ρ ru ru))
  | none => pure ()
  if ctx.params.useSatTransfer then
    match ctx.st.nodeOf[k]? with
    | some v =>
      if v < ctx.st.rep.size && ctx.st.clashed.getD v false then
        return some (.clashSat ru k, dK)
    | none => pure ()
  for (otherNom, idx) in cb.diffIndByNom.getD k #[] do
    if lset.contains otherNom then
      return some (.clashDiffInd ru idx, DepSet.union dK (s.labelDep ru otherNom))
  return none

private def checkNodeClash (ctx : SearchCtx) (s : HState) (u : Nat) : Option (IntRefute × DepSet) := Id.run do
  let cb := ctx.cb
  let ru := s.find u
  -- Self-inequality clash
  if s.negs.contains (ru, ru) then
    return some (.clashNeqSelf ru, s.negDep ru ru)
  let ls := s.labelList.getD ru #[]
  let lset := s.labels.getD ru {}
  for j in ls do
    let dJ := s.labelDep ru j
    -- `⊥` clash
    if cb.isBot.getD j false then
      return some (.clashBot ru j, dJ)
    -- Dual clash `(j, ¬j)`
    match cb.dualOf.getD j none with
    | some k =>
      if lset.contains k then
        return some (.clashDual ru j k, DepSet.union dJ (s.labelDep ru k))
    | none => pure ()
    -- Negated self clash `(¬∃ρ.Self)` with `ρ(u, u)`
    match cb.negSelfInfo.getD j none with
    | some ρ =>
      if s.hasEdge ρ ru ru then
        return some (.clashSelfNeg ru j ρ, DepSet.union dJ (s.edgeDep ρ ru ru))
    | none => pure ()
    -- Saturation clash: `st.clashed[st.nodeOf[j]]`
    if ctx.params.useSatTransfer then
      match ctx.st.nodeOf[j]? with
      | some v =>
        if v < ctx.st.rep.size && ctx.st.clashed.getD v false then
          return some (.clashSat ru j, dJ)
      | none => pure ()
    -- DifferentIndividuals clash
    for (otherNom, idx) in cb.diffIndByNom.getD j #[] do
      if lset.contains otherNom then
        return some (.clashDiffInd ru idx, DepSet.union dJ (s.labelDep ru otherNom))
  return none

private def checkEdgeClash (ctx : SearchCtx) (s : HState) (ρ u w : Nat) : Option (IntRefute × DepSet) := Id.run do
  let cb := ctx.cb
  let ru := s.find u
  let rw := s.find w
  let dE := s.edgeDep ρ ru rw
  -- Irreflexive role clash
  if ru == rw then
    match cb.irreflexive.getD ρ none with
    | some idx => return some (.clashIrref ru idx, dE)
    | none => pure ()
  -- Asymmetric role clash
  match cb.asymmetric.getD ρ none with
  | some idx =>
    if s.hasEdge ρ rw ru then
      return some (.clashAsym ru rw idx, DepSet.union dE (s.edgeDep ρ rw ru))
  | none => pure ()
  -- Disjoint role clash
  for (other, idx) in cb.disjointRoles.getD ρ #[] do
    if s.hasEdge other ru rw then
      return some (.clashDisj ru rw idx, DepSet.union dE (s.edgeDep other ru rw))
  -- NegativeObjectPropertyAssertion clash
  for (ja, jb, idx) in cb.negObjByRole.getD ρ #[] do
    if s.hasLabel ru ja && s.hasLabel rw jb then
      let d := DepSet.union dE (DepSet.union (s.labelDep ru ja) (s.labelDep rw jb))
      return some (.clashNegObj ru rw idx, d)
  return none

/-! ### 3. Deterministic Propagation & Hyperresolution (Priority 1) -/

/-- Helper: check if every concept in `body` holds at node `u`, returning their unioned `DepSet`. -/
private def matchBody (s : HState) (u : Nat) (body : Array Nat) : Option DepSet := Id.run do
  let lset := s.labels.getD u {}
  let mut deps := DepSet.empty
  for k in body do
    if !lset.contains k then return none
    deps := DepSet.union deps (s.labelDep u k)
  return some deps

/-- Record a `conjIntro` proof step only if `conjId` is missing at `u` and both `l, r` are present. -/
private def tryConjIntro (cb : ClauseBase) (s : HState) (u l r conjId : Nat) : HState × Bool :=
  let _ := cb
  if s.hasLabel u l && s.hasLabel u r && !s.hasLabel u conjId then
    let d := DepSet.union (s.labelDep u l) (s.labelDep u r)
    let (s1, added) := s.addLabel u conjId d
    if added then (s1.pushStep (.conjIntro u l r conjId) d, true) else (s1, false)
  else (s, false)

/-- Ensure all flattened conjuncts of `lhs` are materialized via `conjIntro` before firing `told`. -/
private partial def ensureConjMaterialized (cb : ClauseBase) (s : HState) (u k : Nat) : HState :=
  match cb.conjInfo.getD k none with
  | some (l, r) =>
    let s1 := ensureConjMaterialized cb s u l
    let s2 := ensureConjMaterialized cb s1 u r
    (tryConjIntro cb s2 u l r k).1
  | none => s

/-- Emit deterministic Horn / clash hyperresolution for every matching DL-clause watching `(u, k)`. -/
private def propagateClauses (ctx : SearchCtx) (s0 : HState) (u k : Nat) :
    HState × Option (IntRefute × DepSet) := Id.run do
  let cb := ctx.cb
  let mut s := s0
  let fireOne := fun (st : HState) (clId : Nat) =>
    let cl := cb.clauses[clId]!
    if st.clauseFired.contains (u, clId) then (st, none)
    else
      match matchBody st u cl.bodyConcepts with
      | none => (st, none)
      | some bodyDeps =>
        -- Already satisfied if any head concept is present.
        let lset := st.labels.getD u {}
        if cl.headDisj.any (fun h => lset.contains h) then
          ((st.markClauseFired u clId).1, none)
        else if cl.headDisj.isEmpty then
          -- Immediate clash clause `⋀ body → ⊥` (only when `rhs` itself is `⊥` so `.told` adds `⊥`).
          match cl.origin with
          | .tbox ti lhs rhs =>
            let st1 := ensureConjMaterialized cb st u lhs
            let (st1', _) := st1.markClauseFired u clId
            let st2 := st1'.pushStep (.told u ti) bodyDeps
            let (st3, _) := st2.addLabel u rhs bodyDeps
            if cb.isBot.getD rhs false then
              (st3, some (.clashBot u rhs, bodyDeps))
            else
              (st3, none)
          | _ => (st, none)
        else if cl.headDisj.size == 1 then
          -- Deterministic Horn clause `⋀ body → head` (`addLabel u rhs` so `HState` matches `.told`).
          let h := cl.headDisj[0]!
          match cl.origin with
          | .tbox ti lhs rhs =>
            let st1 := ensureConjMaterialized cb st u lhs
            let (st2, _) := st1.markClauseFired u clId
            let st3 := st2.pushStep (.told u ti) bodyDeps
            let target := if h == rhs then h else rhs
            let (st4, _) := st3.addLabel u target bodyDeps
            (st4, none)
          | _ => (st, none)
        else
          -- Disjunctive clause: left for Priority 2 branching.
          (st, none)

  -- Fast path: unit-body Horn clauses first.
  for clId in cb.unitHornByConcept.getD k #[] do
    let (s', cl?) := fireOne s clId
    s := s'
    if cl?.isSome then return (s, cl?)

  -- Multi-body absorbed clauses watching `k`.
  for clId in cb.watchByConcept.getD k #[] do
    let (s', cl?) := fireOne s clId
    s := s'
    if cl?.isSome then return (s, cl?)

  return (s, none)

/-- Fast-check a role chain `ch` starting at any occurrence of the new edge `(ρ, u, w)` at
    position `pos`, emitting `.roleChain` facts when the chain matches. -/
private partial def matchChainSuffix (s : HState) (body : Array Nat) (pos : Nat)
    (cur : Nat) (nodes : Array Nat) (accDep : DepSet) : Array (Array Nat × DepSet) :=
  if pos ≥ body.size then
    #[(nodes, accDep)]
  else
    let r := body[pos]!
    Id.run do
      let mut out : Array (Array Nat × DepSet) := #[]
      for (er, nxt0) in s.outEdges.getD cur #[] do
        if er == r then
          let nxt := s.find nxt0
          let d := DepSet.union accDep (s.edgeDep er cur nxt)
          out := out ++ matchChainSuffix s body (pos + 1) nxt (nodes.push nxt) d
      return out

private partial def matchChainPrefix (s : HState) (body : Array Nat) (pos : Nat)
    (cur : Nat) (nodesRev : Array Nat) (accDep : DepSet) : Array (Array Nat × DepSet) :=
  if pos == 0 then
    #[(nodesRev.reverse, accDep)]
  else
    let r := body[pos - 1]!
    Id.run do
      let mut out : Array (Array Nat × DepSet) := #[]
      for (er, prev0) in s.inEdges.getD cur #[] do
        if er == r then
          let prev := s.find prev0
          let d := DepSet.union accDep (s.edgeDep er prev cur)
          out := out ++ matchChainPrefix s body (pos - 1) prev (nodesRev.push prev) d
      return out

private def propagateChainsForEdge (cb : ClauseBase) (s0 : HState) (ρ u w : Nat) (dE : DepSet) :
    HState := Id.run do
  let mut s := s0
  for ci in cb.chainsByRole.getD ρ #[] do
    if !(cb.chainUseful.getD ci true) then continue
    let ch := cb.chains[ci]!
    if ch.body.isEmpty then continue
    for pos in [0:ch.body.size] do
      if ch.body[pos]! == ρ then
        -- Match prefix ending at `u` and suffix starting at `w`.
        let prefs := matchChainPrefix s ch.body pos u #[u] dE
        if prefs.isEmpty then continue
        let suffs := matchChainSuffix s ch.body (pos + 1) w #[w] DepSet.empty
        for (pNodes, pDep) in prefs do
          let startNode := pNodes[0]!
          for (sNodes, sDep) in suffs do
            let endNode := sNodes[sNodes.size - 1]!
            if !s.hasEdge ch.head startNode endNode then
              let allNodes := pNodes ++ sNodes
              let dep := DepSet.union pDep sDep
              s := s.pushStep (.roleChain allNodes ch.body ci) dep
              let (s', _) := s.addEdge ch.head startNode endNode dep
              s := s'
  return s

/-- Exhaust all deterministic propagation rules (Priority 1) until fixpoint or clash. -/
private def propagate (ctx : SearchCtx) (s0 : HState) : HState × Option (IntRefute × DepSet) := Id.run do
  let cb := ctx.cb
  let mut s := s0
  while s.labelQHead < s.labelQ.size || s.edgeQHead < s.edgeQ.size do
    -- Process queued labels first.
    if s.labelQHead < s.labelQ.size then
      let (u0, k) := s.labelQ[s.labelQHead]!
      s := { s with labelQHead := s.labelQHead + 1 }
      let mut u := s.find u0
      let mut dK := s.labelDep u k

      -- Immediate O(1) incremental clash check for the popped label `k`.
      if let some cl := checkLabelClash ctx s u k dK then
        return (s, some cl)

      -- Saturation transfer (certified facts from `SatGraph.State`).
      if ctx.params.useSatTransfer then
        match ctx.st.nodeOf[k]? with
        | some v =>
          if v < ctx.st.rep.size && !(ctx.st.clashed.getD v false) then
            let (s1, fresh) := s.markTransferred u v
            s := s1
            if fresh then
              let satLs := (ctx.st.labels.getD v {}).toArray
              let newLs := satLs.filter (fun m => !(s.hasLabel u m))
              if !newLs.isEmpty then
                s := s.pushStep (.satTransfer u k newLs) dK
                for m in newLs do
                  let (s', _) := s.addLabel u m dK
                  s := s'
        | none => pure ()

      -- Conjunction elimination: `(l ⊓ r)(u) → l(u), r(u)`.
      match cb.conjInfo.getD k none with
      | some (l, r) =>
        let (s1, fresh) := s.markExpanded u k
        s := s1
        if fresh && (!s.hasLabel u l || !s.hasLabel u r) then
          s := s.pushStep (.conjElim u k) dK
          let (s2, _) := s.addLabel u l dK
          let (s3, _) := s2.addLabel u r dK
          s := s3
      | none => pure ()

      -- Self elimination: `(∃ρ.Self)(u) → ρ(u, u)`.
      match cb.selfInfo.getD k none with
      | some ρ =>
        if !s.hasEdge ρ u u then
          s := s.pushStep (.selfElim u k ρ) dK
          let (s', _) := s.addEdge ρ u u dK
          s := s'
      | none => pure ()

      -- Universal elimination against existing outgoing edges.
      match cb.allInfo.getD k none with
      | some (ρ, f) =>
        for (er, w0) in s.outEdges.getD u #[] do
          if er == ρ then
            let w := s.find w0
            if !s.hasLabel w f then
              let d := DepSet.union dK (s.edgeDep ρ u w)
              s := s.pushStep (.allElim u w k ρ) d
              let (s', _) := s.addLabel w f d
              s := s'
      | none => pure ()

      -- Nominal merging: two nodes carrying nominal `j` must merge.
      if cb.isNom.getD k false then
        match s.nomCanonical[k]? with
        | none =>
          s := s.setNomCanonical k u
        | some can0 =>
          let can := s.find can0
          if can != u then
            let d := DepSet.union dK (s.labelDep can k)
            let (s', keep, drop) := s.mergeNodes can u d
            s := s'.pushStep (.nomMerge keep drop k) d
            -- Refresh `u` and `dK` to the surviving canonical representative `keep`.
            u := s.find u
            dK := s.labelDep u k
            if let some cl := checkNodeClash ctx s u then
              return (s, some cl)
        -- ABox assertions anchored on nominal `k`.
        for (jc, idx) in cb.classAssByNom.getD k #[] do
          if !s.hasLabel u jc then
            s := s.pushStep (.aboxClass u idx) dK
            let (s', _) := s.addLabel u jc dK
            s := s'
        for (jb, idx) in cb.sameIndByNom.getD k #[] do
          if !s.hasLabel u jb then
            s := s.pushStep (.aboxSame u idx) dK
            let (s', _) := s.addLabel u jb dK
            s := s'
        for (jd, idx, isNeg) in cb.dataAssByNom.getD k #[] do
          if !s.hasLabel u jd then
            s := s.pushStep (.aboxData u idx isNeg) dK
            let (s', _) := s.addLabel u jd dK
            s := s'
        for (ρ, jb, idx) in cb.objAssByNom.getD k #[] do
          match s.nomCanonical[jb]? with
          | some w0 =>
            let w := s.find w0
            if !s.hasEdge ρ u w && s.hasLabel w jb then
              let d := DepSet.union dK (s.labelDep w jb)
              s := s.pushStep (.aboxObj u w idx) d
              let (s', _) := s.addEdge ρ u w d
              s := s'
          | none => pure ()

      -- Antecedent conjunction introduction: `l(u) ∧ r(u) → (l ⊓ r)(u)` for TBox antecedents.
      for (other, conjId, side) in cb.conjByMember.getD k #[] do
        if s.hasLabel u other && !s.hasLabel u conjId then
          let (l, r) := if side == 0 then (k, other) else (other, k)
          let d := DepSet.union dK (s.labelDep u other)
          let (s', _) := s.addLabel u conjId d
          s := s'.pushStep (.conjIntro u l r conjId) d

      -- Antecedent disjunction introduction: `k(u) → (l ⊔ r)(u)` for TBox antecedents.
      for (disjId, isR) in cb.disjByArg.getD k #[] do
        if !s.hasLabel u disjId then
          let (s', _) := s.addLabel u disjId dK
          s := s'.pushStep (.disjIntro u k disjId isR) dK

      -- Role-body trigger `∃ρ.f` (and `∃ρ.f ⊑ rhs`) fired when filler `f` arrives at `w` with incoming `ρ(u, w)`.
      for (er, u0) in s.inEdges.getD u #[] do
        for (fId, exId, rhsOpt) in cb.existTriggersByRole.getD er #[] do
          if fId == k then
            let src := s.find u0
            let d := DepSet.union dK (s.edgeDep er src u)
            if !s.hasLabel src exId then
              let (s1, _) := s.addLabel src exId d
              s := s1.pushStep (.existIntro src u er k exId) d
            match rhsOpt with
            | some (rhsId, ti) =>
              if !s.hasLabel src rhsId then
                let (s2, _) := s.addLabel src rhsId d
                s := s2.pushStep (.told src ti) d
            | none => pure ()

      -- Datatype implications & DataCSP clash check (0 cost when `!cb.hasDataConcepts`).
      if cb.isDataId.getD k false then
        for k2 in cb.dataImpliesEdges.getD k #[] do
          if !s.hasLabel u k2 then
            s := s.pushStep (.dataImpliesStep u k k2) dK
            let (s', _) := s.addLabel u k2 dK
            s := s'
        let dataJs := (s.labelList.getD u #[]).filter (fun x => cb.isDataId.getD x false)
        if (cb.checkDataNode dataJs (s.labels.getD u {})).isNone then
          let dAll := dataJs.foldl (init := DepSet.empty) fun acc x => DepSet.union acc (s.labelDep u x)
          return (s, some (.clashData u dataJs, dAll))

      -- Trigger Horn & clash DL-clauses watching `(u, k)`.
      let (s', cl?) := propagateClauses ctx s u k
      s := s'
      if cl?.isSome then return (s, cl?)

    else
      -- Process queued edges.
      let (ρ, u0, w0) := s.edgeQ[s.edgeQHead]!
      s := { s with edgeQHead := s.edgeQHead + 1 }
      let u := s.find u0
      let w := s.find w0
      let dE := s.edgeDep ρ u w

      -- Edge clash check (irreflexive, asymmetric, disjoint, negSelf on self-edge).
      if let some cl := checkEdgeClash ctx s ρ u w then
        return (s, some cl)
      if u == w then
        for j in s.labelList.getD u #[] do
          if cb.negSelfInfo.getD j none == some ρ then
            return (s, some (.clashSelfNeg u j ρ, DepSet.union dE (s.labelDep u j)))

      -- Self-edge triggers `selfIntro` when `ρ(u, u)` (O(1) via `selfConceptsByRole`).
      if u == w then
        for k in cb.selfConceptsByRole.getD ρ #[] do
          if !s.hasLabel u k then
            let (s', _) := s.addLabel u k dE
            s := s'.pushStep (.selfIntro u ρ k) dE

      -- Role inclusions: `ρ(u, w) → s(u, w)`.
      for sup in cb.superRoles.getD ρ #[] do
        if sup != ρ && !s.hasEdge sup u w then
          s := s.pushStep (.roleSub u w ρ sup) dE
          let (s', _) := s.addEdge sup u w dE
          s := s'

      -- Role inverse: `ρ(u, w) → inv(w, u)` (including symmetric roles `inv == ρ` when `u != w`).
      let inv := cb.inverseRole.getD ρ ρ
      if (inv != ρ || u != w) && !s.hasEdge inv w u then
        s := s.pushStep (.roleInv u w ρ) dE
        let (s', _) := s.addEdge inv w u dE
        s := s'

      -- Universal triggers on `u` fired by new edge `ρ(u, w)`.
      for (allId, f) in cb.allFillersOfRole.getD ρ #[] do
        if s.hasLabel u allId && !s.hasLabel w f then
          let d := DepSet.union dE (s.labelDep u allId)
          s := s.pushStep (.allElim u w allId ρ) d
          let (s', _) := s.addLabel w f d
          s := s'

      -- Role-body trigger `∃ρ.f` (and `∃ρ.f ⊑ rhs`) fired when new edge `ρ(u, w)` arrives and `f(w)` holds.
      for (fId, exId, rhsOpt) in cb.existTriggersByRole.getD ρ #[] do
        if s.hasLabel w fId then
          let d := DepSet.union dE (s.labelDep w fId)
          if !s.hasLabel u exId then
            let (s1, _) := s.addLabel u exId d
            s := s1.pushStep (.existIntro u w ρ fId exId) d
          match rhsOpt with
          | some (rhsId, ti) =>
            if !s.hasLabel u rhsId then
              let (s2, _) := s.addLabel u rhsId d
              s := s2.pushStep (.told u ti) d
          | none => pure ()

      -- Role-chain propagation (e.g. transitivity and complex chains).
      s := propagateChainsForEdge cb s ρ u w dE

  return (s, none)

/-! ### 4. Branching Rule Selection (Priorities 2, 3, 4) -/

/-- Score a disjunct `x` at node `u` (lower = pick first to clash/backjump fastest):
    0 = already has its dual in `u` (instant `clashDual`, effectively BCP unit propagation!)
    1 = clashed in saturation state (`st.clashed`)
    2 = `⊥` concept
    3 = non-disjunctive / atomic concept
    4 = complex disjunctive concept. -/
private def disjScore (ctx : SearchCtx) (s : HState) (u x : Nat) : Nat :=
  let cb := ctx.cb
  let lset := s.labels.getD u {}
  if cb.isBot.getD x false then 0
  else match cb.dualOf.getD x none with
    | some dx => if lset.contains dx then 0 else
      match ctx.st.nodeOf[x]? with
      | some v => if v < ctx.st.rep.size && ctx.st.clashed.getD v false then 1 else
        if cb.isDisjunctive.getD x false then 4 else 3
      | none => if cb.isDisjunctive.getD x false then 4 else 3
    | none =>
      match ctx.st.nodeOf[x]? with
      | some v => if v < ctx.st.rep.size && ctx.st.clashed.getD v false then 1 else
        if cb.isDisjunctive.getD x false then 4 else 3
      | none => if cb.isDisjunctive.getD x false then 4 else 3

/-- Find an unexpanded `.disj` node `(u, j, first, second)` using HermiT/Konclude BCP-first
    ordering: any disjunction with a known-clashing disjunct fires immediately (0 effective
    branching via instant `clashDual` + dependency-directed backjumping), then low-depth nodes. -/
private def pickDisjNode (ctx : SearchCtx) (s : HState) (act : Array Nat) :
    Option (Nat × Nat × Nat × Nat × Bool) := Id.run do
  let cb := ctx.cb
  if !cb.hasDisjNodes then return none
  let mut best : Option (Nat × Nat × Nat × Nat × Nat × Nat × Bool) := none
  -- (score, depth, u, j, l, r, swap) where swap = true means try r first (keep l/r order in proof!)
  for u in act do
    let d := s.depth.getD u 0
    for j in s.labelList.getD u #[] do
      match cb.disjInfo.getD j none with
      | some (l, r) =>
        if !s.hasLabel u l && !s.hasLabel u r then
          let sl := disjScore ctx s u l
          let sr := disjScore ctx s u r
          let swap : Bool := decide (sr < sl)
          let sc := if swap then sr else sl
          if sc == 0 then
            return some (u, j, l, r, swap)
          match best with
          | none => best := some (sc, d, u, j, l, r, swap)
          | some (bsc, bd, _, _, _, _, _) =>
            if sc < bsc || (sc == bsc && d < bd) then
              best := some (sc, d, u, j, l, r, swap)
      | none => pure ()
  return best.map fun (_, _, u, j, l, r, swap) => (u, j, l, r, swap)

/-- Find an unsatisfied disjunctive DL-clause `(u, clId)` (smallest head first). -/
private def pickDisjClause (ctx : SearchCtx) (s : HState) (act : Array Nat) :
    Option (Nat × Nat) := Id.run do
  let cb := ctx.cb
  if !cb.hasDisjClauses then return none
  let mut best : Option (Nat × Nat × Nat) := none -- (headSize, u, clId)
  for u in act do
    let lset := s.labels.getD u {}
    for k in s.labelList.getD u #[] do
      for clId in cb.watchByConcept.getD k #[] do
        let cl := cb.clauses[clId]!
        if cl.headDisj.size ≥ 2 && !s.clauseFired.contains (u, clId) then
          if !cl.headDisj.any (fun h => lset.contains h) then
            if (matchBody s u cl.bodyConcepts).isSome then
              let sz := cl.headDisj.size
              match best with
              | none => best := some (sz, u, clId)
              | some (bSz, _, _) => if sz < bSz then best := some (sz, u, clId)
  return best.map fun (_, u, clId) => (u, clId)

/-- Find a violated at-most cardinality constraint `(≤cnt ρ.f)(u)` with `cnt + 1` distinct
    `ρ`-successors labeled `f`. -/
private def pickMaxViolation (ctx : SearchCtx) (s : HState) (act : Array Nat) :
    Option (Nat × Nat × Nat × Array Nat × Array Nat) := Id.run do
  let cb := ctx.cb
  if !cb.hasMaxNodes then return none
  for u in act do
    let outs := s.outEdges.getD u #[]
    if outs.size ≤ 1 then continue
    -- Role-driven scan: skip every edge whose role has NO `max` constraint anywhere in the TBox
    -- (e.g. all transitive/non-simple edges!), avoiding O(|maxInfo(u)| * |outEdges(u)|).
    let uLab := s.labels.getD u {}
    let mut checkedRoles : Std.HashSet Nat := {}
    for (er, _) in outs do
      let ms := cb.maxFillersOfRole.getD er #[]
      if ms.isEmpty || checkedRoles.contains er then continue
      checkedRoles := checkedRoles.insert er
      for (j, cnt, f) in ms do
        if !uLab.contains j then continue
        if cnt == 1 then
          -- Zero-allocation fast path for functional (`≤1`) constraints.
          let mut firstW : Option Nat := none
          for (er2, w0) in outs do
            if er2 == er then
              let w := s.find w0
              if s.hasLabel w f then
                match firstW with
                | none => firstW := some w
                | some w1 =>
                  if w != w1 then
                    return some (u, j, 1, #[w1, w], #[er, er])
        else
          let mut ws : Array Nat := #[]
          let mut seen : Std.HashSet Nat := {}
          for (er2, w0) in outs do
            if er2 == er then
              let w := s.find w0
              if !seen.contains w && s.hasLabel w f then
                seen := seen.insert w
                ws := ws.push w
          if ws.size > cnt then
            let take := ws.extract 0 (cnt + 1)
            let roles := Array.replicate take.size er
            return some (u, j, cnt, take, roles)
  return none

/-- Find an undecided `choose` obligation needed either by:
    1. an unsupported TBox entry `(lhs, rhs, pairs)` where neither `rhs` nor any `negId` is in `u`, or
    2. a `(≤cnt ρ.d)(u)` constraint on an `ρ`-successor `w` where neither `d` nor `¬d` is in `w`.
    Returns `(u, firstTry, secondTry?, isRefuteChoose, posId, negId)`.
    Prefers non-existential refutations (e.g. `¬Disposition`) first to avoid spawning spurious
    existential witnesses; falls back to trying `rhs` directly on open-model branches when no
    non-existential leaf dual exists in `c.table`. -/
private def orientChoose (cb : ClauseBase) (a b : Nat) : Option (Nat × Nat) :=
  if cb.dualForward.getD a none == some b then some (a, b)
  else if cb.dualForward.getD b none == some a then some (b, a)
  else none

/-- Contrapositive BCP for unsupported TBox axioms: when `¬rhs ∈ L(u)` and every supported leaf
    in `supLeaves` is already in `L(u)`, `rhs` is immediately contradictory so one of `unsupPairs`
    MUST be refuted via `dk`. Firing `choose(k, dk)` BEFORE `pickExistential` acts as unit
    propagation (`k` immediately triggers `told → rhs → clashDual`, forcing `dk` with zero
    branching blowup). -/
private def pickChooseForced (ctx : SearchCtx) (s : HState) (act : Array Nat) :
    Option (Nat × Nat × Option Nat × Bool × Nat × Nat) := Id.run do
  let cb := ctx.cb
  if cb.unsupClauses.isEmpty then return none
  for u in act do
    let lset := s.labels.getD u {}
    for (_, rhs, supLeaves, unsupPairs) in cb.unsupClauses do
      if !lset.contains rhs then
        let rhsContra := match cb.dualOf.getD rhs none with
          | some nrhs => lset.contains nrhs
          | none => cb.isBot.getD rhs false
        if rhsContra &&
           supLeaves.all (fun sl => lset.contains sl) &&
           !unsupPairs.any (fun (_, dk) => lset.contains dk) then
          -- Only fire when `unsupPairs` has an undecided leaf with a kernel-valid `orientChoose`.
          -- Try `k` FIRST so `told` immediately produces `rhs` and clashes with `¬rhs`,
          -- forcing `dk` by unit propagation!
          for (k, dk) in unsupPairs do
            if !lset.contains k && !lset.contains dk then
              if let some (pId, nId) := orientChoose cb k dk then
                return some (u, k, some dk, true, pId, nId)
  return none

private def pickChoose (ctx : SearchCtx) (s : HState) (act : Array Nat) :
    Option (Nat × Nat × Option Nat × Bool × Nat × Nat) := Id.run do
  let cb := ctx.cb
  let isEx := fun (id : Nat) =>
    (cb.someInfo.getD id none).isSome || (cb.minInfo.getD id none).isSome
  -- 1a. Unsupported TBox: active ONLY when every supported leaf is present in `u`!
  --     First try non-existential unsupported leaf duals `dk` (zero new nodes).
  for u in act do
    let lset := s.labels.getD u {}
    for (_, rhs, supLeaves, unsupPairs) in cb.unsupClauses do
      if !lset.contains rhs &&
         supLeaves.all (fun sl => lset.contains sl) &&
         !unsupPairs.any (fun (_, dk) => lset.contains dk) then
        for (k, dk) in unsupPairs do
          if !lset.contains k && !lset.contains dk && !isEx dk then
            match orientChoose cb k dk with
            | some (pId, nId) => return some (u, dk, some k, true, pId, nId)
            | none => return some (u, dk, some k, false, k, dk)
  -- 1b. Active unsupported TBox with no non-existential leaf dual:
  --     first try any entry that has a valid `orientChoose` pair (`(rhs, nrhs)` or `(k, dk)`)
  --     so refutations emit a kernel-valid `IntRefute.choose` instead of `choose_noref`.
  for u in act do
    let lset := s.labels.getD u {}
    for (_, rhs, supLeaves, unsupPairs) in cb.unsupClauses do
      if !lset.contains rhs &&
         supLeaves.all (fun sl => lset.contains sl) &&
         !unsupPairs.any (fun (_, dk) => lset.contains dk) then
        match cb.dualOf.getD rhs none with
        | some nrhs =>
          if !lset.contains nrhs then
            if let some (pId, nId) := orientChoose cb rhs nrhs then
              return some (u, rhs, some nrhs, true, pId, nId)
        | none => pure ()
        for (k, dk) in unsupPairs do
          if !lset.contains k && !lset.contains dk then
            if let some (pId, nId) := orientChoose cb k dk then
              -- Try `k` first when `dk` is existential (avoids spawning fresh nodes on open models).
              let first := if isEx dk && !isEx k then k else dk
              let second := if first == k then dk else k
              return some (u, first, some second, true, pId, nId)
  -- 2. Qualified at-most `choose`-rule: for `(≤cnt ρ.d)(u)` and `ρ(u, w)`, decide `d` on `w`.
  for u in act do
    for j in s.labelList.getD u #[] do
      match cb.maxInfo.getD j none with
      | some (_, ρ, d) =>
        match cb.dualOf.getD d none with
        | some nd =>
          for (er, w0) in s.outEdges.getD u #[] do
            if er == ρ then
              let w := s.find w0
              if !s.hasLabel w d && !s.hasLabel w nd then
                match orientChoose cb d nd with
                | some (pId, nId) => return some (w, nd, some d, true, pId, nId)
                | none => return some (w, nd, some d, false, d, nd)
        | none => pure ()
      | none => pure ()
  -- 2b. Datatype antecedent deciding (`dataOk` in `Checker.lean`): when a node's DataCSP
  --     solution satisfies an unlabeled `k ∈ dataAnte`, decide `(¬k, k)` (or add `k` on open models).
  if cb.hasDataConcepts then
    for u in act do
      let dataJs := (s.labelList.getD u #[]).filter (fun x => cb.isDataId.getD x false)
      if !dataJs.isEmpty then
        if let some unref := cb.checkDataNode dataJs (s.labels.getD u {}) then
          if let some k := unref[0]? then
            match cb.dualOf.getD k none with
            | some dk =>
              match orientChoose cb k dk with
              | some (pId, nId) => return some (u, dk, some k, true, pId, nId)
              | none => return some (u, dk, some k, false, k, dk)
            | none =>
              return some (u, k, none, false, k, 0)
  -- 3. Last resort: active unsupported TBox with no directed dual in `c.table` (open-model only).
  for u in act do
    let lset := s.labels.getD u {}
    for (_, rhs, supLeaves, unsupPairs) in cb.unsupClauses do
      if !lset.contains rhs &&
         supLeaves.all (fun sl => lset.contains sl) &&
         !unsupPairs.any (fun (_, dk) => lset.contains dk) then
        let fallback? := unsupPairs.findSome? fun (k, dk) =>
          if !lset.contains k && !lset.contains dk then some dk else none
        return some (u, rhs, fallback?, false, rhs, 0)
  return none

/-- Bounded proof-size check used to guard semantic-branching `pf1` reuse against exponential
    proof blowup across deeply nested disjunctions. -/
private def refuteSmallEnough : Nat → IntRefute → Bool
  | 0, _ => false
  | _, .clashBot .. | _, .clashDual .. | _, .clashSat .. | _, .clashNeqSelf ..
  | _, .clashIrref .. | _, .clashAsym .. | _, .clashDisj .. | _, .clashSelfNeg ..
  | _, .clashDiffInd .. | _, .clashNegObj .. | _, .clashData .. => true
  | n + 1, .satTransfer _ _ _ next | n + 1, .addTop _ _ next | n + 1, .told _ _ next
  | n + 1, .conjElim _ _ next | n + 1, .conjIntro _ _ _ _ next | n + 1, .disjIntro _ _ _ _ next
  | n + 1, .existIntro _ _ _ _ _ next | n + 1, .selfIntro _ _ _ next | n + 1, .selfElim _ _ _ next
  | n + 1, .reflexiveEdge _ _ next | n + 1, .roleSub _ _ _ _ next | n + 1, .roleInv _ _ _ next
  | n + 1, .roleChain _ _ _ next | n + 1, .existsElim _ _ next | n + 1, .allElim _ _ _ _ next
  | n + 1, .nomMerge _ _ _ next | n + 1, .introNom _ _ next | n + 1, .aboxClass _ _ next
  | n + 1, .aboxObj _ _ _ next | n + 1, .aboxSame _ _ next | n + 1, .aboxData _ _ _ next
  | n + 1, .dataImpliesStep _ _ _ next =>
    refuteSmallEnough n next
  | n + 1, .disjElim _ _ l r | n + 1, .choose _ _ _ l r =>
    refuteSmallEnough (n / 2) l && refuteSmallEnough (n / 2) r
  | n + 1, .maxMerge _ _ _ _ brs =>
    brs.all fun br => refuteSmallEnough (n / 2) br.2.2

/-- Find an unexpanded, unblocked existential restriction `(∃ρ.f)(u)` or `(≥cnt ρ.f)(u)`.
    Also re-validates any previously delegated `.satNode` edge on `u` so that later label
    additions or edge additions on `u` transparently trigger normal local expansion if delegation
    no longer holds. -/
private def pickExistential (ctx : SearchCtx) (s : HState) (act : Array Nat)
    (blocked : Std.HashMap Nat Nat) :
    Option (Nat × Nat × Nat × Nat × Nat) := Id.run do
  let cb := ctx.cb
  for u in act do
    -- Skip anywhere-blocked nodes.
    if blocked.contains u then
      continue
    let uLL := s.labelList.getD u #[]
    let uLabSz := uLL.size
    let uOutSz := (s.outEdges.getD u #[]).size
    for j in uLL do
      if let some (dρ, df, dv, savedLabSz, savedOutSz) := s.delegated[(u, j)]? then
        if uLabSz == savedLabSz && uOutSz == savedOutSz then continue
        let stillOk := match ctx.ctxSat? with
          | some cSat => tryDelegateSatNode cb ctx.stSat ctx.critSat cSat s u j dρ df ctx.satCands? == some dv
          | none => false
        if stillOk then continue
        else return some (u, j, 1, dρ, df)
      if s.expanded.contains (u, j) then continue
      match cb.someInfo.getD j none with
      | some (ρ, f) =>
        let satisfied := (s.outEdges.getD u #[]).any fun (er, w0) =>
          (cb.superRoles.getD er #[]).contains ρ && s.hasLabel (s.find w0) f
        if !satisfied then
          return some (u, j, 1, ρ, f)
      | none =>
        match cb.minInfo.getD j none with
        | some (cnt, ρ, f) =>
          let mut count := 0
          let mut seen : Std.HashSet Nat := {}
          for (er, w0) in s.outEdges.getD u #[] do
            if (cb.superRoles.getD er #[]).contains ρ then
              let w := s.find w0
              if !seen.contains w && s.hasLabel w f then
                seen := seen.insert w
                count := count + 1
          if count < cnt then
            return some (u, j, cnt, ρ, f)
        | none => pure ()
  return none

/-! ### 5. LocalGraph Extraction (for `checkLocalModel`) -/

/-- Extract the active completion graph into a `LocalGraph` over `CoreTBox p` IDs.
    Blocked nodes' incoming edges are redirected to their directly-unblocked blocker node, and
    each edge records a matching existential filler when present so `checkLocalModel` verifies
    existential witnesses. -/
def extractLocalGraph (ctx : SearchCtx) (s : HState) : LocalGraph := Id.run do
  let cb := ctx.cb
  let act := s.activeNodes
  let blockerOf := s.computeBlocking cb act ctx.hasInverses
  let mut idxOf : Std.HashMap Nat Nat := {}
  let mut live : Array Nat := #[]
  for u in act do
    if !blockerOf.contains u then
      idxOf := idxOf.insert u live.size
      live := live.push u
  let mapNode := fun (u0 : Nat) =>
    let u := s.find u0
    match idxOf[u]? with
    | some idx => idx
    | none =>
      match blockerOf[u]? with
      | some b => idxOf.getD (s.find b) 0
      | none => 0
  let m := live.size
  let mut rep : Array Nat := Array.replicate m 0
  let mut labels : Array (Std.HashSet Nat) := Array.replicate m {}
  let mut labelList : Array (Array Nat) := Array.replicate m #[]
  let mut out : Array (Array LocalEdge) := Array.replicate m #[]
  let mut loops : Array (Std.HashSet Nat) := Array.replicate m {}
  let mut nomOverrides : Array (Nat × Nat) := #[]
  let mut overriddenSat : Std.HashSet Nat := {}
  let stM := ctx.stSat
  let critM := ctx.critSat
  for i in [0:m] do
    let u := live[i]!
    let ls := s.labelList.getD u #[]
    let mut repId := ls.getD 0 (cb.topId?.getD 0)
    -- Register `(r, i)` in `nomOverrides` only when `r` in `stSat` is active, isolated
    -- (no active incoming edges and no `stNomUsers`), and `stSat.labelList[r] ⊆ u.labels`.
    for j in ls do
      if cb.isNom.getD j false then
        match stM.nodeOf[j]? with
        | some r =>
          if r < stM.rep.size && !(stM.clashed.getD r false) && !(critM.getD r false) &&
             !(overriddenSat.contains r) then
            let innOk := (stM.inn.getD r #[]).all fun p =>
              p.2 == r || p.2 ≥ stM.rep.size || stM.clashed.getD p.2 false || critM.getD p.2 false
            let usersOk := match ctx.ctxSat? with
              | some cSat => (cSat.stNomUsers.getD r #[]).isEmpty
              | none => true
            let stLab := stM.labelList.getD r #[]
            if innOk && usersOk && stLab.all (s.labels.getD u {}).contains then
              overriddenSat := overriddenSat.insert r
              nomOverrides := nomOverrides.push (r, i)
              repId := stM.rep.getD r repId
        | none => pure ()
    rep := rep.set! i repId
    labels := labels.set! i (s.labels.getD u {})
    labelList := labelList.set! i ls
  -- Precompute, for each live pair `(i, ti)` (`i ≠ ti`), the set of outgoing roles from `live[i]`
  -- to `ti` in `s.outEdges` so `isParentBackEdge` recognizes refined sub-role parent edges too.
  let mut parRolesToChild : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for i in [0:m] do
    let u := live[i]!
    for (ρ, w0) in s.outEdges.getD u #[] do
      let ti := mapNode w0
      if ti != i then
        parRolesToChild := parRolesToChild.alter (i, ti) fun o =>
          let cur := o.getD #[]
          some (if cur.contains ρ then cur else cur.push ρ)
  -- Helper: true iff `(ρ, ti)` on live node `i` (`u = live[i]`) is a redundant reverse/inverse
  -- edge of an existing forward edge `(pR, i)` from an earlier live node `ti < i` (or `u`'s parent).
  -- Suppressing reverse 2-cycle edges prevents `maxTightParent` double-counting while `inc`
  -- preserves all inverse checks (including group-aware `checkLocalPredSome`).
  let isParentBackEdge := fun (i u ρ ti : Nat) =>
    if i == 0 || s.isRoot.getD u false || s.isNomNode.getD u false then false
    else if ti < i && (parRolesToChild.getD (ti, i) #[]).any fun pR =>
        (cb.superRoles.getD (cb.inverseRole.getD pR pR) #[]).contains ρ then
      true
    else match s.parent.getD u none with
      | some (p0, pRole) =>
        let pi := mapNode p0
        pi == ti && pi != i && (
          (cb.superRoles.getD (cb.inverseRole.getD pRole pRole) #[]).contains ρ ||
          (parRolesToChild.getD (pi, i) #[]).any fun pR =>
            (cb.superRoles.getD (cb.inverseRole.getD pR pR) #[]).contains ρ)
      | none => false
  -- Deduplicate super-role edges between each `(i, ti)`: keep only the most specific role(s) `ρ`
  -- so redundant `r_sup(p, u')` edges never break `PredSome`'s `inc.all` check!
  let mut minEdgesOf : Array (Array (Nat × Nat)) := Array.replicate m #[]
  let mut actualIn : Array (Array (Nat × Nat)) := Array.replicate m #[]
  for i in [0:m] do
    let u := live[i]!
    let mut byTgt : Std.HashMap Nat (Array Nat) := {}
    for (ρ, w0) in s.outEdges.getD u #[] do
      let ti := mapNode w0
      if ti != i && !isParentBackEdge i u ρ ti then
        byTgt := byTgt.alter ti fun o =>
          let cur := o.getD #[]
          some (if cur.contains ρ then cur else cur.push ρ)
    let mut kept : Array (Nat × Nat) := #[]
    for (ti, rs) in byTgt do
      for ρ in rs do
        let dominated := rs.any fun ρ' =>
          ρ' != ρ &&
          (cb.superRoles.getD ρ' #[]).contains ρ &&
          (!(cb.superRoles.getD ρ #[]).contains ρ' || ρ' < ρ)
        if !dominated then
          kept := kept.push (ρ, ti)
          actualIn := actualIn.modify ti (·.push (ρ, i))
    minEdgesOf := minEdgesOf.set! i kept
  -- Precompute, for each live node `pi`, the roles in `minEdgesOf[pi]` targeting `i`,
  -- matching `Checker.lean`'s group-aware `checkLocalPredSome` (`group := i`, `count := 1`).
  let mut inRolesByParent : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for pi in [0:m] do
    for (pr, ti) in minEdgesOf.getD pi #[] do
      inRolesByParent := inRolesByParent.alter (pi, ti) fun o =>
        some ((o.getD #[]).push pr)
  let predSomeLocal := fun (i : Nat) (uHasNom : Bool) (incI : Array (Nat × Nat)) (ρ f : Nat) =>
    i != 0 && !uHasNom && !incI.isEmpty &&
    incI.all fun (pr, pi) =>
      (labels.getD pi {}).contains f &&
      ((cb.superRoles.getD (cb.inverseRole.getD pr pr) #[]).contains ρ ||
        (inRolesByParent.getD (pi, i) #[]).any fun pr' =>
          (cb.superRoles.getD (cb.inverseRole.getD pr' pr') #[]).contains ρ)
  for i in [0:m] do
    let u := live[i]!
    let ls := labelList[i]!
    let uHasNom := s.isNomNode.getD u false || ls.any (fun k => cb.isNom.getD k false)
    let incI := actualIn.getD i #[]
    let keptI := minEdgesOf.getD i #[]
    let mut es : Array LocalEdge := #[]
    let mut lps : Std.HashSet Nat := {}
    let mut emitted : Std.HashSet (Nat × Nat × Nat) := {}
    -- Collect any self-loops from `s.outEdges` directly into `lps`.
    for (ρ, w0) in s.outEdges.getD u #[] do
      if mapNode w0 == i then
        lps := lps.insert ρ
    -- First emit witness edges with exact `filler` for every `≥cnt ρ.f` (before `∃ρ.f` so
    -- higher `count` values are never shadowed by a `count := 1` `.some` witness!),
    -- then emit `∃ρ.f` witnesses using delegated `.satNode` witnesses and `keptI`.
    let mut emittedSat : Std.HashSet (Nat × Nat × Nat) := {}
    for j in ls do
      match cb.minInfo.getD j none with
      | some (cnt, ρ, f) =>
        let loopCovers := cnt == 1 && lps.toArray.any fun er =>
          (cb.superRoles.getD er #[]).contains ρ && (labels.getD i {}).contains f
        let predCovers := cnt == 1 && predSomeLocal i uHasNom incI ρ f
        if !loopCovers && !predCovers then
          -- Count how many distinct `HState` witnesses collapse onto each live target `ti`
          -- so `LocalEdge.count` preserves cardinality `cnt` across blocking merges on non-nominals.
          let mut multByTi : Std.HashMap Nat Nat := {}
          let mut seenW : Std.HashSet Nat := {}
          for (er, w0) in s.outEdges.getD u #[] do
            if (cb.superRoles.getD er #[]).contains ρ then
              let rw := s.find w0
              if !seenW.contains rw && s.hasLabel rw f then
                seenW := seenW.insert rw
                let ti := mapNode rw
                if ti != i then
                  multByTi := multByTi.alter ti fun o => some (o.getD 0 + 1)
          let mut coveredCnt := 0
          for (er, ti) in keptI do
            if (cb.superRoles.getD er #[]).contains ρ && (labels.getD ti {}).contains f then
              let tiNom := s.isNomNode.getD (live[ti]!) false ||
                (labelList.getD ti #[]).any (fun k => cb.isNom.getD k false)
              let edgeCnt := if tiNom || cnt ≤ 1 then 1 else max 1 (multByTi.getD ti 1)
              coveredCnt := coveredCnt + edgeCnt
              if !emitted.contains (er, f, ti) then
                emitted := emitted.insert (er, f, ti)
                es := es.push { role := er, filler := f, target := .localNode ti, group := ti, count := edgeCnt }
              else if edgeCnt > 1 then
                es := es.map fun e =>
                  if e.role == er && e.filler == f && e.target == .localNode ti && e.count < edgeCnt then
                    { e with count := edgeCnt }
                  else e
          -- Fallback if `keptI` did not reach `cnt` (e.g. witness was suppressed as a back-edge):
          if coveredCnt < cnt then
            for (er, w0) in s.outEdges.getD u #[] do
              if coveredCnt ≥ cnt then break
              if (cb.superRoles.getD er #[]).contains ρ && s.hasLabel (s.find w0) f then
                let ti := mapNode w0
                if ti == i then
                  lps := lps.insert er
                  if cnt == 1 then coveredCnt := 1
                else if !emitted.contains (er, f, ti) then
                  emitted := emitted.insert (er, f, ti)
                  es := es.push { role := er, filler := f, target := .localNode ti, group := ti, count := 1 }
                  coveredCnt := coveredCnt + 1
      | none => pure ()
    for j in ls do
      match cb.someInfo.getD j none with
      | some (ρ, f) =>
        -- Check delegated `.satNode v` witness (re-validated in `pickExistential`).
        match s.delegated[(u, j)]? with
        | some (dρ, df, dv, _, _) =>
          if !emittedSat.contains (dρ, df, dv) then
            emittedSat := emittedSat.insert (dρ, df, dv)
            es := es.push { role := dρ, filler := df, target := .satNode dv, group := m + es.size }
          continue
        | none => pure ()
        let loopCovers := lps.toArray.any fun er =>
          (cb.superRoles.getD er #[]).contains ρ && (labels.getD i {}).contains f
        -- Exact match for `Checker.lean`'s group-aware `checkLocalPredSome` on `incI`.
        let predCovers := predSomeLocal i uHasNom incI ρ f
        if !loopCovers && !predCovers then
          let mut satisfied := false
          for (er, ti) in keptI do
            if (cb.superRoles.getD er #[]).contains ρ && (labels.getD ti {}).contains f then
              if !emitted.contains (er, f, ti) then
                emitted := emitted.insert (er, f, ti)
                es := es.push { role := er, filler := f, target := .localNode ti, group := ti }
              satisfied := true
              break
          -- Fallback: if only a parent-back witness exists and `PredSome` did not cover it, emit it.
          if !satisfied then
            for (er, w0) in s.outEdges.getD u #[] do
              if (cb.superRoles.getD er #[]).contains ρ && s.hasLabel (s.find w0) f then
                let ti := mapNode w0
                if ti == i then
                  lps := lps.insert er
                else if !emitted.contains (er, f, ti) then
                  emitted := emitted.insert (er, f, ti)
                  es := es.push { role := er, filler := f, target := .localNode ti, group := ti }
                break
      | none => pure ()
    -- Also emit any remaining most-specific non-parent-back outgoing edges using `rep[ti]` as filler.
    for (ρ, ti) in keptI do
      let fill := rep.getD ti 0
      if !emitted.contains (ρ, fill, ti) && !(es.any fun e => e.role == ρ && e.target == .localNode ti) then
        emitted := emitted.insert (ρ, fill, ti)
        es := es.push { role := ρ, filler := fill, target := .localNode ti, group := ti }
    -- Close `lps` under `superRoles` and `inverseRole` (required by `Checker.lean`'s `loopsOk`
    -- whenever a blocked child `w` redirects onto its own ancestor `i`, creating a self-loop).
    let mut lpsClosed : Std.HashSet Nat := lps
    let mut lpsWork : Array Nat := lps.toArray
    let mut lwi := 0
    while lwi < lpsWork.size do
      let ρ := lpsWork[lwi]!
      lwi := lwi + 1
      for sup in cb.superRoles.getD ρ #[] do
        if !lpsClosed.contains sup then
          lpsClosed := lpsClosed.insert sup
          lpsWork := lpsWork.push sup
      let inv := cb.inverseRole.getD ρ ρ
      if !lpsClosed.contains inv then
        lpsClosed := lpsClosed.insert inv
        lpsWork := lpsWork.push inv
    out := out.set! i es
    loops := loops.set! i lpsClosed
  return { rep, labels, labelList, out, loops, nomOverrides }

/-! ### 6. Main Hypertableau Recursive Search with Backjumping -/

private partial def searchLoop (ctx : SearchCtx) (s0 : HState) (budget : SearchBudget) :
    HypResult × SearchBudget :=
  if budget.visits ≥ ctx.params.maxVisits then
    (.unknown s!"visits(d={budget.disjBranches},c={budget.chooseBranches},e={budget.existSteps},bj={budget.backjumps})" s0.numNodes budget.visits, budget)
  else
    let budget := { budget with visits := budget.visits + 1 }
    let baseSteps := s0.steps.size
    let (s, clash?) := propagate ctx s0
    let stepSlice := s.steps.extract baseSteps s.steps.size
    match clash? with
    | some (leaf, deps) =>
      let (pf, aDeps) := wrapHStepsFiltered stepSlice deps DepSet.empty leaf
      (.closed pf deps aDeps, budget)
    | none =>
      let act := s.activeNodes
      -- Priority 2: Equality / cardinality merges (`maxMerge`)
      match pickMaxViolation ctx s act with
      | some (u, j, _cnt, ws, roles) =>
        Id.run do
          let mut branches : List (Nat × Nat × IntRefute) := []
          let mut allDeps := s.labelDep u j
          let mut allAlloc := DepSet.empty
          for t in [0:ws.size] do
            let wt := ws[t]!
            let r := roles.getD t 0
            allDeps := DepSet.union allDeps (s.edgeDep r u wt)
            match ctx.cb.maxInfo.getD j none with
            | some (_, _, f) => allDeps := DepSet.union allDeps (s.labelDep wt f)
            | none => pure ()
          let mut b := budget
          for a in [0:ws.size] do
            for bIdx in [a + 1:ws.size] do
              let wa := ws[a]!
              let wb := ws[bIdx]!
              if s.isUnequal wa wb then
                allDeps := DepSet.union allDeps (s.negDep wa wb)
                continue
              let choiceId := s.nextChoice
              let s1 := { s with nextChoice := choiceId + 1 }
              let cDep := DepSet.singleton choiceId
              -- Use exact `mergeInto wa wb` to match `IntRefute.maxMerge` (`b.mergeNodes wa wb`).
              let s2 := s1.mergeInto wa wb cDep
              let (res, b') := searchLoop ctx s2 b
              b := b'
              match res with
              | .closed pf d aD =>
                branches := (wa, wb, pf) :: branches
                allDeps := DepSet.union allDeps (d.remove choiceId)
                allAlloc := DepSet.union allAlloc (aD.remove choiceId)
              | .openGraph g => return (.openGraph g, b)
              | .unknown r n v => return (.unknown r n v, b)
          let leaf := if branches.isEmpty then .maxMerge u j ws roles [] else .maxMerge u j ws roles branches.reverse
          let (pf, aDeps) := wrapHStepsFiltered stepSlice allDeps allAlloc leaf
          return (.closed pf allDeps aDeps, b)
      | none =>
        -- Priority 3: Disjunctive `.disj` node with BCP-first ordering & proof-valid backjumping
        match pickDisjNode ctx s act with
        | some (u, j, l, r, swap) =>
          let choiceId := s.nextChoice
          let dJ := s.labelDep u j
          let cDep := DepSet.union dJ (DepSet.singleton choiceId)
          let first := if swap then r else l
          let second := if swap then l else r
          let s1_0 := { s with nextChoice := choiceId + 1 }
          let (s1, _) := s1_0.addLabel u first cDep
          let (res1, b1) := searchLoop ctx s1 { budget with disjBranches := budget.disjBranches + 1 }
          match res1 with
          | .openGraph g => (.openGraph g, b1)
          | .unknown r n v => (.unknown r n v, b1)
          | .closed pf1 d1 a1 =>
            -- Proof-valid dependency-directed backjumping: skip `second` only when NEITHER the
            -- clash NOR any retained structural step in `pf1` depends on `choiceId`.
            if !d1.contains choiceId && !a1.contains choiceId then
              let (pf, aDeps) := wrapHStepsFiltered stepSlice d1 a1 pf1
              (.closed pf d1 aDeps, { b1 with backjumps := b1.backjumps + 1 })
            else
              -- Semantic branching: when `first` has a directed dual `nFirst` and `pf1` is compact,
              -- add `¬first` alongside `second` on branch 2 (avoiding redundant re-exploration of `first`),
              -- certified cleanly via `IntRefute.choose` reusing monotone `pf1`.
              let semOpt : Option (Nat × Nat × Nat) :=
                if !ctx.cb.isDisjunctive.getD first false && refuteSmallEnough 128 pf1 then
                  match ctx.cb.dualOf.getD first none with
                  | some nFirst =>
                    if !s.hasLabel u nFirst then
                      match orientChoose ctx.cb first nFirst with
                      | some (pId, nId) => some (nFirst, pId, nId)
                      | none => none
                    else none
                  | none => none
                else none
              let s2_0 := { s with nextChoice := choiceId + 1 }
              let (s2_1, _) := s2_0.addLabel u second cDep
              let s2 := match semOpt with
                | some (nFirst, _, _) => (s2_1.addLabel u nFirst cDep).1
                | none => s2_1
              let (res2, b2) := searchLoop ctx s2 b1
              match res2 with
              | .openGraph g => (.openGraph g, b2)
              | .unknown r n v => (.unknown r n v, b2)
              | .closed pf2 d2 a2 =>
                if !d2.contains choiceId && !a2.contains choiceId then
                  let (pf, aDeps) := wrapHStepsFiltered stepSlice d2 a2 pf2
                  (.closed pf d2 aDeps, b2)
                else
                  let pfBranch2 := match semOpt with
                    | some (_, pId, nId) =>
                      if first == pId then .choose u pId nId pf1 pf2
                      else .choose u pId nId pf2 pf1
                    | none => pf2
                  let combined := DepSet.union dJ (DepSet.union (d1.remove choiceId) (d2.remove choiceId))
                  let combAlloc := DepSet.union (a1.remove choiceId) (a2.remove choiceId)
                  let (pfL, pfR) := if swap then (pfBranch2, pf1) else (pf1, pfBranch2)
                  let (pf, aDeps) := wrapHStepsFiltered stepSlice combined combAlloc (.disjElim u j pfL pfR)
                  (.closed pf combined aDeps, b2)
        | none =>
          -- Priority 3b: Absorbed disjunctive DL-clause (branch on `rhs` via `told` materialization)
          match pickDisjClause ctx s act with
          | some (u, clId) =>
            let cl := ctx.cb.clauses[clId]!
            match cl.origin with
            | .tbox ti lhs rhs =>
              let s1 := ensureConjMaterialized ctx.cb s u lhs
              let (s2, _) := s1.markClauseFired u clId
              let bodyDeps := (matchBody s2 u cl.bodyConcepts).getD DepSet.empty
              let s3 := s2.pushStep (.told u ti) bodyDeps
              let slice' := s3.steps.extract baseSteps s3.steps.size
              let (s4, _) := s3.addLabel u rhs bodyDeps
              let (res, b') := searchLoop ctx s4 budget
              match res with
              | .closed pf d aD =>
                let (pf', aD') := wrapHStepsFiltered slice' d aD pf
                (.closed pf' d aD', b')
              | other => (other, b')
            | _ => (.unknown "clause" s.numNodes budget.visits, budget)
          | none =>
            -- Priority 3c: Contrapositive BCP on `unsupClauses` (`¬rhs ∈ L(u)`) BEFORE spawning
            -- existentials (tries `k` first → instant `clashDual` → forces `dk` with zero branching!).
            match pickChooseForced ctx s act with
            | some (u, firstId, some secondId, true, posId, negId) =>
              let choiceId := s.nextChoice
              let cDep := DepSet.singleton choiceId
              let s1_0 := { s with nextChoice := choiceId + 1 }
              let (s1, _) := s1_0.addLabel u firstId cDep
              let (res1, b1) := searchLoop ctx s1 budget
              match res1 with
              | .openGraph g => (.openGraph g, b1)
              | .unknown r n v => (.unknown r n v, b1)
              | .closed pf1 d1 a1 =>
                if !d1.contains choiceId && !a1.contains choiceId then
                  let (pf, aDeps) := wrapHStepsFiltered stepSlice d1 a1 pf1
                  (.closed pf d1 aDeps, b1)
                else
                  let s2_0 := { s with nextChoice := choiceId + 1 }
                  let (s2, _) := s2_0.addLabel u secondId cDep
                  let (res2, b2) := searchLoop ctx s2 b1
                  match res2 with
                  | .openGraph g => (.openGraph g, b2)
                  | .unknown r n v => (.unknown r n v, b2)
                  | .closed pf2 d2 a2 =>
                    if !d2.contains choiceId && !a2.contains choiceId then
                      let (pf, aDeps) := wrapHStepsFiltered stepSlice d2 a2 pf2
                      (.closed pf d2 aDeps, b2)
                    else
                      let combined := DepSet.union (d1.remove choiceId) (d2.remove choiceId)
                      let combAlloc := DepSet.union (a1.remove choiceId) (a2.remove choiceId)
                      let (pfPos, pfNeg) := if firstId == posId then (pf1, pf2) else (pf2, pf1)
                      let (pf, aDeps) := wrapHStepsFiltered stepSlice combined combAlloc (.choose u posId negId pfPos pfNeg)
                      (.closed pf combined aDeps, b2)
            | _ =>
              -- Priority 4: Existentials (`∃ρ.f` / `≥cnt ρ.f`) with HermiT core blocking
              let blocked := s.computeBlocking ctx.cb act ctx.hasInverses
              match pickExistential ctx s act blocked with
              | some (u, j, cnt, ρ, f) =>
                -- Certified `.satNode` delegation: when `cnt == 1` and `stSat` already certifies a
                -- non-critical, non-nominal node `v` for `f` with zero back-obligations on `u`,
                -- delegate directly to `.satNode v` (0 local nodes allocated!).
                let satDeleg? : Option Nat :=
                  if cnt == 1 then
                    ctx.ctxSat?.bind fun cSat =>
                      tryDelegateSatNode ctx.cb ctx.stSat ctx.critSat cSat s u j ρ f ctx.satCands?
                  else none
                match satDeleg? with
                | some vSat =>
                  let sDel := s.setDelegated u j ρ f vSat
                  let (res, b') := searchLoop ctx sDel budget
                  match res with
                  | .closed pf d aD =>
                    let (pf', aD') := wrapHStepsFiltered stepSlice d aD pf
                    (.closed pf' d aD', b')
                  | other => (other, b')
                | none =>
                  if s.numNodes + cnt > ctx.params.maxNodes then
                    (.unknown "nodes" s.numNodes budget.visits, budget)
                  else
                    let dJ := s.labelDep u j
                    let wStart := s.numNodes
                    let s0' := s.clearDelegated u j
                    let (s1, _) := s0'.markExpanded u j
                    let s2 := s1.pushStep (.existsElim u j wStart) dJ
                    let (s3, ws) := Id.run do
                      let mut cur := s2
                      let mut out : Array Nat := #[]
                      for _ in [0:cnt] do
                        let (c1, w) := cur.addFreshNode u ρ
                        let (c2, _) := c1.addEdge ρ u w dJ
                        let (c3, _) := c2.addLabel w f dJ
                        let c4 := match ctx.cb.topId? with
                          | some topId =>
                            if !c3.hasLabel w topId then
                              let (c3', _) := c3.addLabel w topId dJ
                              c3'.pushStep (.addTop w topId) dJ
                            else c3
                          | none => c3
                        let c5 := ctx.cb.reflexive.foldl (init := c4) fun acc (rRef, rIdx) =>
                          if !acc.hasEdge rRef w w then
                            let (acc', _) := acc.addEdge rRef w w dJ
                            acc'.pushStep (.reflexiveEdge w rIdx) dJ
                          else acc
                        cur := c5
                        out := out.push w
                      return (cur, out)
                    let s4 := Id.run do
                      let mut cur := s3
                      for a in [0:ws.size] do
                        for bIdx in [a + 1:ws.size] do
                          cur := cur.addNeg ws[a]! ws[bIdx]! dJ
                      return cur
                    let slice' := s4.steps.extract baseSteps s4.steps.size
                    let (res, b') := searchLoop ctx s4 { budget with existSteps := budget.existSteps + 1 }
                    match res with
                    | .closed pf d aD =>
                      let (pf', aD') := wrapHStepsFiltered slice' d aD pf
                      (.closed pf' d aD', b')
                    | other => (other, b')
              | none =>
                -- Priority 5: `choose`-rule (LEM) for remaining unsupported TBox antecedents and qualified `≤`
                match pickChoose ctx s act with
                | some (u, firstId, secondOpt, canRef, posId, negId) =>
                  let choiceId := s.nextChoice
                  let cDep := DepSet.singleton choiceId
                  let s1_0 := { s with nextChoice := choiceId + 1 }
                  let (s1, _) := s1_0.addLabel u firstId cDep
                  let (res1, b1) := searchLoop ctx s1 { budget with chooseBranches := budget.chooseBranches + 1 }
                  match res1 with
                  | .openGraph g => (.openGraph g, b1)
                  | .unknown r n v => (.unknown r n v, b1)
                  | .closed pf1 d1 a1 =>
                    if canRef && !d1.contains choiceId && !a1.contains choiceId then
                      let (pf, aDeps) := wrapHStepsFiltered stepSlice d1 a1 pf1
                      (.closed pf d1 aDeps, { b1 with backjumps := b1.backjumps + 1 })
                    else
                      match secondOpt with
                      | none => (.unknown "choose_no2" s.numNodes b1.visits, b1)
                      | some secondId =>
                        let s2_0 := { s with nextChoice := choiceId + 1 }
                        let (s2, _) := s2_0.addLabel u secondId cDep
                        let (res2, b2) := searchLoop ctx s2 b1
                        match res2 with
                        | .openGraph g => (.openGraph g, b2)
                        | .unknown r n v => (.unknown r n v, b2)
                        | .closed pf2 d2 a2 =>
                          if !canRef then
                            (.unknown "choose_noref" s.numNodes b2.visits, b2)
                          else if !d2.contains choiceId && !a2.contains choiceId then
                            let (pf, aDeps) := wrapHStepsFiltered stepSlice d2 a2 pf2
                            (.closed pf d2 aDeps, b2)
                          else
                            let combined := DepSet.union (d1.remove choiceId) (d2.remove choiceId)
                            let combAlloc := DepSet.union (a1.remove choiceId) (a2.remove choiceId)
                            let (pfPos, pfNeg) := if firstId == posId then (pf1, pf2) else (pf2, pf1)
                            let (pf, aDeps) := wrapHStepsFiltered stepSlice combined combAlloc (.choose u posId negId pfPos pfNeg)
                            (.closed pf combined aDeps, b2)
                | none =>
                  -- Saturated and anywhere-blocked open completion graph!
                  (.openGraph (extractLocalGraph ctx s), budget)

/-! ### 7. Public Entry Points (Untrusted Proposers) -/

private def initState (cb : ClauseBase) (premises : Array Nat) : HState := Id.run do
  let mut s : HState := {}
  for k in premises do
    let (s', _) := s.addLabel 0 k DepSet.empty
    s := s'
  match cb.topId? with
  | some topId =>
    if !s.hasLabel 0 topId then
      let (s', _) := s.addLabel 0 topId DepSet.empty
      s := s'.pushStep (.addTop 0 topId)
  | none => pure ()
  for (rRef, rIdx) in cb.reflexive do
    if !s.hasEdge rRef 0 0 then
      let (s', _) := s.addEdge rRef 0 0 DepSet.empty
      s := s'.pushStep (.reflexiveEdge 0 rIdx)
  return s

/-- Run `E-HYP` hypertableau search starting from `premises` at root node `0`.
    `st` is used for saturation transfer/clash checks (so emitted `IntRefute` checks against `st`);
    optional `(stSat, critSat, ctxSat)` aligns `extractLocalGraph`'s `nomOverrides` with the
    grafted/stacked state verified by `checkLocalModel`. -/
def runHyp (cb : ClauseBase) (st : State) (premises : Array Nat)
    (params : HypParams := {})
    (modelCtx? : Option (State × Array Bool × LocalCertCtx) := none)
    (satCands? : Option (Nat → Array Nat) := none) : HypResult :=
  let hasInv := cb.inverseRole.zipIdx.any fun (inv, ρ) => inv != ρ
  let (stSat, critSat, ctxSat?) := match modelCtx? with
    | some (sM, cM, xM) => (sM, cM, some xM)
    | none => (st, Array.replicate st.rep.size false, none)
  let ctx : SearchCtx := {
    cb, st, stSat, critSat, ctxSat?, satCands?
    params := { params with pairwiseBlocking := params.pairwiseBlocking && hasInv }
    hasInverses := hasInv
  }
  let sInit := initState cb premises
  let (res, _) := searchLoop ctx sInit {}
  match res with
  | .closed pf deps aDeps => .closed (wrapHSteps sInit.steps pf) deps aDeps
  | other => other

/-- Propose an `IntRefute` certificate for `premises` using `E-HYP`.
    Untrusted: callers verify with `Kernel.RefutationCheck.checkIntRefuteRoot`. -/
def proposeRefuteHyp (cb : ClauseBase) (st : State) (premises : Array Nat)
    (params : HypParams := {}) : Option IntRefute :=
  match runHyp cb st premises params with
  | .closed pf _ _ => some pf
  | _ => none

/-- Propose a `LocalGraph` witness for `premises` using `E-HYP`.
    Untrusted: callers verify with `Kernel.LocalModelCheck.checkLocalModel`. -/
def proposeLocalModelHyp (cb : ClauseBase) (st : State) (premises : Array Nat)
    (params : HypParams := {}) : Option LocalGraph :=
  match runHyp cb st premises params with
  | .openGraph g => some g
  | _ => none

end Sabrina.OWL2.Hypertableau
