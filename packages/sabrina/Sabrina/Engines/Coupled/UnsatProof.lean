import Sabrina.Engines.Coupled.Context

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-! ### 4. Proof-Producing UNSAT Tableau (`proveUnsatCoupled`) -/

/-- Linear proof step logged during deterministic propagation in `proveUnsatCoupled`. -/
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
  | introNom (a : Individual) (j : Nat)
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
    | .introNom a j => .introNom a j acc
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
  chainsCheckedEdges : Nat := 0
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

private def PState.addLabelLocal (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps : PState)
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
private def checkEdgeClashes (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps : PState)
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
private partial def PState.propagate (c : CoreTBox p) (sctx : CoupledSearchCtx) (ps0 : PState) :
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
      let exR := sctx.ctx.existByRole.getD rE #[]
      if !exR.isEmpty then
        let yLL := ps.labelLists.getD y #[]
        if yLL.size < exR.size then
          for f in yLL do
            if sctx.hasExistFiller.getD f false then
              for k in sctx.existByRoleFiller.getD (rE, f) #[] do
                if !ps.branch.hasLabel x k then
                  ps := ps.addLabelLocal c sctx x k
                  steps := steps.push (.existIntro x y rE f k)
                  if ps.clash.isSome then return (ps, steps)
        else
          for (f, k) in exR do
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
          -- `L(v) ⊆ L(u)` now: every `k ∈ L(v)` outside the exceptions is transferred too
          -- (exceptions are computed over `origNodeOf`, which is `st.nodeOf` when unstacked).
          if sctx.origNodeCount == sctx.st.rep.size then
            if let some opn := sctx.satTransferOpen.getD v none then
              let mut tr := ps.transferred
              ps := { ps with transferred := {} }
              for k in sctx.st.labelList.getD v #[] do
                if !opn.contains k then tr := tr.insert (u, k)
              ps := { ps with transferred := tr }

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
      if !sctx.negObjByRole.isEmpty then
        for (rIn, src) in ps.inEdges.getD u #[] do
          for (ja, jb, idx) in sctx.negObjByRole.getD rIn #[] do
            if jb == j && ps.branch.hasLabel src ja then
              return ({ ps with clash := some (.clashNegObj src u idx) }, steps)
        for (rOut, dst) in ps.outEdges.getD u #[] do
          for (ja, jb, idx) in sctx.negObjByRole.getD rOut #[] do
            if ja == j && ps.branch.hasLabel dst jb then
              return ({ ps with clash := some (.clashNegObj u dst idx) }, steps)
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
          -- `u` is gone: `applyMerge` re-queued every label of `uPrev`, so the rest of this item
          -- must not log steps on `u` (the checker would see an empty node).
          continue
      | none =>
        ps := { ps with nomNodes := ps.nomNodes.insert j u }
      -- ABox object assertions on `j`, in both directions: the partner individual's node is
      -- reused, or introduced (`introNom`), and the asserted edge added (`aboxObj`).
      let uc := (ps.nomNodes[j]?).getD u
      if ps.branch.hasLabel uc j then
        let outs := (sctx.objAssByNom.getD j #[]).map fun (r, jb, idx) => (r, jb, idx, true)
        let ins := (sctx.objAssByTgt.getD j #[]).map fun (r, ja, idx) => (r, ja, idx, false)
        for (r, jo, idx, fwd) in outs ++ ins do
          if ps.clash.isSome then return (ps, steps)
          let w? : Option Nat := match ps.nomNodes[jo]? with
            | some w => if ps.branch.hasLabel w jo then some w else none
            | none => none
          if w?.isNone && c.table.nodes.size > 10000 && ps.nomNodes.size ≥ 16 then
            continue
          let w ← match w? with
            | some w => pure w
            | none =>
              match c.concept jo with
              | .nom a true =>
                let w := ps.branch.nextNode
                let b' : RBranch := { ps.branch with
                  labels := ps.branch.labels.alter w fun o => some ((o.getD {}).insert jo)
                  nextNode := w + 1 }
                steps := steps.push (.introNom a jo)
                ps := { ps with
                  branch := b'
                  activeNodes := ps.activeNodes.push w
                  labelLists := ps.labelLists.insert w #[jo]
                  labelQueue := ps.labelQueue.push (w, jo)
                  nomNodes := ps.nomNodes.insert jo w }
                pure w
              | _ => pure uc
          if w == uc && !(match c.concept jo with | .nom _ true => ps.branch.hasLabel uc jo | _ => false) then
            continue
          let (x, y) := if fwd then (uc, w) else (w, uc)
          if !ps.branch.edges.contains (r, x, y) then
            steps := steps.push (if fwd then .aboxObj uc w idx else .aboxObj w uc idx)
            let (ps1, steps1) := addEdgeClosed ps steps r x y
            ps := ps1; steps := steps1
            if ps.clash.isSome then return (ps, steps)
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
    if sctx.hasExistFiller.getD j false then
      for (rIn, pSrc) in ps.inEdges.getD u #[] do
        for k in sctx.existByRoleFiller.getD (rIn, j) #[] do
          if !ps.branch.hasLabel pSrc k then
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

  -- 6. Role chains (fire 2-step / k-step chains only when new edges were added)
  if !c.chains.isEmpty && ps.branch.edges.size > ps.chainsCheckedEdges then
    let mut chainsByPair : Std.HashMap (Nat × Nat) (Array (Nat × Nat)) := {}
    let mut chainFirst : Std.HashSet Nat := {}
    for ci in [0:c.chains.size] do
      let ch := c.chains[ci]!
      if ch.body.size == 2 then
        let key := (ch.body[0]!, ch.body[1]!)
        chainFirst := chainFirst.insert ch.body[0]!
        chainsByPair := chainsByPair.alter key fun o => some ((o.getD #[]).push (ch.head, ci))
    let mut firedChain := false
    if !chainsByPair.isEmpty then
      for u in ps.activeNodes do
        for (e0, mid) in ps.outEdges.getD u #[] do
          if !chainFirst.contains e0 then continue
          for (e1, w) in ps.outEdges.getD mid #[] do
            if let some heads := chainsByPair[(e0, e1)]? then
              for (head, ci) in heads do
                if !ps.branch.edges.contains (head, u, w) then
                  steps := steps.push (.roleChain #[u, mid, w] #[e0, e1] ci)
                  let (ps1, steps1) := addEdgeClosed ps steps head u w
                  ps := ps1; steps := steps1
                  firedChain := true
                  if ps.clash.isSome then return (ps, steps)
    if firedChain then
      let (ps2, steps2) := ps.propagate c sctx
      return (ps2, steps ++ steps2)
    else
      ps := { ps with chainsCheckedEdges := ps.branch.edges.size }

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

private def PState.stateHash (ps : PState) : UInt64 := Id.run do
  let mut h : UInt64 := hash ps.branch.nextNode
  for u in ps.activeNodes do
    for k in ps.labelLists.getD u #[] do
      h := h ^^^ mixHash (hash u) (hash k)
    for (ρ, w) in ps.outEdges.getD u #[] do
      h := h ^^^ mixHash (hash ρ) (mixHash (hash u) (hash w))
  return h

/-- Exact proof-producing tableau search for UNSAT (`IntRefute`) with global call budget
    and failed-state memoization (`failed` hashes). -/
private partial def proveUnsatAux (c : CoreTBox p) (sctx : CoupledSearchCtx)
    (budget : Nat) (ps0 : PState) (failed : Std.HashSet UInt64 := {})
    (maxAnonNodes : Nat := 128) (useChainPrio : Bool := false)
    (unitFuel : Nat := if c.table.nodes.size ≤ 4096 then 2048 else if sctx.objAssByNom.isEmpty then 256 else 0) :
    Option IntRefute × Nat × Std.HashSet UInt64 := Id.run do
  if budget == 0 then return (none, 0, failed)
  let mut rem := budget - 1
  let (ps, steps) := ps0.propagate c sctx
  if let some cl := ps.clash then
    return (some (wrapPSteps steps cl), rem, failed)
  let stHash := ps.stateHash
  if failed.contains stHash then
    return (none, rem, failed)
  let mut failed := failed
  let failOut := fun (r : Nat) (f : Std.HashSet UInt64) =>
    (none, r, if r > 0 then f.insert stHash else f)
  let t := c.table
  -- Rule order: nodes connected to the query root (node 0) first, then the rest (individuals
  -- of a large ABox), so expansions near the root are not crowded out by unrelated ones.
  let (near, far) : Array Nat × Array Nat := Id.run do
    let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert 0
    let mut q : Array Nat := #[0]
    let mut h := 0
    while h < q.size do
      let u := q[h]!
      h := h + 1
      for (_, w) in (ps.outEdges.getD u #[]) ++ (ps.inEdges.getD u #[]) do
        if !seen.contains w then
          seen := seen.insert w
          q := q.push w
    let active : Std.HashSet Nat := ps.activeNodes.foldl (·.insert ·) {}
    let near := q.filter active.contains
    return (near, ps.activeNodes.filter (!seen.contains ·))
  let order := near ++ far

  -- Immediate existential-vs-universal clash (`∃ρ'.f` + `∀ρ.¬f` with `ρ' ⊑ ρ`):
  -- check BEFORE Priority 0 / 0b so a 1-step contradiction closes immediately without
  -- running unit-prop on unrelated nodes in the branch.
  for u in order do
    let lls := ps.labelLists.getD u #[]
    for j in lls do
      if !ps.expanded.contains (u, j) then
        let rf? : Option (Nat × Nat × Nat) := match t.nodes.getD j .top with
          | .some ρ' f => some (ρ', f, 1)
          | .min cnt ρ' f => if cnt ≥ 1 then some (ρ', f, cnt) else none
          | _ => none
        if let some (ρ', f, cnt) := rf? then
          if let some nf := sctx.dualOf.getD f none then
            let sup := sctx.ix.superRoles.getD ρ' #[]
            if let some jAll := lls.find? (fun jAll => match t.nodes.getD jAll .top with
                | .all ρ g => g == nf && sup.contains ρ
                | _ => false) then
              if ps.branch.nextNode + cnt ≤ maxAnonNodes + ps.nomNodes.size then
                let w := ps.branch.nextNode
                let b' := ps.branch.addMinWitnesses u ρ' f cnt
                let mut steps' := steps.push (.existsElim u j)
                let mut ps' : PState := { ps with
                  branch := b'
                  expanded := ps.expanded.insert (u, j)
                  activeNodes := ps.activeNodes.push w
                  labelLists := ps.labelLists.insert w #[f]
                  outEdges := ps.outEdges.alter u fun o => some ((o.getD #[]).push (ρ', w))
                  inEdges := ps.inEdges.alter w fun o => some ((o.getD #[]).push (ρ', u)) }
                for supR in sup do
                  if !ps'.branch.edges.contains (supR, u, w) then
                    ps' := ps'.addEdgeLocal supR u w
                    steps' := steps'.push (.roleSub u w ρ' supR)
                if let .all ρ g := t.nodes.getD jAll .top then
                  ps' := ps'.addLabelLocal c sctx w g
                  steps' := steps'.push (.allElim u w jAll ρ)
                  if let some cl := ps'.clash then
                    return (some (wrapPSteps steps' cl), rem, failed)

  -- Priority 0: Unit disjunction elimination (immediately-clashing disjunct first!)
  let rec immClashes (fuel u k : Nat) : Bool :=
    (match c.concept k with | .bottom => true | _ => false) ||
    (match sctx.dualOf.getD k none with | some nk => ps.branch.hasLabel u nk | none => false) ||
    (match sctx.st.nodeOf[k]? with
      | some v => v < sctx.st.rep.size && sctx.st.clashed.getD v false
      | none => false) ||
    (match c.concept k with
     | .nom _ true =>
       (match ps.nomNodes[k]? with
        | some uPrev => uPrev != u && ps.branch.hasLabel uPrev k &&
            (ps.branch.negs.contains (uPrev, u) || ps.branch.negs.contains (u, uPrev))
        | none => false) ||
       (sctx.diffIndByNom.getD k #[]).any (fun (jb, _) => ps.branch.hasLabel u jb) ||
       (!sctx.negObjByRole.isEmpty && (Id.run do
         for (rIn, src) in ps.inEdges.getD u #[] do
           for sup in sctx.ix.superRoles.getD rIn #[] do
             for (ja, jb, _) in sctx.negObjByRole.getD sup #[] do
               if jb == k && ps.branch.hasLabel src ja then return true
         for (rOut, dst) in ps.outEdges.getD u #[] do
           for sup in sctx.ix.superRoles.getD rOut #[] do
             for (ja, jb, _) in sctx.negObjByRole.getD sup #[] do
               if ja == k && ps.branch.hasLabel dst jb then return true
         return false))
     | _ => false) ||
    (match fuel with
     | 0 => false
     | fuel' + 1 =>
       match t.nodes.getD k .top with
       | .conj l r => immClashes fuel' u l || immClashes fuel' u r
       | .disj l r => immClashes fuel' u l && immClashes fuel' u r
       | .all ρ g =>
         ((ps.outEdges.getD u #[]).any fun (rE, w) =>
           (sctx.ix.superRoles.getD rE #[]).contains ρ && immClashes fuel' w g) ||
         ((ps.labelLists.getD u #[]).any fun jEx =>
           match t.nodes.getD jEx .top with
           | .some ρ' f | .min (_ + 1) ρ' f =>
             (sctx.ix.superRoles.getD ρ' #[]).contains ρ &&
             sctx.dualOf.getD f none == some g
           | _ => false)
       | _ => false)
  for u in order do
    for j in ps.labelLists.getD u #[] do
      if let .disj l r := t.nodes.getD j .top then
        if !ps.branch.hasLabel u l && !ps.branch.hasLabel u r then
          let lClash := immClashes 4 u l
          let rClash := immClashes 4 u r
          if lClash || rClash then
            if unitFuel > 0 then
              if lClash then
                let (psL, stepsL) := (ps.addLabelLocal c sctx u l).propagate c sctx
                if let some clL := psL.clash then
                  let pfL := wrapPSteps stepsL clL
                  if rClash then
                    let (psR, stepsR) := (ps.addLabelLocal c sctx u r).propagate c sctx
                    if let some clR := psR.clash then
                      return (some (wrapPSteps steps (.disjElim u j pfL (wrapPSteps stepsR clR))), budget, failed)
                  let (pfR?, rem2, f2) := proveUnsatAux c sctx budget (ps.addLabelLocal c sctx u r) failed maxAnonNodes useChainPrio (unitFuel - 1)
                  let some pfR := pfR? | return failOut rem2 f2
                  return (some (wrapPSteps steps (.disjElim u j pfL pfR)), rem2, f2)
              if rClash then
                let (psR, stepsR) := (ps.addLabelLocal c sctx u r).propagate c sctx
                if let some clR := psR.clash then
                  let pfR := wrapPSteps stepsR clR
                  let (pfL?, rem1, f1) := proveUnsatAux c sctx budget (ps.addLabelLocal c sctx u l) failed maxAnonNodes useChainPrio (unitFuel - 1)
                  let some pfL := pfL? | return failOut rem1 f1
                  return (some (wrapPSteps steps (.disjElim u j pfL pfR)), rem1, f1)
            let (pfL?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u l) failed maxAnonNodes useChainPrio unitFuel
            let some pfL := pfL? | return failOut rem1 f1
            if checkIntRefute c sctx.ix sctx.st ps.branch pfL then
              return (some (wrapPSteps steps pfL), rem1, f1)
            let (pfR?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u r) f1 maxAnonNodes useChainPrio unitFuel
            let some pfR := pfR? | return failOut rem2 f2
            return (some (wrapPSteps steps (.disjElim u j pfL pfR)), rem2, f2)

  -- Priority 0b: Contrapositive unit propagation on `tboxConjByNegRhs` (edge-firing `.all` only)
  -- and `unsupByNegRhs`: when `u` has `¬rhs`, all conjuncts of `lhs` except one `k` are already
  -- in `u`, and `dualOf[k] = some nk` is not, adding `k` immediately triggers `lhs ⊑ rhs` and
  -- clashes with `¬rhs` in 1 step, forcing `nk`.
  if (!sctx.tboxConjByNegRhs.isEmpty || !sctx.unsupByNegRhs.isEmpty) && unitFuel > 0 && c.table.nodes.size ≤ 4096 then
    for u in order do
      for j in ps.labelLists.getD u #[] do
        if sctx.isNegRhs.getD j false then
          for (lhs, rhs) in sctx.unsupByNegRhs.getD j #[] do
            if !ps.branch.hasLabel u rhs then
              let leaves := collectConjLeavesP t (t.nodes.size + 1) lhs
              let mut missCnt := 0
              let mut missK := 0
              for k in leaves do
                if !ps.branch.hasLabel u k then
                  missCnt := missCnt + 1
                  missK := k
                  if missCnt ≥ 2 then break
              if missCnt == 1 then
                let k := missK
                if let some nk := sctx.dualOf.getD k none then
                  if !ps.branch.hasLabel u nk then
                    let (psPos, stepsPos) := (ps.addLabelLocal c sctx u k).propagate c sctx
                    if let some clPos := psPos.clash then
                      let pfPos := wrapPSteps stepsPos clPos
                      let (pfNeg?, rem2, f2) := proveUnsatAux c sctx budget (ps.addLabelLocal c sctx u nk) failed maxAnonNodes useChainPrio (unitFuel - 1)
                      let some pfNeg := pfNeg? | return failOut rem2 f2
                      return (some (wrapPSteps steps (.choose u k nk pfPos pfNeg)), rem2, f2)
          for (rhs, leaves) in sctx.tboxConjByNegRhs.getD j #[] do
            if !ps.branch.hasLabel u rhs then
              let mut missCnt := 0
              let mut missK := 0
              for k in leaves do
                if !ps.branch.hasLabel u k then
                  missCnt := missCnt + 1
                  missK := k
                  if missCnt ≥ 2 then break
              if missCnt == 1 then
                let k := missK
                if let some nk := sctx.dualOf.getD k none then
                  if !ps.branch.hasLabel u nk then
                    let nkFiresEdge :=
                      sctx.tboxAllByNegFiller.contains nk ||
                      sctx.unsupAllByNegFiller.contains nk ||
                      sctx.tboxConjByNegRhs.contains nk ||
                      match t.nodes.getD nk .top with
                      | .all ρ _ => (ps.outEdges.getD u #[]).any fun (rE, _) =>
                          (sctx.ix.superRoles.getD rE #[]).contains ρ
                      | _ => (sctx.tboxByLhs.getD nk #[]).any fun (rhs2, _) =>
                          match t.nodes.getD rhs2 .top with
                          | .all ρ _ => (ps.outEdges.getD u #[]).any fun (rE, _) =>
                              (sctx.ix.superRoles.getD rE #[]).contains ρ
                          | _ => false
                    if nkFiresEdge then
                      let (psPos, stepsPos) := (ps.addLabelLocal c sctx u k).propagate c sctx
                      if let some clPos := psPos.clash then
                        let pfPos := wrapPSteps stepsPos clPos
                        let (pfNeg?, rem2, f2) := proveUnsatAux c sctx budget (ps.addLabelLocal c sctx u nk) failed maxAnonNodes useChainPrio (unitFuel - 1)
                        let some pfNeg := pfNeg? | return failOut rem2 f2
                        return (some (wrapPSteps steps (.choose u k nk pfPos pfNeg)), rem2, f2)
  if !sctx.tboxAllByNegFiller.isEmpty && unitFuel > 0 && c.table.nodes.size ≤ 4096 then
    for u in order do
      for (rE, w) in ps.outEdges.getD u #[] do
        let supRE := sctx.ix.superRoles.getD rE #[]
        for ng in ps.labelLists.getD w #[] do
          if sctx.isNegRhs.getD ng false then
            let arr := sctx.tboxAllByNegFiller.getD ng #[]
            if arr.size ≤ 64 then
              for (lhs, ρ) in arr do
                if supRE.contains ρ && !ps.branch.hasLabel u lhs then
                  if let some nl := sctx.dualOf.getD lhs none then
                    if !ps.branch.hasLabel u nl && sctx.isNegRhs.getD nl false then
                      let (psPos, stepsPos) := (ps.addLabelLocal c sctx u lhs).propagate c sctx
                      if let some clPos := psPos.clash then
                        let pfPos := wrapPSteps stepsPos clPos
                        let (pfNeg?, rem2, f2) := proveUnsatAux c sctx budget (ps.addLabelLocal c sctx u nl) failed maxAnonNodes useChainPrio (unitFuel - 1)
                        let some pfNeg := pfNeg? | return failOut rem2 f2
                        return (some (wrapPSteps steps (.choose u lhs nl pfPos pfNeg)), rem2, f2)

  -- Priority 1: `.max cnt sRole d` qualifier choice, `.max`-relevant existentials, & merge
  let expandExist := fun (u j ρ f cnt : Nat) (rem : Nat) (f0 : Std.HashSet UInt64) => Id.run do
    -- At most `maxAnonNodes` anonymous nodes; nodes introduced for individuals (`nomNodes`) do not count,
    -- or a large ABox would leave no room for any existential.
    if ps.branch.nextNode + cnt > maxAnonNodes + ps.nomNodes.size then return failOut rem f0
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
      if let some cl := checkEdgeClashes c sctx ps' ρ u w then
        return (some (wrapPSteps steps' cl), rem, f0)
      for sup in sctx.ix.superRoles.getD ρ #[] do
        if !ps'.branch.edges.contains (sup, u, w) then
          ps' := ps'.addEdgeLocal sup u w
          steps' := steps'.push (.roleSub u w ρ sup)
          if let some cl := checkEdgeClashes c sctx ps' sup u w then
            return (some (wrapPSteps steps' cl), rem, f0)
      if ρ < t.roles.size then
        let invR := sctx.ix.inverse.getD ρ ρ
        if !ps'.branch.edges.contains (invR, w, u) then
          ps' := ps'.addEdgeLocal invR w u
          steps' := steps'.push (.roleInv u w ρ)
          if let some cl := checkEdgeClashes c sctx ps' invR w u then
            return (some (wrapPSteps steps' cl), rem, f0)
          for sup in sctx.ix.superRoles.getD invR #[] do
            if !ps'.branch.edges.contains (sup, w, u) then
              ps' := ps'.addEdgeLocal sup w u
              steps' := steps'.push (.roleSub w u invR sup)
              if let some cl := checkEdgeClashes c sctx ps' sup w u then
                return (some (wrapPSteps steps' cl), rem, f0)
      for jAll in ps'.labelLists.getD u #[] do
        if let .all ρ' g' := t.nodes.getD jAll .top then
          if (sctx.ix.superRoles.getD ρ #[]).contains ρ' && !ps'.branch.hasLabel w g' then
            ps' := ps'.addLabelLocal c sctx w g'
            steps' := steps'.push (.allElim u w jAll ρ)
            if let some cl := ps'.clash then
              return (some (wrapPSteps steps' cl), rem, f0)
      -- Backward `existIntro` onto `w` from `u`'s labels along `inv(ρ)` super-roles
      if ρ < t.roles.size then
        let invR := sctx.ix.inverse.getD ρ ρ
        let uLL := ps'.labelLists.getD u #[]
        for rE in sctx.ix.superRoles.getD invR #[] do
          let exR := sctx.ctx.existByRole.getD rE #[]
          if !exR.isEmpty then
            if uLL.size < exR.size then
              for fu in uLL do
                if sctx.hasExistFiller.getD fu false then
                  for ku in sctx.existByRoleFiller.getD (rE, fu) #[] do
                    if !ps'.branch.hasLabel w ku then
                      ps' := ps'.addLabelLocal c sctx w ku
                      steps' := steps'.push (.existIntro w u rE fu ku)
                      if let some cl := ps'.clash then
                        return (some (wrapPSteps steps' cl), rem, f0)
            else
              for (fu, ku) in exR do
                if ps'.branch.hasLabel u fu && !ps'.branch.hasLabel w ku then
                  ps' := ps'.addLabelLocal c sctx w ku
                  steps' := steps'.push (.existIntro w u rE fu ku)
                  if let some cl := ps'.clash then
                    return (some (wrapPSteps steps' cl), rem, f0)
    let (pf?, rem1, f1) := proveUnsatAux c sctx rem ps' f0 maxAnonNodes useChainPrio
    match pf? with
    | some pf => return (some (wrapPSteps steps' pf), rem1, f1)
    | none => return failOut rem1 f1

  -- Priority 0.5 (all nodes, root-first): immediately-violated `.max` merges, violated-`.max`
  -- disjunctions, and `minEdgeHit` on `unsupEntries` before per-node branching can stall on node 0.
  if !ps.nomNodes.isEmpty then
    -- 0.5a: `maxMerge` on any node that already has `cnt + 1` qualified neighbors
    for u in order do
      for j in ps.labelLists.getD u #[] do
        if let .max cnt sRole d := t.nodes.getD j .top then
          let mut qualW : Array Nat := #[]
          let mut qualR : Array Nat := #[]
          let mut seenW : Std.HashSet Nat := {}
          for (rE, w) in ps.outEdges.getD u #[] do
            if (sctx.ix.superRoles.getD rE #[]).contains sRole && !seenW.contains w && ps.branch.hasLabel w d then
              seenW := seenW.insert w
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
                  let (pfM?, remM, fM) := proveUnsatAux c sctx rem psM failed maxAnonNodes useChainPrio
                  rem := remM
                  failed := fM
                  let some pfM := pfM? | return failOut rem failed
                  brs := (wa, wb, pfM) :: brs
            return (some (wrapPSteps steps (.maxMerge u j ws rs brs)), rem, failed)
    -- 0.5a2: if any node `u` has `.max cnt sRole _` and at least `cnt + 1` distinct nominal
    -- `.some`/edge targets on `sRole`, expand an unexpanded nominal `.some` on `sRole` immediately
    -- (e.g. `ChateauDYchemSauterne` with `≤1 hasColor`, `∃hasColor.{White}`, `∃hasColor.{Red}`).
    for u in order do
      for j in ps.labelLists.getD u #[] do
        if let .max cnt sRole _ := t.nodes.getD j .top then
          let mut nomFills : Array Nat := #[]
          let mut unexp? : Option (Nat × Nat × Nat) := none
          for (rE, w) in ps.outEdges.getD u #[] do
            if (sctx.ix.superRoles.getD rE #[]).contains sRole then
              for kw in ps.labelLists.getD w #[] do
                if let .nom _ true := c.concept kw then
                  if !nomFills.contains kw then nomFills := nomFills.push kw
          for j2 in ps.labelLists.getD u #[] do
            let rf? : Option (Nat × Nat) := match t.nodes.getD j2 .top with
              | .some ρ f => some (ρ, f)
              | .min 1 ρ f => some (ρ, f)
              | _ => none
            if let some (ρ, f) := rf? then
              if (sctx.ix.superRoles.getD ρ #[]).contains sRole then
                if let .nom _ true := c.concept f then
                  if !nomFills.contains f then nomFills := nomFills.push f
                  if unexp?.isNone && !ps.expanded.contains (u, j2) then
                    let sat := (ps.outEdges.getD u #[]).any fun (rE, w) =>
                      (sctx.ix.superRoles.getD rE #[]).contains ρ && ps.branch.hasLabel w f
                    if !sat then unexp? := some (j2, ρ, f)
          if nomFills.size ≥ cnt + 1 then
            if let some (j2, ρ, f) := unexp? then
              return expandExist u j2 ρ f 1 rem failed
    -- 0.5b: open disjunction containing an already-violated `.max` disjunct
    let maxViolatedPre := fun (u k : Nat) =>
      match t.nodes.getD k .top with
      | .max cnt sRole d =>
        let dIsTop := match c.concept d with | .top => true | _ => false
        let qualCnt := (ps.outEdges.getD u #[]).foldl (init := 0) fun acc (rE, w) =>
          if (sctx.ix.superRoles.getD rE #[]).contains sRole && (dIsTop || ps.branch.hasLabel w d) then acc + 1 else acc
        qualCnt ≥ cnt + 1
      | _ => false
    for u in order do
      for j in ps.labelLists.getD u #[] do
        if let .disj l r := t.nodes.getD j .top then
          if !ps.branch.hasLabel u l && !ps.branch.hasLabel u r &&
              (maxViolatedPre u l || maxViolatedPre u r) then
            let (pfL?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u l) failed maxAnonNodes useChainPrio
            let some pfL := pfL? | return failOut rem1 f1
            if checkIntRefute c sctx.ix sctx.st ps.branch pfL then
              return (some (wrapPSteps steps pfL), rem1, f1)
            let (pfR?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u r) f1 maxAnonNodes useChainPrio
            let some pfR := pfR? | return failOut rem2 f2
            if checkIntRefute c sctx.ix sctx.st ps.branch pfR then
              return (some (wrapPSteps steps pfR), rem2, f2)
            return (some (wrapPSteps steps (.disjElim u j pfL pfR)), rem2, f2)
    -- 0.5c: `unsupEntries` rule where all supported conjuncts are present, `rhs` is contradicted
    -- on `u` (directly via `¬rhs` or via saturation subsumption of a negated label on `u`), and
    -- a missing `.min cnt ρ f` (`cnt ≥ 2`) already has `≥ cnt` qualifying edges on `u`
    -- (e.g. `Wine ⊓ ≥2 madeFromGrape ⊑ Meritage`, or `Object_2_Shape` with `¬Quadrilateral`).
    if !sctx.unsupEntries.isEmpty && (c.table.nodes.size ≤ 10000 || sctx.objAssByNom.isEmpty) then
      for u in order do
        for (_, rhs, leaves) in sctx.unsupEntries do
          if !ps.branch.hasLabel u rhs && leaves.all (fun (k, isU) => isU || ps.branch.hasLabel u k) then
            let rhsRelevant :=
              sctx.negObjByRole.isEmpty ||
              (match sctx.dualOf.getD rhs none with
               | some nr => ps.branch.hasLabel u nr | none => false) ||
              (match sctx.st.nodeOf[rhs]? with
               | some vr =>
                 let vrLab := sctx.st.labels.getD vr {}
                 (ps.labelLists.getD u #[]).any fun j =>
                   match sctx.dualOf.getD j none with
                   | some nj => vrLab.contains nj
                   | none => false
               | none => false)
            if rhsRelevant then
              for (k, isU) in leaves do
                if isU && !ps.branch.hasLabel u k then
                  let hit := match t.nodes.getD k .top with
                    | .min cnt ρ f =>
                      cnt ≥ 2 &&
                      let fIsTop := match c.concept f with | .top => true | _ => false
                      let qualCnt := (ps.outEdges.getD u #[]).foldl (init := 0) fun acc (rE, w) =>
                        if (sctx.ix.superRoles.getD rE #[]).contains ρ && (fIsTop || ps.branch.hasLabel w f) then acc + 1 else acc
                      qualCnt ≥ cnt
                    | _ => false
                  if hit then
                    if let some nk := sctx.dualOf.getD k none then
                      if !ps.branch.hasLabel u nk then
                        let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u k) failed maxAnonNodes useChainPrio
                        let some pfPos := pfPos? | return failOut rem1 f1
                        if checkIntRefute c sctx.ix sctx.st ps.branch pfPos then
                          return (some (wrapPSteps steps pfPos), rem1, f1)
                        let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u nk) f1 maxAnonNodes useChainPrio
                        let some pfNeg := pfNeg? | return failOut rem2 f2
                        if checkIntRefute c sctx.ix sctx.st ps.branch pfNeg then
                          return (some (wrapPSteps steps pfNeg), rem2, f2)
                        return (some (wrapPSteps steps (.choose u k nk pfPos pfNeg)), rem2, f2)
    -- 0.5d: distinct-witness nodes (in `ps.branch.negs`) with open nominal disjunctions
    -- (pigeonhole over finite `ObjectOneOf` domains; pick the smallest open disjunction first).
    if !ps.branch.negs.isEmpty then
      let mut bestNomDisj? : Option (Nat × Nat × Nat × Nat × Nat) := none
      for u in order do
        let inNegs := ps.branch.negs.any fun (a, b) => a == u || b == u
        if inNegs then
          for j in ps.labelLists.getD u #[] do
            if let .disj l r := t.nodes.getD j .top then
              if !ps.branch.hasLabel u l && !ps.branch.hasLabel u r then
                let isNomBranch :=
                  (match c.concept l with | .nom _ true => true | _ => false) ||
                  (match c.concept r with | .nom _ true => true | _ => false)
                if isNomBranch then
                  let w := disjLeafWeight t 8 l + disjLeafWeight t 8 r
                  let better := match bestNomDisj? with
                    | none => true
                    | some (bw, _, _, _, _) => w < bw
                  if better then bestNomDisj? := some (w, u, j, l, r)
      if let some (_, u, j, l, r) := bestNomDisj? then
        let lIsNom := match c.concept l with | .nom _ true => true | _ => false
        if lIsNom then
          let (pfL?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u l) failed maxAnonNodes useChainPrio unitFuel
          let some pfL := pfL? | return failOut rem1 f1
          let (pfR?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u r) f1 maxAnonNodes useChainPrio unitFuel
          let some pfR := pfR? | return failOut rem2 f2
          return (some (wrapPSteps steps (.disjElim u j pfL pfR)), rem2, f2)
        else
          let (pfR?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u r) failed maxAnonNodes useChainPrio unitFuel
          let some pfR := pfR? | return failOut rem1 f1
          let (pfL?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u l) f1 maxAnonNodes useChainPrio unitFuel
          let some pfL := pfL? | return failOut rem2 f2
          return (some (wrapPSteps steps (.disjElim u j pfL pfR)), rem2, f2)
    -- 0.5e: unexpanded `.min cnt ρ f` (`cnt ≥ 2`) on a node constrained by `negObjByRole`
    -- where `f` is a nominal disjunction with strictly fewer than `cnt` non-blocked nominals
    -- (guaranteed pigeonhole contradiction).
    if !sctx.negObjByRole.isEmpty then
      let nodeCap := maxAnonNodes + ps.nomNodes.size
      let rec collectNomLeaves (fuel k : Nat) (acc : Array Nat) : Option (Array Nat) :=
        match fuel with
        | 0 => none
        | fuel' + 1 =>
          match t.nodes.getD k .top with
          | .disj l r =>
            match collectNomLeaves fuel' l acc with
            | some acc1 => collectNomLeaves fuel' r acc1
            | none => none
          | _ =>
            match c.concept k with
            | .nom _ true => some (acc.push k)
            | _ => none
      for u in order do
        for j in ps.labelLists.getD u #[] do
          if !ps.expanded.contains (u, j) then
            if let .min cnt ρ f := t.nodes.getD j .top then
              if cnt ≥ 2 && ps.branch.nextNode + cnt ≤ nodeCap then
                let sups := sctx.ix.superRoles.getD ρ #[]
                if sups.any sctx.negObjByRole.contains then
                  let fDisj? : Option Nat :=
                    match t.nodes.getD f .top with
                    | .disj .. => some f
                    | _ => (sctx.tboxByLhs.getD f #[]).findSome? fun (rhs, _) =>
                        match t.nodes.getD rhs .top with
                        | .disj .. => some rhs
                        | _ => none
                  if let some fDisj := fDisj? then
                    if let some noms := collectNomLeaves 128 fDisj #[] then
                      let mut blocked : Std.HashSet Nat := {}
                      for sup in sups do
                        for (ja, jb, _) in sctx.negObjByRole.getD sup #[] do
                          if ps.branch.hasLabel u ja then blocked := blocked.insert jb
                      let allowed := noms.foldl (init := 0) fun acc nk =>
                        if blocked.contains nk then acc else acc + 1
                      if allowed < cnt then
                        return expandExist u j ρ f cnt rem failed

  -- When the branch has ABox individuals (`!ps.nomNodes.isEmpty`), expand every priority on one
  -- node before the next in `order` (root first) so unrelated individuals do not crowd out node 0;
  -- otherwise run priority-first across all active nodes.
  let groups : Array (Array Nat) :=
    if ps.nomNodes.isEmpty then #[order]
    else order.map fun u => #[u]
  for grp in groups do
    if grp.isEmpty then continue
    for u in grp do
      let mut maxRolesU : Array Nat := #[]
      for j in ps.labelLists.getD u #[] do
        if let .max cnt sRole d := t.nodes.getD j .top then
          maxRolesU := maxRolesU.push sRole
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
                let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx w d) failed maxAnonNodes useChainPrio
                let some pfPos := pfPos? | return failOut rem1 f1
                let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx w nd) f1 maxAnonNodes useChainPrio
                let some pfNeg := pfNeg? | return failOut rem2 f2
                return (some (wrapPSteps steps (.choose w d nd pfPos pfNeg)), rem2, f2)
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
                  let (pfM?, remM, fM) := proveUnsatAux c sctx rem psM failed maxAnonNodes useChainPrio
                  rem := remM
                  failed := fM
                  let some pfM := pfM? | return failOut rem failed
                  brs := (wa, wb, pfM) :: brs
            return (some (wrapPSteps steps (.maxMerge u j ws rs brs)), rem, failed)
      -- 1c. If `u` has a `.max` bound on `sRole`, expand any unexpanded `.some`/`.min` on sub-roles of `sRole` FIRST!
      if !maxRolesU.isEmpty then
        for j in ps.labelLists.getD u #[] do
          if ps.expanded.contains (u, j) then continue
          let needCnt? : Option (Nat × Nat × Nat) := match t.nodes.getD j .top with
            | .some ρ f =>
              if maxRolesU.any (fun sRole => (sctx.ix.superRoles.getD ρ #[]).contains sRole) then
                let sat := (ps.outEdges.getD u #[]).any fun (rE, w) =>
                  (sctx.ix.superRoles.getD rE #[]).contains ρ && ps.branch.hasLabel w f
                if sat then none else some (ρ, f, 1)
              else none
            | .min cnt ρ f =>
              if cnt ≥ 1 && maxRolesU.any (fun sRole => (sctx.ix.superRoles.getD ρ #[]).contains sRole) then
                if cnt == 1 then
                  let sat := (ps.outEdges.getD u #[]).any fun (rE, w) =>
                    (sctx.ix.superRoles.getD rE #[]).contains ρ && ps.branch.hasLabel w f
                  if sat then none else some (ρ, f, 1)
                else some (ρ, f, cnt)
              else none
            | _ => none
          if let some (ρ, f, cnt) := needCnt? then
            return expandExist u j ρ f cnt rem failed

    -- Priority 1.5a (O(1) indexed): direct `¬rhs` hits in `unsupByNegRhs` before full scan
    if !sctx.unsupByNegRhs.isEmpty then
      for u in grp do
        for j in ps.labelLists.getD u #[] do
          for (lhs, rhs) in sctx.unsupByNegRhs.getD j #[] do
            if !ps.branch.hasLabel u rhs then
              let leaves := (collectConjLeavesP t (t.nodes.size + 1) lhs).map fun k => (k, sctx.isUnsupArr.getD k false)
              if leaves.all (fun (k, isU) => isU || ps.branch.hasLabel u k) then
                for (k, _) in leaves do
                  if !ps.branch.hasLabel u k then
                    if let some nk := sctx.dualOf.getD k none then
                      if !ps.branch.hasLabel u nk then
                        let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u k) failed maxAnonNodes useChainPrio
                        let some pfPos := pfPos? | return failOut rem1 f1
                        if checkIntRefute c sctx.ix sctx.st ps.branch pfPos then
                          return (some (wrapPSteps steps pfPos), rem1, f1)
                        let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u nk) f1 maxAnonNodes useChainPrio
                        let some pfNeg := pfNeg? | return failOut rem2 f2
                        if checkIntRefute c sctx.ix sctx.st ps.branch pfNeg then
                          return (some (wrapPSteps steps pfNeg), rem2, f2)
                        return (some (wrapPSteps steps (.choose u k nk pfPos pfNeg)), rem2, f2)

    -- Priority 1.5b: `unsupTBox` refutation via `.choose` when `¬rhs` is in `u` (or `rhs` clashes
    -- with a negated label in `u` via saturation subsumption or an `.all` neighbor)!
    -- First try rules where all supported conjuncts of `lhs` are already in `u`;
    -- otherwise allow chaining on a missing supported conjunct `k` whose dual is interned.
    if !sctx.unsupEntries.isEmpty && (c.table.nodes.size ≤ 10000 || sctx.objAssByNom.isEmpty) then
      for u in grp do
        for (_, rhs, leaves) in sctx.unsupEntries do
          if !ps.branch.hasLabel u rhs then
            let allSupPresent := leaves.all fun (k, isUnsup) =>
              isUnsup || ps.branch.hasLabel u k
            let negRhsPresent := match sctx.dualOf.getD rhs none with
              | some nr => ps.branch.hasLabel u nr | none => false
            let allRhsClashes := match t.nodes.getD rhs .top with
              | .all ρ g =>
                match sctx.dualOf.getD g none with
                | some ng =>
                  (ps.outEdges.getD u #[]).any fun (rE, w) =>
                    (sctx.ix.superRoles.getD rE #[]).contains ρ && ps.branch.hasLabel w ng
                | none => false
              | _ => false
            let rhsClashes := negRhsPresent || allRhsClashes ||
              if allSupPresent then
                (match sctx.st.nodeOf[rhs]? with
                 | some vr =>
                   let vrLab := sctx.st.labels.getD vr {}
                   (ps.labelLists.getD u #[]).any fun j =>
                     match sctx.dualOf.getD j none with
                     | some nj => vrLab.contains nj
                     | none => false
                 | none => false) ||
                (((sctx.ctx.conjByL.getD rhs #[]).any (fun (r, _) => ps.branch.hasLabel u r) ||
                  (sctx.conjByR.getD rhs #[]).any (fun (l, _) => ps.branch.hasLabel u l)) &&
                 ((ps.addLabelLocal c sctx u rhs).propagate c sctx).1.clash.isSome)
              else false
            if rhsClashes then
              let mut pick? : Option (Nat × Nat) := none
              if allSupPresent then
                for (k, _) in leaves do
                  if !ps.branch.hasLabel u k then
                    match sctx.dualOf.getD k none with
                    | some nk =>
                      if !ps.branch.hasLabel u nk then
                        pick? := some (k, nk); break
                    | none => pure ()
              else
                -- Chained `unsupTBox`: split on a missing supported conjunct `k` if `k` is an `unsupTBox` rhs
                for (k, isUnsup) in leaves do
                  if !ps.branch.hasLabel u k && !isUnsup &&
                     sctx.ctx.unsupTBox.any (fun e => e.2 == k) then
                    match sctx.dualOf.getD k none with
                    | some nk =>
                      if !ps.branch.hasLabel u nk then
                        pick? := some (k, nk); break
                    | none => pure ()
              if let some (k, nk) := pick? then
                let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u k) failed maxAnonNodes useChainPrio
                let some pfPos := pfPos? | return failOut rem1 f1
                if checkIntRefute c sctx.ix sctx.st ps.branch pfPos then
                  return (some (wrapPSteps steps pfPos), rem1, f1)
                let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u nk) f1 maxAnonNodes useChainPrio
                let some pfNeg := pfNeg? | return failOut rem2 f2
                if checkIntRefute c sctx.ix sctx.st ps.branch pfNeg then
                  return (some (wrapPSteps steps pfNeg), rem2, f2)
                return (some (wrapPSteps steps (.choose u k nk pfPos pfNeg)), rem2, f2)

    -- Priority 1.6: Contrapositive unit propagation for role-absorbed axioms (`lhs ⊑ ∀ρ.g` when a
    -- `ρ`-neighbor carries `¬g`, and `A ⊓ B ⊑ C` when `¬C` is present and the sole missing leaf `k`
    -- directly unlocks a role-absorbed `unsupAllByNegFiller` / `tboxAllByNegFiller` rule).
    if !sctx.unsupAllByNegFiller.isEmpty || !sctx.tboxAllByNegFiller.isEmpty ||
       (useChainPrio && !sctx.tboxConjByNegRhs.isEmpty) then
      for u in grp do
        if !sctx.tboxConjByNegRhs.isEmpty && (c.table.nodes.size ≤ 10000 || sctx.objAssByNom.isEmpty) then
          for j in ps.labelLists.getD u #[] do
            if sctx.isNegRhs.getD j false then
              for (rhs, leaves) in sctx.tboxConjByNegRhs.getD j #[] do
                if !ps.branch.hasLabel u rhs then
                  let mut missCnt := 0
                  let mut missK := 0
                  for k in leaves do
                    if !ps.branch.hasLabel u k then
                      missCnt := missCnt + 1
                      missK := k
                      if missCnt ≥ 2 then break
                  if missCnt == 1 then
                    let k := missK
                    if let some nk := sctx.dualOf.getD k none then
                      let nkIsAll := useChainPrio && match t.nodes.getD nk .top with | .all .. => true | _ => false
                      if !ps.branch.hasLabel u nk &&
                          (nkIsAll || sctx.unsupAllByNegFiller.contains nk || sctx.tboxAllByNegFiller.contains nk) then
                        let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u k) failed maxAnonNodes useChainPrio
                        let some pfPos := pfPos? | return failOut rem1 f1
                        if checkIntRefute c sctx.ix sctx.st ps.branch pfPos then
                          return (some (wrapPSteps steps pfPos), rem1, f1)
                        let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u nk) f1 maxAnonNodes useChainPrio
                        let some pfNeg := pfNeg? | return failOut rem2 f2
                        if checkIntRefute c sctx.ix sctx.st ps.branch pfNeg then
                          return (some (wrapPSteps steps pfNeg), rem2, f2)
                        return (some (wrapPSteps steps (.choose u k nk pfPos pfNeg)), rem2, f2)
        if !sctx.tboxAllByNegFiller.isEmpty then
          let uDisjArgs : Std.HashSet Nat := (ps.labelLists.getD u #[]).foldl (init := {}) fun acc j =>
            match t.nodes.getD j .top with
            | .disj l r => (acc.insert l).insert r
            | _ => acc
          for (rE, w) in ps.outEdges.getD u #[] do
            let supRE := sctx.ix.superRoles.getD rE #[]
            for ng in ps.labelLists.getD w #[] do
              if sctx.isNegRhs.getD ng false then
                let arr := sctx.tboxAllByNegFiller.getD ng #[]
                if arr.size ≤ 64 then
                  for (lhs, ρ) in arr do
                    if supRE.contains ρ && !ps.branch.hasLabel u lhs then
                      if let some nl := sctx.dualOf.getD lhs none then
                        if !ps.branch.hasLabel u nl &&
                            (sctx.isNegRhs.getD nl false || uDisjArgs.contains lhs) then
                          let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u lhs) failed maxAnonNodes useChainPrio
                          let some pfPos := pfPos? | return failOut rem1 f1
                          if checkIntRefute c sctx.ix sctx.st ps.branch pfPos then
                            return (some (wrapPSteps steps pfPos), rem1, f1)
                          let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u nl) f1 maxAnonNodes useChainPrio
                          let some pfNeg := pfNeg? | return failOut rem2 f2
                          if checkIntRefute c sctx.ix sctx.st ps.branch pfNeg then
                            return (some (wrapPSteps steps pfNeg), rem2, f2)
                          return (some (wrapPSteps steps (.choose u lhs nl pfPos pfNeg)), rem2, f2)

    -- Priority 2: Open disjunctions (pick violated-`.max` disjunctions first [weight 1], then
    -- smallest leaf-count disjunction, branching on atomic/smaller disjunct before nested ones).
    let maxViolated := fun (u k : Nat) =>
      match t.nodes.getD k .top with
      | .max cnt sRole d =>
        let dIsTop := match c.concept d with | .top => true | _ => false
        let qualCnt := (ps.outEdges.getD u #[]).foldl (init := 0) fun acc (rE, w) =>
          if (sctx.ix.superRoles.getD rE #[]).contains sRole && (dIsTop || ps.branch.hasLabel w d) then acc + 1 else acc
        qualCnt ≥ cnt + 1
      | _ => false
    let mut bestDisj? : Option (Nat × Nat × Nat × Nat × Nat) := none  -- (weight, u, j, l, r)
    for u in grp do
      for j in ps.labelLists.getD u #[] do
        if let .disj l r := t.nodes.getD j .top then
          if !ps.branch.hasLabel u l && !ps.branch.hasLabel u r then
            let sz := if maxViolated u l || maxViolated u r then 1
              else disjLeafWeight t 4 l + disjLeafWeight t 4 r
            match bestDisj? with
            | none => bestDisj? := some (sz, u, j, l, r)
            | some (bSz, _, _, _, _) => if sz < bSz then bestDisj? := some (sz, u, j, l, r)
            if sz == 1 then break
      if let some (1, _, _, _, _) := bestDisj? then break
    if let some (_, u, j, l, r) := bestDisj? then
      let lIsDisj := match t.nodes.getD l .top with | .disj .. => true | _ => false
      let rIsDisj := match t.nodes.getD r .top with | .disj .. => true | _ => false
      if lIsDisj && !rIsDisj then
        let (pfR?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u r) failed maxAnonNodes useChainPrio
        let some pfR := pfR? | return failOut rem1 f1
        if checkIntRefute c sctx.ix sctx.st ps.branch pfR then
          return (some (wrapPSteps steps pfR), rem1, f1)
        let (pfL?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u l) f1 maxAnonNodes useChainPrio
        let some pfL := pfL? | return failOut rem2 f2
        if checkIntRefute c sctx.ix sctx.st ps.branch pfL then
          return (some (wrapPSteps steps pfL), rem2, f2)
        return (some (wrapPSteps steps (.disjElim u j pfL pfR)), rem2, f2)
      else
        let (pfL?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u l) failed maxAnonNodes useChainPrio
        let some pfL := pfL? | return failOut rem1 f1
        -- Dependency-directed backjump: if `pfL` already checks on `ps.branch`, skip `r`!
        if checkIntRefute c sctx.ix sctx.st ps.branch pfL then
          return (some (wrapPSteps steps pfL), rem1, f1)
        let (pfR?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u r) f1 maxAnonNodes useChainPrio
        let some pfR := pfR? | return failOut rem2 f2
        if checkIntRefute c sctx.ix sctx.st ps.branch pfR then
          return (some (wrapPSteps steps pfR), rem2, f2)
        return (some (wrapPSteps steps (.disjElim u j pfL pfR)), rem2, f2)

    -- Priority 3: Unexpanded `.some ρ f` / `.min cnt ρ f`
    -- Prefer existentials constrained by an `.all` or role-absorbed `AllByNegFiller` on `u` (Tier 1),
    -- then existentials whose role participates in a role chain leading to any active `.all` on the
    -- branch (Tier 2), before unconstrained existentials (Tier 3).
    let nodeCap := maxAnonNodes + ps.nomNodes.size
    let mut chainExist? : Option (Nat × Nat × Nat × Nat × Nat) := none
    let mut fallbackExist? : Option (Nat × Nat × Nat × Nat × Nat) := none
    if ps.branch.nextNode < nodeCap then
      let chainRelRoles : Std.HashSet Nat := if !useChainPrio || c.chains.isEmpty then {} else Id.run do
        let mut rel : Std.HashSet Nat := {}
        for u0 in ps.activeNodes do
          for j0 in ps.labelLists.getD u0 #[] do
            if let .all ρ' _ := t.nodes.getD j0 .top then
              rel := rel.insert ρ'
            if sctx.isNegRhs.getD j0 false then
              let arrT := sctx.tboxAllByNegFiller.getD j0 #[]
              if arrT.size ≤ 64 then
                for (_, ρ') in arrT do
                  rel := rel.insert (sctx.ix.inverse.getD ρ' ρ')
              let arrU := sctx.unsupAllByNegFiller.getD j0 #[]
              if arrU.size ≤ 64 then
                for (_, ρ', _) in arrU do
                  rel := rel.insert (sctx.ix.inverse.getD ρ' ρ')
        if rel.isEmpty then return {}
        let mut changed := true
        while changed do
          changed := false
          for ch in c.chains do
            if (sctx.ix.superRoles.getD ch.head #[]).any rel.contains then
              for rb in ch.body do
                if !rel.contains rb then
                  rel := rel.insert rb
                  changed := true
        return rel
      for u in grp do
        let allRolesU : Array Nat := if !useChainPrio then
            (ps.labelLists.getD u #[]).filterMap fun j =>
              match t.nodes.getD j .top with | .all ρ' _ => some ρ' | _ => none
          else Id.run do
            let mut rs : Array Nat := #[]
            for j in ps.labelLists.getD u #[] do
              if let .all ρ' _ := t.nodes.getD j .top then
                rs := rs.push ρ'
              if sctx.isNegRhs.getD j false then
                let arrT := sctx.tboxAllByNegFiller.getD j #[]
                if arrT.size ≤ 64 then
                  for (_, ρ') in arrT do
                    rs := rs.push (sctx.ix.inverse.getD ρ' ρ')
                let arrU := sctx.unsupAllByNegFiller.getD j #[]
                if arrU.size ≤ 64 then
                  for (_, ρ', _) in arrU do
                    rs := rs.push (sctx.ix.inverse.getD ρ' ρ')
            return rs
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
            if ps.branch.nextNode + cnt ≤ nodeCap then
              let sups := sctx.ix.superRoles.getD ρ #[]
              if !allRolesU.isEmpty && sups.any allRolesU.contains then
                return expandExist u j ρ f cnt rem failed
              if chainExist?.isNone && !chainRelRoles.isEmpty && sups.any chainRelRoles.contains then
                chainExist? := some (u, j, ρ, f, cnt)
              if fallbackExist?.isNone then
                fallbackExist? := some (u, j, ρ, f, cnt)
    if let some (u, j, ρ, f, cnt) := chainExist? then
      return expandExist u j ρ f cnt rem failed
    if let some (u, j, ρ, f, cnt) := fallbackExist? then
      return expandExist u j ρ f cnt rem failed

    -- Priority 3.4: Broad `unsupTBox` backward-chaining (only after disjunctions and existentials
    -- have been expanded, so it never hijacks proofs that close via Priorities 2–3).
    if !sctx.unsupEntries.isEmpty && (c.table.nodes.size ≤ 10000 || sctx.objAssByNom.isEmpty) then
      for u in grp do
        for (_, rhs, leaves) in sctx.unsupEntries do
          if !ps.branch.hasLabel u rhs then
            let negRhsPresent := match sctx.dualOf.getD rhs none with
              | some nr => ps.branch.hasLabel u nr | none => false
            let allRhsClashes := match t.nodes.getD rhs .top with
              | .all ρ g =>
                match sctx.dualOf.getD g none with
                | some ng =>
                  (ps.outEdges.getD u #[]).any fun (rE, w) =>
                    (sctx.ix.superRoles.getD rE #[]).contains ρ && ps.branch.hasLabel w ng
                | none => false
              | _ => false
            let rhsClashes := negRhsPresent || allRhsClashes || match sctx.st.nodeOf[rhs]? with
              | some vr =>
                let vrLab := sctx.st.labels.getD vr {}
                (ps.labelLists.getD u #[]).any fun j =>
                  match sctx.dualOf.getD j none with
                  | some nj => vrLab.contains nj
                  | none => false
              | none => false
            if rhsClashes then
              for (k, isUnsup) in leaves do
                if !ps.branch.hasLabel u k && !isUnsup then
                  if let some nk := sctx.dualOf.getD k none then
                    if !ps.branch.hasLabel u nk then
                      let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u k) failed maxAnonNodes useChainPrio
                      let some pfPos := pfPos? | return failOut rem1 f1
                      if checkIntRefute c sctx.ix sctx.st ps.branch pfPos then
                        return (some (wrapPSteps steps pfPos), rem1, f1)
                      let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u nk) f1 maxAnonNodes useChainPrio
                      let some pfNeg := pfNeg? | return failOut rem2 f2
                      if checkIntRefute c sctx.ix sctx.st ps.branch pfNeg then
                        return (some (wrapPSteps steps pfNeg), rem2, f2)
                      return (some (wrapPSteps steps (.choose u k nk pfPos pfNeg)), rem2, f2)

    -- Priority 3.5: Contrapositive backward-chaining on positive TBox conjunctions (`A ⊓ B ⊑ C`
    -- when `¬C` is present at `u` and all leaves of `lhs` except one `k` are already in `u`).
    if !sctx.tboxConjByNegRhs.isEmpty && (c.table.nodes.size ≤ 10000 || sctx.objAssByNom.isEmpty) then
      for u in grp do
        for j in ps.labelLists.getD u #[] do
          if sctx.isNegRhs.getD j false then
            for (rhs, leaves) in sctx.tboxConjByNegRhs.getD j #[] do
              if !ps.branch.hasLabel u rhs then
                let mut missCnt := 0
                let mut missK := 0
                for k in leaves do
                  if !ps.branch.hasLabel u k then
                    missCnt := missCnt + 1
                    missK := k
                    if missCnt ≥ 2 then break
                if missCnt == 1 then
                  let k := missK
                  if let some nk := sctx.dualOf.getD k none then
                    if !ps.branch.hasLabel u nk then
                      let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u k) failed maxAnonNodes useChainPrio
                      let some pfPos := pfPos? | return failOut rem1 f1
                      if checkIntRefute c sctx.ix sctx.st ps.branch pfPos then
                        return (some (wrapPSteps steps pfPos), rem1, f1)
                      let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u nk) f1 maxAnonNodes useChainPrio
                      let some pfNeg := pfNeg? | return failOut rem2 f2
                      if checkIntRefute c sctx.ix sctx.st ps.branch pfNeg then
                        return (some (wrapPSteps steps pfNeg), rem2, f2)
                      return (some (wrapPSteps steps (.choose u k nk pfPos pfNeg)), rem2, f2)

    -- Priority 4: Unit `unsupTBox` closure when all other rules are exhausted and a rule has
    -- all leaves except one (`missCnt == 1`) already present at `u`, `rhs` not yet present, and
    -- no leaf already refuted.
    if !sctx.unsupEntries.isEmpty && (c.table.nodes.size ≤ 10000 || sctx.objAssByNom.isEmpty) then
      for u in grp do
        for (_, rhs, leaves) in sctx.unsupEntries do
          if !ps.branch.hasLabel u rhs &&
             !leaves.any (fun (k, _) => match sctx.dualOf.getD k none with
               | some nk => ps.branch.hasLabel u nk | none => false) then
            let mut missCnt := 0
            let mut missK := 0
            for (k, _) in leaves do
              if !ps.branch.hasLabel u k then
                missCnt := missCnt + 1
                missK := k
                if missCnt ≥ 2 then break
            if missCnt == 1 then
              let k := missK
              if let some nk := sctx.dualOf.getD k none then
                if !ps.branch.hasLabel u nk then
                  let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u k) failed maxAnonNodes useChainPrio
                  let some pfPos := pfPos? | return failOut rem1 f1
                  if checkIntRefute c sctx.ix sctx.st ps.branch pfPos then
                    return (some (wrapPSteps steps pfPos), rem1, f1)
                  let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u nk) f1 maxAnonNodes useChainPrio
                  let some pfNeg := pfNeg? | return failOut rem2 f2
                  if checkIntRefute c sctx.ix sctx.st ps.branch pfNeg then
                    return (some (wrapPSteps steps pfNeg), rem2, f2)
                  return (some (wrapPSteps steps (.choose u k nk pfPos pfNeg)), rem2, f2)

    -- Priority 4.5: CSP-implied positive data antecedents (`k ∈ dataAnteByProp`):
    -- When `u`'s data concepts `js` together with `¬k` (`nk`) are CSP-unsatisfiable,
    -- `nk` closes immediately with `.clashData u (js.push nk)`, so `.choose u k nk`
    -- adds `k` deterministically with zero branching overhead.
    if !sctx.dataAnteByProp.isEmpty then
      for u in grp do
        let mut js : Array Nat := #[]
        let mut dps : Std.HashSet IRI := {}
        for j in ps.labelLists.getD u #[] do
          if sctx.isDataId.getD j false then
            js := js.push j
            if let some (dp, _, _) := sctx.dataLowerArr.getD j none then
              for dp' in sctx.dataSupersMap.getD dp [dp] do
                dps := dps.insert dp'
        if !js.isEmpty && !dps.isEmpty then
          let ds := js.toList.map c.concept
          for dp' in dps.toList do
            for k in sctx.dataAnteByProp.getD dp' #[] do
              if !ps.branch.hasLabel u k && isPosDataConcept (c.concept k) then
                if let some nk := sctx.dualOf.getD k none then
                  if !ps.branch.hasLabel u nk then
                    let cspNeg := mkSubjectsDataCSP p [(0, c.concept nk :: ds)] []
                    if cspNeg.isSROIQD && (solveDataCSP cspNeg).isNone then
                      let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u k) failed maxAnonNodes useChainPrio
                      let some pfPos := pfPos? | return failOut rem1 f1
                      if checkIntRefute c sctx.ix sctx.st ps.branch pfPos then
                        return (some (wrapPSteps steps pfPos), rem1, f1)
                      let pfNeg : IntRefute := .clashData u (js.push nk)
                      return (some (wrapPSteps steps (.choose u k nk pfPos pfNeg)), rem1, f1)

  return failOut rem failed
where
  disjLeafWeight (t : Table) : Nat → Nat → Nat
    | 0, _ => 2
    | fuel + 1, k =>
      match t.nodes.getD k .top with
      | .disj l r => disjLeafWeight t fuel l + disjLeafWeight t fuel r
      | _ => 1
  collectConjLeavesP (t : Table) : Nat → Nat → Array Nat
    | 0, k => #[k]
    | fuel + 1, k =>
      if k < t.nodes.size then
        match t.nodes.getD k .top with
        | .conj l r => collectConjLeavesP t fuel l ++ collectConjLeavesP t fuel r
        | _ => #[k]
      else #[k]

/-- Run the proof-producing UNSAT tableau and certify the resulting `IntRefute`. -/
def proveUnsatCoupled (c : CoreTBox p) (sctx : CoupledSearchCtx) (premises : Array Nat)
    (budget : Nat := 1500) : Option IntRefute :=
  let ps0 := PState.init premises
  let (pf?, rem, _) := proveUnsatAux c sctx budget ps0
  match pf? with
  | some pf =>
    if checkIntRefuteRoot c sctx.ix sctx.st premises pf then some pf
    else Observability.emit "coupled.unsat_fail" (fun _ => [("why", .str "check_rejected"), ("rem", .nat rem)]) fun _ => none
  | none =>
    if rem > 0 && !c.chains.isEmpty then
      let (pf2?, rem2, _) := proveUnsatAux c sctx budget ps0 {} 384 true
      match pf2? with
      | some pf2 =>
        if checkIntRefuteRoot c sctx.ix sctx.st premises pf2 then some pf2
        else Observability.emit "coupled.unsat_fail" (fun _ => [("why", .str "check_rejected2"), ("rem", .nat rem2)]) fun _ => none
      | none =>
        Observability.emit "coupled.unsat_fail" (fun _ => [("why", .str (if rem2 == 0 then "budget2" else "exhausted2")), ("rem", .nat rem2)]) fun _ => none
    else
      Observability.emit "coupled.unsat_fail" (fun _ => [("why", .str (if rem == 0 then "budget" else "exhausted")), ("rem", .nat rem)]) fun _ => none


end Sabrina.OWL2.SatGraph.Coupled
