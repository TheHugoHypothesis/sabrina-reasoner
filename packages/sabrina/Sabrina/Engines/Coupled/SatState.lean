import Sabrina.Engines.Coupled.Context
import Sabrina.Engines.Coupled.ChunkArray

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-! ### 3. Fast Local Completion-Graph Search (`searchSatCoupled`) -/

structure SatState where
  rep : Array Nat
  labels : ChunkArray (Std.HashSet Nat)
  labelList : ChunkArray (Array Nat)
  out : ChunkArray (Array LocalEdge)
  -- Local incoming edges `(role, srcLocalNode)`, in chunks: tens of thousands of individuals may share a witness, and
  -- each new edge to it copied its whole list (`ore_ont_15846`).
  inn : ChunkArray (ChunkArray (Nat × Nat))
  loops : Array (Std.HashSet Nat)
  transferred : ChunkArray (Std.HashSet Nat) -- labels `j` already transferred from `st.nodeOf[j]`
  nextGroup : ChunkArray Nat
  hasNom : Array Bool
  labelQueue : Array (Nat × Nat)        -- `(u, j)` pending deterministic expansion
  qHead : Nat
  qProcessed : Nat := 0                 -- total queue entries drained across `propagate` calls
  -- Mapping from sorted seed key to local node index for DAG/cycle reuse
  seedToNode : Std.HashMap (Array Nat) Nat
  clashed : Bool
  -- `(u, j)` for every chain-relevant label `j ∈ labelList[u]` (`CoupledSearchCtx.chainRel`)
  chainLabs : Array (Nat × Nat) := #[]
  -- Event-driven incremental Step 8 state (every `(pid, u, q)` is popped at most once across
  -- the entire search; new edges/loops advance only already-visited states at their endpoints).
  chainPairIdx : Std.HashMap (Nat × Nat) Nat := {}
  chainPairs : Array (Nat × Nat) := #[]
  chainPairVis : Array (Std.HashSet Nat) := #[]
  chainStatesAtU : Array (Array (Nat × Array Nat)) := #[]
  chainStatesIdx : Array (Std.HashMap Nat Nat) := #[]
  chainQueue : Array (Nat × Nat × Nat) := #[]
  newChainAlls : Array (Nat × Nat × Nat) := #[]
  newLocEdges : Array (Nat × Nat × Nat) := #[]
  newSatEdges : Array (Nat × Nat × Nat × Nat) := #[]
  newLoops : Array (Nat × Nat) := #[]
  chainFullRebuild : Bool := false
  -- `(u, f)` for chain-existential fillers only (`!(accStatesForFiller[f]).isEmpty`).
  chainExistLabs : Array (Nat × Nat) := #[]
  -- `oblList[u]`: the obligation labels of `labelList[u]` (`CoupledSearchCtx.isObl`), in order
  oblList : Array (Array Nat) := #[]
  -- `negRhsList[u]`: labels `nr ∈ labelList[u]` with `sctx.isNegRhs[nr] = true` (O(1) Priority 0.5)
  negRhsList : Array (Array Nat) := #[]
  -- Positive nominal concept ID `j` -> local nodes carrying `j` (O(1) nominal-sync lookup).
  nomNodes : Std.HashMap Nat (Array Nat) := {}
  -- Positive nominal concept IDs carried by each local node `u`.
  nodeNoms : Array (Array Nat) := #[]
  -- True when chain-relevant labels, edges or loops changed since the last chain pass.
  chainDirty : Bool := false
  -- True when a chain-existential filler label or chain edge/loop changed since last Step 9.
  chainExistDirty : Bool := false
  -- Flat per-node loop list mirroring `loops[u]` (avoids allocating `HashSet.toArray` every Step 8).
  loopsList : Array (Array Nat) := #[]
  -- Per-node priority dirty bitmask (1=p05, 2=disj, 4=max, 8=exist, 16=unsup; 31=all).
  nodeDirty : DirtyArray := {}
  -- Per priority bit `1 <<< i` (`i < 5`): every non-merged node carrying the bit lies in
  -- `[dirtyB[i], dirtyB[i + 5])`, so the search's node scans visit only that range. An empty
  -- array means untracked (the whole range). Writes widen the bounds (`markDirty`);
  -- `advanceDirty` narrows them past clean nodes.
  dirtyB : Array Nat := #[]
  -- Critical-ABox search: alternating disjunct parity per disjunction ID so distinct
  -- individuals do not all commit to the same side of an unconstrained disjunction.
  disjParity : Std.HashMap Nat Bool := {}
  -- Union-find forwarding for merged local nodes: `some p` means `u` was absorbed into `p`.
  mergedInto : Array (Option Nat) := #[]
  -- True iff `oblList[u]` contains at least one `.disj` (avoids scanning `oblList` in Step 2a).
  hasDisj : Array Bool := #[]
  -- True iff node `u` has an incident edge or loop on a `chainEdgeRole`.
  hasChainEdge : ChunkArray Bool := {}

def SatState.findRoot (s : SatState) (u : Nat) : Nat := Id.run do
  let mut cur := u
  let mut fuel := s.mergedInto.size
  while fuel > 0 do
    fuel := fuel - 1
    match s.mergedInto.getD cur none with
    | some p => cur := p
    | none => break
  return cur

private instance : Inhabited LocalEdge :=
  ⟨{ role := 0, filler := 0, target := .localNode 0 }⟩

def SatState.empty : SatState := {
  rep := #[], labels := {}, labelList := {}, out := {}, inn := {},
  loops := #[], transferred := {}, nextGroup := {}, hasNom := #[],
  labelQueue := #[], qHead := 0, seedToNode := {}, clashed := false
}

private instance : Inhabited SatState := ⟨SatState.empty⟩

/-- Widen the dirty bounds of every bit in `bits` to include the nodes `[a, b)` (untracked bounds
stay so; an empty range or a range already inside the bounds changes nothing). -/
def markDirtyRange (d : Array Nat) (a b : Nat) (bits : UInt8) : Array Nat :=
  if d.size != 10 || a ≥ b then d else
  let d := if bits &&& 1 != 0 && a < d[0]! then d.set! 0 a else d
  let d := if bits &&& 1 != 0 && b > d[5]! then d.set! 5 b else d
  let d := if bits &&& 2 != 0 && a < d[1]! then d.set! 1 a else d
  let d := if bits &&& 2 != 0 && b > d[6]! then d.set! 6 b else d
  let d := if bits &&& 4 != 0 && a < d[2]! then d.set! 2 a else d
  let d := if bits &&& 4 != 0 && b > d[7]! then d.set! 7 b else d
  let d := if bits &&& 8 != 0 && a < d[3]! then d.set! 3 a else d
  let d := if bits &&& 8 != 0 && b > d[8]! then d.set! 8 b else d
  let d := if bits &&& 16 != 0 && a < d[4]! then d.set! 4 a else d
  let d := if bits &&& 16 != 0 && b > d[9]! then d.set! 9 b else d
  d

/-- Widen the dirty bounds of every bit in `bits` to include node `u`. -/
@[inline] def markDirty (d : Array Nat) (u : Nat) (bits : UInt8) : Array Nat :=
  markDirtyRange d u (u + 1) bits

/-- Lower bound of the nodes carrying priority bit `1 <<< i`. -/
@[inline] def SatState.loOf (s : SatState) (i : Nat) : Nat := s.dirtyB.getD i 0

/-- Upper bound (exclusive) of the nodes carrying priority bit `1 <<< i`. -/
@[inline] def SatState.hiOf (s : SatState) (i : Nat) : Nat :=
  s.dirtyB.getD (i + 5) (s.rep.size + s.nodeDirty.size + 1)

/-- `localMergeCandidates` on the state's local graph, without building it: the number of distinct
`s`-successors of `u` carrying `d` (edge groups plus a self loop). Guides the search only. -/
def SatState.mergeCandidates (s : SatState) (ix : CoreTBox.Index) (st : State) (u sRole d : Nat) :
    Nat := Id.run do
  let mut groups : Std.HashMap Nat Nat := {}
  for edge in s.out.getD u #[] do
    let tLab := match edge.target with
      | .localNode u' => s.labels.getD u' {}
      | .satNode v => st.labels.getD v {}
    if (ix.superRoles.getD edge.role #[]).contains sRole && tLab.contains d then
      groups := groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
  let self := if (s.loops.getD u {}).contains sRole && (s.labels.getD u {}).contains d then 1 else 0
  return groups.toArray.foldl (fun acc entry => acc + entry.2) self

/-- Replace long incremental chain logs by a full chain rebuild. While chain passes are deferred
(the critical-ABox search) the logs are never drained, and every edge pushed onto a log shared with
the previous search state copied the whole log. A full rebuild recomputes what the logs would feed,
as after a merge. -/
def SatState.capChainLogs (s : SatState) : SatState :=
  if s.chainFullRebuild ||
      s.newLocEdges.size + s.newSatEdges.size + s.newLoops.size + s.newChainAlls.size ≤ 1024 then s
  else { s with chainFullRebuild := true, chainDirty := true, chainExistDirty := true,
                newChainAlls := #[], newLocEdges := #[], newSatEdges := #[], newLoops := #[] }

/-- The first node in `[start, stop)` that carries priority bit `1 <<< i` and is not merged, or `stop`.
The search's node scans jump between dirty nodes with it instead of stepping through clean ones. -/
def SatState.nextDirty (s : SatState) (i start stop : Nat) : Nat := Id.run do
  let b : UInt8 := (1 : UInt8) <<< i.toUInt8
  let mut u := start
  while u < stop do
    if !s.nodeDirty.chunkHas (u >>> 6) i then
      u := ((u >>> 6) + 1) * 64
      continue
    if (s.mergedInto.getD u none).isNone && (s.nodeDirty.getD u 31 &&& b) != 0 then return u
    u := u + 1
  return stop

/-- The last node in `[lo, stop)` that carries bit `k` (`k = 5`: any bit) and is not merged, or
`stop` if none. -/
def SatState.prevDirty (s : SatState) (k lo stop : Nat) : Nat := Id.run do
  let b : UInt8 := if k == 5 then 31 else (1 : UInt8) <<< k.toUInt8
  let mut u := stop
  while u > lo do
    if !s.nodeDirty.chunkHas ((u - 1) >>> 6) k then
      u := max lo (((u - 1) >>> 6) * 64)
      continue
    u := u - 1
    if (s.mergedInto.getD u none).isNone && (s.nodeDirty.getD u 31 &&& b) != 0 then return u
  return stop

/-- The last node below `stop` that carries any priority bit and is not merged, or `stop` if none. -/
@[inline] def SatState.prevDirtyAny (s : SatState) (stop : Nat) : Nat := s.prevDirty 5 0 stop

/-- Narrow each bit's bounds past clean nodes (merged, or without the bit) at both ends. Starts
tracking at 512 nodes, when every node has a `nodeDirty` entry: below that a full scan is cheaper
than keeping the bounds. -/
def SatState.advanceDirty (s : SatState) : SatState := Id.run do
  let n := s.nodeDirty.size
  if n < 512 || n < s.rep.size then
    return if s.dirtyB.isEmpty then s else { s with dirtyB := #[] }
  let s := if s.nodeDirty.counted then s else { s with nodeDirty := s.nodeDirty.withCounts }
  let old := s.dirtyB
  let mut changed := old.size != 10
  let mut d := if old.size == 10 then old else #[0, 0, 0, 0, 0, n, n, n, n, n]
  for i in [0:5] do
    let h0 := min d[i + 5]! n
    let l := s.nextDirty i (min d[i]! n) h0
    let h := if l ≥ h0 then l else s.prevDirty i l h0 + 1
    if l != d[i]! then d := d.set! i l; changed := true
    if h != d[i + 5]! then d := d.set! (i + 5) h; changed := true
  return if changed then { s with dirtyB := d } else s

/-- Read-only O(1) pre-check matching `SatState.addLabel`'s immediate clash conditions,
    so batch updates can guard `s := s.addLabel ...` without breaking copy-on-write linearity. -/
def SatState.canAddLabel (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
    (u j : Nat) : Bool :=
  let u := s.findRoot u
  if s.clashed || u ≥ s.rep.size then false
  else if (s.labels[u]!).contains j then true
  else
    let isBot := match c.concept j with | .bottom => true | _ => false
    if isBot then false
    else
      let dualClash := match sctx.dualOf.getD j none with
        | some nj => (s.labels[u]!).contains nj
        | none => false
      if dualClash then false
      else
        let satClash := match sctx.st.nodeOf[j]? with
          | some v => v < sctx.st.rep.size && sctx.st.clashed.getD v false
          | none => false
        if satClash then false
        else
          let isNom := match c.concept j with | .nom _ true => true | _ => false
          !(isNom && sctx.distinctNoms &&
            (s.nodeNoms.getD u #[]).any fun j0 =>
              match sctx.st.nodeOf[j0]? with
              | some r0 => !(sctx.st.labels.getD r0 {}).contains j
              | none => true)

def SatState.addLabelSlow (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
    (u j : Nat) : SatState :=
  let u := s.findRoot u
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
          let nomMergeClash := isNom && sctx.distinctNoms &&
            (s.nodeNoms.getD u #[]).any fun j0 =>
              match sctx.st.nodeOf[j0]? with
              | some r0 => !(sctx.st.labels.getD r0 {}).contains j
              | none => true
          if nomMergeClash then { s with clashed := true } else
          let negObjClash := isNom && !sctx.negObjByRole.isEmpty && (Id.run do
            let uLab := s.labels[u]!
            for r in s.loopsList.getD u #[] do
              for (ja, jb, _) in sctx.negObjByRole.getD r #[] do
                if (ja == j && (jb == j || uLab.contains jb)) || (jb == j && uLab.contains ja) then
                  return true
            for e in s.out.getD u #[] do
              let tgtLab := match e.target with
                | .localNode u' => s.labels.getD (s.findRoot u') {}
                | .satNode v => sctx.st.labels.getD v {}
              for r in sctx.ix.superRoles.getD e.role #[] do
                for (ja, jb, _) in sctx.negObjByRole.getD r #[] do
                  if ja == j && tgtLab.contains jb then return true
              let invR := sctx.ix.inverse.getD e.role e.role
              for r in sctx.ix.superRoles.getD invR #[] do
                for (ja, jb, _) in sctx.negObjByRole.getD r #[] do
                  if jb == j && tgtLab.contains ja then return true
            for (role, pSrc0) in s.inn.getD u {} do
              let pSrc := s.findRoot pSrc0
              let pLab := s.labels.getD pSrc {}
              for r in sctx.ix.superRoles.getD role #[] do
                for (ja, jb, _) in sctx.negObjByRole.getD r #[] do
                  if jb == j && pLab.contains ja then return true
              let invR := sctx.ix.inverse.getD role role
              for r in sctx.ix.superRoles.getD invR #[] do
                for (ja, jb, _) in sctx.negObjByRole.getD r #[] do
                  if ja == j && pLab.contains jb then return true
            return false)
          if negObjClash then { s with clashed := true } else
          let isChain := sctx.chainRel.getD j false
          let isAffAllJ := sctx.isAffAllArr.getD j false
          let isChainExistJ := isChain && !(sctx.ctx.accStatesForFiller.getD j #[]).isEmpty
          let isDisjJ := match c.table.nodes.getD j .top with | .disj .. => true | _ => false
          let isOblJ := sctx.isObl.getD j false
          let isNegRhsJ := sctx.isNegRhs.getD j false
          let { rep, labels, labelList, out, inn, loops, loopsList, transferred, nextGroup,
                hasNom, nomNodes, nodeNoms, labelQueue, qHead, qProcessed, chainLabs,
                chainPairIdx, chainPairs, chainPairVis, chainStatesAtU, chainStatesIdx,
                chainQueue, newChainAlls, newLocEdges, newSatEdges, newLoops, chainFullRebuild,
                chainExistLabs, chainDirty, chainExistDirty,
                nodeDirty, dirtyB, oblList, negRhsList, seedToNode, mergedInto, hasDisj,
                hasChainEdge, clashed, disjParity } := s
          let newChainAlls' :=
            if !isAffAllJ || chainFullRebuild then newChainAlls
            else match c.table.nodes.getD j .top with
              | .all ρ' g' => newChainAlls.push (u, ρ', g')
              | _ => newChainAlls
          let uHasChain := hasChainEdge.getD u false
          let nd0 := if u < nodeDirty.size then nodeDirty.set! u 31 else nodeDirty
          -- Neighbours get the `.max` bit only for labels that can change a `.max` decision.
          let nbr := sctx.maxNbrRel.getD j true
          let nd1 := if !nbr then nd0 else (inn[u]!).foldl (init := nd0) fun arr (_, pSrc) =>
            if pSrc < arr.size && (mergedInto.getD pSrc none).isNone then arr.set! pSrc (arr[pSrc]! ||| 4) else arr
          let nd2 := if !nbr then nd1 else (out[u]!).foldl (init := nd1) fun arr e =>
            match e.target with
            | .localNode u' => if u' < arr.size && (mergedInto.getD u' none).isNone then arr.set! u' (arr[u']! ||| 4) else arr
            | .satNode _ => arr
          -- While bounds are tracked: `u` gets every bit, its neighbours the `.max` bit.
          let db := if dirtyB.size != 10 then dirtyB else if !nbr then markDirty dirtyB u 31 else
            let lo := (inn[u]!).foldl (init := u) fun a (_, pSrc) => min a pSrc
            let lo := (out[u]!).foldl (init := lo) fun a e =>
              match e.target with | .localNode u' => min a u' | .satNode _ => a
            let hi := (inn[u]!).foldl (init := u + 1) fun b (_, pSrc) => max b (pSrc + 1)
            let hi := (out[u]!).foldl (init := hi) fun b e =>
              match e.target with | .localNode u' => max b (u' + 1) | .satNode _ => b
            markDirtyRange (markDirty dirtyB u 31) lo hi 4
          { rep,
            labels := labels.modify u (·.insert j),
            labelList := labelList.modify u (·.push j),
            out, inn, loops, loopsList, transferred, nextGroup,
            hasNom := if isNom then hasNom.set! u true else hasNom,
            nomNodes := if isNom then nomNodes.alter j (fun o => some ((o.getD #[]).push u)) else nomNodes,
            nodeNoms := if isNom then nodeNoms.modify u (·.push j) else nodeNoms,
            labelQueue := labelQueue.push (u, j),
            qHead, qProcessed,
            chainLabs := if isChain then chainLabs.push (u, j) else chainLabs,
            chainPairIdx, chainPairs, chainPairVis, chainStatesAtU, chainStatesIdx,
            chainQueue,
            newChainAlls := newChainAlls',
            newLocEdges, newSatEdges, newLoops, chainFullRebuild,
            chainExistLabs := if isChainExistJ then chainExistLabs.push (u, j) else chainExistLabs,
            chainDirty := chainDirty || isAffAllJ || (isChain && uHasChain),
            chainExistDirty := chainExistDirty || (isChainExistJ && uHasChain),
            nodeDirty := nd2, dirtyB := db,
            oblList := if isOblJ then oblList.modify u (·.push j) else oblList,
            negRhsList := if isNegRhsJ then negRhsList.modify u (·.push j) else negRhsList,
            seedToNode, mergedInto,
            hasDisj := if isDisjJ && u < hasDisj.size then hasDisj.set! u true else hasDisj,
            hasChainEdge, clashed, disjParity }

/-- Add label `j` to (the root of) node `u`. Inlined fast path: an unmerged node that already has
`j` is returned unchanged, as `addLabelSlow` would. Propagation re-adds labels already present far
more often than new ones (initial labels come from saturation, closed under the TBox). -/
@[inline] def SatState.addLabel (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
    (u j : Nat) : SatState :=
  if (s.mergedInto.getD u none).isNone && u < s.labels.size && (s.labels[u]!).contains j then s
  else s.addLabelSlow c sctx u j

def SatState.addLoop (sctx : CoupledSearchCtx) (s : SatState) (u ρ : Nat) : SatState := Id.run do
  let u := s.findRoot u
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
    let nd := if u < st.nodeDirty.size then st.nodeDirty.set! u (st.nodeDirty[u]! ||| 12) else st.nodeDirty
    let isChR := sctx.chainEdgeRole.getD r false
    let hce := if isChR && u < st.hasChainEdge.size then st.hasChainEdge.set! u true else st.hasChainEdge
    st := { st with
      loops := st.loops.modify u (·.insert r)
      loopsList := st.loopsList.modify u (·.push r)
      newLoops := if isChR && !st.chainFullRebuild then st.newLoops.push (u, r) else st.newLoops
      chainDirty := st.chainDirty || isChR
      chainExistDirty := st.chainExistDirty || isChR
      hasChainEdge := hce
      nodeDirty := nd
      dirtyB := markDirty st.dirtyB u 12 }
    for sup in sctx.ix.superRoles.getD r #[] do
      if !(st.loops[u]!).contains sup then todo := todo.push sup
    let invR := sctx.ix.inverse.getD r r
    if !(st.loops[u]!).contains invR then todo := todo.push invR
  return st
where
  ctx_check_loop_clash (st : SatState) (sctx : CoupledSearchCtx) (u r : Nat) : Bool :=
    if sctx.irrefByRole.contains r || sctx.asymByRole.contains r then true
    else if (sctx.disjByRole.getD r #[]).any fun (other, _, _) => (st.loops[u]!).contains other then true
    else if !sctx.negObjByRole.isEmpty then
      let uLab := st.labels[u]!
      (sctx.negObjByRole.getD r #[]).any fun (ja, jb, _) => uLab.contains ja && uLab.contains jb
    else false

def SatState.allocNode (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
    (repId : Nat) : Nat × SatState := Id.run do
  let u := s.rep.size
  let mut st : SatState := { s with
    rep := s.rep.push repId
    labels := s.labels.push {}
    labelList := s.labelList.push #[]
    oblList := s.oblList.push #[]
    negRhsList := s.negRhsList.push #[]
    out := s.out.push #[]
    inn := s.inn.push {}
    loops := s.loops.push {}
    loopsList := s.loopsList.push #[]
    transferred := s.transferred.push {}
    nextGroup := s.nextGroup.push 0
    hasNom := s.hasNom.push false
    nodeNoms := s.nodeNoms.push #[]
    nodeDirty := s.nodeDirty.push 31
    dirtyB := markDirty s.dirtyB s.nodeDirty.size 31
    mergedInto := s.mergedInto.push none
    hasDisj := s.hasDisj.push false
    hasChainEdge := s.hasChainEdge.push false
    chainStatesAtU := s.chainStatesAtU.push #[]
    chainStatesIdx := s.chainStatesIdx.push {} }
  if let some topJ := sctx.topId then
    st := st.addLabel c sctx u topJ
  for r in sctx.ctx.refIds do
    st := st.addLoop sctx u r
  -- A reflexive loop satisfies every `∃ρ.Self` antecedent on its role (and super-roles).
  for ρ in st.loops[u]! do
    for k in sctx.ctx.selfByRole.getD ρ #[] do
      st := st.addLabel c sctx u k
  st := st.addLabel c sctx u repId
  return (u, st)

/-- Check if a chain-affected universal `∀ρ'.g'` on `u` is already satisfied across an edge
    `u --role--> .satNode v` in `ctx.visByPair`. -/
private def chainAllOkOnSat (sctx : CoupledSearchCtx) (role ρ' g' v : Nat) : Bool :=
  !sctx.ctx.affSet.contains ρ' ||
  match sctx.ctx.auto? with
  | none => false
  | some auto =>
    let q0 := auto.init.getD ρ' 0
    match (auto.step.getD q0 {})[role]? with
    | none => true
    | some q' =>
      let cv := sctx.ctx.stCanonArr.getD v v
      (sctx.ctx.visByPair.getD (ρ', g') {}).contains (cv, q')

/-- Check if grafting an edge `(u, role, filler) → .satNode v` satisfies all `checkLocalModel`
    per-edge obligations on `v` (and return any backward-universal fillers `g'` needed at `u`). -/
def checkSatGraft (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
    (u role filler count v : Nat) : Option (Array Nat) := Id.run do
  if sctx.ctx.hasNonSimpleChar then return none
  if !sctx.satActive.getD v false || sctx.graftBan.contains v || sctx.ctx.stPredSet.contains v then return none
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
  if vHasNom || s.hasNom.getD u false then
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
      if sup.contains ρ' && !labeledAlternative t vLab t.nodes.size g' then return none
      if !chainAllOkOnSat sctx role ρ' g' v then return none
    | .max _ sRole d =>
      if sup.contains sRole then
        let dec := vLab.contains d || match sctx.dualOf.getD d none with
          | some nd => vLab.contains nd | none => false
        if !dec then return none
    | _ => pure ()
  -- Also check inherited chain-universal states already active at `u` so we don't graft onto
  -- `.satNode v` only for Step 8 to immediately materialize a duplicate local copy of `v`.
  if let some auto := sctx.ctx.auto? then
    let stAtU := s.chainStatesAtU.getD u #[]
    if !stAtU.isEmpty then
      let cv := sctx.ctx.stCanonArr.getD v v
      for (q, pids) in stAtU do
        if let some q' := (auto.step.getD q {})[role]? then
          for pid in pids do
            if !(sctx.ctx.visByPair.getD (s.chainPairs[pid]!) {}).contains (cv, q') then
              return none
  -- Check `invSups`: `tboxExist` on `v` (only for fillers present on `u`), `nomCoLe` on `v`, and backward universals
  let invR := sctx.ix.inverse.getD role role
  let invSups := sctx.ix.superRoles.getD invR #[]
  let uLL := s.labelList[u]!
  for r in invSups do
    if !sctx.ctx.affSet.contains r then
      let exR := sctx.ctx.existByRole.getD r #[]
      if !exR.isEmpty then
        if uLL.size < exR.size then
          for f in uLL do
            if sctx.hasExistFiller.getD f false then
              for k in sctx.existByRoleFiller.getD (r, f) #[] do
                if !vLab.contains k then return none
        else
          for (f, k) in exR do
            if uLab.contains f && !vLab.contains k then return none
  if vHasNom then
    for j in sctx.st.labelList.getD v #[] do
      if let .max _ sRole _ := t.nodes.getD j .top then
        if invSups.contains sRole then return none
  let mut backNeed : Array Nat := #[]
  let backMap := sctx.satBackAlls.getD v {}
  if !backMap.isEmpty then
    for r in invSups do
      for g' in backMap.getD r #[] do
        if !uLab.contains g' then backNeed := backNeed.push g'
  -- Check `maxTightParent` on `v`
  for (sRole, d) in sctx.ctx.tightList.getD v #[] do
    if sup.contains (sctx.ix.inverse.getD sRole sRole) then
      if uLab.contains d then return none
      match sctx.dualOf.getD d none with
      | some nd =>
        if !uLab.contains nd then backNeed := backNeed.push nd
      | none => return none
  -- Check `stChainAlls[cv]` nominal safety if `v` has active chain universals triggered by `invR`
  if let some auto := sctx.ctx.auto? then
    if sctx.ctx.stHasNom.getD v false && sctx.chainEdgeRole.getD invR false then
      let cv := sctx.ctx.stCanonArr.getD v v
      for (ρ', _) in sctx.ctx.stChainAlls.getD cv #[] do
        if ((auto.step.getD (auto.init.getD ρ' 0) {})[invR]?).isSome then return none
  return some backNeed

/-- Check if a single edge `(role, target)` has any role-characteristic clash on `u`. -/
def edgeHasCharClash (sctx : CoupledSearchCtx) (role : Nat) (tgtHasNom : Bool)
    (selfSafe : Bool := false) : Bool := Id.run do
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
    -- Irreflexive and `Self` roles only matter when both ends are the same nominal element
    -- (`selfSafe`: the source has no nominal, or the ends are distinct local nodes with no
    -- shared nominal); the certifier checks the canonical nominals exactly.
    if !selfSafe then
      for ρ in sctx.ctx.irrefIds do
        if sup.contains ρ || sup.contains (sctx.ix.inverse.getD ρ ρ) then return true
      for ρ in sctx.ctx.selfRoleIds do
        if sup.contains ρ || sup.contains (sctx.ix.inverse.getD ρ ρ) then return true
  return false

/-- Untrusted: the two local nodes are distinct nominal elements as far as the search knows
    (different nodes, no shared positive nominal), or the source carries no nominal. -/
def SatState.endsDistinct (s : SatState) (u u' : Nat) : Bool :=
  !s.hasNom.getD u false ||
    (u != u' && (s.nodeNoms.getD u #[]).all fun j => !(s.nodeNoms.getD u' #[]).contains j)

/-- Untrusted: does a node with lower bound `low` and precomputed super-properties `supers`
    satisfy the data antecedent `a`? Extends `dataImpliesWith` to a literal lying in the
    antecedent's range (`dir = 10` gives `∃dir.[0,56]`).
    A label added this way is re-checked with the node's data CSP by the certifier. -/
def dataForcesWith (supers : List IRI) (low : IRI × DataRange × Nat) (a : Concept) : Bool :=
  dataImpliesWith supers low a == some true ||
  match low, a with
  | (_, .oneOf [l], count), .dataSome dp d =>
    decide (count ≥ 1) && supers.contains dp && d.isSROIQD &&
      match decodeLiteral l with
      | some v => Termination.evalDataRange d v
      | none => false
  | _, _ => false

/-- Untrusted: does a node with lower bound `low` satisfy the data antecedent `a`? -/
def dataForces (p : Problem) (low : IRI × DataRange × Nat) (a : Concept) : Bool :=
  dataForcesWith (dataSupers p low.1) low a

/-- Whether every parent of `u` is a `ρ`-neighbour of `u` that has `f` (predecessor witnessing, as
`checkLocalPredSome` tests it). Parallel edges of one group reach one element, so any of them may give `ρ`. -/
def SatState.parentsWitness (sctx : CoupledSearchCtx) (s : SatState) (u ρ f : Nat) : Bool :=
  let gives (r : Nat) : Bool := (sctx.ix.superRoles.getD (sctx.ix.inverse.getD r r) #[]).contains ρ
  let inc := s.inn[u]!
  !inc.isEmpty && inc.all fun (rIn, pSrc) =>
    (s.labels[pSrc]!).contains f && (gives rIn ||
      let edges := s.out[pSrc]!
      edges.all fun e => e.target != .localNode u ||
        edges.any fun e' => e'.group == e.group && e.count ≤ e'.count && gives e'.role)

/-- Reusing `uOld` as an `r`-witness of `u` adds the parent `u` to `uOld`. An existential of
    `uOld` under an at-most on a super-role that is currently met only by its parents
    (predecessor witnessing) cannot move to a fresh successor without exceeding the at-most,
    and predecessor witnessing needs every parent to qualify: reuse is refused when `u` would
    not. -/
def SatState.reuseKeepsPredWitness (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
    (u r uOld : Nat) : Bool :=
  let t := c.table
  let lab := s.labels[uOld]!
  let viaNew := sctx.ix.superRoles.getD (sctx.ix.inverse.getD r r) #[]
  let lU := s.labels[u]!
  (s.oblList[uOld]!).all fun j =>
    match t.nodes.getD j .top with
    | .max m sRole d =>
      if s.hasNom.getD uOld false || !viaNew.contains sRole then true
      else
        let uRefutesD := !lU.contains d && match sctx.dualOf.getD d none with
          | some nd => lU.contains nd
          | none => false
        if uRefutesD then true
        else
          let mc := s.mergeCandidates sctx.ix sctx.st uOld sRole d
          if mc ≥ m then false
          else if m == 1 then
            (s.oblList[uOld]!).all fun jj =>
              match t.nodes.getD jj .top with
              | .some ρ f =>
                !(sctx.ix.superRoles.getD ρ #[]).contains sRole ||
                ((s.loops[uOld]!).contains ρ && lab.contains f) ||
                ((s.out[uOld]!).any fun e =>
                  (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                  match e.target with
                  | .localNode u' => (s.labels[u']!).contains f
                  | .satNode v => (sctx.st.labels.getD v {}).contains f) ||
                (uOld != 0 && viaNew.contains ρ && lU.contains f &&
                  ((s.inn[uOld]!).isEmpty || s.parentsWitness sctx uOld ρ f))
              | .min k ρ f =>
                k == 0 || !(sctx.ix.superRoles.getD ρ #[]).contains sRole ||
                (k == 1 && (s.loops[uOld]!).contains ρ && lab.contains f) ||
                ((s.out[uOld]!).any fun e =>
                  (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                  (match e.target with
                   | .localNode u' => (s.labels[u']!).contains f
                   | .satNode v => (sctx.st.labels.getD v {}).contains f) &&
                  e.count ≥ k) ||
                (k == 1 && uOld != 0 && viaNew.contains ρ && lU.contains f &&
                  ((s.inn[uOld]!).isEmpty || s.parentsWitness sctx uOld ρ f))
              | _ => true
          else true
    | .some ρ f =>
      let supR := sctx.ix.superRoles.getD ρ #[]
      let predWitnessed := uOld != 0 && s.parentsWitness sctx uOld ρ f
      !predWitnessed ||
      !((s.labelList[uOld]!).any fun jj => match t.nodes.getD jj .top with
        | .max _ sRole _ => supR.contains sRole
        | _ => false) ||
      (viaNew.contains ρ && lU.contains f) ||
      ((s.loops[uOld]!).contains ρ && lab.contains f) ||
      (s.out[uOld]!).any fun e =>
        (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
        match e.target with
        | .localNode u' => (s.labels[u']!).contains f
        | .satNode v => (sctx.st.labels.getD v {}).contains f
    | .min n ρ f =>
      if n == 0 then true
      else
        let supR := sctx.ix.superRoles.getD ρ #[]
        let predWitnessed := uOld != 0 && s.parentsWitness sctx uOld ρ f
        !predWitnessed ||
        !((s.labelList[uOld]!).any fun jj => match t.nodes.getD jj .top with
          | .max _ sRole _ => supR.contains sRole
          | _ => false) ||
        (viaNew.contains ρ && lU.contains f) ||
        ((s.loops[uOld]!).contains ρ && lab.contains f) ||
        (s.out[uOld]!).any fun e =>
          (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
          match e.target with
          | .localNode u' => (s.labels[u']!).contains f
          | .satNode v => (sctx.st.labels.getD v {}).contains f
    | _ => true

/-- Add an outgoing edge from local node `u` and propagate immediate edge triggers. -/
def SatState.addEdge (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
    (u role filler count : Nat) (tgt : LocalTarget) (grp? : Option Nat := none) : SatState := Id.run do
  let u := s.findRoot u
  let tgt := match tgt with
    | .localNode u' => .localNode (s.findRoot u')
    | .satNode v => .satNode v
  if s.clashed || u ≥ s.rep.size then return s
  let tgtHasNom := match tgt with
    | .localNode u' => s.hasNom.getD u' false
    | .satNode v => sctx.ctx.stHasNom.getD v false
  let selfSafe := match tgt with
    | .localNode u' => s.endsDistinct u u'
    | .satNode _ => !s.hasNom.getD u false
  if edgeHasCharClash sctx role tgtHasNom selfSafe then
    return { s with clashed := true }
  if tgtHasNom && count > 1 then
    return { s with clashed := true }
  -- A nominal target is one element: a second edge with the same role adds no successor, and
  -- would only inflate the edge count that at-most restrictions are checked against.
  if tgtHasNom && (s.out.getD u #[]).any (fun e => e.role == role && e.target == tgt) then
    return s
  let grp := match grp? with
    | some g => g
    | none => s.nextGroup.getD u 0
  let edge : LocalEdge := { role, filler, target := tgt, count, group := grp }
  let edgeDirty : UInt8 := if sctx.unsupAllByNegFiller.isEmpty && sctx.tboxAllByNegFiller.isEmpty then 12 else 13
  let tgtDirty : UInt8 := if sctx.maxInRole.getD role true then edgeDirty else edgeDirty &&& 27
  let nd0 := if u < s.nodeDirty.size then s.nodeDirty.set! u (s.nodeDirty[u]! ||| edgeDirty) else s.nodeDirty
  let nd1 := match tgt with
    | .localNode u' => if u' < nd0.size then nd0.set! u' (nd0[u']! ||| tgtDirty) else nd0
    | .satNode _ => nd0
  let isChRole := sctx.chainEdgeRole.getD role false
  let hce0 := if isChRole && u < s.hasChainEdge.size then s.hasChainEdge.set! u true else s.hasChainEdge
  let hce1 := match tgt with
    | .localNode u' => if isChRole && u' < hce0.size then hce0.set! u' true else hce0
    | .satNode _ => hce0
  let dbE := match tgt with
    | .localNode u' => markDirty (markDirty s.dirtyB u edgeDirty) u' tgtDirty
    | .satNode _ => markDirty s.dirtyB u edgeDirty
  let mut st : SatState := { s with
    out := s.out.modify u (·.push edge)
    nextGroup := match grp? with | some _ => s.nextGroup | none => s.nextGroup.set! u (grp + 1)
    newLocEdges := match tgt with
      | .localNode u' => if isChRole && !s.chainFullRebuild then s.newLocEdges.push (u, role, u') else s.newLocEdges
      | .satNode _ => s.newLocEdges
    newSatEdges := match tgt with
      | .localNode _ => s.newSatEdges
      | .satNode v => if !s.chainFullRebuild then s.newSatEdges.push (u, grp, v, role) else s.newSatEdges
    chainDirty := s.chainDirty || isChRole || (match tgt with | .satNode _ => true | .localNode _ => false)
    chainExistDirty := s.chainExistDirty || isChRole
    hasChainEdge := hce1
    nodeDirty := nd1
    dirtyB := dbE }
  if let .localNode u' := tgt then
    st := { st with inn := st.inn.modify u' (·.push (role, u)) }
  let t := c.table
  let sup := sctx.ix.superRoles.getD role #[]
  let invR := sctx.ix.inverse.getD role role
  let invSups := sctx.ix.superRoles.getD invR #[]
  if !sctx.negObjByRole.isEmpty then
    let uLab := st.labels[u]!
    let tgtLab := match tgt with
      | .localNode u' => st.labels[u']!
      | .satNode v => sctx.st.labels.getD v {}
    for r in sup do
      for (ja, jb, _) in sctx.negObjByRole.getD r #[] do
        if uLab.contains ja && tgtLab.contains jb then
          return { st with clashed := true }
    for r in invSups do
      for (ja, jb, _) in sctx.negObjByRole.getD r #[] do
        if tgtLab.contains ja && uLab.contains jb then
          return { st with clashed := true }
  -- 1. Forward universals from `u` to `.localNode u'`
  if let .localNode u' := tgt then
    -- (`u` and `u'` are roots here; most universals are already present on the other end.)
    for j in st.labelList[u]! do
      if let .all ρ' g' := t.nodes.getD j .top then
        if sup.contains ρ' && !(st.labels[u']!).contains g' then
          st := st.addLabel c sctx u' g'
          if st.clashed then return st
    -- Backward universals from `u'` to `u`
    for j in st.labelList[u']! do
      if let .all ρ' g' := t.nodes.getD j .top then
        if invSups.contains ρ' && !(st.labels[u]!).contains g' then
          st := st.addLabel c sctx u g'
          if st.clashed then return st
    -- Incoming `tboxExist` (non-affected) onto `u'` from `u`'s labels
    let uLab := st.labels[u]!
    let uLL := st.labelList[u]!
    for r in invSups do
      if !sctx.ctx.affSet.contains r then
        let exR := sctx.ctx.existByRole.getD r #[]
        if !exR.isEmpty then
          if uLL.size < exR.size then
            for f in uLL do
              if sctx.hasExistFiller.getD f false then
                for k in sctx.existByRoleFiller.getD (r, f) #[] do
                  st := st.addLabel c sctx u' k
                  if st.clashed then return st
          else
            for (f, k) in exR do
              if uLab.contains f then
                st := st.addLabel c sctx u' k
                if st.clashed then return st
  -- 2. Forward `tboxExist` onto `u` from `tgt`'s existing labels
  let tgtLab := match tgt with
    | .localNode u' => st.labels.getD u' {}
    | .satNode v => sctx.st.labels.getD v {}
  let tgtLL := match tgt with
    | .localNode u' => st.labelList.getD u' #[]
    | .satNode v => sctx.st.labelList.getD v #[]
  for r in sup do
    let exR := sctx.ctx.existByRole.getD r #[]
    if !exR.isEmpty then
      if tgtLL.size < exR.size then
        for f in tgtLL do
          if sctx.hasExistFiller.getD f false then
            for k in sctx.existByRoleFiller.getD (r, f) #[] do
              st := st.addLabel c sctx u k
              if st.clashed then return st
      else
        for (f, k) in exR do
          if tgtLab.contains f then
            st := st.addLabel c sctx u k
            if st.clashed then return st
  return st

/-- Try to inline a cached certified `LocalGraph` `subG` as the target of `(u, role, filler, count)`. -/
def tryInlineSubGraph (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
    (u role filler count : Nat) (subG : LocalGraph) : Option SatState := Id.run do
  if subG.rep.isEmpty || s.rep.size + subG.rep.size > 64 || sctx.ctx.hasNonSimpleChar then return none
  let rootLab := subG.labels.getD 0 {}
  if !rootLab.contains filler then return none
  let rootLL := subG.labelList.getD 0 #[]
  if hasPosNomList c rootLL then return none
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
  -- Check non-affected `tboxExist` on `subG`'s root `0` for `inv(role)` (for fillers present on `u`)
  let uLab := s.labels[u]!
  let uLL := s.labelList[u]!
  let invR := sctx.ix.inverse.getD role role
  let invSups := sctx.ix.superRoles.getD invR #[]
  for r in invSups do
    if !sctx.ctx.affSet.contains r then
      let exR := sctx.ctx.existByRole.getD r #[]
      if !exR.isEmpty then
        if uLL.size < exR.size then
          for f in uLL do
            if sctx.hasExistFiller.getD f false then
              for k in sctx.existByRoleFiller.getD (r, f) #[] do
                if !rootLab.contains k then return none
        else
          for (f, k) in exR do
            if uLab.contains f && !rootLab.contains k then return none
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
    let llI := subG.labelList.getD i #[]
    let nomsI := llI.filter fun j =>
      decide (j < c.table.concepts.size) && match c.concept j with | .nom _ true => true | _ => false
    let nomNodes' := nomsI.foldl (init := st.nomNodes) fun m j =>
      m.alter j (fun o => some ((o.getD #[]).push (base + i)))
    st := { st with
      rep := st.rep.push (subG.rep.getD i 0)
      labels := st.labels.push (subG.labels.getD i {})
      labelList := st.labelList.push llI
      out := st.out.push edgesI
      inn := st.inn.push {}
      loops := st.loops.push (subG.loops.getD i {})
      loopsList := st.loopsList.push (subG.loops.getD i {}).toArray
      transferred := st.transferred.push (subG.labels.getD i {})
      nextGroup := st.nextGroup.push maxGrp
      hasNom := st.hasNom.push (!nomsI.isEmpty)
      nomNodes := nomNodes'
      nodeNoms := st.nodeNoms.push nomsI
      chainLabs := llI.foldl (init := st.chainLabs) fun acc j =>
        if sctx.chainRel.getD j false then acc.push (base + i, j) else acc
      chainStatesAtU := st.chainStatesAtU.push #[]
      chainStatesIdx := st.chainStatesIdx.push {}
      chainExistLabs := llI.foldl (init := st.chainExistLabs) fun acc j =>
        if sctx.chainRel.getD j false && !(sctx.ctx.accStatesForFiller.getD j #[]).isEmpty then
          acc.push (base + i, j)
        else acc
      chainDirty := true
      chainFullRebuild := true
      chainExistDirty := true
      nodeDirty := st.nodeDirty.push 31
      dirtyB := markDirty st.dirtyB st.nodeDirty.size 31
      oblList := st.oblList.push (llI.filter fun j => sctx.isObl.getD j false)
      negRhsList := st.negRhsList.push (llI.filter fun j => sctx.isNegRhs.getD j false)
      mergedInto := st.mergedInto.push none
      hasDisj := st.hasDisj.push (llI.any fun j => match c.table.nodes.getD j .top with | .disj .. => true | _ => false)
      hasChainEdge := st.hasChainEdge.push (edgesI.any (fun e => sctx.chainEdgeRole.getD e.role false) ||
        (subG.loops.getD i {}).toArray.any (fun r => sctx.chainEdgeRole.getD r false)) }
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
    let exR := sctx.ctx.existByRole.getD r #[]
    if !exR.isEmpty then
      if rootLL.size < exR.size then
        for f in rootLL do
          if sctx.hasExistFiller.getD f false then
            for kk in sctx.existByRoleFiller.getD (r, f) #[] do
              st := st.addLabel c sctx u kk
              if st.clashed then return none
      else
        for (f, kk) in exR do
          if rootLab.contains f then
            st := st.addLabel c sctx u kk
            if st.clashed then return none
  return some st

/-- Materialize all edges in group `grp` at local node `u` pointing to `.satNode v`
    into a fresh local node `uNew` initialized from `st.labelList[v]` and `st.loops[v]`. -/
def SatState.materializeSatTarget (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
    (u grp v : Nat) : Option (Nat × SatState) := Id.run do
  if s.rep.size ≥ sctx.maxLocalNodes then return none
  let repV := sctx.st.rep.getD v 0
  let (uNew, st1) := s.allocNode c sctx repV
  let mut st := st1
  if v < sctx.origNodeCount then
    for k in sctx.st.labelList.getD v #[] do
      st := st.addLabel c sctx uNew k
      if st.clashed then return some (uNew, st)
    for ρ in sctx.st.loops.getD v {} do
      st := st.addLoop sctx uNew ρ
      if st.clashed then return some (uNew, st)
  else
    -- `v` came from a grafted shared model: only copy necessary fillers/rep (not committed disjuncts)
    for e in st.out[u]! do
      if e.group == grp && e.target == .satNode v then
        st := st.addLabel c sctx uNew e.filler
        if st.clashed then return some (uNew, st)
  -- Redirect all edges of `u` in `grp` pointing to `.satNode v` to `.localNode uNew`
  let edgesU := st.out[u]!
  let mut newEdgesU : Array LocalEdge := Array.mkEmpty edgesU.size
  for e in edgesU do
    if e.group == grp && e.target == .satNode v then
      newEdgesU := newEdgesU.push { e with target := .localNode uNew }
      st := { st with
        inn := st.inn.modify uNew (·.push (e.role, u))
        newLocEdges := if !st.chainFullRebuild then st.newLocEdges.push (u, e.role, uNew) else st.newLocEdges }
    else
      newEdgesU := newEdgesU.push e
  let ndM := if u < st.nodeDirty.size then st.nodeDirty.set! u 31 else st.nodeDirty
  st := { st with out := st.out.set! u newEdgesU, chainDirty := true, chainExistDirty := true, nodeDirty := ndM,
                  dirtyB := markDirty st.dirtyB u 31 }
  -- Propagate existing forward `.all` and incoming `tboxExist` from `u` onto `uNew`
  let t := c.table
  let uLab := st.labels[u]!
  for e in newEdgesU do
    if e.target == .localNode uNew then
      let sup := sctx.ix.superRoles.getD e.role #[]
      for j in st.labelList[u]! do
        if let .all ρ' g' := t.nodes.getD j .top then
          if sup.contains ρ' then
            st := st.addLabel c sctx uNew g'
            if st.clashed then return some (uNew, st)
      let invE := sctx.ix.inverse.getD e.role e.role
      let uLLM := st.labelList[u]!
      for r in sctx.ix.superRoles.getD invE #[] do
        if !sctx.ctx.affSet.contains r then
          let exR := sctx.ctx.existByRole.getD r #[]
          if !exR.isEmpty then
            if uLLM.size < exR.size then
              for f in uLLM do
                if sctx.hasExistFiller.getD f false then
                  for k in sctx.existByRoleFiller.getD (r, f) #[] do
                    st := st.addLabel c sctx uNew k
                    if st.clashed then return some (uNew, st)
            else
              for (f, k) in exR do
                if uLab.contains f then
                  st := st.addLabel c sctx uNew k
                  if st.clashed then return some (uNew, st)
  return some (uNew, st)

/-- Check whether adding concept `k` to node `u` would immediately clash (bottom, dual,
    clashed saturation node, `DifferentIndividuals`, `distinctNoms`, or negated loop). -/
private def conceptImmediateClash (c : CoreTBox p) (sctx : CoupledSearchCtx) (st : SatState)
    (u : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    let t := c.table
    let lab := st.labels[u]!
    if lab.contains k then false
    else
      let isBot := match c.concept k with | .bottom => true | _ => false
      if isBot then true
      else if (match sctx.dualOf.getD k none with | some nk => lab.contains nk | none => false) then true
      else if (match sctx.st.nodeOf[k]? with | some v => v < sctx.st.rep.size && sctx.st.clashed.getD v false | none => false) then true
      else
        match t.nodes.getD k .top with
        | .atom (.nom _ true) =>
          (sctx.diffIndByNom.getD k #[]).any (fun (jb, _) => lab.contains jb) ||
          (sctx.distinctNoms && (st.nodeNoms.getD u #[]).any fun j0 =>
            match sctx.st.nodeOf[j0]? with
            | some r0 => !(sctx.st.labels.getD r0 {}).contains k
            | none => true)
        | .atom (.self r false) =>
          match t.lookupRole r with
          | some ρ => (st.loops[u]!).contains ρ
          | none => false
        | .conj l r => conceptImmediateClash c sctx st u fuel l || conceptImmediateClash c sctx st u fuel r
        | .disj l r => conceptImmediateClash c sctx st u fuel l && conceptImmediateClash c sctx st u fuel r
        | _ => false

/-- Unit-disjunction check for `j` on node `u`: returns `some none` if `j` is already clashed
    (all disjuncts immediately clash), `some (some k)` if exactly one disjunct survives (unit
    propagation), or `none` if `j` is already satisfied or has ≥ 2 surviving disjuncts. -/
private def checkDisjUnit (c : CoreTBox p) (sctx : CoupledSearchCtx) (st : SatState)
    (u j : Nat) : Option (Option Nat) :=
  let t := c.table
  let lab := st.labels[u]!
  let rec go : Nat → Nat → Option (Array Nat)
    | 0, k =>
      if lab.contains k then none
      else if conceptImmediateClash c sctx st u 8 k then some #[]
      else some #[k]
    | fuel + 1, k =>
      if lab.contains k then none
      else match t.nodes.getD k .top with
        | .disj l r =>
          match go fuel l with
          | none => none
          | some ls =>
            if ls.size ≥ 2 then some ls
            else match go fuel r with
              | none => none
              | some rs => some (ls ++ rs)
        | _ =>
          if conceptImmediateClash c sctx st u 8 k then some #[]
          else some #[k]
  match t.nodes.getD j .top with
  | .disj l r =>
    match go 16 l with
    | none => none
    | some ls =>
      if ls.size ≥ 2 then none
      else match go 16 r with
        | none => none
        | some rs =>
          let surv := ls ++ rs
          if surv.isEmpty then some none
          else if surv.size == 1 then some (some surv[0]!)
          else none
  | _ => none

/-- Process one popped `(u, j)` label entry during deterministic `SatState` propagation.
    Factored out of the `while` loop so Lean compiles the queue driver as a direct tail-recursive
    loop with zero per-iteration closure allocation or `lean_apply_2` RC contention. -/
private def propagateOneLabel (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SatState)
    (u j : Nat) : SatState := Id.run do
  let t := c.table
  let mut st := s0
  -- 1. Saturation label transfer (ONLY from original saturation `origNodeOf` so grafted
  --    shared-model nodes with arbitrary disjunction choices never pollute `u`'s label!)
  if !(st.transferred[u]!).contains j then
    let trArr0 := st.transferred
    st := { st with transferred := {} }
    let trArr1 := trArr0.modify u (·.insert j)
    st := { st with transferred := trArr1 }
    if let some v := sctx.origNodeOf[j]? then
      if v < sctx.origNodeCount then
        if sctx.st.clashed.getD v false then
          return { st with clashed := true }
        for k in sctx.st.labelList.getD v #[] do
          st := st.addLabel c sctx u k
          if st.clashed then return st
        -- `L(v) ⊆ L(u)` now: every `k ∈ L(v)` outside the exceptions is transferred too.
        if let some opn := sctx.satTransferOpen.getD v none then
          let trArr2 := st.transferred
          st := { st with transferred := {} }
          let trArr3 := trArr2.modify u fun tr0 => Id.run do
            let mut tr := tr0
            for k in sctx.st.labelList.getD v #[] do
              if !opn.contains k then tr := tr.insert k
            return tr
          st := { st with transferred := trArr3 }
  -- 2. Structural expansion of `j`
  match t.nodes.getD j .top with
  | .conj l r =>
    st := st.addLabel c sctx u l
    if st.clashed then return st
    st := st.addLabel c sctx u r
    if st.clashed then return st
  | .disj _ _ =>
    match checkDisjUnit c sctx st u j with
    | some none => return { st with clashed := true }
    | some (some k1) =>
      st := st.addLabel c sctx u k1
      if st.clashed then return st
    | none => pure ()
  | .all ρ' g' =>
    if sctx.ctx.affSet.contains ρ' then
      if let some auto := sctx.ctx.auto? then
        let q0 := auto.init.getD ρ' 0
        if auto.nullable.getD q0 false && !(st.labels[u]!).contains g' then
          st := st.addLabel c sctx u g'
          if st.clashed then return st
    if (st.loops[u]!).contains ρ' then
      st := st.addLabel c sctx u g'
      if st.clashed then return st
    let edgesU := st.out[u]!
    for e in edgesU do
      let needSat := (sctx.ix.superRoles.getD e.role #[]).contains ρ'
      match e.target with
      | .localNode u' =>
        if needSat then
          st := st.addLabel c sctx u' g'
          if st.clashed then return st
      | .satNode v =>
        if (needSat && !(sctx.st.labels.getD v {}).contains g') || !chainAllOkOnSat sctx e.role ρ' g' v then
          -- Materialize `.satNode v` in-place into a local node instead of clashing!
          match st.materializeSatTarget c sctx u e.group v with
          | some (uNew, st') =>
            st := if needSat then st'.addLabel c sctx uNew g' else st'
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
        let uLLL := st.labelList[u]!
        for supR in sctx.ix.superRoles.getD ρ' #[] do
          let exR := sctx.ctx.existByRole.getD supR #[]
          if !exR.isEmpty then
            if uLLL.size < exR.size then
              for f in uLLL do
                if sctx.hasExistFiller.getD f false then
                  for k in sctx.existByRoleFiller.getD (supR, f) #[] do
                    st := st.addLabel c sctx u k
                    if st.clashed then return st
            else
              for (f, k) in exR do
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
    -- Check incoming edges to `u`: nominal targets require `count ≤ 1` and no nominal char clash!
    for (rIn, pSrc) in st.inn[u]! do
      if edgeHasCharClash sctx rIn true (st.endsDistinct pSrc u) then
        return { st with clashed := true }
      if pSrc < st.out.size then
        for e in st.out[pSrc]! do
          if e.target == .localNode u && e.count > 1 then
            return { st with clashed := true }
    match sctx.st.nodeOf[j]? with
    | some r =>
      if !sctx.satActive.getD r false && !sctx.critNomRoot.contains r then
        return { st with clashed := true }
      for (jb, _) in sctx.diffIndByNom.getD j #[] do
        if (st.labels[u]!).contains jb then
          return { st with clashed := true }
      -- When `origNodeOf[j]? = some r` (`r < origNodeCount`), Step 1 (or `initRootNode`)
      -- already ensured `sctx.st.labelList[r] ⊆ st.labels[u]`.
      let alreadyLoaded := sctx.origNodeOf[j]? == some r && r < sctx.origNodeCount
      if !alreadyLoaded then
        for k in sctx.st.labelList.getD r #[] do
          st := st.addLabel c sctx u k
          if st.clashed then return st
      for ρ in sctx.st.loops.getD r {} do
        st := st.addLoop sctx u ρ
        if st.clashed then return st
      -- Sync labels and loops with any other local node `u2` sharing this nominal `j`
      -- (required by `nomCoo`: co-occurring nominal nodes must have identical labels)
      for u2 in st.nomNodes.getD j #[] do
        if u2 != u then
          for k in st.labelList[u2]! do
            st := st.addLabel c sctx u k
            if st.clashed then return st
          for k in st.labelList[u]! do
            st := st.addLabel c sctx u2 k
            if st.clashed then return st
          for ρ in st.loops[u2]! do
            st := st.addLoop sctx u ρ
            if st.clashed then return st
          for ρ in st.loops[u]! do
            st := st.addLoop sctx u2 ρ
            if st.clashed then return st
    | none => return { st with clashed := true }
  | _ => pure ()
  -- 2a. Re-check existing disjunctions on `u` when a new label could refute a disjunct (unit propagation).
  if st.hasDisj.getD u false then
    let recheckDisj :=
      (match sctx.dualOf.getD j none with
       | some nj => sctx.inAnyDisj.getD nj false
       | none => false) ||
      (sctx.hasNomInDisj && match t.nodes.getD j .top with | .atom (.nom _ true) => true | _ => false)
    if recheckDisj then
      for jd in st.oblList[u]! do
        if let .disj _ _ := t.nodes.getD jd .top then
          match checkDisjUnit c sctx st u jd with
          | some none => return { st with clashed := true }
          | some (some k1) =>
            st := st.addLabel c sctx u k1
            if st.clashed then return st
          | none => pure ()
  -- 2b. If `u` carries a positive nominal, propagate `j` to any other local node sharing a nominal with `u`
  if st.hasNom.getD u false then
    for jn in st.nodeNoms.getD u #[] do
      for u2 in st.nomNodes.getD jn #[] do
        if u2 != u && !(st.labels[u2]!).contains j then
          st := st.addLabel c sctx u2 j
          if st.clashed then return st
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
  -- 4-5b. Loop, incoming, and outgoing `tboxExist` triggers (O(1) via `hasExistFiller` + `existByRoleFiller`)
  if sctx.hasExistFiller.getD j false then
    let loU := st.loops[u]!
    if !loU.isEmpty then
      for ρ in loU do
        for supR in sctx.ix.superRoles.getD ρ #[] do
          for k in sctx.existByRoleFiller.getD (supR, j) #[] do
            st := st.addLabel c sctx u k
            if st.clashed then return st
    let innU := st.inn[u]!
    for (rIn, pSrc) in innU do
      for supR in sctx.ix.superRoles.getD rIn #[] do
        for k in sctx.existByRoleFiller.getD (supR, j) #[] do
          st := st.addLabel c sctx pSrc k
          if st.clashed then return st
    let outU := st.out[u]!
    for e in outU do
      let invE := sctx.ix.inverse.getD e.role e.role
      for r in sctx.ix.superRoles.getD invE #[] do
        if !sctx.ctx.affSet.contains r then
          for k in sctx.existByRoleFiller.getD (r, j) #[] do
            match e.target with
            | .localNode u' =>
              st := st.addLabel c sctx u' k
              if st.clashed then return st
            | .satNode v =>
              if !(sctx.st.labels.getD v {}).contains k then
                match st.materializeSatTarget c sctx u e.group v with
                | some (uNew, st') =>
                  st := st'.addLabel c sctx uNew k
                  if st.clashed then return st
                | none =>
                  return { st with clashed := true }
  -- 6. Positive data antecedent triggers & DataCSP clash check
  if sctx.isDataId.getD j false then
    if let some low := sctx.dataLowerArr.getD j none then
      let supers := sctx.dataSupersMap.getD low.1 [low.1]
      for dp' in supers do
        for k in sctx.dataAnteByProp.getD dp' #[] do
          if !(st.labels[u]!).contains k then
            if dataForcesWith supers low (c.concept k) then
              st := st.addLabel c sctx u k
              if st.clashed then return st
  return st

/-- Tail-recursive queue drain for `SatState.propagate` (zero closure allocation per popped label). -/
private partial def propagateQueue (c : CoreTBox p) (sctx : CoupledSearchCtx)
    (st : SatState) (dataDirty : Std.HashMap Nat (Array Nat)) : SatState × Std.HashMap Nat (Array Nat) :=
  if st.clashed || st.qHead ≥ st.labelQueue.size then
    let st := if st.labelQueue.isEmpty then st
      else { st with labelQueue := #[], qHead := 0, qProcessed := st.qProcessed + st.qHead }
    (st, dataDirty)
  else
    let (uRaw, j) := st.labelQueue[st.qHead]!
    let st := { st with qHead := st.qHead + 1 }
    let u := st.findRoot uRaw
    if u ≥ st.rep.size then propagateQueue c sctx st dataDirty
    else
      let dataDirty := match sctx.dataGroups.ofConcept.getD j none with
        | some i => dataDirty.alter u fun o =>
          let is := o.getD #[]
          some (if is.contains i then is else is.push i)
        | none => dataDirty
      let st := propagateOneLabel c sctx st u j
      propagateQueue c sctx st dataDirty

/-- Enqueue `(pid, u, q)` into the incremental Step 8 worklist if `(u, q)` has not yet been visited for `pid`. -/
@[inline] private def enqueueChainPid (s : SatState) (stride pid u q : Nat) : SatState :=
  let pk := u * stride + q
  if (s.chainPairVis[pid]!).contains pk then s
  else
    let { rep, labels, labelList, out, inn, loops, loopsList, transferred, nextGroup,
          hasNom, nomNodes, nodeNoms, labelQueue, qHead, qProcessed, chainLabs,
          chainPairIdx, chainPairs, chainPairVis, chainStatesAtU, chainStatesIdx,
          chainQueue, newChainAlls, newLocEdges, newSatEdges, newLoops, chainFullRebuild,
          chainExistLabs, chainDirty, chainExistDirty,
          nodeDirty, dirtyB, oblList, negRhsList, seedToNode, mergedInto, hasDisj,
          hasChainEdge, clashed, disjParity } := s
    { rep, labels, labelList, out, inn, loops, loopsList, transferred, nextGroup,
      hasNom, nomNodes, nodeNoms, labelQueue, qHead, qProcessed, chainLabs,
      chainPairIdx, chainPairs,
      chainPairVis := chainPairVis.modify pid (·.insert pk),
      chainStatesAtU, chainStatesIdx,
      chainQueue := chainQueue.push (pid, u, q),
      newChainAlls, newLocEdges, newSatEdges, newLoops, chainFullRebuild,
      chainExistLabs, chainDirty, chainExistDirty,
      nodeDirty, dirtyB, oblList, negRhsList, seedToNode, mergedInto, hasDisj,
      hasChainEdge, clashed, disjParity }

/-- Intern `(ρ', g')` into `chainPairs` and enqueue `(pid, u, q)` if not yet visited. -/
@[inline] private def enqueueChainPG (s : SatState) (stride ρ' g' u q : Nat) : SatState :=
  let pg := (ρ', g')
  match s.chainPairIdx[pg]? with
  | some pid => enqueueChainPid s stride pid u q
  | none =>
    let { rep, labels, labelList, out, inn, loops, loopsList, transferred, nextGroup,
          hasNom, nomNodes, nodeNoms, labelQueue, qHead, qProcessed, chainLabs,
          chainPairIdx, chainPairs, chainPairVis, chainStatesAtU, chainStatesIdx,
          chainQueue, newChainAlls, newLocEdges, newSatEdges, newLoops, chainFullRebuild,
          chainExistLabs, chainDirty, chainExistDirty,
          nodeDirty, dirtyB, oblList, negRhsList, seedToNode, mergedInto, hasDisj,
          hasChainEdge, clashed, disjParity } := s
    let pid := chainPairs.size
    let pk := u * stride + q
    { rep, labels, labelList, out, inn, loops, loopsList, transferred, nextGroup,
      hasNom, nomNodes, nodeNoms, labelQueue, qHead, qProcessed, chainLabs,
      chainPairIdx := chainPairIdx.insert pg pid,
      chainPairs := chainPairs.push pg,
      chainPairVis := chainPairVis.push (({} : Std.HashSet Nat).insert pk),
      chainStatesAtU, chainStatesIdx,
      chainQueue := chainQueue.push (pid, u, q),
      newChainAlls, newLocEdges, newSatEdges, newLoops, chainFullRebuild,
      chainExistLabs, chainDirty, chainExistDirty,
      nodeDirty, dirtyB, oblList, negRhsList, seedToNode, mergedInto, hasDisj,
      hasChainEdge, clashed, disjParity }

/-- Record `(q, pid)` at node `u` so future edges/loops incident to `u` advance `pid` in O(#distinct q at u). -/
@[inline] private def recordChainStateAtU (s : SatState) (u q pid : Nat) : SatState :=
  let { rep, labels, labelList, out, inn, loops, loopsList, transferred, nextGroup,
        hasNom, nomNodes, nodeNoms, labelQueue, qHead, qProcessed, chainLabs,
        chainPairIdx, chainPairs, chainPairVis, chainStatesAtU, chainStatesIdx,
        chainQueue, newChainAlls, newLocEdges, newSatEdges, newLoops, chainFullRebuild,
        chainExistLabs, chainDirty, chainExistDirty,
        nodeDirty, dirtyB, oblList, negRhsList, seedToNode, mergedInto, hasDisj,
        hasChainEdge, clashed, disjParity } := s
  let (csU', csIdx') := match (chainStatesIdx.getD u {})[q]? with
    | some slot =>
      (chainStatesAtU.modify u (fun arr => arr.modify slot (fun (qq, ps) => (qq, ps.push pid))),
       chainStatesIdx)
    | none =>
      let slot := (chainStatesAtU.getD u #[]).size
      (chainStatesAtU.modify u (·.push (q, #[pid])),
       chainStatesIdx.modify u (·.insert q slot))
  { rep, labels, labelList, out, inn, loops, loopsList, transferred, nextGroup,
    hasNom, nomNodes, nodeNoms, labelQueue, qHead, qProcessed, chainLabs,
    chainPairIdx, chainPairs, chainPairVis,
    chainStatesAtU := csU',
    chainStatesIdx := csIdx',
    chainQueue, newChainAlls, newLocEdges, newSatEdges, newLoops, chainFullRebuild,
    chainExistLabs, chainDirty, chainExistDirty,
    nodeDirty, dirtyB, oblList, negRhsList, seedToNode, mergedInto, hasDisj,
    hasChainEdge, clashed, disjParity }

/-- Advance one popped `(pid, u, q)` entry in Step 8 (factored out for zero-closure tail recursion). -/
private def stepOneChainEntry (c : CoreTBox p) (sctx : CoupledSearchCtx) (auto : RoleAuto)
    (stride : Nat) (s0 : SatState) (added0 : Bool) (pid uRaw q : Nat) : SatState × Bool := Id.run do
  let u := s0.findRoot uRaw
  if u ≥ s0.rep.size || (s0.mergedInto.getD u none).isSome then return (s0, added0)
  let mut st := s0
  let mut added := added0
  let pg := st.chainPairs[pid]!
  let g' := pg.2
  if auto.nullable.getD q false && !(st.labels[u]!).contains g' then
    st := st.addLabel c sctx u g'
    added := true
    if st.clashed then return (st, added)
  let stepQ := auto.step.getD q {}
  if stepQ.isEmpty then return (st, added)
  st := recordChainStateAtU st u q pid
  for e in st.out[u]! do
    match e.target with
    | .localNode u' =>
      if let some q' := stepQ[e.role]? then
        let u'r := st.findRoot u'
        if u'r < st.rep.size && (st.mergedInto.getD u'r none).isNone then
          st := enqueueChainPid st stride pid u'r q'
    | .satNode v =>
      if let some q' := stepQ[e.role]? then
        let cv := sctx.ctx.stCanonArr.getD v v
        if !(sctx.ctx.visByPair.getD pg {}).contains (cv, q') then
          let mat? := (st.out[u]!).findSome? fun e' =>
            if e'.group == e.group then
              match e'.target with | .localNode u' => some u' | .satNode _ => none
            else none
          match mat? with
          | some uNew =>
            st := enqueueChainPid st stride pid uNew q'
          | none =>
            match st.materializeSatTarget c sctx u e.group v with
            | some (uNew, st') =>
              st := enqueueChainPid st' stride pid uNew q'
              added := true
              if st.clashed then return (st, added)
            | none =>
              return ({ st with clashed := true }, added)
  for (rIn, u') in st.inn[u]! do
    if let some q' := stepQ[sctx.ix.inverse.getD rIn rIn]? then
      let u'r := st.findRoot u'
      if u'r < st.rep.size && (st.mergedInto.getD u'r none).isNone then
        st := enqueueChainPid st stride pid u'r q'
  for a in st.loopsList.getD u #[] do
    if let some q' := stepQ[a]? then
      st := enqueueChainPid st stride pid u q'
  return (st, added)

/-- Enqueue all chain-universal pairs arriving at local node `u` over inverse role `a` from active
    `.satNode v`, scanning `ctx.stChainAlls[v]` and `ctx.visByNode[v]` directly via `autoStepAt`
    without materializing a per-node `satChainInByRole` table. -/
private def enqueueSatChainIn (sctx : CoupledSearchCtx) (auto : RoleAuto) (stride : Nat)
    (st0 : SatState) (v a u : Nat) : SatState := Id.run do
  if !sctx.satActive.getD v false then return st0
  let mut st := st0
  for (ρ', g') in sctx.ctx.stChainAlls.getD v #[] do
    let q0 := auto.init.getD ρ' 0
    if let some q' := sctx.autoStepAt auto q0 a then
      st := enqueueChainPG st stride ρ' g' u q'
  let gStride := sctx.ctx.visNodeStrideG
  let qStride := sctx.ctx.visNodeStrideQ
  for x in sctx.ctx.visByNode.getD v #[] do
    let (ρ', g', q) := unpackVisNode gStride qStride x
    if let some q' := sctx.autoStepAt auto q a then
      st := enqueueChainPG st stride ρ' g' u q'
  return st

/-- Tail-recursive drain for Step 8 `chainQueue` (zero `repeatM_erased` closure allocation). -/
private partial def drainChainQueue (c : CoreTBox p) (sctx : CoupledSearchCtx) (auto : RoleAuto)
    (stride head : Nat) (st : SatState) (added : Bool) : SatState × Bool :=
  if st.clashed || head ≥ st.chainQueue.size then
    let st := if st.chainQueue.isEmpty then st else { st with chainQueue := #[] }
    (st, added)
  else
    let (pid, u, q) := st.chainQueue[head]!
    let (st', added') := stepOneChainEntry c sctx auto stride st added pid u q
    drainChainQueue c sctx auto stride (head + 1) st' added'

/-- Deterministic propagation loop for `SatState` (labels, saturation transfer,
    TBox antecedents, loops, universals, nominals, data CSP & data antecedents,
    and O(|g|) chain-universal + chain-existential propagation). -/
partial def SatState.propagate (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SatState)
    (runChainPass : Bool := true) : SatState := Id.run do
  if s0.clashed || (s0.qHead ≥ s0.labelQueue.size && (!runChainPass || !s0.chainDirty)) then return s0
  let t := c.table
  -- Nodes that received a data label in this pass, with the groups of the properties in these labels.
  let (st0, dataDirty) := propagateQueue c sctx s0 {}
  let mut st := st0
  if st.clashed then return st
  -- 7. Data CSP check on nodes whose data concepts changed in this pass
  let mut dataAdded := false
  for (u, groups) in dataDirty do
    if u ≥ st.rep.size then continue
    let mut ds : List Concept := []
    let mut dsOf : Std.HashMap Nat (List Nat) := groups.foldl (init := {}) fun m i => m.insert i []
    let mut openAnte := false
    for j in st.labelList[u]! do
      if let some i := sctx.dataGroups.ofConcept.getD j none then
        ds := c.concept j :: ds
        dsOf := dsOf.modify i (j :: ·)
        if !openAnte then
          if let some (dp, _, _) := sctx.dataLowerArr.getD j none then
            openAnte := (sctx.dataSupersMap.getD dp [dp]).any fun dp' => (sctx.dataAnteByProp.getD dp' #[]).any fun k =>
              !(st.labels[u]!).contains k && isPosDataConcept (c.concept k)
    if !openAnte then
      if !dsOf.all fun i ds => sctx.dataGroups.holds i ds then return { st with clashed := true }
    else
      -- The kernel decides the data antecedents by the values in its solution for the whole node.
      let csp := mkSubjectsDataCSP p [(0, ds)] []
      match csp.isSROIQD, solveDataCSP csp with
      | true, some sol =>
        -- The model takes the solution's values, so it satisfies every data antecedent the
        -- solution witnesses; label those (the certifier accepts the rest as refuted by it).
        let mut solProps : Std.HashSet IRI := {}
        for e in sol do
          if e.2.1 == 0 then solProps := solProps.insert e.1
        let mut hitClash := false
        for dp in solProps do
          if hitClash then break
          for k in sctx.dataAnteByProp.getD dp #[] do
            if !(st.labels[u]!).contains k && !dataSolRefutes (c.concept k) sol &&
                isPosDataConcept (c.concept k) then
              let kClashes :=
                !st.canAddLabel c sctx u k ||
                (sctx.ctx.toldMap.getD k #[]).any (fun rhs => !st.canAddLabel c sctx u rhs) ||
                (match sctx.origNodeOf[k]? with
                 | some vk =>
                   vk < sctx.origNodeCount &&
                   (sctx.st.clashed.getD vk false ||
                     (sctx.st.labelList.getD vk #[]).any fun rhs =>
                       match sctx.dualOf.getD rhs none with
                       | some nr => (st.labels[u]!).contains nr
                       | none => false)
                 | none => false)
              if kClashes then
                if let some nk := sctx.dualOf.getD k none then
                  if !(st.labels[u]!).contains nk then
                    st := st.addLabel c sctx u nk
                    dataAdded := true
                    if st.clashed then return st
                    hitClash := true
                    break
              st := st.addLabel c sctx u k
              dataAdded := true
              if st.clashed then return st
      | _, _ => return { st with clashed := true }
  -- 8. Event-driven incremental chain-universal propagation via `chainPairVis` & `chainStatesAtU`
  let mut chainAdded := false
  let runChains := runChainPass && st.chainDirty
  let existDirty := st.chainExistDirty
  let fullRebuild := st.chainFullRebuild
  let newAlls := st.newChainAlls
  let newLocs := st.newLocEdges
  let newSats := st.newSatEdges
  let newLos := st.newLoops
  if runChains then
    st := { st with
      chainDirty := false, chainExistDirty := false, chainFullRebuild := false,
      newChainAlls := #[], newLocEdges := #[], newSatEdges := #[], newLoops := #[] }
  if let some auto := (if runChains then sctx.ctx.auto? else none) then
    let m := st.rep.size
    let stride := max 1 auto.numStates
    if fullRebuild then
      st := { st with
        chainPairIdx := {}, chainPairs := #[], chainPairVis := #[],
        chainStatesAtU := Array.replicate m #[],
        chainStatesIdx := Array.replicate m {},
        chainQueue := #[] }
      for u in [0:m] do
        if (st.mergedInto.getD u none).isSome then continue
        for j in st.labelList[u]! do
          if sctx.isAffAllArr.getD j false then
            if let .all ρ' g' := t.nodes.getD j .top then
              st := enqueueChainPG st stride ρ' g' u (auto.init.getD ρ' 0)
        for e in st.out[u]! do
          if let .satNode v := e.target then
            let a := sctx.ix.inverse.getD e.role e.role
            st := enqueueSatChainIn sctx auto stride st v a u
    else
      for (uRaw, ρ', g') in newAlls do
        let u := st.findRoot uRaw
        if u < m && (st.mergedInto.getD u none).isNone then
          st := enqueueChainPG st stride ρ' g' u (auto.init.getD ρ' 0)
      for (uRaw, r) in newLos do
        let u := st.findRoot uRaw
        if u < m && (st.mergedInto.getD u none).isNone then
          for (q, pids) in st.chainStatesAtU.getD u #[] do
            if let some q' := (auto.step.getD q {})[r]? then
              for pid in pids do
                st := enqueueChainPid st stride pid u q'
      for (uRaw, role, u'Raw) in newLocs do
        let u := st.findRoot uRaw
        let u' := st.findRoot u'Raw
        if u < m && u' < m && (st.mergedInto.getD u none).isNone && (st.mergedInto.getD u' none).isNone then
          for (q, pids) in st.chainStatesAtU.getD u #[] do
            if let some q' := (auto.step.getD q {})[role]? then
              for pid in pids do
                st := enqueueChainPid st stride pid u' q'
          let invR := sctx.ix.inverse.getD role role
          for (q, pids) in st.chainStatesAtU.getD u' #[] do
            if let some q' := (auto.step.getD q {})[invR]? then
              for pid in pids do
                st := enqueueChainPid st stride pid u q'
      for (uRaw, grp, v, role) in newSats do
        let u := st.findRoot uRaw
        if u < m && (st.mergedInto.getD u none).isNone then
          let cv := sctx.ctx.stCanonArr.getD v v
          let mut materialized := false
          for (q, pids) in st.chainStatesAtU.getD u #[] do
            if materialized then break
            if let some q' := (auto.step.getD q {})[role]? then
              for pid in pids do
                let pg := st.chainPairs[pid]!
                if !(sctx.ctx.visByPair.getD pg {}).contains (cv, q') then
                  let alreadyMat := (st.out.getD u #[]).any fun e' =>
                    e'.group == grp && match e'.target with | .localNode _ => true | .satNode _ => false
                  if !alreadyMat then
                    match st.materializeSatTarget c sctx u grp v with
                    | some (_, st') =>
                      st := st'
                      chainAdded := true
                      if st.clashed then return st
                    | none =>
                      return { st with clashed := true }
                  materialized := true
                  break
          if !materialized then
            let a := sctx.ix.inverse.getD role role
            st := enqueueSatChainIn sctx auto stride st v a u
    if !st.chainQueue.isEmpty && !st.clashed then
      let (st', chAdd) := drainChainQueue c sctx auto stride 0 st chainAdded
      st := st'
      chainAdded := chAdd
      if st.clashed then return st
    -- 9. O(|g|) chain-existential backward propagation (when `existDirty && !chainExistTriples.isEmpty`)
    if existDirty && !sctx.ctx.chainExistTriples.isEmpty && !st.clashed then
      let mut hasAnyEdgeOrLoop := false
      for u in [0:m] do
        if !(st.out[u]!).isEmpty || !(st.loopsList.getD u #[]).isEmpty then
          hasAnyEdgeOrLoop := true; break
      if hasAnyEdgeOrLoop then
        let fStride := max 1 t.nodes.size
        let mut locWit : Array (Std.HashSet Nat) := #[]
        let mut witQU : Array Nat := #[]
        let mut witQQ : Array Nat := #[]
        let mut witQF : Array Nat := #[]
        for (uRaw, f) in st.chainExistLabs do
          let u := st.findRoot uRaw
          if u < m && st.hasChainEdge.getD u false then
            for q in sctx.ctx.accStatesForFiller.getD f #[] do
              if (sctx.ctx.revStepMap.getD q {}).isEmpty then
                for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                  if !(st.labels[u]!).contains k then
                    st := st.addLabel c sctx u k
                    chainAdded := true
                    if st.clashed then return st
              else
                if locWit.isEmpty then locWit := Array.replicate m {}
                let pk := q * fStride + f
                if !(locWit[u]!).contains pk then
                  locWit := locWit.modify u (·.insert pk)
                  witQU := witQU.push u; witQQ := witQQ.push q; witQF := witQF.push f
        if !fullRebuild then
          for (uRaw, _, v, role) in newSats do
            let u := st.findRoot uRaw
            if u < m && (st.mergedInto.getD u none).isNone then
              let cv := sctx.ctx.stCanonArr.getD v v
              for (q, q') in sctx.relStepsByRole.getD role #[] do
                if (sctx.ctx.revStepMap.getD q {}).isEmpty then
                  for f in sctx.ctx.witnessedAt.getD (cv, q') {} do
                    for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                      if !(st.labels[u]!).contains k then
                        st := st.addLabel c sctx u k
                        chainAdded := true
                        if st.clashed then return st
        for u in [0:m] do
          for e in st.out[u]! do
            if let .satNode v := e.target then
              let cv := sctx.ctx.stCanonArr.getD v v
              for (q, q') in sctx.relStepsByRole.getD e.role #[] do
                let isDead := (sctx.ctx.revStepMap.getD q {}).isEmpty
                if isDead && !fullRebuild then continue
                for f in sctx.ctx.witnessedAt.getD (cv, q') {} do
                  if isDead then
                    for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                      if !(st.labels[u]!).contains k then
                        st := st.addLabel c sctx u k
                        chainAdded := true
                        if st.clashed then return st
                  else
                    if locWit.isEmpty then locWit := Array.replicate m {}
                    let pk := q * fStride + f
                    if !(locWit[u]!).contains pk then
                      locWit := locWit.modify u (·.insert pk)
                      witQU := witQU.push u; witQQ := witQQ.push q; witQF := witQF.push f
        let mut wh := 0
        while wh < witQU.size do
          let u' := witQU[wh]!
          let q' := witQQ[wh]!
          let f := witQF[wh]!
          wh := wh + 1
          let rmap := sctx.ctx.revStepMap.getD q' {}
          if rmap.isEmpty then continue
          for (a, u) in st.inn[u']! do
            if u < m then
              for q in rmap.getD a #[] do
                if (sctx.ctx.revStepMap.getD q {}).isEmpty then
                  for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                    if !(st.labels[u]!).contains k then
                      st := st.addLabel c sctx u k
                      chainAdded := true
                      if st.clashed then return st
                else
                  let pk := q * fStride + f
                  if !(locWit[u]!).contains pk then
                    locWit := locWit.modify u (·.insert pk)
                    witQU := witQU.push u; witQQ := witQQ.push q; witQF := witQF.push f
          for e in st.out[u']! do
            if let .localNode u := e.target then
              if u < m then
                let a := sctx.ix.inverse.getD e.role e.role
                for q in rmap.getD a #[] do
                  if (sctx.ctx.revStepMap.getD q {}).isEmpty then
                    for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                      if !(st.labels[u]!).contains k then
                        st := st.addLabel c sctx u k
                        chainAdded := true
                        if st.clashed then return st
                  else
                    let pk := q * fStride + f
                    if !(locWit[u]!).contains pk then
                      locWit := locWit.modify u (·.insert pk)
                      witQU := witQU.push u; witQQ := witQQ.push q; witQF := witQF.push f
          for a in st.loopsList.getD u' #[] do
            for q in rmap.getD a #[] do
              if (sctx.ctx.revStepMap.getD q {}).isEmpty then
                for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                  if !(st.labels[u']!).contains k then
                    st := st.addLabel c sctx u' k
                    chainAdded := true
                    if st.clashed then return st
              else
                let pk := q * fStride + f
                if !(locWit[u']!).contains pk then
                  locWit := locWit.modify u' (·.insert pk)
                  witQU := witQU.push u'; witQQ := witQQ.push q; witQF := witQF.push f
        for wi in [0:witQU.size] do
          let u := witQU[wi]!
          if u < m then
            let q := witQQ[wi]!
            let f := witQF[wi]!
            for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
              if !(st.labels[u]!).contains k then
                st := st.addLabel c sctx u k
                chainAdded := true
                if st.clashed then return st
  if (chainAdded || dataAdded) && !st.clashed then
    st := st.propagate c sctx runChainPass
  return st

def SatState.toRawLocalGraph (s : SatState) : LocalGraph :=
  { rep := s.rep, labels := s.labels.toArray, labelList := s.labelList.toArray,
    out := s.out.toArray, loops := s.loops }

def SatState.toLocalGraph (s : SatState) : LocalGraph :=
  if s.mergedInto.all (·.isNone) then s.toRawLocalGraph
  else Id.run do
    let m := s.rep.size
    let mut oldToNew : Array Nat := Array.replicate m 0
    let mut newIdx := 0
    for u in [0:m] do
      if (s.mergedInto.getD u none).isNone then
        oldToNew := oldToNew.set! u newIdx
        newIdx := newIdx + 1
    let mut rep : Array Nat := Array.mkEmpty newIdx
    let mut labels : Array (Std.HashSet Nat) := Array.mkEmpty newIdx
    let mut labelList : Array (Array Nat) := Array.mkEmpty newIdx
    let mut out : Array (Array LocalEdge) := Array.mkEmpty newIdx
    let mut loops : Array (Std.HashSet Nat) := Array.mkEmpty newIdx
    for u in [0:m] do
      if (s.mergedInto.getD u none).isNone then
        rep := rep.push s.rep[u]!
        labels := labels.push s.labels[u]!
        labelList := labelList.push s.labelList[u]!
        let es := (s.out[u]!).map fun e => match e.target with
          | .localNode x => { e with target := .localNode (oldToNew.getD (s.findRoot x) 0) }
          | .satNode v => e
        out := out.push es
        loops := loops.push s.loops[u]!
    return { rep, labels, labelList, out, loops }

/-- Merges and redirects can leave parallel edges with one role to one nominal node. A nominal
    is one element, so keep the first: the copies add no successor, and would only inflate the
    edge count that at-most restrictions are checked against. -/
def dedupNomEdges (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : LocalGraph) : LocalGraph :=
  let isNomTarget : LocalTarget → Bool
    | .localNode u => hasPosNomList c (g.labelList.getD u #[])
    | .satNode v => sctx.ctx.stHasNom.getD v false
  { g with out := g.out.map fun es => Id.run do
      let mut kept : Array LocalEdge := #[]
      for e in es do
        -- A second edge to the same element adds no successor: drop it for nominal targets, and
        -- for count-1 edges in the same group (the same witness reached for another filler; the
        -- kept edge still witnesses it through the target's labels).
        let dup := kept.any fun k =>
          k.role == e.role && k.target == e.target &&
            (isNomTarget e.target || (k.group == e.group && k.count == 1 && e.count == 1))
        unless dup do
          kept := kept.push e
      return kept }

/-- Add the `∃r.f` labels the graft's TBox check requires along every local edge: at the source
    for fillers of the target (forward), and at a local target for fillers of the source through
    the inverse role (non-affected roles only). Returns the state and whether anything was added;
    the caller propagates and resumes the search. -/
def SatState.closeExistLabels (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) :
    SatState × Bool := Id.run do
  let mut st := s
  let mut added := false
  for u in [0:st.rep.size] do
    if (st.mergedInto.getD u none).isSome then continue
    for e in st.out.getD u #[] do
      if st.clashed then return (st, added)
      let tgtLL := match e.target with
        | .localNode w => st.labelList.getD w #[]
        | .satNode v => sctx.st.labelList.getD v #[]
      for f in tgtLL do
        if sctx.hasExistFiller.getD f false then
          for r in sctx.ix.superRoles.getD e.role #[] do
            for k in sctx.existByRoleFiller.getD (r, f) #[] do
              if !(st.labels.getD u {}).contains k then
                st := st.addLabel c sctx u k
                added := true
      if let .localNode w := e.target then
        for f in st.labelList.getD u #[] do
          if sctx.hasExistFiller.getD f false then
            for r in sctx.ix.superRoles.getD (sctx.ix.inverse.getD e.role e.role) #[] do
              if !sctx.ctx.affSet.contains r then
                for k in sctx.existByRoleFiller.getD (r, f) #[] do
                  if !(st.labels.getD w {}).contains k then
                    st := st.addLabel c sctx w k
                    added := true
  return (st, added)

/-- An individual that has no more labels than in the saturation state is as well off there: send the edges
to it there, and drop the nodes that only such individuals reached. What is left is what the search added. -/
def reuseIndividuals (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : LocalGraph) : LocalGraph := Id.run do
  let satNodeOf (u : Nat) : Option Nat := (g.labelList.getD u #[]).findSome? fun j =>
    match c.table.nodes.getD j .top with
    | .atom (.nom _ true) => do
      let r ← sctx.st.nodeOf[j]?
      let lab := sctx.st.labels.getD r {}
      if sctx.satActive.getD r false && (g.labelList.getD u #[]).all lab.contains then some r else none
    | _ => none
  let reused := (Array.range g.rep.size).map fun u => if u == 0 then none else satNodeOf u
  if reused.all Option.isNone then return g
  let redirect (t : LocalTarget) : LocalTarget := match t with
    | .localNode w => match reused.getD w none with
      | some r => .satNode r
      | none => t
    | .satNode _ => t
  let mut newId : Std.HashMap Nat Nat := {(0, 0)}
  let mut kept : Array Nat := #[0]
  let mut i := 0
  while i < kept.size do
    for e in g.out.getD kept[i]! #[] do
      if let .localNode w := redirect e.target then
        if !newId.contains w then
          newId := newId.insert w kept.size
          kept := kept.push w
    i := i + 1
  return {
    rep := kept.map (g.rep.getD · 0)
    labels := kept.map (g.labels.getD · {})
    labelList := kept.map (g.labelList.getD · #[])
    out := kept.map fun u => (g.out.getD u #[]).map fun e =>
      { e with target := match redirect e.target with
          | .localNode w => .localNode (newId.getD w 0)
          | t => t }
    loops := kept.map (g.loops.getD · {}) }

/-- Build a `LocalGraph` from `s`, automatically populating `nomOverrides` for any local node
    whose label strictly extends an eligible saturation nominal node `r`. -/
def SatState.toLocalGraphWithOverrides (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) :
    LocalGraph := Id.run do
  let g0 := reuseIndividuals c sctx s.toLocalGraph
  let m := g0.rep.size
  let mut rep := g0.rep
  let mut labels := g0.labels
  let mut labelList := g0.labelList
  let mut out := g0.out
  let mut loops := g0.loops
  let mut nomOverrides : Array (Nat × Nat) := #[]
  let mut overriddenR : Std.HashSet Nat := {}
  let mut claimedNode : Std.HashSet Nat := {}
  let t := c.table
  for u in [0:m] do
    let ll := labelList[u]!
    if !hasPosNomList c ll then continue
    for j in ll do
      if let .atom (.nom _ true) := t.nodes.getD j .top then
        if let some r := sctx.st.nodeOf[j]? then
          if !overriddenR.contains r && sctx.ctx.stNomCanOverride.getD r false then
            let rLab := sctx.st.labels.getD r {}
            let hasExtra := ll.any fun k => !rLab.contains k
            if hasExtra then
              overriddenR := overriddenR.insert r
              let rRep := sctx.st.rep.getD r 0
              if !claimedNode.contains u then
                claimedNode := claimedNode.insert u
                rep := rep.set! u rRep
                nomOverrides := nomOverrides.push (r, u)
              else
                let uTwin := rep.size
                rep := rep.push rRep
                labels := labels.push labels[u]!
                labelList := labelList.push ll
                out := out.push out[u]!
                loops := loops.push loops[u]!
                nomOverrides := nomOverrides.push (r, uTwin)
  let mut nomDeact : Array Nat := #[]
  let mut deactSeen : Std.HashSet Nat := {}
  let mut ovMap : Std.HashMap Nat Nat := {}
  let mut deactQ : Array Nat := #[]
  for (r, u) in nomOverrides do
    ovMap := ovMap.insert r u
    deactQ := deactQ.push r
  let isNomRep (v : Nat) : Bool :=
    match t.nodes.getD (sctx.st.rep.getD v 0) .top with
    | .atom (.nom _ true) => true
    | _ => false
  let mut cloneNodes : Array Nat := #[]
  let mut dh : Nat := 0
  while dh < deactQ.size do
    if sctx.st.rep.size > 4096 && deactQ.size > 512 then
      return { rep := #[], labels := #[], labelList := #[], out := #[], loops := #[] }
    let cur := deactQ[dh]!
    dh := dh + 1
    let handlePred (p : Nat) (nomOverrides : Array (Nat × Nat)) (overriddenR : Std.HashSet Nat)
        (ovMap : Std.HashMap Nat Nat) (nomDeact : Array Nat) (deactSeen : Std.HashSet Nat)
        (deactQ : Array Nat) (rep : Array Nat) (labels : Array (Std.HashSet Nat))
        (labelList : Array (Array Nat)) (out : Array (Array LocalEdge))
        (loops : Array (Std.HashSet Nat)) (cloneNodes : Array Nat) :=
      if overriddenR.contains p || deactSeen.contains p then
        (nomOverrides, overriddenR, ovMap, nomDeact, deactSeen, deactQ, rep, labels, labelList, out, loops, cloneNodes)
      else if isNomRep p then
        let uClone := rep.size
        let pOut := (sctx.st.out.getD p #[]).map fun e =>
          { role := e.role, filler := e.filler, target := .satNode e.target, count := e.count, group := e.group : LocalEdge }
        (nomOverrides.push (p, uClone), overriddenR.insert p, ovMap.insert p uClone,
          nomDeact, deactSeen, deactQ.push p,
          rep.push (sctx.st.rep.getD p 0),
          labels.push (sctx.st.labels.getD p {}),
          labelList.push (sctx.st.labelList.getD p #[]),
          out.push pOut,
          loops.push (sctx.st.loops.getD p {}),
          cloneNodes.push uClone)
      else
        (nomOverrides, overriddenR, ovMap, nomDeact.push p, deactSeen.insert p, deactQ.push p,
          rep, labels, labelList, out, loops, cloneNodes)
    for v in sctx.ctx.stNomUsers.getD cur #[] do
      if !overriddenR.contains v && !deactSeen.contains v then
        if isNomRep v then
          if let some uCur := ovMap[cur]? then
            let uTwin := rep.size
            nomOverrides := nomOverrides.push (v, uTwin)
            overriddenR := overriddenR.insert v
            ovMap := ovMap.insert v uTwin
            deactQ := deactQ.push v
            rep := rep.push (sctx.st.rep.getD v 0)
            labels := labels.push labels[uCur]!
            labelList := labelList.push labelList[uCur]!
            out := out.push out[uCur]!
            loops := loops.push loops[uCur]!
          else
            (nomOverrides, overriddenR, ovMap, nomDeact, deactSeen, deactQ, rep, labels, labelList, out, loops, cloneNodes) :=
              handlePred v nomOverrides overriddenR ovMap nomDeact deactSeen deactQ rep labels labelList out loops cloneNodes
        else
          (nomOverrides, overriddenR, ovMap, nomDeact, deactSeen, deactQ, rep, labels, labelList, out, loops, cloneNodes) :=
            handlePred v nomOverrides overriddenR ovMap nomDeact deactSeen deactQ rep labels labelList out loops cloneNodes
    for (_, p) in sctx.st.inn.getD cur #[] do
      if p != cur && sctx.satActive.getD p false then
        (nomOverrides, overriddenR, ovMap, nomDeact, deactSeen, deactQ, rep, labels, labelList, out, loops, cloneNodes) :=
          handlePred p nomOverrides overriddenR ovMap nomDeact deactSeen deactQ rep labels labelList out loops cloneNodes
    -- Any `stPredSet` successor of a deactivated/overridden node relies on its saturation
    -- predecessor for witnessing (`predOk` forbids losing predecessors or receiving local edges);
    -- deactivate it too so `deactClone` clones it cleanly into the local graph.
    if !sctx.ctx.stPredSet.isEmpty then
      for e in sctx.st.out.getD cur #[] do
        if e.target != cur && sctx.ctx.stPredSet.contains e.target then
          (nomOverrides, overriddenR, ovMap, nomDeact, deactSeen, deactQ, rep, labels, labelList, out, loops, cloneNodes) :=
            handlePred e.target nomOverrides overriddenR ovMap nomDeact deactSeen deactQ rep labels labelList out loops cloneNodes
  -- Clone any `nomDeact` target reached by a local/cloned node so no `.satNode` edge points to a deactivated node.
  let mut deactClone : Std.HashMap Nat Nat := {}
  let mut scanIdx : Nat := 0
  while scanIdx < out.size do
    let es := out[scanIdx]!
    let mut newEs := es
    let mut changed := false
    for ei in [0:es.size] do
      let e := es[ei]!
      if let .satNode r := e.target then
        if let some uOv := ovMap[r]? then
          newEs := newEs.set! ei { e with target := .localNode uOv }
          changed := true
        else if deactSeen.contains r then
          -- If deactivated node `r` carries an overridden nominal, redirect directly to its
          -- overriding local node (which already extends `st.labels[r]`), rather than cloning
          -- `r` with stale labels that violate `nomCoo`.
          let nomOvHit? : Option Nat := Id.run do
            for jn in sctx.st.labelList.getD r #[] do
              if let .atom (.nom _ true) := t.nodes.getD jn .top then
                if let some rn := sctx.st.nodeOf[jn]? then
                  if let some uOv := ovMap[rn]? then return some uOv
            return none
          let uV ← match nomOvHit? with
            | some uOv => pure uOv
            | none =>
              match deactClone[r]? with
              | some uOld => pure uOld
              | none =>
                let uNew := rep.size
                let rOut := (sctx.st.out.getD r #[]).map fun e' =>
                  { role := e'.role, filler := e'.filler, target := .satNode e'.target, count := e'.count, group := e'.group : LocalEdge }
                rep := rep.push (sctx.st.rep.getD r 0)
                labels := labels.push (sctx.st.labels.getD r {})
                labelList := labelList.push (sctx.st.labelList.getD r #[])
                out := out.push rOut
                loops := loops.push (sctx.st.loops.getD r {})
                deactClone := deactClone.insert r uNew
                pure uNew
          newEs := newEs.set! ei { e with target := .localNode uV }
          changed := true
    if changed then out := out.set! scanIdx newEs
    scanIdx := scanIdx + 1
  return dedupNomEdges c sctx { rep, labels, labelList, out, loops, nomOverrides, nomDeact }

end Sabrina.OWL2.SatGraph.Coupled
