import Sabrina.Engines.Coupled.Step.Basic
import Sabrina.Engines.Coupled.Step.Merge

/-! At-most restrictions on local nodes: deciding qualifiers and merging neighbours (priority 2). -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Whether `lab` contains `d` or its dual. -/
def labelDecides (sctx : CoupledSearchCtx) (lab : Std.HashSet Nat) (d : Nat) : Bool :=
  lab.contains d || match sctx.dualOf.getD d none with
    | some nd => lab.contains nd
    | none => false

/-- Split one unit off the first edge that counts at least twice towards `≤ n sRole.d`, into a group of
its own, so it can merge with another qualifying group. -/
def splitMultiEdge? (sctx : CoupledSearchCtx) (s : SatState) (u sRole d : Nat) :
    Option SatState := Id.run do
  let edges := s.out[u]!
  let mut splitIdx? : Option Nat := none
  for idx in [0:edges.size] do
    let e := edges[idx]!
    if e.count ≥ 2 && (sctx.ix.superRoles.getD e.role #[]).contains sRole then
      let tLab := (s.targetInfo sctx e.target).1
      if tLab.contains d then splitIdx? := some idx; break
  if let some idx := splitIdx? then
    let e := edges[idx]!
    let grpNew := s.nextGroup.getD u 0
    let edges' := (edges.set! idx { e with count := e.count - 1 }).push { e with count := 1, group := grpNew }
    let sSplit : SatState := { s with
      out := s.out.set! u edges'
      nextGroup := s.nextGroup.set! u (grpNew + 1)
      inn := match e.target with
        | .localNode u' => s.inn.modify u' (·.push (e.role, u))
        | .satNode _ => s.inn }
    return some sSplit
  return none

/-- The edge groups of `u` that count towards `≤ n sRole.d`, with their targets. -/
def qualifyingGroups (sctx : CoupledSearchCtx) (s : SatState) (u sRole d : Nat) :
    Array (Nat × LocalTarget) := Id.run do
  let edges := s.out[u]!
  let mut qualGroups : Array (Nat × LocalTarget) := #[]
  let mut seenQG : Std.HashSet Nat := {}
  for e in edges do
    if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
      let tLab := (s.targetInfo sctx e.target).1
      if tLab.contains d && !seenQG.contains e.group then
        seenQG := seenQG.insert e.group
        qualGroups := qualGroups.push (e.group, e.target)
  return qualGroups

/-- `u` has more qualifying groups than an at-most `≤ n sRole.d` allows: branch over the pairs to merge. -/
def mergeOverflow (c : CoreTBox p) (sctx : CoupledSearchCtx) (search : SearchFn) (s : SatState)
    (u sRole d : Nat) (repairFuel rem0 : Nat) : SatStepRes × Nat := Id.run do
  let mut rem := rem0
  if let some sSplit := splitMultiEdge? sctx s u sRole d then return (.tail sSplit repairFuel, rem)
  let edges := s.out[u]!
  let qualGroups := qualifyingGroups sctx s u sRole d
  if qualGroups.size ≤ 1 then return (.clashed, rem)
  -- Order merge pairs: same-target pairs first, then subsumed-target pairs, then general pairs,
  -- and last-resort `.min`-repair pairs; skip pairs that irreparably break a `.min cnt ρ f`.
  let mut samePairs : Array (Nat × Nat) := #[]
  let mut subPairs : Array (Nat × Nat) := #[]
  let mut otherPairs : Array (Nat × Nat) := #[]
  let mut repairPairs : Array (Nat × Nat) := #[]
  let fillersOf := fun (grp : Nat) => Id.run do
    let mut fs : Array Nat := #[]
    for e in edges do
      if e.group == grp then fs := fs.push e.filler
    return fs
  for aIdx in [0:qualGroups.size] do
    let (g1, t1) := qualGroups.getD aIdx (0, .localNode 0)
    let lab1 := match t1 with
      | .localNode u1 => s.labels[u1]!
      | .satNode v1 => sctx.st.labels.getD v1 {}
    let f1 := fillersOf g1
    for bIdx in [aIdx+1:qualGroups.size] do
      let (g2, t2) := qualGroups.getD bIdx (0, .localNode 0)
      let brkLvl := mergesBreakMinLevel c sctx (s.labels.getD · {}) s.hasNom s.labelList[u]! edges sRole d g1 g2 (t1 == t2)
      if brkLvl ≥ 2 then continue
      if brkLvl == 1 then repairPairs := repairPairs.push (g1, g2)
      else if t1 == t2 then samePairs := samePairs.push (g1, g2)
      else
        let lab2 := match t2 with
          | .localNode u2 => s.labels[u2]!
          | .satNode v2 => sctx.st.labels.getD v2 {}
        let f2 := fillersOf g2
        if f1.all lab2.contains || f2.all lab1.contains then
          subPairs := subPairs.push (g1, g2)
        else
          otherPairs := otherPairs.push (g1, g2)
  let orderedPairs := samePairs ++ subPairs ++ otherPairs ++ (if repairFuel > 0 then repairPairs else #[])
  let normalCount := samePairs.size + subPairs.size + otherPairs.size
  let mut allClashed := true
  for pIdx in [0:orderedPairs.size] do
    let (g1, g2) := orderedPairs[pIdx]!
    let nextRepair := if pIdx < normalCount then repairFuel else repairFuel - 1
    if rem == 0 then return (.incomplete, 0)
    if let some sMerged := s.mergeEdgeGroups c sctx u g1 g2 then
      if allClashed && pIdx + 1 == orderedPairs.size then return (.last sMerged nextRepair, rem)
      match tryAlt search sctx false rem sMerged nextRepair with
      | .stop r => return r
      | .failed rem' clashed => rem := rem'; allClashed := allClashed && clashed
  return (if allClashed then .clashed else .incomplete, rem)

/-- The witness of group `gDrop` of `u` was merged into the parent `pSrc`, so `u` now has an edge to `pSrc`
and one from it. Keep only the one from the parent, with the roles of both: the outgoing edge would become a
second copy of `pSrc` in the unravelling. Predecessor witnessing then covers the existentials of `u`. Nominal
nodes keep the edge. -/
def SatState.turnGroupToParent (c : CoreTBox p) (sctx : CoupledSearchCtx) (stIn : SatState)
    (u pSrc gDrop : Nat) : SatState := Id.run do
  if stIn.hasNom.getD u false || stIn.hasNom.getD pSrc false then return stIn
  let (turned, kept) := (stIn.out[u]!).partition (·.group == gDrop)
  let innP := (stIn.inn[pSrc]!).filter fun p => p.2 != u
  let innP := kept.foldl (init := innP) fun acc e =>
    if e.target == .localNode pSrc then acc.push (e.role, u) else acc
  let mut st : SatState := { stIn with
    out := stIn.out.set! u kept
    inn := stIn.inn.set! pSrc innP
    nodeDirty := if u < stIn.nodeDirty.size then stIn.nodeDirty.set! u 31 else stIn.nodeDirty
    dirtyB := markDirty stIn.dirtyB u 31 }
  for back in stIn.out[pSrc]! do
    if back.target == .localNode u then
      for e in turned do
        let r := sctx.ix.inverse.getD e.role e.role
        if e.target == .localNode pSrc && !(st.out[pSrc]!).any (fun b =>
            b.group == back.group && back.count ≤ b.count && (sctx.ix.superRoles.getD b.role #[]).contains r) then
          st := st.addEdge c sctx pSrc r back.filler back.count (.localNode u) (some back.group)
  return st

/-- The parent `pSrc` also counts towards the full at-most `≤ n sRole.d` of `u`: merge two qualifying
groups, or identify one witness with the parent (the only option for `≤ 1`). -/
def mergeWithParent (c : CoreTBox p) (sctx : CoupledSearchCtx) (search : SearchFn) (s : SatState)
    (u pSrc sRole d : Nat) (deferChains : Bool) (repairFuel rem0 : Nat) :
    SatStepRes × Nat := Id.run do
  let mut rem := rem0
  if let some sSplit := splitMultiEdge? sctx s u sRole d then return (.tail sSplit repairFuel, rem)
  let edges := s.out[u]!
  let qualGroups := qualifyingGroups sctx s u sRole d
  let mut allClashed := true
  if qualGroups.size ≥ 2 then
    for aIdx in [0:qualGroups.size] do
      let (g1, t1) := qualGroups.getD aIdx (0, .localNode 0)
      for bIdx in [aIdx+1:qualGroups.size] do
        let (g2, t2) := qualGroups.getD bIdx (0, .localNode 0)
        let brkLvl := mergesBreakMinLevel c sctx (s.labels.getD · {}) s.hasNom s.labelList[u]! edges sRole d g1 g2 (t1 == t2)
        if brkLvl ≥ 2 then continue
        if brkLvl == 1 && repairFuel == 0 then allClashed := false; continue
        let nextRepair := if brkLvl == 0 then repairFuel else repairFuel - 1
        if rem == 0 then return (.incomplete, 0)
        if let some sMerged := s.mergeEdgeGroups c sctx u g1 g2 then
          match tryAlt search sctx false rem sMerged nextRepair with
          | .stop r => return r
          | .failed rem' clashed => rem := rem'; allClashed := allClashed && clashed
  for (g1, t1) in qualGroups do
    if rem == 0 then return (.incomplete, 0)
    let target? : Option (Nat × SatState) := match t1 with
      | .localNode u1 => some (u1, s)
      | .satNode v => s.materializeSatTarget c sctx u g1 v
    match target? with
    | none => allClashed := false
    | some (u1, s1) =>
      if s1.clashed then pure ()
      else if u1 != pSrc then
        let sM0 := s1.mergeLocalNodes c sctx pSrc u1
        if !sM0.clashed then
          let sM := (sM0.turnGroupToParent c sctx u pSrc g1).propagate c sctx (!deferChains)
          if !sM.clashed then
            match tryAlt search sctx false rem sM repairFuel with
            | .stop r => return r
            | .failed rem' clashed => rem := rem'; allClashed := allClashed && clashed
      else if !s1.hasNom.getD u false && !s1.hasNom.getD pSrc false then
        let sM := (s1.turnGroupToParent c sctx u pSrc g1).propagate c sctx (!deferChains)
        if !sM.clashed then
          match tryAlt search sctx false rem sM repairFuel with
          | .stop r => return r
          | .failed rem' clashed => rem := rem'; allClashed := allClashed && clashed
  return (if allClashed then .clashed else .incomplete, rem)

/-- Decide the qualifiers of the at-mosts on the local nodes `lo ≤ u < hi` and merge neighbours where
one overflows. -/
def enforceAtMosts (c : CoreTBox p) (sctx : CoupledSearchCtx) (search : SearchFn) (deferChains : Bool)
    (lo hi : Nat) (s0 : SatState) (repairFuel rem : Nat) : Phase := Id.run do
  let mut s := s0
  let t := c.table
  let mut pos5 := max lo (s.loOf 2)
  for _ in [pos5:hi] do
    let u := s.nextDirty 2 pos5 (min hi (s.hiOf 2))
    if u ≥ min hi (s.hiOf 2) then break
    pos5 := u + 1
    if (s.mergedInto.getD u none).isSome || (s.nodeDirty.getD u 31 &&& 4) == 0 then continue
    let loops := s.loops[u]!
    let edges := s.out[u]!
    for j in s.oblList[u]! do
      if let .max cnt sRole d := t.nodes.getD j .top then
        -- Decide the qualifier on `u` itself (self-loop), then on every neighbour.
        let branchOn := fun (sIn : SatState) (w : Nat) => match sctx.dualOf.getD d none with
          | some nd => tryBoth search sctx rem repairFuel (sIn.addLabel c sctx w nd)
              (fun _ => sIn.addLabel c sctx w d)
          | none => (.incomplete, rem)
        if loops.contains sRole && !labelDecides sctx s.labels[u]! d then
          return .done (branchOn s u)
        for e in edges do
          if (sctx.ix.superRoles.getD e.role #[]).contains sRole &&
              !labelDecides sctx (s.targetInfo sctx e.target).1 d then
            match e.target with
            | .localNode u' => return .done (branchOn s u')
            | .satNode v =>
              -- Copy the saturation node into a local one, where the qualifier can be decided.
              match s.materializeSatTarget c sctx u e.group v with
              | some (uNew, sMat) => return .done (branchOn sMat uNew)
              | none => return .done (.incomplete, rem)
        -- Critical-ABox nominal reverse edge (`certNominals`): if nominal `u` has
        -- `.max cnt sRole _` and an incoming edge `(rIn, pSrc)` from nominal `pSrc` with
        -- `inv(rIn) ⊑ sRole`, `certNominals` requires an explicit outgoing `sRole`-edge to `pSrc`.
        if !sctx.critNomRoot.isEmpty && s.hasNom.getD u false && cnt ≥ 1 then
          for (rIn, pSrc) in s.inn[u]! do
            let invRIn := sctx.ix.inverse.getD rIn rIn
            if pSrc != u && s.hasNom.getD pSrc false &&
                (sctx.ix.superRoles.getD invRIn #[]).contains sRole &&
                !edges.any (fun e => (sctx.ix.superRoles.getD e.role #[]).contains sRole &&
                  e.target == .localNode pSrc) then
              let existingGrp? := edges.findSome? fun e =>
                if e.target == .localNode pSrc then some e.group else none
              let sRev := (s.addEdge c sctx u invRIn (s.rep.getD pSrc 0) 1 (.localNode pSrc) existingGrp?).propagate c sctx
              if sRev.clashed then return .done (.clashed, rem)
              return .done (.tail sRev repairFuel, rem)
        let mc := s.mergeCandidates sctx.ix sctx.st u sRole d
        if mc > cnt then
          return .done (mergeOverflow c sctx search s u sRole d repairFuel rem)
        -- A full at-most (`maxTightParent`): a parent may count as one neighbour too many.
        if mc == cnt then
          let invS := sctx.ix.inverse.getD sRole sRole
          for (rIn, pSrc) in s.inn[u]! do
            -- A parent already reached by a qualifying out-edge is the same neighbour, counted
            -- once; so is a successor sharing a positive nominal with the parent.
            let pNoms := (s.labelList[pSrc]!).filter fun j => match c.concept j with
              | .nom _ true => true
              | _ => false
            let parentIsSucc := s.hasNom.getD pSrc false && edges.any fun e =>
              (sctx.ix.superRoles.getD e.role #[]).contains sRole &&
              match e.target with
              | .localNode x => x == pSrc || pNoms.any (s.labels[x]!).contains
              | .satNode _ => false
            if !parentIsSucc && (sctx.ix.superRoles.getD rIn #[]).contains invS then
              let pLab := s.labels[pSrc]!
              if pLab.contains d then
                if cnt == 0 then return .done (.clashed, rem)
                return .done (mergeWithParent c sctx search s u pSrc sRole d deferChains repairFuel rem)
              match sctx.dualOf.getD d none with
              | some nd =>
                if !pLab.contains nd then
                  return .done (.tail (s.addLabel c sctx pSrc nd) repairFuel, rem)
              | none => return .done (.incomplete, rem)
    if u < s.nodeDirty.size then
      s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 27) }
  return .next s rem

end Sabrina.OWL2.SatGraph.Coupled
