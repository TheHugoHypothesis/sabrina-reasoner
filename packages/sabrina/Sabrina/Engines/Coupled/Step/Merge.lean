import Sabrina.Engines.Coupled.SatState

/-! Merging local nodes and edge groups, and the order in which existentials are tried. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Merge local node `u2` into `u1` inside `SatState` (redirecting edges/groups). -/
def SatState.mergeLocalNodes (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
    (u1Raw u2Raw : Nat) : SatState := Id.run do
  let r1 := s.findRoot u1Raw
  let r2 := s.findRoot u2Raw
  if s.clashed || r1 == r2 || r1 ≥ s.rep.size || r2 ≥ s.rep.size then return s
  -- Always keep the smaller index so root 0 is never absorbed.
  let (keep, drop) := if r1 < r2 then (r1, r2) else (r2, r1)
  let mut st := s
  let dropLabels := st.labelList[drop]!
  let dropLoops := st.loops[drop]!
  let dropOut := st.out[drop]!
  -- Retire `drop` before re-adding edges so `inn`, `nomNodes`, and `searchSatAux` never
  -- see the absorbed node again.
  let mut nomNodes' := st.nomNodes
  for jn in st.nodeNoms.getD drop #[] do
    nomNodes' := nomNodes'.alter jn fun o => some ((o.getD #[]).filter (· != drop))
  let mi := if drop < st.mergedInto.size then st.mergedInto.set! drop (some keep) else st.mergedInto
  let nd := (Array.range st.rep.size).map fun u =>
    if u == drop || (mi.getD u none).isSome then (0 : UInt8) else 31
  st := { st with
    mergedInto := mi
    out := st.out.set! drop #[]
    inn := st.inn.set! drop {}
    loops := st.loops.set! drop {}
    loopsList := st.loopsList.set! drop #[]
    hasNom := st.hasNom.set! drop false
    nomNodes := nomNodes'
    nodeNoms := st.nodeNoms.set! drop #[]
    nodeDirty := DirtyArray.ofArray nd
    dirtyB := #[]
    chainDirty := true
    chainFullRebuild := true
    chainExistDirty := true }
  -- Copy labels and loops from `drop` into `keep`
  for j in dropLabels do
    st := st.addLabel c sctx keep j
    if st.clashed then return st
  for ρ in dropLoops do
    st := st.addLoop sctx keep ρ
    if st.clashed then return st
  -- Drop redirected edges pointing to `.localNode drop` and rebuild `inn` from live nodes only.
  let mut keptOut : Array (Array LocalEdge) := Array.mkEmpty st.rep.size
  let mut redir : Array (Nat × LocalEdge) := #[]
  let mut newInn : Array (Array (Nat × Nat)) := Array.replicate st.rep.size #[]
  for u in [0:st.rep.size] do
    if (st.mergedInto.getD u none).isSome then
      keptOut := keptOut.push #[]
    else
      let mut kept : Array LocalEdge := #[]
      for e in st.out[u]! do
        match e.target with
        | .localNode x =>
          let xr := st.findRoot x
          if x == drop || xr == drop || (x != xr && xr == keep) then
            redir := redir.push (u, e)
          else
            kept := kept.push e
            if xr < newInn.size then
              newInn := newInn.modify xr (·.push (e.role, u))
        | .satNode _ => kept := kept.push e
      keptOut := keptOut.push kept
  st := { st with out := ChunkArray.ofArray keptOut, inn := ChunkArray.ofArray (newInn.map .ofArray), chainDirty := true, chainFullRebuild := true, chainExistDirty := true }
  -- Re-add outgoing edges of `drop` onto `keep`, reusing an existing group to the same target.
  for e in dropOut do
    let tgt' := match e.target with
      | .localNode x => .localNode (st.findRoot x)
      | .satNode v => .satNode v
    let existingGrp? := (st.out[keep]!).findSome? fun e' =>
      if e'.target == tgt' then some e'.group else none
    st := st.addEdge c sctx keep e.role e.filler e.count tgt' existingGrp?
    if st.clashed then return st
  -- Re-add redirected edges pointing into `keep` via `addEdge` so universals & `tboxExist` propagate.
  for (u, e) in redir do
    let existingGrp? := (st.out[u]!).findSome? fun e' =>
      if e'.target == .localNode keep then some e'.group else none
    st := st.addEdge c sctx u e.role e.filler e.count (.localNode keep) (existingGrp?.orElse fun _ => some e.group)
    if st.clashed then return st
  return st

/-- Merge two distinct edge groups `g1`, `g2` at node `u` (unifying their targets and groups). -/
def SatState.mergeEdgeGroups (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
    (u g1 g2 : Nat) : Option SatState := Id.run do
  let edgesU := s.out[u]!
  let mut tgt1? : Option LocalTarget := none
  let mut tgt2? : Option LocalTarget := none
  for e in edgesU do
    if e.group == g1 then tgt1? := some e.target
    if e.group == g2 then tgt2? := some e.target
  let (some t1, some t2) := (tgt1?, tgt2?) | return none
  let mut st := s
  let addSatNecessary := fun (st : SatState) (uTgt grpV v : Nat) => Id.run do
    let mut st := st
    if v < sctx.origNodeCount then
      for j in sctx.st.labelList.getD v #[] do
        st := st.addLabel c sctx uTgt j
        if st.clashed then return st
    else
      st := st.addLabel c sctx uTgt (sctx.st.rep.getD v 0)
      if st.clashed then return st
      for e in edgesU do
        if e.group == grpV then
          st := st.addLabel c sctx uTgt e.filler
          if st.clashed then return st
    return st
  let satCanAbsorbGroup := fun (st : SatState) (grpFrom : Nat) (vKeep : Nat) => Id.run do
    let vLab := sctx.st.labels.getD vKeep {}
    let mut allBack : Array Nat := #[]
    for e in st.out[u]! do
      if e.group == grpFrom then
        if !vLab.contains e.filler then return none
        match checkSatGraft c sctx st u e.role e.filler e.count vKeep with
        | none => return none
        | some bn =>
          for g' in bn do allBack := allBack.push g'
    return some allBack
  let mut absorbBack : Array Nat := #[]
  let unifiedTarget : LocalTarget ← match t1, t2 with
    | .localNode u1, .localNode u2 =>
      let r1 := st.findRoot u1
      let r2 := st.findRoot u2
      if r1 == r2 then pure (.localNode r1)
      else
        st := st.mergeLocalNodes c sctx r1 r2
        if st.clashed then return none
        pure (.localNode (st.findRoot r1))
    | .localNode u1, .satNode v =>
      st := addSatNecessary st u1 g2 v
      if st.clashed then return none
      pure (.localNode u1)
    | .satNode v, .localNode u2 =>
      st := addSatNecessary st u2 g1 v
      if st.clashed then return none
      pure (.localNode u2)
    | .satNode v1, .satNode v2 =>
      if v1 == v2 then pure (.satNode v1)
      else
        match satCanAbsorbGroup st g1 v2 with
        | some bn =>
          absorbBack := bn
          pure (.satNode v2)
        | none =>
          match satCanAbsorbGroup st g2 v1 with
          | some bn =>
            absorbBack := bn
            pure (.satNode v1)
          | none =>
            let (uNew, st1) := st.allocNode c sctx (sctx.st.rep.getD v1 0)
            st := addSatNecessary st1 uNew g1 v1
            if st.clashed then return none
            st := addSatNecessary st uNew g2 v2
            if st.clashed then return none
            pure (.localNode uNew)
  let u := st.findRoot u
  for g' in absorbBack do
    st := st.addLabel c sctx u g'
    if st.clashed then return none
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
  let ndG0 := if u < st.nodeDirty.size then st.nodeDirty.set! u 31 else st.nodeDirty
  let ndG1 := match unifiedTarget with
    | .localNode uT => if uT < ndG0.size then ndG0.set! uT 31 else ndG0
    | .satNode _ => ndG0
  let dbG := match unifiedTarget with
    | .localNode uT => markDirty (markDirty st.dirtyB u 31) uT 31
    | .satNode _ => markDirty st.dirtyB u 31
  st := { st with out := st.out.set! u newEdgesU, chainDirty := true, chainFullRebuild := true, chainExistDirty := true, nodeDirty := ndG1,
                  dirtyB := dbG }
  -- Rebuild `inn` for affected targets
  let mut newInn : Array (Array (Nat × Nat)) := Array.replicate st.rep.size #[]
  for x in [0:st.rep.size] do
    for e in st.out[x]! do
      if let .localNode tgtU := e.target then
        if tgtU < newInn.size then
          newInn := newInn.modify tgtU (·.push (e.role, x))
  st := { st with inn := ChunkArray.ofArray (newInn.map .ofArray) }
  -- Propagate `u`'s `.all` and `inv(e.role)` `existByRole` onto `unifiedTarget` if local
  if let .localNode uTgt := unifiedTarget then
    let t := c.table
    let uLab := st.labels[u]!
    for e in newEdgesU do
      if e.group == gMin then
        let sup := sctx.ix.superRoles.getD e.role #[]
        for j in st.labelList[u]! do
          if let .all ρ' g' := t.nodes.getD j .top then
            if sup.contains ρ' then
              st := st.addLabel c sctx uTgt g'
              if st.clashed then return none
        let invE := sctx.ix.inverse.getD e.role e.role
        for r in sctx.ix.superRoles.getD invE #[] do
          if !sctx.ctx.affSet.contains r then
            for (f, k) in sctx.ctx.existByRole.getD r #[] do
              if uLab.contains f then
                st := st.addLabel c sctx uTgt k
                if st.clashed then return none
  -- The other direction: `u` gains `∃r.f` for fillers the unified target already carries, and
  -- the target's backward universals. Its labels were propagated before these edges existed.
  let tgtLL := match unifiedTarget with
    | .localNode w => st.labelList.getD w #[]
    | .satNode v => sctx.st.labelList.getD v #[]
  let t := c.table
  for e in newEdgesU do
    if e.group != gMin then continue
    let sup := sctx.ix.superRoles.getD e.role #[]
    let invSups := sctx.ix.superRoles.getD (sctx.ix.inverse.getD e.role e.role) #[]
    for f in tgtLL do
      if sctx.hasExistFiller.getD f false then
        for r in sup do
          for k in sctx.existByRoleFiller.getD (r, f) #[] do
            st := st.addLabel c sctx u k
            if st.clashed then return none
      if let .localNode _ := unifiedTarget then
        if let .all ρ' g' := t.nodes.getD f .top then
          if invSups.contains ρ' then
            st := st.addLabel c sctx u g'
            if st.clashed then return none
  return some st



/-- Classify whether merging edge groups `g1` and `g2` under `.max _ sRole d` breaks a `.min cnt ρ f`
    (`cnt ≥ 2`) in `labelListU`:
    - `0`: does not break any `.min` (safe to merge immediately)
    - `1`: breaks a `.min` whose filler does not force `(sRole, d)` (last-resort repair merge only)
    - `2`: breaks a `.min` irreparably (`sameTarget` or `(ρ, f)` forces `(sRole, d)`) — must skip. -/
def mergesBreakMinLevel (c : CoreTBox p) (sctx : CoupledSearchCtx)
    (locLabels : Nat → Std.HashSet Nat) (locHasNom : Array Bool)
    (labelListU : Array Nat) (edgesU : Array LocalEdge)
    (sRole d g1 g2 : Nat) (sameTarget : Bool) : Nat := Id.run do
  let t := c.table
  let mut lvl := 0
  for j in labelListU do
    if let .min cnt ρ f := t.nodes.getD j .top then
      if cnt ≥ 2 then
        let mut c1 := 0
        let mut c2 := 0
        let mut seen : Std.HashSet Nat := {}
        let mut sumBefore := 0
        for e in edgesU do
          let (tLab, tNom) := match e.target with
            | .localNode u' => (locLabels u', locHasNom.getD u' false)
            | .satNode v => (sctx.st.labels.getD v {}, sctx.ctx.stHasNom.getD v false)
          if !tNom && (sctx.ix.superRoles.getD e.role #[]).contains ρ && tLab.contains f then
            if !seen.contains e.group then
              seen := seen.insert e.group
              sumBefore := sumBefore + e.count
              if e.group == g1 then c1 := e.count
              else if e.group == g2 then c2 := e.count
        if c1 > 0 && c2 > 0 && sumBefore - min c1 c2 < cnt then
          if sameTarget then return 2
          let fForcesD :=
            (sctx.ix.superRoles.getD ρ #[]).contains sRole &&
            (f == d || match sctx.origNodeOf[f]? with
              | some v0 => (sctx.st.labels.getD v0 {}).contains d
              | none => false)
          if fForcesD then return 2
          lvl := max lvl 1
  return lvl

/-- Order existential obligations specific-first: one whose filler is implied by the filler of
    another obligation on a sub-role goes after it. Under `=1 r.A`, `=3 r.B`, `=4 r.C` with
    `A, B ⊑ C`, the `A` and `B` witnesses then count towards `≥4 r.C` instead of four fresh `C`
    witnesses that the at-most would have to merge into them. -/
def specificFirst (c : CoreTBox p) (sctx : CoupledSearchCtx) (obl : Array Nat) : Array Nat :=
  let t := c.table
  let exist? (j : Nat) : Option (Nat × Nat) := match t.nodes.getD j .top with
    | .some ρ f => some (ρ, f)
    | .min n ρ f => if n == 0 then none else some (ρ, f)
    | _ => none
  let generic (j : Nat) : Bool := match exist? j with
    | none => false
    | some (ρ, f) => obl.any fun j' => j' != j && match exist? j' with
      | some (ρ', f') =>
        f' != f && (sctx.ix.superRoles.getD ρ' #[]).contains ρ &&
        match sctx.origNodeOf[f']? with
        | some v => (sctx.st.labels.getD v {}).contains f
        | none => false
      | none => false
  if obl.any generic then obl.filter (!generic ·) ++ obl.filter generic else obl

end Sabrina.OWL2.SatGraph.Coupled
