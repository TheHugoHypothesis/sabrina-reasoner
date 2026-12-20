import Sabrina.Engines.Coupled.SatState

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Merge local node `u2` into `u1` inside `SatState` (redirecting edges/groups). -/
private def SatState.mergeLocalNodes (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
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
    inn := st.inn.set! drop #[]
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
  st := { st with out := ChunkArray.ofArray keptOut, inn := ChunkArray.ofArray newInn, chainDirty := true, chainFullRebuild := true, chainExistDirty := true }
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
private def SatState.mergeEdgeGroups (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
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
  st := { st with inn := ChunkArray.ofArray newInn }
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

inductive SatSearchRes where
  | sat (g : LocalGraph)
  | clashed
  | incomplete
  deriving Inhabited

/-- Classify whether merging edge groups `g1` and `g2` under `.max _ sRole d` breaks a `.min cnt ρ f`
    (`cnt ≥ 2`) in `labelListU`:
    - `0`: does not break any `.min` (safe to merge immediately)
    - `1`: breaks a `.min` whose filler does not force `(sRole, d)` (last-resort repair merge only)
    - `2`: breaks a `.min` irreparably (`sameTarget` or `(ρ, f)` forces `(sRole, d)`) — must skip. -/
def mergesBreakMinLevel (c : CoreTBox p) (sctx : CoupledSearchCtx)
    (locLabels : Array (Std.HashSet Nat)) (locHasNom : Array Bool)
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
            | .localNode u' => (locLabels.getD u' {}, locHasNom.getD u' false)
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
private def specificFirst (c : CoreTBox p) (sctx : CoupledSearchCtx) (obl : Array Nat) : Array Nat :=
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

/-- A result of `searchSatStep`: a `SatSearchRes`, or `tail s fuel`, a tail call of `searchSatAux` on
`s`. The step returns it instead of recursing from inside its loops, so the loop frames holding the
previous `SatState` unwind first: deterministic steps then run in constant stack and memory instead
of keeping one state copy per step (`ore_ont_8480`: 3,572 nested frames, 3.2 MB each). -/
inductive SatStepRes where
  | sat (g : LocalGraph)
  | satCrit (s : SatState)
  | clashed
  | incomplete
  | tail (s : SatState) (fuel : Nat)
  deriving Inhabited

instance : Coe SatSearchRes SatStepRes where
  coe
    | .sat g => .sat g
    | .clashed => .clashed
    | .incomplete => .incomplete

/-- Result of a critical-ABox search: keeps the live `SatState` so a follow-up round can
    warm-start from it without converting through `LocalGraph` or restarting from `sDist`. -/
inductive SatRawRes where
  | sat (g : LocalGraph)
  | satCrit (s : SatState)
  | clashed
  | incomplete
  deriving Inhabited

instance : Coe SatRawRes SatStepRes where
  coe
    | .sat g => .sat g
    | .satCrit s => .satCrit s
    | .clashed => .clashed
    | .incomplete => .incomplete

inductive SatCritRes where
  | sat (s : SatState)
  | clashed
  | incomplete
  deriving Inhabited

mutual
/-- Internal loop returning the raw result so critical-ABox `.satCrit s` propagates out of
    every recursive branching call without converting through `LocalGraph`. -/
partial def searchSatAuxRaw (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache)
    (allowGraft : Bool) (budget : Nat) (s0 : SatState) (repairFuel : Nat) : SatRawRes × Nat :=
  match searchSatStep c sctx cache allowGraft budget s0 repairFuel with
  | (.tail s fuel, rem) => searchSatAuxRaw c sctx cache allowGraft rem s fuel
  | (.sat g, rem) => (.sat g, rem)
  | (.satCrit s, rem) => (.satCrit s, rem)
  | (.clashed, rem) => (.clashed, rem)
  | (.incomplete, rem) => (.incomplete, rem)

/-- Find the next unsatisfied obligation in `SatState` and branch/expand with a global step budget. -/
partial def searchSatAux (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache)
    (allowGraft : Bool) (budget : Nat) (s0 : SatState) (repairFuel : Nat) : SatSearchRes × Nat :=
  match searchSatAuxRaw c sctx cache allowGraft budget s0 repairFuel with
  | (.sat g, rem) => (.sat g, rem)
  | (.satCrit s, rem) => (.sat (dedupNomEdges c sctx s.toLocalGraph), rem)
  | (.clashed, rem) => (.clashed, rem)
  | (.incomplete, rem) => (.incomplete, rem)

/-- Variant of `searchSatAux` for `buildCritABoxModel` that returns the live `SatState`. -/
partial def searchSatAuxCrit (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache)
    (allowGraft : Bool) (budget : Nat) (s0 : SatState) (repairFuel : Nat) : SatCritRes × Nat :=
  match searchSatAuxRaw c sctx cache allowGraft budget s0 repairFuel with
  | (.satCrit s, rem) => (.sat s, rem)
  | (.sat _, rem) => (.incomplete, rem)
  | (.clashed, rem) => (.clashed, rem)
  | (.incomplete, rem) => (.incomplete, rem)

/-- One step of `searchSatAux`: a result, or a tail call to continue with. -/
partial def searchSatStep (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache)
    (allowGraft : Bool) (budget : Nat) (s0 : SatState) (repairFuel : Nat) :
    SatStepRes × Nat := Id.run do
  if budget == 0 then return (.incomplete, 0)
  let mut rem := budget - 1
  let deferChains := !sctx.critNomRoot.isEmpty
  let mut s := (s0.propagate c sctx (!deferChains)).capChainLogs.advanceDirty
  if s.clashed then return (.clashed, rem)
  let t := c.table
  let m := s.rep.size

  -- Priority 0.5: Forced unit `.max` `unsupTBox` propagation and contrapositive unit propagation
  -- for supported conjunctive TBox axioms (`A ⊓ B ⊑ C` with `¬C` and `A` present -> `¬B`).
  -- Indexed via `negRhsList[u]` so nodes without `¬rhs` labels do O(1) work.
  if !sctx.unsupByNegRhs.isEmpty || !sctx.unsupAllByNegFiller.isEmpty ||
     !sctx.tboxAllByNegFiller.isEmpty || !sctx.tboxConjByNegRhs.isEmpty then
    let mut p05Adds : Array (Nat × Nat) := #[]
    let mut pos1 := s.loOf 0
    for _ in [pos1:m] do
      let u := s.nextDirty 0 pos1 (min m (s.hiOf 0))
      if u ≥ min m (s.hiOf 0) then break
      pos1 := u + 1
      if (s.mergedInto.getD u none).isSome || (s.nodeDirty.getD u 31 &&& 1) == 0 then continue
      let nrs := s.negRhsList.getD u #[]
      if !nrs.isEmpty then
        let lab := s.labels[u]!
        for nr in nrs do
          for (lhs, rhs) in sctx.unsupByNegRhs.getD nr #[] do
            if !lab.contains rhs && !checkUnsupRefuted c sctx lab (t.nodes.size + 1) lhs then
              let duals := collectUnsupDuals c sctx (t.nodes.size + 1) lhs
              if duals.size == 0 then
                return (.clashed, rem)
              else if duals.size == 1 then
                p05Adds := p05Adds.push (u, duals[0]!)
          -- Role-absorbed supported TBox (`lhs ⊑ ∀ρ.g`) contrapositive when `u` carries `¬g`:
          for (lhs, ρ) in sctx.tboxAllByNegFiller.getD nr #[] do
            if let some nl := sctx.dualOf.getD lhs none then
              if (s.loops[u]!).contains ρ && !lab.contains nl then
                p05Adds := p05Adds.push (u, nl)
              for e in s.out[u]! do
                if let .localNode w := e.target then
                  if w < m && (s.mergedInto.getD w none).isNone &&
                      (sctx.ix.superRoles.getD (sctx.ix.inverse.getD e.role e.role) #[]).contains ρ &&
                      !(s.labels[w]!).contains nl then
                    p05Adds := p05Adds.push (w, nl)
              for (rIn, w) in s.inn[u]! do
                if w < m && (s.mergedInto.getD w none).isNone &&
                    (sctx.ix.superRoles.getD rIn #[]).contains ρ &&
                    !(s.labels[w]!).contains nl then
                  p05Adds := p05Adds.push (w, nl)
          -- Role-absorbed `unsupTBox` (`lhs ⊑ ∀ρ.g`) blocked at a neighbor `w` when `u` carries `¬g`:
          for (lhs, rhs, ρ) in sctx.unsupAllByNegFiller.getD nr #[] do
            let checkTarget := fun (w : Nat) => Id.run do
              if w ≥ m || (s.mergedInto.getD w none).isSome then return (none : Option (Option Nat))
              let labW := s.labels[w]!
              if !labW.contains rhs && !checkUnsupRefuted c sctx labW (t.nodes.size + 1) lhs then
                let duals := collectUnsupDuals c sctx (t.nodes.size + 1) lhs
                if duals.size == 0 then return some none
                else if duals.size == 1 then
                  if let .max .. := t.nodes.getD duals[0]! .top then
                    return some (some duals[0]!)
              return none
            if (s.loops[u]!).contains ρ then
              match checkTarget u with
              | some none => return (.clashed, rem)
              | some (some dk) => p05Adds := p05Adds.push (u, dk)
              | none => pure ()
            for e in s.out[u]! do
              if let .localNode w := e.target then
                if (sctx.ix.superRoles.getD (sctx.ix.inverse.getD e.role e.role) #[]).contains ρ then
                  match checkTarget w with
                  | some none => return (.clashed, rem)
                  | some (some dk) => p05Adds := p05Adds.push (w, dk)
                  | none => pure ()
            for (rIn, w) in s.inn[u]! do
              if (sctx.ix.superRoles.getD rIn #[]).contains ρ then
                match checkTarget w with
                | some none => return (.clashed, rem)
                | some (some dk) => p05Adds := p05Adds.push (w, dk)
                | none => pure ()
          for (rhs, lvs) in sctx.tboxConjByNegRhs.getD nr #[] do
            if !lab.contains rhs then
              let mut missCnt := 0
              let mut missK := 0
              for k in lvs do
                if !lab.contains k then
                  missCnt := missCnt + 1
                  missK := k
                  if missCnt ≥ 2 then break
              if missCnt == 0 then
                return (.clashed, rem)
              else if missCnt == 1 then
                if let some nk := sctx.dualOf.getD missK none then
                  if !lab.contains nk then
                    p05Adds := p05Adds.push (u, nk)
      if p05Adds.isEmpty && u < s.nodeDirty.size then
        s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 30) }
    if !p05Adds.isEmpty then
      for (w, k) in p05Adds do
        s := s.addLabel c sctx w k
        if s.clashed then return (.clashed, rem)
      return (.tail s repairFuel, rem)

  -- Node order (`sctx.nodeFirst`): every priority on one node before the next, newest node
  -- first, so a conflict under one individual backtracks over that individual's choices first
  -- instead of over every other individual's. Otherwise each priority over all nodes.
  let existBeforeDisj :=
    allowGraft && sctx.minShortfall && sctx.critNomRoot.isEmpty && sctx.ctx.auto?.isSome
  let fastCommit := existBeforeDisj && sctx.reuseMode > 0
  -- Tail-call fast path for `existBeforeDisj && !sctx.nodeFirst`: scan for an open existential
  -- OUTSIDE `for (lo, hi) in groups` so Strategy A/B/C/D-reuse/D-fresh tail-call `searchSatAux`
  -- with `RC(s) = 1` instead of retaining hundreds of `SatState` copies inside nested `forIn` frames.
  if existBeforeDisj && !sctx.nodeFirst then
    let mut needMax := false
    let mut pos2 := s.loOf 2
    for _ in [pos2:m] do
      let u := s.nextDirty 2 pos2 (min m (s.hiOf 2))
      if u ≥ min m (s.hiOf 2) then break
      pos2 := u + 1
      if (s.mergedInto.getD u none).isSome then continue
      let dirty := s.nodeDirty.getD u 31
      if (dirty &&& 4) != 0 then
        if (s.oblList[u]!).any (fun j => match t.nodes.getD j .top with | .max .. => true | _ => false) then
          needMax := true; break
        else
          s := { s with nodeDirty := s.nodeDirty.set! u (dirty &&& 27) }
    if !needMax then
      let mut foundExist? : Option (Nat × Nat × Nat × Bool) := none
      let mut pos3 := s.loOf 3
      for _ in [pos3:m] do
        let u := s.nextDirty 3 pos3 (min m (s.hiOf 3))
        if u ≥ min m (s.hiOf 3) then break
        pos3 := u + 1
        if foundExist?.isSome then break
        if (s.mergedInto.getD u none).isSome || (s.nodeDirty.getD u 31 &&& 8) == 0 then continue
        let lab := s.labels[u]!
        let loU := s.loops[u]!
        let edges := s.out[u]!
        let oblU := s.oblList[u]!
        let mut existCnt := 0
        let mut hasMultiMin := false
        for j in oblU do
          match t.nodes.getD j .top with
          | .some .. => existCnt := existCnt + 1
          | .min cnt _ _ =>
            if cnt == 1 then existCnt := existCnt + 1
            else if cnt ≥ 2 then hasMultiMin := true
          | _ => pure ()
        if hasMultiMin then
          needMax := true; break
        if existCnt == 0 then
          s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 23) }
          continue
        let orderedObl := if existCnt ≥ 2 && oblU.size ≤ 64 then specificFirst c sctx oblU else oblU
        for j in orderedObl do
          let rf? : Option (Nat × Nat × Bool) := match t.nodes.getD j .top with
            | .some ρ f => some (ρ, f, true)
            | .min 1 ρ f => some (ρ, f, false)
            | _ => none
          if let some (ρ, f, fromSome) := rf? then
            let sat := (!loU.isEmpty && loU.contains ρ && lab.contains f) ||
              edges.any (fun e => e.role == ρ && e.filler == f) ||
              edges.any fun e =>
                (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                (match e.target with
                 | .localNode u' => (s.labels[u']!).contains f
                 | .satNode v => (sctx.st.labels.getD v {}).contains f)
            let predSat := fromSome && u != 0 && !satHasPosNomArr c (s.labelList[u]!) && !(s.inn[u]!).isEmpty &&
              (s.inn[u]!).all fun (rIn, pSrc) =>
                (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ &&
                (s.labels[pSrc]!).contains f
            if !sat && !predSat then
              let sup := sctx.ix.superRoles.getD ρ #[]
              let hasRelMax := (s.labelList[u]!).any fun jj =>
                match t.nodes.getD jj .top with
                | .max _ sRole _ => sup.contains sRole
                | _ => false
              let isNomCase := s.hasNom.getD u false ||
                (match t.nodes.getD f .top with | .atom (.nom _ true) => true | _ => false)
              if hasRelMax || isNomCase then
                needMax := true
              else
                foundExist? := some (u, ρ, f, fromSome)
              break
        if foundExist?.isNone && !needMax then
          s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 23) }
      if !needMax then
        if let some (u, ρ, f, fromSome) := foundExist? then
          let sup := sctx.ix.superRoles.getD ρ #[]
          let lab := s.labels[u]!
          let edges := s.out[u]!
          if allowGraft then
            -- Strategy A
            if let some v := sctx.st.nodeOf[f]? then
              if sctx.reuseMode ≥ 2 || v < sctx.origNodeCount then
                if let some backNeed := checkSatGraft c sctx s u ρ f 1 v then
                  let mut s1 := s.addEdge c sctx u ρ f 1 (.satNode v)
                  for g' in backNeed do s1 := s1.addLabel c sctx u g'
                  let s1p := s1.propagate c sctx (!deferChains)
                  if !s1p.clashed then
                    return (.tail s1p repairFuel, rem)
            -- Strategy A-hub: Graft onto a stacked hub `.satNode` (full hub or safe slice)
            if sctx.reuseMode ≥ 2 && fromSome && !sctx.hubSatNodes.isEmpty then
              for vHub in sctx.hubSatNodes do
                let vHubLab := sctx.st.labels.getD vHub {}
                if vHubLab.contains f then
                  let cv := sctx.ctx.stCanonArr.getD vHub vHub
                  let hubChainSafe := match sctx.ctx.auto? with
                    | none => true
                    | some auto =>
                      !s.chainLabs.any fun (_, jj) =>
                        match t.nodes.getD jj .top with
                        | .all ρ' g' =>
                          if sctx.ctx.affSet.contains ρ' then
                            match (auto.step.getD (auto.init.getD ρ' 0) {})[ρ]? with
                            | some q' => !(sctx.ctx.visByPair.getD (ρ', g') {}).contains (cv, q')
                            | none => false
                          else false
                        | _ => false
                  if hubChainSafe then
                    if let some backNeed := checkSatGraft c sctx s u ρ f 1 vHub then
                      let mut s1 := s.addEdge c sctx u ρ f 1 (.satNode vHub)
                      for g' in backNeed do s1 := s1.addLabel c sctx u g'
                      let s1p := s1.propagate c sctx (!deferChains)
                      if !s1p.clashed then
                        return (.tail s1p repairFuel, rem)
            -- Strategy B
            let mut scopedTarget? : Option (Nat × Array Nat) := none
            for k in s.labelList[u]! do
              if scopedTarget?.isSome then break
              if let some vk := sctx.origNodeOf[k]? then
                for eSt in sctx.st.out.getD vk #[] do
                  if eSt.role == ρ && eSt.filler == f && (sctx.reuseMode ≥ 2 || eSt.target < sctx.origNodeCount) then
                    if let some backNeed := checkSatGraft c sctx s u ρ f 1 eSt.target then
                      scopedTarget? := some (eSt.target, backNeed); break
            if let some (vSc, backNeed) := scopedTarget? then
              let mut s1 := s.addEdge c sctx u ρ f 1 (.satNode vSc)
              for g' in backNeed do s1 := s1.addLabel c sctx u g'
              let s1p := s1.propagate c sctx (!deferChains)
              if !s1p.clashed then
                return (.tail s1p repairFuel, rem)
            -- Strategy C
            if sctx.reuseMode ≥ 2 then
              if let some v := sctx.origNodeOf[f]? then
                if let some subG := cache.byNode[v]? then
                  if let some sInlined := tryInlineSubGraph c sctx s u ρ f 1 subG then
                    return (.tail sInlined repairFuel, rem)
          -- Strategy D: Build seed set and check local reuse
          let invR := sctx.ix.inverse.getD ρ ρ
          let invSups := sctx.ix.superRoles.getD invR #[]
          let mut seedSet : Std.HashSet Nat := ({} : Std.HashSet Nat).insert f
          let uLLD := s.labelList[u]!
          for jj in uLLD do
            if let .all ρ' g' := t.nodes.getD jj .top then
              if sup.contains ρ' then seedSet := seedSet.insert g'
          for r in invSups do
            if !sctx.ctx.affSet.contains r then
              let exR := sctx.ctx.existByRole.getD r #[]
              if !exR.isEmpty then
                if uLLD.size < exR.size then
                  for ff in uLLD do
                    if sctx.hasExistFiller.getD ff false then
                      for kk in sctx.existByRoleFiller.getD (r, ff) #[] do
                        seedSet := seedSet.insert kk
                else
                  for (ff, kk) in exR do
                    if lab.contains ff then seedSet := seedSet.insert kk
          let seedArr := seedSet.toArray.qsort (· < ·)
          let injectedChains : Array (Nat × Nat) :=
            if sctx.reuseMode ≥ 2 then #[]
            else match sctx.ctx.auto? with
            | none => #[]
            | some auto => Id.run do
              let mut out : Array (Nat × Nat) := #[]
              for (q, pids) in s.chainStatesAtU.getD u #[] do
                if let some q' := (auto.step.getD q {})[ρ]? then
                  for pid in pids do
                    let (_, g') := s.chainPairs[pid]!
                    let isNegOrAll := match t.nodes.getD g' .top with
                      | .lit _ false | .all .. => true
                      | _ => false
                    if isNegOrAll then out := out.push (pid, q')
              return out
          let chainSubOk := fun (uCand : Nat) =>
            if injectedChains.isEmpty then true
            else
              let stride := max 1 (match sctx.ctx.auto? with | some a => a.numStates | none => 1)
              injectedChains.all fun (pid, q') =>
                (s.chainPairVis.getD pid {}).contains (uCand * stride + q')
          let reuseCands : Array (Nat × Bool) := Id.run do
            let mut exactCands : Array (Nat × Bool) := #[]
            let mut subRepCands : Array (Nat × Bool) := #[]
            let mut subAnyCands : Array (Nat × Bool) := #[]
            let mut compatRepCands : Array (Nat × Bool) := #[]
            if let some uOldRaw := s.seedToNode[seedArr]? then
              let uR := s.findRoot uOldRaw
              if uR != u && uR < m && (s.mergedInto.getD uR none).isNone && chainSubOk uR then
                exactCands := exactCands.push (uR, false)
            for off in [0:m] do
              let uCand := m - 1 - off
              if (s.mergedInto.getD uCand none).isNone && !exactCands.any (·.1 == uCand) then
                if uCand == u then
                  if sctx.reuseMode ≥ 2 && fromSome && !edgeHasCharClash sctx ρ false && lab.contains f &&
                      seedArr.all lab.contains && chainSubOk u &&
                      !edges.any (fun e => e.role == ρ && e.target == .localNode u) then
                    subRepCands := subRepCands.push (u, false)
                else
                  let labC := s.labels[uCand]!
                  if labC.contains f then
                    if seedArr.all labC.contains && chainSubOk uCand then
                      if s.rep[uCand]! == f then
                        if subRepCands.size < 4 then subRepCands := subRepCands.push (uCand, false)
                      else if sctx.reuseMode ≥ 2 then
                        if subAnyCands.size < 4 then subAnyCands := subAnyCands.push (uCand, false)
                  if sctx.reuseMode ≥ 1 && s.rep[uCand]! == f && compatRepCands.size < 4 &&
                      !subRepCands.any (·.1 == uCand) && chainSubOk uCand &&
                      seedArr.all (s.canAddLabel c sctx uCand) then
                    compatRepCands := compatRepCands.push (uCand, true)
            return exactCands ++ subRepCands ++ subAnyCands ++ compatRepCands
          let mut reuseNext? : Option SatState := none
          for (uOld, _) in reuseCands do
            if uOld < m && (s.mergedInto.getD uOld none).isNone &&
                !s.hasNom.getD uOld false &&
                s.reuseKeepsPredWitness c sctx u ρ uOld then
              let mut sR0 := s
              for k in seedArr do
                if !(sR0.labels[uOld]!).contains k then
                  sR0 := sR0.addLabel c sctx uOld k
              let sReuse := (sR0.addEdge c sctx u ρ f 1 (.localNode uOld)).propagate c sctx (!deferChains)
              if !sReuse.clashed then
                reuseNext? := some sReuse; break
          if let some sNext := reuseNext? then
            return (.tail sNext repairFuel, rem)
          -- Allocate fresh local witness node `uNew` linearly (`RC(s) = 1`) and tail-call!
          if m ≥ sctx.maxLocalNodes then return (.incomplete, rem)
          let (uNew, s1) := s.allocNode c sctx f
          let mut s2 := { s1 with seedToNode := s1.seedToNode.insert seedArr uNew }
          for k in seedArr do
            s2 := s2.addLabel c sctx uNew k
          return (.tail (s2.addEdge c sctx u ρ f 1 (.localNode uNew)) repairFuel, rem)
  -- In node order each group is one node, newest first. A node without a dirty bit does nothing in
  -- any priority, so only dirty nodes are visited, found live (`prevDirtyAny`).
  let mut gHi := m
  for _ in [0:(if sctx.nodeFirst then m else 1)] do
    let lo := if sctx.nodeFirst then s.prevDirtyAny gHi else 0
    if sctx.nodeFirst && lo ≥ gHi then break
    let hi := if sctx.nodeFirst then lo + 1 else m
    gHi := lo
    -- Priority 1: Open disjunctions on any local node (deferred after Priority 3 on chain graphs
    -- without critical nominals so deterministic existentials + chain universals propagate first,
    -- avoiding premature disjunction guesses and chronological backtracking thrashing).
    if !existBeforeDisj then
      let mut pos4 := max lo (s.loOf 1)
      for _ in [pos4:hi] do
        let u := s.nextDirty 1 pos4 (min hi (s.hiOf 1))
        if u ≥ min hi (s.hiOf 1) then break
        pos4 := u + 1
        if (s.mergedInto.getD u none).isSome || (s.nodeDirty.getD u 31 &&& 2) == 0 then continue
        let lab := s.labels[u]!
        for j in s.oblList[u]! do
          if let .disj l r := t.nodes.getD j .top then
            if !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
              if deferChains && s.chainDirty then
                let prevQ := s.qProcessed
                let prevM := s.rep.size
                let sFlushed := s.propagate c sctx true
                if sFlushed.clashed then return (.clashed, rem)
                if sFlushed.qProcessed > prevQ || sFlushed.rep.size > prevM then
                  return (.tail sFlushed repairFuel, rem)
                s := sFlushed
              let lDupNom : Bool := match t.nodes.getD l .top with
                | .atom (.nom _ true) =>
                  (s.inn[u]!).any fun (rIn, pSrc) =>
                    pSrc < s.out.size && (s.out[pSrc]!).any fun e =>
                      e.role == rIn && e.target != .localNode u &&
                      (match e.target with
                       | .localNode u' => u' < s.labels.size && (s.labels[u']!).contains l
                       | .satNode v' => (sctx.st.labels.getD v' {}).contains l)
                | _ => false
              let isPosNom := fun (k : Nat) => match t.nodes.getD k .top with
                | .atom (.nom _ true) => true | _ => false
              let otherNom := fun (k : Nat) => (s.nodeNoms.getD u #[]).any fun j' =>
                j' != k && match sctx.st.nodeOf[j']? with
                  | some r' => !(sctx.st.labels.getD r' {}).contains k
                  | none => true
              let lMerges := isPosNom l && otherNom l
              let rMerges := isPosNom r && otherNom r
              let useAlt := !sctx.critNomRoot.isEmpty && !lDupNom && lMerges == rMerges
              let altFlip := if useAlt then s.disjParity.getD j false else false
              let prefRight :=
                if lDupNom then true
                else if lMerges != rMerges then lMerges
                else if useAlt then altFlip
                else match cache.disjPrefRight[j]? with
                | some b => b
                | none =>
                  let lGood := match sctx.st.nodeOf[l]? with
                    | some v => sctx.satActive.getD v false
                    | none => false
                  let rGood := match sctx.st.nodeOf[r]? with
                    | some v => sctx.satActive.getD v false
                    | none => false
                  !lGood && rGood
              let sNext := if useAlt then { s with disjParity := s.disjParity.insert j (!altFlip) } else s
              let (first, second) := if prefRight then (r, l) else (l, r)
              let (r1, rem1) := searchSatAuxRaw c sctx cache allowGraft rem (sNext.addLabel c sctx u first) repairFuel
              match r1 with
              | .sat g => return (.sat g, rem1)
              | .satCrit sc => return (.satCrit sc, rem1)
              | _ =>
                if rem1 == 0 then return (.incomplete, 0)
                let (r2, rem2) := searchSatAuxRaw c sctx cache allowGraft rem1 (sNext.addLabel c sctx u second) repairFuel
                match r2 with
                | .sat g => return (.sat g, rem2)
                | .satCrit sc => return (.satCrit sc, rem2)
                | .clashed =>
                  if let .clashed := r1 then return (.clashed, rem2) else return (r1, rem2)
                | .incomplete => return (.incomplete, rem2)
        if u < s.nodeDirty.size then
          s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 29) }

    -- Priority 2: `.max cnt sRole d` qualifier deciding (`d` vs `¬d`) and merging on local nodes
    let mut pos5 := max lo (s.loOf 2)
    for _ in [pos5:hi] do
      let u := s.nextDirty 2 pos5 (min hi (s.hiOf 2))
      if u ≥ min hi (s.hiOf 2) then break
      pos5 := u + 1
      if (s.mergedInto.getD u none).isSome || (s.nodeDirty.getD u 31 &&& 4) == 0 then continue
      let lab := s.labels[u]!
      let lo := s.loops[u]!
      let edges := s.out[u]!
      for j in s.oblList[u]! do
        if let .max cnt sRole d := t.nodes.getD j .top then
          -- 2a. Loop qualifier choice
          if lo.contains sRole then
            let dec := lab.contains d || match sctx.dualOf.getD d none with
              | some nd => lab.contains nd | none => false
            if !dec then
              if let some nd := sctx.dualOf.getD d none then
                let (r1, rem1) := searchSatAuxRaw c sctx cache allowGraft rem (s.addLabel c sctx u nd) repairFuel
                match r1 with
                | .sat g => return (.sat g, rem1)
                | .satCrit sc => return (.satCrit sc, rem1)
                | _ =>
                  if rem1 == 0 then return (.incomplete, 0)
                  let (r2, rem2) := searchSatAuxRaw c sctx cache allowGraft rem1 (s.addLabel c sctx u d) repairFuel
                  match r2 with
                  | .sat g => return (.sat g, rem2)
                  | .satCrit sc => return (.satCrit sc, rem2)
                  | .clashed =>
                    if let .clashed := r1 then return (.clashed, rem2) else return (r1, rem2)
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
                    let (r1, rem1) := searchSatAuxRaw c sctx cache allowGraft rem (s.addLabel c sctx u' nd) repairFuel
                    match r1 with
                    | .sat g => return (.sat g, rem1)
                    | .satCrit sc => return (.satCrit sc, rem1)
                    | _ =>
                      if rem1 == 0 then return (.incomplete, 0)
                      let (r2, rem2) := searchSatAuxRaw c sctx cache allowGraft rem1 (s.addLabel c sctx u' d) repairFuel
                      match r2 with
                      | .sat g => return (.sat g, rem2)
                      | .satCrit sc => return (.satCrit sc, rem2)
                      | .clashed =>
                        if let .clashed := r1 then return (.clashed, rem2) else return (r1, rem2)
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
                    let (r1, rem1) := searchSatAuxRaw c sctx cache allowGraft rem (sMat.addLabel c sctx uNew nd) repairFuel
                    match r1 with
                    | .sat g => return (.sat g, rem1)
                    | .satCrit sc => return (.satCrit sc, rem1)
                    | _ =>
                      if rem1 == 0 then return (.incomplete, 0)
                      let (r2, rem2) := searchSatAuxRaw c sctx cache allowGraft rem1 (sMat.addLabel c sctx uNew d) repairFuel
                      match r2 with
                      | .sat g => return (.sat g, rem2)
                      | .satCrit sc => return (.satCrit sc, rem2)
                      | .clashed =>
                        if let .clashed := r1 then return (.clashed, rem2) else return (r1, rem2)
                      | .incomplete => return (.incomplete, rem2)
                  | _, _ => return (.incomplete, rem)
          -- 2b.5. Critical-ABox nominal reverse edge (`certNominals`): if nominal `u` has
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
                if sRev.clashed then return (.clashed, rem)
                return (.tail sRev repairFuel, rem)
          -- 2c. Merge candidates overflow
          let mc := s.mergeCandidates sctx.ix sctx.st u sRole d
          if mc > cnt then
            -- If a qualifying edge has `count ≥ 2` and there are multiple qualifying groups (or `cnt ≥ 2`),
            -- split one unit off it into a fresh group so distinct-group `.min` witnesses can merge cleanly!
            let mut splitIdx? : Option Nat := none
            for idx in [0:edges.size] do
              let e := edges[idx]!
              if e.count ≥ 2 && (sctx.ix.superRoles.getD e.role #[]).contains sRole then
                let tLab := match e.target with
                  | .localNode u' => s.labels[u']!
                  | .satNode v => sctx.st.labels.getD v {}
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
              return (.tail sSplit repairFuel, rem)
            let mut qualGroups : Array (Nat × LocalTarget) := #[]
            let mut seenQG : Std.HashSet Nat := {}
            for e in edges do
              if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
                let tLab := match e.target with
                  | .localNode u' => s.labels[u']!
                  | .satNode v => sctx.st.labels.getD v {}
                if tLab.contains d && !seenQG.contains e.group then
                  seenQG := seenQG.insert e.group
                  qualGroups := qualGroups.push (e.group, e.target)
            if qualGroups.size ≤ 1 then
              return (.clashed, rem)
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
                let brkLvl := mergesBreakMinLevel c sctx s.labels s.hasNom s.labelList[u]! edges sRole d g1 g2 (t1 == t2)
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
                let (rM, remM) := searchSatAuxRaw c sctx cache allowGraft rem sMerged nextRepair
                rem := remM
                match rM with
                | .sat g => return (.sat g, rem)
                | .satCrit sc => return (.satCrit sc, rem)
                | .clashed => pure ()
                | .incomplete => allClashed := false
            return (if allClashed then .clashed else .incomplete, rem)
          -- 2d. `maxTightParent` on incoming edges to `u` when `mc == cnt`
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
                  if cnt == 0 then return (.clashed, rem)
                  -- If a qualifying edge has `count ≥ 2`, split one unit off into a fresh group
                  -- so it can merge with `pSrc` or another qualifying group.
                  let mut splitIdx2d? : Option Nat := none
                  for idx in [0:edges.size] do
                    let e := edges[idx]!
                    if e.count ≥ 2 && (sctx.ix.superRoles.getD e.role #[]).contains sRole then
                      let tLab := match e.target with
                        | .localNode u' => s.labels[u']!
                        | .satNode v => sctx.st.labels.getD v {}
                      if tLab.contains d then splitIdx2d? := some idx; break
                  if let some idx := splitIdx2d? then
                    let e := edges[idx]!
                    let grpNew := s.nextGroup.getD u 0
                    let edges' := (edges.set! idx { e with count := e.count - 1 }).push { e with count := 1, group := grpNew }
                    let sSplit : SatState := { s with
                      out := s.out.set! u edges'
                      nextGroup := s.nextGroup.set! u (grpNew + 1)
                      inn := match e.target with
                        | .localNode u' => s.inn.modify u' (·.push (e.role, u))
                        | .satNode _ => s.inn }
                    return (.tail sSplit repairFuel, rem)
                  -- Try merging two qualifying groups at `u` so `mc < cnt`
                  let mut qualGroups : Array (Nat × LocalTarget) := #[]
                  for e in edges do
                    if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
                      let tLab := match e.target with
                        | .localNode u' => s.labels[u']!
                        | .satNode v => sctx.st.labels.getD v {}
                      if tLab.contains d && !qualGroups.any (fun p => p.1 == e.group) then
                        qualGroups := qualGroups.push (e.group, e.target)
                  let mut allClashed := true
                  if qualGroups.size ≥ 2 then
                    for aIdx in [0:qualGroups.size] do
                      let (g1, t1) := qualGroups.getD aIdx (0, .localNode 0)
                      for bIdx in [aIdx+1:qualGroups.size] do
                        let (g2, t2) := qualGroups.getD bIdx (0, .localNode 0)
                        let brkLvl := mergesBreakMinLevel c sctx s.labels s.hasNom s.labelList[u]! edges sRole d g1 g2 (t1 == t2)
                        if brkLvl ≥ 2 then continue
                        if brkLvl == 1 && repairFuel == 0 then allClashed := false; continue
                        let nextRepair := if brkLvl == 0 then repairFuel else repairFuel - 1
                        if rem == 0 then return (.incomplete, 0)
                        if let some sMerged := s.mergeEdgeGroups c sctx u g1 g2 then
                          let (rM, remM) := searchSatAuxRaw c sctx cache allowGraft rem sMerged nextRepair
                          rem := remM
                          match rM with
                          | .sat g => return (.sat g, rem)
                          | .satCrit sc => return (.satCrit sc, rem)
                          | .clashed => pure ()
                          | .incomplete => allClashed := false
                  -- Also try identifying one qualifying outgoing witness with the parent `pSrc`
                  -- (the only option when `cnt == 1` and `qualGroups.size == 1`).
                  -- For non-nominal `(u, pSrc)`, drop group `g1` after copying `u1` into `pSrc`
                  -- so the outgoing edge does not become a second tree child copy of `pSrc` in
                  -- the unravelling (predecessor witnessing `PredSome` covers `u`'s `∃` via `pSrc`).
                  let dropGroupOnNonNom := fun (stIn : SatState) (gDrop : Nat) =>
                    if stIn.hasNom.getD u false || stIn.hasNom.getD pSrc false then stIn
                    else
                      let outU' := (stIn.out[u]!).filter fun e => e.group != gDrop
                      let innP' := (stIn.inn[pSrc]!).filter fun p => p.2 != u
                      let innP'' := outU'.foldl (init := innP') fun acc e =>
                        if e.target == .localNode pSrc then acc.push (e.role, u) else acc
                      let nd' := if u < stIn.nodeDirty.size then stIn.nodeDirty.set! u 31 else stIn.nodeDirty
                      { stIn with
                        out := stIn.out.set! u outU'
                        inn := stIn.inn.set! pSrc innP''
                        nodeDirty := nd'
                        dirtyB := markDirty stIn.dirtyB u 31 }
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
                          let sM := (dropGroupOnNonNom sM0 g1).propagate c sctx (!deferChains)
                          if !sM.clashed then
                            let (rM, remM) := searchSatAuxRaw c sctx cache allowGraft rem sM repairFuel
                            rem := remM
                            match rM with
                            | .sat g => return (.sat g, rem)
                            | .satCrit sc => return (.satCrit sc, rem)
                            | .clashed => pure ()
                            | .incomplete => allClashed := false
                      else if !s1.hasNom.getD u false && !s1.hasNom.getD pSrc false then
                        let sM := (dropGroupOnNonNom s1 g1).propagate c sctx (!deferChains)
                        if !sM.clashed then
                          let (rM, remM) := searchSatAuxRaw c sctx cache allowGraft rem sM repairFuel
                          rem := remM
                          match rM with
                          | .sat g => return (.sat g, rem)
                          | .satCrit sc => return (.satCrit sc, rem)
                          | .clashed => pure ()
                          | .incomplete => allClashed := false
                  return (if allClashed then .clashed else .incomplete, rem)
                match sctx.dualOf.getD d none with
                | some nd =>
                  if !pLab.contains nd then
                    return (.tail (s.addLabel c sctx pSrc nd) repairFuel, rem)
                | none => return (.incomplete, rem)
      if u < s.nodeDirty.size then
        s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 27) }

    -- Priority 3: Unwitnessed `.some ρ f` and `.min cnt ρ f` on local nodes
    -- Commit deterministically to the best strategy per existential (no 5-way branching blowup).
    let mut pos6 := max lo (s.loOf 3)
    for _ in [pos6:hi] do
      let u := s.nextDirty 3 pos6 (min hi (s.hiOf 3))
      if u ≥ min hi (s.hiOf 3) then break
      pos6 := u + 1
      if (s.mergedInto.getD u none).isSome || (s.nodeDirty.getD u 31 &&& 8) == 0 then continue
      let lab := s.labels[u]!
      let lo := s.loops[u]!
      let edges := s.out[u]!
      let oblU := s.oblList[u]!
      -- Fast skip `specificFirst`: only sort when `u` has ≥ 2 existentials and at least one is unwitnessed.
      let existCnt := oblU.foldl (init := 0) fun acc j =>
        match t.nodes.getD j .top with
        | .some .. => acc + 1
        | .min cnt _ _ => if cnt == 0 then acc else acc + 1
        | _ => acc
      if existCnt == 0 then
        if u < s.nodeDirty.size then s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 23) }
        continue
      let hasUnsat := oblU.any fun j => match t.nodes.getD j .top with
        | .some ρ f =>
          !(lo.contains ρ && lab.contains f) &&
          !(edges.any fun e =>
            (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
            (match e.target with
             | .localNode u' => (s.labels[u']!).contains f
             | .satNode v => (sctx.st.labels.getD v {}).contains f))
        | .min cnt ρ f =>
          cnt != 0 &&
          !(cnt == 1 && lo.contains ρ && lab.contains f) &&
          !(cnt == 1 && edges.any fun e =>
            (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
            (match e.target with
             | .localNode u' => (s.labels[u']!).contains f
             | .satNode v => (sctx.st.labels.getD v {}).contains f)) &&
          !(edges.any (fun e => e.role == ρ && e.filler == f && e.count ≥ cnt))
        | _ => false
      if !hasUnsat then
        if u < s.nodeDirty.size then s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 23) }
        continue
      let orderedObl := if existCnt ≥ 2 && oblU.size ≤ 64 then specificFirst c sctx oblU else oblU
      for j in orderedObl do
        let need? : Option (Nat × Nat × Nat) := match t.nodes.getD j .top with
          | .some ρ f =>
            let sat := (!lo.isEmpty && lo.contains ρ && lab.contains f) ||
              edges.any (fun e => e.role == ρ && e.filler == f) ||
              edges.any fun e =>
                (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                (match e.target with
                 | .localNode u' => (s.labels[u']!).contains f
                 | .satNode v => (sctx.st.labels.getD v {}).contains f)
            -- Predecessor witnessing (mirrors `checkLocalModel`): every local parent carries `f`
            -- via `ρ'⁻ ⊑ ρ`; never at the query root `0`.
            let predSat := u != 0 && !satHasPosNomArr c (s.labelList[u]!) && !(s.inn[u]!).isEmpty &&
              (s.inn[u]!).all fun (rIn, pSrc) =>
                (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ &&
                (s.labels[pSrc]!).contains f
            if sat || predSat then none else some (ρ, f, 1)
          | .min cnt ρ f =>
            if cnt == 0 ||
               (cnt == 1 && !lo.isEmpty && lo.contains ρ && lab.contains f) ||
               edges.any (fun e => e.role == ρ && e.filler == f && e.count ≥ cnt) then none
            else
              let nSat := sctx.st.rep.size
              let keyNom := fun (e : LocalEdge) => match e.target with
                | .localNode u' =>
                  ((s.labelList.getD u' #[]).foldl (init := (none : Option Nat)) fun best k =>
                    match t.nodes.getD k .top with
                    | .atom (.nom _ true) =>
                      match sctx.st.nodeOf[k]? with
                      | some r =>
                        if sctx.satActive.getD r false then
                          some (match best with | some b => min b r | none => r)
                        else best
                      | none => best
                    | _ => best).getD (nSat + u')
                | .satNode v' => sctx.ctx.stCanonArr.getD v' v'
              let haveNonNom := (collectMinWitnesses [] (fun e =>
                let (tLab, tNom) := match e.target with
                  | .localNode u' => (s.labels[u']!, s.hasNom.getD u' false)
                  | .satNode v => (sctx.st.labels.getD v {}, sctx.ctx.stHasNom.getD v false)
                !tNom && (sctx.ix.superRoles.getD e.role #[]).contains ρ && tLab.contains f)
                edges.toList).foldl (fun acc e => acc + e.count) 0
              let haveNom := (collectMinNomWitnesses [] keyNom (fun e =>
                let (tLab, tNom) := match e.target with
                  | .localNode u' => (s.labels[u']!, s.hasNom.getD u' false)
                  | .satNode v => (sctx.st.labels.getD v {}, sctx.ctx.stHasNom.getD v false)
                tNom && (sctx.ix.superRoles.getD e.role #[]).contains ρ && tLab.contains f)
                edges.toList).length
              let haveNomEdges := edges.filter fun e =>
                let (tLab, tNom) := match e.target with
                  | .localNode u' => (s.labels[u']!, s.hasNom.getD u' false)
                  | .satNode v => (sctx.st.labels.getD v {}, sctx.ctx.stHasNom.getD v false)
                tNom && e.role == ρ && e.filler == f && e.count == 1 && tLab.contains f
              let haveNomDistinct := (collectMinNomWitnesses [] keyNom (fun e =>
                let (tLab, tNom) := match e.target with
                  | .localNode u' => (s.labels[u']!, s.hasNom.getD u' false)
                  | .satNode v => (sctx.st.labels.getD v {}, sctx.ctx.stHasNom.getD v false)
                tNom && e.role == ρ && e.filler == f && e.count == 1 && tLab.contains f)
                edges.toList).length
              -- Predecessor witnessing (`PredMin`): under an at-most on a super-role of `ρ`, every
              -- local parent carrying `f` via `ρ'⁻ ⊑ ρ` counts as one of the `cnt` witnesses.
              let supR := sctx.ix.superRoles.getD ρ #[]
              let predPart := u != 0 && !satHasPosNomArr c (s.labelList[u]!) && !(s.inn[u]!).isEmpty &&
                ((s.labelList[u]!).any fun jj => match t.nodes.getD jj .top with
                  | .max _ sRole _ => supR.contains sRole
                  | _ => false) &&
                (s.inn[u]!).all fun (rIn, pSrc) =>
                  (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ &&
                  (s.labels[pSrc]!).contains f
              let predMinSat := predPart && (cnt ≤ 1 || edges.any fun e =>
                let (tLab, tNom) := match e.target with
                  | .localNode u' => (s.labels[u']!, satHasPosNomArr c (s.labelList.getD u' #[]))
                  | .satNode v => (sctx.st.labels.getD v {}, sctx.ctx.stHasNom.getD v false)
                !tNom && (sctx.ix.superRoles.getD e.role #[]).contains ρ && tLab.contains f &&
                  cnt ≤ e.count + 1)
              let sat := predMinSat ||
                (cnt == 1 && lo.contains ρ && lab.contains f) ||
                (cnt == 1 && edges.any fun e =>
                  (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                  (match e.target with
                   | .localNode u' => (s.labels[u']!).contains f
                   | .satNode v => (sctx.st.labels.getD v {}).contains f)) ||
                edges.any (fun e => e.role == ρ && e.filler == f && e.count ≥ cnt) ||
                (haveNonNom + haveNom ≥ cnt)
              if sat then none
              else if predPart then some (ρ, f, cnt - 1)
              else if cnt ≥ 2 && haveNomEdges.size > haveNomDistinct then some (ρ, f, 0)
              -- Witness only the shortfall (`sctx.minShortfall`); the fallback search witnesses
              -- the full count.
              else some (ρ, f, if sctx.minShortfall then cnt - (haveNonNom + haveNom) else cnt)
          | _ => none
        if let some (ρ, f, cnt) := need? then
          if cnt == 0 then
            return (.clashed, rem)
          let sup := sctx.ix.superRoles.getD ρ #[]
          -- Check whether `u` has a `.max cntM sRole d` affected by `ρ`, and whether `.satNode v`
          -- carries a non-entailed `d` (from a shared-model disjunction choice) that would falsely
          -- trigger `.max` overflow.
          let hasRelMax : Bool := (s.labelList[u]!).any fun jj =>
            match t.nodes.getD jj .top with
            | .max _ sRole _ => sup.contains sRole
            | _ => false
          let satGraftSafeForMax := fun (v : Nat) =>
            if !hasRelMax || v < sctx.origNodeCount then true
            else
              let vLab := sctx.st.labels.getD v {}
              let origLab := match sctx.origNodeOf[f]? with
                | some v0 => sctx.st.labels.getD v0 {}
                | none => {}
              (s.labelList[u]!).all fun jj =>
                match t.nodes.getD jj .top with
                | .max _ sRole d =>
                  if sup.contains sRole && vLab.contains d && !origLab.contains d then false
                  else true
                | _ => true
          -- Strategy P: predecessor witnessing for `.some ρ f` under an at-most on a super-role of
          -- `ρ` (e.g. a functional inverse): add `f` to every local parent instead of spawning a
          -- successor that would overflow the at-most together with the parent.
          let fromSome := match t.nodes.getD j .top with | .some .. => true | _ => false
          let fromExist := match t.nodes.getD j .top with | .some .. | .min .. => true | _ => false
          let inc := s.inn[u]!
          if fromSome && hasRelMax && u != 0 && !inc.isEmpty && !satHasPosNomArr c (s.labelList[u]!) &&
              inc.all (fun (rIn, _) =>
                (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ) &&
              !inc.all (fun (_, pSrc) => (s.labels[pSrc]!).contains f) then
            let mut sP := s
            for (_, pSrc) in inc do
              sP := sP.addLabel c sctx pSrc f
            let sPp := sP.propagate c sctx (!deferChains)
            if !sPp.clashed then
              let (rP, remP) := searchSatAuxRaw c sctx cache allowGraft rem sPp repairFuel
              rem := remP
              match rP with
              | .sat g => return (.sat g, rem)
              | .satCrit sc => return (.satCrit sc, rem)
              | .clashed | .incomplete => pure ()
              if rem == 0 then return (.incomplete, 0)
          -- Strategy F (forced): `u` carries `≤ 1 sRole.⊤` with `ρ ⊑ sRole` and already has a local
          -- `sRole`-successor `u'`. Any `ρ`-witness is `u'`, so `f` goes to `u'`; if that clashes,
          -- no witness exists on this branch.
          -- First: if `origCnt > m` for some `.max m sRole .top` with `ρ ⊑ sRole`, immediate clash!
          let origCnt := match t.nodes.getD j .top with
            | .some .. => 1
            | .min c' _ _ => c'
            | _ => 0
          let minMaxClash := origCnt ≥ 2 && (s.labelList[u]!).any fun jj =>
            match t.nodes.getD jj .top with
            | .max m sRole d =>
              origCnt > m && sup.contains sRole &&
                (match t.nodes.getD d .top with | .top => true | _ => false)
            | _ => false
          if minMaxClash then
            return (.clashed, rem)
          -- A saturation successor is first copied into a local node (`materializeSatTarget`).
          if fromExist && origCnt == 1 && cnt == 1 then
            let funcOn := fun (eRole : Nat) => (s.labelList[u]!).any fun jj =>
              match t.nodes.getD jj .top with
              | .max 1 sRole d =>
                sup.contains sRole && (sctx.ix.superRoles.getD eRole #[]).contains sRole &&
                  (match t.nodes.getD d .top with | .top => true | _ => false)
              | _ => false
            let forced? : Option LocalEdge := edges.find? fun e =>
              e.target != .localNode u && funcOn e.role
            if let some e := forced? then
              let target? : Option (Nat × SatState) := match e.target with
                | .localNode u' => some (u', s)
                | .satNode v => s.materializeSatTarget c sctx u e.group v
              match target? with
              | none => pure ()
              | some (u', s1) =>
                if s1.clashed then return (.clashed, rem)
                let hadF := (s1.labels[u']!).contains f
                let mut sF := s1.addLabel c sctx u' f
                if sF.clashed then return (.clashed, rem)
                let hasRoleInGrp := (sF.out[u]!).any fun e' =>
                  e'.group == e.group && (sctx.ix.superRoles.getD e'.role #[]).contains ρ
                let mut addedEdge := false
                if !hasRoleInGrp then
                  let mut charClash := false
                  for e' in sF.out[u]! do
                    if e'.group != e.group then continue
                    let s2 := sctx.ix.superRoles.getD e'.role #[]
                    for rA in sctx.ctx.asymIds do
                      if (sup.contains rA && s2.contains (sctx.ix.inverse.getD rA rA)) ||
                         (s2.contains rA && sup.contains (sctx.ix.inverse.getD rA rA)) then
                        charClash := true
                    for (a, b) in sctx.ctx.disjIds do
                      if (sup.contains a && s2.contains b) || (sup.contains b && s2.contains a) ||
                         (sup.contains (sctx.ix.inverse.getD a a) && s2.contains (sctx.ix.inverse.getD b b)) ||
                         (sup.contains (sctx.ix.inverse.getD b b) && s2.contains (sctx.ix.inverse.getD a a)) then
                        charClash := true
                  if charClash then return (.clashed, rem)
                  let prevSz := (sF.out[u]!).size
                  sF := sF.addEdge c sctx u ρ f 1 (.localNode u') (some e.group)
                  if sF.clashed then return (.clashed, rem)
                  addedEdge := (sF.out[u]!).size > prevSz
                if !hadF || addedEdge then
                  sF := sF.propagate c sctx (!deferChains)
                  if sF.clashed then return (.clashed, rem)
                  return (.tail sF repairFuel, rem)
            -- Strategy F-in (forced via incoming edge): on a nominal node `u` (which cannot use
            -- predecessor witnessing), if `(rIn, pSrc)` enters `u` with `inv(rIn) ⊑ sRole` under
            -- `≤ 1 sRole.⊤`, then `pSrc` is `u`'s unique `sRole`-neighbor.
            -- Push `f` to `pSrc` and add `u --ρ--> pSrc` (checking role characteristics).
            let forcedIn? : Option (Nat × Nat) :=
              if !s.hasNom.getD u false then none
              else (s.inn[u]!).find? fun (rIn, pSrc) =>
                pSrc != u && funcOn (sctx.ix.inverse.getD rIn rIn)
            if let some (_, pSrc) := forcedIn? then
              let hadF := (s.labels[pSrc]!).contains f
              let mut sF := s.addLabel c sctx pSrc f
              if sF.clashed then return (.clashed, rem)
              let hasRoleToP := (sF.out[u]!).any fun e' =>
                e'.target == .localNode pSrc && (sctx.ix.superRoles.getD e'.role #[]).contains ρ
              let mut addedEdge := false
              if !hasRoleToP then
                let existingGrp? := (sF.out[u]!).findSome? fun e' =>
                  if e'.target == .localNode pSrc then some e'.group else none
                let mut charClash := false
                let checkClash := fun (s2 : Array Nat) => Id.run do
                  for rA in sctx.ctx.asymIds do
                    if (sup.contains rA && s2.contains (sctx.ix.inverse.getD rA rA)) ||
                       (s2.contains rA && sup.contains (sctx.ix.inverse.getD rA rA)) then
                      return true
                  for (a, b) in sctx.ctx.disjIds do
                    if (sup.contains a && s2.contains b) || (sup.contains b && s2.contains a) ||
                       (sup.contains (sctx.ix.inverse.getD a a) && s2.contains (sctx.ix.inverse.getD b b)) ||
                       (sup.contains (sctx.ix.inverse.getD b b) && s2.contains (sctx.ix.inverse.getD a a)) then
                      return true
                  return false
                for (rIn', p') in sF.inn[u]! do
                  if p' == pSrc then
                    let s2 := sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn' rIn') #[]
                    if checkClash s2 then charClash := true
                for e' in sF.out[u]! do
                  if e'.target == .localNode pSrc then
                    let s2 := sctx.ix.superRoles.getD e'.role #[]
                    if checkClash s2 then charClash := true
                if charClash then return (.clashed, rem)
                let prevSz := (sF.out[u]!).size
                sF := sF.addEdge c sctx u ρ f 1 (.localNode pSrc) existingGrp?
                if sF.clashed then return (.clashed, rem)
                addedEdge := (sF.out[u]!).size > prevSz
              if !hadF || addedEdge then
                sF := sF.propagate c sctx (!deferChains)
                if sF.clashed then return (.clashed, rem)
                return (.tail sF repairFuel, rem)
          -- Strategy R: under an at-most on a super-role of `ρ`, let an existing local `ρ`-successor
          -- absorb `f` instead of spawning a new witness that would overflow the at-most.
          if fromExist && hasRelMax && cnt == 1 then
            for e in edges do
              if let .localNode u' := e.target then
                if u' != u && (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                    !(s.labels[u']!).contains f && !satHasPosNomArr c (s.labelList[u']!) then
                  let sR := (s.addLabel c sctx u' f).propagate c sctx (!deferChains)
                  if !sR.clashed then
                    if rem == 0 then return (.incomplete, 0)
                    let (rR, remR) := searchSatAuxRaw c sctx cache allowGraft rem sR repairFuel
                    rem := remR
                    if let .sat g := rR then return (.sat g, rem)
                    if let .satCrit sc := rR then return (.satCrit sc, rem)
          -- Strategy R-pool (high-fanout non-functional existentials without nominals):
          -- reuse a self-edge `u --ρ--> u` when `u` already carries `f`, or absorb `f` into an
          -- existing non-nominal local `ρ`-successor so a node with hundreds of `∃ ρ . f` obligations
          -- does not exhaust `maxLocalNodes`.
          if !existBeforeDisj && existCnt ≥ 16 && fromSome && cnt == 1 && !hasRelMax && !sctx.hasAnyNom &&
              !s.hasNom.getD u false && !edgeHasCharClash sctx ρ false then
            if lab.contains f && !edges.any (fun e => e.role == ρ && e.target == .localNode u) &&
                s.reuseKeepsPredWitness c sctx u ρ u then
              let sSelf := (s.addEdge c sctx u ρ (sctx.topId.getD f) 1 (.localNode u)).propagate c sctx (!deferChains)
              if !sSelf.clashed then
                if rem == 0 then return (.incomplete, 0)
                let (rS, remS) := searchSatAuxRaw c sctx cache allowGraft rem sSelf repairFuel
                rem := remS
                match rS with
                | .sat g => return (.sat g, rem)
                | .satCrit sc => return (.satCrit sc, rem)
                | .incomplete => return (.incomplete, rem)
                | .clashed => if rem == 0 then return (.incomplete, 0)
            for e in edges do
              if let .localNode u' := e.target then
                if u' != u && (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                    !(s.labels[u']!).contains f && !s.hasNom.getD u' false then
                  let sR := (s.addLabel c sctx u' f).propagate c sctx (!deferChains)
                  if !sR.clashed then
                    if rem == 0 then return (.incomplete, 0)
                    let (rR, remR) := searchSatAuxRaw c sctx cache allowGraft rem sR repairFuel
                    rem := remR
                    match rR with
                    | .sat g => return (.sat g, rem)
                    | .satCrit sc => return (.satCrit sc, rem)
                    | .incomplete => return (.incomplete, rem)
                    | .clashed => if rem == 0 then return (.incomplete, 0)
                    break
          -- Strategy N (critical-ABox search): a nominal filler whose saturation node is critical
          -- points to that nominal's local root.
          if cnt ≤ 1 && !sctx.critNomRoot.isEmpty then
            if let .atom (.nom _ true) := t.nodes.getD f .top then
              if let some r := sctx.st.nodeOf[f]? then
                if let some uRRaw := sctx.critNomRoot[r]? then
                  let uR := s.findRoot uRRaw
                  -- Skip when `u` already has this edge: `addEdge` would return `s` unchanged and the
                  -- search would re-enter the same state until the budget runs out.
                  if uR < m && !edges.any (fun e => e.role == ρ && e.target == .localNode uR) then
                    let existingGrp? := edges.findSome? fun e =>
                      if e.target == .localNode uR then some e.group else none
                    let sN := (s.addEdge c sctx u ρ f 1 (.localNode uR) existingGrp?).propagate c sctx (!deferChains)
                    if !sN.clashed then
                      return (.tail sN repairFuel, rem)
          if allowGraft then
            -- Strategy A: Canonical `.satNode v` graft via `st.nodeOf[f]`
            if let some v := sctx.st.nodeOf[f]? then
              if (sctx.reuseMode ≥ 2 || v < sctx.origNodeCount) && satGraftSafeForMax v then
                if let some backNeed := checkSatGraft c sctx s u ρ f cnt v then
                  let mut s1 := s.addEdge c sctx u ρ f cnt (.satNode v)
                  for g' in backNeed do
                    s1 := s1.addLabel c sctx u g'
                  let s1p := s1.propagate c sctx (!deferChains)
                  if !s1p.clashed then
                    return (.tail s1p repairFuel, rem)
            -- Strategy A-oneOf: If `f` (or a told disjunct of `f`) is an `ObjectOneOf` nominal
            -- disjunction, graft a `count := 1` edge directly onto an active `.satNode` of one of
            -- its nominal leaves not yet targeted by `u` on `ρ`, instead of allocating local nodes
            -- that would re-expand the nominal's ABox neighborhood.
            if cnt ≥ 2 && sctx.hasNomInDisj && !sctx.negObjByRole.isEmpty && sctx.critNomRoot.isEmpty && sctx.st.rep.size ≤ 2000 then
              let disjRoot? : Option Nat :=
                match t.nodes.getD f .top with
                | .disj .. => some f
                | _ => (sctx.tboxByLhs.getD f #[]).findSome? fun (rhs, _) =>
                    match t.nodes.getD rhs .top with
                    | .disj .. => some rhs
                    | _ => none
              if let some dRoot := disjRoot? then
                let nomCand? : Option (Nat × Array Nat) := Id.run do
                  let mut stk : Array Nat := #[dRoot]
                  let mut steps := 0
                  while !stk.isEmpty && steps < 256 do
                    steps := steps + 1
                    let cur := stk.back!
                    stk := stk.pop
                    match t.nodes.getD cur .top with
                    | .disj l r =>
                      stk := stk.push r
                      stk := stk.push l
                    | .atom (.nom _ true) =>
                      if let some v := sctx.st.nodeOf[cur]? then
                        if sctx.satActive.getD v false && satGraftSafeForMax v &&
                            !edges.any (fun e => e.target == .satNode v &&
                              (sctx.ix.superRoles.getD e.role #[]).contains ρ) then
                          let vLab := sctx.st.labels.getD v {}
                          if vLab.contains f then
                            if let some backNeed := checkSatGraft c sctx s u ρ f 1 v then
                              return some (v, backNeed)
                    | _ => pure ()
                  return none
                if let some (v, backNeed) := nomCand? then
                  let mut s1 := s.addEdge c sctx u ρ f 1 (.satNode v)
                  for g' in backNeed do
                    s1 := s1.addLabel c sctx u g'
                  let s1p := s1.propagate c sctx (!deferChains)
                  if !s1p.clashed then
                    return (.tail s1p repairFuel, rem)
            -- Strategy A-hub: Graft onto a stacked hub `.satNode` (full hub or safe slice)
            if sctx.reuseMode ≥ 2 && fromSome && cnt == 1 && !hasRelMax && !sctx.hubSatNodes.isEmpty then
              for vHub in sctx.hubSatNodes do
                let vHubLab := sctx.st.labels.getD vHub {}
                if vHubLab.contains f && satGraftSafeForMax vHub then
                  let cv := sctx.ctx.stCanonArr.getD vHub vHub
                  let hubChainSafe := match sctx.ctx.auto? with
                    | none => true
                    | some auto =>
                      !s.chainLabs.any fun (_, jj) =>
                        match t.nodes.getD jj .top with
                        | .all ρ' g' =>
                          if sctx.ctx.affSet.contains ρ' then
                            match (auto.step.getD (auto.init.getD ρ' 0) {})[ρ]? with
                            | some q' => !(sctx.ctx.visByPair.getD (ρ', g') {}).contains (cv, q')
                            | none => false
                          else false
                        | _ => false
                  if hubChainSafe then
                    if let some backNeed := checkSatGraft c sctx s u ρ f 1 vHub then
                      let mut s1 := s.addEdge c sctx u ρ f 1 (.satNode vHub)
                      for g' in backNeed do
                        s1 := s1.addLabel c sctx u g'
                      let s1p := s1.propagate c sctx (!deferChains)
                      if !s1p.clashed then
                        return (.tail s1p repairFuel, rem)
            -- Strategy B: Scoped `.satNode v` graft via `st.out` of any saturation node whose label `u` carries
            let mut scopedTarget? : Option (Nat × Array Nat) := none
            for k in s.labelList[u]! do
              if scopedTarget?.isSome then break
              if let some vk := sctx.origNodeOf[k]? then
                for eSt in sctx.st.out.getD vk #[] do
                  if eSt.role == ρ && eSt.filler == f && (sctx.reuseMode ≥ 2 || eSt.target < sctx.origNodeCount) &&
                      satGraftSafeForMax eSt.target then
                    if let some backNeed := checkSatGraft c sctx s u ρ f cnt eSt.target then
                      scopedTarget? := some (eSt.target, backNeed)
                      break
            if let some (vSc, backNeed) := scopedTarget? then
              let mut s1 := s.addEdge c sctx u ρ f cnt (.satNode vSc)
              for g' in backNeed do
                s1 := s1.addLabel c sctx u g'
              let s1p := s1.propagate c sctx (!deferChains)
              if !s1p.clashed then
                return (.tail s1p repairFuel, rem)
            -- Strategy C: Inline a cached certified `LocalGraph` from `cache.byNode`
            if sctx.reuseMode ≥ 2 then
             if let some v := sctx.origNodeOf[f]? then
              if let some subG := cache.byNode[v]? then
                if let some sInlined := tryInlineSubGraph c sctx s u ρ f cnt subG then
                  return (.tail sInlined repairFuel, rem)
          -- Strategy D: Build seed set for a local witness (check local DAG/cycle reuse first!)
          let invR := sctx.ix.inverse.getD ρ ρ
          let invSups := sctx.ix.superRoles.getD invR #[]
          let mut seedSet : Std.HashSet Nat := ({} : Std.HashSet Nat).insert f
          for jj in s.labelList[u]! do
            if let .all ρ' g' := t.nodes.getD jj .top then
              if sup.contains ρ' then seedSet := seedSet.insert g'
          let uLLD := s.labelList[u]!
          for r in invSups do
            if !sctx.ctx.affSet.contains r then
              let exR := sctx.ctx.existByRole.getD r #[]
              if !exR.isEmpty then
                if uLLD.size < exR.size then
                  for ff in uLLD do
                    if sctx.hasExistFiller.getD ff false then
                      for kk in sctx.existByRoleFiller.getD (r, ff) #[] do
                        seedSet := seedSet.insert kk
                else
                  for (ff, kk) in exR do
                    if lab.contains ff then seedSet := seedSet.insert kk
          let seedArr := seedSet.toArray.qsort (· < ·)
          -- Check local reuse (blocking): try exact `seedToNode`, then subset-blocking
          -- (`seedArr ⊆ labC`), then compatible `rep == f` (scanning newest nodes first so stale
          -- clashing nodes never starve newer compatible nodes; self-loop allowed when safe).
          -- When `allowCompatReuse = false` (retry after a false clash), require that `uCand`
          -- already carries every chain-universal state `(pid, q')` that `(u, ρ, uCand)` would
          -- inject, so nodes in different chain contexts (e.g. taxa/stages) are never merged.
          if !existBeforeDisj then
            if let some uOldRaw := s.seedToNode[seedArr]? then
              let uOld := s.findRoot uOldRaw
              let dupNomReuse := s.hasNom.getD uOld false &&
                edges.any (fun e => e.target == .localNode uOld && (sctx.ix.superRoles.getD e.role #[]).contains ρ)
              if uOld < m && !dupNomReuse && (!s.hasNom.getD uOld false || cnt ≤ 1) &&
                  s.reuseKeepsPredWitness c sctx u ρ uOld then
                let sReuse := (s.addEdge c sctx u ρ f cnt (.localNode uOld)).propagate c sctx (!deferChains)
                if !sReuse.clashed then
                  return (.tail sReuse repairFuel, rem)
          else
            let injectedChains : Array (Nat × Nat) :=
              if sctx.reuseMode ≥ 2 then #[]
              else match sctx.ctx.auto? with
              | none => #[]
              | some auto => Id.run do
                let mut out : Array (Nat × Nat) := #[]
                for (q, pids) in s.chainStatesAtU.getD u #[] do
                  if let some q' := (auto.step.getD q {})[ρ]? then
                    for pid in pids do
                      let (_, g') := s.chainPairs[pid]!
                      let isNegOrAll := match t.nodes.getD g' .top with
                        | .lit _ false | .all .. => true
                        | _ => false
                      if isNegOrAll then out := out.push (pid, q')
                return out
            let chainSubOk := fun (uCand : Nat) =>
              if injectedChains.isEmpty then true
              else
                let stride := max 1 (match sctx.ctx.auto? with | some a => a.numStates | none => 1)
                injectedChains.all fun (pid, q') =>
                  (s.chainPairVis.getD pid {}).contains (uCand * stride + q')
            let reuseCands : Array (Nat × Bool) := Id.run do
              let mut exactCands : Array (Nat × Bool) := #[]
              let mut subRepCands : Array (Nat × Bool) := #[]
              let mut subAnyCands : Array (Nat × Bool) := #[]
              let mut compatRepCands : Array (Nat × Bool) := #[]
              if let some uOldRaw := s.seedToNode[seedArr]? then
                let uR := s.findRoot uOldRaw
                if uR != u && uR < m && (s.mergedInto.getD uR none).isNone && chainSubOk uR then
                  exactCands := exactCands.push (uR, false)
              for off in [0:m] do
                let uCand := m - 1 - off
                if (s.mergedInto.getD uCand none).isNone && !exactCands.any (·.1 == uCand) then
                  if uCand == u then
                    if sctx.reuseMode ≥ 2 && fromSome && cnt == 1 && !hasRelMax && !s.hasNom.getD u false &&
                        !edgeHasCharClash sctx ρ false && lab.contains f && seedArr.all lab.contains &&
                        chainSubOk u &&
                        !edges.any (fun e => e.role == ρ && e.target == .localNode u) then
                      subRepCands := subRepCands.push (u, false)
                  else
                    let labC := s.labels[uCand]!
                    if labC.contains f then
                      if seedArr.all labC.contains && chainSubOk uCand then
                        if s.rep[uCand]! == f then
                          if subRepCands.size < 4 then subRepCands := subRepCands.push (uCand, false)
                        else if sctx.reuseMode ≥ 2 then
                          if subAnyCands.size < 4 then subAnyCands := subAnyCands.push (uCand, false)
                    if sctx.reuseMode ≥ 1 && s.rep[uCand]! == f && compatRepCands.size < 4 &&
                        !subRepCands.any (·.1 == uCand) && chainSubOk uCand &&
                        seedArr.all (s.canAddLabel c sctx uCand) then
                      compatRepCands := compatRepCands.push (uCand, true)
              return exactCands ++ subRepCands ++ subAnyCands ++ compatRepCands
            for (uOld, _) in reuseCands do
              let dupNomReuse := s.hasNom.getD uOld false &&
                edges.any (fun e => e.target == .localNode uOld && (sctx.ix.superRoles.getD e.role #[]).contains ρ)
              if uOld < m && (s.mergedInto.getD uOld none).isNone && !dupNomReuse &&
                  (!s.hasNom.getD uOld false || cnt ≤ 1) &&
                  s.reuseKeepsPredWitness c sctx u ρ uOld then
                let mut sR0 := s
                for k in seedArr do
                  if !(sR0.labels[uOld]!).contains k then
                    sR0 := sR0.addLabel c sctx uOld k
                let sReuse := (sR0.addEdge c sctx u ρ f cnt (.localNode uOld)).propagate c sctx (!deferChains)
                if !sReuse.clashed then
                  return (.tail sReuse repairFuel, rem)
          -- Allocate fresh local witness node `uNew`
          if m ≥ sctx.maxLocalNodes then return (.incomplete, rem)
          if cnt < 2 || !sctx.hasAnyNom then
            let (uNew, s1) := s.allocNode c sctx f
            let mut s2 := { s1 with seedToNode := s1.seedToNode.insert seedArr uNew }
            for k in seedArr do
              s2 := s2.addLabel c sctx uNew k
            return (.tail (s2.addEdge c sctx u ρ f cnt (.localNode uNew)) repairFuel, rem)
          let (uNew, s1) := s.allocNode c sctx f
          let mut s2 := { s1 with seedToNode := s1.seedToNode.insert seedArr uNew }
          for k in seedArr do
            s2 := s2.addLabel c sctx uNew k
          -- If `f` (or its seed/saturation closure) contains a disjunction in an ontology with
          -- `ObjectOneOf` (`hasNomInDisj`), a multi-count edge (`count ≥ 2`) will clash as soon
          -- as the witness picks a nominal. Start directly with `count := 1` to avoid burning the
          -- budget trying every nominal on a doomed multi-count witness.
          let mayHitNom : Bool := cnt ≥ 2 && sctx.hasNomInDisj && cnt ≤ 8 &&
            (s2.hasNom.getD uNew false ||
             let dRoot? : Option Nat :=
               match t.nodes.getD f .top with
               | .disj .. => some f
               | _ => (sctx.tboxByLhs.getD f #[]).findSome? fun (rhs, _) =>
                   match t.nodes.getD rhs .top with
                   | .disj .. => some rhs
                   | _ => none
             match dRoot? with
             | none => false
             | some dRoot => Id.run do
               let mut stk : Array Nat := #[dRoot]
               let mut steps := 0
               while !stk.isEmpty && steps < 64 do
                 steps := steps + 1
                 let cur := stk.back!
                 stk := stk.pop
                 match t.nodes.getD cur .top with
                 | .disj l r => stk := stk.push r; stk := stk.push l
                 | .atom (.nom _ true) => return true
                 | _ => pure ()
               return false)
          if mayHitNom then
            let (uSplit, s1b) := s.allocNode c sctx f
            let mut s2b := s1b
            for k in seedArr do
              s2b := s2b.addLabel c sctx uSplit k
            s2b := s2b.addEdge c sctx u ρ f 1 (.localNode uSplit)
            return (.tail s2b repairFuel, rem)
          -- Try single edge with `count := cnt` first; if `cnt ≥ 2` and it clashes (e.g. target
          -- acquires a nominal via `∀ ρ . {a, b, ...}`), split by adding a `count := 1` witness!
          let (rFull, remFull) := searchSatAuxRaw c sctx cache allowGraft rem (s2.addEdge c sctx u ρ f cnt (.localNode uNew)) repairFuel
          match rFull with
          | .sat g => return (.sat g, remFull)
          | .satCrit sc => return (.satCrit sc, remFull)
          | .clashed =>
            if cnt ≥ 2 && remFull > 0 && sctx.hasAnyNom then
              let (uSplit, s1b) := s.allocNode c sctx f
              let mut s2b := s1b
              for k in seedArr do
                s2b := s2b.addLabel c sctx uSplit k
              s2b := s2b.addEdge c sctx u ρ f 1 (.localNode uSplit)
              return (.tail s2b repairFuel, remFull)
            else
              return (.clashed, remFull)
          | .incomplete => return (.incomplete, remFull)
      if u < s.nodeDirty.size then
        s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 23) }

    -- Priority 3.5: Open disjunctions (when `existBeforeDisj = true`, run after existentials
    -- so deterministic existential + chain-universal propagation resolves forced choices first).
    -- Flatten disjunction trees and apply MRV + unit propagation:
    --   0 surviving leaves → immediate `.clashed` (no chronological thrashing on unrelated nodes)
    --   1 surviving leaf   → deterministic batch unit propagation
    --   ≥2 surviving leaves → branch on the most constrained (fewest-leaves) open disjunction.
    if existBeforeDisj then
      let flattenLeaves := fun (rootJ : Nat) => Id.run do
        let mut out : Array Nat := #[]
        let mut stk : Array Nat := #[rootJ]
        let mut steps := 0
        while !stk.isEmpty && steps < 32 do
          steps := steps + 1
          let cur := stk.back!
          stk := stk.pop
          match t.nodes.getD cur .top with
          | .disj l r => stk := stk.push r |>.push l
          | _ => out := out.push cur
        if !stk.isEmpty then return #[]
        return out
      let leafCompatible := fun (u : Nat) (lab : Std.HashSet Nat) (d : Nat) => Id.run do
        if !s.canAddLabel c sctx u d then return false
        if let some vd := sctx.origNodeOf[d]? then
          if vd < sctx.st.rep.size then
            if sctx.st.clashed.getD vd false then return false
            for k in sctx.st.labelList.getD vd #[] do
              if let some nk := sctx.dualOf.getD k none then
                if lab.contains nk then return false
        return true
      let mut unitAdds : Array (Nat × Nat) := #[]
      let mut bestChoice : Option (Nat × Nat × Array Nat) := none
      let mut bestCnt : Nat := 1000000
      let mut pos7 := max lo (s.loOf 1)
      for _ in [pos7:hi] do
        let u := s.nextDirty 1 pos7 (min hi (s.hiOf 1))
        if u ≥ min hi (s.hiOf 1) then break
        pos7 := u + 1
        if (s.mergedInto.getD u none).isSome || (s.nodeDirty.getD u 31 &&& 2) == 0 then continue
        let lab := s.labels[u]!
        let mut hasOpenU := false
        for j in s.oblList[u]! do
          if let .disj l r := t.nodes.getD j .top then
            if !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
              hasOpenU := true
              let rawLeaves := flattenLeaves j
              let leaves := if rawLeaves.isEmpty then #[l, r] else rawLeaves
              let mut surv : Array Nat := #[]
              for d in leaves do
                if leafCompatible u lab d then
                  surv := surv.push d
              if surv.isEmpty then
                return (.clashed, rem)
              else if surv.size == 1 then
                unitAdds := unitAdds.push (u, surv[0]!)
              else if surv.size < bestCnt then
                bestCnt := surv.size
                bestChoice := some (u, j, surv)
        if !hasOpenU && u < s.nodeDirty.size then
          s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 29) }
      if !unitAdds.isEmpty then
        let mut sU := s
        for (u, d) in unitAdds do
          sU := sU.addLabel c sctx u d
        return (.tail sU repairFuel, rem)
      if let some (uBest, jBest, survBest) := bestChoice then
        -- Order surviving leaves: prefer `satActive` leaves, respecting cached disjunct preference
        let mut goodLeaves : Array Nat := #[]
        let mut otherLeaves : Array Nat := #[]
        for d in survBest do
          let isGood := match (if sctx.reuseMode ≥ 2 then sctx.st.nodeOf[d]? else sctx.origNodeOf[d]?) with
            | some v => sctx.satActive.getD v false
            | none => false
          if isGood then goodLeaves := goodLeaves.push d else otherLeaves := otherLeaves.push d
        let mut ordered := goodLeaves ++ otherLeaves
        if cache.disjPrefRight[jBest]? == some true && ordered.size ≥ 2 then
          ordered := ordered.reverse
        for d in ordered do
          if rem == 0 then return (.incomplete, 0)
          let remBefore := rem
          let (rD, remD) := searchSatAuxRaw c sctx cache allowGraft rem (s.addLabel c sctx uBest d) repairFuel
          rem := remD
          match rD with
          | .sat g => return (.sat g, rem)
          | .satCrit sc => return (.satCrit sc, rem)
          | .incomplete => return (.incomplete, rem)
          | .clashed =>
            if fastCommit && remBefore - remD > 16 then return (.clashed, rem)
        return (.clashed, rem)

    -- Priority 4: Unsupported TBox antecedents (`ctx.unsupTBox`)
    -- Either refute an unsupported conjunct via its dual (`ConjRefuted.dualPresent`) or satisfy `rhs`.
    let mut pos8 := max lo (s.loOf 4)
    for _ in [pos8:hi] do
      let u := s.nextDirty 4 pos8 (min hi (s.hiOf 4))
      if u ≥ min hi (s.hiOf 4) then break
      pos8 := u + 1
      if (s.mergedInto.getD u none).isSome || (s.nodeDirty.getD u 31 &&& 16) == 0 then continue
      -- Fast batch pass when `unsupTBox` is large (avoids O(U^2) single-rule recursion and pools
      -- non-functional `.some ρ f` refutations onto one local `ρ`-successor). Falls back to normal
      -- single-rule branching if the batch clashes or cannot close.
      if sctx.ctx.unsupTBox.size > 32 && sctx.critNomRoot.isEmpty then
        let mut sB := s
        let mut batchChanged := false
        let mut batchOk := true
        let mut poolByRole : Std.HashMap Nat Nat := {}
        let mut poolNegPos : Std.HashMap Nat (Std.HashSet Nat) := {}
        let collectNegPos := fun (st : SatState) (uTgt : Nat) => Id.run do
          let mut nset : Std.HashSet Nat := {}
          for k in st.labelList[uTgt]! do
            match t.nodes.getD k .top with
            | .lit _ false =>
              if let some pk := sctx.dualOf.getD k none then nset := nset.insert pk
            | _ => pure ()
          return nset
        for e in s.out[u]! do
          if let .localNode u' := e.target then
            if u' != u && !s.hasNom.getD u' false && !poolByRole.contains e.role then
              poolByRole := poolByRole.insert e.role u'
              poolNegPos := poolNegPos.insert u' (collectNegPos s u')
        let rolePoolSafe := fun (st : SatState) (ρ : Nat) =>
          !sctx.hasAnyNom && !edgeHasCharClash sctx ρ false &&
          !(st.oblList[u]!).any fun jj =>
            match t.nodes.getD jj .top with
            | .max _ sRole _ => (sctx.ix.superRoles.getD ρ #[]).contains sRole
            | _ => false
        let safeToPoolNps := fun (f : Nat) (negSet : Std.HashSet Nat) =>
          if !sctx.isPoolSafeFiller.getD f false then false
          else if negSet.isEmpty then true
          else if negSet.contains f then false
          else
            match sctx.origNodeOf[f]? with
            | some vf => !(sctx.st.labelList.getD vf #[]).any negSet.contains
            | none => false
        let safeToPoolFast := fun (st : SatState) (uTgt f : Nat) (negSet : Std.HashSet Nat) =>
          (st.labels[uTgt]!).contains f || safeToPoolNps f negSet
        let mut hubTriedRoles : Std.HashSet Nat := {}
        let mut triedRoleNegPos : Std.HashMap Nat (Option (Std.HashSet Nat)) := {}
        for uIdx in [0:sctx.ctx.unsupTBox.size] do
          if sB.clashed then batchOk := false; break
          let (lhs, rhs) := sctx.ctx.unsupTBox[uIdx]!
          if (sB.labels[u]!).contains rhs || checkUnsupRefuted c sctx (sB.labels[u]!) (t.nodes.size + 1) lhs then
            continue
          let duals := sctx.unsupDuals.getD uIdx #[]
          let rhsBlocked := match sctx.dualOf.getD rhs none with
            | some nr => (sB.labels[u]!).contains nr
            | none => false
          let mut handled := false
          -- 1. Prefer already-witnessed `.some` or non-spawning dual (linear `sB` updates!)
          for nk in duals do
            if handled then break
            let okAdd := match t.nodes.getD nk .top with
              | .some ρ f =>
                let alreadyWit := ((sB.loops[u]!).contains ρ && (sB.labels[u]!).contains f) ||
                  (sB.out[u]!).any fun e =>
                    (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                    (match e.target with
                     | .localNode u' => (sB.labels[u']!).contains f
                     | .satNode v => (sctx.st.labels.getD v {}).contains f)
                alreadyWit && sB.canAddLabel c sctx u nk
              | .min .. => false
              | _ => sB.canAddLabel c sctx u nk
            if okAdd then
              sB := sB.addLabel c sctx u nk
              batchChanged := true; handled := true
          -- 2. Try grafting onto stacked hub `.satNode`s (full hub, else safe partitioned slices),
          --    then pooling any leftover fillers onto one local `ρ`-successor.
          if !handled && !sctx.noBatchPool then
            for nk in duals do
              if handled then break
              if let .some ρ f := t.nodes.getD nk .top then
                if rolePoolSafe sB ρ && sB.canAddLabel c sctx u nk then
                  if allowGraft && !hubTriedRoles.contains ρ && !sctx.hubSatNodes.isEmpty then
                    hubTriedRoles := hubTriedRoles.insert ρ
                    let hubChainSafe := fun (stCur : SatState) (vHub : Nat) =>
                      match sctx.ctx.auto? with
                      | none => true
                      | some auto =>
                        let cv := sctx.ctx.stCanonArr.getD vHub vHub
                        !stCur.chainLabs.any fun (_, jj) =>
                          match t.nodes.getD jj .top with
                          | .all ρ' g' =>
                            if sctx.ctx.affSet.contains ρ' then
                              match (auto.step.getD (auto.init.getD ρ' 0) {})[ρ]? with
                              | some q' => !(sctx.ctx.visByPair.getD (ρ', g') {}).contains (cv, q')
                              | none => false
                            else false
                          | _ => false
                    let topF := sctx.topId.getD f
                    let mut graftedFull := false
                    let vFull := sctx.hubSatNodes[0]!
                    if hubChainSafe sB vFull then
                      if let some backNeed := checkSatGraft c sctx sB u ρ topF 1 vFull then
                        if backNeed.isEmpty then
                          sB := sB.addEdge c sctx u ρ topF 1 (.satNode vFull)
                          if sB.clashed then batchOk := false; break
                          batchChanged := true; graftedFull := true
                    if !graftedFull then
                      for hIdx in [1:sctx.hubSatNodes.size] do
                        if sB.clashed then batchOk := false; break
                        let vH := sctx.hubSatNodes[hIdx]!
                        if hubChainSafe sB vH then
                          if let some backNeed := checkSatGraft c sctx sB u ρ topF 1 vH then
                            if backNeed.isEmpty then
                              sB := sB.addEdge c sctx u ρ topF 1 (.satNode vH)
                              if sB.clashed then batchOk := false; break
                              batchChanged := true
                    if !batchOk || sB.clashed then batchOk := false; break
                    let nowWit := (sB.out[u]!).any fun e =>
                      (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                      (match e.target with
                       | .localNode u' => (sB.labels[u']!).contains f
                       | .satNode v => (sctx.st.labels.getD v {}).contains f)
                    if nowWit && sB.canAddLabel c sctx u nk then
                      sB := sB.addLabel c sctx u nk
                      batchChanged := true; handled := true
                  if !handled then
                    match poolByRole[ρ]? with
                    | some uP =>
                      if safeToPoolFast sB uP f (poolNegPos.getD uP {}) && sB.canAddLabel c sctx uP f then
                        sB := (sB.addLabel c sctx uP f).addLabel c sctx u nk
                        batchChanged := true; handled := true
                    | none =>
                      let canTryAlloc : Bool := match triedRoleNegPos[ρ]? with
                        | some none => false
                        | some (some nps) => safeToPoolNps f nps
                        | none => true
                      if canTryAlloc && sB.rep.size < sctx.maxLocalNodes then
                        let topF := sctx.topId.getD f
                        let (uNew, s1) := sB.allocNode c sctx topF
                        let s2 := (s1.addEdge c sctx u ρ topF 1 (.localNode uNew)).propagate c sctx (!deferChains)
                        if s2.clashed then
                          triedRoleNegPos := triedRoleNegPos.insert ρ none
                        else
                          let nps := collectNegPos s2 uNew
                          triedRoleNegPos := triedRoleNegPos.insert ρ (some nps)
                          if safeToPoolFast s2 uNew f nps && s2.canAddLabel c sctx uNew f && s2.canAddLabel c sctx u nk then
                            sB := (s2.addLabel c sctx uNew f).addLabel c sctx u nk
                            poolByRole := poolByRole.insert ρ uNew
                            poolNegPos := poolNegPos.insert uNew nps
                            batchChanged := true; handled := true
          -- 3. Fallback to `rhs` if not blocked
          if !handled && !rhsBlocked && sB.canAddLabel c sctx u rhs then
            sB := sB.addLabel c sctx u rhs
            batchChanged := true; handled := true
          if !handled then
            batchOk := false; break
        if batchOk && !batchChanged then
          if u < s.nodeDirty.size then
            s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 15) }
          continue
        if batchOk && batchChanged && !sB.clashed then
          let sBp := sB.propagate c sctx (!deferChains)
          if !sBp.clashed then
            let (rB, remB) := searchSatAuxRaw c sctx cache allowGraft rem sBp repairFuel
            rem := remB
            if let .sat g := rB then return (.sat g, rem)
            if let .satCrit sc := rB then return (.satCrit sc, rem)
            if rem == 0 then return (.incomplete, 0)
        if sctx.noBatchPool then return (.clashed, rem)
      let lab := s.labels[u]!
      for (lhs, rhs) in sctx.ctx.unsupTBox do
        if !lab.contains rhs then
          let refuted := checkUnsupRefuted c sctx lab (t.nodes.size + 1) lhs
          if !refuted then
            let duals := collectUnsupDuals c sctx (t.nodes.size + 1) lhs
            -- Order choices: non-spawning duals (`.max`/`.lit`/`.all`/etc.) first, then `rhs`
            -- (unless `¬rhs` is already in `lab`), then spawning duals (`.min`/`.some`).
            let rhsBlocked := (match sctx.dualOf.getD rhs none with
              | some nr => lab.contains nr
              | none => false) ||
              (match t.nodes.getD rhs .top with
               | .all ρ g =>
                 match sctx.dualOf.getD g none with
                 | some ng =>
                   ((s.loops[u]!).contains ρ && lab.contains ng) ||
                   (s.out[u]!).any (fun e =>
                     (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                     (match e.target with
                      | .localNode u' => (s.labels[u']!).contains ng
                      | .satNode v => (sctx.st.labels.getD v {}).contains ng)) ||
                   (s.inn[u]!).any (fun (rIn, pSrc) =>
                     (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ &&
                     (s.labels[pSrc]!).contains ng)
                 | none => false
               | _ => false)
            let edgesU := s.out[u]!
            let mut nonSpawn : Array Nat := #[]
            let mut absorbChoices : Array (Nat × Nat × Nat) := #[]  -- `(nk, u1, f)`
            let mut spawn : Array Nat := #[]
            for nk in duals do
              match t.nodes.getD nk .top with
              | .some ρ f =>
                let alreadyWit := ((s.loops[u]!).contains ρ && lab.contains f) ||
                  edgesU.any fun e =>
                    (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                    (match e.target with
                     | .localNode u' => (s.labels[u']!).contains f
                     | .satNode v => (sctx.st.labels.getD v {}).contains f)
                if alreadyWit then
                  nonSpawn := nonSpawn.push nk
                else
                  let absorbTarget? := edgesU.findSome? fun e =>
                    match e.target with
                    | .localNode u' =>
                      if u' != u && (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                          !s.hasNom.getD u' false then some u'
                      else none
                    | .satNode _ => none
                  if let some u' := absorbTarget? then
                    absorbChoices := absorbChoices.push (nk, u', f)
                  spawn := spawn.push nk
              | .min .. => spawn := spawn.push nk
              | _ => nonSpawn := nonSpawn.push nk
            let choices : Array Nat :=
              if rhsBlocked then nonSpawn ++ spawn
              else (nonSpawn.push rhs) ++ spawn
            if choices.isEmpty && absorbChoices.isEmpty then
              return (.clashed, rem)
            let mut allClashed := true
            -- In critical-ABox search, alternate trying `rhs` vs `nonSpawn` across nodes ONLY for
            -- single-atom negative antecedents (`¬C ⊑ D`, e.g. `¬ConsumableThing ⊑ NonConsumableThing`),
            -- never for conjunctive defined-class antecedents (which would force individuals into
            -- unrelated defined classes and blow up backtracking).
            let clsKey := (s.labelList[u]!).foldl (init := 0) fun acc k =>
              match t.nodes.getD k .top with
              | .lit _ true => acc * 131 + k + 1
              | _ => acc
            let unsupKey := t.nodes.size + (lhs * 65537 + rhs) * 1000003 + clsKey
            let lhsIsAtom := match t.nodes.getD lhs .top with
              | .atom _ | .lit _ _ => true | _ => false
            let useAltU := !sctx.critNomRoot.isEmpty && !rhsBlocked && lhsIsAtom && !nonSpawn.isEmpty && spawn.isEmpty
            let altRhsFirst := if useAltU then s.disjParity.getD unsupKey false else false
            let sU := if useAltU then { s with disjParity := s.disjParity.insert unsupKey (!altRhsFirst) } else s
            if altRhsFirst then
              if rem == 0 then return (.incomplete, 0)
              let remBefore := rem
              let (rR, remR) := searchSatAuxRaw c sctx cache allowGraft rem (sU.addLabel c sctx u rhs) repairFuel
              rem := remR
              match rR with
              | .sat g => return (.sat g, rem)
              | .satCrit sc => return (.satCrit sc, rem)
              | .clashed => if fastCommit && remBefore - remR > 16 then return (.clashed, rem)
              | .incomplete =>
                if fastCommit then return (.incomplete, rem)
                allClashed := false
            for ch in nonSpawn do
              if rem == 0 then return (.incomplete, 0)
              let remBefore := rem
              let (rC, remC) := searchSatAuxRaw c sctx cache allowGraft rem (sU.addLabel c sctx u ch) repairFuel
              rem := remC
              match rC with
              | .sat g => return (.sat g, rem)
              | .satCrit sc => return (.satCrit sc, rem)
              | .clashed => if fastCommit && remBefore - remC > 16 then return (.clashed, rem)
              | .incomplete =>
                if fastCommit then return (.incomplete, rem)
                allClashed := false
            -- Try absorbing a `.some ρ f` refutation into an existing non-nominal local `ρ`-successor
            -- before committing `u` to `rhs` (avoids combinatorial conflicts across defined classes).
            for (nk, u', f) in absorbChoices do
              if rem == 0 then return (.incomplete, 0)
              let sA := ((sU.addLabel c sctx u nk).addLabel c sctx u' f).propagate c sctx
              if !sA.clashed then
                let remBefore := rem
                let (rA, remA) := searchSatAuxRaw c sctx cache allowGraft rem sA repairFuel
                rem := remA
                match rA with
                | .sat g => return (.sat g, rem)
                | .satCrit sc => return (.satCrit sc, rem)
                | .clashed => if fastCommit && remBefore - remA > 16 then return (.clashed, rem)
                | .incomplete =>
                  if fastCommit then return (.incomplete, rem)
                  allClashed := false
            let preferSpawnNom := !sctx.critNomRoot.isEmpty && s.hasNom.getD u false &&
              spawn.any fun nk => match t.nodes.getD nk .top with
                | .some ρ _ =>
                  let supR := sctx.ix.superRoles.getD ρ #[]
                  (s.labelList[u]!).any fun k0 => match t.nodes.getD k0 .top with
                    | .all ρ' _ => supR.contains ρ'
                    | _ => false
                | _ => false
            let tailChoices : Array Nat :=
              if rhsBlocked || altRhsFirst then spawn
              else if preferSpawnNom then spawn.push rhs
              else #[rhs] ++ spawn
            for ch in tailChoices do
              if rem == 0 then return (.incomplete, 0)
              let remBefore := rem
              let (rC, remC) := searchSatAuxRaw c sctx cache allowGraft rem (sU.addLabel c sctx u ch) repairFuel
              rem := remC
              match rC with
              | .sat g => return (.sat g, rem)
              | .satCrit sc => return (.satCrit sc, rem)
              | .clashed => if fastCommit && remBefore - remC > 16 then return (.clashed, rem)
              | .incomplete =>
                if fastCommit then return (.incomplete, rem)
                allClashed := false
            return (if allClashed then .clashed else .incomplete, rem)
      if u < s.nodeDirty.size then
        s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 15) }

  -- Flush any deferred chain propagation before finalizing or `checkLocalModel`.
  if deferChains && s.chainDirty then
    let prevQ := s.qProcessed
    let prevM := s.rep.size
    let sFlushed := s.propagate c sctx true
    if sFlushed.clashed then return (.clashed, rem)
    if sFlushed.qProcessed > prevQ || sFlushed.rep.size > prevM then
      return (.tail sFlushed repairFuel, rem)
    s := sFlushed

  -- Critical-ABox search: close `∃r.f` labels along edges; if any were added, keep searching.
  if !sctx.critNomRoot.isEmpty then
    let (sC, added) := s.closeExistLabels c sctx
    if added then
      let sC := sC.propagate c sctx true
      if sC.clashed then return (.clashed, rem)
      return (.tail sC repairFuel, rem)
    return (.satCrit s, rem)
  -- All obligations satisfied: certify with `checkLocalModel` (attaching any needed `nomOverrides`)!
  let g := s.toLocalGraphWithOverrides c sctx
  if g.rep.isEmpty then
    return (.incomplete, 0)
  if checkLocalModel c sctx.ix sctx.st sctx.crit sctx.ctx g then
    return (.sat g, rem)
  else if repairFuel > 0 && !g.nomOverrides.isEmpty && g.rep.size ≤ 256 && g.rep.size * 4 < sctx.st.rep.size then
    -- Re-import the override-cloned graph into `SatState` so any `.all` / `existByRole` / chain
    -- obligations triggered across the newly cloned nominal neighbors are propagated and closed.
    let sRep := Id.run do
      let mut st := SatState.empty
      for u in [0:g.rep.size] do
        let (_, st1) := st.allocNode c sctx (g.rep.getD u 0)
        st := st1
      for u in [0:g.rep.size] do
        for k in g.labelList.getD u #[] do
          st := st.addLabel c sctx u k
          if st.clashed then return st
        for ρ in g.loops.getD u {} do
          st := st.addLoop sctx u ρ
          if st.clashed then return st
      for u in [0:g.rep.size] do
        for e in g.out.getD u #[] do
          st := st.addEdge c sctx u e.role e.filler e.count e.target (some e.group)
          if st.clashed then return st
      return st.propagate c sctx true
    if sRep.clashed then return (.incomplete, rem)
    let sctxRep := { sctx with maxLocalNodes := max sctx.maxLocalNodes (g.rep.size + 64) }
    let (rRep, remRep) := searchSatAuxRaw c sctxRep cache allowGraft (min rem 64) sRep 0
    match rRep with
    | .sat g' => return (.sat g', remRep)
    | .satCrit sc => return (.satCrit sc, remRep)
    | _ =>
      if g.nomOverrides.size ≥ 32 && sctx.st.rep.size > 4096 then return (.incomplete, 0)
      else return (.incomplete, remRep)
  else if !g.nomOverrides.isEmpty && !sctx.negObjByRole.isEmpty && sctx.st.rep.size ≤ 2000 && g.rep.size * 4 ≥ sctx.st.rep.size then
    return (.clashed, 0)
  else if !g.nomOverrides.isEmpty && g.nomOverrides.size ≥ 32 && sctx.st.rep.size > 4096 then
    return (.incomplete, 0)
  else
    return (.incomplete, rem)
where
  checkUnsupRefuted (c : CoreTBox p) (sctx : CoupledSearchCtx) (lab : Std.HashSet Nat) : Nat → Nat → Bool
    | 0, _ => false
    | fuel + 1, k =>
      if decide (k < c.table.concepts.size) &&
         !sctx.isUnsupArr.getD k false &&
         !lab.contains k then true
      else if (match sctx.dualOf.getD k none with
          | some nk => lab.contains nk
          | none => false) then true
      else if k < c.table.nodes.size then
        match c.table.nodes.getD k .top with
        | .conj l r => checkUnsupRefuted c sctx lab fuel l || checkUnsupRefuted c sctx lab fuel r
        | _ => false
      else false
  collectUnsupDuals (c : CoreTBox p) (sctx : CoupledSearchCtx) : Nat → Nat → Array Nat
    | 0, _ => #[]
    | fuel + 1, k =>
      if k < c.table.nodes.size then
        match c.table.nodes.getD k .top with
        | .conj l r =>
          collectUnsupDuals c sctx fuel l ++ collectUnsupDuals c sctx fuel r
        | _ =>
          if sctx.isUnsupArr.getD k false then
            match sctx.dualOf.getD k none with
            | some nk => #[nk]
            | none => #[]
          else #[]
      else #[]
end

/-- One search attempt at a fixed budget / local-node cap, returning the winning/last `reuseMode`. -/
private def searchSatCoupledOnceMode (c : CoreTBox p) (sctx : CoupledSearchCtx) (premises : Array Nat)
    (cache : CoupledSubGraphCache) (budget : Nat) : SatSearchRes × Nat := Id.run do
  if premises.isEmpty then return (.incomplete, sctx.reuseMode)
  let (u0, s0) := SatState.empty.allocNode c sctx premises[0]!
  let mut s := s0
  for k in premises do
    s := s.addLabel c sctx u0 k
  -- If deterministic propagation of the premises already clashes, no retry with different
  -- `reuseMode`, `allowGraft`, or `minShortfall` can succeed.
  s := s.propagate c sctx true
  if s.clashed then return (.clashed, sctx.reuseMode)
  let hasChainVis := sctx.critNomRoot.isEmpty && sctx.ctx.auto?.isSome
  let (res1, _) := searchSatAux c sctx cache true budget s 2
  match res1 with
  | .sat g => return (.sat g, sctx.reuseMode)
  | .incomplete =>
    -- When `allowGraft = true` hit `maxLocalNodes` or `budget` in chain fast-path mode,
    -- disabling grafting only creates *more* local nodes; return `.incomplete` so
    -- `searchSatCoupled` immediately escalates `maxLocalNodes` / `budget`.
    if hasChainVis && sctx.reuseMode > 0 then return (.incomplete, sctx.reuseMode)
    let (res2, _) := searchSatAux c sctx cache false (min budget 800) s 2
    match res2 with
    | .sat g => return (.sat g, sctx.reuseMode)
    | _ =>
      if !sctx.minShortfall || !sctx.hasMultiMin then return (res2, sctx.reuseMode)
      let (res3, _) := searchSatAux c { sctx with minShortfall := false } cache true budget s 2
      match res3 with
      | .sat g => return (.sat g, sctx.reuseMode)
      | _ => return (res2, sctx.reuseMode)
  | .clashed =>
    if hasChainVis && sctx.reuseMode > 0 then
      let (res1c, _) := searchSatAux c { sctx with reuseMode := 0 } {} true budget s 2
      match res1c with
      | .sat g => return (.sat g, 0)
      | .incomplete =>
        if sctx.reuseMode ≥ 2 then
          let (res1b, _) := searchSatAux c { sctx with reuseMode := 1 } {} true budget s 2
          match res1b with
          | .sat g => return (.sat g, 1)
          | .incomplete => return (.incomplete, 1)
          | .clashed => return (.incomplete, 0)
        else return (.incomplete, 0)
      | .clashed => pure ()
    let (res2, _) := searchSatAux c { sctx with reuseMode := 0 } {} false (min budget 800) s 2
    match res2 with
    | .sat g => return (.sat g, 0)
    | _ =>
      if !sctx.minShortfall || !sctx.hasMultiMin then return (res2, 0)
      let (res3, _) := searchSatAux c { sctx with reuseMode := 0, minShortfall := false } cache true budget s 2
      match res3 with
      | .sat g => return (.sat g, 0)
      | _ => return (res2, 0)

/-- One search attempt at a fixed budget / local-node cap. -/
def searchSatCoupledOnce (c : CoreTBox p) (sctx : CoupledSearchCtx) (premises : Array Nat)
    (cache : CoupledSubGraphCache) (budget : Nat) : SatSearchRes :=
  (searchSatCoupledOnceMode c sctx premises cache budget).1

/-- Run fast local completion-graph search for `premises`. Instead of a fixed ontology-tuned budget,
    an `.incomplete` outcome escalates geometrically (budget ×4, local-node cap ×2) for up to
    `levels` extra attempts, so hard queries get more room and easy ones stay cheap. -/
def searchSatCoupled (c : CoreTBox p) (sctx : CoupledSearchCtx) (premises : Array Nat)
    (cache : CoupledSubGraphCache := {}) (budget : Nat := 1500) (levels : Nat := 2) : SatSearchRes :=
  match searchSatCoupledOnceMode c sctx premises cache budget, levels with
  | (.incomplete, nextMode), levels' + 1 =>
    let nextCache := if nextMode ≥ 2 then cache else {}
    searchSatCoupled c { sctx with maxLocalNodes := sctx.maxLocalNodes * 2, reuseMode := nextMode }
      premises nextCache (budget * 4) levels'
  | (.incomplete, nextMode), 0 =>
    if nextMode > 0 && sctx.critNomRoot.isEmpty && sctx.ctx.auto?.isSome then
      (searchSatCoupledOnceMode c { sctx with reuseMode := 0 } premises {} budget).1
    else .incomplete
  | (res, _), _ => res

/-- Critical-ABox model search. Roots `R`: every critical, non-clashed saturation node of a
    positive nominal, plus every active nominal node the model must change. `D`: the backward
    closure of `R` over active predecessors and nominal users; nominal nodes in `D` join `R`. Each
    root becomes a local node initialised with its saturation label, `searchSatAux` completes the
    graph without grafting onto `D`, and active nominal nodes whose local copies gained labels join
    `R` for the next round. The result overrides `R` and deactivates `D \ R`. Untrusted: the caller
    grafts it with `graftStateWithNodeOf` and certifies it with `certLocalCertCtx`. -/
def buildCritABoxModel (c : CoreTBox p) (sctx0 : CoupledSearchCtx) (budget : Nat := 200000)
    (levels : Nat := 2) (extraPremises : Array Nat := #[]) (seedRoots : Array Nat := #[])
    (extraRoots : Array (Array Nat) := #[]) :
    Option LocalGraph := Id.run do
  let t := c.table
  let n := sctx0.st.rep.size
  let isNomNode (r : Nat) : Bool :=
    match t.nodes.getD (sctx0.st.rep.getD r 0) .top with
    | .atom (.nom _ true) => sctx0.st.nodeOf[sctx0.st.rep.getD r 0]? == some r
    | _ => false
  let mut roots : Array Nat := #[]
  let mut inR : Std.HashSet Nat := {}
  for r in [0:n] do
    if sctx0.crit.getD r false && !sctx0.st.clashed.getD r false && isNomNode r then
      roots := roots.push r; inR := inR.insert r
  for r in seedRoots do
    if r < n && !inR.contains r && !sctx0.st.clashed.getD r false && isNomNode r then
      roots := roots.push r; inR := inR.insert r
  if roots.isEmpty then return none
  let mut maxNodes := roots.size + 4096
  -- Start at `budget / 64` per variant and escalate ×4 per level up to `budget` (`levels + 1`,
  -- 4 levels total: `budget/64`, `budget/16`, `budget/4`, `budget`). Total work across all 4
  -- variants stays well below the old single-variant 3-level schedule (`21 * budget`).
  -- Many roots need a larger first level: below ~24 steps per root every variant ends
  -- `incomplete` (FPSO-BS: 519 roots, 4 wasted variants at 3125). The per-root floor is not
  -- capped by `budget`: `ore_ont_16315` (43 497 roots) needs about 5 steps per root, more than
  -- `budget`, and spent all four variants at the cap first.
  let mut bud := max (min budget (max 1000 (budget / 64))) (roots.size * 24)
  let levels := levels + 1
  let mut lvl := 0
  let variants : Array (Bool × Bool) := #[(true, false), (true, true), (false, false), (false, true)]
  let mut dead : Array Bool := Array.replicate variants.size false
  let mut distDead : Bool := false
  let seedCritNomEdges := fun (sctxV : CoupledSearchCtx) (s0 : SatState) => Id.run do
    -- Critical-ABox search defers chain passes until after search (`searchSatStep`).
    let mut s := s0.propagate c sctxV false
    if s.clashed then return s
    let m := s.rep.size
    let mut changed := true
    let mut iter := 0
    while changed && !s.clashed && iter < 8 do
      changed := false
      iter := iter + 1
      for u in [0:m] do
        for j in s.oblList[u]! do
          let rf? : Option (Nat × Nat) := match t.nodes.getD j .top with
            | .some ρ f => some (ρ, f)
            | .min 1 ρ f => some (ρ, f)
            | _ => none
          if let some (ρ, f) := rf? then
            if let .atom (.nom _ true) := t.nodes.getD f .top then
              if let some r := sctxV.st.nodeOf[f]? then
                if let some uR := sctxV.critNomRoot[r]? then
                  if uR < m && !(s.out[u]!).any (fun e => e.role == ρ && e.target == .localNode uR) then
                    let existingGrp? := (s.out[u]!).findSome? fun e =>
                      if e.target == .localNode uR then some e.group else none
                    s := s.addEdge c sctxV u ρ f 1 (.localNode uR) existingGrp?
                    changed := true
                    if s.clashed then return s
      for u in [0:m] do
        if !s.hasNom.getD u false || s.inn[u]!.isEmpty then continue
        for j in s.oblList[u]! do
          if let .max cnt sRole _ := t.nodes.getD j .top then
            if cnt ≥ 1 then
              for (rIn, pSrc) in s.inn[u]! do
                let invRIn := sctxV.ix.inverse.getD rIn rIn
                if pSrc != u && s.hasNom.getD pSrc false &&
                    (sctxV.ix.superRoles.getD invRIn #[]).contains sRole &&
                    !(s.out[u]!).any (fun e => (sctxV.ix.superRoles.getD e.role #[]).contains sRole &&
                      e.target == .localNode pSrc) then
                  let existingGrp? := (s.out[u]!).findSome? fun e =>
                    if e.target == .localNode pSrc then some e.group else none
                  s := s.addEdge c sctxV u invRIn (s.rep.getD pSrc 0) 1 (.localNode pSrc) existingGrp?
                  changed := true
                  if s.clashed then return s
      if changed then
        s := s.propagate c sctxV false
    return s
  let initRootNode := fun (sctxV : CoupledSearchCtx) (s0 : SatState) (r : Nat) => Id.run do
    let (u, s1) := s0.allocNode c sctxV (sctxV.st.rep.getD r 0)
    let mut s2 := s1
    for k in sctxV.st.labelList.getD r #[] do
      s2 := s2.addLabel c sctxV u k
    for ρ in sctxV.st.loops.getD r {} do
      s2 := s2.addLoop sctxV u ρ
    if r < sctxV.origNodeCount then
      if let some opn := sctxV.satTransferOpen.getD r none then
        let mut tr := s2.transferred[u]!
        for k in sctxV.st.labelList.getD r #[] do
          if !opn.contains k then tr := tr.insert k
        s2 := { s2 with transferred := s2.transferred.set! u tr }
    return (u, s2)
  let buildFreshInitState := fun (sctxV : CoupledSearchCtx) (rs : Array Nat) => Id.run do
    let mut s0 := SatState.empty
    let mut rLoc : Array Nat := Array.mkEmpty rs.size
    for r in rs do
      let (u, s1) := initRootNode sctxV s0 r
      rLoc := rLoc.push u
      s0 := s1
    if !extraPremises.isEmpty then
      let (uE, s1) := s0.allocNode c sctxV extraPremises[0]!
      s0 := s1
      for k in extraPremises do
        s0 := s0.addLabel c sctxV uE k
    for ep in extraRoots do
      if !ep.isEmpty then
        let (uE, s1) := s0.allocNode c sctxV ep[0]!
        s0 := s1
        for k in ep do
          s0 := s0.addLabel c sctxV uE k
    return (s0, rLoc)
  let stateHitsNewBan := fun (st : SatState) (newBan : Array Nat) => Id.run do
    if newBan.isEmpty then return false
    let mut nb : Std.HashSet Nat := {}
    for v in newBan do
      nb := nb.insert v
    for u in [0:st.rep.size] do
      for e in st.out[u]! do
        if let .satNode v := e.target then
          if nb.contains v then return true
    return false
  let mut rootsDirty : Bool := true
  let mut prevRootCount : Nat := 0
  let mut sDistRootCount : Nat := 0
  let mut ban : Std.HashSet Nat := {}
  let mut pendingSDistBan : Array Nat := #[]
  let mut critNomRoot : Std.HashMap Nat Nat := {}
  let mut rootLocal : Array Nat := #[]
  let mut sctx : CoupledSearchCtx := sctx0
  let mut sDist : SatState := SatState.empty
  let mut sDistValid : Bool := false
  let mut sAllowInit? : Option SatState := none
  let mut prevWin? : Option (SatState × Bool × Bool × Std.HashMap Nat Nat × Array Nat) := none
  let mut lastSDistCtx : CoupledSearchCtx := sctx0
  let collectGrown := fun (sFin : SatState) (rs : Array Nat) (inR0 : Std.HashSet Nat) => Id.run do
    let mut rs := rs
    let mut inR := inR0
    let mut grown := false
    for u in [0:sFin.rep.size] do
      if (sFin.mergedInto.getD u none).isSome then continue
      let ll := sFin.labelList.getD u #[]
      for j in ll do
        if let .atom (.nom _ true) := t.nodes.getD j .top then
          if let some r := sctx0.st.nodeOf[j]? then
            if !inR.contains r && sctx0.satActive.getD r false &&
                ll.any (fun k => !(sctx0.st.labels.getD r {}).contains k) then
              rs := rs.push r; inR := inR.insert r; grown := true
    return (rs, inR, grown)
  let finalizeSat := fun (sFin : SatState) (rs : Array Nat) (rLoc : Array Nat) (banSet : Std.HashSet Nat) (inRSet : Std.HashSet Nat) (ctxFin : CoupledSearchCtx) =>
    let g := dedupNomEdges c ctxFin sFin.toLocalGraph
    Id.run do
      let mut nomToLocal : Std.HashMap Nat Nat := {}
      for u in [0:g.rep.size] do
        for j in g.labelList.getD u #[] do
          if let .atom (.nom _ true) := t.nodes.getD j .top then
            if !nomToLocal.contains j then
              nomToLocal := nomToLocal.insert j u
      let mut rep := g.rep
      let mut labels := g.labels
      let mut labelList := g.labelList
      let mut out := g.out
      let mut loops := g.loops
      let mut nomOverrides : Array (Nat × Nat) := #[]
      for i in [0:rs.size] do
        let repJ := sctx0.st.rep.getD rs[i]! 0
        let uFallback := rLoc.getD i i
        let uLoc := nomToLocal.getD repJ uFallback
        if rep.getD uLoc 0 == repJ then
          if sctx0.satActive.getD rs[i]! false || uLoc != uFallback || g.rep.size < rs.size then
            nomOverrides := nomOverrides.push (rs[i]!, uLoc)
        else
          -- `rs[i]` was merged into `uLoc` (which carries another nominal as its `rep`):
          -- emit a twin node `uTwin > uLoc` with `rep := repJ` and zero incoming edges so
          -- `nodeOfWf` (`st.rep[nodeOf[k]] == k`) and `nomCoLe` (`nomCanon uLoc == uLoc`) hold.
          let uTwin := rep.size
          rep := rep.push repJ
          labels := labels.push (labels.getD uLoc {})
          labelList := labelList.push (labelList.getD uLoc #[])
          out := out.push (out.getD uLoc #[])
          loops := loops.push (loops.getD uLoc {})
          nomOverrides := nomOverrides.push (rs[i]!, uTwin)
      let nomDeact := banSet.toArray.filter fun v => !inRSet.contains v
      return ({ rep, labels, labelList, out, loops, nomOverrides, nomDeact } : LocalGraph)
  while true do
    let mut winRes? : Option (SatState × Bool × Bool × Std.HashMap Nat Nat × Array Nat) := none
    if rootsDirty then
      -- Incremental `D`: backward closure from only the newly added roots; reached nominal nodes
      -- join `roots` and are closed in the same queue.
      let mut newBan : Array Nat := #[]
      let mut q : Array Nat := #[]
      for i in [prevRootCount:roots.size] do
        let r := roots[i]!
        if sctx0.satActive.getD r false && !ban.contains r then
          ban := ban.insert r; newBan := newBan.push r; q := q.push r
      let mut h := 0
      while h < q.size do
        let cur := q[h]!
        h := h + 1
        let users := sctx0.ctx.stNomUsers.getD cur #[]
        let preds := (sctx0.st.inn.getD cur #[]).map (·.2)
        for v in users ++ preds do
          if v != cur && sctx0.satActive.getD v false && !ban.contains v then
            ban := ban.insert v; newBan := newBan.push v; q := q.push v
            if isNomNode v && !inR.contains v then
              roots := roots.push v; inR := inR.insert v
      for v in newBan do
        pendingSDistBan := pendingSDistBan.push v
      -- Fast path: warm-start directly from the previous round's completed `SatState` if no edge
      -- targets a newly banned saturation node. Falls back to `sDist` on any clash or incomplete.
      let mut warmHit? : Option (SatState × Bool × Bool × Std.HashMap Nat Nat × Array Nat) := none
      if let some (sWin, wDist, wNf, wCritNom, wRootLoc) := prevWin? then
        prevWin? := none
        if !stateHitsNewBan sWin newBan then
          let addedRoots := roots.size - prevRootCount
          let (sW, wCrit', wLoc', newAlloc, warmOk) := Observability.timed "coupled.crit_abox.warm_s" (fun _ => Id.run do
            let mut st := sWin
            let mut wc := wCritNom
            let mut wl := wRootLoc
            let mut nAlloc := 0
            let wCtx0 : CoupledSearchCtx := { sctx0 with
              critNomRoot := wc, graftBan := ban, distinctNoms := wDist, nodeFirst := wNf,
              maxLocalNodes := max maxNodes (roots.size + 4096) }
            for i in [prevRootCount:roots.size] do
              let r := roots[i]!
              let repJ := sctx0.st.rep.getD r 0
              let existing? := (st.nomNodes.getD repJ #[]).find? fun u =>
                u < st.rep.size && (st.mergedInto.getD u none).isNone
              match existing? with
              | some u0 =>
                let u := st.findRoot u0
                wc := wc.insert r u
                wl := wl.push u
                for k in sctx0.st.labelList.getD r #[] do
                  st := st.addLabel c wCtx0 u k
                  if st.clashed then return (st, wc, wl, nAlloc, false)
                for ρ in sctx0.st.loops.getD r {} do
                  st := st.addLoop wCtx0 u ρ
                  if st.clashed then return (st, wc, wl, nAlloc, false)
              | none =>
                let (u, st1) := initRootNode wCtx0 st r
                nAlloc := nAlloc + 1
                wc := wc.insert r u
                wl := wl.push u
                st := st1
                if st.clashed then return (st, wc, wl, nAlloc, false)
            return (st, wc, wl, nAlloc, true))
            (fun r => [("roots", .nat roots.size), ("added_roots", .nat addedRoots),
                       ("new_alloc", .nat r.2.2.2.1), ("ok", .bool r.2.2.2.2),
                       ("qsize", .nat r.1.labelQueue.size)])
          if warmOk then
            let wCtx : CoupledSearchCtx := { sctx0 with
              critNomRoot := wCrit', graftBan := ban, distinctNoms := wDist, nodeFirst := wNf,
              maxLocalNodes := max maxNodes (roots.size + 4096) }
            let (resW, _whyW) := Observability.timed "coupled.crit_abox.warm_round" (fun _ => Id.run do
              let sPrep := if newAlloc > 0 || sW.qHead < sW.labelQueue.size then
                seedCritNomEdges wCtx sW
              else sW
              if sPrep.clashed then return (SatCritRes.clashed, "seed")
              match (searchSatAuxCrit c wCtx {} true bud sPrep 2).1 with
              | .sat sNew => return (SatCritRes.sat sNew, "sat")
              | .clashed => return (SatCritRes.clashed, "search")
              | .incomplete => return (SatCritRes.incomplete, "incomplete"))
              (fun r => [("roots", .nat roots.size), ("budget", .nat bud), ("result", .str r.2)])
            if let .sat sNew := resW then
              warmHit? := some (sNew, wDist, wNf, wCrit', wLoc')
      if let some hit := warmHit? then
        winRes? := some hit
        prevRootCount := roots.size
        rootsDirty := false
      else
        let canExtend := sDistRootCount > 0 && sDistValid && !sDist.clashed && !stateHitsNewBan sDist pendingSDistBan
        if canExtend then
          -- Reuse `sDist` with RC = 1 so new root allocations and propagation mutate in place.
          let mut sBase := sDist
          sDist := SatState.empty
          sAllowInit? := none
          critNomRoot := lastSDistCtx.critNomRoot
          let baseNodes := sBase.rep.size
          let addedRoots := roots.size - sDistRootCount
          for i in [sDistRootCount:roots.size] do
            let r := roots[i]!
            let u := baseNodes + (i - sDistRootCount)
            critNomRoot := critNomRoot.insert r u
          sctx := { sctx0 with critNomRoot, graftBan := ban, maxLocalNodes := max maxNodes (roots.size + 4096) }
          let (sBase', rLoc) := Observability.timed "coupled.crit_abox.init_s" (fun _ => Id.run do
            let mut st := sBase
            let mut rLoc := rootLocal
            for i in [sDistRootCount:roots.size] do
              let (u, st1) := initRootNode sctx st roots[i]!
              rLoc := rLoc.push u
              st := st1
            return (st, rLoc)) (fun sr => [("roots", .nat roots.size), ("added_roots", .nat addedRoots),
                                            ("incremental", .bool true), ("qsize", .nat sr.1.labelQueue.size)])
          sBase := sBase'
          rootLocal := rLoc
          if sBase.clashed then return none
          sDist := Observability.timed "coupled.crit_abox.seed_dist"
            (fun _ => seedCritNomEdges { sctx with distinctNoms := true } sBase)
            (fun sd => [("roots", .nat roots.size), ("incremental", .bool true),
                        ("clashed", .bool sd.clashed), ("qsize", .nat sd.labelQueue.size),
                        ("nodes", .nat sd.rep.size)])
          sDistValid := !sDist.clashed
          if sDist.clashed then distDead := true
          sAllowInit? := if !sDist.clashed then some sDist else none
        else
          critNomRoot := {}
          for i in [0:roots.size] do
            critNomRoot := critNomRoot.insert roots[i]! i
          sctx := { sctx0 with critNomRoot, graftBan := ban, maxLocalNodes := max maxNodes (roots.size + 4096) }
          sDist := SatState.empty
          sAllowInit? := none
          let (sFresh, rLoc) := Observability.timed "coupled.crit_abox.init_s" (fun _ =>
            buildFreshInitState sctx roots)
            (fun sr => [("roots", .nat roots.size), ("added_roots", .nat (roots.size - sDistRootCount)),
                        ("incremental", .bool false), ("qsize", .nat sr.1.labelQueue.size)])
          rootLocal := rLoc
          -- Rebuild `critNomRoot` from actual allocated indices in case anything shifted.
          critNomRoot := {}
          for i in [0:roots.size] do
            critNomRoot := critNomRoot.insert roots[i]! rootLocal[i]!
          sctx := { sctx with critNomRoot }
          if sFresh.clashed then return none
          -- Move `sFresh` with RC = 1 into `seedCritNomEdges` (no CoW copy of the root state).
          sDist := Observability.timed "coupled.crit_abox.seed_dist"
            (fun _ => seedCritNomEdges { sctx with distinctNoms := true } sFresh)
            (fun sd => [("roots", .nat roots.size), ("incremental", .bool false),
                        ("clashed", .bool sd.clashed), ("qsize", .nat sd.labelQueue.size),
                        ("nodes", .nat sd.rep.size)])
          sDistValid := !sDist.clashed
          if sDist.clashed then distDead := true
          sAllowInit? := if !sDist.clashed then some sDist else none
        lastSDistCtx := sctx
        sDistRootCount := roots.size
        pendingSDistBan := #[]
        prevRootCount := roots.size
        rootsDirty := false
    else
      sctx := { sctx with maxLocalNodes := max maxNodes (roots.size + 4096) }
    match winRes? with
    | some (sNew, wDist, wNf, wCrit, wLoc) =>
      let (rs', inR', grown) := collectGrown sNew roots inR
      roots := rs'; inR := inR'
      if grown then
        prevWin? := some (sNew, wDist, wNf, wCrit, wLoc)
        dead := Array.replicate variants.size false
        rootsDirty := true
      else
        let wCtx : CoupledSearchCtx := { sctx0 with
          critNomRoot := wCrit, graftBan := ban, distinctNoms := wDist, nodeFirst := wNf,
          maxLocalNodes := max maxNodes (roots.size + 4096) }
        return some (finalizeSat sNew roots wLoc ban inR wCtx)
    | none =>
      -- Four search variants at this budget, first success wins: keep named individuals distinct
      -- (preferred: per-class queries run against this model) or allow identifications, each
      -- rule-first or node-first. If any `distinctNoms` variant clashes, skip all `distinctNoms`
      -- variants for the rest of the search (growing `roots` only adds constraints).
      let (res, winMeta?, dead', distDead', sAllowInit', _why) := Observability.timed "coupled.crit_abox.round" (fun _ => Id.run do
        let mut why : Array String := #[]
        let mut allowClashed := true
        let mut d := dead
        let mut dd := distDead
        let mut sAllow? := sAllowInit?
        for vi in [0:variants.size] do
          let (dist, nf) := variants[vi]!
          if d[vi]! || (dist && dd) then continue
          let mut sStart := sDist
          if !dist then
            match sAllow? with
            | some sa => sStart := sa
            | none =>
              let (sFresh, _) := buildFreshInitState sctx roots
              let sa := if sFresh.clashed then sFresh
                else seedCritNomEdges { sctx with distinctNoms := false } sFresh
              sAllow? := some sa
              sStart := sa
          if sStart.clashed then
            why := why.push s!"v{vi}:seed"
            d := d.set! vi true
            if dist then dd := true
            continue
          match (searchSatAuxCrit c { sctx with distinctNoms := dist, nodeFirst := nf } {} true bud sStart 2).1 with
          | SatCritRes.sat sNew => return (SatCritRes.sat sNew, some (dist, nf), d, dd, sAllow?, why)
          | SatCritRes.clashed =>
            why := why.push s!"v{vi}:search"
            d := d.set! vi true
            if dist then dd := true
          | SatCritRes.incomplete =>
            why := why.push s!"v{vi}:incomplete"
            if !dist then allowClashed := false
        return (if allowClashed then SatCritRes.clashed else SatCritRes.incomplete, none, d, dd, sAllow?, why))
        (fun r => [("roots", .nat roots.size), ("budget", .nat bud), ("level", .nat lvl),
                   ("variants", .str (String.intercalate "," r.2.2.2.2.2.toList)),
                   ("dist_start_clashed", .bool sDist.clashed),
                   ("result", .str (match r.1 with | .sat _ => "sat" | .clashed => "clashed" | .incomplete => "incomplete"))])
      dead := dead'
      distDead := distDead'
      sAllowInit? := sAllowInit'
      match res with
      | .clashed => return none
      | .incomplete =>
        if lvl ≥ levels then return none
        lvl := lvl + 1
        maxNodes := maxNodes * 2
        bud := bud * 4
      | .sat sNew =>
        -- Active nominal nodes whose local copies carry extra labels must be overridden too.
        let (rs', inR', grown) := collectGrown sNew roots inR
        roots := rs'; inR := inR'
        if grown then
          let (wDist, wNf) := winMeta?.getD (true, false)
          prevWin? := some (sNew, wDist, wNf, critNomRoot, rootLocal)
          dead := Array.replicate variants.size false
          rootsDirty := true
        else
          return some (finalizeSat sNew roots rootLocal ban inR sctx)
  return none


end Sabrina.OWL2.SatGraph.Coupled
