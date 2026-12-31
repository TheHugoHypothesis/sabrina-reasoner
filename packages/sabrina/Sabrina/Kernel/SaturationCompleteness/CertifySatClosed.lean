import Sabrina.Kernel.SaturationCompleteness.CertifyLabels
import Sabrina.Kernel.SaturationCompleteness.TreeChains

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

/-- Fast existential closure check: iterates over the source node's `labelList` via `existByRF`
    when it is smaller than `existByRole[r]`, avoiding O(|active| * |existByRole[r]|) scans on
    reflexive roles like `part_of`. -/
@[inline] def checkExistSat (existByRole : Std.HashMap Nat (Array (Nat × Nat)))
    (existByRF : Std.HashMap (Nat × Nat) (Array Nat))
    (r : Nat) (srcLL : Array Nat) (srcLab dstLab : Std.HashSet Nat) : Bool :=
  let exR := existByRole.getD r #[]
  if exR.isEmpty then true
  else if srcLL.size < exR.size then
    srcLL.all fun f => (existByRF.getD (r, f) #[]).all dstLab.contains
  else
    exR.all fun fk => !srcLab.contains fk.1 || dstLab.contains fk.2

/-- Indexes of the positive subterms `posSet` of the TBox: conjunctions by left side, disjunctions by
    either side, existentials by role and by role and filler, and existentials on roles in chains. -/
def tboxMaps (t : Table) (toldMap : Std.HashMap Nat (Array Nat)) (posSet affSet : Std.HashSet Nat) :
    Std.HashMap Nat (Array (Nat × Nat)) × Std.HashMap Nat (Array Nat) ×
      Std.HashMap Nat (Array (Nat × Nat)) × Std.HashMap (Nat × Nat) (Array Nat) ×
      Array (Nat × Nat × Nat) :=
  let inner := innerParts t posSet
  posSet.fold (init := (({} : Std.HashMap Nat (Array (Nat × Nat))),
      ({} : Std.HashMap Nat (Array Nat)), ({} : Std.HashMap Nat (Array (Nat × Nat))),
      ({} : Std.HashMap (Nat × Nat) (Array Nat)), (#[] : Array (Nat × Nat × Nat))))
    fun (cM, dM, eM, eRF, chE) k =>
      if k < t.nodes.size then
        match t.nodes.getD k .top with
        | .conj l r => (mapPush cM l (r, k), dM, eM, eRF, chE)
        | .disj l r => (cM, mapPush (mapPush dM l k) r k, eM, eRF, chE)
        | .some r f | .min 1 r f =>
          let needs := existNeeds toldMap inner affSet r k
          (cM, dM, needs.foldl (fun m k => mapPush m r (f, k)) eM, needs.foldl (fun m k => mapPush m (r, f) k) eRF, if affSet.contains r then chE.push (k, r, f) else chE)
        | _ => (cM, dM, eM, eRF, chE)
      else (cM, dM, eM, eRF, chE)

/-- Sub-checker 7: all 6 TBox antecedent closure fields of `SatClosed` in O(|active| + |posSet| + |tbox|).
    When `rt? = some rt`, verifies chain-affected antecedent existentials with tree-exact
    `checkTreeChainExistAuto` instead of collapsed `checkChainExistAuto`. -/
def certTBox (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (posSet affSet : Std.HashSet Nat) (auto? : Option RoleAuto) (nomTbl : NomCanonTable)
    (rt? : Option RTTable := none) : Bool :=
  let t := c.table
  let toldMap : Std.HashMap Nat (Array Nat) :=
    c.tbox.foldl (init := {}) fun m e => mapPush m e.1 e.2
  let toldMapOk := c.tbox.all fun e => (toldMap.getD e.1 #[]).contains e.2
  let (conjByL, disjByArg, existByRole, existByRF, chainExistTriples) :=
    tboxMaps t toldMap posSet affSet
  let conjSet := mapArrSet conjByL
  let disjSet := mapArrSet disjByArg
  let existSet := mapArrSet existByRole
  let chExistSet := arrayContainsSetC chainExistTriples
  let inner := innerParts t posSet
  let posMapsOk := allHashSet posSet fun k =>
    if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r => conjSet.contains (l, (r, k))
      | .disj l r => disjSet.contains (l, k) && disjSet.contains (r, k)
      | .some r f | .min 1 r f =>
        (existNeeds toldMap inner affSet r k).all (fun k => existSet.contains (r, (f, k)) && (existByRF.getD (r, f) #[]).contains k) &&
        (!affSet.contains r || chExistSet.contains (k, r, f))
      | .atom (.nom _ true) =>
        match st.nodeOf[k]? with | some r => isActive st crit r | none => false
      | _ => true
    else true
  let selfByRole : Std.HashMap Nat (Array Nat) := Id.run do
    let mut m : Std.HashMap Nat (Array Nat) := {}
    for k in [0:t.nodes.size] do
      if let .atom (.self r true) := t.nodes.getD k .top then
        if let some ρ := t.lookupRole r then m := mapPush m ρ k
    return m
  let selfMapOk := allRange t.nodes.size fun k =>
    match t.nodes.getD k .top with
    | .atom (.self r true) =>
      match t.lookupRole r with | some ρ => (selfByRole.getD ρ #[]).contains k | none => true
    | _ => true
  let chainAutoOk := match auto? with
    | some auto =>
      match rt? with
      | some rt => checkTreeChainExistAuto c ix st crit auto nomTbl rt chainExistTriples
      | none => checkChainExistAuto ix st crit auto nomTbl chainExistTriples
    | none => true
  let nodesOk := parAllRangeC st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let lab := st.labels.getD v {}
      let ll := st.labelList.getD v #[]
      let edges := st.out.getD v #[]
      let inc := st.inn.getD v #[]
      let loops := st.loops.getD v {}
      let lblRules := ll.all fun a =>
        (toldMap.getD a #[]).all lab.contains &&
        (conjByL.getD a #[]).all (fun rk => !lab.contains rk.1 || lab.contains rk.2) &&
        (disjByArg.getD a #[]).all lab.contains
      let loopRules := allHashSet loops fun ρ =>
        (selfByRole.getD ρ #[]).all lab.contains &&
        (ix.superRoles.getD ρ #[]).all fun r =>
          checkExistSat existByRole existByRF r ll lab lab
      let outRules := edges.all fun e =>
        let lw := st.labels.getD e.target {}
        let lwLL := st.labelList.getD e.target #[]
        (ix.superRoles.getD e.role #[]).all fun r =>
          checkExistSat existByRole existByRF r lwLL lw lab
      let innRules := inc.all fun p =>
        let lu := st.labels.getD p.2 {}
        let luAct := isActive st crit p.2
        let luLL := st.labelList.getD p.2 #[]
        (ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).all fun r =>
          affSet.contains r ||
          if luAct then checkExistSat existByRole existByRF r luLL lu lab
          else (existByRole.getD r #[]).all fun fk => !lu.contains fk.1 || lab.contains fk.2
      let chainRules := match auto? with
        | some _ => true
        | none =>
          (edges.isEmpty && inc.isEmpty && loops.isEmpty) ||
          chainExistTriples.all fun krf => lab.contains krf.1
      lblRules && loopRules && outRules && innRules && chainRules
  toldMapOk && posMapsOk && selfMapOk && chainAutoOk && nodesOk

/-- Sub-checker 8: ABox consistency & assertion closure (`aboxLabels`, `aboxDiffInds`, `aboxNegObj`). -/
def certABox (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) : Bool :=
  let t := c.table
  let labelsOk := (aboxSeeds p).labels.all fun ac =>
    match t.lookup (.nom ac.1 true), t.lookup ac.2 with
    | some j, some l =>
      match st.nodeOf[j]? with
      | some v => isActive st crit v && (st.labels.getD v {}).contains l
      | none => false
    | _, _ => false
  let diffOk := p.diffInds.all fun ab =>
    match t.lookup (.nom ab.1 true), t.lookup (.nom ab.2 true) with
    | some ja, some jb =>
      match st.nodeOf[ja]?, st.nodeOf[jb]? with
      | some va, some vb =>
        isActive st crit va && isActive st crit vb && !(st.labels.getD va {}).contains jb
      | _, _ => false
    | _, _ => false
  let negObjOk := p.negObjAssertions.isEmpty ||
    (p.negObjAssertions.all fun rab =>
      match t.lookup (.nom rab.2.1 true), t.lookup (.nom rab.2.2 true), t.lookupRole (rab.1, false) with
      | some ja, some jb, some ρ =>
        !affSet.contains ρ &&
        match st.nodeOf[ja]?, st.nodeOf[jb]? with
        | some va, some vb =>
          let invρ := ix.inverse.getD ρ ρ
          isActive st crit va && isActive st crit vb &&
          allHashMap st.nodeOf fun _ u =>
            if !isActive st crit u then true
            else
              let lu := st.labels.getD u {}
              let edges := st.out.getD u #[]
              (!lu.contains ja ||
                (!((st.loops.getD u {}).contains ρ && lu.contains jb) &&
                 edges.all fun e =>
                   !((ix.superRoles.getD e.role #[]).contains ρ && (st.labels.getD e.target {}).contains jb))) &&
              (!lu.contains jb ||
                edges.all fun e =>
                  !((ix.superRoles.getD e.role #[]).contains invρ && (st.labels.getD e.target {}).contains ja))
        | _, _ => false
      | _, _, _ => false)
  labelsOk && diffOk && negObjOk

/-- Check whether a conjunction antecedent `k` is refuted at `st.labels[v]` (either by an absent
    positive sub-conjunct or by a sub-conjunct whose dual is present in `st.labels[v]`). -/
def conjRefutedBool (c : CoreTBox p) (st : State) (v : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if decide (k < c.table.concepts.size) &&
       !isUnsupportedAntecedent c.table (k + 1) k &&
       !(st.labels.getD v {}).contains k then true
    else if (match c.table.lookup (c.concept k).dual with
        | some nk => (st.labels.getD v {}).contains nk
        | none => false) then true
    else if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r => conjRefutedBool c st v fuel l || conjRefutedBool c st v fuel r
      | _ => false
    else false

/-- `conjRefutedBool` with per-concept unsupported flags and dual ids precomputed. -/
def conjRefutedBoolFast (c : CoreTBox p) (unsupArr : Array Bool)
    (dualArr : Array (Option Nat)) (lab : Std.HashSet Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if decide (k < c.table.concepts.size) && !unsupArr.getD k true && !lab.contains k then true
    else if containsOpt lab (dualArr.getD k none) then true
    else if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r => conjRefutedBoolFast c unsupArr dualArr lab fuel l ||
          conjRefutedBoolFast c unsupArr dualArr lab fuel r
      | _ => false
    else false

def mkUnsupArr (c : CoreTBox p) : Array Bool :=
  Array.ofFn (n := c.table.concepts.size) fun i => isUnsupportedAntecedent c.table (i.1 + 1) i.1

def mkDualArr (c : CoreTBox p) : Array (Option Nat) :=
  Array.ofFn (n := c.table.concepts.size) fun i => c.table.lookup (c.concept i.1).dual

/-- A supported positive conjunct of `k` (descending through conjunctions): wherever it is
    missing, `k` is refuted. -/
def conjKey (c : CoreTBox p) (ua : Array Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
    if decide (k < c.table.concepts.size) && !ua.getD k true then some k
    else if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r =>
        match conjKey c ua fuel l with
        | some key => some key
        | none => conjKey c ua fuel r
      | _ => none
    else none

/-- Sub-checker 7b reusing a precomputed, verified `dualArr`. -/
def certTBoxAnteD (c : CoreTBox p) (st : State) (crit : Array Bool)
    (dualArr : Array (Option Nat)) : Bool :=
  let t := c.table
  let unsup : Array (Nat × Nat) :=
    c.tbox.filter fun e => isUnsupportedAntecedent t (t.nodes.size + 1) e.1
  if unsup.isEmpty then true
  else
    let ua := mkUnsupArr c
    let keyOf : Array (Option Nat) := unsup.map fun e => conjKey c ua (t.nodes.size + 1) e.1
    let byKey : Std.HashMap Nat (Array Nat) :=
      (Array.range keyOf.size).foldl (fun m i => match keyOf[i]! with
        | some k => m.alter k fun o => some ((o.getD #[]).push i)
        | none => m) {}
    let noKey : Array Nat := (Array.range keyOf.size).filter fun i => keyOf[i]! == none
    let indexOk := allRange keyOf.size fun i =>
      match keyOf[i]? with
      | some (some k) => (byKey.getD k #[]).contains i
      | some none => noKey.contains i
      | none => true
    indexOk &&
    parAllRangeC st.rep.size fun v =>
      if !isActive st crit v then true
      else
        let lab := st.labels.getD v {}
        let entryOk := fun (i : Nat) =>
          match unsup[i]? with
          | none => true
          | some e => lab.contains e.2 || conjRefutedBoolFast c ua dualArr lab (t.nodes.size + 1) e.1
        noKey.all entryOk &&
        (st.labelList.getD v #[]).all fun k => (byKey.getD k #[]).all entryOk

/-- Sub-checker 7b: `tboxAnteHandled` (non-positive TBox antecedents are either satisfied
    by their RHS or refuted by a missing positive conjunct on every active node). Antecedents are
    bucketed by their `conjKey`; a node only examines the buckets of its own labels (any other
    keyed antecedent misses its key there) plus the keyless antecedents. -/
def certTBoxAnte (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  certTBoxAnteD c st crit (mkDualArr c)

def certRoleAutoOpt (c : CoreTBox p) (ix : CoreTBox.Index) : Option RoleAuto :=
  if p.chains.isEmpty then none
  else
    match RoleAuto.build c ix with
    | some auto => if certifyRoleAuto c auto then some auto else none
    | none => none

def parAnd5 (large : Bool) (f1 f2 f3 f4 f5 : Unit → Bool) : Bool :=
  if !large then f1 () && f2 () && f3 () && f4 () && f5 ()
  else
    let t1 := Task.spawn f1
    let t2 := Task.spawn f2
    let t3 := Task.spawn f3
    let t4 := Task.spawn f4
    let t5 := Task.spawn f5
    t1.get && t2.get && t3.get && t4.get && t5.get

/-- Executable O(|active graph|) verifier for `SatClosed c st crit` reusing precomputed
    `posSet`, `affSet`, `auto?`, `nomTbl`, externally verified `visByPair`, and externally
    verified `dualArr` (skipping redundant `t.lookup (c.concept _).dual` calls in
    `certLabelsBasic`, `certLabelsChainMaxNodes`, and `certTBoxAnte`). -/
def certifySatClosedWithVisD (c : CoreTBox p) (st : State) (crit : Array Bool)
    (posSet : Std.HashSet Nat) (affSet : Std.HashSet Nat)
    (auto? : Option RoleAuto) (nomTbl : NomCanonTable)
    (visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)))
    (dualArr : Array (Option Nat)) : Bool :=
  let ix := c.index
  parAnd5 (decide (st.rep.size ≥ 2048))
    (fun () =>
      certSizesAndNodes c st crit &&
      certEdges c st crit)
    (fun () =>
      certLoopsAndChars c ix st crit affSet &&
      certLabelsBasicD c ix st crit affSet dualArr)
    (fun () =>
      certLabelsChainMaxNodesD c ix st crit affSet auto? nomTbl visByPair dualArr)
    (fun () =>
      certNominals c ix st crit &&
      certData c st crit posSet)
    (fun () =>
      certTBox c ix st crit posSet affSet auto? nomTbl &&
      certTBoxAnteD c st crit dualArr &&
      certABox c ix st crit affSet &&
      certKeys c ix st crit affSet)

/-- Executable O(|active graph|) verifier for `SatClosed c st crit` reusing precomputed
    `posSet`, `affSet`, `auto?`, `nomTbl`, and optional `visByPair?` (verified by the caller).
    On large graphs (`st.rep.size ≥ 2048`), independent closure checks run concurrently via
    `Task.spawn` (kernel-definitionally equal to the sequential conjunction). -/
def certifySatClosedWith (c : CoreTBox p) (st : State) (crit : Array Bool)
    (posSet : Std.HashSet Nat) (affSet : Std.HashSet Nat)
    (auto? : Option RoleAuto) (nomTbl : NomCanonTable)
    (visByPair? : Option (Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))) := none) : Bool :=
  let ix := c.index
  parAnd5 (decide (st.rep.size ≥ 2048))
    (fun () =>
      certSizesAndNodes c st crit &&
      certEdges c st crit)
    (fun () =>
      certLoopsAndChars c ix st crit affSet &&
      certLabelsBasic c ix st crit affSet)
    (fun () =>
      certLabelsChainMax c ix st crit affSet auto? nomTbl visByPair?)
    (fun () =>
      certNominals c ix st crit &&
      certData c st crit posSet)
    (fun () =>
      certTBox c ix st crit posSet affSet auto? nomTbl &&
      certTBoxAnte c st crit &&
      certABox c ix st crit affSet &&
      certKeys c ix st crit affSet)

/-- Tree-exact variant of `certifySatClosedWith`, reusing a verified `RTTable` and a shared
    `dualArr` across `certLabelsBasicD`, `certLabelsTreeChainMaxNodesD`, and `certTBoxAnteD`. -/
def certifySatClosedTreeWith (c : CoreTBox p) (st : State) (crit : Array Bool)
    (posSet : Std.HashSet Nat) (affSet : Std.HashSet Nat)
    (auto : RoleAuto) (nomTbl : NomCanonTable) (rt : RTTable) : Bool :=
  let ix := c.index
  let dualArr := mkDualArr c
  let visByPair := buildTreeChainAllVis c ix st crit affSet auto nomTbl rt
  parAnd5 (decide (st.rep.size ≥ 2048))
    (fun () =>
      certSizesAndNodes c st crit &&
      certEdges c st crit)
    (fun () =>
      certLoopsAndChars c ix st crit affSet &&
      certLabelsBasicD c ix st crit affSet dualArr)
    (fun () =>
      certTreeChainAllVisOk c ix st crit auto nomTbl rt visByPair &&
      certLabelsTreeChainMaxNodesD c ix st crit affSet auto nomTbl visByPair dualArr)
    (fun () =>
      certNominals c ix st crit &&
      certData c st crit posSet)
    (fun () =>
      certTBox c ix st crit posSet affSet (some auto) nomTbl (some rt) &&
      certTBoxAnteD c st crit dualArr &&
      certABox c ix st crit affSet &&
      certKeys c ix st crit affSet)

/-- Executable O(|active graph|) verifier for `SatClosed c st crit`.
    Uses tree-exact 2-way chain closure (`RTTable` + 1-bit `Up`/`Down` direction) whenever a
    certified `RoleAuto` is present and `RTTable` stays within `rtPairCap`, falling back cleanly
    to the collapsed checker otherwise.
    On large graphs (`st.rep.size ≥ 2048`), independent closure checks run concurrently via
    `Task.spawn` (kernel-definitionally equal to the sequential conjunction). -/
def certifySatClosed (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  let ix := c.index
  let posSet := posSubtermSet c
  let affSet := chainRoles c ix
  let auto? := certRoleAutoOpt c ix
  let nomTbl : NomCanonTable :=
    match auto? with
    | some _ => buildNomCanonTable c st crit
    | none => { canonArr := #[], members := #[] }
  let nomTblOk :=
    match auto? with
    | some _ => checkNomCanonTable c st crit nomTbl
    | none => true
  checkPosSetClosed c posSet &&
  checkAffSetClosed c ix affSet &&
  nomTblOk &&
  match auto? with
  | some auto =>
    let rt := buildRTTable c ix st crit auto
    if !rt.overflowed then
      checkRTTable c ix st crit auto rt &&
      certifySatClosedTreeWith c st crit posSet affSet auto nomTbl rt
    else
      certifySatClosedWith c st crit posSet affSet auto? nomTbl none
  | none =>
    certifySatClosedWith c st crit posSet affSet auto? nomTbl none

/-- Diagnostic only (no proof uses it): the individual checks of `certifySatClosed`, by name. -/
def certifySatClosedParts (c : CoreTBox p) (st : State) (crit : Array Bool) : List (String × Bool) :=
  let ix := c.index
  let posSet := posSubtermSet c
  let affSet := chainRoles c ix
  let auto? := certRoleAutoOpt c ix
  let nomTbl : NomCanonTable :=
    match auto? with
    | some _ => buildNomCanonTable c st crit
    | none => { canonArr := #[], members := #[] }
  [("posSet", checkPosSetClosed c posSet), ("affSet", checkAffSetClosed c ix affSet),
   ("sizesAndNodes", certSizesAndNodes c st crit), ("edges", certEdges c st crit),
   ("loopsAndChars", certLoopsAndChars c ix st crit affSet),
   ("labelsBasic", certLabelsBasic c ix st crit affSet),
   ("nomTbl", match auto? with | some _ => checkNomCanonTable c st crit nomTbl | none => true),
   ("labelsChainMax", certLabelsChainMax c ix st crit affSet auto? nomTbl),
   ("nominals", certNominals c ix st crit), ("data", certData c st crit posSet),
   ("tbox", certTBox c ix st crit posSet affSet auto? nomTbl),
   ("tboxAnte", certTBoxAnte c st crit), ("abox", certABox c ix st crit affSet),
   ("keys", certKeys c ix st crit affSet)]

/-- Diagnostic only (no proof uses it): report why `certLabelsChainMax` fails. -/
def certLabelsChainMaxFailures (c : CoreTBox p) (st : State) (crit : Array Bool)
    (limit : Nat := 10) : Array (Nat × String) := Id.run do
  let ix := c.index
  let t := c.table
  let n := st.rep.size
  let affSet := chainRoles c ix
  let auto? := certRoleAutoOpt c ix
  let nomTbl := match auto? with
    | some _ => buildNomCanonTable c st crit
    | none => { canonArr := #[], members := #[] }
  let visByPair := match auto? with
    | some auto => buildChainAllVis c ix st crit affSet auto nomTbl
    | none => {}
  let mut out : Array (Nat × String) := #[]
  if let some auto := auto? then
    for (pg, vis) in visByPair do
      if out.size ≥ limit then break
      let g := pg.2
      for (u, q) in vis do
        if out.size ≥ limit then break
        if auto.nullable.getD q false && !(st.labels.getD u {}).contains g then
          out := out.push (u, s!"visOk nullable g={g} q={q} rho={pg.1}")
  let tightList : Array (Array (Nat × Nat)) := Id.run do
    let mut res : Array (Array (Nat × Nat)) := Array.replicate n #[]
    for w in [0:n] do
      if isActive st crit w then
        let mut ts : Array (Nat × Nat) := #[]
        for j in st.labelList.getD w #[] do
          if let .max m s d := t.nodes.getD j .top then
            if mergeCandidates c ix st w s d == m then
              ts := ts.push (s, d)
        if !ts.isEmpty then res := res.set! w ts
    return res
  let decidedAt (w d : Nat) : Bool :=
    let lw := st.labels.getD w {}
    lw.contains d || match t.lookup (c.concept d).dual with
      | some nd => lw.contains nd
      | none => false
  for v in [0:n] do
    if out.size ≥ limit then break
    if !isActive st crit v then continue
    let lab := st.labels.getD v {}
    let edges := st.out.getD v #[]
    let loops := st.loops.getD v {}
    for j in st.labelList.getD v #[] do
      if out.size ≥ limit then break
      match t.nodes.getD j .top with
      | .all ρ' g =>
        if affSet.contains ρ' && !(edges.isEmpty && (st.inn.getD v #[]).isEmpty && loops.isEmpty) then
          if let some auto := auto? then
            let cv := nomTbl.canonArr.getD v v
            let q0 := auto.init.getD ρ' 0
            if auto.nullable.getD q0 false && !(st.labels.getD cv {}).contains g then
              out := out.push (v, s!"chainAll nullable cv={cv} rho={ρ'} g={g}")
      | .max m s d =>
        if affSet.contains s then
          out := out.push (v, s!"max affected s={s}")
        else if mergeCandidates c ix st v s d > m then
          out := out.push (v, s!"max bound mc={mergeCandidates c ix st v s d} > m={m} s={s} d={d}")
        else if loops.contains s && !decidedAt v d then
          out := out.push (v, s!"max loop undecided s={s} d={d}")
        else if edges.any (fun e => (ix.superRoles.getD e.role #[]).contains s && !decidedAt e.target d) then
          out := out.push (v, s!"max edge undecided s={s} d={d}")
      | _ => pure ()
    for e in edges do
      if out.size ≥ limit then break
      if !hasPosNomArr c st e.target then
        for (s, d) in tightList.getD e.target #[] do
          if (ix.superRoles.getD e.role #[]).contains (ix.inverse.getD s s) then
            let ok := !lab.contains d && match t.lookup (c.concept d).dual with
              | some nd => lab.contains nd
              | none => false
            if !ok then
              out := out.push (v, s!"tightParent e.role={e.role} target={e.target} s={s} d={d}")
  return out

/-- Diagnostic only (no proof uses it): mirrors `certTBox` and lists failures as
    `(node, label, rule)`; node `0` with a global rule name reports a failed global check. -/
def certTBoxFailures (c : CoreTBox p) (st : State) (crit : Array Bool) (limit : Nat := 20) :
    Array (Nat × Nat × String) := Id.run do
  let ix := c.index
  let t := c.table
  let posSet := posSubtermSet c
  let affSet := chainRoles c ix
  let auto? := certRoleAutoOpt c ix
  let toldMap : Std.HashMap Nat (Array Nat) :=
    c.tbox.foldl (init := {}) fun m e => mapPush m e.1 e.2
  let mut conjByL : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut disjByArg : Std.HashMap Nat (Array Nat) := {}
  let mut existByRole : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut chainK : Array Nat := #[]
  let mut out : Array (Nat × Nat × String) := #[]
  for k in posSet.toArray do
    if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r => conjByL := mapPush conjByL l (r, k)
      | .disj l r => disjByArg := mapPush (mapPush disjByArg l k) r k
      | .some r f | .min 1 r f =>
        existByRole := mapPush existByRole r (f, k)
        if affSet.contains r then chainK := chainK.push k
      | .atom (.nom _ true) =>
        let ok := match st.nodeOf[k]? with | some r => isActive st crit r | none => false
        if !ok then out := out.push (0, k, "posNom_inactive")
      | _ => pure ()
  if let some auto := auto? then
    let nomTbl := buildNomCanonTable c st crit
    let triples := chainK.filterMap fun k => match t.nodes.getD k .top with
      | .some r f | .min 1 r f => some (k, r, f) | _ => none
    if !checkChainExistAuto ix st crit auto nomTbl triples then out := out.push (0, 0, "chainAuto")
  for v in [0:st.rep.size] do
    if out.size ≥ limit then break
    if !isActive st crit v then continue
    let lab := st.labels.getD v {}
    for a in st.labelList.getD v #[] do
      for b in toldMap.getD a #[] do
        if !lab.contains b then out := out.push (v, b, s!"told from {a}")
      for (r, k) in conjByL.getD a #[] do
        if lab.contains r && !lab.contains k then out := out.push (v, k, s!"conj {a} {r}")
      for k in disjByArg.getD a #[] do
        if !lab.contains k then out := out.push (v, k, s!"disj from {a}")
    for e in st.out.getD v #[] do
      let lw := st.labels.getD e.target {}
      for r in ix.superRoles.getD e.role #[] do
        for (f, k) in existByRole.getD r #[] do
          if lw.contains f && !lab.contains k then
            out := out.push (v, k, s!"out exist via edge role {e.role} to {e.target} filler {f}")
    for (ρ, u) in st.inn.getD v #[] do
      let lu := st.labels.getD u {}
      for r in ix.superRoles.getD (ix.inverse.getD ρ ρ) #[] do
        if affSet.contains r then continue
        for (f, k) in existByRole.getD r #[] do
          if lu.contains f && !lab.contains k then
            out := out.push (v, k, s!"inn exist via pred {u} role {ρ} filler {f}")
    for ρ in (st.loops.getD v {}).toArray do
      for r in ix.superRoles.getD ρ #[] do
        for (f, k) in existByRole.getD r #[] do
          if lab.contains f && !lab.contains k then out := out.push (v, k, s!"loop role {ρ}")
  return out.extract 0 limit

/-- `certifySatClosed` plus the root condition at every active node: the certifier of the plain
    saturation paths, where any active node may be the root of the unravelling. -/
def certifySatClosedStrict (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  certifySatClosed c st crit &&
  let ix := c.index
  parAllRangeC st.rep.size fun v => !isActive st crit v || rootOkB c ix st crit v

end Sabrina.OWL2.SatGraph.Verification
