import Sabrina.Kernel.LocalModelCheck
import Sabrina.Kernel.RefutationCheck
import Sabrina.Kernel.SaturationGraft
import Sabrina.Engines.Coupled.Params
import Sabrina.Observability.Trace

/-! # Saturation-coupled tableau search (untrusted)

    Tableau search over the interned `CoreTBox` coupled with the global saturation, after
    Steigmiller & Glimm, *Pay-As-You-Go Description Logic Reasoning by Coupling Tableau and
    Saturation Procedures* (JAIR 54, 2015).

    Produces kernel-checkable certificates directly over `CoreTBox p` integer IDs:
    - SAT answers return a `LocalGraph` verified by `checkLocalModel`.
    - UNSAT answers return an `IntRefute` verified by `checkIntRefuteRoot`.

    Key techniques (Steigmiller & Glimm, JAIR 54, 2015; DL 2015):
    1. Saturation label transfer: copy all deterministic consequences from `st.labels[v]`
       on arrival of any concept `j` with `st.nodeOf[j]? = some v`.
    2. Saturation blocking (grafting): emit `.satNode v` edges directly onto active
       non-critical saturation nodes whenever graft checks hold.
    3. Cached completion-graph inlining (`CoupledSubGraphCache`): pre-solve directly critical
       saturation nodes once and inline their `LocalGraph`s into critical descendants.
    4. Local DAG/cycle reuse (blocking) and disjunct-choice caching.
    5. Clean proof-producing tableau (`proveUnsatCoupled`) with dependency-directed backjumping
       emitting certified `IntRefute` trees on UNSAT.
-/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-! ### 1. Precomputed Immutable Search Context (`CoupledSearchCtx`) -/

/-- Read-only search index built once per ontology and shared across parallel workers. -/
structure CoupledSearchCtx where
  ix : CoreTBox.Index
  st : State
  crit : Array Bool
  ctx : LocalCertCtx
  origNodeCount : Nat
  origNodeOf : Std.HashMap Nat Nat
  topId : Option Nat
  dualOf : Array (Option Nat)
  isDataId : Array Bool
  dataLowerArr : Array (Option (IRI × DataRange × Nat))
  tboxByLhs : Std.HashMap Nat (Array (Nat × Nat))        -- lhs ↦ #[(rhs, tboxIdx)]
  tboxByRhs : Std.HashMap Nat (Array Nat) := {}          -- rhs ↦ #[lhs] (conjunctive lhs)
  unsupEntries : Array (Nat × Nat × Array (Nat × Bool)) := #[] -- precomputed (lhs, rhs, leaves with isUnsup)
  unsupDuals : Array (Array Nat) := #[]                  -- parallel to `ctx.unsupTBox`: duals of unsupported conjuncts of `lhs`
  isPoolSafeFiller : Array Bool := #[]                   -- `f` whose `origNodeOf[f]` adds no `.all`/`.max`/`.disj`/`.nom`/neg-self beyond `topId`
  hubSatNode? : Option Nat := none                       -- largest/first non-nominal active stacked `.satNode` (for O(1) pooled-witness grafting)
  hubSatNodes : Array Nat := #[]                         -- all non-nominal active stacked hub `.satNode`s (full hub first, then partitioned slices)
  noBatchPool : Bool := false                            -- when building slice hubs, skip spawning local pool nodes in Priority 4 batch
  unsupByNegRhs : Std.HashMap Nat (Array (Nat × Nat)) := {} -- ¬rhs ↦ #[(lhs, rhs)] in `unsupTBox`
  unsupAllByNegFiller : Std.HashMap Nat (Array (Nat × Nat × Nat)) := {} -- ¬g ↦ #[(lhs, rhs, ρ)] where rhs = ∀ρ.g in `unsupTBox`
  tboxAllByNegFiller : Std.HashMap Nat (Array (Nat × Nat)) := {} -- ¬g ↦ #[(lhs, ρ)] where lhs ⊑ ∀ρ.g is a supported TBox axiom with dual(lhs) interned
  tboxConjByNegRhs : Std.HashMap Nat (Array (Nat × Array Nat)) := {} -- ¬rhs ↦ #[(rhs, leaves)] for supported conjunctive TBox
  isNegRhs : Array Bool := #[]                           -- true iff `k` is a key of `unsupByNegRhs`, `unsupAllByNegFiller`, `tboxAllByNegFiller`, or `tboxConjByNegRhs`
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
  objAssByTgt : Std.HashMap Nat (Array (Nat × Nat × Nat)) := {} -- jb ↦ #[(r, ja, idx)]
  negObjByRole : Std.HashMap Nat (Array (Nat × Nat × Nat)) -- r ↦ #[(ja, jb, idx)]
  dataAssByNom : Std.HashMap Nat (Array (Nat × Nat × Bool)) -- ja ↦ #[(jd, idx, isNeg)]
  satActive : Array Bool                                 -- isActiveB st crit v
  -- Precomputed per-sat-node backward-universal list `(ρ', g')` for fast graft checks
  satBackAlls : Array (Std.HashMap Nat (Array Nat))
  satChainInByRole : Array (Std.HashMap Nat (Array (Nat × Nat × Nat))) := #[] -- v ↦ (stepRole ↦ #[(ρ', g', q')])
  hasAnyNom : Bool := false
  /-- Cap on local completion-graph nodes per query. Not ontology-tuned: `searchSatCoupled` doubles it
      (and quadruples the call budget) each time a query ends `.incomplete`. -/
  maxLocalNodes : Nat := 96
  -- An unmet at-least is witnessed by its shortfall only (existing witnesses count); the
  -- fallback search witnesses the full count instead.
  minShortfall : Bool := true
  /-- O(1) lookup `(role, filler) ↦ existConceptIds` from `ctx.existByRole`. -/
  existByRoleFiller : Std.HashMap (Nat × Nat) (Array Nat) := {}
  /-- Fast filter: `true` iff concept ID `j` appears as a filler in any `ctx.existByRole` entry. -/
  hasExistFiller : Array Bool := #[]
  /-- Precomputed `isUnsupportedAntecedent c.table (k + 1) k` for each concept ID `k`. -/
  isUnsupArr : Array Bool := #[]
  /-- Precomputed `true` iff concept ID `j` is `.all ρ' _` with `ctx.affSet.contains ρ'`. -/
  isAffAllArr : Array Bool := #[]
  -- `j` drives chain propagation: an affected `.all`, or a filler with accepting states.
  chainRel : Array Bool := #[]
  -- `role` (or its inverse) appears on a transition of `ctx.auto?`.
  chainEdgeRole : Array Bool := #[]
  -- `j` is a search obligation: `.disj`, `.max`, `.some` or `.min`.
  isObl : Array Bool := #[]
  /-- For each saturation node `v < origNodeCount`, the labels `k ∈ L(v)` whose own node's label
      `L(origNodeOf[k])` is not contained in `L(v)`. Transferring `L(v)` into a local node already
      transfers `L(origNodeOf[k])` for every other `k ∈ L(v)`, so those need no transfer of their
      own (search only; answers are checked independently). -/
  satTransferOpen : Array (Std.HashSet Nat) := #[]
  /-- Critical-ABox search only (`buildCritABoxModel`): critical nominal saturation node `r` ↦ its
      local root. A local node reaching such a nominal is synchronised with the root instead of
      clashing; the resulting graph is certified as a whole by the caller. -/
  critNomRoot : Std.HashMap Nat Nat := {}
  -- Treat a second positive nominal on a node (identifying two individuals) as a clash.
  distinctNoms : Bool := false
  -- Critical-ABox search: handle every rule on one node before the next, newest node first
  -- (otherwise each rule kind over all nodes, as in the per-class search).
  nodeFirst : Bool := false
  /-- Critical-ABox search only: saturation nodes the graft will deactivate (no `.satNode` edges). -/
  graftBan : Std.HashSet Nat := {}

private def mapPushArr {α β : Type} [BEq α] [Hashable α]
    (m : Std.HashMap α (Array β)) (k : α) (v : β) : Std.HashMap α (Array β) :=
  m.alter k fun old => some ((old.getD #[]).push v)

/-- Exceptions to label-transfer closure (`CoupledSearchCtx.satTransferOpen`), computed in parallel. -/
def buildSatTransferOpen (st : State) (nodeOf : Std.HashMap Nat Nat) (limit : Nat) :
    Array (Std.HashSet Nat) :=
  let n := min limit st.rep.size
  let one (v : Nat) : Std.HashSet Nat := Id.run do
    let lv := st.labels.getD v {}
    let mut out : Std.HashSet Nat := {}
    for k in st.labelList.getD v #[] do
      if let some w := nodeOf[k]? then
        if w < n && w != v && !(st.labelList.getD w #[]).all lv.contains then
          out := out.insert k
    return out
  let chunk := max 512 ((n + 127) / 128)
  let nChunks := (n + chunk - 1) / chunk
  let tasks := (List.range nChunks).map fun i => Task.spawn fun _ => Id.run do
    let lo := i * chunk
    let hi := min n (lo + chunk)
    let mut out : Array (Std.HashSet Nat) := Array.mkEmpty (hi - lo)
    for v in [lo:hi] do out := out.push (one v)
    return out
  tasks.foldl (fun acc t => acc ++ t.get) (Array.mkEmpty n)

/-- Build the read-only `CoupledSearchCtx` once per ontology.
    When `st` has a shared model stacked on top of the original saturation `origSt`, pass
    `origNodeCount? := some origSt.rep.size` and `origNodeOf? := some origSt.nodeOf` so
    saturation label transfer only copies necessary consequences from `origSt`, while
    `.satNode` witness grafting uses all active nodes of `st`. -/
def buildCoupledSearchCtx (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (ctx : LocalCertCtx)
    (origNodeCount? : Option Nat := none)
    (origNodeOf? : Option (Std.HashMap Nat Nat) := none) : CoupledSearchCtx := Id.run do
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
  let mut tboxByRhs : Std.HashMap Nat (Array Nat) := {}
  for idx in [0:c.tbox.size] do
    let (lhs, rhs) := c.tbox[idx]!
    tboxByLhs := mapPushArr tboxByLhs lhs (rhs, idx)
    if let .conj .. := t.nodes.getD lhs .top then
      tboxByRhs := mapPushArr tboxByRhs rhs lhs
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
  let mut objAssByTgt : Std.HashMap Nat (Array (Nat × Nat × Nat)) := {}
  for idx in [0:c.objAssertions.size] do
    let (r, ja, jb) := c.objAssertions[idx]!
    objAssByTgt := mapPushArr objAssByTgt jb (r, ja, idx)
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
  let mut satBackAlls : Array (Std.HashMap Nat (Array Nat)) := Array.mkEmpty n
  for v in [0:n] do
    let act := !crit.getD v false && !st.clashed.getD v false
    satActive := satActive.push act
    if act then
      let mut alls : Std.HashMap Nat (Array Nat) := {}
      for j in st.labelList.getD v #[] do
        if let .all ρ' g' := t.nodes.getD j .top then
          alls := mapPushArr alls ρ' g'
      satBackAlls := satBackAlls.push alls
    else
      satBackAlls := satBackAlls.push {}
  let mut satChainInByRole : Array (Std.HashMap Nat (Array (Nat × Nat × Nat))) := #[]
  if let some auto := ctx.auto? then
    satChainInByRole := Array.mkEmpty n
    for v in [0:n] do
      let allsV := ctx.stChainAlls.getD v #[]
      let visV := ctx.visByNode.getD v #[]
      if !satActive.getD v false || (allsV.isEmpty && visV.isEmpty) then
        satChainInByRole := satChainInByRole.push {}
      else
        let mut byRole : Std.HashMap Nat (Array (Nat × Nat × Nat)) := {}
        for (ρ', g') in allsV do
          let q0 := auto.init.getD ρ' 0
          for (a, q') in auto.step.getD q0 {} do
            byRole := mapPushArr byRole a (ρ', g', q')
        for (ρ', g', q) in visV do
          for (a, q') in auto.step.getD q {} do
            byRole := mapPushArr byRole a (ρ', g', q')
        satChainInByRole := satChainInByRole.push byRole
  let mut existByRoleFiller : Std.HashMap (Nat × Nat) (Array Nat) := {}
  let mut hasExistFiller : Array Bool := Array.replicate csz false
  for (r, fks) in ctx.existByRole do
    for (f, k) in fks do
      existByRoleFiller := mapPushArr existByRoleFiller (r, f) k
      if f < hasExistFiller.size then
        hasExistFiller := hasExistFiller.set! f true
  let mut isUnsupArr : Array Bool := Array.mkEmpty csz
  let mut isAffAllArr : Array Bool := Array.mkEmpty csz
  for k in [0:csz] do
    isUnsupArr := isUnsupArr.push (isUnsupportedAntecedent t (k + 1) k)
    let isAff := match t.nodes.getD k .top with
      | .all ρ' _ => ctx.affSet.contains ρ'
      | _ => false
    isAffAllArr := isAffAllArr.push isAff
  let isObl : Array Bool := (Array.range csz).map fun k =>
    match t.nodes.getD k .top with
    | .disj .. | .max .. | .some .. | .min .. => true
    | _ => false
  let chainRel : Array Bool := (Array.range csz).map fun k =>
    isAffAllArr.getD k false || !(ctx.accStatesForFiller.getD k #[]).isEmpty
  let chainEdgeRole : Array Bool := match ctx.auto? with
    | none => Array.replicate t.roles.size false
    | some auto => Id.run do
      let mut arr := Array.replicate t.roles.size false
      for mp in auto.step do
        for (r, _) in mp do
          if r < arr.size then arr := arr.set! r true
          let invR := ix.inverse.getD r r
          if invR < arr.size then arr := arr.set! invR true
      return arr
  let rec collectLeavesAux (fuel k : Nat) : Array Nat :=
    match fuel with
    | 0 => #[k]
    | f + 1 =>
      if k < t.nodes.size then
        match t.nodes.getD k .top with
        | .conj l r => collectLeavesAux f l ++ collectLeavesAux f r
        | _ => #[k]
      else #[k]
  let mut unsupEntries : Array (Nat × Nat × Array (Nat × Bool)) := Array.mkEmpty ctx.unsupTBox.size
  let mut unsupDuals : Array (Array Nat) := Array.mkEmpty ctx.unsupTBox.size
  let mut unsupByNegRhs : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut unsupAllByNegFiller : Std.HashMap Nat (Array (Nat × Nat × Nat)) := {}
  for (lhs, rhs) in ctx.unsupTBox do
    let lvs := (collectLeavesAux (t.nodes.size + 1) lhs).map fun k => (k, isUnsupArr.getD k false)
    unsupEntries := unsupEntries.push (lhs, rhs, lvs)
    let mut ds : Array Nat := #[]
    for (k, isU) in lvs do
      if isU then
        if let some nk := dualOf.getD k none then
          ds := ds.push nk
    unsupDuals := unsupDuals.push ds
    if let some nr := dualOf.getD rhs none then
      unsupByNegRhs := mapPushArr unsupByNegRhs nr (lhs, rhs)
    if let .all ρ g := t.nodes.getD rhs .top then
      if let some ng := dualOf.getD g none then
        unsupAllByNegFiller := mapPushArr unsupAllByNegFiller ng (lhs, rhs, ρ)
  let origN := origNodeCount?.getD st.rep.size
  let origOf := origNodeOf?.getD st.nodeOf
  let topLab : Std.HashSet Nat := match ctx.topOpt with
    | some topJ => Id.run do
      let mut tl : Std.HashSet Nat := ({} : Std.HashSet Nat).insert topJ
      let mut q : Array Nat := #[topJ]
      if let some vt := origOf[topJ]? then
        if vt < origN then
          for k in st.labelList.getD vt #[] do
            if !tl.contains k then tl := tl.insert k; q := q.push k
      let mut hd := 0
      while hd < q.size do
        let k := q[hd]!; hd := hd + 1
        for r in ctx.toldMap.getD k #[] do
          if !tl.contains r then tl := tl.insert r; q := q.push r
      return tl
    | none => {}
  let isPoolSafeFiller : Array Bool :=
    if ctx.unsupTBox.size ≤ 32 then #[]
    else (Array.range csz).map fun f => Id.run do
      match origOf[f]? with
      | some vf =>
        if vf < origN && !st.clashed.getD vf false then
          for k in st.labelList.getD vf #[] do
            if topLab.contains k then continue
            match t.nodes.getD k .top with
            | .all .. | .max .. | .disj .. | .atom (.nom _ true) | .atom (.self _ false) => return false
            | _ => pure ()
          return true
        else return false
      | none => return false
  let mut hubSatNodes : Array Nat := #[]
  if origN < n then
    for v in [origN:n] do
      if satActive.getD v false && !ctx.stHasNom.getD v false && !ctx.stPredSet.contains v then
        let llV := st.labelList.getD v #[]
        if llV.size ≥ 64 && (isPoolSafeFiller.isEmpty || llV.any fun k => isPoolSafeFiller.getD k false) then
          hubSatNodes := hubSatNodes.push v
  let hubSatNode? : Option Nat := hubSatNodes[0]?
  let mut tboxAllByNegFiller : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for (lhs, rhs) in c.tbox do
    if !isUnsupArr.getD lhs false && (dualOf.getD lhs none).isSome then
      if let .all ρ g := t.nodes.getD rhs .top then
        if let .lit gIri true := t.nodes.getD g .top then
          if gIri.startsWith "urn:sabrina:absorb:" then
            if let some ng := dualOf.getD g none then
              tboxAllByNegFiller := mapPushArr tboxAllByNegFiller ng (lhs, ρ)
  let mut tboxConjByNegRhs : Std.HashMap Nat (Array (Nat × Array Nat)) := {}
  for (rhs, lhss) in tboxByRhs do
    if let some nr := dualOf.getD rhs none then
      for lhs in lhss do
        if !isUnsupArr.getD lhs false then
          let lvs := collectLeavesAux (t.nodes.size + 1) lhs
          if lvs.size ≥ 2 then
            tboxConjByNegRhs := mapPushArr tboxConjByNegRhs nr (rhs, lvs)
  let isNegRhs : Array Bool := (Array.range csz).map fun k =>
    unsupByNegRhs.contains k || unsupAllByNegFiller.contains k || tboxAllByNegFiller.contains k || tboxConjByNegRhs.contains k
  return {
    ix, st, crit, ctx,
    origNodeCount := origNodeCount?.getD st.rep.size,
    origNodeOf := origNodeOf?.getD st.nodeOf,
    topId := ctx.topOpt,
    dualOf, isDataId, dataLowerArr,
    tboxByLhs, conjByR, disjByArgDir,
    irrefByRole, asymByRole, disjByRole, refArr,
    classAssByNom, sameIndByNom, diffIndByNom,
    objAssByNom, objAssByTgt, negObjByRole, dataAssByNom,
    satActive, satBackAlls, satChainInByRole,
    hasAnyNom := t.nodes.any fun nd => match nd with | .atom (.nom _ true) => true | _ => false,
    tboxByRhs, unsupEntries, unsupDuals, isPoolSafeFiller, hubSatNode?, hubSatNodes,
    unsupByNegRhs, unsupAllByNegFiller, tboxAllByNegFiller, tboxConjByNegRhs, isNegRhs,
    existByRoleFiller, hasExistFiller, isUnsupArr, isAffAllArr, chainRel, chainEdgeRole, isObl,
    satTransferOpen := buildSatTransferOpen st (origNodeOf?.getD st.nodeOf)
      (origNodeCount?.getD st.rep.size)
  }

/-! ### 2. Cached Completion-Graph Pool (`CoupledSubGraphCache`) -/

/-- Pre-solved certified `LocalGraph` cache for directly critical saturation nodes
    and preferred disjunct choices. Immutable once warmed, shared across workers. -/
structure CoupledSubGraphCache where
  /-- Maps critical saturation node `v` to a certified `LocalGraph` realizing `st.labels[v]`. -/
  byNode : Std.HashMap Nat LocalGraph := {}
  /-- Maps disjunction concept ID `j` to `true` if the right disjunct should be tried first. -/
  disjPrefRight : Std.HashMap Nat Bool := {}

/-- Result of a Coupled tableau query. Every `.sat` / `.unsat` is kernel-checked before returning. -/
inductive CoupledResult where
  | sat (g : LocalGraph)
  | unsat (pf : IntRefute)
  | unknown

/-! ### 3. Fast Local Completion-Graph Search (`searchSatCoupled`) -/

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
  -- `(u, j)` for every chain-relevant label `j ∈ labelList[u]` (`CoupledSearchCtx.chainRel`)
  chainLabs : Array (Nat × Nat) := #[]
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
  -- Per-node priority dirty bitmask (1=p05, 2=disj, 4=max, 8=exist, 16=unsup; 31=all).
  nodeDirty : Array UInt8 := #[]
  -- Critical-ABox search: alternating disjunct parity per disjunction ID so distinct
  -- individuals do not all commit to the same side of an unconstrained disjunction.
  disjParity : Std.HashMap Nat Bool := {}
  -- Union-find forwarding for merged local nodes: `some p` means `u` was absorbed into `p`.
  mergedInto : Array (Option Nat) := #[]
  -- True iff `oblList[u]` contains at least one `.disj` (avoids scanning `oblList` in Step 2a).
  hasDisj : Array Bool := #[]
  -- True iff node `u` has an incident edge or loop on a `chainEdgeRole`.
  hasChainEdge : Array Bool := #[]

private def SatState.findRoot (s : SatState) (u : Nat) : Nat := Id.run do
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

/-- Read-only O(1) pre-check matching `SatState.addLabel`'s immediate clash conditions,
    so batch updates can guard `s := s.addLabel ...` without breaking copy-on-write linearity. -/
private def SatState.canAddLabel (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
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

private def SatState.addLabel (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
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
          let isChain := sctx.chainRel.getD j false
          let isDisjJ := match c.table.nodes.getD j .top with | .disj .. => true | _ => false
          let isOblJ := sctx.isObl.getD j false
          let isNegRhsJ := sctx.isNegRhs.getD j false
          let { rep, labels, labelList, out, inn, loops, transferred, nextGroup,
                hasNom, nomNodes, nodeNoms, labelQueue, qHead, chainLabs, chainDirty,
                nodeDirty, oblList, negRhsList, seedToNode, mergedInto, hasDisj,
                hasChainEdge, clashed, disjParity } := s
          let uHasChain := hasChainEdge.getD u false
          let nd0 := if u < nodeDirty.size then nodeDirty.set! u 31 else nodeDirty
          let nd1 := (inn[u]!).foldl (init := nd0) fun arr (_, pSrc) =>
            if pSrc < arr.size && (mergedInto.getD pSrc none).isNone then arr.set! pSrc (arr[pSrc]! ||| 4) else arr
          let nd2 := (out[u]!).foldl (init := nd1) fun arr e =>
            match e.target with
            | .localNode u' => if u' < arr.size && (mergedInto.getD u' none).isNone then arr.set! u' (arr[u']! ||| 4) else arr
            | .satNode _ => arr
          { rep,
            labels := labels.modify u (·.insert j),
            labelList := labelList.modify u (·.push j),
            out, inn, loops, transferred, nextGroup,
            hasNom := if isNom then hasNom.set! u true else hasNom,
            nomNodes := if isNom then nomNodes.alter j (fun o => some ((o.getD #[]).push u)) else nomNodes,
            nodeNoms := if isNom then nodeNoms.modify u (·.push j) else nodeNoms,
            labelQueue := labelQueue.push (u, j),
            qHead,
            chainLabs := if isChain then chainLabs.push (u, j) else chainLabs,
            chainDirty := chainDirty || (isChain && uHasChain),
            nodeDirty := nd2,
            oblList := if isOblJ then oblList.modify u (·.push j) else oblList,
            negRhsList := if isNegRhsJ then negRhsList.modify u (·.push j) else negRhsList,
            seedToNode, mergedInto,
            hasDisj := if isDisjJ && u < hasDisj.size then hasDisj.set! u true else hasDisj,
            hasChainEdge, clashed, disjParity }

private def SatState.addLoop (sctx : CoupledSearchCtx) (s : SatState) (u ρ : Nat) : SatState := Id.run do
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
      chainDirty := st.chainDirty || isChR
      hasChainEdge := hce
      nodeDirty := nd }
    for sup in sctx.ix.superRoles.getD r #[] do
      if !(st.loops[u]!).contains sup then todo := todo.push sup
    let invR := sctx.ix.inverse.getD r r
    if !(st.loops[u]!).contains invR then todo := todo.push invR
  return st
where
  ctx_check_loop_clash (st : SatState) (sctx : CoupledSearchCtx) (u r : Nat) : Bool :=
    if sctx.irrefByRole.contains r || sctx.asymByRole.contains r then true
    else
      (sctx.disjByRole.getD r #[]).any fun (other, _, _) => (st.loops[u]!).contains other

private def SatState.allocNode (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
    (repId : Nat) : Nat × SatState := Id.run do
  let u := s.rep.size
  let mut st : SatState := { s with
    rep := s.rep.push repId
    labels := s.labels.push {}
    labelList := s.labelList.push #[]
    oblList := s.oblList.push #[]
    negRhsList := s.negRhsList.push #[]
    out := s.out.push #[]
    inn := s.inn.push #[]
    loops := s.loops.push {}
    transferred := s.transferred.push {}
    nextGroup := s.nextGroup.push 0
    hasNom := s.hasNom.push false
    nodeNoms := s.nodeNoms.push #[]
    nodeDirty := s.nodeDirty.push 31
    mergedInto := s.mergedInto.push none
    hasDisj := s.hasDisj.push false
    hasChainEdge := s.hasChainEdge.push false }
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
private def checkSatGraft (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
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
private def edgeHasCharClash (sctx : CoupledSearchCtx) (role : Nat) (tgtHasNom : Bool) : Bool := Id.run do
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

/-- Untrusted: does a node with lower bound `low` satisfy the data antecedent `a`? Extends
    `dataImplies` to a literal lying in the antecedent's range (`dir = 10` gives `∃dir.[0,56]`).
    A label added this way is re-checked with the node's data CSP by the certifier. -/
private def dataForces (p : Problem) (low : IRI × DataRange × Nat) (a : Concept) : Bool :=
  dataImplies p low a == some true ||
  match low, a with
  | (q, .oneOf [l], count), .dataSome dp d =>
    decide (count ≥ 1) && (dataSupers p q).contains dp && d.isSROIQD &&
      match decodeLiteral l with
      | some v => Termination.evalDataRange d v
      | none => false
  | _, _ => false

/-- Reusing `uOld` as an `r`-witness of `u` adds the parent `u` to `uOld`. An existential of
    `uOld` under an at-most on a super-role that is currently met only by its parents
    (predecessor witnessing) cannot move to a fresh successor without exceeding the at-most,
    and predecessor witnessing needs every parent to qualify: reuse is refused when `u` would
    not. -/
private def SatState.reuseKeepsPredWitness (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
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
          let gRaw : LocalGraph :=
            { rep := s.rep, labels := s.labels, labelList := s.labelList, out := s.out, loops := s.loops }
          let mc := localMergeCandidates sctx.ix sctx.st gRaw uOld sRole d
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
                  (s.inn[uOld]!).all fun (rIn, pSrc) =>
                    (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ &&
                    (s.labels[pSrc]!).contains f)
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
                  (s.inn[uOld]!).all fun (rIn, pSrc) =>
                    (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ &&
                    (s.labels[pSrc]!).contains f)
              | _ => true
          else true
    | .some ρ f =>
      let supR := sctx.ix.superRoles.getD ρ #[]
      let predWitnessed := uOld != 0 && !(s.inn[uOld]!).isEmpty &&
        (s.inn[uOld]!).all fun (rIn, pSrc) =>
          (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ &&
          (s.labels[pSrc]!).contains f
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
        let predWitnessed := uOld != 0 && !(s.inn[uOld]!).isEmpty &&
          (s.inn[uOld]!).all fun (rIn, pSrc) =>
            (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ &&
            (s.labels[pSrc]!).contains f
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
private def SatState.addEdge (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
    (u role filler count : Nat) (tgt : LocalTarget) (grp? : Option Nat := none) : SatState := Id.run do
  let u := s.findRoot u
  let tgt := match tgt with
    | .localNode u' => .localNode (s.findRoot u')
    | .satNode v => .satNode v
  if s.clashed || u ≥ s.rep.size then return s
  let tgtHasNom := match tgt with
    | .localNode u' => s.hasNom.getD u' false
    | .satNode v => sctx.ctx.stHasNom.getD v false
  if edgeHasCharClash sctx role tgtHasNom then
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
  let nd0 := if u < s.nodeDirty.size then s.nodeDirty.set! u (s.nodeDirty[u]! ||| edgeDirty) else s.nodeDirty
  let nd1 := match tgt with
    | .localNode u' => if u' < nd0.size then nd0.set! u' (nd0[u']! ||| edgeDirty) else nd0
    | .satNode _ => nd0
  let isChRole := sctx.chainEdgeRole.getD role false
  let hce0 := if isChRole && u < s.hasChainEdge.size then s.hasChainEdge.set! u true else s.hasChainEdge
  let hce1 := match tgt with
    | .localNode u' => if isChRole && u' < hce0.size then hce0.set! u' true else hce0
    | .satNode _ => hce0
  let mut st : SatState := { s with
    out := s.out.modify u (·.push edge)
    nextGroup := match grp? with | some _ => s.nextGroup | none => s.nextGroup.set! u (grp + 1)
    chainDirty := s.chainDirty || isChRole
    hasChainEdge := hce1
    nodeDirty := nd1 }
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
private def tryInlineSubGraph (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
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
  -- Check non-affected `tboxExist` on `subG`'s root `0` for `inv(role)` (for fillers present on `u`)
  let uLab := s.labels[u]!
  let invR := sctx.ix.inverse.getD role role
  let invSups := sctx.ix.superRoles.getD invR #[]
  for r in invSups do
    if !sctx.ctx.affSet.contains r then
      for (f, k) in sctx.ctx.existByRole.getD r #[] do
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
      inn := st.inn.push #[]
      loops := st.loops.push (subG.loops.getD i {})
      transferred := st.transferred.push (subG.labels.getD i {})
      nextGroup := st.nextGroup.push maxGrp
      hasNom := st.hasNom.push (!nomsI.isEmpty)
      nomNodes := nomNodes'
      nodeNoms := st.nodeNoms.push nomsI
      chainLabs := llI.foldl (init := st.chainLabs) fun acc j =>
        if sctx.chainRel.getD j false then acc.push (base + i, j) else acc
      chainDirty := true
      nodeDirty := st.nodeDirty.push 31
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
    for (f, kk) in sctx.ctx.existByRole.getD r #[] do
      if rootLab.contains f then
        st := st.addLabel c sctx u kk
        if st.clashed then return none
  return some st

/-- Materialize all edges in group `grp` at local node `u` pointing to `.satNode v`
    into a fresh local node `uNew` initialized from `st.labelList[v]` and `st.loops[v]`. -/
private def SatState.materializeSatTarget (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState)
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
      st := { st with inn := st.inn.modify uNew (·.push (e.role, u)) }
    else
      newEdgesU := newEdgesU.push e
  let ndM := if u < st.nodeDirty.size then st.nodeDirty.set! u 31 else st.nodeDirty
  st := { st with out := st.out.set! u newEdgesU, chainDirty := true, nodeDirty := ndM }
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
      for r in sctx.ix.superRoles.getD invE #[] do
        if !sctx.ctx.affSet.contains r then
          for (f, k) in sctx.ctx.existByRole.getD r #[] do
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

/-- Deterministic propagation loop for `SatState` (labels, saturation transfer,
    TBox antecedents, loops, universals, nominals, data CSP & data antecedents,
    and O(|g|) chain-universal + chain-existential propagation). -/
private partial def SatState.propagate (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SatState)
    (runChainPass : Bool := true) : SatState := Id.run do
  if s0.clashed || (s0.qHead ≥ s0.labelQueue.size && (!runChainPass || !s0.chainDirty)) then return s0
  let t := c.table
  let mut st := s0
  -- Nodes that received a data label in this pass: only their DataCSP can have changed.
  let mut dataDirty : Std.HashSet Nat := {}
  while !st.clashed && st.qHead < st.labelQueue.size do
    let (uRaw, j) := st.labelQueue[st.qHead]!
    st := { st with qHead := st.qHead + 1 }
    let u := st.findRoot uRaw
    if u ≥ st.rep.size then continue
    if sctx.isDataId.getD j false then dataDirty := dataDirty.insert u
    -- 1. Saturation label transfer (ONLY from original saturation `origNodeOf` so grafted
    --    shared-model nodes with arbitrary disjunction choices never pollute `u`'s label!)
    if !(st.transferred[u]!).contains j then
      let trArr0 := st.transferred
      st := { st with transferred := #[] }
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
          let opn := sctx.satTransferOpen.getD v {}
          let trArr2 := st.transferred
          st := { st with transferred := #[] }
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
      -- Check incoming edges to `u`: nominal targets require `count ≤ 1` and no nominal char clash!
      for (rIn, pSrc) in st.inn[u]! do
        if edgeHasCharClash sctx rIn true then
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
      let recheckDisj := match t.nodes.getD j .top with
        | .atom _ => true
        | _ => (sctx.dualOf.getD j none).isSome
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
        for k in sctx.ctx.dataAnte do
          if !(st.labels[u]!).contains k then
            if dataForces p low (c.concept k) then
              st := st.addLabel c sctx u k
              if st.clashed then return st
  if st.clashed then return st
  -- 7. Data CSP check on nodes whose data concepts changed in this pass
  let mut dataAdded := false
  for u in dataDirty do
    if u ≥ st.rep.size then continue
    let mut ds : List Concept := []
    for j in st.labelList[u]! do
      if sctx.isDataId.getD j false then
        ds := c.concept j :: ds
    if !ds.isEmpty then
      let csp := mkSubjectsDataCSP p [(0, ds)] []
      match csp.isSROIQD, solveDataCSP csp with
      | true, some sol =>
        -- The model takes the solution's values, so it satisfies every data antecedent the
        -- solution witnesses; label those (the certifier accepts the rest as refuted by it).
        for k in sctx.ctx.dataAnte do
          if !(st.labels[u]!).contains k && !dataSolRefutes (c.concept k) sol &&
              isPosDataConcept (c.concept k) then
            let kClashes :=
              (st.addLabel c sctx u k).clashed ||
              (sctx.ctx.toldMap.getD k #[]).any (fun rhs => (st.addLabel c sctx u rhs).clashed) ||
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
                  break
            st := st.addLabel c sctx u k
            dataAdded := true
            if st.clashed then return st
      | _, _ => return { st with clashed := true }
  -- 8. O(|g|) chain-universal propagation via indexed `stChainAlls` & `visByNode`
  let mut chainAdded := false
  let runChains := runChainPass && st.chainDirty
  if runChains then st := { st with chainDirty := false }
  if let some auto := (if runChains then sctx.ctx.auto? else none) then
    let m := st.rep.size
    let mut hasEdgeOrLoop8 := false
    for u in [0:m] do
      if !(st.out[u]!).isEmpty || !(st.loops[u]!).isEmpty then
        hasEdgeOrLoop8 := true; break
    if hasEdgeOrLoop8 then
      let mut queues : Std.HashMap (Nat × Nat) (Array (Nat × Nat)) := {}
      let mut visMap : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := {}
      let mut touchedPairs : Array (Nat × Nat) := #[]
      let enqueuePair := fun (vm : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)))
          (qm : Std.HashMap (Nat × Nat) (Array (Nat × Nat)))
          (tp : Array (Nat × Nat)) (pg : Nat × Nat) (u' q' : Nat) =>
        if (vm.getD pg {}).contains (u', q') then (vm, qm, tp)
        else
          let tp' := if vm.contains pg then tp else tp.push pg
          (vm.alter pg (fun o => some ((o.getD {}).insert (u', q'))),
           qm.alter pg (fun o => some ((o.getD #[]).push (u', q'))),
           tp')
      for (uRaw, j) in st.chainLabs do
        let u := st.findRoot uRaw
        if u < m && st.hasChainEdge.getD u false then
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
                  match e.target with
                  | .localNode u' =>
                    if let some q' := step0[e.role]? then
                      (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') u' q'
                  | .satNode v =>
                    if let some q' := step0[e.role]? then
                      let cv := sctx.ctx.stCanonArr.getD v v
                      if !(sctx.ctx.visByPair.getD (ρ', g') {}).contains (cv, q') then
                        let mat? := (st.out[u]!).findSome? fun e' =>
                          if e'.group == e.group then
                            match e'.target with | .localNode u' => some u' | .satNode _ => none
                          else none
                        match mat? with
                        | some uNew =>
                          (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') uNew q'
                        | none =>
                          match st.materializeSatTarget c sctx u e.group v with
                          | some (uNew, st') =>
                            st := st'
                            chainAdded := true
                            (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') uNew q'
                          | none =>
                            return { st with clashed := true }
                for (rIn, u') in st.inn[u]! do
                  if let some q' := step0[sctx.ix.inverse.getD rIn rIn]? then
                    (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') u' q'
                for a in st.loops[u]! do
                  if let some q' := step0[a]? then
                    (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') u q'
      for u in [0:m] do
        for e in st.out[u]! do
          if let .satNode v := e.target then
            let a := sctx.ix.inverse.getD e.role e.role
            for (ρ', g', q') in (sctx.satChainInByRole.getD v {}).getD a #[] do
              (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') u q'
      for pg in touchedPairs do
        let g' := pg.2
        let mut vis := visMap.getD pg {}
        visMap := visMap.erase pg
        let mut queue := queues.getD pg #[]
        queues := queues.erase pg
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
            match e.target with
            | .localNode u' =>
              if let some q' := stepQ[e.role]? then
                if !vis.contains (u', q') then
                  vis := vis.insert (u', q'); queue := queue.push (u', q')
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
                    if !vis.contains (uNew, q') then
                      vis := vis.insert (uNew, q'); queue := queue.push (uNew, q')
                  | none =>
                    match st.materializeSatTarget c sctx u e.group v with
                    | some (uNew, st') =>
                      st := st'
                      chainAdded := true
                      if !vis.contains (uNew, q') then
                        vis := vis.insert (uNew, q'); queue := queue.push (uNew, q')
                    | none =>
                      return { st with clashed := true }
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
        let mut locWit : Std.HashMap (Nat × Nat) (Std.HashSet Nat) := {}
        let mut witQ : Array (Nat × Nat × Nat) := #[]
        for (uRaw, f) in st.chainLabs do
          let u := st.findRoot uRaw
          if u < m && st.hasChainEdge.getD u false then
            for q in sctx.ctx.accStatesForFiller.getD f #[] do
              if !(locWit.getD (u, q) {}).contains f then
                locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
                witQ := witQ.push (u, q, f)
        for u in [0:m] do
          for e in st.out[u]! do
            if let .satNode v := e.target then
              let cv := sctx.ctx.stCanonArr.getD v v
              for q in sctx.ctx.relStates do
                if let some q' := (auto.step.getD q {})[e.role]? then
                  for f in sctx.ctx.witnessedAt.getD (cv, q') {} do
                    if !(locWit.getD (u, q) {}).contains f then
                      locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
                      witQ := witQ.push (u, q, f)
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
        for ((u, q), fs) in locWit do
          if u < m then
            for f in fs do
              for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                if !(st.labels[u]!).contains k then
                  st := st.addLabel c sctx u k
                  chainAdded := true
                  if st.clashed then return st
  if (chainAdded || dataAdded) && !st.clashed then
    st := st.propagate c sctx runChainPass
  return st

private def SatState.toRawLocalGraph (s : SatState) : LocalGraph :=
  { rep := s.rep, labels := s.labels, labelList := s.labelList, out := s.out, loops := s.loops }

private def SatState.toLocalGraph (s : SatState) : LocalGraph :=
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
private def dedupNomEdges (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : LocalGraph) : LocalGraph :=
  let isNomTarget : LocalTarget → Bool
    | .localNode u => hasPosNomArr c (g.labelList.getD u #[])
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
private def SatState.closeExistLabels (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) :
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

/-- Build a `LocalGraph` from `s`, automatically populating `nomOverrides` for any local node
    whose label strictly extends an eligible saturation nominal node `r`. -/
private def SatState.toLocalGraphWithOverrides (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) :
    LocalGraph := Id.run do
  let g0 := s.toLocalGraph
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
    if !hasPosNomArr c ll then continue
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
    hasNom := st.hasNom.set! drop false
    nomNodes := nomNodes'
    nodeNoms := st.nodeNoms.set! drop #[]
    nodeDirty := nd
    chainDirty := true }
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
  st := { st with out := keptOut, inn := newInn, chainDirty := true }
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
  st := { st with out := st.out.set! u newEdgesU, chainDirty := true, nodeDirty := ndG1 }
  -- Rebuild `inn` for affected targets
  let mut newInn : Array (Array (Nat × Nat)) := Array.replicate st.rep.size #[]
  for x in [0:st.rep.size] do
    for e in st.out[x]! do
      if let .localNode tgtU := e.target then
        if tgtU < newInn.size then
          newInn := newInn.modify tgtU (·.push (e.role, x))
  st := { st with inn := newInn }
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
private def mergesBreakMinLevel (c : CoreTBox p) (sctx : CoupledSearchCtx)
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

/-- Find the next unsatisfied obligation in `SatState` and branch/expand with a global step budget. -/
private partial def searchSatAux (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache)
    (allowGraft : Bool) (budget : Nat) (s0 : SatState) (repairFuel : Nat) : SatSearchRes × Nat := Id.run do
  if budget == 0 then return (.incomplete, 0)
  let mut rem := budget - 1
  let deferChains := !sctx.critNomRoot.isEmpty
  let mut s := s0.propagate c sctx (!deferChains)
  if s.clashed then return (.clashed, rem)
  let t := c.table
  let m := s.rep.size

  -- Priority 0.5: Forced unit `.max` `unsupTBox` propagation and contrapositive unit propagation
  -- for supported conjunctive TBox axioms (`A ⊓ B ⊑ C` with `¬C` and `A` present -> `¬B`).
  -- Indexed via `negRhsList[u]` so nodes without `¬rhs` labels do O(1) work.
  if !sctx.unsupByNegRhs.isEmpty || !sctx.unsupAllByNegFiller.isEmpty ||
     !sctx.tboxAllByNegFiller.isEmpty || !sctx.tboxConjByNegRhs.isEmpty then
    for u in [0:m] do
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
                return searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx u duals[0]!) repairFuel
          -- Role-absorbed supported TBox (`lhs ⊑ ∀ρ.g`) contrapositive when `u` carries `¬g`:
          for (lhs, ρ) in sctx.tboxAllByNegFiller.getD nr #[] do
            if let some nl := sctx.dualOf.getD lhs none then
              if (s.loops[u]!).contains ρ && !lab.contains nl then
                return searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx u nl) repairFuel
              for e in s.out[u]! do
                if let .localNode w := e.target then
                  if w < m && (s.mergedInto.getD w none).isNone &&
                      (sctx.ix.superRoles.getD (sctx.ix.inverse.getD e.role e.role) #[]).contains ρ &&
                      !(s.labels[w]!).contains nl then
                    return searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx w nl) repairFuel
              for (rIn, w) in s.inn[u]! do
                if w < m && (s.mergedInto.getD w none).isNone &&
                    (sctx.ix.superRoles.getD rIn #[]).contains ρ &&
                    !(s.labels[w]!).contains nl then
                  return searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx w nl) repairFuel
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
              | some (some dk) => return searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx u dk) repairFuel
              | none => pure ()
            for e in s.out[u]! do
              if let .localNode w := e.target then
                if (sctx.ix.superRoles.getD (sctx.ix.inverse.getD e.role e.role) #[]).contains ρ then
                  match checkTarget w with
                  | some none => return (.clashed, rem)
                  | some (some dk) => return searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx w dk) repairFuel
                  | none => pure ()
            for (rIn, w) in s.inn[u]! do
              if (sctx.ix.superRoles.getD rIn #[]).contains ρ then
                match checkTarget w with
                | some none => return (.clashed, rem)
                | some (some dk) => return searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx w dk) repairFuel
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
                    return searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx u nk) repairFuel
      if u < s.nodeDirty.size then
        s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 30) }

  -- Node order (`sctx.nodeFirst`): every priority on one node before the next, newest node
  -- first, so a conflict under one individual backtracks over that individual's choices first
  -- instead of over every other individual's. Otherwise each priority over all nodes.
  let groups : Array (Nat × Nat) :=
    if !sctx.nodeFirst then #[(0, m)]
    else (Array.range m).reverse.map fun u => (u, u + 1)
  for (lo, hi) in groups do
    -- Priority 1: Open disjunctions on any local node
    for u in [lo:hi] do
      if (s.mergedInto.getD u none).isSome || (s.nodeDirty.getD u 31 &&& 2) == 0 then continue
      let lab := s.labels[u]!
      for j in s.oblList[u]! do
        if let .disj l r := t.nodes.getD j .top then
          if !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
            -- Choose order: if `l` is a positive nominal already reached by an incoming parent
            -- along the same edge role (which would duplicate a nominal witness for `.min ≥ 2`),
            -- try `r` first! Otherwise prefer cached / non-critical disjunct.
            let lDupNom : Bool := match t.nodes.getD l .top with
              | .atom (.nom _ true) =>
                (s.inn[u]!).any fun (rIn, pSrc) =>
                  pSrc < s.out.size && (s.out[pSrc]!).any fun e =>
                    e.role == rIn && e.target != .localNode u &&
                    (match e.target with
                     | .localNode u' => u' < s.labels.size && (s.labels[u']!).contains l
                     | .satNode v' => (sctx.st.labels.getD v' {}).contains l)
              | _ => false
            -- Choosing a nominal `{b}` for a node that already carries another positive nominal
            -- identifies two individuals: legal (no unique names), but it constrains every later
            -- query against this model, so try the other disjunct first.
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
            let (r1, rem1) := searchSatAux c sctx cache allowGraft rem (sNext.addLabel c sctx u first) repairFuel
            match r1 with
            | .sat g => return (.sat g, rem1)
            | _ =>
              if rem1 == 0 then return (.incomplete, 0)
              let (r2, rem2) := searchSatAux c sctx cache allowGraft rem1 (sNext.addLabel c sctx u second) repairFuel
              match r2 with
              | .sat g => return (.sat g, rem2)
              | .clashed =>
                if let .clashed := r1 then return (.clashed, rem2) else return (r1, rem2)
              | .incomplete => return (.incomplete, rem2)
      if u < s.nodeDirty.size then
        s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 29) }

    -- Priority 2: `.max cnt sRole d` qualifier deciding (`d` vs `¬d`) and merging on local nodes
    for u in [lo:hi] do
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
                let (r1, rem1) := searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx u nd) repairFuel
                match r1 with
                | .sat g => return (.sat g, rem1)
                | _ =>
                  if rem1 == 0 then return (.incomplete, 0)
                  let (r2, rem2) := searchSatAux c sctx cache allowGraft rem1 (s.addLabel c sctx u d) repairFuel
                  match r2 with
                  | .sat g => return (.sat g, rem2)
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
                    let (r1, rem1) := searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx u' nd) repairFuel
                    match r1 with
                    | .sat g => return (.sat g, rem1)
                    | _ =>
                      if rem1 == 0 then return (.incomplete, 0)
                      let (r2, rem2) := searchSatAux c sctx cache allowGraft rem1 (s.addLabel c sctx u' d) repairFuel
                      match r2 with
                      | .sat g => return (.sat g, rem2)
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
                    let (r1, rem1) := searchSatAux c sctx cache allowGraft rem (sMat.addLabel c sctx uNew nd) repairFuel
                    match r1 with
                    | .sat g => return (.sat g, rem1)
                    | _ =>
                      if rem1 == 0 then return (.incomplete, 0)
                      let (r2, rem2) := searchSatAux c sctx cache allowGraft rem1 (sMat.addLabel c sctx uNew d) repairFuel
                      match r2 with
                      | .sat g => return (.sat g, rem2)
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
                return searchSatAux c sctx cache allowGraft rem sRev repairFuel
          -- 2c. Merge candidates overflow
          let mc := localMergeCandidates sctx.ix sctx.st s.toRawLocalGraph u sRole d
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
              return searchSatAux c sctx cache allowGraft rem sSplit repairFuel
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
                let (rM, remM) := searchSatAux c sctx cache allowGraft rem sMerged nextRepair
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
                    return searchSatAux c sctx cache allowGraft rem sSplit repairFuel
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
                          let (rM, remM) := searchSatAux c sctx cache allowGraft rem sMerged nextRepair
                          rem := remM
                          match rM with
                          | .sat g => return (.sat g, rem)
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
                        nodeDirty := nd' }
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
                            let (rM, remM) := searchSatAux c sctx cache allowGraft rem sM repairFuel
                            rem := remM
                            match rM with
                            | .sat g => return (.sat g, rem)
                            | .clashed => pure ()
                            | .incomplete => allClashed := false
                      else if !s1.hasNom.getD u false && !s1.hasNom.getD pSrc false then
                        let sM := (dropGroupOnNonNom s1 g1).propagate c sctx (!deferChains)
                        if !sM.clashed then
                          let (rM, remM) := searchSatAux c sctx cache allowGraft rem sM repairFuel
                          rem := remM
                          match rM with
                          | .sat g => return (.sat g, rem)
                          | .clashed => pure ()
                          | .incomplete => allClashed := false
                  return (if allClashed then .clashed else .incomplete, rem)
                match sctx.dualOf.getD d none with
                | some nd =>
                  if !pLab.contains nd then
                    return searchSatAux c sctx cache allowGraft rem (s.addLabel c sctx pSrc nd) repairFuel
                | none => return (.incomplete, rem)
      if u < s.nodeDirty.size then
        s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 27) }

    -- Priority 3: Unwitnessed `.some ρ f` and `.min cnt ρ f` on local nodes
    -- Commit deterministically to the best strategy per existential (no 5-way branching blowup).
    for u in [lo:hi] do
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
            let sat := (lo.contains ρ && lab.contains f) ||
              edges.any fun e =>
                (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                (match e.target with
                 | .localNode u' => (s.labels[u']!).contains f
                 | .satNode v => (sctx.st.labels.getD v {}).contains f)
            -- Predecessor witnessing (mirrors `checkLocalModel`): every local parent carries `f`
            -- via `ρ'⁻ ⊑ ρ`; never at the query root `0`.
            let predSat := u != 0 && !hasPosNomArr c (s.labelList[u]!) && !(s.inn[u]!).isEmpty &&
              (s.inn[u]!).all fun (rIn, pSrc) =>
                (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ &&
                (s.labels[pSrc]!).contains f
            if sat || predSat then none else some (ρ, f, 1)
          | .min cnt ρ f =>
            if cnt == 0 then none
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
              let predPart := u != 0 && !hasPosNomArr c (s.labelList[u]!) && !(s.inn[u]!).isEmpty &&
                ((s.labelList[u]!).any fun jj => match t.nodes.getD jj .top with
                  | .max _ sRole _ => supR.contains sRole
                  | _ => false) &&
                (s.inn[u]!).all fun (rIn, pSrc) =>
                  (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ &&
                  (s.labels[pSrc]!).contains f
              let predMinSat := predPart && (cnt ≤ 1 || edges.any fun e =>
                let (tLab, tNom) := match e.target with
                  | .localNode u' => (s.labels[u']!, hasPosNomArr c (s.labelList.getD u' #[]))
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
          if fromSome && hasRelMax && u != 0 && !inc.isEmpty && !hasPosNomArr c (s.labelList[u]!) &&
              inc.all (fun (rIn, _) =>
                (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ) &&
              !inc.all (fun (_, pSrc) => (s.labels[pSrc]!).contains f) then
            let mut sP := s
            for (_, pSrc) in inc do
              sP := sP.addLabel c sctx pSrc f
            let sPp := sP.propagate c sctx (!deferChains)
            if !sPp.clashed then
              let (rP, remP) := searchSatAux c sctx cache allowGraft rem sPp repairFuel
              rem := remP
              match rP with
              | .sat g => return (.sat g, rem)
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
                  return searchSatAux c sctx cache allowGraft rem sF repairFuel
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
                return searchSatAux c sctx cache allowGraft rem sF repairFuel
          -- Strategy R: under an at-most on a super-role of `ρ`, let an existing local `ρ`-successor
          -- absorb `f` instead of spawning a new witness that would overflow the at-most.
          if fromExist && hasRelMax && cnt == 1 then
            for e in edges do
              if let .localNode u' := e.target then
                if u' != u && (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                    !(s.labels[u']!).contains f && !hasPosNomArr c (s.labelList[u']!) then
                  let sR := (s.addLabel c sctx u' f).propagate c sctx (!deferChains)
                  if !sR.clashed then
                    if rem == 0 then return (.incomplete, 0)
                    let (rR, remR) := searchSatAux c sctx cache allowGraft rem sR repairFuel
                    rem := remR
                    if let .sat g := rR then return (.sat g, rem)
          -- Strategy R-pool (high-fanout non-functional existentials without nominals):
          -- reuse a self-edge `u --ρ--> u` when `u` already carries `f`, or absorb `f` into an
          -- existing non-nominal local `ρ`-successor so a node with hundreds of `∃ ρ . f` obligations
          -- does not exhaust `maxLocalNodes`.
          if existCnt ≥ 16 && fromSome && cnt == 1 && !hasRelMax && !sctx.hasAnyNom &&
              !s.hasNom.getD u false && !edgeHasCharClash sctx ρ false then
            if lab.contains f && !edges.any (fun e => e.role == ρ && e.target == .localNode u) &&
                s.reuseKeepsPredWitness c sctx u ρ u then
              let sSelf := (s.addEdge c sctx u ρ (sctx.topId.getD f) 1 (.localNode u)).propagate c sctx (!deferChains)
              if !sSelf.clashed then
                if rem == 0 then return (.incomplete, 0)
                let (rS, remS) := searchSatAux c sctx cache allowGraft rem sSelf repairFuel
                rem := remS
                if let .sat g := rS then return (.sat g, rem)
            for e in edges do
              if let .localNode u' := e.target then
                if u' != u && (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                    !(s.labels[u']!).contains f && !s.hasNom.getD u' false then
                  let sR := (s.addLabel c sctx u' f).propagate c sctx (!deferChains)
                  if !sR.clashed then
                    if rem == 0 then return (.incomplete, 0)
                    let (rR, remR) := searchSatAux c sctx cache allowGraft rem sR repairFuel
                    rem := remR
                    if let .sat g := rR then return (.sat g, rem)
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
                      return searchSatAux c sctx cache allowGraft rem sN repairFuel
          if allowGraft then
            -- Strategy A: Canonical `.satNode v` graft via `st.nodeOf[f]`
            if let some v := sctx.st.nodeOf[f]? then
              if satGraftSafeForMax v then
                if let some backNeed := checkSatGraft c sctx s u ρ f cnt v then
                  let mut s1 := s.addEdge c sctx u ρ f cnt (.satNode v)
                  for g' in backNeed do
                    s1 := s1.addLabel c sctx u g'
                  let s1p := s1.propagate c sctx (!deferChains)
                  if !s1p.clashed then
                    return searchSatAux c sctx cache allowGraft rem s1p repairFuel
            -- Strategy A-hub: Graft onto a stacked hub `.satNode` (full hub or safe slice)
            if fromSome && cnt == 1 && !hasRelMax && !sctx.hubSatNodes.isEmpty then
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
                        return searchSatAux c sctx cache allowGraft rem s1p repairFuel
            -- Strategy B: Scoped `.satNode v` graft via `st.out` of any saturation node whose label `u` carries
            let mut scopedTarget? : Option (Nat × Array Nat) := none
            for k in s.labelList[u]! do
              if scopedTarget?.isSome then break
              if let some vk := sctx.origNodeOf[k]? then
                for eSt in sctx.st.out.getD vk #[] do
                  if eSt.role == ρ && eSt.filler == f && satGraftSafeForMax eSt.target then
                    if let some backNeed := checkSatGraft c sctx s u ρ f cnt eSt.target then
                      scopedTarget? := some (eSt.target, backNeed)
                      break
            if let some (vSc, backNeed) := scopedTarget? then
              let mut s1 := s.addEdge c sctx u ρ f cnt (.satNode vSc)
              for g' in backNeed do
                s1 := s1.addLabel c sctx u g'
              let s1p := s1.propagate c sctx (!deferChains)
              if !s1p.clashed then
                return searchSatAux c sctx cache allowGraft rem s1p repairFuel
            -- Strategy C: Inline a cached certified `LocalGraph` from `cache.byNode`
            if let some v := sctx.origNodeOf[f]? then
              if let some subG := cache.byNode[v]? then
                if let some sInlined := tryInlineSubGraph c sctx s u ρ f cnt subG then
                  return searchSatAux c sctx cache allowGraft rem sInlined repairFuel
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
          -- Check local reuse (blocking): only reuse if immediate propagation doesn't clash
          -- (and for `cnt ≥ 2`, never reuse a nominal node already reached by `u` along `ρ`)
          if let some uOldRaw := s.seedToNode[seedArr]? then
            let uOld := s.findRoot uOldRaw
            -- A nominal node `u` already reaches along `ρ` is one element: reusing it adds no new
            -- witness (with `minShortfall`, `cnt` here is only the shortfall), and when the edge
            -- already exists `addEdge` is a no-op that would make the search loop on one state.
            let dupNomReuse := s.hasNom.getD uOld false &&
              edges.any (fun e => e.target == .localNode uOld && (sctx.ix.superRoles.getD e.role #[]).contains ρ)
            if uOld < m && !dupNomReuse && (!s.hasNom.getD uOld false || cnt ≤ 1) &&
                s.reuseKeepsPredWitness c sctx u ρ uOld then
              let sReuse := (s.addEdge c sctx u ρ f cnt (.localNode uOld)).propagate c sctx (!deferChains)
              if !sReuse.clashed then
                return searchSatAux c sctx cache allowGraft rem sReuse repairFuel
          -- Allocate fresh local witness node `uNew`
          if m ≥ sctx.maxLocalNodes then return (.incomplete, rem)
          let (uNew, s1) := s.allocNode c sctx f
          let mut s2 := { s1 with seedToNode := s1.seedToNode.insert seedArr uNew }
          for k in seedArr do
            s2 := s2.addLabel c sctx uNew k
          -- Try single edge with `count := cnt` first; if `cnt ≥ 2` and it clashes (e.g. target
          -- acquires a nominal via `∀ ρ . {a, b, ...}`), split by adding a `count := 1` witness!
          let (rFull, remFull) := searchSatAux c sctx cache allowGraft rem (s2.addEdge c sctx u ρ f cnt (.localNode uNew)) repairFuel
          match rFull with
          | .sat g => return (.sat g, remFull)
          | .clashed =>
            if cnt ≥ 2 && remFull > 0 && sctx.hasAnyNom then
              let (uSplit, s1b) := s.allocNode c sctx f
              let mut s2b := s1b
              for k in seedArr do
                s2b := s2b.addLabel c sctx uSplit k
              s2b := s2b.addEdge c sctx u ρ f 1 (.localNode uSplit)
              return searchSatAux c sctx cache allowGraft remFull s2b repairFuel
            else
              return (.clashed, remFull)
          | .incomplete => return (.incomplete, remFull)
      if u < s.nodeDirty.size then
        s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 23) }

    -- Priority 4: Unsupported TBox antecedents (`ctx.unsupTBox`)
    -- Either refute an unsupported conjunct via its dual (`ConjRefuted.dualPresent`) or satisfy `rhs`.
    for u in [lo:hi] do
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
            let (rB, remB) := searchSatAux c sctx cache allowGraft rem sBp repairFuel
            rem := remB
            if let .sat g := rB then return (.sat g, rem)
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
              let (rR, remR) := searchSatAux c sctx cache allowGraft rem (sU.addLabel c sctx u rhs) repairFuel
              rem := remR
              match rR with
              | .sat g => return (.sat g, rem)
              | .clashed => pure ()
              | .incomplete => allClashed := false
            for ch in nonSpawn do
              if rem == 0 then return (.incomplete, 0)
              let (rC, remC) := searchSatAux c sctx cache allowGraft rem (sU.addLabel c sctx u ch) repairFuel
              rem := remC
              match rC with
              | .sat g => return (.sat g, rem)
              | .clashed => pure ()
              | .incomplete => allClashed := false
            -- Try absorbing a `.some ρ f` refutation into an existing non-nominal local `ρ`-successor
            -- before committing `u` to `rhs` (avoids combinatorial conflicts across defined classes).
            for (nk, u', f) in absorbChoices do
              if rem == 0 then return (.incomplete, 0)
              let sA := ((sU.addLabel c sctx u nk).addLabel c sctx u' f).propagate c sctx
              if !sA.clashed then
                let (rA, remA) := searchSatAux c sctx cache allowGraft rem sA repairFuel
                rem := remA
                match rA with
                | .sat g => return (.sat g, rem)
                | .clashed => pure ()
                | .incomplete => allClashed := false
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
              let (rC, remC) := searchSatAux c sctx cache allowGraft rem (sU.addLabel c sctx u ch) repairFuel
              rem := remC
              match rC with
              | .sat g => return (.sat g, rem)
              | .clashed => pure ()
              | .incomplete => allClashed := false
            return (if allClashed then .clashed else .incomplete, rem)
      if u < s.nodeDirty.size then
        s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 15) }

  -- Critical-ABox search: flush any deferred chain propagation before `closeExistLabels` and
  -- returning `.sat`, then close `∃r.f` labels along edges; if any were added, keep searching.
  if !sctx.critNomRoot.isEmpty then
    if s.chainDirty then
      let prevQ := s.qHead
      let sFlushed := s.propagate c sctx true
      if sFlushed.clashed then return (.clashed, rem)
      if sFlushed.qHead > prevQ then
        return searchSatAux c sctx cache allowGraft rem sFlushed repairFuel
      s := sFlushed
    let (sC, added) := s.closeExistLabels c sctx
    if added then
      let sC := sC.propagate c sctx true
      if sC.clashed then return (.clashed, rem)
      return searchSatAux c sctx cache allowGraft rem sC repairFuel
    return (.sat (dedupNomEdges c sctx s.toLocalGraph), rem)
  -- All obligations satisfied: certify with `checkLocalModel` (attaching any needed `nomOverrides`)!
  let g := s.toLocalGraphWithOverrides c sctx
  if checkLocalModel c sctx.ix sctx.st sctx.crit sctx.ctx g then
    return (.sat g, rem)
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

/-- One search attempt at a fixed budget / local-node cap. -/
private def searchSatCoupledOnce (c : CoreTBox p) (sctx : CoupledSearchCtx) (premises : Array Nat)
    (cache : CoupledSubGraphCache) (budget : Nat) : SatSearchRes := Id.run do
  if premises.isEmpty then return .incomplete
  let (u0, s0) := SatState.empty.allocNode c sctx premises[0]!
  let mut s := s0
  for k in premises do
    s := s.addLabel c sctx u0 k
  let (res1, _) := searchSatAux c sctx cache true budget s 2
  match res1 with
  | .sat g => return .sat g
  | .clashed | .incomplete =>
    let (res2, _) := searchSatAux c sctx cache false (min budget 800) s 2
    match res2 with
    | .sat g => return .sat g
    | _ =>
      if !sctx.minShortfall then return res2
      let (res3, _) := searchSatAux c { sctx with minShortfall := false } cache true budget s 2
      match res3 with
      | .sat g => return .sat g
      | _ => return res2

/-- Run fast local completion-graph search for `premises`. Instead of a fixed ontology-tuned budget,
    an `.incomplete` outcome escalates geometrically (budget ×4, local-node cap ×2) for up to
    `levels` extra attempts, so hard queries get more room and easy ones stay cheap. -/
def searchSatCoupled (c : CoreTBox p) (sctx : CoupledSearchCtx) (premises : Array Nat)
    (cache : CoupledSubGraphCache := {}) (budget : Nat := 1500) (levels : Nat := 2) : SatSearchRes :=
  match searchSatCoupledOnce c sctx premises cache budget, levels with
  | .incomplete, levels' + 1 =>
    searchSatCoupled c { sctx with maxLocalNodes := sctx.maxLocalNodes * 2 } premises cache (budget * 4) levels'
  | res, _ => res

/-- Critical-ABox model search. Roots `R`: every critical, non-clashed saturation node of a
    positive nominal, plus every active nominal node the model must change. `D`: the backward
    closure of `R` over active predecessors and nominal users; nominal nodes in `D` join `R`. Each
    root becomes a local node initialised with its saturation label, `searchSatAux` completes the
    graph without grafting onto `D`, and active nominal nodes whose local copies gained labels join
    `R` for the next round. The result overrides `R` and deactivates `D \ R`. Untrusted: the caller
    grafts it with `graftStateWithNodeOf` and certifies it with `certLocalCertCtx`. -/
def buildCritABoxModel (c : CoreTBox p) (sctx0 : CoupledSearchCtx) (budget : Nat := 200000)
    (levels : Nat := 2) : Option LocalGraph := Id.run do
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
  if roots.isEmpty then return none
  let mut maxNodes := roots.size + 4096
  -- Start at `budget / 64` per variant and escalate ×4 per level up to `budget` (`levels + 1`,
  -- 4 levels total: `budget/64`, `budget/16`, `budget/4`, `budget`). Total work across all 4
  -- variants stays well below the old single-variant 3-level schedule (`21 * budget`).
  let mut bud := max 1000 (budget / 64)
  let levels := levels + 1
  let mut lvl := 0
  let variants : Array (Bool × Bool) := #[(true, false), (true, true), (false, false), (false, true)]
  let mut dead : Array Bool := Array.replicate variants.size false
  let mut distDead : Bool := false
  let seedCritNomEdges := fun (sctxV : CoupledSearchCtx) (s0 : SatState) => Id.run do
    let mut s := s0.propagate c sctxV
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
        if !s.hasNom.getD u false then continue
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
        s := s.propagate c sctxV
    return s
  while true do
    -- `D`: backward closure of the active roots; nominal nodes reached become roots.
    let mut ban : Std.HashSet Nat := {}
    let mut q : Array Nat := #[]
    for r in roots do
      if sctx0.satActive.getD r false then ban := ban.insert r; q := q.push r
    let mut h := 0
    while h < q.size do
      let cur := q[h]!
      h := h + 1
      let users := sctx0.ctx.stNomUsers.getD cur #[]
      let preds := (sctx0.st.inn.getD cur #[]).map (·.2)
      for v in users ++ preds do
        if v != cur && sctx0.satActive.getD v false && !ban.contains v then
          ban := ban.insert v; q := q.push v
          if isNomNode v && !inR.contains v then
            roots := roots.push v; inR := inR.insert v
    let mut critNomRoot : Std.HashMap Nat Nat := {}
    for i in [0:roots.size] do
      critNomRoot := critNomRoot.insert roots[i]! i
    let sctx := { sctx0 with critNomRoot, graftBan := ban, maxLocalNodes := max maxNodes (roots.size + 4096) }
    let s := Id.run do
      let mut s := SatState.empty
      for r in roots do
        let (u, s1) := s.allocNode c sctx (sctx.st.rep.getD r 0)
        s := s1
        for k in sctx.st.labelList.getD r #[] do
          s := s.addLabel c sctx u k
        for ρ in sctx.st.loops.getD r {} do
          s := s.addLoop sctx u ρ
        if r < sctx.origNodeCount then
          let opn := sctx.satTransferOpen.getD r {}
          let mut tr := s.transferred[u]!
          for k in sctx.st.labelList.getD r #[] do
            if !opn.contains k then tr := tr.insert k
          s := { s with transferred := s.transferred.set! u tr }
      return s
    if s.clashed then return none
    let sDist := seedCritNomEdges { sctx with distinctNoms := true } s
    if sDist.clashed then distDead := true
    let sAllowInit? : Option SatState := if !sDist.clashed then some sDist else none
    -- Four search variants at this budget, first success wins: keep named individuals distinct
    -- (preferred: per-class queries run against this model) or allow identifications, each
    -- rule-first or node-first. If any `distinctNoms` variant clashes, skip all `distinctNoms`
    -- variants for the rest of the search (growing `roots` only adds constraints).
    let (res, dead', distDead') := Observability.timed "coupled.crit_abox.round" (fun _ => Id.run do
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
            let sa := seedCritNomEdges { sctx with distinctNoms := false } s
            sAllow? := some sa
            sStart := sa
        if sStart.clashed then
          d := d.set! vi true
          if dist then dd := true
          continue
        match (searchSatAux c { sctx with distinctNoms := dist, nodeFirst := nf } {} true bud sStart 2).1 with
        | SatSearchRes.sat g => return (SatSearchRes.sat g, d, dd)
        | SatSearchRes.clashed =>
          d := d.set! vi true
          if dist then dd := true
        | SatSearchRes.incomplete => if !dist then allowClashed := false
      return (if allowClashed then SatSearchRes.clashed else SatSearchRes.incomplete, d, dd))
      (fun r => [("roots", .nat roots.size), ("budget", .nat bud), ("level", .nat lvl),
                 ("result", .str (match r.1 with | .sat _ => "sat" | .clashed => "clashed" | .incomplete => "incomplete"))])
    dead := dead'
    distDead := distDead'
    match res with
    | .clashed => return none
    | .incomplete =>
      if lvl ≥ levels then return none
      lvl := lvl + 1
      maxNodes := maxNodes * 2
      bud := bud * 4
    | .sat g =>
      -- Active nominal nodes whose local copies carry extra labels must be overridden too.
      let mut grown := false
      for u in [0:g.rep.size] do
        let lab := g.labels.getD u {}
        for j in g.labelList.getD u #[] do
          if let .atom (.nom _ true) := t.nodes.getD j .top then
            if let some r := sctx0.st.nodeOf[j]? then
              if !inR.contains r && sctx0.satActive.getD r false &&
                  lab.toArray.any (fun k => !(sctx0.st.labels.getD r {}).contains k) then
                roots := roots.push r; inR := inR.insert r; grown := true
      if grown then
        dead := Array.replicate variants.size false
      if !grown then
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
        for i in [0:roots.size] do
          let repJ := sctx0.st.rep.getD roots[i]! 0
          let uLoc := nomToLocal.getD repJ i
          if rep.getD uLoc 0 == repJ then
            if sctx0.satActive.getD roots[i]! false || uLoc != i || g.rep.size < roots.size then
              nomOverrides := nomOverrides.push (roots[i]!, uLoc)
          else
            -- `roots[i]` was merged into `uLoc` (which carries another nominal as its `rep`):
            -- emit a twin node `uTwin > uLoc` with `rep := repJ` and zero incoming edges so
            -- `nodeOfWf` (`st.rep[nodeOf[k]] == k`) and `nomCoLe` (`nomCanon uLoc == uLoc`) hold.
            let uTwin := rep.size
            rep := rep.push repJ
            labels := labels.push (labels.getD uLoc {})
            labelList := labelList.push (labelList.getD uLoc #[])
            out := out.push (out.getD uLoc #[])
            loops := loops.push (loops.getD uLoc {})
            nomOverrides := nomOverrides.push (roots[i]!, uTwin)
        let nomDeact := ban.toArray.filter fun v => !inR.contains v
        return some { rep, labels, labelList, out, loops, nomOverrides, nomDeact }
  return none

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
          -- `L(v) ⊆ L(u)` now: every `k ∈ L(v)` outside the exceptions is transferred too
          -- (exceptions are computed over `origNodeOf`, which is `st.nodeOf` when unstacked).
          if sctx.origNodeCount == sctx.st.rep.size then
            let opn := sctx.satTransferOpen.getD v {}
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
    (budget : Nat) (ps0 : PState) (failed : Std.HashSet UInt64 := {}) :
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

  -- Priority 0: Unit disjunction elimination (immediately-clashing disjunct first!)
  let immClashes := fun (u k : Nat) =>
    (match c.concept k with | .bottom => true | _ => false) ||
    (match sctx.dualOf.getD k none with | some nk => ps.branch.hasLabel u nk | none => false) ||
    (match sctx.st.nodeOf[k]? with
      | some v => v < sctx.st.rep.size && sctx.st.clashed.getD v false
      | none => false)
  for u in order do
    for j in ps.labelLists.getD u #[] do
      if let .disj l r := t.nodes.getD j .top then
        if !ps.branch.hasLabel u l && !ps.branch.hasLabel u r then
          let lClash := immClashes u l
          let rClash := immClashes u r
          if lClash || rClash then
            let (pfL?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u l) failed
            let some pfL := pfL? | return failOut rem1 f1
            if checkIntRefute c sctx.ix sctx.st ps.branch pfL then
              return (some (wrapPSteps steps pfL), rem1, f1)
            let (pfR?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u r) f1
            let some pfR := pfR? | return failOut rem2 f2
            if checkIntRefute c sctx.ix sctx.st ps.branch pfR then
              return (some (wrapPSteps steps pfR), rem2, f2)
            return (some (wrapPSteps steps (.disjElim u j pfL pfR)), rem2, f2)

  -- Priority 1: `.max cnt sRole d` qualifier choice, `.max`-relevant existentials, & merge
  let expandExist := fun (u j ρ f cnt : Nat) (rem : Nat) (f0 : Std.HashSet UInt64) => Id.run do
    -- At most 48 anonymous nodes; nodes introduced for individuals (`nomNodes`) do not count,
    -- or a large ABox would leave no room for any existential.
    if ps.branch.nextNode + cnt > 48 + ps.nomNodes.size then return failOut rem f0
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
        for rE in sctx.ix.superRoles.getD invR #[] do
          for (fu, ku) in sctx.ctx.existByRole.getD rE #[] do
            if ps'.branch.hasLabel u fu && !ps'.branch.hasLabel w ku then
              ps' := ps'.addLabelLocal c sctx w ku
              steps' := steps'.push (.existIntro w u rE fu ku)
              if let some cl := ps'.clash then
                return (some (wrapPSteps steps' cl), rem, f0)
    let (pf?, rem1, f1) := proveUnsatAux c sctx rem ps' f0
    match pf? with
    | some pf => return (some (wrapPSteps steps' pf), rem1, f1)
    | none => return failOut rem1 f1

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
                let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx w d) failed
                let some pfPos := pfPos? | return failOut rem1 f1
                let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx w nd) f1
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
                  let (pfM?, remM, fM) := proveUnsatAux c sctx rem psM failed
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
                        let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u k) failed
                        let some pfPos := pfPos? | return failOut rem1 f1
                        if checkIntRefute c sctx.ix sctx.st ps.branch pfPos then
                          return (some (wrapPSteps steps pfPos), rem1, f1)
                        let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u nk) f1
                        let some pfNeg := pfNeg? | return failOut rem2 f2
                        if checkIntRefute c sctx.ix sctx.st ps.branch pfNeg then
                          return (some (wrapPSteps steps pfNeg), rem2, f2)
                        return (some (wrapPSteps steps (.choose u k nk pfPos pfNeg)), rem2, f2)

    -- Priority 1.5b: `unsupTBox` refutation via `.choose` when `¬rhs` is in `u` (or `rhs` clashes
    -- with a negated label in `u` via saturation subsumption or an `.all` neighbor)!
    -- First try rules where all supported conjuncts of `lhs` are already in `u`;
    -- otherwise allow chaining on a missing supported conjunct `k` whose dual is interned.
    if !sctx.unsupEntries.isEmpty then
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
                let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u k) failed
                let some pfPos := pfPos? | return failOut rem1 f1
                if checkIntRefute c sctx.ix sctx.st ps.branch pfPos then
                  return (some (wrapPSteps steps pfPos), rem1, f1)
                let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u nk) f1
                let some pfNeg := pfNeg? | return failOut rem2 f2
                if checkIntRefute c sctx.ix sctx.st ps.branch pfNeg then
                  return (some (wrapPSteps steps pfNeg), rem2, f2)
                return (some (wrapPSteps steps (.choose u k nk pfPos pfNeg)), rem2, f2)

    -- Priority 1.6: Contrapositive unit propagation for role-absorbed axioms (`lhs ⊑ ∀ρ.g` when a
    -- `ρ`-neighbor carries `¬g`, and `A ⊓ B ⊑ C` when `¬C` is present and the sole missing leaf `k`
    -- directly unlocks a role-absorbed `unsupAllByNegFiller` / `tboxAllByNegFiller` rule).
    if !sctx.unsupAllByNegFiller.isEmpty || !sctx.tboxAllByNegFiller.isEmpty then
      for u in grp do
        for j in ps.labelLists.getD u #[] do
          if let some rhs := sctx.dualOf.getD j none then
            if !ps.branch.hasLabel u rhs then
              for lhs in sctx.tboxByRhs.getD rhs #[] do
                if !sctx.isUnsupArr.getD lhs false then
                  let leaves := collectConjLeavesP t (t.nodes.size + 1) lhs
                  if leaves.size ≥ 2 then
                    let missing := leaves.filter fun k => !ps.branch.hasLabel u k
                    if missing.size == 1 then
                      let k := missing[0]!
                      if let some nk := sctx.dualOf.getD k none then
                        if !ps.branch.hasLabel u nk &&
                            (sctx.unsupAllByNegFiller.contains nk || sctx.tboxAllByNegFiller.contains nk) then
                          let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u k) failed
                          let some pfPos := pfPos? | return failOut rem1 f1
                          if checkIntRefute c sctx.ix sctx.st ps.branch pfPos then
                            return (some (wrapPSteps steps pfPos), rem1, f1)
                          let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u nk) f1
                          let some pfNeg := pfNeg? | return failOut rem2 f2
                          if checkIntRefute c sctx.ix sctx.st ps.branch pfNeg then
                            return (some (wrapPSteps steps pfNeg), rem2, f2)
                          return (some (wrapPSteps steps (.choose u k nk pfPos pfNeg)), rem2, f2)
        if !sctx.tboxAllByNegFiller.isEmpty then
          for (rE, w) in ps.outEdges.getD u #[] do
            let supRE := sctx.ix.superRoles.getD rE #[]
            for ng in ps.labelLists.getD w #[] do
              for (lhs, ρ) in sctx.tboxAllByNegFiller.getD ng #[] do
                if supRE.contains ρ && !ps.branch.hasLabel u lhs then
                  if let some nl := sctx.dualOf.getD lhs none then
                    if !ps.branch.hasLabel u nl then
                      let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u lhs) failed
                      let some pfPos := pfPos? | return failOut rem1 f1
                      if checkIntRefute c sctx.ix sctx.st ps.branch pfPos then
                        return (some (wrapPSteps steps pfPos), rem1, f1)
                      let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u nl) f1
                      let some pfNeg := pfNeg? | return failOut rem2 f2
                      if checkIntRefute c sctx.ix sctx.st ps.branch pfNeg then
                        return (some (wrapPSteps steps pfNeg), rem2, f2)
                      return (some (wrapPSteps steps (.choose u lhs nl pfPos pfNeg)), rem2, f2)

    -- Priority 2: Open disjunctions (pick smallest leaf-count disjunction first, and branch
    -- on atomic/smaller disjunct before nested disjunctions so SAT branches prune early!)
    let mut bestDisj? : Option (Nat × Nat × Nat × Nat × Nat) := none  -- (leafCount, u, j, l, r)
    for u in grp do
      for j in ps.labelLists.getD u #[] do
        if let .disj l r := t.nodes.getD j .top then
          if !ps.branch.hasLabel u l && !ps.branch.hasLabel u r then
            let sz := disjLeafWeight t 4 l + disjLeafWeight t 4 r
            match bestDisj? with
            | none => bestDisj? := some (sz, u, j, l, r)
            | some (bSz, _, _, _, _) => if sz < bSz then bestDisj? := some (sz, u, j, l, r)
            if sz == 2 then break
      if let some (2, _, _, _, _) := bestDisj? then break
    if let some (_, u, j, l, r) := bestDisj? then
      let lIsDisj := match t.nodes.getD l .top with | .disj .. => true | _ => false
      let rIsDisj := match t.nodes.getD r .top with | .disj .. => true | _ => false
      if lIsDisj && !rIsDisj then
        let (pfR?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u r) failed
        let some pfR := pfR? | return failOut rem1 f1
        if checkIntRefute c sctx.ix sctx.st ps.branch pfR then
          return (some (wrapPSteps steps pfR), rem1, f1)
        let (pfL?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u l) f1
        let some pfL := pfL? | return failOut rem2 f2
        if checkIntRefute c sctx.ix sctx.st ps.branch pfL then
          return (some (wrapPSteps steps pfL), rem2, f2)
        return (some (wrapPSteps steps (.disjElim u j pfL pfR)), rem2, f2)
      else
        let (pfL?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u l) failed
        let some pfL := pfL? | return failOut rem1 f1
        -- Dependency-directed backjump: if `pfL` already checks on `ps.branch`, skip `r`!
        if checkIntRefute c sctx.ix sctx.st ps.branch pfL then
          return (some (wrapPSteps steps pfL), rem1, f1)
        let (pfR?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u r) f1
        let some pfR := pfR? | return failOut rem2 f2
        if checkIntRefute c sctx.ix sctx.st ps.branch pfR then
          return (some (wrapPSteps steps pfR), rem2, f2)
        return (some (wrapPSteps steps (.disjElim u j pfL pfR)), rem2, f2)

    -- Priority 3: Unexpanded `.some ρ f` / `.min cnt ρ f`
    for u in grp do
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
          return expandExist u j ρ f cnt rem failed

    -- Priority 3.4: Broad `unsupTBox` backward-chaining (only after disjunctions and existentials
    -- have been expanded, so it never hijacks proofs that close via Priorities 2–3).
    if !sctx.unsupEntries.isEmpty then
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
                      let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u k) failed
                      let some pfPos := pfPos? | return failOut rem1 f1
                      if checkIntRefute c sctx.ix sctx.st ps.branch pfPos then
                        return (some (wrapPSteps steps pfPos), rem1, f1)
                      let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u nk) f1
                      let some pfNeg := pfNeg? | return failOut rem2 f2
                      if checkIntRefute c sctx.ix sctx.st ps.branch pfNeg then
                        return (some (wrapPSteps steps pfNeg), rem2, f2)
                      return (some (wrapPSteps steps (.choose u k nk pfPos pfNeg)), rem2, f2)

    -- Priority 3.5: Contrapositive backward-chaining on positive TBox conjunctions (`A ⊓ B ⊑ C`
    -- when `¬C` is present at `u` and all leaves of `lhs` except one `k` are already in `u`).
    for u in grp do
      for j in ps.labelLists.getD u #[] do
        if let some rhs := sctx.dualOf.getD j none then
          if !ps.branch.hasLabel u rhs then
            for lhs in sctx.tboxByRhs.getD rhs #[] do
              let leaves := collectConjLeavesP t (t.nodes.size + 1) lhs
              if leaves.size ≥ 2 then
                let missing := leaves.filter fun k => !ps.branch.hasLabel u k
                if missing.size == 1 then
                  let k := missing[0]!
                  if let some nk := sctx.dualOf.getD k none then
                    if !ps.branch.hasLabel u nk then
                      let (pfPos?, rem1, f1) := proveUnsatAux c sctx rem (ps.addLabelLocal c sctx u k) failed
                      let some pfPos := pfPos? | return failOut rem1 f1
                      if checkIntRefute c sctx.ix sctx.st ps.branch pfPos then
                        return (some (wrapPSteps steps pfPos), rem1, f1)
                      let (pfNeg?, rem2, f2) := proveUnsatAux c sctx rem1 (ps.addLabelLocal c sctx u nk) f1
                      let some pfNeg := pfNeg? | return failOut rem2 f2
                      if checkIntRefute c sctx.ix sctx.st ps.branch pfNeg then
                        return (some (wrapPSteps steps pfNeg), rem2, f2)
                      return (some (wrapPSteps steps (.choose u k nk pfPos pfNeg)), rem2, f2)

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
  match (proveUnsatAux c sctx budget ps0).1 with
  | some pf =>
    if checkIntRefuteRoot c sctx.ix sctx.st premises pf then some pf else none
  | none => none

/-! ### 5. Unified Entry Point & Cache Warm-Up -/

/-- Solve a query `premises` over `(c, sctx)` with certified output:
    - `.sat g` implies `checkLocalModel c sctx.ix sctx.st sctx.crit sctx.ctx g = true`
    - `.unsat pf` implies `checkIntRefuteRoot c sctx.ix sctx.st premises pf = true`
    - `.unknown` means neither succeeded within budget (caller falls back safely). -/
def solveCoupled (c : CoreTBox p) (sctx : CoupledSearchCtx) (premises : Array Nat)
    (cache : CoupledSubGraphCache := {}) (satBudget : Nat := 1500) (unsatBudget : Nat := 1500) : CoupledResult :=
  match searchSatCoupled c sctx premises cache satBudget with
  | .sat g => .sat g
  | .clashed | .incomplete =>
    match proveUnsatCoupled c sctx premises unsatBudget with
    | some pf => .unsat pf
    | none => .unknown

/-- Warm `CoupledSubGraphCache` by pre-solving directly critical saturation nodes bottom-up
    (and recording winning disjunct preferences). Tracks failed nodes across passes so they
    are not redundantly retried. -/
def warmCoupledCache (c : CoreTBox p) (sctx : CoupledSearchCtx) (maxNodes : Nat := 512)
    (skipNode : Nat → Bool := fun _ => false) : CoupledSubGraphCache := Id.run do
  if sctx.ctx.unsupTBox.size > 128 then return {}
  let n := sctx.st.rep.size
  let t := c.table
  let mut cache : CoupledSubGraphCache := {}
  let mut failed : Std.HashSet Nat := {}
  let mut solvedCount := 0
  for pass in [0:4] do
    let mut progress := false
    for v in [0:n] do
      -- Failed attempts count too: on a base with many hard critical nodes, warming must not
      -- cost more than the per-class phase it speeds up.
      if solvedCount + failed.size ≥ maxNodes then break
      if !sctx.crit.getD v false || sctx.st.clashed.getD v false ||
         skipNode v || cache.byNode.contains v || failed.contains v then continue
      -- Passes 0..2: solve nodes whose critical children are already cached; pass 3: solve remaining roots
      let ready := pass == 3 || !(sctx.st.out.getD v #[]).any fun e =>
        sctx.crit.getD e.target false && !sctx.st.clashed.getD e.target false && !cache.byNode.contains e.target
      if !ready then continue
      let repJ := sctx.st.rep.getD v 0
      -- Skip nominal nodes and any node whose concept `repJ` already has an active node in
      -- `sctx.st` (e.g. overridden/deactivated critical ABox roots already resolved in `stBase`).
      if (match t.nodes.getD repJ .top with | .atom (.nom _ true) => true | _ => false) then continue
      let alreadyActive := match sctx.st.nodeOf[repJ]? with
        | some w => w < n && !sctx.crit.getD w false && !sctx.st.clashed.getD w false
        | none => false
      if alreadyActive then continue
      let seed := sctx.st.labelList.getD v #[]
      let premises := if seed.isEmpty then #[repJ] else seed
      match searchSatCoupled c sctx premises cache 300 0 with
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
        let byN := if g.rep.size ≤ 64 then cache.byNode.insert v g else cache.byNode
        cache := { byNode := byN, disjPrefRight := pref }
        solvedCount := solvedCount + 1
        progress := true
      | _ =>
        failed := failed.insert v
    if !progress || solvedCount + failed.size ≥ maxNodes then break
  return cache

/-! ### 6. Shared Multi-Root Certified Local Completion Graphs (`buildSharedLocalModel`) -/

private def flattenDisjLeaves (t : Table) : Nat → Nat → Array Nat
  | 0, j => #[j]
  | fuel + 1, j =>
    match t.nodes.getD j .top with
    | .disj l r => flattenDisjLeaves t fuel l ++ flattenDisjLeaves t fuel r
    | _ => #[j]

private def collectUnsupDualsShared (c : CoreTBox p) (sctx : CoupledSearchCtx) : Nat → Nat → Array Nat
  | 0, _ => #[]
  | fuel + 1, k =>
    if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r =>
        collectUnsupDualsShared c sctx fuel l ++ collectUnsupDualsShared c sctx fuel r
      | _ =>
        if sctx.isUnsupArr.getD k false then
          match sctx.dualOf.getD k none with
          | some nk => #[nk]
          | none => #[]
        else #[]
    else #[]

private def checkUnsupRefutedShared (c : CoreTBox p) (sctx : CoupledSearchCtx) (lab : Std.HashSet Nat) :
    Nat → Nat → Bool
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
      | .conj l r =>
        checkUnsupRefutedShared c sctx lab fuel l || checkUnsupRefutedShared c sctx lab fuel r
      | _ => false
    else false

/-- Extracted Step 6 seeding loop for `buildSharedLocalModel` (avoids 20-deep nested `Prod`
    unpacking/repacking inside the `for u in [0:curM]` hot loop). -/
private def sharedStep6Seed (t : Table) (sctx : CoupledSearchCtx) (auto : RoleAuto)
    (curM maxNodes repSize : Nat)
    (labels : Array (Std.HashSet Nat)) (labelList : Array (Array Nat))
    (out : Array (Array LocalEdge)) (inn : Array (Array (Nat × Nat)))
    (loops : Array (Std.HashSet Nat)) (bad hasAffAll : Array Bool) :
    Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) ×
    Std.HashMap (Nat × Nat) (Array (Nat × Nat)) ×
    Array (Nat × Nat) × Array Nat × Array (Nat × Nat) × Array Nat := Id.run do
  let mut queues : Std.HashMap (Nat × Nat) (Array (Nat × Nat)) := {}
  let mut visMap : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := {}
  let mut touchedPairs : Array (Nat × Nat) := #[]
  let mut missSatV : Std.HashSet Nat := {}
  let mut missSatList : Array Nat := #[]
  let mut nullAdds : Array (Nat × Nat) := #[]
  let mut badNodes : Array Nat := #[]
  let enqP := fun (vm : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)))
      (qm : Std.HashMap (Nat × Nat) (Array (Nat × Nat)))
      (tp : Array (Nat × Nat)) (pg : Nat × Nat) (u' q' : Nat) =>
    if (vm.getD pg {}).contains (u', q') then (vm, qm, tp)
    else
      let tp' := if vm.contains pg then tp else tp.push pg
      (vm.alter pg (fun o => some ((o.getD {}).insert (u', q'))),
       qm.alter pg (fun o => some ((o.getD #[]).push (u', q'))),
       tp')
  let hasStChain := !sctx.ctx.stChainAlls.isEmpty || !sctx.ctx.visByNode.isEmpty
  for u in [0:curM] do
    if bad.getD u true then continue
    let mut uBad := false
    if hasAffAll.getD u false then
      let outU := out[u]!
      let innU := inn[u]!
      let loU := loops[u]!
      let labU := labels[u]!
      let hasAnyStep := !outU.isEmpty || !innU.isEmpty || !loU.isEmpty
      for j in (labelList[u]!).filter (fun j => match t.nodes.getD j .top with | .all ρ' _ => sctx.ctx.affSet.contains ρ' | _ => false) do
        if uBad then break
        if let .all ρ' g' := t.nodes.getD j .top then
          if sctx.ctx.affSet.contains ρ' then
            let q0 := auto.init.getD ρ' 0
            if hasAnyStep && auto.nullable.getD q0 false && !labU.contains g' then
              nullAdds := nullAdds.push (u, g')
            let step0 := auto.step.getD q0 {}
            if !step0.isEmpty then
              let stVis := sctx.ctx.visByPair.getD (ρ', g') {}
              for e in outU do
                match e.target with
                | .localNode u' =>
                  if u' < curM && !bad.getD u' true then
                    if let some q' := step0[e.role]? then
                      (visMap, queues, touchedPairs) := enqP visMap queues touchedPairs (ρ', g') u' q'
                | .satNode v =>
                  let cv := sctx.ctx.stCanonArr.getD v v
                  if let some q' := step0[e.role]? then
                    if !stVis.contains (cv, q') then
                      if !sctx.ctx.stHasNom.getD v false && repSize + missSatList.size < maxNodes then
                        if !missSatV.contains v then
                          missSatV := missSatV.insert v
                          missSatList := missSatList.push v
                      else
                        uBad := true; break
              if !uBad then
                for (rIn, u') in innU do
                  if u' < curM && !bad.getD u' true then
                    if let some q' := step0[sctx.ix.inverse.getD rIn rIn]? then
                      (visMap, queues, touchedPairs) := enqP visMap queues touchedPairs (ρ', g') u' q'
                if !loU.isEmpty then
                  for a in loU do
                    if let some q' := step0[a]? then
                      (visMap, queues, touchedPairs) := enqP visMap queues touchedPairs (ρ', g') u q'
    if uBad then
      badNodes := badNodes.push u
      continue
    if hasStChain then
      for e in out[u]! do
        if let .satNode v := e.target then
          let cv := sctx.ctx.stCanonArr.getD v v
          let a := sctx.ix.inverse.getD e.role e.role
          for (ρ', g') in sctx.ctx.stChainAlls.getD cv #[] do
            let q0 := auto.init.getD ρ' 0
            if let some q' := (auto.step.getD q0 {})[a]? then
              (visMap, queues, touchedPairs) := enqP visMap queues touchedPairs (ρ', g') u q'
          for (ρ', g', q) in sctx.ctx.visByNode.getD cv #[] do
            if let some q' := (auto.step.getD q {})[a]? then
              (visMap, queues, touchedPairs) := enqP visMap queues touchedPairs (ρ', g') u q'
  return (visMap, queues, touchedPairs, missSatList, nullAdds, badNodes)

/-- Extracted Step 8 pre-compaction hygiene loop for `buildSharedLocalModel` (mutates only
    `bad` and `usedNomOverride`, eliminating 100+ nested `Prod` allocations per node). -/
private def sharedStep8Hygiene (t : Table) (sctx : CoupledSearchCtx) (curM : Nat)
    (labels : Array (Std.HashSet Nat)) (labelList : Array (Array Nat))
    (out : Array (Array LocalEdge)) (inn : Array (Array (Nat × Nat)))
    (loops : Array (Std.HashSet Nat)) (hasNom : Array Bool)
    (satToLoc : Std.HashMap Nat Nat) (allowCritNoms : Bool)
    (bad0 : Array Bool) : Array Bool × Std.HashMap Nat Nat := Id.run do
  let mut bad := bad0
  let mut usedNomOverride : Std.HashMap Nat Nat := {}
  for u in [0:curM] do
    if bad.getD u true then continue
    let lab := labels[u]!
    let ll := labelList[u]!
    for j in ll do
      match t.nodes.getD j .top with
      | .disj l r =>
        if !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
          bad := bad.set! u true; break
      | .some ρ f =>
        let sat := ((loops[u]!).contains ρ && lab.contains f) ||
          (out[u]!).any fun e =>
            (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
            (match e.target with
             | .localNode u' => !bad.getD u' true && (labels.getD u' {}).contains f
             | .satNode v => (sctx.st.labels.getD v {}).contains f)
        if !sat then bad := bad.set! u true; break
      | .min cnt ρ f =>
        if cnt ≥ 1 then
          let nSat := sctx.st.rep.size
          let keyNom := fun (e : LocalEdge) => match e.target with
            | .localNode u' =>
              ((labelList.getD u' #[]).foldl (init := (none : Option Nat)) fun best k =>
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
            let (tOk, tLab, tNom) := match e.target with
              | .localNode u' => (!bad.getD u' true, labels.getD u' {}, hasNom.getD u' false)
              | .satNode v => (true, sctx.st.labels.getD v {}, sctx.ctx.stHasNom.getD v false)
            tOk && !tNom && (sctx.ix.superRoles.getD e.role #[]).contains ρ && tLab.contains f)
            (out[u]!).toList).foldl (fun acc e => acc + e.count) 0
          let haveNom := (collectMinNomWitnesses [] keyNom (fun e =>
            let (tOk, tLab, tNom) := match e.target with
              | .localNode u' => (!bad.getD u' true, labels.getD u' {}, hasNom.getD u' false)
              | .satNode v => (true, sctx.st.labels.getD v {}, sctx.ctx.stHasNom.getD v false)
            tOk && tNom && (sctx.ix.superRoles.getD e.role #[]).contains ρ && tLab.contains f)
            (out[u]!).toList).length
          let sat :=
            (cnt == 1 && (loops[u]!).contains ρ && lab.contains f) ||
            (cnt == 1 && (out[u]!).any fun e =>
              (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
              (match e.target with
               | .localNode u' => !bad.getD u' true && (labels.getD u' {}).contains f
               | .satNode v => (sctx.st.labels.getD v {}).contains f)) ||
            (out[u]!).any (fun e => e.role == ρ && e.filler == f && e.count ≥ cnt) ||
            (haveNonNom + haveNom ≥ cnt)
          if !sat then bad := bad.set! u true; break
      | .max cnt sRole d =>
        let mut grps : Std.HashMap Nat Nat := {}
        for e in out[u]! do
          if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
            let tLab := match e.target with
              | .localNode u' => labels.getD u' {}
              | .satNode v => sctx.st.labels.getD v {}
            if tLab.contains d then
              grps := grps.alter e.group fun o => some (max e.count (o.getD 0))
        let selfC := if (loops[u]!).contains sRole && lab.contains d then 1 else 0
        let mc := grps.toArray.foldl (fun acc x => acc + x.2) selfC
        if mc > cnt then bad := bad.set! u true; break
        if hasNom.getD u false then
          let selfCanon := ll.all fun jn =>
            match t.nodes.getD jn .top with
            | .atom (.nom _ true) =>
              match sctx.st.nodeOf[jn]? with
              | some r => satToLoc[r]? == some u
              | none => false
            | _ => true
          let incOk := (inn[u]!).all fun p =>
            bad.getD p.2 true ||
            !(sctx.ix.superRoles.getD (sctx.ix.inverse.getD p.1 p.1) #[]).contains sRole ||
            (selfCanon && hasNom.getD p.2 false &&
              (out[u]!).any fun e' =>
                (sctx.ix.superRoles.getD e'.role #[]).contains sRole && e'.target == .localNode p.2)
          let loOk := (loops[u]!).fold (init := true) fun acc ρ =>
            acc && !(sctx.ix.superRoles.getD ρ #[]).contains sRole
          let outCnt := (out[u]!).foldl (init := 0) fun acc e =>
            if (sctx.ix.superRoles.getD e.role #[]).contains sRole then acc + e.count else acc
          if !incOk || !loOk || outCnt > cnt then
            bad := bad.set! u true; break
        if mc == cnt && !hasNom.getD u false then
          let invS := sctx.ix.inverse.getD sRole sRole
          for (rIn, pSrc) in inn[u]! do
            if !bad.getD pSrc true && (sctx.ix.superRoles.getD rIn #[]).contains invS then
              let pLab := labels[pSrc]!
              let okP := !pLab.contains d && match sctx.dualOf.getD d none with
                | some nd => pLab.contains nd | none => false
              if !okP then bad := bad.set! pSrc true
      | .atom (.nom _ true) =>
        if (sctx.diffIndByNom.getD j #[]).any (fun (jb, _) => lab.contains jb) then
          bad := bad.set! u true; break
        match sctx.st.nodeOf[j]? with
        | none => bad := bad.set! u true; break
        | some r =>
          if !sctx.satActive.getD r false then
            if allowCritNoms then
              match satToLoc[r]? with
              | some uR =>
                if bad.getD uR true then bad := bad.set! u true; break
                else if u != uR then
                  if !(ll.all (labels[uR]!).contains && (labelList[uR]!).all lab.contains) then
                    bad := bad.set! u true; break
              | none => bad := bad.set! u true; break
            else
              bad := bad.set! u true; break
          else
            let rLab := sctx.st.labels.getD r {}
            if !(sctx.st.labelList.getD r #[]).all lab.contains then
              bad := bad.set! u true; break
            let hasExtra := ll.any fun k => !rLab.contains k
            if hasExtra then
              if !sctx.ctx.stNomCanOverride.getD r false then
                bad := bad.set! u true; break
              match usedNomOverride[r]? with
              | some uPrev =>
                if uPrev != u &&
                   !(ll.all (labels[uPrev]!).contains && (labelList[uPrev]!).all lab.contains) then
                  bad := bad.set! u true; break
              | none =>
                usedNomOverride := usedNomOverride.insert r u
      | _ => pure ()
  return (bad, usedNomOverride)

/-- Prepare the full positive hub and 16 partitioned slice seed inputs when `m0 * unsupTBox > 2M`.
    Returns `some (gFull, sctxSlice, sliceSeeds)` so callers can build slices in parallel. -/
def buildHubSliceInputs (c : CoreTBox p) (sctx : CoupledSearchCtx) :
    Option (LocalGraph × CoupledSearchCtx × Array (Array Nat)) := Id.run do
  if sctx.hasAnyNom || sctx.ctx.unsupTBox.size ≤ 32 then return none
  let n := sctx.st.rep.size
  let mut m0 := 0
  for v in [0:n] do
    if sctx.crit.getD v false && !sctx.st.clashed.getD v false then m0 := m0 + 1
  if m0 == 0 || m0 * sctx.ctx.unsupTBox.size ≤ 2_000_000 then return none
  let some topJ := sctx.topId | return none
  let t := c.table
  let mut seenF : Std.HashSet Nat := {}
  let mut fillers : Array Nat := #[]
  for ds in sctx.unsupDuals do
    for nk in ds do
      if let .some _ f := t.nodes.getD nk .top then
        if !seenF.contains f && sctx.isPoolSafeFiller.getD f false then
          seenF := seenF.insert f
          fillers := fillers.push f
  if fillers.size ≤ 32 then return none
  let fullSeeds := #[topJ] ++ fillers
  let .sat gFull := searchSatCoupledOnce c sctx fullSeeds {} 400 | return none
  if gFull.rep.size > 4 || !gFull.nomOverrides.isEmpty then return none
  if fillers.size < 256 then
    return some (gFull, sctx, #[])
  let (st1, crit1) := graftStateWithNodeOf sctx.st sctx.crit gFull
  let ctx1 := buildLocalCertCtx c sctx.ix st1 crit1
  let sctxSlice : CoupledSearchCtx :=
    { buildCoupledSearchCtx c sctx.ix st1 crit1 ctx1 (some sctx.origNodeCount) (some sctx.origNodeOf) with
      maxLocalNodes := 16, noBatchPool := true }
  -- Build `#[topJ]` (all-RHS / zero-positive-filler hub, which refutes all positive classes for
  -- negated-filler queries in O(1)) plus `2 * numBits` binary bit-slices (≤ 24 slices for ≤ 4096
  -- fillers): any two distinct fillers differ in at least one bit, so for leaf negated-filler
  -- classes the matching slices in `sharedRefs` bulk-refute all non-subsumers in O(1).
  let mut numBits := 1
  while numBits < 12 && (1 <<< numBits) < fillers.size do
    numBits := numBits + 1
  let mut sliceSeeds : Array (Array Nat) := Array.mkEmpty (2 * numBits + 1)
  sliceSeeds := sliceSeeds.push #[topJ]
  for b in [0:numBits] do
    let mut s0 : Array Nat := #[topJ]
    let mut s1 : Array Nat := #[topJ]
    for i in [0:fillers.size] do
      if ((i >>> b) &&& 1) == 0 then s0 := s0.push fillers[i]!
      else s1 := s1.push fillers[i]!
    if s0.size > 1 then sliceSeeds := sliceSeeds.push s0
    if s1.size > 1 then sliceSeeds := sliceSeeds.push s1
  return some (gFull, sctxSlice, sliceSeeds)

/-- Build one partitioned slice hub against `sctxSlice` (with `gFull` temporarily grafted). -/
def buildOneHubSlice (c : CoreTBox p) (sctxSlice : CoupledSearchCtx) (seeds : Array Nat) :
    Option LocalGraph := Id.run do
  if seeds.isEmpty then return none
  let (u0, s0) := SatState.empty.allocNode c sctxSlice seeds[0]!
  let mut sInit := s0
  for i in [1:seeds.size] do
    sInit := sInit.addLabel c sctxSlice u0 seeds[i]!
  if sInit.clashed then return none
  let (rS, _) := searchSatAux c sctxSlice {} true 32 sInit 0
  match rS with
  | .sat gS => if gS.rep.size ≤ 4 && gS.nomOverrides.isEmpty then some gS else none
  | _ => none

/-- Combine `gFull` and any certified slice hubs into one `LocalGraph`, remapping edges that
    pointed to the temporarily-grafted `gFull` (`.satNode (n + u)`) back to `.localNode u`. -/
def packHubSlices (n : Nat) (gFull : LocalGraph) (slices : List (Option LocalGraph)) : LocalGraph := Id.run do
  let parts : Array LocalGraph := #[gFull] ++ (slices.filterMap id).toArray
  if parts.size == 1 then return gFull
  let mut rep : Array Nat := #[]
  let mut labels : Array (Std.HashSet Nat) := #[]
  let mut labelList : Array (Array Nat) := #[]
  let mut out : Array (Array LocalEdge) := #[]
  let mut loops : Array (Std.HashSet Nat) := #[]
  let mut pIdx := 0
  for gP in parts do
    let base := rep.size
    for u in [0:gP.rep.size] do
      rep := rep.push gP.rep[u]!
      labels := labels.push gP.labels[u]!
      labelList := labelList.push gP.labelList[u]!
      let es := (gP.out[u]!).map fun e => match e.target with
        | .localNode x => { e with target := .localNode (base + x) }
        | .satNode v =>
          if pIdx > 0 && v ≥ n then { e with target := .localNode (v - n) }
          else e
      out := out.push es
      loops := loops.push gP.loops[u]!
    pIdx := pIdx + 1
  return { rep, labels, labelList, out, loops }

/-- Build one shared multi-root certified `LocalGraph` covering as many critical non-clashed
    saturation nodes as possible. `prefSeed` rotates disjunct selection so multiple shared
    models bulk-refute non-entailed disjuncts in O(1) per class. -/
def buildSharedLocalModel (c : CoreTBox p) (sctx : CoupledSearchCtx) (prefSeed : Nat := 0)
    (allowCritNoms : Bool := false) :
    Option LocalGraph := Id.run do
  let n := sctx.st.rep.size
  let t := c.table
  let mut critNodes : Array Nat := #[]
  let mut satToLoc : Std.HashMap Nat Nat := {}
  for v in [0:n] do
    if sctx.crit.getD v false && !sctx.st.clashed.getD v false then
      let u := critNodes.size
      critNodes := critNodes.push v
      satToLoc := satToLoc.insert v u
  let m0 := critNodes.size
  if m0 == 0 then return none
  if m0 * sctx.ctx.unsupTBox.size > 2_000_000 then
    if prefSeed == 0 && !allowCritNoms then
      if let some (gFull, sctxSlice, sliceSeeds) := buildHubSliceInputs c sctx then
        let slices := sliceSeeds.toList.map (buildOneHubSlice c sctxSlice)
        return some (packHubSlices n gFull slices)
    return none
  let maxNodes := m0 + max 4096 (m0 / 4)

  -- Initialize arrays with copy-on-write sharing from `st`
  let mut rep : Array Nat := Array.mkEmpty m0
  let mut labels : Array (Std.HashSet Nat) := Array.mkEmpty m0
  let mut labelList : Array (Array Nat) := Array.mkEmpty m0
  let mut out : Array (Array LocalEdge) := Array.mkEmpty m0
  let mut inn : Array (Array (Nat × Nat)) := Array.replicate m0 #[]
  let mut loops : Array (Std.HashSet Nat) := Array.mkEmpty m0
  let mut bad : Array Bool := Array.replicate m0 false
  let mut hasNom : Array Bool := Array.replicate m0 false
  let mut hasAffAll : Array Bool := Array.replicate m0 false
  let mut unsupClean : Array Bool := Array.replicate m0 false
  let mut nextGroup : Array Nat := Array.mkEmpty m0
  let mut openDisjNodes : Array Nat := #[]
  let mut maxNodesArr : Array Nat := #[]
  let mut dataNodes : Array Nat := #[]
  let mut hasMaxNode : Std.HashSet Nat := {}
  let mut hasDataNode : Std.HashSet Nat := {}
  let mut queue : Array (Nat × Nat) := #[]
  let mut newExists : Array (Nat × Nat × Nat × Nat) := #[]

  -- Helper: check whether keeping/adding a graft edge `(u, ρ, f, cnt, .satNode v)` is safe.
  let canGraftSat := fun (labU : Std.HashSet Nat) (llU : Array Nat) (ρ f cnt v : Nat) => Id.run do
    if !sctx.satActive.getD v false || sctx.ctx.stPredSet.contains v then return (false, (#[] : Array Nat))
    let vLab := sctx.st.labels.getD v {}
    let vHasNom := sctx.ctx.stHasNom.getD v false
    if !vLab.contains f || (vHasNom && cnt > 1) || edgeHasCharClash sctx ρ vHasNom then
      return (false, #[])
    let sup := sctx.ix.superRoles.getD ρ #[]
    let invR := sctx.ix.inverse.getD ρ ρ
    let invSups := sctx.ix.superRoles.getD invR #[]
    for j in llU do
      match t.nodes.getD j .top with
      | .all ρ' g' =>
        if sup.contains ρ' && !vLab.contains g' then return (false, #[])
        if sctx.ctx.affSet.contains ρ' then
          if let some auto := sctx.ctx.auto? then
            let q0 := auto.init.getD ρ' 0
            let cv := sctx.ctx.stCanonArr.getD v v
            if let some q' := (auto.step.getD q0 {})[ρ]? then
              if !(sctx.ctx.visByPair.getD (ρ', g') {}).contains (cv, q') then
                return (false, #[])
      | .max _ sRole d =>
        if sup.contains sRole then
          let dec := vLab.contains d || match sctx.dualOf.getD d none with
            | some nd => vLab.contains nd | none => false
          if !dec then return (false, #[])
      | _ => pure ()
    for r in invSups do
      if !sctx.ctx.affSet.contains r then
        for (ff, kk) in sctx.ctx.existByRole.getD r #[] do
          if labU.contains ff && !vLab.contains kk then return (false, #[])
    if vHasNom then
      for j in sctx.st.labelList.getD v #[] do
        if let .max _ sRole _ := t.nodes.getD j .top then
          if invSups.contains sRole then return (false, #[])
    let mut backNeed : Array Nat := #[]
    let backMap := sctx.satBackAlls.getD v {}
    if !backMap.isEmpty then
      for r in invSups do
        for g' in backMap.getD r #[] do
          if !labU.contains g' then backNeed := backNeed.push g'
    for (sRole, d) in sctx.ctx.tightList.getD v #[] do
      if sup.contains (sctx.ix.inverse.getD sRole sRole) then
        if labU.contains d then return (false, #[])
        match sctx.dualOf.getD d none with
        | some nd => if !labU.contains nd then backNeed := backNeed.push nd
        | none => return (false, #[])
    return (true, backNeed)

  for u in [0:m0] do
    let v := critNodes[u]!
    let mut lab := sctx.st.labels.getD v {}
    let mut ll := sctx.st.labelList.getD v #[]
    let lo := sctx.st.loops.getD v {}
    rep := rep.push (sctx.st.rep.getD v 0)
    let edgesSt := sctx.st.out.getD v #[]
    let mut locEdges : Array LocalEdge := Array.mkEmpty edgesSt.size
    let mut maxGrp := 0
    for e in edgesSt do
      if e.group + 1 > maxGrp then maxGrp := e.group + 1
      match satToLoc[e.target]? with
      | some u' =>
        locEdges := locEdges.push {
          role := e.role, filler := e.filler, target := .localNode u',
          count := e.count, group := e.group
        }
      | none =>
        let (okG, backNeed) := canGraftSat lab ll e.role e.filler e.count e.target
        if okG then
          locEdges := locEdges.push {
            role := e.role, filler := e.filler, target := .satNode e.target,
            count := e.count, group := e.group
          }
          for g' in backNeed do
            if !lab.contains g' then
              lab := lab.insert g'; ll := ll.push g'; queue := queue.push (u, g')
        else
          newExists := newExists.push (u, e.role, e.filler, e.count)
    labels := labels.push lab
    labelList := labelList.push ll
    loops := loops.push lo
    out := out.push locEdges
    nextGroup := nextGroup.push maxGrp
    let mut hasOpenDisj := false
    for j in ll do
      if sctx.isAffAllArr.getD j false then hasAffAll := hasAffAll.set! u true
      if sctx.isDataId.getD j false && !hasDataNode.contains u then
        hasDataNode := hasDataNode.insert u
        dataNodes := dataNodes.push u
      match t.nodes.getD j .top with
      | .disj l r =>
        if !hasOpenDisj &&
           !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
          hasOpenDisj := true
      | .max .. =>
        if !hasMaxNode.contains u then
          hasMaxNode := hasMaxNode.insert u
          maxNodesArr := maxNodesArr.push u
      | .atom (.nom _ true) =>
        hasNom := hasNom.set! u true
        queue := queue.push (u, j)
      | _ => pure ()
    if hasOpenDisj then openDisjNodes := openDisjNodes.push u

  for u in [0:m0] do
    for e in out[u]! do
      if let .localNode u' := e.target then
        if u' < inn.size then
          inn := inn.modify u' (·.push (e.role, u))

  -- Worklists & tracking for incremental propagation
  let mut qHead : Nat := 0
  let mut eHead : Nat := 0
  let mut nomClaimedBy : Std.HashMap Nat Nat := {}  -- satNomNode r ↦ claiming local u
  let mut disjLeavesCache : Std.HashMap Nat (Array Nat) := {}
  let mut seedToNode : Std.HashMap (Array Nat) Nat := {}

  let checkLabelClash := fun (lab : Std.HashSet Nat) (j : Nat) =>
    (match c.concept j with | .bottom => true | _ => false) ||
    (match sctx.dualOf.getD j none with | some nj => lab.contains nj | none => false) ||
    (match sctx.st.nodeOf[j]? with
      | some v => v < sctx.st.rep.size && sctx.st.clashed.getD v false
      | none => false)

  let canSafelyAddLeaf := fun (u : Nat) (lab : Std.HashSet Nat) (ll : Array Nat) (d : Nat)
      (claimed : Std.HashMap Nat Nat) => Id.run do
    if checkLabelClash lab d then return false
    if let .atom (.nom _ true) := t.nodes.getD d .top then
      match sctx.st.nodeOf[d]? with
      | none => return false
      | some r =>
        for (jb, _) in sctx.diffIndByNom.getD d #[] do
          if lab.contains jb then return false
        if !sctx.satActive.getD r false then
          if !allowCritNoms || !satToLoc.contains r then return false
        else
          let rLab := sctx.st.labels.getD r {}
          let hasExtra := ll.any fun k => !rLab.contains k
          if hasExtra then
            if !sctx.ctx.stNomCanOverride.getD r false then return false
            match claimed[r]? with
            | some uPrev => if uPrev != u then return false
            | none => pure ()
    if let some vd := sctx.st.nodeOf[d]? then
      if vd < sctx.st.rep.size then
        for k in sctx.st.labelList.getD vd #[] do
          if checkLabelClash lab k then return false
    return true

  -- Resolve open disjunctions, deterministic propagation, new existentials, `.max`, `unsupTBox`, chains
  let mut step6Dirty := true
  for _round in [0:20] do
    let mut changed := false

    -- 1. Resolve open disjunctions on `openDisjNodes` (skip on last rounds so queue drains!)
    if _round < 18 then
      let curDisj := openDisjNodes
      openDisjNodes := #[]
      for u in curDisj do
        if bad.getD u true then continue
        let mut madeChoice := false
        let llU := labelList[u]!
        for j in llU do
          if bad.getD u true then break
          if let .disj l r := t.nodes.getD j .top then
            let labU := labels[u]!
            if !labeledAlternative t labU t.nodes.size l && !labeledAlternative t labU t.nodes.size r then
              let leaves ← match disjLeavesCache[j]? with
                | some arr => pure arr
                | none =>
                  let arr := flattenDisjLeaves t (t.nodes.size + 1) j
                  disjLeavesCache := disjLeavesCache.insert j arr
                  pure arr
              let kLen := leaves.size
              if kLen == 0 then
                bad := bad.set! u true
                break
              let start := prefSeed % kLen
              let mut picked? : Option Nat := none
              for off in [0:kLen] do
                let cand := leaves[(start + off) % kLen]!
                if canSafelyAddLeaf u labU (labelList.getD u #[]) cand nomClaimedBy then
                  picked? := some cand
                  break
              match picked? with
              | some d =>
                if !(labels[u]!).contains d then
                  labels := labels.modify u (·.insert d)
                  labelList := labelList.modify u (·.push d)
                  if let .atom (.nom _ true) := t.nodes.getD d .top then
                    hasNom := hasNom.set! u true
                    if let some r := sctx.st.nodeOf[d]? then
                      let rLab := sctx.st.labels.getD r {}
                      if (labelList[u]!).any (fun k => !rLab.contains k) then
                        nomClaimedBy := nomClaimedBy.insert r u
                  queue := queue.push (u, d)
                  madeChoice := true
                  changed := true
              | none =>
                bad := bad.set! u true
                break
        if madeChoice && !bad.getD u true then
          openDisjNodes := openDisjNodes.push u

    -- 2. Deterministic worklist propagation
    while qHead < queue.size do
      let (u, j) := queue[qHead]!
      qHead := qHead + 1
      if u ≥ rep.size || bad.getD u true then continue
      unsupClean := unsupClean.set! u false
      if sctx.isAffAllArr.getD j false then hasAffAll := hasAffAll.set! u true

      -- Helper to push label `(u', k)` inline
      let mut pendingAdds : Array (Nat × Nat) := #[]

      -- 2a. Saturation transfer from `st.nodeOf[j]` (every `(u, j)` in `queue` is already unique via `labels[u]`)
      if let some v := sctx.st.nodeOf[j]? then
        if v < sctx.st.rep.size then
          if sctx.st.clashed.getD v false then
            bad := bad.set! u true
            continue
          for k in sctx.st.labelList.getD v #[] do
            if !(labels[u]!).contains k then pendingAdds := pendingAdds.push (u, k)

      -- 2b. Concept structural rules
      match t.nodes.getD j .top with
      | .conj l r =>
        pendingAdds := pendingAdds.push (u, l) |>.push (u, r)
      | .disj l r =>
        if !labeledAlternative t (labels[u]!) t.nodes.size l &&
           !labeledAlternative t (labels[u]!) t.nodes.size r then
          openDisjNodes := openDisjNodes.push u
      | .some ρ f =>
        newExists := newExists.push (u, ρ, f, 1)
      | .min cnt ρ f =>
        if cnt ≥ 1 then newExists := newExists.push (u, ρ, f, cnt)
      | .max .. =>
        if !hasMaxNode.contains u then
          hasMaxNode := hasMaxNode.insert u
          maxNodesArr := maxNodesArr.push u
      | .all ρ' g' =>
        if (loops[u]!).contains ρ' then
          pendingAdds := pendingAdds.push (u, g')
        for e in out[u]! do
          if (sctx.ix.superRoles.getD e.role #[]).contains ρ' then
            match e.target with
            | .localNode u' =>
              if u' < rep.size && !bad.getD u' true then
                pendingAdds := pendingAdds.push (u', g')
            | .satNode v =>
              if !(sctx.st.labels.getD v {}).contains g' then
                bad := bad.set! u true
        for (rIn, pSrc) in inn[u]! do
          if (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ' then
            if pSrc < rep.size && !bad.getD pSrc true then
              pendingAdds := pendingAdds.push (pSrc, g')
      | .atom (.self r true) =>
        if let some ρ := t.lookupRole r then
          let mut todo : Array Nat := #[ρ]
          let mut th := 0
          while th < todo.size && !bad.getD u true do
            let rLoop := todo[th]!
            th := th + 1
            if (loops[u]!).contains rLoop then continue
            if sctx.irrefByRole.contains rLoop || sctx.asymByRole.contains rLoop ||
               (sctx.disjByRole.getD rLoop #[]).any (fun (o, _, _) => (loops[u]!).contains o) then
              bad := bad.set! u true
              break
            loops := loops.modify u (·.insert rLoop)
            for sup in sctx.ix.superRoles.getD rLoop #[] do
              if !(loops[u]!).contains sup then todo := todo.push sup
            let invL := sctx.ix.inverse.getD rLoop rLoop
            if !(loops[u]!).contains invL then todo := todo.push invL
            for k in sctx.ctx.selfByRole.getD rLoop #[] do
              pendingAdds := pendingAdds.push (u, k)
            for supR in sctx.ix.superRoles.getD rLoop #[] do
              for (f, k) in sctx.ctx.existByRole.getD supR #[] do
                if (labels[u]!).contains f then pendingAdds := pendingAdds.push (u, k)
            for jj in labelList[u]! do
              if let .all ra ga := t.nodes.getD jj .top then
                if ra == rLoop then pendingAdds := pendingAdds.push (u, ga)
      | .atom (.self r false) =>
        if let some ρ := t.lookupRole r then
          if (loops[u]!).contains ρ then bad := bad.set! u true
      | .atom (.nom _ true) =>
        hasNom := hasNom.set! u true
        match sctx.st.nodeOf[j]? with
        | some r =>
          for (jb, _) in sctx.diffIndByNom.getD j #[] do
            if (labels[u]!).contains jb then bad := bad.set! u true
          if !sctx.satActive.getD r false then
            if allowCritNoms then
              match satToLoc[r]? with
              | some uR =>
                if uR < rep.size && !bad.getD uR true then
                  if u != uR then
                    for k in labelList[uR]! do
                      pendingAdds := pendingAdds.push (u, k)
                    for k in labelList[u]! do
                      pendingAdds := pendingAdds.push (uR, k)
                    for ρ in loops[uR]! do
                      if !(loops[u]!).contains ρ then loops := loops.modify u (·.insert ρ)
                    for ρ in loops[u]! do
                      if !(loops[uR]!).contains ρ then loops := loops.modify uR (·.insert ρ)
                else bad := bad.set! u true
              | none => bad := bad.set! u true
            else
              bad := bad.set! u true
          else
            for k in sctx.st.labelList.getD r #[] do
              pendingAdds := pendingAdds.push (u, k)
            for ρ in sctx.st.loops.getD r {} do
              if !(loops[u]!).contains ρ then
                loops := loops.modify u (·.insert ρ)
        | none => bad := bad.set! u true
      | _ => pure ()
      if allowCritNoms && !bad.getD u true && hasNom.getD u false then
        for jn in labelList[u]! do
          if let .atom (.nom _ true) := t.nodes.getD jn .top then
            if let some r := sctx.st.nodeOf[jn]? then
              if !sctx.satActive.getD r false then
                if let some uR := satToLoc[r]? then
                  if uR != u && uR < rep.size && !bad.getD uR true && !(labels[uR]!).contains j then
                    pendingAdds := pendingAdds.push (uR, j)

      if bad.getD u true then continue

      -- 2c. TBox told / conj / disj triggers
      for rhs in sctx.ctx.toldMap.getD j #[] do
        pendingAdds := pendingAdds.push (u, rhs)
      for (r, k) in sctx.ctx.conjByL.getD j #[] do
        if (labels[u]!).contains r then pendingAdds := pendingAdds.push (u, k)
      for (l, k) in sctx.conjByR.getD j #[] do
        if (labels[u]!).contains l then pendingAdds := pendingAdds.push (u, k)
      for k in sctx.ctx.disjByArg.getD j #[] do
        pendingAdds := pendingAdds.push (u, k)

      -- 2d. Loop existentials & incoming/outgoing `tboxExist` (O(1) via `hasExistFiller` + `existByRoleFiller`)
      if sctx.hasExistFiller.getD j false then
        let loU := loops[u]!
        if !loU.isEmpty then
          for ρ in loU do
            for supR in sctx.ix.superRoles.getD ρ #[] do
              for k in sctx.existByRoleFiller.getD (supR, j) #[] do
                pendingAdds := pendingAdds.push (u, k)
        for (rIn, pSrc) in inn[u]! do
          if pSrc < rep.size && !bad.getD pSrc true then
            for supR in sctx.ix.superRoles.getD rIn #[] do
              for k in sctx.existByRoleFiller.getD (supR, j) #[] do
                pendingAdds := pendingAdds.push (pSrc, k)
        for e in out[u]! do
          let invE := sctx.ix.inverse.getD e.role e.role
          for r in sctx.ix.superRoles.getD invE #[] do
            if !sctx.ctx.affSet.contains r then
              for k in sctx.existByRoleFiller.getD (r, j) #[] do
                match e.target with
                | .localNode u' =>
                  if u' < rep.size && !bad.getD u' true then
                    pendingAdds := pendingAdds.push (u', k)
                | .satNode v =>
                  if !(sctx.st.labels.getD v {}).contains k then
                    bad := bad.set! u true

      -- 2e. Positive data antecedents
      if sctx.isDataId.getD j false then
        if !hasDataNode.contains u then
          hasDataNode := hasDataNode.insert u
          dataNodes := dataNodes.push u
        if let some low := sctx.dataLowerArr.getD j none then
          for k in sctx.ctx.dataAnte do
            if !(labels[u]!).contains k then
              if dataForces p low (c.concept k) then
                pendingAdds := pendingAdds.push (u, k)

      -- Flush `pendingAdds`
      for (uTgt, kAdd) in pendingAdds do
        if uTgt ≥ rep.size || bad.getD uTgt true then continue
        if (labels[uTgt]!).contains kAdd then continue
        if checkLabelClash (labels[uTgt]!) kAdd then
          bad := bad.set! uTgt true
        else
          labels := labels.modify uTgt (·.insert kAdd)
          labelList := labelList.modify uTgt (·.push kAdd)
          if sctx.isDataId.getD kAdd false && !hasDataNode.contains uTgt then
            hasDataNode := hasDataNode.insert uTgt
            dataNodes := dataNodes.push uTgt
          if let .atom (.nom _ true) := t.nodes.getD kAdd .top then
            hasNom := hasNom.set! uTgt true
          queue := queue.push (uTgt, kAdd)
          changed := true

    -- 3. Witness any newly added existentials (skip on final drain rounds)
    if _round < 18 then
      while eHead < newExists.size do
      let (u, ρ, f, cnt) := newExists[eHead]!
      eHead := eHead + 1
      if u ≥ rep.size || bad.getD u true then continue
      let labU := labels[u]!
      let loU := loops[u]!
      let edgesU := out[u]!
      let alreadySat :=
        (cnt == 1 && loU.contains ρ && labU.contains f) ||
        (cnt == 1 && edgesU.any fun e =>
          (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
          (match e.target with
           | .localNode u' => (labels.getD u' {}).contains f
           | .satNode v => (sctx.st.labels.getD v {}).contains f)) ||
        edgesU.any (fun e => e.role == ρ && e.filler == f && e.count ≥ cnt) ||
        ((collectMinWitnesses [] (fun e =>
          let (tLab, tNom) := match e.target with
            | .localNode u' => (labels.getD u' {}, hasNom.getD u' false)
            | .satNode v => (sctx.st.labels.getD v {}, sctx.ctx.stHasNom.getD v false)
          !tNom && (sctx.ix.superRoles.getD e.role #[]).contains ρ && tLab.contains f)
          edgesU.toList).foldl (fun acc e => acc + e.count) 0 ≥ cnt)
      if alreadySat then continue

      let sup := sctx.ix.superRoles.getD ρ #[]
      let invR := sctx.ix.inverse.getD ρ ρ
      let invSups := sctx.ix.superRoles.getD invR #[]
      let mut added := false

      -- Try Strategy A: `.satNode v` graft
      if !sctx.ctx.hasNonSimpleChar then
        if let some v := sctx.st.nodeOf[f]? then
          let (okG, backNeed) := canGraftSat labU (labelList[u]!) ρ f cnt v
          if okG then
            let vLab := sctx.st.labels.getD v {}
            let grp := nextGroup[u]!
            nextGroup := nextGroup.set! u (grp + 1)
            out := out.modify u (·.push { role := ρ, filler := f, target := .satNode v, count := cnt, group := grp })
            for g' in backNeed do
              if !bad.getD u true && !(labels[u]!).contains g' then
                if checkLabelClash (labels[u]!) g' then bad := bad.set! u true
                else
                  labels := labels.modify u (·.insert g')
                  labelList := labelList.modify u (·.push g')
                  queue := queue.push (u, g')
            for r in sup do
              for (ff, kk) in sctx.ctx.existByRole.getD r #[] do
                if vLab.contains ff && !bad.getD u true && !(labels[u]!).contains kk then
                  if checkLabelClash (labels[u]!) kk then bad := bad.set! u true
                  else
                    labels := labels.modify u (·.insert kk)
                    labelList := labelList.modify u (·.push kk)
                    queue := queue.push (u, kk)
            added := true
            changed := true

      -- Try Strategy B: reuse existing `.localNode uf` from `satToLoc`
      if !added && !sctx.ctx.hasNonSimpleChar then
        if let some vf := sctx.st.nodeOf[f]? then
          if let some uf := satToLoc[vf]? then
            if uf < rep.size && !bad.getD uf true then
              let ufLab := labels[uf]!
              let ufHasNom := hasNom.getD uf false
              if ufLab.contains f && (!ufHasNom || cnt ≤ 1) && !edgeHasCharClash sctx ρ ufHasNom then
                let mut ok := true
                for j in labelList[u]! do
                  match t.nodes.getD j .top with
                  | .all ρ' g' =>
                    if sup.contains ρ' && !ufLab.contains g' then ok := false; break
                  | .max _ sRole d =>
                    if sup.contains sRole then
                      let dec := ufLab.contains d || match sctx.dualOf.getD d none with
                        | some nd => ufLab.contains nd | none => false
                      if !dec then ok := false; break
                  | _ => pure ()
                if ok then
                  for r in invSups do
                    if !sctx.ctx.affSet.contains r then
                      for (ff, kk) in sctx.ctx.existByRole.getD r #[] do
                        if labU.contains ff && !ufLab.contains kk then ok := false; break
                if ok && hasMaxNode.contains uf then ok := false
                if ok then
                  let grp := nextGroup[u]!
                  nextGroup := nextGroup.set! u (grp + 1)
                  out := out.modify u (·.push { role := ρ, filler := f, target := .localNode uf, count := cnt, group := grp })
                  inn := inn.modify uf (·.push (ρ, u))
                  for j in labelList[uf]! do
                    if let .all ρ' g' := t.nodes.getD j .top then
                      if invSups.contains ρ' && !bad.getD u true && !(labels[u]!).contains g' then
                        if checkLabelClash (labels[u]!) g' then bad := bad.set! u true
                        else
                          labels := labels.modify u (·.insert g')
                          labelList := labelList.modify u (·.push g')
                          queue := queue.push (u, g')
                  for r in sup do
                    for (ff, kk) in sctx.ctx.existByRole.getD r #[] do
                      if ufLab.contains ff && !bad.getD u true && !(labels[u]!).contains kk then
                        if checkLabelClash (labels[u]!) kk then bad := bad.set! u true
                        else
                          labels := labels.modify u (·.insert kk)
                          labelList := labelList.modify u (·.push kk)
                          queue := queue.push (u, kk)
                  added := true
                  changed := true

      -- Strategy C: deduplicate witness by sorted seed set, or allocate fresh local witness node
      if !added && !sctx.ctx.hasNonSimpleChar && !edgeHasCharClash sctx ρ false then
        let mut seedSet : Std.HashSet Nat := ({} : Std.HashSet Nat).insert f
        if let some topJ := sctx.topId then seedSet := seedSet.insert topJ
        for jj in labelList[u]! do
          if let .all ρ' g' := t.nodes.getD jj .top then
            if sup.contains ρ' then seedSet := seedSet.insert g'
        for r in invSups do
          if !sctx.ctx.affSet.contains r then
            for (ff, kk) in sctx.ctx.existByRole.getD r #[] do
              if labU.contains ff then seedSet := seedSet.insert kk
        let seedArr := seedSet.toArray.qsort (· < ·)
        let mut reused := false
        if let some uOld := seedToNode[seedArr]? then
          let maxConflict := hasMaxNode.contains uOld && (labelList[uOld]!).any fun j =>
            match t.nodes.getD j .top with
            | .max _ sRole _ => invSups.contains sRole
            | _ => false
          if uOld < rep.size && !bad.getD uOld true && !maxConflict &&
             (!hasNom.getD uOld false || cnt ≤ 1) && !edgeHasCharClash sctx ρ (hasNom.getD uOld false) then
            let uOldLab := labels[uOld]!
            let mut okReuse := true
            for jj in labelList[u]! do
              match t.nodes.getD jj .top with
              | .max _ sRole d =>
                if sup.contains sRole then
                  let dec := uOldLab.contains d || match sctx.dualOf.getD d none with
                    | some nd => uOldLab.contains nd | none => false
                  if !dec then okReuse := false; break
              | _ => pure ()
            if okReuse then
              let grp := nextGroup[u]!
              nextGroup := nextGroup.set! u (grp + 1)
              out := out.modify u (·.push { role := ρ, filler := f, target := .localNode uOld, count := cnt, group := grp })
              inn := inn.modify uOld (·.push (ρ, u))
              for j in labelList[uOld]! do
                if let .all ρ' g' := t.nodes.getD j .top then
                  if invSups.contains ρ' && !bad.getD u true && !(labels[u]!).contains g' then
                    if checkLabelClash (labels[u]!) g' then bad := bad.set! u true
                    else
                      labels := labels.modify u (·.insert g')
                      labelList := labelList.modify u (·.push g')
                      queue := queue.push (u, g')
              for r in sup do
                for (ff, kk) in sctx.ctx.existByRole.getD r #[] do
                  if uOldLab.contains ff && !bad.getD u true && !(labels[u]!).contains kk then
                    if checkLabelClash (labels[u]!) kk then bad := bad.set! u true
                    else
                      labels := labels.modify u (·.insert kk)
                      labelList := labelList.modify u (·.push kk)
                      queue := queue.push (u, kk)
              reused := true
              added := true
              changed := true
        if !reused && rep.size < maxNodes then
          let uNew := rep.size
          rep := rep.push f
          let labN : Std.HashSet Nat := {}
          let llN : Array Nat := #[]
          let mut loN : Std.HashSet Nat := {}
          for rRef in sctx.ctx.refIds do
            for supR in sctx.ix.superRoles.getD rRef #[] do
              loN := loN.insert supR
              loN := loN.insert (sctx.ix.inverse.getD supR supR)
          labels := labels.push labN
          labelList := labelList.push llN
          out := out.push #[]
          inn := inn.push #[(ρ, u)]
          loops := loops.push loN
          bad := bad.push false
          hasNom := hasNom.push false
          hasAffAll := hasAffAll.push false
          unsupClean := unsupClean.push false
          nextGroup := nextGroup.push 0
          seedToNode := seedToNode.insert seedArr uNew
          let grp := nextGroup[u]!
          nextGroup := nextGroup.set! u (grp + 1)
          out := out.modify u (·.push { role := ρ, filler := f, target := .localNode uNew, count := cnt, group := grp })
          for k in seedArr do
            if !bad.getD uNew true && !(labels[uNew]!).contains k then
              if checkLabelClash (labels[uNew]!) k then bad := bad.set! uNew true
              else
                labels := labels.modify uNew (·.insert k)
                labelList := labelList.modify uNew (·.push k)
                queue := queue.push (uNew, k)
          added := true
          changed := true

      if !added then
        bad := bad.set! u true

    -- 4. Resolve `.max` qualifier deciding & `maxTightParent` on `maxNodesArr`
    for u in maxNodesArr do
      if u ≥ rep.size || bad.getD u true then continue
      for j in (labelList[u]!).filter (fun j => match t.nodes.getD j .top with | .max .. => true | _ => false) do
        if bad.getD u true then break
        if let .max cnt sRole d := t.nodes.getD j .top then
          if sctx.ctx.affSet.contains sRole then
            bad := bad.set! u true; break
          if (loops[u]!).contains sRole then
            let dec := (labels[u]!).contains d || match sctx.dualOf.getD d none with
              | some nd => (labels[u]!).contains nd | none => false
            if !dec then
              match sctx.dualOf.getD d none with
              | some nd =>
                if !checkLabelClash (labels[u]!) nd then
                  labels := labels.modify u (·.insert nd)
                  labelList := labelList.modify u (·.push nd)
                  queue := queue.push (u, nd); changed := true
                else if !checkLabelClash (labels[u]!) d then
                  labels := labels.modify u (·.insert d)
                  labelList := labelList.modify u (·.push d)
                  queue := queue.push (u, d); changed := true
                else bad := bad.set! u true
              | none => bad := bad.set! u true
          for e in out[u]! do
            if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
              match e.target with
              | .localNode u' =>
                if u' < rep.size && !bad.getD u' true then
                  let dec := (labels[u']!).contains d || match sctx.dualOf.getD d none with
                    | some nd => (labels[u']!).contains nd | none => false
                  if !dec then
                    match sctx.dualOf.getD d none with
                    | some nd =>
                      if !checkLabelClash (labels[u']!) nd then
                        labels := labels.modify u' (·.insert nd)
                        labelList := labelList.modify u' (·.push nd)
                        queue := queue.push (u', nd); changed := true
                      else if !checkLabelClash (labels[u']!) d then
                        labels := labels.modify u' (·.insert d)
                        labelList := labelList.modify u' (·.push d)
                        queue := queue.push (u', d); changed := true
                      else bad := bad.set! u true
                    | none => bad := bad.set! u true
              | .satNode v =>
                let vLab := sctx.st.labels.getD v {}
                let dec := vLab.contains d || match sctx.dualOf.getD d none with
                  | some nd => vLab.contains nd | none => false
                if !dec then bad := bad.set! u true
          if !bad.getD u true then
            let mut grps : Std.HashMap Nat Nat := {}
            for e in out[u]! do
              if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
                let tLab := match e.target with
                  | .localNode u' => labels.getD u' {}
                  | .satNode v => sctx.st.labels.getD v {}
                if tLab.contains d then
                  grps := grps.alter e.group fun o => some (max e.count (o.getD 0))
            let selfC := if (loops[u]!).contains sRole && (labels[u]!).contains d then 1 else 0
            let mc := grps.toArray.foldl (fun acc x => acc + x.2) selfC
            if mc > cnt && _round < 18 then
              -- First split any qualifying edge with `count ≥ 2` into unit-count groups so distinct
              -- fillers (e.g. disjoint subclasses of `d`) can absorb the units via group merging!
              let edgesCur := out[u]!
              let mut splitDone := false
              let mut edgesSplit : Array LocalEdge := Array.mkEmpty edgesCur.size
              for e in edgesCur do
                if e.count ≥ 2 && (sctx.ix.superRoles.getD e.role #[]).contains sRole then
                  let tLab := match e.target with
                    | .localNode u' => labels.getD u' {}
                    | .satNode v => sctx.st.labels.getD v {}
                  if tLab.contains d then
                    edgesSplit := edgesSplit.push { e with count := 1 }
                    for _k in [1:e.count] do
                      let grpNew := nextGroup[u]!
                      nextGroup := nextGroup.set! u (grpNew + 1)
                      edgesSplit := edgesSplit.push { e with count := 1, group := grpNew }
                      if let .localNode u' := e.target then
                        inn := inn.modify u' (·.push (e.role, u))
                    splitDone := true
                  else edgesSplit := edgesSplit.push e
                else edgesSplit := edgesSplit.push e
              if splitDone then
                out := out.set! u edgesSplit
                changed := true
              let mut curMc := mc
              for _mIter in [0:4] do
               if curMc ≤ cnt then break
               let mut qualGroups : Array (Nat × LocalTarget) := #[]
               let mut seenG : Std.HashSet Nat := {}
               for e in out[u]! do
                 if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
                   let tLab := match e.target with
                     | .localNode u' => labels.getD u' {}
                     | .satNode v => sctx.st.labels.getD v {}
                   if tLab.contains d && !seenG.contains e.group then
                     seenG := seenG.insert e.group
                     qualGroups := qualGroups.push (e.group, e.target)
               if qualGroups.size ≤ 1 then break
               let canMergeGroups := fun (edgesU : Array LocalEdge) (g1 g2 : Nat) => Id.run do
                 for e1 in edgesU do
                   if e1.group != g1 then continue
                   let s1 := sctx.ix.superRoles.getD e1.role #[]
                   for e2 in edgesU do
                     if e2.group != g2 then continue
                     let s2 := sctx.ix.superRoles.getD e2.role #[]
                     for ρ in sctx.ctx.asymIds do
                       if s1.contains ρ && s2.contains (sctx.ix.inverse.getD ρ ρ) then return false
                     for (a, b) in sctx.ctx.disjIds do
                       if s1.contains a && s2.contains b then return false
                       if s1.contains (sctx.ix.inverse.getD a a) && s2.contains (sctx.ix.inverse.getD b b) then return false
                 return true
               let mut merged := false
               for aIdx in [0:qualGroups.size] do
                 if merged then break
                 let (g1, t1) := qualGroups.getD aIdx (0, .localNode 0)
                 for bIdx in [aIdx+1:qualGroups.size] do
                   let (g2, t2) := qualGroups.getD bIdx (0, .localNode 0)
                   if t1 == t2 &&
                      mergesBreakMinLevel c sctx labels hasNom labelList[u]! (out[u]!) sRole d g1 g2 true == 0 &&
                      canMergeGroups (out[u]!) g1 g2 then
                     let newEs := (out[u]!).map fun (e : LocalEdge) => if e.group == g2 then { e with group := g1 } else e
                     out := out.set! u newEs
                     changed := true; merged := true; curMc := curMc - 1; break
               -- Second try merging a group `gFrom` into an existing target `tKeep` whose labels
               -- already contain all fillers of `gFrom` (zero new nodes!)
               if !merged && qualGroups.size ≥ 2 then
                 for aIdx in [0:qualGroups.size] do
                   if merged then break
                   let (g1, t1) := qualGroups.getD aIdx (0, .localNode 0)
                   for bIdx in [aIdx+1:qualGroups.size] do
                     let (g2, t2) := qualGroups.getD bIdx (0, .localNode 0)
                     if t1 == t2 ||
                        mergesBreakMinLevel c sctx labels hasNom labelList[u]! (out[u]!) sRole d g1 g2 false > 0 ||
                        !canMergeGroups (out[u]!) g1 g2 then continue
                     let lab1 := match t1 with
                       | .localNode u1 => labels.getD u1 {}
                       | .satNode v1 => sctx.st.labels.getD v1 {}
                     let lab2 := match t2 with
                       | .localNode u2 => labels.getD u2 {}
                       | .satNode v2 => sctx.st.labels.getD v2 {}
                     let sub12 := (out[u]!).all fun e => e.group != g1 || lab2.contains e.filler
                     let sub21 := !sub12 && (out[u]!).all fun e => e.group != g2 || lab1.contains e.filler
                     let keepTarget? : Option LocalTarget :=
                       if sub12 then some t2 else if sub21 then some t1 else none
                     if let some tKeep := keepTarget? then
                       -- Verify `tKeep` accepts all edges of the absorbed group
                       let gAbs := if sub12 then g1 else g2
                       let okAbs : Bool := match tKeep with
                         | .satNode vK =>
                           (out[u]!).all fun e =>
                             if e.group != gAbs then true
                             else
                               let (okG, bn) := canGraftSat (labels[u]!) (labelList[u]!) e.role e.filler e.count vK
                               okG && bn.isEmpty
                         | .localNode uK =>
                           !hasMaxNode.contains uK &&
                           (out[u]!).all fun e =>
                             if e.group != gAbs then true
                             else !hasNom.getD uK false || e.count ≤ 1
                       if okAbs then
                         let gMin := min g1 g2
                         let newEs := (out[u]!).map fun (e : LocalEdge) =>
                           if e.group == g1 || e.group == g2 then { e with group := gMin, target := tKeep } else e
                         out := out.set! u newEs
                         if let .localNode u1 := t1 then
                           inn := inn.modify u1 (·.filter fun p => p.2 != u)
                           for e in newEs do
                             if e.target == .localNode u1 then inn := inn.modify u1 (·.push (e.role, u))
                         if let .localNode u2 := t2 then
                           inn := inn.modify u2 (·.filter fun p => p.2 != u)
                           for e in newEs do
                             if e.target == .localNode u2 then inn := inn.modify u2 (·.push (e.role, u))
                         changed := true; merged := true; curMc := curMc - 1; break
               if !merged && qualGroups.size ≥ 2 then
                 for aIdx in [0:qualGroups.size] do
                   if merged then break
                   let (g1, t1) := qualGroups.getD aIdx (0, .localNode 0)
                   for bIdx in [aIdx+1:qualGroups.size] do
                     let (g2, t2) := qualGroups.getD bIdx (0, .localNode 0)
                     if t1 == t2 ||
                        mergesBreakMinLevel c sctx labels hasNom labelList[u]! (out[u]!) sRole d g1 g2 false > 0 ||
                        !canMergeGroups (out[u]!) g1 g2 then continue
                     let ll1 : Array Nat := match t1 with
                       | .localNode u1 => labelList.getD u1 #[]
                       | .satNode v1 => sctx.st.labelList.getD v1 #[]
                     let ll2 : Array Nat := match t2 with
                       | .localNode u2 => labelList.getD u2 #[]
                       | .satNode v2 => sctx.st.labelList.getD v2 #[]
                     let mut mSet : Std.HashSet Nat := {}
                     let mut clashM := false
                     for k in ll1 do
                       if !mSet.contains k then
                         if checkLabelClash mSet k then clashM := true; break
                         mSet := mSet.insert k
                     if !clashM then
                       for k in ll2 do
                         if !mSet.contains k then
                           if checkLabelClash mSet k then clashM := true; break
                           mSet := mSet.insert k
                     if clashM then continue
                     let seedArr := mSet.toArray.qsort (· < ·)
                     let uTarget? : Option Nat ← match seedToNode[seedArr]? with
                       | some uOld =>
                         if uOld < rep.size && !bad.getD uOld true then pure (some uOld) else pure none
                       | none =>
                         if rep.size < maxNodes then
                           let uNew := rep.size
                           let repK := match t1 with
                             | .localNode u1 => rep.getD u1 d
                             | .satNode v1 => sctx.st.rep.getD v1 d
                           rep := rep.push repK
                           let mut loN : Std.HashSet Nat := {}
                           for rRef in sctx.ctx.refIds do
                             for supR in sctx.ix.superRoles.getD rRef #[] do
                               loN := loN.insert supR
                               loN := loN.insert (sctx.ix.inverse.getD supR supR)
                           labels := labels.push {}
                           labelList := labelList.push #[]
                           out := out.push #[]
                           inn := inn.push #[]
                           loops := loops.push loN
                           bad := bad.push false
                           hasNom := hasNom.push false
                           hasAffAll := hasAffAll.push false
                           unsupClean := unsupClean.push false
                           nextGroup := nextGroup.push 0
                           seedToNode := seedToNode.insert seedArr uNew
                           for k in seedArr do
                             if !bad.getD uNew true && !(labels[uNew]!).contains k then
                               if checkLabelClash (labels[uNew]!) k then bad := bad.set! uNew true
                               else
                                 labels := labels.modify uNew (·.insert k)
                                 labelList := labelList.modify uNew (·.push k)
                                 queue := queue.push (uNew, k)
                           pure (some uNew)
                         else pure none
                     if let some uM := uTarget? then
                       let gMin := min g1 g2
                       let mut newEs : Array LocalEdge := Array.mkEmpty (out[u]!).size
                       for e in out[u]! do
                         if e.group == g1 || e.group == g2 then
                           newEs := newEs.push { e with group := gMin, target := .localNode uM }
                         else
                           newEs := newEs.push e
                       out := out.set! u newEs
                       if let .localNode u1 := t1 then
                         inn := inn.modify u1 (·.filter fun p => p.2 != u)
                         for e in newEs do
                           if e.target == .localNode u1 then inn := inn.modify u1 (·.push (e.role, u))
                       if let .localNode u2 := t2 then
                         inn := inn.modify u2 (·.filter fun p => p.2 != u)
                         for e in newEs do
                           if e.target == .localNode u2 then inn := inn.modify u2 (·.push (e.role, u))
                       for e in newEs do
                         if e.group == gMin then inn := inn.modify uM (·.push (e.role, u))
                       changed := true; merged := true; curMc := curMc - 1; break
               if !merged then break
            else if mc == cnt && !hasNom.getD u false then
              let invS := sctx.ix.inverse.getD sRole sRole
              for (rIn, pSrc) in inn[u]! do
                if pSrc < rep.size && !bad.getD pSrc true && (sctx.ix.superRoles.getD rIn #[]).contains invS then
                  if (labels[pSrc]!).contains d then
                    bad := bad.set! pSrc true
                  else
                    match sctx.dualOf.getD d none with
                    | some nd =>
                      if !(labels[pSrc]!).contains nd then
                        if !checkLabelClash (labels[pSrc]!) nd then
                          labels := labels.modify pSrc (·.insert nd)
                          labelList := labelList.modify pSrc (·.push nd)
                          queue := queue.push (pSrc, nd); changed := true
                        else
                          bad := bad.set! pSrc true
                    | none => bad := bad.set! pSrc true

    -- 5. Resolve `unsupTBox` (only if non-empty, skipping unchanged nodes)
    if !sctx.ctx.unsupTBox.isEmpty then
      for u in [0:rep.size] do
        if bad.getD u true || unsupClean.getD u false then continue
        let mut uModified := false
        let labU0 := labels[u]!
        let viol := sctx.ctx.unsupTBox.filter fun (lhs, rhs) =>
          !labU0.contains rhs && !checkUnsupRefutedShared c sctx labU0 (t.nodes.size + 1) lhs
        for (lhs, rhs) in viol do
          if bad.getD u true then break
          if !(labels[u]!).contains rhs && !checkUnsupRefutedShared c sctx (labels[u]!) (t.nodes.size + 1) lhs then
            let duals := collectUnsupDualsShared c sctx (t.nodes.size + 1) lhs
            let mut fixed := false
            for nk in duals do
              match t.nodes.getD nk .top with
              | .some ρ f =>
                let alreadyWit := ((loops[u]!).contains ρ && (labels[u]!).contains f) ||
                  (out[u]!).any fun e =>
                    (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                    (match e.target with
                     | .localNode u' => (labels.getD u' {}).contains f
                     | .satNode v => (sctx.st.labels.getD v {}).contains f)
                if alreadyWit && !checkLabelClash (labels[u]!) nk then
                  labels := labels.modify u (·.insert nk)
                  labelList := labelList.modify u (·.push nk)
                  queue := queue.push (u, nk); changed := true; uModified := true; fixed := true; break
              | .min .. => pure ()
              | .max cntM sM dM =>
                -- Don't introduce a `.max cntM sM dM` if `u` already has `mc > cntM` or an edge with `count > cntM`
                let hasOverEdge := (out[u]!).any fun e =>
                  e.count > cntM && (sctx.ix.superRoles.getD e.role #[]).contains sM &&
                  (match e.target with
                   | .localNode u' => (labels.getD u' {}).contains dM
                   | .satNode v => (sctx.st.labels.getD v {}).contains dM)
                let hasOverMin := (labelList[u]!).any fun k0 =>
                  match t.nodes.getD k0 .top with
                  | .min kMin rMin fMin =>
                    kMin > cntM && (sctx.ix.superRoles.getD rMin #[]).contains sM && fMin == dM
                  | _ => false
                if !hasOverEdge && !hasOverMin && !checkLabelClash (labels[u]!) nk then
                  labels := labels.modify u (·.insert nk)
                  labelList := labelList.modify u (·.push nk)
                  queue := queue.push (u, nk); changed := true; uModified := true; fixed := true; break
              | _ =>
                if !checkLabelClash (labels[u]!) nk then
                  labels := labels.modify u (·.insert nk)
                  labelList := labelList.modify u (·.push nk)
                  queue := queue.push (u, nk); changed := true; uModified := true; fixed := true; break
            if !fixed && allowCritNoms && hasNom.getD u false then
              for nk in duals do
                if let .some ρ _ := t.nodes.getD nk .top then
                  let supR := sctx.ix.superRoles.getD ρ #[]
                  let hasRelAll := (labelList[u]!).any fun k0 =>
                    match t.nodes.getD k0 .top with
                    | .all ρ' _ => supR.contains ρ'
                    | _ => false
                  let hasRelMax := (labelList[u]!).any fun k0 =>
                    match t.nodes.getD k0 .top with
                    | .max _ sM _ => supR.contains sM
                    | _ => false
                  if hasRelAll && !hasRelMax && !checkLabelClash (labels[u]!) nk then
                    labels := labels.modify u (·.insert nk)
                    labelList := labelList.modify u (·.push nk)
                    queue := queue.push (u, nk); changed := true; uModified := true; fixed := true; break
            if !fixed && !checkLabelClash (labels[u]!) rhs then
              labels := labels.modify u (·.insert rhs)
              labelList := labelList.modify u (·.push rhs)
              queue := queue.push (u, rhs); changed := true; uModified := true; fixed := true
            if !fixed then bad := bad.set! u true
        if !uModified && !bad.getD u true then
          unsupClean := unsupClean.set! u true

    -- 6. Chain-universal and chain-existential propagation (only when `auto?.isSome` and `changed || step6Dirty`)
    if changed || step6Dirty then
     step6Dirty := false
     if let some auto := sctx.ctx.auto? then
      let curM := rep.size
      let (visMap0, queues0, touchedPairs, missSatList0, nullAdds, badNodes) :=
        sharedStep6Seed t sctx auto curM maxNodes rep.size labels labelList out inn loops bad hasAffAll
      let mut visMap := visMap0
      let mut queues := queues0
      let mut missSatList := missSatList0
      let mut missSatV : Std.HashSet Nat := missSatList0.foldl (fun s v => s.insert v) {}
      for uB in badNodes do bad := bad.set! uB true
      for (u, g') in nullAdds do
        if !bad.getD u true && !(labels[u]!).contains g' then
          if checkLabelClash (labels[u]!) g' then bad := bad.set! u true
          else
            labels := labels.modify u (·.insert g')
            labelList := labelList.modify u (·.push g')
            queue := queue.push (u, g'); changed := true
      for pg in touchedPairs do
        let g' := pg.2
        let stVis := sctx.ctx.visByPair.getD pg {}
        let mut vis := visMap.getD pg {}
        visMap := visMap.erase pg
        let mut qArr := queues.getD pg #[]
        queues := queues.erase pg
        let mut h := 0
        while h < qArr.size do
          let (u, q) := qArr[h]!
          h := h + 1
          if u ≥ curM || bad.getD u true then continue
          if auto.nullable.getD q false && !(labels[u]!).contains g' then
            if checkLabelClash (labels[u]!) g' then bad := bad.set! u true; continue
            else
              labels := labels.modify u (·.insert g')
              labelList := labelList.modify u (·.push g')
              queue := queue.push (u, g'); changed := true
          let stepQ := auto.step.getD q {}
          if stepQ.isEmpty then continue
          for e in out[u]! do
            match e.target with
            | .localNode u' =>
              if u' < curM && !bad.getD u' true then
                if let some q' := stepQ[e.role]? then
                  if !vis.contains (u', q') then
                    vis := vis.insert (u', q'); qArr := qArr.push (u', q')
            | .satNode v =>
              let cv := sctx.ctx.stCanonArr.getD v v
              if let some q' := stepQ[e.role]? then
                if !stVis.contains (cv, q') then
                  if !sctx.ctx.stHasNom.getD v false && rep.size + missSatList.size < maxNodes then
                    if !missSatV.contains v then
                      missSatV := missSatV.insert v
                      missSatList := missSatList.push v
                  else
                    bad := bad.set! u true; break
          if bad.getD u true then continue
          for (rIn, u') in inn[u]! do
            if u' < curM && !bad.getD u' true then
              if let some q' := stepQ[sctx.ix.inverse.getD rIn rIn]? then
                if !vis.contains (u', q') then
                  vis := vis.insert (u', q'); qArr := qArr.push (u', q')
          for a in loops[u]! do
            if let some q' := stepQ[a]? then
              if !vis.contains (u, q') then
                vis := vis.insert (u, q'); qArr := qArr.push (u, q')
      -- 6b. Chain-existential backward propagation (when `!chainExistTriples.isEmpty`)
      if !sctx.ctx.chainExistTriples.isEmpty then
        let mut locWit : Std.HashMap (Nat × Nat) (Std.HashSet Nat) := {}
        let mut witQ : Array (Nat × Nat × Nat) := #[]
        for u in [0:curM] do
          if bad.getD u true then continue
          for f in labelList[u]! do
            for q in sctx.ctx.accStatesForFiller.getD f #[] do
              if !(locWit.getD (u, q) {}).contains f then
                locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
                witQ := witQ.push (u, q, f)
          for e in out[u]! do
            if let .satNode v := e.target then
              let cv := sctx.ctx.stCanonArr.getD v v
              for q in sctx.ctx.relStates do
                if let some q' := (auto.step.getD q {})[e.role]? then
                  for f in sctx.ctx.witnessedAt.getD (cv, q') {} do
                    if !(locWit.getD (u, q) {}).contains f then
                      locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
                      witQ := witQ.push (u, q, f)
        let mut wh := 0
        while wh < witQ.size do
          let (u', q', f) := witQ[wh]!
          wh := wh + 1
          let rmap := sctx.ctx.revStepMap.getD q' {}
          if rmap.isEmpty then continue
          for (a, u) in inn[u']! do
            if u < curM && !bad.getD u true then
              for q in rmap.getD a #[] do
                if !(locWit.getD (u, q) {}).contains f then
                  locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
                  witQ := witQ.push (u, q, f)
          for e in out[u']! do
            if let .localNode u := e.target then
              if u < curM && !bad.getD u true then
                let a := sctx.ix.inverse.getD e.role e.role
                for q in rmap.getD a #[] do
                  if !(locWit.getD (u, q) {}).contains f then
                    locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
                    witQ := witQ.push (u, q, f)
          for a in loops[u']! do
            for q in rmap.getD a #[] do
              if !(locWit.getD (u', q) {}).contains f then
                locWit := locWit.alter (u', q) fun o => some ((o.getD {}).insert f)
                witQ := witQ.push (u', q, f)
        for ((u, q), fs) in locWit do
          if u < curM && !bad.getD u true then
            for f in fs do
              for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                if !(labels[u]!).contains k then
                  if checkLabelClash (labels[u]!) k then
                    bad := bad.set! u true
                  else
                    labels := labels.modify u (·.insert k)
                    labelList := labelList.modify u (·.push k)
                    queue := queue.push (u, k)
                    changed := true
                    step6Dirty := true
        -- Materialize non-nominal `.satNode v`s that gain a missing chain-existential via `inv(e.role)`.
        for u in [0:curM] do
          if bad.getD u true then continue
          for e in out[u]! do
            if let .satNode v := e.target then
              if !sctx.ctx.stHasNom.getD v false && !missSatV.contains v &&
                 rep.size + missSatList.size < maxNodes then
                let invA := sctx.ix.inverse.getD e.role e.role
                let cv := sctx.ctx.stCanonArr.getD v v
                let vLab := sctx.st.labels.getD v {}
                let mut needMat := false
                for q in sctx.ctx.relStates do
                  if let some q' := (auto.step.getD q {})[invA]? then
                    for f in locWit.getD (u, q') {} do
                      if !(sctx.ctx.witnessedAt.getD (cv, q) {}).contains f then
                        for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                          if !vLab.contains k then needMat := true; break
                        if needMat then break
                  if needMat then break
                if needMat then
                  missSatV := missSatV.insert v
                  missSatList := missSatList.push v
      -- Cleanly materialize the small set of non-nominal `.satNode v`s that blocked chain-universal
      -- or chain-existential propagation, and redirect all local edges pointing to them in a single pass.
      if !missSatList.isEmpty then
        let mut newMatMap : Std.HashMap Nat Nat := {}
        for v in missSatList do
          match satToLoc[v]? with
          | some uExisting => newMatMap := newMatMap.insert v uExisting
          | none =>
            if rep.size < maxNodes then
              let uV := rep.size
              let vEdgesSt := sctx.st.out.getD v #[]
              let mut vLocEdges : Array LocalEdge := Array.mkEmpty vEdgesSt.size
              let mut vMaxGrp := 0
              for e' in vEdgesSt do
                if e'.group + 1 > vMaxGrp then vMaxGrp := e'.group + 1
                match satToLoc[e'.target]? with
                | some u' =>
                  vLocEdges := vLocEdges.push {
                    role := e'.role, filler := e'.filler, target := .localNode u',
                    count := e'.count, group := e'.group
                  }
                | none =>
                  vLocEdges := vLocEdges.push {
                    role := e'.role, filler := e'.filler, target := .satNode e'.target,
                    count := e'.count, group := e'.group
                  }
              rep := rep.push (sctx.st.rep.getD v 0)
              labels := labels.push (sctx.st.labels.getD v {})
              labelList := labelList.push (sctx.st.labelList.getD v #[])
              loops := loops.push (sctx.st.loops.getD v {})
              out := out.push vLocEdges
              inn := inn.push #[]
              bad := bad.push false
              hasNom := hasNom.push false
              let vLLMat := sctx.st.labelList.getD v #[]
              hasAffAll := hasAffAll.push (vLLMat.any fun j => sctx.isAffAllArr.getD j false)
              unsupClean := unsupClean.push false
              nextGroup := nextGroup.push vMaxGrp
              satToLoc := satToLoc.insert v uV
              newMatMap := newMatMap.insert v uV
              for e' in vLocEdges do
                if let .localNode u' := e'.target then
                  if u' < inn.size then
                    inn := inn.modify u' (·.push (e'.role, uV))
              for j in sctx.st.labelList.getD v #[] do
                if sctx.isDataId.getD j false && !hasDataNode.contains uV then
                  hasDataNode := hasDataNode.insert uV; dataNodes := dataNodes.push uV
                if let .max .. := t.nodes.getD j .top then
                  if !hasMaxNode.contains uV then
                    hasMaxNode := hasMaxNode.insert uV; maxNodesArr := maxNodesArr.push uV
        -- Single pass: redirect all `.satNode v` edges in `out[0..rep.size)` where `v ∈ newMatMap`
        for u in [0:rep.size] do
          if bad.getD u true then continue
          let es := out[u]!
          let hasHit := es.any fun e => match e.target with
            | .satNode v => newMatMap.contains v
            | .localNode _ => false
          if hasHit then
            let newEs := es.map fun e => match e.target with
              | .satNode v => match newMatMap[v]? with
                | some uV => { e with target := .localNode uV }
                | none => e
              | .localNode _ => e
            for e in es do
              if let .satNode v := e.target then
                if let some uV := newMatMap[v]? then
                  inn := inn.modify uV (·.push (e.role, u))
            out := out.set! u newEs
            changed := true
            step6Dirty := true

    if !changed && qHead ≥ queue.size && eHead ≥ newExists.size && openDisjNodes.isEmpty then
      break

  -- 7. Data CSP validation on `dataNodes`
  for u in dataNodes do
    if u ≥ rep.size || bad.getD u true then continue
    let mut ds : List Concept := []
    for j in labelList[u]! do
      if sctx.isDataId.getD j false then ds := c.concept j :: ds
    if !ds.isEmpty then
      let csp := mkSubjectsDataCSP p [(0, ds)] []
      if !csp.isSROIQD || (solveDataCSP csp).isNone then
        bad := bad.set! u true

  -- 8. Pre-compaction per-node hygiene check & backward `bad` pruning
  let curM := rep.size
  let (bad8, usedNomOverride) :=
    sharedStep8Hygiene t sctx curM labels labelList out inn loops hasNom satToLoc allowCritNoms bad
  bad := bad8

  -- Ensure all surviving nominal-bearing nodes agree with `usedNomOverride` (handles nodes without
  -- extra labels that share a nominal with an overriding node).
  if !usedNomOverride.isEmpty then
    for u in [0:curM] do
      if bad.getD u true || !hasNom.getD u false then continue
      let lab := labels[u]!
      let ll := labelList[u]!
      for j in ll do
        if let .atom (.nom _ true) := t.nodes.getD j .top then
          if let some r := sctx.st.nodeOf[j]? then
            if let some uPrev := usedNomOverride[r]? then
              if bad.getD uPrev true ||
                 (uPrev != u && !(ll.all (labels[uPrev]!).contains && (labelList[uPrev]!).all lab.contains)) then
                bad := bad.set! u true; break

  -- Redirect edges pointing to an overridden `.satNode r` to `.localNode uOv` when safe;
  -- mark any node still pointing to a deactivated `.satNode v` as `bad`.
  let mut deactSet : Std.HashSet Nat := {}
  for (r, _) in usedNomOverride do
    deactSet := deactSet.insert r
    for v in sctx.ctx.stNomUsers.getD r #[] do
      deactSet := deactSet.insert v
  if !deactSet.isEmpty then
    for u in [0:curM] do
      if bad.getD u true then continue
      let mut newEdges : Array LocalEdge := Array.mkEmpty (out[u]!).size
      let mut okU := true
      for e in out[u]! do
        match e.target with
        | .satNode v =>
          if deactSet.contains v then
            match usedNomOverride[v]? with
            | some uOv =>
              if uOv < curM && !bad.getD uOv true then
                let invSups := sctx.ix.superRoles.getD (sctx.ix.inverse.getD e.role e.role) #[]
                let sup := sctx.ix.superRoles.getD e.role #[]
                let labU := labels[u]!
                let labOv := labels[uOv]!
                let backAllOk := (labelList[uOv]!).all fun j =>
                  match t.nodes.getD j .top with
                  | .all ρ' g' => !invSups.contains ρ' || labU.contains g'
                  | .max _ sRole _ => !invSups.contains sRole
                  | _ => true
                let fwdAllOk := (labelList[u]!).all fun j =>
                  match t.nodes.getD j .top with
                  | .all ρ' g' => !sup.contains ρ' || labOv.contains g'
                  | _ => true
                let existOk := sup.all fun r =>
                  sctx.ctx.affSet.contains r ||
                  (sctx.ctx.existByRole.getD r #[]).all fun (ff, kk) => !labOv.contains ff || labU.contains kk
                let invExistOk := invSups.all fun r =>
                  sctx.ctx.affSet.contains r ||
                  (sctx.ctx.existByRole.getD r #[]).all fun (ff, kk) => !labU.contains ff || labOv.contains kk
                if backAllOk && fwdAllOk && existOk && invExistOk && !hasMaxNode.contains uOv then
                  newEdges := newEdges.push { e with target := .localNode uOv }
                  inn := inn.modify uOv (·.push (e.role, u))
                else
                  okU := false; break
              else
                okU := false; break
            | none =>
              okU := false; break
          else
            newEdges := newEdges.push e
        | .localNode _ =>
          newEdges := newEdges.push e
      if !okU then
        bad := bad.set! u true
      else
        out := out.set! u newEdges

  -- Propagate `bad` backward along `inn` until fixpoint
  let mut badQ : Array Nat := #[]
  for u in [0:curM] do
    if bad.getD u false then badQ := badQ.push u
  let mut bh := 0
  while bh < badQ.size do
    let uBad := badQ[bh]!
    bh := bh + 1
    for (_, pSrc) in inn[uBad]! do
      if pSrc < curM && !bad.getD pSrc true then
        bad := bad.set! pSrc true
        badQ := badQ.push pSrc

  -- 9. Compact surviving nodes `0 .. m' - 1`
  let mut oldToNew : Array Nat := Array.replicate curM 0
  let mut survived : Array Nat := #[]
  for u in [0:curM] do
    if !bad.getD u true then
      oldToNew := oldToNew.set! u survived.size
      survived := survived.push u
  let m' := survived.size
  if m' == 0 then return none

  let mut cRep : Array Nat := Array.mkEmpty m'
  let mut cLabels : Array (Std.HashSet Nat) := Array.mkEmpty m'
  let mut cLabelList : Array (Array Nat) := Array.mkEmpty m'
  let mut cOut : Array (Array LocalEdge) := Array.mkEmpty m'
  let mut cLoops : Array (Std.HashSet Nat) := Array.mkEmpty m'
  for i in [0:m'] do
    let u := survived[i]!
    cRep := cRep.push rep[u]!
    cLabels := cLabels.push labels[u]!
    cLabelList := cLabelList.push labelList[u]!
    cLoops := cLoops.push loops[u]!
    let remapped := (out[u]!).map fun e =>
      match e.target with
      | .localNode u' => { e with target := .localNode oldToNew[u']! }
      | .satNode _v => e
    cOut := cOut.push remapped

  -- Attach `nomOverrides` for surviving nodes that extend overridable nominal saturation nodes
  let mut nomOverrides : Array (Nat × Nat) := #[]
  let mut overriddenR : Std.HashSet Nat := {}
  let mut claimedNew : Std.HashSet Nat := {}
  for i in [0:m'] do
    let uOld := survived[i]!
    if !hasNom.getD uOld false then continue
    let ll := cLabelList[i]!
    for j in ll do
      if let .atom (.nom _ true) := t.nodes.getD j .top then
        if let some r := sctx.st.nodeOf[j]? then
          if !overriddenR.contains r && sctx.ctx.stNomCanOverride.getD r false then
            let rLab := sctx.st.labels.getD r {}
            if ll.any (fun k => !rLab.contains k) then
              overriddenR := overriddenR.insert r
              let rRep := sctx.st.rep.getD r 0
              if !claimedNew.contains i then
                claimedNew := claimedNew.insert i
                cRep := cRep.set! i rRep
                nomOverrides := nomOverrides.push (r, i)
              else
                let uTwin := cRep.size
                cRep := cRep.push rRep
                cLabels := cLabels.push cLabels[i]!
                cLabelList := cLabelList.push ll
                cOut := cOut.push cOut[i]!
                cLoops := cLoops.push cLoops[i]!
                nomOverrides := nomOverrides.push (r, uTwin)

  let mut nomDeact : Array Nat := #[]
  let mut deactSeen : Std.HashSet Nat := {}
  let mut deactQ : Array Nat := #[]
  for (r, _) in nomOverrides do
    deactQ := deactQ.push r
  let mut dh : Nat := 0
  while dh < deactQ.size do
    let cur := deactQ[dh]!
    dh := dh + 1
    for v in sctx.ctx.stNomUsers.getD cur #[] do
      if !overriddenR.contains v && !deactSeen.contains v then
        deactSeen := deactSeen.insert v
        nomDeact := nomDeact.push v
        deactQ := deactQ.push v
    for (_, p) in sctx.st.inn.getD cur #[] do
      if p != cur && sctx.satActive.getD p false && !overriddenR.contains p && !deactSeen.contains p then
        deactSeen := deactSeen.insert p
        nomDeact := nomDeact.push p
        deactQ := deactQ.push p

  let g : LocalGraph := {
    rep := cRep, labels := cLabels, labelList := cLabelList,
    out := cOut, loops := cLoops, nomOverrides, nomDeact
  }
  return some g

end Sabrina.OWL2.SatGraph.Coupled
