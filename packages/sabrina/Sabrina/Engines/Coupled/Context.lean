import Sabrina.Kernel.LocalModelCheck
import Sabrina.Kernel.RefutationCheck
import Sabrina.Kernel.SaturationGraft
import Sabrina.Engines.Coupled.Params
import Sabrina.Engines.DataGroups
import Sabrina.Observability.Trace

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-! ### 1. Precomputed Immutable Search Context (`CoupledSearchCtx`) -/

private def mapPushArr {α β : Type} [BEq α] [Hashable α]
    (m : Std.HashMap α (Array β)) (k : α) (v : β) : Std.HashMap α (Array β) :=
  m.alter k fun old => some ((old.getD #[]).push v)

/-- The conjunctive axioms with one right side by their conjuncts, as positions in `tboxConjByNegRhs`. Such an axiom
says something about a node only if at most one conjunct is missing there, so one of any two is present. -/
structure ConjIndex where
  /-- The axioms with fewer than two conjuncts. -/
  short : Array Nat := #[]
  /-- The others, under their first two conjuncts. -/
  byLeaf : Std.HashMap Nat (Array Nat) := {}

def ConjIndex.build (axs : Array (Nat × Array Nat)) : ConjIndex := Id.run do
  let mut short : Array Nat := #[]
  let mut byLeaf : Std.HashMap Nat (Array Nat) := {}
  for h : i in [0:axs.size] do
    match axs[i].2[0]?, axs[i].2[1]? with
    | some a, some b =>
      byLeaf := mapPushArr byLeaf a i
      if a != b then byLeaf := mapPushArr byLeaf b i
    | _, _ => short := short.push i
  return { short, byLeaf }

/-- The axioms that may say something about a node with `labels`, in their order. -/
def ConjIndex.candidates (ix : ConjIndex) (labels : Array Nat) : Array Nat := Id.run do
  let mut found := ix.short
  for k in labels do
    if let some is := ix.byLeaf[k]? then found := found ++ is
  let mut out : Array Nat := Array.mkEmpty found.size
  for i in found.qsort (· < ·) do
    if out.back? != some i then out := out.push i
  return out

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
  conjIndex : Std.HashMap Nat ConjIndex := {}            -- the entries of `tboxConjByNegRhs` by their conjuncts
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
  dataAssByNom : Std.HashMap Nat (Array (Nat × Nat × Bool))
  /-- Positive data antecedents (`ctx.dataAnte`) indexed by data property IRI for O(1) lookup
      during `SatState.propagate` data-antecedent and data-CSP witness propagation. -/
  dataAnteByProp : Std.HashMap IRI (Array Nat) := {}
  /-- Precomputed reflexive-transitive super-properties for data properties in `p.subData`. -/
  dataSupersMap : Std.HashMap IRI (List IRI) := {}
  dataGroups : DataGroups := {}
  satActive : Array Bool                                 -- isActiveB st crit v
  -- Precomputed per-sat-node backward-universal list `(ρ', g')` for fast graft checks
  satBackAlls : Array (Std.HashMap Nat (Array Nat))
  satChainInByRole : Array (Std.HashMap Nat (Array (Nat × Array (Nat × Nat)))) := #[] -- v ↦ (stepRole ↦ #[(q', #[(ρ', g')])])
  relStepsByRole : Std.HashMap Nat (Array (Nat × Nat)) := {} -- stepRole ↦ #[(q, q')] for q ∈ ctx.relStates
  hasAnyNom : Bool := false
  hasMultiMin : Bool := false
  /-- How many labels a search may add for one unit of its budget, besides the unit of every step; 0: they are free.
      A step on a node with 800 labels costs far more than one on a node with 10 (`ore_ont_9577`). -/
  labelsPerCall : Nat := 0
  /-- Cap on local completion-graph nodes per query. Not ontology-tuned: `searchSatCoupled` doubles it
      (and quadruples the call budget) each time a query ends `.incomplete`. -/
  maxLocalNodes : Nat := 96
  -- An unmet at-least is witnessed by its shortfall only (existing witnesses count); the
  -- fallback search witnesses the full count instead.
  minShortfall : Bool := true
  /-- O(1) lookup `(role, filler) ↦ existConceptIds` from `ctx.existByRole`. -/
  existByRoleFiller : Std.HashMap (Nat × Nat) (Array Nat) := {}
  /-- The existentials themselves by role, and by role and filler, for proof steps that introduce one. -/
  introByRole : Std.HashMap Nat (Array (Nat × Nat)) := {}
  introByRoleFiller : Std.HashMap (Nat × Nat) (Array Nat) := {}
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
  /-- `k` can change a neighbour's `.max` decision when added to a node: a `.max` qualifier, the
      dual of one, or a nominal. Other labels leave the neighbours' `.max` bit alone. -/
  maxNbrRel : Array Bool := #[]
  /-- The source of an edge with this role counts towards a `.max` of the target: its inverse is under a role
      that some `.max` restricts. Other edges leave the target's `.max` bit alone. -/
  maxInRole : Array Bool := #[]
  /-- Whether concept `k` appears as a leaf/subterm of any `.disj` in `ctx.posSet` (so adding
      its dual can refute a disjunct during unit propagation in `SatState.propagateOneLabel`). -/
  inAnyDisj : Array Bool := #[]
  /-- Whether any positive nominal appears as a subterm of any `.disj` in `ctx.posSet`. -/
  hasNomInDisj : Bool := false
  /-- For each saturation node `v < origNodeCount`, the labels `k ∈ L(v)` whose own node's label
      `L(origNodeOf[k])` is not contained in `L(v)`. Transferring `L(v)` into a local node already
      transfers `L(origNodeOf[k])` for every other `k ∈ L(v)`, so those need no transfer of their
      own (search only; answers are checked independently). -/
  satTransferOpen : Array (Option (Std.HashSet Nat)) := #[]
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
  /-- Local node reuse aggressiveness: 2 = full (`exact + subRep + subAny + compatRep + self-loop`),
      1 = chain-guarded `exact + subRep + compatRep`, 0 = chain-guarded `exact` only. -/
  reuseMode : Nat := 2

/-- Exceptions to label-transfer closure (`CoupledSearchCtx.satTransferOpen`), computed in parallel.
    On extreme label graphs (`totalLabels > 2M`), compute only for critical nodes (`some opn`) and
    leave non-critical nodes `none` so `buildCoupledSearchCtx` stays sub-second. -/
def buildSatTransferOpen (st : State) (crit : Array Bool) (nodeOf : Std.HashMap Nat Nat) (limit : Nat) :
    Array (Option (Std.HashSet Nat)) :=
  let n := min limit st.rep.size
  let totalLabels := (List.range n).foldl (fun acc v => acc + (st.labelList.getD v #[]).size) 0
  let critOnly := totalLabels > 2_000_000
  let one (v : Nat) : Option (Std.HashSet Nat) :=
    if critOnly && !crit.getD v false then none
    else some <| Id.run do
      let lv := st.labels.getD v {}
      let lvSz := lv.size
      let mut out : Std.HashSet Nat := {}
      for k in st.labelList.getD v #[] do
        if let some w := nodeOf[k]? then
          if w < n && w != v then
            let lw := st.labelList.getD w #[]
            if lw.size > lvSz || !lw.all lv.contains then
              out := out.insert k
      return out
  let chunk := max 64 ((n + 127) / 128)
  let nChunks := (n + chunk - 1) / chunk
  let tasks := (List.range nChunks).map fun i => Task.spawn fun _ => Id.run do
    let lo := i * chunk
    let hi := min n (lo + chunk)
    let mut out : Array (Option (Std.HashSet Nat)) := Array.mkEmpty (hi - lo)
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
    (origNodeOf? : Option (Std.HashMap Nat Nat) := none)
    (baseSctx? : Option CoupledSearchCtx := none) : CoupledSearchCtx := Id.run do
  let t := c.table
  let csz := t.concepts.size
  let n := st.rep.size
  let (dualOf, isDataId, dataLowerArr, tboxByLhs, tboxByRhs, conjByR, disjByArgDir,
      irrefByRole, asymByRole, disjByRole, refArr, classAssByNom, sameIndByNom, diffIndByNom,
      objAssByNom, objAssByTgt, negObjByRole, dataAssByNom, relStepsByRole,
      existByRoleFiller, introByRole, introByRoleFiller, hasExistFiller, isUnsupArr, isAffAllArr, isObl, maxNbrRel, maxInRole,
      chainRel, chainEdgeRole, unsupEntries, unsupDuals, unsupByNegRhs, unsupAllByNegFiller,
      tboxAllByNegFiller, tboxConjByNegRhs, conjIndex, isNegRhs, dataAnteByProp, dataSupersMap, dataGroups,
      inAnyDisj, hasNomInDisj, hasAnyNom, hasMultiMin) :=
    match baseSctx? with
    | some bs =>
      (bs.dualOf, bs.isDataId, bs.dataLowerArr, bs.tboxByLhs, bs.tboxByRhs, bs.conjByR, bs.disjByArgDir,
       bs.irrefByRole, bs.asymByRole, bs.disjByRole, bs.refArr, bs.classAssByNom, bs.sameIndByNom, bs.diffIndByNom,
       bs.objAssByNom, bs.objAssByTgt, bs.negObjByRole, bs.dataAssByNom, bs.relStepsByRole,
       bs.existByRoleFiller, bs.introByRole, bs.introByRoleFiller, bs.hasExistFiller, bs.isUnsupArr, bs.isAffAllArr, bs.isObl, bs.maxNbrRel, bs.maxInRole,
       bs.chainRel, bs.chainEdgeRole, bs.unsupEntries, bs.unsupDuals, bs.unsupByNegRhs, bs.unsupAllByNegFiller,
       bs.tboxAllByNegFiller, bs.tboxConjByNegRhs, bs.conjIndex, bs.isNegRhs, bs.dataAnteByProp, bs.dataSupersMap, bs.dataGroups,
       bs.inAnyDisj, bs.hasNomInDisj, bs.hasAnyNom, bs.hasMultiMin)
    | none => Id.run do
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
      let relStepsByRole : Std.HashMap Nat (Array (Nat × Nat)) :=
        match ctx.auto? with
        | none => {}
        | some auto => Id.run do
          if ctx.chainExistTriples.isEmpty || ctx.relStates.isEmpty then return {}
          let mut mp : Std.HashMap Nat (Array (Nat × Nat)) := {}
          for q in ctx.relStates do
            for (r, q') in auto.stepList.getD q #[] do
              mp := mapPushArr mp r (q, q')
          return mp
      let mut existByRoleFiller : Std.HashMap (Nat × Nat) (Array Nat) := {}
      let mut hasExistFiller : Array Bool := Array.replicate csz false
      for (r, fks) in ctx.existByRole do
        for (f, k) in fks do
          existByRoleFiller := mapPushArr existByRoleFiller (r, f) k
          if f < hasExistFiller.size then
            hasExistFiller := hasExistFiller.set! f true
      let mut introByRole : Std.HashMap Nat (Array (Nat × Nat)) := {}
      let mut introByRoleFiller : Std.HashMap (Nat × Nat) (Array Nat) := {}
      for k in ctx.posSet do
        match t.nodes.getD k .top with
        | .some r f | .min 1 r f =>
          introByRole := mapPushArr introByRole r (f, k)
          introByRoleFiller := mapPushArr introByRoleFiller (r, f) k
        | _ => pure ()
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
      let maxNbrRel : Array Bool := Id.run do
        let mut a := Array.replicate csz false
        for k in [0:csz] do
          match t.nodes.getD k .top with
          | .max _ _ d =>
            a := a.setIfInBounds d true
            if let some nd := dualOf.getD d none then a := a.setIfInBounds nd true
          | .atom (.nom ..) => a := a.setIfInBounds k true
          | _ => pure ()
        return a
      let maxInRole : Array Bool := Id.run do
        let mut restricted := Array.replicate t.roles.size false
        for nd in t.nodes do
          if let .max _ r _ := nd then restricted := restricted.setIfInBounds r true
        return (Array.range t.roles.size).map fun r =>
          (ix.superRoles.getD (ix.inverse.getD r r) #[]).any (restricted.getD · false)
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
      let mut tboxAllByNegFiller : Std.HashMap Nat (Array (Nat × Nat)) := {}
      for (lhs, rhs) in c.tbox do
        if !isUnsupArr.getD lhs false && (dualOf.getD lhs none).isSome then
          if let .all ρ g := t.nodes.getD rhs .top then
            if let .lit gIri true := t.nodes.getD g .top then
              if gIri.startsWith "urn:sabrina:absorb" then
                if let some ng := dualOf.getD g none then
                  tboxAllByNegFiller := mapPushArr tboxAllByNegFiller ng (lhs, ρ)
      for (r, fks) in ctx.existByRole do
        if r < t.roles.size then
          let invR := ix.inverse.getD r r
          for (f, k) in fks do
            if (dualOf.getD f none).isSome then
              if let .lit kIri true := t.nodes.getD k .top then
                if kIri.startsWith "urn:sabrina:absorb" then
                  if let some nk := dualOf.getD k none then
                    tboxAllByNegFiller := mapPushArr tboxAllByNegFiller nk (f, invR)
      let mut tboxConjByNegRhs : Std.HashMap Nat (Array (Nat × Array Nat)) := {}
      for (rhs, lhss) in tboxByRhs do
        if let some nr := dualOf.getD rhs none then
          for lhs in lhss do
            if !isUnsupArr.getD lhs false then
              let lvs := collectLeavesAux (t.nodes.size + 1) lhs
              let isSomeLhs := t.nodes.size ≤ 4096 && match t.nodes.getD lhs .top with | .some .. => true | _ => false
              if lvs.size ≥ 2 || isSomeLhs then
                tboxConjByNegRhs := mapPushArr tboxConjByNegRhs nr (rhs, lvs)
      let conjIndex := tboxConjByNegRhs.map fun _ axs => ConjIndex.build axs
      let isNegRhs : Array Bool := (Array.range csz).map fun k =>
        unsupByNegRhs.contains k || unsupAllByNegFiller.contains k || tboxAllByNegFiller.contains k || tboxConjByNegRhs.contains k
      let dataAnteByProp : Std.HashMap IRI (Array Nat) := buildDataAnteByProp t ctx.dataAnte
      let dataSupersMap : Std.HashMap IRI (List IRI) := buildDataSupersMap p
      let asserted : Std.HashSet Nat := dataAssByNom.fold (init := {}) fun m _ ks => ks.foldl (fun m k => m.insert k.1) m
      let dataGroups := DataGroups.build p t.concepts asserted
      let (inAnyDisj, hasNomInDisj) : Array Bool × Bool := Id.run do
        let mut arr := Array.replicate csz false
        let mut nomInD := false
        let mut stack : Array Nat := #[]
        for k in ctx.posSet do
          if k < t.nodes.size then
            if let .disj l r := t.nodes.getD k .top then
              stack := stack.push l
              stack := stack.push r
        while !stack.isEmpty do
          let cur := stack.back!
          stack := stack.pop
          if cur < arr.size && !arr[cur]! then
            arr := arr.set! cur true
            match t.nodes.getD cur .top with
            | .disj l r | .conj l r =>
              stack := stack.push l
              stack := stack.push r
            | .atom (.nom _ true) => nomInD := true
            | _ => pure ()
        return (arr, nomInD)
      let hasAnyNom := t.nodes.any fun nd => match nd with | .atom (.nom _ true) => true | _ => false
      let hasMultiMin := t.nodes.any fun nd => match nd with | .min n _ _ => n ≥ 2 | _ => false
      return (dualOf, isDataId, dataLowerArr, tboxByLhs, tboxByRhs, conjByR, disjByArgDir,
        irrefByRole, asymByRole, disjByRole, refArr, classAssByNom, sameIndByNom, diffIndByNom,
        objAssByNom, objAssByTgt, negObjByRole, dataAssByNom, relStepsByRole,
        existByRoleFiller, introByRole, introByRoleFiller, hasExistFiller, isUnsupArr, isAffAllArr, isObl, maxNbrRel, maxInRole,
        chainRel, chainEdgeRole, unsupEntries, unsupDuals, unsupByNegRhs, unsupAllByNegFiller,
        tboxAllByNegFiller, tboxConjByNegRhs, conjIndex, isNegRhs, dataAnteByProp, dataSupersMap, dataGroups,
        inAnyDisj, hasNomInDisj, hasAnyNom, hasMultiMin)
  let satActive : Array Bool := Array.ofFn (n := n) fun v =>
    !crit.getD v.val false && !st.clashed.getD v.val false
  let satBackAlls : Array (Std.HashMap Nat (Array Nat)) :=
    let buildBackRange := fun (lo hi : Nat) => Id.run do
      let mut out : Array (Std.HashMap Nat (Array Nat)) := Array.mkEmpty (hi - lo)
      for v in [lo:hi] do
        if satActive.getD v false then
          let mut alls : Std.HashMap Nat (Array Nat) := {}
          for j in st.labelList.getD v #[] do
            if let .all ρ' g' := t.nodes.getD j .top then
              alls := mapPushArr alls ρ' g'
          out := out.push alls
        else
          out := out.push {}
      return out
    if n < 2048 then buildBackRange 0 n
    else Id.run do
      let chunks := 8
      let sz := (n + chunks - 1) / chunks
      let mut tasks : Array (Task (Array (Std.HashMap Nat (Array Nat)))) := #[]
      for k in [0:chunks] do
        let lo := k * sz
        let hi := min n (lo + sz)
        if lo < hi then
          tasks := tasks.push (Task.spawn fun _ => buildBackRange lo hi)
      let mut merged : Array (Std.HashMap Nat (Array Nat)) := Array.mkEmpty n
      for tk in tasks do
        for mp in tk.get do merged := merged.push mp
      return merged
  let satChainInByRole : Array (Std.HashMap Nat (Array (Nat × Array (Nat × Nat)))) :=
    match ctx.auto? with
    | none => #[]
    | some auto =>
      let buildRange := fun (lo hi : Nat) => Id.run do
        let mut out : Array (Std.HashMap Nat (Array (Nat × Array (Nat × Nat)))) := Array.mkEmpty (hi - lo)
        for v in [lo:hi] do
          let allsV := ctx.stChainAlls.getD v #[]
          let visV := ctx.visByNode.getD v #[]
          if !satActive.getD v false || (allsV.isEmpty && visV.isEmpty) then
            out := out.push {}
          else
            -- Group all `(ρ', g')` on `v` by their current automaton state `q` first so we expand
            -- `auto.stepList[q]` once per distinct state `q` instead of once per `(ρ', g')` pair.
            let mut qIdx : Std.HashMap Nat Nat := {}
            let mut qStates : Array Nat := #[]
            let mut qPairs : Array (Array (Nat × Nat)) := #[]
            for (ρ', g') in allsV do
              let q0 := auto.init.getD ρ' 0
              match qIdx[q0]? with
              | some qi => qPairs := qPairs.modify qi (·.push (ρ', g'))
              | none =>
                let qi := qStates.size
                qIdx := qIdx.insert q0 qi
                qStates := qStates.push q0
                qPairs := qPairs.push #[(ρ', g')]
            for x in visV do
              let (ρ', g', q) := unpackVisNode ctx.visNodeStrideG ctx.visNodeStrideQ x
              match qIdx[q]? with
              | some qi => qPairs := qPairs.modify qi (·.push (ρ', g'))
              | none =>
                let qi := qStates.size
                qIdx := qIdx.insert q qi
                qStates := qStates.push q
                qPairs := qPairs.push #[(ρ', g')]
            let mut byRole : Std.HashMap Nat (Array (Nat × Array (Nat × Nat))) := {}
            for qi in [0:qStates.size] do
              let q := qStates[qi]!
              let pairs := qPairs[qi]!
              for (a, q') in auto.stepList.getD q #[] do
                byRole := mapPushArr byRole a (q', pairs)
            out := out.push byRole
        return out
      if n < 1024 then buildRange 0 n
      else Id.run do
        let chunks := 8
        let sz := (n + chunks - 1) / chunks
        let mut tasks : Array (Task (Array (Std.HashMap Nat (Array (Nat × Array (Nat × Nat)))))) := #[]
        for k in [0:chunks] do
          let lo := k * sz
          let hi := min n (lo + sz)
          if lo < hi then
            tasks := tasks.push (Task.spawn fun _ => buildRange lo hi)
        let mut merged : Array (Std.HashMap Nat (Array (Nat × Array (Nat × Nat)))) := Array.mkEmpty n
        for tk in tasks do
          for mp in tk.get do merged := merged.push mp
        return merged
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
  if origN < n && !isPoolSafeFiller.isEmpty then
    for v in [origN:n] do
      if satActive.getD v false && !ctx.stHasNom.getD v false && !ctx.stPredSet.contains v then
        let llV := st.labelList.getD v #[]
        if llV.size ≥ 64 && llV.any (fun k => isPoolSafeFiller.getD k false) then
          hubSatNodes := hubSatNodes.push v
  let hubSatNode? : Option Nat := hubSatNodes[0]?
  return {
    ix, st, crit, ctx,
    origNodeCount := origNodeCount?.getD st.rep.size,
    origNodeOf := origNodeOf?.getD st.nodeOf,
    topId := ctx.topOpt,
    dualOf, isDataId, dataLowerArr,
    tboxByLhs, conjByR, disjByArgDir,
    irrefByRole, asymByRole, disjByRole, refArr,
    classAssByNom, sameIndByNom, diffIndByNom,
    objAssByNom, objAssByTgt, negObjByRole, dataAssByNom, dataAnteByProp, dataSupersMap, dataGroups,
    satActive, satBackAlls, satChainInByRole, relStepsByRole,
    hasAnyNom, hasMultiMin,
    tboxByRhs, unsupEntries, unsupDuals, isPoolSafeFiller, hubSatNode?, hubSatNodes,
    unsupByNegRhs, unsupAllByNegFiller, tboxAllByNegFiller, tboxConjByNegRhs, conjIndex, isNegRhs,
    existByRoleFiller, introByRole, introByRoleFiller, hasExistFiller, isUnsupArr, isAffAllArr, chainRel, chainEdgeRole, isObl, maxNbrRel, maxInRole,
    inAnyDisj, hasNomInDisj,
    satTransferOpen := buildSatTransferOpen st crit (origNodeOf?.getD st.nodeOf)
      (origNodeCount?.getD st.rep.size)
  }

/-- The conjunctive axioms whose right side a node refuses by its label `nr`, without those that cannot say anything
about a node with `labels`. A node with few labels does not read them all: `ore_ont_10080` has 22,000 disjoint pairs. -/
def CoupledSearchCtx.conjAxioms (sctx : CoupledSearchCtx) (nr : Nat) (labels : Array Nat) : Array (Nat × Array Nat) :=
  match sctx.tboxConjByNegRhs[nr]? with
  | none => #[]
  | some axs =>
    if axs.size ≤ labels.size then axs else match sctx.conjIndex[nr]? with
      | some ix => (ix.candidates labels).filterMap (axs[·]?)
      | none => axs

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

end Sabrina.OWL2.SatGraph.Coupled
