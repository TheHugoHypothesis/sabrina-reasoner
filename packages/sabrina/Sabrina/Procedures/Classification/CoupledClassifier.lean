import Sabrina.Procedures.Classification.SaturationClassifier
import Sabrina.Frontend.Preprocess.BinaryAbsorption
import Sabrina.Frontend.Preprocess.NominalAbsorption
import Sabrina.Procedures.Classification.HierarchyBuild
import Sabrina.Procedures.Classification.KnownPossible
import Sabrina.Engines.Coupled.Search
import Sabrina.Engines.Coupled.Params
import Sabrina.Engines.Hypertableau
import Sabrina.Observability.Trace
import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction
import Sabrina.Procedures.Classification.CustomDatatypeSandwich

/-! # Certified classifier coupling global saturation with tableau search

    Combines certified global saturation (`runWithABox` + `certifyCoreProblem` + `certifySatClosed`;
    a base node answers a class, or witnesses consistency, only when it passes `rootOkB`)
    with certified local models (`checkLocalModel`), certified refutations
    (`checkIntRefuteRoot`), and the parallel saturation-coupled tableau search (`solveCoupled` + `warmCoupledCache`):

    1. Absorb, normalize, intern into `CoreTBox p` (including positive & negative class literals
       and `.max` filler duals).
    2. Run global saturation `runWithABox` once.
       - If ABox-inconsistent, return `consistent := false` immediately.
       - If all named classes are certified non-critical or clashed (with an active node),
         return the complete hierarchy with zero tableau work.
    3. Otherwise build and certify `LocalCertCtx` once, build read-only `CoupledSearchCtx`,
       warm `CoupledSubGraphCache` on directly critical nodes, and solve all critical classes in
       parallel (`Task.spawn` over chunks) with bulk non-subsumption harvesting.
    4. Merge certified answers deterministically in `namedClasses` order.

    Headline theorems (zero `sorry`, strictly standard axioms):
    - `classifyCoupled_sound_complete`: end-to-end soundness and completeness under `datatypeMap`.
    - `classifyCoupled_workers_eq`: output is independent of `numWorkers`.
-/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.RoleAbsorption
open Sabrina.OWL2.BinaryAbsorption
open Sabrina.OWL2.NominalAbsorption
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification
open Sabrina.OWL2.SatGraph.Coupled
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery
open Sabrina.OWL2.SROIQD.Termination.WiderData

/-! ### 1. Helpers -/

private def collectMaxDuals : Concept → List Concept
  | .max _ _ d => d.dual :: collectMaxDuals d
  | .conj a b | .disj a b => collectMaxDuals a ++ collectMaxDuals b
  | .some _ b | .all _ b | .min _ _ b => collectMaxDuals b
  | _ => []

/-- True if a TBox antecedent contains a conjunct outside the positive Horn fragment
    (so it lands in `unsupTBox` and may be refuted via `ConjRefuted.dualPresent`). -/
private def hasUnsupConjunct : Concept → Bool
  | .conj a b | .disj a b => hasUnsupConjunct a || hasUnsupConjunct b
  | .some _ b | .min 1 _ b => hasUnsupConjunct b
  | .max _ _ _ | .min (_ + 2) _ _ | .min 0 _ _ | .all _ _
  | .lit _ false | .self _ false | .nom _ false
  | .dataAll _ _ | .dataMax _ _ _ | .dataMin 0 _ _ | .dataValue _ _ false => true
  | _ => false

/-- Collect duals of all top-level conjuncts in an unsupported TBox antecedent so
    `ConjRefuted.dualPresent` can refute any conjunct (`.some`, `.max`, `.all`, `.lit`, etc.). -/
private def collectUnsupAnteDuals : Concept → List Concept
  | .conj a b => collectUnsupAnteDuals a ++ collectUnsupAnteDuals b
  | c => c.dual :: collectMaxDuals c.dual

/-- True if `c` mentions any class IRI in `deps` positively. -/
private def mentionsDepClass (deps : Std.HashSet IRI) : Concept → Bool
  | .lit a true => deps.contains a
  | .conj a b | .disj a b => mentionsDepClass deps a || mentionsDepClass deps b
  | .some _ b | .all _ b | .min _ _ b | .max _ _ b => mentionsDepClass deps b
  | _ => false

/-- Extract the target class IRI from a TBox consequent, including role-absorbed forms
    `∀ ρ . A` produced by `absorbOntology`. -/
private def supTargetClass : Concept → Option IRI
  | .lit a true => some a
  | .all _ b => supTargetClass b
  | _ => none

/-- Collect duals for unsupported TBox antecedents and for supported TBox axioms that
    transitively depend on classes defined by unsupported antecedents (so contrapositive
    backward-chaining in `searchSatAux` / `proveUnsatAux` can intern their antecedent duals). -/
private def collectUnsupDepDuals (p : Problem) : List Concept := Id.run do
  let mut deps : Std.HashSet IRI := {}
  let mut hasAny := false
  for q in p.tbox do
    if hasUnsupConjunct q.sub then
      hasAny := true
      if let some a := supTargetClass q.sup then
        deps := deps.insert a
  if !hasAny then return []
  -- Fixed-point closure over classes whose defining antecedent mentions a `deps` class.
  for _ in [0:16] do
    let mut changed := false
    for q in p.tbox do
      if let some a := supTargetClass q.sup then
        if !deps.contains a && mentionsDepClass deps q.sub then
          deps := deps.insert a
          changed := true
    if !changed then break
  let mut out : List Concept := []
  for q in p.tbox do
    if hasUnsupConjunct q.sub || mentionsDepClass deps q.sub then
      out := collectUnsupAnteDuals q.sub ++ out
      if let some a := supTargetClass q.sup then
        out := .lit a false :: out
  return out

/-- Collect duals of positive data restrictions in TBox antecedents so the local search can
    refute a `dataAnte` rule (`∃dp.d ⊑ B` when `¬B` holds) by adding `∀dp.¬d`. -/
private def collectDataAnteDuals : Concept → List Concept
  | c@(.dataSome _ _) | c@(.dataMin _ _ _) | c@(.dataValue _ _ true) => [c.dual]
  | .conj a b => collectDataAnteDuals a ++ collectDataAnteDuals b
  | _ => []

def coupledCoreSeeds (p : Problem) (namedClasses : List IRI) (abox : ABoxSeeds) :
    List Concept :=
  .top ::
  namedClasses.map (fun a => .lit a true) ++
  namedClasses.map (fun a => .lit a false) ++
  abox.concepts ++
  collectUnsupDepDuals p ++
  p.tbox.flatMap (fun q =>
    collectMaxDuals q.sub ++ collectMaxDuals q.sup ++
    collectDataAnteDuals q.sub)

private def coupledBuildSigSet (namedClasses : List IRI) : Std.HashSet IRI :=
  namedClasses.foldl (fun s c => s.insert c) {}

private theorem mem_coupledBuildSigSet_aux (xs : List IRI) (s : Std.HashSet IRI) (b : IRI) :
    b ∈ xs.foldl (fun acc c => acc.insert c) s ↔ b ∈ s ∨ b ∈ xs := by
  induction xs generalizing s with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((rfl | h) | h)
      · exact .inr (.inl rfl)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | rfl | h)
      · exact .inl (.inr h)
      · exact .inl (.inl rfl)
      · exact .inr h

private theorem mem_coupledBuildSigSet (namedClasses : List IRI) (b : IRI) :
    b ∈ coupledBuildSigSet namedClasses ↔ b ∈ namedClasses := by
  unfold coupledBuildSigSet
  rw [mem_coupledBuildSigSet_aux]
  simp

def coupledClassStatusAt (c : CoreTBox p) (res : Result) (a : IRI) :
    Option (Nat × Nat × Bool × Bool) :=
  match c.table.lookup (.lit a true) with
  | none => none
  | some idx =>
    match res.state.nodeOf[idx]? with
    | none => none
    | some v =>
      if v < res.state.rep.size then
        some (idx, v, res.state.clashed.getD v false, res.critical.getD v false)
      else none

private def coupledClassStatusAtBase (c : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool) (a : IRI) :
    Option (Nat × Nat × Bool × Bool) :=
  match c.table.lookup (.lit a true) with
  | none => none
  | some idx =>
    match res.state.nodeOf[idx]? with
    | none => none
    | some v =>
      if v < res.state.rep.size then
        let cl := res.state.clashed.getD v false
        let cr := res.critical.getD v false ||
          !(decide (v < stBase.rep.size) && !critBase.getD v false &&
            !stBase.clashed.getD v false && stBase.rep.getD v 0 == idx && rootOkB c ix stBase critBase v)
        some (idx, v, cl, cr)
      else none

private def coupledHasActiveNodeState (st : State) (crit : Array Bool) : Bool :=
  (List.range st.rep.size).any fun v =>
    !st.clashed.getD v false && !crit.getD v false

private def coupledHasActiveNode (res : Result) : Bool :=
  coupledHasActiveNodeState res.state res.critical

/-- Some active node of `(st, crit)` can be the root of the unravelling (`rootOkB`). -/
private def coupledHasRootNodeState (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  let ix := c.index
  (List.range st.rep.size).any fun v =>
    !st.clashed.getD v false && !crit.getD v false && rootOkB c ix st crit v

/-! ### 2. Per-Class Certified Evidence (`CoupledClassCert`) & Verification -/

private instance : Inhabited LocalGraph :=
  ⟨{ rep := #[], labels := #[], labelList := #[], out := #[], loops := #[] }⟩

/-- Certified resolution of a single named class `a` in `classifyCoupled`.
    `sharedRefs` indexes `(modelIdx, nodeIdx)` pairs into pre-certified multi-root `sharedModels`
    (verified against `(stBase, critBase, ctxBase)`), `satSharedRefs` indexes `(modelIdx, nodeIdx)`
    pairs into pre-certified `satSharedModels` (verified against `(stSat, critSat, ctxSat)`),
    while `models` holds per-class local models certified against `(stSat, critSat, ctxSat)`. -/
inductive CoupledClassCert where
  | clashedSat
  | nonCritSat (idx : Nat) (subs : Array IRI)
  | critUnsat (idxA : Nat) (pf : IntRefute)
  | critSat (idxA : Nat) (satSubs : Array IRI)
      (baseRefs : Array Nat)
      (sharedRefs : Array (Nat × Nat))
      (satSharedRefs : Array (Nat × Nat))
      (models : Array LocalGraph)
      (extraSubs : Array (IRI × Nat × IntRefute))

/-- Extract all certified subsumers of a class from its `CoupledClassCert`. -/
private def CoupledClassCert.allSubs : CoupledClassCert → Array IRI
  | .clashedSat => #[]
  | .nonCritSat _ subs => subs
  | .critUnsat _ _ => #[]
  | .critSat _ satSubs _ _ _ _ extraSubs =>
    extraSubs.foldl (init := satSubs) fun acc e => acc.push e.1

private def CoupledClassCert.isUnsat : CoupledClassCert → Bool
  | .clashedSat | .critUnsat _ _ => true
  | .nonCritSat _ _ | .critSat _ _ _ _ _ _ _ => false

/-- Check a single `CoupledClassCert` for class `a` against the certified saturation context
    `(stBase, critBase)` (for SAT models / non-critical completeness), original `res` (for
    clashed / subsumers / UNSAT refutations), pre-verified `sharedModels` / `satSharedModels`,
    and per-class SAT context `(stSat, critSat, ctxSat)`. -/
private def verifyClassCert (c : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool)
    (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (sig : Std.HashSet IRI) (a : IRI) : CoupledClassCert → Bool
  | .clashedSat =>
    match coupledClassStatusAt c res a with
    | some (_, _, clashed, _) => clashed
    | none => false
  | .nonCritSat idx subs =>
    match coupledClassStatusAtBase c ix res stBase critBase a with
    | some (idx', _, clashed, crit) =>
      idx == idx' && !clashed && !crit && subs == subsumers c res sig idx
    | none => false
  | .critUnsat idxA pf =>
    c.table.lookup (.lit a true) == some idxA &&
    checkIntRefuteRoot c ix res.state #[idxA] pf
  | .critSat idxA satSubs baseRefs sharedRefs satSharedRefs models extraSubs =>
    c.table.lookup (.lit a true) == some idxA &&
    satSubs == subsumers c res sig idxA &&
    let baseOk := baseRefs.all fun v =>
      decide (v < stBase.rep.size) && !critBase.getD v false && !stBase.clashed.getD v false &&
      rootOkB c ix stBase critBase v && (stBase.labels.getD v {}).contains idxA
    let refsOk := sharedRefs.all fun ref =>
      match sharedModels[ref.1]? with
      | some g => decide (ref.2 < g.rep.size) && (g.labels.getD ref.2 {}).contains idxA
      | none => false
    let satRefsOk := satSharedRefs.all fun ref =>
      match satSharedModels[ref.1]? with
      | some g => decide (ref.2 < g.rep.size) && (g.labels.getD ref.2 {}).contains idxA
      | none => false
    let modsOk := models.all fun g =>
      (g.labels.getD 0 {}).contains idxA &&
      checkLocalModel c ix stSat critSat ctxSat g
    let extraOk := extraSubs.all fun e =>
      sig.contains e.1 &&
      c.table.lookup (.lit e.1 false) == some e.2.1 &&
      checkIntRefuteRoot c ix res.state #[idxA, e.2.1] e.2.2
    let firstLabelList? : Option (Array Nat) :=
      match baseRefs[0]? with
      | some v => some (stBase.labelList.getD v #[])
      | none =>
        match satSharedRefs[0]? with
        | some ref =>
          match satSharedModels[ref.1]? with
          | some g => some (g.labelList.getD ref.2 #[])
          | none => none
        | none =>
          match sharedRefs[0]? with
          | some ref =>
            match sharedModels[ref.1]? with
            | some g => some (g.labelList.getD ref.2 #[])
            | none => none
          | none =>
            match models[0]? with
            | some g0 => some (g0.labelList.getD 0 #[])
            | none => none
    match firstLabelList? with
    | none => false
    | some ll0 =>
      baseOk && refsOk && satRefsOk && modsOk && extraOk &&
      let knownSet : Std.HashSet IRI :=
        extraSubs.foldl (init := satSubs.foldl (fun s b => s.insert b) {}) fun acc e => acc.insert e.1
      ll0.all fun j =>
        match c.concept j with
        | .lit b true =>
          !sig.contains b ||
          knownSet.contains b ||
          baseRefs.any (fun v => !(stBase.labels.getD v {}).contains j) ||
          sharedRefs.any (fun ref =>
            match sharedModels[ref.1]? with
            | some g => !(g.labels.getD ref.2 {}).contains j
            | none => false) ||
          satSharedRefs.any (fun ref =>
            match satSharedModels[ref.1]? with
            | some g => !(g.labels.getD ref.2 {}).contains j
            | none => false) ||
          models.any (fun g => !(g.labels.getD 0 {}).contains j)
        | _ => true

/-- Build per-shared-model concept-ID → local-node index for O(1) class lookup.
    For hub+bit-slice models (`g.rep.size ∈ [2, 32]`, no overrides, large root hub `0`),
    collect all slice nodes `u ≥ 1` carrying each excluded-side named class so `sharedRefs`
    can bulk-refute all non-subsumers in O(1). -/
private def buildSharedModelIndex (c : CoreTBox p) (sharedModels : Array LocalGraph) :
    Array (Std.HashMap Nat (Array Nat)) := Id.run do
  let mut idxs : Array (Std.HashMap Nat (Array Nat)) := Array.mkEmpty sharedModels.size
  for g in sharedModels do
    let mut m : Std.HashMap Nat (Array Nat) := {}
    let isHubSlices := g.rep.size ≥ 2 && g.rep.size ≤ 32 && g.nomOverrides.isEmpty &&
      (g.labelList.getD 0 #[]).size ≥ 64
    if isHubSlices then
      let lab0 := g.labels.getD 0 {}
      for u in [1:g.rep.size] do
        for k in g.labelList.getD u #[] do
          if !lab0.contains k then
            if let .lit _ true := c.table.nodes.getD k .top then
              m := m.alter k fun o => some ((o.getD #[]).push u)
    else
      -- Primary pass: map each node's representative concept to that node
      for u in [0:g.rep.size] do
        let k := g.rep[u]!
        if !m.contains k then m := m.insert k #[u]
      -- Secondary pass (for nodes whose rep was overwritten by a nominal override):
      -- map any concept in `g.labelList[u]` not yet indexed
      if !g.nomOverrides.isEmpty then
        for u in [0:g.rep.size] do
          for k in g.labelList.getD u #[] do
            if !m.contains k then m := m.insert k #[u]
    idxs := idxs.push m
  return idxs

/-- `buildCoupledSearchCtx` with the local-node cap of `params`. -/
private def coupledSearchCtxP (params : CoupledParams) (core : CoreTBox p) (ix : CoreTBox.Index) (st : State)
    (crit : Array Bool) (ctx : LocalCertCtx) (origN : Option Nat := none)
    (origOf : Option (Std.HashMap Nat Nat) := none)
    (baseSctx? : Option CoupledSearchCtx := none) : CoupledSearchCtx :=
  { buildCoupledSearchCtx core ix st crit ctx origN origOf baseSctx? with maxLocalNodes := params.maxLocalNodes }

/-- Build concept-ID → active `rootOkB` base-node index for O(1) witness harvesting from
    `(stBase, critBase)` (especially grafted ABox models where closed nominals already live). -/
private def buildBaseModelIndex (c : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool) : Std.HashMap Nat (Array Nat) := Id.run do
  let startV := if stBase.rep.size > res.state.rep.size then res.state.rep.size else 0
  if stBase.rep.size - startV > 4096 then return {}
  let mut m : Std.HashMap Nat (Array Nat) := {}
  for v in [startV:stBase.rep.size] do
    if !critBase.getD v false && !stBase.clashed.getD v false && rootOkB c ix stBase critBase v then
      for k in stBase.labelList.getD v #[] do
        if let .lit _ true := c.table.nodes.getD k .top then
          let cur := m.getD k #[]
          if cur.size < 16 then
            m := m.insert k (cur.push v)
  return m

/-- Untrusted worker function: resolve one named class `a` into a certified `CoupledClassCert`.
    Harvests O(1) satisfiability and bulk non-subsumptions from `stBase`, `sharedModels` (via
    `C-KP` full-label harvesting when `ckp?` is provided), `H-CACHE` (`pc?`), and `H-MERGE`
    (`pmIdx?`), and only invokes per-class SAT/UNSAT tableau search on any leftover candidates. -/
private def solveOneClassCoupled (c : CoreTBox p) (params : CoupledParams) (res : Result)
    (stBase : State) (critBase : Array Bool) (baseIdx : Std.HashMap Nat (Array Nat))
    (sharedModels : Array LocalGraph) (sharedIdx : Array (Std.HashMap Nat (Array Nat)))
    (sctxSat sctxUnsat : CoupledSearchCtx)
    (cache : CoupledSubGraphCache) (sig : Std.HashSet IRI) (a : IRI)
    (hyp? : Option Hypertableau.HypFallback := none)
    (ckp? : Option CKPIndex := none)
    (pmIdx? : Option PseudoModelIdx := none)
    (pc? : Option ProofCache := none)
    (satSharedModels : Array LocalGraph := #[]) : Option CoupledClassCert := Id.run do
  match coupledClassStatusAtBase c sctxSat.ix res stBase critBase a with
  | some (_, _, true, _) =>
    return some .clashedSat
  | some (idx, _, false, false) =>
    return some (.nonCritSat idx (subsumers c res sig idx))
  | _ =>
    let some idxA := c.table.lookup (.lit a true) | return none
    let satSubs := subsumers c res sig idxA
    -- Phase 1a: Harvest active `rootOkB` witnesses from `(stBase, critBase)` in O(1).
    let baseRefs : Array Nat := match ckp? with
      | some ckp => ckp.baseWits.getD idxA #[]
      | none => baseIdx.getD idxA #[]
    -- Phase 1b: Check `sharedModels` and `satSharedModels` in O(k) (full `C-KP` witnesses when `ckp?` is available).
    let mut sharedRefs : Array (Nat × Nat) := #[]
    let mut satSharedRefs : Array (Nat × Nat) := #[]
    match ckp? with
    | some ckp =>
      for (mi, u) in ckp.sharedWits.getD idxA #[] do
        if mi < sharedModels.size && u < sharedModels[mi]!.rep.size &&
           (sharedModels[mi]!.labels.getD u {}).contains idxA then
          sharedRefs := sharedRefs.push (mi, u)
      for (mi, u) in ckp.satSharedWits.getD idxA #[] do
        if mi < satSharedModels.size && u < satSharedModels[mi]!.rep.size &&
           (satSharedModels[mi]!.labels.getD u {}).contains idxA then
          satSharedRefs := satSharedRefs.push (mi, u)
    | none =>
      for mi in [0:sharedModels.size] do
        if let some us := (sharedIdx[mi]!)[idxA]? then
          for u in us do
            if u < sharedModels[mi]!.rep.size && (sharedModels[mi]!.labels.getD u {}).contains idxA then
              sharedRefs := sharedRefs.push (mi, u)
    let mut models : Array LocalGraph := #[]
    let ll0 : Array Nat ← match baseRefs[0]? with
      | some v => pure (stBase.labelList.getD v #[])
      | none =>
        match satSharedRefs[0]? with
        | some (mi, u) => pure (satSharedModels[mi]!.labelList.getD u #[])
        | none =>
          match sharedRefs[0]? with
          | some (mi, u) => pure (sharedModels[mi]!.labelList.getD u #[])
          | none =>
          -- H-CACHE: check inherited UNSAT proof before running SAT search.
          if let some pc := pc? then
            if let some pfCached := pc.lookupUnsat c sctxSat.ix res idxA then
              return some (.critUnsat idxA pfCached)
          -- Cross-wave C-KP: reuse a compact verified model from an earlier wave if available.
          let satLabels := match res.state.nodeOf[idxA]? with
            | some vA => (res.state.labelList.getD vA #[]).size
            | none => 0
          let waveG? : Option LocalGraph := match pc? with
            | some pc => pc.findSatWitness c sctxSat idxA (satLabels + 64)
            | none => none
          match waveG? with
          | some gW =>
            models := models.push gW
            pure (gW.labelList.getD 0 #[])
          | none =>
            let cachedG? : Option LocalGraph := match res.state.nodeOf[idxA]? with
              | some vA =>
                match cache.byNode[vA]? with
                | some gC => if gC.rep.size > 0 && (gC.labels.getD 0 {}).contains idxA then some gC else none
                | none => none
              | none => none
            match cachedG? with
            | some gC =>
              models := models.push gC
              pure (gC.labelList.getD 0 #[])
            | none =>
              let effSatBud := if c.table.nodes.size > 10000 && !sctxSat.objAssByNom.isEmpty then min params.satBudget 400 else params.satBudget
              let effSatLvls := if c.table.nodes.size > 10000 && !sctxSat.objAssByNom.isEmpty then min params.satLevels 1 else params.satLevels
              let effUnsatBud := if c.table.nodes.size > 10000 && !sctxUnsat.objAssByNom.isEmpty then min params.unsatBudget 64 else params.unsatBudget
              -- Stage 1: fast level-0 coupled probe (solves >99% of ORE without touching E-HYP).
              let probeSatBud := if hyp?.isSome then min effSatBud 400 else effSatBud
              let probeSatLvls := if hyp?.isSome then 0 else effSatLvls
              match searchSatCoupled c sctxSat #[idxA] cache probeSatBud probeSatLvls with
              | .sat g =>
                models := models.push g
                pure (g.labelList.getD 0 #[])
              | rSat0 =>
                -- Stage 2: fast refutation probe before invoking E-HYP.
                let probeUnsatBud := if hyp?.isSome then min effUnsatBud 96 else effUnsatBud
                match proveUnsatCoupled c sctxUnsat #[idxA] probeUnsatBud with
                | some pf => return some (.critUnsat idxA pf)
                | none =>
                  -- Stage 3: modular E-HYP hypertableau (BCP-first, backjumping, anywhere blocking).
                  let hypSatCands? : Option (Nat → Array Nat) :=
                    if sctxSat.st.rep.size == stBase.rep.size then
                      some (fun f => baseIdx.getD f #[])
                    else match sharedModels[0]?, sharedIdx[0]? with
                      | some g0, some sh0 =>
                        if sctxSat.st.rep.size == stBase.rep.size + g0.rep.size then
                          let n0 := stBase.rep.size
                          some (fun f => (sh0.getD f #[]).map (· + n0) ++ baseIdx.getD f #[])
                        else some (fun f => baseIdx.getD f #[])
                      | _, _ => some (fun f => baseIdx.getD f #[])
                  let hypOut := match hyp? with
                    | some hf => hf.trySatOrRefuteDetailed c sctxSat.ix sctxSat.st sctxSat.crit sctxSat.ctx res.state #[idxA] none hypSatCands?
                    | none => .unknown
                  match hypOut with
                  | .sat gHyp =>
                    models := models.push gHyp
                    pure (gHyp.labelList.getD 0 #[])
                  | .unsat pfHyp =>
                    return some (.critUnsat idxA pfHyp)
                  | .satRej | .unknown =>
                    let skipUnsatEsc := match hypOut with | .satRej => true | _ => false
                    -- Stage 4: full escalating coupled SAT/UNSAT fallback if E-HYP did not decide.
                    let rSat ←
                      if hyp?.isSome && (probeSatBud < effSatBud || probeSatLvls < effSatLvls) then
                        pure (searchSatCoupled c sctxSat #[idxA] cache effSatBud effSatLvls)
                      else pure rSat0
                    match rSat with
                    | .sat g =>
                      models := models.push g
                      pure (g.labelList.getD 0 #[])
                    | rSat1 =>
                      let pfFull? :=
                        if !skipUnsatEsc && hyp?.isSome && probeUnsatBud < effUnsatBud then
                          proveUnsatCoupled c sctxUnsat #[idxA] effUnsatBud
                        else none
                      match pfFull? with
                      | some pf => return some (.critUnsat idxA pf)
                      | none =>
                        let satTag := match rSat1 with | .clashed => "clashed" | .incomplete => "incomplete" | .sat _ => "sat"
                        return Observability.emit "coupled.class_failed" (fun _ => [("phase", .str "sat"), ("a", .str a), ("sat_res", .str satTag)]) fun _ => none
    -- Harvest leftover candidates from `ll0` that are NOT already refuted by `baseRefs`/`sharedRefs`/`satSharedRefs`!
    let mut knownSet : Std.HashSet IRI := satSubs.foldl (fun s b => s.insert b) {}
    let mut remaining : Array (IRI × Nat) := #[]
    let mut seenRem : Std.HashSet IRI := {}
    for j in ll0 do
      if let .lit b true := c.table.nodes.getD j .top then
        if sig.contains b && !knownSet.contains b && !seenRem.contains b then
          seenRem := seenRem.insert b
          let refutedByBase := baseRefs.any fun v => !(stBase.labels.getD v {}).contains j
          let refutedByShared := sharedRefs.any fun (mi, u) =>
            !(sharedModels[mi]!.labels.getD u {}).contains j
          let refutedBySatShared := satSharedRefs.any fun (mi, u) =>
            !(satSharedModels[mi]!.labels.getD u {}).contains j
          if !refutedByBase && !refutedByShared && !refutedBySatShared then
            remaining := remaining.push (b, j)
    -- H-MERGE clean root isolation FIRST (only if batch `satSharedModels` didn't already run):
    -- a 1-node local root seeded with `idxA` alone + `vA`'s active `.satNode` outgoing edges has
    -- ZERO incoming edges, stripping spurious inverse/chain pollution picked up in `sharedModels`.
    if models.isEmpty && satSharedModels.isEmpty && !remaining.isEmpty then
      if let some pmIdx := pmIdx? then
        if let some gClean := tryPseudoMerge c sctxSat pmIdx idxA #[] then
          if remaining.any (fun bj => !(gClean.labels.getD 0 {}).contains bj.2) then
            models := models.push gClean
    let effSatBud := if c.table.nodes.size > 10000 && !sctxSat.objAssByNom.isEmpty then min params.satBudget 400 else params.satBudget
    let effSatLvls := if c.table.nodes.size > 10000 && !sctxSat.objAssByNom.isEmpty then min params.satLevels 1 else params.satLevels
    -- If `ll0` came from `baseRefs`/`sharedRefs` and left open candidates on a large `unsupTBox` ontology,
    -- one fresh per-class model `searchSatCoupled #[idxA]` usually refutes all remaining candidates at once.
    -- It goes before the wave models: those are larger, and each is checked here and in `verifyClassCert`.
    if models.isEmpty && !remaining.isEmpty && sctxSat.ctx.unsupTBox.size > 32 then
      if let .sat g := searchSatCoupled c sctxSat #[idxA] cache effSatBud effSatLvls then
        models := models.push g
    -- Cross-wave C-KP: harvest rerooted wave models ONLY for candidates that are still open.
    if !remaining.isEmpty then
      if let some pc := pc? then
        let openW := remaining.filter fun bj => !models.any (fun g => !(g.labels.getD 0 {}).contains bj.2)
        if !openW.isEmpty then
          for gW in pc.harvestWaveCands c sctxSat idxA openW do
            models := models.push gW
    -- Phase 2a: one joint search `A ⊓ ¬B₁ ⊓ … ⊓ ¬Bₖ` (trying zero-backtracking `H-MERGE` first)
    -- usually refutes every leftover candidate at once; otherwise fall back to the per-candidate loop.
    let open_ := remaining.filter fun bj => !models.any (fun g => !(g.labels.getD 0 {}).contains bj.2)
    if open_.size ≥ 2 then
      let negs := open_.filterMap fun bj => c.table.lookup (.lit bj.1 false)
      if negs.size == open_.size then
        let merged? := match pmIdx? with
          | some pmIdx => tryPseudoMerge c sctxSat pmIdx idxA negs
          | none => none
        match merged? with
        | some gM => models := models.push gM
        | none =>
          if let .sat g := searchSatCoupled c sctxSat (#[idxA] ++ negs) cache effSatBud effSatLvls then
            models := models.push g
    -- Phase 2: Resolve leftover candidates (usually 0!)
    let mut extraSubs : Array (IRI × Nat × IntRefute) := #[]
    let mut localSubs : Array (Nat × Nat × IntRefute) := #[]
    let mut idxRem := 0
    while idxRem < remaining.size do
      let (b, idxB) := remaining[idxRem]!
      idxRem := idxRem + 1
      if models.any (fun g => !(g.labels.getD 0 {}).contains idxB) then
        continue
      let some idxNotB := c.table.lookup (.lit b false) | return none
      -- H-CACHE: 1-µs lookup via direct cache, superclass `satTransfer`, or intra-class `choose`.
      let pcEff : ProofCache := pc?.getD {}
      if let some pfCached := pcEff.lookupSub c sctxSat.ix res idxA idxB idxNotB localSubs then
        extraSubs := extraSubs.push (b, idxNotB, pfCached)
        localSubs := localSubs.push (idxB, idxNotB, pfCached)
        knownSet := knownSet.insert b
        continue
      -- H-MERGE: zero-backtracking 1-node pseudo-model merge before full tableau search.
      if let some pmIdx := pmIdx? then
        if let some gM := tryPseudoMerge c sctxSat pmIdx idxA #[idxNotB] then
          models := models.push gM
          continue
      let effUnsatBud := if c.table.nodes.size > 10000 && !sctxUnsat.objAssByNom.isEmpty then min params.unsatBudget 64 else params.unsatBudget
      let probeSatBud := if hyp?.isSome then min effSatBud 400 else effSatBud
      let probeSatLvls := if hyp?.isSome then 0 else effSatLvls
      match searchSatCoupled c sctxSat #[idxA, idxNotB] cache probeSatBud probeSatLvls with
      | .sat g' =>
        models := models.push g'
      | rSat0 =>
        let probeUnsatBud := if hyp?.isSome then min effUnsatBud 96 else effUnsatBud
        match proveUnsatCoupled c sctxUnsat #[idxA, idxNotB] probeUnsatBud with
        | some pf =>
          extraSubs := extraSubs.push (b, idxNotB, pf)
          localSubs := localSubs.push (idxB, idxNotB, pf)
          knownSet := knownSet.insert b
        | none =>
          -- Stage 3: modular E-HYP fallback on pair `(a, ¬b)` before heavy escalation.
          let hypSatCands? : Option (Nat → Array Nat) :=
            if sctxSat.st.rep.size == stBase.rep.size then
              some (fun f => baseIdx.getD f #[])
            else match sharedModels[0]?, sharedIdx[0]? with
              | some g0, some sh0 =>
                if sctxSat.st.rep.size == stBase.rep.size + g0.rep.size then
                  let n0 := stBase.rep.size
                  some (fun f => (sh0.getD f #[]).map (· + n0) ++ baseIdx.getD f #[])
                else some (fun f => baseIdx.getD f #[])
              | _, _ => some (fun f => baseIdx.getD f #[])
          let hypOut := match hyp? with
            | some hf => hf.trySatOrRefuteDetailed c sctxSat.ix sctxSat.st sctxSat.crit sctxSat.ctx res.state #[idxA, idxNotB] none hypSatCands?
            | none => .unknown
          match hypOut with
          | .sat gHyp =>
            models := models.push gHyp
          | .unsat pfHyp =>
            extraSubs := extraSubs.push (b, idxNotB, pfHyp)
            localSubs := localSubs.push (idxB, idxNotB, pfHyp)
            knownSet := knownSet.insert b
          | .satRej | .unknown =>
            let skipUnsatEsc := match hypOut with | .satRej => true | _ => false
            -- Stage 4: full escalating coupled SAT/UNSAT fallback.
            let rSat ←
              if hyp?.isSome && (probeSatBud < effSatBud || probeSatLvls < effSatLvls) then
                pure (searchSatCoupled c sctxSat #[idxA, idxNotB] cache effSatBud effSatLvls)
              else pure rSat0
            match rSat with
            | .sat g' =>
              models := models.push g'
            | rSat1 =>
              let pfFull? :=
                if !skipUnsatEsc && hyp?.isSome && probeUnsatBud < effUnsatBud then
                  proveUnsatCoupled c sctxUnsat #[idxA, idxNotB] effUnsatBud
                else if !skipUnsatEsc then match rSat1 with
                  | .clashed =>
                    if effUnsatBud < params.unsatBudget then
                      proveUnsatCoupled c sctxUnsat #[idxA, idxNotB] (min params.unsatBudget 250)
                    else none
                  | _ => none
                else none
              match pfFull? with
              | some pf =>
                extraSubs := extraSubs.push (b, idxNotB, pf)
                localSubs := localSubs.push (idxB, idxNotB, pf)
                knownSet := knownSet.insert b
              | none =>
                let sr := match rSat1 with | .clashed => "clashed" | .incomplete => "incomplete" | .sat _ => "sat"
                return Observability.emit "coupled.class_failed" (fun _ => [("phase", .str "pair"), ("a", .str a), ("b", .str b), ("sat_res", .str sr)]) fun _ => none
    return some (.critSat idxA satSubs baseRefs sharedRefs satSharedRefs models extraSubs)

/-- Lightweight summary of a verified `CoupledClassCert`, allowing the large `LocalGraph` /
    `IntRefute` witness objects to be freed as soon as `verifyClassCert` accepts them. -/
private structure VerifiedClassOut where
  isUnsat : Bool
  isCritSat : Bool
  allSubs : Array IRI

/-- Worker wrapper: solve class `a` and immediately check its certificate via `verifyClassCert`
    so verification runs in parallel across all workers with zero main-thread re-checking. -/
private def coupledSolveAndVerify (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool)
    (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (sig : Std.HashSet IRI) (solveFn : IRI → Option CoupledClassCert)
    (a : IRI) : Option VerifiedClassOut :=
  match solveFn a with
  | some cert =>
    if verifyClassCert core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig a cert then
      some {
        isUnsat := cert.isUnsat
        isCritSat := match cert with | .critSat .. => true | _ => false
        allSubs := cert.allSubs
      }
    else none
  | none => none

/-- Try verifying class `a` against the stacked state `(stSat, critSat, ctxSat)` first; if that
    fails (e.g. a shared model baked an unentailed label into a node), retry against the clean
    base `(stBase, critBase, ctxBase)`. -/
private def coupledSolveAndVerifyWithFallback (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (sig : Std.HashSet IRI) (solveSat solveBase : IRI → Option CoupledClassCert)
    (a : IRI) : Option VerifiedClassOut :=
  match coupledSolveAndVerify core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig solveSat a with
  | some out => some out
  | none => coupledSolveAndVerify core ix res stBase critBase sharedModels #[] stBase critBase ctxBase sig solveBase a

/-- Certified payload extracted from a verified `CoupledClassCert` to enrich `ProofCache`
    (`H-CACHE` + cross-wave `C-KP`) between deterministic waves. -/
private structure WavePayload where
  unsat? : Option (Nat × IntRefute) := none
  subs : Array (Nat × Nat × IntRefute) := #[]
  models : Array LocalGraph := #[]

private def extractWavePayload (c : CoreTBox p) (keepModels : Bool) : CoupledClassCert → WavePayload
  | .critUnsat idxA pf => { unsat? := some (idxA, pf) }
  | .critSat idxA _ _ _ _ models extraSubs =>
    let subs := extraSubs.filterMap fun (b, _, pf) =>
      (c.table.lookup (.lit b true)).map fun idxB => (idxA, idxB, pf)
    let mods := if keepModels then models.filter fun g => g.rep.size ≥ 1 && g.rep.size ≤ 64 else #[]
    { subs, models := mods }
  | _ => {}

private def absorbWavePayloads (core : CoreTBox p) (sig : Std.HashSet IRI)
    (pc : ProofCache) (results : List (IRI × (Option VerifiedClassOut × WavePayload))) : ProofCache := Id.run do
  let mut unsats : Array (Nat × IntRefute) := #[]
  let mut subs : Array (Nat × Nat × IntRefute) := #[]
  let mut mods : Array LocalGraph := #[]
  for (_, (_, pay)) in results do
    if let some u := pay.unsat? then unsats := unsats.push u
    for s in pay.subs do subs := subs.push s
    for g in pay.models do mods := mods.push g
  if unsats.isEmpty && subs.isEmpty && mods.isEmpty then return pc
  return pc.absorb core sig unsats subs mods

/-- Wave worker wrapper returning both the verified `VerifiedClassOut` and its `WavePayload`. -/
private def coupledSolveAndVerifyWave (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool)
    (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (sig : Std.HashSet IRI) (solveFn : IRI → Option CoupledClassCert)
    (keepModels : Bool) (a : IRI) : Option VerifiedClassOut × WavePayload :=
  match solveFn a with
  | some cert =>
    if verifyClassCert core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig a cert then
      (some {
        isUnsat := cert.isUnsat
        isCritSat := match cert with | .critSat .. => true | _ => false
        allSubs := cert.allSubs
      }, extractWavePayload core keepModels cert)
    else (none, {})
  | none => (none, {})

private theorem coupledSolveAndVerifyWave_fst (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool) (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (sig : Std.HashSet IRI) (solveFn : IRI → Option CoupledClassCert)
    (keepModels : Bool) (a : IRI) :
    (coupledSolveAndVerifyWave core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig solveFn keepModels a).1 =
      coupledSolveAndVerify core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig solveFn a := by
  unfold coupledSolveAndVerifyWave coupledSolveAndVerify
  cases solveFn a with
  | none => rfl
  | some cert =>
    by_cases hv : verifyClassCert core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig a cert = true <;>
      simp [hv]

/-- Wave worker wrapper with stacked-to-base fallback. Only emits `models` into `WavePayload`
    when verified against `(stSat, critSat, ctxSat)`. -/
private def coupledSolveAndVerifyWithFallbackWave (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (sig : Std.HashSet IRI) (solveSat solveBase : IRI → Option CoupledClassCert)
    (a : IRI) : Option VerifiedClassOut × WavePayload :=
  match coupledSolveAndVerifyWave core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig solveSat true a with
  | (some out, pay) => (some out, pay)
  | (none, _) =>
    coupledSolveAndVerifyWave core ix res stBase critBase sharedModels #[] stBase critBase ctxBase sig solveBase false a

private theorem coupledSolveAndVerifyWithFallbackWave_fst (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (sig : Std.HashSet IRI) (solveSat solveBase : IRI → Option CoupledClassCert) (a : IRI) :
    (coupledSolveAndVerifyWithFallbackWave core ix res stBase critBase ctxBase sharedModels satSharedModels stSat critSat ctxSat sig solveSat solveBase a).1 =
      coupledSolveAndVerifyWithFallback core ix res stBase critBase ctxBase sharedModels satSharedModels stSat critSat ctxSat sig solveSat solveBase a := by
  unfold coupledSolveAndVerifyWithFallbackWave coupledSolveAndVerifyWithFallback
  rw [← coupledSolveAndVerifyWave_fst core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig solveSat true a]
  rw [← coupledSolveAndVerifyWave_fst core ix res stBase critBase sharedModels #[] stBase critBase ctxBase sig solveBase false a]
  cases coupledSolveAndVerifyWave core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig solveSat true a with
  | mk o pay =>
    cases o <;> rfl

private def buildCertMap (certsList : List (IRI × Option VerifiedClassOut)) :
    Std.HashMap IRI VerifiedClassOut :=
  certsList.foldl (init := {}) fun m ac =>
    match ac.2 with
    | some out => m.insert ac.1 out
    | none => m

/-- Extract a certified partial `SatSeedResult` from all classes in `certsList` that passed
    `verifyClassCert`, so callers can hand already-settled classes to `classifyTableauFallback`. -/
private def coupledBuildPartialSeed (certsList : List (IRI × Option VerifiedClassOut)) :
    SatSeedResult :=
  let (clashed, nonCrit, knownSups, critCount) :=
    certsList.foldl (init := (#[], {}, {}, 0)) fun (cl, nc, ks, cc) ac =>
      match ac.2 with
      | some out =>
        if out.isUnsat then (cl.push ac.1, nc, ks, cc)
        else (cl, nc.insert ac.1, ks.insert ac.1 out.allSubs, cc)
      | none => (cl, nc, ks, cc + 1)
  { pureHierarchy? := none
    certified := true
    clashed := clashed
    nonCritical := nonCrit
    knownSups := knownSups
    criticalCount := critCount }

/-- Check whether every class has a verified certificate and consistency holds; if so return a
    full `pureHierarchy?`, otherwise return a certified partial `SatSeedResult` preserving every
    class that passed `verifyClassCert`. -/
private def coupledFinalize (c : CoreTBox p) (stBase : State) (critBase : Array Bool) (namedClasses : List IRI)
    (certsList : List (IRI × Option VerifiedClassOut)) (numWorkers : Nat := 8) : Option SatSeedResult :=
  let allOk := certsList.all fun ac => ac.2.isSome
  let consistentOk :=
    coupledHasRootNodeState c stBase critBase ||
    certsList.any fun ac =>
      match ac.2 with
      | some out => out.isCritSat
      | none => false
  if allOk && consistentOk then
    let certMap := buildCertMap certsList
    let isUnsat := fun a =>
      match certMap[a]? with
      | some out => out.isUnsat
      | none => false
    let subsOf := fun a =>
      match certMap[a]? with
      | some out => out.allSubs
      | none => #[]
    some { pureHierarchy? := some (buildHierarchy namedClasses isUnsat subsOf numWorkers) }
  else
    some (coupledBuildPartialSeed certsList)

/-- Build & check 2 complementary shared multi-root completion graphs in parallel. Two
    complementary disjunct seeds already refute all disjuncts of any union. Needs no
    certification of `ctxBase` to run, so callers may overlap it with that certification. -/
private def coupledSharedRaw (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx) (numWorkers : Nat)
    (params : CoupledParams) (baseSctx? : Option CoupledSearchCtx := none) :
    CoupledSearchCtx × List (Option LocalGraph) :=
  let sctxBase := coupledSearchCtxP params core ix stBase critBase ctxBase
    (some res.state.rep.size) (some res.state.nodeOf) baseSctx?
  let critCount := critBase.foldl (fun n b => if b then n + 1 else n) 0
  let effSeeds := if critCount > 8000 && ctxBase.auto?.isSome then params.sharedSeeds.take 1 else params.sharedSeeds
  let raw := match buildHubSliceInputs core sctxBase with
    | some (gFull, sctxSlice, sliceSeeds) =>
      let slices := mapParallel numWorkers (buildOneHubSlice core sctxSlice) sliceSeeds.toList 1
      let g := packHubSlices stBase.rep.size gFull slices
      if checkLocalModel core ix stBase critBase ctxBase g false then [some g] else []
    | none =>
      mapParallel numWorkers (fun seed =>
        match buildSharedLocalModel core sctxBase seed with
        | some g => if checkLocalModel core ix stBase critBase ctxBase g false then some g else none
        | none => none) effSeeds params.tasksPerWorker
  (sctxBase, raw)

/-- Graft an ABox local model onto `(res.state, res.critical)` and certify the whole state. -/
private def coupledCertifyABoxGraft (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (g : LocalGraph) (baseCtx? : Option LocalCertCtx := none) : Option (State × Array Bool × LocalCertCtx) :=
  let (st1, crit1) := Observability.timed "coupled.graft.state"
    (fun _ => graftStateWithNodeOf res.state res.critical g)
  let ctx1 := Observability.timed "coupled.graft.build_ctx"
    (fun _ => buildLocalCertCtx core ix st1 crit1 baseCtx?)
  if Observability.timed "coupled.graft.cert_ctx"
      (fun _ => certLocalCertCtx core ix st1 crit1 ctx1) then
    some (st1, crit1, ctx1)
  else none

private theorem coupledCertifyABoxGraft_eq (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (g : LocalGraph) (baseCtx? : Option LocalCertCtx) :
    coupledCertifyABoxGraft core ix res g baseCtx? =
      let (st1, crit1) := graftStateWithNodeOf res.state res.critical g
      let ctx1 := buildLocalCertCtx core ix st1 crit1 baseCtx?
      if certLocalCertCtx core ix st1 crit1 ctx1 then some (st1, crit1, ctx1) else none := by
  unfold coupledCertifyABoxGraft
  have h1 : Observability.timed "coupled.graft.state"
      (fun _ => graftStateWithNodeOf res.state res.critical g) =
      graftStateWithNodeOf res.state res.critical g := Observability.timed_eq ..
  rw [h1]
  have h2 : Observability.timed "coupled.graft.build_ctx"
      (fun _ => buildLocalCertCtx core ix (graftStateWithNodeOf res.state res.critical g).1
        (graftStateWithNodeOf res.state res.critical g).2 baseCtx?) =
      buildLocalCertCtx core ix (graftStateWithNodeOf res.state res.critical g).1
        (graftStateWithNodeOf res.state res.critical g).2 baseCtx? := Observability.timed_eq ..
  dsimp only
  rw [h2]
  have h3 : Observability.timed "coupled.graft.cert_ctx"
      (fun _ => certLocalCertCtx core ix (graftStateWithNodeOf res.state res.critical g).1
        (graftStateWithNodeOf res.state res.critical g).2
        (buildLocalCertCtx core ix (graftStateWithNodeOf res.state res.critical g).1
          (graftStateWithNodeOf res.state res.critical g).2 baseCtx?)) =
      certLocalCertCtx core ix (graftStateWithNodeOf res.state res.critical g).1
        (graftStateWithNodeOf res.state res.critical g).2
        (buildLocalCertCtx core ix (graftStateWithNodeOf res.state res.critical g).1
          (graftStateWithNodeOf res.state res.critical g).2 baseCtx?) := Observability.timed_eq ..
  rw [h3]

/-- Untrusted helper: given a class `a` that failed `solveOneClassCoupled`, identify the first
    failing premise list (`#[idxA]` or `#[idxA, idxNotB]`) to seed an alternate grafted ABox base. -/
private def findAltBasePremises (c : CoreTBox p) (params : CoupledParams) (res : Result)
    (stBase : State) (_critBase : Array Bool) (baseIdx : Std.HashMap Nat (Array Nat))
    (sharedModels : Array LocalGraph) (sharedIdx : Array (Std.HashMap Nat (Array Nat)))
    (sctxSat sctxUnsat : CoupledSearchCtx) (sig : Std.HashSet IRI) (a : IRI) : Array Nat := Id.run do
  let some idxA := c.table.lookup (.lit a true) | return #[]
  let satSubs := subsumers c res sig idxA
  let baseRefs : Array Nat := baseIdx.getD idxA #[]
  let mut sharedRefs : Array (Nat × Nat) := #[]
  for mi in [0:sharedModels.size] do
    if let some us := (sharedIdx[mi]!)[idxA]? then
      for u in us do
        if u < sharedModels[mi]!.rep.size && (sharedModels[mi]!.labels.getD u {}).contains idxA then
          sharedRefs := sharedRefs.push (mi, u)
  let ll0 : Array Nat ← match baseRefs[0]? with
    | some v => pure (stBase.labelList.getD v #[])
    | none =>
      match sharedRefs[0]? with
      | some (mi, u) => pure (sharedModels[mi]!.labelList.getD u #[])
      | none =>
        match searchSatCoupled c sctxSat #[idxA] {} params.satBudget params.satLevels with
        | .sat g => pure (g.labelList.getD 0 #[])
        | _ => return #[idxA]
  let knownSet : Std.HashSet IRI := satSubs.foldl (fun s b => s.insert b) {}
  let mut seen : Std.HashSet IRI := {}
  let mut failNegs : Array Nat := #[]
  for j in ll0 do
    if let .lit b true := c.table.nodes.getD j .top then
      if sig.contains b && !knownSet.contains b && !seen.contains b then
        seen := seen.insert b
        let refutedByBase := baseRefs.any fun v => !(stBase.labels.getD v {}).contains j
        let refutedByShared := sharedRefs.any fun (mi, u) =>
          !(sharedModels[mi]!.labels.getD u {}).contains j
        if !refutedByBase && !refutedByShared then
          if let some idxNotB := c.table.lookup (.lit b false) then
            match searchSatCoupled c sctxSat #[idxA, idxNotB] {} (min params.satBudget 400) params.satLevels with
            | .sat _ => pure ()
            | _ =>
              let fastUnsatBud := min params.unsatBudget 48
              if (proveUnsatCoupled c sctxUnsat #[idxA, idxNotB] fastUnsatBud).isNone then
                failNegs := failNegs.push idxNotB
  return if failNegs.isEmpty then #[idxA] else #[idxA] ++ failNegs

/-- Untrusted helper: build a batched alternate critical-ABox model covering `a0` and up to 8
    other failed classes, falling back to `a0` alone if the batched search clashes. -/
private def buildAltBaseGraph (core : CoreTBox p) (res : Result) (critBase : Array Bool)
    (sctxUnsat : CoupledSearchCtx) (params : CoupledParams) (sig : Std.HashSet IRI)
    (a0 : IRI) (prems : Array Nat) (certsList : List (IRI × Option VerifiedClassOut)) :
    Option LocalGraph :=
  let seedRoots : Array Nat := Id.run do
    let mut out : Array Nat := #[]
    for r in [0:res.state.rep.size] do
      if critBase.getD r false && !res.critical.getD r false then out := out.push r
    return out
  let graftLvls := if sctxUnsat.hasNomInDisj then 2 else 1
  let failedIris := certsList.filterMap fun ac => if ac.2.isNone then some ac.1 else none
  let extraRoots : Array (Array Nat) := Id.run do
    let mut out : Array (Array Nat) := #[]
    let mut covered : Std.HashSet IRI := {}
    for a in failedIris do
      if out.size ≥ 8 then break
      if covered.contains a then continue
      if let some idxA := core.table.lookup (.lit a true) then
        if a != a0 then
          out := out.push #[idxA]
        for sup in subsumers core res sig idxA do
          covered := covered.insert sup
    return out
  let bud := min params.critABoxBudget 60000
  match buildCritABoxModel core sctxUnsat bud graftLvls prems seedRoots extraRoots with
  | some g => some g
  | none =>
    match (if extraRoots.isEmpty then none else buildCritABoxModel core sctxUnsat bud graftLvls prems seedRoots) with
    | some g => some g
    | none =>
      if prems.size > 2 then
        buildCritABoxModel core sctxUnsat bud graftLvls #[prems[0]!, prems[1]!] seedRoots extraRoots
      else none

/-- When an initial grafted ABox base baked an unentailed disjunction choice into a critical
    nominal, build one alternate grafted ABox base seeded with the failed classes' premises,
    certify it once, and re-solve only the failed classes against it. -/
private def coupledRetryAltBases (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (critBase : Array Bool) (ctxBase : LocalCertCtx) (sctxUnsat : CoupledSearchCtx)
    (params : CoupledParams) (sig : Std.HashSet IRI) (failPrems : IRI → Array Nat)
    (hyp? : Option Hypertableau.HypFallback := none) :
    Nat → List (IRI × Option VerifiedClassOut) → List (IRI × Option VerifiedClassOut)
  | 0, certsList => certsList
  | fuel + 1, certsList =>
    if res.state.labelList.size != res.state.rep.size then certsList
    else match certsList.find? (fun ac => ac.2.isNone) with
    | none => certsList
    | some (a0, _) =>
      let prems := failPrems a0
      if prems.isEmpty then certsList
      else
        match buildAltBaseGraph core res critBase sctxUnsat params sig a0 prems certsList with
        | none => certsList
        | some g2 =>
          match Observability.timed "coupled.alt_base.graft"
              (fun _ => coupledCertifyABoxGraft core ix res g2 (some ctxBase))
              (fun r => [("ok", .bool r.isSome)]) with
          | none => certsList
          | some (st2, crit2, ctx2) =>
            let sctx2 := coupledSearchCtxP params core ix st2 crit2 ctx2
              (some res.state.rep.size) (some res.state.nodeOf)
            let baseIdx2 := buildBaseModelIndex core ix res st2 crit2
            let vf2 := coupledSolveAndVerify core ix res st2 crit2 #[] #[] st2 crit2 ctx2 sig
              (fun x => solveOneClassCoupled core params res st2 crit2 baseIdx2 #[] #[] sctx2 sctxUnsat {} sig x hyp?)
            let updated := certsList.map fun ac =>
              match ac.2 with
              | some out => (ac.1, some out)
              | none => (ac.1, vf2 ac.1)
            coupledRetryAltBases core ix res critBase ctxBase sctxUnsat params sig failPrems hyp? fuel updated

/-- Run the shared-model and parallel per-class tableau search against a certified base
    saturation state `(stBase, critBase, ctxBase)`, with `sharedWithCtx = coupledSharedRaw …`.
    Uses `C-KP` full-label witness harvesting (`harvestCKP`), deterministic topological waves
    (`runCKPWaves`), `H-CACHE` certified proof reuse, and `H-MERGE` pseudo-model merging. -/
private def coupledSolveWithBase (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (numWorkers : Nat) (params : CoupledParams) (namedClasses : List IRI) (sig : Std.HashSet IRI)
    (sharedWithCtx : CoupledSearchCtx × List (Option LocalGraph))
    (ctxOrig? : Option LocalCertCtx := none)
    (sctxUnsat : CoupledSearchCtx) :
    Option SatSeedResult :=
  let sctxBase := sharedWithCtx.1
  let sharedRaw := sharedWithCtx.2
  let sharedModels : Array LocalGraph :=
    (sharedRaw.filterMap id).toArray
  let baseIdx := buildBaseModelIndex core ix res stBase critBase
  let sharedIdx := buildSharedModelIndex core sharedModels
  let ckp := Observability.timed "coupled.per_class.ckp"
    (fun _ => harvestCKP core ix res stBase critBase sharedModels sig)
    (fun k => [("settled", .nat k.settledByShared.size), ("shared_wits", .nat k.sharedWits.size),
               ("open_poss", .nat k.totalOpenPoss), ("max_poss", .nat k.maxOpenPoss)])
  let isFast : IRI → Bool := fun a =>
    match coupledClassStatusAtBase core ix res stBase critBase a with
    | some (_, _, true, _) => true
    | some (_, _, false, false) => true
    | _ =>
      match core.table.lookup (.lit a true) with
      | some idxA => ckp.settledByShared.contains idxA
      | none => false
  let waves := partitionCKPWaves core res namedClasses isFast
  let hyp? := Hypertableau.HypFallback.init? core ix
  -- Warm the sub-graph cache in proportion to the classes the base leaves to the search.
  let searchClasses := namedClasses.countP fun a =>
    match coupledClassStatusAtBase core ix res stBase critBase a with
    | some (_, _, clashed, crit) => !clashed && crit
    | none => true
  let warmNodes := min params.warmCacheNodes (8 * searchClasses)
  -- Optionally stack `sharedModels[0]` onto `(stBase, critBase)` when enough critical classes
  -- remain (`searchClasses ≥ 512`) to amortize certifying the stacked state.
  let stackPre? : Option (State × Array Bool × LocalCertCtx) :=
    if searchClasses < 512 || stBase.rep.size * ctxBase.visByPair.size > 50_000_000 then none
    else match sharedModels[0]? with
      | some gBase =>
        if gBase.rep.size ≥ 1 && gBase.nomOverrides.isEmpty then
          let (st1, crit1) := graftStateWithNodeOf stBase critBase gBase
          some (st1, crit1, buildLocalCertCtx core ix st1 crit1 (some ctxBase))
        else none
      | none => none
  let baseRun : Unit → Option SatSeedResult := fun _ =>
    let cache := Observability.timed "coupled.per_class.warm"
      (fun _ => warmCoupledCache core sctxBase warmNodes
        (fun v => ckp.sharedWits.contains (stBase.rep.getD v 0))
        (fun f xs => mapParallel numWorkers f xs 1))
      (fun c => [("warm_nodes", .nat warmNodes), ("cached", .nat c.byNode.size)])
    let pmIdxBase := buildPseudoModelIdx core sctxBase
    let outMap := Observability.timed "coupled.per_class.par" (fun _ =>
        runCKPWaves numWorkers params.tasksPerWorker
          (fun pc a => coupledSolveAndVerifyWave core ix res stBase critBase sharedModels #[] stBase critBase ctxBase sig
            (fun x => solveOneClassCoupled core params res stBase critBase baseIdx sharedModels sharedIdx sctxBase sctxUnsat cache sig x hyp? (some ckp) (some pmIdxBase) (some pc)) true a)
          (absorbWavePayloads core sig) waves {} {})
        (fun m => [("classes", .nat namedClasses.length), ("settled", .nat m.size), ("waves", .nat waves.length)])
    let certsList0 : List (IRI × Option VerifiedClassOut) :=
      namedClasses.map fun a => (a, outMap[a]?)
    let certsList := match ctxOrig? with
      | some _ => certsList0
      | none =>
        coupledRetryAltBases core ix res critBase ctxBase sctxUnsat params sig
          (findAltBasePremises core params res stBase critBase baseIdx sharedModels sharedIdx sctxBase sctxUnsat sig)
          hyp? 2 certsList0
    coupledFinalize core stBase critBase namedClasses certsList numWorkers
  match stackPre? with
  | some (stSat, critSat, ctxSat) =>
    let (okSat, certsList) := par2
      (fun _ => Observability.timed "coupled.per_class.stack_cert"
        (fun _ => certLocalCertCtx core ix stSat critSat ctxSat)
        (fun b => [("ok", .bool b)]))
      fun _ =>
        let sctxSat := Observability.timed "coupled.per_class.stack_sctx"
          (fun _ => coupledSearchCtxP params core ix stSat critSat ctxSat
            (some res.state.rep.size) (some res.state.nodeOf) (some sctxBase))
          (fun _ => [])
        let cache := Observability.timed "coupled.per_class.stack_warm"
          (fun _ => warmCoupledCache core sctxSat warmNodes
            (fun v => ckp.sharedWits.contains (stSat.rep.getD v 0))
            (fun f xs => mapParallel numWorkers f xs 1))
          (fun c => [("warm_nodes", .nat warmNodes), ("cached", .nat c.byNode.size)])
        let pmIdxSat := Observability.timed "coupled.per_class.pm_sat"
          (fun _ => buildPseudoModelIdx core sctxSat)
          (fun p => [("pos", .nat p.posNode.size), ("neg", .nat p.negNode.size)])
        let satSharedRaw : List (Option LocalGraph) :=
          if ckp.totalOpenPoss > 2048 then
            let unsettledIdxs : List Nat := Id.run do
              let mut out : Array Nat := #[]
              for a in namedClasses do
                if !isFast a then
                  if let some idxA := core.table.lookup (.lit a true) then
                    out := out.push idxA
              return out.toList
            let cleanNodes := Observability.timed "coupled.per_class.clean_build"
              (fun _ => (mapParallel numWorkers (buildOneCleanRoot core sctxSat pmIdxSat) unsettledIdxs params.tasksPerWorker).filterMap id)
              (fun ns => [("tried", .nat unsettledIdxs.length), ("built", .nat ns.length)])
            let batches := packCleanRootBatches cleanNodes.toArray 16
            Observability.timed "coupled.per_class.clean_check"
              (fun _ => mapParallel numWorkers
                (fun g => if checkLocalModel core ix stSat critSat ctxSat g false then some g else none)
                batches 1)
              (fun bs => [("batches", .nat batches.length), ("ok", .nat (bs.countP Option.isSome))])
          else []
        let satSharedModels : Array LocalGraph := (satSharedRaw.filterMap id).toArray
        let (ckpSat, wavesSat) :=
          if satSharedModels.isEmpty then (ckp, waves)
          else
            let ckp2 := Observability.timed "coupled.per_class.ckp_sat"
              (fun _ => harvestCKP core ix res stBase critBase sharedModels sig satSharedModels)
              (fun k => [("settled", .nat k.settledByShared.size), ("sat_wits", .nat k.satSharedWits.size),
                         ("open_poss", .nat k.totalOpenPoss), ("max_poss", .nat k.maxOpenPoss)])
            let isFast2 : IRI → Bool := fun a =>
              isFast a ||
              match core.table.lookup (.lit a true) with
              | some idxA => ckp2.settledByShared.contains idxA
              | none => false
            (ckp2, partitionCKPWaves core res namedClasses isFast2)
        let pmIdxBase := buildPseudoModelIdx core sctxBase
        let outMap := Observability.timed "coupled.per_class.stack_par" (fun _ =>
          runCKPWaves numWorkers params.tasksPerWorker
            (fun pc a => coupledSolveAndVerifyWithFallbackWave core ix res stBase critBase ctxBase sharedModels satSharedModels stSat critSat ctxSat sig
              (fun x => solveOneClassCoupled core params res stBase critBase baseIdx sharedModels sharedIdx sctxSat sctxUnsat cache sig x hyp? (some ckpSat) (some pmIdxSat) (some pc) satSharedModels)
              (fun x => solveOneClassCoupled core params res stBase critBase baseIdx sharedModels sharedIdx sctxBase sctxUnsat {} sig x hyp? (some ckp) (some pmIdxBase) (some pc)) a)
            (absorbWavePayloads core sig) wavesSat {} {})
          (fun m => [("classes", .nat namedClasses.length), ("settled", .nat m.size), ("waves", .nat wavesSat.length)])
        (namedClasses.map fun a => (a, outMap[a]?) : List (IRI × Option VerifiedClassOut))
    if okSat then
      Observability.timed "coupled.per_class.finalize"
        (fun _ => coupledFinalize core stBase critBase namedClasses certsList numWorkers)
        (fun r => [("ok", .bool (r.bind (·.pureHierarchy?)).isSome)])
    else baseRun ()
  | none => baseRun ()

/-- Attempt to refute a critical named individual via `proveUnsatCoupled`, producing a kernel-checkable
    inconsistency certificate `(iri, jInd, pf)`. Reuses the caller's `sctx0`. -/
private def coupledTryABoxRefute (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (abox : ABoxSeeds) (params : CoupledParams) (sctx0 : CoupledSearchCtx)
    (isolatedOnly : Bool := false) : Option (IRI × Nat × IntRefute) := Id.run do
  if isolatedOnly && !sctx0.objAssByNom.isEmpty then return none
  let mut tried := 0
  for ind in abox.individuals do
    if tried ≥ params.aboxRefuteTries then break
    if let .named iri := ind then
      if let some jInd := core.table.lookup (.nom (.named iri) true) then
        let isCrit := match res.state.nodeOf[jInd]? with
          | some v => res.critical.getD v false
          | none => true
        if isCrit then
          tried := tried + 1
          if let some pf := proveUnsatCoupled core sctx0 #[jInd] params.aboxRefuteBudget then
            if checkIntRefuteRoot core ix res.state #[jInd] pf then
              return some (iri, jInd, pf)
  return none

/-- Whether every individual is active once `g` is grafted. Untrusted: `coupledCertifyABoxGraft`
    rejects a graft that loses one, but only after building and checking its whole context. -/
private def keepsIndividuals (core : CoreTBox p) (res : Result) (g : LocalGraph) : Bool :=
  let (st1, crit1) := graftStateWithNodeOf res.state res.critical g
  (List.range core.table.nodes.size).all fun j =>
    match core.table.nodes.getD j .top with
    | .atom (.nom _ true) => match st1.nodeOf[j]? with
      | some r => !crit1.getD r false
      | none => false
    | _ => true

/-- Fast critical-ABox base attempt: parallel critical-nominal shared local model seeds.
    Skipped when the critical ABox is very large (`critCount > 4096`, e.g. `8480`/`3087` with
    19k–74k critical nodes) or on extreme label graphs (`> 10M` labels), where unseeded
    `buildSharedLocalModel` fails to cover the critical nominals and `buildCritABoxModel`
    handles them directly. Medium critical ABoxes (`6132`/`9899`, ~1.9k critical nodes) still
    succeed quickly via seed grafting.

    Seeds only differ in how they resolve disjunctions. So the first one goes alone: `none` means
    that its choices broke an individual, and the other seeds are tried. If it was built in full but
    is not a base, the reason is not a choice and the others would fail too. -/
private def coupledCritABoxSeeds (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (numWorkers : Nat) (params : CoupledParams) (ctx0 : LocalCertCtx) (sctx0 : CoupledSearchCtx) :
    Option (State × Array Bool × LocalCertCtx) :=
  let critCount := res.critical.foldl (fun n b => if b then n + 1 else n) 0
  let totalLabels := res.state.labelList.foldl (fun n ll => n + ll.size) 0
  if res.state.labels.size == res.state.rep.size &&
     res.state.labelList.size == res.state.rep.size &&
     critCount ≤ 4096 &&
     totalLabels ≤ 10_000_000 then
    let graphs := Observability.timed "coupled.crit_abox.seeds" (fun _ =>
      match mapParallel 1 (fun seed => buildSharedLocalModel core sctx0 seed true)
          (params.critABoxSeeds.take 1) params.tasksPerWorker with
      | [none] => mapParallel numWorkers (fun seed => buildSharedLocalModel core sctx0 seed true)
          (params.critABoxSeeds.drop 1) params.tasksPerWorker
      | first => first)
      (fun gs => [("tried", .nat gs.length), ("built", .nat (gs.countP Option.isSome))])
    graphs.findSome? fun g? => g?.bind fun g =>
      if keepsIndividuals core res g then coupledCertifyABoxGraft core ix res g (some ctx0) else none
  else none

/-- Fallback critical-ABox base attempt: tableau critical-ABox model (`buildCritABoxModel`). -/
private def coupledCritABoxFallback (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (params : CoupledParams) (ctx0 : LocalCertCtx) (sctx0 : CoupledSearchCtx) :
    Option (State × Array Bool × LocalCertCtx) :=
  if res.state.labels.size == res.state.rep.size &&
     res.state.labelList.size == res.state.rep.size then
    (buildCritABoxModel core sctx0 params.critABoxBudget).bind fun g =>
      Observability.timed "coupled.crit_abox.graft" (fun _ => coupledCertifyABoxGraft core ix res g (some ctx0))
        (fun r => [("ok", .bool r.isSome)])
  else none

/-- Try a fast single-individual refutation probe, then parallel critical-ABox seeds,
    then `buildCritABoxModel`, and finally the full ABox refutation sweep, reusing one `ctx0`/`sctx0`. -/
private def coupledResolveCritABox (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (abox : ABoxSeeds) (numWorkers : Nat) (params : CoupledParams) (namedClasses : List IRI)
    (sig : Std.HashSet IRI) (ctx0? : Option LocalCertCtx := none) : Option SatSeedResult :=
  let mkInconsistent (iri : IRI) (jInd : Nat) (pf : IntRefute) : Option SatSeedResult :=
    if core.table.lookup (.nom (.named iri) true) == some jInd &&
       checkIntRefuteRoot core ix res.state #[jInd] pf then
      some { pureHierarchy? := some {
        consistent := false
        classes := namedClasses
        unsatisfiable := namedClasses
        subsumptions := []
        equivalences := []
        directParents := []
      } }
    else none
  let solveFromBase (sctx0 : CoupledSearchCtx) (st1 : State) (crit1 : Array Bool) (ctx1 : LocalCertCtx) : Option SatSeedResult :=
    let totalLabels1 := st1.labelList.foldl (fun n ll => n + ll.size) 0
    let params1 := if (namedClasses.length ≤ 256 && st1.rep.size > 1000) || totalLabels1 > 5_000_000 then
      { params with sharedSeeds := [] } else params
    let shared := Observability.timed "coupled.crit_abox.shared"
      (fun _ => coupledSharedRaw core ix res st1 crit1 ctx1 numWorkers params1 (some sctx0))
      (fun rs => [("built", .nat (rs.2.filterMap id).length)])
    Observability.timed "coupled.crit_abox.per_class"
      (fun _ => coupledSolveWithBase core ix res st1 crit1 ctx1 numWorkers params1 namedClasses sig shared none sctx0)
      (fun r => [("answered", .bool (r.bind (·.pureHierarchy?)).isSome),
                 ("seeded", .bool r.isSome)])
  let ctx0 := match ctx0? with
    | some c0 => c0
    | none => Observability.timed "coupled.crit_abox.build_ctx"
        (fun _ => buildLocalCertCtx core ix res.state res.critical) (fun _ => [])
  let sctx0 := Observability.timed "coupled.crit_abox.build_sctx"
    (fun _ => coupledSearchCtxP params core ix res.state res.critical ctx0) (fun _ => [])
  let probe := Observability.timed "coupled.crit_abox.refute_probe" (fun _ =>
    coupledTryABoxRefute core ix res abox
      { params with aboxRefuteTries := min 1 params.aboxRefuteTries,
                    aboxRefuteBudget := min 200 params.aboxRefuteBudget } sctx0 true)
    (fun r => [("refuted", .bool r.isSome)])
  match probe.bind (fun (iri, jInd, pf) => mkInconsistent iri jInd pf) with
  | some h => some h
  | none =>
    match coupledCritABoxSeeds core ix res numWorkers params ctx0 sctx0 with
    | some (st1, crit1, ctx1) => solveFromBase sctx0 st1 crit1 ctx1
    | none =>
      match coupledCritABoxFallback core ix res params ctx0 sctx0 with
      | some (st1, crit1, ctx1) => solveFromBase sctx0 st1 crit1 ctx1
      | none =>
        (coupledTryABoxRefute core ix res abox params sctx0).bind (fun (iri, jInd, pf) => mkInconsistent iri jInd pf)

/-- Encode wider OWL 2 datatypes (e.g. `xsd:decimal`, `xsd:dateTime`, `xsd:float`) into
    SROIQD integer-interval ranges when `p` has non-SROIQD data ranges (in property ranges or
    in class expressions). Zero-cost no-op when all data ranges in `p` are already SROIQD. -/
def coupledNormalizeData (p : Problem) : Problem :=
  if p.dataRanges.all (fun rd => rd.2.isSROIQD) && p.allDataRanges.all (·.isSROIQD) then p
  else match encodeWiderData p with
    | some q => q
    | none => p

/-- Run the coupled classifier on a normalized `SROIQD.Problem`, returning either a complete
    `pureHierarchy?` or a certified partial `SatSeedResult` of all settled classes. -/
private def classifyCoupledProblem (p0 : Problem) (namedClasses : List IRI) (numWorkers : Nat)
    (params : CoupledParams) : Option SatSeedResult :=
  let p := coupledNormalizeData p0
  let abox := aboxSeeds p
  let core := CoreTBox.build p (coupledCoreSeeds p namedClasses abox)
  let auto? := if p.chains.isEmpty then none else buildCertifiedRoleAuto core core.index
  let (_, res, aboxStatus, log) := runWithABoxLogged core namedClasses abox auto?
  let chk := SatCheck.checkSatLog core auto? log
  if aboxStatus.inconsistent && SatCheck.checkABoxInconsistent core chk abox then
    some { pureHierarchy? := some {
      consistent := false
      classes := namedClasses
      unsatisfiable := namedClasses
      subsumptions := []
      equivalences := []
      directParents := []
    } }
  else if !SatCheck.checkSatStateMatches res.state chk then
    none
  else if !certifyCoreProblem core then
    none
  else
    let sig := coupledBuildSigSet namedClasses
    let ix := core.index
    -- Fast path: if all classes are already clashed or non-critical in saturation,
    -- certify `SatClosed` directly without building `LocalCertCtx` / `CoupledSearchCtx`!
    let allSatDecided := namedClasses.all fun a =>
      match coupledClassStatusAt core res a with
      | some (_, _, clashed, crit) => clashed || !crit
      | none => false
    let hasCritABox := !abox.individuals.isEmpty && abox.individuals.any fun ind =>
      match core.table.lookup (.nom ind true) with
      | some j => match res.state.nodeOf[j]? with
        | some v => res.critical.getD v false
        | none => true
      | none => true
    if allSatDecided then
      if !hasCritABox && certifySatClosedStrict core res.state res.critical && coupledHasActiveNode res then
        let isUnsat := fun a =>
          match coupledClassStatusAt core res a with
          | some (_, _, clashed, _) => clashed
          | none => false
        let subsOf := fun a =>
          match coupledClassStatusAt core res a with
          | some (idx, _, _, _) => subsumers core res sig idx
          | none => #[]
        some { pureHierarchy? := some (buildHierarchy namedClasses isUnsat subsOf numWorkers) }
      else
        coupledResolveCritABox core ix res abox numWorkers params namedClasses sig none
    else
      let ctx := buildLocalCertCtx core ix res.state res.critical
      -- Certify the base context on its own task while the shared models are built.
      let (ctxOk, sharedRaw) := par2 (fun _ => certLocalCertCtx core ix res.state res.critical ctx)
        (fun _ => coupledSharedRaw core ix res res.state res.critical ctx numWorkers params)
      if ctxOk then
        coupledSolveWithBase core ix res res.state res.critical ctx numWorkers params namedClasses sig sharedRaw (some ctx) sharedRaw.1
      else
        coupledResolveCritABox core ix res abox numWorkers params namedClasses sig (some ctx)

/-- When `seqFirst` is true, evaluate `f ()` before `g ()` (skipping `g ()` when `f () = false`);
    otherwise run `f` and `g` in parallel via `par2`. Semantically identical to `par2 f g`. -/
private def par2IfSeq {α γ : Type} (seqFirst : Bool) (f : Unit → Bool) (g : Unit → α)
    (onTrue : α → γ) (onFalse : Unit → γ) : γ :=
  if seqFirst then
    if f () then onTrue (g ()) else onFalse ()
  else
    let (ok, x) := par2 f g
    if ok then onTrue x else onFalse ()

private theorem par2IfSeq_eq {α γ : Type} (seqFirst : Bool) (f : Unit → Bool) (g : Unit → α)
    (onTrue : α → γ) (onFalse : Unit → γ) :
    par2IfSeq seqFirst f g onTrue onFalse =
      (let p := par2 f g; if p.1 then onTrue p.2 else onFalse ()) := by
  unfold par2IfSeq
  rw [par2_eq]
  cases seqFirst <;> rfl

private def combineCustomData (hWeak? hStrong? : Option ClassHierarchy) : Option SatSeedResult :=
  match hWeak? with
  | none => none
  | some hWeak =>
    if !hWeak.consistent then some { pureHierarchy? := some hWeak }
    else match hStrong? with
      | some hStrong =>
        if hStrong.consistent &&
           hWeak.unsatisfiable == hStrong.unsatisfiable &&
           hWeak.subsumptions == hStrong.subsumptions then
          some { pureHierarchy? := some hWeak }
        else none
      | none => none

/-- For large ontologies with custom datatypes, run `weakenCustomData` before `strengthenCustomData`
    so an inconsistent ontology skips the second saturation and avoids doubling peak memory. -/
private def par2CustomData (seqFirst : Bool) (f g : Unit → Option ClassHierarchy) : Option SatSeedResult :=
  if seqFirst then
    match f () with
    | none => none
    | some hWeak =>
      if !hWeak.consistent then some { pureHierarchy? := some hWeak }
      else combineCustomData (some hWeak) (g ())
  else
    let (hWeak?, hStrong?) := par2 f g
    combineCustomData hWeak? hStrong?

private theorem par2CustomData_eq (seqFirst : Bool) (f g : Unit → Option ClassHierarchy) :
    par2CustomData seqFirst f g = combineCustomData (f ()) (g ()) := by
  unfold par2CustomData combineCustomData
  rw [par2_eq]
  cases seqFirst
  · rfl
  · cases f () with
    | none => rfl
    | some h => cases hc : h.consistent <;> simp [hc]

private def classifyCoupledProblemTraced (p0 : Problem) (namedClasses : List IRI) (numWorkers : Nat)
    (params : CoupledParams) : Option SatSeedResult :=
  let p := coupledNormalizeData p0
  let abox := aboxSeeds p
  let core := Observability.timed "coupled.core_build"
    (fun _ => CoreTBox.build p (coupledCoreSeeds p namedClasses abox))
    (fun c => [("concepts", .nat c.table.nodes.size)])
  let auto? := if p.chains.isEmpty then none else buildCertifiedRoleAuto core core.index
  let (_, res, aboxStatus, log) := Observability.timed "coupled.saturate"
    (fun _ => runWithABoxLogged core namedClasses abox auto?)
    (fun r => [("nodes", .nat r.2.1.state.rep.size),
               ("critical", .nat (r.2.1.critical.foldl (fun n b => if b then n + 1 else n) 0)),
               ("inconsistent", .bool r.2.2.1.inconsistent),
               ("log_steps", .nat r.2.2.2.size)])
  let chk := Observability.timed "coupled.sat_check"
    (fun _ => SatCheck.checkSatLog core auto? log)
  if aboxStatus.inconsistent && SatCheck.checkABoxInconsistent core chk abox then
    some { pureHierarchy? := some {
      consistent := false
      classes := namedClasses
      unsatisfiable := namedClasses
      subsumptions := []
      equivalences := []
      directParents := []
    } }
  else if !(Observability.timed "coupled.sat_match" fun _ => SatCheck.checkSatStateMatches res.state chk) then
    none
  else if !(Observability.timed "coupled.certify_core" fun _ => certifyCoreProblem core) then
    none
  else
    let sig := coupledBuildSigSet namedClasses
    let ix := core.index
    -- Fast path: if all classes are already clashed or non-critical in saturation,
    -- certify `SatClosed` directly without building `LocalCertCtx` / `CoupledSearchCtx`!
    let allSatDecided := namedClasses.all fun a =>
      match coupledClassStatusAt core res a with
      | some (_, _, clashed, crit) => clashed || !crit
      | none => false
    let hasCritABox := !abox.individuals.isEmpty && abox.individuals.any fun ind =>
      match core.table.lookup (.nom ind true) with
      | some j => match res.state.nodeOf[j]? with
        | some v => res.critical.getD v false
        | none => true
      | none => true
    if Observability.emit "coupled.route" (fun _ => [("all_decided_by_saturation", .bool allSatDecided)])
        fun _ => allSatDecided then
      if !hasCritABox &&
          (Observability.timed "coupled.certify_closed" fun _ => certifySatClosedStrict core res.state res.critical) &&
          coupledHasActiveNode res then
        let isUnsat := fun a =>
          match coupledClassStatusAt core res a with
          | some (_, _, clashed, _) => clashed
          | none => false
        let subsOf := fun a =>
          match coupledClassStatusAt core res a with
          | some (idx, _, _, _) => subsumers core res sig idx
          | none => #[]
        some { pureHierarchy? := some (buildHierarchy namedClasses isUnsat subsOf numWorkers) }
      else
        Observability.timed "coupled.crit_abox"
          (fun _ => coupledResolveCritABox core ix res abox numWorkers params namedClasses sig none)
          (fun r => [("answered", .bool (r.bind (·.pureHierarchy?)).isSome),
                     ("seeded", .bool r.isSome)])
    else
      let ctx := Observability.timed "coupled.build_ctx" fun _ => buildLocalCertCtx core ix res.state res.critical
      -- When an ABox individual is critical, check `ctxOk` before building `sharedRaw`
      -- so we do not waste time building `sharedRaw` only to discard it.
      par2IfSeq hasCritABox
        (fun _ => Observability.timed "coupled.certify_ctx"
          (fun _ => certLocalCertCtx core ix res.state res.critical ctx) (fun b => [("ok", .bool b)]))
        (fun _ => Observability.timed "coupled.shared_models"
          (fun _ => coupledSharedRaw core ix res res.state res.critical ctx numWorkers params)
          (fun r => [("built", .nat (r.2.filterMap id).length)]))
        (fun sharedRaw => Observability.timed "coupled.per_class"
          (fun _ => coupledSolveWithBase core ix res res.state res.critical ctx numWorkers params namedClasses
            sig sharedRaw (some ctx) sharedRaw.1)
          (fun r => [("answered", .bool (r.bind (·.pureHierarchy?)).isSome),
                     ("seeded", .bool r.isSome), ("classes", .nat namedClasses.length)]))
        (fun _ => Observability.timed "coupled.crit_abox"
          (fun _ => coupledResolveCritABox core ix res abox numWorkers params namedClasses sig (some ctx))
          (fun r => [("answered", .bool (r.bind (·.pureHierarchy?)).isSome),
                     ("seeded", .bool r.isSome)]))

private theorem classifyCoupledProblemTraced_eq (p0 : Problem) (namedClasses : List IRI) (numWorkers : Nat)
    (params : CoupledParams) :
    classifyCoupledProblemTraced p0 namedClasses numWorkers params =
      classifyCoupledProblem p0 namedClasses numWorkers params := by
  unfold classifyCoupledProblemTraced classifyCoupledProblem
  simp -zeta only [Observability.timed_eq, Observability.emit_eq, par2IfSeq_eq]
  rfl

/-- Certified parallel saturation-coupled classifier returning either a complete `pureHierarchy?`
    or a certified partial `SatSeedResult` preserving every class that passed `verifyClassCert`. -/
def classifyCoupledOrSeed (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat := 8)
    (params : CoupledParams := {}) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) : Option SatSeedResult :=
  if !namedClasses.all (fun c => isCoreClassIRI c && !usesAbsorbPrefix c) then none
  else
    let absorbed := absorbOntology o
    let nomAbs := if useNominalAbsorption then nominalAbsorb absorbed else absorbed
    let binAbs := if useBinaryAbsorption && !namedClasses.any usesBinAbsorbPrefix then
        binaryAbsorb nomAbs
      else nomAbs
    match normalizeWithDefs binAbs with
    | none => none
    | some (_, pRaw) =>
      let p0 := tightenOwlRealRanges pRaw
      if problemUsesOwlReal p0 then none
      else if problemHasCustomData p0 then
        let seqFirst := p0.tbox.length + p0.classAssertions.length + p0.objAssertions.length > 10000
        par2CustomData seqFirst
          (fun _ => (classifyCoupledProblem (weakenCustomData p0) namedClasses numWorkers params).bind (·.pureHierarchy?))
          (fun _ => (classifyCoupledProblem (strengthenCustomData p0) namedClasses numWorkers params).bind (·.pureHierarchy?))
      else
        classifyCoupledProblem p0 namedClasses numWorkers params

/-- `classifyCoupledOrSeed` with structured trace events (`Observability`) at every stage.
    Definitionally equal to `classifyCoupledOrSeed` (`classifyCoupledOrSeedTraced_eq`). -/
def classifyCoupledOrSeedTraced (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat := 8)
    (params : CoupledParams := {}) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) : Option SatSeedResult :=
  if !namedClasses.all (fun c => isCoreClassIRI c && !usesAbsorbPrefix c) then none
  else
    let absorbed := Observability.timed "coupled.absorb" fun _ => absorbOntology o
    let nomAbs := if useNominalAbsorption then
        Observability.timed "coupled.nominal_absorb" fun _ => nominalAbsorb absorbed
      else absorbed
    let binAbs := if useBinaryAbsorption && !namedClasses.any usesBinAbsorbPrefix then
        Observability.timed "coupled.binary_absorb" fun _ => binaryAbsorb nomAbs
      else nomAbs
    match Observability.timed "coupled.normalize" fun _ => normalizeWithDefs binAbs with
    | none => none
    | some (_, pRaw) =>
      let p0 := tightenOwlRealRanges pRaw
      if problemUsesOwlReal p0 then none
      else if problemHasCustomData p0 then
        let seqFirst := p0.tbox.length + p0.classAssertions.length + p0.objAssertions.length > 10000
        par2CustomData seqFirst
          (fun _ => Observability.timed "coupled.custom_weak"
            (fun _ => (classifyCoupledProblemTraced (weakenCustomData p0) namedClasses numWorkers params).bind (·.pureHierarchy?))
            (fun r => [("answered", .bool r.isSome)]))
          (fun _ => Observability.timed "coupled.custom_strong"
            (fun _ => (classifyCoupledProblemTraced (strengthenCustomData p0) namedClasses numWorkers params).bind (·.pureHierarchy?))
            (fun r => [("answered", .bool r.isSome)]))
      else
        classifyCoupledProblemTraced p0 namedClasses numWorkers params

theorem classifyCoupledOrSeedTraced_eq (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat)
    (params : CoupledParams) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) :
    classifyCoupledOrSeedTraced o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption =
      classifyCoupledOrSeed o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption := by
  unfold classifyCoupledOrSeedTraced classifyCoupledOrSeed
  simp only [Observability.timed_eq, par2CustomData_eq, classifyCoupledProblemTraced_eq]

/-- Certified parallel saturation-coupled classifier (`classifyCoupled`):
    - Returns `some h` with kernel-checked soundness & completeness (`classifyCoupled_sound_complete`)
      when every class in `namedClasses` is settled via saturation, certified local models or refutation trees.
    - Handles critical ABox individuals by stacking a certified ABox local model (or certifying
      ABox inconsistency via `checkIntRefuteRoot`).
    - Handles non-builtin custom datatypes/literals via the soundness-preserving weak/strong sandwich.
    - Returns `none` cleanly if any class or consistency check cannot be certified (caller falls back). -/
def classifyCoupled (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat := 8)
    (params : CoupledParams := {}) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) : Option ClassHierarchy :=
  (classifyCoupledOrSeed o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption).bind (·.pureHierarchy?)

/-- `classifyCoupled` with structured trace events (`Observability`) at every stage: absorb, normalize,
    core build, saturation, core and closure certification, critical-ABox resolution, context
    certification, shared models and the per-class phase. Definitionally equal to `classifyCoupled`
    (`classifyCoupledTraced_eq`), so every theorem about `classifyCoupled` holds for it. -/
def classifyCoupledTraced (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat := 8)
    (params : CoupledParams := {}) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) : Option ClassHierarchy :=
  (classifyCoupledOrSeedTraced o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption).bind (·.pureHierarchy?)

theorem classifyCoupledTraced_eq (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat)
    (params : CoupledParams) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) :
    classifyCoupledTraced o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption =
      classifyCoupled o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption := by
  unfold classifyCoupledTraced classifyCoupled
  rw [classifyCoupledOrSeedTraced_eq o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption]

/-! ### 3. Worker-Count Invariance (`classifyCoupledOrSeed_workers_eq`, `classifyCoupled_workers_eq`) -/

private theorem coupledSharedRaw_workers_eq {p : Problem} (core : CoreTBox p) (ix : CoreTBox.Index)
    (res : Result) (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (numWorkers : Nat) (params : CoupledParams) {baseSctx? : Option CoupledSearchCtx} :
    coupledSharedRaw core ix res stBase critBase ctxBase numWorkers params baseSctx? =
      coupledSharedRaw core ix res stBase critBase ctxBase 1 params baseSctx? := by
  unfold coupledSharedRaw
  simp only [mapParallel_eq]

private theorem coupledFinalize_workers_eq {p : Problem} (core : CoreTBox p) (stBase : State)
    (critBase : Array Bool) (namedClasses : List IRI)
    (certsList : List (IRI × Option VerifiedClassOut)) (numWorkers : Nat) :
    coupledFinalize core stBase critBase namedClasses certsList numWorkers =
      coupledFinalize core stBase critBase namedClasses certsList 1 := by
  unfold coupledFinalize buildHierarchy
  simp only [mapParallel_eq]

private theorem coupledSolveWithBase_workers_eq {p : Problem} (core : CoreTBox p) (ix : CoreTBox.Index)
    (res : Result) (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (numWorkers : Nat) (params : CoupledParams) (namedClasses : List IRI) (sig : Std.HashSet IRI)
    (sharedWithCtx : CoupledSearchCtx × List (Option LocalGraph))
    (ctxOrig? : Option LocalCertCtx) (sctxUnsat : CoupledSearchCtx) :
    coupledSolveWithBase core ix res stBase critBase ctxBase numWorkers params namedClasses sig
        sharedWithCtx ctxOrig? sctxUnsat =
      coupledSolveWithBase core ix res stBase critBase ctxBase 1 params namedClasses sig
        sharedWithCtx ctxOrig? sctxUnsat := by
  unfold coupledSolveWithBase
  simp only [mapParallel_eq, par2_eq, runCKPWaves_workers_eq, coupledFinalize_workers_eq]

private theorem coupledCritABoxSeeds_workers_eq {p : Problem} (core : CoreTBox p) (ix : CoreTBox.Index)
    (res : Result) (numWorkers : Nat) (params : CoupledParams) (ctx0 : LocalCertCtx) (sctx0 : CoupledSearchCtx) :
    coupledCritABoxSeeds core ix res numWorkers params ctx0 sctx0 =
      coupledCritABoxSeeds core ix res 1 params ctx0 sctx0 := by
  unfold coupledCritABoxSeeds
  simp only [mapParallel_eq]

private theorem buildHierarchy_workers_eq (namedClasses : List IRI) (isUnsat : IRI → Bool)
    (subsOf : IRI → Array IRI) (numWorkers : Nat) :
    buildHierarchy namedClasses isUnsat subsOf numWorkers =
      buildHierarchy namedClasses isUnsat subsOf 1 := by
  unfold buildHierarchy
  simp only [mapParallel_eq]

private theorem coupledResolveCritABox_workers_eq {p : Problem} (core : CoreTBox p) (ix : CoreTBox.Index)
    (res : Result) (abox : ABoxSeeds) (numWorkers : Nat) (params : CoupledParams)
    (namedClasses : List IRI) (sig : Std.HashSet IRI) (ctx0? : Option LocalCertCtx) :
    coupledResolveCritABox core ix res abox numWorkers params namedClasses sig ctx0? =
      coupledResolveCritABox core ix res abox 1 params namedClasses sig ctx0? := by
  unfold coupledResolveCritABox
  simp only [Observability.timed]
  rw [coupledCritABoxSeeds_workers_eq (numWorkers := numWorkers)]
  split
  · rfl
  · split
    · rw [coupledSharedRaw_workers_eq (numWorkers := numWorkers),
          coupledSolveWithBase_workers_eq (numWorkers := numWorkers)]
    · split
      · rw [coupledSharedRaw_workers_eq (numWorkers := numWorkers),
            coupledSolveWithBase_workers_eq (numWorkers := numWorkers)]
      · rfl

private theorem classifyCoupledProblem_workers_eq (p : Problem) (namedClasses : List IRI)
    (numWorkers : Nat) (params : CoupledParams) :
    classifyCoupledProblem p namedClasses numWorkers params =
      classifyCoupledProblem p namedClasses 1 params := by
  unfold classifyCoupledProblem
  simp -zeta only [
    buildHierarchy_workers_eq (numWorkers := numWorkers),
    coupledResolveCritABox_workers_eq (numWorkers := numWorkers),
    coupledSharedRaw_workers_eq (numWorkers := numWorkers),
    coupledSolveWithBase_workers_eq (numWorkers := numWorkers)]

/-- `classifyCoupledOrSeed` produces the exact same result regardless of `numWorkers`. -/
theorem classifyCoupledOrSeed_workers_eq (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat)
    (params : CoupledParams := {}) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) :
    classifyCoupledOrSeed o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption =
      classifyCoupledOrSeed o namedClasses 1 params useBinaryAbsorption useNominalAbsorption := by
  unfold classifyCoupledOrSeed
  simp only [classifyCoupledProblem_workers_eq]

/-- `classifyCoupled` produces the exact same result regardless of `numWorkers`. -/
theorem classifyCoupled_workers_eq (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat)
    (params : CoupledParams := {}) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) :
    classifyCoupled o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption =
      classifyCoupled o namedClasses 1 params useBinaryAbsorption useNominalAbsorption := by
  unfold classifyCoupled
  rw [classifyCoupledOrSeed_workers_eq o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption]

/-! ### 4. End-to-End Soundness & Completeness (`classifyCoupled_sound_complete`) -/

private theorem coupled_problem_sat_iff_models {p : Problem} :
    Satisfiable datatypeMap p.toOntology ↔ ∃ i : Interpretation datatypeMap, p.Models i := by
  constructor
  · rintro ⟨i, assign, hsat⟩
    exact ⟨i.withAnonymous assign, (satisfies_toOntology_iff _ p).mp hsat⟩
  · rintro ⟨i, hm⟩
    exact ⟨i, satisfies_models ((satisfies_toOntology_iff i p).mpr hm)⟩

private theorem coupled_coreClassIRI_beq_false {a : IRI} (ha : isCoreClassIRI a = true) :
    (a == thing) = false ∧ (a == nothing) = false := by
  unfold isCoreClassIRI at ha
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
  exact ⟨beq_false_of_ne ha.1, beq_false_of_ne ha.2⟩

private theorem coupled_normalizeWithDefs_entails_subClass_iff {o : Ontology} {defs : DatatypeDefs}
    {p : Problem} (hnorm : normalizeWithDefs o = some (defs, p))
    {a b : IRI} (ha : isCoreClassIRI a = true) (hb : isCoreClassIRI b = true) :
    Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
      ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x := by
  obtain ⟨haT, haN⟩ := coupled_coreClassIRI_beq_false ha
  obtain ⟨hbT, hbN⟩ := coupled_coreClassIRI_beq_false hb
  have hq : queryToInclusions defs (.subClassOf (.named a) (.named b)) =
      some [⟨.lit a true, .lit b true⟩] := by
    simp [queryToInclusions, unfoldAxiom, unfoldClassExpr, rawQueryToInclusions,
      normClassExpr, haT, haN, hbT, hbN]
  have hnoAnon : ∀ q ∈ ([⟨.lit a true, .lit b true⟩] : List Inclusion),
      q.sub.hasNoAnon = true ∧ q.sup.hasNoAnon = true := by
    intro q hqm; rw [List.mem_singleton.mp hqm]; exact ⟨rfl, rfl⟩
  have hEnt := (query_entails_iff_inclusions hnorm hq hnoAnon).1
  rw [hEnt]
  simp only [List.mem_singleton, forall_eq, Concept.toClassExpr]
  constructor
  · intro h i hm x hx
    obtain ⟨_, hsat⟩ := h i (satisfies_models ((satisfies_toOntology_iff i p).mpr hm))
    exact hsat _ (List.mem_singleton_self _) x hx
  · intro h i ⟨assign, hsat⟩
    refine ⟨assign, fun ax hax => ?_⟩
    rw [List.mem_singleton.mp hax]
    exact h (i.withAnonymous assign) ((satisfies_toOntology_iff _ p).mp hsat)

private theorem coupled_normalizeWithDefs_entails_unsat_iff {o : Ontology} {defs : DatatypeDefs}
    {p : Problem} (hnorm : normalizeWithDefs o = some (defs, p))
    {a : IRI} (ha : isCoreClassIRI a = true) :
    Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] ↔
      ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x := by
  obtain ⟨haT, haN⟩ := coupled_coreClassIRI_beq_false ha
  have hnT : (nothing == thing) = false := by decide
  have hq : queryToInclusions defs (.subClassOf (.named a) (.named nothing)) =
      some [⟨.lit a true, .bottom⟩] := by
    simp [queryToInclusions, unfoldAxiom, unfoldClassExpr, rawQueryToInclusions,
      normClassExpr, haT, haN, hnT]
  have hnoAnon : ∀ q ∈ ([⟨.lit a true, .bottom⟩] : List Inclusion),
      q.sub.hasNoAnon = true ∧ q.sup.hasNoAnon = true := by
    intro q hqm; rw [List.mem_singleton.mp hqm]; exact ⟨rfl, rfl⟩
  have hEnt := (query_entails_iff_inclusions hnorm hq hnoAnon).1
  rw [hEnt]
  simp only [List.mem_singleton, forall_eq, Concept.toClassExpr]
  constructor
  · intro h i hm x hx
    obtain ⟨_, hsat⟩ := h i (satisfies_models ((satisfies_toOntology_iff i p).mpr hm))
    have hbot := hsat _ (List.mem_singleton_self _) x hx
    exact i.nothingExt x hbot
  · intro h i ⟨assign, hsat⟩
    refine ⟨assign, fun ax hax => ?_⟩
    rw [List.mem_singleton.mp hax]
    intro x hx
    exact False.elim (h (i.withAnonymous assign) ((satisfies_toOntology_iff _ p).mp hsat) x hx)

private theorem array_all_sound' {α : Type} {a : Array α} {f : α → Bool}
    (h : a.all f = true) : ∀ x ∈ a.toList, f x = true := by
  intro x hx
  have h1 := Array.all_eq_true.mp h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact h1 i hi

private theorem mem_foldl_insert_set' {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (l : List α) (init : Std.HashSet α) (x : α) :
    x ∈ l.foldl (fun s y => s.insert y) init ↔ x ∈ init ∨ x ∈ l := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((heq | h0) | hr)
      · exact .inr (.inl heq.symm)
      · exact .inl h0
      · exact .inr (.inr hr)
    · rintro (h0 | (heq | hr))
      · exact .inl (.inr h0)
      · exact .inl (.inl heq.symm)
      · exact .inr hr

private theorem mem_foldl_push_extra (xs : List (IRI × Nat × IntRefute)) (init : Array IRI) (b : IRI) :
    b ∈ (xs.foldl (fun acc e => acc.push e.1) init).toList ↔ b ∈ init.toList ∨ ∃ e ∈ xs, e.1 = b := by
  induction xs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, Array.toList_push, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((h0 | heq) | ⟨e, he, rfl⟩)
      · exact .inl h0
      · exact .inr ⟨hd, .inl rfl, heq.symm⟩
      · exact .inr ⟨e, .inr he, rfl⟩
    · rintro (h0 | ⟨e, rfl | he, heq⟩)
      · exact .inl (.inl h0)
      · exact .inl (.inr heq.symm)
      · exact .inr ⟨e, he, heq⟩

private theorem mem_foldl_insert_extra (xs : List (IRI × Nat × IntRefute))
    (init : Std.HashSet IRI) (b : IRI) :
    b ∈ xs.foldl (fun acc e => acc.insert e.1) init ↔ b ∈ init ∨ ∃ e ∈ xs, e.1 = b := by
  induction xs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((heq | h0) | ⟨e, he, rfl⟩)
      · exact .inr ⟨hd, .inl rfl, heq⟩
      · exact .inl h0
      · exact .inr ⟨e, .inr he, rfl⟩
    · rintro (h0 | ⟨e, rfl | he, heq⟩)
      · exact .inl (.inr h0)
      · exact .inl (.inl heq)
      · exact .inr ⟨e, he, heq⟩

private theorem certMap_lookup_of_allOk (namedClasses : List IRI)
    (f : IRI → Option VerifiedClassOut) (P : IRI → VerifiedClassOut → Prop)
    (hall : ∀ x ∈ namedClasses, ∃ out, f x = some out ∧ P x out) :
    let m := buildCertMap (namedClasses.map fun a => (a, f a))
    ∀ a ∈ namedClasses, ∃ out, m[a]? = some out ∧ P a out := by
  have hstep : ∀ (xs : List IRI) (init : Std.HashMap IRI VerifiedClassOut),
      (∀ a out, init[a]? = some out → P a out) →
      (∀ x ∈ xs, ∃ out, f x = some out ∧ P x out) →
      let m := (xs.map fun a => (a, f a)).foldl (init := init) fun m ac =>
        match ac.2 with | some out => m.insert ac.1 out | none => m
      (∀ a out, m[a]? = some out → P a out) ∧
      (∀ a, (a ∈ xs ∨ ∃ c0, init[a]? = some c0) → ∃ out, m[a]? = some out ∧ P a out) := by
    intro xs
    induction xs with
    | nil =>
      intro init hinit _
      refine ⟨hinit, fun a ha => ?_⟩
      rcases ha with hmem | ⟨c0, hget⟩
      · cases hmem
      · exact ⟨c0, hget, hinit a c0 hget⟩
    | cons x rest ih =>
      intro init hinit hxs
      obtain ⟨outX, hfx, hPx⟩ := hxs x (List.mem_cons_self ..)
      simp only [List.map_cons, List.foldl_cons, hfx]
      have hinit' : ∀ a out, (init.insert x outX)[a]? = some out → P a out := by
        intro a out hget
        rw [Std.HashMap.getElem?_insert] at hget
        by_cases heq : (x == a) = true
        · rw [heq, ite_eq_left rfl, Option.some.injEq] at hget
          have haEq := beq_iff_eq.mp heq
          subst haEq hget; exact hPx
        · rw [ite_eq_right heq] at hget; exact hinit a out hget
      obtain ⟨h1, h2⟩ := ih (init.insert x outX) hinit' (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      refine ⟨h1, fun a ha => ?_⟩
      apply h2 a
      rcases ha with hmem | ⟨c0, hget⟩
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact .inr ⟨outX, by rw [Std.HashMap.getElem?_insert]; simp⟩
        · exact .inl hrest
      · by_cases heq : (x == a) = true
        · exact .inr ⟨outX, by rw [Std.HashMap.getElem?_insert, ite_eq_left heq]⟩
        · exact .inr ⟨c0, by rw [Std.HashMap.getElem?_insert, ite_eq_right heq]; exact hget⟩
  dsimp only [buildCertMap]
  intro a ha
  exact (hstep namedClasses {} (fun _ _ h => by simp at h) hall).2 a (.inl ha)

private theorem coupledAuto?_sound {p : Problem} (c : CoreTBox p) :
    ∀ auto, (if p.chains.isEmpty then none else buildCertifiedRoleAuto c c.index) = some auto →
      RoleAutoSound c auto := by
  intro auto h
  split at h
  · cases h
  · exact (buildCertifiedRoleAuto_sound c h).2

private theorem coupledCheckIntRefute_ind_unsat {p : Problem} (c : CoreTBox p) (st : State)
    {iri : IRI} {jInd : Nat} {pf : IntRefute}
    (hsat : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound c st i)
    (hlk : c.table.lookup (.nom (.named iri) true) = some jInd)
    (hchk : checkIntRefuteRoot c c.index st #[jInd] pf = true) :
    ¬ ∃ i : Interpretation datatypeMap, p.Models i := by
  rintro ⟨i, hm⟩
  refine checkIntRefute_sound c i hm (hsat i hm) hchk (i.individuals (.named iri)) ?_
  intro k hk
  have hk' : k = jInd := by simpa using hk
  subst hk'
  rw [c.concept_eq_of_getElem? (Table.lookup_spec hlk)]
  rfl

private theorem coupledSubsumers_mem_of_label {p : Problem} (c : CoreTBox p) {res : Result}
    {stBase : State} {critBase : Array Bool}
    (hcl : SatClosed c stBase critBase) {signature : Std.HashSet IRI}
    {idx v j : Nat} {b : IRI}
    (hno : res.state.nodeOf[idx]? = some v) (hv : ActiveNode stBase critBase v)
    (hllEq : stBase.labelList.getD v #[] = res.state.labelList.getD v #[])
    (hj : j ∈ stBase.labels.getD v {}) (hcj : c.concept j = .lit b true)
    (hsig : b ∈ signature) :
    b ∈ (subsumers c res signature idx).toList := by
  unfold subsumers
  rw [hno]; dsimp only
  have hjLL : j ∈ (res.state.labelList.getD v #[]).toList := by
    rw [← hllEq]; exact (hcl.labelListIff v hv j).mpr hj
  have hjlt : j < c.table.concepts.size := hcl.labelInBounds v hv j hj
  have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
  have hnd : c.table.nodes.getD j .top = .lit b true := by
    have hok := c.wf.nodes j hjN
    have hgetN : c.table.nodes[j]? = some (c.table.nodes.getD j .top) := by
      simp [Array.getD_eq_getD_getElem?, hjN]
    have hgetC : c.table.concepts[j]? = some (c.concept j) := by
      simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt]
    unfold Table.NodeOK at hok
    rw [hgetN, hgetC, hcj] at hok
    cases hndJ : c.table.nodes.getD j .top with
    | lit a pos =>
      rw [hndJ] at hok; cases hok; rfl
    | atom a =>
      rw [hndJ] at hok
      have hav := hcl.atomValid v hv j hj a hndJ
      rw [← hok] at hav
      exact absurd hav id
    | top | bottom | conj _ _ | disj _ _ | some _ _ | all _ _ | min _ _ _ | max _ _ _ =>
      rw [hndJ] at hok; simp_all
  have hstep : ∀ (l : List Nat) (out : Array IRI),
      (b ∈ out.toList ∨ j ∈ l) →
      b ∈ (ForIn.forIn (m := Id) l out fun k __s =>
        match c.table.nodes.getD k .top with
        | .lit a true =>
          if signature.contains a = true then pure (ForInStep.yield (__s.push a))
          else pure (ForInStep.yield __s)
        | _ => pure (ForInStep.yield __s)).run.toList := by
    intro l
    induction l with
    | nil =>
      intro out hor
      rcases hor with h0 | h1
      · exact h0
      · simp at h1
    | cons k rest ih =>
      intro out hor
      have hbody : (ForIn.forIn (m := Id) (k :: rest) out fun k __s =>
          match c.table.nodes.getD k .top with
          | .lit a true =>
            if signature.contains a = true then pure (ForInStep.yield (__s.push a))
            else pure (ForInStep.yield __s)
          | _ => pure (ForInStep.yield __s)).run =
          (ForIn.forIn (m := Id) rest
            (match c.table.nodes.getD k .top with
             | .lit a true => if signature.contains a = true then out.push a else out
             | _ => out) fun k __s =>
          match c.table.nodes.getD k .top with
          | .lit a true =>
            if signature.contains a = true then pure (ForInStep.yield (__s.push a))
            else pure (ForInStep.yield __s)
          | _ => pure (ForInStep.yield __s)).run := by
        simp only [List.forIn_cons]
        cases hnk : c.table.nodes.getD k .top with
        | lit a pos =>
          cases pos with
          | false => rfl
          | true => by_cases hc : signature.contains a = true <;> simp [hc]
        | _ => rfl
      rw [hbody]
      apply ih
      rcases hor with h0 | hmem
      · left
        cases hnk : c.table.nodes.getD k .top with
        | lit a pos =>
          cases pos with
          | false => exact h0
          | true =>
            by_cases hc : signature.contains a = true
            · simp [hc, Array.toList_push, h0]
            · simp [hc, h0]
        | _ => exact h0
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · left
          rw [hnd]
          have hc : signature.contains b = true := Std.HashSet.contains_iff_mem.mpr hsig
          simp [hc, Array.toList_push]
        · exact .inr hrest
  rw [← Array.forIn_toList]
  exact hstep (res.state.labelList.getD v #[]).toList #[] (.inr hjLL)

private theorem verifyClassCert_spec {p : Problem} (core : CoreTBox p)
    (namedClasses : List IRI) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound core res.state i)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index stBase critBase ctxBase = true)
    (hllLt : ∀ v < res.state.rep.size,
      stBase.labelList.getD v #[] = res.state.labelList.getD v #[])
    (hsharedOk : ∀ g ∈ sharedModels.toList,
      checkLocalModel core core.index stBase critBase ctxBase g false = true)
    (hsatSharedOk : ∀ g ∈ satSharedModels.toList,
      checkLocalModel core core.index stSat critSat ctxSat g false = true)
    (hctxSat : certLocalCertCtx core core.index stSat critSat ctxSat = true)
    {a : IRI} (_haMem : a ∈ namedClasses) {cert : CoupledClassCert}
    (hvc : verifyClassCert core core.index res
      stBase critBase sharedModels satSharedModels stSat critSat ctxSat (coupledBuildSigSet namedClasses) a cert = true) :
    (cert.isUnsat = true ↔
      ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
    (cert.isUnsat = false →
      (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
      (∀ b, b ∈ cert.allSubs.toList ↔
        b ∈ namedClasses ∧
        ∀ i : Interpretation datatypeMap, p.Models i →
          ∀ x, i.classes a x → i.classes b x)) := by
  let sig := coupledBuildSigSet namedClasses
  have hcoreP : CoreProblem core := certifyCoreProblem_sound core hcertCore
  have hclBase : SatClosed core stBase critBase := certLocalCertCtx_satClosed core hcoreP hctx
  have hlabelListOfCheck : ∀ {st' : State} {crit' : Array Bool} {ctx' : LocalCertCtx} {g : LocalGraph} {u : Nat}
      {ap : Bool},
      certLocalCertCtx core core.index st' crit' ctx' = true →
      checkLocalModel core core.index st' crit' ctx' g ap = true →
      u < g.rep.size →
      ∀ j, j ∈ g.labels.getD u {} → j ∈ (g.labelList.getD u #[]).toList := by
    intro st' crit' ctx' g u ap hctx' hg' hu j hj
    have hcl' := checkLocalModel_satClosed core hcoreP hctx' hg'
    have hstCl' := certLocalCertCtx_satClosed core hcoreP hctx'
    have hglabS : g.labels.size = g.rep.size := by
      have h1 := hcl'.labelsSize; have h2 := hstCl'.labelsSize
      simp only [graftState, Array.size_append] at h1; omega
    have hgllS : g.labelList.size = g.rep.size := by
      have h1 := hcl'.labelListSize; have h2 := hstCl'.labelListSize
      simp only [graftState, Array.size_append] at h1; omega
    have hbaseSz : (Array.ofFn fun i : Fin crit'.size =>
        if isDeactivated g i.val then true else crit'[i]).size = st'.rep.size := by
      simp [hstCl'.critSize]
    have hvAct : ActiveNode (graftState st' g) (graftCrit crit' g) (st'.rep.size + u) := by
      unfold ActiveNode graftState graftCrit
      refine ⟨by simp; omega, ?_, ?_⟩
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
            (by simp [hstCl'.critSize, Array.size_replicate]; omega)]
        rw [Array.getElem_append_right (by rw [hbaseSz]; omega)]
        simp
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
            (by simp [hstCl'.clashedSize, Array.size_replicate]; omega)]
        rw [Array.getElem_append_right (by rw [hstCl'.clashedSize]; omega)]
        simp [hstCl'.clashedSize]
    have hlabEq : (graftState st' g).labels.getD (st'.rep.size + u) {} = g.labels.getD u {} := by
      simp only [graftState]
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by simp [hstCl'.labelsSize, hglabS]; omega),
          Array.getElem?_eq_getElem (by omega)]
      rw [Array.getElem_append_right (by rw [hstCl'.labelsSize]; omega)]
      simp [hstCl'.labelsSize]
    have hllEq : (graftState st' g).labelList.getD (st'.rep.size + u) #[] = g.labelList.getD u #[] := by
      simp only [graftState]
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by simp [hstCl'.labelListSize, hgllS]; omega),
          Array.getElem?_eq_getElem (by omega)]
      rw [Array.getElem_append_right (by rw [hstCl'.labelListSize]; omega)]
      simp [hstCl'.labelListSize]
    have hiff := hcl'.labelListIff (st'.rep.size + u) hvAct j
    rw [hllEq, hlabEq] at hiff
    exact hiff.mpr hj
  cases cert with
  | clashedSat =>
    unfold verifyClassCert at hvc
    cases hcs : coupledClassStatusAt core res a with
    | none => rw [hcs] at hvc; cases hvc
    | some tup =>
      rcases tup with ⟨idx, v, cl, cr⟩
      rw [hcs] at hvc
      unfold coupledClassStatusAt at hcs
      cases hlk : core.table.lookup (.lit a true) with
      | none => simp [hlk] at hcs
      | some idx' =>
        simp only [hlk] at hcs
        cases hno : res.state.nodeOf[idx']? with
        | none => simp [hno] at hcs
        | some v' =>
          simp only [hno] at hcs
          split at hcs
          · rename_i hvlt
            simp only [Option.some.injEq, Prod.mk.injEq] at hcs
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs
            exact ⟨⟨fun _ i hm x hx => satFacts_clashed_unsat core i res.state (hfacts i hm) hlk hno hvlt hvc x hx,
              fun _ => rfl⟩, fun h => by cases h⟩
          · cases hcs
  | nonCritSat idx subs =>
    unfold verifyClassCert at hvc
    cases hcs : coupledClassStatusAtBase core core.index res stBase critBase a with
    | none => rw [hcs] at hvc; cases hvc
    | some tup =>
      rcases tup with ⟨idx', v, cl, cr⟩
      rw [hcs] at hvc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hvc
      obtain ⟨⟨⟨rfl, hclF⟩, hcrF⟩, rfl⟩ := hvc
      unfold coupledClassStatusAtBase at hcs
      cases hlk : core.table.lookup (.lit a true) with
      | none => simp [hlk] at hcs
      | some idx0 =>
        simp only [hlk] at hcs
        cases hno : res.state.nodeOf[idx0]? with
        | none => simp [hno] at hcs
        | some v0 =>
          simp only [hno] at hcs
          split at hcs
          · rename_i hvlt
            simp only [Option.some.injEq, Prod.mk.injEq] at hcs
            obtain ⟨rfl, rfl, rfl, hcrDef⟩ := hcs
            rw [← hcrDef] at hcrF
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
              decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hcrF
            obtain ⟨_, ⟨⟨⟨⟨hvBaseLt, hcrBaseF⟩, hclBaseF⟩, hrepBaseEq⟩, hrootBase⟩⟩ := hcrF
            have hact : ActiveNode stBase critBase v0 := ⟨hvBaseLt, hcrBaseF, hclBaseF⟩
            obtain ⟨hmU, hholdsU, hcompU⟩ := unravel_root_sat_and_complete core hclBase hcoreP hact
              (certLocalCertCtx_rootSomeOk core hcoreP hctx _ hact hrootBase)
            rw [hrepBaseEq, core.concept_eq_of_getElem? (Table.lookup_spec hlk)] at hholdsU hcompU
            have hsatA : ∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x :=
              ⟨_, hmU, _, hholdsU⟩
            refine ⟨⟨(fun h => by cases h), (fun hunsat => by
              obtain ⟨i, hm, x, hx⟩ := hsatA; exact False.elim (hunsat i hm x hx))⟩,
              fun _ => ⟨hsatA, fun b => ?_⟩⟩
            constructor
            · intro hb
              have hsigB := subsumers_mem_signature core res sig idx0 hb
              exact ⟨(mem_coupledBuildSigSet namedClasses b).mp hsigB,
                fun i hm x hx => satFacts_subsumers_sound core i res sig (hfacts i hm) hlk hb x hx⟩
            · rintro ⟨hbMem, hent⟩
              obtain ⟨hbCore, _⟩ := hclsCore b hbMem
              have hsigB := (mem_coupledBuildSigSet namedClasses b).mpr hbMem
              obtain ⟨jB, hjB, hcjB⟩ := hcompU b hbCore hent
              exact coupledSubsumers_mem_of_label core hclBase hno hact (hllLt v0 hvlt) hjB hcjB hsigB
          · cases hcs
  | critUnsat idxA pf =>
    unfold verifyClassCert at hvc
    simp only [Bool.and_eq_true, beq_iff_eq] at hvc
    exact ⟨⟨fun _ => checkIntRefute_unsat core res.state hfacts hvc.1 hvc.2,
      fun _ => rfl⟩, fun h => by cases h⟩
  | critSat idxA satSubs baseRefs sharedRefs satSharedRefs models extraSubs =>
    unfold verifyClassCert at hvc
    dsimp only at hvc
    simp only [Bool.and_eq_true, beq_iff_eq] at hvc
    obtain ⟨⟨hlkA, rfl⟩, hmod⟩ := hvc
    have hgetMem : ∀ {α : Type} {arr : Array α} {k : Nat} {x : α},
        arr[k]? = some x → x ∈ arr.toList := by
      intro α arr k x hget
      have hlt : k < arr.size := by
        cases h : decide (k < arr.size) with
        | true => exact decide_eq_true_eq.mp h
        | false =>
          rw [Array.getElem?_eq_none (Nat.le_of_not_lt (decide_eq_false_iff_not.mp h))] at hget
          cases hget
      rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hget
      subst hget; exact Array.mem_def.mp (Array.getElem_mem hlt)
    have hbaseNodeSpec : ∀ {v : Nat},
        ActiveNode stBase critBase v → rootOkB core core.index stBase critBase v = true →
        idxA ∈ stBase.labels.getD v {} →
        (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
        (∀ b, isCoreClassIRI b = true →
          (∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) →
          ∃ idxB, core.table.lookup (.lit b true) = some idxB ∧ idxB ∈ stBase.labels.getD v {}) := by
      intro v hvAct hvRoot hvA
      have hrootV := certLocalCertCtx_rootSomeOk core hcoreP hctx v hvAct hvRoot
      have hmU := unravel_models core hclBase hcoreP hvAct hrootV
      let iU := unravelInterp core stBase critBase v hclBase hvAct
      let xU := rootObj core stBase critBase v hclBase hvAct
      have hA : iU.classes a xU :=
        (unravel_named_iff core hclBase hvAct (hclsCore a _haMem).1).mpr
          ⟨idxA, hvA, core.concept_eq_of_getElem? (Table.lookup_spec hlkA)⟩
      refine ⟨⟨iU, hmU, xU, hA⟩, fun b hbCore hent => ?_⟩
      obtain ⟨jB, hjB, hcjB⟩ := (unravel_named_iff core hclBase hvAct hbCore).mp (hent iU hmU xU hA)
      have hjlt : jB < core.table.concepts.size := hclBase.labelInBounds v hvAct jB hjB
      have hcj' : core.table.concepts[jB]'hjlt = .lit b true := by
        have : core.concept jB = core.table.concepts[jB]'hjlt := by
          simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt]
        exact this.symm.trans hcjB
      exact ⟨jB, by rw [← hcj']; exact hcoreP.canon.lookupComplete jB hjlt, hjB⟩
    -- Extract the first witness label list `ll0` and verify both `hsatA` and `hidxInLL`
    have hfirst : ∃ (ll0 : Array Nat),
        (match baseRefs[0]? with
          | some v => some (stBase.labelList.getD v #[])
          | none =>
            match satSharedRefs[0]? with
            | some ref => match satSharedModels[ref.1]? with | some g => some (g.labelList.getD ref.2 #[]) | none => none
            | none =>
              match sharedRefs[0]? with
              | some ref => match sharedModels[ref.1]? with | some g => some (g.labelList.getD ref.2 #[]) | none => none
              | none => match models[0]? with | some g0 => some (g0.labelList.getD 0 #[]) | none => none) = some ll0 ∧
        (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
        (∀ b, isCoreClassIRI b = true →
          (∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) →
          ∃ idxB, core.table.lookup (.lit b true) = some idxB ∧ idxB ∈ ll0.toList) := by
      cases hb0 : baseRefs[0]? with
      | some v0 =>
        rw [hb0] at hmod; dsimp only at hmod
        simp only [Bool.and_eq_true] at hmod
        have hv0Ok := array_all_sound' hmod.1.1.1.1.1 v0 (hgetMem hb0)
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv0Ok
        have hvAct : ActiveNode stBase critBase v0 := ⟨hv0Ok.1.1.1.1, hv0Ok.1.1.1.2, hv0Ok.1.1.2⟩
        obtain ⟨hsatA, hcomp⟩ := hbaseNodeSpec hvAct hv0Ok.1.2 (Std.HashSet.contains_iff_mem.mp hv0Ok.2)
        refine ⟨stBase.labelList.getD v0 #[], rfl, hsatA, fun b hbCore hent => ?_⟩
        obtain ⟨idxB, hlkB, hmemB⟩ := hcomp b hbCore hent
        exact ⟨idxB, hlkB, (hclBase.labelListIff v0 hvAct idxB).mpr hmemB⟩
      | none =>
        rw [hb0] at hmod; dsimp only at hmod
        cases hsref0 : satSharedRefs[0]? with
        | some ref0 =>
          rw [hsref0] at hmod; dsimp only at hmod
          cases hssm0 : satSharedModels[ref0.1]? with
          | none => rw [hssm0] at hmod; cases hmod
          | some g0 =>
            rw [hssm0] at hmod; dsimp only at hmod
            simp only [Bool.and_eq_true] at hmod
            have href0Ok := array_all_sound' hmod.1.1.1.2 ref0 (hgetMem hsref0)
            rw [hssm0] at href0Ok; dsimp only at href0Ok
            simp only [Bool.and_eq_true, decide_eq_true_eq] at href0Ok
            have hg0Check := hsatSharedOk g0 (hgetMem hssm0)
            have hspec := checkLocalModel_sat_and_nonEntails_at core hcertCore hctxSat hg0Check ref0.2 href0Ok.1 (by simp [localRootOk])
            refine ⟨g0.labelList.getD ref0.2 #[], by simp [hssm0],
              hspec.2.1 a idxA hlkA (Std.HashSet.contains_iff_mem.mp href0Ok.2),
              fun b hbCore hent => ?_⟩
            obtain ⟨idxB, hlkB, hmemB⟩ : ∃ idxB, core.table.lookup (.lit b true) = some idxB ∧ idxB ∈ g0.labels.getD ref0.2 {} :=
              Classical.byContradiction fun hnone =>
                hspec.2.2 a idxA hlkA (Std.HashSet.contains_iff_mem.mp href0Ok.2) b hbCore
                  (fun idxB hlkB hmem => hnone ⟨idxB, hlkB, hmem⟩) hent
            exact ⟨idxB, hlkB, hlabelListOfCheck hctxSat hg0Check href0Ok.1 idxB hmemB⟩
        | none =>
          rw [hsref0] at hmod; dsimp only at hmod
          cases href0 : sharedRefs[0]? with
          | some ref0 =>
            rw [href0] at hmod; dsimp only at hmod
            cases hsm0 : sharedModels[ref0.1]? with
            | none => rw [hsm0] at hmod; cases hmod
            | some g0 =>
              rw [hsm0] at hmod; dsimp only at hmod
              simp only [Bool.and_eq_true] at hmod
              have href0Ok := array_all_sound' hmod.1.1.1.1.2 ref0 (hgetMem href0)
              rw [hsm0] at href0Ok; dsimp only at href0Ok
              simp only [Bool.and_eq_true, decide_eq_true_eq] at href0Ok
              have hg0Check := hsharedOk g0 (hgetMem hsm0)
              have hspec := checkLocalModel_sat_and_nonEntails_at core hcertCore hctx hg0Check ref0.2 href0Ok.1 (by simp [localRootOk])
              refine ⟨g0.labelList.getD ref0.2 #[], by simp [hsm0],
                hspec.2.1 a idxA hlkA (Std.HashSet.contains_iff_mem.mp href0Ok.2),
                fun b hbCore hent => ?_⟩
              obtain ⟨idxB, hlkB, hmemB⟩ : ∃ idxB, core.table.lookup (.lit b true) = some idxB ∧ idxB ∈ g0.labels.getD ref0.2 {} :=
                Classical.byContradiction fun hnone =>
                  hspec.2.2 a idxA hlkA (Std.HashSet.contains_iff_mem.mp href0Ok.2) b hbCore
                    (fun idxB hlkB hmem => hnone ⟨idxB, hlkB, hmem⟩) hent
              exact ⟨idxB, hlkB, hlabelListOfCheck hctx hg0Check href0Ok.1 idxB hmemB⟩
          | none =>
            rw [href0] at hmod; dsimp only at hmod
            cases hm0 : models[0]? with
            | none => rw [hm0] at hmod; cases hmod
            | some g0 =>
              rw [hm0] at hmod; dsimp only at hmod
              simp only [Bool.and_eq_true] at hmod
              have hm0Ok := Bool.and_eq_true_iff.mp (array_all_sound' hmod.1.1.2 g0 (hgetMem hm0))
              have h0lt : 0 < g0.rep.size := Nat.pos_of_ne_zero fun hz => by
                have h1 := hm0Ok.2; unfold checkLocalModel at h1; simp [hz] at h1
              have hspec := checkLocalModel_sat_and_nonEntails core hcertCore hctxSat hm0Ok.2
              refine ⟨g0.labelList.getD 0 #[], rfl,
                hspec.2.1 a idxA hlkA (Std.HashSet.contains_iff_mem.mp hm0Ok.1),
                fun b hbCore hent => ?_⟩
              obtain ⟨idxB, hlkB, hmemB⟩ : ∃ idxB, core.table.lookup (.lit b true) = some idxB ∧ idxB ∈ g0.labels.getD 0 {} :=
                Classical.byContradiction fun hnone =>
                  hspec.2.2 a idxA hlkA (Std.HashSet.contains_iff_mem.mp hm0Ok.1) b hbCore
                    (fun idxB hlkB hmem => hnone ⟨idxB, hlkB, hmem⟩) hent
              exact ⟨idxB, hlkB, hlabelListOfCheck hctxSat hm0Ok.2 h0lt idxB hmemB⟩
    obtain ⟨ll0, hfwEq, hsatA, hidxInLL⟩ := hfirst
    rw [hfwEq] at hmod
    simp only [Bool.and_eq_true] at hmod
    obtain ⟨⟨⟨⟨⟨hbaseAll, hrefsAll⟩, hsatRefsAll⟩, hmodsAll⟩, hextraAll⟩, hcompAll⟩ := hmod
    refine ⟨⟨(fun h => by cases h), (fun hunsat => by
      obtain ⟨i, hm, x, hx⟩ := hsatA; exact False.elim (hunsat i hm x hx))⟩,
      fun _ => ⟨hsatA, fun b => ?_⟩⟩
    simp only [CoupledClassCert.allSubs]
    rw [← Array.foldl_toList, mem_foldl_push_extra]
    constructor
    · rintro (hbSat | ⟨e, heMem, rfl⟩)
      · have hsigB := subsumers_mem_signature core res sig idxA hbSat
        exact ⟨(mem_coupledBuildSigSet namedClasses b).mp hsigB,
          fun i hm x hx => satFacts_subsumers_sound core i res sig (hfacts i hm) hlkA hbSat x hx⟩
      · have heOk := array_all_sound' hextraAll e heMem
        simp only [Bool.and_eq_true, beq_iff_eq] at heOk
        exact ⟨(mem_coupledBuildSigSet namedClasses e.1).mp (Std.HashSet.contains_iff_mem.mp heOk.1.1),
          checkIntRefute_entails core res.state hfacts hlkA heOk.1.2 heOk.2⟩
    · rintro ⟨hbMem, hent⟩
      obtain ⟨hbCore, _⟩ := hclsCore b hbMem
      have hsigB := (mem_coupledBuildSigSet namedClasses b).mpr hbMem
      obtain ⟨idxB, hlkB, hidxBInLL⟩ := hidxInLL b hbCore hent
      have hidxBCpt : core.concept idxB = .lit b true :=
        core.concept_eq_of_getElem? (Table.lookup_spec hlkB)
      have hchkB := array_all_sound' hcompAll idxB hidxBInLL
      rw [hidxBCpt] at hchkB; dsimp only at hchkB
      rw [Std.HashSet.contains_iff_mem.mpr hsigB, Bool.not_true, Bool.false_or] at hchkB
      have hnotBaseAny : (baseRefs.any fun v => !(stBase.labels.getD v {}).contains idxB) = false := by
        cases hany : (baseRefs.any fun v => !(stBase.labels.getD v {}).contains idxB) with
        | false => rfl
        | true =>
          obtain ⟨k, hklt, hkc⟩ := Array.any_eq_true.mp hany
          have hvMem : baseRefs[k] ∈ baseRefs.toList := Array.mem_def.mp (Array.getElem_mem hklt)
          have hvOk := array_all_sound' hbaseAll baseRefs[k] hvMem
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hvOk
          have hvAct : ActiveNode stBase critBase baseRefs[k] := ⟨hvOk.1.1.1.1, hvOk.1.1.1.2, hvOk.1.1.2⟩
          obtain ⟨idxB', hlkB', hmemB'⟩ := (hbaseNodeSpec hvAct hvOk.1.2
            (Std.HashSet.contains_iff_mem.mp hvOk.2)).2 b hbCore hent
          have heq : idxB' = idxB := Option.some.inj (hlkB'.symm.trans hlkB)
          subst heq
          rw [Std.HashSet.contains_iff_mem.mpr hmemB'] at hkc; cases hkc
      have hnotRefAny : (sharedRefs.any fun ref =>
          match sharedModels[ref.1]? with
          | some g => !(g.labels.getD ref.2 {}).contains idxB
          | none => false) = false := by
        cases hany : (sharedRefs.any fun ref =>
            match sharedModels[ref.1]? with
            | some g => !(g.labels.getD ref.2 {}).contains idxB
            | none => false) with
        | false => rfl
        | true =>
          obtain ⟨k, hklt, hkc⟩ := Array.any_eq_true.mp hany
          have hrefMem : sharedRefs[k] ∈ sharedRefs.toList := Array.mem_def.mp (Array.getElem_mem hklt)
          have hrefOk := array_all_sound' hrefsAll sharedRefs[k] hrefMem
          cases hsm : sharedModels[sharedRefs[k].1]? with
          | none => rw [hsm] at hkc; cases hkc
          | some g =>
            rw [hsm] at hkc hrefOk; dsimp only at hkc hrefOk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrefOk
            have hgCheck := hsharedOk g (hgetMem hsm)
            have hnotIn : ∀ idxB', core.table.lookup (.lit b true) = some idxB' →
                idxB' ∉ g.labels.getD sharedRefs[k].2 {} := by
              intro idxB' hlkB' hmem'
              have heq : idxB' = idxB := Option.some.inj (hlkB'.symm.trans hlkB)
              subst heq
              rw [Std.HashSet.contains_iff_mem.mpr hmem'] at hkc; cases hkc
            exact False.elim ((checkLocalModel_sat_and_nonEntails_at core hcertCore hctx hgCheck
              sharedRefs[k].2 hrefOk.1 (by simp [localRootOk])).2.2 a idxA hlkA
              (Std.HashSet.contains_iff_mem.mp hrefOk.2) b hbCore hnotIn hent)
      have hnotSatRefAny : (satSharedRefs.any fun ref =>
          match satSharedModels[ref.1]? with
          | some g => !(g.labels.getD ref.2 {}).contains idxB
          | none => false) = false := by
        cases hany : (satSharedRefs.any fun ref =>
            match satSharedModels[ref.1]? with
            | some g => !(g.labels.getD ref.2 {}).contains idxB
            | none => false) with
        | false => rfl
        | true =>
          obtain ⟨k, hklt, hkc⟩ := Array.any_eq_true.mp hany
          have hrefMem : satSharedRefs[k] ∈ satSharedRefs.toList := Array.mem_def.mp (Array.getElem_mem hklt)
          have hrefOk := array_all_sound' hsatRefsAll satSharedRefs[k] hrefMem
          cases hsm : satSharedModels[satSharedRefs[k].1]? with
          | none => rw [hsm] at hkc; cases hkc
          | some g =>
            rw [hsm] at hkc hrefOk; dsimp only at hkc hrefOk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrefOk
            have hgCheck := hsatSharedOk g (hgetMem hsm)
            have hnotIn : ∀ idxB', core.table.lookup (.lit b true) = some idxB' →
                idxB' ∉ g.labels.getD satSharedRefs[k].2 {} := by
              intro idxB' hlkB' hmem'
              have heq : idxB' = idxB := Option.some.inj (hlkB'.symm.trans hlkB)
              subst heq
              rw [Std.HashSet.contains_iff_mem.mpr hmem'] at hkc; cases hkc
            exact False.elim ((checkLocalModel_sat_and_nonEntails_at core hcertCore hctxSat hgCheck
              satSharedRefs[k].2 hrefOk.1 (by simp [localRootOk])).2.2 a idxA hlkA
              (Std.HashSet.contains_iff_mem.mp hrefOk.2) b hbCore hnotIn hent)
      have hnotModAny : (models.any fun g => !(g.labels.getD 0 {}).contains idxB) = false := by
        cases hany : (models.any fun g => !(g.labels.getD 0 {}).contains idxB) with
        | false => rfl
        | true =>
          obtain ⟨k, hklt, hkc⟩ := Array.any_eq_true.mp hany
          have hgMem : models[k] ∈ models.toList := Array.mem_def.mp (Array.getElem_mem hklt)
          have hgOk := Bool.and_eq_true_iff.mp (array_all_sound' hmodsAll models[k] hgMem)
          have hnotIn : ∀ idxB', core.table.lookup (.lit b true) = some idxB' →
              idxB' ∉ models[k].labels.getD 0 {} := by
            intro idxB' hlkB' hmem'
            have heq : idxB' = idxB := Option.some.inj (hlkB'.symm.trans hlkB)
            subst heq
            rw [Std.HashSet.contains_iff_mem.mpr hmem'] at hkc; cases hkc
          exact False.elim ((checkLocalModel_sat_and_nonEntails core hcertCore hctxSat hgOk.2).2.2
            a idxA hlkA (Std.HashSet.contains_iff_mem.mp hgOk.1) b hbCore hnotIn hent)
      rw [hnotBaseAny, hnotRefAny, hnotSatRefAny, hnotModAny, Bool.or_false, Bool.or_false, Bool.or_false, Bool.or_false] at hchkB
      have hmemK := Std.HashSet.contains_iff_mem.mp hchkB
      rw [← Array.foldl_toList, mem_foldl_insert_extra, ← Array.foldl_toList,
          mem_foldl_insert_set'] at hmemK
      rcases hmemK with (h0 | hsat) | hex
      · simp at h0
      · exact .inl hsat
      · exact .inr hex

private theorem coupledNormalizeData_models_iff (p : Problem) :
    (∃ i : Interpretation datatypeMap, (coupledNormalizeData p).Models i) ↔
    (∃ i : Interpretation datatypeMap, p.Models i) := by
  unfold coupledNormalizeData
  split
  · exact Iff.rfl
  · cases h : encodeWiderData p with
    | none => exact Iff.rfl
    | some q => exact encodeWiderData_models_iff h

private theorem coupledNormalizeData_entails_unsat_iff (p : Problem) (a : IRI) :
    (∀ i : Interpretation datatypeMap, (coupledNormalizeData p).Models i → ∀ x, ¬ i.classes a x) ↔
    (∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) := by
  unfold coupledNormalizeData
  split
  · exact Iff.rfl
  · cases h : encodeWiderData p with
    | none => exact Iff.rfl
    | some q => exact encodeWiderData_entails_unsat_iff h a

private theorem coupledNormalizeData_entails_subClass_iff (p : Problem) (a b : IRI) :
    (∀ i : Interpretation datatypeMap, (coupledNormalizeData p).Models i → ∀ x, i.classes a x → i.classes b x) ↔
    (∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) := by
  unfold coupledNormalizeData
  split
  · exact Iff.rfl
  · cases h : encodeWiderData p with
    | none => exact Iff.rfl
    | some q => exact encodeWiderData_entails_subClass_iff h a b

private def SatSeedSpec (SatP : Prop) (UnsatP : IRI → Prop) (SubP : IRI → IRI → Prop)
    (namedClasses : List IRI) (s : SatSeedResult) : Prop :=
  ((∀ a ∈ s.clashed, a ∈ namedClasses ∧ UnsatP a) ∧
   (∀ a, ∀ b ∈ s.knownSups.getD a #[], a ∈ namedClasses ∧ b ∈ namedClasses ∧ SubP a b) ∧
   (s.certified = true →
     (∀ a ∈ s.nonCritical, a ∈ namedClasses ∧ ¬ UnsatP a ∧
       ∀ b ∈ namedClasses, SubP a b ↔ b ∈ s.knownSups.getD a #[]) ∧
     (s.nonCritical.isEmpty = false → SatP))) ∧
  ∀ h, s.pureHierarchy? = some h →
    (h.consistent = false → ¬ SatP) ∧
    (h.consistent = true →
      SatP ∧
      (∀ c, c ∈ h.unsatisfiable ↔ c ∈ namedClasses ∧ UnsatP c) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔ a ∈ namedClasses ∧ b ∈ namedClasses ∧ SubP a b))

private theorem satSeedSpec_of_pure {SatP : Prop} {UnsatP : IRI → Prop} {SubP : IRI → IRI → Prop}
    {namedClasses : List IRI} {h : ClassHierarchy}
    (hp : (h.consistent = false → ¬ SatP) ∧
      (h.consistent = true →
        SatP ∧
        (∀ c, c ∈ h.unsatisfiable ↔ c ∈ namedClasses ∧ UnsatP c) ∧
        (∀ a b, (a, b) ∈ h.subsumptions ↔ a ∈ namedClasses ∧ b ∈ namedClasses ∧ SubP a b))) :
    SatSeedSpec SatP UnsatP SubP namedClasses { pureHierarchy? := some h } := by
  refine ⟨⟨fun a ha => by simp at ha, fun a b hb => by simp at hb, fun hc => by cases hc⟩, ?_⟩
  intro h' hh'
  injection hh' with hEq
  subst hEq
  exact hp

private theorem coupledBuildPartialSeed_spec {SatP : Prop} {UnsatP : IRI → Prop}
    {SubP : IRI → IRI → Prop} (namedClasses : List IRI)
    (certsList : List (IRI × Option VerifiedClassOut))
    (hEntry : ∀ ac ∈ certsList, ac.1 ∈ namedClasses ∧
      ∀ out, ac.2 = some out →
        (out.isUnsat = true → UnsatP ac.1) ∧
        (out.isUnsat = false → SatP ∧ ¬ UnsatP ac.1 ∧
          ∀ b, b ∈ out.allSubs.toList ↔ b ∈ namedClasses ∧ SubP ac.1 b)) :
    SatSeedSpec SatP UnsatP SubP namedClasses (coupledBuildPartialSeed certsList) := by
  have hstep : ∀ (xs : List (IRI × Option VerifiedClassOut))
      (cl : Array IRI) (nc : Std.HashSet IRI) (ks : Std.HashMap IRI (Array IRI)) (cc : Nat),
      (∀ a ∈ cl, a ∈ namedClasses ∧ UnsatP a) →
      (∀ a, ∀ b ∈ ks.getD a #[], a ∈ namedClasses ∧ b ∈ namedClasses ∧ SubP a b) →
      (∀ a ∈ nc, a ∈ namedClasses ∧ SatP ∧ ¬ UnsatP a ∧
        ∀ b ∈ namedClasses, SubP a b ↔ b ∈ ks.getD a #[]) →
      (∀ ac ∈ xs, ac.1 ∈ namedClasses ∧
        ∀ out, ac.2 = some out →
          (out.isUnsat = true → UnsatP ac.1) ∧
          (out.isUnsat = false → SatP ∧ ¬ UnsatP ac.1 ∧
            ∀ b, b ∈ out.allSubs.toList ↔ b ∈ namedClasses ∧ SubP ac.1 b)) →
      let r := xs.foldl (init := (cl, nc, ks, cc)) fun (cl, nc, ks, cc) ac =>
        match ac.2 with
        | some out =>
          if out.isUnsat then (cl.push ac.1, nc, ks, cc)
          else (cl, nc.insert ac.1, ks.insert ac.1 out.allSubs, cc)
        | none => (cl, nc, ks, cc + 1)
      (∀ a ∈ r.1, a ∈ namedClasses ∧ UnsatP a) ∧
      (∀ a, ∀ b ∈ r.2.2.1.getD a #[], a ∈ namedClasses ∧ b ∈ namedClasses ∧ SubP a b) ∧
      (∀ a ∈ r.2.1, a ∈ namedClasses ∧ SatP ∧ ¬ UnsatP a ∧
        ∀ b ∈ namedClasses, SubP a b ↔ b ∈ r.2.2.1.getD a #[]) := by
    intro xs
    induction xs with
    | nil =>
      intro cl nc ks cc hcl hks hnc _
      exact ⟨hcl, hks, hnc⟩
    | cons ac rest ih =>
      intro cl nc ks cc hcl hks hnc hxs
      have hac := hxs ac (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, _ := fun x hx => hxs x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons]
      cases h2 : ac.2 with
      | none => exact ih cl nc ks (cc + 1) hcl hks hnc hrest
      | some out =>
        obtain ⟨huns, hsat⟩ := hac.2 out h2
        cases hu : out.isUnsat with
        | true =>
          simp only [hu, ↓reduceIte]
          refine ih (cl.push ac.1) nc ks cc ?_ hks hnc hrest
          intro a ha
          rw [Array.mem_push] at ha
          rcases ha with ha0 | rfl
          · exact hcl a ha0
          · exact ⟨hac.1, huns hu⟩
        | false =>
          simp only [hu, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hSatP, hnotU, hsubs⟩ := hsat hu
          have hks' : ∀ a, ∀ b ∈ (ks.insert ac.1 out.allSubs).getD a #[],
              a ∈ namedClasses ∧ b ∈ namedClasses ∧ SubP a b := by
            intro a b hb
            rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert] at hb
            by_cases heq : (ac.1 == a) = true
            · rw [heq, ite_eq_left rfl, Option.getD_some] at hb
              have haEq := beq_iff_eq.mp heq
              subst haEq
              have hbL : b ∈ out.allSubs.toList := Array.mem_def.mp hb
              exact ⟨hac.1, (hsubs b).mp hbL⟩
            · rw [ite_eq_right heq, ← Std.HashMap.getD_eq_getD_getElem?] at hb
              exact hks a b hb
          have hnc' : ∀ a ∈ nc.insert ac.1, a ∈ namedClasses ∧ SatP ∧ ¬ UnsatP a ∧
              ∀ b ∈ namedClasses, SubP a b ↔ b ∈ (ks.insert ac.1 out.allSubs).getD a #[] := by
            intro a ha
            rw [Std.HashSet.mem_insert, beq_iff_eq] at ha
            by_cases heq : (ac.1 == a) = true
            · have haEq := beq_iff_eq.mp heq
              subst haEq
              refine ⟨hac.1, hSatP, hnotU, fun b hb => ?_⟩
              rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert,
                  heq, ite_eq_left rfl, Option.getD_some]
              exact ⟨fun hs => Array.mem_def.mpr ((hsubs b).mpr ⟨hb, hs⟩),
                     fun hm => ((hsubs b).mp (Array.mem_def.mp hm)).2⟩
            · have haNe : ac.1 ≠ a := fun h => heq (beq_iff_eq.mpr h)
              have ha0 : a ∈ nc := by
                rcases ha with rfl | h0
                · exact absurd rfl haNe
                · exact h0
              obtain ⟨haM, hS, hU, hIff⟩ := hnc a ha0
              refine ⟨haM, hS, hU, fun b hb => ?_⟩
              rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert,
                  ite_eq_right heq, ← Std.HashMap.getD_eq_getD_getElem?]
              exact hIff b hb
          exact ih cl (nc.insert ac.1) (ks.insert ac.1 out.allSubs) cc hcl hks' hnc' hrest
  let r : Array IRI × Std.HashSet IRI × Std.HashMap IRI (Array IRI) × Nat :=
    certsList.foldl (init := (#[], {}, {}, 0)) fun (cl, nc, ks, cc) ac =>
      match ac.2 with
      | some out =>
        if out.isUnsat then (cl.push ac.1, nc, ks, cc)
        else (cl, nc.insert ac.1, ks.insert ac.1 out.allSubs, cc)
      | none => (cl, nc, ks, cc + 1)
  obtain ⟨hcl, hks, hnc⟩ := hstep certsList #[] {} {} 0
    (fun a ha => by simp at ha) (fun a b hb => by simp at hb) (fun a ha => by simp at ha) hEntry
  unfold coupledBuildPartialSeed
  dsimp only
  refine ⟨⟨hcl, hks, fun _ => ⟨fun a ha => ?_, fun hne => ?_⟩⟩, fun _ hh => by cases hh⟩
  · obtain ⟨haM, _, hU, hIff⟩ := hnc a ha
    exact ⟨haM, hU, hIff⟩
  · have hsz : r.2.1.toList ≠ [] := by
      intro hnil
      have hlen : r.2.1.size = 0 := by rw [← Std.HashSet.length_toList, hnil]; rfl
      have hne' : r.2.1.isEmpty = false := hne
      rw [Std.HashSet.isEmpty_eq_size_eq_zero, hlen] at hne'
      cases hne'
    cases htl : r.2.1.toList with
    | nil => exact absurd htl hsz
    | cons a _ =>
      have ha : a ∈ r.2.1 := Std.HashSet.mem_toList.mp (htl ▸ List.mem_cons_self ..)
      exact (hnc a ha).2.1

private theorem coupledSolveAndVerify_spec
    {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (solveFn : IRI → Option CoupledClassCert)
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound core res.state i)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index stBase critBase ctxBase = true)
    (hllLt : ∀ v < res.state.rep.size,
      stBase.labelList.getD v #[] = res.state.labelList.getD v #[])
    (hsharedOk : ∀ g ∈ sharedModels.toList,
      checkLocalModel core core.index stBase critBase ctxBase g false = true)
    (hsatSharedOk : ∀ g ∈ satSharedModels.toList,
      checkLocalModel core core.index stSat critSat ctxSat g false = true)
    (hctxSat : certLocalCertCtx core core.index stSat critSat ctxSat = true) :
    ∀ a ∈ namedClasses, ∀ out,
      coupledSolveAndVerify core core.index res stBase critBase sharedModels satSharedModels stSat critSat ctxSat
        (coupledBuildSigSet namedClasses) solveFn a = some out →
      (out.isUnsat = true ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
      (out.isUnsat = false →
        (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
        ∀ b, b ∈ out.allSubs.toList ↔
          b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
      (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i) := by
  intro a haMem out hvfa
  dsimp only [coupledSolveAndVerify] at hvfa
  cases hsol : solveFn a with
  | none => rw [hsol] at hvfa; cases hvfa
  | some cert =>
    rw [hsol] at hvfa; dsimp only at hvfa
    cases hvc : verifyClassCert core core.index res stBase critBase sharedModels satSharedModels stSat critSat ctxSat
        (coupledBuildSigSet namedClasses) a cert with
    | false => rw [hvc] at hvfa; simp at hvfa
    | true =>
      rw [hvc] at hvfa; simp only [↓reduceIte, Option.some.injEq] at hvfa
      subst hvfa
      have hsp := verifyClassCert_spec core namedClasses res stBase critBase ctxBase sharedModels satSharedModels stSat critSat ctxSat
        hfacts hclsCore hcertCore hctx hllLt hsharedOk hsatSharedOk hctxSat haMem hvc
      refine ⟨hsp.1, hsp.2, fun hcs => ?_⟩
      cases cert with
      | critSat _ _ _ _ _ _ _ =>
        obtain ⟨i, hm, _, _⟩ := (hsp.2 rfl).1
        exact ⟨i, hm⟩
      | clashedSat | nonCritSat _ _ | critUnsat _ _ => cases hcs

private theorem coupledSolveAndVerifyWithFallback_spec
    {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (solveSat solveBase : IRI → Option CoupledClassCert)
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound core res.state i)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index stBase critBase ctxBase = true)
    (hllLt : ∀ v < res.state.rep.size,
      stBase.labelList.getD v #[] = res.state.labelList.getD v #[])
    (hsharedOk : ∀ g ∈ sharedModels.toList,
      checkLocalModel core core.index stBase critBase ctxBase g false = true)
    (hsatSharedOk : ∀ g ∈ satSharedModels.toList,
      checkLocalModel core core.index stSat critSat ctxSat g false = true)
    (hctxSat : certLocalCertCtx core core.index stSat critSat ctxSat = true) :
    ∀ a ∈ namedClasses, ∀ out,
      coupledSolveAndVerifyWithFallback core core.index res stBase critBase ctxBase sharedModels satSharedModels stSat critSat ctxSat
        (coupledBuildSigSet namedClasses) solveSat solveBase a = some out →
      (out.isUnsat = true ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
      (out.isUnsat = false →
        (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
        ∀ b, b ∈ out.allSubs.toList ↔
          b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
      (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i) := by
  intro a haMem out hvfa
  unfold coupledSolveAndVerifyWithFallback at hvfa
  cases h1 : coupledSolveAndVerify core core.index res stBase critBase sharedModels satSharedModels stSat critSat ctxSat
      (coupledBuildSigSet namedClasses) solveSat a with
  | some out1 =>
    rw [h1] at hvfa; simp only [Option.some.injEq] at hvfa; subst hvfa
    exact coupledSolveAndVerify_spec core namedClasses res stBase critBase ctxBase sharedModels satSharedModels stSat critSat ctxSat
      solveSat hfacts hclsCore hcertCore hctx hllLt hsharedOk hsatSharedOk hctxSat a haMem out1 h1
  | none =>
    rw [h1] at hvfa
    exact coupledSolveAndVerify_spec core namedClasses res stBase critBase ctxBase sharedModels #[] stBase critBase ctxBase
      solveBase hfacts hclsCore hcertCore hctx hllLt hsharedOk (fun _ h => by simp at h) hctx a haMem out hvfa

private theorem coupledFinalize_spec {SatP : Prop} {UnsatP : IRI → Prop} {SubP : IRI → IRI → Prop}
    {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (vf : IRI → Option VerifiedClassOut) {numWorkers : Nat} {s : SatSeedResult}
    (hmodels : SatP ↔ ∃ i : Interpretation datatypeMap, p.Models i)
    (hunsatEq : ∀ c ∈ namedClasses,
      UnsatP c ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes c x)
    (hsubEq : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
      SubP a b ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index stBase critBase ctxBase = true)
    (hvfSpec : ∀ a ∈ namedClasses, ∀ out, vf a = some out →
      (out.isUnsat = true ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
      (out.isUnsat = false →
        (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
        ∀ b, b ∈ out.allSubs.toList ↔
          b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
      (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i))
    (hfin : coupledFinalize core stBase critBase namedClasses
      (namedClasses.map fun a => (a, vf a)) numWorkers = some s) :
    SatSeedSpec SatP UnsatP SubP namedClasses s := by
  unfold coupledFinalize at hfin
  dsimp only at hfin
  cases hboth : (((namedClasses.map fun a => (a, vf a)).all fun ac => ac.2.isSome) &&
      (coupledHasRootNodeState core stBase critBase ||
        (namedClasses.map fun a => (a, vf a)).any fun ac =>
          match ac.2 with | some out => out.isCritSat | none => false)) with
  | false =>
    change (if (((namedClasses.map fun a => (a, vf a)).all fun ac => ac.2.isSome) &&
        (coupledHasRootNodeState core stBase critBase ||
          (namedClasses.map fun a => (a, vf a)).any fun ac =>
            match ac.2 with | some out => out.isCritSat | none => false))
      then _ else some (coupledBuildPartialSeed (namedClasses.map fun a => (a, vf a)))) = some s at hfin
    simp only [hboth, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfin
    subst hfin
    refine coupledBuildPartialSeed_spec namedClasses _ ?_
    intro ac hac
    obtain ⟨a, haMem, rfl⟩ := List.mem_map.mp hac
    refine ⟨haMem, fun out hvfa => ?_⟩
    obtain ⟨huns, hsat, _⟩ := hvfSpec a haMem out hvfa
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · rw [hunsatEq a haMem]
      exact huns.mp hu
    · obtain ⟨⟨i, hm, x, hx⟩, hsubs⟩ := hsat hu
      refine ⟨hmodels.mpr ⟨i, hm⟩, fun hU => ?_, fun b => ?_⟩
      · exact (hunsatEq a haMem).mp hU i hm x hx
      · rw [hsubs b]
        exact ⟨fun ⟨hbM, hent⟩ => ⟨hbM, (hsubEq a haMem b hbM).mpr hent⟩,
               fun ⟨hbM, hent⟩ => ⟨hbM, (hsubEq a haMem b hbM).mp hent⟩⟩
  | true =>
    change (if (((namedClasses.map fun a => (a, vf a)).all fun ac => ac.2.isSome) &&
        (coupledHasRootNodeState core stBase critBase ||
          (namedClasses.map fun a => (a, vf a)).any fun ac =>
            match ac.2 with | some out => out.isCritSat | none => false))
      then _ else _) = some s at hfin
    simp only [hboth, ↓reduceIte, Option.some.injEq] at hfin
    subst hfin
    obtain ⟨hallSome, hcons⟩ := Bool.and_eq_true_iff.mp hboth
    have hallOk : ∀ a ∈ namedClasses, ∃ out, vf a = some out ∧
        ((out.isUnsat = true ↔
          ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
         (out.isUnsat = false →
          (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
          ∀ b, b ∈ out.allSubs.toList ↔
            b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
         (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i)) := by
      intro a ha
      have hsome := List.all_eq_true.mp hallSome (a, vf a) (List.mem_map_of_mem ha)
      cases hvfa : vf a with
      | none => rw [hvfa] at hsome; cases hsome
      | some out => exact ⟨out, rfl, hvfSpec a ha out hvfa⟩
    apply satSeedSpec_of_pure
    have hmapSpec := certMap_lookup_of_allOk namedClasses vf _ hallOk
    have hsatO : SatP := by
      rw [hmodels]
      rcases Bool.or_eq_true_iff.mp hcons with hactAny | hcritAny
      · unfold coupledHasRootNodeState at hactAny
        obtain ⟨v, hvRange, hvAct⟩ := List.any_eq_true.mp hactAny
        have hvLt : v < stBase.rep.size := List.mem_range.mp hvRange
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvAct
        obtain ⟨⟨hvCl, hvCr⟩, hvRoot⟩ := hvAct
        have hcoreP := certifyCoreProblem_sound core hcertCore
        have hclB := certLocalCertCtx_satClosed core hcoreP hctx
        obtain ⟨hm, _, _⟩ := unravel_root_sat_and_complete core hclB hcoreP ⟨hvLt, hvCr, hvCl⟩
          (certLocalCertCtx_rootSomeOk core hcoreP hctx _ ⟨hvLt, hvCr, hvCl⟩ hvRoot)
        exact ⟨_, hm⟩
      · obtain ⟨ac, hacMem, hacSat⟩ := List.any_eq_true.mp hcritAny
        obtain ⟨a, haMem, rfl⟩ := List.mem_map.mp hacMem
        obtain ⟨out, hvfa, _, _, hcs⟩ := hallOk a haMem
        rw [hvfa] at hacSat
        dsimp only at hacSat
        exact hcs hacSat
    refine ⟨fun hc => Bool.noConfusion hc, fun _ => ⟨hsatO, ?_, ?_⟩⟩
    · intro c
      simp only [buildHierarchy, List.mem_filter]
      constructor
      · rintro ⟨hcMem, hcl⟩
        obtain ⟨out, hget, huns, _, _⟩ := hmapSpec c hcMem
        rw [hget] at hcl
        dsimp only at hcl
        refine ⟨hcMem, ?_⟩
        rw [hunsatEq c hcMem]
        exact huns.mp hcl
      · rintro ⟨hcMem, hent⟩
        obtain ⟨out, hget, huns, _, _⟩ := hmapSpec c hcMem
        rw [hunsatEq c hcMem] at hent
        refine ⟨hcMem, ?_⟩
        rw [hget]
        dsimp only
        exact huns.mpr hent
    · intro a b
      simp only [buildHierarchy, List.mem_flatMap]
      constructor
      · rintro ⟨a', ha'Mem, hab⟩
        obtain ⟨out, hget, huns, hsat, _⟩ := hmapSpec a' ha'Mem
        rw [hget] at hab
        dsimp only at hab
        by_cases hu : out.isUnsat = true
        · simp only [hu, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
          obtain ⟨b', hb'Mem, haEq, hbEq⟩ := hab
          subst haEq hbEq
          refine ⟨ha'Mem, hb'Mem, ?_⟩
          rw [hsubEq a' ha'Mem b' hb'Mem]
          intro i hm x hx
          exact False.elim (huns.mp hu i hm x hx)
        · have huF : out.isUnsat = false := Bool.eq_false_iff.mpr hu
          simp only [huF, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
          obtain ⟨b', hb'Sub, haEq, hbEq⟩ := hab
          subst haEq hbEq
          obtain ⟨hbMem, hentP⟩ := (hsat huF).2 b' |>.mp hb'Sub
          refine ⟨ha'Mem, hbMem, ?_⟩
          rw [hsubEq a' ha'Mem b' hbMem]
          exact hentP
      · rintro ⟨haMem, hbMem, hent⟩
        obtain ⟨out, hget, _, hsat, _⟩ := hmapSpec a haMem
        refine ⟨a, haMem, ?_⟩
        rw [hget]
        dsimp only
        by_cases hu : out.isUnsat = true
        · simp only [hu, ↓reduceIte, List.mem_map]; exact ⟨b, hbMem, rfl⟩
        · have huF : out.isUnsat = false := Bool.eq_false_iff.mpr hu
          simp only [huF, Bool.false_eq_true, ↓reduceIte, List.mem_map]
          rw [hsubEq a haMem b hbMem] at hent
          exact ⟨b, (hsat huF).2 b |>.mpr ⟨hbMem, hent⟩, rfl⟩

private theorem coupledRetryAltBases_spec {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (res : Result)
    (critBase : Array Bool) (ctxBase : LocalCertCtx) (sctxUnsat : CoupledSearchCtx)
    (params : CoupledParams) (failPrems : IRI → Array Nat)
    (hyp? : Option Hypertableau.HypFallback := none)
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound core res.state i)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true) :
    ∀ (fuel : Nat) (vf : IRI → Option VerifiedClassOut),
      (∀ a ∈ namedClasses, ∀ out, vf a = some out →
        (out.isUnsat = true ↔
          ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
        (out.isUnsat = false →
          (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
          ∀ b, b ∈ out.allSubs.toList ↔
            b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
        (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i)) →
      ∃ vf' : IRI → Option VerifiedClassOut,
        coupledRetryAltBases core core.index res critBase ctxBase sctxUnsat params
          (coupledBuildSigSet namedClasses) failPrems hyp? fuel (namedClasses.map fun a => (a, vf a)) =
          namedClasses.map (fun a => (a, vf' a)) ∧
        (∀ a ∈ namedClasses, ∀ out, vf' a = some out →
          (out.isUnsat = true ↔
            ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
          (out.isUnsat = false →
            (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
            ∀ b, b ∈ out.allSubs.toList ↔
              b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
          (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro vf hvf; exact ⟨vf, rfl, hvf⟩
  | succ n ih =>
    intro vf hvf
    unfold coupledRetryAltBases
    simp only [Observability.timed]
    by_cases hllS : (res.state.labelList.size != res.state.rep.size) = true
    · simp only [hllS, ↓reduceIte]; exact ⟨vf, rfl, hvf⟩
    · have hllEq : res.state.labelList.size = res.state.rep.size := by
        simpa [bne_iff_ne] using hllS
      simp only [hllS, Bool.false_eq_true, ↓reduceIte]
      cases hfind : (namedClasses.map fun a => (a, vf a)).find? (fun ac => ac.2.isNone) with
      | none => exact ⟨vf, rfl, hvf⟩
      | some ac0 =>
        rcases ac0 with ⟨a0, _⟩
        by_cases hemp : (failPrems a0).isEmpty = true
        · simp only [hemp, ↓reduceIte]; exact ⟨vf, rfl, hvf⟩
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
          cases hbm : buildAltBaseGraph core res critBase sctxUnsat params
              (coupledBuildSigSet namedClasses) a0 (failPrems a0) (namedClasses.map fun a => (a, vf a)) with
          | none => exact ⟨vf, rfl, hvf⟩
          | some g2 =>
            dsimp only
            cases hcg : coupledCertifyABoxGraft core core.index res g2 (some ctxBase) with
            | none => exact ⟨vf, rfl, hvf⟩
            | some tup =>
              rcases tup with ⟨st2, crit2, ctx2⟩
              dsimp only
              have hcgSpec : certLocalCertCtx core core.index st2 crit2 ctx2 = true ∧
                  ∀ v < res.state.rep.size, st2.labelList.getD v #[] = res.state.labelList.getD v #[] := by
                rw [coupledCertifyABoxGraft_eq] at hcg
                dsimp only at hcg
                cases hchk : certLocalCertCtx core core.index
                    (graftStateWithNodeOf res.state res.critical g2).1
                    (graftStateWithNodeOf res.state res.critical g2).2
                    (buildLocalCertCtx core core.index
                      (graftStateWithNodeOf res.state res.critical g2).1
                      (graftStateWithNodeOf res.state res.critical g2).2 (some ctxBase)) with
                | false => rw [hchk] at hcg; simp at hcg
                | true =>
                  rw [hchk] at hcg; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcg
                  obtain ⟨rfl, rfl, rfl⟩ := hcg
                  exact ⟨hchk, fun v hv => graftStateWithNodeOf_labelList_lt res.state res.critical g2 hllEq hv⟩
              let sctx2 := coupledSearchCtxP params core core.index st2 crit2 ctx2
                (some res.state.rep.size) (some res.state.nodeOf)
              let baseIdx2 := buildBaseModelIndex core core.index res st2 crit2
              let solve2 := fun x => solveOneClassCoupled core params res st2 crit2 baseIdx2 #[] #[] sctx2 sctxUnsat {}
                (coupledBuildSigSet namedClasses) x hyp?
              let vf2 := coupledSolveAndVerify core core.index res st2 crit2 #[] #[] st2 crit2 ctx2
                (coupledBuildSigSet namedClasses) solve2
              have hvf2Spec := coupledSolveAndVerify_spec core namedClasses res st2 crit2 ctx2 #[] #[] st2 crit2 ctx2 solve2
                hfacts hclsCore hcertCore hcgSpec.1 hcgSpec.2 (fun _ h => by simp at h) (fun _ h => by simp at h) hcgSpec.1
              let vfMerged : IRI → Option VerifiedClassOut := fun a =>
                match vf a with | some out => some out | none => vf2 a
              have hmapEq : (namedClasses.map fun a => (a, vf a)).map
                  (fun ac => match ac.2 with | some out => (ac.1, some out) | none => (ac.1, vf2 ac.1)) =
                  namedClasses.map (fun a => (a, vfMerged a)) := by
                rw [List.map_map]
                apply List.map_congr_left
                intro a _; dsimp [vfMerged]; cases vf a <;> rfl
              rw [hmapEq]
              apply ih vfMerged
              intro a haMem out hm
              dsimp only [vfMerged] at hm
              cases h1 : vf a with
              | some out1 =>
                rw [h1] at hm; simp only [Option.some.injEq] at hm; subst hm
                exact hvf a haMem out1 h1
              | none =>
                rw [h1] at hm
                exact hvf2Spec a haMem out hm

private theorem filterMap_checkLocalModel_sound {p : Problem}
    (core : CoreTBox p) (st : State) (crit : Array Bool) (ctx : LocalCertCtx)
    (bs : List LocalGraph) :
    ∀ g ∈ ((bs.map fun g => if checkLocalModel core core.index st crit ctx g false then some g else none).filterMap id).toArray.toList,
      checkLocalModel core core.index st crit ctx g false = true := by
  intro g hg
  simp only [List.mem_filterMap] at hg
  obtain ⟨og, hog, heq⟩ := hg
  rw [List.mem_map] at hog
  obtain ⟨g', _, rfl⟩ := hog
  dsimp only [id] at heq
  cases hchk : checkLocalModel core core.index st crit ctx g' false with
  | false => rw [hchk] at heq; simp at heq
  | true => rw [hchk] at heq; simp only [↓reduceIte, Option.some.injEq] at heq; subst heq; exact hchk

private theorem coupledSolveWithBase_spec {SatP : Prop} {UnsatP : IRI → Prop} {SubP : IRI → IRI → Prop}
    {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (res : Result) (numWorkers : Nat) (params : CoupledParams)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    {ctxOrig? : Option LocalCertCtx} {sctxUnsat : CoupledSearchCtx} {s : SatSeedResult}
    {baseSctx? : Option CoupledSearchCtx}
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound core res.state i)
    (hmodels : SatP ↔ ∃ i : Interpretation datatypeMap, p.Models i)
    (hunsatEq : ∀ c ∈ namedClasses,
      UnsatP c ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes c x)
    (hsubEq : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
      SubP a b ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index stBase critBase ctxBase = true)
    (hllLt : ∀ v < res.state.rep.size,
      stBase.labelList.getD v #[] = res.state.labelList.getD v #[])
    (hsolve : coupledSolveWithBase core core.index res
      stBase critBase ctxBase numWorkers params namedClasses (coupledBuildSigSet namedClasses)
      (coupledSharedRaw core core.index res
        stBase critBase ctxBase numWorkers params baseSctx?) ctxOrig? sctxUnsat = some s) :
    SatSeedSpec SatP UnsatP SubP namedClasses s := by
  unfold coupledSolveWithBase coupledSharedRaw at hsolve
  simp only [mapParallel_eq, par2_eq, Observability.timed] at hsolve
  let res0 := res
  let sctxBase0 := coupledSearchCtxP params core core.index stBase critBase ctxBase
    (some res0.state.rep.size) (some res0.state.nodeOf) baseSctx?
  let sharedRaw0 : List (Option LocalGraph) :=
    match buildHubSliceInputs core sctxBase0 with
    | some (gFull, sctxSlice, sliceSeeds) =>
      let slices := sliceSeeds.toList.map (buildOneHubSlice core sctxSlice)
      let g := packHubSlices stBase.rep.size gFull slices
      if checkLocalModel core core.index stBase critBase ctxBase g false then [some g] else []
    | none =>
      (if critBase.foldl (fun n b => if b then n + 1 else n) 0 > 8000 && ctxBase.auto?.isSome
       then params.sharedSeeds.take 1 else params.sharedSeeds).map fun seed =>
        match buildSharedLocalModel core sctxBase0 seed with
        | some g => if checkLocalModel core core.index stBase critBase ctxBase g false then some g else none
        | none => none
  have hsharedOk : ∀ g ∈ (sharedRaw0.filterMap id).toArray.toList,
      checkLocalModel core core.index stBase critBase ctxBase g false = true := by
    intro g hgMem
    dsimp only [sharedRaw0] at hgMem
    cases hbi : buildHubSliceInputs core sctxBase0 with
    | some tri =>
      rcases tri with ⟨gFull, sctxSlice, sliceSeeds⟩
      rw [hbi] at hgMem; dsimp only at hgMem
      cases hchk : checkLocalModel core core.index stBase critBase ctxBase
          (packHubSlices stBase.rep.size gFull (sliceSeeds.toList.map (buildOneHubSlice core sctxSlice))) false with
      | false => rw [hchk] at hgMem; simp at hgMem
      | true =>
        rw [hchk] at hgMem
        simp only [↓reduceIte, List.filterMap_cons, id, List.filterMap_nil, List.mem_singleton] at hgMem
        subst hgMem; exact hchk
    | none =>
      rw [hbi] at hgMem; dsimp only at hgMem
      simp only [List.mem_filterMap] at hgMem
      obtain ⟨og, hogMem, hogEq⟩ := hgMem
      rw [List.mem_map] at hogMem
      obtain ⟨seed, _, rfl⟩ := hogMem
      dsimp only [id] at hogEq
      cases hbm : buildSharedLocalModel core sctxBase0 seed with
      | none => rw [hbm] at hogEq; cases hogEq
      | some g' =>
        rw [hbm] at hogEq; dsimp only at hogEq
        cases hchk : checkLocalModel core core.index stBase critBase ctxBase g' false with
        | false => rw [hchk] at hogEq; simp at hogEq
        | true =>
          rw [hchk] at hogEq; simp only [↓reduceIte, Option.some.injEq] at hogEq
          subst hogEq; exact hchk
  generalize hsmDef : (sharedRaw0.filterMap id).toArray = sharedModels at hsolve hsharedOk
  cases hstack : (if (namedClasses.countP fun a =>
      match coupledClassStatusAtBase core core.index res stBase critBase a with
      | some (_, _, clashed, crit) => !clashed && crit
      | none => true) < 512 || stBase.rep.size * ctxBase.visByPair.size > 50_000_000 then none
    else match sharedModels[0]? with
      | some gBase =>
        if gBase.rep.size ≥ 1 && gBase.nomOverrides.isEmpty then
          let (st1, crit1) := graftStateWithNodeOf stBase critBase gBase
          some (st1, crit1, buildLocalCertCtx core core.index st1 crit1 (some ctxBase))
        else none
      | none => none) with
  | some tup =>
    rcases tup with ⟨stSat, critSat, ctxSat⟩
    simp only [hstack] at hsolve
    cases hcs : certLocalCertCtx core core.index stSat critSat ctxSat with
    | true =>
      simp only [hcs, ↓reduceIte] at hsolve
      have hsatSharedOk : ∀ g ∈ ((if (harvestCKP core core.index res stBase critBase sharedModels (coupledBuildSigSet namedClasses)).totalOpenPoss > 2048 then
          (packCleanRootBatches
            (((Id.run do
                let mut out : Array Nat := #[]
                for a in namedClasses do
                  if !(match coupledClassStatusAtBase core core.index res stBase critBase a with
                      | some (_, _, true, _) => true
                      | some (_, _, false, false) => true
                      | _ =>
                        match core.table.lookup (.lit a true) with
                        | some idxA => (harvestCKP core core.index res stBase critBase sharedModels (coupledBuildSigSet namedClasses)).settledByShared.contains idxA
                        | none => false) then
                    if let some idxA := core.table.lookup (.lit a true) then
                      out := out.push idxA
                return out.toList).map (buildOneCleanRoot core
                  (coupledSearchCtxP params core core.index stSat critSat ctxSat
                    (some res.state.rep.size) (some res.state.nodeOf) (some sctxBase0))
                  (buildPseudoModelIdx core
                    (coupledSearchCtxP params core core.index stSat critSat ctxSat
                      (some res.state.rep.size) (some res.state.nodeOf) (some sctxBase0))))).filterMap id).toArray 16).map
            fun g => if checkLocalModel core core.index stSat critSat ctxSat g false then some g else none
          else []).filterMap id).toArray.toList,
          checkLocalModel core core.index stSat critSat ctxSat g false = true := by
        split
        · exact filterMap_checkLocalModel_sound core stSat critSat ctxSat _
        · intro _ h; simp at h
      exact coupledFinalize_spec core namedClasses stBase critBase ctxBase _
        hmodels hunsatEq hsubEq hcertCore hctx
        (fun a haMem out hout =>
          runCKPWaves_sound (P := fun (a : IRI) (out : VerifiedClassOut) =>
              a ∈ namedClasses →
              (out.isUnsat = true ↔
                ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
              (out.isUnsat = false →
                (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
                ∀ b, b ∈ out.allSubs.toList ↔
                  b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
              (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i))
            numWorkers params.tasksPerWorker _ _
            (fun pc a out hst haMem => by
              rw [coupledSolveAndVerifyWithFallbackWave_fst] at hst
              exact coupledSolveAndVerifyWithFallback_spec core namedClasses res stBase critBase ctxBase sharedModels _
                stSat critSat ctxSat _ _ hfacts hclsCore hcertCore hctx hllLt hsharedOk hsatSharedOk hcs a haMem out hst)
            _ ({} : ProofCache) ({} : Std.HashMap IRI VerifiedClassOut) (fun _ _ h => by simp at h) a out hout haMem)
        hsolve
    | false =>
      simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hsolve
      cases ctxOrig? with
      | some _ =>
        exact coupledFinalize_spec core namedClasses stBase critBase ctxBase _
          hmodels hunsatEq hsubEq hcertCore hctx
          (fun a haMem out hout =>
            runCKPWaves_sound (P := fun (a : IRI) (out : VerifiedClassOut) =>
                a ∈ namedClasses →
                (out.isUnsat = true ↔
                  ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
                (out.isUnsat = false →
                  (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
                  ∀ b, b ∈ out.allSubs.toList ↔
                    b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
                (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i))
              numWorkers params.tasksPerWorker _ _
              (fun pc a out hst haMem => by
                rw [coupledSolveAndVerifyWave_fst] at hst
                exact coupledSolveAndVerify_spec core namedClasses res stBase critBase ctxBase sharedModels #[]
                  stBase critBase ctxBase _ hfacts hclsCore hcertCore hctx hllLt hsharedOk (fun _ h => by simp at h) hctx a haMem out hst)
              _ ({} : ProofCache) ({} : Std.HashMap IRI VerifiedClassOut) (fun _ _ h => by simp at h) a out hout haMem)
          hsolve
      | none =>
        dsimp only at hsolve
        obtain ⟨vf', hEq, hvf'⟩ := coupledRetryAltBases_spec core namedClasses res critBase ctxBase sctxUnsat params
          (findAltBasePremises core params res stBase critBase (buildBaseModelIndex core core.index res stBase critBase)
            sharedModels (buildSharedModelIndex core sharedModels) sctxBase0 sctxUnsat (coupledBuildSigSet namedClasses))
          (Hypertableau.HypFallback.init? core core.index)
          hfacts hclsCore hcertCore 2 _
          (fun a haMem out hout =>
            runCKPWaves_sound (P := fun (a : IRI) (out : VerifiedClassOut) =>
                a ∈ namedClasses →
                (out.isUnsat = true ↔
                  ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
                (out.isUnsat = false →
                  (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
                  ∀ b, b ∈ out.allSubs.toList ↔
                    b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
                (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i))
              numWorkers params.tasksPerWorker _ _
              (fun pc a out hst haMem => by
                rw [coupledSolveAndVerifyWave_fst] at hst
                exact coupledSolveAndVerify_spec core namedClasses res stBase critBase ctxBase sharedModels #[]
                  stBase critBase ctxBase _ hfacts hclsCore hcertCore hctx hllLt hsharedOk (fun _ h => by simp at h) hctx a haMem out hst)
              _ ({} : ProofCache) ({} : Std.HashMap IRI VerifiedClassOut) (fun _ _ h => by simp at h) a out hout haMem)
        rw [hEq] at hsolve
        exact coupledFinalize_spec core namedClasses stBase critBase ctxBase vf'
          hmodels hunsatEq hsubEq hcertCore hctx hvf' hsolve
  | none =>
    simp only [hstack] at hsolve
    cases ctxOrig? with
    | some _ =>
      exact coupledFinalize_spec core namedClasses stBase critBase ctxBase _
        hmodels hunsatEq hsubEq hcertCore hctx
        (fun a haMem out hout =>
          runCKPWaves_sound (P := fun (a : IRI) (out : VerifiedClassOut) =>
              a ∈ namedClasses →
              (out.isUnsat = true ↔
                ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
              (out.isUnsat = false →
                (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
                ∀ b, b ∈ out.allSubs.toList ↔
                  b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
              (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i))
            numWorkers params.tasksPerWorker _ _
            (fun pc a out hst haMem => by
              rw [coupledSolveAndVerifyWave_fst] at hst
              exact coupledSolveAndVerify_spec core namedClasses res stBase critBase ctxBase sharedModels #[]
                stBase critBase ctxBase _ hfacts hclsCore hcertCore hctx hllLt hsharedOk (fun _ h => by simp at h) hctx a haMem out hst)
            _ ({} : ProofCache) ({} : Std.HashMap IRI VerifiedClassOut) (fun _ _ h => by simp at h) a out hout haMem)
        hsolve
    | none =>
      dsimp only at hsolve
      obtain ⟨vf', hEq, hvf'⟩ := coupledRetryAltBases_spec core namedClasses res critBase ctxBase sctxUnsat params
        (findAltBasePremises core params res stBase critBase (buildBaseModelIndex core core.index res stBase critBase)
          sharedModels (buildSharedModelIndex core sharedModels) sctxBase0 sctxUnsat (coupledBuildSigSet namedClasses))
        (Hypertableau.HypFallback.init? core core.index)
        hfacts hclsCore hcertCore 2 _
        (fun a haMem out hout =>
          runCKPWaves_sound (P := fun (a : IRI) (out : VerifiedClassOut) =>
              a ∈ namedClasses →
              (out.isUnsat = true ↔
                ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
              (out.isUnsat = false →
                (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
                ∀ b, b ∈ out.allSubs.toList ↔
                  b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
              (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i))
            numWorkers params.tasksPerWorker _ _
            (fun pc a out hst haMem => by
              rw [coupledSolveAndVerifyWave_fst] at hst
              exact coupledSolveAndVerify_spec core namedClasses res stBase critBase ctxBase sharedModels #[]
                stBase critBase ctxBase _ hfacts hclsCore hcertCore hctx hllLt hsharedOk (fun _ h => by simp at h) hctx a haMem out hst)
            _ ({} : ProofCache) ({} : Std.HashMap IRI VerifiedClassOut) (fun _ _ h => by simp at h) a out hout haMem)
      rw [hEq] at hsolve
      exact coupledFinalize_spec core namedClasses stBase critBase ctxBase vf'
        hmodels hunsatEq hsubEq hcertCore hctx hvf' hsolve

private theorem coupledResolveCritABox_spec {SatP : Prop} {UnsatP : IRI → Prop} {SubP : IRI → IRI → Prop}
    {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (res : Result) (numWorkers : Nat) (params : CoupledParams)
    {ctx0? : Option LocalCertCtx} {s : SatSeedResult}
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound core res.state i)
    (hmodels : SatP ↔ ∃ i : Interpretation datatypeMap, p.Models i)
    (hunsatEq : ∀ c ∈ namedClasses,
      UnsatP c ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes c x)
    (hsubEq : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
      SubP a b ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hres : coupledResolveCritABox core core.index res
      (aboxSeeds p) numWorkers params namedClasses (coupledBuildSigSet namedClasses) ctx0? = some s) :
    SatSeedSpec SatP UnsatP SubP namedClasses s := by
  unfold coupledResolveCritABox at hres
  have hgraft : ∀ g baseCtx? tup, res.state.labelList.size = res.state.rep.size →
      coupledCertifyABoxGraft core core.index res g baseCtx? = some tup →
      certLocalCertCtx core core.index tup.1 tup.2.1 tup.2.2 = true ∧
      ∀ v < res.state.rep.size, tup.1.labelList.getD v #[] = res.state.labelList.getD v #[] := by
    intro g baseCtx? tup hllS hEq
    rw [coupledCertifyABoxGraft_eq] at hEq
    dsimp only at hEq
    cases hchk : certLocalCertCtx core core.index
        (graftStateWithNodeOf res.state res.critical g).1
        (graftStateWithNodeOf res.state res.critical g).2
        (buildLocalCertCtx core core.index
          (graftStateWithNodeOf res.state res.critical g).1
          (graftStateWithNodeOf res.state res.critical g).2 baseCtx?) with
    | false => rw [hchk] at hEq; simp at hEq
    | true =>
      rw [hchk] at hEq; simp only [↓reduceIte, Option.some.injEq] at hEq
      subst hEq
      exact ⟨hchk, fun v hv => graftStateWithNodeOf_labelList_lt res.state res.critical g hllS hv⟩
  have hseedsSpec : ∀ ctx0 sctx0 tup, coupledCritABoxSeeds core core.index res numWorkers params ctx0 sctx0 = some tup →
      certLocalCertCtx core core.index tup.1 tup.2.1 tup.2.2 = true ∧
      ∀ v < res.state.rep.size, tup.1.labelList.getD v #[] = res.state.labelList.getD v #[] := by
    intro ctx0 sctx0 tup hEq
    unfold coupledCritABoxSeeds at hEq
    simp only [mapParallel_eq, Observability.timed] at hEq
    cases hsz : (res.state.labels.size == res.state.rep.size &&
        res.state.labelList.size == res.state.rep.size &&
        decide (res.critical.foldl (fun n b => if b then n + 1 else n) 0 ≤ 4096) &&
        decide (res.state.labelList.foldl (fun n ll => n + ll.size) 0 ≤ 10_000_000)) with
    | false => rw [hsz] at hEq; simp at hEq
    | true =>
      rw [hsz] at hEq; simp only [↓reduceIte] at hEq
      have hllS : res.state.labelList.size = res.state.rep.size :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hsz).1).1).2
      obtain ⟨_, _, hid⟩ := List.exists_of_findSome?_eq_some hEq
      obtain ⟨g, _, hg⟩ := Option.bind_eq_some_iff.mp hid
      split at hg
      · exact hgraft g _ _ hllS hg
      · cases hg
  have hfallSpec : ∀ ctx0 sctx0 tup, coupledCritABoxFallback core core.index res params ctx0 sctx0 = some tup →
      certLocalCertCtx core core.index tup.1 tup.2.1 tup.2.2 = true ∧
      ∀ v < res.state.rep.size, tup.1.labelList.getD v #[] = res.state.labelList.getD v #[] := by
    intro ctx0 sctx0 tup hEq
    unfold coupledCritABoxFallback at hEq
    simp only [Observability.timed] at hEq
    cases hsz : (res.state.labels.size == res.state.rep.size &&
        res.state.labelList.size == res.state.rep.size) with
    | false => rw [hsz] at hEq; simp at hEq
    | true =>
      rw [hsz] at hEq; simp only [↓reduceIte] at hEq
      have hllS : res.state.labelList.size = res.state.rep.size :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp hsz).2
      obtain ⟨g, _, hg⟩ := Option.bind_eq_some_iff.mp hEq
      exact hgraft g _ _ hllS hg
  have hmkIncon : ∀ iri jInd pf,
      (if core.table.lookup (.nom (.named iri) true) == some jInd &&
          checkIntRefuteRoot core core.index res.state #[jInd] pf then
        some { pureHierarchy? := some {
          consistent := false
          classes := namedClasses
          unsatisfiable := namedClasses
          subsumptions := []
          equivalences := []
          directParents := []
        } }
      else none) = some s →
      SatSeedSpec SatP UnsatP SubP namedClasses s := by
    intro iri jInd pf hEq
    cases hchk : (core.table.lookup (.nom (.named iri) true) == some jInd &&
        checkIntRefuteRoot core core.index res.state #[jInd] pf) with
    | false => rw [hchk] at hEq; simp at hEq
    | true =>
      rw [hchk] at hEq; simp only [↓reduceIte, Option.some.injEq] at hEq
      subst hEq
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      apply satSeedSpec_of_pure
      refine ⟨fun _ => ?_, fun hc => by cases hc⟩
      rw [hmodels]
      exact coupledCheckIntRefute_ind_unsat core res.state hfacts hchk.1 hchk.2
  dsimp only [Observability.timed] at hres
  split at hres
  next h0 hpr =>
    simp only [Option.some.injEq] at hres; subst hres
    obtain ⟨⟨iri, jInd, pf⟩, _, hmk⟩ := Option.bind_eq_some_iff.mp hpr
    exact hmkIncon iri jInd pf hmk
  next =>
    generalize hctx0Def : (match ctx0? with | some c0 => c0 | none => buildLocalCertCtx core core.index res.state res.critical) = ctx0 at hres
    cases hs : coupledCritABoxSeeds core core.index res numWorkers params ctx0 (coupledSearchCtxP params core core.index res.state res.critical ctx0) with
    | some tup =>
      rcases tup with ⟨st1, crit1, ctx1⟩
      rw [hs] at hres; dsimp only [Observability.timed] at hres
      obtain ⟨hctx1, hll1⟩ := hseedsSpec _ _ (st1, crit1, ctx1) hs
      exact coupledSolveWithBase_spec core namedClasses res numWorkers _ st1 crit1 ctx1
        hfacts hmodels hunsatEq hsubEq hclsCore hcertCore hctx1 hll1 hres
    | none =>
      rw [hs] at hres; dsimp only at hres
      cases hf : coupledCritABoxFallback core core.index res params ctx0 (coupledSearchCtxP params core core.index res.state res.critical ctx0) with
      | some tup =>
        rcases tup with ⟨st1, crit1, ctx1⟩
        rw [hf] at hres; dsimp only [Observability.timed] at hres
        obtain ⟨hctx1, hll1⟩ := hfallSpec _ _ (st1, crit1, ctx1) hf
        exact coupledSolveWithBase_spec core namedClasses res numWorkers _ st1 crit1 ctx1
          hfacts hmodels hunsatEq hsubEq hclsCore hcertCore hctx1 hll1 hres
      | none =>
        rw [hf] at hres; dsimp only at hres
        obtain ⟨⟨iri, jInd, pf⟩, _, hmk⟩ := Option.bind_eq_some_iff.mp hres
        exact hmkIncon iri jInd pf hmk

/-- End-to-end kernel soundness and completeness of `classifyCoupledProblem` under `datatypeMap`. -/
private theorem classifyCoupledProblem_sound_complete {p0 : Problem} {namedClasses : List IRI}
    {numWorkers : Nat} {params : CoupledParams} {s : SatSeedResult}
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcls : classifyCoupledProblem p0 namedClasses numWorkers params = some s) :
    SatSeedSpec
      (∃ i : Interpretation datatypeMap, p0.Models i)
      (fun c => ∀ i : Interpretation datatypeMap, p0.Models i → ∀ x, ¬ i.classes c x)
      (fun a b => ∀ i : Interpretation datatypeMap, p0.Models i → ∀ x, i.classes a x → i.classes b x)
      namedClasses s := by
  unfold classifyCoupledProblem at hcls
  dsimp only at hcls
  have hmodels : (∃ i : Interpretation datatypeMap, p0.Models i) ↔
      ∃ i : Interpretation datatypeMap, (coupledNormalizeData p0).Models i :=
    (coupledNormalizeData_models_iff p0).symm
  have hunsatEq : ∀ c ∈ namedClasses,
      (∀ i : Interpretation datatypeMap, p0.Models i → ∀ x, ¬ i.classes c x) ↔
        ∀ i : Interpretation datatypeMap, (coupledNormalizeData p0).Models i → ∀ x, ¬ i.classes c x :=
    fun c _ => (coupledNormalizeData_entails_unsat_iff p0 c).symm
  have hsubEq : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
      (∀ i : Interpretation datatypeMap, p0.Models i → ∀ x, i.classes a x → i.classes b x) ↔
        ∀ i : Interpretation datatypeMap, (coupledNormalizeData p0).Models i → ∀ x, i.classes a x → i.classes b x :=
    fun a _ b _ => (coupledNormalizeData_entails_subClass_iff p0 a b).symm
  generalize hpDef : coupledNormalizeData p0 = p at hcls hmodels hunsatEq hsubEq
  generalize hcoreDef : CoreTBox.build p (coupledCoreSeeds p namedClasses (aboxSeeds p)) = core at hcls
  generalize hautoDef : (if p.chains.isEmpty then none else buildCertifiedRoleAuto core core.index) = auto? at hcls
  have hautoSound : ∀ auto, auto? = some auto → RoleAutoSound core auto := fun auto h =>
    coupledAuto?_sound core auto (hautoDef.trans h)
  generalize hresDef : runWithABoxLogged core namedClasses (aboxSeeds p) auto? = runOut at hcls
  rcases runOut with ⟨namedArr, res, aboxStatus, log⟩
  dsimp only at hcls
  cases hinc : (aboxStatus.inconsistent &&
      SatCheck.checkABoxInconsistent core (SatCheck.checkSatLog core auto? log) (aboxSeeds p)) with
  | true =>
    simp only [hinc, ↓reduceIte, Option.some.injEq] at hcls
    subst hcls
    obtain ⟨_, hincChk⟩ := Bool.and_eq_true_iff.mp hinc
    apply satSeedSpec_of_pure
    refine ⟨fun _ => ?_, fun hc => by cases hc⟩
    rw [hmodels]
    rintro ⟨i, hm⟩
    exact SatCheck.checkABoxInconsistent_sound hm
      (SatCheck.checkSatLog_sound core i hm hautoSound log) hincChk
  | false =>
    simp only [hinc, Bool.false_eq_true, ↓reduceIte] at hcls
    cases hmatch : SatCheck.checkSatStateMatches res.state (SatCheck.checkSatLog core auto? log) with
    | false => simp [hmatch] at hcls
    | true =>
      simp only [hmatch, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcls
      have hfacts : ∀ i : Interpretation datatypeMap, p.Models i →
          SatCheck.SatFactsSound core res.state i := fun i hm =>
        SatCheck.checkSatStateMatches_sound
          (SatCheck.checkSatLog_sound core i hm hautoSound log) hmatch
      cases hcertCore : certifyCoreProblem core with
            | false => simp [hcertCore] at hcls
            | true =>
              simp only [hcertCore, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcls
              cases hallSat : (namedClasses.all fun a =>
                  match coupledClassStatusAt core res a with
                  | some (_, _, clashed, crit) => clashed || !crit
                  | none => false) with
              | true =>
                -- Pure saturation fast path (or critical-ABox fallback)
                simp only [hallSat, ↓reduceIte] at hcls
                cases hfast : (!(!(aboxSeeds p).individuals.isEmpty && (aboxSeeds p).individuals.any fun ind =>
                      match core.table.lookup (.nom ind true) with
                      | some j => match res.state.nodeOf[j]? with
                        | some v => res.critical.getD v false
                        | none => true
                      | none => true) &&
                    certifySatClosedStrict core res.state res.critical && coupledHasActiveNode res) with
                | false =>
                  simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hcls
                  exact coupledResolveCritABox_spec core namedClasses res numWorkers params hfacts hmodels hunsatEq hsubEq hclsCore hcertCore hcls
                | true =>
                  simp only [hfast, ↓reduceIte, Option.some.injEq] at hcls
                  subst hcls
                  obtain ⟨hfast1, hactAny⟩ := Bool.and_eq_true_iff.mp hfast
                  obtain ⟨_, hcertClosed⟩ := Bool.and_eq_true_iff.mp hfast1
                  have hsatO : ∃ i : Interpretation datatypeMap, p0.Models i := by
                    rw [hmodels]
                    unfold coupledHasActiveNode coupledHasActiveNodeState at hactAny
                    obtain ⟨v, hvRange, hvAct⟩ := List.any_eq_true.mp hactAny
                    have hvLt : v < res.state.rep.size := List.mem_range.mp hvRange
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvAct
                    have hact : ActiveNode res.state res.critical v := ⟨hvLt, hvAct.2, hvAct.1⟩
                    exact certified_sat_of_active core res hcertCore hcertClosed hact
                  have hdecAt : ∀ a ∈ namedClasses,
                      ∃ idx v cl cr, coupledClassStatusAt core res a = some (idx, v, cl, cr) ∧
                        core.table.lookup (.lit a true) = some idx ∧
                        res.state.nodeOf[idx]? = some v ∧
                        v < res.state.rep.size ∧
                        cl = res.state.clashed.getD v false ∧
                        cr = res.critical.getD v false ∧
                        (cl = true ∨ cr = false) := by
                    intro a ha
                    have h1 := List.all_eq_true.mp hallSat a ha
                    cases hcs : coupledClassStatusAt core res a with
                    | none => rw [hcs] at h1; cases h1
                    | some tup =>
                      rcases tup with ⟨idx, v, cl, cr⟩
                      rw [hcs] at h1
                      unfold coupledClassStatusAt at hcs
                      cases hlk : core.table.lookup (.lit a true) with
                      | none => simp [hlk] at hcs
                      | some idx' =>
                        simp only [hlk] at hcs
                        cases hno : res.state.nodeOf[idx']? with
                        | none => simp [hno] at hcs
                        | some v' =>
                          simp only [hno] at hcs
                          split at hcs
                          · rename_i hvlt
                            simp only [Option.some.injEq, Prod.mk.injEq] at hcs
                            obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs
                            simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
                            exact ⟨idx', v', _, _, rfl, rfl, hno, hvlt, rfl, rfl, h1⟩
                          · cases hcs
                  have hunsatIff : ∀ a ∈ namedClasses,
                      ((match coupledClassStatusAt core res a with
                        | some (_, _, clashed, _) => clashed
                        | none => false) = true) ↔
                      ∀ i : Interpretation datatypeMap, p0.Models i → ∀ x, ¬ i.classes a x := by
                    intro a ha
                    obtain ⟨idx, v, cl, cr, hcs, hlk, hno, hvlt, hclEq, hcrEq, hor⟩ := hdecAt a ha
                    rw [hcs, hunsatEq a ha]
                    constructor
                    · intro hclT i hm x hx
                      exact satFacts_clashed_unsat core i res.state (hfacts i hm) hlk hno hvlt
                        (hclEq ▸ hclT) x hx
                    · intro hunsat
                      cases hclB : cl with
                      | true => rfl
                      | false =>
                        have hcrF : cr = false := hor.resolve_left (by simp [hclB])
                        have hact : ActiveNode res.state res.critical v :=
                          ⟨hvlt, hcrEq ▸ hcrF, hclEq ▸ hclB⟩
                        obtain ⟨i, hm, x, hx⟩ :=
                          certified_noncritical_sat core res hcertCore hcertClosed hlk hno hact
                        exact False.elim (hunsat i hm x hx)
                  apply satSeedSpec_of_pure
                  refine ⟨fun hc => Bool.noConfusion hc, fun _ => ⟨hsatO, ?_, ?_⟩⟩
                  · intro c
                    simp only [buildHierarchy, List.mem_filter]
                    exact ⟨fun ⟨hc, hcl⟩ => ⟨hc, (hunsatIff c hc).mp hcl⟩,
                           fun ⟨hc, he⟩ => ⟨hc, (hunsatIff c hc).mpr he⟩⟩
                  · intro a b
                    simp only [buildHierarchy, List.mem_flatMap]
                    constructor
                    · rintro ⟨a', ha'Mem, hab⟩
                      by_cases hcl : (match coupledClassStatusAt core res a' with
                          | some (_, _, clashed, _) => clashed
                          | none => false) = true
                      · simp only [hcl, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
                        obtain ⟨b', hb'Mem, haEq, hbEq⟩ := hab
                        subst haEq hbEq
                        refine ⟨ha'Mem, hb'Mem, ?_⟩
                        have hunsatA := (hunsatIff a' ha'Mem).mp hcl
                        intro i hi x hx
                        exact False.elim (hunsatA i hi x hx)
                      · have hclF : (match coupledClassStatusAt core res a' with
                            | some (_, _, clashed, _) => clashed
                            | none => false) = false := Bool.eq_false_iff.mpr hcl
                        simp only [hclF, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
                        obtain ⟨b', hb'Sub, haEq, hbEq⟩ := hab
                        subst haEq hbEq
                        obtain ⟨haCore, haPre⟩ := hclsCore a' ha'Mem
                        obtain ⟨idx, v, cl, cr, hcs, hlk, hno, hvlt, hclEq, hcrEq, hor⟩ := hdecAt a' ha'Mem
                        rw [hcs] at hb'Sub
                        have hsigB := subsumers_mem_signature core res (coupledBuildSigSet namedClasses) idx hb'Sub
                        have hbMem := (mem_coupledBuildSigSet namedClasses b').mp hsigB
                        refine ⟨ha'Mem, hbMem, ?_⟩
                        rw [hsubEq a' ha'Mem b' hbMem]
                        intro i hm x hx
                        exact satFacts_subsumers_sound core i res
                          (coupledBuildSigSet namedClasses) (hfacts i hm) hlk hb'Sub x hx
                    · rintro ⟨haMem, hbMem, hent⟩
                      refine ⟨a, haMem, ?_⟩
                      by_cases hcl : (match coupledClassStatusAt core res a with
                          | some (_, _, clashed, _) => clashed
                          | none => false) = true
                      · simp only [hcl, ↓reduceIte, List.mem_map]; exact ⟨b, hbMem, rfl⟩
                      · have hclF0 : (match coupledClassStatusAt core res a with
                            | some (_, _, clashed, _) => clashed
                            | none => false) = false := Bool.eq_false_iff.mpr hcl
                        simp only [hclF0, Bool.false_eq_true, ↓reduceIte, List.mem_map]
                        obtain ⟨hbCore, _⟩ := hclsCore b hbMem
                        obtain ⟨idx, v, cl, cr, hcs, hlk, hno, hvlt, hclEq, hcrEq, hor⟩ := hdecAt a haMem
                        rw [hcs] at hclF0 ⊢
                        have hcrF : cr = false := hor.resolve_left (by simp [hclF0])
                        have hact : ActiveNode res.state res.critical v :=
                          ⟨hvlt, hcrEq ▸ hcrF, hclEq ▸ hclF0⟩
                        have hentP : ∀ i : Interpretation datatypeMap, p.Models i →
                            ∀ x, i.classes a x → i.classes b x := (hsubEq a haMem b hbMem).mp hent
                        have hsigB := (mem_coupledBuildSigSet namedClasses b).mpr hbMem
                        have hsub := (certified_noncritical_subsumers_iff core res
                          (coupledBuildSigSet namedClasses) hfacts hcertCore hcertClosed hlk hno hact
                          hbCore hsigB).mpr hentP
                        exact ⟨b, hsub, rfl⟩
              | false =>
                -- Saturation-coupled parallel tableau path (with critical-ABox support)
                simp only [hallSat, Bool.false_eq_true, ↓reduceIte] at hcls
                generalize hctxDef : buildLocalCertCtx core core.index res.state res.critical = ctx at hcls
                simp only [par2_eq] at hcls
                cases hctx : certLocalCertCtx core core.index res.state res.critical ctx with
                | false =>
                  simp only [hctx, Bool.false_eq_true, ↓reduceIte] at hcls
                  exact coupledResolveCritABox_spec core namedClasses res numWorkers params hfacts hmodels hunsatEq hsubEq hclsCore hcertCore hcls
                | true =>
                  simp only [hctx, ↓reduceIte] at hcls
                  exact coupledSolveWithBase_spec core namedClasses res numWorkers params
                    res.state res.critical ctx
                    hfacts hmodels hunsatEq hsubEq hclsCore hcertCore hctx (fun _ _ => rfl) hcls

theorem classifyCoupledOrSeed_sound {o : Ontology} {namedClasses : List IRI} {numWorkers : Nat}
    {params : CoupledParams} {useBinaryAbsorption : Bool} {useNominalAbsorption : Bool} {s : SatSeedResult}
    (hcls : classifyCoupledOrSeed o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption = some s) :
    SatSeedSound o namedClasses s ∧
    ∀ h, s.pureHierarchy? = some h →
      (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
      (h.consistent = true →
        Satisfiable datatypeMap o ∧
        (∀ c, c ∈ h.unsatisfiable ↔
          c ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
        (∀ a b, (a, b) ∈ h.subsumptions ↔
          a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  unfold classifyCoupledOrSeed at hcls
  cases hallCore : namedClasses.all (fun c => isCoreClassIRI c && !usesAbsorbPrefix c) with
  | false => simp [hallCore] at hcls
  | true =>
    simp only [hallCore, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcls
    have hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false := by
      intro c hc
      have h1 := List.all_eq_true.mp hallCore c hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1
    have hnomSat : Satisfiable datatypeMap
        (if useNominalAbsorption = true then nominalAbsorb (absorbOntology o) else absorbOntology o) ↔
        Satisfiable datatypeMap (absorbOntology o) := by
      split
      · exact nominalAbsorb_sat_iff (absorbOntology o)
      · exact Iff.rfl
    have hnomUnsat : ∀ c ∈ namedClasses,
        Entails datatypeMap
          (if useNominalAbsorption = true then nominalAbsorb (absorbOntology o) else absorbOntology o)
          [.subClassOf (.named c) (.named nothing)] ↔
        Entails datatypeMap (absorbOntology o) [.subClassOf (.named c) (.named nothing)] := by
      intro c _
      split
      · exact nominalAbsorb_entails_iff (absorbOntology o) _
      · exact Iff.rfl
    have hnomSub : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
        Entails datatypeMap
          (if useNominalAbsorption = true then nominalAbsorb (absorbOntology o) else absorbOntology o)
          [.subClassOf (.named a) (.named b)] ↔
        Entails datatypeMap (absorbOntology o) [.subClassOf (.named a) (.named b)] := by
      intro a _ b _
      split
      · exact nominalAbsorb_entails_iff (absorbOntology o) _
      · exact Iff.rfl
    generalize (if useNominalAbsorption = true then nominalAbsorb (absorbOntology o) else absorbOntology o) = nomAbs
      at hcls hnomSat hnomUnsat hnomSub
    have hbinSat : Satisfiable datatypeMap
        (if (useBinaryAbsorption && !namedClasses.any usesBinAbsorbPrefix) = true then
          binaryAbsorb nomAbs
        else nomAbs) ↔ Satisfiable datatypeMap (absorbOntology o) := by
      rw [← hnomSat]
      split
      · exact binaryAbsorb_sat_iff nomAbs
      · exact Iff.rfl
    have hbinUnsat : ∀ c ∈ namedClasses,
        Entails datatypeMap
          (if (useBinaryAbsorption && !namedClasses.any usesBinAbsorbPrefix) = true then
            binaryAbsorb nomAbs
          else nomAbs) [.subClassOf (.named c) (.named nothing)] ↔
        Entails datatypeMap (absorbOntology o) [.subClassOf (.named c) (.named nothing)] := by
      intro c hc
      rw [← hnomUnsat c hc]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hcond
        exact binaryAbsorb_entails_unsat_iff (Bool.eq_false_iff.mpr (hcond.2 c hc))
      · exact Iff.rfl
    have hbinSub : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
        Entails datatypeMap
          (if (useBinaryAbsorption && !namedClasses.any usesBinAbsorbPrefix) = true then
            binaryAbsorb nomAbs
          else nomAbs) [.subClassOf (.named a) (.named b)] ↔
        Entails datatypeMap (absorbOntology o) [.subClassOf (.named a) (.named b)] := by
      intro a ha b hb
      rw [← hnomSub a ha b hb]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hcond
        exact binaryAbsorb_entails_subClass_iff
          (Bool.eq_false_iff.mpr (hcond.2 a ha)) (Bool.eq_false_iff.mpr (hcond.2 b hb))
      · exact Iff.rfl
    generalize (if (useBinaryAbsorption && !namedClasses.any usesBinAbsorbPrefix) = true then
        binaryAbsorb nomAbs
      else nomAbs) = binAbs at hcls hbinSat hbinUnsat hbinSub
    cases hnorm : normalizeWithDefs binAbs with
    | none => simp [hnorm] at hcls
    | some dp =>
      rcases dp with ⟨defs, pRaw⟩
      simp only [hnorm] at hcls
      generalize hp0 : tightenOwlRealRanges pRaw = p0 at hcls
      have htight : ∀ i : Interpretation datatypeMap, pRaw.Models i ↔ p0.Models i :=
        fun i => hp0 ▸ tightenOwlRealRanges_models_iff pRaw
      cases hreal : problemUsesOwlReal p0 with
      | true => simp [hreal] at hcls
      | false =>
        simp only [hreal, Bool.false_eq_true, ↓reduceIte] at hcls
        have hmodels0 : Satisfiable datatypeMap o ↔ ∃ i : Interpretation datatypeMap, p0.Models i := by
          rw [← absorbOntology_sat_iff o, ← hbinSat,
              normalizeWithDefs_sat_iff hnorm, coupled_problem_sat_iff_models]
          exact exists_congr htight
        have hunsatEq0 : ∀ c ∈ namedClasses,
            Entails datatypeMap o [.subClassOf (.named c) (.named nothing)] ↔
              ∀ i : Interpretation datatypeMap, p0.Models i → ∀ x, ¬ i.classes c x := by
          intro c hc
          obtain ⟨hcCore, hcPre⟩ := hclsCore c hc
          rw [← absorbOntology_entails_unsat_iff hcPre, ← hbinUnsat c hc,
              coupled_normalizeWithDefs_entails_unsat_iff hnorm hcCore]
          exact forall_congr' fun i => imp_congr (htight i) Iff.rfl
        have hsubEq0 : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
            Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
              ∀ i : Interpretation datatypeMap, p0.Models i → ∀ x, i.classes a x → i.classes b x := by
          intro a ha b hb
          obtain ⟨haCore, haPre⟩ := hclsCore a ha
          obtain ⟨hbCore, hbPre⟩ := hclsCore b hb
          rw [← absorbOntology_entails_subClass_iff haPre hbPre, ← hbinSub a ha b hb,
              coupled_normalizeWithDefs_entails_subClass_iff hnorm haCore hbCore]
          exact forall_congr' fun i => imp_congr (htight i) Iff.rfl
        cases hcust : problemHasCustomData p0 with
        | false =>
          simp only [hcust, Bool.false_eq_true, ↓reduceIte] at hcls
          obtain ⟨⟨hcl, hks, hcert⟩, hpure⟩ := classifyCoupledProblem_sound_complete hclsCore hcls
          refine ⟨⟨fun a ha => (hunsatEq0 a (hcl a ha).1).mpr (hcl a ha).2,
                   fun a b hb => ⟨(hks a b hb).2.1, (hsubEq0 a (hks a b hb).1 b (hks a b hb).2.1).mpr (hks a b hb).2.2⟩,
                   fun hc => ?_⟩,
                  fun h hh => ?_⟩
          · obtain ⟨hnc, hne⟩ := hcert hc
            refine ⟨fun a ha => ?_, fun hne' => hmodels0.mpr (hne hne')⟩
            obtain ⟨haM, hnotU, hiff⟩ := hnc a ha
            exact ⟨haM, fun hU => hnotU ((hunsatEq0 a haM).mp hU), fun b hbM =>
              (hsubEq0 a haM b hbM).trans (hiff b hbM)⟩
          · obtain ⟨hinc, hcon⟩ := hpure h hh
            refine ⟨fun hf => mt hmodels0.mp (hinc hf), fun ht => ?_⟩
            obtain ⟨hsat, huns, hsub⟩ := hcon ht
            exact ⟨hmodels0.mpr hsat,
              fun c => (huns c).trans ⟨fun ⟨hc, hu⟩ => ⟨hc, (hunsatEq0 c hc).mpr hu⟩,
                                       fun ⟨hc, hu⟩ => ⟨hc, (hunsatEq0 c hc).mp hu⟩⟩,
              fun a b => (hsub a b).trans ⟨fun ⟨ha, hb, hs⟩ => ⟨ha, hb, (hsubEq0 a ha b hb).mpr hs⟩,
                                           fun ⟨ha, hb, hs⟩ => ⟨ha, hb, (hsubEq0 a ha b hb).mp hs⟩⟩⟩
        | true =>
          simp only [hcust, ↓reduceIte, par2CustomData_eq, combineCustomData] at hcls
          cases hW : (classifyCoupledProblem (weakenCustomData p0) namedClasses numWorkers params).bind (·.pureHierarchy?) with
          | none => rw [hW] at hcls; simp at hcls
          | some hWeak =>
            rw [hW] at hcls; dsimp only at hcls
            obtain ⟨sW, hsW, hpW⟩ := Option.bind_eq_some_iff.mp hW
            obtain ⟨hWinc, hWcon⟩ := (classifyCoupledProblem_sound_complete hclsCore hsW).2 hWeak hpW
            cases hWc : hWeak.consistent with
            | false =>
              simp only [hWc, Bool.not_false, ↓reduceIte, Option.some.injEq] at hcls
              subst hcls
              refine ⟨⟨fun a ha => by simp at ha, fun a b hb => by simp at hb, fun hc => by cases hc⟩,
                      fun h hh => ?_⟩
              injection hh with hEq; subst hEq
              refine ⟨fun _ hsat => ?_, fun hc => by rw [hWc] at hc; cases hc⟩
              obtain ⟨i, hm⟩ := hmodels0.mp hsat
              exact hWinc hWc ⟨i, weakenCustomData_models hm⟩
            | true =>
              simp only [hWc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcls
              cases hS : (classifyCoupledProblem (strengthenCustomData p0) namedClasses numWorkers params).bind (·.pureHierarchy?) with
              | none => rw [hS] at hcls; simp at hcls
              | some hStrong =>
                rw [hS] at hcls; dsimp only at hcls
                obtain ⟨sS, hsS, hpS⟩ := Option.bind_eq_some_iff.mp hS
                cases hMatch : (hStrong.consistent &&
                    (hWeak.unsatisfiable == hStrong.unsatisfiable) &&
                    (hWeak.subsumptions == hStrong.subsumptions)) with
                | false => rw [hMatch] at hcls; simp at hcls
                | true =>
                  rw [hMatch] at hcls; simp only [↓reduceIte, Option.some.injEq] at hcls
                  subst hcls
                  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
                  obtain ⟨⟨hSc, hUnsEq⟩, hSubEq⟩ := hMatch
                  obtain ⟨_, hWuns, hWsub⟩ := hWcon hWc
                  obtain ⟨hSsat, hSuns, hSsub⟩ := ((classifyCoupledProblem_sound_complete hclsCore hsS).2 hStrong hpS).2 hSc
                  refine ⟨⟨fun a ha => by simp at ha, fun a b hb => by simp at hb, fun hc => by cases hc⟩,
                          fun h hh => ?_⟩
                  injection hh with hEq; subst hEq
                  refine ⟨fun hf => (by rw [hWc] at hf; cases hf), fun _ => ?_⟩
                  refine ⟨?_, ?_, ?_⟩
                  · obtain ⟨i', hm'⟩ := hSsat
                    exact hmodels0.mpr ⟨strengthenInterp p0 i', strengthenCustomData_models hcust hm'⟩
                  · intro c
                    constructor
                    · intro hcMem
                      obtain ⟨hcN, hWimp⟩ := (hWuns c).mp hcMem
                      exact ⟨hcN, (hunsatEq0 c hcN).mpr fun i hm x => hWimp i (weakenCustomData_models hm) x⟩
                    · rintro ⟨hcN, hent⟩
                      have hp0 := (hunsatEq0 c hcN).mp hent
                      rw [hUnsEq]
                      exact (hSuns c).mpr ⟨hcN, fun i' hm' x =>
                        hp0 (strengthenInterp p0 i') (strengthenCustomData_models hcust hm') x⟩
                  · intro a b
                    constructor
                    · intro habMem
                      obtain ⟨haN, hbN, hWimp⟩ := (hWsub a b).mp habMem
                      exact ⟨haN, hbN, (hsubEq0 a haN b hbN).mpr fun i hm x =>
                        hWimp i (weakenCustomData_models hm) x⟩
                    · rintro ⟨haN, hbN, hent⟩
                      have hp0 := (hsubEq0 a haN b hbN).mp hent
                      rw [hSubEq]
                      exact (hSsub a b).mpr ⟨haN, hbN, fun i' hm' x =>
                        hp0 (strengthenInterp p0 i') (strengthenCustomData_models hcust hm') x⟩

theorem classifyCoupled_sound_complete {o : Ontology} {namedClasses : List IRI} {numWorkers : Nat}
    {params : CoupledParams} {useBinaryAbsorption : Bool} {useNominalAbsorption : Bool}
    {h : ClassHierarchy}
    (hcls : classifyCoupled o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption = some h) :
    (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
    (h.consistent = true →
      Satisfiable datatypeMap o ∧
      (∀ c, c ∈ h.unsatisfiable ↔
        c ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  unfold classifyCoupled at hcls
  obtain ⟨s, hs, hp⟩ := Option.bind_eq_some_iff.mp hcls
  exact (classifyCoupledOrSeed_sound hs).2 h hp

end Sabrina.OWL2.Classifiers
