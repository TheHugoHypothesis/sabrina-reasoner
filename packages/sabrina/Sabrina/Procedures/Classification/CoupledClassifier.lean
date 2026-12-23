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

def coupledBuildSigSet (namedClasses : List IRI) : Std.HashSet IRI :=
  namedClasses.foldl (fun s c => s.insert c) {}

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

/-- Saturation decides the class: it is unsatisfiable, or its node is not critical. -/
def coupledDecided (c : CoreTBox p) (res : Result) (a : IRI) : Bool :=
  match coupledClassStatusAt c res a with
  | some (_, _, clashed, crit) => clashed || !crit
  | none => false

/-- Saturation clashed the node of the class. -/
def coupledClashed (c : CoreTBox p) (res : Result) (a : IRI) : Bool :=
  match coupledClassStatusAt c res a with
  | some (_, _, clashed, _) => clashed
  | none => false

/-- Is the node of some ABox individual critical (or missing) after saturation? -/
def hasCriticalABox (c : CoreTBox p) (res : Result) (abox : ABoxSeeds) : Bool :=
  !abox.individuals.isEmpty && abox.individuals.any fun ind =>
    match c.table.lookup (.nom ind true) with
    | some j => match res.state.nodeOf[j]? with
      | some v => res.critical.getD v false
      | none => true
    | none => true

def coupledClassStatusAtBase (c : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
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

def coupledHasActiveNodeState (st : State) (crit : Array Bool) : Bool :=
  (List.range st.rep.size).any fun v =>
    !st.clashed.getD v false && !crit.getD v false

def coupledHasActiveNode (res : Result) : Bool :=
  coupledHasActiveNodeState res.state res.critical

/-- Some active node of `(st, crit)` can be the root of the unravelling (`rootOkB`). -/
def coupledHasRootNodeState (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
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
def CoupledClassCert.allSubs : CoupledClassCert → Array IRI
  | .clashedSat => #[]
  | .nonCritSat _ subs => subs
  | .critUnsat _ _ => #[]
  | .critSat _ satSubs _ _ _ _ extraSubs =>
    extraSubs.foldl (init := satSubs) fun acc e => acc.push e.1

def CoupledClassCert.isUnsat : CoupledClassCert → Bool
  | .clashedSat | .critUnsat _ _ => true
  | .nonCritSat _ _ | .critSat _ _ _ _ _ _ _ => false

/-- The label of the first witness of a satisfiable class, in the order base state, extended
    shared models, shared models, own models. -/
def firstWitnessLabels (stBase : State) (sharedModels satSharedModels : Array LocalGraph)
    (baseRefs : Array Nat) (sharedRefs satSharedRefs : Array (Nat × Nat))
    (models : Array LocalGraph) : Option (Array Nat) :=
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

/-- The referenced shared-model node does not have the concept in its label. -/
def refLacks (models : Array LocalGraph) (j : Nat) (ref : Nat × Nat) : Bool :=
  match models[ref.1]? with
  | some g => !(g.labels.getD ref.2 {}).contains j
  | none => false

/-- Check a single `CoupledClassCert` for class `a` against the certified saturation context
    `(stBase, critBase)` (for SAT models / non-critical completeness), original `res` (for
    clashed / subsumers / UNSAT refutations), pre-verified `sharedModels` / `satSharedModels`,
    and per-class SAT context `(stSat, critSat, ctxSat)`. -/
def verifyClassCert (c : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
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
    match firstWitnessLabels stBase sharedModels satSharedModels baseRefs sharedRefs satSharedRefs models with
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
          sharedRefs.any (refLacks sharedModels j) ||
          satSharedRefs.any (refLacks satSharedModels j) ||
          models.any (fun g => !(g.labels.getD 0 {}).contains j)
        | _ => true

/-- Build per-shared-model concept-ID → local-node index for O(1) class lookup.
    For hub+bit-slice models (`g.rep.size ∈ [2, 32]`, no overrides, large root hub `0`),
    collect all slice nodes `u ≥ 1` carrying each excluded-side named class so `sharedRefs`
    can bulk-refute all non-subsumers in O(1). -/
def buildSharedModelIndex (c : CoreTBox p) (sharedModels : Array LocalGraph) :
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
def coupledSearchCtxP (params : CoupledParams) (core : CoreTBox p) (ix : CoreTBox.Index) (st : State)
    (crit : Array Bool) (ctx : LocalCertCtx) (origN : Option Nat := none)
    (origOf : Option (Std.HashMap Nat Nat) := none)
    (baseSctx? : Option CoupledSearchCtx := none) : CoupledSearchCtx :=
  { buildCoupledSearchCtx core ix st crit ctx origN origOf baseSctx? with maxLocalNodes := params.maxLocalNodes }

/-- Build concept-ID → active `rootOkB` base-node index for O(1) witness harvesting from
    `(stBase, critBase)` (especially grafted ABox models where closed nominals already live). -/
def buildBaseModelIndex (c : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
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
def solveOneClassCoupled (c : CoreTBox p) (params : CoupledParams) (res : Result)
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
structure VerifiedClassOut where
  isUnsat : Bool
  isCritSat : Bool
  allSubs : Array IRI

/-- Worker wrapper: solve class `a` and immediately check its certificate via `verifyClassCert`
    so verification runs in parallel across all workers with zero main-thread re-checking. -/
def coupledSolveAndVerify (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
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
def coupledSolveAndVerifyWithFallback (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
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
structure WavePayload where
  unsat? : Option (Nat × IntRefute) := none
  subs : Array (Nat × Nat × IntRefute) := #[]
  models : Array LocalGraph := #[]

def extractWavePayload (c : CoreTBox p) (keepModels : Bool) : CoupledClassCert → WavePayload
  | .critUnsat idxA pf => { unsat? := some (idxA, pf) }
  | .critSat idxA _ _ _ _ models extraSubs =>
    let subs := extraSubs.filterMap fun (b, _, pf) =>
      (c.table.lookup (.lit b true)).map fun idxB => (idxA, idxB, pf)
    let mods := if keepModels then models.filter fun g => g.rep.size ≥ 1 && g.rep.size ≤ 64 else #[]
    { subs, models := mods }
  | _ => {}

def absorbWavePayloads (core : CoreTBox p) (sig : Std.HashSet IRI)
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
def coupledSolveAndVerifyWave (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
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

/-- Wave worker wrapper with stacked-to-base fallback. Only emits `models` into `WavePayload`
    when verified against `(stSat, critSat, ctxSat)`. -/
def coupledSolveAndVerifyWithFallbackWave (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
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

def buildCertMap (certsList : List (IRI × Option VerifiedClassOut)) :
    Std.HashMap IRI VerifiedClassOut :=
  certsList.foldl (init := {}) fun m ac =>
    match ac.2 with
    | some out => m.insert ac.1 out
    | none => m

/-- Extract a certified partial `SatSeedResult` from all classes in `certsList` that passed
    `verifyClassCert`, so callers can hand already-settled classes to `classifyTableauFallback`. -/
def coupledBuildPartialSeed (certsList : List (IRI × Option VerifiedClassOut)) :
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
def coupledFinalize (c : CoreTBox p) (stBase : State) (critBase : Array Bool) (namedClasses : List IRI)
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
def coupledSharedRaw (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx) (numWorkers : Nat)
    (params : CoupledParams) (baseSctx? : Option CoupledSearchCtx := none) :
    CoupledSearchCtx × List (Option LocalGraph) :=
  let sctxBase := coupledSearchCtxP params core ix stBase critBase ctxBase
    (some res.state.rep.size) (some res.state.nodeOf) baseSctx?
  let raw := match buildHubSliceInputs core sctxBase with
    | some (gFull, sctxSlice, sliceSeeds) =>
      let slices := mapParallel numWorkers (buildOneHubSlice core sctxSlice) sliceSeeds.toList 1
      let g := packHubSlices stBase.rep.size gFull slices
      if checkLocalModel core ix stBase critBase ctxBase g false then [some g] else []
    | none =>
      mapParallel numWorkers (fun seed =>
        match buildSharedLocalModel core sctxBase seed with
        | some g => if checkLocalModel core ix stBase critBase ctxBase g false then some g else none
        | none => none) params.sharedSeeds params.tasksPerWorker
  (sctxBase, raw)

/-- Graft an ABox local model onto `(res.state, res.critical)` and certify the whole state. -/
def coupledCertifyABoxGraft (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (g : LocalGraph) (baseCtx? : Option LocalCertCtx := none) : Option (State × Array Bool × LocalCertCtx) :=
  let (st1, crit1) := Observability.timed "coupled.graft.state"
    (fun _ => graftStateWithNodeOf res.state res.critical g)
  let ctx1 := Observability.timed "coupled.graft.build_ctx"
    (fun _ => buildLocalCertCtx core ix st1 crit1 baseCtx?)
  if Observability.timed "coupled.graft.cert_ctx"
      (fun _ => certLocalCertCtx core ix st1 crit1 ctx1) then
    some (st1, crit1, ctx1)
  else none

/-- Untrusted helper: given a class `a` that failed `solveOneClassCoupled`, identify the first
    failing premise list (`#[idxA]` or `#[idxA, idxNotB]`) to seed an alternate grafted ABox base. -/
def findAltBasePremises (c : CoreTBox p) (params : CoupledParams) (res : Result)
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
def buildAltBaseGraph (core : CoreTBox p) (res : Result) (critBase : Array Bool)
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

/-- Solve a class again if it has no certificate yet. -/
def fillMissingCert (solve : IRI → Option VerifiedClassOut) (ac : IRI × Option VerifiedClassOut) :
    IRI × Option VerifiedClassOut :=
  match ac.2 with
  | some out => (ac.1, some out)
  | none => (ac.1, solve ac.1)

/-- When an initial grafted ABox base baked an unentailed disjunction choice into a critical
    nominal, build one alternate grafted ABox base seeded with the failed classes' premises,
    certify it once, and re-solve only the failed classes against it. -/
def coupledRetryAltBases (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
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
            let updated := certsList.map (fillMissingCert vf2)
            coupledRetryAltBases core ix res critBase ctxBase sctxUnsat params sig failPrems hyp? fuel updated

/-- The base state or a shared model already settles the class, so it needs no search. -/
def isSettledClass (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result) (stBase : State)
    (critBase : Array Bool) (ckp : CKPIndex) (a : IRI) : Bool :=
  match coupledClassStatusAtBase core ix res stBase critBase a with
  | some (_, _, true, _) => true
  | some (_, _, false, false) => true
  | _ =>
    match core.table.lookup (.lit a true) with
    | some idxA => ckp.settledByShared.contains idxA
    | none => false

/-- The base state leaves the class to the search. -/
def needsSearch (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result) (stBase : State)
    (critBase : Array Bool) (a : IRI) : Bool :=
  match coupledClassStatusAtBase core ix res stBase critBase a with
  | some (_, _, clashed, crit) => !clashed && crit
  | none => true

/-- Stack `sharedModels[0]` onto the base state when enough critical classes remain
    (`searchClasses ≥ 512`) to pay for certifying the stacked state. -/
def stackSharedModel? (core : CoreTBox p) (ix : CoreTBox.Index) (stBase : State)
    (critBase : Array Bool) (ctxBase : LocalCertCtx) (sharedModels : Array LocalGraph)
    (searchClasses : Nat) : Option (State × Array Bool × LocalCertCtx) :=
  if searchClasses < 512 || stBase.rep.size * ctxBase.visByPair.size > 50_000_000 then none
  else match sharedModels[0]? with
    | some gBase =>
      if gBase.rep.size ≥ 1 && gBase.nomOverrides.isEmpty then
        let (st1, crit1) := graftStateWithNodeOf stBase critBase gBase
        some (st1, crit1, buildLocalCertCtx core ix st1 crit1 (some ctxBase))
      else none
    | none => none

/-- Run the shared-model and parallel per-class tableau search against a certified base
    saturation state `(stBase, critBase, ctxBase)`, with `sharedWithCtx = coupledSharedRaw …`.
    Uses `C-KP` full-label witness harvesting (`harvestCKP`), deterministic topological waves
    (`runCKPWaves`), `H-CACHE` certified proof reuse, and `H-MERGE` pseudo-model merging. -/
def coupledSolveWithBase (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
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
  let isFast := isSettledClass core ix res stBase critBase ckp
  let waves := partitionCKPWaves core res namedClasses isFast
  let hyp? := Hypertableau.HypFallback.init? core ix
  -- Warm the sub-graph cache in proportion to the classes the base leaves to the search.
  let searchClasses := namedClasses.countP (needsSearch core ix res stBase critBase)
  let warmNodes := min params.warmCacheNodes (8 * searchClasses)
  let stackPre? := stackSharedModel? core ix stBase critBase ctxBase sharedModels searchClasses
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
def coupledTryABoxRefute (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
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
def keepsIndividuals (core : CoreTBox p) (res : Result) (g : LocalGraph) : Bool :=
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
def coupledCritABoxSeeds (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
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
def coupledCritABoxFallback (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (params : CoupledParams) (ctx0 : LocalCertCtx) (sctx0 : CoupledSearchCtx) :
    Option (State × Array Bool × LocalCertCtx) :=
  if res.state.labels.size == res.state.rep.size &&
     res.state.labelList.size == res.state.rep.size then
    (buildCritABoxModel core sctx0 params.critABoxBudget).bind fun g =>
      Observability.timed "coupled.crit_abox.graft" (fun _ => coupledCertifyABoxGraft core ix res g (some ctx0))
        (fun r => [("ok", .bool r.isSome)])
  else none

/-- The given certificate context, or a new one for the saturation state. -/
def ctxOrBuild (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (ctx? : Option LocalCertCtx) : LocalCertCtx :=
  match ctx? with
  | some ctx => ctx
  | none => Observability.timed "coupled.crit_abox.build_ctx"
      (fun _ => buildLocalCertCtx core ix res.state res.critical) (fun _ => [])

/-- Try a fast single-individual refutation probe, then parallel critical-ABox seeds,
    then `buildCritABoxModel`, and finally the full ABox refutation sweep, reusing one `ctx0`/`sctx0`. -/
def coupledResolveCritABox (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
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
  let ctx0 := ctxOrBuild core ix res ctx0?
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
def classifyCoupledProblem (p0 : Problem) (namedClasses : List IRI) (numWorkers : Nat)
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
    let allSatDecided := namedClasses.all (coupledDecided core res)
    let hasCritABox := hasCriticalABox core res abox
    if allSatDecided then
      if !hasCritABox && certifySatClosedStrict core res.state res.critical && coupledHasActiveNode res then
        let isUnsat := coupledClashed core res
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
def par2IfSeq {α γ : Type} (seqFirst : Bool) (f : Unit → Bool) (g : Unit → α)
    (onTrue : α → γ) (onFalse : Unit → γ) : γ :=
  if seqFirst then
    if f () then onTrue (g ()) else onFalse ()
  else
    let (ok, x) := par2 f g
    if ok then onTrue x else onFalse ()

def combineCustomData (hWeak? hStrong? : Option ClassHierarchy) : Option SatSeedResult :=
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
def par2CustomData (seqFirst : Bool) (f g : Unit → Option ClassHierarchy) : Option SatSeedResult :=
  if seqFirst then
    match f () with
    | none => none
    | some hWeak =>
      if !hWeak.consistent then some { pureHierarchy? := some hWeak }
      else combineCustomData (some hWeak) (g ())
  else
    let (hWeak?, hStrong?) := par2 f g
    combineCustomData hWeak? hStrong?

def classifyCoupledProblemTraced (p0 : Problem) (namedClasses : List IRI) (numWorkers : Nat)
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
    let allSatDecided := namedClasses.all (coupledDecided core res)
    let hasCritABox := hasCriticalABox core res abox
    if Observability.emit "coupled.route" (fun _ => [("all_decided_by_saturation", .bool allSatDecided)])
        fun _ => allSatDecided then
      if !hasCritABox &&
          (Observability.timed "coupled.certify_closed" fun _ => certifySatClosedStrict core res.state res.critical) &&
          coupledHasActiveNode res then
        let isUnsat := coupledClashed core res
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

def SatSeedSpec (SatP : Prop) (UnsatP : IRI → Prop) (SubP : IRI → IRI → Prop)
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

end Sabrina.OWL2.Classifiers
