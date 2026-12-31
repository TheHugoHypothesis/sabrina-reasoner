import Sabrina.Frontend.Preprocess.PropertyModule
import Sabrina.Procedures.Classification.SaturationClassifier
import Sabrina.Frontend.Preprocess.BinaryAbsorption
import Sabrina.Frontend.Preprocess.NominalAbsorption
import Sabrina.Procedures.Classification.HierarchyBuild
import Sabrina.Procedures.Classification.KnownPossible
import Sabrina.Engines.Saturation.Realize
import Sabrina.Engines.Coupled.Search
import Sabrina.Engines.Coupled.Params
import Sabrina.Engines.Hypertableau.BaseModel
import Sabrina.Observability.Trace
import Sabrina.Observability.Memory
import Sabrina.Observability.Task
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
  | .conj a b | .disj a b => collectDataAnteDuals a ++ collectDataAnteDuals b
  | .some _ c | .min 1 _ c => collectDataAnteDuals c
  | _ => []

def coupledCoreSeeds (p : Problem) (namedClasses : List IRI) (abox : ABoxSeeds) :
    List Concept :=
  .top ::
  namedClasses.map (fun a => .lit a true) ++
  namedClasses.map (fun a => .lit a false) ++
  abox.concepts ++
  p.keys.flatMap (fun k => [k.cls, k.cls.dual]) ++
  collectUnsupDepDuals p ++
  p.tbox.flatMap (fun q =>
    collectMaxDuals q.sub ++ collectMaxDuals q.sup ++
    collectDataAnteDuals q.sub)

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
      (satModelRefs : Array (Nat × Nat))
      (sharedRefs : Array (Nat × Nat))
      (satSharedRefs : Array (Nat × Nat))
      (models : Array LocalGraph)
      (extraSubs : Array (IRI × Nat × IntRefute))

/-- Extract all certified subsumers of a class from its `CoupledClassCert`. -/
def CoupledClassCert.allSubs : CoupledClassCert → Array IRI
  | .clashedSat => #[]
  | .nonCritSat _ subs => subs
  | .critUnsat _ _ => #[]
  | .critSat _ satSubs _ _ _ _ _ extraSubs =>
    extraSubs.foldl (init := satSubs) fun acc e => acc.push e.1

def CoupledClassCert.isUnsat : CoupledClassCert → Bool
  | .clashedSat | .critUnsat _ _ => true
  | .nonCritSat _ _ | .critSat _ _ _ _ _ _ _ _ => false

/-- The label of the first witness of a satisfiable class, in the order base state,
    disjunction-resolved saturation models, extended shared models, shared models, own models. -/
def firstWitnessLabels (stBase : State) (sharedModels satSharedModels : Array LocalGraph)
    (baseRefs : Array Nat) (sharedRefs satSharedRefs : Array (Nat × Nat))
    (models : Array LocalGraph)
    (satModels : Array (State × Array Bool) := #[])
    (satModelRefs : Array (Nat × Nat) := #[]) : Option (Array Nat) :=
  match baseRefs[0]? with
  | some v => some (stBase.labelList.getD v #[])
  | none =>
    match satModelRefs[0]? with
    | some ref =>
      match satModels[ref.1]? with
      | some m => some (m.1.labelList.getD ref.2 #[])
      | none => none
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

/-- The referenced certified saturation-model node does not have the concept in its label. -/
def satModelRefLacks (satModels : Array (State × Array Bool)) (j : Nat) (ref : Nat × Nat) : Bool :=
  match satModels[ref.1]? with
  | some m => !(m.1.labels.getD ref.2 {}).contains j
  | none => false

/-- Check a single `CoupledClassCert` for class `a` against the certified saturation context
    `(stBase, critBase)` (for SAT models / non-critical completeness), original `res` (for
    clashed / subsumers / UNSAT refutations), pre-verified `satModels` / `sharedModels` /
    `satSharedModels`, and per-class SAT context `(stSat, critSat, ctxSat)`. -/
def verifyClassCert (c : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool)
    (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (sig : Std.HashSet IRI) (a : IRI) (cert : CoupledClassCert)
    (satModels : Array (State × Array Bool) := #[]) : Bool :=
  match cert with
  | .clashedSat =>
    match classStatusAt c res a with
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
  | .critSat idxA satSubs baseRefs satModelRefs sharedRefs satSharedRefs models extraSubs =>
    c.table.lookup (.lit a true) == some idxA &&
    satSubs == subsumers c res sig idxA &&
    let baseOk := baseRefs.all fun v =>
      decide (v < stBase.rep.size) && !critBase.getD v false && !stBase.clashed.getD v false &&
      rootOkB c ix stBase critBase v && (stBase.labels.getD v {}).contains idxA
    let satModRefsOk := satModelRefs.all fun ref =>
      match satModels[ref.1]? with
      | some m =>
        decide (ref.2 < m.1.rep.size) && !m.2.getD ref.2 false && !m.1.clashed.getD ref.2 false &&
        (m.1.labels.getD ref.2 {}).contains idxA
      | none => false
    let refsOk := sharedRefs.all fun ref =>
      match sharedModels[ref.1]? with
      | some g => decide (ref.2 < g.rep.size) && !g.leaning.contains ref.2 && (g.labels.getD ref.2 {}).contains idxA
      | none => false
    let satRefsOk := satSharedRefs.all fun ref =>
      match satSharedModels[ref.1]? with
      | some g => decide (ref.2 < g.rep.size) && !g.leaning.contains ref.2 && (g.labels.getD ref.2 {}).contains idxA
      | none => false
    let modsOk := models.all fun g =>
      (g.labels.getD 0 {}).contains idxA &&
      checkLocalModel c ix stSat critSat ctxSat g
    let extraOk := extraSubs.all fun e =>
      sig.contains e.1 &&
      c.table.lookup (.lit e.1 false) == some e.2.1 &&
      checkIntRefuteRoot c ix res.state #[idxA, e.2.1] e.2.2
    match firstWitnessLabels stBase sharedModels satSharedModels baseRefs sharedRefs satSharedRefs models satModels satModelRefs with
    | none => false
    | some ll0 =>
      baseOk && satModRefsOk && refsOk && satRefsOk && modsOk && extraOk &&
      let knownSet : Std.HashSet IRI :=
        extraSubs.foldl (init := satSubs.foldl (fun s b => s.insert b) {}) fun acc e => acc.insert e.1
      ll0.all fun j =>
        match c.concept j with
        | .lit b true =>
          !sig.contains b ||
          knownSet.contains b ||
          baseRefs.any (fun v => !(stBase.labels.getD v {}).contains j) ||
          satModelRefs.any (satModelRefLacks satModels j) ||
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
        if !m.contains k && !g.leaning.contains u then m := m.insert k #[u]
      -- Secondary pass (for nodes whose rep was overwritten by a nominal override):
      -- map any concept in `g.labelList[u]` not yet indexed
      if !g.nomOverrides.isEmpty then
        for u in [0:g.rep.size] do
          if g.leaning.contains u then continue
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

/-- What the search engines found out about a set of premises. -/
inductive PremiseOutcome where
  | model (g : LocalGraph)
  | refuted (pf : IntRefute)
  | unknown (tag : String)

/-- The engines that said their last word on some premises: more budget would not change it. -/
private structure Settled where
  /-- The model search ran into a clash on every branch. -/
  clashed : Bool := false
  /-- The refutation search tried all moves it has. -/
  stuck : Bool := false
  /-- The checker rejected the model of the hypertableau. -/
  rejected : Bool := false

/-- Decide `premises` by turns: in every turn each engine gets a share of about the same cost, and four times
as much in the next. The engine that suits the premises then decides them at a small multiple of what it needs
alone, whatever the others do, so neither their order nor a limit has to fit every ontology. The model search
without reuse of nodes, which seldom finds what the one with it does not, is one turn behind. The share of the
hypertableau depends on what the model search said (`Hypertableau.turnWork`). -/
private def takeTurns (c : CoreTBox p) (params : CoupledParams) (sctxSat sctxUnsat : CoupledSearchCtx)
    (cache : CoupledSubGraphCache) (hyp? : Option (Nat → Array Nat → Hypertableau.HypOutcome))
    (premises : Array Nat) : List Nat → Settled → PremiseOutcome
  | [], done => .unknown (if done.clashed then "clashed" else "incomplete")
  | turn :: rest, done =>
    if done.clashed && done.stuck && (done.rejected || hyp?.isNone) then .unknown "clashed"
    else
      let work := params.unsatBudget * 4 ^ turn
      let calls := params.satBudget * 4 ^ turn / 4
      let sat := if done.clashed then .clashed else
        searchSatCoupled c { sctxSat with
            maxLocalNodes := max (sctxSat.maxLocalNodes * 2 ^ turn) (calls / 4)
            labelsPerCall := max 1 (4 * params.unsatBudget / params.satBudget) }
          premises cache calls 0 (noReuse := if turn == 0 then some 0 else some (calls / 4))
      match sat with
      | .sat g => .model g
      | _ =>
        match (if done.stuck then .stuck else refuteCoupled c sctxUnsat premises work turn) with
        | .refuted pf => .refuted pf
        | ref =>
          let hypWork := Hypertableau.turnWork c (match sat with | .clashed => true | _ => false) work
          match (if done.rejected then .satRej else if hypWork == 0 then .unknown else match hyp? with
            | some hyp => hyp hypWork premises
            | none => .unknown) with
          | .sat g => .model g
          | .unsat pf => .refuted pf
          | hyp => takeTurns c params sctxSat sctxUnsat cache hyp? premises rest
              { clashed := match sat with | .clashed => true | _ => false
                stuck := match ref with | .stuck => true | _ => false
                rejected := match hyp with | .satRej => true | _ => false }

/-- The turns before other base models are tried. A new base model costs about as much work as the saturated state
has labels, so the turns that are cheaper than that go first, and three in any case. -/
def shortTurns (params : CoupledParams) (st : State) : List Nat :=
  let labels := st.labelList.foldl (fun n ll => n + ll.size) 0
  List.range (if params.unsatBudget * 4 ^ 3 ≥ labels then 3 else if params.unsatBudget * 4 ^ 4 ≥ labels then 4 else 5)

/-- The short turns after the first three, for `openClasses` classes: those to take now, and those to put off. A new
base model serves all open classes at once, so they pay for one together: a turn goes first while all of them
take it for less work than that (`ore_ont_9577`: each of 16 classes spent the price of a base model). -/
def sharedTurns (params : CoupledParams) (st : State) (openClasses : Nat) : List Nat × List Nat :=
  let labels := st.labelList.foldl (fun n ll => n + ll.size) 0
  ((shortTurns params st).drop 3).span fun turn => openClasses * (params.unsatBudget * 4 ^ turn) ≤ labels

/-- The turns for what no base model could settle in the short ones: three, and the one that a large state
(`ore_ont_16420`) puts off until other base models had their short turns. -/
def longTurns (params : CoupledParams) (st : State) : List Nat :=
  let labels := st.labelList.foldl (fun n ll => n + ll.size) 0
  let n := (shortTurns params st).length
  if params.unsatBudget * 4 ^ (n - 1) < labels then [n, n + 1, n + 2, n + 3] else [n, n + 1, n + 2]

/-- A model of `premises` if one is found cheaply, for searches that only save later ones. -/
private def proposeModel (c : CoreTBox p) (params : CoupledParams) (sctx : CoupledSearchCtx)
    (cache : CoupledSubGraphCache) (hyp? : Option (Nat → Array Nat → Hypertableau.HypOutcome))
    (premises : Array Nat) : Option LocalGraph :=
  match takeTurns c params sctx sctx cache hyp? premises [0, 1] { stuck := true } with
  | .model g => some g
  | _ => none

/-- Untrusted worker function: resolve one named class `a` into a certified `CoupledClassCert`.
    Harvests O(1) satisfiability and bulk non-subsumptions from `stBase`, `sharedModels` (via
    `C-KP` full-label harvesting when `ckp?` is provided), `H-CACHE` (`pc?`), and `H-MERGE`
    (`pmIdx?`), and only invokes per-class SAT/UNSAT tableau search on any leftover candidates. -/
def solveOneClassCoupled (c : CoreTBox p) (params : CoupledParams) (res : Result)
    (stBase : State) (critBase : Array Bool) (baseIdx : Std.HashMap Nat (Array Nat))
    (sharedModels : Array LocalGraph) (sharedIdx : Array (Std.HashMap Nat (Array Nat)))
    (sctxSat sctxUnsat : CoupledSearchCtx)
    (cache : CoupledSubGraphCache) (sig : Std.HashSet IRI) (turns : List Nat) (a : IRI)
    (hyp? : Option Hypertableau.HypFallback := none)
    (ckp? : Option CKPIndex := none)
    (pmIdx? : Option PseudoModelIdx := none)
    (pc? : Option ProofCache := none)
    (satSharedModels : Array LocalGraph := #[])
    (satModels : Array (State × Array Bool) := #[]) : Option CoupledClassCert := Id.run do
  match coupledClassStatusAtBase c sctxSat.ix res stBase critBase a with
  | some (_, _, true, _) =>
    return some .clashedSat
  | some (idx, _, false, false) =>
    return some (.nonCritSat idx (subsumers c res sig idx))
  | _ =>
    let some idxA := c.table.lookup (.lit a true) | return none
    let satSubs := subsumers c res sig idxA
    -- Saturation nodes that may stand for a filler, from the base and a shared model stacked on it.
    let hypSatCands : Nat → Array Nat :=
      match sharedModels[0]?, sharedIdx[0]? with
      | some g0, some sh0 =>
        if sctxSat.st.rep.size == stBase.rep.size + g0.rep.size && g0.rep.size > 0 then
          fun f => (sh0.getD f #[]).map (· + stBase.rep.size) ++ baseIdx.getD f #[]
        else fun f => baseIdx.getD f #[]
      | _, _ => fun f => baseIdx.getD f #[]
    let hyp := hyp?.map fun hf (work : Nat) (premises : Array Nat) =>
      hf.trySatOrRefuteDetailed c sctxSat.ix sctxSat.st sctxSat.crit sctxSat.ctx res.state premises work (some hypSatCands)
    let decide := fun premises => takeTurns c params sctxSat sctxUnsat cache hyp premises turns {}
    let propose := proposeModel c params sctxSat cache hyp
    -- Phase 1a: Harvest active `rootOkB` witnesses from `(stBase, critBase)` in O(1).
    let baseRefs : Array Nat := match ckp? with
      | some ckp => ckp.baseWits.getD idxA #[]
      | none => baseIdx.getD idxA #[]
    -- Phase 1b: Check `satModels`, `sharedModels` and `satSharedModels` in O(k) (full `C-KP` witnesses when `ckp?` is available).
    let mut satModelRefs : Array (Nat × Nat) := #[]
    let mut sharedRefs : Array (Nat × Nat) := #[]
    let mut satSharedRefs : Array (Nat × Nat) := #[]
    match ckp? with
    | some ckp =>
      for (mi, v) in ckp.satModelWits.getD idxA #[] do
        if let some (stM, critM) := satModels[mi]? then
          if v < stM.rep.size && !critM.getD v false && !stM.clashed.getD v false &&
             (stM.labels.getD v {}).contains idxA then
            satModelRefs := satModelRefs.push (mi, v)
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
      match satModelRefs[0]? with
      | some (mi, v) =>
        pure (match satModels[mi]? with | some m => m.1.labelList.getD v #[] | none => #[])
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
            match decide #[idxA] with
            | .model g =>
              models := models.push g
              pure (g.labelList.getD 0 #[])
            | .refuted pf => return some (.critUnsat idxA pf)
            | .unknown tag =>
              return Observability.emit "coupled.class_failed" (fun _ => [("phase", .str "sat"), ("a", .str a), ("sat_res", .str tag)]) fun _ => none
    -- Harvest leftover candidates from `ll0` that are NOT already refuted by `baseRefs`/`sharedRefs`/`satSharedRefs`!
    let mut knownSet : Std.HashSet IRI := satSubs.foldl (fun s b => s.insert b) {}
    let mut remaining : Array (IRI × Nat) := #[]
    let mut seenRem : Std.HashSet IRI := {}
    for j in ll0 do
      if let .lit b true := c.table.nodes.getD j .top then
        if sig.contains b && !knownSet.contains b && !seenRem.contains b then
          seenRem := seenRem.insert b
          let refutedByBase := baseRefs.any fun v => !(stBase.labels.getD v {}).contains j
          let refutedBySatMod := satModelRefs.any (satModelRefLacks satModels j)
          let refutedByShared := sharedRefs.any fun (mi, u) =>
            !(sharedModels[mi]!.labels.getD u {}).contains j
          let refutedBySatShared := satSharedRefs.any fun (mi, u) =>
            !(satSharedModels[mi]!.labels.getD u {}).contains j
          if !refutedByBase && !refutedBySatMod && !refutedByShared && !refutedBySatShared then
            remaining := remaining.push (b, j)
    -- H-MERGE clean root isolation FIRST (only if batch `satSharedModels` didn't already run):
    -- a 1-node local root seeded with `idxA` alone + `vA`'s active `.satNode` outgoing edges has
    -- ZERO incoming edges, stripping spurious inverse/chain pollution picked up in `sharedModels`.
    if models.isEmpty && satSharedModels.isEmpty && !remaining.isEmpty then
      if let some pmIdx := pmIdx? then
        if let some gClean := tryPseudoMerge c sctxSat pmIdx idxA #[] then
          if remaining.any (fun bj => !(gClean.labels.getD 0 {}).contains bj.2) then
            models := models.push gClean
    -- If `ll0` came from `baseRefs`/`sharedRefs` and left open candidates on a large `unsupTBox` ontology,
    -- one fresh model of `A` usually refutes all remaining candidates at once.
    -- It goes before the wave models: those are larger, and each is checked here and in `verifyClassCert`.
    if models.isEmpty && !remaining.isEmpty && sctxSat.ctx.unsupTBox.size > 32 then
      if let some g := propose #[idxA] then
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
          if let some g := propose (#[idxA] ++ negs) then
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
      match decide #[idxA, idxNotB] with
      | .model g => models := models.push g
      | .refuted pf =>
        extraSubs := extraSubs.push (b, idxNotB, pf)
        localSubs := localSubs.push (idxB, idxNotB, pf)
        knownSet := knownSet.insert b
      | .unknown tag =>
        return Observability.emit "coupled.class_failed" (fun _ => [("phase", .str "pair"), ("a", .str a), ("b", .str b), ("sat_res", .str tag)]) fun _ => none
    return some (.critSat idxA satSubs baseRefs satModelRefs sharedRefs satSharedRefs models extraSubs)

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
    (a : IRI) (satModels : Array (State × Array Bool) := #[]) : Option VerifiedClassOut :=
  match solveFn a with
  | some cert =>
    if verifyClassCert core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig a cert satModels then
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
    (a : IRI) (satModels : Array (State × Array Bool) := #[]) : Option VerifiedClassOut :=
  match coupledSolveAndVerify core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig solveSat a satModels with
  | some out => some out
  | none => coupledSolveAndVerify core ix res stBase critBase sharedModels #[] stBase critBase ctxBase sig solveBase a satModels

/-- Certified payload extracted from a verified `CoupledClassCert` to enrich `ProofCache`
    (`H-CACHE` + cross-wave `C-KP`) between deterministic waves. -/
structure WavePayload where
  unsat? : Option (Nat × IntRefute) := none
  subs : Array (Nat × Nat × IntRefute) := #[]
  models : Array LocalGraph := #[]

def extractWavePayload (c : CoreTBox p) (keepModels : Bool) : CoupledClassCert → WavePayload
  | .critUnsat idxA pf => { unsat? := some (idxA, pf) }
  | .critSat idxA _ _ _ _ _ models extraSubs =>
    let subs := extraSubs.filterMap fun (b, _, pf) =>
      (c.table.lookup (.lit b true)).map fun idxB => (idxA, idxB, pf)
    let mods := if keepModels then models.filter fun g => g.rep.size ≥ 1 && g.rep.size ≤ 64 else #[]
    { subs, models := mods }
  | _ => {}

/-- Keep the proofs of a wave for later ones, and unless memory is tight its models. -/
def absorbWavePayloads (core : CoreTBox p) (sig : Std.HashSet IRI)
    (pc : ProofCache) (results : List (IRI × (Option VerifiedClassOut × WavePayload))) : ProofCache := Id.run do
  let mut unsats : Array (Nat × IntRefute) := #[]
  let mut subs : Array (Nat × Nat × IntRefute) := #[]
  let mut mods : Array LocalGraph := #[]
  for (_, (_, pay)) in results do
    if let some u := pay.unsat? then unsats := unsats.push u
    for s in pay.subs do subs := subs.push s
    if !Observability.memoryTight results.length then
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
    (keepModels : Bool) (a : IRI) (satModels : Array (State × Array Bool) := #[]) :
    Option VerifiedClassOut × WavePayload :=
  match solveFn a with
  | some cert =>
    if verifyClassCert core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig a cert satModels then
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
    (a : IRI) (satModels : Array (State × Array Bool) := #[]) :
    Option VerifiedClassOut × WavePayload :=
  match coupledSolveAndVerifyWave core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig solveSat true a satModels with
  | (some out, pay) => (some out, pay)
  | (none, _) =>
    coupledSolveAndVerifyWave core ix res stBase critBase sharedModels #[] stBase critBase ctxBase sig solveBase false a satModels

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

/-- `coupledFinalize`. Taking the `tables` of a large search apart can take a second: a complete answer does not wait
for it. -/
def finishClasses {γ : Type} (c : CoreTBox p) (stBase : State) (critBase : Array Bool) (namedClasses : List IRI)
    (numWorkers : Nat) (certsList : List (IRI × Option VerifiedClassOut)) (tables : γ) : Option SatSeedResult :=
  let answer := coupledFinalize c stBase critBase namedClasses certsList numWorkers
  Observability.leaveAllocated (answer.bind (·.pureHierarchy?)).isSome (tables, certsList) answer

theorem finishClasses_eq {γ : Type} (c : CoreTBox p) (stBase : State) (critBase : Array Bool) (namedClasses : List IRI)
    (numWorkers : Nat) (certsList : List (IRI × Option VerifiedClassOut)) (tables : γ) :
    finishClasses c stBase critBase namedClasses numWorkers certsList tables =
      coupledFinalize c stBase critBase namedClasses certsList numWorkers := rfl

/-- Build & check 2 complementary shared multi-root completion graphs in parallel. Two
    complementary disjunct seeds already refute all disjuncts of any union. Needs no
    certification of `ctxBase` to run, so callers may overlap it with that certification. -/
def coupledSharedRaw (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx) (numWorkers : Nat)
    (params : CoupledParams) (baseSctx? : Option CoupledSearchCtx := none)
    (skipShared : Bool := false) :
    CoupledSearchCtx × List (Option LocalGraph) :=
  let sctxBase := coupledSearchCtxP params core ix stBase critBase ctxBase
    (some res.state.rep.size) (some res.state.nodeOf) baseSctx?
  if skipShared then (sctxBase, []) else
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
              if (proveUnsatCoupled c sctxUnsat #[idxA, idxNotB] (params.unsatBudget * 4)).isNone then
                failNegs := failNegs.push idxNotB
  return if failNegs.isEmpty then #[idxA] else #[idxA] ++ failNegs

/-- The open classes that no other open class implies: a node of `HumanCorpse` is one of `Corpse` too. Of equivalent
classes, the first. -/
def mostSpecificOpen (core : CoreTBox p) (res : Result) (sig : Std.HashSet IRI)
    (certsList : List (IRI × Option VerifiedClassOut)) : Array (IRI × Nat) := Id.run do
  let mut found : Array (IRI × Nat × Std.HashSet IRI) := #[]
  for ac in certsList do
    if ac.2.isNone then
      if let some idxA := core.table.lookup (.lit ac.1 true) then
        let above : Std.HashSet IRI := (subsumers core res sig idxA).foldl (fun s b => s.insert b) {}
        if !found.any (·.2.2.contains ac.1) then
          found := (found.filter fun x => !above.contains x.1).push (ac.1, idxA, above)
  return found.map fun x => (x.1, x.2.1)

/-- The first model that `build` finds with all of `extra`, half of it, a quarter, …, nothing. -/
def buildWithMost (build : Array (Array Nat) → Option LocalGraph) : Nat → Array (Array Nat) → Option LocalGraph
  | 0, _ => none
  | fuel + 1, extra =>
    match build extra with
    | some g => some g
    | none => if extra.isEmpty then none else buildWithMost build fuel (extra.take (extra.size / 2))

/-- Untrusted helper: build an alternate critical-ABox model for `a0` and the other open classes, or as many of them
    as go together. They may at most double the model, which has all individuals; a few always fit. -/
def buildAltBaseGraph (core : CoreTBox p) (res : Result) (critBase : Array Bool)
    (sctxUnsat : CoupledSearchCtx) (params : CoupledParams) (sig : Std.HashSet IRI)
    (a0 : IRI) (prems : Array Nat) (certsList : List (IRI × Option VerifiedClassOut)) :
    Option LocalGraph :=
  let critical := (Array.range res.state.rep.size).filter fun r => critBase.getD r false
  let seedRoots := critical.filter fun r => !res.critical.getD r false
  let individuals := critical.countP fun r => match core.table.nodes.getD (res.state.rep.getD r 0) .top with
    | .atom (.nom _ true) => true
    | _ => false
  let graftLvls := if sctxUnsat.hasNomInDisj then 2 else 1
  let extraRoots := (((mostSpecificOpen core res sig certsList).filter (·.1 != a0)).take (individuals + 8)).map (#[·.2])
  let bud := min params.critABoxBudget 60000
  match buildWithMost (fun extra => buildCritABoxModel core sctxUnsat bud graftLvls prems seedRoots extra)
      (extraRoots.size + 1) extraRoots with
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

/-- Untrusted: settle class `a` with base models of its own, which `whole` finds. The class gets an element outside all
classes that it is not known to be in. Where there is none, `whole` decides them one by one, and if `a` is in none of
them but always in some, there is an element for each. The first question, for any model of `a`, goes to `first`. -/
def ownBaseCert (core : CoreTBox p) (res : Result) (sig : Std.HashSet IRI)
    (first whole : Array Nat → Array (Array Nat) → Hypertableau.WholeOutcome) (a : IRI) :
    Option (LocalGraph × CoupledClassCert) := Id.run do
  let some idxA := core.table.lookup (.lit a true) | return none
  let (g0, nodes0) ← match first #[idxA] #[] with
    | .model g nodes => pure (g, nodes)
    | .refuted pf => match whole #[] #[] with
      | .model g _ => return some (g, .critUnsat idxA pf)
      | _ => return none
    | .unknown => return none
  let satSubs := subsumers core res sig idxA
  let mut known : Std.HashSet IRI := satSubs.foldl (·.insert ·) {}
  let mut (g, nodes) := (g0, nodes0)
  let mut outside : Array Nat := #[idxA]
  let mut extra : Array (IRI × Nat × IntRefute) := #[]
  -- Every round proves a class above `a`, finds an element outside one more class, or is the last.
  for _ in [0:2 * sig.size + 1] do
    let mut possible : Array (IRI × Nat) := #[]
    for j in g.labelList.getD nodes[0]! #[] do
      if let .lit b true := core.table.nodes.getD j .top then
        if sig.contains b && !known.contains b && nodes.all fun u => (g.labels.getD u {}).contains j then
          let some notB := core.table.lookup (.lit b false) | return none
          possible := possible.push (b, notB)
    if possible.isEmpty then
      return some (g, .critSat idxA satSubs (nodes.map (res.state.rep.size + ·)) #[] #[] #[] #[] extra)
    if nodes.size > 1 then return none
    let all := outside ++ possible.map (·.2)
    let together := whole all #[]
    if let .model g' nodes' := together then
      outside := all
      (g, nodes) := (g', nodes')
      continue
    let mut proved := false
    for (b, notB) in possible do
      match if all.size == 2 then together else whole #[idxA, notB] #[] with
      | .refuted pf =>
        extra := extra.push (b, notB, pf)
        known := known.insert b
        proved := true
      | .model .. => pure ()
      | .unknown => return none
    if !proved then
      let .model g' nodes' := whole outside (possible.map fun b => #[idxA, b.2]) | return none
      (g, nodes) := (g', nodes')
  return none

/-- Check the certificate of class `a` on the base model `g`, which is certified first. -/
def verifyOnOwnBase (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result) (ctxBase : LocalCertCtx)
    (sig : Std.HashSet IRI) (a : IRI) : Option (LocalGraph × CoupledClassCert) → Option VerifiedClassOut
  | none => none
  | some (g, cert) =>
    match coupledCertifyABoxGraft core ix res g (some ctxBase) with
    | none => none
    | some (st2, crit2, ctx2) =>
      coupledSolveAndVerify core ix res st2 crit2 #[] #[] st2 crit2 ctx2 sig (fun _ => some cert) a

/-- The individuals that a base model of the critical ABox replaced, as concepts. -/
def replacedIndividuals (core : CoreTBox p) (res : Result) (critBase : Array Bool) : Array Nat :=
  (Array.range res.state.rep.size).filterMap fun r =>
    let j := res.state.rep.getD r 0
    match critBase.getD r false, core.table.nodes.getD j .top with
    | true, .atom (.nom _ true) => some j
    | _, _ => none

/-- Settle class `a` with base models of its own (`ownBaseCert`). A model of `a` alone gets no more work than a turn
before `turn`: the hypertableau needs little for it (`ore_ont_9540`) or does not suit the ontology (`ore_ont_934`).
If it finds one, the other questions, which are harder, get as much as a turn after it. -/
def settleOnOwnBase (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result) (ctxBase : LocalCertCtx)
    (sctxUnsat : CoupledSearchCtx) (sig : Std.HashSet IRI) (hyp? : Option Hypertableau.HypFallback)
    (params : CoupledParams) (individuals : Array Nat) (turn : Nat) (a : IRI) : Option VerifiedClassOut :=
  match hyp? with
  | some hyp =>
    if res.state.labelList.size != res.state.rep.size then none
    else
      let whole := fun turn prems others => hyp.decideWhole core res.state res.critical sctxUnsat.ctx individuals
        (params.unsatBudget * 4 ^ turn) prems others (core.table.nodes.size + 1)
      verifyOnOwnBase core ix res ctxBase sig a (ownBaseCert core res sig (whole (turn - 1)) (whole (turn + 1)) a)
  | none => none

/-- What `first` found out about a class, or else a base model of its own, or else `rest`. -/
def withOwnBase (first : Option VerifiedClassOut × WavePayload) (own : Unit → Option VerifiedClassOut)
    (rest : Unit → Option VerifiedClassOut × WavePayload) : Option VerifiedClassOut × WavePayload :=
  match first with
  | (some out, pay) => (some out, pay)
  | (none, _) => match own () with
    | some out => (some out, {})
    | none => rest ()

/-- When an initial grafted ABox base baked an unentailed disjunction choice into a critical
    nominal, build one alternate grafted ABox base seeded with the failed classes' premises,
    certify it once, and re-solve only the failed classes against it. A class gets one base; then
    the next one has its turn (`ore_ont_9540`), and `tried` lists those that had it. -/
def coupledRetryAltBases (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (critBase : Array Bool) (ctxBase : LocalCertCtx) (sctxUnsat : CoupledSearchCtx)
    (params : CoupledParams) (sig : Std.HashSet IRI) (failPrems : IRI → Array Nat)
    (hyp? : Option Hypertableau.HypFallback) (numWorkers : Nat) (turns : List Nat) (tried : List IRI) :
    Nat → List (IRI × Option VerifiedClassOut) → List (IRI × Option VerifiedClassOut)
  | 0, certsList => certsList
  | fuel + 1, certsList =>
    if res.state.labelList.size != res.state.rep.size then certsList
    else match certsList.find? (fun ac => ac.2.isNone && !tried.contains ac.1) with
    | none => certsList
    | some (a0, _) =>
      let prems := failPrems a0
      if prems.isEmpty then certsList
      else
        match buildAltBaseGraph core res critBase sctxUnsat params sig a0 prems certsList with
        | none =>
          coupledRetryAltBases core ix res critBase ctxBase sctxUnsat params sig failPrems hyp? numWorkers turns (a0 :: tried) fuel certsList
        | some g2 =>
          match Observability.timed "coupled.alt_base.graft"
              (fun _ => coupledCertifyABoxGraft core ix res g2 (some ctxBase))
              (fun r => [("ok", .bool r.isSome)]) with
          | none =>
            coupledRetryAltBases core ix res critBase ctxBase sctxUnsat params sig failPrems hyp? numWorkers turns (a0 :: tried) fuel certsList
          | some (st2, crit2, ctx2) =>
            let sctx2 := coupledSearchCtxP params core ix st2 crit2 ctx2
              (some res.state.rep.size) (some res.state.nodeOf)
            let baseIdx2 := buildBaseModelIndex core ix res st2 crit2
            let vf2 := coupledSolveAndVerify core ix res st2 crit2 #[] #[] st2 crit2 ctx2 sig
              (fun x => solveOneClassCoupled core params res st2 crit2 baseIdx2 #[] #[] sctx2 sctxUnsat {} sig turns x hyp?)
            let updated := mapParallel numWorkers (fillMissingCert vf2) certsList params.tasksPerWorker
            coupledRetryAltBases core ix res critBase ctxBase sctxUnsat params sig failPrems hyp? numWorkers turns (a0 :: tried) fuel updated

/-- The premises (`failPrems`) of the first open classes, found in parallel: every other base model needs those of
one class, and they take seconds. A table and not a function, which would find them again on every call. -/
def prepareFailPrems (failPrems : IRI → Array Nat) (numWorkers : Nat)
    (certsList : List (IRI × Option VerifiedClassOut)) : Std.HashMap IRI (Array Nat) :=
  let first := (certsList.filterMap fun ac => if ac.2.isNone then some ac.1 else none).take 8
  .ofList (mapParallel numWorkers (fun a => (a, failPrems a)) first 1)

/-- Go on with the classes that the first three turns left open: the short turns that cost them less than a new base
model, other base models with short turns, then the turns left and long ones on the first base (`solve`), then other
base models with long turns. -/
def coupledTakeBaseTurns (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (critBase : Array Bool) (ctxBase : LocalCertCtx) (sctxUnsat : CoupledSearchCtx) (numWorkers : Nat)
    (params : CoupledParams) (sig : Std.HashSet IRI) (failPrems : IRI → Array Nat)
    (hyp? : Option Hypertableau.HypFallback) (solve : List Nat → IRI → Option VerifiedClassOut)
    (certsList : List (IRI × Option VerifiedClassOut)) : List (IRI × Option VerifiedClassOut) :=
  let (now, later) := sharedTurns params res.state (certsList.countP (·.2.isNone))
  let certsList := if now.isEmpty then certsList else
    mapParallel numWorkers (fillMissingCert (solve now)) certsList params.tasksPerWorker
  let prepared := prepareFailPrems failPrems numWorkers certsList
  let otherBases := fun turns => coupledRetryAltBases core ix res critBase ctxBase sctxUnsat params sig
    (fun a => match prepared[a]? with | some prems => prems | none => failPrems a)
    hyp? numWorkers turns [] 3
  otherBases (longTurns params res.state)
    (mapParallel numWorkers (fillMissingCert (solve (later ++ longTurns params res.state))) (otherBases (shortTurns params res.state) certsList)
      params.tasksPerWorker)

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
    (`searchClasses ≥ 512`) to pay for certifying the stacked state, and memory is not tight. -/
def stackSharedModel? (core : CoreTBox p) (ix : CoreTBox.Index) (stBase : State)
    (critBase : Array Bool) (ctxBase : LocalCertCtx) (sharedModels : Array LocalGraph)
    (searchClasses : Nat) : Option (State × Array Bool × LocalCertCtx) :=
  if searchClasses < 512 || stBase.rep.size * ctxBase.visByPair.size > 50_000_000 ||
      Observability.memoryTight searchClasses then none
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
    (sctxUnsat : CoupledSearchCtx)
    (satModels : Array (State × Array Bool) := #[]) :
    Option SatSeedResult :=
  let sctxBase := sharedWithCtx.1
  let sharedRaw := sharedWithCtx.2
  let sharedModels : Array LocalGraph :=
    (sharedRaw.filterMap id).toArray
  let baseIdx := buildBaseModelIndex core ix res stBase critBase
  let sharedIdx := buildSharedModelIndex core sharedModels
  let ckp := Observability.timed "coupled.per_class.ckp"
    (fun _ => harvestCKP core ix res stBase critBase sharedModels sig #[] satModels)
    (fun k => [("settled", .nat k.settledByShared.size), ("sat_mod_wits", .nat k.satModelWits.size),
               ("shared_wits", .nat k.sharedWits.size),
               ("open_poss", .nat k.totalOpenPoss), ("max_poss", .nat k.maxOpenPoss)])
  let isFast := isSettledClass core ix res stBase critBase ckp
  let waves := partitionCKPWaves core res namedClasses isFast
  let hyp? := some (Hypertableau.HypFallback.init core ix)
  -- Warm the sub-graph cache in proportion to the classes not already settled by base/satModels.
  let searchClasses := namedClasses.countP fun a => !isFast a
  let warmNodes := min params.warmCacheNodes (8 * searchClasses)
  let stackPre? := stackSharedModel? core ix stBase critBase ctxBase sharedModels searchClasses
  let short := shortTurns params res.state
  let allTurns := short ++ longTurns params res.state
  let tables := (core, res, stBase, ctxBase, sctxUnsat, sharedWithCtx, baseIdx, sharedIdx, ckp, hyp?, stackPre?, satModels)
  let baseRun : Unit → Option SatSeedResult := fun _ =>
    let cache := Observability.timed "coupled.per_class.warm"
      (fun _ => warmCoupledCache core sctxBase warmNodes
        (fun v => ckp.sharedWits.contains (stBase.rep.getD v 0) || ckp.satModelWits.contains (stBase.rep.getD v 0))
        (fun f xs => mapParallel numWorkers f xs 1))
      (fun c => [("warm_nodes", .nat warmNodes), ("cached", .nat c.byNode.size)])
    let pmIdxBase := buildPseudoModelIdx core sctxBase
    let solve := fun turns pc x => solveOneClassCoupled core params res stBase critBase baseIdx sharedModels sharedIdx
      sctxBase sctxUnsat cache sig turns x hyp? (some ckp) (some pmIdxBase) (some pc) #[] satModels
    let wave := fun turns pc a => coupledSolveAndVerifyWave core ix res stBase critBase sharedModels #[] stBase critBase
      ctxBase sig (solve turns pc) true a satModels
    let individuals := replacedIndividuals core res critBase
    let own := settleOnOwnBase core ix res ctxBase sctxUnsat sig hyp? params individuals
    let outMap := Observability.timed "coupled.per_class.par" (fun _ =>
        runCKPWaves numWorkers params.tasksPerWorker
          (fun pc a => match ctxOrig? with
            | some _ => wave allTurns pc a
            | none => withOwnBase (wave (short.take 2) pc a) (fun _ => own 2 a) fun _ => wave ((short.take 3).drop 2) pc a)
          (absorbWavePayloads core sig) waves {} {})
        (fun m => [("classes", .nat namedClasses.length), ("settled", .nat m.size), ("waves", .nat waves.length)])
    let certsList0 : List (IRI × Option VerifiedClassOut) :=
      namedClasses.map fun a => (a, outMap[a]?)
    let certsList := match ctxOrig? with
      | some _ => certsList0
      | none =>
        coupledTakeBaseTurns core ix res critBase ctxBase sctxUnsat numWorkers params sig
          (findAltBasePremises core params res stBase critBase baseIdx sharedModels sharedIdx sctxBase sctxUnsat sig)
          hyp? (fun turns a => (own (turns.headD 0) a).or (coupledSolveAndVerify core ix res stBase critBase
            sharedModels #[] stBase critBase ctxBase sig (solve turns {}) a satModels)) certsList0
    finishClasses core stBase critBase namedClasses numWorkers certsList (tables, cache, pmIdxBase)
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
            (fun v => ckp.sharedWits.contains (stSat.rep.getD v 0) || ckp.satModelWits.contains (stSat.rep.getD v 0))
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
              (fun _ => harvestCKP core ix res stBase critBase sharedModels sig satSharedModels satModels)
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
              (fun x => solveOneClassCoupled core params res stBase critBase baseIdx sharedModels sharedIdx sctxSat sctxUnsat cache sig allTurns x hyp? (some ckpSat) (some pmIdxSat) (some pc) satSharedModels satModels)
              (fun x => solveOneClassCoupled core params res stBase critBase baseIdx sharedModels sharedIdx sctxBase sctxUnsat {} sig allTurns x hyp? (some ckp) (some pmIdxBase) (some pc) #[] satModels) a satModels)
            (absorbWavePayloads core sig) wavesSat {} {})
          (fun m => [("classes", .nat namedClasses.length), ("settled", .nat m.size), ("waves", .nat wavesSat.length)])
        (namedClasses.map fun a => (a, outMap[a]?) : List (IRI × Option VerifiedClassOut))
    if okSat then
      Observability.timed "coupled.per_class.finalize"
        (fun _ => finishClasses core stBase critBase namedClasses numWorkers certsList (tables, stSat, ctxSat))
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

/-- Critical-ABox base from parallel shared local models of all critical nodes, and whether one was given up at
    `maxWork?`.

    Seeds only differ in how they resolve disjunctions. So the first one goes alone: if its choices broke an
    individual, the other seeds are tried. If it was built in full but is not a base, the reason is not a choice
    and the others would fail too, and if it was given up, they would cost as much. -/
def coupledCritABoxSeeds (maxWork? : Option Nat) (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (numWorkers : Nat) (params : CoupledParams) (ctx0 : LocalCertCtx) (sctx0 : CoupledSearchCtx) :
    Option (State × Array Bool × LocalCertCtx) × Bool :=
  if res.state.labels.size == res.state.rep.size &&
     res.state.labelList.size == res.state.rep.size then
    let attempts := Observability.timed "coupled.crit_abox.seeds" (fun _ =>
      match mapParallel 1 (fun seed => trySharedLocalModel core sctx0 seed true maxWork?)
          (params.critABoxSeeds.take 1) params.tasksPerWorker with
      | [.failed] => mapParallel numWorkers (fun seed => trySharedLocalModel core sctx0 seed true maxWork?)
          (params.critABoxSeeds.drop 1) params.tasksPerWorker
      | first => first)
      (fun as => [("tried", .nat as.length), ("built", .nat (as.countP (·.model?.isSome)))])
    (attempts.findSome? fun a => a.model?.bind fun g =>
      if keepsIndividuals core res g then coupledCertifyABoxGraft core ix res g (some ctx0) else none,
     attempts.any fun a => match a with | .outOfWork => true | _ => false)
  else (none, false)

/-- Critical-ABox base from the model `g` that the tableau found (`buildCritABoxModel`). -/
def coupledCritABoxGraft (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result) (ctx0 : LocalCertCtx)
    (g : LocalGraph) : Option (State × Array Bool × LocalCertCtx) :=
  if res.state.labels.size == res.state.rep.size &&
     res.state.labelList.size == res.state.rep.size then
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

/-- A model of the critical ABox. No order of the seeds and the search suits every ontology: the seeds may need far less
    than one turn of the search (`ore_ont_6132`), or fail after more than all of it (`ore_ont_9654`). So the search runs
    beside them, and counts if they find nothing for as much work as the saturation left labels. Its model is checked
    only then: the check starts tasks, which `withTask` forbids. -/
def coupledCritABoxBase (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (numWorkers : Nat) (params : CoupledParams) (ctx0 : LocalCertCtx) (sctx0 : CoupledSearchCtx) :
    Option (State × Array Bool × LocalCertCtx) :=
  let labels := res.state.labelList.foldl (fun n ll => n + ll.size) 0
  Observability.withTask (fun _ => buildCritABoxModel core sctx0 params.critABoxBudget) fun search =>
    let (base?, givenUp) := coupledCritABoxSeeds (some labels) core ix res numWorkers params ctx0 sctx0
    base?.orElse fun _ => (search.get.bind (coupledCritABoxGraft core ix res ctx0)).orElse fun _ =>
      if givenUp then (coupledCritABoxSeeds none core ix res numWorkers params ctx0 sctx0).1 else none

/-- Try a fast single-individual refutation probe, then a model of the critical ABox, and finally the full ABox
    refutation sweep, reusing one `ctx0`/`sctx0`. -/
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
        pairs := []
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
  -- The probe may do as much work as the saturation left labels: little next to the saturation itself, and
  -- without it an inconsistent ontology with many individuals goes to the model search (`ore_ont_1123`).
  let probe := Observability.timed "coupled.crit_abox.refute_probe" (fun _ =>
    let labels := res.state.labelList.foldl (fun n ll => n + ll.size) 0
    coupledTryABoxRefute core ix res abox
      { params with aboxRefuteTries := min 1 params.aboxRefuteTries,
                    aboxRefuteBudget := max (params.aboxRefuteBudget / 2) labels } sctx0 true)
    (fun r => [("refuted", .bool r.isSome)])
  match probe.bind (fun (iri, jInd, pf) => mkInconsistent iri jInd pf) with
  | some h => some h
  | none =>
    match coupledCritABoxBase core ix res numWorkers params ctx0 sctx0 with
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

/-- When `seqFirst` is true, evaluate `f ()` before `g ()` (skipping `g ()` when `f () = false`);
    otherwise run `f` and `g` in parallel via `par2`. Semantically identical to `par2 f g`. -/
def par2IfSeq {α γ : Type} (seqFirst : Bool) (f : Unit → Bool) (g : Unit → α)
    (onTrue : α → γ) (onFalse : Unit → γ) : γ :=
  if seqFirst then
    if f () then onTrue (g ()) else onFalse ()
  else
    let (ok, x) := par2 f g
    if ok then onTrue x else onFalse ()

/-- `rest ()` if `check ()` holds, nothing otherwise. When `large`, both run at the same time: the check hardly ever
    fails, and the answer waits for it. -/
def overlapCheck {γ : Type} (large : Bool) (check : Unit → Bool) (rest : Unit → Option γ) : Option γ :=
  if large then
    let (ok, answer) := par2 check rest
    if ok then answer else none
  else if check () then rest () else none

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

/-- What the readings of datatypes outside OWL 2 say together. A class is unsatisfiable, or below another one, if the
weaker problem has it so or if it is `known` of the ontology as it stands, where a datatype is at least equal to itself.
It is not if one of the stronger problems does not have it so. Nothing if that leaves something open. -/
def poolReadings (namedClasses : List IRI) (weak : ClassHierarchy) (known : SatSeedResult) :
    List ClassHierarchy → Option ClassHierarchy
  | [] => none
  | strong :: others =>
    let clashed : Std.HashSet IRI := .ofList (weak.unsatisfiable ++ known.clashed.toList)
    let below : Std.HashSet (IRI × IRI) := .ofList weak.subsumptions
    let others := others.map fun h => (Std.HashSet.ofList h.unsatisfiable, Std.HashSet.ofList h.subsumptions)
    let unsatisfiable := strong.unsatisfiable.filter fun a => others.all (·.1.contains a)
    let pairs := strong.subsumptions.filter fun ab => others.all (·.2.contains ab)
    if unsatisfiable.all clashed.contains && pairs.all (fun ab =>
        clashed.contains ab.1 || below.contains ab || (known.knownSups.getD ab.1 #[]).contains ab.2) then
      some { consistent := true, classes := namedClasses, unsatisfiable, pairs }
    else none

/-- A stronger problem without a model says nothing. -/
def addReading (strongs : List ClassHierarchy) : Option ClassHierarchy → List ClassHierarchy
  | some h => if h.consistent then h :: strongs else strongs
  | none => strongs

/-- `poolReadings`, with one more of the readings `hs` as long as something is open. -/
def settleReadings (namedClasses : List IRI) (weak : ClassHierarchy) (known : SatSeedResult) :
    List (Unit → Option ClassHierarchy) → List ClassHierarchy → Option ClassHierarchy
  | [], strongs => poolReadings namedClasses weak known strongs
  | h :: hs, strongs =>
    match poolReadings namedClasses weak known strongs with
    | some r => some r
    | none => settleReadings namedClasses weak known hs (addReading strongs (h ()))

/-- Combine the weaker problem `f` with the stronger one `g`. If they differ, take what is `known` and the others, `hs`,
    into account.
    For large ontologies with custom datatypes, `f` runs before `g`, so an inconsistent ontology
    skips the second saturation and avoids doubling peak memory. -/
def par2CustomData (seqFirst : Bool) (namedClasses : List IRI) (f g : Unit → Option ClassHierarchy)
    (hs : List (Unit → Option ClassHierarchy)) (known : Unit → Option SatSeedResult) : Option SatSeedResult :=
  let settle := fun (hWeak? hStrong? : Option ClassHierarchy) =>
    match combineCustomData hWeak? hStrong? with
    | some r => some r
    | none => hWeak?.bind fun weak =>
      (settleReadings namedClasses weak ((known ()).getD {}) hs (addReading [] hStrong?)).map fun h =>
        { pureHierarchy? := some h }
  if seqFirst then
    match f () with
    | none => none
    | some hWeak =>
      if !hWeak.consistent then some { pureHierarchy? := some hWeak }
      else settle (some hWeak) (g ())
  else
    let (hWeak?, hStrong?) := par2 f g
    settle hWeak? hStrong?

/-- Build and kernel-certify complementary disjunction-resolved saturation models when open
    disjunctions dominate saturation (`reasons[0] ≥ 64`) and no ABox individual is critical. -/
def buildCertifiedSatModels (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (hasCritABox : Bool) (auto? : Option RoleAuto) (sig : Std.HashSet IRI) : Array (State × Array Bool) :=
  if !hasCritABox && res.reasons.getD 0 0 ≥ 64 then
    let raw := Observability.timed "coupled.sat_models"
      (fun _ => realizeSatModels core ix res auto? sig)
      (fun ms => [("built", .nat ms.size)])
    Observability.timed "coupled.sat_models.cert"
      (fun _ => raw.filter fun m => certifySatClosedStrict core m.1 m.2)
      (fun ms => [("certified", .nat ms.size)])
  else #[]

/-- Run the coupled classifier on a normalized `SROIQD.Problem`, returning either a complete
    `pureHierarchy?` or a certified partial `SatSeedResult` of all settled classes. Trace events
    (`Observability`) mark every stage; they do not change what the function means. -/
def classifyCoupledProblem (p0 : Problem) (namedClasses : List IRI) (numWorkers : Nat)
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
  if !res.state.saturated then none
  else
  let replay := fun (_ : Unit) => Observability.timed "coupled.sat_check"
    (fun _ => SatCheck.checkSatLog core auto? log)
  if aboxStatus.inconsistent && SatCheck.checkABoxInconsistent core (replay ()) abox then
    some { pureHierarchy? := some {
      consistent := false
      classes := namedClasses
      unsatisfiable := namedClasses
      pairs := []
      equivalences := []
      directParents := []
    } }
  else overlapCheck (decide (log.size ≥ 200000) && !Observability.memoryTight log.size)
      (fun _ =>
        let chk := replay ()
        Observability.timed "coupled.sat_match" fun _ => SatCheck.checkSatStateMatches res.state chk) fun _ =>
    if !(Observability.timed "coupled.certify_core" fun _ => certifyCoreProblem core) then
    none
  else
    let sig := buildSignatureSet namedClasses
    let ix := core.index
    -- Fast path: if all classes are already clashed or non-critical in saturation,
    -- certify `SatClosed` directly without building `LocalCertCtx` / `CoupledSearchCtx`!
    let allSatDecided := namedClasses.all (classDecided core res)
    let hasCritABox := hasCriticalABox core res abox
    if Observability.emit "coupled.route" (fun _ => [("all_decided_by_saturation", .bool allSatDecided)])
        fun _ => allSatDecided then
      if !hasCritABox &&
          (Observability.timed "coupled.certify_closed" fun _ => certifySatClosedStrict core res.state res.critical) &&
          coupledHasActiveNode res then
        let isUnsat := satClashed core res
        let subsOf := fun a =>
          match classStatusAt core res a with
          | some (idx, _, _, _) => subsumers core res sig idx
          | none => #[]
        let answer := some { pureHierarchy? := some (buildHierarchy namedClasses isUnsat subsOf numWorkers) }
        -- Freeing a large graph takes seconds: a complete answer does not wait for it unless memory is tight.
        Observability.leaveAllocated (!Observability.memoryTight namedClasses.length) (core, res) answer
      else
        Observability.timed "coupled.crit_abox"
          (fun _ => coupledResolveCritABox core ix res abox numWorkers params namedClasses sig none)
          (fun r => [("answered", .bool (r.bind (·.pureHierarchy?)).isSome),
                     ("seeded", .bool r.isSome)])
    else
      -- Disjunction-resolved multi-model saturation: when open disjunctions dominate saturation,
      -- build 2–4 complementary clones of `res.state` and certify each via tree-exact `certifySatClosedStrict`.
      let satModels := buildCertifiedSatModels core ix res hasCritABox auto? sig
      -- `LocalCertCtx` certifies collapsed chain closure on `stBase`; when chains are present,
      -- tighten `critLocal` with collapsed chain status so V-path-saved nodes do not fail `certLocalCertCtx`.
      let critLocal :=
        if p.chains.isEmpty || auto?.isNone then res.critical
        else (statusWithPaths core ix { auto? } res.state false).critical
      let ctx := Observability.timed "coupled.build_ctx" fun _ => buildLocalCertCtx core ix res.state critLocal
      -- When an ABox individual is critical or memory is tight, check `ctxOk` before building `sharedRaw`
      -- so we do not waste time or peak RAM building `sharedRaw` in parallel.
      par2IfSeq (hasCritABox || Observability.memoryTight namedClasses.length)
        (fun _ => Observability.timed "coupled.certify_ctx"
          (fun _ => certLocalCertCtx core ix res.state critLocal ctx) (fun b => [("ok", .bool b)]))
        (fun _ => Observability.timed "coupled.shared_models"
          (fun _ => coupledSharedRaw core ix res res.state critLocal ctx numWorkers params none (!satModels.isEmpty))
          (fun r => [("built", .nat (r.2.filterMap id).length)]))
        (fun sharedRaw => Observability.timed "coupled.per_class"
          (fun _ => coupledSolveWithBase core ix res res.state critLocal ctx numWorkers params namedClasses
            sig sharedRaw (some ctx) sharedRaw.1 satModels)
          (fun r => [("answered", .bool (r.bind (·.pureHierarchy?)).isSome),
                     ("seeded", .bool r.isSome), ("classes", .nat namedClasses.length)]))
        (fun _ => Observability.timed "coupled.crit_abox"
          (fun _ => coupledResolveCritABox core ix res abox numWorkers params namedClasses sig (some ctx))
          (fun r => [("answered", .bool (r.bind (·.pureHierarchy?)).isSome),
                     ("seeded", .bool r.isSome)]))

/-- `classifyCoupledOrSeed` for an ontology without unused property axioms. -/
def classifyCoupledModule (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat := 8)
    (params : CoupledParams := {}) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) : Option SatSeedResult :=
  if !namedClasses.all (fun c => isCoreClassIRI c && !usesAbsorbPrefix c) then none
  else
    let absorbed := Observability.timed "coupled.absorb" fun _ => absorbOntologySat o
    let nomAbs := if useNominalAbsorption then
        Observability.timed "coupled.nominal_absorb" fun _ => nominalAbsorb absorbed
      else absorbed
    let binAbs := if useBinaryAbsorption && !namedClasses.any usesBinAbsorbPrefix then
        Observability.timed "coupled.binary_absorb" fun _ => binaryAbsorb nomAbs
      else nomAbs
    match Observability.timed "coupled.normalize" fun _ => normalizeWithDefs binAbs with
    | none => none
    | some (_, pRaw) =>
      let p0 := guardTopInclusions (tightenOwlRealRanges pRaw)
      if problemHasCustomData p0 then
        let seqFirst := p0.tbox.length + p0.classAssertions.length + p0.objAssertions.length > 10000 ||
          Observability.memoryTight p0.tbox.length
        let side := fun (name : String) (p : Unit → Problem) => Observability.timed name
          (fun _ => (classifyCoupledProblem (p ()) namedClasses numWorkers params).bind (·.pureHierarchy?))
          (fun r => [("answered", .bool r.isSome)])
        par2CustomData seqFirst namedClasses
          (fun _ => side "coupled.custom_weak" fun _ => weakenCustomData p0)
          (fun _ => side "coupled.custom_strong" fun _ => strengthenCustomData readAlike p0)
          [fun _ => side "coupled.custom_most" fun _ =>
              strengthenCustomData (readMost (numberCustoms p0)) p0,
            fun _ => side "coupled.custom_own" fun _ =>
              strengthenCustomData (readOwn (numberCustoms p0)) p0]
          (fun _ => Observability.timed "coupled.custom_known" fun _ => analyzeSaturation o namedClasses)
      else
        classifyCoupledProblem p0 namedClasses numWorkers params

/-- Certified parallel saturation-coupled classifier returning either a complete `pureHierarchy?`
    or a certified partial `SatSeedResult` preserving every class that passed `verifyClassCert`. -/
def classifyCoupledOrSeed (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat := 8)
    (params : CoupledParams := {}) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) : Option SatSeedResult :=
  classifyCoupledModule
    (Observability.timed "coupled.property_module" fun _ => ModuleExtraction.dropUnusedPropertyAxioms o)
    namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption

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
