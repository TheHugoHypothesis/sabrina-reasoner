import Sabrina.Strategy.Pipeline.EL
import Sabrina.Strategy.Config
import Sabrina.Observability.Trace
import Sabrina.Procedures.Classification.SaturationClassifier
import Sabrina.Procedures.Classification.CoupledClassifier
import Sabrina.Calculi.Saturation.Horn
import Sabrina.Frontend.Preprocess.Locality
import Sabrina.Calculi.Tableau.SROIQD.Termination.ForestFold
import Sabrina.Calculi.Saturation.Horn.NegRefute
import Sabrina.Frontend.Preprocess.RoleAbsorption
import Sabrina.Engines.CompletionGraph.LocalCompletion
import Sabrina.Engines.CompletionGraph.CompletionCache
import Sabrina.Engines.CompletionGraph.NonHorn
import Lean.Data.Json
import Lean.Util.Profile

/-! Parallel runtime classification and realization using checked SROIQ(D) models and locality modules. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.EL
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

private def canHarvestStandardModel (p : Problem) : Bool :=
  !p.allDataProps.any (fun dp => dp == topDataProperty || dp == bottomDataProperty) &&
  !p.allDataAtoms.any (fun
    | .datatype t | .restriction t _ => t == owlReal
    | _ => false)

private def checkTableauRolesOkFast (p : Problem) : Bool :=
  let closed := Sabrina.ALC.roleClosure p.rules
  p.simpleRoles.all (fun r => (RoleChains.SimpleRoles.firstComposite closed p.chains r).isNone) &&
  RoleChains.checkInferredRank p.rules p.chains

/-- Propose and kernel-verify (`checkModel`) a finite `SROIQDModel` for `o` when `o`
    is inside the standard `datatypeMap` tableau fragment (reused across classification,
    realization, and materialization to soundly prune non-entailed candidates in O(1)). -/
def proposeVerifiedModel (o : Ontology) : Option (SROIQDModel × Problem) :=
  match normalizeWithDefs o with
  | none => none
  | some (_, p) =>
    if canHarvestStandardModel p && checkTableauRolesOkFast p && p.root == .top then
      let limits := Limits.forProblem p
      match propose p limits with
      | some (.model m) => if checkModel p m then some (m, p) else none
      | _ => none
    else none

private def checkELRegular (elAxs : List ELAxiom) : Bool := Id.run do
  let mut rules : Sabrina.ALC.RoleTheory := []
  let mut chains : List RoleChains.Chain := []
  for ax in elAxs do
    match ax with
    | .roleSub r s => rules := ⟨(r, false), (s, false)⟩ :: rules
    | .roleChain r1 r2 s => chains := RoleChains.Chain.named [r1, r2] s :: chains
    | _ => pure ()
  return RoleChains.checkInferredRank rules chains

/-- Fast parallel compact $\mathcal{EL}^{++}$ classifier for 100k–350k class ontologies:
    returns `ParallelEL.CompactELHierarchy` without materializing flat `List (IRI × IRI)`
    subsumption pairs. -/
def classifyOntologyCompactELRuntime (o : Ontology)
    (decls : List FunctionalSyntax.EntityDecl := []) (numWorkers : Nat := 8) :
    Option ParallelEL.CompactELHierarchy :=
  let namedClasses := collectNamedClasses o decls
  let fp := profileOntology o
  if fp.leastFragment == .el then
    match normalizeEL o with
    | some elAxs =>
      if checkELRegular elAxs then
        ParallelEL.classifyParallelEL elAxs namedClasses numWorkers
      else none
    | none => none
  else none

private def spawnChunks {α β : Type} (chunk : Nat) (f : α → β) :
    Nat → List α → List (Task (List β))
  | 0, xs => [Task.pure (xs.map f)]
  | _ + 1, [] => []
  | workers + 1, x :: xs =>
    let (front, rest) := (x :: xs).splitAt chunk
    Task.spawn (fun () => front.map f) :: spawnChunks chunk f workers rest

private theorem spawnChunks_get {α β : Type} (chunk : Nat) (f : α → β)
    (workers : Nat) (xs : List α) :
    (spawnChunks chunk f workers xs).flatMap Task.get = xs.map f := by
  induction workers generalizing xs with
  | zero => simp [spawnChunks]
  | succ workers ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [spawnChunks, List.splitAt_eq, List.flatMap_cons, Task.spawn, ih]
      rw [← List.map_append, List.take_append_drop]

def mapIndependent {α β : Type} (workers : Nat) (f : α → β) (xs : List α) : List β :=
  if workers ≤ 1 || xs.length ≤ 1 then xs.map f
  else
    let count := min workers xs.length
    let chunk := (xs.length + count - 1) / count
    (spawnChunks chunk f count xs).flatMap Task.get

theorem mapIndependent_eq {α β : Type} (workers : Nat) (f : α → β) (xs : List α) :
    mapIndependent workers f xs = xs.map f := by
  unfold mapIndependent
  split
  · rfl
  · apply spawnChunks_get

/-- One task per element, so the runtime's thread pool balances uneven work dynamically.
    Use it when costs vary a lot between elements; `mapIndependent` cuts the list into
    contiguous chunks instead. -/
def mapDynamic {α β : Type} (f : α → β) (xs : List α) : List β :=
  (xs.map fun x => Task.spawn fun () => f x).map Task.get

theorem mapDynamic_eq {α β : Type} (f : α → β) (xs : List α) : mapDynamic f xs = xs.map f := by
  simp [mapDynamic, Task.spawn]

/-- Whether a class expression contains an object at-least or exact restriction above 1. -/
def hasQualifiedAtLeast : ClassExpr → Bool
  | .objectMin n _ c | .objectExact n _ c => n ≥ 2 || hasQualifiedAtLeast c
  | .intersection a b | .union a b => hasQualifiedAtLeast a || hasQualifiedAtLeast b
  | .objectSome _ c | .objectAll _ c | .complement c => hasQualifiedAtLeast c
  | _ => false

/-- A relaxation used to try subsumption counterexamples in a separate component. -/
def counterWithoutIndividuals (p : Problem) : Problem :=
  { p with
    tbox := p.tbox.filter fun q => q.sub.individuals.isEmpty && q.sup.individuals.isEmpty
    keys := []
    classAssertions := []
    objAssertions := []
    negObjAssertions := []
    sameInds := []
    diffInds := []
    dataAssertions := []
    negDataAssertions := [] }

private theorem counterWithoutIndividuals_sat {p : Problem} (h : p.Sat) :
    (counterWithoutIndividuals p).Sat := by
  obtain ⟨i, hi, hroot⟩ := h
  refine ⟨i, ⟨?_, hi.rules, hi.chains, hi.reflexive, hi.irreflexive, hi.asymmetric,
    hi.disjoint, hi.subData, hi.disjointData, hi.funcData, hi.dataRanges,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hroot⟩
  · intro q hq
    exact hi.tbox q (List.mem_filter.mp hq).1
  all_goals simp [counterWithoutIndividuals]

def appendModelComponent (base component : SROIQDModel) : SROIQDModel :=
  let additional := base.graph.additionalWorlds + component.graph.additionalWorlds + 1
  let left (x : base.graph.World) : Fin (additional + 1) := ⟨x.val, by have := x.isLt; omega⟩
  let right (x : component.graph.World) : Fin (additional + 1) :=
    ⟨base.graph.additionalWorlds + 1 + x.val, by have := x.isLt; omega⟩
  let atoms := (base.graph.atoms.map fun (c, x) => (c, left x)) ++
    (component.graph.atoms.map fun (c, x) => (c, right x))
  let edges := (base.graph.edges.map fun (r, x, y) => (r, left x, left y)) ++
    (component.graph.edges.map fun (r, x, y) => (r, right x, right y))
  let data := (base.dataEdges.map fun (r, x, v) => (r, left x, v)) ++
    (component.dataEdges.map fun (r, x, v) => (r, right x, v))
  ⟨⟨additional, atoms, edges⟩, base.nominals.map (Prod.map id left),
    base.anons.map (Prod.map id left), data⟩

private def groupListChunks {α : Type} (chunkSize : Nat) (xs : List α) : List (List α) :=
  let arr := xs.toArray
  if chunkSize == 0 || arr.isEmpty then []
  else
    (List.range ((arr.size + chunkSize - 1) / chunkSize)).map fun i =>
      (arr.extract (i * chunkSize) ((i + 1) * chunkSize)).toList

/-- Simplify a concept evaluated on a disjoint `right` component of `appendModelComponent base comp`,
    where every named/anonymous individual lives in `base` (`left` worlds), so `.nom _ true` is
    always false (`.bottom`) and `.nom _ false` is always true (`.top`). -/
def simplifyNomRight : Concept → Concept
  | .nom _ true => .bottom
  | .nom _ false => .top
  | .conj a b =>
    let a' := simplifyNomRight a
    let b' := simplifyNomRight b
    if a' == .bottom || b' == .bottom then .bottom
    else if a' == .top then b'
    else if b' == .top then a'
    else .conj a' b'
  | .disj a b =>
    let a' := simplifyNomRight a
    let b' := simplifyNomRight b
    if a' == .top || b' == .top then .top
    else if a' == .bottom then b'
    else if b' == .bottom then a'
    else .disj a' b'
  | .some r b =>
    let b' := simplifyNomRight b
    if b' == .bottom then .bottom else .some r b'
  | .all r b =>
    let b' := simplifyNomRight b
    if b' == .top then .top else .all r b'
  | .min (n + 1) r b =>
    let b' := simplifyNomRight b
    if b' == .bottom then .bottom else .min (n + 1) r b'
  | .max n r b =>
    let b' := simplifyNomRight b
    if b' == .bottom then .top else .max n r b'
  | c => c

/-- Extract the non-vacuous nominal-bearing TBox checks that must hold on any disjoint
    `right` component appended onto a verified `base` model of `p`. -/
def extractNomRightChecks (p : Problem) : Option (List (Concept × Concept)) :=
  if !p.keys.isEmpty || !canHarvestStandardModel p then none
  else
    let hasTopObj : Concept → Bool := fun c =>
      let rec go : Concept → Bool
        | .some r b | .all r b | .min _ r b | .max _ r b => r.1 == topObjectProperty || go b
        | .self r _ => r.1 == topObjectProperty
        | .conj a b | .disj a b => go a || go b
        | _ => false
      go c
    if p.tbox.any (fun q => hasTopObj q.sub || hasTopObj q.sup) ||
        p.rules.any (fun (r, s) => r.1 == topObjectProperty || s.1 == topObjectProperty) then
      none
    else
      let checks := p.tbox.filterMap fun q =>
        if q.sub.individuals.isEmpty && q.sup.individuals.isEmpty then none
        else
          let sub' := simplifyNomRight q.sub
          let sup' := simplifyNomRight q.sup
          if sub' == .bottom || sup' == .top then none
          else some (sub', sup')
      some checks

/-- Verify that every non-vacuous nominal-bearing TBox GCI of `p` holds on every world
    of a disjoint `component` (in O(|checks| × |component.worlds|) instead of re-checking `base`). -/
def checkNomRightOnComponent (checks : List (Concept × Concept)) (comp : SROIQDModel) : Bool :=
  if checks.isEmpty then true
  else
    let worlds := comp.graph.worlds
    checks.all fun (sub', sup') =>
      worlds.all fun w =>
        match eval? comp w sub' with
        | some true => eval? comp w sup' == some true
        | some false => true
        | none => false

/-- Targets `(r, a)` of the `∃r.{a}` conjuncts of a GCI right-hand side. -/
private def nomSomeTargets : Concept → List (Sabrina.ALC.OrientedRole × Individual)
  | .some r (.nom a true) => [(r, a)]
  | .conj x y => nomSomeTargets x ++ nomSomeTargets y
  | _ => []

/-- `m` with extra atoms and edges given by world numbers (out-of-range ones are dropped). -/
private def withExtra (m : SROIQDModel) (atoms : List (String × Nat))
    (edges : List (String × Nat × Nat)) : SROIQDModel :=
  let n := m.graph.additionalWorlds
  let fin (x : Nat) : Option (Fin (n + 1)) := if h : x < n + 1 then some ⟨x, h⟩ else none
  ⟨⟨n, atoms.filterMap (fun (b, x) => (fin x).map (b, ·)) ++ m.graph.atoms,
    edges.filterMap (fun (r, x, y) => do return (r, ← fin x, ← fin y)) ++ m.graph.edges⟩,
   m.nominals, m.anons, m.dataEdges⟩

private def litConjuncts : Concept → Option (List IRI)
  | .lit b true => some [b]
  | .conj x y => do return (← litConjuncts x) ++ (← litConjuncts y)
  | _ => none

/-- A component grafted next to the base ABox model is disjoint from it, so a component
    world that needs `∃r.{a}` (an `ObjectHasValue` GCI) lacks its edge to `a`'s world in
    the base. Repair to a bounded fixpoint: add those edges, close them under role
    inclusions, add the atoms `sub ⊑ ∀r.B` requires at their ends and close atoms under told
    `A ⊑ B`; worlds that gain atoms are revisited. The result is only a candidate:
    `checkModel` still decides it, including every effect on base worlds. -/
private def addNominalEdges (p : Problem) (m : SROIQDModel) (fromWorld : Nat) : SROIQDModel := Id.run do
  let gcis := p.tbox.filterMap fun q =>
    match nomSomeTargets q.sup with
    | [] => none
    | ts => some (q.sub, ts)
  if gcis.isEmpty then return m
  let alls := p.tbox.filterMap fun q =>
    match q.sup with
    | .all r body => (litConjuncts body).map (q.sub, r, ·)
    | _ => none
  let told := p.tbox.filterMap fun q =>
    match q.sub with
    | .lit a true => (litConjuncts q.sup).map (a, ·)
    | _ => none
  let baseAtoms : Std.HashSet (String × Nat) :=
    m.graph.atoms.foldl (fun acc (b, x) => acc.insert (b, x.val)) {}
  let mut atoms : Std.HashSet (String × Nat) := {}
  let mut edges : Std.HashSet (String × Nat × Nat) := {}
  let mut dirty : List Nat := (List.range (m.graph.additionalWorlds + 1)).filter (· ≥ fromWorld)
  for _ in [:8] do
    if dirty.isEmpty then break
    let cur := withExtra m atoms.toList edges.toList
    let mut frontier : List (String × Nat × Nat) := []
    for w in dirty do
      if h : w < cur.graph.additionalWorlds + 1 then
        for (sub, ts) in gcis do
          if eval? cur ⟨w, h⟩ sub == some true then
            for (r, a) in ts do
              let t := (cur.indVal a).val
              let e := if r.2 then (r.1, t, w) else (r.1, w, t)
              if !edges.contains e then
                edges := edges.insert e
                frontier := e :: frontier
    let mut newEdges := frontier
    for _ in [:p.rules.length + 1] do
      let mut next : List (String × Nat × Nat) := []
      for (rn, x, y) in frontier do
        for (r, t) in p.rules do
          if r.1 == rn then
            let (u, v) := if r.2 then (y, x) else (x, y)
            let e := if t.2 then (t.1, v, u) else (t.1, u, v)
            if !edges.contains e then
              edges := edges.insert e
              next := e :: next
      if next.isEmpty then break
      newEdges := next ++ newEdges
      frontier := next
    let holdsAt (x : Nat) (c : Concept) : Bool :=
      c == .top || (if h : x < cur.graph.additionalWorlds + 1 then eval? cur ⟨x, h⟩ c == some true else false)
    -- `sub ⊑ ∀r.B`: new edges from worlds where `sub` holds, and existing edges of dirty worlds.
    let mut pending : List (String × Nat × Nat) := newEdges
    for x in dirty do
      for (sub, r, _) in alls do
        if sub != .top && holdsAt x sub then
          for (rn, u, v) in cur.graph.edges do
            if rn == r.1 && (if r.2 then v.val == x else u.val == x) then
              pending := (rn, u.val, v.val) :: pending
    let mut newAtoms : List (String × Nat) := []
    for (rn, x, y) in pending do
      for (sub, r, bs) in alls do
        if r.1 == rn then
          let (src, t) := if r.2 then (y, x) else (x, y)
          if holdsAt src sub then
            for b in bs do
              if !baseAtoms.contains (b, t) && !atoms.contains (b, t) then
                atoms := atoms.insert (b, t)
                newAtoms := (b, t) :: newAtoms
    let mut frontierA := newAtoms
    for _ in [:told.length + 1] do
      let mut next : List (String × Nat) := []
      for (a, t) in frontierA do
        for (a', bs) in told do
          if a' == a then
            for b in bs do
              if !baseAtoms.contains (b, t) && !atoms.contains (b, t) then
                atoms := atoms.insert (b, t)
                next := (b, t) :: next
      if next.isEmpty then break
      newAtoms := next ++ newAtoms
      frontierA := next
    dirty := (newAtoms.map (·.2)).eraseDups
  return withExtra m atoms.toList edges.toList

/-- Verify TBox components appended onto a base ABox model. When `nomRightChecks?` is
    available (no `HasKey`, no `owl:topObjectProperty`), checks only the non-vacuous
    nominal GCIs on each component's worlds in O(|comp.worlds|); otherwise falls back
    to merged `checkModel` on the appended and repaired (`addNominalEdges`) model. -/
def checkComponentBatches (p : Problem) (base : SROIQDModel) (comps : List SROIQDModel)
    (numWorkers : Nat) : List SROIQDModel :=
  match extractNomRightChecks p with
  | some checks =>
    comps.filter (checkNomRightOnComponent checks)
  | none =>
    let chunks := groupListChunks 4 comps
    (mapIndependent numWorkers (fun grp =>
      let repair := fun m => addNominalEdges p m (base.graph.additionalWorlds + 1)
      let combined := repair (grp.foldl appendModelComponent base)
      if checkModel p combined then [combined]
      else grp.filterMap fun c =>
        let m := repair (appendModelComponent base c)
        if checkModel p m then some m else none) chunks).flatten

/-- Context for fast disjoint-component TBox reasoning on large ABox ontologies. -/
structure TBoxFastCtx where
  tboxOnt : Ontology
  tboxIdx : LocalityIndex
  nomChecks : List (Concept × Concept)

private def exprHasIndiv : ClassExpr → Bool
  | .oneOf _ | .objectValue _ _ => true
  | .complement c | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c => exprHasIndiv c
  | .intersection a b | .union a b => exprHasIndiv a || exprHasIndiv b
  | _ => false

private def isNomOrKeyAxiomFast : Axiom → Bool
  | .subClassOf a b => exprHasIndiv a || exprHasIndiv b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.any exprHasIndiv
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c => exprHasIndiv c
  | .hasKey .. => true
  | _ => false

private def isABoxAxiomFast : Axiom → Bool
  | .classAssertion .. | .objectAssertion .. | .negativeObjectAssertion ..
  | .dataAssertion .. | .negativeDataAssertion .. | .sameIndividuals .. | .differentIndividuals .. => true
  | _ => false

def buildTBoxFastCtx (o : Ontology) (p : Problem) : Option TBoxFastCtx := do
  if p.classAssertions.length < 64 then none
  let checks ← extractNomRightChecks p
  let tboxOnt := o.filter fun ax => !isABoxAxiomFast ax && !isNomOrKeyAxiomFast ax
  if tboxOnt.length + 64 > o.length then none
  return { tboxOnt := tboxOnt, tboxIdx := LocalityIndex.build tboxOnt, nomChecks := checks }

/-- Try to decide `o ⊨ SubObjectPropertyOf(r, s)` via the small ⊥-local module of `tboxOnlyOnt ⊆ o`:
    - UNSAT on `modT` proves `o ⊨ r ⊑ s` by monotonicity (`modT ⊆ o`).
    - SAT with a verified model `comp` passing `checkNomRightOnComponent` proves `o ⊭ r ⊑ s`
      via disjoint union `I_base ⊕ I_⊥(comp) ⊨ o` (fresh witness individuals live in `comp`). -/
def tryDecideSubObjPropViaTBox (tctx : TBoxFastCtx) (r s : IRI) : Option Bool := do
  let ax := Axiom.subObjectProperty (.named r) (.named s)
  let (modT, _) := extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt (axiomSig ax)
  let freshA := "urn:sabrina:subprop_a"
  let freshB := "urn:sabrina:subprop_b"
  let cntOnt := Axiom.objectAssertion (.named r) (.named freshA) (.named freshB) ::
    Axiom.negativeObjectAssertion (.named s) (.named freshA) (.named freshB) :: modT
  let (_, pCnt) ← normalizeWithDefs cntOnt
  if !canHarvestStandardModel pCnt || !checkTableauRolesOkFast pCnt then none
  else
    let limits := Limits.forProblem pCnt
    match propose pCnt limits with
    | some (.refutation d) =>
      if pCnt.checkSimple && checkEvidence pCnt limits.worlds (.refutation d) then some true
      else none
    | some (.model comp) =>
      if pCnt.checkSimple && checkModel pCnt comp && checkNomRightOnComponent tctx.nomChecks comp then
        some false
      else none
    | none => none

/-- Try to decide `o ⊨ a ⊑ b` using the small ⊥-local module of `tboxOnlyOnt ⊆ o`:
    - UNSAT on `modT` transfers to `o` immediately by monotonicity (`modT ⊆ o`).
    - SAT with a verified model `comp` of `modT` that passes `checkNomRightOnComponent`
      transfers to `o` via disjoint union `I_base ⊕ I_⊥(comp) ⊨ o`. -/
private def tryDecideSubViaTBox (tctx : TBoxFastCtx) (a b : IRI) :
    Option (Bool × Option (SROIQDModel × List IRI)) := do
  let (modT, sigT) := extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt
    (axiomSig (.subClassOf (.named a) (.named b)))
  let (defs, pT) ← normalizeWithDefs modT
  match queryToInclusions defs (.subClassOf (.named a) (.named b)) with
  | some [q] =>
    let cnt := counterProblem pT q
    if !canHarvestStandardModel cnt || !checkTableauRolesOkFast cnt then none
    else
      let limits := Limits.forProblem cnt
      match propose cnt limits with
      | some (.refutation d) =>
        if cnt.checkSimple && checkEvidence cnt limits.worlds (.refutation d) then
          some (true, none)
        else none
      | some (.model comp) =>
        if cnt.checkSimple && checkModel cnt comp && checkNomRightOnComponent tctx.nomChecks comp then
          some (false, some (comp, sigT.cls))
        else none
      | none => none
  | _ => none

/-- ABox content that the base model already satisfies. Equalities and role assertions
    count as much as class assertions: a module with few class assertions but many
    `SameIndividual` axioms otherwise makes every query re-derive the same ABox. -/
private def hasABoxContent (p : Problem) : Bool :=
  !(p.classAssertions.isEmpty && p.objAssertions.isEmpty && p.negObjAssertions.isEmpty &&
    p.sameInds.isEmpty && p.diffInds.isEmpty && p.dataAssertions.isEmpty &&
    p.negDataAssertions.isEmpty)

/-- Refutations of the relaxed problem transfer to the original problem. A model
    can only settle the query after the original problem checks the combined graph. -/
private def decideCounterWithComponent (p : Problem) (base : SROIQDModel) :
    Option (PSum (¬ p.Sat) {m : SROIQDModel // checkModel p m = true}) := do
  let core := counterWithoutIndividuals p
  let limits : Limits := { worlds := 32, depth := 64, visits := 64 }
  match ← propose core limits with
  | .model component =>
    let model := addNominalEdges p (appendModelComponent base component) (base.graph.additionalWorlds + 1)
    if h : checkModel p model = true then return .inr ⟨model, h⟩ else none
  | .refutation depth =>
    if h : checkEvidence core limits.worlds (.refutation depth) = true then
      return .inl fun hp => checkEvidence_sound h (counterWithoutIndividuals_sat hp)
    else none

private def tracePair {α : Type} (pair : Option String) (event : String)
    (details : Unit → List (String × Lean.Json)) (run : Unit → α) : α :=
  match pair with
  | none => run ()
  | some id =>
    let fields := (Lean.Json.mkObj (("event", .str event) :: details ())).compress
    Observability.profileLine s!"sabrina-pair {id} {fields}" run

private def timePairStage {α : Type} (pair : Option String) (stage : String) (run : Unit → α) : α :=
  match pair with
  | none => run ()
  | some id =>
    tracePair pair (stage ++ "_start") (fun _ => []) fun _ =>
      Lean.profileit s!"sabrina-pair-time {id} {stage}"
        (Lean.profiler.threshold.set (Lean.profiler.set {} true) 0) run

/-- Record which path settled a profiled pair and whether it produced a countermodel. -/
private def settledBy {α : Type} (pair : Option String) (path : String)
    (result : Option (Bool × Option α)) : Option (Bool × Option α) :=
  tracePair pair "settled" (fun _ =>
    let outcome := match result with
      | none => "unknown" | some (true, _) => "entailed" | some (false, _) => "refuted"
    [("path", .str path), ("outcome", .str outcome),
      ("model", Lean.toJson (result.bind (·.2)).isSome)]) fun _ => result

private inductive KPDecisionMode where
  | hybrid
  | finite (fuel : Nat)
  | full

/-- Decide `mod ⊨ a ⊑ b` while also returning the kernel-verified finite countermodel `m`
    whenever satisfiability of `a ∧ ¬b` is certified by `SROIQD.propose` + `checkEvidence`. -/
private def decideSubWithModel (mod : Ontology) (a b : IRI)
    (baseModel? : Option SROIQDModel := none) (profilePair : Option String := none)
    (mode : KPDecisionMode := .hybrid) : Option (Bool × Option SROIQDModel) := Id.run do
  let exactFuel? := match mode with
    | .finite fuel => some fuel
    | _ => none
  let fallback := fun _ : Unit =>
    if exactFuel?.isSome then none
    else settledBy profilePair "fallback" <| timePairStage profilePair "fallback" fun _ =>
      (decidesSubsumption fastConsistencyCheck mod a b).map (·, none)
  let some (defs, p) := normalizeWithDefs mod | return fallback ()
  let some [q] := queryToInclusions defs (.subClassOf (.named a) (.named b)) | return fallback ()
  let cnt := counterProblem p q
  if !canHarvestStandardModel cnt || !checkTableauRolesOkFast cnt then return fallback ()
  if let some answer := tracePair profilePair "base_component_try" (fun _ =>
      [("base", Lean.toJson baseModel?.isSome), ("abox", Lean.toJson (hasABoxContent cnt))]) fun _ =>
      baseModel?.bind (fun base =>
      if !hasABoxContent cnt then none else decideCounterWithComponent cnt base) then
    return settledBy profilePair "base_component"
      (some (match answer with | .inl _ => (true, none) | .inr m => (false, some m.val)))
  -- Residuals in the full pass have already run the bounded evidence search.
  if (match mode with | .full => false | _ => true) then
    let limits := Limits.forProblem cnt
    let limits := match exactFuel? with
      | some fuel => { limits with visits := min limits.visits (8 * fuel) }
      | none => limits
    let evidence := timePairStage profilePair "bounded" fun _ =>
      match profilePair with
      | none => propose cnt limits
      | some _ =>
        let (evidence, visits) := proposeWithVisits cnt limits
        tracePair profilePair "bounded_result" (fun _ =>
          let kind := match evidence with | none => "unknown" | some e => if e.isModel then "model" else "refutation"
          [("visits", Lean.toJson visits), ("visit_limit", Lean.toJson limits.visits),
            ("evidence", .str kind)]) (fun _ => evidence)
    if let some ev := evidence then
      if timePairStage profilePair "evidence_check" (fun _ =>
          cnt.checkSimple && checkEvidence cnt limits.worlds ev) then
        return settledBy profilePair "bounded"
          (some (match ev with | .model m => (false, some m) | .refutation _ => (true, none)))
  -- The hybrid consistency solver would try bounded tableau search again.
  -- Go straight to the exact decision procedure on admitted inputs. On the plain
  -- SROIQ(D) route, decide the counter-problem itself so the open leaf can be folded
  -- into a countermodel. The folded model is kept only if `checkModel` accepts it.
  -- Role absorption (`absorbOntology_append_sat_iff`) keeps the query's satisfiability and
  -- lets the tableau fire `D ⊓ ∃R.F ⊑ X` only where `F` holds.
  let cntA := ((normalizeWithDefs (RoleAbsorption.absorbOntology mod)).bind fun (defsA, pA) =>
    match queryToInclusions defsA (.subClassOf (.named a) (.named b)) with
    | some [qA] => some (counterProblem pA qA)
    | _ => none).filter fun c => c.checkSimple && checkTableauRolesOkFast c
  let cntX := cntA.getD cnt
  if let some fuel := exactFuel? then
    if !cntX.checkSimple then return none
    -- A finite exact attempt never uses cached witnesses. A closed search carries its
    -- refutation, and a proposed open model still has to pass the kernel-verified checker.
    match timePairStage profilePair "exact_budget" (fun _ =>
        SROIQD.Termination.decideSROIQDCached? cntX (fun _ _ _ _ => false) fuel) with
    | some none => return settledBy profilePair "exact_budget" (some (true, none))
    | some (some forest) =>
      let model := (forest.foldForestData cntX).filter (checkModel cntX)
      return settledBy profilePair "exact_budget" (model.map fun m => (false, some m))
    | none => return none
  if cntX.checkSimple then
    let direct := timePairStage profilePair "exact" fun _ =>
      SROIQD.Termination.decideSROIQDWithCandidate? cntX
    match direct with
    | some (false, _) => return settledBy profilePair "exact" (some (true, none))
    | some (true, candidate?) =>
      let checked := candidate?.filter (checkModel cntX)
      let checked := tracePair profilePair "fold" (fun _ =>
        [("candidate", Lean.toJson candidate?.isSome), ("checked", Lean.toJson checked.isSome)])
        fun _ => checked
      return settledBy profilePair "exact" (some (false, checked))
    | none => pure ()
  let exact := timePairStage profilePair "exact" fun _ =>
    (decidesSubsumption (fun o => SROIQD.Termination.WiderData.decideRealOntology?
      (RoleAbsorption.absorbOntology o)) mod a b).map (·, none)
  match exact with
  | some answer => return settledBy profilePair "exact" (some answer)
  | none => return fallback ()

/-- Extract per-class possible-subsumer sets from a kernel-verified finite model `m`
    of a valid ⊥-local module `(mod, σ)` (or of the full ontology when `sigClasses = namedClasses`).
    Every entry `(c, poss)` certifies:
    1. `c` holds at some world of `m` (hence `c` is satisfiable in `o`), and
    2. every `b ∈ namedClasses` with `b ≠ owl:Thing` and `b ∉ poss` is separated from `c`
       at some world of `m`'s canonical ⊥-extension (hence `o ⊭ c ⊑ b`). -/
private def summarizeModel (m : SROIQDModel) (sigClasses : List IRI)
    (namedClassSet : Std.HashSet IRI) : List (IRI × List IRI) := Id.run do
  let n := m.graph.additionalWorlds + 1
  if n == 0 then return []
  let midx := ModelIndex.build m
  let sigSet : Std.HashSet IRI := sigClasses.foldl (fun s c => s.insert c) {}
  -- Pre-index active signature classes per world in O(|m.graph.atoms|)
  let mut worldAtoms : Array (List IRI) := Array.replicate n []
  let mut activeClasses : Array IRI := #[]
  let mut seenCls : Std.HashSet IRI := {}
  for (c, w) in m.graph.atoms do
    if c != thing && c != nothing && namedClassSet.contains c && sigSet.contains c then
      worldAtoms := worldAtoms.modify w.val (c :: ·)
      if !seenCls.contains c then
        seenCls := seenCls.insert c
        activeClasses := activeClasses.push c
  let mut out : Array (IRI × List IRI) := #[]
  for c in activeClasses do
    match midx.atomWorlds.getD c [] with
    | [] => pure ()
    | w0 :: wsRest =>
      let cand0 := worldAtoms[w0.val]!
      let cand := if wsRest.isEmpty then cand0
        else cand0.filter fun b => wsRest.all (midx.atomSet.lookup b)
      out := out.push (c, cand)
  if namedClassSet.contains thing then
    match m.graph.worlds with
    | [] => pure ()
    | w0 :: wsRest =>
      let cand0 := worldAtoms[w0.val]!
      let cand := if wsRest.isEmpty then cand0
        else cand0.filter fun b => wsRest.all (midx.atomSet.lookup b)
      out := out.push (thing, cand)
  return out.toList

/-- Known-Possible Subsumer classification state (Glimm et al. JAIR 2012):
    maintains exact known subsumers/subsumes adjacency sets (`knownSups`, `knownSubs`)
    plus monotonically shrinking verified-model possible-subsumer sets (`possSups`),
    avoiding `O(|C|²)` pair enumeration and `O(|C|³)` closure scans. -/
private structure KPState where
  knownSups : Std.HashMap IRI (Std.HashSet IRI) := {}
  knownSubs : Std.HashMap IRI (Std.HashSet IRI) := {}
  possSups : Std.HashMap IRI (Option (List IRI)) := {}
  knownFalse : Std.HashSet (IRI × IRI) := {}
  satSet : Std.HashSet IRI := {}
  unsatSet : Std.HashSet IRI := {}

private def KPState.init (o : Ontology) (namedClasses : List IRI)
    (namedClassSet : Std.HashSet IRI)
    (cbSubs : List (IRI × IRI) := []) (cbUnsats : List IRI := [])
    (sat? : Option SatSeedResult := none) : KPState := Id.run do
  let mut toldAdj : Std.HashMap IRI (List IRI) := {}
  for ax in o do
    match ax with
    | .subClassOf (.named a) (.named b) =>
      if a != b then toldAdj := toldAdj.insert a (b :: toldAdj.getD a [])
    | .equivalentClasses cs =>
      for c1 in cs do
        if let .named a := c1 then
          for c2 in cs do
            if let .named b := c2 then
              if a != b then toldAdj := toldAdj.insert a (b :: toldAdj.getD a [])
    | _ => pure ()
  for (a, b) in cbSubs do
    if a != b then toldAdj := toldAdj.insert a (b :: toldAdj.getD a [])
  if let some sat := sat? then
    for (a, subs) in sat.knownSups do
      let mut adj := toldAdj.getD a []
      for b in subs do
        if a != b then adj := b :: adj
      toldAdj := toldAdj.insert a adj
  let hasThing := namedClassSet.contains thing
  let mut kSups : Std.HashMap IRI (Std.HashSet IRI) := {}
  let mut kSubs : Std.HashMap IRI (Std.HashSet IRI) := {}
  for a in namedClasses do
    let mut vis : Std.HashSet IRI := ({} : Std.HashSet IRI).insert a
    let mut stk : List IRI := [a]
    while !stk.isEmpty do
      let u := stk.head!
      stk := stk.tail!
      for v in toldAdj.getD u [] do
        if !vis.contains v then
          vis := vis.insert v
          stk := v :: stk
    let mut supsA : Std.HashSet IRI := ({} : Std.HashSet IRI).insert a
    if hasThing then supsA := supsA.insert thing
    for v in vis do
      if namedClassSet.contains v then
        supsA := supsA.insert v
    kSups := kSups.insert a supsA
    for b in supsA do
      kSubs := kSubs.alter b (fun o => some ((o.getD {}).insert a))
  let mut sat0 : Std.HashSet IRI := {}
  let mut unsat0 : Std.HashSet IRI := {}
  let mut poss0 : Std.HashMap IRI (Option (List IRI)) := {}
  if hasThing then sat0 := sat0.insert thing
  if namedClassSet.contains nothing then unsat0 := unsat0.insert nothing
  for u in cbUnsats do
    if namedClassSet.contains u then
      unsat0 := unsat0.insert u
      for x in kSubs.getD u {} do
        unsat0 := unsat0.insert x
  if let some sat := sat? then
    for u in sat.clashed do
      if namedClassSet.contains u then
        unsat0 := unsat0.insert u
        for x in kSubs.getD u {} do
          unsat0 := unsat0.insert x
    if sat.certified then
      for a in sat.nonCritical do
        if namedClassSet.contains a && !unsat0.contains a then
          sat0 := sat0.insert a
          for b in kSups.getD a {} do
            sat0 := sat0.insert b
          poss0 := poss0.insert a (some (sat.knownSups.getD a #[]).toList)
  return { knownSups := kSups, knownSubs := kSubs, possSups := poss0, satSet := sat0, unsatSet := unsat0 }

private def KPState.markSat (c : IRI) (st : KPState) : KPState := Id.run do
  if st.satSet.contains c then return st
  let mut sat := st.satSet.insert c
  for d in st.knownSups.getD c {} do
    sat := sat.insert d
  return { st with satSet := sat }

private def KPState.markUnsat (c : IRI) (st : KPState) : KPState := Id.run do
  let mut unsat := st.unsatSet.insert c
  for x in st.knownSubs.getD c {} do
    unsat := unsat.insert x
  return { st with unsatSet := unsat }

private def KPState.mergeSummary (summary : List (IRI × List IRI)) (st : KPState) : KPState := Id.run do
  let mut cur := st
  for (c, cand) in summary do
    cur := cur.markSat c
    let newPoss := match cur.possSups.getD c none with
      | none => some cand
      | some old =>
        if cand.length ≤ 16 then some (old.filter fun b => cand.contains b)
        else
          let cset : Std.HashSet IRI := cand.foldl (fun s x => s.insert x) {}
          some (old.filter fun b => cset.contains b)
    cur := { cur with possSups := cur.possSups.insert c newPoss }
  return cur

private def KPState.addTrue (a b : IRI) (st : KPState) : KPState := Id.run do
  if (st.knownSups.getD a {}).contains b then return st
  let supsB := (st.knownSups.getD b {}).insert b
  let subsA := (st.knownSubs.getD a {}).insert a
  let mut kSups := st.knownSups
  let mut kSubs := st.knownSubs
  for x in subsA do
    let mut sx := kSups.getD x {}
    for y in supsB do
      if !sx.contains y then
        sx := sx.insert y
        kSubs := kSubs.alter y (fun o => some ((o.getD {}).insert x))
    kSups := kSups.insert x sx
  return { st with knownSups := kSups, knownSubs := kSubs }

private def KPState.addFalse (a b : IRI) (st : KPState) : KPState :=
  match st.possSups.getD a none with
  | some ps => { st with possSups := st.possSups.insert a (some (ps.filter (· != b))) }
  | none => { st with knownFalse := st.knownFalse.insert (a, b) }

private def KPState.isPairDecided (st : KPState) (a b : IRI) : Bool :=
  (st.knownSups.getD a {}).contains b ||
  st.knownFalse.contains (a, b) ||
  match st.possSups.getD a none with
  | some ps => !ps.contains b
  | none => false

/-- A module's deterministic program and checked graph. Failures are memoized too.
    Lazy fields avoid running saturation for a group already settled by earlier evidence. -/
private structure ModuleCompletion (mod : Ontology) where
  clauses : Thunk (List HornCB.NonHorn.Clause) := Thunk.mk fun _ => HornCB.NonHorn.compile mod
  graph : Thunk (Option (HornCB.CompletionCache mod)) := Thunk.mk fun _ =>
    HornCB.CompletionCache.build mod

private def ModuleCompletion.labels (prep : ModuleCompletion mod) (a : IRI) : List Concept :=
  HornCB.NonHorn.saturate prep.clauses.get (normClassExpr (.named a))

/-- Classification-local pool. The budget limits the total module axiom slots retained by
    the pool. Modules outside the budget still use the same checked, query-local path. -/
private structure ModuleCompletionPool where
  budget : Nat
  slots : Nat := 0
  modules : Std.HashMap Nat (List ((mod : Ontology) × ModuleCompletion mod)) := {}
  hits : Nat := 0
  misses : Nat := 0

private def findModuleCompletion (mod : Ontology) :
    List ((o : Ontology) × ModuleCompletion o) → Option (ModuleCompletion mod)
  | [] => none
  | ⟨source, prep⟩ :: rest =>
    if h : source = mod then some (h ▸ prep)
    else findModuleCompletion mod rest

private def ModuleCompletionPool.intern (pool : ModuleCompletionPool) (mod : Ontology) :
    ModuleCompletion mod × ModuleCompletionPool :=
  let size := mod.length
  let bucket := pool.modules.getD size []
  match findModuleCompletion mod bucket with
  | some prep => (prep, { pool with hits := pool.hits + 1 })
  | none =>
    let prep : ModuleCompletion mod := {}
    let pool := { pool with misses := pool.misses + 1 }
    let slots := pool.slots + max 1 size
    if slots ≤ pool.budget then
      (prep, { pool with slots, modules := pool.modules.insert size (⟨mod, prep⟩ :: bucket) })
    else (prep, pool)

private def traceModulePool {α : Type} (profile : Bool) (stage : String)
    (pool : ModuleCompletionPool) (value : α) : α :=
  if profile then
    Observability.profileLine s!"sabrina-module-cache {stage} hits={pool.hits} misses={pool.misses} slots={pool.slots} budget={pool.budget}"
      fun _ => value
  else value

private abbrev SatModule := (mod : Ontology) × (Sig × ModuleCompletion mod)

private def prepareSatModules (pool : ModuleCompletionPool) (idx : LocalityIndex) (o : Ontology)
    (st : KPState) (classes : List IRI) :
    Std.HashMap IRI SatModule × ModuleCompletionPool := Id.run do
  let keys := classes.filter fun c => !st.unsatSet.contains c && !st.satSet.contains c
  let modules := mapDynamic (fun c =>
    (c, extractBotModuleWithIndex idx o (axiomSig (.subClassOf (.named c) (.named nothing))))) keys
  let mut rows : Std.HashMap IRI SatModule := {}
  let mut pool := pool
  for (c, mod, sig) in modules do
    let (prep, next) := pool.intern mod
    rows := rows.insert c ⟨mod, sig, prep⟩
    pool := next
  return (rows, pool)

private structure CompletionGroupResult where
  entailed : List (IRI × IRI)
  ownWitnesses : List (IRI × List IRI) := []
  sharedWitnesses : List (IRI × List IRI) := []
  openTargets : List IRI := []
  refutedByClass : Nat := 0
  refutedByMulti : Nat := 0

private abbrev CompletionGroup := IRI × List IRI × Nat × Sig

private structure ModuleWork (o : Ontology) where
  ontology : Ontology
  groups : List CompletionGroup
  /-- The module's axioms are axioms of `o`, so `o`'s global graph serves it. -/
  sub : ∀ a ∈ ontology, a ∈ o

private instance : Inhabited (ModuleWork o) := ⟨⟨[], [], fun _ h => nomatch h⟩⟩

/-- Gather all class groups for an exact module, including modules outside the long-lived
    pool. A worker keeps its graph for this task and releases it when the task returns. -/
private def groupCompletionModules (idx : LocalityIndex) (o : Ontology)
    (groups : List (IRI × List IRI)) : List (ModuleWork o) := Id.run do
  let modules := mapDynamic (fun ((a, bs), i) =>
    let sig := bs.foldl (fun (s : Sig) b => s.addCls b) (exprSig (.named a))
    let r := extractBotModuleWithIndex idx o sig
    (a, bs, i, (⟨r.1, (extractBotModuleWithIndex_valid idx o sig).subset⟩ :
      { mod : Ontology // ∀ x ∈ mod, x ∈ o }), r.2)) groups.zipIdx
  let mut indices : Std.HashMap Nat (List Nat) := {}
  let mut work : Array (ModuleWork o) := #[]
  for (a, bs, i, ⟨mod, hsub⟩, sig) in modules do
    let size := mod.length
    let ids := indices.getD size []
    let group := (a, bs, i, sig)
    match ids.find? (fun id => work[id]!.ontology = mod) with
    | some id => work := work.modify id fun job => { job with groups := group :: job.groups }
    | none =>
      indices := indices.insert size (work.size :: ids)
      work := work.push ⟨mod, [group], hsub⟩
  return work.toList

/-- Route class completion through one global completion graph (milestone T). -/
private def useGlobalCompletionGraph : Bool := false

private def runModuleGroups {o : Ontology} (profile : Bool) (pool : ModuleCompletionPool)
    (jobs : List (ModuleWork o)) (global? : Option (HornCB.CompletionCache o))
    (run : (mod : Ontology) → ModuleCompletion mod → CompletionGroup → CompletionGroupResult) :
    List CompletionGroupResult :=
  let runJob := fun job : ModuleWork o =>
    let mod := job.ontology
    let fromSat := findModuleCompletion mod (pool.modules.getD mod.length [])
    let runGroups := fun _ : Unit =>
      let prep := fromSat.getD ({} : ModuleCompletion mod)
      -- One global completion graph serves every module (T): no per-module saturation,
      -- canonical model or full check. The module keeps its own query and check data.
      let prep := match global? with
        | some gc => { prep with graph := Thunk.mk fun _ => some (gc.restrict mod job.sub) }
        | none => prep
      job.groups.reverse.map fun group => (group.2.2.1, run mod prep group)
    if profile then
      Observability.profileLine s!"sabrina-module-group groups={job.groups.length} from_sat={fromSat.isSome} axioms={mod.length}"
        runGroups
    else runGroups ()
  let results := (mapDynamic runJob jobs).flatten
  (results.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd

/-- A checked root may refute any distinct candidate in the full ontology once the
    left-hand class belongs to the certified module signature. An absent right-hand
    class is empty in the bottom extension. -/
theorem completionRoot_replay_sound {o mod : Ontology} {seed sig : Sig}
    (valid : ValidBotModule o seed mod sig) (root : HornCB.CheckedCompletionRoot mod)
    {a b : IRI} (ha : a ∈ root.labels) (has : sig.hasCls a = true) (han : a ≠ nothing)
    (hb : b ∉ root.labels) (hbt : b ≠ thing) :
    ¬ Entails realDatatypeMap o [.subClassOf (.named a) (.named b)] := by
  obtain ⟨m, x, hx, hsat, hlabels⟩ := root.checked
  have hma : (m.nodeClasses.getD x {}).contains a = true :=
    Std.HashSet.contains_iff_mem.mpr (Std.HashSet.mem_toList.mp (hlabels ▸ ha))
  have hmb : (m.nodeClasses.getD x {}).contains b = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact hb (hlabels ▸ (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp h)))
  have hmodel := hsat realDatatypeMap
  let i := m.toInterpretation realDatatypeMap (Nat.zero_lt_of_lt hx)
  intro ent
  obtain ⟨_, hq⟩ := ent (restrictToSig i sig) (valid.models_ext (satisfies_models hmodel))
  have hleft : (restrictToSig i sig).classes a ⟨x, hx⟩ := by
    rw [show (restrictToSig i sig).classes a ⟨x, hx⟩ =
      (if a = thing then True else if a = nothing then False else
        if sig.hasCls a then i.classes a ⟨x, hx⟩ else False) from rfl]
    by_cases hat : a = thing
    · simp [hat]
    · simp only [hat, han, has, ↓reduceIte]
      change m.hasCls a x = true
      simpa only [HornCB.CBCanonicalModel.hasCls, beq_iff_eq, hat, han, ↓reduceIte] using hma
  have hright := hq _ (List.mem_singleton.mpr rfl) ⟨x, hx⟩ hleft
  change (restrictToSig i sig).classes b ⟨x, hx⟩ at hright
  by_cases hbn : b = nothing
  · simp [restrictToSig, hbn, thing, nothing] at hright
  by_cases hbs : sig.hasCls b = true
  · have hholds : i.classes b ⟨x, hx⟩ := by simpa [restrictToSig, hbt, hbn, hbs] using hright
    change m.hasCls b x = true at hholds
    simp only [HornCB.CBCanonicalModel.hasCls, beq_iff_eq, hbt, hbn, ↓reduceIte, hmb] at hholds
    contradiction
  · have hbs' : sig.hasCls b = false := Bool.eq_false_iff.mpr hbs
    simp [restrictToSig, hbt, hbn, hbs'] at hright

#print axioms completionRoot_replay_sound

/-- The same accepted root is a witness for every named class it holds in the module signature.
    Projecting the root only keeps the evidence the traversal needs. -/
private def summarizeCompletionRoots (sig : Sig) (candidates : Std.HashSet IRI) (lhs : IRI)
    (roots : List (HornCB.CheckedCompletionRoot mod)) : List (IRI × List IRI) :=
  roots.flatMap fun root =>
    let possible := thing :: root.labels
    root.labels.filterMap fun c =>
      if c != lhs && c != thing && c != nothing && sig.hasCls c && candidates.contains c then
        some (c, possible)
      else none

/-- Saturation-guided satisfiability test. The checked consequence-based model of the
    class's module caches witnesses, and the cached tableau builds a model of `c` alone. An
    accepted graft (checked by `checkCBCanonicalModel`) proves `c` satisfiable and gives a
    world of `c` as summary evidence; a refuted cached search proves `c` unsatisfiable
    (`decideSROIQDCached_unsat`). Otherwise the exact decision runs as before. -/
private def cachedSatAttempt (prep : ModuleCompletion mod) (sig : Sig)
    (namedClassSet : Std.HashSet IRI) (c : IRI) :
    Option (Bool × List (IRI × List IRI)) :=
  if !(HornCB.NonHorn.namedConsequencesFrom (prep.labels c) [nothing]).isEmpty then some (true, []) else
  match prep.graph.get with
  | none => none
  | some cache =>
    match cache.classCheck c with
    | .refuted root =>
      let possible := root.labels.filter fun x => x != c && namedClassSet.contains x
      some (false, (c, possible) :: summarizeCompletionRoots sig namedClassSet c [root])
    | .entailed => some (true, [])
    | .unknown => none

private def queryKPSat (idx : LocalityIndex) (o : Ontology) (namedClassSet : Std.HashSet IRI)
    (baseModel? : Option SROIQDModel) (tctx? : Option TBoxFastCtx) (modules : Std.HashMap IRI SatModule)
    (c : IRI) (profile : Bool := false) :
    Option (Bool × List (IRI × List IRI)) :=
  match tctx?.bind (fun tctx => tryDecideSubViaTBox tctx c nothing) with
  | some (true, _) => some (true, [])
  | some (false, some (comp, sigCls)) => some (false, summarizeModel comp sigCls namedClassSet)
  | some (false, none) => some (false, [])
  | none =>
    let ⟨mod, sig, prep⟩ := match modules[c]? with
      | some row => row
      | none =>
        let (mod, sig) := extractBotModuleWithIndex idx o
          (axiomSig (.subClassOf (.named c) (.named nothing)))
        ⟨mod, sig, {}⟩
    match cachedSatAttempt prep sig namedClassSet c with
    | some r => some r
    | none =>
    (decideSubWithModel mod c nothing baseModel?
        (if profile then some (Lean.toJson (c, nothing)).compress else none)).map fun (isUnsat, m?) =>
      if isUnsat then (true, [])
      else match m? with
        | some m => (false, summarizeModel m sig.cls namedClassSet)
        | none => (false, [])

private def refutedByLeftModule (satSet : Std.HashSet IRI) (sig : Sig) (a b : IRI) : Bool :=
  !sig.hasCls b && b != thing && satSet.contains a

private def kpPairModule (idx : LocalityIndex) (o : Ontology) (a b : IRI)
    (left : Ontology × Sig) : Ontology × Sig :=
  if left.2.hasCls b || b == thing || b == nothing then left
  else extractBotModuleWithIndex idx o (axiomSig (.subClassOf (.named a) (.named b)))

private def queryKPSub (idx : LocalityIndex) (o : Ontology) (namedClassSet : Std.HashSet IRI)
    (baseModel? : Option SROIQDModel) (tctx? : Option TBoxFastCtx)
    (satSet : Std.HashSet IRI) (leftModule : IRI → Ontology × Sig) (a b : IRI)
    (profilePairs : Bool := false) (mode : KPDecisionMode := .hybrid) :
    Option (Bool × List (IRI × List IRI)) :=
  let profilePair := if profilePairs then some (Lean.toJson (a, b)).compress else none
  tracePair profilePair "start" (fun _ => []) fun _ =>
    let settled := fun (path : String) (r : Option (Bool × List (IRI × List IRI))) =>
      tracePair profilePair "settled" (fun _ =>
        let outcome := match r with
          | none => "unknown" | some (true, _) => "entailed" | some (false, _) => "refuted"
        [("path", .str path), ("outcome", .str outcome)]) fun _ => r
    let answer :=
      match tctx?.bind (fun tctx => tryDecideSubViaTBox tctx a b) with
      | some (true, _) => settled "tbox_fast" (some (true, []))
      | some (false, some (comp, sigCls)) =>
        settled "tbox_fast" (some (false, summarizeModel comp sigCls namedClassSet))
      | some (false, none) => settled "tbox_fast" (some (false, []))
      | none =>
        let left := leftModule a
        if refutedByLeftModule satSet left.2 a b then
          -- The certified bottom extension preserves the witness for a and makes b empty.
          settled "locality" (some (false, []))
        else
          let (mod, sig) := kpPairModule idx o a b left
          let decide := tracePair profilePair "module" (fun _ =>
            [("axioms", Lean.toJson mod.length)]) fun _ =>
              decideSubWithModel mod a b baseModel? profilePair mode
          decide.map fun (isSub, m?) =>
            if isSub then (true, [])
            else match m? with
              | some m => (false, summarizeModel m sig.cls namedClassSet)
              | none => (false, [])
    tracePair profilePair "verdict" (fun _ =>
      let verdict := match answer with | none => "unknown" | some (sub, _) => if sub then "entailed" else "refuted"
      [("verdict", .str verdict)]) (fun _ => answer)

private def sweepKPSat (satQuery : IRI → Option (Bool × List (IRI × List IRI))) :
    List IRI → KPState → Option KPState
  | [], st => some st
  | c :: rest, st =>
    if st.unsatSet.contains c || st.satSet.contains c then
      sweepKPSat satQuery rest st
    else
      (satQuery c).bind fun (isUnsat, summary) =>
        let st' := if isUnsat then st.markUnsat c
                   else (st.markSat c).mergeSummary summary
        sweepKPSat satQuery rest st'

private theorem sweepKPSat_append (satQuery : IRI → Option (Bool × List (IRI × List IRI)))
    (front rest : List IRI) (st : KPState) :
    sweepKPSat satQuery (front ++ rest) st =
      (sweepKPSat satQuery front st).bind (sweepKPSat satQuery rest) := by
  induction front generalizing st with
  | nil => simp [sweepKPSat]
  | cons c front ih =>
    simp only [List.cons_append, sweepKPSat]
    split
    · exact ih st
    · rw [Option.bind_assoc]
      apply Option.bind_congr
      rintro ⟨isUnsat, summary⟩ _
      exact ih _

private def lookupBatchAnswer {α β : Type} [BEq α]
    (query : α → β) (answers : List (α × β)) (key : α) : β :=
  match answers.lookup key with
  | some answer => answer
  | none => query key

private theorem lookupBatchAnswer_eq {α β : Type} [BEq α] [LawfulBEq α] (workers : Nat)
    (query : α → β) (gaps : List α) :
    lookupBatchAnswer query (mapIndependent workers (fun key => (key, query key)) gaps) = query := by
  funext key
  simp only [lookupBatchAnswer, mapIndependent_eq]
  split
  · rename_i ans hans
    obtain ⟨_, _, heq, _⟩ := List.lookup_eq_some_iff.mp hans
    have hm : (key, ans) ∈ gaps.map (fun k => (k, query k)) := by simp [heq]
    obtain ⟨_, _, h⟩ := List.mem_map.mp hm
    cases h; rfl
  · rfl

private theorem lookupBatchAnswer_of_correct {α β : Type} [BEq α] [LawfulBEq α]
    (query : α → β) (answers : List (α × β)) (h : ∀ kv ∈ answers, kv.2 = query kv.1) :
    lookupBatchAnswer query answers = query := by
  funext key
  simp only [lookupBatchAnswer]
  split
  · rename_i ans hans
    obtain ⟨_, _, heq, _⟩ := List.lookup_eq_some_iff.mp hans
    have hm : (key, ans) ∈ answers := by simp [heq]
    exact h _ hm
  · rfl

private abbrev KPSubQuery := IRI → IRI → Option (Bool × List (IRI × List IRI))

/-- Share each left-hand module among the queries in the current batch. The thunks
    skip extraction for pairs answered by the TBox path and keep the cache batch-local. -/
private def prepareKPSubQuery (idx : LocalityIndex) (o : Ontology)
    (namedClassSet : Std.HashSet IRI) (baseModel? : Option SROIQDModel)
    (tctx? : Option TBoxFastCtx) (satSet : Std.HashSet IRI)
    (pairs : List (IRI × IRI)) (profilePairs : Bool := false)
    (mode : KPDecisionMode := .hybrid) : KPSubQuery :=
  let load := fun a => Thunk.mk fun _ => extractBotModuleWithIndex idx o (exprSig (.named a))
  let modules := pairs.map fun (a, _) => (a, load a)
  fun a b => queryKPSub idx o namedClassSet baseModel? tctx? satSet
    (fun a => (lookupBatchAnswer load modules a).get) a b profilePairs mode

private theorem prepareKPSubQuery_eq (idx : LocalityIndex) (o : Ontology)
    (namedClassSet : Std.HashSet IRI) (baseModel? : Option SROIQDModel)
    (tctx? : Option TBoxFastCtx) (satSet : Std.HashSet IRI) (pairs : List (IRI × IRI)) :
    prepareKPSubQuery idx o namedClassSet baseModel? tctx? satSet pairs =
      prepareKPSubQuery idx o namedClassSet baseModel? tctx? satSet [] := by
  let load := fun a => Thunk.mk fun _ => extractBotModuleWithIndex idx o (exprSig (.named a))
  have h := lookupBatchAnswer_eq 1 load (pairs.map Prod.fst)
  simp only [mapIndependent_eq, List.map_map, Function.comp_def] at h
  unfold prepareKPSubQuery
  change (fun a b => queryKPSub idx o namedClassSet baseModel? tctx? satSet
      (fun a => (lookupBatchAnswer load (List.map (fun p => (p.1, load p.1)) pairs) a).get) a b false) = _
  rw [h]
  rfl

private def sweepKPSatBatched (workers chunkSize : Nat)
    (satQuery : IRI → Option (Bool × List (IRI × List IRI))) :
    Nat → List IRI → KPState → Option KPState
  | 0, rem, st => sweepKPSat satQuery rem st
  | _ + 1, [], st => some st
  | batches + 1, c :: rest, st => do
    let (batch, pending) := (c :: rest).splitAt chunkSize
    let gaps := batch.filter fun x => !st.unsatSet.contains x && !st.satSet.contains x
    -- Compute answers before passing the lookup closure to the sweep.
    let answers := mapIndependent workers (fun c => (c, satQuery c)) gaps
    let next ← sweepKPSat (lookupBatchAnswer satQuery answers) batch st
    sweepKPSatBatched workers chunkSize satQuery batches pending next

private theorem sweepKPSatBatched_eq (workers chunkSize : Nat)
    (satQuery : IRI → Option (Bool × List (IRI × List IRI)))
    (batches : Nat) (rem : List IRI) (st : KPState) :
    sweepKPSatBatched workers chunkSize satQuery batches rem st =
      sweepKPSat satQuery rem st := by
  induction batches generalizing rem st with
  | zero => rfl
  | succ batches ih =>
    cases rem with
    | nil => simp [sweepKPSatBatched, sweepKPSat]
    | cons c rest =>
      simp only [sweepKPSatBatched, List.splitAt_eq, lookupBatchAnswer_eq]
      conv =>
        rhs
        rw [← List.take_append_drop chunkSize (c :: rest), sweepKPSat_append]
      apply Option.bind_congr
      intro next _
      exact ih _ _

private abbrev SatAnswer := Option (Bool × List (IRI × List IRI))

/-- Spawn the lookahead queries, then wait for the current batch. `noinline` keeps the
    compiler from moving the spawns after the wait. -/
@[noinline] private def startAheadThenCollect (satQuery : IRI → SatAnswer)
    (cur : List (IRI × Task SatAnswer)) (aheadKeys : List IRI) :
    List (IRI × Task SatAnswer) × List (IRI × SatAnswer) :=
  let ahead := aheadKeys.map fun x => (x, Task.spawn fun _ => satQuery x)
  (ahead, cur.map fun xt => (xt.1, xt.2.get))

/-- `sweepKPSatBatched` with one batch of lookahead: the next batch's open classes are
    queried while the current batch finishes, so one slow query no longer idles the other
    workers at the batch boundary. A lookahead query for a class that the current batch
    settles is wasted work, never a different answer. -/
private def sweepKPSatPipelined (chunkSize : Nat) (satQuery : IRI → SatAnswer) :
    Nat → List IRI → KPState → List (IRI × Task SatAnswer) → Option KPState
  | 0, rem, st, _ => sweepKPSat satQuery rem st
  | _ + 1, [], st, _ => some st
  | batches + 1, c :: rest, st, pre => do
    let (batch, pending) := (c :: rest).splitAt chunkSize
    let isOpen := fun x => !st.unsatSet.contains x && !st.satSet.contains x
    let fresh := (batch.filter isOpen).filter fun x => !pre.any (·.1 == x)
    let cur := pre ++ fresh.map fun x => (x, Task.spawn fun _ => satQuery x)
    let (ahead, answers) := startAheadThenCollect satQuery cur ((pending.take chunkSize).filter isOpen)
    let next ← sweepKPSat (lookupBatchAnswer satQuery answers) batch st
    sweepKPSatPipelined chunkSize satQuery batches pending next ahead

private theorem sweepKPSatPipelined_eq (chunkSize : Nat) (satQuery : IRI → SatAnswer)
    (batches : Nat) :
    ∀ (rem : List IRI) (st : KPState) (pre : List (IRI × Task SatAnswer)),
      (∀ xt ∈ pre, xt.2.get = satQuery xt.1) →
      sweepKPSatPipelined chunkSize satQuery batches rem st pre = sweepKPSat satQuery rem st := by
  induction batches with
  | zero => intro rem st pre _; rfl
  | succ batches ih =>
    intro rem st pre hpre
    cases rem with
    | nil => simp [sweepKPSatPipelined, sweepKPSat]
    | cons c rest =>
      simp only [sweepKPSatPipelined, List.splitAt_eq, startAheadThenCollect]
      rw [lookupBatchAnswer_of_correct satQuery _ (by
        intro kv hkv
        obtain ⟨xt, hxt, rfl⟩ := List.mem_map.mp hkv
        rcases List.mem_append.mp hxt with h | h
        · exact hpre xt h
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h; rfl)]
      conv =>
        rhs
        rw [← List.take_append_drop chunkSize (c :: rest), sweepKPSat_append]
      apply Option.bind_congr
      intro next _
      apply ih
      intro xt hxt
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hxt
      rfl

private def sweepKPSatParallel (workers : Nat)
    (satQuery : IRI → Option (Bool × List (IRI × List IRI)))
    (rem : List IRI) (st : KPState) : Option KPState :=
  if workers ≤ 1 then sweepKPSat satQuery rem st
  else
    let chunkSize := max (workers * 4) 32
    sweepKPSatPipelined chunkSize satQuery ((rem.length + chunkSize - 1) / chunkSize) rem st []

private theorem sweepKPSatParallel_eq (workers : Nat)
    (satQuery : IRI → Option (Bool × List (IRI × List IRI)))
    (rem : List IRI) (st : KPState) :
    sweepKPSatParallel workers satQuery rem st = sweepKPSat satQuery rem st := by
  unfold sweepKPSatParallel
  split
  · rfl
  · exact sweepKPSatPipelined_eq _ _ _ _ _ _ (fun _ h => nomatch h)

private def verifyKPPairs (query : IRI → IRI → Option (Bool × List (IRI × List IRI))) :
    List (IRI × IRI) → KPState → Option KPState
  | [], st => some st
  | (a, b) :: rest, st =>
    if st.isPairDecided a b then
      verifyKPPairs query rest st
    else
      (query a b).bind fun (isSub, summary) =>
        let st' := if isSub then st.addTrue a b
                   else (st.addFalse a b).mergeSummary summary
        verifyKPPairs query rest st'

private def evaluateKPPairs (workers : Nat) (query : KPSubQuery) (pairs : List (IRI × IRI)) :
    List ((IRI × IRI) × Option (Bool × List (IRI × List IRI))) :=
  let run := fun (a, b) => ((a, b), query a b)
  if workers ≤ 1 then pairs.map run else mapDynamic run pairs

private theorem evaluateKPPairs_eq_map (workers : Nat) (query : KPSubQuery)
    (pairs : List (IRI × IRI)) :
    evaluateKPPairs workers query pairs = pairs.map (fun (a, b) => ((a, b), query a b)) := by
  unfold evaluateKPPairs
  split <;> simp only [mapDynamic_eq]

-- Spawn the independent full decisions up front. During replay, a result is only
-- awaited if the pair still lacks evidence, so an unnecessary task need not finish.
private def verifyKPPairsDispatched (workers : Nat) (query : KPSubQuery)
    (dispatch replay : List (IRI × IRI)) (st : KPState) : Option KPState :=
  if workers ≤ 1 then verifyKPPairs query replay st
  else
    let start := fun (a, b) => Task.spawn fun _ => query a b
    let tasks := dispatch.map fun pair => (pair, start pair)
    verifyKPPairs (fun a b => (lookupBatchAnswer start tasks (a, b)).get) replay st

private theorem verifyKPPairs_dispatched_eq (workers : Nat) (query : KPSubQuery)
    (dispatch replay : List (IRI × IRI)) (st : KPState) :
    verifyKPPairsDispatched workers query dispatch replay st = verifyKPPairs query replay st := by
  unfold verifyKPPairsDispatched
  split
  · rfl
  · let start := fun (p : IRI × IRI) => Task.spawn fun _ => query p.1 p.2
    have h := lookupBatchAnswer_eq 1 start dispatch
    simp only [mapIndependent_eq] at h
    have hquery : (fun a b => (lookupBatchAnswer start
        (dispatch.map (fun pair => (pair, start pair))) (a, b)).get) = query := by
      funext a b
      rw [h]
      rfl
    exact congrArg (fun q => verifyKPPairs q replay st) hquery

private theorem verifyKPPairs_append (query : KPSubQuery) (front rest : List (IRI × IRI))
    (st : KPState) :
    verifyKPPairs query (front ++ rest) st =
      (verifyKPPairs query front st).bind (verifyKPPairs query rest) := by
  induction front generalizing st with
  | nil => rfl
  | cons pair front ih =>
    obtain ⟨a, b⟩ := pair
    simp only [List.cons_append, verifyKPPairs]
    split
    · exact ih st
    · rw [Option.bind_assoc]
      apply Option.bind_congr
      rintro ⟨isSub, summary⟩ _
      exact ih _

/-- Start only the next wave of full decisions. Countermodels from that wave enter the
    traversal before later waves are dispatched, so settled pairs need no task. -/
private def verifyKPPairsInWaves (workers : Nat) (query : KPSubQuery) (profile : Bool) :
    Nat → List (IRI × IRI) → KPState → Option KPState
  | 0, rem, st => verifyKPPairs query rem st
  | _ + 1, [], st => some st
  | waves + 1, p :: rest, st => do
    let (wave, pending) := (p :: rest).splitAt workers
    let dispatch := wave.filter fun (a, b) => !st.isPairDecided a b
    let dispatch := if profile then
        let refuted := wave.countP fun (a, b) =>
          st.isPairDecided a b && !(st.knownSups.getD a {}).contains b
        Observability.profileLine s!"sabrina-exact-wave scheduled={dispatch.length} replay_refuted={refuted} skipped={wave.length - dispatch.length}"
          fun _ => dispatch
      else dispatch
    let next ← verifyKPPairsDispatched workers query dispatch wave st
    verifyKPPairsInWaves workers query profile waves pending next

private theorem verifyKPPairsInWaves_eq (workers : Nat) (query : KPSubQuery) (waves : Nat)
    (pairs : List (IRI × IRI)) (st : KPState) :
    verifyKPPairsInWaves workers query false waves pairs st = verifyKPPairs query pairs st := by
  induction waves generalizing pairs st with
  | zero => rfl
  | succ waves ih =>
    cases pairs with
    | nil => rfl
    | cons p rest =>
      simp only [verifyKPPairsInWaves, List.splitAt_eq, Bool.false_eq_true, ↓reduceIte,
        verifyKPPairs_dispatched_eq]
      conv =>
        rhs
        rw [← List.take_append_drop workers (p :: rest), verifyKPPairs_append]
      apply Option.bind_congr
      intro next _
      exact ih _ _

/-- Give every unresolved pair a finite attempt and replay checked evidence. Only gaps
    that still lack evidence enter the full decision path. Submit the full queries by
    module size and keep replay order independent of when their tasks finish. -/
private def verifyKPPairsDeferred (workers : Nat)
    (prepareBounded prepareExact : List (IRI × IRI) → KPSubQuery)
    (cost : (IRI × IRI) → Nat) (pairs : List (IRI × IRI)) (st : KPState)
    (profilePairs : Bool) : Option KPState :=
  let gaps := pairs.filter fun (a, b) => !st.isPairDecided a b
  let bounded := evaluateKPPairs workers (prepareBounded gaps) gaps
  let ready := bounded.foldl (fun st ((a, b), ans) =>
    match ans with
    | none => st
    | some (true, _) => if st.isPairDecided a b then st else st.addTrue a b
    | some (false, summary) => (st.addFalse a b).mergeSummary summary) st
  let pending := gaps.filter fun (a, b) => !ready.isPairDecided a b
  let pending := if profilePairs then
    let raw := bounded.foldl (fun st ((a, b), ans) =>
      match ans with
      | none => st
      | some (true, _) => st.addTrue a b
      | some (false, _) => st.addFalse a b) st
    let refuted := gaps.countP fun (a, b) => !raw.isPairDecided a b && ready.isPairDecided a b
    Observability.profileLine s!"sabrina-stage pair-deferred {gaps.length} {pending.length} replay_refuted={refuted}"
      fun _ => pending
    else pending
  let scored := pending.map fun pair => (pair, cost pair)
  let dispatch := (scored.mergeSort (fun p q => p.2 ≤ q.2)).map Prod.fst
  let query := prepareExact pending
  if workers ≤ 1 then verifyKPPairs query dispatch ready
  else verifyKPPairsInWaves workers query profilePairs
    ((dispatch.length + workers - 1) / workers) dispatch ready

private theorem verifyKPPairsDeferred_workers_eq (workers : Nat)
    (bounded exactQuery : List (IRI × IRI) → KPSubQuery)
    (cost : (IRI × IRI) → Nat) (pairs : List (IRI × IRI)) (st : KPState) :
    verifyKPPairsDeferred workers bounded exactQuery cost pairs st false =
      verifyKPPairsDeferred 1 bounded exactQuery cost pairs st false := by
  simp only [verifyKPPairsDeferred, evaluateKPPairs_eq_map, verifyKPPairsInWaves_eq]
  split <;> rfl

/-- Build the `ClassHierarchy` from the finalized `KPState` in `O(|C| · deg²)` without
    scanning `|C|²` pairs. -/
private def buildHierarchyFromKP (namedClasses : List IRI) (st : KPState) : ClassHierarchy := Id.run do
  let unsat := namedClasses.filter fun c => c == nothing || st.unsatSet.contains c
  let unsatSet : Std.HashSet IRI := unsat.foldl (fun s c => s.insert c) {}
  let satClasses := namedClasses.filter fun c => !unsatSet.contains c
  let mut subsArr : Array (IRI × IRI) := #[]
  for a in namedClasses do
    if unsatSet.contains a then
      for b in namedClasses do
        subsArr := subsArr.push (a, b)
    else
      let ks := st.knownSups.getD a {}
      for b in ks do
        subsArr := subsArr.push (a, b)
  let mut seenEq : Std.HashSet IRI := {}
  let mut eqGroups : Array (List IRI) := #[]
  for c in satClasses do
    if !seenEq.contains c then
      let ksC := st.knownSups.getD c {}
      let grp := ksC.toList.filter fun d =>
        !unsatSet.contains d && (st.knownSups.getD d {}).contains c
      let grp' := if grp.contains c then grp else c :: grp
      for d in grp' do
        seenEq := seenEq.insert d
      eqGroups := eqGroups.push grp'
  let mut dpArr : Array (IRI × List IRI) := #[]
  for c in satClasses do
    let ksC := st.knownSups.getD c {}
    let strictSups := ksC.toList.filter fun p =>
      p != c && !unsatSet.contains p && !(st.knownSups.getD p {}).contains c
    let direct := strictSups.filter fun p =>
      !strictSups.any fun mid =>
        mid != p && (st.knownSups.getD mid {}).contains p && !(st.knownSups.getD p {}).contains mid
    let parents := if direct.isEmpty then [thing] else direct
    dpArr := dpArr.push (c, parents)
  return {
    consistent := true
    classes := namedClasses
    unsatisfiable := unsat
    subsumptions := subsArr.toList
    equivalences := eqGroups.toList
    directParents := dpArr.toList
  }

/-- Sort classes leaves-first (fewest known subclasses first) so satisfiability checks on
    specific classes simultaneously certify all their superclasses via upward propagation
    and verified model harvesting. -/
private def orderLeavesFirst (namedClasses : List IRI) (st : KPState) : List IRI :=
  let arr := namedClasses.toArray.map fun c => ((st.knownSubs.getD c {}).size, c)
  let sorted := arr.qsort fun a b => a.1 < b.1
  sorted.toList.map Prod.snd

/-- Graft a component seeded with `seed` onto the base ABox model and check it; on failure
    split the seeds and retry the halves (down to four classes), so one class that breaks a
    batch no longer sends the whole batch back to per-class satisfiability queries. -/
private def graftSeedsSplit (p core : Problem) (base : SROIQDModel) :
    Nat → List IRI → List SROIQDModel
  | 0, _ => []
  | fuel + 1, seed =>
    let attempt := (proposeSeededCanonicalModel core (seed.map Concept.atom)).bind fun comp =>
      let m := addNominalEdges p (appendModelComponent base comp.val) (base.graph.additionalWorlds + 1)
      if checkModel p m then some m else none
    match attempt with
    | some m => [m]
    | none =>
      if seed.length ≤ 4 then []
      else
        let (l, r) := seed.splitAt (seed.length / 2)
        let right := Task.spawn fun () => graftSeedsSplit p core base fuel r
        graftSeedsSplit p core base fuel l ++ right.get

/-- Try to cover many classes in each checked model. When a verified base ABox model is
    available on a larger ABox, build lightweight TBox-only components via
    `counterWithoutIndividuals` and kernel-verify them appended onto the base model.
    A failed batch is split and retried (`graftSeedsSplit`); classes still uncovered go
    to the ordinary satisfiability sweep. -/
private def seedKPFromBatchModels (o : Ontology) (namedClasses : List IRI)
    (namedClassSet : Std.HashSet IRI) (numWorkers : Nat) (order : List IRI)
    (baseModel? : Option SROIQDModel) (st : KPState) : KPState :=
  if o.length > 10000 then st
  else
  let gaps := (order.filter fun c => !st.satSet.contains c && !st.unsatSet.contains c).toArray
  let batchSize := 64
  if gaps.size < batchSize then st
  else
    match normalizeWithDefs o with
    | none => st
    | some (_, p) =>
      if p.root != .top || !canHarvestStandardModel p || !checkTableauRolesOkFast p then st
      else
        let batches := List.range ((gaps.size + batchSize - 1) / batchSize)
        match baseModel? with
        | some base =>
          if p.classAssertions.length ≥ 64 then
            let core := counterWithoutIndividuals p
            let checks? := extractNomRightChecks p
            -- Phase 1: the O(component) nominal check (`checkNomRightOnComponent`).
            let phase1 := mapIndependent numWorkers (fun i =>
              let seed := (gaps.extract (i * batchSize) ((i + 1) * batchSize)).toList
              let comp? := (proposeSeededCanonicalModel core (seed.map Concept.atom)).map Subtype.val
              match checks?, comp? with
              | some checks, some comp =>
                if checkNomRightOnComponent checks comp then (some comp, []) else (none, seed)
              | _, _ => (none, seed)) batches
            let st1 := (mapIndependent numWorkers (fun m => summarizeModel m namedClasses namedClassSet)
              (phase1.filterMap (·.1))).foldl (fun acc summary => acc.mergeSummary summary) st
            -- Phase 2: when many classes of rejected batches are still uncovered, full checks of
            -- repaired grafts with splitting; one task per batch, since costs are uneven. A few
            -- leftover classes are cheaper as ordinary satisfiability queries.
            let rest := ((phase1.flatMap (·.2)).filter fun c =>
              !st1.satSet.contains c && !st1.unsatSet.contains c).toArray
            if rest.size < 4 * batchSize then st1
            else
              let batches2 := List.range ((rest.size + batchSize - 1) / batchSize)
              let verified := (mapDynamic (fun i =>
                graftSeedsSplit p core base 5 (rest.extract (i * batchSize) ((i + 1) * batchSize)).toList)
                batches2).flatten
              (mapIndependent numWorkers (fun m => summarizeModel m namedClasses namedClassSet) verified).foldl
                (fun acc summary => acc.mergeSummary summary) st1
          else
            let summaries := mapIndependent numWorkers (fun i =>
              let seed := (gaps.extract (i * batchSize) ((i + 1) * batchSize)).toList
              match proposeSeededCanonicalModel p (seed.map Concept.atom) with
              | some m => summarizeModel m.val namedClasses namedClassSet
              | none => []) batches
            summaries.foldl (fun acc summary => acc.mergeSummary summary) st
        | none =>
          let summaries := mapIndependent numWorkers (fun i =>
            let seed := (gaps.extract (i * batchSize) ((i + 1) * batchSize)).toList
            match proposeSeededCanonicalModel p (seed.map Concept.atom) with
            | some m => summarizeModel m.val namedClasses namedClassSet
            | none => []) batches
          summaries.foldl (fun acc summary => acc.mergeSummary summary) st

/-- Collect the exact remaining `(a, b)` candidates where `b ∈ P(a) \ K(a)` across all
    satisfiable named classes. -/
private def collectKPCandidates (namedClasses : List IRI) (st : KPState) : List (IRI × IRI) := Id.run do
  let mut out : Array (IRI × IRI) := #[]
  for a in namedClasses do
    if a != nothing && !st.unsatSet.contains a then
      let ps := (st.possSups.getD a none).getD namedClasses
      let ks := st.knownSups.getD a {}
      for b in ps do
        if b != a && b != thing && b != nothing && !st.unsatSet.contains b &&
            !ks.contains b && !st.knownFalse.contains (a, b) then
          out := out.push (a, b)
  return out.toList

/-- Try a separate singleton for each declaration-only class. Harvest the witnesses only
    if this model satisfies the whole ontology, including any constraints on its domain. -/
private def seedDeclarationWitnesses (o : Ontology) (idx : LocalityIndex)
    (namedClasses : List IRI) (numWorkers : Nat) (st : KPState) : KPState := Id.run do
  let fresh := namedClasses.filter fun c =>
    c != thing && c != nothing && !idx.clsIdx.contains c &&
    !st.satSet.contains c && !st.unsatSet.contains c
  if fresh.isEmpty then return st
  let classes := fresh.toArray
  let mut clsNodes : Std.HashMap IRI (Array Nat) := {}
  for i in [:classes.size] do
    clsNodes := clsNodes.insert classes[i]! #[i]
  let model : HornCB.CBCanonicalModel := {
    numNodes := classes.size
    nodeClasses := classes.map fun c => ({} : Std.HashSet IRI).insert c
    outAdj := Array.replicate classes.size {}
    inAdj := Array.replicate classes.size {}
    clsNodes := clsNodes
  }
  if HornCB.checkCBCanonicalModel o model numWorkers then
    return st.mergeSummary (fresh.map fun c => (c, [c]))
  return st

private def profileKPLocality (idx : LocalityIndex) (o : Ontology) (satSet : Std.HashSet IRI)
    (pairs : List (IRI × IRI)) (finish : Unit → Option ClassHierarchy) : Option ClassHierarchy :=
  let (modules, eligible, lines) := pairs.foldl
    (init := (({} : Std.HashMap IRI (Nat × Sig)), 0, (#[] : Array Lean.Json)))
    fun (modules, eligible, lines) (a, b) =>
      let ((axioms, sig), modules) := match modules[a]? with
        | some summary => (summary, modules)
        | none =>
          let (m, sig) := extractBotModuleWithIndex idx o (exprSig (.named a))
          let summary := (m.length, sig)
          (summary, modules.insert a summary)
      let refuted := refutedByLeftModule satSet sig a b
      let entry := Lean.Json.mkObj
        [("lhs", Lean.toJson a), ("rhs", Lean.toJson b), ("module_axioms", Lean.toJson axioms),
         ("lhs_satisfiable", Lean.toJson (satSet.contains a)), ("rhs_in_signature", Lean.toJson (sig.hasCls b)),
         ("locality_refutes", Lean.toJson refuted)]
      (modules, eligible + if refuted then 1 else 0, lines.push entry)
  Observability.profileLine (s!"sabrina-pair-locality-summary {pairs.length} {modules.size} {eligible}\n" ++
    String.intercalate "\n" (lines.toList.map fun line => "sabrina-pair-locality " ++ line.compress)) finish

/-- Print the final status of every initial candidate. Joined with the `start` events,
    this shows which candidates were settled without a query and by which kind of fact. -/
private def traceCandidateOutcomes {α : Type} (cands : List (IRI × IRI)) (st : KPState)
    (finish : Unit → α) : α :=
  let lines := cands.map fun (a, b) =>
    let status :=
      if (st.knownSups.getD a {}).contains b then "entailed"
      else if st.knownFalse.contains (a, b) then "refuted_known_false"
      else match st.possSups.getD a none with
        | some ps => if ps.contains b then "undecided" else "refuted_possible"
        | none => "undecided"
    "sabrina-pair-outcome " ++ (Lean.Json.mkObj
      [("pair", Lean.toJson (a, b)), ("status", .str status)]).compress
  Observability.profileLine (String.intercalate "\n" lines) finish

/-- Smallest left module routed through checked module-model pair tests before exact search.
    Small modules also stall the exact tableau (ORE 11064: 32–400 axioms), and every
    graft is accepted only after `checkCBCanonicalModel`, so no size is unsafe. -/
private def cachedPairMinModule : Nat := 0

private def classifyEnhancedRuntimeCore (o : Ontology) (namedClasses : List IRI)
    (numWorkers : Nat) (initModel? : Option SROIQDModel) (profilePairs : Bool)
    (sat? : Option SatSeedResult := none) : Option ClassHierarchy :=
  let idx := LocalityIndex.build o
  let idx := if profilePairs then Observability.profileLine s!"sabrina-stage locality-index {o.length}" fun _ => idx else idx
  let satCertConsistent : Bool := match sat? with
    | some sat => sat.certified && !sat.nonCritical.isEmpty
    | none => false
  let consistent? : Option Bool :=
    if initModel?.isSome || satCertConsistent then some true
    else fastConsistencyCheck (extractBotModuleWithIndex idx o Sig.empty).1
  consistent?.bind fun consistent =>
    if !consistent then
      some {
        consistent := false
        classes := namedClasses
        unsatisfiable := namedClasses
        subsumptions := []
        equivalences := []
        directParents := []
      }
    else
      let namedClassSet : Std.HashSet IRI := namedClasses.foldl (fun s c => s.insert c) {}
      let skipHornCB : Bool := match sat? with
        | some sat => sat.certified && sat.criticalCount * 4 ≤ namedClasses.length
        | none => false
      let (cb, cbPartialSummary) :=
        if skipHornCB then ({ subs := [], unsats := [], isPureHornSHIQ := false, verified := true }, [])
        else HornCB.runHornCBWithPartialModel o idx namedClasses namedClassSet numWorkers
      let stage := fun {α : Type} (name : String) (x : α) =>
        if profilePairs then Observability.profileLine s!"sabrina-stage {name}" fun _ => x else x
      let cb := stage "fastcb" cb
      let st0 := seedDeclarationWitnesses o idx namedClasses numWorkers
        ((KPState.init o namedClasses namedClassSet cb.subs cb.unsats sat?).mergeSummary cbPartialSummary)
      let stInit := match initModel? with
        | some m0 => st0.mergeSummary (summarizeModel m0 namedClasses namedClassSet)
        | none => st0
      let satOrder := orderLeavesFirst namedClasses stInit
      let tctx? : Option TBoxFastCtx := match initModel? with
        | some _ => (normalizeWithDefs o).bind fun (_, p) => buildTBoxFastCtx o p
        | none => none
      let _st0 := stage "seed-declarations" st0
      let stSeeded := seedKPFromBatchModels o namedClasses namedClassSet numWorkers satOrder initModel? stInit
      let stSeeded := stage "seed-batch-models" stSeeded
      let (satModules, completionPool) :=
        prepareSatModules { budget := o.length } idx o stSeeded satOrder
      let satModules := traceModulePool profilePairs "sat" completionPool satModules
      let satQuery := fun c =>
        queryKPSat idx o namedClassSet initModel? tctx? satModules c profilePairs
      let satQuery := if !profilePairs then satQuery else fun c =>
        Observability.profileLine s!"sabrina-sat-start {c}" fun _ =>
          let r := satQuery c
          Observability.profileLine s!"sabrina-sat-done {c} {match r with | none => "unknown" | some (u, _) => if u then "unsat" else "sat"}" fun _ => r
      (sweepKPSatParallel numWorkers satQuery satOrder stSeeded).bind fun st1 =>
        let st1 := stage "sat-sweep" st1
        let cands := collectKPCandidates namedClasses st1
        -- Refute residual candidates with checked models of a Horn encoding of `a ⊓ ¬b`
        -- before any exact pair query. One saturation serves all candidates of one `a`.
        let groups : List (IRI × List IRI) := Id.run do
          let mut byLhs : Std.HashMap IRI (Array IRI) := {}
          let mut order : Array IRI := #[]
          for (a, b) in cands do
            if !byLhs.contains a then order := order.push a
            byLhs := byLhs.alter a (fun o => some ((o.getD #[]).push b))
          return order.toList.map fun a => (a, (byLhs.getD a #[]).toList)
        let supsOf := fun (c : IRI) => st1.knownSups.getD c {}
        -- Skip pairs that left-module locality already refutes, and only run NegRefute
        -- on left-modules of at least `cachedPairMinModule` axioms.
        let groups := groups.filterMap fun (a, bs) =>
          let (leftMod, leftSig) := extractBotModuleWithIndex idx o (exprSig (.named a))
          if leftMod.length < cachedPairMinModule then none
          else
            match bs.filter (!refutedByLeftModule st1.satSet leftSig a ·) with
            | [] => none
            | bs' => some (a, bs')
        let groups := stage s!"neg-groups {groups.length}" groups
        let candidateLefts : Std.HashSet IRI := cands.foldl (fun set (a, _) => set.insert a) {}
        let moduleJobs := groupCompletionModules idx o groups
        let moduleJobs := stage s!"completion-modules {moduleJobs.length}" moduleJobs
        -- A checked model can settle several candidates before the traversal reaches exact search.
        -- T: one global completion graph for every module. Sound (`CompletionCache.restrict`),
        -- but off for now: roots that need the untrusted repair still rebuild the whole graph,
        -- which makes Uberon's class completion slower than per-module graphs.
        let global? := if useGlobalCompletionGraph && moduleJobs.length ≥ 2 then
            HornCB.CompletionCache.build o numWorkers else none
        let global? := if profilePairs then
            Observability.profileLine s!"sabrina-global-graph built={global?.isSome} nodes={global?.map (·.model.numNodes)}" fun _ => global?
          else global?
        let stageResults := runModuleGroups profilePairs completionPool moduleJobs global?
          (fun mod prep (a, bs, i, sig) => (Id.run do
            let negFallback := fun (bs : List IRI) =>
              if bs.isEmpty then [] else (HornCB.negRefuteBatch o idx supsOf (i + 1) (bs.map (a, ·))).1
            let labels := prep.labels a
            let saturated := HornCB.NonHorn.namedConsequencesFrom labels bs
            let deterministic := saturated.map (a, ·)
            let bs := bs.filter (!saturated.contains ·)
            let deterministic := if profilePairs then
                Observability.profileLine s!"sabrina-group-saturation {(Lean.toJson a).compress} entailed={saturated.length}"
                  fun _ => deterministic
              else deterministic
            if bs.isEmpty then return { entailed := deterministic }
            let cache? := prep.graph.get
            let cache? := if profilePairs then
                Observability.profileLine s!"sabrina-group {(Lean.toJson a).compress} module={mod.length} cb_model={cache?.isSome}" fun _ => cache?
              else cache?
            let some cache := cache?
              | let entries := negFallback bs
                return {
                  entailed := deterministic, ownWitnesses := entries, refutedByMulti := entries.length
                  openTargets := bs.filter (fun b => !entries.any fun (_, cls) => !cls.contains b)
                }
            let mut entailed : List (IRI × IRI) := deterministic
            let mut roots : List (HornCB.CheckedCompletionRoot mod) := []
            let seed := cache.prepareClass a labels
            let mut unknown : List IRI := []
            let refutedNow := fun (roots : List (HornCB.CheckedCompletionRoot mod)) (b : IRI) =>
              b != thing && roots.any fun root => !root.labels.contains b
            -- Pseudo-model merging: `a`'s pseudo-model merged into the checked cache, no search.
            if let some root := seed.mergeRefute bs then roots := [root]
            let byMerge := (bs.filter (refutedNow roots)).length
            if bs.any (!refutedNow roots ·) then
              if let some root := seed.saturatedModel then
                roots := root :: roots
            let byGraph := (bs.filter (refutedNow roots)).length - byMerge
            -- The cached tableau on `a` alone, escalated once: it can need thousands of steps
            -- before its forest opens (Uberon `UBERON_0012132`).
            if bs.any (!refutedNow roots ·) then
              match cache.classCheck a 400 with
              | .refuted root => roots := root :: roots
              | .entailed => pure ()
              | .unknown =>
                let out := cache.classCheck a 3000
                let out := if profilePairs then
                    Observability.profileLine s!"sabrina-group-escalate {(Lean.toJson a).compress} {match out with | .refuted _ => "refuted" | .entailed => "entailed" | .unknown => "unknown"}" fun _ => out
                  else out
                if let .refuted root := out then roots := root :: roots
            let byClass := (bs.filter (refutedNow roots)).length
            -- One test excluding all remaining candidates at once.
            let rest := bs.filter fun b => !refutedNow roots b
            if let .refuted root := cache.multiCheck a rest then
              roots := root :: roots
            let byMulti := (bs.filter (refutedNow roots)).length - byClass
            let mut byAtMost := 0
            for b in bs do
              if refutedNow roots b then continue
              -- The qualified at-most rule: extra successors refute `b ≡ D ⊓ ≤n r.Y`.
              if let some root := seed.atMostRefute b then
                roots := root :: roots
                byAtMost := byAtMost + 1
                continue
              -- The witness-merging rule: merged successors refute `b ≡ D ⊓ ≥n r.Y`.
              if let some root := seed.atLeastRefute b then
                roots := root :: roots
                byAtMost := byAtMost + 1
                continue
              match cache.pairCheck a b with
              | .entailed => entailed := (a, b) :: entailed
              | .refuted root => roots := root :: roots
              | .unknown =>
                -- Any skip rule is sound for refutations. When `b` is defined with a qualified
                -- at-least restriction, retry reusing witnesses even where they count towards
                -- the negated restriction, keeping only a proof.
                let definedWithMin := mod.any fun ax => match ax with
                  | .equivalentClasses [.named x, rhs] | .equivalentClasses [rhs, .named x] =>
                    x == b && hasQualifiedAtLeast rhs
                  | _ => false
                if !definedWithMin then unknown := b :: unknown else
                match cache.pairCheck a b (countMax := false) with
                | .entailed => entailed := (a, b) :: entailed
                | .refuted root => roots := root :: roots
                | .unknown => unknown := b :: unknown
            let open_ := unknown.filter fun b => !refutedNow roots b
            let open_ := if profilePairs then
                Observability.profileLine s!"sabrina-group-done {(Lean.toJson a).compress} candidates={bs.length} by_merge={byMerge} by_graph={byGraph} by_atmost={byAtMost} open={open_.length}" fun _ => open_
              else open_
            return {
              entailed := entailed
              ownWitnesses := roots.map fun (root : HornCB.CheckedCompletionRoot mod) => (a, thing :: root.labels)
              sharedWitnesses := summarizeCompletionRoots sig candidateLefts a roots
              openTargets := open_
              refutedByClass := byClass
              refutedByMulti := byMulti
            } : CompletionGroupResult))
        let ownEvidence := stageResults.foldl (fun (st : KPState) r =>
          (r.entailed.foldl (fun (st : KPState) (a, b) => st.addTrue a b) st).mergeSummary r.ownWitnesses) st1
        let shareEvidence := fun _ : Unit =>
          stageResults.foldl (fun (st : KPState) r => st.mergeSummary r.sharedWitnesses) ownEvidence
        let st1 := if profilePairs then
            let replayed := Lean.profileit "sabrina-completion-replay"
              (Lean.profiler.threshold.set (Lean.profiler.set {} true) 0) shareEvidence
            let additional := cands.countP fun (a, b) =>
              !ownEvidence.isPairDecided a b && replayed.isPairDecided a b
            let projections := (stageResults.map fun r => r.sharedWitnesses.length).sum
            Observability.profileLine s!"sabrina-completion-replay additional={additional} projections={projections}"
              fun _ => replayed
          else shareEvidence ()
        let st1 := if profilePairs then
            let unknown := (groups.zip stageResults).flatMap fun ((a, _), r) =>
              r.openTargets.map (a, ·)
            let byClass := (stageResults.map (·.refutedByClass)).sum
            let worlds := (stageResults.map fun r => r.ownWitnesses.length).sum
            let multi := (stageResults.map (·.refutedByMulti)).sum
            let summary := s!"sabrina-class-completion {groups.length} {cands.length} entailed={(stageResults.map (·.entailed.length)).sum} by_class={byClass} by_multi={multi} cached_worlds={worlds} open={unknown.length}"
            let lines := unknown.map fun pair => s!"sabrina-cached-unknown {(Lean.toJson pair).compress}"
            Observability.profileLine (String.intercalate "\n" (summary :: lines)) fun _ => st1
          else st1
        let finish := fun _ : Unit =>
          let prepare := fun mode pairs =>
            prepareKPSubQuery idx o namedClassSet initModel? tctx? st1.satSet pairs profilePairs mode
          let cost := fun (a, b) =>
            let left := extractBotModuleWithIndex idx o (exprSig (.named a))
            (kpPairModule idx o a b left).1.length
          (verifyKPPairsDeferred numWorkers (prepare (.finite 96)) (prepare .full) cost
              cands st1 profilePairs).map fun st =>
            if profilePairs then
              traceCandidateOutcomes cands st fun _ => buildHierarchyFromKP namedClasses st
            else buildHierarchyFromKP namedClasses st
        if profilePairs then
          Observability.profileLine s!"sabrina-pair-inventory {cands.length}" fun _ =>
            profileKPLocality idx o st1.satSet cands finish
        else finish ()

private def collectOutputClasses (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (auxiliaryClass? : Option IRI) : List IRI :=
  let classes := collectNamedClasses o decls
  match auxiliaryClass? with
  | none => classes
  | some aux => classes.filter (· != aux)

/-- Fast hybrid runtime TBox classifier reusing an optional already-verified full model `initModel?`.
    `auxiliaryClass?` restricts the output signature. Its axioms still participate in reasoning.
    1. Pure $\mathcal{EL}^{++}$ ontologies: parallel integer-interned single-model
       `ParallelEL.classifyParallelELToHierarchy` (falling back to `classifyELSinglePass`
       only if built-in top/bottom object properties appear).
    2. General $\mathcal{SROIQ}(\mathcal{D})$ ontologies: pre-built `ModuleExtraction.LocalityIndex`,
       told subsumers + transitive closure, initial verified-model seeding, parallel
       sat/unsat sweep with per-module countermodel harvesting, downward told-disjointness
       closure, and parallel Enhanced Traversal with per-pair countermodel harvesting.
    `strategy` selects which of these engines may run and their parameters (`Strategy`); the
    Enhanced Traversal tableau always remains as the complete final fallback. -/
def classifyOntologyFastWithModelRuntime (o : Ontology)
    (decls : List FunctionalSyntax.EntityDecl := [])
    (numWorkers : Nat := 8) (initModel? : Option SROIQDModel := none)
    (auxiliaryClass? : Option IRI := none) (profilePairs : Bool := false)
    (strategy : Strategy := {}) :
    Option ClassHierarchy :=
  let namedClasses := collectOutputClasses o decls auxiliaryClass?
  let fp := profileOntology o
  let enhanced := fun (sat? : Option SatSeedResult) =>
    let m0? := match initModel? with
      | some m => some m
      | none =>
        if o.length > strategy.modelSeedMaxAxioms then none
        else (proposeVerifiedModel o).map Prod.fst
    Observability.timed "pipeline.tableau"
      (fun _ => classifyEnhancedRuntimeCore o namedClasses numWorkers m0? profilePairs sat?)
      (fun r => [("answered", .bool r.isSome)])
  if fp.leastFragment == .el && strategy.useParallelEL then
    match normalizeEL o with
    | some elAxs =>
      if checkELRegular elAxs then
        match Observability.timed "pipeline.parallel_el"
            (fun _ => ParallelEL.classifyParallelELToHierarchy elAxs namedClasses numWorkers)
            (fun r => [("answered", .bool r.isSome)]) with
        | some h => some h
        | none =>
          match classifyELSinglePass elAxs namedClasses with
          | some h => some h
          | none => enhanced none
      else enhanced none
    | none => enhanced none
  else
    if initModel?.isNone then
      match (if strategy.useCoupled then
          Observability.timed "pipeline.coupled" (fun _ => classifyCoupledTraced o namedClasses numWorkers strategy.coupled)
            (fun r => [("answered", .bool r.isSome)])
        else none) with
      | some h => some h
      | none =>
        let sat? := if strategy.useSaturation then
            Observability.timed "pipeline.saturation" (fun _ => analyzeSaturation o namedClasses)
              (fun r => [("pure", .bool (r.bind (·.pureHierarchy?)).isSome)])
          else none
        match sat?.bind (·.pureHierarchy?) with
        | some h => some h
        | none =>
          let tryHornCB := strategy.useHorn && match sat? with
            | some sat => !(sat.certified &&
                sat.criticalCount * strategy.hornCriticalRatio ≤ namedClasses.length)
            | none => true
          if tryHornCB then
            match Observability.timed "pipeline.horn" (fun _ => HornCB.classifyHornCB o namedClasses numWorkers)
                (fun r => [("answered", .bool r.isSome)]) with
            | some h => some h
            | none => enhanced sat?
          else enhanced sat?
    else enhanced none

def classifyOntologyFastRuntime (o : Ontology) (decls : List FunctionalSyntax.EntityDecl := [])
    (numWorkers : Nat := 8) (auxiliaryClass? : Option IRI := none) (profilePairs : Bool := false)
    (strategy : Strategy := {}) :
    Option ClassHierarchy :=
  classifyOntologyFastWithModelRuntime o decls numWorkers none auxiliaryClass? profilePairs strategy

/-- Start directly with the locality classifier for an already lowered rule
    set. A single global model proposal can be expensive on many nominal
    guards; the locality path still checks consistency and every answer. -/
def classifyLoweredRulesRuntime (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (numWorkers : Nat) (profilePairs : Bool) : Option ClassHierarchy :=
  classifyEnhancedRuntimeCore o (collectOutputClasses o decls none) numWorkers none profilePairs

theorem classifyOntologyFastRuntime_nonEL_workers_eq (o : Ontology)
    (decls : List FunctionalSyntax.EntityDecl)
    (h : (profileOntology o).leastFragment ≠ .el) (workers : Nat)
    (auxiliaryClass? : Option IRI := none) (strategy : Strategy := {}) :
    classifyOntologyFastRuntime o decls workers auxiliaryClass? false strategy =
      classifyOntologyFastRuntime o decls 1 auxiliaryClass? false strategy := by
  simp only [classifyOntologyFastRuntime, classifyOntologyFastWithModelRuntime,
    classifyEnhancedRuntimeCore, Observability.timed_eq, Observability.profileLine_eq, classifyCoupledTraced_eq,
    Bool.and_eq_true, beq_iff_eq, h, false_and, Bool.false_eq_true, ↓reduceIte,
    classifyCoupled_workers_eq,
    HornCB.classifyHornCB_workers_eq,
    HornCB.runHornCBWithPartialModel_workers_eq,
    seedDeclarationWitnesses, HornCB.checkCBCanonicalModel_workers_eq,
    seedKPFromBatchModels, mapIndependent_eq,
    sweepKPSatParallel_eq, verifyKPPairsDeferred_workers_eq, HornCB.CompletionCache.build_workers_eq]

/-- Result of deterministic monotone positive ABox forward chaining:
    every type, object edge, and data value recorded is provably entailed by `o`. -/
structure PositiveABoxClosure where
  types : Std.HashMap IRI (Std.HashSet IRI) := {}
  edges : Std.HashSet (IRI × IRI × IRI) := {}
  data : Std.HashMap (IRI × IRI) (List Datatypes.Value) := {}

private def walkABoxChainTargets (outAdj inAdj : Std.HashMap (IRI × IRI) (List IRI))
    (x : IRI) : List Sabrina.ALC.OrientedRole → List IRI
  | [] => [x]
  | r :: rs =>
    (if r.2 then inAdj.getD (r.1, x) [] else outAdj.getD (r.1, x) []).flatMap fun y =>
      walkABoxChainTargets outAdj inAdj y rs

private def hasPosConclusion : Concept → Bool
  | .lit _ true | .all .. | .self _ true | .dataValue _ _ true => true
  | .conj a b => hasPosConclusion a || hasPosConclusion b
  | _ => false

private def collectPosLeaves : Concept → List Concept
  | .conj a b => collectPosLeaves a ++ collectPosLeaves b
  | c => [c]

private partial def posHoldsABox
    (types : Std.HashMap IRI (Std.HashSet IRI))
    (outAdj inAdj : Std.HashMap (IRI × IRI) (List IRI))
    (edgeSet : Std.HashSet (IRI × IRI × IRI))
    (dataMap : Std.HashMap (IRI × IRI) (List Datatypes.Value))
    (a : IRI) : Concept → Bool
  | .top => true
  | .lit cls true => (types.getD a {}).contains cls
  | .nom (.named j) true => j == a
  | .self r true => edgeSet.contains (r.1, a, a)
  | .conj c1 c2 =>
    posHoldsABox types outAdj inAdj edgeSet dataMap a c1 &&
    posHoldsABox types outAdj inAdj edgeSet dataMap a c2
  | .disj c1 c2 =>
    posHoldsABox types outAdj inAdj edgeSet dataMap a c1 ||
    posHoldsABox types outAdj inAdj edgeSet dataMap a c2
  | .some r body =>
    (if r.2 then inAdj.getD (r.1, a) [] else outAdj.getD (r.1, a) []).any fun b =>
      posHoldsABox types outAdj inAdj edgeSet dataMap b body
  | .min 0 _ _ => true
  | .min 1 r body =>
    (if r.2 then inAdj.getD (r.1, a) [] else outAdj.getD (r.1, a) []).any fun b =>
      posHoldsABox types outAdj inAdj edgeSet dataMap b body
  | .dataSome dp dr =>
    (dataMap.getD (dp, a) []).any fun v => SROIQD.Termination.evalDataRange dr v
  | .dataMin 0 _ _ => true
  | .dataMin 1 dp dr =>
    (dataMap.getD (dp, a) []).any fun v => SROIQD.Termination.evalDataRange dr v
  | .dataValue dp l true =>
    match Datatypes.decodeLiteral l with
    | some v => (dataMap.getD (dp, a) []).contains v
    | none => false
  | _ => false

/-- Deterministic monotone positive ABox closure over `p` and `superMap`:
    propagates asserted types, superclasses, object-property hierarchy/inverses/chains/reflexivity,
    data-property hierarchy, domains, ranges, universal restrictions along proved edges,
    defined-class equivalences, and anchored SWRL rules with zero closed-world assumptions. -/
def computePositiveABoxClosure (p : Problem) (superMap : Std.HashMap IRI (List IRI))
    (inds : List IRI) : PositiveABoxClosure := Id.run do
  let mut types : Std.HashMap IRI (Std.HashSet IRI) := {}
  let mut classInds : Std.HashMap IRI (List IRI) := {}
  let mut allOnInd : Std.HashMap (Sabrina.ALC.OrientedRole × IRI) (List Concept) := {}
  let mut edgeSet : Std.HashSet (IRI × IRI × IRI) := {}
  let mut outAdj : Std.HashMap (IRI × IRI) (List IRI) := {}
  let mut inAdj : Std.HashMap (IRI × IRI) (List IRI) := {}
  let mut byRole : Std.HashMap IRI (List (IRI × IRI)) := {}
  let mut roleSources : Std.HashMap Sabrina.ALC.OrientedRole (List IRI) := {}
  let mut roleSourceSet : Std.HashSet (Sabrina.ALC.OrientedRole × IRI) := {}
  let mut dataMap : Std.HashMap (IRI × IRI) (List Datatypes.Value) := {}
  let mut dataSources : Std.HashMap IRI (List IRI) := {}
  let mut dataSourceSet : Std.HashSet (IRI × IRI) := {}
  let mut pending : Array (IRI × Concept) := #[]
  let mut edgesChanged := false
  let mut dataChanged := false
  let mut factsChanged := false
  -- Pre-index positive-conclusion GCIs by LHS anchor
  let mut topAllByRole : Std.HashMap Sabrina.ALC.OrientedRole (List Concept) := {}
  let mut topOtherGCIs : Array Concept := #[]
  let mut classGCIs : Std.HashMap IRI (List Inclusion) := {}
  let mut roleGCIs : Std.HashMap Sabrina.ALC.OrientedRole (List Inclusion) := {}
  let mut nomGCIs : Std.HashMap IRI (List Inclusion) := {}
  let mut dataGCIs : Std.HashMap IRI (List Inclusion) := {}
  let mut unanchoredGCIs : Array Inclusion := #[]
  for q in p.tbox do
    if !hasPosConclusion q.sup then continue
    if q.sub == .top then
      for leaf in collectPosLeaves q.sup do
        match leaf with
        | .all r body =>
          if hasPosConclusion body then
            topAllByRole := topAllByRole.insert r (body :: topAllByRole.getD r [])
        | c =>
          if hasPosConclusion c then topOtherGCIs := topOtherGCIs.push c
    else
      let leaves := collectPosLeaves q.sub
      let mut anchored := false
      for l in leaves do
        if !anchored then
          match l with
          | .lit cls true =>
            classGCIs := classGCIs.insert cls (q :: classGCIs.getD cls [])
            anchored := true
          | _ => pure ()
      if !anchored then
        for l in leaves do
          if !anchored then
            match l with
            | .some r _ | .min 1 r _ =>
              roleGCIs := roleGCIs.insert r (q :: roleGCIs.getD r [])
              anchored := true
            | .nom (.named j) true =>
              nomGCIs := nomGCIs.insert j (q :: nomGCIs.getD j [])
              anchored := true
            | .dataSome dp _ | .dataMin 1 dp _ | .dataValue dp _ true =>
              dataGCIs := dataGCIs.insert dp (q :: dataGCIs.getD dp [])
              anchored := true
            | _ => pure ()
      if !anchored then
        unanchoredGCIs := unanchoredGCIs.push q
  -- Seed initial facts from p
  for (ia, c) in p.classAssertions do
    if let .named a := ia then
      pending := pending.push (a, c)
  for c in topOtherGCIs do
    for a in inds do
      pending := pending.push (a, c)
  let addEdge (es : Std.HashSet (IRI × IRI × IRI))
      (oa ia : Std.HashMap (IRI × IRI) (List IRI))
      (br : Std.HashMap IRI (List (IRI × IRI)))
      (rs : Std.HashMap Sabrina.ALC.OrientedRole (List IRI))
      (rss : Std.HashSet (Sabrina.ALC.OrientedRole × IRI))
      (r a b : IRI) :=
    if es.contains (r, a, b) then (es, oa, ia, br, rs, rss, false)
    else
      let (rs1, rss1) :=
        if rss.contains ((r, false), a) then (rs, rss)
        else (rs.insert (r, false) (a :: rs.getD (r, false) []), rss.insert ((r, false), a))
      let (rs2, rss2) :=
        if rss1.contains ((r, true), b) then (rs1, rss1)
        else (rs1.insert (r, true) (b :: rs1.getD (r, true) []), rss1.insert ((r, true), b))
      (es.insert (r, a, b),
       oa.insert (r, a) (b :: oa.getD (r, a) []),
       ia.insert (r, b) (a :: ia.getD (r, b) []),
       br.insert r ((a, b) :: br.getD r []),
       rs2, rss2, true)
  for (r, ia, ib) in p.objAssertions do
    if let (.named a, .named b) := (ia, ib) then
      let (es', oa', ia', br', rs', rss', ch) := addEdge edgeSet outAdj inAdj byRole roleSources roleSourceSet r a b
      edgeSet := es'; outAdj := oa'; inAdj := ia'; byRole := br'; roleSources := rs'; roleSourceSet := rss'
      if ch then edgesChanged := true
  for r in p.chars.reflexive do
    for a in inds do
      let (es', oa', ia', br', rs', rss', ch) := addEdge edgeSet outAdj inAdj byRole roleSources roleSourceSet r a a
      edgeSet := es'; outAdj := oa'; inAdj := ia'; byRole := br'; roleSources := rs'; roleSourceSet := rss'
      if ch then edgesChanged := true
  for (dp, ia, lit) in p.dataAssertions do
    if let (.named a, some v) := (ia, Datatypes.decodeLiteral lit) then
      let cur := dataMap.getD (dp, a) []
      if !cur.contains v then
        dataMap := dataMap.insert (dp, a) (v :: cur)
        dataChanged := true
        if !dataSourceSet.contains (dp, a) then
          dataSourceSet := dataSourceSet.insert (dp, a)
          dataSources := dataSources.insert dp (a :: dataSources.getD dp [])
  -- Close edges and fire topAllGCIs / allOnInd on newly added edges
  for _iter in [:24] do
    -- 1. Close edges under rules and chains
    if edgesChanged then
      edgesChanged := false
      let mut eLoop := true
      let mut eIter := 0
      while eLoop && eIter < 16 do
        eLoop := false
        eIter := eIter + 1
        let mut newEdges : Array (IRI × IRI × IRI) := #[]
        for (r, t) in p.rules do
          for (u, v) in byRole.getD r.1 [] do
            let (x, y) := if r.2 then (v, u) else (u, v)
            let (rn, a, b) := if t.2 then (t.1, y, x) else (t.1, x, y)
            if !edgeSet.contains (rn, a, b) then newEdges := newEdges.push (rn, a, b)
        for c in p.chains do
          match c.body with
          | [] =>
            for a in inds do
              if !edgeSet.contains (c.head, a, a) then newEdges := newEdges.push (c.head, a, a)
          | r0 :: rs =>
            for (u, v) in byRole.getD r0.1 [] do
              let (x, mid) := if r0.2 then (v, u) else (u, v)
              for y in walkABoxChainTargets outAdj inAdj mid rs do
                if !edgeSet.contains (c.head, x, y) then newEdges := newEdges.push (c.head, x, y)
        for (rn, a, b) in newEdges do
          let (es', oa', ia', br', rs', rss', ch) := addEdge edgeSet outAdj inAdj byRole roleSources roleSourceSet rn a b
          edgeSet := es'; outAdj := oa'; inAdj := ia'; byRole := br'; roleSources := rs'; roleSourceSet := rss'
          if ch then
            eLoop := true
            factsChanged := true
      -- Fire topAllByRole and allOnInd across edges
      for (r, bodies) in topAllByRole do
        for (u, v) in byRole.getD r.1 [] do
          let target := if r.2 then u else v
          for body in bodies do
            pending := pending.push (target, body)
      for ((r, a), bodies) in allOnInd do
        let nbs := if r.2 then inAdj.getD (r.1, a) [] else outAdj.getD (r.1, a) []
        for b in nbs do
          for body in bodies do
            pending := pending.push (b, body)
    -- 2. Close data under p.subData
    if dataChanged then
      dataChanged := false
      let mut dLoop := true
      let mut dIter := 0
      while dLoop && dIter < p.subData.length + 2 do
        dLoop := false
        dIter := dIter + 1
        let mut addD : Array (IRI × IRI × Datatypes.Value) := #[]
        for (r, t) in p.subData do
          for a in dataSources.getD r [] do
            let curT := dataMap.getD (t, a) []
            for v in dataMap.getD (r, a) [] do
              if !curT.contains v then
                addD := addD.push (t, a, v)
        for (t, a, v) in addD do
          let curT := dataMap.getD (t, a) []
          if !curT.contains v then
            dataMap := dataMap.insert (t, a) (v :: curT)
            if !dataSourceSet.contains (t, a) then
              dataSourceSet := dataSourceSet.insert (t, a)
              dataSources := dataSources.insert t (a :: dataSources.getD t [])
            dLoop := true
            factsChanged := true
    -- 3. Drain pending positive conclusions
    let mut pIdx := 0
    while h : pIdx < pending.size do
      let (a, c) := pending[pIdx]
      pIdx := pIdx + 1
      for leaf in collectPosLeaves c do
        match leaf with
        | .lit cls true =>
          let mut ta := types.getD a {}
          if !ta.contains cls then
            ta := ta.insert cls
            classInds := classInds.insert cls (a :: classInds.getD cls [])
            factsChanged := true
            for sup in superMap.getD cls [] do
              if !ta.contains sup then
                ta := ta.insert sup
                classInds := classInds.insert sup (a :: classInds.getD sup [])
            types := types.insert a ta
        | .all r body =>
          let curBodies := allOnInd.getD (r, a) []
          if hasPosConclusion body && !curBodies.contains body then
            allOnInd := allOnInd.insert (r, a) (body :: curBodies)
            let nbs := if r.2 then inAdj.getD (r.1, a) [] else outAdj.getD (r.1, a) []
            for b in nbs do
              pending := pending.push (b, body)
        | .self r true =>
          let (es', oa', ia', br', rs', rss', ch) := addEdge edgeSet outAdj inAdj byRole roleSources roleSourceSet r.1 a a
          edgeSet := es'; outAdj := oa'; inAdj := ia'; byRole := br'; roleSources := rs'; roleSourceSet := rss'
          if ch then edgesChanged := true; factsChanged := true
        | .dataValue dp l true =>
          if let some v := Datatypes.decodeLiteral l then
            let cur := dataMap.getD (dp, a) []
            if !cur.contains v then
              dataMap := dataMap.insert (dp, a) (v :: cur)
              if !dataSourceSet.contains (dp, a) then
                dataSourceSet := dataSourceSet.insert (dp, a)
                dataSources := dataSources.insert dp (a :: dataSources.getD dp [])
              dataChanged := true; factsChanged := true
        | _ => pure ()
    pending := #[]
    if edgesChanged || dataChanged then continue
    -- 4. Fire anchored positive-LHS GCIs
    let mut firedGCI := false
    for (cls, cands) in classInds do
      for q in classGCIs.getD cls [] do
        for a in cands do
          if posHoldsABox types outAdj inAdj edgeSet dataMap a q.sub then
            let already := match q.sup with
              | .lit supC true => (types.getD a {}).contains supC
              | _ => false
            if !already then
              pending := pending.push (a, q.sup)
              firedGCI := true
    for (r, cands) in roleSources do
      for q in roleGCIs.getD r [] do
        for a in cands do
          if posHoldsABox types outAdj inAdj edgeSet dataMap a q.sub then
            let already := match q.sup with
              | .lit supC true => (types.getD a {}).contains supC
              | _ => false
            if !already then
              pending := pending.push (a, q.sup)
              firedGCI := true
    for (j, qs) in nomGCIs do
      for q in qs do
        if posHoldsABox types outAdj inAdj edgeSet dataMap j q.sub then
          let already := match q.sup with
            | .lit supC true => (types.getD j {}).contains supC
            | _ => false
          if !already then
            pending := pending.push (j, q.sup)
            firedGCI := true
    for (dp, cands) in dataSources do
      for q in dataGCIs.getD dp [] do
        for a in cands do
          if posHoldsABox types outAdj inAdj edgeSet dataMap a q.sub then
            let already := match q.sup with
              | .lit supC true => (types.getD a {}).contains supC
              | _ => false
            if !already then
              pending := pending.push (a, q.sup)
              firedGCI := true
    for q in unanchoredGCIs do
      for a in inds do
        if posHoldsABox types outAdj inAdj edgeSet dataMap a q.sub then
          let already := match q.sup with
            | .lit supC true => (types.getD a {}).contains supC
            | _ => false
          if !already then
            pending := pending.push (a, q.sup)
            firedGCI := true
    if !firedGCI && !factsChanged then break
    factsChanged := false
  return { types := types, edges := edgeSet, data := dataMap }

/-- Pre-indexed ABox ego-neighborhood extractor (`o_ego ⊆ o`):
    any entailment proved on `o_ego` transfers to `o` by monotonicity of OWL 2 Direct Semantics. -/
structure ABoxEgoIndex where
  tboxAxioms : List Axiom
  aboxAxioms : Array (Axiom × List IRI)
  aboxByInd : Std.HashMap IRI (List Nat)
  indAdj : Std.HashMap IRI (List IRI)

private def isPureABoxAxiom : Axiom → Option (List IRI)
  | .classAssertion _ (.named a) => some [a]
  | .objectAssertion _ (.named a) (.named b) | .negativeObjectAssertion _ (.named a) (.named b) => some [a, b]
  | .dataAssertion _ (.named a) _ | .negativeDataAssertion _ (.named a) _ => some [a]
  | .sameIndividuals inds =>
    if inds.all (fun | .named _ => true | _ => false) then
      some (inds.filterMap fun | .named a => some a | _ => none)
    else none
  | .differentIndividuals inds =>
    if inds.all (fun | .named _ => true | _ => false) then
      some (inds.filterMap fun | .named a => some a | _ => none)
    else none
  | _ => none

def ABoxEgoIndex.build (o : Ontology) : ABoxEgoIndex := Id.run do
  let mut tbox : Array Axiom := #[]
  let mut abox : Array (Axiom × List IRI) := #[]
  let mut byInd : Std.HashMap IRI (List Nat) := {}
  let mut adj : Std.HashMap IRI (List IRI) := {}
  for ax in o do
    match isPureABoxAxiom ax with
    | none => tbox := tbox.push ax
    | some inds =>
      let idx := abox.size
      abox := abox.push (ax, inds)
      for a in inds do
        byInd := byInd.insert a (idx :: byInd.getD a [])
      match ax with
      | .objectAssertion _ (.named a) (.named b)
      | .negativeObjectAssertion _ (.named a) (.named b) =>
        if a != b then
          adj := adj.insert a (b :: adj.getD a [])
          adj := adj.insert b (a :: adj.getD b [])
      | .sameIndividuals _ =>
        for a in inds do
          for b in inds do
            if a != b then adj := adj.insert a (b :: adj.getD a [])
      | _ => pure ()
  return { tboxAxioms := tbox.toList, aboxAxioms := abox, aboxByInd := byInd, indAdj := adj }

/-- Extract a sound subset `o_ego ⊆ o` keeping the full TBox/RBox plus ABox assertions
    within a bounded 2-hop ego-neighborhood of `seedInds` (skipping expansion through
    high-degree hubs with > 16 neighbors so the subset stays small). -/
def ABoxEgoIndex.egoOntology (eidx : ABoxEgoIndex) (seedInds : List IRI) : Ontology := Id.run do
  let mut ego : Std.HashSet IRI := {}
  let mut hop1 : Array IRI := #[]
  for s in seedInds do
    if !ego.contains s then
      ego := ego.insert s
      hop1 := hop1.push s
  let mut hop2 : Array IRI := #[]
  for u in hop1 do
    let nbs := eidx.indAdj.getD u []
    if nbs.length ≤ 32 then
      for v in nbs do
        if !ego.contains v then
          ego := ego.insert v
          hop2 := hop2.push v
  for u in hop2 do
    let nbs := eidx.indAdj.getD u []
    if nbs.length ≤ 16 then
      for v in nbs do
        if !ego.contains v then
          ego := ego.insert v
  let mut seenAx : Std.HashSet Nat := {}
  let mut localAbox : Array Axiom := #[]
  for a in ego do
    for idx in eidx.aboxByInd.getD a [] do
      if !seenAx.contains idx then
        seenAx := seenAx.insert idx
        if let some (ax, inds) := eidx.aboxAxioms[idx]? then
          if inds.all (ego.contains ·) then
            localAbox := localAbox.push ax
  return eidx.tboxAxioms ++ localAbox.toList

/-- Fast hash-indexed direct-type computation (`O(|types|²)` with `O(1)` lookup). -/
def computeDirectTypesFast (types : List IRI) (subSet : Std.HashSet (IRI × IRI)) : List IRI :=
  let strictSub (a b : IRI) : Bool := subSet.contains (a, b) && !subSet.contains (b, a)
  types.filter fun c => !types.any fun moreSpec => strictSub moreSpec c

/-- Realize an ABox using the hierarchy and an optional kernel-verified full model `m?`:
    1. Deterministic positive ABox closure (`computePositiveABoxClosure`) derives all
       domain/range, superclass, role-chain, defined-class, universal, and SWRL entailments.
    2. Any class false at `m.indVal (.named ind)` in a kernel-verified model `m ⊨ o` is
       soundly pruned in O(1) without a tableau query (scanning only `worldAtoms[w]`).
    3. Multi-round soft negative countermodel refutation (`proposeSoftIndividualModel`)
       soundly prunes non-entailed disjunctive candidates across all individuals at once.
    4. Remaining candidates try a local 2-hop ego-neighborhood monotonicity fast path
       before falling back to full ⊥-local module verification in parallel. -/
def realizeFromHierarchyWithModelRuntime (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (hier : ClassHierarchy) (numWorkers : Nat := 8) (verifiedModel? : Option SROIQDModel := none)
    (auxiliaryClass? : Option IRI := none) (verifiedProblem? : Option Problem := none) :
    Option RealizationResult :=
  let namedClasses := collectOutputClasses o decls auxiliaryClass?
  let namedInds := collectNamedIndividuals o decls
  if !hier.consistent then
    some { consistent := false, individuals := namedInds, entries := [] }
  else
    let idx := LocalityIndex.build o
    let subSet := Classifiers.setOfPairs hier.subsumptions
    let superMap : Std.HashMap IRI (List IRI) := Id.run do
      let mut m : Std.HashMap IRI (List IRI) := {}
      for (a, b) in hier.subsumptions do
        m := m.insert a (b :: m.getD a [])
      return m
    let namedClassSet : Std.HashSet IRI := namedClasses.foldl (fun s c => s.insert c) {}
    let m? := match verifiedModel? with
      | some m => some m
      | none => (proposeVerifiedModel o).map Prod.fst
    let p? := match verifiedProblem? with
      | some p => some p
      | none => if m?.isSome then (normalizeWithDefs o).map Prod.snd else none
    let entailedByInd : Std.HashMap IRI (Std.HashSet IRI) :=
      match p? with
      | some p =>
        if canHarvestStandardModel p then
          (computePositiveABoxClosure p superMap namedInds).types
        else Id.run do
          let mut m : Std.HashMap IRI (Std.HashSet IRI) := {}
          for ax in o do
            if let .classAssertion (.named c) (.named ind) := ax then
              let mut s := (m.getD ind {}).insert c
              for sup in superMap.getD c [] do s := s.insert sup
              m := m.insert ind s
          return m
      | none => Id.run do
        let mut m : Std.HashMap IRI (Std.HashSet IRI) := {}
        for ax in o do
          if let .classAssertion (.named c) (.named ind) := ax then
            let mut s := (m.getD ind {}).insert c
            for sup in superMap.getD c [] do s := s.insert sup
            m := m.insert ind s
        return m
    let midx? : Option (Sigma fun m => ModelIndex m × Array (List IRI)) :=
      m?.map fun m =>
        let midx := ModelIndex.build m
        let worldAtoms : Array (List IRI) := Id.run do
          let mut arr : Array (List IRI) := Array.replicate (m.graph.additionalWorlds + 1) []
          for (c, w) in m.graph.atoms do
            if namedClassSet.contains c then
              arr := arr.modify w.val (c :: ·)
          return arr
        ⟨m, midx, worldAtoms⟩
    -- Multi-round soft negative countermodel refutation for residual candidates
    let residualByInd : Std.HashMap IRI (List IRI) :=
      match midx?, p? with
      | some ⟨_, midx, worldAtoms⟩, some p => Id.run do
        let mut resMap : Std.HashMap IRI (List IRI) := {}
        let mut totalRes := 0
        for ind in namedInds do
          let ent := entailedByInd.getD ind {}
          let w := midx.indVal (.named ind)
          let mut seen : Std.HashSet IRI := {}
          let mut cands : Array IRI := #[]
          for c in worldAtoms[w.val]! do
            if c != thing && !ent.contains c && !seen.contains c then
              seen := seen.insert c
              cands := cands.push c
          if !cands.isEmpty then
            resMap := resMap.insert ind cands.toList
            totalRes := totalRes + cands.size
        if totalRes ≥ 16 && canHarvestStandardModel p && checkTableauRolesOkFast p && p.root == .top then
          for _round in [:4] do
            let mut hints : Array (IRI × Concept) := #[]
            for ind in namedInds do
              match resMap.getD ind [] with
              | c :: _ => hints := hints.push (ind, .lit c false)
              | [] => pure ()
            if hints.isEmpty then break
            let negModels : List SROIQDModel :=
              match proposeSoftIndividualModel p hints.toList with
              | some ⟨mNeg, _⟩ => [mNeg]
              | none =>
                -- If full batch clashed beyond retry budget, split into chunks so isolated clashes don't block other individuals
                let chunks := groupListChunks 48 hints.toList
                (mapIndependent numWorkers (fun ch =>
                  (proposeSoftIndividualModel p ch).map Subtype.val) chunks).filterMap id
            if negModels.isEmpty then break
            let mut prunedAny := false
            for mNeg in negModels do
              let negIdx := ModelIndex.build mNeg
              for ind in namedInds do
                let cur := resMap.getD ind []
                if !cur.isEmpty then
                  let wn := negIdx.indVal (.named ind)
                  let kept := cur.filter fun c => negIdx.atomSet.contains (c, wn)
                  if kept.length < cur.length then
                    prunedAny := true
                    resMap := resMap.insert ind kept
            if !prunedAny then break
        return resMap
      | _, _ => {}
    let useEgo := namedInds.length ≥ 32
    let egoIdx? : Option ABoxEgoIndex := if useEgo then some (ABoxEgoIndex.build o) else none
    let realizeInd (ind : IRI) : Option IndividualTypes := do
      let mut entailed : Std.HashSet IRI := {}
      for c in entailedByInd.getD ind {} do
        if namedClassSet.contains c then
          entailed := entailed.insert c
      match midx? with
      | some ⟨_, midx, worldAtoms⟩ =>
        let candsToCheck := match p? with
          | some _ => residualByInd.getD ind []
          | none => worldAtoms[(midx.indVal (.named ind)).val]!
        let mut seenCand : Std.HashSet IRI := {}
        let mut types : Array IRI := #[]
        for c in entailed do
          if !seenCand.contains c then
            seenCand := seenCand.insert c
            types := types.push c
        for c in candsToCheck do
          if !seenCand.contains c then
            seenCand := seenCand.insert c
            if c == thing || entailed.contains c then
              types := types.push c
            else
              let seed := axiomSig (.classAssertion (.named c) (.named ind))
              let provedLocal := match egoIdx? with
                | some eidx =>
                  let egoMod := (extractBotModuleFast (eidx.egoOntology [ind]) seed).1
                  decidesInstance fastConsistencyCheck egoMod c ind == some true
                | none => false
              let isInst ←
                if provedLocal then pure true
                else
                  let mod := (extractBotModuleWithIndex idx o seed).1
                  decidesInstance fastConsistencyCheck mod c ind
              if isInst then
                types := types.push c
                entailed := entailed.insert c
                for sup in superMap.getD c [] do
                  if namedClassSet.contains sup then
                    entailed := entailed.insert sup
                    if !seenCand.contains sup then
                      seenCand := seenCand.insert sup
                      types := types.push sup
        let typeList := types.toList
        return { individual := ind, allTypes := typeList, directTypes := computeDirectTypesFast typeList subSet }
      | none =>
        let mut types : Array IRI := #[]
        for c in namedClasses do
          if c == thing || entailed.contains c then
            types := types.push c
          else
            let seed := axiomSig (.classAssertion (.named c) (.named ind))
            let mod := (extractBotModuleWithIndex idx o seed).1
            let isInst ← decidesInstance fastConsistencyCheck mod c ind
            if isInst then
              types := types.push c
              entailed := entailed.insert c
              for sup in superMap.getD c [] do
                if namedClassSet.contains sup then
                  entailed := entailed.insert sup
        let typeList := types.toList
        return { individual := ind, allTypes := typeList, directTypes := computeDirectTypesFast typeList subSet }
    let entries := if numWorkers ≤ 1 then namedInds.mapM realizeInd
      else (mapIndependent numWorkers realizeInd namedInds).mapM id
    entries.map fun entries =>
      { consistent := true, individuals := namedInds, entries }

/-- Realize an ABox using the hierarchy already computed for the same ontology. -/
def realizeFromHierarchyRuntime (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (hier : ClassHierarchy) (numWorkers : Nat := 8) : Option RealizationResult :=
  realizeFromHierarchyWithModelRuntime o decls hier numWorkers none

theorem realizeFromHierarchyRuntime_workers_eq (o : Ontology)
    (decls : List FunctionalSyntax.EntityDecl) (hier : ClassHierarchy) (workers : Nat) :
    realizeFromHierarchyRuntime o decls hier workers = realizeFromHierarchyRuntime o decls hier 1 := by
  simp only [realizeFromHierarchyRuntime, realizeFromHierarchyWithModelRuntime,
    mapIndependent_eq, List.mapM_map, Function.id_comp, ite_self]

/-- Fast hybrid runtime ABox realizer backed by `classifyOntologyFastRuntime`
    and cached locality indexing. -/
def realizeOntologyFastRuntime (o : Ontology) (decls : List FunctionalSyntax.EntityDecl := [])
    (numWorkers : Nat := 8) (auxiliaryClass? : Option IRI := none) : Option RealizationResult :=
  let verified? := proposeVerifiedModel o
  let m0? := verified?.map Prod.fst
  let p0? := verified?.map Prod.snd
  (classifyOntologyFastWithModelRuntime o decls numWorkers m0? auxiliaryClass?).bind fun hier =>
    realizeFromHierarchyWithModelRuntime o decls hier numWorkers m0? auxiliaryClass? p0?

end Sabrina.OWL2.Classifiers
