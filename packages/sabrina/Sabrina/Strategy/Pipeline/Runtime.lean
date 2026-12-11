import Sabrina.Strategy.Pipeline.EL
import Sabrina.Strategy.Config
import Sabrina.Observability.Trace
import Sabrina.Procedures.Classification.SaturationClassifier
import Sabrina.Procedures.Classification.CoupledClassifier
import Sabrina.Calculi.Saturation.Horn
import Sabrina.Frontend.Preprocess.Locality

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

/-- Add a told edge `a → b` between distinct named classes of `namedClassSet`. -/
def addToldEdge (namedClassSet : Std.HashSet IRI) (m : Std.HashMap IRI (Array IRI)) (a b : IRI) :
    Std.HashMap IRI (Array IRI) :=
  if namedClassSet.contains a && namedClassSet.contains b && a != b then
    m.alter a fun old => some ((old.getD #[]).push b)
  else m

/-- Add told edges from `a` to the named conjuncts of a superclass expression. -/
def addToldConj (namedClassSet : Std.HashSet IRI) (m : Std.HashMap IRI (Array IRI)) (a : IRI) :
    ClassExpr → Std.HashMap IRI (Array IRI)
  | .named b => addToldEdge namedClassSet m a b
  | .intersection x y => addToldConj namedClassSet (addToldConj namedClassSet m a x) a y
  | _ => m

/-- Told edges of one axiom (`SubClassOf` with a named subclass, `EquivalentClasses`). -/
def addToldAxiom (namedClassSet : Std.HashSet IRI) (m : Std.HashMap IRI (Array IRI)) :
    Axiom → Std.HashMap IRI (Array IRI)
  | .subClassOf (.named a) sup => addToldConj namedClassSet m a sup
  | .equivalentClasses cs =>
    cs.foldl (fun d c₁ => match c₁ with
      | .named a => cs.foldl (fun d c₂ => addToldConj namedClassSet d a c₂) d
      | _ => d) m
  | _ => m

/-- Reachability over told edges by depth-first search. `fuel` bounds the number of expanded
    nodes; every node is pushed once, so `namedClassSet.size + 2` expands all of them. -/
def toldClosure (direct : Std.HashMap IRI (Array IRI)) :
    Nat → List IRI → Std.HashSet IRI → Std.HashSet IRI
  | 0, _, vis => vis
  | _ + 1, [], vis => vis
  | fuel + 1, cur :: rest, vis =>
    let step := (direct.getD cur #[]).foldl (fun (acc : Std.HashSet IRI × List IRI) nxt =>
      if acc.1.contains nxt then acc else (acc.1.insert nxt, nxt :: acc.2)) (vis, rest)
    toldClosure direct fuel step.2 step.1

/-- Collect syntactic told subsumers (direct `SubClassOf`/`EquivalentClasses` between named
    classes and intersections) and close reflexively and transitively over `namedClasses`. -/
def collectToldSups (o : Ontology) (namedClasses : List IRI)
    (namedClassSet : Std.HashSet IRI) : Std.HashMap IRI (Std.HashSet IRI) :=
  let direct := o.foldl (addToldAxiom namedClassSet) {}
  namedClasses.foldl (fun closed a =>
    let vis0 := ({} : Std.HashSet IRI).insert a
    let vis1 := if namedClassSet.contains thing then vis0.insert thing else vis0
    closed.insert a (toldClosure direct (namedClassSet.size + 2) [a] vis1)) {}

/-- Named classes of `namedClassSet` that are atoms at each world of `m`. -/
def harvestByWorld (m : SROIQDModel) (namedClassSet : Std.HashSet IRI) : Array (Array IRI) :=
  m.graph.atoms.foldl (fun bw cw =>
    if namedClassSet.contains cw.1 && cw.2.val < bw.size then bw.modify cw.2.val (·.push cw.1)
    else bw) (Array.replicate (m.graph.additionalWorlds + 1) #[])

/-- The classes of one world, with `owl:Thing` when it is a named class. -/
def harvestWorldSet (namedClassSet : Std.HashSet IRI) (cls : Array IRI) : Std.HashSet IRI :=
  let wSet0 : Std.HashSet IRI := cls.foldl (fun s c => s.insert c) {}
  if namedClassSet.contains thing then wSet0.insert thing else wSet0

/-- Fold one world into the satisfiable classes and the possible subsumers of each class. -/
def harvestWorld (namedClassSet : Std.HashSet IRI)
    (acc : Std.HashSet IRI × Std.HashMap IRI (Std.HashSet IRI)) (cls : Array IRI) :
    Std.HashSet IRI × Std.HashMap IRI (Std.HashSet IRI) :=
  if cls.isEmpty then acc
  else
    let wSet := harvestWorldSet namedClassSet cls
    cls.foldl (fun (acc : Std.HashSet IRI × Std.HashMap IRI (Std.HashSet IRI)) a =>
      (acc.1.insert a, match acc.2[a]? with
        | none => acc.2.insert a wSet
        | some prev => acc.2.insert a (prev.filter wSet.contains))) acc

/-- Extract per-class satisfiability witnesses and upper-bound possible subsumers from a
    verified `SROIQDModel`: if world `w` satisfies `a`, then `a` is satisfiable and every
    subsumer of `a` must also hold at `w`. -/
def harvestInitModelInfo (m : SROIQDModel) (namedClassSet : Std.HashSet IRI) :
    Std.HashSet IRI × Std.HashMap IRI (Std.HashSet IRI) :=
  (harvestByWorld m namedClassSet).foldl (harvestWorld namedClassSet) ({}, {})

/-- Try to propose a verified model of `mod ∪ {∃U.a}` to prune non-subsumers of `a` in O(1). -/
def proposeClassModel (mod : Ontology) (a : IRI) : Option SROIQDModel :=
  match normalizeWithDefs mod with
  | none => none
  | some (defs, p) =>
    match queryToInclusions defs (.subClassOf (.named a) (.named nothing)) with
    | some [q] =>
      let cnt := counterProblem p q
      if canHarvestStandardModel cnt && checkTableauRolesOkFast cnt then
        let limits := Limits.forProblem cnt
        match propose cnt limits with
        | some (.model m) => if cnt.checkSimple && checkModel cnt m then some m else none
        | _ => none
      else none
    | _ => none

/-- Add the saturation subsumers of a class that are named classes. -/
def addSatSups (namedClassSet : Std.HashSet IRI) (s : Std.HashSet IRI) (xs : Array IRI) :
    Std.HashSet IRI :=
  xs.foldl (fun s b => if namedClassSet.contains b then s.insert b else s) s

/-- Candidate subsumers of `a` left for the tableau: named, not yet known, not `owl:Nothing`, in
    the module signature, and not refuted by the initial model. -/
def fallbackCands (namedClasses : List IRI) (entailed : Std.HashSet IRI) (sigA : Sig)
    (possA? : Option (Std.HashSet IRI)) : Array IRI :=
  (namedClasses.filter fun b =>
    !entailed.contains b && b != nothing && sigA.hasCls b &&
      match possA? with
      | some ps => ps.contains b || b == thing
      | none => true).toArray

/-- With two or more candidates, drop those refuted by one model of `a`'s module. -/
def pruneCandsByModel (namedClassSet : Std.HashSet IRI) (modA : Ontology) (a : IRI)
    (cands : Array IRI) : Array IRI :=
  if cands.size ≥ 2 then
    match proposeClassModel modA a with
    | some mA =>
      match (harvestInitModelInfo mA namedClassSet).2[a]? with
      | some ps => cands.filter fun b => ps.contains b || b == thing
      | none => cands
    | none => cands
  else cands

/-- Decide the remaining candidates; an entailed candidate brings its told subsumers. -/
def checkCands (modA : Ontology) (a : IRI) (toldSups : Std.HashMap IRI (Std.HashSet IRI)) :
    Std.HashSet IRI → List IRI → Option (Std.HashSet IRI)
  | ent, [] => some ent
  | ent, b :: bs =>
    if ent.contains b then checkCands modA a toldSups ent bs
    else (decidesSubsumption fastConsistencyCheck modA a b).bind fun e =>
      checkCands modA a toldSups
        (if e then (toldSups.getD b {}).fold (fun s x => s.insert x) (ent.insert b) else ent) bs

/-- One class of the fallback: `(a, unsatisfiable, named subsumers)`. -/
def fallbackRow (o : Ontology) (idx : LocalityIndex) (namedClasses : List IRI)
    (namedClassSet : Std.HashSet IRI) (toldSups : Std.HashMap IRI (Std.HashSet IRI))
    (initSat : Std.HashSet IRI) (initPoss : Std.HashMap IRI (Std.HashSet IRI))
    (satUnsat satNonCrit : Std.HashSet IRI) (satSups : Std.HashMap IRI (Array IRI)) (a : IRI) :
    Option (IRI × Bool × Std.HashSet IRI) :=
  if a == nothing || satUnsat.contains a then some (a, true, {})
  else if satNonCrit.contains a then
    some (a, false, addSatSups namedClassSet (toldSups.getD a (({} : Std.HashSet IRI).insert a))
      (satSups.getD a #[]))
  else
    let ms := extractBotModuleWithIndex idx o (exprSig (.named a))
    (if initSat.contains a then some false
     else decidesSubsumption fastConsistencyCheck ms.1 a nothing).bind fun isUnsat =>
      if isUnsat then some (a, true, {})
      else
        let entailed := addSatSups namedClassSet (toldSups.getD a (({} : Std.HashSet IRI).insert a))
          (satSups.getD a #[])
        let cands := pruneCandsByModel namedClassSet ms.1 a
          (fallbackCands namedClasses entailed ms.2 initPoss[a]?)
        (checkCands ms.1 a toldSups entailed cands.toList).map fun ent => (a, false, ent)

/-- Equivalence groups and direct parents of the satisfiable classes, from the known subsumers. -/
def fallbackGroups (satClasses : List IRI) (unsatSet : Std.HashSet IRI)
    (knownSups : Std.HashMap IRI (Std.HashSet IRI)) : List (List IRI) × List (IRI × List IRI) :=
  Id.run do
    let mut seenEq : Std.HashSet IRI := {}
    let mut eqGroups : Array (List IRI) := #[]
    for c in satClasses do
      if !seenEq.contains c then
        let ksC := knownSups.getD c {}
        let grp := ksC.toList.filter fun d =>
          !unsatSet.contains d && (knownSups.getD d {}).contains c
        let grp' := if grp.contains c then grp else c :: grp
        for d in grp' do seenEq := seenEq.insert d
        eqGroups := eqGroups.push grp'
    let mut dpArr : Array (IRI × List IRI) := #[]
    for c in satClasses do
      let ksC := knownSups.getD c {}
      let strictSups := ksC.toList.filter fun p =>
        p != c && !unsatSet.contains p && !(knownSups.getD p {}).contains c
      let direct := strictSups.filter fun p =>
        !strictSups.any fun mid =>
          mid != p && (knownSups.getD mid {}).contains p && !(knownSups.getD p {}).contains mid
      let parents := if direct.isEmpty then [thing] else direct
      dpArr := dpArr.push (c, parents)
    return (eqGroups.toList, dpArr.toList)

/-- Classes found unsatisfiable by the rows. -/
def fallbackUnsatSet (rows : List (IRI × Bool × Std.HashSet IRI)) : Std.HashSet IRI :=
  rows.foldl (fun s r => if r.2.1 then s.insert r.1 else s) {}

/-- Named subsumers of the satisfiable classes, from the rows. -/
def fallbackKnownSups (rows : List (IRI × Bool × Std.HashSet IRI)) :
    Std.HashMap IRI (Std.HashSet IRI) :=
  rows.foldl (fun m r => if r.2.1 then m else m.insert r.1 r.2.2) {}

/-- Assemble the hierarchy from the per-class rows. -/
def fallbackAssemble (namedClasses : List IRI) (rows : List (IRI × Bool × Std.HashSet IRI)) :
    ClassHierarchy :=
  let unsatSet := fallbackUnsatSet rows
  let knownSups := fallbackKnownSups rows
  let satClasses := namedClasses.filter fun c => c != nothing && !unsatSet.contains c
  let groups := fallbackGroups satClasses unsatSet knownSups
  { consistent := true
    classes := namedClasses
    unsatisfiable := namedClasses.filter fun c => c == nothing || unsatSet.contains c
    subsumptions := namedClasses.flatMap fun a =>
      if a == nothing || unsatSet.contains a then namedClasses.map (a, ·)
      else (knownSups.getD a {}).toList.map (a, ·)
    equivalences := groups.1
    directParents := groups.2 }

/-- Satisfiable classes and possible subsumers read off the initial model, if any. -/
def fallbackInitInfo (namedClassSet : Std.HashSet IRI) :
    Option SROIQDModel → Std.HashSet IRI × Std.HashMap IRI (Std.HashSet IRI)
  | some m => harvestInitModelInfo m namedClassSet
  | none => ({}, {})

/-- Classes the saturation seed found unsatisfiable. -/
def fallbackSatUnsat : Option SatSeedResult → Std.HashSet IRI
  | some sat => sat.clashed.foldl (fun s c => s.insert c) {}
  | none => {}

/-- Classes the certified saturation seed classified completely. -/
def fallbackSatNonCrit : Option SatSeedResult → Std.HashSet IRI
  | some sat => if sat.certified then sat.nonCritical else {}
  | none => {}

/-- Subsumers known from the saturation seed. -/
def fallbackSatSups : Option SatSeedResult → Std.HashMap IRI (Array IRI)
  | some sat => sat.knownSups
  | none => {}

/-- A certified seed with non-critical classes proves consistency. -/
def fallbackSatCertConsistent : Option SatSeedResult → Bool
  | some sat => sat.certified && !sat.nonCritical.isEmpty
  | none => false

/-- Exact per-class tableau fallback classifier:
    1. Checks consistency on the empty-signature ⊥-locality module (skipped when `initModel?`
       or certified saturation already proved consistency).
    2. Runs an independent per-class exact tableau pass (`mapIndependent numWorkers`):
       each class `a` extracts its ⊥-locality module `modA`, settles satisfiability, prunes
       impossible subsumers via `ValidBotModule.not_entails_sub_of_absent` plus optional
       verified model harvesting, and checks remaining candidates with `decidesSubsumption`. -/
def classifyTableauFallback (o : Ontology) (namedClasses : List IRI)
    (numWorkers : Nat) (initModel? : Option SROIQDModel := none)
    (sat? : Option SatSeedResult := none) : Option ClassHierarchy :=
  let idx := LocalityIndex.build o
  let consistent? : Option Bool :=
    if initModel?.isSome || fallbackSatCertConsistent sat? then some true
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
      let toldSups := collectToldSups o namedClasses namedClassSet
      let initInfo := fallbackInitInfo namedClassSet initModel?
      let solveClass := fallbackRow o idx namedClasses namedClassSet toldSups initInfo.1 initInfo.2
        (fallbackSatUnsat sat?) (fallbackSatNonCrit sat?) (fallbackSatSups sat?)
      let results := mapIndependent numWorkers solveClass namedClasses
      (results.mapM id).map fun rows => fallbackAssemble namedClasses rows

private theorem classifyTableauFallback_workers_eq (o : Ontology) (namedClasses : List IRI)
    (workers : Nat) (initModel? : Option SROIQDModel) (sat? : Option SatSeedResult) :
    classifyTableauFallback o namedClasses workers initModel? sat? =
      classifyTableauFallback o namedClasses 1 initModel? sat? := by
  simp only [classifyTableauFallback, mapIndependent_eq]

def collectOutputClasses (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (auxiliaryClass? : Option IRI) : List IRI :=
  let classes := collectNamedClasses o decls
  match auxiliaryClass? with
  | none => classes
  | some aux => classes.filter (· != aux)

/-- The model the tableau fallback starts from: the caller's, or a verified proposal on small
    ontologies. -/
def fallbackSeedModel (o : Ontology) (initModel? : Option SROIQDModel) (maxAxioms : Nat) :
    Option SROIQDModel :=
  match initModel? with
  | some m => some m
  | none => if o.length > maxAxioms then none else (proposeVerifiedModel o).map Prod.fst

/-- The pipeline's last step: the exact per-class tableau, seeded by `fallbackSeedModel`. -/
def pipelineFallback (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat)
    (initModel? : Option SROIQDModel) (strategy : Strategy) (sat? : Option SatSeedResult) :
    Option ClassHierarchy :=
  Observability.timed "pipeline.tableau"
    (fun _ => classifyTableauFallback o namedClasses numWorkers
      (fallbackSeedModel o initModel? strategy.modelSeedMaxAxioms) sat?)
    (fun r => [("answered", .bool r.isSome)])

/-- Fast hybrid runtime TBox classifier reusing an optional already-verified full model `initModel?`.
    `auxiliaryClass?` restricts the output signature. Its axioms still participate in reasoning.
    1. Pure $\mathcal{EL}^{++}$ ontologies: parallel integer-interned single-model
       `ParallelEL.classifyParallelELToHierarchy` (falling back to `classifyELSinglePass`
       only if built-in top/bottom object properties appear).
    2. General $\mathcal{SROIQ}(\mathcal{D})$ ontologies: saturation coupled with certified
       tableau (`classifyCoupled`), pure saturation (`analyzeSaturation`), Horn-SHIQ
       consequence-based classification (`HornCB.classifyHornCB`), and an exact per-class
       tableau fallback (`classifyTableauFallback`).
    `strategy` selects which of these engines may run and their parameters (`Strategy`); the
    exact per-class tableau always remains as the complete final fallback. -/
def classifyOntologyFastWithModelRuntime (o : Ontology)
    (decls : List FunctionalSyntax.EntityDecl := [])
    (numWorkers : Nat := 8) (initModel? : Option SROIQDModel := none)
    (auxiliaryClass? : Option IRI := none) (_profilePairs : Bool := false)
    (strategy : Strategy := {}) (outputClasses? : Option (List IRI) := none) :
    Option ClassHierarchy :=
  let namedClasses := outputClasses?.getD (collectOutputClasses o decls auxiliaryClass?)
  let fp := profileOntology o
  let fallback := pipelineFallback o namedClasses numWorkers initModel? strategy
  if fp.leastFragment == .el && strategy.useParallelEL then
    match normalizeEL o namedClasses with
    | some elAxs =>
      if checkELRegular elAxs then
        match Observability.timed "pipeline.parallel_el"
            (fun _ => ParallelEL.classifyParallelELToHierarchy elAxs namedClasses numWorkers)
            (fun r => [("answered", .bool r.isSome)]) with
        | some h => some h
        | none =>
          match classifyELSinglePass elAxs namedClasses with
          | some h => some h
          | none => fallback none
      else fallback none
    | none => fallback none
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
            | none => fallback sat?
          else fallback sat?
    else fallback none

def classifyOntologyFastRuntime (o : Ontology) (decls : List FunctionalSyntax.EntityDecl := [])
    (numWorkers : Nat := 8) (auxiliaryClass? : Option IRI := none) (profilePairs : Bool := false)
    (strategy : Strategy := {}) (outputClasses? : Option (List IRI) := none) :
    Option ClassHierarchy :=
  classifyOntologyFastWithModelRuntime o decls numWorkers none auxiliaryClass? profilePairs strategy
    outputClasses?

/-- Consistency through the classification pipeline with an empty output signature:
    every engine still decides consistency, and no class is classified. -/
def consistencyFastRuntime (o : Ontology) (numWorkers : Nat := 8) (strategy : Strategy := {}) :
    Option Bool :=
  (classifyOntologyFastWithModelRuntime o [] numWorkers none none false strategy (some [])).map
    (·.consistent)

/-- Start directly with the per-class locality tableau for an already lowered rule
    set. A single global model proposal can be expensive on many nominal
    guards; the locality path still checks consistency and every answer. -/
def classifyLoweredRulesRuntime (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (numWorkers : Nat) (_profilePairs : Bool := false) (outputClasses? : Option (List IRI) := none) :
    Option ClassHierarchy :=
  classifyTableauFallback o (outputClasses?.getD (collectOutputClasses o decls none)) numWorkers none

theorem classifyOntologyFastRuntime_nonEL_workers_eq (o : Ontology)
    (decls : List FunctionalSyntax.EntityDecl)
    (h : (profileOntology o).leastFragment ≠ .el) (workers : Nat)
    (auxiliaryClass? : Option IRI := none) (strategy : Strategy := {}) :
    classifyOntologyFastRuntime o decls workers auxiliaryClass? false strategy =
      classifyOntologyFastRuntime o decls 1 auxiliaryClass? false strategy := by
  simp only [classifyOntologyFastRuntime, classifyOntologyFastWithModelRuntime, pipelineFallback,
    Observability.timed_eq, classifyCoupledTraced_eq,
    Bool.and_eq_true, beq_iff_eq, h, false_and, ↓reduceIte,
    classifyCoupled_workers_eq,
    HornCB.classifyHornCB_workers_eq,
    classifyTableauFallback_workers_eq]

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
