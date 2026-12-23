import Sabrina.Semantics.OWL2.ABoxAbstraction
import Sabrina.Services.ABox.CoupledMaterialize
import Sabrina.Services.ABox.IncrementalRL
import Sabrina.Services.ABox.Materialize
import Sabrina.Services.ABox.MaterializeSound
import Sabrina.Strategy.Pipeline.RealizeSound
import Sabrina.Observability.Trace

/-!
# ABox Abstraction & Lazy Clash-Driven Refinement (Service Layer)

Implements summary-node partitioning (`SummaryPartition`, `buildInitialSummary`),
linear-time deduplicated ontology abstraction (`abstractOntologyDedup`) with
kernel-verified coverage (`mem_abstractOntologyDedup`), and clash-guided lazy
refinement (`refineSummary`).

All semantic soundness flows from `Sabrina.OWL2.ABoxAbstraction` (Layer 1):
- `checkSummaryValid` verifies `SummaryValid part.apply o rules` in O(|o| + |rules|),
- `mem_abstractOntologyDedup` proves `∀ ax ∈ o, abstractAxiom f ax ∈ abstractOntologyDedup f o`,
so every consistent summary ontology `o_S` provides a certified upper bound on
entailments of `o` under `realDatatypeMap` / `realBuiltinSem`.
-/

namespace Sabrina.OWL2.ABoxAbstraction

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.SWRL
open Sabrina.OWL2.IncrementalRL
open Sabrina.Parallel (mapIndependent)

/-! ## 1. Linear-Time Axiom Deduplication with Proven Coverage -/

def dedupAxiomsLoop (axs : List Axiom) (acc : List Axiom)
    (seen : Std.HashMap String (List Axiom)) : List Axiom :=
  match axs with
  | [] => acc.reverse
  | ax :: rest =>
    let k := renderAxiom ax
    let bucket := seen.getD k []
    if bucket.contains ax then
      dedupAxiomsLoop rest acc seen
    else
      dedupAxiomsLoop rest (ax :: acc) (seen.insert k (ax :: bucket))

/-- Deduplicate a list of axioms in O(N) expected time using `renderAxiom` as a hash key
    with exact `BEq` bucket collision checking. -/
def dedupAxiomsByKey (axs : List Axiom) : List Axiom :=
  dedupAxiomsLoop axs [] {}

/-- Deduplicated abstracted ontology `o_S`. -/
def abstractOntologyDedup (f : IRI → IRI) (o : Ontology) : Ontology :=
  dedupAxiomsByKey (abstractOntology f o)

/-! ## 2. Summary Partitioning -/

/-- A partition of named individuals into summary groups, each represented by one
    canonical member IRI. -/
structure SummaryPartition where
  repOf : Std.HashMap IRI IRI
  membersOf : Std.HashMap IRI (List IRI)
  pinned : Std.HashSet IRI
  namedInds : List IRI
  summaryInds : List IRI

/-- Apply the summary mapping to a named individual IRI (identity outside `repOf`). -/
def SummaryPartition.apply (part : SummaryPartition) (a : IRI) : IRI :=
  part.repOf.getD a a

/-- Collect all named individuals appearing in `o` or `decls`, deduplicated. -/
def collectNamedIndividuals (o : Ontology) (decls : List EntityDecl := []) : List IRI := Id.run do
  let mut seen : Std.HashSet IRI := {}
  let mut out : Array IRI := #[]
  let addInd (ind : Individual) (seen : Std.HashSet IRI) (out : Array IRI) :
      Std.HashSet IRI × Array IRI :=
    match ind with
    | .named a => if seen.contains a then (seen, out) else (seen.insert a, out.push a)
    | .anonymous _ _ => (seen, out)
  for d in decls do
    if d.kind == .namedIndividual && !seen.contains d.iri then
      seen := seen.insert d.iri
      out := out.push d.iri
  for ax in o do
    for a in axiomPinnedInds ax do
      if !seen.contains a then
        seen := seen.insert a
        out := out.push a
    match ax with
    | .classAssertion _ a =>
      let (s, o') := addInd a seen out; seen := s; out := o'
    | .objectAssertion _ a b | .negativeObjectAssertion _ a b =>
      let (s, o') := addInd a seen out; seen := s; out := o'
      let (s, o') := addInd b seen out; seen := s; out := o'
    | .dataAssertion _ a _ | .negativeDataAssertion _ a _ =>
      let (s, o') := addInd a seen out; seen := s; out := o'
    | .sameIndividuals inds | .differentIndividuals inds =>
      for ind in inds do
        let (s, o') := addInd ind seen out; seen := s; out := o'
    | _ => pure ()
  return out.toList

private def sortDedupStrings (xs : List String) : List String :=
  -- `mergeSort`: `qsort` is quadratic when many keys are equal.
  let sorted := xs.toArray.mergeSort (fun a b => !(b < a)) |>.toList
  sorted.foldr (fun s acc => match acc with | h :: _ => if h == s then acc else s :: acc | [] => [s]) []

/-- Build a `SummaryPartition` from explicit member groups. Each non-empty group elects its
    first member as its canonical representative. -/
def buildSummaryFromGroups (pinned : Std.HashSet IRI) (namedInds : List IRI)
    (groups : List (List IRI)) : SummaryPartition := Id.run do
  let mut repOf : Std.HashMap IRI IRI := {}
  let mut membersOf : Std.HashMap IRI (List IRI) := {}
  let mut summaryInds : Array IRI := #[]
  for grp in groups do
    match grp with
    | [] => pure ()
    | rep :: _ =>
      summaryInds := summaryInds.push rep
      membersOf := membersOf.insert rep grp
      for m in grp do
        repOf := repOf.insert m rep
  return {
    repOf := repOf
    membersOf := membersOf
    pinned := pinned
    namedInds := namedInds
    summaryInds := summaryInds.toList
  }

/-- Build the initial structural summary partition of `o` (and optional `rules`):
    1. Pins all TBox/ABox nominal individuals (`axiomPinnedInds`), SWRL rule constants
       (`swrlRulePinnedInds`), and individuals in `SameIndividual` axioms.
    2. Groups non-pinned individuals by `(assertedClasses, outObjProps, inObjProps, dataProps)`.
    3. Splits any bucket that contains two members of the same `DifferentIndividuals` axiom
       so the initial summary never introduces an immediate `DifferentIndividuals(s, s)` clash. -/
def buildInitialSummary (o : Ontology) (decls : List EntityDecl := [])
    (rules : List SWRLRule := []) : SummaryPartition := Id.run do
  let namedInds := collectNamedIndividuals o decls
  let mut pinned : Std.HashSet IRI := {}
  for ax in o do
    for a in axiomPinnedInds ax do
      pinned := pinned.insert a
    match ax with
    | .sameIndividuals inds =>
      for ind in inds do
        match ind with
        | .named a => pinned := pinned.insert a
        | .anonymous _ _ => pure ()
    | _ => pure ()
  for r in rules do
    for a in swrlRulePinnedInds r do
      pinned := pinned.insert a
  -- Collect per-individual structural signatures
  let mut clsMap : Std.HashMap IRI (List String) := {}
  let mut outMap : Std.HashMap IRI (List String) := {}
  let mut inMap : Std.HashMap IRI (List String) := {}
  let mut dataMap : Std.HashMap IRI (List String) := {}
  let mut diffAxioms : Array (List IRI) := #[]
  for ax in o do
    match ax with
    | .classAssertion (.named c) (.named a) =>
      clsMap := clsMap.insert a (c :: clsMap.getD a [])
    | .classAssertion c (.named a) =>
      clsMap := clsMap.insert a (renderClassExpr c :: clsMap.getD a [])
    | .objectAssertion (.named r) (.named a) (.named b) =>
      outMap := outMap.insert a (r :: outMap.getD a [])
      inMap := inMap.insert b (r :: inMap.getD b [])
    | .objectAssertion (.inverse r) (.named a) (.named b) =>
      inMap := inMap.insert a (r :: inMap.getD a [])
      outMap := outMap.insert b (r :: outMap.getD b [])
    | .negativeObjectAssertion (.named r) (.named a) (.named b) =>
      outMap := outMap.insert a (("!" ++ r) :: outMap.getD a [])
      inMap := inMap.insert b (("!" ++ r) :: inMap.getD b [])
    | .negativeObjectAssertion (.inverse r) (.named a) (.named b) =>
      inMap := inMap.insert a (("!" ++ r) :: inMap.getD a [])
      outMap := outMap.insert b (("!" ++ r) :: outMap.getD b [])
    | .dataAssertion dp (.named a) _ =>
      dataMap := dataMap.insert a (dp :: dataMap.getD a [])
    | .negativeDataAssertion dp (.named a) _ =>
      dataMap := dataMap.insert a (("!" ++ dp) :: dataMap.getD a [])
    | .differentIndividuals inds =>
      let ns := inds.filterMap fun | .named a => some a | .anonymous _ _ => none
      if ns.length ≥ 2 then
        diffAxioms := diffAxioms.push ns
    | _ => pure ()
  -- Initial signature map for non-pinned individuals
  let mut sigOf : Std.HashMap IRI String := {}
  for a in namedInds do
    if !pinned.contains a then
      let cs := sortDedupStrings (clsMap.getD a [])
      let os := sortDedupStrings (outMap.getD a [])
      let is_ := sortDedupStrings (inMap.getD a [])
      let ds := sortDedupStrings (dataMap.getD a [])
      let sig := String.intercalate "|" [
        String.intercalate "," cs,
        String.intercalate "," os,
        String.intercalate "," is_,
        String.intercalate "," ds
      ]
      sigOf := sigOf.insert a sig
  -- Pin any individuals that would collide inside a `DifferentIndividuals` axiom
  for ns in diffAxioms do
    let mut seenSig : Std.HashMap String IRI := {}
    for a in ns do
      if !pinned.contains a then
        let s := sigOf.getD a ""
        match seenSig.get? s with
        | some first =>
          pinned := pinned.insert first
          pinned := pinned.insert a
        | none =>
          seenSig := seenSig.insert s a
  -- Partition into groups
  let mut groupsBySig : Std.HashMap String (List IRI) := {}
  let mut sigOrder : Array String := #[]
  let mut groups : Array (List IRI) := #[]
  for a in namedInds do
    if pinned.contains a then
      groups := groups.push [a]
    else
      let s := sigOf.getD a ""
      match groupsBySig.get? s with
      | some prev =>
        groupsBySig := groupsBySig.insert s (a :: prev)
      | none =>
        sigOrder := sigOrder.push s
        groupsBySig := groupsBySig.insert s [a]
  for s in sigOrder do
    if let some grp := groupsBySig.get? s then
      groups := groups.push grp.reverse
  return buildSummaryFromGroups pinned namedInds groups.toList

/-- Summary entity declarations: keeps all non-individual declarations plus `namedIndividual`
    declarations for the summary representatives. -/
def abstractDeclarations (part : SummaryPartition) (decls : List EntityDecl) : List EntityDecl := Id.run do
  let sumSet : Std.HashSet IRI := part.summaryInds.foldl (fun s a => s.insert a) {}
  let mut seenInd : Std.HashSet IRI := {}
  let mut out : Array EntityDecl := #[]
  for d in decls do
    if d.kind == .namedIndividual then
      let rep := part.apply d.iri
      if sumSet.contains rep && !seenInd.contains rep then
        seenInd := seenInd.insert rep
        out := out.push { kind := .namedIndividual, iri := rep }
    else
      out := out.push d
  for rep in part.summaryInds do
    if !seenInd.contains rep then
      seenInd := seenInd.insert rep
      out := out.push { kind := .namedIndividual, iri := rep }
  return out.toList

/-! ## 3. Lazy Clash-Guided Refinement -/

/-- Outcome of one lazy refinement step on an inconsistent summary `o_S`. -/
inductive RefineResult where
  | refined (part : SummaryPartition)
  | genuineInconsistent
  | exhausted

/-- Collect all individuals mentioned in an `RLProof` tree. -/
private partial def rlProofInds : RLProof → List IRI
  | .given _ f => f.individuals
  | .topInst a => [a]
  | .sub1 _ _ _ p | .equivCls _ _ _ _ p | .domain _ _ _ _ p | .range _ _ _ _ p
  | .subRole _ _ _ _ p | .invRole _ _ _ _ p | .invRoleRev _ _ _ _ p | .symRole _ _ _ p
  | .sameSym _ _ p | .botClash _ p | .irreflClash _ _ p => rlProofInds p
  | .sub2 _ _ _ _ p1 p2 | .allValues _ _ _ _ _ p1 p2 | .existL _ _ _ _ _ p1 p2
  | .transRole _ _ _ _ p1 p2 | .roleChain _ _ _ _ _ _ p1 p2 | .funcMerge _ _ _ _ p1 p2
  | .invFuncMerge _ _ _ _ p1 p2 | .sameTrans _ _ _ p1 p2 | .sameCls _ _ _ p1 p2
  | .sameObjL _ _ _ _ p1 p2 | .sameObjR _ _ _ _ p1 p2 | .sameData _ _ _ _ p1 p2
  | .disjClsClash _ _ _ _ p1 p2 | .negObjClash _ _ _ p1 p2 | .asymClash _ _ _ p1 p2
  | .disjRoleClash _ _ _ _ _ p1 p2 | .sameDiffClash _ _ p1 p2 =>
    rlProofInds p1 ++ rlProofInds p2
  | .swrlStep _ _ _ premises _ =>
    premises.flatMap fun (_, p) => rlProofInds p

/-- Split a single merged group `members` into finer sub-groups using 1-hop neighbor
    signatures `(r, part.apply b)` and data literal values; if all members still share
    the same 1-hop signature, bisect the group into two halves. -/
private def splitGroup (o : Ontology) (part : SummaryPartition) (members : List IRI) :
    List (List IRI) := Id.run do
  if members.length ≤ 1 then
    return [members]
  let memSet : Std.HashSet IRI := members.foldl (fun s a => s.insert a) {}
  let mut sigParts : Std.HashMap IRI (List String) := {}
  for ax in o do
    match ax with
    | .objectAssertion (.named r) (.named a) (.named b) =>
      if memSet.contains a then
        sigParts := sigParts.insert a (s!"out:{r}:{part.apply b}" :: sigParts.getD a [])
      if memSet.contains b then
        sigParts := sigParts.insert b (s!"in:{r}:{part.apply a}" :: sigParts.getD b [])
    | .objectAssertion (.inverse r) (.named a) (.named b) =>
      if memSet.contains a then
        sigParts := sigParts.insert a (s!"in:{r}:{part.apply b}" :: sigParts.getD a [])
      if memSet.contains b then
        sigParts := sigParts.insert b (s!"out:{r}:{part.apply a}" :: sigParts.getD b [])
    | .dataAssertion dp (.named a) lit =>
      if memSet.contains a then
        sigParts := sigParts.insert a (s!"dp:{dp}:{lit.lexical}^{lit.datatype}" :: sigParts.getD a [])
    | _ => pure ()
  let mut buckets : Std.HashMap String (List IRI) := {}
  let mut order : Array String := #[]
  for a in members do
    let key := String.intercalate ";" (sortDedupStrings (sigParts.getD a []))
    match buckets.get? key with
    | some prev => buckets := buckets.insert key (a :: prev)
    | none =>
      order := order.push key
      buckets := buckets.insert key [a]
  if order.size ≥ 2 then
    let mut out : Array (List IRI) := #[]
    for k in order do
      if let some g := buckets.get? k then
        out := out.push g.reverse
    return out.toList
  else
    -- Bisect when 1-hop signatures are identical
    let mid := members.length / 2
    return [members.take mid, members.drop mid]

/-- Rebuild `part` after splitting every representative in `toSplit`. -/
private def applySplits (o : Ontology) (part : SummaryPartition) (toSplit : Std.HashSet IRI) :
    SummaryPartition := Id.run do
  let mut newGroups : Array (List IRI) := #[]
  for rep in part.summaryInds do
    let members := part.membersOf.getD rep [rep]
    if toSplit.contains rep && members.length > 1 then
      for sub in splitGroup o part members do
        if !sub.isEmpty then
          newGroups := newGroups.push sub
    else
      newGroups := newGroups.push members
  return buildSummaryFromGroups part.pinned part.namedInds newGroups.toList

/-- Collect merged representatives implicated by functional, inverse-functional, or
    cardinality-constrained properties. -/
private def cardinalityIncidentReps (o : Ontology) (part : SummaryPartition) :
    Std.HashSet IRI := Id.run do
  let mut funcObj : Std.HashSet IRI := {}
  let mut invFuncObj : Std.HashSet IRI := {}
  let mut funcData : Std.HashSet IRI := {}
  for ax in o do
    match ax with
    | .functionalObjectProperty (.named r) => funcObj := funcObj.insert r
    | .functionalObjectProperty (.inverse r) => invFuncObj := invFuncObj.insert r
    | .inverseFunctionalObjectProperty (.named r) => invFuncObj := invFuncObj.insert r
    | .inverseFunctionalObjectProperty (.inverse r) => funcObj := funcObj.insert r
    | .functionalDataProperty dp => funcData := funcData.insert dp
    | _ => pure ()
  let mut reps : Std.HashSet IRI := {}
  for ax in o do
    match ax with
    | .objectAssertion (.named r) (.named a) (.named b) =>
      if funcObj.contains r then
        let ra := part.apply a
        if (part.membersOf.getD ra []).length > 1 then reps := reps.insert ra
      if invFuncObj.contains r then
        let rb := part.apply b
        if (part.membersOf.getD rb []).length > 1 then reps := reps.insert rb
    | .objectAssertion (.inverse r) (.named a) (.named b) =>
      if invFuncObj.contains r then
        let ra := part.apply a
        if (part.membersOf.getD ra []).length > 1 then reps := reps.insert ra
      if funcObj.contains r then
        let rb := part.apply b
        if (part.membersOf.getD rb []).length > 1 then reps := reps.insert rb
    | .dataAssertion dp (.named a) _ =>
      if funcData.contains dp then
        let ra := part.apply a
        if (part.membersOf.getD ra []).length > 1 then reps := reps.insert ra
    | _ => pure ()
  return reps

/-- Fast 10 ms pre-refinement loop using `DifferentIndividuals` self-collisions and
    `IncrementalRL` clash proofs to resolve RL-detectable spurious clashes *before* invoking
    the full SROIQ(D) classifier on `o_S`. -/
def preRefineRL (o : Ontology) (rules : List SWRLRule) (maxRounds : Nat)
    (part : SummaryPartition) : SummaryPartition :=
  go maxRounds part
where
  go : Nat → SummaryPartition → SummaryPartition
    | 0, p => p
    | n + 1, p =>
      let oS := abstractOntologyDedup p.apply o
      let implicated : Std.HashSet IRI := Id.run do
        let mut imp : Std.HashSet IRI := {}
        for ax in oS do
          match ax with
          | .differentIndividuals inds =>
            let mut seen : Std.HashSet IRI := {}
            for ind in inds do
              match ind with
              | .named a =>
                if seen.contains a then imp := imp.insert a
                else seen := seen.insert a
              | .anonymous _ _ => pure ()
          | _ => pure ()
        if imp.isEmpty then
          let compiled := compileRL oS rules
          let mut st := RLDRedState.init compiled
          let mut idx := 0
          for ax in oS do
            if let some f := RLFact.ofAxiom? ax then
              let (st', _) := st.assertFact idx f
              st := st'
              idx := idx + 1
              if st.clashProof.isSome then break
          if let some pf := st.checkClash then
            for a in rlProofInds pf do
              imp := imp.insert a
        return imp
      if implicated.isEmpty then p
      else
        let mergedImpl : Std.HashSet IRI := Id.run do
          let mut m : Std.HashSet IRI := {}
          for rep in implicated do
            if (p.membersOf.getD rep []).length > 1 then
              m := m.insert rep
          return m
        if mergedImpl.isEmpty then p
        else go n (applySplits o p mergedImpl)

/-- One clash-guided lazy refinement step on an inconsistent summary `o_S`:
    1. Checks for `DifferentIndividuals` self-collisions and fast `IncrementalRL` clash proofs
       on `o_S` to isolate the exact summary representatives involved in the clash.
    2. If every implicated rep is already a singleton, returns `.genuineInconsistent`.
    3. Otherwise splits the implicated merged groups (1-hop signature, else bisection).
    4. If `IncrementalRL` cannot explain the clash (e.g. non-RL disjunction/cardinality clash),
       splits merged groups incident to functional/cardinality properties, or else bisects
       up to 8 of the largest remaining merged groups. -/
def refineSummary (o : Ontology) (rules : List SWRLRule) (part : SummaryPartition) :
    RefineResult := Id.run do
  let oS := abstractOntologyDedup part.apply o
  let mut implicated : Std.HashSet IRI := {}
  -- 1. Check `DifferentIndividuals` self-collisions in `o_S`
  for ax in oS do
    match ax with
    | .differentIndividuals inds =>
      let mut seen : Std.HashSet IRI := {}
      for ind in inds do
        match ind with
        | .named a =>
          if seen.contains a then implicated := implicated.insert a
          else seen := seen.insert a
        | .anonymous _ _ => pure ()
    | _ => pure ()
  -- 2. Check fast `IncrementalRL` clash proof on `o_S`
  if implicated.isEmpty then
    let compiled := compileRL oS rules
    let mut st := RLDRedState.init compiled
    let mut idx := 0
    for ax in oS do
      if let some f := RLFact.ofAxiom? ax then
        let (st', _) := st.assertFact idx f
        st := st'
        idx := idx + 1
        if st.clashProof.isSome then break
    if let some pf := st.checkClash then
      for a in rlProofInds pf do
        implicated := implicated.insert a
  if !implicated.isEmpty then
    let mut mergedImpl : Std.HashSet IRI := {}
    for rep in implicated do
      if (part.membersOf.getD rep []).length > 1 then
        mergedImpl := mergedImpl.insert rep
    if mergedImpl.isEmpty then
      return .genuineInconsistent
    return .refined (applySplits o part mergedImpl)
  -- 3. Fallback: split merged groups incident to functional properties
  let funcReps := cardinalityIncidentReps o part
  if !funcReps.isEmpty then
    return .refined (applySplits o part funcReps)
  -- 4. Final fallback: bisect up to 8 largest merged groups
  let merged := part.summaryInds.filter fun r => (part.membersOf.getD r []).length > 1
  if merged.isEmpty then
    return .genuineInconsistent
  -- `mergeSort`: `qsort` is quadratic when many keys are equal.
  let sorted := merged.toArray.mergeSort (fun a b =>
    (part.membersOf.getD a []).length ≥ (part.membersOf.getD b []).length)
  let mut topK : Std.HashSet IRI := {}
  for i in [:Nat.min 8 sorted.size] do
    topK := topK.insert sorted[i]!
  return .refined (applySplits o part topK)

open Sabrina.OWL2.Classification
open Sabrina.OWL2.Classifiers
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Profile
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize

/-- Returns `true` iff `ax` is a TBox/RBox axiom (not an ABox assertion). -/
def isTBoxAxiom : Axiom → Bool
  | .classAssertion .. | .objectAssertion .. | .negativeObjectAssertion ..
  | .dataAssertion .. | .negativeDataAssertion ..
  | .sameIndividuals .. | .differentIndividuals .. => false
  | _ => true

/-- TBox/RBox fragment of `o`, always a syntactic subset of `o`. -/
def tboxOf (o : Ontology) : Ontology := o.filter isTBoxAxiom

/-- Decide `o ⊨ SubClassOf(a, b)` on the ⊥-module of `o` using `fastConsistencyCheck`. -/
def checkSubOnMod (o : Ontology) (idx : LocalityIndex) (a b : IRI) : Option Bool :=
  let mod := (extractBotModuleWithIndex idx o (axiomSig (.subClassOf (.named a) (.named b)))).1
  decidesSubsumption fastConsistencyCheck mod a b

def filterMByCheck {α : Type} (numWorkers : Nat) (f : α → Option Bool) (xs : List α) :
    Option (List α) :=
  let res := if numWorkers ≤ 1 then xs.mapM (fun x => (f x).map (fun b => (x, b)))
    else (mapIndependent numWorkers (fun x => (f x).map (fun b => (x, b))) xs).mapM id
  res.map fun pairs => pairs.filterMap fun (x, b) => if b then some x else none

/-- **Classification Sandwich**: given a consistent summary hierarchy `hierS` (upper bound)
    and the TBox-only hierarchy `tboxHier` (lower bound) over the same `namedClasses`,
    verifies only the residual pairs `hierS \ tboxHier` on `o` via ⊥-module
    `fastConsistencyCheck`, producing an exact `ClassHierarchy` for `o`. -/
def classifyFromSummary (o : Ontology) (namedClasses : List IRI)
    (hierS tboxHier : ClassHierarchy) (idx : LocalityIndex) (numWorkers : Nat := 8) :
    Option ClassHierarchy :=
  if !hierS.consistent then none
  else
    let lbUnsat : Std.HashSet IRI :=
      if tboxHier.consistent then tboxHier.unsatisfiable.foldl (fun s c => s.insert c) {} else {}
    let lbSub : Std.HashSet (IRI × IRI) :=
      if tboxHier.consistent then Classifiers.setOfPairs tboxHier.subsumptions else {}
    if tboxHier.consistent && hierS.unsatisfiable.all lbUnsat.contains &&
        hierS.subsumptions.all lbSub.contains then
      some tboxHier
    else
      match filterMByCheck numWorkers (fun c =>
          if lbUnsat.contains c then some true else checkSubOnMod o idx c nothing) hierS.unsatisfiable with
      | none => none
      | some exactUnsat =>
        match filterMByCheck numWorkers (fun p =>
            if lbSub.contains p then some true else checkSubOnMod o idx p.1 p.2) hierS.subsumptions with
        | none => none
        | some exactSubs =>
          some {
            consistent := true
            classes := namedClasses
            unsatisfiable := exactUnsat
            subsumptions := exactSubs
          }

/-- What classification and realization use of a summary ontology `oS` of `o` under `f`: `oS` is
    satisfiable only if `o` is, and every subsumption and type `o` entails over classes in `G`
    holds in `oS` after renaming individuals by `f`. `SummaryTransfer.of_abstract` gives it for a rule-free summary;
    `SWRLAbstraction.lean` gives it when both sides are lowerings of DL-safe rules. -/
structure SummaryTransfer (f : IRI → IRI) (G : IRI → Prop) (o oS : Ontology) : Prop where
  sat : Satisfiable realDatatypeMap oS → Satisfiable realDatatypeMap o
  sub : ∀ {a b : IRI}, G a → G b → Entails realDatatypeMap o [.subClassOf (.named a) (.named b)] →
    Entails realDatatypeMap oS [.subClassOf (.named a) (.named b)]
  inst : ∀ {c a : IRI}, G c → Entails realDatatypeMap o [.classAssertion (.named c) (.named a)] →
    Entails realDatatypeMap oS [.classAssertion (.named c) (.named (f a))]

/-- The same for the property and equality axioms, which materialization also uses. -/
structure SummaryPropTransfer (f : IRI → IRI) (o oS : Ontology) : Prop where
  same : ∀ {a b : IRI}, Entails realDatatypeMap o [.sameIndividuals [.named a, .named b]] →
    Entails realDatatypeMap oS [.sameIndividuals [.named (f a), .named (f b)]]
  subObj : ∀ {r s : IRI}, Entails realDatatypeMap o [.subObjectProperty (.named r) (.named s)] →
    Entails realDatatypeMap oS [.subObjectProperty (.named r) (.named s)]
  obj : ∀ {r a b : IRI},
    Entails realDatatypeMap o [.objectAssertion (.named r) (.named a) (.named b)] →
    Entails realDatatypeMap oS [.objectAssertion (.named r) (.named (f a)) (.named (f b))]
  dat : ∀ {dp a : IRI} {l : Literal}, Entails realDatatypeMap o [.dataAssertion dp (.named a) l] →
    Entails realDatatypeMap oS [.dataAssertion dp (.named (f a)) l]

/-! ## 5. Realization Sandwich (`L(a) ⊆ trueTypes(o, a) ⊆ U(a) = real_S(f(a))`) -/

/-- Check one residual `(c, a)` on `o`: fast 2-hop ego-neighborhood proof first,
    then ⊥-module `fastConsistencyCheck`. -/
def checkInstResidual (o : Ontology) (idx : LocalityIndex) (egoIdx? : Option ABoxEgoIndex)
    (c a : IRI) : Option Bool :=
  let ax := Axiom.classAssertion (.named c) (.named a)
  match egoIdx? with
  | some eidx =>
    let modEgo := (extractBotModuleFast (eidx.egoOntology [a]) (axiomSig ax)).1
    if decidesInstance fastConsistencyCheck modEgo c a == some true then
      some true
    else
      let mod := (extractBotModuleWithIndex idx o (axiomSig ax)).1
      decidesInstance fastConsistencyCheck mod c a
  | none =>
    let mod := (extractBotModuleWithIndex idx o (axiomSig ax)).1
    decidesInstance fastConsistencyCheck mod c a

/-- Process residual candidate types `cands` for individual `a`, closing under `superMap`
    whenever a residual is confirmed entailed. -/
def checkResidualsLoop (o : Ontology) (idx : LocalityIndex) (egoIdx? : Option ABoxEgoIndex)
    (superMap : Std.HashMap IRI (List IRI)) (a : IRI) (cands : List IRI)
    (known : Std.HashSet IRI) : Option (Std.HashSet IRI) :=
  match cands with
  | [] => some known
  | c :: rest =>
    if known.contains c then
      checkResidualsLoop o idx egoIdx? superMap a rest known
    else
      match checkInstResidual o idx egoIdx? c a with
      | none => none
      | some false => checkResidualsLoop o idx egoIdx? superMap a rest known
      | some true =>
        let known' := (superMap.getD c []).foldl (fun s sup => s.insert sup) (known.insert c)
        checkResidualsLoop o idx egoIdx? superMap a rest known'

/-- Build a map from summary representative `s` to the set of types realized for `s` in `realS`. -/
def summaryUpperTypeMap (realS : RealizationResult) : Std.HashMap IRI (Std.HashSet IRI) :=
  realS.entries.foldl (fun m e =>
    m.insert e.individual (e.allTypes.foldl (fun s c => s.insert c) {})) {}

/-- **Realization Sandwich**: realizes every individual `a` of `o` using:
    - lower bound `L(a)` from `realizeEntailedTypes` on `o` (linear-time checked ABox closure),
    - upper bound `U(a)` from `realS` at `part.apply a`,
    - residual checks only for `c ∈ U(a) \ L(a)` (or classes absent from `realSClasses`). -/
def realizeFromSummary (o : Ontology) (decls : List EntityDecl)
    (part : SummaryPartition) (exactHier : ClassHierarchy)
    (realS : RealizationResult) (realSClasses : Std.HashSet IRI)
    (numWorkers : Nat := 8) (auxiliaryClass? : Option IRI := none)
    (idx? : Option LocalityIndex := none) (egoIdx? : Option ABoxEgoIndex := none) :
    Option RealizationResult :=
  let namedClasses := collectOutputClasses o decls auxiliaryClass?
  let namedInds := Classification.collectNamedIndividuals o decls
  if !exactHier.consistent || !realS.consistent then none
  else
    let idx := idx?.getD (LocalityIndex.build o)
    let egoIdx? := match egoIdx? with
      | some e => some e
      | none => if namedInds.length ≥ 32 then some (ABoxEgoIndex.build o) else none
    let subSet := Classifiers.setOfPairs exactHier.subsumptions
    let superMap := hierSuperMap exactHier
    let p? := (normalizeWithDefs o).map Prod.snd
    let entailedByInd := Observability.timed "abox_abs.closure"
      (fun _ => realizeEntailedTypes o p? superMap namedInds)
      (fun _ => [("inds", .nat namedInds.length)])
    let upperByRep := summaryUpperTypeMap realS
    let realizeOne (a : IRI) : Option IndividualTypes :=
      let lbSet := entailedByInd.getD a {}
      let hasRep := upperByRep.contains (part.apply a)
      let ubSet := upperByRep.getD (part.apply a) {}
      let residuals := namedClasses.filter fun c =>
        c != thing && !lbSet.contains c && (!hasRep || ubSet.contains c || !realSClasses.contains c)
      (checkResidualsLoop o idx egoIdx? superMap a residuals lbSet).map fun known =>
        let allTypes := namedClasses.filter fun c => c == thing || known.contains c
        let directTypes := computeDirectTypesFast allTypes subSet
        { individual := a, allTypes, directTypes }
    (Observability.timed "abox_abs.residuals"
      (fun _ => if numWorkers ≤ 1 then namedInds.mapM realizeOne
        else (mapIndependent numWorkers realizeOne namedInds).mapM id)
      (fun _ => [("inds", .nat namedInds.length)])).map fun entries =>
      { consistent := true, individuals := namedInds, entries }

/-- Refine `part` up to `maxRounds` times until `o_S` is consistent and both classified
    and realized. Returns `none` if genuinely inconsistent or budget exhausted (caller
    falls back cleanly to the unabstracted pipeline). -/
def refineAndSolveSummary (o : Ontology) (decls : List EntityDecl)
    (namedClasses : List IRI) (numWorkers : Nat := 8)
    (auxiliaryClass? : Option IRI := none) (strategy : Strategy := {})
    (maxRounds : Nat := 6) (part0 : SummaryPartition) (enforceRatio : Bool := true) :
    Option (SummaryPartition × Ontology × List EntityDecl × ClassHierarchy × RealizationResult) :=
  let partPre := Observability.timed "abox_abs.pre_refine_rl"
    (fun _ => preRefineRL o [] maxRounds part0)
    (fun p => [("summary_inds", .nat p.summaryInds.length)])
  go maxRounds partPre
where
  go : Nat → SummaryPartition →
      Option (SummaryPartition × Ontology × List EntityDecl × ClassHierarchy × RealizationResult)
    | 0, _ => none
    | n + 1, part =>
      if enforceRatio && part.summaryInds.length * 2 > part.namedInds.length then none
      else if !checkSummaryValid part.apply o [] then none
      else
        let oS := abstractOntologyDedup part.apply o
        let declsS := abstractDeclarations part decls
        match Observability.timed "abox_abs.summary_classify"
            (fun _ => classifyOntologyFastWithModelRuntime oS declsS numWorkers none auxiliaryClass?
              (strategy := strategy) (outputClasses? := some namedClasses))
            (fun h => [("summary_inds", .nat part.summaryInds.length),
                       ("consistent", .bool (h.map (·.consistent) |>.getD false))]) with
        | none => none
        | some hierS =>
          if !hierS.consistent then
            match Observability.timed "abox_abs.refine"
                (fun _ => refineSummary o [] part)
                (fun r => [("refined", .bool (match r with | .refined _ => true | _ => false))]) with
            | .refined part' => go n part'
            | .genuineInconsistent | .exhausted => none
          else
            match Observability.timed "abox_abs.summary_realize"
                (fun _ => realizeFromHierarchyWithModelRuntime oS declsS hierS numWorkers none auxiliaryClass? none)
                (fun r => [("answered", .bool r.isSome)]) with
            | none => none
            | some realS =>
              if realS.consistent then some (part, oS, declsS, hierS, realS)
              else none

/-- **Abstracted Runtime Realization**: builds a summary partition, refines lazily on
    spurious clashes, sandwiches both classification and realization, and returns an exact
    `RealizationResult` (or `none` to fall back to the unabstracted pipeline). -/
def realizeWithAbstractionRuntime (o : Ontology) (decls : List EntityDecl := [])
    (numWorkers : Nat := 8) (auxiliaryClass? : Option IRI := none)
    (strategy : Strategy := {}) (minInds : Nat := 64) (maxRounds : Nat := 6) :
    Option RealizationResult := do
  let part0 := Observability.timed "abox_abs.build"
    (fun _ => buildInitialSummary o decls [])
    (fun p => [("named_inds", .nat p.namedInds.length), ("summary_inds", .nat p.summaryInds.length)])
  if part0.namedInds.length < minInds then none
  if part0.summaryInds.length * 2 > part0.namedInds.length then none
  let namedClasses := collectOutputClasses o decls auxiliaryClass?
  let (part, oS, declsS, hierS, realS) ←
    refineAndSolveSummary o decls namedClasses numWorkers auxiliaryClass? strategy maxRounds part0 (minInds > 0)
  let tbox := tboxOf o
  let tboxHier ← Observability.timed "abox_abs.tbox_classify"
    (fun _ => classifyOntologyFastWithModelRuntime tbox decls numWorkers none auxiliaryClass?
      (strategy := strategy) (outputClasses? := some namedClasses))
    (fun r => [("answered", .bool r.isSome)])
  let idx := LocalityIndex.build o
  let exactHier ← classifyFromSummary o namedClasses hierS tboxHier idx numWorkers
  let realSClasses : Std.HashSet IRI :=
    (collectOutputClasses oS declsS auxiliaryClass?).foldl (fun s c => s.insert c) {}
  realizeFromSummary o decls part exactHier realS realSClasses numWorkers auxiliaryClass? (some idx)

/-! ## 6. Materialization Sandwich (`materializeWithAbstractionRuntime`) -/

/-- Check that `part` covers every concrete named individual in `inds` (mapping it into `indsS`
    and `part.summaryInds`, with `a ∈ part.membersOf[part.apply a]`), and that `oS`/`declsS`
    preserve all named object and data properties of `o`/`decls`. -/
def checkPartitionAndSig (o : Ontology) (decls : List EntityDecl) (part : SummaryPartition)
    (oS : Ontology) (declsS : List EntityDecl) : Bool :=
  let inds := Classification.collectNamedIndividuals o decls
  let indsSSet : Std.HashSet IRI :=
    (Classification.collectNamedIndividuals oS declsS).foldl (fun s a => s.insert a) {}
  let sumSet : Std.HashSet IRI := part.summaryInds.foldl (fun s a => s.insert a) {}
  let propsSSet : Std.HashSet IRI :=
    (Materialize.collectNamedObjectProperties oS declsS).foldl (fun s r => s.insert r) {}
  let dpropsSSet : Std.HashSet IRI :=
    (Materialize.namedDataProperties oS declsS).foldl (fun s dp => s.insert dp) {}
  inds.all (fun a =>
    let sa := part.apply a
    indsSSet.contains sa && sumSet.contains sa && (part.membersOf.getD sa [sa]).contains a) &&
  (Materialize.collectNamedObjectProperties o decls).all propsSSet.contains &&
  (Materialize.namedDataProperties o decls).all dpropsSSet.contains

/-- Convert a certified `CoupledMatOut` on the summary ontology `oS` into the list of summary
    axioms consumed by `materializeFromSummary`. -/
def summaryAxsOfCore (mS : CoupledMaterialize.CoupledMatOut) : List Axiom :=
  mS.subProps.map (fun (r, s) => .subObjectProperty (.named r) (.named s)) ++
  mS.objAsserts.map (fun (r, a, b) => .objectAssertion (.named r) (.named a) (.named b)) ++
  mS.dataAsserts.map (fun (dp, a, l) => .dataAssertion dp (.named a) l) ++
  mS.sameAs.map (fun (a, b) => .sameIndividuals [.named a, .named b])

def expandObjCandsGo (part : SummaryPartition)
    (propSet indSet : Std.HashSet IRI) (toldEdges : Std.HashSet (IRI × IRI × IRI))
    (assertedByKey : Std.HashMap String (List Axiom)) :
    List Axiom → List Axiom → Nat → List Axiom × Bool
  | [], acc, _ => (acc, false)
  | ax :: rest, acc, cnt =>
    match ax with
    | .objectAssertion (.named r) (.named sa) (.named sb) =>
      if propSet.contains r then
        let as := part.membersOf.getD sa [sa]
        let bs := part.membersOf.getD sb [sb]
        let prod := as.length * bs.length
        if cnt + prod > 8192 then ([], true)
        else
          let newCands := as.flatMap fun a => bs.filterMap fun b =>
            if indSet.contains a && indSet.contains b && !toldEdges.contains (r, a, b) then
              let cand := Axiom.objectAssertion (.named r) (.named a) (.named b)
              if !(assertedByKey.getD (renderAxiom cand) []).contains cand then some cand else none
            else none
          expandObjCandsGo part propSet indSet toldEdges assertedByKey rest (newCands ++ acc) (cnt + prod)
      else expandObjCandsGo part propSet indSet toldEdges assertedByKey rest acc cnt
    | _ => expandObjCandsGo part propSet indSet toldEdges assertedByKey rest acc cnt

def expandObjCands (part : SummaryPartition)
    (propSet indSet : Std.HashSet IRI) (toldEdges : Std.HashSet (IRI × IRI × IRI))
    (assertedByKey : Std.HashMap String (List Axiom))
    (summaryAxs : List Axiom) : List Axiom × Bool :=
  expandObjCandsGo part propSet indSet toldEdges assertedByKey summaryAxs [] 0

def expandDataCands (part : SummaryPartition) (indSet : Std.HashSet IRI)
    (assertedByKey : Std.HashMap String (List Axiom))
    (summaryAxs : List Axiom) : List (IRI × IRI × Literal) :=
  summaryAxs.flatMap fun ax =>
    match ax with
    | .dataAssertion dp (.named sa) lit =>
      (part.membersOf.getD sa [sa]).filterMap fun a =>
        if indSet.contains a then
          let cand := Axiom.dataAssertion dp (.named a) lit
          if !(assertedByKey.getD (renderAxiom cand) []).contains cand then some (dp, a, lit) else none
        else none
    | _ => []

def expandCrossSameGo (part : SummaryPartition) (indSet : Std.HashSet IRI) :
    List Axiom → List Axiom → Nat → List Axiom × Bool
  | [], acc, _ => (acc, false)
  | ax :: rest, acc, cnt =>
    match ax with
    | .sameIndividuals [.named sa, .named sb] =>
      if sa != sb then
        let as := part.membersOf.getD sa [sa]
        let bs := part.membersOf.getD sb [sb]
        let prod := as.length * bs.length
        if cnt + prod > 4096 then ([], true)
        else
          let newCands := as.flatMap fun a => bs.filterMap fun b =>
            if a != b && indSet.contains a && indSet.contains b then
              some (.sameIndividuals [.named a, .named b])
            else none
          expandCrossSameGo part indSet rest (newCands ++ acc) (cnt + prod)
      else expandCrossSameGo part indSet rest acc cnt
    | _ => expandCrossSameGo part indSet rest acc cnt

def expandWithinSameGo (part : SummaryPartition) (indSet : Std.HashSet IRI) :
    List IRI → List Axiom → Nat → List Axiom × Bool
  | [], acc, _ => (acc, false)
  | rep :: rest, acc, cnt =>
    let members := part.membersOf.getD rep [rep]
    let prod := members.length * members.length
    if members.length ≥ 2 then
      if cnt + prod > 4096 then ([], true)
      else
        let newCands := members.flatMap fun a => members.filterMap fun b =>
          if a != b && indSet.contains a && indSet.contains b then
            some (.sameIndividuals [.named a, .named b])
          else none
        expandWithinSameGo part indSet rest (newCands ++ acc) (cnt + prod)
    else expandWithinSameGo part indSet rest acc cnt

def expandSameCands (o : Ontology) (part : SummaryPartition)
    (indSet : Std.HashSet IRI) (summaryAxs : List Axiom) : List Axiom × Bool :=
  let (cross, ov1) := expandCrossSameGo part indSet summaryAxs [] 0
  if ov1 then ([], true)
  else if noEqualityOntology o then (cross, false)
  else expandWithinSameGo part indSet part.summaryInds cross cross.length

/-- Too many equality candidates (`expandSameCands`). `materializeFromSummary` tests this first: the
    checks of the other parts can take seconds and would be thrown away. -/
def sameOverflow (o : Ontology) (part : SummaryPartition) (inds : List IRI)
    (summaryAxs? : Option (List Axiom)) (opts : Materialize.MaterializeOptions) : Bool :=
  opts.includeSameIndividuals && summaryAxs?.any fun axs =>
    (expandSameCands o part (inds.foldl (fun s a => s.insert a) {}) axs).2

/-- **Materialization Sandwich**: materializes `o` using a pre-solved consistent summary
    `(part, oS, declsS, exactHier, exactReal)` and (when extra ABox parts are requested)
    the summary's extra axioms `summaryAxs?`. Every emitted inferred axiom is either
    from `exactHier`, `exactReal`, the coverage repair, the kernel-checked positive ABox
    closure `checkClosureLog` on `o`, or confirmed by `checkBatchRuntime` on `o`. -/
def materializeFromSummary (o : Ontology) (decls : List EntityDecl)
    (part : SummaryPartition) (exactHier : ClassHierarchy) (exactReal : RealizationResult)
    (summaryAxs? : Option (List Axiom))
    (opts : Materialize.MaterializeOptions := {}) (numWorkers : Nat := 8)
    (idx? : Option LocalityIndex := none) (egoIdx? : Option ABoxEgoIndex := none)
    (assertionsCompleteFlag : Bool := false) :
    Option Materialize.MaterializeResult :=
  if sameOverflow o part exactReal.individuals summaryAxs? opts then none else do
  if !exactHier.consistent || !exactReal.consistent then none
  let needExtra := opts.includeSubObjectProperties || opts.includeObjectPropertyAssertions ||
    opts.includeSameIndividuals || opts.includeDataPropertyAssertions
  let extraInferred ← if !needExtra then some [] else do
    let summaryAxs ← summaryAxs?
    let idx := idx?.getD (LocalityIndex.build o)
    let inds := exactReal.individuals
    let egoIdx? := match egoIdx? with
      | some e => some e
      | none => if inds.length ≥ 32 then some (ABoxEgoIndex.build o) else none
    let superMap := hierSuperMap exactHier
    let closure? : Option CState :=
      ((normalizeWithDefs o).map Prod.snd).map fun p =>
        let raw := computePositiveABoxClosure p superMap inds
        checkClosureLog p superMap raw.log
    let assertedByKey : Std.HashMap String (List Axiom) :=
      o.foldl (fun m a => let k := renderAxiom a; m.insert k (a :: m.getD k [])) {}
    let isAsserted (ax : Axiom) : Bool :=
      (assertedByKey.getD (renderAxiom ax) []).contains ax
    -- 1. SubObjectProperties: upper bound from `summaryAxs`, checked on `o`
    let subPart ← Materialize.optPart opts.includeSubObjectProperties fun _ =>
      let props := Materialize.collectNamedObjectProperties o decls
      let propSet : Std.HashSet IRI := props.foldl (fun s r => s.insert r) {}
      let cands := summaryAxs.filterMap fun ax =>
        match ax with
        | .subObjectProperty (.named r) (.named s) =>
          if r != s && propSet.contains r && propSet.contains s && !isAsserted ax
          then some ax else none
        | _ => none
      Materialize.checkBatchRuntime o idx none egoIdx? numWorkers
        (dedupAxiomsByKey (cands.filter fun ax => (SROIQD.Termination.ExtendedQuery.axiomAnonDocs ax).isEmpty))
    -- 2. ObjectPropertyAssertions: L_obj from `checkClosureLog`, residuals from `summaryAxs` expanded
    let objPart ← Materialize.optPart opts.includeObjectPropertyAssertions fun _ =>
      let props := Materialize.collectNamedObjectProperties o decls
      let propSet : Std.HashSet IRI := props.foldl (fun s r => s.insert r) {}
      let indSet : Std.HashSet IRI := inds.foldl (fun s a => s.insert a) {}
      let toldEdges : Std.HashSet (IRI × IRI × IRI) := match closure? with
        | some cl => cl.edges
        | none => {}
      let told : List Axiom := toldEdges.toList.filterMap fun (r, a, b) =>
        if propSet.contains r && indSet.contains a && indSet.contains b then
          let ax := Axiom.objectAssertion (.named r) (.named a) (.named b)
          if !isAsserted ax then some ax else none
        else none
      let (resCands, overflow) := expandObjCands part propSet indSet toldEdges assertedByKey summaryAxs
      if overflow then none
      else
        (Materialize.checkBatchRuntime o idx none egoIdx? numWorkers
          (dedupAxiomsByKey (resCands.filter fun ax =>
            (SROIQD.Termination.ExtendedQuery.axiomAnonDocs ax).isEmpty))).map (told ++ ·)
    -- 3. DataPropertyAssertions: L_data from `checkClosureLog`, residuals from `summaryAxs` expanded
    let dataPart ← Materialize.optPart opts.includeDataPropertyAssertions fun _ =>
      let indSet : Std.HashSet IRI := inds.foldl (fun s a => s.insert a) {}
      let toldData : Std.HashMap (IRI × IRI) (List Datatypes.Value) := match closure? with
        | some cl => cl.data
        | none => {}
      let allDataCands := expandDataCands part indSet assertedByKey summaryAxs
      let told : List Axiom := allDataCands.filterMap fun c =>
        if Materialize.toldDataHas toldData c then
          some (Axiom.dataAssertion c.1 (.named c.2.1) c.2.2)
        else none
      let resCands : List Axiom := allDataCands.filterMap fun c =>
        if !Materialize.toldDataHas toldData c then
          some (Axiom.dataAssertion c.1 (.named c.2.1) c.2.2)
        else none
      (Materialize.checkBatchRuntime o idx none egoIdx? numWorkers
        (dedupAxiomsByKey (resCands.filter fun ax =>
          (SROIQD.Termination.ExtendedQuery.axiomAnonDocs ax).isEmpty))).map (told ++ ·)
    -- 4. SameIndividual: cross-bucket pairs from `summaryAxs`, plus within-bucket if equality axioms exist
    let samePart ← Materialize.optPart opts.includeSameIndividuals fun _ =>
      let indSet : Std.HashSet IRI := inds.foldl (fun s a => s.insert a) {}
      let (cands, overflow) := expandSameCands o part indSet summaryAxs
      if overflow then none
      else
        Materialize.checkBatchRuntime o idx none egoIdx? numWorkers
          (dedupAxiomsByKey (cands.filter fun ax =>
            (SROIQD.Termination.ExtendedQuery.axiomAnonDocs ax).isEmpty))
    pure (subPart ++ objPart ++ samePart ++ dataPart)
  let rawCls := Materialize.materializedClassAxioms exactHier opts
  let rawTyp := Materialize.materializedTypeAxioms exactReal opts
  let clsTyp := rawCls ++ rawTyp
  let allTypesList : List (IRI × IRI) :=
    exactReal.entries.flatMap fun e => e.allTypes.map fun c => (e.individual, c)
  let subRep := CoupledMaterialize.subMissingFrom exactHier.subsumptions opts clsTyp
  let typRep := CoupledMaterialize.typeMissingFrom exactHier.subsumptions allTypesList opts clsTyp
  let rawInferred := clsTyp ++ subRep ++ typRep ++ extraInferred
  let freshInferred := Materialize.freshAxioms o rawInferred
  return {
    consistent := true
    assertedAxioms := o
    inferredAxioms := freshInferred
    materializedOntology := if opts.includeAsserted then o ++ freshInferred else freshInferred
    assertionsComplete := assertionsCompleteFlag
  }

/-- Compute the certified summary extra-axiom upper bound for `oS` using `coupledMaterializeWith`. -/
def summaryExtraForAbs (o : Ontology) (decls : List EntityDecl)
    (part : SummaryPartition) (oS : Ontology) (declsS : List EntityDecl)
    (opts : Materialize.MaterializeOptions) (numWorkers : Nat) (strategy : Strategy) :
    Option (Option (List Axiom)) :=
  let needExtra := opts.includeSubObjectProperties || opts.includeObjectPropertyAssertions ||
    opts.includeSameIndividuals || opts.includeDataPropertyAssertions
  if !needExtra then some none
  else if !checkPartitionAndSig o decls part oS declsS then none
  else
    match Observability.timed "abox_abs.summary_extra"
        (fun _ => CoupledMaterialize.coupledMaterializeWith oS declsS opts numWorkers strategy.coupled)
        (fun r => [("answered", .bool r.isSome)]) with
    | none => none
    | some (mS, resS) =>
      if !mS.consistent then none
      else if (opts.includeObjectPropertyAssertions || opts.includeDataPropertyAssertions) &&
          !resS.assertionsComplete then none
      else some (some (summaryAxsOfCore mS))

/-- **Abstracted Runtime Materialization**: runs summary partitioning + lazy refinement,
    sandwiches classification, realization, and extra ABox materialization (using certified
    `CoupledMaterialize.coupledMaterializeWith` on `oS` so upper bounds are provably complete),
    and returns `none` to fall back cleanly to the unabstracted materializer if not compressed,
    inconsistent/exhausted, or if the summary completeness checks do not pass. -/
def materializeWithAbstractionRuntime (o : Ontology) (decls : List EntityDecl := [])
    (opts : Materialize.MaterializeOptions := {}) (numWorkers : Nat := 8)
    (auxiliaryClass? : Option IRI := none) (strategy : Strategy := {})
    (minInds : Nat := 64) (maxRounds : Nat := 6) : Option Materialize.MaterializeResult := do
  let part0 := Observability.timed "abox_abs.build"
    (fun _ => buildInitialSummary o decls [])
    (fun p => [("named_inds", .nat p.namedInds.length), ("summary_inds", .nat p.summaryInds.length)])
  if part0.namedInds.length < minInds then none
  if part0.summaryInds.length * 2 > part0.namedInds.length then none
  let namedClasses := collectOutputClasses o decls auxiliaryClass?
  let (part, oS, declsS, hierS, realS) ←
    refineAndSolveSummary o decls namedClasses numWorkers auxiliaryClass? strategy maxRounds part0 (minInds > 0)
  let tbox := tboxOf o
  let tboxHier ← Observability.timed "abox_abs.tbox_classify"
    (fun _ => classifyOntologyFastWithModelRuntime tbox decls numWorkers none auxiliaryClass?
      (strategy := strategy) (outputClasses? := some namedClasses))
    (fun r => [("answered", .bool r.isSome)])
  let idx := LocalityIndex.build o
  let exactHier ← classifyFromSummary o namedClasses hierS tboxHier idx numWorkers
  let realSClasses : Std.HashSet IRI :=
    (collectOutputClasses oS declsS auxiliaryClass?).foldl (fun s c => s.insert c) {}
  let inds := Classification.collectNamedIndividuals o decls
  let egoIdx? : Option ABoxEgoIndex := if inds.length ≥ 32 then some (ABoxEgoIndex.build o) else none
  let exactReal ← realizeFromSummary o decls part exactHier realS realSClasses
    numWorkers auxiliaryClass? (some idx) egoIdx?
  let summaryAxs? ← summaryExtraForAbs o decls part oS declsS opts numWorkers strategy
  materializeFromSummary o decls part exactHier exactReal summaryAxs? opts numWorkers (some idx) egoIdx? true

/-- What `materializeFromSummary` needs of the summary axioms `axs` to write every entailed
    property and equality axiom of `o`: the partition covers the individuals, and every requested
    entailment of `o` has its image among `axs` (property assertions only when `flag` is set). -/
structure ExtraUpper (o : Ontology) (decls : List EntityDecl) (part : SummaryPartition)
    (opts : Materialize.MaterializeOptions) (axs : List Axiom) (flag : Bool) : Prop where
  inds : ∀ a ∈ Classification.collectNamedIndividuals o decls,
    part.apply a ∈ part.summaryInds ∧ a ∈ part.membersOf.getD (part.apply a) [part.apply a]
  subObj : opts.includeSubObjectProperties = true → ∀ r s,
    r ∈ Materialize.collectNamedObjectProperties o decls →
    s ∈ Materialize.collectNamedObjectProperties o decls → r ≠ s →
    Entails realDatatypeMap o [.subObjectProperty (.named r) (.named s)] →
    Axiom.subObjectProperty (.named r) (.named s) ∈ axs
  same : opts.includeSameIndividuals = true → ∀ a b,
    a ∈ Classification.collectNamedIndividuals o decls →
    b ∈ Classification.collectNamedIndividuals o decls → part.apply a ≠ part.apply b →
    Entails realDatatypeMap o [.sameIndividuals [.named a, .named b]] →
    Axiom.sameIndividuals [.named (part.apply a), .named (part.apply b)] ∈ axs
  obj : flag = true → opts.includeObjectPropertyAssertions = true → ∀ r a b,
    r ∈ Materialize.collectNamedObjectProperties o decls →
    a ∈ Classification.collectNamedIndividuals o decls →
    b ∈ Classification.collectNamedIndividuals o decls →
    Entails realDatatypeMap o [.objectAssertion (.named r) (.named a) (.named b)] →
    Axiom.objectAssertion (.named r) (.named (part.apply a)) (.named (part.apply b)) ∈ axs
  dat : flag = true → opts.includeDataPropertyAssertions = true → ∀ dp a v x,
    dp ∈ Materialize.namedDataProperties o decls →
    a ∈ Classification.collectNamedIndividuals o decls →
    realDatatypeMap.lexicalValue v = some x →
    Entails realDatatypeMap o [.dataAssertion dp (.named a) v] →
    ∃ l, realDatatypeMap.lexicalValue l = some x ∧
      Axiom.dataAssertion dp (.named (part.apply a)) l ∈ axs

/-- `MaterializeResult` `res` writes every requested entailment of `o`; property assertions when
    `flag` is set. -/
def MatComplete (o : Ontology) (decls : List EntityDecl) (opts : Materialize.MaterializeOptions)
    (aux : Option IRI) (flag : Bool) (res : Materialize.MaterializeResult) : Prop :=
  (CoupledMaterialize.wantSub opts = true → ∀ a b,
      a ∈ collectOutputClasses o decls aux → b ∈ collectOutputClasses o decls aux →
      Entails realDatatypeMap o [.subClassOf (.named a) (.named b)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ res.inferredAxioms)) [.subClassOf (.named a) (.named b)]) ∧
    (CoupledMaterialize.wantTypes opts = true → ∀ a c,
      a ∈ Classification.collectNamedIndividuals o decls → c ∈ collectOutputClasses o decls aux →
      Entails realDatatypeMap o [.classAssertion (.named c) (.named a)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ res.inferredAxioms)) [.classAssertion (.named c) (.named a)]) ∧
    (opts.includeSubObjectProperties = true → ∀ r s,
      r ∈ Materialize.collectNamedObjectProperties o decls →
      s ∈ Materialize.collectNamedObjectProperties o decls → r ≠ s →
      Entails realDatatypeMap o [.subObjectProperty (.named r) (.named s)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ res.inferredAxioms)) [.subObjectProperty (.named r) (.named s)]) ∧
    (opts.includeSameIndividuals = true → ∀ a b,
      a ∈ Classification.collectNamedIndividuals o decls →
      b ∈ Classification.collectNamedIndividuals o decls → a ≠ b →
      Entails realDatatypeMap o [.sameIndividuals [.named a, .named b]] →
      Entails realDatatypeMap (hierarchyFacts (o ++ res.inferredAxioms)) [.sameIndividuals [.named a, .named b]]) ∧
    (flag = true →
      (opts.includeObjectPropertyAssertions = true → ∀ r a b,
        r ∈ Materialize.collectNamedObjectProperties o decls →
        a ∈ Classification.collectNamedIndividuals o decls →
        b ∈ Classification.collectNamedIndividuals o decls →
        Entails realDatatypeMap o [.objectAssertion (.named r) (.named a) (.named b)] →
        Axiom.objectAssertion (.named r) (.named a) (.named b) ∈ o ++ res.inferredAxioms) ∧
      (opts.includeDataPropertyAssertions = true → ∀ dp a v x,
        dp ∈ Materialize.namedDataProperties o decls →
        a ∈ Classification.collectNamedIndividuals o decls →
        realDatatypeMap.lexicalValue v = some x →
        Entails realDatatypeMap o [.dataAssertion dp (.named a) v] →
        ∃ l, realDatatypeMap.lexicalValue l = some x ∧
          Axiom.dataAssertion dp (.named a) l ∈ o ++ res.inferredAxioms))

/-! ## 8. Certified Abstracted TBox Classification (`classifyWithAbstractionRuntime`) -/

/-- Iterative clash-guided summary refinement for classification only (skips realization). -/
def refineAndClassifySummary (o : Ontology) (decls : List EntityDecl)
    (namedClasses : List IRI) (numWorkers : Nat := 8)
    (auxiliaryClass? : Option IRI := none) (strategy : Strategy := {})
    (maxRounds : Nat := 6) (part0 : SummaryPartition) (enforceRatio : Bool := true) :
    Option (SummaryPartition × Ontology × ClassHierarchy) :=
  let partPre := Observability.timed "abox_abs.pre_refine_rl"
    (fun _ => preRefineRL o [] maxRounds part0)
    (fun p => [("summary_inds", .nat p.summaryInds.length)])
  go maxRounds partPre
where
  go : Nat → SummaryPartition → Option (SummaryPartition × Ontology × ClassHierarchy)
    | 0, _ => none
    | n + 1, part =>
      if enforceRatio && part.summaryInds.length * 2 > part.namedInds.length then none
      else if !checkSummaryValid part.apply o [] then none
      else
        let oS := abstractOntologyDedup part.apply o
        let declsS := abstractDeclarations part decls
        match Observability.timed "abox_abs.summary_classify"
            (fun _ => classifyOntologyFastWithModelRuntime oS declsS numWorkers none auxiliaryClass?
              (strategy := strategy) (outputClasses? := some namedClasses))
            (fun h => [("summary_inds", .nat part.summaryInds.length),
                       ("consistent", .bool (h.map (·.consistent) |>.getD false))]) with
        | none => none
        | some hierS =>
          if !hierS.consistent then
            match Observability.timed "abox_abs.refine"
                (fun _ => refineSummary o [] part)
                (fun r => [("refined", .bool (match r with | .refined _ => true | _ => false))]) with
            | .refined part' => go n part'
            | .genuineInconsistent | .exhausted => none
          else
            some (part, oS, hierS)

/-- **Abstracted Runtime Classification**: collapses large ABoxes to a verified summary
    partition, classifies both `o_S` (upper bound) and `tboxOf o` (lower bound), and
    returns an exact `ClassHierarchy` under `realDatatypeMap` (or `none` to fall back). -/
def classifyWithAbstractionRuntime (o : Ontology) (decls : List EntityDecl := [])
    (numWorkers : Nat := 8) (auxiliaryClass? : Option IRI := none)
    (strategy : Strategy := {}) (minInds : Nat := 2000) (maxRounds : Nat := 6) :
    Option ClassHierarchy := do
  let part0 := Observability.timed "abox_abs.build"
    (fun _ => buildInitialSummary o decls [])
    (fun p => [("named_inds", .nat p.namedInds.length), ("summary_inds", .nat p.summaryInds.length)])
  if part0.namedInds.length < minInds then none
  if part0.summaryInds.length * 2 > part0.namedInds.length then none
  let namedClasses := collectOutputClasses o decls auxiliaryClass?
  let (_, _, hierS) ← refineAndClassifySummary o decls namedClasses numWorkers auxiliaryClass?
    strategy maxRounds part0
  let tboxHier ← Observability.timed "abox_abs.tbox_classify"
    (fun _ => classifyOntologyFastWithModelRuntime (tboxOf o) decls numWorkers none auxiliaryClass?
      (strategy := strategy) (outputClasses? := some namedClasses))
    (fun h => [("answered", .bool h.isSome)])
  let covered := hierS.consistent && tboxHier.consistent &&
    (let lbU : Std.HashSet IRI := tboxHier.unsatisfiable.foldl (fun s c => s.insert c) {}
     let lbS := Classifiers.setOfPairs tboxHier.subsumptions
     hierS.unsatisfiable.all lbU.contains && hierS.subsumptions.all lbS.contains)
  if covered then
    some tboxHier
  else
    let idx : LocalityIndex := LocalityIndex.build o
    Observability.timed "abox_abs.classify_sandwich"
      (fun _ => classifyFromSummary o namedClasses hierS tboxHier idx numWorkers)
      (fun h => [("answered", .bool h.isSome)])

end Sabrina.OWL2.ABoxAbstraction
