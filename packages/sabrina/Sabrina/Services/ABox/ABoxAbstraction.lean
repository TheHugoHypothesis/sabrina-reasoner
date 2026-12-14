import Sabrina.Semantics.OWL2.ABoxAbstraction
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

/-! ## 1. Linear-Time Axiom Deduplication with Proven Coverage -/

private def dedupAxiomsLoop (axs : List Axiom) (acc : List Axiom)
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

private theorem dedupAxiomsLoop_mem_of_mem {axs acc : List Axiom}
    {seen : Std.HashMap String (List Axiom)}
    (hinv : ∀ k a, a ∈ seen.getD k [] → a ∈ acc)
    {x : Axiom} (hx : x ∈ acc ∨ x ∈ axs) :
    x ∈ dedupAxiomsLoop axs acc seen := by
  induction axs generalizing acc seen with
  | nil =>
    rcases hx with hacc | hnil
    · simpa [dedupAxiomsLoop] using hacc
    · cases hnil
  | cons ax rest ih =>
    simp only [dedupAxiomsLoop]
    split
    · rename_i hcont
      apply ih hinv
      rcases hx with hacc | hcons
      · exact .inl hacc
      · rcases List.mem_cons.mp hcons with rfl | hrest
        · exact .inl (hinv (renderAxiom x) x (by simpa using hcont))
        · exact .inr hrest
    · apply ih
      · intro k a ha
        by_cases hk : k = renderAxiom ax
        · subst hk
          have ha' : a ∈ ax :: seen.getD (renderAxiom ax) [] := by
            simpa [Std.HashMap.getD_insert] using ha
          rcases List.mem_cons.mp ha' with rfl | hprev
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hinv _ _ hprev)
        · have hne : (renderAxiom ax == k) = false := beq_false_of_ne (Ne.symm hk)
          have ha' : a ∈ seen.getD k [] := by
            simpa [Std.HashMap.getD_insert, hne] using ha
          exact List.mem_cons_of_mem _ (hinv k a ha')
      · rcases hx with hacc | hcons
        · exact .inl (List.mem_cons_of_mem _ hacc)
        · rcases List.mem_cons.mp hcons with rfl | hrest
          · exact .inl (List.mem_cons_self ..)
          · exact .inr hrest

private theorem dedupAxiomsLoop_sub {axs acc : List Axiom}
    {seen : Std.HashMap String (List Axiom)} {x : Axiom}
    (hx : x ∈ dedupAxiomsLoop axs acc seen) :
    x ∈ acc ∨ x ∈ axs := by
  induction axs generalizing acc seen with
  | nil =>
    simp only [dedupAxiomsLoop, List.mem_reverse] at hx
    exact .inl hx
  | cons ax rest ih =>
    simp only [dedupAxiomsLoop] at hx
    split at hx
    · rcases ih hx with hacc | hrest
      · exact .inl hacc
      · exact .inr (List.mem_cons_of_mem _ hrest)
    · rcases ih hx with hacc | hrest
      · rcases List.mem_cons.mp hacc with rfl | hprev
        · exact .inr (List.mem_cons_self ..)
        · exact .inl hprev
      · exact .inr (List.mem_cons_of_mem _ hrest)

theorem mem_dedupAxiomsByKey {axs : List Axiom} {ax : Axiom} (h : ax ∈ axs) :
    ax ∈ dedupAxiomsByKey axs :=
  dedupAxiomsLoop_mem_of_mem (fun k a ha => by simp at ha) (.inr h)

theorem mem_of_mem_dedupAxiomsByKey {axs : List Axiom} {ax : Axiom}
    (h : ax ∈ dedupAxiomsByKey axs) : ax ∈ axs := by
  rcases dedupAxiomsLoop_sub h with hnil | hmem
  · cases hnil
  · exact hmem

/-- Deduplicated abstracted ontology `o_S`. -/
def abstractOntologyDedup (f : IRI → IRI) (o : Ontology) : Ontology :=
  dedupAxiomsByKey (abstractOntology f o)

theorem mem_abstractOntologyDedup {f : IRI → IRI} {o : Ontology} {ax : Axiom} (h : ax ∈ o) :
    abstractAxiom f ax ∈ abstractOntologyDedup f o :=
  mem_dedupAxiomsByKey (List.mem_map_of_mem h)

theorem abstractOntologyDedup_realFree {f : IRI → IRI} {o : Ontology} (ho : o.realFree = true) :
    (abstractOntologyDedup f o).realFree = true := by
  simp only [Ontology.realFree, List.all_eq_true] at ho ⊢
  intro ax hax
  have hmem := mem_of_mem_dedupAxiomsByKey hax
  obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hmem
  rw [abstractAxiom_realFree]
  exact ho orig horig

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
  let sorted := xs.toArray.qsort (· < ·) |>.toList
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
  let sorted := merged.toArray.qsort (fun a b =>
    (part.membersOf.getD a []).length > (part.membersOf.getD b []).length)
  let mut topK : Std.HashSet IRI := {}
  for i in [:Nat.min 8 sorted.size] do
    topK := topK.insert sorted[i]!
  return .refined (applySplits o part topK)

end Sabrina.OWL2.ABoxAbstraction
