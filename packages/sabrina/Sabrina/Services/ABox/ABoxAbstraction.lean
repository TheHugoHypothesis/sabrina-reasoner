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
  let sorted := merged.toArray.qsort (fun a b =>
    (part.membersOf.getD a []).length > (part.membersOf.getD b []).length)
  let mut topK : Std.HashSet IRI := {}
  for i in [:Nat.min 8 sorted.size] do
    topK := topK.insert sorted[i]!
  return .refined (applySplits o part topK)

/-! ## 4. Classification Sandwich (`tboxOf o ⊆ o` and `o → o_S`) -/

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

theorem tboxOf_sub (o : Ontology) {ax : Axiom} (h : ax ∈ tboxOf o) : ax ∈ o :=
  (List.mem_filter.mp h).1

theorem tboxOf_realFree {o : Ontology} (ho : o.realFree = true) : (tboxOf o).realFree = true := by
  simp only [Ontology.realFree, List.all_eq_true] at ho ⊢
  intro ax hax
  exact ho ax (tboxOf_sub o hax)

/-- Decide `o ⊨ SubClassOf(a, b)` on the ⊥-module of `o` using `fastConsistencyCheck`. -/
private def checkSubOnMod (o : Ontology) (idx : LocalityIndex) (a b : IRI) : Option Bool :=
  let mod := (extractBotModuleWithIndex idx o (axiomSig (.subClassOf (.named a) (.named b)))).1
  decidesSubsumption fastConsistencyCheck mod a b

private theorem checkSubOnMod_iff {o : Ontology} {idx : LocalityIndex} {a b : IRI} {e : Bool}
    (h : checkSubOnMod o idx a b = some e) :
    e = true ↔ Entails realDatatypeMap o [.subClassOf (.named a) (.named b)] := by
  unfold checkSubOnMod at h
  rw [decidesSubsumption_iff_on (dm := realDatatypeMap) (fun hs => fastConsistencyCheck_exact hs) h]
  exact ((extractBotModuleWithIndex_valid idx o _).entails_iff (d := realDatatypeMap)
    (fun q hq => by rw [List.mem_singleton.mp hq]; exact Sig.Subset.refl _)).symm

private def filterMByCheck {α : Type} (numWorkers : Nat) (f : α → Option Bool) (xs : List α) :
    Option (List α) :=
  let res := if numWorkers ≤ 1 then xs.mapM (fun x => (f x).map (fun b => (x, b)))
    else (mapIndependent numWorkers (fun x => (f x).map (fun b => (x, b))) xs).mapM id
  res.map fun pairs => pairs.filterMap fun (x, b) => if b then some x else none

private theorem mem_filterMByCheck_iff {α : Type} {w : Nat} {f : α → Option Bool}
    {xs ys : List α} (h : filterMByCheck w f xs = some ys) {x : α} :
    x ∈ ys ↔ x ∈ xs ∧ f x = some true := by
  unfold filterMByCheck at h
  obtain ⟨pairs, hpairs, rfl⟩ := Option.map_eq_some_iff.mp h
  have hspec : ∀ p ∈ pairs, ∃ a ∈ xs, (f a).map (fun b => (a, b)) = some p := by
    intro p hp
    split at hpairs
    · exact (mapM_some_spec _ _ hpairs).1 p hp
    · rw [mapIndependent_eq] at hpairs
      obtain ⟨y, hy, hyp⟩ := (mapM_some_spec _ _ hpairs).1 p hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact ⟨a, ha, hyp⟩
  have hcomp : ∀ a ∈ xs, ∃ p ∈ pairs, (f a).map (fun b => (a, b)) = some p := by
    intro a ha
    split at hpairs
    · exact (mapM_some_spec _ _ hpairs).2 a ha
    · rw [mapIndependent_eq] at hpairs
      exact (mapM_some_spec _ _ hpairs).2 _ (List.mem_map_of_mem ha)
  constructor
  · intro hx
    obtain ⟨⟨a, b⟩, hmem, hkeep⟩ := List.mem_filterMap.mp hx
    cases b with
    | false => simp at hkeep
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at hkeep
      subst hkeep
      obtain ⟨a', ha', hmap⟩ := hspec (a, true) hmem
      obtain ⟨b', hb', heq⟩ := Option.map_eq_some_iff.mp hmap
      cases heq
      exact ⟨ha', hb'⟩
  · rintro ⟨hx, hfx⟩
    obtain ⟨p, hp, hmap⟩ := hcomp x hx
    rw [hfx] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    subst hmap
    exact List.mem_filterMap.mpr ⟨(x, true), hp, by simp⟩

private theorem filterMByCheck_isSome {α : Type} {w : Nat} {f : α → Option Bool}
    {xs ys : List α} (h : filterMByCheck w f xs = some ys) {x : α} (hx : x ∈ xs) :
    ∃ b, f x = some b := by
  unfold filterMByCheck at h
  obtain ⟨pairs, hpairs, _⟩ := Option.map_eq_some_iff.mp h
  have hcomp : ∃ p ∈ pairs, (f x).map (fun b => (x, b)) = some p := by
    split at hpairs
    · exact (mapM_some_spec _ _ hpairs).2 x hx
    · rw [mapIndependent_eq] at hpairs
      exact (mapM_some_spec _ _ hpairs).2 _ (List.mem_map_of_mem hx)
  obtain ⟨_, _, hmap⟩ := hcomp
  obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp hmap
  exact ⟨b, hb⟩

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
          let subSet := Classifiers.setOfPairs exactSubs
          let equivs := computeEquivClassesFast namedClasses subSet
          let direct := computeDirectParentsFast namedClasses subSet
          some {
            consistent := true
            classes := namedClasses
            unsatisfiable := exactUnsat
            subsumptions := exactSubs
            equivalences := equivs
            directParents := direct
          }

private theorem mem_of_foldl_hashSet {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {x : α} (l : List α) (s : Std.HashSet α)
    (h : (l.foldl (fun (s : Std.HashSet α) a => s.insert a) s).contains x = true) :
    s.contains x = true ∨ x ∈ l := by
  induction l generalizing s with
  | nil => exact .inl h
  | cons y rest ih =>
    rcases ih _ h with h1 | h2
    · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with rfl | hprev
      · exact .inr (List.mem_cons_self ..)
      · exact .inl hprev
    · exact .inr (List.mem_cons_of_mem _ h2)

/-- Fast-path correctness: when `hierS` is consistent and every unsatisfiable class and
    subsumption of the summary ontology `oS` is already entailed by `tboxOf o`, then
    `tboxHier` is already the exact `ClassHierarchy` of `o`. -/
theorem hierarchyCorrect_of_covered {f : IRI → IRI} {o oS : Ontology} {namedClasses : List IRI}
    {hierS tboxHier : ClassHierarchy}
    (hv : SummaryValid f o)
    (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ oS)
    (hS : HierarchyCorrect realDatatypeMap oS namedClasses hierS)
    (hT : HierarchyCorrect realDatatypeMap (tboxOf o) namedClasses tboxHier)
    (hconS : hierS.consistent = true)
    (hconT : tboxHier.consistent = true)
    (hU : hierS.unsatisfiable.all
      (tboxHier.unsatisfiable.foldl (fun (s : Std.HashSet IRI) c => s.insert c) {}).contains = true)
    (hSub : hierS.subsumptions.all
      (Classifiers.setOfPairs tboxHier.subsumptions).contains = true) :
    HierarchyCorrect realDatatypeMap o namedClasses tboxHier := by
  obtain ⟨hsatS, hunsatS, hsubS⟩ := hS.2 hconS
  obtain ⟨_, hunsatT, hsubT⟩ := hT.2 hconT
  have hsatO : Satisfiable realDatatypeMap o := satisfiable_of_abstract hv hcov hsatS
  refine ⟨fun hf => by rw [hconT] at hf; exact Bool.noConfusion hf, fun _ => ⟨hsatO, ?_, ?_⟩⟩
  · intro c
    constructor
    · intro hc
      have ⟨hcNC, hentT⟩ := (hunsatT c).mp hc
      exact ⟨hcNC, Materialize.entails_mono (fun _ hax => tboxOf_sub o hax) hentT⟩
    · rintro ⟨hcNC, hent⟩
      have hcS : c ∈ hierS.unsatisfiable :=
        (hunsatS c).mpr ⟨hcNC, entails_subClassOf_abstract hv hcov hent⟩
      have hct := List.all_eq_true.mp hU c hcS
      rcases mem_of_foldl_hashSet tboxHier.unsatisfiable {} hct with hempty | hmem
      · simp at hempty
      · exact hmem
  · intro a b
    constructor
    · intro hab
      have ⟨haNC, hbNC, hentT⟩ := (hsubT a b).mp hab
      exact ⟨haNC, hbNC, Materialize.entails_mono (fun _ hax => tboxOf_sub o hax) hentT⟩
    · rintro ⟨haNC, hbNC, hent⟩
      have habS : (a, b) ∈ hierS.subsumptions :=
        (hsubS a b).mpr ⟨haNC, hbNC, entails_subClassOf_abstract hv hcov hent⟩
      have hct := List.all_eq_true.mp hSub (a, b) habS
      unfold Classifiers.setOfPairs at hct
      rcases mem_of_foldl_hashSet tboxHier.subsumptions {} hct with hempty | hmem
      · simp at hempty
      · exact hmem

/-- Soundness and completeness of the classification sandwich under `realDatatypeMap`. -/
theorem classifyFromSummary_correct {f : IRI → IRI} {o oS : Ontology} {namedClasses : List IRI}
    {hierS tboxHier exactHier : ClassHierarchy} {idx : LocalityIndex} {w : Nat}
    (hv : SummaryValid f o)
    (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ oS)
    (hS : HierarchyCorrect realDatatypeMap oS namedClasses hierS)
    (hT : HierarchyCorrect realDatatypeMap (tboxOf o) namedClasses tboxHier)
    (h : classifyFromSummary o namedClasses hierS tboxHier idx w = some exactHier) :
    HierarchyCorrect realDatatypeMap o namedClasses exactHier := by
  unfold classifyFromSummary at h
  cases hconS : hierS.consistent with
  | false => simp [hconS] at h
  | true =>
    simp only [hconS, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hsatS, hunsatS, hsubS⟩ := hS.2 hconS
    have hsatO : Satisfiable realDatatypeMap o := satisfiable_of_abstract hv hcov hsatS
    have hsatT : Satisfiable realDatatypeMap (tboxOf o) := by
      obtain ⟨i, assign, hmod⟩ := hsatO
      exact ⟨i, assign, fun ax hax => hmod ax (tboxOf_sub o hax)⟩
    have hconT : tboxHier.consistent = true := by
      cases hc : tboxHier.consistent with
      | true => rfl
      | false => exact False.elim (hT.1 hc hsatT)
    simp only [hconT, Bool.true_and, ↓reduceIte] at h
    split at h
    · rename_i hcovAll
      cases h
      simp only [Bool.and_eq_true] at hcovAll
      exact hierarchyCorrect_of_covered hv hcov hS hT hconS hconT hcovAll.1 hcovAll.2
    · split at h
      · cases h
      · rename_i exactUnsat hu
        split at h
        · cases h
        · rename_i exactSubs hs
          cases h
          obtain ⟨_, hunsatT, hsubT⟩ := hT.2 hconT
          have hlbUnsat : ∀ c, (tboxHier.unsatisfiable.foldl (fun (s : Std.HashSet IRI) c => s.insert c) {}).contains c = true →
              Entails realDatatypeMap o [.subClassOf (.named c) (.named nothing)] := by
            intro c hc
            rcases mem_of_foldl_hashSet tboxHier.unsatisfiable {} hc with hempty | hmem
            · simp at hempty
            · exact Materialize.entails_mono (fun _ hax => tboxOf_sub o hax) ((hunsatT c).mp hmem).2
          have hlbSub : ∀ a b, (Classifiers.setOfPairs tboxHier.subsumptions).contains (a, b) = true →
              Entails realDatatypeMap o [.subClassOf (.named a) (.named b)] := by
            intro a b hab
            unfold Classifiers.setOfPairs at hab
            rcases mem_of_foldl_hashSet tboxHier.subsumptions {} hab with hempty | hmem
            · simp at hempty
            · exact Materialize.entails_mono (fun _ hax => tboxOf_sub o hax) ((hsubT a b).mp hmem).2.2
          refine ⟨fun hf => Bool.noConfusion hf, fun _ => ⟨hsatO, ?_, ?_⟩⟩
          · intro c
            rw [mem_filterMByCheck_iff hu]
            constructor
            · rintro ⟨hcS, hchk⟩
              have hcNC := ((hunsatS c).mp hcS).1
              refine ⟨hcNC, ?_⟩
              split at hchk
              · rename_i hlb; exact hlbUnsat c hlb
              · exact (checkSubOnMod_iff hchk).mp rfl
            · rintro ⟨hcNC, hent⟩
              have hcS : c ∈ hierS.unsatisfiable :=
                (hunsatS c).mpr ⟨hcNC, entails_subClassOf_abstract hv hcov hent⟩
              refine ⟨hcS, ?_⟩
              split
              · rfl
              · rename_i hnotlb
                obtain ⟨b, hb⟩ := filterMByCheck_isSome hu hcS
                simp only [hnotlb, Bool.false_eq_true, ↓reduceIte] at hb
                have hbt : b = true := (checkSubOnMod_iff hb).mpr hent
                rw [hb, hbt]
          · intro a b
            rw [mem_filterMByCheck_iff hs]
            constructor
            · rintro ⟨habS, hchk⟩
              have hNC := ((hsubS a b).mp habS)
              refine ⟨hNC.1, hNC.2.1, ?_⟩
              split at hchk
              · rename_i hlb; exact hlbSub a b hlb
              · exact (checkSubOnMod_iff hchk).mp rfl
            · rintro ⟨haNC, hbNC, hent⟩
              have habS : (a, b) ∈ hierS.subsumptions :=
                (hsubS a b).mpr ⟨haNC, hbNC, entails_subClassOf_abstract hv hcov hent⟩
              refine ⟨habS, ?_⟩
              split
              · rfl
              · rename_i hnotlb
                obtain ⟨e, he⟩ := filterMByCheck_isSome hs habS
                simp only [hnotlb, Bool.false_eq_true, ↓reduceIte] at he
                have het : e = true := (checkSubOnMod_iff he).mpr hent
                rw [he, het]

/-! ## 5. Realization Sandwich (`L(a) ⊆ trueTypes(o, a) ⊆ U(a) = real_S(f(a))`) -/

/-- Check one residual `(c, a)` on `o`: fast 2-hop ego-neighborhood proof first,
    then ⊥-module `fastConsistencyCheck`. -/
private def checkInstResidual (o : Ontology) (idx : LocalityIndex) (egoIdx? : Option ABoxEgoIndex)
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

private theorem checkInstResidual_iff {o : Ontology} {idx : LocalityIndex}
    {egoIdx? : Option ABoxEgoIndex} (he : EgoOK o egoIdx?) {c a : IRI} {e : Bool}
    (h : checkInstResidual o idx egoIdx? c a = some e) :
    e = true ↔ Entails realDatatypeMap o [.classAssertion (.named c) (.named a)] := by
  have hmod : ∀ {e'}, decidesInstance fastConsistencyCheck
      (extractBotModuleWithIndex idx o (axiomSig (.classAssertion (.named c) (.named a)))).1 c a = some e' →
      (e' = true ↔ Entails realDatatypeMap o [.classAssertion (.named c) (.named a)]) := by
    intro e' hm
    rw [decidesInstance_iff_on (dm := realDatatypeMap) (fun hs => fastConsistencyCheck_exact hs) hm]
    exact ((extractBotModuleWithIndex_valid idx o _).entails_iff (d := realDatatypeMap)
      (fun q hq => by rw [List.mem_singleton.mp hq]; exact Sig.Subset.refl _)).symm
  unfold checkInstResidual at h
  cases egoIdx? with
  | none => exact hmod h
  | some eidx =>
    dsimp only at h
    split at h
    · rename_i hego
      simp only [beq_iff_eq] at hego
      cases h
      simp only [true_iff]
      have hsub : ∀ ax ∈ (extractBotModuleFast (eidx.egoOntology [a])
          (axiomSig (.classAssertion (.named c) (.named a)))).1, ax ∈ o :=
        fun ax hax => egoOntology_sub he [a] ax ((extractBotModuleFast_valid _ _).subset ax hax)
      exact Materialize.entails_mono hsub
        ((decidesInstance_iff_on (dm := realDatatypeMap) (fun hs => fastConsistencyCheck_exact hs) hego).mp rfl)
    · exact hmod h

/-- Process residual candidate types `cands` for individual `a`, closing under `superMap`
    whenever a residual is confirmed entailed. -/
private def checkResidualsLoop (o : Ontology) (idx : LocalityIndex) (egoIdx? : Option ABoxEgoIndex)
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

private theorem checkResidualsLoop_mono {o : Ontology} {idx : LocalityIndex}
    {egoIdx? : Option ABoxEgoIndex} {superMap : Std.HashMap IRI (List IRI)} {a : IRI}
    {cands : List IRI} {known res : Std.HashSet IRI}
    (h : checkResidualsLoop o idx egoIdx? superMap a cands known = some res)
    {c : IRI} (hc : known.contains c = true) : res.contains c = true := by
  induction cands generalizing known with
  | nil =>
    simp only [checkResidualsLoop, Option.some.injEq] at h
    subst h; exact hc
  | cons x rest ih =>
    simp only [checkResidualsLoop] at h
    split at h
    · exact ih h hc
    · cases hchk : checkInstResidual o idx egoIdx? x a with
      | none => simp [hchk] at h
      | some b =>
        cases b with
        | false => simp [hchk] at h; exact ih h hc
        | true =>
          simp only [hchk] at h
          apply ih h
          have hfold : ∀ (l : List IRI) (s : Std.HashSet IRI),
              s.contains c = true → (l.foldl (fun s u => s.insert u) s).contains c = true := by
            intro l
            induction l with
            | nil => intro s hs; exact hs
            | cons u us ihu =>
              intro s hs
              exact ihu _ (by simp [Std.HashSet.contains_insert, hs])
          exact hfold _ _ (by simp [Std.HashSet.contains_insert, hc])

private theorem checkResidualsLoop_sound {o : Ontology} {idx : LocalityIndex}
    {egoIdx? : Option ABoxEgoIndex} {superMap : Std.HashMap IRI (List IRI)} {a : IRI}
    (he : EgoOK o egoIdx?)
    (hsup : ∀ c s, s ∈ superMap.getD c [] → Entails realDatatypeMap o [.subClassOf (.named c) (.named s)])
    {cands : List IRI} {known res : Std.HashSet IRI}
    (hknown : ∀ c, known.contains c = true →
      Entails realDatatypeMap o [.classAssertion (.named c) (.named a)])
    (h : checkResidualsLoop o idx egoIdx? superMap a cands known = some res) :
    ∀ c, res.contains c = true →
      Entails realDatatypeMap o [.classAssertion (.named c) (.named a)] := by
  induction cands generalizing known with
  | nil =>
    simp only [checkResidualsLoop, Option.some.injEq] at h
    subst h; exact hknown
  | cons x rest ih =>
    simp only [checkResidualsLoop] at h
    split at h
    · exact ih hknown h
    · cases hchk : checkInstResidual o idx egoIdx? x a with
      | none => simp [hchk] at h
      | some b =>
        cases b with
        | false => simp [hchk] at h; exact ih hknown h
        | true =>
          simp only [hchk] at h
          have hx : Entails realDatatypeMap o [.classAssertion (.named x) (.named a)] :=
            (checkInstResidual_iff he hchk).mp rfl
          apply ih _ h
          intro c hc
          have hfold : ∀ (l : List IRI) (s : Std.HashSet IRI),
              (∀ u ∈ l, Entails realDatatypeMap o [.classAssertion (.named u) (.named a)]) →
              (∀ u, s.contains u = true → Entails realDatatypeMap o [.classAssertion (.named u) (.named a)]) →
              (l.foldl (fun s u => s.insert u) s).contains c = true →
              Entails realDatatypeMap o [.classAssertion (.named c) (.named a)] := by
            intro l
            induction l with
            | nil => intro s _ hs hmem; exact hs c hmem
            | cons u us ihu =>
              intro s hl hs hmem
              apply ihu _ (fun v hv => hl v (List.mem_cons_of_mem _ hv)) _ hmem
              intro v hv
              simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hv
              rcases hv with rfl | hprev
              · exact hl u (List.mem_cons_self ..)
              · exact hs v hprev
          refine hfold (superMap.getD x []) (known.insert x) ?_ ?_ hc
          · intro u hu
            have hsub := hsup x u hu
            intro i ⟨assign, hmod⟩
            obtain ⟨_, hxi⟩ := hx i ⟨assign, hmod⟩
            obtain ⟨_, hsubi⟩ := hsub i ⟨assign, hmod⟩
            refine ⟨assign, fun q hq => ?_⟩
            rw [List.mem_singleton.mp hq]
            have h1 := hxi _ (List.mem_singleton_self _)
            have h2 := hsubi _ (List.mem_singleton_self _)
            exact h2 _ h1
          · intro u hu
            simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hu
            rcases hu with rfl | hprev
            · exact hx
            · exact hknown u hprev

private theorem checkResidualsLoop_complete {o : Ontology} {idx : LocalityIndex}
    {egoIdx? : Option ABoxEgoIndex} {superMap : Std.HashMap IRI (List IRI)} {a : IRI}
    (he : EgoOK o egoIdx?)
    {cands : List IRI} {known res : Std.HashSet IRI}
    (h : checkResidualsLoop o idx egoIdx? superMap a cands known = some res)
    {c : IRI} (hc : c ∈ cands)
    (hent : Entails realDatatypeMap o [.classAssertion (.named c) (.named a)]) :
    res.contains c = true := by
  induction cands generalizing known with
  | nil => cases hc
  | cons x rest ih =>
    simp only [checkResidualsLoop] at h
    rcases List.mem_cons.mp hc with rfl | hrest
    · split at h
      · rename_i hkn; exact checkResidualsLoop_mono h hkn
      · cases hchk : checkInstResidual o idx egoIdx? c a with
        | none => simp [hchk] at h
        | some b =>
          have hbt : b = true := (checkInstResidual_iff he hchk).mpr hent
          subst hbt
          simp only [hchk] at h
          have hmem : ((superMap.getD c []).foldl (fun s u => s.insert u) (known.insert c)).contains c = true := by
            have hfold : ∀ (l : List IRI) (s : Std.HashSet IRI),
                s.contains c = true → (l.foldl (fun s u => s.insert u) s).contains c = true := by
              intro l
              induction l with
              | nil => intro s hs; exact hs
              | cons u us ihu =>
                intro s hs
                exact ihu _ (by simp [Std.HashSet.contains_insert, hs])
            exact hfold _ _ (by simp [Std.HashSet.contains_insert])
          exact checkResidualsLoop_mono h hmem
    · split at h
      · exact ih h hrest
      · cases hchk : checkInstResidual o idx egoIdx? x a with
        | none => simp [hchk] at h
        | some b =>
          cases b with
          | false => simp [hchk] at h; exact ih h hrest
          | true => simp [hchk] at h; exact ih h hrest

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

/-- End-to-end soundness and completeness of `realizeFromSummary` under `realDatatypeMap`. -/
theorem realizeFromSummary_correct {o oS : Ontology} {decls declsS : List EntityDecl}
    {part : SummaryPartition} {exactHier : ClassHierarchy} {realS res : RealizationResult}
    {realSClasses : Std.HashSet IRI} {w : Nat} {aux : Option IRI}
    {idx? : Option LocalityIndex} {egoIdx? : Option ABoxEgoIndex}
    (hA : RealAgree o)
    (heIn : Classifiers.EgoOK o egoIdx?)
    (hv : SummaryValid part.apply o)
    (hcov : ∀ ax ∈ o, abstractAxiom part.apply ax ∈ oS)
    (hH : HierarchyCorrect realDatatypeMap o (collectOutputClasses o decls aux) exactHier)
    (hRS : realS.consistent = true →
      ∀ e ∈ realS.entries,
        (∀ c, c ∈ e.allTypes ↔ c ∈ collectOutputClasses oS declsS aux ∧
          Entails realDatatypeMap oS [.classAssertion (.named c) (.named e.individual)]))
    (hRSC : ∀ c, realSClasses.contains c = true → c ∈ collectOutputClasses oS declsS aux)
    (h : realizeFromSummary o decls part exactHier realS realSClasses w aux idx? egoIdx? = some res) :
    res.consistent = true ∧
    Satisfiable realDatatypeMap o ∧
    ∀ e ∈ res.entries,
      e.individual ∈ Classification.collectNamedIndividuals o decls ∧
      (∀ c, c ∈ e.allTypes ↔ c ∈ collectOutputClasses o decls aux ∧
        Entails realDatatypeMap o [.classAssertion (.named c) (.named e.individual)]) ∧
      (∀ c ∈ e.directTypes, c ∈ e.allTypes) := by
  unfold realizeFromSummary at h
  simp only [Observability.timed_eq] at h
  cases hconH : exactHier.consistent with
  | false => simp [hconH] at h
  | true =>
    cases hconRS : realS.consistent with
    | false => simp [hconH, hconRS] at h
    | true =>
      simp only [hconH, hconRS, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      let NC := collectOutputClasses o decls aux
      let inds := Classification.collectNamedIndividuals o decls
      let idx := idx?.getD (LocalityIndex.build o)
      let ego := match egoIdx? with
        | some e => some e
        | none => if inds.length ≥ 32 then some (ABoxEgoIndex.build o) else none
      have he : Classifiers.EgoOK o ego := by
        dsimp only [ego]
        cases egoIdx? with
        | some e => exact heIn
        | none =>
          by_cases hlen : inds.length ≥ 32
          · simp only [hlen, ↓reduceIte]; exact Classifiers.egoSound_build o
          · simp only [hlen, ↓reduceIte]; trivial
      have hsatO : Satisfiable realDatatypeMap o := (hH.2 hconH).1
      have hsupReal : ∀ c s, s ∈ (hierSuperMap exactHier).getD c [] →
          Entails realDatatypeMap o [.subClassOf (.named c) (.named s)] := by
        intro c s hs
        exact ((hH.2 hconH).2.2 c s).mp (mem_hierSuperMap hs) |>.2.2
      have hsupDT : SupersSound o (hierSuperMap exactHier) := by
        intro c s hs
        exact (hA.sub c s).mpr (hsupReal c s hs)
      have hpO : ∀ p, (normalizeWithDefs o).map Prod.snd = some p →
          ∃ defs, normalizeWithDefs o = some (defs, p) := by
        intro p hp
        obtain ⟨⟨defs, q⟩, hq, heq⟩ := Option.map_eq_some_iff.mp hp
        cases heq; exact ⟨defs, hq⟩
      have hentLB : TypesSound o (realizeEntailedTypes o ((normalizeWithDefs o).map Prod.snd)
          (hierSuperMap exactHier) inds) :=
        realizeEntailedTypes_sound hpO hsupDT inds
      -- Extract `entries`
      generalize hfn : (fun a : IRI =>
        let lbSet := (realizeEntailedTypes o ((normalizeWithDefs o).map Prod.snd) (hierSuperMap exactHier) inds).getD a {}
        let hasRep := (summaryUpperTypeMap realS).contains (part.apply a)
        let ubSet := (summaryUpperTypeMap realS).getD (part.apply a) {}
        let residuals := NC.filter fun c =>
          c != thing && !lbSet.contains c && (!hasRep || ubSet.contains c || !realSClasses.contains c)
        (checkResidualsLoop o idx ego (hierSuperMap exactHier) a residuals lbSet).map fun known =>
          let allTypes := NC.filter fun c => c == thing || known.contains c
          let directTypes := computeDirectTypesFast allTypes (Classifiers.setOfPairs exactHier.subsumptions)
          ({ individual := a, allTypes, directTypes } : IndividualTypes)) = realizeOne at h
      obtain ⟨entries, hentries, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨rfl, hsatO, fun e heMem => ?_⟩
      have hrow : ∃ a ∈ inds, realizeOne a = some e := by
        split at hentries
        · exact (mapM_some_spec _ _ hentries).1 e heMem
        · rw [mapIndependent_eq] at hentries
          obtain ⟨x, hx, hxe⟩ := (mapM_some_spec _ _ hentries).1 e heMem
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          exact ⟨a, ha, hxe⟩
      obtain ⟨a, haInd, hrealA⟩ := hrow
      rw [← hfn] at hrealA
      dsimp only at hrealA
      obtain ⟨known, hloop, heqE⟩ := Option.map_eq_some_iff.mp hrealA
      subst heqE
      refine ⟨haInd, ?_, ?_⟩
      · intro c
        simp only [List.mem_filter, Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨hcNC, rfl | hkn⟩
          · exact ⟨hcNC, fun i ⟨assign, _⟩ => ⟨assign, fun q hq => by
              rw [List.mem_singleton.mp hq]; exact i.thingExt _⟩⟩
          · refine ⟨hcNC, checkResidualsLoop_sound he hsupReal (fun u hu => ?_) hloop c hkn⟩
            exact (hA.inst u a).mp (hentLB a u hu)
        · rintro ⟨hcNC, hent⟩
          refine ⟨hcNC, ?_⟩
          by_cases hct : c = thing
          · exact .inl hct
          · right
            by_cases hlb : ((realizeEntailedTypes o ((normalizeWithDefs o).map Prod.snd)
                (hierSuperMap exactHier) inds).getD a {}).contains c = true
            · exact checkResidualsLoop_mono hloop hlb
            · apply checkResidualsLoop_complete he hloop _ hent
              simp only [List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
                Bool.not_eq_true']
              refine ⟨hcNC, ⟨hct, Bool.eq_false_iff.mpr hlb⟩, ?_⟩
              by_cases hhas : (summaryUpperTypeMap realS).contains (part.apply a) = true
              · by_cases hrsc : realSClasses.contains c = true
                · left; right
                  have hcNCS : c ∈ collectOutputClasses oS declsS aux := hRSC c hrsc
                  have hentS : Entails realDatatypeMap oS [.classAssertion (.named c) (.named (part.apply a))] :=
                    entails_classAssertion_abstract hv hcov hent
                  have hexEntry : ∃ eS ∈ realS.entries, eS.individual = part.apply a := by
                    have haux : ∀ (es : List IndividualTypes) (m : Std.HashMap IRI (Std.HashSet IRI)),
                        (es.foldl (fun m e' => m.insert e'.individual
                          (e'.allTypes.foldl (fun s x => s.insert x) {})) m).contains (part.apply a) = true →
                        m.contains (part.apply a) = true ∨ ∃ e' ∈ es, e'.individual = part.apply a := by
                      intro es
                      induction es with
                      | nil => intro m hm; exact .inl hm
                      | cons hd tl ihtl =>
                        intro m hm
                        rcases ihtl _ hm with h1 | h2
                        · simp only [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq] at h1
                          rcases h1 with heq | hprev
                          · exact .inr ⟨hd, List.mem_cons_self .., heq⟩
                          · exact .inl hprev
                        · obtain ⟨e', he', heind⟩ := h2
                          exact .inr ⟨e', List.mem_cons_of_mem _ he', heind⟩
                    rcases haux realS.entries {} hhas with hempty | hex
                    · simp at hempty
                    · exact hex
                  obtain ⟨eS, heSMem, heSInd⟩ := hexEntry
                  have hfoldMap : ∀ (es : List IndividualTypes) (m : Std.HashMap IRI (Std.HashSet IRI)),
                      (∀ e' ∈ es, e'.individual = part.apply a → c ∈ e'.allTypes) →
                      ((m.getD (part.apply a) {}).contains c = true ∨
                        ∃ e' ∈ es, e'.individual = part.apply a) →
                      ((es.foldl (fun m e' => m.insert e'.individual
                        (e'.allTypes.foldl (fun s x => s.insert x) {})) m).getD (part.apply a) {}).contains c = true := by
                    intro es
                    induction es with
                    | nil =>
                      intro m _ hdisj
                      rcases hdisj with hm | ⟨_, hnil, _⟩
                      · exact hm
                      · cases hnil
                    | cons hd tl ihtl =>
                      intro m hall hdisj
                      apply ihtl _ (fun e' he' => hall e' (List.mem_cons_of_mem _ he'))
                      by_cases hhd : hd.individual = part.apply a
                      · left
                        dsimp only
                        rw [hhd, Std.HashMap.getD_insert_self]
                        have hcin : c ∈ hd.allTypes := hall hd (List.mem_cons_self ..) hhd
                        have hset : ∀ (l : List IRI) (s : Std.HashSet IRI),
                            (s.contains c = true ∨ c ∈ l) →
                            (l.foldl (fun s x => s.insert x) s).contains c = true := by
                          intro l
                          induction l with
                          | nil => intro s hs; rcases hs with h1 | h2; exact h1; cases h2
                          | cons y ys ihy =>
                            intro s hs
                            apply ihy
                            rcases hs with h1 | h2
                            · exact .inl (by simp [Std.HashSet.contains_insert, h1])
                            · rcases List.mem_cons.mp h2 with rfl | hys
                              · exact .inl (by simp [Std.HashSet.contains_insert])
                              · exact .inr hys
                        exact hset hd.allTypes {} (.inr hcin)
                      · rcases hdisj with hm | ⟨e', he', heind⟩
                        · left
                          have hne : (hd.individual == part.apply a) = false := beq_false_of_ne hhd
                          simpa [Std.HashMap.getD_insert, hne] using hm
                        · rcases List.mem_cons.mp he' with rfl | htl
                          · exact absurd heind hhd
                          · exact .inr ⟨e', htl, heind⟩
                  exact hfoldMap realS.entries {} (fun e' he' heind => by
                    rw [hRS hconRS e' he', heind]; exact ⟨hcNCS, hentS⟩) (.inr ⟨eS, heSMem, heSInd⟩)
                · right
                  exact Bool.eq_false_iff.mpr hrsc
              · left; left
                exact Bool.eq_false_iff.mpr hhas
      · intro c hc
        exact (List.mem_filter.mp hc).1

/-! ## 6. Materialization Sandwich (`materializeWithAbstractionRuntime`) -/

/-- Check whether `o` contains any equality-generating axiom (`SameIndividual`, functional or
    inverse-functional object property, `HasKey`, `maxCardinality`/`exactCardinality`, or `oneOf`). -/
private def hasEqualityGeneratingAxiom (o : Ontology) : Bool :=
  o.any fun ax =>
    match ax with
    | .sameIndividuals _ | .functionalObjectProperty _ | .inverseFunctionalObjectProperty _
    | .hasKey .. => true
    | _ => !(axiomPinnedInds ax).isEmpty

private def hasTBoxNominal (o : Ontology) : Bool :=
  o.any fun ax => !(axiomPinnedInds ax).isEmpty

private def buildUndirectedAdj (o : Ontology) : Std.HashMap IRI (List IRI) := Id.run do
  let mut adj : Std.HashMap IRI (List IRI) := {}
  for ax in o do
    match ax with
    | .objectAssertion _ (.named a) (.named b) =>
      adj := adj.insert a (b :: adj.getD a [])
      adj := adj.insert b (a :: adj.getD b [])
    | _ => pure ()
  return adj

private def expandObjCands (o : Ontology) (part : SummaryPartition)
    (propSet indSet : Std.HashSet IRI) (toldEdges : Std.HashSet (IRI × IRI × IRI))
    (assertedByKey : Std.HashMap String (List Axiom))
    (summaryAxs : List Axiom) : Array Axiom × Bool := Id.run do
  let nom := hasTBoxNominal o
  let adj? : Option (Std.HashMap IRI (List IRI)) :=
    if nom then none else some (buildUndirectedAdj o)
  let mut resCands : Array Axiom := #[]
  let mut overflow := false
  for ax in summaryAxs do
    if overflow then break
    match ax with
    | .objectAssertion (.named r) (.named sa) (.named sb) =>
      if propSet.contains r then
        let as := part.membersOf.getD sa [sa]
        let bs := part.membersOf.getD sb [sb]
        if as.length * bs.length ≤ 512 || nom then
          if resCands.size + as.length * bs.length > 8192 then
            overflow := true
          else
            for a in as do
              for b in bs do
                if indSet.contains a && indSet.contains b && !toldEdges.contains (r, a, b) then
                  let cand := Axiom.objectAssertion (.named r) (.named a) (.named b)
                  if !(assertedByKey.getD (renderAxiom cand) []).contains cand then
                    resCands := resCands.push cand
        else
          -- Large bucket pair without TBox nominals: only check pairs within 2-hop ABox neighborhood
          let adj := adj?.getD {}
          let bSet : Std.HashSet IRI := bs.foldl (fun s b => s.insert b) {}
          for a in as do
            if overflow then break
            if indSet.contains a then
              let mut near : Std.HashSet IRI := ({} : Std.HashSet IRI).insert a
              for n1 in adj.getD a [] do
                near := near.insert n1
                for n2 in adj.getD n1 [] do
                  near := near.insert n2
              for b in near.toList do
                if bSet.contains b && indSet.contains b && !toldEdges.contains (r, a, b) then
                  let cand := Axiom.objectAssertion (.named r) (.named a) (.named b)
                  if !(assertedByKey.getD (renderAxiom cand) []).contains cand then
                    resCands := resCands.push cand
                    if resCands.size > 8192 then overflow := true
    | _ => pure ()
  return (resCands, overflow)

private def expandDataCands (part : SummaryPartition) (indSet : Std.HashSet IRI)
    (assertedByKey : Std.HashMap String (List Axiom))
    (summaryAxs : List Axiom) : List (IRI × IRI × Literal) := Id.run do
  let mut out : Array (IRI × IRI × Literal) := #[]
  for ax in summaryAxs do
    match ax with
    | .dataAssertion dp (.named sa) lit =>
      for a in part.membersOf.getD sa [sa] do
        if indSet.contains a then
          let cand := Axiom.dataAssertion dp (.named a) lit
          if !(assertedByKey.getD (renderAxiom cand) []).contains cand then
            out := out.push (dp, a, lit)
    | _ => pure ()
  return out.toList

private def expandSameCands (o : Ontology) (part : SummaryPartition)
    (indSet : Std.HashSet IRI) (summaryAxs : List Axiom) : Array Axiom × Bool := Id.run do
  let mut cands : Array Axiom := #[]
  let mut overflow := false
  for ax in summaryAxs do
    if overflow then break
    match ax with
    | .sameIndividuals [.named sa, .named sb] =>
      if sa != sb then
        let as := part.membersOf.getD sa [sa]
        let bs := part.membersOf.getD sb [sb]
        if cands.size + as.length * bs.length > 4096 then
          overflow := true
        else
          for a in as do
            for b in bs do
              if a != b && indSet.contains a && indSet.contains b then
                cands := cands.push (.sameIndividuals [.named a, .named b])
    | _ => pure ()
  if !overflow && hasEqualityGeneratingAxiom o then
    -- Collect pairs that share a functional predecessor or inverse-functional successor
    let mut funcObj : Std.HashSet IRI := {}
    let mut invFuncObj : Std.HashSet IRI := {}
    let mut hasKeyOrNom := hasTBoxNominal o
    for ax in o do
      match ax with
      | .functionalObjectProperty (.named r) => funcObj := funcObj.insert r
      | .functionalObjectProperty (.inverse r) => invFuncObj := invFuncObj.insert r
      | .inverseFunctionalObjectProperty (.named r) => invFuncObj := invFuncObj.insert r
      | .inverseFunctionalObjectProperty (.inverse r) => funcObj := funcObj.insert r
      | .hasKey .. => hasKeyOrNom := true
      | _ => pure ()
    if hasKeyOrNom then
      for rep in part.summaryInds do
        if overflow then break
        let members := (part.membersOf.getD rep [rep]).toArray
        if members.size ≥ 2 then
          if cands.size + members.size * members.size > 4096 then
            overflow := true
          else
            for h1 : i in [:members.size] do
              for h2 : j in [i + 1:members.size] do
                cands := cands.push (.sameIndividuals [.named members[i], .named members[j]])
    else
      -- Group targets by (funcProp, src) and sources by (invFuncProp, dst)
      let mut byFunc : Std.HashMap (IRI × IRI) (List IRI) := {}
      let mut byInvFunc : Std.HashMap (IRI × IRI) (List IRI) := {}
      for ax in o do
        match ax with
        | .objectAssertion (.named r) (.named a) (.named b) =>
          if funcObj.contains r then byFunc := byFunc.insert (r, a) (b :: byFunc.getD (r, a) [])
          if invFuncObj.contains r then byInvFunc := byInvFunc.insert (r, b) (a :: byInvFunc.getD (r, b) [])
        | .objectAssertion (.inverse r) (.named a) (.named b) =>
          if invFuncObj.contains r then byInvFunc := byInvFunc.insert (r, a) (b :: byInvFunc.getD (r, a) [])
          if funcObj.contains r then byFunc := byFunc.insert (r, b) (a :: byFunc.getD (r, b) [])
        | _ => pure ()
      for (_, grp) in byFunc.toList ++ byInvFunc.toList do
        if overflow then break
        let arr := grp.toArray
        if arr.size ≥ 2 then
          for h1 : i in [:arr.size] do
            for h2 : j in [i + 1:arr.size] do
              if arr[i] != arr[j] && indSet.contains arr[i] && indSet.contains arr[j] then
                cands := cands.push (.sameIndividuals [.named arr[i], .named arr[j]])
                if cands.size > 4096 then overflow := true
  return (cands, overflow)

/-- **Materialization Sandwich**: materializes `o` using a pre-solved consistent summary
    `(part, oS, declsS, exactHier, exactReal)` and (when extra ABox parts are requested)
    the summary's extra+asserted axioms `summaryAxs?`. Every emitted inferred axiom is either
    from `exactHier`, `exactReal`, the kernel-checked positive ABox closure `checkClosureLog`
    on `o`, or confirmed by `checkBatchRuntime` on `o`. -/
def materializeFromSummary (o : Ontology) (decls : List EntityDecl)
    (part : SummaryPartition) (exactHier : ClassHierarchy) (exactReal : RealizationResult)
    (summaryAxs? : Option (List Axiom))
    (opts : Materialize.MaterializeOptions := {}) (numWorkers : Nat := 8)
    (idx? : Option LocalityIndex := none) (egoIdx? : Option ABoxEgoIndex := none) :
    Option Materialize.MaterializeResult := do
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
      let (resCands, overflow) := expandObjCands o part propSet indSet toldEdges assertedByKey summaryAxs
      if overflow then none
      else
        (Materialize.checkBatchRuntime o idx none egoIdx? numWorkers
          (dedupAxiomsByKey (resCands.toList.filter fun ax =>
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
    -- 4. SameIndividual: cross-bucket pairs from `summaryAxs` (plus within-bucket only if equality axioms exist)
    let samePart ← Materialize.optPart opts.includeSameIndividuals fun _ =>
      let indSet : Std.HashSet IRI := inds.foldl (fun s a => s.insert a) {}
      let (cands, overflow) := expandSameCands o part indSet summaryAxs
      if overflow then none
      else
        Materialize.checkBatchRuntime o idx none egoIdx? numWorkers
          (dedupAxiomsByKey (cands.toList.filter fun ax =>
            (SROIQD.Termination.ExtendedQuery.axiomAnonDocs ax).isEmpty))
    pure (subPart ++ objPart ++ samePart ++ dataPart)
  let rawInferred :=
    Materialize.materializedClassAxioms exactHier opts ++
    Materialize.materializedTypeAxioms exactReal opts ++
    extraInferred
  let freshInferred := Materialize.freshAxioms o rawInferred
  return {
    consistent := true
    assertedAxioms := o
    inferredAxioms := freshInferred
    materializedOntology := if opts.includeAsserted then o ++ freshInferred else freshInferred
  }

/-- **Abstracted Runtime Materialization**: runs summary partitioning + lazy refinement,
    sandwiches classification, realization, and extra ABox materialization, and returns
    `none` to fall back cleanly to the unabstracted materializer if not compressed or
    inconsistent/exhausted. -/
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
  let needExtra := opts.includeSubObjectProperties || opts.includeObjectPropertyAssertions ||
    opts.includeSameIndividuals || opts.includeDataPropertyAssertions
  let summaryAxs? ← if !needExtra then some none else
    let propsS := if opts.includeSubObjectProperties || opts.includeObjectPropertyAssertions then
      Materialize.collectNamedObjectProperties oS declsS else []
    let vmS? := Classifiers.proposeVerifiedModel oS
    (Observability.timed "abox_abs.summary_extra"
      (fun _ => Materialize.materializeExtraRuntime oS declsS propsS realS.individuals hierS opts vmS? numWorkers)
      (fun r => [("answered", .bool r.isSome)])).map fun extraS => some (extraS ++ oS)
  materializeFromSummary o decls part exactHier exactReal summaryAxs? opts numWorkers (some idx) egoIdx?

/-! ## 7. End-to-End Correctness & Soundness Theorems (`realDatatypeMap`) -/

private theorem mem_of_contains_foldl_insert {α : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] [LawfulBEq α]
    {l : List α} {x : α}
    (h : (l.foldl (fun (s : Std.HashSet α) u => s.insert u) {}).contains x = true) :
    x ∈ l := by
  have aux : ∀ (xs : List α) (s : Std.HashSet α),
      (xs.foldl (fun s u => s.insert u) s).contains x = true →
      s.contains x = true ∨ x ∈ xs := by
    intro xs
    induction xs with
    | nil => intro s hs; exact .inl hs
    | cons y ys ih =>
      intro s hs
      rcases ih _ hs with h1 | h2
      · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h1
        rcases h1 with rfl | hprev
        · exact .inr (List.mem_cons_self ..)
        · exact .inl hprev
      · exact .inr (List.mem_cons_of_mem _ h2)
  rcases aux l {} h with hempty | hmem
  · simp at hempty
  · exact hmem

/-- Specification of `refineAndSolveSummary`: when it succeeds on a real-free ontology,
    the returned summary partition is valid, `oS = abstractOntologyDedup part.apply o`,
    and both `hierS` and `realS` are consistent and exact under `realDatatypeMap`. -/
theorem refineAndSolveSummary_spec {o : Ontology} {decls : List EntityDecl}
    {namedClasses : List IRI} {w : Nat} {aux : Option IRI} {strategy : Strategy}
    {maxRounds : Nat} {part0 part : SummaryPartition} {oS : Ontology} {declsS : List EntityDecl}
    {hierS : ClassHierarchy} {realS : RealizationResult} {enforceRatio : Bool}
    (ho : o.realFree = true)
    (h : refineAndSolveSummary o decls namedClasses w aux strategy maxRounds part0 enforceRatio =
      some (part, oS, declsS, hierS, realS)) :
    SummaryValid part.apply o ∧
    oS = abstractOntologyDedup part.apply o ∧
    HierarchyCorrect realDatatypeMap oS namedClasses hierS ∧
    hierS.consistent = true ∧
    realS.consistent = true ∧
    (∀ e ∈ realS.entries,
      ∀ c, c ∈ e.allTypes ↔ c ∈ collectOutputClasses oS declsS aux ∧
        Entails realDatatypeMap oS [.classAssertion (.named c) (.named e.individual)]) := by
  unfold refineAndSolveSummary at h
  simp only [Observability.timed_eq] at h
  generalize preRefineRL o [] maxRounds part0 = pInit at h
  induction maxRounds generalizing pInit with
  | zero => simp [refineAndSolveSummary.go] at h
  | succ n ih =>
    unfold refineAndSolveSummary.go at h
    simp only [Observability.timed_eq] at h
    split at h
    · cases h
    · cases hval : checkSummaryValid pInit.apply o [] with
      | false => simp [hval] at h
      | true =>
        simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hcls : classifyOntologyFastWithModelRuntime (abstractOntologyDedup pInit.apply o)
            (abstractDeclarations pInit decls) w none aux false strategy (some namedClasses) with
        | none => simp [hcls] at h
        | some hS =>
          simp only [hcls] at h
          cases hconS : hS.consistent with
          | false =>
            simp only [hconS, Bool.not_false, ↓reduceIte] at h
            cases href : refineSummary o [] pInit with
            | refined part' => simp only [href] at h; exact ih part' h
            | genuineInconsistent => simp [href] at h
            | exhausted => simp [href] at h
          | true =>
            simp only [hconS, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hreal : realizeFromHierarchyWithModelRuntime (abstractOntologyDedup pInit.apply o)
                (abstractDeclarations pInit decls) hS w none aux none with
            | none => simp [hreal] at h
            | some rS =>
              simp only [hreal] at h
              cases hconRS : rS.consistent with
              | false => simp [hconRS] at h
              | true =>
                simp only [hconRS, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                have hoS : (abstractOntologyDedup pInit.apply o).realFree = true :=
                  abstractOntologyDedup_realFree ho
                have hAS : RealAgree (abstractOntologyDedup pInit.apply o) := RealAgree.of_realFree hoS
                have hhS := classifyOntologyFastWithModelRuntime_correct hAS
                  (fun _ hm => by cases hm) hcls
                simp only [Option.getD_some] at hhS
                have hrS := realizeFromHierarchyWithModelRuntime_correct hAS hhS
                  (fun _ hm => by cases hm) (fun _ hp => by cases hp) hreal
                refine ⟨checkSummaryValid_sound hval, rfl, hhS, hconS, hconRS, ?_⟩
                intro e heMem c
                exact ((hrS.2 hconRS).2 e heMem).2.1 c

/-- **End-to-End Correctness of `realizeWithAbstractionRuntime`** under the official
    `realDatatypeMap` semantics (zero `sorry`, standard Lean axioms only). -/
theorem realizeWithAbstractionRuntime_correct {o : Ontology} {decls : List EntityDecl}
    {w : Nat} {aux : Option IRI} {strategy : Strategy} {minInds maxRounds : Nat}
    {res : RealizationResult}
    (ho : o.realFree = true)
    (h : realizeWithAbstractionRuntime o decls w aux strategy minInds maxRounds = some res) :
    res.consistent = true ∧
    Satisfiable realDatatypeMap o ∧
    ∀ e ∈ res.entries,
      e.individual ∈ Classification.collectNamedIndividuals o decls ∧
      (∀ c, c ∈ e.allTypes ↔ c ∈ collectOutputClasses o decls aux ∧
        Entails realDatatypeMap o [.classAssertion (.named c) (.named e.individual)]) ∧
      (∀ c ∈ e.directTypes, c ∈ e.allTypes) := by
  unfold realizeWithAbstractionRuntime at h
  simp only [Observability.timed_eq, bind] at h
  by_cases h1 : (buildInitialSummary o decls []).namedInds.length < minInds
  · simp [h1] at h
  · by_cases h2 : (buildInitialSummary o decls []).summaryInds.length * 2 >
        (buildInitialSummary o decls []).namedInds.length
    · simp [h1, h2] at h
    · simp only [h1, h2, ↓reduceIte, Option.bind_eq_some_iff] at h
      obtain ⟨⟨part, oS, declsS, hierS, realS⟩, href, tboxHier, htbox, exactHier, hcls, hreal⟩ := h
      obtain ⟨hv, rfl, hhS, -, -, hRS⟩ := refineAndSolveSummary_spec ho href
      have hA : RealAgree o := RealAgree.of_realFree ho
      have hAT : RealAgree (tboxOf o) := RealAgree.of_realFree (tboxOf_realFree ho)
      have hhT := classifyOntologyFastWithModelRuntime_correct hAT
        (fun _ hm => by cases hm) htbox
      simp only [Option.getD_some] at hhT
      have hH := classifyFromSummary_correct hv (fun ax hax => mem_abstractOntologyDedup hax) hhS hhT hcls
      exact realizeFromSummary_correct (egoIdx? := none) hA trivial hv
        (fun ax hax => mem_abstractOntologyDedup hax) hH (fun _ => hRS)
        (fun c hc => mem_of_contains_foldl_insert hc) hreal

/-- **Soundness of `materializeFromSummary`** under `realDatatypeMap`: every inferred axiom
    is semantically entailed by `o` and mentions no anonymous individual. -/
theorem materializeFromSummary_sound {o : Ontology} {decls : List EntityDecl}
    {part : SummaryPartition} {exactHier : ClassHierarchy} {exactReal : RealizationResult}
    {summaryAxs? : Option (List Axiom)} {opts : Materialize.MaterializeOptions}
    {w : Nat} {aux : Option IRI} {idx? : Option LocalityIndex} {egoIdx? : Option ABoxEgoIndex}
    {res : Materialize.MaterializeResult}
    (heIn : Classifiers.EgoOK o egoIdx?)
    (hH : HierarchyCorrect realDatatypeMap o (collectOutputClasses o decls aux) exactHier)
    (hR : exactReal.consistent = true →
      ∀ e ∈ exactReal.entries,
        (∀ c, c ∈ e.allTypes ↔ c ∈ collectOutputClasses o decls aux ∧
          Entails realDatatypeMap o [.classAssertion (.named c) (.named e.individual)]) ∧
        (∀ c ∈ e.directTypes, c ∈ e.allTypes))
    (h : materializeFromSummary o decls part exactHier exactReal summaryAxs? opts w idx? egoIdx? = some res) :
    res.consistent = true ∧
    Satisfiable realDatatypeMap o ∧
    ∀ ax ∈ res.inferredAxioms, Materialize.Inferred o ax := by
  unfold materializeFromSummary at h
  simp only [bind] at h
  cases hconH : exactHier.consistent with
  | false => simp [hconH] at h
  | true =>
    cases hconR : exactReal.consistent with
    | false => simp [hconH, hconR] at h
    | true =>
      simp only [hconH, hconR, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        pure, Option.bind_some] at h
      obtain ⟨hSat, hUnsat, hSub⟩ := hH.2 hconH
      have hExtra : ∃ extra,
          (∀ ax ∈ extra, Materialize.Inferred o ax) ∧
          res = {
            consistent := true
            assertedAxioms := o
            inferredAxioms := Materialize.freshAxioms o
              (Materialize.materializedClassAxioms exactHier opts ++
               Materialize.materializedTypeAxioms exactReal opts ++ extra)
            materializedOntology := if opts.includeAsserted then
              o ++ Materialize.freshAxioms o
                (Materialize.materializedClassAxioms exactHier opts ++
                 Materialize.materializedTypeAxioms exactReal opts ++ extra)
              else Materialize.freshAxioms o
                (Materialize.materializedClassAxioms exactHier opts ++
                 Materialize.materializedTypeAxioms exactReal opts ++ extra)
          } := by
        split at h
        · simp only [Option.some.injEq] at h
          exact ⟨[], fun _ hx => False.elim (List.not_mem_nil hx), h.symm⟩
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨matS, -, subP, hsubP, objP, hobjP, datP, hdatP, samP, hsamP, heq⟩ := h
          simp only [Option.some.injEq] at heq
          refine ⟨subP ++ objP ++ samP ++ datP, ?_, heq.symm⟩
          let ego := match egoIdx? with
            | some e => some e
            | none => if exactReal.individuals.length ≥ 32 then some (ABoxEgoIndex.build o) else none
          have he : Classifiers.EgoOK o ego := by
            dsimp only [ego]
            cases egoIdx? with
            | some e => exact heIn
            | none =>
              by_cases hlen : exactReal.individuals.length ≥ 32
              · simp only [hlen, ↓reduceIte]; exact Classifiers.egoSound_build o
              · simp only [hlen, ↓reduceIte]; trivial
          have hTctx : Materialize.TctxOK o none := by
            intro _ hnone; cases hnone
          have hClSound : ∀ cl,
              ((normalizeWithDefs o).map Prod.snd).map (fun p =>
                checkClosureLog p (hierSuperMap exactHier)
                  (computePositiveABoxClosure p (hierSuperMap exactHier) exactReal.individuals).log) = some cl →
              (∀ r a b, (r, a, b) ∈ cl.edges →
                Entails realDatatypeMap o [.objectAssertion (.named r) (.named a) (.named b)]) ∧
              (∀ dp a lit, Materialize.toldDataHas cl.data (dp, a, lit) = true →
                Entails realDatatypeMap o [.dataAssertion dp (.named a) lit]) := by
            intro cl hcl
            obtain ⟨p, hpMap, rfl⟩ := Option.map_eq_some_iff.mp hcl
            obtain ⟨⟨defs, p'⟩, hnorm, heqp⟩ := Option.map_eq_some_iff.mp hpMap
            cases heqp
            have hsm : ∀ c s, s ∈ (hierSuperMap exactHier).getD c [] →
                Entails realDatatypeMap o [.subClassOf (.named c) (.named s)] := fun c s hs =>
              (hSub c s).mp (mem_hierSuperMap hs) |>.2.2
            have hsmI : ∀ I : Interpretation realDatatypeMap, p'.Models I →
                SmSound I (hierSuperMap exactHier) := by
              intro I hm c s hs x hx
              have hsubI := hsm c s hs
              obtain ⟨hlit, hbi, hsatO⟩ :=
                normalizeWithDefs_satisfies_bwd_with (dm := realDatatypeMap) (fun _ ht => ht)
                  (fun d => SROIQD.Termination.WiderData.lowerSmallRanges_real_iff d) hnorm I hm
              obtain ⟨_, hq⟩ := hsubI (withExpandedDefs I defs hlit hbi) (satisfies_models hsatO)
              exact hq _ (List.mem_singleton_self _) x hx
            constructor
            · intro r a b hedge
              exact Materialize.entails_of_pmodels_real hnorm fun I hm =>
                (checkClosureLog_sound_real hm (hsmI I hm) _).2.1 r a b hedge
            · intro dp a lit htd
              unfold Materialize.toldDataHas at htd
              cases hdec : Datatypes.decodeLiteral lit with
              | none => simp [hdec] at htd
              | some v =>
                simp only [hdec] at htd
                have hmemV : v ∈ (checkClosureLog p' (hierSuperMap exactHier)
                    (computePositiveABoxClosure p' (hierSuperMap exactHier) exactReal.individuals).log).data.getD (dp, a) [] := by
                  simpa using htd
                exact Materialize.entails_of_pmodels_real hnorm fun I hm => by
                  have hcs := ((checkClosureLog_sound_real hm (hsmI I hm) _).2.2.2.2.1 dp a v hmemV).2
                  show I.dataProperties dp (I.individuals (.named a)) (I.literalValue lit)
                  rw [I.lexicalAgreement lit (.inl v) (realDatatypeMap_lexical lit v hdec)]
                  exact hcs
          have hCandOK : ∀ (L : List Axiom) (c : Axiom),
              c ∈ dedupAxiomsByKey (L.filter fun ax => (SROIQD.Termination.ExtendedQuery.axiomAnonDocs ax).isEmpty) →
              Materialize.CandOK c := by
            intro L c hc
            have hmem := (List.mem_filter.mp (mem_of_mem_dedupAxiomsByKey hc)).2
            exact List.isEmpty_iff.mp hmem
          have hSubS : ∀ ax ∈ subP, Materialize.Inferred o ax := by
            unfold Materialize.optPart at hsubP
            split at hsubP
            · exact Materialize.checkBatchRuntime_sound hTctx he (hCandOK _) hsubP
            · simp only [Option.some.injEq] at hsubP; subst hsubP; intro ax hax; cases hax
          have hObjS : ∀ ax ∈ objP, Materialize.Inferred o ax := by
            unfold Materialize.optPart at hobjP
            split at hobjP
            · dsimp only at hobjP
              cases hcl : ((normalizeWithDefs o).map Prod.snd).map (fun p =>
                  checkClosureLog p (hierSuperMap exactHier)
                    (computePositiveABoxClosure p (hierSuperMap exactHier) exactReal.individuals).log) with
              | none =>
                simp only [hcl] at hobjP
                split at hobjP
                · cases hobjP
                · obtain ⟨checked, hchk, heqO⟩ := Option.map_eq_some_iff.mp hobjP
                  subst heqO
                  intro ax hax
                  rcases List.mem_append.mp hax with htold | hchked
                  · obtain ⟨⟨r, a, b⟩, hmemE, _⟩ := List.mem_filterMap.mp htold
                    have hmemE' := Std.HashSet.mem_toList.mp hmemE
                    simp at hmemE'
                  · exact Materialize.checkBatchRuntime_sound hTctx he (hCandOK _) hchk ax hchked
              | some cl =>
                simp only [hcl] at hobjP
                split at hobjP
                · cases hobjP
                · obtain ⟨checked, hchk, heqO⟩ := Option.map_eq_some_iff.mp hobjP
                  subst heqO
                  intro ax hax
                  rcases List.mem_append.mp hax with htold | hchked
                  · obtain ⟨⟨r, a, b⟩, hmemE, hfm⟩ := List.mem_filterMap.mp htold
                    split at hfm
                    · split at hfm
                      · simp only [Option.some.injEq] at hfm; subst hfm
                        exact ⟨(hClSound cl hcl).1 r a b (Std.HashSet.mem_toList.mp hmemE), rfl⟩
                      · cases hfm
                    · cases hfm
                  · exact Materialize.checkBatchRuntime_sound hTctx he (hCandOK _) hchk ax hchked
            · simp only [Option.some.injEq] at hobjP; subst hobjP; intro ax hax; cases hax
          have hDatS : ∀ ax ∈ datP, Materialize.Inferred o ax := by
            unfold Materialize.optPart at hdatP
            split at hdatP
            · dsimp only at hdatP
              cases hcl : ((normalizeWithDefs o).map Prod.snd).map (fun p =>
                  checkClosureLog p (hierSuperMap exactHier)
                    (computePositiveABoxClosure p (hierSuperMap exactHier) exactReal.individuals).log) with
              | none =>
                simp only [hcl] at hdatP
                obtain ⟨checked, hchk, heqD⟩ := Option.map_eq_some_iff.mp hdatP
                subst heqD
                intro ax hax
                rcases List.mem_append.mp hax with htold | hchked
                · obtain ⟨⟨dp, a, lit⟩, _, hfm⟩ := List.mem_filterMap.mp htold
                  split at hfm
                  · rename_i htd
                    unfold Materialize.toldDataHas at htd
                    cases hdec : Datatypes.decodeLiteral lit <;> simp [hdec] at htd
                  · cases hfm
                · exact Materialize.checkBatchRuntime_sound hTctx he (hCandOK _) hchk ax hchked
              | some cl =>
                simp only [hcl] at hdatP
                obtain ⟨checked, hchk, heqD⟩ := Option.map_eq_some_iff.mp hdatP
                subst heqD
                intro ax hax
                rcases List.mem_append.mp hax with htold | hchked
                · obtain ⟨⟨dp, a, lit⟩, _, hfm⟩ := List.mem_filterMap.mp htold
                  split at hfm
                  · rename_i htd
                    simp only [Option.some.injEq] at hfm; subst hfm
                    exact ⟨(hClSound cl hcl).2 dp a lit htd, rfl⟩
                  · cases hfm
                · exact Materialize.checkBatchRuntime_sound hTctx he (hCandOK _) hchk ax hchked
            · simp only [Option.some.injEq] at hdatP; subst hdatP; intro ax hax; cases hax
          have hSamS : ∀ ax ∈ samP, Materialize.Inferred o ax := by
            unfold Materialize.optPart at hsamP
            split at hsamP
            · dsimp only at hsamP
              split at hsamP
              · cases hsamP
              · exact Materialize.checkBatchRuntime_sound hTctx he (hCandOK _) hsamP
            · simp only [Option.some.injEq] at hsamP; subst hsamP; intro ax hax; cases hax
          intro ax hax
          simp only [List.mem_append] at hax
          rcases hax with ((h1 | h2) | h3) | h4
          · exact hSubS ax h1
          · exact hObjS ax h2
          · exact hSamS ax h3
          · exact hDatS ax h4
      obtain ⟨extra, hExtraSound, rfl⟩ := hExtra
      have hClsSound := Materialize.materializedClassAxioms_sound opts hUnsat hSub
      have hTypSound := Materialize.materializedTypeAxioms_sound opts (hR hconR)
      refine ⟨rfl, hSat, fun ax hax => ?_⟩
      have hmem := Materialize.mem_freshAxioms hax
      simp only [List.mem_append] at hmem
      rcases hmem with (h1 | h2) | h3
      · exact hClsSound ax h1
      · exact hTypSound ax h2
      · exact hExtraSound ax h3

/-- **End-to-End Soundness of `materializeWithAbstractionRuntime`** under the official
    `realDatatypeMap` semantics (zero `sorry`, standard Lean axioms only). -/
theorem materializeWithAbstractionRuntime_sound {o : Ontology} {decls : List EntityDecl}
    {opts : Materialize.MaterializeOptions} {w : Nat} {aux : Option IRI} {strategy : Strategy}
    {minInds maxRounds : Nat} {res : Materialize.MaterializeResult}
    (ho : o.realFree = true)
    (h : materializeWithAbstractionRuntime o decls opts w aux strategy minInds maxRounds = some res) :
    res.consistent = true ∧
    Satisfiable realDatatypeMap o ∧
    ∀ ax ∈ res.inferredAxioms, Materialize.Inferred o ax := by
  unfold materializeWithAbstractionRuntime at h
  simp only [Observability.timed_eq, bind] at h
  by_cases h1 : (buildInitialSummary o decls []).namedInds.length < minInds
  · simp [h1] at h
  · by_cases h2 : (buildInitialSummary o decls []).summaryInds.length * 2 >
        (buildInitialSummary o decls []).namedInds.length
    · simp [h1, h2] at h
    · simp only [h1, h2, ↓reduceIte, Option.bind_eq_some_iff] at h
      obtain ⟨⟨part, oS, declsS, hierS, realS⟩, href, tboxHier, htbox, exactHier, hcls,
          exactReal, hreal, hrest⟩ := h
      obtain ⟨matS?, -, hmat⟩ : ∃ matS?, True ∧
          materializeFromSummary o decls part exactHier exactReal matS? opts w
            (some (LocalityIndex.build o))
            (if (Classification.collectNamedIndividuals o decls).length ≥ 32
             then some (ABoxEgoIndex.build o) else none) = some res := by
        split at hrest
        · exact ⟨none, trivial, hrest⟩
        · obtain ⟨m, -, hm⟩ := Option.bind_eq_some_iff.mp hrest
          exact ⟨m, trivial, hm⟩
      obtain ⟨hv, rfl, hhS, -, -, hRS⟩ := refineAndSolveSummary_spec ho href
      have hA : RealAgree o := RealAgree.of_realFree ho
      have hAT : RealAgree (tboxOf o) := RealAgree.of_realFree (tboxOf_realFree ho)
      have hhT := classifyOntologyFastWithModelRuntime_correct hAT
        (fun _ hm => by cases hm) htbox
      simp only [Option.getD_some] at hhT
      have hH := classifyFromSummary_correct hv (fun ax hax => mem_abstractOntologyDedup hax) hhS hhT hcls
      have hEgo : Classifiers.EgoOK o (if (Classification.collectNamedIndividuals o decls).length ≥ 32
          then some (ABoxEgoIndex.build o) else none) := by
        by_cases hlen : (Classification.collectNamedIndividuals o decls).length ≥ 32
        · simp only [hlen, ↓reduceIte]; exact Classifiers.egoSound_build o
        · simp only [hlen, ↓reduceIte]; trivial
      have hR := realizeFromSummary_correct hA hEgo hv
        (fun ax hax => mem_abstractOntologyDedup hax) hH (fun _ => hRS)
        (fun c hc => mem_of_contains_foldl_insert hc) hreal
      exact materializeFromSummary_sound hEgo hH (fun _ e he => ⟨(hR.2.2 e he).2.1, (hR.2.2 e he).2.2⟩) hmat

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

private theorem refineAndClassifySummary_go_spec {o : Ontology} {decls : List EntityDecl}
    {namedClasses : List IRI} {w : Nat} {aux : Option IRI} {strategy : Strategy}
    {enforceRatio : Bool} {n : Nat} {part0 : SummaryPartition}
    {part : SummaryPartition} {oS : Ontology} {hierS : ClassHierarchy}
    (h : refineAndClassifySummary.go o decls namedClasses w aux strategy enforceRatio n part0 =
         some (part, oS, hierS)) :
    SummaryValid part.apply o ∧
    oS = abstractOntologyDedup part.apply o ∧
    HierarchyCorrect realDatatypeMap oS namedClasses hierS ∧
    hierS.consistent = true := by
  induction n generalizing part0 with
  | zero => simp [refineAndClassifySummary.go] at h
  | succ k ih =>
    unfold refineAndClassifySummary.go at h
    simp only [Observability.timed_eq] at h
    split at h; · cases h
    split at h; · cases h
    rename_i _ hval
    have hv : SummaryValid part0.apply o :=
      checkSummaryValid_sound (Bool.of_not_eq_false (by simpa using hval))
    split at h; · cases h
    rename_i hS hclsS
    have hhS : HierarchyCorrect realDatatypeMap (abstractOntologyDedup part0.apply o) namedClasses hS := by
      have hc := classifyOntologyFastWithModelRuntime_correct (RealAgree.universal _)
        (fun _ hm => by cases hm) hclsS
      simpa using hc
    split at h
    · split at h
      · exact ih h
      · cases h
      · cases h
    · rename_i hcon
      cases h
      exact ⟨hv, rfl, hhS, Bool.of_not_eq_false (by simpa using hcon)⟩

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

/-- **End-to-End Soundness & Completeness of `classifyWithAbstractionRuntime`** under the
    official `realDatatypeMap` semantics (unconditional on all rule-free OWL 2 DL ontologies). -/
theorem classifyWithAbstractionRuntime_correct {o : Ontology} {decls : List EntityDecl}
    {w : Nat} {aux : Option IRI} {strategy : Strategy} {minInds maxRounds : Nat}
    {hier : ClassHierarchy}
    (h : classifyWithAbstractionRuntime o decls w aux strategy minInds maxRounds = some hier) :
    HierarchyCorrect realDatatypeMap o (collectOutputClasses o decls aux) hier := by
  unfold classifyWithAbstractionRuntime at h
  simp only [Observability.timed_eq, bind] at h
  by_cases h1 : (buildInitialSummary o decls []).namedInds.length < minInds
  · simp [h1] at h
  · by_cases h2 : (buildInitialSummary o decls []).summaryInds.length * 2 >
        (buildInitialSummary o decls []).namedInds.length
    · simp [h1, h2] at h
    · simp only [h1, h2, ↓reduceIte, Option.bind_eq_some_iff] at h
      obtain ⟨⟨part, oS, hierS⟩, href, tboxHier, htbox, hcls⟩ := h
      unfold refineAndClassifySummary at href
      simp only [Observability.timed_eq] at href
      obtain ⟨hv, rfl, hhS, -⟩ := refineAndClassifySummary_go_spec href
      have hhT := classifyOntologyFastWithModelRuntime_correct (RealAgree.universal _)
        (fun _ hm => by cases hm) htbox
      simp only [Option.getD_some] at hhT
      split at hcls
      · rename_i hcovAll
        cases hcls
        simp only [Bool.and_eq_true] at hcovAll
        obtain ⟨⟨hconS, hconT⟩, hU, hSub⟩ := hcovAll
        exact hierarchyCorrect_of_covered hv (fun ax hax => mem_abstractOntologyDedup hax)
          hhS hhT hconS hconT hU hSub
      · exact classifyFromSummary_correct hv (fun ax hax => mem_abstractOntologyDedup hax)
          hhS hhT hcls

end Sabrina.OWL2.ABoxAbstraction
