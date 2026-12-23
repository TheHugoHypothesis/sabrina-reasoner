import Sabrina.Calculi.Saturation.Horn.Canonical.RoleEdges

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

/-! ### 5. Fast Canonical Model Builder (`buildCBCanonicalModel`) -/

/-- The contexts of a certificate that are not contradictory, as the first nodes of the model. -/
private structure LiveContexts where
  /-- The classes derived in a context. -/
  derived : Array (Std.HashSet Nat)
  nodeOf : Array (Option Nat)
  contexts : Array Nat

private def LiveContexts.build (cert : CBCert) : LiveContexts := Id.run do
  let n := cert.contexts.size
  let mut derived : Array (Std.HashSet Nat) := Array.replicate n {}
  for sf in cert.subFacts do
    if sf.h < n then derived := derived.modify sf.h (·.insert sf.c)
  let mut nodeOf : Array (Option Nat) := Array.replicate n none
  let mut contexts : Array Nat := #[]
  for h in [0:n] do
    -- Class 1 is `owl:Nothing`.
    if !(derived[h]!).contains 1 then
      nodeOf := nodeOf.set! h (some contexts.size)
      contexts := contexts.push h
  return { derived, nodeOf, contexts }

@[inline] private def LiveContexts.isLive (l : LiveContexts) (h : Nat) : Bool := (l.nodeOf.getD h none).isSome

/-- The links between live contexts, by source and role. A link that a stronger one replaces is left out: its
target lacks what a universal or an at-most derives. -/
private def liveLinks (norm : NormResult) (cert : CBCert) (live : LiveContexts) :
    Std.HashMap (Nat × Nat) (Array Nat) := Id.run do
  let mut superseded : Array Bool := Array.replicate cert.linkFacts.size false
  for lf in cert.linkFacts do
    if live.isLive lf.h && live.isLive lf.k then
      match lf.just with
      | .allProp prev _ => superseded := superseded.setIfInBounds prev true
      | .siblingMerge _ _ l₁ _ _ l₂ _ _ =>
        superseded := superseded.setIfInBounds l₁ true
        if l₂ < cert.linkFacts.size && cert.linkFacts[l₂]!.r == lf.r then superseded := superseded.set! l₂ true
      | _ => pure ()
  let mut links : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for i in [0:cert.linkFacts.size] do
    let lf := cert.linkFacts[i]!
    if !superseded[i]! && live.isLive lf.h && live.isLive lf.k then
      if let some [op] := norm.table.roles[lf.r]? then
        let p := Profile.objPropIRI op
        if p != topObjectProperty && p != bottomObjectProperty then links := pushAt links (lf.h, lf.r) lf.k
  return links

/-- For each role its super-roles with an at-most-one, and those of its inverse. -/
private structure FunctionalSupers where
  sups : Array (Array Nat)
  invSups : Array (Array Nat)

private def FunctionalSupers.build (norm : NormResult) (cert : CBCert) : FunctionalSupers := Id.run do
  let n := norm.table.roles.size
  let mut functional : Array Bool := Array.replicate n false
  for ax in norm.axioms do
    if let .maxOne _ s _ := ax then functional := functional.setIfInBounds s true
  let mut sups : Array (Array Nat) := Array.replicate n #[]
  for rf in cert.roleFacts do
    if functional.getD rf.s false && !(sups.getD rf.r #[]).contains rf.s then
      sups := sups.modify rf.r (·.push rf.s)
  return { sups, invSups := (Array.range n).map fun r => sups.getD (invRole r) #[] }

@[inline] private def FunctionalSupers.of (f : FunctionalSupers) (r : Nat) : Array Nat := f.sups.getD r #[]

/-- The successors of a context: a target with the roles that lead to it. Roles with a common super-role that has
an at-most-one share their target, the one with the most classes. -/
private abbrev Bundles := Array (Array Nat × Nat)

/-- The links `(role, target)` of one context, in bundles. -/
private def bundle (fs : FunctionalSupers) (live : LiveContexts) (links : Array (Nat × Nat)) : Bundles := Id.run do
  let (functional, free) := links.partition fun (r, _) => !(fs.of r).isEmpty
  let mut bundles : Bundles := free.map fun (r, k) => (#[r], k)
  let mut used : Array Bool := Array.replicate functional.size false
  for i in [0:functional.size] do
    if used[i]! then continue
    used := used.set! i true
    let mut group : Array Nat := #[i]
    let mut supers : Std.HashSet Nat := (fs.of functional[i]!.1).foldl (·.insert ·) {}
    let mut grew := true
    while grew do
      grew := false
      for j in [0:functional.size] do
        let js := fs.of functional[j]!.1
        if !used[j]! && js.any supers.contains then
          used := used.set! j true
          group := group.push j
          supers := js.foldl (·.insert ·) supers
          grew := true
    let mut roles : Array Nat := #[]
    let mut best := functional[i]!.2
    for j in group do
      let (r, k) := functional[j]!
      if !roles.contains r then roles := roles.push r
      let size := (live.derived[k]!).size
      let bestSize := (live.derived[best]!).size
      if size > bestSize || (size == bestSize && k > best) then best := k
    bundles := bundles.push (roles, best)
  return bundles

/-- The successors of every live context. Of the targets of a functional role, only maximal ones count. -/
private def successors (norm : NormResult) (cert : CBCert) (live : LiveContexts) (fs : FunctionalSupers) :
    Std.HashMap Nat Bundles := Id.run do
  let below := fun (k k' : Nat) => cert.contexts[k]!.all (live.derived[k']!).contains
  let mut byContext : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for ((h, r), targets) in liveLinks norm cert live do
    let ks := dedupSortNatU targets
    let maximal := if (fs.of r).isEmpty || ks.size > 256 then ks
      else ks.filter fun k => !ks.any fun k' => k' != k && below k k' && (!below k' k || k < k')
    byContext := maximal.foldl (fun m k => pushAt m h (r, k)) byContext
  return byContext.map fun _ links => bundle fs live links

/-- Nodes with their contexts, and edges between them by role ids. The first nodes are the live contexts; a context
gets another node where an at-most-one on an inverse role does not let predecessors share it. -/
private structure Unfolded where
  origin : Array Nat
  edges : Array (Nat × Nat × Nat) := #[]

private def Unfolded.build (live : LiveContexts) (fs : FunctionalSupers) (succ : Std.HashMap Nat Bundles) :
    Unfolded := Id.run do
  let numBase := live.contexts.size
  let maxNodes := numBase * 8 + 1024
  let supersOf := fun (rs : Array Nat) => rs.flatMap fs.of
  let inverseSupersOf := fun (rs : Array Nat) => rs.flatMap fun r => fs.invSups.getD r #[]
  -- The functional super-roles of a context's own successors: a predecessor must not take their place.
  let ownSupers : Std.HashMap Nat (Std.HashSet Nat) := succ.map fun _ bundles =>
    bundles.foldl (init := {}) fun s (rs, _) => (supersOf rs).foldl (·.insert ·) s
  let mut origin := live.contexts
  let mut edges : Array (Nat × Nat × Nat) := #[]
  -- The one neighbour of a node over a functional role.
  let mut only : Array (Std.HashMap Nat Nat) := Array.replicate numBase {}
  let mut u := 0
  while u < origin.size do
    for (rs, k) in succ.getD origin[u]! #[] do
      let sups := supersOf rs
      let invSups := inverseSupersOf rs
      let mut v := (live.nodeOf[k]!).getD 0
      if let some w := sups.findSome? (fun f => (only[u]!)[f]?) then v := w
      else
        let taken := invSups.any fun f => match (only[v]!)[f]? with
          | some w => w != u
          | none => (ownSupers.getD k {}).contains f
        if taken && origin.size < maxNodes then
          v := origin.size
          origin := origin.push k
          only := only.push {}
      for f in sups do only := only.modify u (·.insert f v)
      for f in invSups do only := only.modify v (·.insert f u)
      for r in rs do edges := edges.push (r, u, v)
    u := u + 1
  return { origin, edges }

/-- A model of `o` from the certificate, with live contexts as nodes and the derived links as edges, closed under
the role axioms. Also returns the node that witnesses each class. The model is not trusted. -/
def buildCBCanonicalModel (o : Ontology) (norm : NormResult) (cert : CBCert) :
    CBCanonicalModel × Std.HashMap IRI Nat := Id.run do
  let live := LiveContexts.build cert
  if live.contexts.isEmpty then return ({ numNodes := 0, nodeClasses := #[], outAdj := #[], inAdj := #[] }, {})
  let fs := FunctionalSupers.build norm cert
  let g := Unfolded.build live fs (successors norm cert live fs)
  let name? := fun (c : Nat) => match norm.table.classes[c]? with
    | some (.named c) => if c == thing || c == nothing then none else some c
    | _ => none
  let classes : Array (Std.HashSet IRI) := g.origin.map fun h =>
    (live.derived[h]!).fold (init := {}) fun s c => match name? c with
      | some c => s.insert c
      | none => s
  let mut witnesses : Std.HashMap IRI Nat := {}
  for u in [0:live.contexts.size] do
    if let #[c] := cert.contexts[live.contexts[u]!]! then
      if let some c := name? c then witnesses := witnesses.insert c u
  let steps := RoleSteps.build o
  let mut edges := RoleEdges.empty classes.size
  for (r, u, v) in g.edges do
    match norm.table.roles[r]? with
    | some [.named p] => edges := edges.insert p u v
    | some [.inverse p] => edges := edges.insert p v u
    | _ => pure ()
  for u in [0:classes.size] do
    for (c, p) in steps.selfs do
      if (classes[u]!).contains c then edges := edges.insert p u u
    for r in steps.reflexive do edges := edges.insert (Profile.objPropIRI r) u u
  return ((edges.close steps 16).toModel classes, witnesses)

/-! ### 6. Zero-Tableau Complete Classifier for Pure Horn-$\mathcal{SHIQ}$ (`classifyHornCB`) -/

/-- Subsumption pairs: every pair for an unsatisfiable class, the known subsumers otherwise. -/
def cbSubsArr (namedClasses : List IRI) (unsatFull : Std.HashSet IRI)
    (knownSups : Std.HashMap IRI (Std.HashSet IRI)) : Array (IRI × IRI) :=
  namedClasses.foldl (fun arr a =>
    if unsatFull.contains a then namedClasses.foldl (fun arr b => arr.push (a, b)) arr
    else (knownSups.getD a {}).fold (fun arr b => arr.push (a, b)) arr) #[]

/-- Build `ClassHierarchy` from exact `knownSups` + `unsatSet` -/
def buildCBHierarchy (namedClasses : List IRI)
    (knownSups : Std.HashMap IRI (Std.HashSet IRI)) (unsatSet : Std.HashSet IRI) : ClassHierarchy :=
  let unsat := namedClasses.filter fun c => c == nothing || unsatSet.contains c
  let unsatFull : Std.HashSet IRI := unsat.foldl (fun s c => s.insert c) {}
  { consistent := true
    classes := namedClasses
    unsatisfiable := unsat
    subsumptions := (cbSubsArr namedClasses unsatFull knownSups).toList }

/-- The told start of a class's subsumers: itself, and `owl:Thing` when it is an output class. -/
def cbInitSups (hasThing : Bool) (a : IRI) : Std.HashSet IRI :=
  let s : Std.HashSet IRI := ({} : Std.HashSet IRI).insert a
  if hasThing then s.insert thing else s

/-- Record one certified subsumption between output classes. -/
def cbAddSub (namedClassSet : Std.HashSet IRI) (ks : Std.HashMap IRI (Std.HashSet IRI))
    (ab : IRI × IRI) : Std.HashMap IRI (Std.HashSet IRI) :=
  if namedClassSet.contains ab.1 && namedClassSet.contains ab.2 then
    ks.alter ab.1 (fun o => some ((o.getD {}).insert ab.2))
  else ks

/-- Known subsumers of the output classes: the told start plus the certified subsumptions. -/
def cbKnownSups (namedClasses : List IRI) (namedClassSet : Std.HashSet IRI) (hasThing : Bool)
    (cbSubs : List (IRI × IRI)) : Std.HashMap IRI (Std.HashSet IRI) :=
  cbSubs.foldl (cbAddSub namedClassSet)
    (namedClasses.foldl (fun ks a => ks.insert a (cbInitSups hasThing a)) {})

/-- Output classes the saturation found unsatisfiable, plus `owl:Nothing` if it is one. -/
def cbUnsatSet (namedClassSet : Std.HashSet IRI) (cbUnsats : List IRI) : Std.HashSet IRI :=
  cbUnsats.foldl (fun s u => if namedClassSet.contains u then s.insert u else s)
    (if namedClassSet.contains nothing then ({} : Std.HashSet IRI).insert nothing else {})

/-- Class `a` is covered: unsatisfiable, or it has a witness node whose output classes are all
    known subsumers (node 0 for `owl:Thing`). -/
def cbCovers (m : CBCanonicalModel) (witnessNode : Std.HashMap IRI Nat)
    (namedClassSet unsatSet : Std.HashSet IRI) (knownSups : Std.HashMap IRI (Std.HashSet IRI))
    (a : IRI) : Bool :=
  if a == nothing || unsatSet.contains a then true
  else if a == thing then
    -- `owl:Thing` is witnessed by node 0 iff every named class true at node 0 is in `knownSups[thing]`
    let ksA := knownSups.getD a {}
    m.numNodes > 0 &&
    (m.nodeClasses.getD 0 {}).toList.all fun b =>
      !namedClassSet.contains b || ksA.contains b
  else
    match witnessNode[a]? with
    | none => false
    | some x =>
      let ksA := knownSups.getD a {}
      x < m.numNodes &&
      m.hasCls a x &&
      (m.nodeClasses.getD x {}).toList.all fun b =>
        !namedClassSet.contains b || ksA.contains b

/-- Class `a` is covered on an `UnravelGraph`: unsatisfiable, or it has a witness node whose
    output classes are all known subsumers (node 0 for `owl:Thing`). -/
def cbCoversUnravel (g : UnravelGraph) (witnessNode : Std.HashMap IRI Nat)
    (namedClassSet unsatSet : Std.HashSet IRI) (knownSups : Std.HashMap IRI (Std.HashSet IRI))
    (a : IRI) : Bool :=
  if a == nothing || unsatSet.contains a then true
  else if a == thing then
    let ksA := knownSups.getD a {}
    g.numNodes > 0 &&
    (g.nodeClasses.getD 0 {}).toList.all fun b =>
      !namedClassSet.contains b || ksA.contains b
  else
    match witnessNode[a]? with
    | none => false
    | some x =>
      let ksA := knownSups.getD a {}
      x < g.numNodes &&
      g.hasCls a x &&
      (g.nodeClasses.getD x {}).toList.all fun b =>
        !namedClassSet.contains b || ksA.contains b

/-- Zero-tableau kernel-verified complete classifier for pure Horn-$\mathcal{SHIQ}$ TBoxes.
    Returns `some h` iff:
    1. `o` is pure Horn-$\mathcal{SHIQ}$ (`norm.isPureHornSHIQ`),
    2. `checkCBSound norm cert w = true` (every derived subsumption/unsat is entailed),
    3. either the infinite tree-unravelled canonical model (`checkUnravelModel o g w = true`)
       or the finite canonical model (`checkCBCanonicalModel o m w = true`) is verified, and
    4. every live named class `a` has a witness node `x_a` with `hasCls a x_a = true`
       and every class `b` true at `x_a` is already certified entailed from `a`.
    Returns `none` immediately on non-Horn ontologies or whenever any check does not close,
    falling back seamlessly to KP enhanced traversal. -/
def classifyHornCB (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat := 8)
    (maxContexts : Nat := 16384) (maxCtxSize : Nat := 128) (maxLinks : Nat := 131072) :
    Option ClassHierarchy :=
  if !isPureHornSHIQFast o then none
  else
  let norm := extractHornSHIQ o
  if !norm.isPureHornSHIQ then none
  else
    let effMaxContexts := max maxContexts (norm.table.classes.size * 4)
    let effMaxLinks := max maxLinks (norm.table.classes.size * 32)
    let cert := saturateHornSHI norm effMaxContexts maxCtxSize effMaxLinks
    if !checkCBSound norm cert numWorkers then none
    else
      let cbUnsats := extractNamedUnsats norm cert
      if cbUnsats.contains thing then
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
      let knownSups := cbKnownSups namedClasses namedClassSet (namedClassSet.contains thing)
        (extractNamedSubs norm cert)
      let unsatSet := cbUnsatSet namedClassSet cbUnsats
      let clsArr := namedClasses.toArray
      -- Fast path: infinite unravelled canonical model (handles functional/inverse cycles &
      -- transitive roles with zero node copying and zero transitive edge materialization).
      let gw := buildUnravelGraph o norm cert
      if checkUnravelModel o gw.1 numWorkers then
        let covered := allRangePar clsArr.size (fun idx =>
          match clsArr[idx]? with
          | none => false
          | some a => cbCoversUnravel gw.1 gw.2 namedClassSet unsatSet knownSups a) numWorkers
        if covered then some (buildCBHierarchy namedClasses knownSups unsatSet)
        else none
      else
        -- Fallback: finite `CBCanonicalModel` (handles length-≥2 general role chains).
        let mw := buildCBCanonicalModel o norm cert
        if !checkCBCanonicalModel o mw.1 numWorkers then none
        else
          let covered := allRangePar clsArr.size (fun idx =>
            match clsArr[idx]? with
            | none => false
            | some a => cbCovers mw.1 mw.2 namedClassSet unsatSet knownSups a) numWorkers
          if covered then
            some (buildCBHierarchy namedClasses knownSups unsatSet)
          else none

end Sabrina.OWL2.HornCB
