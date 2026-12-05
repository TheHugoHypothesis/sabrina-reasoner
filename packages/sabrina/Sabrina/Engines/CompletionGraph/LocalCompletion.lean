import Sabrina.Engines.Saturation.Horn.Canonical
import Sabrina.Kernel.IncrementalCheck
import Sabrina.Engines.CompletionGraph.GraphSaturation
import Sabrina.Engines.Tableau.SROIQD.Termination.ForestFold
import Sabrina.Engines.Tableau.SROIQD.Termination.ExtendedQueryDecision
import Sabrina.Frontend.Preprocess.RoleAbsorption

/-!
Saturation-guided exact completion for one subsumption candidate `a ⊑ b`.

The checked completion graph of the module (`CompletionCache`) caches a root node per named
class and, for roles whose converse can fire a definition, a witness node per incoming role.
The exact tableau then runs on `a ⊓ ¬b` with every witness
`∃R.A` for a cached named class `A` skipped, so it only builds the few nodes that the cache
does not cover. A refutation of that search is a proof (`decideSROIQDCached_unsat`), so the
candidate is entailed. An open forest is grafted onto the cached model, with each skipped
witness pointing at the cached node of its class. The graft is accepted only when
`checkCBCanonicalModel` validates it against the module and its root holds `a` but not
`b`; the root's classes then refute every class missing from them.
-/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-- Module-level rules used by every role closure on a completion graph. -/
structure RoleClosureIndex where
  inclusions : Array (ObjectProperty × ObjectProperty)
  chains : Array (ObjectProperty × ObjectProperty × ObjectProperty)

def RoleClosureIndex.build (o : Ontology) : RoleClosureIndex := Id.run do
  -- Role inclusions `lhs ⊑ rhs` and binary chains `r₁ ∘ r₂ ⊑ s`.
  let mut incl : Array (ObjectProperty × ObjectProperty) := #[]
  let mut chains : Array (ObjectProperty × ObjectProperty × ObjectProperty) := #[]
  for ax in o do
    match ax with
    | .subObjectProperty r t => incl := incl.push (r, t)
    | .equivalentObjectProperties rs =>
      for r in rs do for t in rs do if r != t then incl := incl.push (r, t)
    | .inverseObjectProperties r t => incl := (incl.push (r, t.converse)).push (t, r.converse)
    | .symmetricObjectProperty r => incl := incl.push (r, r.converse)
    | .transitiveObjectProperty r => chains := chains.push (r, r, r)
    | .subObjectPropertyChain [r₁, r₂] t => chains := chains.push (r₁, r₂, t)
    | .subObjectPropertyChain [r] t => incl := incl.push (r, t)
    | _ => pure ()
  return ⟨incl, chains⟩

/-- Close the new suffix of `edges` using the module's prepared role rules.
    The model checker validates the resulting graph. -/
def RoleClosureIndex.close (idx : RoleClosureIndex) (edges : Array (IRI × Nat × Nat))
    (start : Nat) (cap : Nat := 200000) : Array (IRI × Nat × Nat) := Id.run do
  let orient := fun (r : ObjectProperty) (u v : Nat) =>
    match r with
    | .named q => (q, u, v)
    | .inverse q => (q, v, u)
  let mut set : Std.HashSet (IRI × Nat × Nat) := {}
  let mut outA : Std.HashMap (IRI × Nat) (Array Nat) := {}
  let mut inA : Std.HashMap (IRI × Nat) (Array Nat) := {}
  for (q, u, v) in edges do
    set := set.insert (q, u, v)
    outA := outA.alter (q, u) (fun o => some ((o.getD #[]).push v))
    inA := inA.alter (q, v) (fun o => some ((o.getD #[]).push u))
  -- Successors of `u` along the property expression `r`.
  let succ : Std.HashMap (IRI × Nat) (Array Nat) → Std.HashMap (IRI × Nat) (Array Nat) →
      ObjectProperty → Nat → Array Nat := fun outA inA r u =>
    match r with
    | .named q => outA.getD (q, u) #[]
    | .inverse q => inA.getD (q, u) #[]
  let pred : Std.HashMap (IRI × Nat) (Array Nat) → Std.HashMap (IRI × Nat) (Array Nat) →
      ObjectProperty → Nat → Array Nat := fun outA inA r u =>
    match r with
    | .named q => inA.getD (q, u) #[]
    | .inverse q => outA.getD (q, u) #[]
  let mut out := edges
  let mut queue := (edges.extract start edges.size).toList
  let mut added := 0
  while !queue.isEmpty && added < cap do
    let (q, u, v) := queue.head!
    queue := queue.tail!
    let mut fresh : Array (IRI × Nat × Nat) := #[]
    -- `e` holds as the expression `r` from `a` to `b` when `r` matches its orientation.
    let views : List (ObjectProperty × Nat × Nat) := [(.named q, u, v), (.inverse q, v, u)]
    for (r, a, b) in views do
      for (l, t) in idx.inclusions do
        if l == r then fresh := fresh.push (orient t a b)
      for (r₁, r₂, t) in idx.chains do
        if r₁ == r then
          for c in succ outA inA r₂ b do fresh := fresh.push (orient t a c)
        if r₂ == r then
          for z in pred outA inA r₁ a do fresh := fresh.push (orient t z b)
    for e in fresh do
      if !set.contains e then
        set := set.insert e
        let (q', u', v') := e
        outA := outA.alter (q', u') (fun o => some ((o.getD #[]).push v'))
        inA := inA.alter (q', v') (fun o => some ((o.getD #[]).push u'))
        out := out.push e
        queue := e :: queue
        added := added + 1
  return out

/-- Close `newEdges` under the role inclusions and binary chains of `idx`, over the graph
    `base` plus the new edges. Only new edges are hashed; `base`'s sorted adjacency answers
    membership and neighbour queries, so the cost follows the change, not `base`'s size.
    Returns the new edges with their consequences. Untrusted: the model checker decides. -/
def RoleClosureIndex.closeOver (idx : RoleClosureIndex) (base : CBCanonicalModel)
    (newEdges : Array (IRI × Nat × Nat)) (cap : Nat := 200000) : Array (IRI × Nat × Nat) := Id.run do
  let orient := fun (r : ObjectProperty) (u v : Nat) =>
    match r with
    | .named q => (q, u, v)
    | .inverse q => (q, v, u)
  let inBase := fun (e : IRI × Nat × Nat) =>
    let (q, u, v) := e
    u < base.numNodes && binSearchContains (base.outNeighbors q u) v
  let mut set : Std.HashSet (IRI × Nat × Nat) := {}
  let mut outA : Std.HashMap (IRI × Nat) (Array Nat) := {}
  let mut inA : Std.HashMap (IRI × Nat) (Array Nat) := {}
  let mut out : Array (IRI × Nat × Nat) := #[]
  for e in newEdges do
    if !set.contains e then
      set := set.insert e
      let (q, u, v) := e
      outA := outA.alter (q, u) (fun o => some ((o.getD #[]).push v))
      inA := inA.alter (q, v) (fun o => some ((o.getD #[]).push u))
      out := out.push e
  let succ := fun (outA inA : Std.HashMap (IRI × Nat) (Array Nat)) (r : ObjectProperty) (u : Nat) => (show Array Nat from
    match r with
    | .named q => (if u < base.numNodes then base.outNeighbors q u else #[]) ++ outA.getD (q, u) #[]
    | .inverse q => (if u < base.numNodes then base.inNeighbors q u else #[]) ++ inA.getD (q, u) #[])
  let pred := fun (outA inA : Std.HashMap (IRI × Nat) (Array Nat)) (r : ObjectProperty) (u : Nat) => (show Array Nat from
    match r with
    | .named q => (if u < base.numNodes then base.inNeighbors q u else #[]) ++ inA.getD (q, u) #[]
    | .inverse q => (if u < base.numNodes then base.outNeighbors q u else #[]) ++ outA.getD (q, u) #[])
  let mut queue := out.toList
  let mut added := 0
  while !queue.isEmpty && added < cap do
    let (q, u, v) := queue.head!
    queue := queue.tail!
    let mut fresh : Array (IRI × Nat × Nat) := #[]
    let views : List (ObjectProperty × Nat × Nat) := [(.named q, u, v), (.inverse q, v, u)]
    for (r, a, b) in views do
      for (l, t) in idx.inclusions do
        if l == r then fresh := fresh.push (orient t a b)
      for (r₁, r₂, t) in idx.chains do
        if r₁ == r then
          for c in succ outA inA r₂ b do fresh := fresh.push (orient t a c)
        if r₂ == r then
          for z in pred outA inA r₁ a do fresh := fresh.push (orient t z b)
    for e in fresh do
      if !set.contains e && !inBase e then
        set := set.insert e
        let (q', u', v') := e
        outA := outA.alter (q', u') (fun o => some ((o.getD #[]).push v'))
        inA := inA.alter (q', v') (fun o => some ((o.getD #[]).push u'))
        out := out.push e
        queue := e :: queue
        added := added + 1
  return out

/-- Close edges when a prepared role index is unavailable. -/
def closeRoleEdges (o : Ontology) (edges : Array (IRI × Nat × Nat)) (start : Nat)
    (cap : Nat := 200000) : Array (IRI × Nat × Nat) :=
  (RoleClosureIndex.build o).close edges start cap

/-- Graft the kept nodes of an open forest onto `m`. Returns the combined model and the
    index of the forest root. Only the witnesses that `skip` left unexpanded in the final
    forest point at cached nodes; the others have real successors in the forest. -/
private def graftOpenForestWithIndex (roles : RoleClosureIndex) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (b : BlockedForest) (skip : Nat → List Concept → Sabrina.ALC.OrientedRole → Concept → Bool) :
    CBCanonicalModel × Nat := Id.run do
  let base := m.numNodes
  let nodes := List.finRange (b.size + 1)
  let mut index : Array (Option Nat) := Array.replicate (b.size + 1) none
  let mut next := base
  for x in nodes do
    if b.foldKeeps x then
      index := index.set! x.val (some next)
      next := next + 1
  let world := fun (x : b.Node) => index[x.val]!
  let mut nc := m.nodeClasses
  let mut edges : Array (IRI × Nat × Nat) := #[]
  for x in nodes do
    if let some wx := world x then
      let mut cls : Std.HashSet IRI := {}
      let ls := b.labels x
      for c in ls do
        match c with
        | .lit a true => cls := cls.insert a
        | .some (r, inv) (.lit a true) =>
          if let some w := witnessFor wmap a (r, inv) then
            if skip (b.depth x) ls (r, inv) (.lit a true) then
              edges := edges.push (if inv then (r, w, wx) else (r, wx, w))
        | _ => pure ()
      nc := nc.push cls
      for r in b.loops x do edges := edges.push (r, wx, wx)
      for (r, y) in b.toRoot x do
        if let some wy := world y then
          edges := edges.push (if r.2 then (r.1, wy, wx) else (r.1, wx, wy))
  for c in nodes do
    if !b.isRoot c then
      let x := b.parent c
      if b.foldKeeps x then
        if let (some wx, some wc) := (world x, world (b.target c)) then
          for r in b.down c do edges := edges.push (r, wx, wc)
          for r in b.up c do edges := edges.push (r, wc, wx)
  for (r, x, y) in b.rootEdges do
    if let (some wx, some wy) := (world x, world y) then
      edges := edges.push (r, wx, wy)
  return (extendCBModel m nc (roles.closeOver m edges) 0, (world 0).getD base)

def graftOpenForest (o : Ontology) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (b : BlockedForest) (skip : Nat → List Concept → Sabrina.ALC.OrientedRole → Concept → Bool) :
    CBCanonicalModel × Nat :=
  graftOpenForestWithIndex (RoleClosureIndex.build o) m wmap b skip

/-- Reflexive-transitive super-roles of every oriented role, from the role axioms of `o`. -/
def superRoles (o : Ontology) : Std.HashMap (IRI × Bool) (Std.HashSet (IRI × Bool)) := Id.run do
  let ori : ObjectProperty → IRI × Bool := fun
    | .named q => (q, false)
    | .inverse q => (q, true)
  let mut up : Std.HashMap (IRI × Bool) (Array (IRI × Bool)) := {}
  let add := fun (up : Std.HashMap (IRI × Bool) (Array (IRI × Bool))) (l t : IRI × Bool) =>
    let up := up.alter l (fun o => some ((o.getD #[]).push t))
    let lc := (l.1, !l.2)
    up.alter lc (fun o => some ((o.getD #[]).push (t.1, !t.2)))
  let mut names : Std.HashSet IRI := {}
  for ax in o do
    match ax with
    | .subObjectProperty r t => up := add up (ori r) (ori t)
    | .subObjectPropertyChain [r] t => up := add up (ori r) (ori t)
    | .equivalentObjectProperties rs =>
      for r in rs do for t in rs do if r != t then up := add up (ori r) (ori t)
    | .inverseObjectProperties r t =>
      up := add (add up (ori r) (ori t.converse)) (ori t) (ori r.converse)
    | .symmetricObjectProperty r => up := add up (ori r) (ori r.converse)
    | _ => pure ()
  for (l, ts) in up.toList do
    names := names.insert l.1
    for t in ts do names := names.insert t.1
  let mut out : Std.HashMap (IRI × Bool) (Std.HashSet (IRI × Bool)) := {}
  for q in names.toList do
    for o' in [false, true] do
      let mut seen : Std.HashSet (IRI × Bool) := {}
      let mut stack := [(q, o')]
      while !stack.isEmpty do
        let x := stack.head!
        stack := stack.tail!
        if seen.contains x then continue
        seen := seen.insert x
        for y in up.getD x #[] do stack := y :: stack
      out := out.insert (q, o') seen
  return out

/-- A compact projection of a world in a checked module model. The witness is erased,
    so retaining traversal evidence does not retain the full completion graph. -/
structure CheckedCompletionRoot (mod : Ontology) where
  labels : List IRI
  checked : ∃ (m : CBCanonicalModel) (x : Nat) (hx : x < m.numNodes),
    (∀ dm : DatatypeMap, satisfies (m.toInterpretation dm (Nat.zero_lt_of_lt hx)) mod) ∧
    (m.nodeClasses.getD x {}).toList = labels

/-- A root of a model accepted by the full checker. -/
def CheckedCompletionRoot.ofChecked (m : CBCanonicalModel) (x : Nat)
    (hx : x < m.numNodes) (h : checkCBCanonicalModel mod m workers = true) :
    CheckedCompletionRoot mod :=
  ⟨(m.nodeClasses.getD x {}).toList, ⟨m, x, hx, fun dm => by
    obtain ⟨_, hs⟩ := checkCBCanonicalModel_sound (dm := dm) h
    exact hs, rfl⟩⟩

/-- A root of an extension of a checked base, accepted by the incremental checker. -/
def CheckedCompletionRoot.ofExtension {base g : CBCanonicalModel} (x : Nat)
    (hx : x < g.numNodes) (hbase : checkCBCanonicalModel mod base w = true) {ix : AxIndex}
    (h : checkCBExtension mod base g workers ix = true) : CheckedCompletionRoot mod :=
  ⟨(g.nodeClasses.getD x {}).toList, ⟨g, x, hx, fun dm => by
    obtain ⟨_, hs⟩ := checkCBExtension_sound (dm := dm) hbase h
    exact hs, rfl⟩⟩

/-- Accept a root of `g`, an extension of `m`: incrementally when `m` is known to be checked
    (`base?`), in full otherwise. -/
def CheckedCompletionRoot.accept? (m g : CBCanonicalModel) (x : Nat) (numWorkers : Nat)
    (base? : Option (PLift (checkCBCanonicalModel mod m 1 = true)))
    (prep? : Option (ExtPrep mod) := none) :
    Option (CheckedCompletionRoot mod) :=
  if hx : x < g.numNodes then
    match base? with
    | some hb =>
      -- With the per-ontology preparation, a check costs time in proportion to the change.
      let viaPrep : Option (CheckedCompletionRoot mod) := match prep? with
        | some prep =>
          if h : checkCBExtensionPrep prep m g = true then
            some (ofExtension (workers := 1) (ix := prep.ix) x hx hb.down (checkCBExtension_of_prep prep h))
          else none
        | none => none
      if let some root := viaPrep then some root
      else if h : checkCBExtension mod m g numWorkers = true then some (ofExtension x hx hb.down h)
      -- The incremental check assumes adjacency only grows; a repair that merges witnesses
      -- can remove edges, so such extensions get the full check.
      -- When adjacency only grew, the incremental check is exact: what it rejects the full
      -- check rejects too. Only extensions whose repair removed edges need the full check.
      else if adjExtValid m g then none
      else if h : checkCBCanonicalModel mod g numWorkers = true then some (ofChecked g x hx h)
      else none
    | none =>
      if h : checkCBCanonicalModel mod g numWorkers = true then some (ofChecked g x hx h)
      else none
  else none

/-- Outcome of a cached exact check of `a ⊑ b` against the module `mod`. -/
inductive CachedPairOutcome (mod : Ontology) where
  /-- The cached search refuted `a ⊓ ¬b`: the candidate is entailed. -/
  | entailed
  /-- A checked model of `mod` has a world holding exactly these named classes, `a`
      among them and `b` not. -/
  | refuted (root : CheckedCompletionRoot mod)
  | unknown

private partial def exprConjuncts : ClassExpr → List ClassExpr
  | .intersection l r => exprConjuncts l ++ exprConjuncts r
  | e => [e]

/-- Module-level rules and saturation results reused by each forest graft. -/
structure ForestClosureIndex where
  rules : Array (ClassExpr × IRI)
  superclasses : Std.HashMap IRI (Array IRI)
  existentials : Std.HashMap IRI (Array (ObjectProperty × IRI))

def ForestClosureIndex.build (o : Ontology) (subs : List (IRI × IRI)) : ForestClosureIndex :=
  Id.run do
    let mut rules : Array (ClassExpr × IRI) := #[]
    for ax in o do
      match ax with
      | .subClassOf lhs (.named x) => rules := rules.push (lhs, x)
      | .equivalentClasses [.named x, rhs] | .equivalentClasses [rhs, .named x] =>
        rules := rules.push (rhs, x)
      | _ => pure ()
    let mut supOf : Std.HashMap IRI (Array IRI) := {}
    for (x, y) in subs do supOf := supOf.alter x (fun o => some ((o.getD #[]).push y))
    -- Told existentials `X ⊑ ∃r.Y` (also inside conjunctions and definitions).
    let mut exOf : Std.HashMap IRI (Array (ObjectProperty × IRI)) := {}
    for ax in o do
      let pair? : Option (IRI × ClassExpr) := match ax with
        | .subClassOf (.named x) rhs => some (x, rhs)
        | .equivalentClasses [.named x, rhs] | .equivalentClasses [rhs, .named x] => some (x, rhs)
        | _ => none
      if let some (x, rhs) := pair? then
        for e in exprConjuncts rhs do
          if let .objectSome r (.named y) := e then
            exOf := exOf.alter x (fun o => some ((o.getD #[]).push (r, y)))
    return ⟨rules, supOf, exOf⟩

/-- Apply the prepared inclusion rules and supply witnesses to the new nodes.
    The model checker validates the resulting graph. -/
def ForestClosureIndex.close (idx : ForestClosureIndex) (roles : RoleClosureIndex)
    (g : CBCanonicalModel) (wmap : Std.HashMap IRI Nat) (base : Nat) (rounds : Nat := 8) :
    CBCanonicalModel := Id.run do
  let mut cur := g
  for _ in [0:rounds] do
    let mut nc := cur.nodeClasses
    let mut changed := false
    let mut edges : Array (IRI × Nat × Nat) := #[]
    for u in [base:cur.numNodes] do
      for (lhs, x) in idx.rules do
        if !(nc[u]!).contains x && evalClassExpr cur u lhs == some true then
          let mut cls := (nc[u]!).insert x
          for y in idx.superclasses.getD x #[] do
            cls := cls.insert y
          nc := nc.set! u cls
          changed := true
          -- Give the new classes their told witnesses, at the cached nodes of the fillers.
          for z in x :: (idx.superclasses.getD x #[]).toList do
            for (r, y) in idx.existentials.getD z #[] do
              let ro := match r with | .named q => (q, false) | .inverse q => (q, true)
              if let some w := witnessFor wmap y ro then
                edges := edges.push (match r with
                  | .named q => (q, u, w)
                  | .inverse q => (q, w, u))
    if !changed then break
    cur := extendCBModel cur nc (roles.closeOver cur edges) 0 (List.range' base (cur.numNodes - base))
  return cur

/-- Close a graft when prepared inclusion and role indexes are unavailable. -/
def closeForestInclusions (o : Ontology) (subs : List (IRI × IRI)) (g : CBCanonicalModel)
    (wmap : Std.HashMap IRI Nat) (base : Nat) (rounds : Nat := 8) : CBCanonicalModel :=
  (ForestClosureIndex.build o subs).close (RoleClosureIndex.build o) g wmap base rounds

/-- Transitive role names of `o`. -/
def transitiveRoles (o : Ontology) : Std.HashSet IRI :=
  o.foldl (init := {}) fun t ax =>
    match ax with
    | .transitiveObjectProperty (.named q) | .transitiveObjectProperty (.inverse q) => t.insert q
    | _ => t

private partial def conceptConjuncts : Concept → List Concept
  | .conj l r => conceptConjuncts l ++ conceptConjuncts r
  | c => [c]

/-- Lazily unfolded literal rules of a problem and what each cached witness sends back to
    its parent. `next x` lists the positive literals in `x ⊑ C`; `conj f` lists the absorbed
    triggers `others ⊓ f ⊑ y`; `back A` lists, for the cached node of `A`, the universals
    `∀s.F` with a literal filler that hold there (or, along a transitive `s` pointing back,
    at its `s`-successors). -/
structure BackIndex where
  next : Std.HashMap IRI (Array IRI)
  conj : Std.HashMap IRI (Array (Array IRI × IRI))
  back : Std.HashMap IRI (Array ((IRI × Bool) × IRI))

private def reachLits (next : Std.HashMap IRI (Array IRI)) (seen0 : Std.HashSet IRI)
    (start : List IRI) : Std.HashSet IRI := Id.run do
  let mut seen := seen0
  let mut stack := start
  while !stack.isEmpty do
    let x := stack.head!
    stack := stack.tail!
    if seen.contains x then continue
    seen := seen.insert x
    for y in next.getD x #[] do
      if !seen.contains y then stack := y :: stack
  return seen

/-- Close `pos` under the literal rules and the absorbed conjunctive triggers. -/
def BackIndex.close (ix : BackIndex) (pos : Std.HashSet IRI) (add : List IRI) (rounds : Nat := 6) :
    Std.HashSet IRI := Id.run do
  let mut cur := reachLits ix.next pos add
  for _ in [0:rounds] do
    let mut fresh : List IRI := []
    for f in cur do
      for (os, y) in ix.conj.getD f #[] do
        if !cur.contains y && os.all cur.contains then fresh := y :: fresh
    if fresh.isEmpty then break
    cur := reachLits ix.next cur fresh
  return cur

def backIndex (tbox : List Inclusion) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (trans : Std.HashSet IRI) : BackIndex := Id.run do
  let mut next : Std.HashMap IRI (Array IRI) := {}
  let mut direct : Std.HashMap IRI (Array ((IRI × Bool) × IRI)) := {}
  let mut conj : Std.HashMap IRI (Array (Array IRI × IRI)) := {}
  for q in tbox do
    match q.sub with
    | .lit x true =>
      for c in conceptConjuncts q.sup do
        match c with
        | .lit y true => next := next.alter x (fun o => some ((o.getD #[]).push y))
        | .all s (.lit f true) => direct := direct.alter x (fun o => some ((o.getD #[]).push (s, f)))
        | _ => pure ()
    | sub@(.conj _ _) =>
      let parts := (conceptConjuncts sub).filter (· != .top)
      let names := parts.filterMap fun | .lit y true => some y | _ => none
      if names.length == parts.length then
        if let .lit y true := q.sup then
          for f in names do
            conj := conj.alter f (fun o => some ((o.getD #[]).push ((names.filter (· != f)).toArray, y)))
    | _ => pure ()
  let univAt := fun (u : Nat) (extra : List IRI) =>
    (reachLits next {} (extra ++ (m.nodeClasses.getD u {}).toList)).toList.foldl
      (fun acc x => acc ++ direct.getD x #[]) #[]
  let mut back : Std.HashMap IRI (Array ((IRI × Bool) × IRI)) := {}
  for (a, w) in wmap.toList do
    let mut us := univAt w [a]
    for q in trans do
      for y in m.outNeighbors q w do
        us := us ++ (univAt y []).filter (·.1 == (q, true))
      for y in m.inNeighbors q w do
        us := us ++ (univAt y []).filter (·.1 == (q, false))
    let mut seenU : Std.HashSet ((IRI × Bool) × IRI) := {}
    let mut es : Array ((IRI × Bool) × IRI) := #[]
    for u in us do
      if !seenU.contains u then
        seenU := seenU.insert u
        es := es.push u
    if !es.isEmpty then back := back.insert a es
  return { next, conj, back }

/-- Which witnesses the cached search reuses. The cached node of a witness `∃r.A` is reused,
    from depth `minDepth` on, only when it is compatible with the node: it already meets
    every universal `∀s.D` there with `r ⊑ s` (and for a transitive `s` its `s`-successors
    too), it does not count towards an at-most restriction `≤n s.D` there, and what it sends back along the converse of `r` does not unfold, with the
    node's positive literals, to a literal negated there. Otherwise the witness is
    expanded exactly, so the tableau sees the conflict. Only a heuristic: an open forest
    is still checked after grafting, and refutations are proofs whatever is skipped. -/
def cachedSkip (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat) (trans : Std.HashSet IRI)
    (ups : Std.HashMap (IRI × Bool) (Std.HashSet (IRI × Bool))) (ix : BackIndex)
    (minDepth : Nat) (countMax : Bool := true) :
    Nat → List Concept → Sabrina.ALC.OrientedRole → Concept → Bool :=
  let holds := fun (u : Nat) (y : IRI) => (m.nodeClasses.getD u {}).contains y
  let compatible := fun (w : Nat) ((q, o) : IRI × Bool) (d : Concept) =>
    let succ := if o then m.inNeighbors q w else m.outNeighbors q w
    let deep := trans.contains q
    match d with
    | .top => true
    | .lit y false => !holds w y && (!deep || succ.all (!holds · y))
    | .lit y true => holds w y && (!deep || succ.all (holds · y))
    | _ => false
  -- Whether what the cached witness of `x` along `r` sends back to the node unfolds, with
  -- the node's positive literals, to a literal negated there.
  let backConflict := fun (ls : List Concept) (r : IRI × Bool) (x : IRI) =>
    let conv := (r.1, !r.2)
    let upc := ups.getD conv {}
    let fs := ((ix.back.getD x #[]).filter fun (t, _) => t == conv || upc.contains t).toList.map (·.2)
    if fs.isEmpty then false else
    let negs := ls.filterMap fun | .lit y false => some y | _ => none
    if negs.isEmpty then false else
    let pos : Std.HashSet IRI := ls.foldl (init := {}) fun s c =>
      match c with | .lit y true => s.insert y | _ => s
    negs.any (ix.close pos fs).contains
  fun d ls r c =>
    d ≥ minDepth && match c with
      | .lit x true => match witnessFor wmap x r with
        | some w =>
          let up := ups.getD r {}
          -- An at-most restriction on a super-role is left to the tableau whenever the
          -- cached node may count towards it.
          let mayCount := fun (e : Concept) => match e with
            | .lit y true => holds w y
            | .lit y false => !holds w y
            | _ => true
          let forward := ls.all fun
            | .all t e => if t == r || up.contains t then compatible w t e else true
            | .max _ t e => !countMax || !(t == r || up.contains t) || !mayCount e
            | _ => true
          forward && !backConflict ls r x
        | none => false
      | _ => false

/-- Deterministic preparation shared by cached queries on one module.
    Each query still builds its own root and checks the resulting model. -/
structure CachedQueryIndex (mod : Ontology) where
  normalized := Thunk.mk fun _ => Normalize.normalizeWithDefs (RoleAbsorption.absorbOntology mod)
  roles := Thunk.mk fun _ => RoleClosureIndex.build mod
  supers := Thunk.mk fun _ => superRoles mod
  transitive := Thunk.mk fun _ => transitiveRoles mod

def CachedQueryIndex.back (prep : CachedQueryIndex mod) (m : CBCanonicalModel)
    (wmap : Std.HashMap IRI Nat) : Option BackIndex :=
  prep.normalized.get.map fun (_, p) => backIndex p.tbox m wmap prep.transitive.get

/-- One cached attempt with witnesses reused from depth `minDepth` on. The root of an
    accepted graft holds `a` and, when `bs` is not empty, lacks at least one of `bs`. The
    witnesses come from the per-role copies of the cache, so a reused node is never shared
    along two roles whose converses can fire a definition there. -/
private def cachedPairAttempt (mod : Ontology) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (subs : List (IRI × IRI)) (a : IRI) (bs : List IRI) (numWorkers minDepth : Nat) (cnt : Problem)
    (trans : Std.HashSet IRI)
    (ups : Std.HashMap (IRI × Bool) (Std.HashSet (IRI × Bool)))
    (ix : BackIndex) (roles : Thunk RoleClosureIndex) (forest : Thunk ForestClosureIndex)
    (fuel : Nat) (countMax : Bool)
    (base? : Option (PLift (checkCBCanonicalModel mod m 1 = true)))
    (prep? : Option (ExtPrep mod) := none) :
    CachedPairOutcome mod := Id.run do
  let skip := cachedSkip m wmap trans ups ix minDepth countMax
  match decideSROIQDCached? cnt skip fuel with
  | some none => return (if bs.length ≤ 1 then .entailed else .unknown)
  | some (some f) =>
    let roleIndex := roles.get
    let (g0, root) := graftOpenForestWithIndex roleIndex m wmap f skip
    let g := forest.get.close roleIndex g0 wmap m.numNodes
    let accept := fun (g : CBCanonicalModel) =>
      let rootCls := (g.nodeClasses.getD root {})
      let avoids := bs.isEmpty || bs.any (!rootCls.contains ·)
      -- With a checked base, only the region that sees the graft is rechecked.
      if rootCls.contains a && avoids then
        CheckedCompletionRoot.accept? m g root numWorkers base? prep?
      else none
    match accept g with
    | some cls => return .refuted cls
    | none =>
      -- The graft can miss what the cached nodes imply back at the forest nodes. One pass
      -- of the untrusted repair supplies those; the checker still decides.
      -- Repair only the fresh nodes against the checked base when possible: a global
      -- repair rebuilds the whole graph.
      let local? := match prep? with
        | some prep => (GraphSaturation.completeExt prep m g m.numNodes).bind (accept ·.val)
        | none => none
      match local? with
      | some cls => return .refuted cls
      | none =>
      match accept (repairCBCanonicalModel mod subs g wmap).1 with
      | some cls => return .refuted cls
      | none => return .unknown
  | none => return .unknown

/-- Cached exact check of `a ⊓ ¬b₁ ⊓ … ⊓ ¬bₙ` over `mod`, with the tableau guided by the
    checked cache `m`. -/
def CachedQueryIndex.check (prep : CachedQueryIndex mod) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (subs : List (IRI × IRI)) (a : IRI) (bs : List IRI) (numWorkers : Nat) (depths : List Nat)
    (fuel : Nat) (countMax : Bool := true)
    (forest : Thunk ForestClosureIndex := Thunk.mk fun _ => ForestClosureIndex.build mod subs)
    (back : Thunk (Option BackIndex) := Thunk.mk fun _ => prep.back m wmap)
    (base? : Option (PLift (checkCBCanonicalModel mod m 1 = true)) := none)
    (prep? : Option (ExtPrep mod) := none) :
    CachedPairOutcome mod := Id.run do
  let some (defs, p) := prep.normalized.get
    | return .unknown
  let query := fun (b : IRI) => match Normalize.queryToInclusions defs (.subClassOf (.named a) (.named b)) with
    | some [q] => some q
    | _ => none
  let some q0 := query (bs.headD nothing) | return .unknown
  let mut root := Concept.conj q0.sub q0.sup.dual
  for b in bs.drop 1 do
    let some q := query b | return .unknown
    root := .conj root q.sup.dual
  let cnt := { p with root := root }
  if !cnt.checkSimple then return .unknown
  let ups := prep.supers.get
  let trans := prep.transitive.get
  let some ix := back.get | return .unknown
  for d in depths do
    match cachedPairAttempt mod m wmap subs a bs numWorkers d cnt trans ups ix prep.roles forest fuel countMax base? prep? with
    | .unknown => pure ()
    | out => return out
  return .unknown

/-- Decide `a ⊑ b` over `mod` with the tableau guided by the checked cache `m`. -/
def cachedPairCheck (mod : Ontology) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (subs : List (IRI × IRI)) (a b : IRI) (numWorkers : Nat := 1) (depths : List Nat := [0])
    (fuel : Nat := 3000) (countMax : Bool := true) : CachedPairOutcome mod :=
  ({} : CachedQueryIndex mod).check m wmap subs a [b] numWorkers depths fuel countMax

/-- One test per class: a checked model of `a` alone over `mod`, built by the cached
    tableau. `refuted cls` gives the classes of an `a`-world, which refutes every candidate
    superclass missing from `cls`. `entailed` means that the cached search refuted `a`. -/
def cachedClassCheck (mod : Ontology) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (subs : List (IRI × IRI)) (a : IRI) (numWorkers : Nat := 1) (fuel : Nat := 3000) :
    CachedPairOutcome mod :=
  ({} : CachedQueryIndex mod).check m wmap subs a [] numWorkers [0] fuel

/-- One test for several candidates: a checked model of `a ⊓ ¬b₁ ⊓ … ⊓ ¬bₙ` over `mod`.
    `refuted cls` gives the classes of an `a`-world lacking at least one `bᵢ`; a refuted
    search proves nothing about a single candidate and is reported as `unknown`. -/
def cachedMultiCheck (mod : Ontology) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (subs : List (IRI × IRI)) (a : IRI) (bs : List IRI) (numWorkers : Nat := 1)
    (fuel : Nat := 3000) : CachedPairOutcome mod :=
  if bs.length < 2 then .unknown else ({} : CachedQueryIndex mod).check m wmap subs a bs numWorkers [0] fuel

end Sabrina.OWL2.HornCB
