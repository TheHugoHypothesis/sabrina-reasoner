import Sabrina.OWL2.FastCB.Canonical
import Sabrina.OWL2.SROIQD.Termination.ForestFold
import Sabrina.OWL2.SROIQD.Termination.ExtendedQueryDecision
import Sabrina.OWL2.RoleAbsorption

/-!
Saturation-guided exact completion for one subsumption candidate `a ⊑ b`.

The plain consequence-based model of the module, once repaired and checked, caches one
witness node per named class. The exact tableau then runs on `a ⊓ ¬b` with every witness
`∃R.A` for a cached named class `A` skipped, so it only builds the few nodes that the cache
does not cover. A refutation of that search is a proof (`decideSROIQDCached_unsat`), so the
candidate is entailed. An open forest is grafted onto the cached model, with each skipped
witness pointing at the cached node of its class. The graft is accepted only when
`checkCBCanonicalModel` validates it against the module and its root holds `a` but not
`b`; the root's classes then refute every class missing from them.
-/

namespace Sabrina.OWL2.FastCB

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-- Close `edges` under the role axioms of `o`, starting from the edges at indices `from`
    onward (the earlier ones are already closed). Untrusted: the model checker decides. -/
def closeRoleEdges (o : Ontology) (edges : Array (IRI × Nat × Nat)) (start : Nat)
    (cap : Nat := 200000) : Array (IRI × Nat × Nat) := Id.run do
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
  let orient := fun (r : ObjectProperty) (u v : Nat) =>
    match r with
    | .named q => (q, u, v)
    | .inverse q => (q, v, u)
  let mut set : Std.HashSet (IRI × Nat × Nat) := {}
  let mut outA : Std.HashMap (IRI × Nat) (Array Nat) := {}
  let mut inA : Std.HashMap (IRI × Nat) (Array Nat) := {}
  for (q, u, v) in edges do
    set := set.insert (q, u, v)
    outA := outA.insert (q, u) ((outA.getD (q, u) #[]).push v)
    inA := inA.insert (q, v) ((inA.getD (q, v) #[]).push u)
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
      for (l, t) in incl do
        if l == r then fresh := fresh.push (orient t a b)
      for (r₁, r₂, t) in chains do
        if r₁ == r then
          for c in succ outA inA r₂ b do fresh := fresh.push (orient t a c)
        if r₂ == r then
          for z in pred outA inA r₁ a do fresh := fresh.push (orient t z b)
    for e in fresh do
      if !set.contains e then
        set := set.insert e
        let (q', u', v') := e
        outA := outA.insert (q', u') ((outA.getD (q', u') #[]).push v')
        inA := inA.insert (q', v') ((inA.getD (q', v') #[]).push u')
        out := out.push e
        queue := e :: queue
        added := added + 1
  return out

/-- Graft the kept nodes of an open forest onto `m`. Returns the combined model and the
    index of the forest root. -/
def graftOpenForest (o : Ontology) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (b : BlockedForest) : CBCanonicalModel × Nat := Id.run do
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
  let mut edges := m.edgeList
  for x in nodes do
    if let some wx := world x then
      let mut cls : Std.HashSet IRI := {}
      for c in b.labels x do
        match c with
        | .lit a true => cls := cls.insert a
        | .some (r, inv) (.lit a true) =>
          if let some w := wmap[a]? then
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
  let start := m.edgeList.size
  return (mkCBModel nc (closeRoleEdges o edges start), (world 0).getD base)

/-- Outcome of a cached exact check of `a ⊑ b` against the module `mod`. -/
inductive CachedPairOutcome where
  /-- The cached search refuted `a ⊓ ¬b`: the candidate is entailed. -/
  | entailed
  /-- A checked model of `mod` has a world holding exactly these named classes, `a`
      among them and `b` not. -/
  | refuted (classes : List IRI)
  | unknown

/-- Forward closure on the grafted forest nodes (indices from `base`): when the left side of
    `lhs ⊑ X` or of a definition `X ≡ rhs` holds at a forest node, add `X` and its known
    superclasses there. Untrusted: the model checker decides. -/
def closeForestInclusions (o : Ontology) (subs : List (IRI × IRI)) (g : CBCanonicalModel)
    (wmap : Std.HashMap IRI Nat) (base : Nat) (rounds : Nat := 8) : CBCanonicalModel := Id.run do
  let mut rules : Array (ClassExpr × IRI) := #[]
  for ax in o do
    match ax with
    | .subClassOf lhs (.named x) => rules := rules.push (lhs, x)
    | .equivalentClasses [.named x, rhs] | .equivalentClasses [rhs, .named x] =>
      rules := rules.push (rhs, x)
    | _ => pure ()
  let mut supOf : Std.HashMap IRI (Array IRI) := {}
  for (x, y) in subs do supOf := supOf.insert x ((supOf.getD x #[]).push y)
  let mut edges := g.edgeList
  let mut cur := g
  for _ in [0:rounds] do
    let mut nc := cur.nodeClasses
    let mut changed := false
    let start := edges.size
    for u in [base:cur.numNodes] do
      for (lhs, x) in rules do
        if !(nc[u]!).contains x && evalClassExpr cur u lhs == some true then
          let mut cls := (nc[u]!).insert x
          for y in supOf.getD x #[] do cls := cls.insert y
          nc := nc.set! u cls
          changed := true
          -- Give the new class its witnesses: the outgoing edges of its cached node.
          if let some w := wmap[x]? then
            for (r, ys) in (g.outAdj.getD w {}).toList do
              for y in ys do edges := edges.push (r, u, y)
    if !changed then break
    edges := closeRoleEdges o edges start
    cur := mkCBModel nc edges
  return cur

/-- One cached attempt with witnesses reused from depth `minDepth` on. -/
private def cachedPairAttempt (mod : Ontology) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (subs : List (IRI × IRI)) (a b : IRI) (numWorkers minDepth : Nat) (cnt : Problem) :
    CachedPairOutcome := Id.run do
  let skip : Nat → Concept → Bool := fun d c =>
    d ≥ minDepth && match c with
      | .lit x true => wmap.contains x
      | _ => false
  match decideSROIQDCached? cnt skip with
  | some none => return .entailed
  | some (some f) =>
    let (g0, root) := graftOpenForest mod m wmap f
    let g := closeForestInclusions mod subs g0 wmap m.numNodes
    let accept := fun (g : CBCanonicalModel) =>
      let rootCls := (g.nodeClasses.getD root {})
      if rootCls.contains a && !rootCls.contains b && checkCBCanonicalModel mod g numWorkers then
        some rootCls.toList
      else none
    match accept g with
    | some cls => return .refuted cls
    | none =>
      -- The graft can miss what the cached nodes imply back at the forest nodes. One pass
      -- of the untrusted repair supplies those; the checker still decides.
      let (g', _) := repairCBCanonicalModel mod subs g wmap
      match accept g' with
      | some cls => return .refuted cls
      | none => return .unknown
  | none => return .unknown

/-- Decide `a ⊑ b` over `mod` with the tableau guided by the checked cache `m`. Witnesses
    are first reused everywhere; if that graft fails the check, the root's direct successors
    are expanded exactly, so what they send back to the root is reasoned about. -/
def cachedPairCheck (mod : Ontology) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (subs : List (IRI × IRI)) (a b : IRI) (numWorkers : Nat := 1) (depths : List Nat := [0, 1]) :
    CachedPairOutcome := Id.run do
  let some (defs, p) := Normalize.normalizeWithDefs (RoleAbsorption.absorbOntology mod)
    | return .unknown
  let some [q] := Normalize.queryToInclusions defs (.subClassOf (.named a) (.named b))
    | return .unknown
  let cnt := counterProblem p q
  if !cnt.checkSimple then return .unknown
  for d in depths do
    match cachedPairAttempt mod m wmap subs a b numWorkers d cnt with
    | .unknown => pure ()
    | out => return out
  return .unknown

end Sabrina.OWL2.FastCB
