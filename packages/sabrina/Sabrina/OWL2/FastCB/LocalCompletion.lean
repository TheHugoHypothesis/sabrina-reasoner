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
        outA := outA.alter (q', u') (fun o => some ((o.getD #[]).push v'))
        inA := inA.alter (q', v') (fun o => some ((o.getD #[]).push u'))
        out := out.push e
        queue := e :: queue
        added := added + 1
  return out

/-- Graft the kept nodes of an open forest onto `m`. Returns the combined model and the
    index of the forest root. Only the witnesses that `skip` left unexpanded in the final
    forest point at cached nodes; the others have real successors in the forest. -/
def graftOpenForest (o : Ontology) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (b : BlockedForest) (skip : Nat → List Concept → Sabrina.ALC.OrientedRole → Concept → Bool) :
    CBCanonicalModel × Nat × Array (Nat × IRI) := Id.run do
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
  let mut reused : Array (Nat × IRI) := #[]
  for x in nodes do
    if let some wx := world x then
      let mut cls : Std.HashSet IRI := {}
      let ls := b.labels x
      for c in ls do
        match c with
        | .lit a true => cls := cls.insert a
        | .some (r, inv) (.lit a true) =>
          if let some w := wmap[a]? then
            if skip (b.depth x) ls (r, inv) (.lit a true) then
              edges := edges.push (if inv then (r, w, wx) else (r, wx, w))
              reused := reused.push (wx, a)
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
  return (mkCBModel nc (closeRoleEdges o edges start), (world 0).getD base, reused)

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

/-- Outcome of a cached exact check of `a ⊑ b` against the module `mod`. -/
inductive CachedPairOutcome where
  /-- The cached search refuted `a ⊓ ¬b`: the candidate is entailed. -/
  | entailed
  /-- A checked model of `mod` has a world holding exactly these named classes, `a`
      among them and `b` not. -/
  | refuted (classes : List IRI)
  | unknown

private partial def exprConjuncts : ClassExpr → List ClassExpr
  | .intersection l r => exprConjuncts l ++ exprConjuncts r
  | e => [e]

/-- Forward closure on the grafted forest nodes (indices from `base`): when the left side of
    `lhs ⊑ X` or of a definition `X ≡ rhs` holds at a forest node, add `X` and its known
    superclasses there, with an edge to the cached witness of each told existential of
    those classes. Untrusted: the model checker decides. -/
def closeForestInclusions (o : Ontology) (subs : List (IRI × IRI)) (g : CBCanonicalModel)
    (wmap : Std.HashMap IRI Nat) (base : Nat) (rounds : Nat := 8) :
    CBCanonicalModel × Array (Nat × IRI × List IRI × List IRI) := Id.run do
  let rec fillers (acc : List IRI) : ClassExpr → List IRI
    | .objectSome _ (.named y) => y :: acc
    | .objectSome _ f | .objectMin _ _ f => fillers acc f
    | .intersection a b | .union a b => fillers (fillers acc a) b
    | _ => acc
  let rec named (acc : List IRI) : ClassExpr → List IRI
    | .named y => y :: acc
    | .intersection a b => named (named acc a) b
    | _ => acc
  let mut fired : Array (Nat × IRI × List IRI × List IRI) := #[]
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
  let mut edges := g.edgeList
  let mut cur := g
  for _ in [0:rounds] do
    let mut nc := cur.nodeClasses
    let mut changed := false
    let start := edges.size
    for u in [base:cur.numNodes] do
      for (lhs, x) in rules do
        if !(nc[u]!).contains x && evalClassExpr cur u lhs == some true then
          fired := fired.push (u, x, named [] lhs, fillers [] lhs)
          let mut cls := (nc[u]!).insert x
          for y in supOf.getD x #[] do
            if !cls.contains y then fired := fired.push (u, y, [x], [])
            cls := cls.insert y
          nc := nc.set! u cls
          changed := true
          -- Give the new classes their told witnesses, at the cached nodes of the fillers.
          for z in x :: (supOf.getD x #[]).toList do
            for (r, y) in exOf.getD z #[] do
              if let some w := wmap[y]? then
                edges := edges.push (match r with
                  | .named q => (q, u, w)
                  | .inverse q => (q, w, u))
    if !changed then break
    edges := closeRoleEdges o edges start
    cur := mkCBModel nc edges
  return (cur, fired)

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

def backIndex (p : Problem) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (trans : Std.HashSet IRI) : BackIndex := Id.run do
  let mut next : Std.HashMap IRI (Array IRI) := {}
  let mut direct : Std.HashMap IRI (Array ((IRI × Bool) × IRI)) := {}
  let mut conj : Std.HashMap IRI (Array (Array IRI × IRI)) := {}
  for q in p.tbox do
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

/-- Named fillers `Y` of existentials `∃r.Y` inside left-hand sides of inclusions and
    definitions. Reusing the cached witness of such a `Y` can make a left-hand side true at
    the forest node after the graft, through a `∀r.¬Y` the tableau chose because the reused
    successor was invisible to it (on Uberon, `∃part_of.manus` fired manual-bone definitions
    at a tarsal-bone node). -/
def triggerFillers (o : Ontology) : Std.HashSet IRI := Id.run do
  let rec go (acc : Std.HashSet IRI) : ClassExpr → Std.HashSet IRI
    | .objectSome _ (.named y) => acc.insert y
    | .objectSome _ f | .objectMin _ _ f => go acc f
    | .intersection a b | .union a b => go (go acc a) b
    | _ => acc
  let mut out : Std.HashSet IRI := {}
  for ax in o do
    match ax with
    | .subClassOf lhs _ => out := go out lhs
    | .equivalentClasses cs => for c in cs do out := go out c
    | _ => pure ()
  return out

/-- Fillers to stop reusing after a failed graft, as `(node, filler)` pairs. Start from the
    classes of the violated axioms at each violating node (and from `seeds`), follow the
    closure's provenance back through added classes, and keep the fillers of every firing on
    that chain. A filler that the closure itself added at a forest neighbour is followed to
    that neighbour. Firings that do not lead to a violated axiom keep their reuse. -/
def blameFillers (o : Ontology) (g0 g : CBCanonicalModel)
    (fired : Array (Nat × IRI × List IRI × List IRI)) (bad : Std.HashSet Nat)
    (seeds : List (Nat × List IRI) := []) (base : Nat := 0) : List (Nat × IRI) := Id.run do
  let mut byNode : Std.HashMap Nat (Array (IRI × List IRI × List IRI)) := {}
  for (u, x, ps, fs) in fired do
    byNode := byNode.alter u (fun o => some ((o.getD #[]).push (x, ps, fs)))
  let mut work : List (Nat × IRI) := []
  for (v, cs) in seeds do
    for c in cs do work := (v, c) :: work
  for u in bad.toList do
    for ax in o do
      let involved : List IRI := match ax with
        | .disjointClasses cs => cs.filterMap fun
            | .named c => if evalClassExpr g u (.named c) == some true then some c else none
            | _ => none
        | .equivalentClasses cs =>
          let vs := cs.map (evalClassExpr g u)
          if vs.any (· == some true) && vs.any (· != some true) then
            cs.filterMap fun | .named c => some c | _ => none
          else []
        | .subClassOf a b =>
          if evalClassExpr g u a == some true && evalClassExpr g u b != some true then
            (match a with | .named c => [c] | _ => [])
          else []
        | _ => []
      for c in involved do work := (u, c) :: work
  let mut seen : Std.HashSet (Nat × IRI) := {}
  let mut out : List (Nat × IRI) := []
  while !work.isEmpty do
    let (u, c) := work.head!
    work := work.tail!
    if seen.contains (u, c) then continue
    seen := seen.insert (u, c)
    let orig := g0.nodeClasses.getD u {}
    for (x, parents, fs) in byNode.getD u #[] do
      if x == c then
        for y in fs do
          out := (u, y) :: out
          -- The filler may hold at a forest neighbour only because the closure added it.
          for (_, vs) in (g.outAdj.getD u {}).toList do
            for v in vs do
              if v ≥ base && (g.nodeClasses.getD v {}).contains y &&
                  !(g0.nodeClasses.getD v {}).contains y then
                work := (v, y) :: work
        for q in parents do
          if !orig.contains q then work := (u, q) :: work
  return out.eraseDups

/-- Grafted (forest) nodes from `base` on where an inclusion, a definition, or a
    disjointness axiom of `o` fails. -/
def violatingForestNodes (o : Ontology) (g : CBCanonicalModel) (base : Nat) : Std.HashSet Nat := Id.run do
  let mut out : Std.HashSet Nat := {}
  for u in [base:g.numNodes] do
    let bad := o.any fun ax => match ax with
      | .subClassOf a b => evalClassExpr g u a == some true && evalClassExpr g u b != some true
      | .equivalentClasses cs =>
        let vs := cs.map (evalClassExpr g u)
        vs.any (· == some true) && vs.any (· != some true)
      | .disjointClasses cs => (cs.filter fun c => evalClassExpr g u c == some true).length ≥ 2
      | _ => false
    if bad then out := out.insert u
  return out

/-- Which witnesses the cached search reuses. The cached node of a witness `∃r.A` is reused,
    from depth `minDepth` on, only when it is compatible with the node: it already meets
    every universal `∀s.D` there with `r ⊑ s` (and for a transitive `s` its `s`-successors
    too), it does not count towards an at-most restriction `≤n s.D` there, and what it sends back along the converse of `r` does not unfold, with the
    node's positive literals, to a literal negated there. Otherwise the witness is
    expanded exactly, so the tableau sees the conflict. Only a heuristic: an open forest
    is still checked after grafting, and refutations are proofs whatever is skipped. -/
def cachedSkip (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat) (trans : Std.HashSet IRI)
    (ups : Std.HashMap (IRI × Bool) (Std.HashSet (IRI × Bool))) (ix : BackIndex)
    (minDepth : Nat) (countMax : Bool := true) (banned : Std.HashSet IRI := {}) :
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
      | .lit x true => match wmap[x]? with
        | some w =>
          if banned.contains x then false else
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

/-- One cached attempt with witnesses reused from depth `minDepth` on. The root of an
    accepted graft holds `a` and, when `bs` is not empty, lacks at least one of `bs`. A
    refutation of the search proves `a ⊑ b` only when `bs = [b]` (and `a ⊑ ⊥` when `bs = []`). -/
private def cachedPairAttempt (mod : Ontology) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (subs : List (IRI × IRI)) (a : IRI) (bs : List IRI) (numWorkers minDepth : Nat) (cnt : Problem)
    (trans : Std.HashSet IRI)
    (ups : Std.HashMap (IRI × Bool) (Std.HashSet (IRI × Bool)))
    (ix : BackIndex) (fuel : Nat) (countMax : Bool) (banned : Std.HashSet IRI := {})
    (triggers : Std.HashSet IRI := {}) :
    CachedPairOutcome × List IRI := Id.run do
  let skip := cachedSkip m wmap trans ups ix minDepth countMax banned
  match decideSROIQDCached? cnt skip fuel with
  | some none => return (if bs.length ≤ 1 then .entailed else .unknown, [])
  | some (some f) =>
    let (g0, root, reused) := graftOpenForest mod m wmap f skip
    let (g, fired) := closeForestInclusions mod subs g0 wmap m.numNodes
    let accept := fun (g : CBCanonicalModel) =>
      let rootCls := (g.nodeClasses.getD root {})
      let avoids := bs.isEmpty || bs.any (!rootCls.contains ·)
      if rootCls.contains a && avoids && checkCBCanonicalModel mod g numWorkers then
        some rootCls.toList
      else none
    match accept g with
    | some cls => return (.refuted cls, [])
    | none =>
      -- The graft can miss what the cached nodes imply back at the forest nodes. One pass
      -- of the untrusted repair supplies those; the checker still decides.
      let (g', _) := repairCBCanonicalModel mod subs g wmap
      match accept g' with
      | some cls => return (.refuted cls, [])
      | none =>
        -- Counterexample-guided: stop reusing the trigger fillers reused at violating nodes.
        let bad := violatingForestNodes mod g m.numNodes
        -- A root that ends up holding every candidate is blamed for them too: the closure
        -- added them through a reused witness the tableau did not see.
        let rootCls := g.nodeClasses.getD root {}
        let seeds := if !bs.isEmpty && bs.all rootCls.contains then [(root, bs)] else []
        let bad := seeds.foldl (fun acc (u, _) => acc.insert u) bad
        let blamed := blameFillers mod g0 g fired bad seeds m.numNodes
        let reusedAt : Std.HashSet (Nat × IRI) := reused.foldl (·.insert ·) {}
        let toBan := (blamed.filter fun (u, y) =>
          triggers.contains y && !banned.contains y && reusedAt.contains (u, y)).map (·.2)
        return (.unknown, toBan.eraseDups)
  | none => return (.unknown, [])

/-- Cached exact check of `a ⊓ ¬b₁ ⊓ … ⊓ ¬bₙ` over `mod`, with the tableau guided by the
    checked cache `m`. -/
private def cachedCheck (mod : Ontology) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (subs : List (IRI × IRI)) (a : IRI) (bs : List IRI) (numWorkers : Nat) (depths : List Nat)
    (fuel : Nat) (countMax : Bool := true) : CachedPairOutcome := Id.run do
  let some (defs, p) := Normalize.normalizeWithDefs (RoleAbsorption.absorbOntology mod)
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
  let ups := superRoles mod
  let trans := transitiveRoles mod
  let ix := backIndex cnt m wmap trans
  let triggers := triggerFillers mod
  for d in depths do
    let mut banned : Std.HashSet IRI := {}
    for _ in [0:3] do
      match cachedPairAttempt mod m wmap subs a bs numWorkers d cnt trans ups ix fuel countMax banned triggers with
      | (.unknown, []) => break
      | (.unknown, toBan) => banned := toBan.foldl (·.insert ·) banned
      | (out, _) => return out
  return .unknown

/-- Decide `a ⊑ b` over `mod` with the tableau guided by the checked cache `m`. -/
def cachedPairCheck (mod : Ontology) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (subs : List (IRI × IRI)) (a b : IRI) (numWorkers : Nat := 1) (depths : List Nat := [0])
    (fuel : Nat := 3000) (countMax : Bool := true) : CachedPairOutcome :=
  cachedCheck mod m wmap subs a [b] numWorkers depths fuel countMax

/-- One test per class: a checked model of `a` alone over `mod`, built by the cached
    tableau. `refuted cls` gives the classes of an `a`-world, which refutes every candidate
    superclass missing from `cls`. `entailed` means that the cached search refuted `a`. -/
def cachedClassCheck (mod : Ontology) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (subs : List (IRI × IRI)) (a : IRI) (numWorkers : Nat := 1) (fuel : Nat := 3000) :
    CachedPairOutcome :=
  cachedCheck mod m wmap subs a [] numWorkers [0] fuel

/-- One test for several candidates: a checked model of `a ⊓ ¬b₁ ⊓ … ⊓ ¬bₙ` over `mod`.
    `refuted cls` gives the classes of an `a`-world lacking at least one `bᵢ`; a refuted
    search proves nothing about a single candidate and is reported as `unknown`. -/
def cachedMultiCheck (mod : Ontology) (m : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (subs : List (IRI × IRI)) (a : IRI) (bs : List IRI) (numWorkers : Nat := 1)
    (fuel : Nat := 3000) : CachedPairOutcome :=
  if bs.length < 2 then .unknown else cachedCheck mod m wmap subs a bs numWorkers [0] fuel

end Sabrina.OWL2.FastCB
