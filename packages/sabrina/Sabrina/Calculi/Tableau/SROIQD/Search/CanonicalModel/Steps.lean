import Sabrina.Calculi.Tableau.SROIQD.Search.CanonicalModel.Env

/-! The steps that `tryCanonicalModel` repeats until its state is closed. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole)
open Sabrina.OWL2.Datatypes (Value decodeLiteral)

namespace CanonicalModel.State

/-! ### Labels -/

private def record (s : State) (x : Nat) (c : Concept) : State :=
  { s with labels := s.labels.insert x c, labelsByNode := consAt s.labelsByNode x c
           touched := s.touched.push x }

/-- Index the new label `d` of `x`, which is no conjunction, and draw what follows from it alone. -/
private def index (s : State) (st : StaticIndex p) (x : Nat) (d : Concept) : State :=
  match d with
  | .lit cls true =>
    let s := { s with classNodes := consAt s.classNodes cls x }
    if s.excludes st x d then s.clash x else s
  | .lit cls false => { s with negClassNodes := consAt s.negClassNodes cls x }
  | .nom ind true =>
    let key := indKey ind
    let s := match (s.nomNodes.getD key []).head? with
      | some y => { s with same := (min x y, max x y) :: s.same }
      | none => s
    { s with nomNodes := consAt s.nomNodes key x }
  | .some r body => { s with somes := s.somes.push (x, r, body) }
  | .min (n + 1) r body => { s with mins := s.mins.push (x, n + 1, r, body) }
  | .max n r body => { s with maxes := s.maxes.push (x, n, r, body) }
  | .all r body =>
    let s := { s with alls := consAt s.alls (r, x) body }
    (s.nbrs x r).foldl (·.pushNew · body) s
  | .disj a b => { s with disjs := s.disjs.push (x, a, b) }
  | .self r true => s.addEdge r.1 x x
  | .dataAll dp dr => s.addConstraint x dp dr
  | .dataSome dp _ | .dataMin _ dp _ => { s with dataNodes := consAt s.dataNodes dp x }
  | .dataValue dp l true => match decodeLiteral l with
    | some v => s.addValue dp x v
    | none => s
  | .dataValue dp l false => match decodeLiteral l with
    | some v => if s.negDataEdges.contains (dp, x, v) then s
                else { s with negDataEdges := (dp, x, v) :: s.negDataEdges }
    | none => s
  | _ => s

private def addLabel (s : State) (st : StaticIndex p) (x : Nat) (c : Concept) : State := Id.run do
  if c == .top || s.has x c then return s
  let mut s := { s.record x c with labelsChanged := true }
  for ⟨d, _⟩ in collectConjLeaves c do
    if d == .bottom || s.has x d.dual then s := s.clash x
    else if d == c then s := s.index st x d
    else if !s.has x d then s := (s.record x d).index st x d
  return s

/-- Add the pending labels. -/
def drain (s : State) (st : StaticIndex p) : State := Id.run do
  let mut s := s
  let mut i := 0
  while h : i < s.pending.size do
    let (x, c) := s.pending[i]
    s := s.addLabel st x c
    i := i + 1
  return { s with pending := #[] }

/-! ### Edges and axioms -/

private def walk (s : State) (x : Nat) : List OrientedRole → List Nat
  | [] => [x]
  | r :: rs => (s.nbrs x r).flatMap fun y => s.walk y rs

/-- The edges that reflexive roles, role inclusions and chains imply, in one round. -/
private def impliedEdges (s : State) (p : Problem) : Array (IRI × Nat × Nat) := Id.run do
  let mut new : Array (IRI × Nat × Nat) := #[]
  let add := fun (new : Array (IRI × Nat × Nat)) e => if s.edges.contains e then new else new.push e
  let from? := fun (r : OrientedRole) (e : Nat × Nat) => if r.2 then (e.2, e.1) else e
  for r in p.chars.reflexive do
    for x in s.nodes do new := add new (r, x, x)
  for (r, t) in p.rules do
    for e in s.edgesByRole.getD r.1 [] do new := add new (t.1, from? t (from? r e))
  for ch in p.chains do
    match ch.body with
    | [] => for x in s.nodes do new := add new (ch.head, x, x)
    | r :: rs =>
      for e in s.edgesByRole.getD r.1 [] do
        let (x, mid) := from? r e
        for y in s.walk mid rs do new := add new (ch.head, x, y)
  return new

/-- Close the edges under the role axioms. -/
def closeEdges (s : State) (p : Problem) : State := Id.run do
  let mut s := { s with labelsChanged := true }
  for _ in [:16] do
    s := (s.impliedEdges p).foldl (fun s (r, x, y) => s.addEdge r x y) { s with edgesChanged := false }
    if !s.edgesChanged then break
  return { s with edgesChanged := false }

/-- The nodes that changed, and those from which one can be reached by at most `reach` edges, with the
distance. Elsewhere no axiom applies that did not before. -/
private def affected (s : State) (reach : Nat) : Std.HashMap Nat Nat := Id.run do
  let mut near : Std.HashMap Nat Nat := {}
  let mut layer : List Nat := []
  for x in s.touched do
    if !near.contains x then
      near := near.insert x 0
      layer := x :: layer
  for d in [1:reach + 1] do
    let mut next : List Nat := []
    for x in layer do
      for y in s.adjacent.getD x [] do
        if !near.contains y then
          near := near.insert y d
          next := y :: next
    layer := next
  return near

/-- Those of `nodes` that are affected, each once, with the distance. -/
private def among [ForIn Id ρ Nat] (near : Std.HashMap Nat Nat) (nodes : ρ) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  let mut seen : Std.HashSet Nat := {}
  for x in nodes do
    if let some d := near[x]? then
      if !seen.contains x then
        seen := seen.insert x
        out := out.push (x, d)
  return out

/-- Apply the axiom `q` to those of `nodes` that satisfy its left side. -/
@[inline] private def fire (s : State) (q : Inclusion) (nodes : Array (Nat × Nat)) : State := Id.run do
  let hasSup := s.labels.lookup q.sup
  let reach := reachOf q.sub
  let mut s := s
  for (x, d) in nodes do
    if d ≤ reach && !hasSup x && s.triggered x q.sub then s := s.push x q.sup
  return s

/-- Apply the axioms of the TBox once, where something changed. -/
def applyAxioms (s : State) (env : Env p) : State := Id.run do
  let st := env.st
  let near := s.affected env.reach
  let mut s := { s with labelsChanged := false, touched := #[] }
  for ⟨(_, r, body), _⟩ in st.topAllGCIs do
    for (x, y) in s.edgesByRole.getD r.1 [] do s := s.pushNew (if r.2 then x else y) body
  for ⟨(q, n, r, _), _⟩ in st.topMaxGCIs do
    for (x, _) in among near (s.roleSources.getD r []) do
      if !s.has x q.sup && (s.nbrs x r).length ≥ n + 1 then s := s.push x q.sup
  let nodes := among near s.nodes
  for ⟨q, _⟩ in st.topOtherGCIs do
    let hasSup := s.labels.lookup q.sup
    for (x, _) in nodes do
      if !hasSup x then s := s.push x q.sup
  for (cls, nodes) in s.classNodes do
    if let some axioms := st.classGCIs[cls]? then
      let nodes := among near nodes
      for ⟨q, _⟩ in axioms do s := s.fire q nodes
  for (r, nodes) in s.roleSources do
    if let some axioms := st.roleGCIs[r]? then
      let nodes := among near nodes
      for ⟨q, _⟩ in axioms do s := s.fire q nodes
  for (ind, nodes) in s.nomNodes do
    if let some axioms := st.nomGCIs[ind]? then
      let nodes := among near nodes
      for ⟨q, _⟩ in axioms do s := s.fire q nodes
  for (dp, nodes) in s.dataNodes do
    if let some axioms := st.dataGCIs[dp]? then
      let nodes := among near nodes
      for ⟨q, _⟩ in axioms do s := s.fire q nodes
  for ⟨q, _⟩ in st.unanchoredGCIs do s := s.fire q nodes
  for (cls, nodes) in s.negClassNodes do
    if let some axioms := st.tboxBySup[Concept.lit cls true]? then
      let nodes := among near nodes
      for ⟨q, _⟩ in axioms do
        if let .lit _ true := q.sub then continue
        let dual := q.sub.dual
        for (x, _) in nodes do
          if !s.has x dual && s.holds x q.sub then s := s.push x dual
  return s

/-- Decide axioms with a negation or a universal on the left at the nodes that violate them. This comes last,
as more labels may still make the left side false. -/
def applyNegativeAxioms (s : State) (env : Env p) : State := Id.run do
  let mut s := s
  for q in env.negativeAxioms do
    let choice := Concept.disj q.sup q.sub.dual
    for x in s.nodes do
      if !s.has x q.sup && !s.has x choice && s.holds x q.sub && !s.holds x q.sup then s := s.push x choice
  return s

/-! ### Disjunctions -/

/-- As `triggered`, at a node whose labels would be `loc`. -/
private def triggeredWith (s : State) (loc : Std.HashSet Concept) (x : Nat) : Concept → Bool
  | .top => true
  | .bottom => false
  | .conj a b => s.triggeredWith loc x a && s.triggeredWith loc x b
  | .disj a b => s.triggeredWith loc x a || s.triggeredWith loc x b
  | .some r body => loc.contains (.some r body) || (s.nbrs x r).any fun y => s.triggered y body
  | c => loc.contains c

/-- Whether labels `loc` exclude `c`, also by a class that is disjoint with a superclass. -/
private def refutedBy (env : Env p) (loc : Std.HashSet Concept) : Concept → Bool
  | .bottom => true
  | .lit cls true => (env.ancestors.getD cls [cls]).any fun a =>
    loc.contains (.lit a false) ||
    (env.st.disjMap.getD a []).any fun ⟨(other, _), _⟩ => loc.contains (.lit other true)
  | c => loc.contains c.dual

/-- Whether `cand` can be added to `x` without a clash that shows at the node itself. This follows the axioms
of its classes and the disjunctions of the node. -/
def isSafe (s : State) (env : Env p) (x : Nat) (cand : Concept) : Bool := Id.run do
  if env.banned.contains (x, cand) then return false
  let mut loc : Std.HashSet Concept := {}
  let mut disjs : List (Concept × Concept) := []
  for c in s.labelsByNode.getD x [] do
    loc := loc.insert c
    if let .disj a b := c then disjs := (a, b) :: disjs
  let mut work : List Concept := [cand]
  for _ in [:64] do
    if work.isEmpty then break
    let mut next : List Concept := []
    for c in work do
      for ⟨d, _⟩ in collectConjLeaves c do
        if d == .bottom || loc.contains d.dual then return false
        if loc.contains d then continue
        loc := loc.insert d
        match d with
        | .disj a b => disjs := (a, b) :: disjs
        | .lit cls true =>
          if (env.st.disjMap.getD cls []).any fun ⟨(other, _), _⟩ => loc.contains (.lit other true) then
            return false
          for ⟨q, _⟩ in env.st.classGCIs.getD cls [] do
            if !loc.contains q.sup && s.triggeredWith loc x q.sub then next := q.sup :: next
        | .nom _ true => if !s.has x d then return false
        | .all r body => if (s.nbrs x r).any (s.has · body.dual) then return false
        | _ => pure ()
    if next.isEmpty then
      for (a, b) in disjs do
        let altsA := disjuncts a
        let altsB := disjuncts b
        if altsA.any (loc.contains ·) || altsB.any (loc.contains ·) then continue
        let refutedA := altsA.all (refutedBy env loc)
        let refutedB := altsB.all (refutedBy env loc)
        if refutedA && refutedB then return false
        else if refutedA && !loc.contains b then next := b :: next
        else if refutedB && !loc.contains a then next := a :: next
    work := next
  return true

/-- Whether disjunct `d` holds at `x` already, up to disjuncts of its filler. -/
private def alreadyHolds (s : State) (x : Nat) : Concept → Bool
  | .top => true
  | .some r body => (s.nbrs x r).any (s.knows · body)
  | .min n r body => ((s.nbrs x r).filter (s.knows · body)).length ≥ n
  | .self r true => s.edges.contains (r.1, x, x)
  | c => s.has x c

/-- Settle the open disjunctions: by the side that is left, or by a choice, at most one per node. -/
def resolveDisjunctions (s : State) (env : Env p) : State := Id.run do
  let mut s := s
  let mut chosenAt : Std.HashSet Nat := {}
  for (x, a, b) in s.disjs do
    if s.knows x a || s.knows x b then continue
    if s.has x a.dual then s := s.push x b
    else if s.has x b.dual then s := s.push x a
    else if s.excludes env.st x a then s := s.push x b
    else if s.excludes env.st x b then s := s.push x a
    else if !chosenAt.contains x then
      let alts := disjuncts (.disj a b)
      let choice? := (alts.find? fun d => s.alreadyHolds x d && s.isSafe env x d).orElse fun _ =>
        alts.find? (s.isSafe env x)
      match choice? with
      | some d =>
        chosenAt := chosenAt.insert x
        s := s.choose x d
      | none => s := s.clash x
  return s

/-! ### Witnesses -/

/-- A new node below `x` with label `c`, if there is room. -/
private def newNode? (s : State) (env : Env p) (x : Nat) (c : Concept) : Option (Nat × State) :=
  if s.nodes.size ≥ env.maxNodes then none
  else
    let w := s.nextNode
    some (w, { s with nextNode := w + 1, nodes := s.nodes.push w, parent := s.parent.insert w (x, c)
                      touched := s.touched.push w }.push w c)

/-- A node that must be the `r.body`-witness of `x`: an individual, a node that an earlier attempt merged with
the witness, or a neighbour where only one is allowed. -/
private def forcedWitness? (s : State) (env : Env p) (x : Nat) (r : OrientedRole) (body : Concept) : Option Nat :=
  let settledAt (x? : Option Nat) := env.settled[(x?, body)]?
  (settledAt (some x)).orElse fun _ => (settledAt none).orElse fun _ => (env.individualNode? body).orElse fun _ =>
    (env.boundedSupers.getD r []).findSome? fun sup => (s.nbrs x sup).head?

private def witnessSome (s : State) (env : Env p) (x : Nat) (r : OrientedRole) (body : Concept) :
    Option State := do
  if (s.nbrs x r).any (s.knows · body) then return s
  if let some w := s.forcedWitness? env x r body then return (s.push w body).link x r w
  if let some w := (env.limitedTo body).find? (s.isSafe env · body) then
    return (s.choose w body).link x r w
  if env.inverseBounded.contains r then
    let (w, s) ← s.newNode? env x body
    return s.link x r w
  let key := (r, body, (s.alls.getD (r, x) []).eraseDups)
  let second := env.irreflexive.contains r.1 && match s.witnesses[(key, false)]? with
    | some w => w == x || (s.nbrs w r).contains x
    | none => false
  match s.witnesses[(key, second)]? with
  | some w => return s.link x r w
  | none =>
    let (w, s) ← s.newNode? env x body
    return { s with witnesses := s.witnesses.insert (key, second) w }.link x r w

private def witnessMin (s : State) (env : Env p) (x need : Nat) (r : OrientedRole) (body : Concept) :
    Option State := do
  let mut s := s
  let present := ((s.nbrs x r).filter (s.knows · body)).length
  for _ in [:need - present] do
    match if need == 1 then s.forcedWitness? env x r body else none with
    | some w => s := (s.push w body).link x r w
    | none =>
      let (w, s') ← s.newNode? env x body
      s := s'.link x r w
  return s

/-- Pairs of neighbours that must be one node, because an at-most has no room for both and nothing keeps them
apart. A node is in one pair only. -/
def surplus (s : State) (env : Env p) : List (Nat × Nat) := Id.run do
  let mut pairs : List (Nat × Nat) := []
  let mut paired : Std.HashSet Nat := {}
  for (x, n, r, body) in s.maxes do
    let ys := (s.nbrs x r).filter (s.holds · body)
    if ys.length ≤ n then continue
    let free := ys.filter (!paired.contains ·)
    let together := fun a b => a < b && !env.apart.contains (a, b) &&
      !(s.labelsByNode.getD a []).any fun c => s.has b c.dual
    if let some (a, b) := free.findSome? fun a => (free.find? (together a)).map (a, ·) then
      pairs := (a, b) :: pairs
      paired := (paired.insert a).insert b
  return pairs

/-- Witness the existentials and at-leasts, or `none` if that takes too many nodes. -/
def addWitnesses (s : State) (env : Env p) : Option State := do
  let mut s := s
  for (x, r, body) in s.somes do s ← s.witnessSome env x r body
  for (x, need, r, body) in s.mins do s ← s.witnessMin env x need r body
  return s

end CanonicalModel.State

end Sabrina.OWL2.SROIQD
