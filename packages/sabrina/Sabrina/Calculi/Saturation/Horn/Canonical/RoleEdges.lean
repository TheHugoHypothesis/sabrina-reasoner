import Sabrina.Calculi.Saturation.Horn.Canonical.UnravelModel

/-! The role edges of a canonical model under construction, and their closure under role axioms. Models are
checked afterwards, so the closure may give up on very dense roles. -/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

/-- Push `v` onto the array of `k`. -/
@[inline] def pushAt [BEq K] [Hashable K] (m : Std.HashMap K (Array V)) (k : K) (v : V) : Std.HashMap K (Array V) :=
  m.alter k fun o => some ((o.getD #[]).push v)

/-- The axioms of an ontology that derive edges. -/
structure RoleSteps where
  subs : List (ObjectProperty × ObjectProperty) := []
  chains : List (List ObjectProperty × ObjectProperty) := []
  reflexive : List ObjectProperty := []
  /-- `(C, r)` for `C ⊑ ∃r.Self`. -/
  selfs : Array (IRI × IRI) := #[]

def RoleSteps.build (o : Ontology) : RoleSteps := Id.run do
  let mut s : RoleSteps := {}
  for ax in o do
    match ax with
    | .subObjectProperty r t => s := { s with subs := (r, t) :: s.subs }
    | .equivalentObjectProperties (r₀ :: rest) =>
      for r in rest do s := { s with subs := (r₀, r) :: (r, r₀) :: s.subs }
    | .inverseObjectProperties r t => s := { s with subs := (r, t.converse) :: (t, r.converse) :: s.subs }
    | .symmetricObjectProperty r => s := { s with subs := (r, r.converse) :: s.subs }
    | .transitiveObjectProperty r => s := { s with chains := ([r, r], r) :: s.chains }
    | .subObjectPropertyChain [] t | .reflexiveObjectProperty t => s := { s with reflexive := t :: s.reflexive }
    | .subObjectPropertyChain [r] t => s := { s with subs := (r, t) :: s.subs }
    | .subObjectPropertyChain rs t => s := { s with chains := (rs, t) :: s.chains }
    | .subClassOf (.named c) (.objectSelf r)
    | .equivalentClasses [.named c, .objectSelf r]
    | .equivalentClasses [.objectSelf r, .named c] => s := { s with selfs := s.selfs.push (c, Profile.objPropIRI r) }
    | _ => pure ()
  return s

structure RoleEdges where
  edges : Std.HashSet (IRI × Nat × Nat) := {}
  out : Array (Std.HashMap IRI (Array Nat)) := #[]
  inn : Array (Std.HashMap IRI (Array Nat)) := #[]
  /-- The nodes that have an edge of a role. -/
  sources : Std.HashMap IRI (Array Nat) := {}
  targets : Std.HashMap IRI (Array Nat) := {}
  count : Std.HashMap IRI Nat := {}
  /-- Roles that reached `maxEdgesPerRole`. -/
  capped : Std.HashSet IRI := {}

namespace RoleEdges

def maxEdgesPerRole : Nat := 250000

def maxEdges : Nat := 1500000

def empty (numNodes : Nat) : RoleEdges :=
  { out := Array.replicate numNodes {}, inn := Array.replicate numNodes {} }

/-- Add an edge without regard to the caps. -/
def insert (e : RoleEdges) (p : IRI) (u v : Nat) : RoleEdges :=
  if p == topObjectProperty || p == bottomObjectProperty || e.edges.contains (p, u, v) then e
  else
    let hadOut := (e.out[u]!).contains p
    let hadIn := (e.inn[v]!).contains p
    { edges := e.edges.insert (p, u, v)
      out := e.out.modify u (pushAt · p v)
      inn := e.inn.modify v (pushAt · p u)
      sources := if hadOut then e.sources else pushAt e.sources p u
      targets := if hadIn then e.targets else pushAt e.targets p v
      count := e.count.alter p fun o => some (o.getD 0 + 1)
      capped := e.capped }

@[inline] def isFull (e : RoleEdges) (p : IRI) : Bool := e.edges.size ≥ maxEdges || e.capped.contains p

def add (e : RoleEdges) (p : IRI) (u v : Nat) : RoleEdges :=
  if e.isFull p || e.edges.contains (p, u, v) then e
  else if e.count.getD p 0 ≥ maxEdgesPerRole then { e with capped := e.capped.insert p }
  else e.insert p u v

@[inline] def link (e : RoleEdges) (r : ObjectProperty) (u v : Nat) : RoleEdges := match r with
  | .named p => e.add p u v
  | .inverse p => e.add p v u

@[inline] def nbrs (e : RoleEdges) (r : ObjectProperty) (u : Nat) : Array Nat := match r with
  | .named p => (e.out[u]!).getD p #[]
  | .inverse p => (e.inn[u]!).getD p #[]

@[inline] private def starts (e : RoleEdges) (r : ObjectProperty) : Array Nat := match r with
  | .named p => e.sources.getD p #[]
  | .inverse p => e.targets.getD p #[]

/-- The nodes that a chain reaches from `frontier`. -/
private def walk (e : RoleEdges) (frontier : Array Nat) : List ObjectProperty → Array Nat
  | [] => frontier
  | r :: rs => if frontier.isEmpty then frontier else e.walk (next r) rs
where
  next (r : ObjectProperty) : Array Nat := Id.run do
    let mut seen : Std.HashSet Nat := {}
    let mut out : Array Nat := #[]
    for u in frontier do
      for v in e.nbrs r u do
        if !seen.contains v then
          seen := seen.insert v
          out := out.push v
    return out

/-- Add `u -s→ v` for all `v` that `rs` reaches from `u`. -/
@[specialize] private def applyStep (e : RoleEdges) (r₀ s : ObjectProperty)
    (reach : RoleEdges → Nat → Array Nat) : RoleEdges := Id.run do
  let p := Profile.objPropIRI s
  let mut e := e
  if e.isFull p then return e
  for u in e.starts r₀ do
    if e.isFull p then break
    for v in reach e u do e := e.link s u v
  return e

/-- Close the edges under role inclusions and chains, in at most `rounds` rounds. -/
def close (e : RoleEdges) (steps : RoleSteps) (rounds : Nat) : RoleEdges := Id.run do
  let mut e := e
  for _ in [0:rounds] do
    if e.edges.size ≥ maxEdges then break
    let before := e.edges.size
    for (r, s) in steps.subs do e := e.applyStep r s fun e u => e.nbrs r u
    for (rs, s) in steps.chains do
      if let r₀ :: _ := rs then e := e.applyStep r₀ s fun e u => e.walk #[u] rs
    if e.edges.size == before then break
  return e

/-- The model with these edges and the given classes of nodes, with sorted neighbours. -/
def toModel (e : RoleEdges) (classes : Array (Std.HashSet IRI)) : CBCanonicalModel := Id.run do
  let mut clsNodes : Std.HashMap IRI (Array Nat) := {}
  let mut outNodes : Std.HashMap IRI (Array Nat) := {}
  let mut inNodes : Std.HashMap IRI (Array Nat) := {}
  let mut out := e.out
  let mut inn := e.inn
  for u in [0:classes.size] do
    for c in classes[u]! do clsNodes := pushAt clsNodes c u
    let sortedOut := sortAll out[u]!
    let sortedIn := sortAll inn[u]!
    for (r, _) in sortedOut do outNodes := pushAt outNodes r u
    for (r, _) in sortedIn do inNodes := pushAt inNodes r u
    out := out.set! u sortedOut
    inn := inn.set! u sortedIn
  return { numNodes := classes.size, nodeClasses := classes, outAdj := out, inAdj := inn
           clsNodes, roleOutNodes := outNodes, roleInNodes := inNodes }
where
  sortAll (m : Std.HashMap IRI (Array Nat)) : Std.HashMap IRI (Array Nat) :=
    m.map fun _ xs => dedupSortNatU xs

end RoleEdges

end Sabrina.OWL2.HornCB
