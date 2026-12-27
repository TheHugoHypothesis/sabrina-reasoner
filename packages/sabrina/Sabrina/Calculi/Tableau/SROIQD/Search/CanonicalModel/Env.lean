import Sabrina.Calculi.Tableau.SROIQD.Search.CanonicalModel.State

/-! What `tryCanonicalModel` knows about the problem before it starts. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole)
open Sabrina.OWL2.Datatypes (Value decodeLiteral)

namespace CanonicalModel

structure Env (p : Problem) where
  st : StaticIndex p
  /-- The told superclasses of a class, itself included. -/
  ancestors : Std.HashMap IRI (List IRI)
  /-- Roles with a bounded super-role, and these super-roles. A second witness could exceed the bound. -/
  boundedSupers : Std.HashMap OrientedRole (List OrientedRole)
  /-- Roles whose inverse is bounded. Different nodes cannot share a witness for them. -/
  inverseBounded : Std.HashSet OrientedRole
  /-- Irreflexive and asymmetric roles. -/
  irreflexive : Std.HashSet IRI
  /-- Axioms with a negation or a universal on the left. -/
  negativeAxioms : List Inclusion
  /-- The most edges between a node and a node that the left side of an axiom looks at from there. -/
  reach : Nat
  individuals : Std.HashMap IRI Nat
  /-- The nodes of the individuals that a class is limited to, by `A ⊑ {a₁, …, aₙ}`. -/
  listed : Std.HashMap IRI (List Nat)
  /-- Pairs of nodes that are not equal, the smaller one first. -/
  apart : Std.HashSet (Nat × Nat) := {}
  /-- The node of the branch that turned out to be the witness for a filler, at one node or (`none`) at all. -/
  settled : Std.HashMap (Option Nat × Concept) Nat := {}
  /-- Disjuncts that earlier attempts chose in vain. -/
  banned : Std.HashSet (Nat × Concept) := {}
  /-- The most nodes that a model may have. -/
  maxNodes : Nat

private def buildAncestors (p : Problem) : Std.HashMap IRI (List IRI) := Id.run do
  let mut direct : Std.HashMap IRI (List IRI) := {}
  for q in p.tbox do
    if let .lit a true := q.sub then
      for ⟨d, _⟩ in collectConjLeaves q.sup do
        if let .lit b true := d then direct := consAt direct a b
  let mut ancestors : Std.HashMap IRI (List IRI) := {}
  for (root, _) in direct do
    let mut seen : Std.HashSet IRI := {}
    let mut stack : List IRI := [root]
    let mut found : List IRI := []
    while true do
      let cur :: rest := stack | break
      stack := rest
      if !seen.contains cur then
        seen := seen.insert cur
        found := cur :: found
        for sup in direct.getD cur [] do
          if !seen.contains sup then stack := sup :: stack
    ancestors := ancestors.insert root found
  return ancestors

private def hasNegOrAll : Concept → Bool
  | .lit _ false | .nom _ false | .all .. | .max .. | .self _ false
  | .dataAll .. | .dataMax .. | .dataValue _ _ false => true
  | .conj a b | .disj a b => hasNegOrAll a || hasNegOrAll b
  | .some _ b | .min _ _ b => hasNegOrAll b
  | _ => false

/-- The most edges between a node and a node that `c` looks at from there. -/
def reachOf : Concept → Nat
  | .some _ b | .all _ b | .min _ _ b | .max _ _ b => reachOf b + 1
  | .conj a b | .disj a b => max (reachOf a) (reachOf b)
  | _ => 0

private def flip (r : OrientedRole) : OrientedRole := (r.1, !r.2)

/-- Roles with at-mosts above them: `boundedSupers` and `inverseBounded`. -/
private def boundedRoles (p : Problem) :
    Std.HashMap OrientedRole (List OrientedRole) × Std.HashSet OrientedRole := Id.run do
  let mut supers : Std.HashMap OrientedRole (List OrientedRole) := {}
  let mut inverse : Std.HashSet OrientedRole := {}
  for q in p.tbox do
    for ⟨d, _⟩ in collectConjLeaves q.sup do
      if let .max _ r _ := d then
        inverse := inverse.insert (flip r)
        supers := consAt supers r r
  let steps := p.rules.flatMap fun (r, t) => [(r, t), (flip r, flip t)]
  for _ in [:p.rules.length + 2] do
    let mut changed := false
    for (r, t) in steps do
      if inverse.contains t && !inverse.contains r then
        inverse := inverse.insert r
        changed := true
      for sup in supers.getD t [] do
        if !(supers.getD r []).contains sup then
          supers := consAt supers r sup
          changed := true
    if !changed then break
  return (supers, inverse)

/-- The disjuncts of `c`. -/
def disjuncts : Concept → List Concept
  | .disj a b => disjuncts a ++ disjuncts b
  | .bottom => []
  | c => [c]

private def listedIndividuals (p : Problem) (individuals : Std.HashMap IRI Nat) :
    Std.HashMap IRI (List Nat) := Id.run do
  let mut listed : Std.HashMap IRI (List Nat) := {}
  for q in p.tbox do
    if let .lit a true := q.sub then
      for ⟨d, _⟩ in collectConjLeaves q.sup do
        let nodes := (disjuncts d).mapM fun
          | .nom (.named ind) true => individuals[ind]?
          | _ => none
        if let some (x :: xs) := nodes then listed := listed.insert a (x :: xs)
  return listed

private def individualsOf (b : Branch) : Std.HashMap IRI Nat :=
  b.noms.foldl (fun m (ind, x) => m.insert ind x) {}

private def apartIn (b : Branch) : Std.HashSet (Nat × Nat) :=
  b.unequal.foldl (fun s (x, y) => s.insert (min x y, max x y)) {}

def Env.build (p : Problem) (st : StaticIndex p) (b : Branch) (numNodes : Nat) : Env p :=
  let (boundedSupers, inverseBounded) := boundedRoles p
  let individuals := individualsOf b
  { st, boundedSupers, inverseBounded, individuals, listed := listedIndividuals p individuals
    ancestors := buildAncestors p
    irreflexive := (p.chars.irreflexive ++ p.chars.asymmetric).foldl (·.insert ·) {}
    negativeAxioms := p.tbox.filter fun q => hasNegOrAll q.sub
    reach := p.tbox.foldl (fun n q => max n (reachOf q.sub)) 0
    apart := apartIn b
    maxNodes := numNodes + max 512 (numNodes * 4) }

/-- The environment after every node `x` of the branch, which is now `b`, was moved to `move x`. -/
def Env.renamed (env : Env p) (b : Branch) (move : Nat → Nat) : Env p :=
  let individuals := individualsOf b
  { env with
    individuals, listed := listedIndividuals p individuals, apart := apartIn b
    settled := env.settled.fold (fun m (x?, c) w => m.insert (x?.map move, c) (move w)) {}
    banned := env.banned.fold (fun s (x, c) => s.insert (move x, c)) {} }

/-- An individual that `c` names as a conjunct. -/
private def namedIndividual? : Concept → Option IRI
  | .nom (.named ind) true => some ind
  | .conj a b => (namedIndividual? a).or (namedIndividual? b)
  | _ => none

/-- The node of an individual that `c` names, or of one of those that `c` lists. -/
def Env.individualNode? (env : Env p) (c : Concept) : Option Nat :=
  match namedIndividual? c with
  | some ind => env.individuals[ind]?
  | none =>
    let alts := disjuncts c
    if alts.all fun d => (namedIndividual? d).isSome then
      alts.findSome? fun d => (namedIndividual? d).bind (env.individuals[·]?)
    else none

/-- The nodes that `c` is limited to by one of its classes, or by a superclass of one. -/
def Env.limitedTo (env : Env p) (c : Concept) : List Nat :=
  if env.listed.isEmpty then [] else
  ((collectConjLeaves c).findSome? fun
    | ⟨.lit cls true, _⟩ => (env.ancestors.getD cls [cls]).findSome? (env.listed[·]?)
    | _ => none).getD []

end CanonicalModel

end Sabrina.OWL2.SROIQD
