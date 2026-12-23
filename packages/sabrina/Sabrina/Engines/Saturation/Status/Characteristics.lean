import Sabrina.Engines.Saturation.Status.State

/-! Irreflexive, asymmetric and disjoint roles, and self restrictions. In the unravelled model distinct edges
reach distinct elements, except at individuals and where an at-most merges successors. -/

namespace Sabrina.OWL2.SatGraph

open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned

variable {p : Problem}

/-- The roles with characteristics, as ids. -/
structure CharRoles where
  all : Array Nat
  asymmetric : List Nat
  disjoint : List (Nat × Nat)
  /-- A chain leads to one of them. OWL 2 DL excludes this. -/
  nonSimple : Bool

namespace CharRoles

def build (x : StatusCtx p) : CharRoles :=
  let t := x.c.table
  let selfRoles : List Sabrina.ALC.OrientedRole := t.concepts.toList.filterMap fun
    | .self r _ => some r | _ => none
  let declared := (p.chars.irreflexive ++ p.chars.asymmetric).map (·, false) ++
    p.chars.disjoint.flatMap fun (r, s) => [r, s]
  { all := (declared ++ selfRoles).toArray.filterMap (t.lookupRole ·)
    asymmetric := p.chars.asymmetric.filterMap fun r => t.lookupRole (r, false)
    disjoint := p.chars.disjoint.filterMap fun (r, s) => do return (← t.lookupRole r, ← t.lookupRole s)
    nonSimple := (declared.toArray.filterMap (t.lookupRole ·)).any x.chained.contains ||
      selfCharAffected x.c x.chained.contains }

/-- Whether edges `v → w` with the super-roles `s₁` and `s₂` exclude each other. -/
def excludeSame (cr : CharRoles) (x : StatusCtx p) (s₁ s₂ : Array Nat) : Bool :=
  cr.asymmetric.any (fun ρ => s₁.contains ρ && s₂.contains (x.inv ρ)) ||
  cr.disjoint.any fun (a, b) =>
    (s₁.contains a && s₂.contains b) || (s₁.contains (x.inv a) && s₂.contains (x.inv b))

/-- Whether edges `v → w` with the super-roles `s₁` and `w → v` with `s₂` exclude each other. For disjoint
roles this checks one order of the two edges. -/
def excludeOpposite (cr : CharRoles) (x : StatusCtx p) (s₁ s₂ : Array Nat) : Bool :=
  cr.asymmetric.any (fun ρ =>
    (s₁.contains ρ && s₂.contains ρ) || (s₁.contains (x.inv ρ) && s₂.contains (x.inv ρ))) ||
  cr.disjoint.any fun (a, b) =>
    (s₁.contains a && s₂.contains (x.inv b)) || (s₁.contains (x.inv a) && s₂.contains b)

end CharRoles

namespace StatusAcc

/-- Nodes where an at-most may merge successors over roles that exclude each other, or count a loop. -/
def checkCharacteristics (acc : StatusAcc) (x : StatusCtx p) (cr : CharRoles) : StatusAcc := Id.run do
  let mut acc := acc
  if !cr.nonSimple && !x.hasMax then return acc
  for v in [0:x.numNodes] do
    let edges := x.out v
    let loops := x.loops v
    acc := acc.markIf (cr.nonSimple && (!edges.isEmpty || !(x.inn v).isEmpty || !loops.isEmpty)) v 6
    if x.hasMax && (!cr.disjoint.isEmpty || !cr.asymmetric.isEmpty || !loops.isEmpty) then
      let maxRoles := (x.labelList v).filterMap fun k => match x.node k with
        | .max _ r _ => some r
        | _ => none
      if maxRoles.isEmpty then continue
      let reaches := fun (r : Nat) => edges.any fun e => (x.sups e.role).contains r
      let both := fun (a b : Nat) => reaches a && reaches b
      acc := acc.markIf (cr.disjoint.any (fun (a, b) => both a b || both (x.inv a) (x.inv b)) ||
        cr.asymmetric.any (fun r => both r (x.inv r)) ||
        maxRoles.any fun r => loops.toList.any fun l => (x.sups l).contains r) v 57
  return acc

/-- Edges between individuals that exclude each other. -/
def checkNominalEdges (acc : StatusAcc) (x : StatusCtx p) (cr : CharRoles) : StatusAcc := Id.run do
  let mut acc := acc
  if cr.all.isEmpty || !x.hasNominals then return acc
  let g := Collapsed.build x acc
  let selfExcluding := cr.all ++ cr.all.map x.inv
  let hasPairs := !cr.asymmetric.isEmpty || !cr.disjoint.isEmpty
  let mut rolesBetween : Std.HashMap (Nat × Nat) (Array Nat) := {}
  if hasPairs then
    for v in [0:x.numNodes] do
      if !x.alive acc v || !acc.isNominal v then continue
      for e in x.out v do
        if x.alive acc e.target && acc.isNominal e.target then
          rolesBetween := rolesBetween.alter (g.of v, g.of e.target) fun o => some ((o.getD #[]).push e.role)
  for v in [0:x.numNodes] do
    if !x.alive acc v then continue
    let edges := x.out v
    let vIsNominal := acc.isNominal v
    let bad := edges.any fun e =>
      acc.isNominal e.target &&
      let sup := x.sups e.role
      let w := g.of e.target
      (vIsNominal && g.of v == w && selfExcluding.any sup.contains) ||
      (hasPairs &&
        (edges.any (fun e₂ => acc.isNominal e₂.target && g.of e₂.target == w &&
            cr.excludeSame x sup (x.sups e₂.role)) ||
         (x.inn v).any (fun (r, u) => x.alive acc u && acc.isNominal u && g.of u == w &&
            (cr.excludeOpposite x sup (x.sups r) || cr.excludeOpposite x (x.sups r) sup)) ||
         (vIsNominal && (rolesBetween.getD (w, g.of v) #[]).any fun r =>
            cr.excludeOpposite x sup (x.sups r))))
    acc := acc.markIf bad v 57
  return acc

end StatusAcc

end Sabrina.OWL2.SatGraph
