import Sabrina.Logics.RoleChains.Semantics

namespace Sabrina.RoleChains

open Sabrina.ALC

/-- Explicit model evidence. World zero exists even when all facts are empty. -/
structure Graph where
  additionalWorlds : Nat
  atoms : List (String × Fin (additionalWorlds + 1))
  edges : List (String × Fin (additionalWorlds + 1) × Fin (additionalWorlds + 1))

abbrev Graph.World (g : Graph) := Fin (g.additionalWorlds + 1)

def Graph.worlds (g : Graph) : List g.World := List.finRange (g.additionalWorlds + 1)

def Graph.atom (g : Graph) (p : String) (x : g.World) : Bool := g.atoms.contains (p,x)

def Graph.edge (g : Graph) (r : String) (x y : g.World) : Bool := g.edges.contains (r,x,y)

def Graph.interpretation (g : Graph) : Interpretation where
  Domain := g.World
  nonempty := ⟨0⟩
  atom p x := g.atom p x = true
  role r x y := g.edge r x y = true

def Graph.oriented (g : Graph) (r : OrientedRole) (x y : g.World) : Bool :=
  if r.2 then g.edge r.1 y x else g.edge r.1 x y

def Graph.holds (g : Graph) (x : g.World) : Concept → Bool
  | .top => true
  | .atom p => g.atom p x
  | .neg c => !(g.holds x c)
  | .conj c d => g.holds x c && g.holds x d
  | .some r c => g.worlds.any fun y => g.edge r x y && g.holds y c

def Graph.starts (g : Graph) (target : g.World) : List OrientedRole → List g.World
  | [] => [target]
  | r :: tail =>
    let next := g.starts target tail
    g.worlds.filter fun x => next.any (g.oriented r x)

/-- Dynamic programming over the suffixes of the word. -/
def Graph.path (g : Graph) (word : List OrientedRole) (x y : g.World) : Bool :=
  (g.starts y word).contains x

def checkRoleAxioms (rules : RoleTheory) (chains : List Chain) (g : Graph) : Bool :=
  rules.all (fun (r,s) => g.worlds.all fun x => g.worlds.all fun y =>
    !g.oriented r x y || g.oriented s x y) &&
  chains.all (fun c => g.worlds.all fun x => g.worlds.all fun y =>
    !g.path c.body x y || g.edge c.head x y)

def checkGraph (rules : RoleTheory) (chains : List Chain) (tbox : TBox)
    (root : Concept) (g : Graph) : Bool :=
  checkRoleAxioms rules chains g &&
  tbox.all (fun q => g.worlds.all fun x => !g.holds x q.sub || g.holds x q.sup) &&
  g.worlds.any (fun x => g.holds x root)

end Sabrina.RoleChains
