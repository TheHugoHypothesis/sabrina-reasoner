import Sabrina.Logics.Graded.Semantics

namespace Sabrina.Graded

open ALC RoleChains

structure Problem where
  rules : RoleTheory
  chains : List Chain
  tbox : TBox
  root : Concept
  chars : RoleChars := {}
  deriving Repr

def Problem.nominals (p : Problem) : List String :=
  (p.root.nominals ++ p.tbox.flatMap fun ax => ax.sub.nominals ++ ax.sup.nominals).eraseDups

abbrev Problem.Sat (p : Problem) : Prop := ConceptSat p.rules p.chains p.tbox p.root p.chars

structure NominalGraph where
  graph : Graph
  nominals : List (String × graph.World) := []

def NominalGraph.nomVal (m : NominalGraph) (a : String) : m.graph.World :=
  (m.nominals.lookup a).getD ⟨0, Nat.zero_lt_succ _⟩

def eval (m : NominalGraph) (x : m.graph.World) : Concept → Bool
  | .top => true
  | .bottom => false
  | .lit p true => m.graph.atom p x
  | .lit p false => !m.graph.atom p x
  | .nom a true => x == m.nomVal a
  | .nom a false => x != m.nomVal a
  | .self r true => m.graph.edge r x x
  | .self r false => !m.graph.edge r x x
  | .conj a b => eval m x a && eval m x b
  | .disj a b => eval m x a || eval m x b
  | .some r c => m.graph.worlds.any fun y => m.graph.edge r x y && eval m y c
  | .all r c => m.graph.worlds.all fun y => !m.graph.edge r x y || eval m y c
  | .min n r c => decide (n ≤ (m.graph.worlds.filter fun y => m.graph.edge r x y && eval m y c).length)
  | .max n r c => !decide (n + 1 ≤ (m.graph.worlds.filter fun y => m.graph.edge r x y && eval m y c).length)

def evalOrientedRole (g : Graph) (r : OrientedRole) (x y : g.World) : Bool :=
  if r.2 then g.edge r.1 y x else g.edge r.1 x y

def checkRoleChars (chars : RoleChars) (g : Graph) : Bool :=
  chars.reflexive.all (fun r => g.worlds.all fun x => g.edge r x x) &&
  chars.irreflexive.all (fun r => g.worlds.all fun x => !g.edge r x x) &&
  chars.asymmetric.all (fun r => g.worlds.all fun x => g.worlds.all fun y => !(g.edge r x y && g.edge r y x)) &&
  chars.disjoint.all (fun p => g.worlds.all fun x => g.worlds.all fun y =>
    !(evalOrientedRole g p.1 x y && evalOrientedRole g p.2 x y))

def checkModel (p : Problem) (m : NominalGraph) : Bool :=
  checkRoleAxioms p.rules p.chains m.graph &&
  checkRoleChars p.chars m.graph &&
  p.tbox.all (fun q => m.graph.worlds.all fun x => !eval m x q.sub || eval m x q.sup) &&
  m.graph.worlds.any (fun x => eval m x p.root)

end Sabrina.Graded
