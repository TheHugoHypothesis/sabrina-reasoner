import Sabrina.Logics.RoleChains.SimpleRoles

namespace Sabrina.RoleChains

open Sabrina.ALC (OrientedRole RoleTheory)

/-- The four recursive-chain forms used by the compiler. The final index
lists exactly the roles required to be strictly below the head in that form. -/
inductive ChainShape (head : OrientedRole) : List OrientedRole → List OrientedRole → Prop where
  | transitive : ChainShape head [head, head] []
  | plain (body) : ChainShape head body body
  | left (tail) : ChainShape head (head :: tail) tail
  | right (init) : ChainShape head (init ++ [head]) init

/-- Paths through unary (weak) and chain (strict) dependencies. The index
records whether the path uses at least one strict edge. -/
inductive DependencyPath (weak strict : List (String × String)) :
    Bool → String → String → Prop where
  | refl (v) : DependencyPath weak strict false v v
  | weak {a b} : (a, b) ∈ weak → DependencyPath weak strict false a b
  | strict {a b} : (a, b) ∈ strict → DependencyPath weak strict true a b
  | trans {i j a b c} : DependencyPath weak strict i a b →
      DependencyPath weak strict j b c → DependencyPath weak strict (i || j) a c

def weakDependencies (rules : RoleTheory) : List (String × String) :=
  rules.map fun (r, s) => (r.1, s.1)

def strictDependencies (chains : List Chain) (lower : Chain → List OrientedRole) :
    List (String × String) :=
  chains.flatMap fun c => (lower c).map fun r => (r.1, c.head)

/-- The compiler's graph criterion on base names. Unary cycles are allowed.
Cycles containing a strict chain dependency are forbidden. -/
def HasAcyclicDependencies (rules : RoleTheory) (chains : List Chain) : Prop :=
  ∃ lower : Chain → List OrientedRole,
    (∀ c ∈ chains, 2 ≤ c.body.length ∧ ChainShape (c.head, false) c.body (lower c)) ∧
    ∀ x, ¬ DependencyPath (weakDependencies rules) (strictDependencies chains lower) true x x

end Sabrina.RoleChains
