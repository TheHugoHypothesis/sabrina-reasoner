import Sabrina.Logics.RoleChains.RankedCompletion
import Proofs.Logics.RoleChains.TransitivePaths

namespace Sabrina.RoleChains.SimpleRoles

open Sabrina.ALC
open TransitivePaths (Below WordPath)

def builtinRoles : List String :=
  ["http://www.w3.org/2002/07/owl#topObjectProperty",
   "http://www.w3.org/2002/07/owl#bottomObjectProperty"]

def compositeNames (chains : List Chain) : List String :=
  builtinRoles ++ (chains.filter fun c => decide (2 ≤ c.body.length)).map Chain.head

/-- Composite roles in the typed closure, including both orientations.
    A transitivity declaration is represented by a chain with the head twice. -/
def Composite (chains : List Chain) (r : OrientedRole) : Prop :=
  r.1 ∈ builtinRoles ∨ ∃ c ∈ chains, 2 ≤ c.body.length ∧ c.head = r.1

/-- Reflexive transitive closure of the submitted unary inclusions and their converses.
    Equivalence and named inverses enter the typed input as signed inclusions. -/
inductive Reachable (rules : RoleTheory) : OrientedRole → OrientedRole → Prop where
  | refl (r) : Reachable rules r r
  | step {r s} : (r,s) ∈ mirrored rules → Reachable rules r s
  | trans {r s t} : Reachable rules r s → Reachable rules s t → Reachable rules r t

def Simple (rules : RoleTheory) (chains : List Chain) (r : OrientedRole) : Prop :=
  ∀ s, Reachable rules s r → ¬ Composite chains s

def firstComposite (closed : RoleTheory) (chains : List Chain) (r : OrientedRole) :
    Option OrientedRole :=
  (ALCH.subroles closed r).find? (fun s => (compositeNames chains).contains s.1)

def check (rules : RoleTheory) (chains : List Chain) (r : OrientedRole) : Bool :=
  (firstComposite (roleClosure rules) chains r).isNone

end Sabrina.RoleChains.SimpleRoles
