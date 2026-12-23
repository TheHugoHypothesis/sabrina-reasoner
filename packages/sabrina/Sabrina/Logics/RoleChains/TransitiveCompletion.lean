import Sabrina.Logics.RoleChains.Model
import Sabrina.Logics.RoleChains.TransitivePaths

namespace Sabrina.RoleChains.TransitivePaths

open Sabrina.ALC

def flipWord (w : List OrientedRole) : List OrientedRole := (w.map converse).reverse

def TransitiveRoles (i : Interpretation) (ts : List String) : Prop :=
  ∀ r ∈ ts, ∀ x y z, i.role r x y → i.role r y z → i.role r x z

def DerivedEdge (rules : RoleTheory) (ts : List String) (i : Interpretation)
    (r : OrientedRole) (x y : i.Domain) : Prop :=
  ∃ word, Derives rules ts word r ∧ WordPath i word x y

def complete (i : Interpretation) (rules : RoleTheory) (ts : List String) : Interpretation :=
  {i with role := fun r x y => DerivedEdge rules ts i (r,false) x y}

/-- A local invariant for each repeat state propagates a universal condition
    along all accepting paths, including cycles. The invariant starts after
    the first edge because this automaton accepts only nonempty paths. -/
def Automaton.guards (a : Automaton) (i : Interpretation) (x : i.Domain)
    (good : i.Domain → Prop) : Prop :=
  (∀ r ∈ a.singletons, ∀ y, holdsRole i r x y → good y) ∧
  ∀ letters ∈ a.repeats, ∃ inv : i.Domain → Prop,
    (∀ r ∈ letters, ∀ y, holdsRole i r x y → inv y) ∧
    (∀ r ∈ letters, ∀ z y, inv z → holdsRole i r z y → inv y) ∧
    ∀ y, inv y → good y

def alphabetPairs (g : RoleChains.Graph) (letters : List OrientedRole) :
    List (g.World × g.World) :=
  g.worlds.flatMap fun x => g.worlds.filterMap fun y =>
    if letters.any (fun r => g.oriented r x y) then some (x,y) else none

def LoopPath (g : RoleChains.Graph) (letters : List OrientedRole) (x y : g.World) : Prop :=
  ∃ word, word ≠ [] ∧ (∀ r ∈ word, r ∈ letters) ∧ WordPath g.interpretation word x y

/-- Evaluate the automaton on a finite graph by relation closure on each loop
    alphabet. This avoids enumerating words of unbounded length. -/
def Automaton.pairs (a : Automaton) (g : RoleChains.Graph) : List (g.World × g.World) :=
  (alphabetPairs g a.singletons ++ a.repeats.flatMap (fun rs => ALCH.close (alphabetPairs g rs))).eraseDups

/-- Complete the requested named relations, retaining all original facts. -/
def completeGraph (g : RoleChains.Graph) (rules : RoleTheory) (ts names : List String) :
    RoleChains.Graph :=
  let derived : List (String × g.World × g.World) := names.eraseDups.flatMap fun r =>
    ((compile rules ts (r,false)).pairs g).map fun pair => (r,pair.1,pair.2)
  { g with edges := (g.edges ++ derived).eraseDups }

end Sabrina.RoleChains.TransitivePaths
