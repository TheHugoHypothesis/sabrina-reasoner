import Sabrina.Logics.Graded.Model

namespace Sabrina.Graded

open ALC RoleChains

structure Branch where
  labels : List (Nat × Concept)
  edges : List (String × Nat × Nat) := []
  unequal : List (Nat × Nat) := []
  expanded : List (Nat × Concept) := []
  noms : List (String × Nat) := []
  deriving Repr

/-- Initialize the root node `0` for `p.root` and a dedicated nominal root node
    `k + 1` for each nominal occurring in `p`. -/
def initial (p : Problem) : Branch :=
  let ns := p.nominals.zipIdx 1
  ⟨(0, p.root) :: ns.map (fun (a, k) => (k, .nom a true)), [], [], [], ns⟩

def Branch.Realizes (s : Branch) (i : Interpretation) (nom : String → i.Domain)
    (env : Nat → i.Domain) : Prop :=
  (∀ x c, (x,c) ∈ s.labels → Graded.holds i nom (env x) c) ∧
  (∀ r x y, (r,x,y) ∈ s.edges → i.role r (env x) (env y)) ∧
  (∀ x y, (x,y) ∈ s.unequal → env x ≠ env y) ∧
  ∀ a x, (a,x) ∈ s.noms → env x = nom a

def Branch.Sat (p : Problem) (s : Branch) : Prop :=
  ∃ (i : Interpretation) (nom : String → i.Domain),
    modelsRoles i p.rules ∧ modelsChains i p.chains ∧ modelsRoleChars i p.chars ∧
    Graded.models i nom p.tbox ∧ ∃ env, s.Realizes i nom env

def Branch.support (s : Branch) : List Nat :=
  ((s.labels.map Prod.fst ++ s.edges.flatMap (fun (_,x,y) => [x,y])) ++
    s.unequal.flatMap (fun (x,y) => [x,y])) ++ s.noms.map Prod.snd

def Branch.fresh (s : Branch) : Nat := s.support.foldr max 0 + 1

def Branch.nodes (s : Branch) : List Nat :=
  (List.range s.fresh).filter s.support.contains

def Branch.add (s : Branch) (x : Nat) (c : Concept) : Branch :=
  {s with labels := (x,c) :: s.labels}

def Branch.known (s : Branch) (x : Nat) (c : Concept) : Bool :=
  c == .top || s.labels.contains (x,c)

def Branch.addEdge (s : Branch) (r : String) (x y : Nat) : Branch :=
  {s with edges := (r,x,y) :: s.edges}

def Branch.addOriented (s : Branch) (r : OrientedRole) (x y : Nat) : Branch :=
  if r.2 then s.addEdge r.1 y x else s.addEdge r.1 x y

def Branch.edge (s : Branch) (r : OrientedRole) (x y : Nat) : Bool :=
  if r.2 then s.edges.contains (r.1,y,x) else s.edges.contains (r.1,x,y)

def Branch.targets (s : Branch) (x : Nat) : List OrientedRole → List Nat
  | [] => [x]
  | h :: tail => (s.nodes.filter fun y => s.edge h x y).flatMap fun y =>
      s.targets y tail

/-- Enumerate both orientations of every pair of distinct node identifiers. -/
def distinctPairs (nodes : List Nat) : List (Nat × Nat) :=
  nodes.flatMap fun x => (nodes.filter (· != x)).map fun y => (x,y)

def retarget (x y n : Nat) : Nat := if n = y then x else n

def Branch.merge (s : Branch) (x y : Nat) : Branch :=
  let f := retarget x y
  ⟨s.labels.map (fun (a,c) => (f a,c)),
   s.edges.map (fun (r,a,b) => (r,f a,f b)),
   s.unequal.map (fun (a,b) => (f a,f b)),
   s.expanded.map (fun (a,c) => (f a,c)),
   s.noms.map (fun (a,n) => (a,f n))⟩

def Branch.allocate (s : Branch) (p : Nat) (r : String) (c mark : Concept) (n : Nat)
    (distinct : Bool) : Branch :=
  let ns := (List.range n).map (s.fresh + ·)
  ⟨(ns.map fun x => (x,c)) ++ s.labels,
   (ns.map fun x => (r,p,x)) ++ s.edges,
   (if distinct then distinctPairs ns else []) ++ s.unequal,
   (p,mark) :: s.expanded,
   s.noms⟩

end Sabrina.Graded
