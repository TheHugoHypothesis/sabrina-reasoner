import Std.Data.HashMap
import Std.Data.HashSet
import Sabrina.Logics.RoleChains.Semantics

namespace Sabrina.RoleChains

open Sabrina.ALC

abbrev Rank := String → Nat

def lower (rank : Rank) (head : String) (r : OrientedRole) : Bool := decide (rank r.1 < rank head)

def beginsWithHead (rank : Rank) (head : String) : List OrientedRole → Bool
  | [] => false
  | r :: rs => (r == (head, false)) && rs.all (lower rank head)

def shapeOK (rank : Rank) (c : Chain) : Bool :=
  (c.body == [(c.head, false), (c.head, false)]) ||
    (c.body.all (lower rank c.head) ||
      (beginsWithHead rank c.head c.body || beginsWithHead rank c.head c.body.reverse))

def checkRegular (rank : Rank) (rules : RoleTheory) (chains : List Chain) : Bool :=
  rules.all (fun (r,s) => decide (rank r.1 ≤ rank s.1)) &&
  chains.all (fun c => decide (2 ≤ c.body.length) && shapeOK rank c)

/-- A sufficient rank witness for the nonbuiltin role-chain order. The rank of
    a converse is the rank of its base role. Simple inclusions never go down. -/
def Ranked (rank : Rank) (rules : RoleTheory) (chains : List Chain) : Prop :=
  (∀ r s : OrientedRole, (r,s) ∈ rules → rank r.1 ≤ rank s.1) ∧
  ∀ c ∈ chains, 2 ≤ c.body.length ∧
    (c.body = [(c.head, false), (c.head, false)] ∨
      (∀ r ∈ c.body, rank r.1 < rank c.head) ∨
      (∃ rest, c.body = (c.head, false) :: rest ∧ ∀ r ∈ rest, rank r.1 < rank c.head) ∨
      (∃ rest, c.body = rest ++ [(c.head, false)] ∧ ∀ r ∈ rest, rank r.1 < rank c.head))

def lowerRoles (c : Chain) : List OrientedRole :=
  if c.body == [(c.head, false), (c.head, false)] then []
  else if c.body.head? == some (c.head, false) then c.body.drop 1
  else if c.body.getLast? == some (c.head, false) then c.body.dropLast
  else c.body

def tableRank (table : List (String × Nat)) (r : String) : Nat :=
  (table.lookup r).getD 0

private def bumpTable (table : List (String × Nat)) (r : String) (k : Nat) : List (String × Nat) :=
  let cur := tableRank table r
  if k ≤ cur then table else (r, k) :: table.filter fun e => e.1 != r

private def inferRankTableSmall (rules : RoleTheory) (chains : List Chain) : List (String × Nat) :=
  let constraints : List (String × String × Nat) :=
    rules.map (fun (r, s) => (r.1, s.1, 0)) ++
    chains.flatMap (fun c => (lowerRoles c).map fun r => (r.1, c.head, 1))
  let steps := rules.length + chains.length + 2
  (List.range steps).foldl (fun tab _ =>
    constraints.foldl (fun acc (r, s, w) => bumpTable acc s (tableRank acc r + w)) tab) []

@[noinline] def inferRankMap (rules : RoleTheory) (chains : List Chain) :
    Std.HashMap String Nat := Id.run do
  let mut constraints : Array (String × String × Nat) := Array.mkEmpty (rules.length + chains.length * 2)
  let mut nodes : Std.HashSet String := {}
  for (r, s) in rules do
    constraints := constraints.push (r.1, s.1, 0)
    nodes := nodes.insert r.1
    nodes := nodes.insert s.1
  for c in chains do
    nodes := nodes.insert c.head
    for r in lowerRoles c do
      constraints := constraints.push (r.1, c.head, 1)
      nodes := nodes.insert r.1
  let mut ranks : Std.HashMap String Nat := Std.HashMap.emptyWithCapacity nodes.size
  let maxIters := nodes.size + 1
  for _ in [0:maxIters] do
    let mut changed := false
    for (r, s, w) in constraints do
      let k := ranks.getD r 0 + w
      let cur := ranks.getD s 0
      if k > cur then
        ranks := ranks.insert s k
        changed := true
    if !changed then break
  return ranks

/-- Find a potential rank witness with bounded relaxation. -/
def inferRank (rules : RoleTheory) (chains : List Chain) : Rank :=
  if rules.length ≤ 16 && chains.length ≤ 16 then
    tableRank (inferRankTableSmall rules chains)
  else
    let ranks := inferRankMap rules chains
    fun r => ranks.getD r 0

/-- Validate the inferred rank using a single hash table for all role lookups. -/
def checkInferredRank (rules : RoleTheory) (chains : List Chain) : Bool :=
  checkRegular (inferRank rules chains) rules chains

def roleNames (rules : RoleTheory) (chains : List Chain) : List String :=
  ((rules.flatMap fun (r, s) => [r.1, s.1]) ++
    chains.flatMap (fun c => c.head :: c.bodyNames)).eraseDups

def compressRank (names : List String) (rank : Rank) : Rank :=
  fun r => names.countP fun s => decide (rank s < rank r)

def rankTables (bound : Nat) : List String → List (List (String × Nat))
  | [] => [[]]
  | r :: rs =>
    let tails := rankTables bound rs
    (List.range (bound + 1)).flatMap fun k => tails.map ((r, k) :: ·)

/-- `≤` edges from simple inclusions and `<` edges from chain bodies. -/
def strictEdges (chains : List Chain) : List (String × String) :=
  chains.flatMap fun c => (lowerRoles c).map fun r => (r.1, c.head)

def rankEdges (rules : RoleTheory) (chains : List Chain) : List (String × String) :=
  rules.map (fun (r, s) => (r.1, s.1)) ++ strictEdges chains

def reachStep (E : List (String × String)) (S : List String) : List String :=
  (S ++ (E.filter fun e => S.contains e.1).map (·.2)).eraseDups

/-- Roles reachable from `S` along `E` (iterated `fuel` times, stopping at a fixpoint). -/
def reach (E : List (String × String)) : Nat → List String → List String
  | 0, S => S
  | n + 1, S =>
    let S' := reachStep E S
    if S'.length == S.length then S else reach E n S'

/-- Some `<` edge `a < b` has `b` reaching `a` back along the edges. -/
def strictCycle (rules : RoleTheory) (chains : List Chain) : Bool :=
  let E := rankEdges rules chains
  let fuel := (roleNames rules chains).length + 1
  (strictEdges chains).any fun (a, b) => (reach E fuel [b]).contains a

/-- Complete search for a rank in the implemented regular chain fragment.
Use the inexpensive relaxation first, then the strict-cycle refutation; the finite
fallback is exhaustive. -/
def findRank (rules : RoleTheory) (chains : List Chain) : Option Rank :=
  let ranks := inferRankMap rules chains
  let rank := fun r => ranks.getD r 0
  if checkRegular rank rules chains then some rank
  else if strictCycle rules chains then none
  else
    let names := roleNames rules chains
    ((rankTables names.length names).find? fun table =>
      checkRegular (tableRank table) rules chains).map tableRank

end Sabrina.RoleChains
