import Sabrina.Engines.Coupled.Refute.Propagate

/-! What the refutation search can do next on a branch where no deterministic rule applies, and the questions
that its rules ask about the branch. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- A branch to refute, with the settings of the search. -/
structure Goal (p : Problem) where
  c : CoreTBox p
  sctx : CoupledSearchCtx
  ps : PState
  /-- Nodes that may exist besides those of individuals. A large ABox would otherwise leave no room. -/
  maxAnonNodes : Nat
  /-- Prefer existentials that can start a role chain. -/
  chainPrio : Bool
  /-- How many more unit steps may be taken for free. -/
  unitFuel : Nat

/-- Which of two sub-refutations to try on the branch as it is, before the split. If one already works
there, the split was not needed (backjumping). -/
inductive Backjump where
  | never | first | both
  deriving BEq

inductive Move where
  /-- The branch is refuted by `pf`, which uses `cost` calls. -/
  | closed (pf : IntRefute) (cost : Nat := 1)
  /-- `u` must have `k`: refute the branch with it, and finish by `close`. This is free but for unit fuel. -/
  | forced (u k : Nat) (close : IntRefute → IntRefute)
  /-- As `forced`, at the normal cost and with backjumping. -/
  | extend (u k : Nat) (close : IntRefute → IntRefute)
  /-- Refute the branch with `k₁` on `u`, and then with `k₂`. -/
  | split (u k₁ k₂ : Nat) (close : IntRefute → IntRefute → IntRefute) (jump : Backjump := .both)
      (keepUnitFuel : Bool := false)
  /-- Witness existential `j` of `u`, which is `≥cnt ρ.f`. -/
  | expand (u j ρ f cnt : Nat)
  /-- At-most `j` of `u` has too many neighbours `ws`, over the roles `rs`: refute the merge of each pair. -/
  | merge (u j : Nat) (ws rs : Array Nat)

/-- A rule looks at the given nodes for a move. -/
abbrev Rule (p : Problem) := Goal p → Array Nat → Option Move

/-- Split on `k` or its dual `nk` at `u`. -/
def Move.choose (u k nk : Nat) (jump : Backjump := .both) : Move :=
  .split u k nk (.choose u k nk) jump

/-- Split disjunction `j = l ⊔ r` of `u`, on the right side first if `rightFirst`. -/
def Move.disj (u j l r : Nat) (rightFirst : Bool := false) (jump : Backjump := .both)
    (keepUnitFuel : Bool := false) : Move :=
  if rightFirst then .split u r l (fun pfR pfL => .disjElim u j pfL pfR) jump keepUnitFuel
  else .split u l r (.disjElim u j) jump keepUnitFuel

namespace Goal

variable {p : Problem}

@[inline] def node (g : Goal p) (k : Nat) := g.c.table.nodes.getD k .top

@[inline] def dual? (g : Goal p) (k : Nat) : Option Nat := g.sctx.dualOf.getD k none

@[inline] def sups (g : Goal p) (r : Nat) : Array Nat := g.sctx.ix.superRoles.getD r #[]

/-- Whether `u` has the dual of `k`. -/
def refuses (g : Goal p) (u k : Nat) : Bool := match g.dual? k with
  | some nk => g.ps.has u nk
  | none => false

/-- The dual of `k`, unless `u` has it already. -/
def openDual? (g : Goal p) (u k : Nat) : Option Nat := (g.dual? k).filter (!g.ps.has u ·)

def isNominal (g : Goal p) (k : Nat) : Bool := match g.c.concept k with
  | .nom _ true => true
  | _ => false

/-- The most nodes the branch may have. -/
def nodeCap (g : Goal p) : Nat := g.maxAnonNodes + g.ps.nomNodes.size

/-- Whether rules that scan all axioms at every node are affordable. -/
def scanAxioms (g : Goal p) : Bool := g.c.table.nodes.size ≤ 10000 || g.sctx.objAssByNom.isEmpty

/-- The refutation of the branch with `k` on `u`, if the deterministic rules find one. -/
def refuteAtOnce? (g : Goal p) (u k : Nat) : Option IntRefute :=
  let ps := (g.ps.addLabelLocal g.c g.sctx u k).propagate g.c g.sctx
  ps.clash.map (wrapSteps ps.log)

/-- The only one of `leaves` that `u` lacks. -/
def missingLeaf? (g : Goal p) (u : Nat) (leaves : Array Nat) : Option Nat := Id.run do
  let mut missing? : Option Nat := none
  for k in leaves do
    if !g.ps.has u k then
      if missing?.isSome then return none
      missing? := some k
  return missing?

/-- Whether `u` has a `ρ`-neighbour in `f`. -/
def hasWitness (g : Goal p) (u ρ f : Nat) : Bool :=
  (g.ps.out u).any fun (r, w) => (g.sups r).contains ρ && g.ps.has w f

/-- The number of `ρ`-edges from `u` to nodes in `f`. -/
def countEdges (g : Goal p) (u ρ f : Nat) : Nat :=
  let isTop := match g.c.concept f with | .top => true | _ => false
  (g.ps.out u).foldl (init := 0) fun n (r, w) =>
    if (g.sups r).contains ρ && (isTop || g.ps.has w f) then n + 1 else n

/-- Whether `k` is an at-most that `u` exceeds. -/
def exceeds (g : Goal p) (u k : Nat) : Bool := match g.node k with
  | .max cnt ρ d => g.countEdges u ρ d ≥ cnt + 1
  | _ => false

/-- Label `j` of `u` as an existential `(ρ, f, cnt)` that still has to be witnessed. -/
def openExists? (g : Goal p) (u j : Nat) : Option (Nat × Nat × Nat) :=
  if g.ps.expanded.contains (u, j) then none
  else match g.node j with
    | .some ρ f | .min 1 ρ f => if g.hasWitness u ρ f then none else some (ρ, f, 1)
    | .min cnt ρ f => if cnt == 0 then none else some (ρ, f, cnt)
    | _ => none

/-- Label `j` of `u` as a disjunction `(l, r)` with neither side on `u`. -/
def openDisj? (g : Goal p) (u j : Nat) : Option (Nat × Nat) := match g.node j with
  | .disj l r => if g.ps.has u l || g.ps.has u r then none else some (l, r)
  | _ => none

/-- Merge the `ρ`-neighbours of `u` in `d`, if they are too many for at-most `j`. -/
def mergeExcess? (g : Goal p) (u j cnt ρ d : Nat) : Option Move := Id.run do
  let mut ws : Array Nat := #[]
  let mut rs : Array Nat := #[]
  for (r, w) in g.ps.out u do
    if ws.size ≤ cnt && (g.sups r).contains ρ && !ws.contains w && g.ps.has w d then
      ws := ws.push w
      rs := rs.push r
  return if ws.size > cnt then some (.merge u j ws rs) else none

/-- Whether `rhs = ∀ρ.g`, and a `ρ`-neighbour of `u` refuses `g`. -/
def neighbourRefuses (g : Goal p) (u rhs : Nat) : Bool := match g.node rhs with
  | .all ρ d => match g.dual? d with
    | some nd => g.hasWitness u ρ nd
    | none => false
  | _ => false

/-- Whether saturation derives from `rhs` the dual of a label of `u`. -/
def saturationRefuses (g : Goal p) (u rhs : Nat) : Bool := match g.sctx.st.nodeOf[rhs]? with
  | some v =>
    let lab := g.sctx.st.labels.getD v {}
    (g.ps.labels u).any fun j => match g.dual? j with
      | some nj => lab.contains nj
      | none => false
  | none => false

/-- The conjuncts of `k`, with nested conjunctions taken apart. -/
def conjuncts (t : Table) : Nat → Nat → Array Nat
  | 0, k => #[k]
  | fuel + 1, k =>
    if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r => conjuncts t fuel l ++ conjuncts t fuel r
      | _ => #[k]
    else #[k]

/-- The number of disjuncts of `k`, down to depth `fuel`. -/
def countDisjuncts (t : Table) : Nat → Nat → Nat
  | 0, _ => 2
  | fuel + 1, k =>
    match t.nodes.getD k .top with
    | .disj l r => countDisjuncts t fuel l + countDisjuncts t fuel r
    | _ => 1

end Goal

end Sabrina.OWL2.SatGraph.Coupled
