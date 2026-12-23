import Sabrina.Engines.Saturation.Graph

/-! What the status pass reads and collects. A node is critical if its labels may fail to describe a model;
the reason numbers are those of `Result.reasons`. -/

namespace Sabrina.OWL2.SatGraph

open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned

variable {p : Problem}

/-- What the status pass collects. -/
structure StatusAcc where
  nominalDependent : Array Bool
  hasNominal : Array Bool
  crit : Array Bool
  tight : Array Bool
  /-- The tight at-mosts of a node, as `(role, filler)`. -/
  tightBounds : Array (Array (Nat × Nat))
  /-- How many nodes are critical for each reason. -/
  why : Array Nat
  openDisj : Std.HashMap Nat Nat
  /-- The nodes with `∀ρ.g`, by `(ρ, g)`, where chains may lead to `ρ`. -/
  chainUniversals : Std.HashMap (Nat × Nat) (Array Nat)
  /-- The nodes that refuse a nominal, by the node of that nominal. -/
  negNomWatch : Std.HashMap Nat (Array Nat)
  /-- The reason that a node itself is critical, or 99. -/
  rsn : Array Nat

namespace StatusAcc

def init (n : Nat) : StatusAcc where
  nominalDependent := Array.replicate n false
  hasNominal := Array.replicate n false
  crit := Array.replicate n false
  tight := Array.replicate n false
  tightBounds := Array.replicate n #[]
  why := Array.replicate 7 0
  openDisj := {}
  chainUniversals := {}
  negNomWatch := {}
  rsn := Array.replicate n 99

/-- Node `v` is critical for reason `k`, unless it is already. Reasons from 50 up count as 5. -/
@[noinline] def mark (a : StatusAcc) (v k : Nat) : StatusAcc :=
  if a.crit.getD v false then a
  else
    { a with
      crit := setBoolTrue a.crit v
      why := a.why.modify (if k ≥ 50 then 5 else k) (· + 1)
      rsn := a.rsn.set! v k }

@[inline] def markIf (a : StatusAcc) (b : Bool) (v k : Nat) : StatusAcc := if b then a.mark v k else a

@[inline] def isNominal (a : StatusAcc) (v : Nat) : Bool := a.hasNominal.getD v false

@[noinline] def setHasNominal (a : StatusAcc) (v : Nat) : StatusAcc :=
  { a with hasNominal := setBoolTrue a.hasNominal v }

@[noinline] def setNomDep (a : StatusAcc) (v : Nat) : StatusAcc :=
  { a with nominalDependent := setBoolTrue a.nominalDependent v }

@[noinline] def addTight (a : StatusAcc) (v s d : Nat) : StatusAcc :=
  { a with
    tight := setBoolTrue a.tight v
    tightBounds := modifyPushPair a.tightBounds v s d }

@[noinline] def addOpenDisj (a : StatusAcc) (j : Nat) : StatusAcc :=
  { a with openDisj := a.openDisj.alter j (fun o => some (o.getD 0 + 1)) }

@[noinline] def addChainUniv (a : StatusAcc) (ρ' g v : Nat) : StatusAcc :=
  { a with chainUniversals := a.chainUniversals.alter (ρ', g) (fun old => some ((old.getD #[]).push v)) }

@[noinline] def addNegNomWatch (a : StatusAcc) (r v : Nat) : StatusAcc :=
  { a with negNomWatch := a.negNomWatch.alter r (fun old => some ((old.getD #[]).push v)) }

end StatusAcc

/-- What the status pass reads: the saturated graph and facts about the problem. -/
structure StatusCtx (p : Problem) where
  c : CoreTBox p
  ix : CoreTBox.Index
  st : State
  roleSubs : RoleSubTable
  /-- The roles that a chain may lead to. -/
  chained : Std.HashSet Nat
  hasMax : Bool
  hasNominals : Bool

namespace StatusCtx

def build (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) : StatusCtx p where
  c := c
  ix := ix
  st := st
  roleSubs := RoleSubTable.build ix
  chained := chainRoles c ix
  hasMax := c.table.nodes.any fun nd => match nd with | .max .. => true | _ => false
  hasNominals := c.table.nodes.any fun nd => match nd with | .atom (.nom _ true) => true | _ => false

@[inline] def numNodes (x : StatusCtx p) : Nat := x.st.rep.size

@[inline] def node (x : StatusCtx p) (k : Nat) := x.c.table.nodes.getD k .top

@[inline] def labels (x : StatusCtx p) (v : Nat) : Std.HashSet Nat := x.st.labels.getD v {}

@[inline] def labelList (x : StatusCtx p) (v : Nat) : Array Nat := x.st.labelList.getD v #[]

@[inline] def out (x : StatusCtx p) (v : Nat) := x.st.out.getD v #[]

@[inline] def inn (x : StatusCtx p) (v : Nat) := x.st.inn.getD v #[]

@[inline] def loops (x : StatusCtx p) (v : Nat) : Std.HashSet Nat := x.st.loops.getD v {}

@[inline] def inv (x : StatusCtx p) (r : Nat) : Nat := x.ix.inverse.getD r r

@[inline] def sups (x : StatusCtx p) (r : Nat) : Array Nat := x.ix.superRoles.getD r #[]

@[inline] def roleSub (x : StatusCtx p) (a b : Nat) : Bool := x.roleSubs.sub x.ix a b

def dual? (x : StatusCtx p) (k : Nat) : Option Nat :=
  x.c.table.concepts[k]?.bind fun con => x.c.table.lookup con.dual

/-- Whether `v` has no clash and is not critical so far. A number that is no node counts as alive. -/
@[inline] def alive (x : StatusCtx p) (acc : StatusAcc) (v : Nat) : Bool :=
  !x.st.clashed.getD v false && !acc.crit.getD v false

end StatusCtx

/-- The graph with all nodes of one individual as one node. -/
structure Collapsed where
  /-- The node that stands for a node. -/
  canon : Array Nat
  /-- The live nodes that a node stands for. -/
  members : Array (Array Nat)

@[inline] def Collapsed.of (g : Collapsed) (v : Nat) : Nat := g.canon.getD v v

def Collapsed.build (x : StatusCtx p) (acc : StatusAcc) : Collapsed := Id.run do
  let n := x.numNodes
  let mut canon : Array Nat := Array.range n
  let mut members : Array (Array Nat) := Array.replicate n #[]
  for v in [0:n] do
    if !x.alive acc v then continue
    let mut r := v
    if acc.isNominal v then
      let mut best : Option Nat := none
      for j in x.labelList v do
        if let .atom (.nom _ true) := x.node j then
          if let some w := x.st.nodeOf[j]? then
            if x.alive acc w then best := some (match best with | none => w | some cur => min cur w)
      r := best.getD v
      canon := canon.set! v r
    members := members.modify r (·.push v)
  return { canon, members }

/-- Fold over the edges `u -a→ w` of the collapsed graph that lead to `w`. `f` gets the role `a`, the node
that stands for `u`, and `u` itself; for a loop of `w`, a number that is no node instead. -/
@[inline] def Collapsed.foldInto {β : Type} (g : Collapsed) (x : StatusCtx p) (w : Nat) (init : β)
    (f : β → Nat → Nat → Nat → β) : β := Id.run do
  let mut acc := init
  for m in g.members.getD w #[] do
    for (a, u) in x.inn m do acc := f acc a (g.of u) u
  for e in x.out w do acc := f acc (x.inv e.role) (g.of e.target) e.target
  for a in x.loops w do acc := f acc a w x.numNodes
  return acc

end Sabrina.OWL2.SatGraph
