import Sabrina.Kernel.SaturationCompleteness

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-! ### 1. LocalGraph & Virtual Grafted State -/

/-- Target of an outgoing edge from a local completion-graph node:
    either another local node `u < g.rep.size` or an active saturation node `v < st.rep.size`. -/
inductive LocalTarget where
  | localNode (u : Nat)
  | satNode (v : Nat)
  deriving DecidableEq, Repr

/-- Directed witness edge originating at a local completion-graph node. -/
structure LocalEdge where
  role : Nat
  filler : Nat
  target : LocalTarget
  count : Nat := 1
  group : Nat := 0
  deriving DecidableEq, Repr

/-- Small finite completion graph over `CoreTBox p` integer IDs.
    Every node `u < rep.size` is active (non-critical, non-clashed); node `0` is the query root.
    `nomOverrides` lists `(r, u)` pairs where an isolated nominal saturation node `r < st.rep.size`
    is safely deactivated and redirected to local node `u < rep.size`; `nomDeact` lists any
    additional non-nominal active saturation nodes carrying an overridden nominal (e.g. a class
    equivalent to `{a}`) that are also safely deactivated in `graftCrit`. -/
structure LocalGraph where
  rep : Array Nat
  labels : Array (Std.HashSet Nat)
  labelList : Array (Array Nat)
  out : Array (Array LocalEdge)
  loops : Array (Std.HashSet Nat)
  nomOverrides : Array (Nat × Nat) := #[]
  nomDeact : Array Nat := #[]

/-- Lookup whether saturation node `r` is overridden by a local node `u` in `ov`. -/
def overrideLookup (ov : Array (Nat × Nat)) (r : Nat) : Option Nat :=
  ov.findSome? fun p => if p.1 == r then some p.2 else none

/-- Whether saturation node `r` is overridden in `ov`. -/
def isOverridden (ov : Array (Nat × Nat)) (r : Nat) : Bool :=
  (overrideLookup ov r).isSome

/-- Whether saturation node `v` is deactivated in `graftCrit crit g` (either overridden or listed
    in `g.nomDeact`). -/
def isDeactivated (g : LocalGraph) (v : Nat) : Bool :=
  isOverridden g.nomOverrides v || g.nomDeact.contains v

/-- Whether concept id `j` is a positive nominal in either `c.table.nodes` or `c.table.concepts`. -/
def isPosNomConcept (c : CoreTBox p) (j : Nat) : Bool :=
  (match c.table.nodes.getD j .top with | .atom (.nom _ true) => true | _ => false) ||
  (match c.table.concepts[j]? with | some (.nom _ true) => true | _ => false)

/-- `overrideLookup ov` as a hash map, built in one pass (`overrideIndex_getElem?`): the earliest
pair for a node wins, as in `overrideLookup`. -/
def overrideIndex (ov : Array (Nat × Nat)) : Std.HashMap Nat Nat :=
  ov.foldr (fun p m => m.insert p.1 p.2) {}

/-- Redirect `st.nodeOf` entries targeting overridden saturation nodes `r` to `st.rep.size + u`.
Looks overrides up in `overrideIndex`: one pass over `nomOverrides`, not one per entry. -/
def graftNodeOf (st : State) (g : LocalGraph) : Std.HashMap Nat Nat :=
  let n := st.rep.size
  let ix := overrideIndex g.nomOverrides
  st.nodeOf.map fun _ v =>
    match ix[v]? with
    | some u => n + u
    | none => v

/-- Map a `LocalTarget` to its node index in `graftState st g` (where `n = st.rep.size`). -/
def resolveTarget (n : Nat) : LocalTarget → Nat
  | .localNode u => n + u
  | .satNode v => v

/-- Convert a `LocalEdge` to a `WitnessEdge` in `graftState st g`. -/
def toWitnessEdge (n : Nat) (e : LocalEdge) : WitnessEdge :=
  { role := e.role, filler := e.filler, target := resolveTarget n e.target,
    count := e.count, group := e.group }

/-- Extra incoming edges contributed by `g.out` to node `w` in `graftState st g`. -/
def graftExtraInn (n : Nat) (g : LocalGraph) (w : Nat) : Array (Nat × Nat) :=
  (List.range g.rep.size).foldl (init := #[]) fun acc u =>
    (g.out.getD u #[]).foldl (init := acc) fun acc e =>
      if resolveTarget n e.target == w then acc.push (e.role, n + u) else acc

/-- Combined incoming-edge array of `graftState st g`. -/
def graftInn (st : State) (g : LocalGraph) : Array (Array (Nat × Nat)) :=
  Array.ofFn fun i : Fin (st.rep.size + g.rep.size) =>
    if i.val < st.rep.size then st.inn.getD i.val #[] ++ graftExtraInn st.rep.size g i.val
    else graftExtraInn st.rep.size g i.val

/-- Virtual saturation state obtained by grafting `g` onto `st` (used only in proofs). -/
def graftState (st : State) (g : LocalGraph) : State :=
  let n := st.rep.size
  let m := g.rep.size
  { st with
    rep := st.rep ++ g.rep
    nodeOf := graftNodeOf st g
    labels := st.labels ++ g.labels
    labelList := st.labelList ++ g.labelList
    out := st.out ++ g.out.map (·.map (toWitnessEdge n))
    inn := graftInn st g
    loops := st.loops ++ g.loops
    clashed := st.clashed ++ Array.replicate m false }

/-- Virtual critical array for `graftState st g`: deactivated saturation nodes are marked
    critical, and every local node is non-critical. -/
def graftCrit (crit : Array Bool) (g : LocalGraph) : Array Bool :=
  (Array.ofFn fun i : Fin crit.size =>
    if isDeactivated g i.val then true else crit[i]) ++
  Array.replicate g.rep.size false

/-! ### 2. Indexing & Helper Lemmas -/

def parAllRange4 (n : Nat) (f : Nat → Bool) : Bool :=
  if n < 2048 then allRange n f
  else
    let q := n / 8
    let t1 := Task.spawn fun _ => allRangeAux f q 0
    let t2 := Task.spawn fun _ => allRangeAux f q q
    let t3 := Task.spawn fun _ => allRangeAux f q (2 * q)
    let t4 := Task.spawn fun _ => allRangeAux f q (3 * q)
    let t5 := Task.spawn fun _ => allRangeAux f q (4 * q)
    let t6 := Task.spawn fun _ => allRangeAux f q (5 * q)
    let t7 := Task.spawn fun _ => allRangeAux f q (6 * q)
    let b8 := allRangeAux f (n - 7 * q) (7 * q)
    t1.get && t2.get && t3.get && t4.get && t5.get && t6.get && t7.get && b8

/-- Evaluate two pure Boolean checks in parallel when `large = true`. -/
def parAnd2 (large : Bool) (a b : Unit → Bool) : Bool :=
  if large then
    let t1 := Task.spawn a
    let b2 := b ()
    t1.get && b2
  else
    a () && b ()

/-- HashSet index over an `Array` for O(1) membership checks in certificates. -/
def arrayContainsSet {α : Type} [BEq α] [Hashable α] (a : Array α) : Std.HashSet α :=
  a.foldl (fun s e => s.insert e) {}

def isActiveB (st : State) (crit : Array Bool) (v : Nat) : Bool :=
  decide (v < st.rep.size) && !crit.getD v false && !st.clashed.getD v false

def hasPosNomList (c : CoreTBox p) (ll : Array Nat) : Bool :=
  ll.any fun j =>
    decide (j < c.table.concepts.size) &&
    match c.concept j with
    | .nom _ true => true
    | _ => false

end Sabrina.OWL2.SatGraph.Coupled
