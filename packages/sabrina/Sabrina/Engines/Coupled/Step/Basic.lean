import Sabrina.Engines.Coupled.SatState

/-! Shared vocabulary of one search step: results, phases, branching, and label tests. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

inductive SatSearchRes where
  | sat (g : LocalGraph)
  | clashed
  | incomplete
  deriving Inhabited

/-- A result of `searchSatStep`: a `SatSearchRes`, or `tail s fuel`, a tail call of `searchSatAux` on
`s`. The step returns it instead of recursing from inside its loops, so the loop frames holding the
previous `SatState` unwind first: deterministic steps then run in constant stack and memory instead
of keeping one state copy per step (`ore_ont_8480`: 3,572 nested frames, 3.2 MB each). -/
inductive SatStepRes where
  | sat (g : LocalGraph)
  | satCrit (s : SatState)
  | clashed
  | incomplete
  | tail (s : SatState) (fuel : Nat)
  /-- A change made in place failed, and the state is spent: only from a step that was asked to work in place. -/
  | retry
  deriving Inhabited

/-- Try a change of `s` and keep `s` in case it clashes. The change then copies every array that it writes to. -/
def SatState.try? (s : SatState) (change : SatState → SatState) : Option SatState :=
  let s1 := change s
  if s1.clashed then none else some s1

instance : Coe SatSearchRes SatStepRes where
  coe
    | .sat g => .sat g
    | .clashed => .clashed
    | .incomplete => .incomplete

/-- Result of a critical-ABox search: keeps the live `SatState` so a follow-up round can
    warm-start from it without converting through `LocalGraph` or restarting from `sDist`. -/
inductive SatRawRes where
  | sat (g : LocalGraph)
  | satCrit (s : SatState)
  | clashed
  | incomplete
  deriving Inhabited

instance : Coe SatRawRes SatStepRes where
  coe
    | .sat g => .sat g
    | .satCrit s => .satCrit s
    | .clashed => .clashed
    | .incomplete => .incomplete

inductive SatCritRes where
  | sat (s : SatState)
  | clashed
  | incomplete
  deriving Inhabited

/-- The search a phase calls to explore an alternative: context, budget, state, repair fuel. The
result carries the remaining budget. -/
abbrev SearchFn := CoupledSearchCtx → Nat → SatState → Nat → SatRawRes × Nat

/-- What a phase of the search step reports: the step is over, or the next phase continues on `s`. -/
inductive Phase where
  | done (r : SatStepRes × Nat)
  | next (s : SatState) (rem : Nat)
  deriving Inhabited

@[inline] def Phase.andThen (x : Phase) (k : SatState → Nat → Phase) : Phase :=
  match x with
  | .done r => .done r
  | .next s rem => k s rem

/-- What trying one alternative of a branching reports: the whole branching is decided, or this
alternative failed (`clashed = false` when the budget ran out in it). -/
inductive Tried where
  | stop (r : SatStepRes × Nat)
  | failed (rem : Nat) (clashed : Bool)

/-- Try one alternative. With `fastCommit`, an alternative that clashed only after a long search, or
that ran out of budget, decides the branching. -/
def tryAlt (search : SearchFn) (sctx : CoupledSearchCtx) (fastCommit : Bool) (rem : Nat)
    (s : SatState) (fuel : Nat) : Tried :=
  let (r, rem') := search sctx rem s fuel
  match r with
  | .sat g => .stop (.sat g, rem')
  | .satCrit sc => .stop (.satCrit sc, rem')
  | .clashed => if fastCommit && rem - rem' > 16 then .stop (.clashed, rem') else .failed rem' true
  | .incomplete => if fastCommit then .stop (.incomplete, rem') else .failed rem' false

/-- Branch on two exhaustive alternatives; `second` is built only when `first` fails. -/
def tryBoth (search : SearchFn) (sctx : CoupledSearchCtx) (rem fuel : Nat)
    (first : SatState) (second : Unit → SatState) : SatStepRes × Nat :=
  match tryAlt search sctx false rem first fuel with
  | .stop r => r
  | .failed rem1 clashed1 =>
    if rem1 == 0 then (.incomplete, 0)
    else match tryAlt search sctx false rem1 (second ()) fuel with
      | .stop r => r
      | .failed rem2 clashed2 => (if clashed1 && clashed2 then .clashed else .incomplete, rem2)

/-- Whether the target of an edge carries `f`. -/
@[inline] def SatState.targetHas (sctx : CoupledSearchCtx) (s : SatState) (target : LocalTarget)
    (f : Nat) : Bool :=
  match target with
  | .localNode u => (s.labels[u]!).contains f
  | .satNode v => (sctx.st.labels.getD v {}).contains f

/-- The labels of an edge target, and whether it carries a positive nominal. -/
@[inline] def SatState.targetInfo (sctx : CoupledSearchCtx) (s : SatState) (target : LocalTarget) :
    Std.HashSet Nat × Bool :=
  match target with
  | .localNode u => (s.labels[u]!, s.hasNom.getD u false)
  | .satNode v => (sctx.st.labels.getD v {}, sctx.ctx.stHasNom.getD v false)

/-- Whether antecedent `k` is refuted on a node labelled `lab`: one conjunct is certified absent or its dual is present. -/
def checkUnsupRefuted (c : CoreTBox p) (sctx : CoupledSearchCtx) (lab : Std.HashSet Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if decide (k < c.table.concepts.size) &&
       !sctx.isUnsupArr.getD k false &&
       !lab.contains k then true
    else if (match sctx.dualOf.getD k none with
        | some nk => lab.contains nk
        | none => false) then true
    else if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r => checkUnsupRefuted c sctx lab fuel l || checkUnsupRefuted c sctx lab fuel r
      | _ => false
    else false

/-- The duals of the unsupported conjuncts of `k`: adding any one of them refutes `k`. -/
def collectUnsupDuals (c : CoreTBox p) (sctx : CoupledSearchCtx) : Nat → Nat → Array Nat
  | 0, _ => #[]
  | fuel + 1, k =>
    if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r =>
        collectUnsupDuals c sctx fuel l ++ collectUnsupDuals c sctx fuel r
      | _ =>
        if sctx.isUnsupArr.getD k false then
          match sctx.dualOf.getD k none with
          | some nk => #[nk]
          | none => #[]
        else #[]
    else #[]

/-- Run the chain propagation that critical-ABox searches defer. A flush that changes the graph
restarts the step. -/
def flushChains (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (fuel rem : Nat) : Phase :=
  let prevQ := s.qProcessed
  let prevM := s.rep.size
  let sFlushed := s.propagate c sctx true
  if sFlushed.clashed then .done (.clashed, rem)
  else if sFlushed.qProcessed > prevQ || sFlushed.rep.size > prevM then .done (.tail sFlushed fuel, rem)
  else .next sFlushed rem

end Sabrina.OWL2.SatGraph.Coupled
