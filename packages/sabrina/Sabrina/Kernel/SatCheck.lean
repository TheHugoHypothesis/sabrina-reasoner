import Sabrina.Kernel.SatHelpers
import Sabrina.Calculi.Saturation.RoleAuto

/-!
# Certified saturation derivation-log checker (`Kernel/SatCheck.lean`)

Small kernel checker for global saturation graphs (`Calculi/Saturation/State.lean`).
An untrusted saturation engine emits a flat derivation log (`Array SatStep`); `checkSatLog`
replays each step, checking its local side-conditions against the accumulated `CheckedState`,
and `checkSatLog_sound` proves that every accepted label, loop, edge, path fact, and clash
is a semantic consequence of `p` under `datatypeMap`.

`checkSatStateMatches` links a `CheckedState` to an engine-produced `State` to yield
`SatFactsSound c st i` without unfolding or proving anything about the engine's search.
-/

namespace Sabrina.OWL2.SatGraph.SatCheck

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- A single checked inference step emitted by the saturation engine. -/
inductive SatStep where
  /-- Allocate a new node `v = rep.size` with representative `f` and universal/merged `scope`. -/
  | newNode (f : Nat) (scope : Array Nat)
  /-- `rep[v]` holds at `v`. -/
  | seedRep (v : Nat)
  /-- `scope[v][idx]` holds at `v`. -/
  | seedScope (v idx : Nat)
  /-- `⊤` holds at `v`. -/
  | top (v j : Nat)
  /-- TBox inclusion `c.tbox[idx] = (ante, cons)` fires at `v`. -/
  | tbox (v idx : Nat)
  /-- ABox seed `(nom a, l)` fires at `v` (where `rep[v] = nom a`). -/
  | abox (v j : Nat)
  /-- Conjunction elimination: `conj ∈ labels[v]` with `nodes[conj] = .conj l r`. -/
  | conjElimL (v conj : Nat)
  | conjElimR (v conj : Nat)
  /-- Conjunction introduction: `l, r ∈ labels[v]` with `nodes[conj] = .conj l r`. -/
  | conjIntro (v conj : Nat)
  /-- Disjunction introduction: `l ∈ labels[v]` or `r ∈ labels[v]`. -/
  | disjIntroL (v disj : Nat)
  | disjIntroR (v disj : Nat)
  /-- Disjunction elimination via representative nodes `nodeOf[l]`, `nodeOf[r]`. -/
  | disjElim (v disj j : Nat)
  /-- Flat unit propagation on nested disjunction `disj`: `a` is one disjunct, every other
      disjunct `d` has a dual `nd ∈ labels[v]` listed in `duals` (maps `d ↦ nd`). -/
  | unitProp (v disj a : Nat) (duals : Array (Nat × Nat))
  /-- Existential / `≥1` introduction across an outgoing edge `out[v][edgeIdx]`. -/
  | existIntro (v edgeIdx e : Nat)
  /-- Existential / `≥1` introduction across a self-loop `r ∈ loops[v]`. -/
  | loopExistIntro (v r e : Nat)
  /-- Self-loop from `∃r.Self ∈ labels[v]`, closed under `superRoles`. -/
  | selfLoop (v srcId r' : Nat)
  /-- Reflexive role `c.reflexive[reflIdx]` gives loop `r' ∈ superRoles[r]` at `v`. -/
  | reflLoop (v reflIdx r' : Nat)
  /-- `∃r.Self` introduction from `r ∈ loops[v]`. -/
  | selfIntro (v j r : Nat)
  /-- Universal propagation along a self-loop `r ∈ loops[v]`. -/
  | allLoop (v allId r : Nat)
  /-- Universal propagation from successor `out[v][edgeIdx].target` back to `v`. -/
  | allPred (v edgeIdx allId : Nat)
  /-- Nominal copy: `nomId ∈ labels[v]`, `nodeOf[nomId] = some nomV`, `j ∈ labels[nomV]`. -/
  | nomCopy (v nomId j : Nat)
  /-- Symmetric nominal copy: bare nominal `v` (`rep[v] = {a}`, `scope[v] = []`) has `{b} ∈ labels[v]`
      and `j ∈ labels[v]`, so `j` holds at `nodeOf[{b}]`. -/
  | nomSymCopy (v nomId j : Nat)
  /-- Nominal universal propagation: bare nominal `v` (`{a}`) has edge `out[v][edgeIdx]` to bare nominal
      `w` (`{b}`) and `allId = ∀s.g ∈ labels[v]` with `s ∈ superRoles[edge.role]`, so `g` holds at `w`. -/
  | nomAllSucc (v edgeIdx allId : Nat)
  /-- Data lower-bound implication: `lowId ∈ labels[v]`, `dataImplies p low ante = some true`. -/
  | dataImp (v lowId anteId : Nat)
  /-- Universal weakening: `∀ρ'.z ∈ labels[v]`, `ρ' ∈ superRoles[ρ]`, `z = g` or `g` at `nodeOf[z]`. -/
  | allWeaken (v allSrcId allTgtId : Nat)
  /-- Witness edge from `srcId ∈ labels[v]` (`∃r.f` or `≥n r.f`, `n ≥ 1`) to `w` with
      `rep[w] = f` and each `scope[w][k]` justified by `scopeAlls[k] ∈ labels[v]`. -/
  | addEdge (v srcId w : Nat) (scopeAlls : Array Nat)
  /-- Upgrade `out[v][edgeIdx].count` from `srcId = ≥n r.f ∈ labels[v]`. -/
  | upgradeEdgeCount (v edgeIdx srcId : Nat)
  /-- Functional merge of the groups of `out[v][eIdx1]` and `out[v][eIdx2]` via `funcId ∈ labels[v]`. -/
  | mergeGroups (v funcId eIdx1 eIdx2 : Nat)
  /-- Redirect all edges in group `g` at `v` to `w`. Each justification `(eIdx, allId?)` shows
      the target premise holds at the group witness either via `labels[out[v][eIdx].target]`
      (`none`) or via `allId ∈ labels[v]` along `out[v][eIdx].role` (`some allId`). -/
  | redirectGroup (v g w : Nat) (repJust : Nat × Option Nat) (scopeJusts : Array (Nat × Option Nat))
  /-- Role-chain automaton steps (when certified `RoleAuto` is present). -/
  | pathNil (v q f : Nat)
  | pathEdge (v edgeIdx q q' f : Nat)
  | pathLoop (v r q q' f : Nat)
  | pathConclude (v r f e : Nat)
  | pathConcludeAll (v r allId : Nat)
  /-- Clash rules (`clashed[v] = true`). -/
  | clashBottom (v j : Nat)
  | clashDual (v j1 j2 : Nat)
  | clashUnit (v disj : Nat) (duals : Array (Nat × Nat))
  | clashEdge (v edgeIdx : Nat)
  | clashDisj (v disj : Nat)
  | clashNom (v nomId : Nat)
  | clashLoopIrrefl (v r irreflIdx : Nat)
  | clashLoopAsym (v r asymIdx : Nat)
  | clashLoopDisj (v r1 r2 disjIdx : Nat)
  | clashLoopMax0 (v maxId r : Nat)
  | clashLoopNegSelf (v negSelfId r : Nat)
  | clashEdgeAsym (v edgeIdx asymIdx : Nat)
  | clashEdgeDisj (v edgeIdx disjIdx : Nat)
  | clashCard (v maxId edgeIdx : Nat) (allId? : Option Nat := none)
  | clashCardNom (v edgeIdx nomId : Nat) (allId? : Option Nat := none)
  | clashData (v : Nat) (dataIds : Array Nat)
  deriving Inhabited

/-- Checked outgoing witness edge. -/
structure CheckedEdge where
  role : Nat
  filler : Nat
  target : Nat
  count : Nat
  group : Nat
  deriving Inhabited, BEq

/-- Kernel-checked saturation state built by replaying a `SatStep` log. -/
structure CheckedState where
  nodeOf : Std.HashMap Nat Nat := {}
  rep : Array Nat := #[]
  scope : Array (Array Nat) := #[]
  labels : Array (Std.HashSet Nat) := #[]
  clashed : Array Bool := #[]
  loops : Array (Std.HashSet Nat) := #[]
  out : Array (Array CheckedEdge) := #[]
  pathFacts : Array (Std.HashSet Nat) := #[]
  deriving Inhabited

/-- Semantic soundness of global saturation facts (`st.nodeOf`, `st.clashed`, `st.labels`)
    for a model `i` of `p`. -/
structure SatFactsSound {p : Problem} (c : CoreTBox p) (st : State)
    (i : Interpretation datatypeMap) : Prop where
  clashed : ∀ j v, st.nodeOf[j]? = some v → v < st.rep.size →
    st.clashed.getD v false = true → ∀ x, ¬ holds i x (c.concept j)
  labels : ∀ j v, st.nodeOf[j]? = some v → v < st.rep.size →
    ∀ k ∈ st.labels.getD v {}, ∀ x, holds i x (c.concept j) → holds i x (c.concept k)
  labelList : ∀ j v, st.nodeOf[j]? = some v →
    ∀ k ∈ (st.labelList.getD v #[]).toList, ∀ x, holds i x (c.concept j) → holds i x (c.concept k)

section Checker

variable {p : Problem}

/-- Flatten nested `.disj` nodes (bounded by `fuel`). -/
def flatDisjuncts (t : Table) : Nat → Nat → List Nat
  | 0, i => [i]
  | fuel + 1, i =>
    match t.nodes[i]? with
    | some (.disj l r) => flatDisjuncts t fuel l ++ flatDisjuncts t fuel r
    | _ => [i]

/-- Prebuilt set of sound ABox seed pairs `(nomId, labelId)` for O(1) `SatStep.abox` checking. -/
def buildABoxPairSet (c : CoreTBox p) : Std.HashSet (Nat × Nat) := Id.run do
  let t := c.table
  let mut s : Std.HashSet (Nat × Nat) := {}
  let add := fun (s : Std.HashSet (Nat × Nat)) (a : Individual) (cpt : Concept) =>
    match t.lookup (.nom a true), t.lookup cpt with
    | some n, some l => s.insert (n, l)
    | _, _ => s
  for (a, cpt) in p.classAssertions do
    s := add s a cpt
  for (r, a, b) in p.objAssertions do
    s := add s a (.some (r, false) (.nom b true))
  for (a, b) in p.sameInds do
    s := add s a (.nom b true)
    s := add s b (.nom a true)
  for (dp, a, l) in p.dataAssertions do
    s := add s a (.dataValue dp l true)
  for (dp, a, l) in p.negDataAssertions do
    s := add s a (.dataValue dp l false)
  return s

/-- Check that `j` is justified as a label of the witness for group `g` at `v` via `just`. -/
def checkGroupPremise (c : CoreTBox p) (ix : CoreTBox.Index) (st : CheckedState)
    (v g j : Nat) (just : Nat × Option Nat) : Bool :=
  let (eIdx, allId?) := just
  match (st.out.getD v #[])[eIdx]? with
  | none => false
  | some e =>
    if e.group != g then false
    else match allId? with
      | none => (st.labels.getD e.target {}).contains j
      | some allId =>
        (st.labels.getD v {}).contains allId &&
        match c.table.nodes[allId]? with
        | some (.all s g') => g' == j && (ix.superRoles.getD e.role #[]).contains s
        | _ => false

@[inline] def isTopNode (t : Table) (j : Nat) : Bool :=
  match t.nodes[j]? with | some .top => true | _ => false

@[inline] def isBottomNode (t : Table) (j : Nat) : Bool :=
  match t.nodes[j]? with | some .bottom => true | _ => false

/-- Insert label `j` into node `v` (if `v < st.rep.size`), detaching `labels` for in-place update. -/
@[inline] def addLabel (st : CheckedState) (v j : Nat) : CheckedState :=
  if v < st.rep.size then
    let labs := st.labels
    let st0 := { st with labels := #[] }
    { st0 with labels := labs.modify v (·.insert j) }
  else st

/-- Mark node `v` clashed (if `v < st.rep.size`). -/
@[inline] def setClashed (st : CheckedState) (v : Nat) : CheckedState :=
  if v < st.rep.size then { st with clashed := st.clashed.set! v true } else st

/-- Replay one `SatStep`, applying its conclusion only if its local side-conditions hold. -/
def checkSatStep (c : CoreTBox p) (ix : CoreTBox.Index)
    (aboxPairs : Std.HashSet (Nat × Nat)) (auto? : Option RoleAuto)
    (st : CheckedState) (step : SatStep) : CheckedState :=
  let t := c.table
  match step with
  | .newNode f sc =>
    let v := st.rep.size
    let nodeOf' := if sc.isEmpty && !st.nodeOf.contains f then st.nodeOf.insert f v else st.nodeOf
    { nodeOf := nodeOf'
      rep := st.rep.push f
      scope := st.scope.push sc
      labels := st.labels.push {}
      clashed := st.clashed.push false
      loops := st.loops.push {}
      out := st.out.push #[]
      pathFacts := st.pathFacts.push {} }
  | .seedRep v =>
    if h : v < st.rep.size then addLabel st v st.rep[v] else st
  | .seedScope v idx =>
    if v < st.rep.size then
      match (st.scope.getD v #[])[idx]? with
      | some g => addLabel st v g
      | none => st
    else st
  | .top v j =>
    if v < st.rep.size && isTopNode t j then addLabel st v j else st
  | .tbox v idx =>
    if v < st.rep.size then
      match c.tbox[idx]? with
      | some (ante, cons) =>
        if (st.labels.getD v {}).contains ante then addLabel st v cons else st
      | none => st
    else st
  | .abox v j =>
    if h : v < st.rep.size then
      if aboxPairs.contains (st.rep[v], j) then addLabel st v j else st
    else st
  | .conjElimL v conj =>
    if v < st.rep.size && (st.labels.getD v {}).contains conj then
      match t.nodes[conj]? with
      | some (.conj l _) => addLabel st v l
      | _ => st
    else st
  | .conjElimR v conj =>
    if v < st.rep.size && (st.labels.getD v {}).contains conj then
      match t.nodes[conj]? with
      | some (.conj _ r) => addLabel st v r
      | _ => st
    else st
  | .conjIntro v conj =>
    if v < st.rep.size then
      match t.nodes[conj]? with
      | some (.conj l r) =>
        if (st.labels.getD v {}).contains l && (st.labels.getD v {}).contains r then
          addLabel st v conj
        else st
      | _ => st
    else st
  | .disjIntroL v disj =>
    if v < st.rep.size then
      match t.nodes[disj]? with
      | some (.disj l _) =>
        if (st.labels.getD v {}).contains l then addLabel st v disj else st
      | _ => st
    else st
  | .disjIntroR v disj =>
    if v < st.rep.size then
      match t.nodes[disj]? with
      | some (.disj _ r) =>
        if (st.labels.getD v {}).contains r then addLabel st v disj else st
      | _ => st
    else st
  | .disjElim v disj j =>
    if v < st.rep.size && (st.labels.getD v {}).contains disj then
      match t.nodes[disj]? with
      | some (.disj l r) =>
        match st.nodeOf[l]?, st.nodeOf[r]? with
        | some vl, some vr =>
          let okL := st.clashed.getD vl false || (st.labels.getD vl {}).contains j
          let okR := st.clashed.getD vr false || (st.labels.getD vr {}).contains j
          if okL && okR then addLabel st v j else st
        | _, _ => st
      | _ => st
    else st
  | .unitProp v disj a duals =>
    if v < st.rep.size && (st.labels.getD v {}).contains disj then
      let lab := st.labels.getD v {}
      let ds := flatDisjuncts t t.nodes.size disj
      let ok := ds.all fun d =>
        d == a || duals.any fun (d', nd) =>
          d' == d && lab.contains nd && c.concept nd == (c.concept d).dual
      if ok then addLabel st v a else st
    else st
  | .existIntro v edgeIdx e =>
    if v < st.rep.size then
      match (st.out.getD v #[])[edgeIdx]?, t.nodes[e]? with
      | some edge, some (.some r' f) =>
        if (ix.superRoles.getD edge.role #[]).contains r' &&
            (st.labels.getD edge.target {}).contains f then
          addLabel st v e
        else st
      | some edge, some (.min 1 r' f) =>
        if (ix.superRoles.getD edge.role #[]).contains r' &&
            (st.labels.getD edge.target {}).contains f then
          addLabel st v e
        else st
      | _, _ => st
    else st
  | .loopExistIntro v r e =>
    if v < st.rep.size && (st.loops.getD v {}).contains r then
      let lab := st.labels.getD v {}
      match t.nodes[e]? with
      | some (.some r' f) =>
        if (ix.superRoles.getD r #[]).contains r' && lab.contains f then addLabel st v e else st
      | some (.min 1 r' f) =>
        if (ix.superRoles.getD r #[]).contains r' && lab.contains f then addLabel st v e else st
      | _ => st
    else st
  | .selfLoop v srcId r' =>
    if v < st.rep.size && (st.labels.getD v {}).contains srcId then
      match t.nodes[srcId]? with
      | some (.atom (.self r true)) =>
        match t.lookupRole r with
        | some ρ =>
          let invρ := ix.inverse.getD ρ ρ
          if (ix.superRoles.getD ρ #[]).contains r' ||
              (ρ < t.roles.size && (ix.superRoles.getD invρ #[]).contains r') then
            { st with loops := st.loops.modify v (·.insert r') }
          else st
        | none => st
      | _ => st
    else st
  | .reflLoop v reflIdx r' =>
    if v < st.rep.size then
      match c.reflexive[reflIdx]? with
      | some ρ =>
        if (ix.superRoles.getD ρ #[]).contains r' then
          { st with loops := st.loops.modify v (·.insert r') }
        else st
      | none => st
    else st
  | .selfIntro v j r =>
    if v < st.rep.size && (st.loops.getD v {}).contains r then
      match t.nodes[j]? with
      | some (.atom (.self rOri true)) =>
        if t.lookupRole rOri == some r then addLabel st v j else st
      | _ => st
    else st
  | .allLoop v allId r =>
    if v < st.rep.size && (st.labels.getD v {}).contains allId && (st.loops.getD v {}).contains r then
      match t.nodes[allId]? with
      | some (.all s g) =>
        if (ix.superRoles.getD r #[]).contains s then addLabel st v g else st
      | _ => st
    else st
  | .allPred v edgeIdx allId =>
    if v < st.rep.size then
      match (st.out.getD v #[])[edgeIdx]? with
      | some edge =>
        if (st.labels.getD edge.target {}).contains allId then
          match t.nodes[allId]? with
          | some (.all s g) =>
            let invR := ix.inverse.getD edge.role edge.role
            if edge.role < t.roles.size && (ix.superRoles.getD invR #[]).contains s then
              addLabel st v g
            else st
          | _ => st
        else st
      | none => st
    else st
  | .nomCopy v nomId j =>
    if v < st.rep.size && (st.labels.getD v {}).contains nomId then
      match t.nodes[nomId]?, st.nodeOf[nomId]? with
      | some (.atom (.nom _ true)), some nomV =>
        if (st.labels.getD nomV {}).contains j then addLabel st v j else st
      | _, _ => st
    else st
  | .nomSymCopy v nomId j =>
    if v < st.rep.size && (st.scope.getD v #[]).isEmpty &&
        (st.labels.getD v {}).contains nomId && (st.labels.getD v {}).contains j then
      match t.nodes[st.rep.getD v 0]?, t.nodes[nomId]?, st.nodeOf[nomId]? with
      | some (.atom (.nom _ true)), some (.atom (.nom _ true)), some nomV =>
        addLabel st nomV j
      | _, _, _ => st
    else st
  | .nomAllSucc v edgeIdx allId =>
    if v < st.rep.size && (st.scope.getD v #[]).isEmpty && (st.labels.getD v {}).contains allId then
      match t.nodes[st.rep.getD v 0]?, (st.out.getD v #[])[edgeIdx]?, t.nodes[allId]? with
      | some (.atom (.nom _ true)), some edge, some (.all s g) =>
        if (st.scope.getD edge.target #[]).isEmpty && (ix.superRoles.getD edge.role #[]).contains s then
          match t.nodes[st.rep.getD edge.target 0]? with
          | some (.atom (.nom _ true)) => addLabel st edge.target g
          | _ => st
        else st
      | _, _, _ => st
    else st
  | .dataImp v lowId anteId =>
    if v < st.rep.size && (st.labels.getD v {}).contains lowId then
      match dataLower (c.concept lowId) with
      | some low =>
        if dataImplies p low (c.concept anteId) == some true then addLabel st v anteId else st
      | none => st
    else st
  | .allWeaken v allSrcId allTgtId =>
    if v < st.rep.size && (st.labels.getD v {}).contains allSrcId then
      match t.nodes[allSrcId]?, t.nodes[allTgtId]? with
      | some (.all ρ' z), some (.all ρ g) =>
        if (ix.superRoles.getD ρ #[]).contains ρ' then
          let fillerOk := z == g || match st.nodeOf[z]? with
            | some w => st.clashed.getD w false || (st.labels.getD w {}).contains g
            | none => false
          if fillerOk then addLabel st v allTgtId else st
        else st
      | _, _ => st
    else st
  | .addEdge v srcId w scopeAlls =>
    if h : v < st.rep.size ∧ w < st.rep.size then
      if (st.labels.getD v {}).contains srcId then
        let rf? : Option (Nat × Nat × Nat) :=
          match t.nodes[srcId]? with
          | some (.some r f) => some (r, f, 1)
          | some (.min n r f) => if n ≥ 1 then some (r, f, n) else none
          | _ => none
        match rf? with
        | some (r, f, cnt) =>
          let sc := st.scope.getD w #[]
          let labV := st.labels.getD v {}
          let scOk :=
            st.rep.getD w 0 == f &&
            sc.size == scopeAlls.size &&
            (List.range sc.size).all fun k =>
              let allId := scopeAlls.getD k 0
              labV.contains allId &&
              match t.nodes[allId]? with
              | some (.all s g) => g == sc.getD k 0 && (ix.superRoles.getD r #[]).contains s
              | _ => false
          if scOk then
            let grp := (st.out.getD v #[]).size
            let edge : CheckedEdge := { role := r, filler := f, target := w, count := cnt, group := grp }
            { st with out := st.out.modify v (·.push edge) }
          else st
        | none => st
      else st
    else st
  | .upgradeEdgeCount v edgeIdx srcId =>
    if v < st.rep.size && (st.labels.getD v {}).contains srcId then
      match (st.out.getD v #[])[edgeIdx]?, t.nodes[srcId]? with
      | some edge, some (.min n r f) =>
        if r == edge.role && f == edge.filler then
          { st with out := st.out.modify v (·.modify edgeIdx fun e => { e with count := max n e.count }) }
        else st
      | _, _ => st
    else st
  | .mergeGroups v funcId eIdx1 eIdx2 =>
    if v < st.rep.size && (st.labels.getD v {}).contains funcId then
      match t.nodes[funcId]?, (st.out.getD v #[])[eIdx1]?, (st.out.getD v #[])[eIdx2]? with
      | some (.max 1 s d), some e1, some e2 =>
        let ok1 := (ix.superRoles.getD e1.role #[]).contains s && (st.labels.getD e1.target {}).contains d
        let ok2 := (ix.superRoles.getD e2.role #[]).contains s && (st.labels.getD e2.target {}).contains d
        if ok1 && ok2 then
          let g1 := e1.group
          let g2 := e2.group
          { st with out := st.out.modify v (·.map fun e => if e.group == g2 then { e with group := g1 } else e) }
        else st
      | _, _, _ => st
    else st
  | .redirectGroup v g w repJust scopeJusts =>
    if v < st.rep.size && w < st.rep.size then
      let sc := st.scope.getD w #[]
      let repOk := checkGroupPremise c ix st v g (st.rep.getD w 0) repJust
      let scOk := sc.size == scopeJusts.size &&
        (List.range sc.size).all fun k =>
          checkGroupPremise c ix st v g (sc.getD k 0) (scopeJusts.getD k (0, none))
      if repOk && scOk then
        { st with out := st.out.modify v (·.map fun e => if e.group == g then { e with target := w } else e) }
      else st
    else st
  | .pathNil v q f =>
    match auto? with
    | some auto =>
      if v < st.rep.size && f < pathKeyStride && auto.nullable.getD q false &&
          (st.labels.getD v {}).contains f then
        { st with pathFacts := st.pathFacts.modify v (·.insert (packPathKey q f)) }
      else st
    | none => st
  | .pathEdge v edgeIdx q q' f =>
    match auto? with
    | some auto =>
      if v < st.rep.size && f < pathKeyStride then
        match (st.out.getD v #[])[edgeIdx]? with
        | some edge =>
          if (auto.step.getD q {})[edge.role]? == some q' &&
              (st.pathFacts.getD edge.target {}).contains (packPathKey q' f) then
            { st with pathFacts := st.pathFacts.modify v (·.insert (packPathKey q f)) }
          else st
        | none => st
      else st
    | none => st
  | .pathLoop v r q q' f =>
    match auto? with
    | some auto =>
      if v < st.rep.size && f < pathKeyStride && (st.loops.getD v {}).contains r &&
          (auto.step.getD q {})[r]? == some q' &&
          (st.pathFacts.getD v {}).contains (packPathKey q' f) then
        { st with pathFacts := st.pathFacts.modify v (·.insert (packPathKey q f)) }
      else st
    | none => st
  | .pathConclude v r f e =>
    match auto? with
    | some auto =>
      if v < st.rep.size && r < t.roles.size && f < pathKeyStride &&
          (st.pathFacts.getD v {}).contains (packPathKey (auto.init.getD r 0) f) then
        match t.nodes[e]? with
        | some (.some r' f') =>
          if (ix.superRoles.getD r #[]).contains r' && f' == f then addLabel st v e else st
        | some (.min 1 r' f') =>
          if (ix.superRoles.getD r #[]).contains r' && f' == f then addLabel st v e else st
        | _ => st
      else st
    | none => st
  | .pathConcludeAll v r allId =>
    match auto? with
    | some auto =>
      if v < st.rep.size && r < t.roles.size && allId < pathKeyStride &&
          (st.pathFacts.getD v {}).contains (packPathKey (auto.init.getD r 0) allId) then
        match t.nodes[allId]? with
        | some (.all rInv g) =>
          let invR := ix.inverse.getD r r
          if (ix.superRoles.getD invR #[]).contains rInv then addLabel st v g else st
        | _ => st
      else st
    | none => st
  | .clashBottom v j =>
    if v < st.rep.size && (st.labels.getD v {}).contains j && isBottomNode t j then
      setClashed st v
    else st
  | .clashDual v j1 j2 =>
    if v < st.rep.size && (st.labels.getD v {}).contains j1 &&
        (st.labels.getD v {}).contains j2 && c.concept j2 == (c.concept j1).dual then
      setClashed st v
    else st
  | .clashUnit v disj duals =>
    if v < st.rep.size && (st.labels.getD v {}).contains disj then
      let lab := st.labels.getD v {}
      let ds := flatDisjuncts t t.nodes.size disj
      let ok := ds.all fun d =>
        duals.any fun (d', nd) =>
          d' == d && lab.contains nd && c.concept nd == (c.concept d).dual
      if ok then setClashed st v else st
    else st
  | .clashEdge v edgeIdx =>
    if v < st.rep.size then
      match (st.out.getD v #[])[edgeIdx]? with
      | some edge => if st.clashed.getD edge.target false then setClashed st v else st
      | none => st
    else st
  | .clashDisj v disj =>
    if v < st.rep.size && (st.labels.getD v {}).contains disj then
      match t.nodes[disj]? with
      | some (.disj l r) =>
        match st.nodeOf[l]?, st.nodeOf[r]? with
        | some vl, some vr =>
          if st.clashed.getD vl false && st.clashed.getD vr false then setClashed st v else st
        | _, _ => st
      | _ => st
    else st
  | .clashNom v nomId =>
    if v < st.rep.size && (st.labels.getD v {}).contains nomId then
      match t.nodes[nomId]?, st.nodeOf[nomId]? with
      | some (.atom (.nom _ true)), some nomV =>
        if st.clashed.getD nomV false then setClashed st v else st
      | _, _ => st
    else st
  | .clashLoopIrrefl v r irreflIdx =>
    if v < st.rep.size && (st.loops.getD v {}).contains r then
      match c.irreflexive[irreflIdx]? with
      | some ρ =>
        if (ix.superRoles.getD r #[]).contains ρ then setClashed st v else st
      | none => st
    else st
  | .clashLoopAsym v r asymIdx =>
    if v < st.rep.size && (st.loops.getD v {}).contains r then
      match c.asymmetric[asymIdx]? with
      | some ρ =>
        if (ix.superRoles.getD r #[]).contains ρ then setClashed st v else st
      | none => st
    else st
  | .clashLoopDisj v r1 r2 disjIdx =>
    if v < st.rep.size && (st.loops.getD v {}).contains r1 && (st.loops.getD v {}).contains r2 then
      match c.disjoint[disjIdx]? with
      | some (a, b) =>
        if (ix.superRoles.getD r1 #[]).contains a && (ix.superRoles.getD r2 #[]).contains b then
          setClashed st v
        else st
      | none => st
    else st
  | .clashLoopMax0 v maxId r =>
    if v < st.rep.size && (st.labels.getD v {}).contains maxId && (st.loops.getD v {}).contains r then
      match t.nodes[maxId]? with
      | some (.max 0 s d) =>
        if (ix.superRoles.getD r #[]).contains s && (st.labels.getD v {}).contains d then
          setClashed st v
        else st
      | _ => st
    else st
  | .clashLoopNegSelf v negSelfId r =>
    if v < st.rep.size && (st.labels.getD v {}).contains negSelfId && (st.loops.getD v {}).contains r then
      match t.nodes[negSelfId]? with
      | some (.atom (.self rOri false)) =>
        match t.lookupRole rOri with
        | some ρ => if (ix.superRoles.getD r #[]).contains ρ then setClashed st v else st
        | none => st
      | _ => st
    else st
  | .clashEdgeAsym v edgeIdx asymIdx =>
    if v < st.rep.size then
      match (st.out.getD v #[])[edgeIdx]?, c.asymmetric[asymIdx]? with
      | some edge, some ρ =>
        let sup := ix.superRoles.getD edge.role #[]
        if ρ < t.roles.size && sup.contains ρ && sup.contains (ix.inverse.getD ρ ρ) then
          setClashed st v
        else st
      | _, _ => st
    else st
  | .clashEdgeDisj v edgeIdx disjIdx =>
    if v < st.rep.size then
      match (st.out.getD v #[])[edgeIdx]?, c.disjoint[disjIdx]? with
      | some edge, some (a, b) =>
        let sup := ix.superRoles.getD edge.role #[]
        if (sup.contains a && sup.contains b) ||
           (a < t.roles.size && b < t.roles.size &&
            sup.contains (ix.inverse.getD a a) && sup.contains (ix.inverse.getD b b)) then
          setClashed st v
        else st
      | _, _ => st
    else st
  | .clashCard v maxId edgeIdx allId? =>
    if v < st.rep.size && (st.labels.getD v {}).contains maxId then
      match t.nodes[maxId]?, (st.out.getD v #[])[edgeIdx]? with
      | some (.max m s d), some edge =>
        let scopeForced := match allId? with
          | some allId =>
            (st.labels.getD v {}).contains allId &&
            match t.nodes[allId]? with
            | some (.all s' d') => (ix.superRoles.getD edge.role #[]).contains s' && d' == d
            | _ => false
          | none => false
        let forced :=
          isTopNode t d ||
          (m == 0 && (st.labels.getD edge.target {}).contains d) ||
          edge.filler == d ||
          scopeForced ||
          match st.nodeOf[edge.filler]? with
          | some wf => st.clashed.getD wf false || (st.labels.getD wf {}).contains d
          | none => false
        if edge.count > m && (ix.superRoles.getD edge.role #[]).contains s && forced then
          setClashed st v
        else st
      | _, _ => st
    else st
  | .clashCardNom v edgeIdx nomId allId? =>
    if v < st.rep.size then
      match (st.out.getD v #[])[edgeIdx]?, t.nodes[nomId]? with
      | some edge, some (.atom (.nom _ true)) =>
        let scopeForced := match allId? with
          | some allId =>
            (st.labels.getD v {}).contains allId &&
            match t.nodes[allId]? with
            | some (.all s' d') => (ix.superRoles.getD edge.role #[]).contains s' && d' == nomId
            | _ => false
          | none => false
        let forced :=
          edge.filler == nomId ||
          scopeForced ||
          match st.nodeOf[edge.filler]? with
          | some wf => st.clashed.getD wf false || (st.labels.getD wf {}).contains nomId
          | none => false
        if edge.count > 1 && forced then setClashed st v else st
      | _, _ => st
    else st
  | .clashData v dataIds =>
    if v < st.rep.size then
      let lab := st.labels.getD v {}
      if dataIds.all lab.contains then
        let ds := dataIds.toList.map c.concept
        let csp := SROIQD.Termination.mkSubjectsDataCSP p [(0, ds)] []
        if csp.isSROIQD && (SROIQD.Termination.solveDataCSP csp).isNone then
          setClashed st v
        else st
      else st
    else st

/-- Replay an entire derivation log from an empty `CheckedState`. -/
def checkSatLog (c : CoreTBox p) (auto? : Option RoleAuto) (log : Array SatStep) : CheckedState :=
  let ix := c.index
  let aboxPairs := buildABoxPairSet c
  log.foldl (checkSatStep c ix aboxPairs auto?) {}

/-- Check that every representative node in `st.nodeOf` has its labels and clash bit
    certified by `chk`. -/
def checkSatStateMatches (st : State) (chk : CheckedState) : Bool :=
  st.nodeOf.toList.all fun (j, v) =>
    chk.nodeOf[j]? == some v &&
    decide (v < chk.rep.size) &&
    (!st.clashed.getD v false || chk.clashed.getD v false) &&
    (st.labels.getD v {}).toList.all (fun k => (chk.labels.getD v {}).contains k) &&
    (st.labelList.getD v #[]).all (fun k => (chk.labels.getD v {}).contains k)

/-- Check ABox inconsistency directly from a `CheckedState`:
    1. a declared individual's nominal node is clashed;
    2. `a ≠ b` has `{b}` in `{a}`'s labels;
    3. `¬r(a, b)` has a nominal node with `{a}` and a loop/edge witnessing `r(a, b)`. -/
def checkABoxInconsistent (c : CoreTBox p) (chk : CheckedState) (abox : ABoxSeeds) : Bool :=
  let t := c.table
  let ix := c.index
  let nodeOfInd := fun (a : Individual) =>
    (t.lookup (.nom a true)).bind fun i => chk.nodeOf[i]?
  let holdsNom := fun (v : Nat) (b : Individual) =>
    match t.lookup (.nom b true) with
    | some j => (chk.labels.getD v {}).contains j
    | none => false
  let indClash := abox.individuals.any fun a =>
    match nodeOfInd a with
    | some v => chk.clashed.getD v false
    | none => false
  let diffClash := p.diffInds.any fun (a, b) =>
    (nodeOfInd a).any (holdsNom · b)
  let negObjClash :=
    if p.negObjAssertions.isEmpty then false
    else
      let nomReps : List Nat := chk.nodeOf.toList.filterMap fun (j, u) =>
        match t.nodes[j]? with
        | some (.atom (.nom _ true)) => some u
        | _ => none
      p.negObjAssertions.any fun (r, a, b) =>
        match t.lookupRole (r, false) with
        | none => false
        | some ρ =>
          let invρ := ix.inverse.getD ρ ρ
          nomReps.any fun u =>
            (holdsNom u a && (
              ((chk.loops.getD u {}).contains ρ && holdsNom u b) ||
              (chk.out.getD u #[]).any fun e =>
                (ix.superRoles.getD e.role #[]).contains ρ && holdsNom e.target b)) ||
            (holdsNom u b && ρ < t.roles.size &&
              (chk.out.getD u #[]).any fun e =>
                (ix.superRoles.getD e.role #[]).contains invρ && holdsNom e.target a)
  indClash || diffClash || negObjClash

end Checker

/-! ### Soundness of `checkSatLog` -/

section Soundness

variable {p : Problem}

/-- Semantic premise of node `v` in `CheckedState`: `rep[v]` and every `g ∈ scope[v]`. -/
def chkPremise (c : CoreTBox p) (i : Interpretation datatypeMap) (st : CheckedState)
    (v : Nat) (x : i.Object) : Prop :=
  holds i x (c.concept (st.rep.getD v 0)) ∧
  ∀ g ∈ (st.scope.getD v #[]).toList, holds i x (c.concept g)

/-- Semantic invariant preserved by every `checkSatStep`. -/
structure CheckedSound (c : CoreTBox p) (i : Interpretation datatypeMap)
    (auto? : Option RoleAuto) (st : CheckedState) : Prop where
  scopeSize : st.scope.size = st.rep.size
  labelsSize : st.labels.size = st.rep.size
  clashedSize : st.clashed.size = st.rep.size
  loopsSize : st.loops.size = st.rep.size
  outSize : st.out.size = st.rep.size
  pathSize : st.pathFacts.size = st.rep.size
  nodeOfSound : ∀ j v, st.nodeOf[j]? = some v →
    v < st.rep.size ∧ st.rep.getD v 0 = j ∧ st.scope.getD v #[] = #[]
  labelsSound : ∀ v, v < st.rep.size → ∀ j ∈ st.labels.getD v {},
    ∀ x, chkPremise c i st v x → holds i x (c.concept j)
  clashedSound : ∀ v, v < st.rep.size → st.clashed.getD v false = true →
    ∀ x, ¬ chkPremise c i st v x
  loopsSound : ∀ v, v < st.rep.size → ∀ r ∈ st.loops.getD v {},
    ∀ x, chkPremise c i st v x → holdsOriented i (c.role r) x x
  outTargetLt : ∀ v, v < st.rep.size → ∀ e ∈ (st.out.getD v #[]).toList,
    e.target < st.rep.size ∧ e.group < (st.out.getD v #[]).size
  outCountSound : ∀ v, v < st.rep.size → ∀ e ∈ (st.out.getD v #[]).toList,
    ∀ x, chkPremise c i st v x →
      AtLeast e.count (fun y => holdsOriented i (c.role e.role) x y ∧ holds i y (c.concept e.filler))
  outGroupSound : ∀ v, v < st.rep.size → ∀ g,
    (∃ e ∈ (st.out.getD v #[]).toList, e.group = g) →
    ∀ x, chkPremise c i st v x →
      ∃ y, ∀ e ∈ (st.out.getD v #[]).toList, e.group = g →
        holdsOriented i (c.role e.role) x y ∧ holds i y (c.concept e.filler) ∧
        chkPremise c i st e.target y
  pathSound : ∀ auto, auto? = some auto →
    ∀ v, v < st.rep.size → ∀ k ∈ st.pathFacts.getD v {},
      ∀ x, chkPremise c i st v x →
        ∃ y w, AutoWord auto (unpackPathQ k) w ∧
          objPath i (w.map c.role) x y ∧ holds i y (c.concept (unpackPathF k))

theorem checkedSound_empty (c : CoreTBox p) (i : Interpretation datatypeMap)
    (auto? : Option RoleAuto) : CheckedSound c i auto? {} := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j v h; simp at h
  · intro v hv; simp at hv
  · intro v hv; simp at hv
  · intro v hv; simp at hv
  · intro v hv; simp at hv
  · intro v hv; simp at hv
  · intro v hv; simp at hv
  · intro _ _ v hv; simp at hv

private theorem flatDisjuncts_holds_iff (c : CoreTBox p) (i : Interpretation datatypeMap) :
    ∀ (fuel j : Nat) (x : i.Object),
      holds i x (c.concept j) ↔ ∃ d ∈ flatDisjuncts c.table fuel j, holds i x (c.concept d)
  | 0, j, x => by simp [flatDisjuncts]
  | fuel + 1, j, x => by
    unfold flatDisjuncts
    cases hn : c.table.nodes[j]? with
    | none => simp
    | some nd =>
      cases nd with
      | disj l r =>
        have hdisj := c.concept_of_node_disj hn
        rw [hdisj]
        simp only [holds, List.mem_append]
        constructor
        · rintro (hl | hr)
          · obtain ⟨d, hd, hdx⟩ := (flatDisjuncts_holds_iff c i fuel l x).mp hl
            exact ⟨d, .inl hd, hdx⟩
          · obtain ⟨d, hd, hdx⟩ := (flatDisjuncts_holds_iff c i fuel r x).mp hr
            exact ⟨d, .inr hd, hdx⟩
        · rintro ⟨d, hd | hd, hdx⟩
          · exact .inl ((flatDisjuncts_holds_iff c i fuel l x).mpr ⟨d, hd, hdx⟩)
          · exact .inr ((flatDisjuncts_holds_iff c i fuel r x).mpr ⟨d, hd, hdx⟩)
      | _ => simp

private theorem holds_dual_false {dm : DatatypeMap} (i : Interpretation dm) (d : Concept) (x : i.Object) :
    holds i x d → holds i x d.dual → False := by
  intro h1 h2
  exact (holds_dual i x d).mp h2 h1

private theorem buildABoxPairSet_sound (c : CoreTBox p) (i : Interpretation datatypeMap)
    (hm : p.Models i) :
    ∀ nl ∈ buildABoxPairSet c, ∀ x, holds i x (c.concept nl.1) → holds i x (c.concept nl.2) := by
  have addSound : ∀ (s : Std.HashSet (Nat × Nat)) (a : Individual) (cpt : Concept),
      (∀ nl ∈ s, ∀ x, holds i x (c.concept nl.1) → holds i x (c.concept nl.2)) →
      holds i (i.individuals a) cpt →
      ∀ nl ∈ (match c.table.lookup (.nom a true), c.table.lookup cpt with
        | some n, some l => s.insert (n, l) | _, _ => s),
        ∀ x, holds i x (c.concept nl.1) → holds i x (c.concept nl.2) := by
    intro s a cpt hs ha nl hnl x hx
    cases h1 : c.table.lookup (.nom a true) with
    | none => simp [h1] at hnl; exact hs nl hnl x hx
    | some n =>
      cases h2 : c.table.lookup cpt with
      | none => simp [h1, h2] at hnl; exact hs nl hnl x hx
      | some l =>
        simp only [h1, h2] at hnl
        rcases Std.HashSet.mem_insert.mp hnl with heq | h0
        · have heq' : (n, l) = nl := beq_iff_eq.mp heq
          subst heq'
          rw [c.concept_eq_of_getElem? (Table.lookup_spec h1)] at hx
          rw [c.concept_eq_of_getElem? (Table.lookup_spec h2)]
          have : x = i.individuals a := hx
          subst this; exact ha
        · exact hs nl h0 x hx
  unfold buildABoxPairSet
  dsimp only
  let P (s : Std.HashSet (Nat × Nat)) : Prop :=
    ∀ nl ∈ s, ∀ x, holds i x (c.concept nl.1) → holds i x (c.concept nl.2)
  refine id_bind_inv P P ?_ fun s1 hs1 =>
    id_bind_inv P P ?_ fun s2 hs2 =>
      id_bind_inv P P ?_ fun s3 hs3 =>
        id_bind_inv P P ?_ fun s4 hs4 =>
          id_bind_inv P P ?_ fun s5 hs5 => by simp only [Id.run_pure]; exact hs5
  · apply forIn_list_inv P (fun _ h => by simp at h)
    intro ac hac s hs
    simp only [Id.run_pure]
    exact addSound s ac.1 ac.2 hs (hm.classAssertions ac hac)
  · apply forIn_list_inv P hs1
    intro rab hrab s hs
    simp only [Id.run_pure]
    exact addSound s rab.2.1 (.some (rab.1, false) (.nom rab.2.2 true)) hs
      ⟨i.individuals rab.2.2, hm.objAssertions rab hrab, rfl⟩
  · apply forIn_list_inv P hs2
    intro ab hab s hs
    simp only [Id.run_pure]
    have habEq : i.individuals ab.1 = i.individuals ab.2 := hm.sameInds ab hab
    have hs' := addSound s ab.1 (.nom ab.2 true) hs habEq
    exact addSound _ ab.2 (.nom ab.1 true) hs' habEq.symm
  · apply forIn_list_inv P hs3
    intro dal hdal s hs
    simp only [Id.run_pure]
    exact addSound s dal.2.1 (.dataValue dal.1 dal.2.2 true) hs (hm.dataAssertions dal hdal)
  · apply forIn_list_inv P hs4
    intro dal hdal s hs
    simp only [Id.run_pure]
    exact addSound s dal.2.1 (.dataValue dal.1 dal.2.2 false) hs (hm.negDataAssertions dal hdal)

private theorem addLabel_sound {c : CoreTBox p} {i : Interpretation datatypeMap}
    {auto? : Option RoleAuto} {st : CheckedState} {v j : Nat}
    (hs : CheckedSound c i auto? st)
    (hj : v < st.rep.size → ∀ x, chkPremise c i st v x → holds i x (c.concept j)) :
    CheckedSound c i auto? (addLabel st v j) := by
  unfold addLabel
  split
  · rename_i hv
    refine ⟨hs.scopeSize, by simp [hs.labelsSize], hs.clashedSize, hs.loopsSize,
      hs.outSize, hs.pathSize, hs.nodeOfSound, ?_, hs.clashedSound, hs.loopsSound,
      hs.outTargetLt, hs.outCountSound, hs.outGroupSound, hs.pathSound⟩
    intro u hu k hk x hx
    rcases mem_getD_modify_insert_set st.labels v u j k hk with h0 | ⟨rfl, heq, _⟩
    · exact hs.labelsSound u hu k h0 x hx
    · have : j = k := beq_iff_eq.mp heq
      subst this; exact hj hv x hx
  · exact hs

private theorem setClashed_sound {c : CoreTBox p} {i : Interpretation datatypeMap}
    {auto? : Option RoleAuto} {st : CheckedState} {v : Nat}
    (hs : CheckedSound c i auto? st)
    (hcl : v < st.rep.size → ∀ x, ¬ chkPremise c i st v x) :
    CheckedSound c i auto? (setClashed st v) := by
  unfold setClashed
  split
  · rename_i hv
    refine ⟨hs.scopeSize, hs.labelsSize, by simp [hs.clashedSize], hs.loopsSize,
      hs.outSize, hs.pathSize, hs.nodeOfSound, hs.labelsSound, ?_, hs.loopsSound,
      hs.outTargetLt, hs.outCountSound, hs.outGroupSound, hs.pathSound⟩
    intro u hu hcu x hx
    by_cases heq : v = u
    · subst heq; exact hcl hv x hx
    · have hget : (st.clashed.set! v true).getD u false = st.clashed.getD u false := by
        have hu' : u < st.clashed.size := hs.clashedSize ▸ hu
        simp [Array.set!, Array.getD_eq_getD_getElem?, hu', heq]
      rw [hget] at hcu
      exact hs.clashedSound u hu hcu x hx
  · exact hs

private theorem addLoop_sound {c : CoreTBox p} {i : Interpretation datatypeMap}
    {auto? : Option RoleAuto} {st : CheckedState} {v r : Nat}
    (hs : CheckedSound c i auto? st) (hv : v < st.rep.size)
    (hr : ∀ x, chkPremise c i st v x → holdsOriented i (c.role r) x x) :
    CheckedSound c i auto? { st with loops := st.loops.modify v (·.insert r) } := by
  refine ⟨hs.scopeSize, hs.labelsSize, hs.clashedSize, by simp [hs.loopsSize],
    hs.outSize, hs.pathSize, hs.nodeOfSound, hs.labelsSound, hs.clashedSound, ?_,
    hs.outTargetLt, hs.outCountSound, hs.outGroupSound, hs.pathSound⟩
  intro u hu r' hr' x hx
  rcases mem_getD_modify_insert_set st.loops v u r r' hr' with h0 | ⟨rfl, heq, _⟩
  · exact hs.loopsSound u hu r' h0 x hx
  · have : r = r' := beq_iff_eq.mp heq
    subst this; exact hr x hx

private theorem addPath_sound {c : CoreTBox p} {i : Interpretation datatypeMap}
    {auto : RoleAuto} {st : CheckedState} {v q f : Nat}
    (hs : CheckedSound c i (some auto) st) (hv : v < st.rep.size) (hf : f < pathKeyStride)
    (hp : ∀ x, chkPremise c i st v x →
      ∃ y w, AutoWord auto q w ∧ objPath i (w.map c.role) x y ∧ holds i y (c.concept f)) :
    CheckedSound c i (some auto) { st with pathFacts := st.pathFacts.modify v (·.insert (packPathKey q f)) } := by
  refine ⟨hs.scopeSize, hs.labelsSize, hs.clashedSize, hs.loopsSize,
    hs.outSize, by simp [hs.pathSize], hs.nodeOfSound, hs.labelsSound, hs.clashedSound,
    hs.loopsSound, hs.outTargetLt, hs.outCountSound, hs.outGroupSound, ?_⟩
  intro auto' hauto u hu k hk x hx
  cases hauto
  rcases mem_getD_modify_insert_set st.pathFacts v u (packPathKey q f) k hk with h0 | ⟨rfl, heq, _⟩
  · exact hs.pathSound auto rfl u hu k h0 x hx
  · have : packPathKey q f = k := beq_iff_eq.mp heq
    subst this
    rw [unpackPathQ_packPathKey hf, unpackPathF_packPathKey hf]
    exact hp x hx

private theorem nodup_singleton {α : Type} (x : α) : [x].Nodup :=
  List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

private theorem mem_toList_of_getElem? {α : Type} {a : Array α} {k : Nat} {x : α}
    (h : a[k]? = some x) : x ∈ a.toList :=
  Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)

private theorem getD_push_lt {α : Type} (a : Array α) (x d : α) {k : Nat} (hk : k < a.size) :
    (a.push x).getD k d = a.getD k d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega),
      Option.getD_some, Array.getElem_push_lt hk,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]

private theorem getD_push_eq {α : Type} (a : Array α) (x d : α) :
    (a.push x).getD a.size d = x := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp),
      Option.getD_some, Array.getElem_push_eq]

private theorem checkGroupPremise_sound {c : CoreTBox p} {i : Interpretation datatypeMap}
    (hm : p.Models i) {auto? : Option RoleAuto} {st : CheckedState}
    (hs : CheckedSound c i auto? st) {v g j : Nat} {just : Nat × Option Nat}
    (hv : v < st.rep.size)
    (hchk : checkGroupPremise c c.index st v g j just = true)
    {x y : i.Object} (hx : chkPremise c i st v x)
    (hy : ∀ e ∈ (st.out.getD v #[]).toList, e.group = g →
      holdsOriented i (c.role e.role) x y ∧ holds i y (c.concept e.filler) ∧
      chkPremise c i st e.target y) :
    holds i y (c.concept j) := by
  unfold checkGroupPremise at hchk
  rcases just with ⟨eIdx, allId?⟩
  dsimp only at hchk
  cases he : (st.out.getD v #[])[eIdx]? with
  | none => rw [he] at hchk; simp at hchk
  | some e =>
    simp only [he] at hchk
    have heMem : e ∈ (st.out.getD v #[]).toList := mem_toList_of_getElem? he
    by_cases hgrp : e.group = g
    · have hne : (e.group != g) = false := by simp [hgrp]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchk
      obtain ⟨hrel, _, hpremT⟩ := hy e heMem hgrp
      have htLt : e.target < st.rep.size := (hs.outTargetLt v hv e heMem).1
      cases allId? with
      | none =>
        exact hs.labelsSound e.target htLt j (mem_of_contains_hashSet hchk) y hpremT
      | some allId =>
        simp only [Bool.and_eq_true] at hchk
        obtain ⟨hallMem, hallNode⟩ := hchk
        cases hnd : c.table.nodes[allId]? with
        | none => simp [hnd] at hallNode
        | some nd =>
          cases nd with
          | all s g' =>
            simp only [hnd, Bool.and_eq_true, beq_iff_eq] at hallNode
            obtain ⟨rfl, hsup⟩ := hallNode
            have hallH := hs.labelsSound v hv allId (mem_of_contains_hashSet hallMem) x hx
            rw [c.concept_of_node_all hnd] at hallH
            exact hallH y (c.index_superRoles_sound i hm (mem_of_contains_array hsup) x y hrel)
          | _ => simp [hnd] at hallNode
    · have hne : (e.group != g) = true := by simp [hgrp]
      simp [hne] at hchk

private theorem isTopNode_concept {c : CoreTBox p} {j : Nat} (h : isTopNode c.table j = true) :
    c.concept j = .top := by
  unfold isTopNode at h
  cases hnd : c.table.nodes[j]? with
  | none => simp [hnd] at h
  | some nd =>
    cases nd with
    | top =>
      have hok := c.wf.nodes j (Table.lt_of_getElem? hnd)
      unfold Table.NodeOK at hok
      rw [hnd] at hok
      cases hc : c.table.concepts[j]? with
      | none => rw [hc] at hok; exact False.elim hok
      | some cj => rw [hc] at hok; rw [c.concept_eq_of_getElem? hc, hok]
    | _ => simp [hnd] at h

private theorem isBottomNode_concept {c : CoreTBox p} {j : Nat} (h : isBottomNode c.table j = true) :
    c.concept j = .bottom := by
  unfold isBottomNode at h
  cases hnd : c.table.nodes[j]? with
  | none => simp [hnd] at h
  | some nd =>
    cases nd with
    | bottom => exact c.concept_of_node_bottom hnd
    | _ => simp [hnd] at h

private theorem chkPremise_newNode {c : CoreTBox p} {i : Interpretation datatypeMap}
    {st : CheckedState} (hs : st.scope.size = st.rep.size)
    {f : Nat} {sc : Array Nat} {u : Nat} (hu : u < st.rep.size) (x : i.Object) :
    chkPremise c i { st with
      nodeOf := if sc.isEmpty && !st.nodeOf.contains f then st.nodeOf.insert f st.rep.size else st.nodeOf
      rep := st.rep.push f, scope := st.scope.push sc, labels := st.labels.push {},
      clashed := st.clashed.push false, loops := st.loops.push {},
      out := st.out.push #[], pathFacts := st.pathFacts.push {} } u x ↔
    chkPremise c i st u x := by
  have hrep : (st.rep.push f).getD u 0 = st.rep.getD u 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega),
        Option.getD_some, Array.getElem_push_lt hu,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu, Option.getD_some]
  have hsc : (st.scope.push sc).getD u #[] = st.scope.getD u #[] := by
    have hu' : u < st.scope.size := hs ▸ hu
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega),
        Option.getD_some, Array.getElem_push_lt hu',
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu', Option.getD_some]
  simp [chkPremise, hrep, hsc]

/-- Every `checkSatStep` preserves `CheckedSound`. -/
theorem checkSatStep_sound (c : CoreTBox p) (i : Interpretation datatypeMap) (hm : p.Models i)
    {auto? : Option RoleAuto}
    (hauto : ∀ auto, auto? = some auto → RoleAutoSound c auto)
    {st : CheckedState} (hs : CheckedSound c i auto? st) (step : SatStep) :
    CheckedSound c i auto? (checkSatStep c c.index (buildABoxPairSet c) auto? st step) := by
  cases step with
  | newNode f sc =>
    unfold checkSatStep; dsimp only
    let st' : CheckedState :=
      { nodeOf := if sc.isEmpty && !st.nodeOf.contains f then st.nodeOf.insert f st.rep.size else st.nodeOf
        rep := st.rep.push f, scope := st.scope.push sc, labels := st.labels.push {},
        clashed := st.clashed.push false, loops := st.loops.push {},
        out := st.out.push #[], pathFacts := st.pathFacts.push {} }
    have hprem : ∀ u, u < st.rep.size → ∀ x, chkPremise c i st' u x ↔ chkPremise c i st u x :=
      fun u hu x => chkPremise_newNode hs.scopeSize hu x
    refine ⟨by simp [st', hs.scopeSize], by simp [st', hs.labelsSize],
      by simp [st', hs.clashedSize], by simp [st', hs.loopsSize],
      by simp [st', hs.outSize], by simp [st', hs.pathSize], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j v hv
      dsimp only [st'] at hv ⊢
      split at hv
      · rename_i hcond
        simp only [Bool.and_eq_true, Array.isEmpty_iff] at hcond
        rw [Std.HashMap.getElem?_insert] at hv
        split at hv
        · rename_i hfj
          have hfj' : f = j := beq_iff_eq.mp hfj
          simp only [Option.some.injEq] at hv
          subst hfj'; subst hv
          refine ⟨by simp, getD_push_eq st.rep f 0, ?_⟩
          rw [← hs.scopeSize, getD_push_eq, hcond.1]
        · obtain ⟨hlt, hrep, hsc⟩ := hs.nodeOfSound j v hv
          refine ⟨by simp; omega, ?_, ?_⟩
          · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega),
              Option.getD_some, Array.getElem_push_lt hlt]
            simpa [Array.getD_eq_getD_getElem?, hlt] using hrep
          · have hlt' : v < st.scope.size := hs.scopeSize ▸ hlt
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega),
              Option.getD_some, Array.getElem_push_lt hlt']
            simpa [Array.getD_eq_getD_getElem?, hlt'] using hsc
      · obtain ⟨hlt, hrep, hsc⟩ := hs.nodeOfSound j v hv
        refine ⟨by simp; omega, ?_, ?_⟩
        · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega),
            Option.getD_some, Array.getElem_push_lt hlt]
          simpa [Array.getD_eq_getD_getElem?, hlt] using hrep
        · have hlt' : v < st.scope.size := hs.scopeSize ▸ hlt
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega),
            Option.getD_some, Array.getElem_push_lt hlt']
          simpa [Array.getD_eq_getD_getElem?, hlt'] using hsc
    · intro u hu j hj x hx
      simp only [st', Array.size_push] at hu
      by_cases hlt : u < st.rep.size
      · have hlt' : u < st.labels.size := hs.labelsSize ▸ hlt
        have hj' : j ∈ st.labels.getD u {} := by
          dsimp only [st'] at hj; rwa [getD_push_lt _ _ _ hlt'] at hj
        exact hs.labelsSound u hlt j hj' x ((hprem u hlt x).mp hx)
      · have heq : u = st.rep.size := by omega
        subst heq
        dsimp only [st'] at hj
        rw [← hs.labelsSize, getD_push_eq] at hj
        simp at hj
    · intro u hu hcu x hx
      simp only [st', Array.size_push] at hu
      by_cases hlt : u < st.rep.size
      · have hlt' : u < st.clashed.size := hs.clashedSize ▸ hlt
        have hcu' : st.clashed.getD u false = true := by
          dsimp only [st'] at hcu; rwa [getD_push_lt _ _ _ hlt'] at hcu
        exact hs.clashedSound u hlt hcu' x ((hprem u hlt x).mp hx)
      · have heq : u = st.rep.size := by omega
        subst heq
        dsimp only [st'] at hcu
        rw [← hs.clashedSize, getD_push_eq] at hcu
        cases hcu
    · intro u hu r hr x hx
      simp only [st', Array.size_push] at hu
      by_cases hlt : u < st.rep.size
      · have hlt' : u < st.loops.size := hs.loopsSize ▸ hlt
        have hr' : r ∈ st.loops.getD u {} := by
          dsimp only [st'] at hr; rwa [getD_push_lt _ _ _ hlt'] at hr
        exact hs.loopsSound u hlt r hr' x ((hprem u hlt x).mp hx)
      · have heq : u = st.rep.size := by omega
        subst heq
        dsimp only [st'] at hr
        rw [← hs.loopsSize, getD_push_eq] at hr
        simp at hr
    · intro u hu e he
      simp only [st', Array.size_push] at hu ⊢
      by_cases hlt : u < st.rep.size
      · have hlt' : u < st.out.size := hs.outSize ▸ hlt
        have houtEq : (st'.out.getD u #[]) = st.out.getD u #[] := getD_push_lt _ _ _ hlt'
        rw [houtEq] at he ⊢
        obtain ⟨ht, hg⟩ := hs.outTargetLt u hlt e he
        exact ⟨by omega, hg⟩
      · have heq : u = st.rep.size := by omega
        subst heq
        dsimp only [st'] at he
        rw [← hs.outSize, getD_push_eq] at he
        simp at he
    · intro u hu e he x hx
      simp only [st', Array.size_push] at hu
      by_cases hlt : u < st.rep.size
      · have hlt' : u < st.out.size := hs.outSize ▸ hlt
        have he' : e ∈ (st.out.getD u #[]).toList := by
          dsimp only [st'] at he; rwa [getD_push_lt _ _ _ hlt'] at he
        exact hs.outCountSound u hlt e he' x ((hprem u hlt x).mp hx)
      · have heq : u = st.rep.size := by omega
        subst heq
        dsimp only [st'] at he
        rw [← hs.outSize, getD_push_eq] at he
        simp at he
    · intro u hu g ⟨e0, he0, hg0⟩ x hx
      simp only [st', Array.size_push] at hu
      by_cases hlt : u < st.rep.size
      · have hlt' : u < st.out.size := hs.outSize ▸ hlt
        have houtEq : (st'.out.getD u #[]) = st.out.getD u #[] := getD_push_lt _ _ _ hlt'
        rw [houtEq] at he0 ⊢
        obtain ⟨y, hy⟩ := hs.outGroupSound u hlt g ⟨e0, he0, hg0⟩ x ((hprem u hlt x).mp hx)
        refine ⟨y, fun e he hge => ?_⟩
        obtain ⟨hr, hf, hpt⟩ := hy e he hge
        exact ⟨hr, hf, (hprem e.target (hs.outTargetLt u hlt e he).1 y).mpr hpt⟩
      · have heq : u = st.rep.size := by omega
        subst heq
        dsimp only [st'] at he0
        rw [← hs.outSize, getD_push_eq] at he0
        simp at he0
    · intro auto ha u hu k hk x hx
      simp only [st', Array.size_push] at hu
      by_cases hlt : u < st.rep.size
      · have hlt' : u < st.pathFacts.size := hs.pathSize ▸ hlt
        have hk' : k ∈ st.pathFacts.getD u {} := by
          dsimp only [st'] at hk; rwa [getD_push_lt _ _ _ hlt'] at hk
        exact hs.pathSound auto ha u hlt k hk' x ((hprem u hlt x).mp hx)
      · have heq : u = st.rep.size := by omega
        subst heq
        dsimp only [st'] at hk
        rw [← hs.pathSize, getD_push_eq] at hk
        simp at hk
  | seedRep v =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hv
      refine addLabel_sound hs fun _ x hx => ?_
      have hget : st.rep.getD v 0 = st.rep[v] := by simp [Array.getD_eq_getD_getElem?, hv]
      exact hget ▸ hx.1
    · exact hs
  | seedScope v idx =>
    unfold checkSatStep; dsimp only
    split
    · split
      · rename_i hv g hg
        exact addLabel_sound hs fun _ x hx => hx.2 g (mem_toList_of_getElem? hg)
      · exact hs
    · exact hs
  | top v j =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      refine addLabel_sound hs fun _ x _ => ?_
      rw [isTopNode_concept hcond.2]; trivial
    · exact hs
  | tbox v idx =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hv
      split
      · rename_i ante cons htb
        split
        · rename_i hmem
          refine addLabel_sound hs fun _ x hx => ?_
          have hante := hs.labelsSound v hv ante (mem_of_contains_hashSet hmem) x hx
          exact (c.tbox_iff i).mpr hm.tbox (ante, cons) (mem_toList_of_getElem? htb) x hante
        · exact hs
      · exact hs
    · exact hs
  | abox v j =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hv
      split
      · rename_i hmem
        refine addLabel_sound hs fun _ x hx => ?_
        have hget : st.rep.getD v 0 = st.rep[v] := by simp [Array.getD_eq_getD_getElem?, hv]
        exact buildABoxPairSet_sound c i hm (st.rep[v], j) (mem_of_contains_hashSet hmem) x (hget ▸ hx.1)
      · exact hs
    · exact hs
  | conjElimL v conj =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i l r hnd
        refine addLabel_sound hs fun _ x hx => ?_
        have h := hs.labelsSound v hcond.1 conj (mem_of_contains_hashSet hcond.2) x hx
        rw [c.concept_of_node_conj hnd] at h; exact h.1
      · exact hs
    · exact hs
  | conjElimR v conj =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i l r hnd
        refine addLabel_sound hs fun _ x hx => ?_
        have h := hs.labelsSound v hcond.1 conj (mem_of_contains_hashSet hcond.2) x hx
        rw [c.concept_of_node_conj hnd] at h; exact h.2
      · exact hs
    · exact hs
  | conjIntro v conj =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hv
      split
      · rename_i l r hnd
        split
        · rename_i hlr
          simp only [Bool.and_eq_true] at hlr
          refine addLabel_sound hs fun _ x hx => ?_
          rw [c.concept_of_node_conj hnd]
          exact ⟨hs.labelsSound v hv l (mem_of_contains_hashSet hlr.1) x hx,
                 hs.labelsSound v hv r (mem_of_contains_hashSet hlr.2) x hx⟩
        · exact hs
      · exact hs
    · exact hs
  | disjIntroL v disj =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hv
      split
      · rename_i l r hnd
        split
        · rename_i hl
          refine addLabel_sound hs fun _ x hx => ?_
          rw [c.concept_of_node_disj hnd]
          exact .inl (hs.labelsSound v hv l (mem_of_contains_hashSet hl) x hx)
        · exact hs
      · exact hs
    · exact hs
  | disjIntroR v disj =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hv
      split
      · rename_i l r hnd
        split
        · rename_i hr
          refine addLabel_sound hs fun _ x hx => ?_
          rw [c.concept_of_node_disj hnd]
          exact .inr (hs.labelsSound v hv r (mem_of_contains_hashSet hr) x hx)
        · exact hs
      · exact hs
    · exact hs
  | disjElim v disj j =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i l r hnd
        split
        · rename_i vl vr hvl hvr
          split
          · rename_i hok
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
            obtain ⟨hvlLt, hvlRep, hvlSc⟩ := hs.nodeOfSound l vl hvl
            obtain ⟨hvrLt, hvrRep, hvrSc⟩ := hs.nodeOfSound r vr hvr
            refine addLabel_sound hs fun _ x hx => ?_
            have hd := hs.labelsSound v hcond.1 disj (mem_of_contains_hashSet hcond.2) x hx
            rw [c.concept_of_node_disj hnd] at hd
            rcases hd with hl | hr
            · have hpl : chkPremise c i st vl x := ⟨hvlRep ▸ hl, by simp [hvlSc]⟩
              rcases hok.1 with hcl | hmem
              · exact False.elim (hs.clashedSound vl hvlLt hcl x hpl)
              · exact hs.labelsSound vl hvlLt j (mem_of_contains_hashSet hmem) x hpl
            · have hpr : chkPremise c i st vr x := ⟨hvrRep ▸ hr, by simp [hvrSc]⟩
              rcases hok.2 with hcl | hmem
              · exact False.elim (hs.clashedSound vr hvrLt hcl x hpr)
              · exact hs.labelsSound vr hvrLt j (mem_of_contains_hashSet hmem) x hpr
          · exact hs
        · exact hs
      · exact hs
    · exact hs
  | unitProp v disj a duals =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i hok
        refine addLabel_sound hs fun _ x hx => ?_
        have hd := hs.labelsSound v hcond.1 disj (mem_of_contains_hashSet hcond.2) x hx
        obtain ⟨d, hdMem, hdx⟩ := (flatDisjuncts_holds_iff c i c.table.nodes.size disj x).mp hd
        have hstep := List.all_eq_true.mp hok d hdMem
        simp only [Bool.or_eq_true, beq_iff_eq] at hstep
        rcases hstep with rfl | hany
        · exact hdx
        · obtain ⟨idx, hidx, _, _, hpair⟩ := Array.any_iff_exists.mp hany
          simp only [Bool.and_eq_true, beq_iff_eq] at hpair
          obtain ⟨⟨hd'Eq, hndMem⟩, hndDual⟩ := hpair
          have hndH := hs.labelsSound v hcond.1 (duals[idx]'hidx).2 (mem_of_contains_hashSet hndMem) x hx
          rw [hndDual] at hndH
          exact False.elim (holds_dual_false i (c.concept d) x hdx hndH)
      · exact hs
    · exact hs
  | existIntro v edgeIdx e =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hv
      split
      · rename_i edge r' f he hnd
        have heMem : edge ∈ (st.out.getD v #[]).toList := mem_toList_of_getElem? he
        have htLt : edge.target < st.rep.size := (hs.outTargetLt v hv edge heMem).1
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          refine addLabel_sound hs fun _ x hx => ?_
          obtain ⟨y, hy⟩ := hs.outGroupSound v hv edge.group ⟨edge, heMem, rfl⟩ x hx
          obtain ⟨hrel, _, hpt⟩ := hy edge heMem rfl
          rw [c.concept_of_node_some hnd]
          exact ⟨y, c.index_superRoles_sound i hm (mem_of_contains_array hcond.1) x y hrel,
            hs.labelsSound edge.target htLt f (mem_of_contains_hashSet hcond.2) y hpt⟩
        · exact hs
      · rename_i edge r' f he hnd
        have heMem : edge ∈ (st.out.getD v #[]).toList := mem_toList_of_getElem? he
        have htLt : edge.target < st.rep.size := (hs.outTargetLt v hv edge heMem).1
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          refine addLabel_sound hs fun _ x hx => ?_
          obtain ⟨y, hy⟩ := hs.outGroupSound v hv edge.group ⟨edge, heMem, rfl⟩ x hx
          obtain ⟨hrel, _, hpt⟩ := hy edge heMem rfl
          rw [c.concept_of_node_min hnd]
          exact ⟨[y], rfl, nodup_singleton y, fun z hz => by
            rw [List.mem_singleton.mp hz]
            exact ⟨c.index_superRoles_sound i hm (mem_of_contains_array hcond.1) x y hrel,
              hs.labelsSound edge.target htLt f (mem_of_contains_hashSet hcond.2) y hpt⟩⟩
        · exact hs
      · exact hs
    · exact hs
  | loopExistIntro v r e =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i r' f hnd
        split
        · rename_i hsf
          simp only [Bool.and_eq_true] at hsf
          refine addLabel_sound hs fun _ x hx => ?_
          rw [c.concept_of_node_some hnd]
          exact ⟨x, c.index_superRoles_sound i hm (mem_of_contains_array hsf.1) x x
              (hs.loopsSound v hcond.1 r (mem_of_contains_hashSet hcond.2) x hx),
            hs.labelsSound v hcond.1 f (mem_of_contains_hashSet hsf.2) x hx⟩
        · exact hs
      · rename_i r' f hnd
        split
        · rename_i hsf
          simp only [Bool.and_eq_true] at hsf
          refine addLabel_sound hs fun _ x hx => ?_
          rw [c.concept_of_node_min hnd]
          exact ⟨[x], rfl, nodup_singleton x, fun z hz => by
            rw [List.mem_singleton.mp hz]
            exact ⟨c.index_superRoles_sound i hm (mem_of_contains_array hsf.1) x x
                (hs.loopsSound v hcond.1 r (mem_of_contains_hashSet hcond.2) x hx),
              hs.labelsSound v hcond.1 f (mem_of_contains_hashSet hsf.2) x hx⟩⟩
        · exact hs
      · exact hs
    · exact hs
  | selfLoop v srcId r' =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i r hnd
        split
        · rename_i ρ hlr
          split
          · rename_i hsup
            refine addLoop_sound hs hcond.1 fun x hx => ?_
            have hself := hs.labelsSound v hcond.1 srcId (mem_of_contains_hashSet hcond.2) x hx
            rw [c.concept_of_node_atom hnd] at hself
            have hρ : c.role ρ = r := c.role_eq_of_getElem? (Table.lookupRole_spec hlr)
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsup
            rcases hsup with h1 | ⟨hρLt, h2⟩
            · exact c.index_superRoles_sound i hm (mem_of_contains_array h1) x x (hρ ▸ hself)
            · have hinv : holdsOriented i (c.role (c.index.inverse.getD ρ ρ)) x x := by
                rw [(c.index_inverse_sound hρLt).2]
                exact (CoreTBox.holdsOriented_converse i (c.role ρ) x x).mpr (hρ ▸ hself)
              exact c.index_superRoles_sound i hm (mem_of_contains_array h2) x x hinv
          · exact hs
        · exact hs
      · exact hs
    · exact hs
  | reflLoop v reflIdx r' =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hv
      split
      · rename_i ρ hrf
        split
        · rename_i hsup
          refine addLoop_sound hs hv fun x _ => ?_
          have hrefl := (c.reflexive_iff i).mpr hm.reflexive ρ (mem_toList_of_getElem? hrf) x
          exact c.index_superRoles_sound i hm (mem_of_contains_array hsup) x x hrefl
        · exact hs
      · exact hs
    · exact hs
  | selfIntro v j r =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i rOri hnd
        split
        · rename_i hlr
          have hlr' : c.table.lookupRole rOri = some r := beq_iff_eq.mp hlr
          refine addLabel_sound hs fun _ x hx => ?_
          rw [c.concept_of_node_atom hnd]
          have hrEq : c.role r = rOri := c.role_eq_of_getElem? (Table.lookupRole_spec hlr')
          exact hrEq ▸ hs.loopsSound v hcond.1 r (mem_of_contains_hashSet hcond.2) x hx
        · exact hs
      · exact hs
    · exact hs
  | allLoop v allId r =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i s g hnd
        split
        · rename_i hsup
          refine addLabel_sound hs fun _ x hx => ?_
          have hall := hs.labelsSound v hcond.1.1 allId (mem_of_contains_hashSet hcond.1.2) x hx
          rw [c.concept_of_node_all hnd] at hall
          exact hall x (c.index_superRoles_sound i hm (mem_of_contains_array hsup) x x
            (hs.loopsSound v hcond.1.1 r (mem_of_contains_hashSet hcond.2) x hx))
        · exact hs
      · exact hs
    · exact hs
  | allPred v edgeIdx allId =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hv
      split
      · rename_i edge he
        split
        · rename_i hallMem
          split
          · rename_i s g hnd
            split
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              have heMem : edge ∈ (st.out.getD v #[]).toList := mem_toList_of_getElem? he
              have htLt : edge.target < st.rep.size := (hs.outTargetLt v hv edge heMem).1
              refine addLabel_sound hs fun _ x hx => ?_
              obtain ⟨y, hy⟩ := hs.outGroupSound v hv edge.group ⟨edge, heMem, rfl⟩ x hx
              obtain ⟨hrel, _, hpt⟩ := hy edge heMem rfl
              have hall := hs.labelsSound edge.target htLt allId (mem_of_contains_hashSet hallMem) y hpt
              rw [c.concept_of_node_all hnd] at hall
              have hinv : holdsOriented i (c.role (c.index.inverse.getD edge.role edge.role)) y x := by
                rw [(c.index_inverse_sound hcond.1).2]
                exact (CoreTBox.holdsOriented_converse i (c.role edge.role) y x).mpr hrel
              exact hall x (c.index_superRoles_sound i hm (mem_of_contains_array hcond.2) y x hinv)
            · exact hs
          · exact hs
        · exact hs
      · exact hs
    · exact hs
  | nomCopy v nomId j =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i a nomV hnd hnv
        split
        · rename_i hjMem
          obtain ⟨hnvLt, hnvRep, hnvSc⟩ := hs.nodeOfSound nomId nomV hnv
          refine addLabel_sound hs fun _ x hx => ?_
          have hnom := hs.labelsSound v hcond.1 nomId (mem_of_contains_hashSet hcond.2) x hx
          have hpNom : chkPremise c i st nomV x := ⟨hnvRep ▸ hnom, by simp [hnvSc]⟩
          exact hs.labelsSound nomV hnvLt j (mem_of_contains_hashSet hjMem) x hpNom
        · exact hs
      · exact hs
    · exact hs
  | nomSymCopy v nomId j =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff] at hcond
      obtain ⟨⟨⟨hv, hvSc⟩, hnomMem⟩, hjMem⟩ := hcond
      split
      · rename_i a b nomV hndV hndNom hnv
        obtain ⟨hnvLt, hnvRep, hnvSc⟩ := hs.nodeOfSound nomId nomV hnv
        refine addLabel_sound hs fun _ x hx => ?_
        have hpa : chkPremise c i st v (i.individuals a) := by
          refine ⟨?_, by simp [hvSc]⟩
          rw [c.concept_of_node_atom hndV]; rfl
        have hab : i.individuals a = i.individuals b := by
          have := hs.labelsSound v hv nomId (mem_of_contains_hashSet hnomMem) (i.individuals a) hpa
          rwa [c.concept_of_node_atom hndNom] at this
        have hxb : x = i.individuals b := by
          have := hx.1
          rw [hnvRep, c.concept_of_node_atom hndNom] at this
          exact this
        have hxa : x = i.individuals a := hxb.trans hab.symm
        rw [hxa]
        exact hs.labelsSound v hv j (mem_of_contains_hashSet hjMem) (i.individuals a) hpa
      · exact hs
    · exact hs
  | nomAllSucc v edgeIdx allId =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff] at hcond
      obtain ⟨⟨hv, hvSc⟩, hallMem⟩ := hcond
      split
      · rename_i a edge s g hndV he hndAll
        split
        · rename_i hts
          simp only [Bool.and_eq_true, Array.isEmpty_iff] at hts
          split
          · rename_i b hndW
            have heMem : edge ∈ (st.out.getD v #[]).toList := mem_toList_of_getElem? he
            refine addLabel_sound hs fun _ x hx => ?_
            have hpa : chkPremise c i st v (i.individuals a) := by
              refine ⟨?_, by simp [hvSc]⟩
              rw [c.concept_of_node_atom hndV]; rfl
            obtain ⟨y, hy⟩ := hs.outGroupSound v hv edge.group ⟨edge, heMem, rfl⟩ (i.individuals a) hpa
            obtain ⟨hrel, _, hpy⟩ := hy edge heMem rfl
            have hyb : y = i.individuals b := by
              have := hpy.1; rwa [c.concept_of_node_atom hndW] at this
            have hxb : x = i.individuals b := by
              have := hx.1; rwa [c.concept_of_node_atom hndW] at this
            have hall := hs.labelsSound v hv allId (mem_of_contains_hashSet hallMem) (i.individuals a) hpa
            rw [c.concept_of_node_all hndAll] at hall
            rw [hxb, ← hyb]
            exact hall y (c.index_superRoles_sound i hm (mem_of_contains_array hts.2) (i.individuals a) y hrel)
          · exact hs
        · exact hs
      · exact hs
    · exact hs
  | dataImp v lowId anteId =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i low hlow
        split
        · rename_i himp
          refine addLabel_sound hs fun _ x hx => ?_
          exact dataImplies_sound i hm hlow (beq_iff_eq.mp himp) x
            (hs.labelsSound v hcond.1 lowId (mem_of_contains_hashSet hcond.2) x hx)
        · exact hs
      · exact hs
    · exact hs
  | allWeaken v allSrcId allTgtId =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i ρ' z ρ g hsrc htgt
        split
        · rename_i hsup
          by_cases hfok : (z == g || match st.nodeOf[z]? with
              | some w => st.clashed.getD w false || (st.labels.getD w {}).contains g
              | none => false) = true
          · rw [ite_eq_left hfok]
            refine addLabel_sound hs fun _ x hx => ?_
            have hsrcH := hs.labelsSound v hcond.1 allSrcId (mem_of_contains_hashSet hcond.2) x hx
            rw [c.concept_of_node_all hsrc] at hsrcH
            rw [c.concept_of_node_all htgt]
            intro y hρ
            have hz : holds i y (c.concept z) :=
              hsrcH y (c.index_superRoles_sound i hm (mem_of_contains_array hsup) x y hρ)
            simp only [Bool.or_eq_true, beq_iff_eq] at hfok
            rcases hfok with rfl | hnode
            · exact hz
            · cases hw : st.nodeOf[z]? with
              | none => simp [hw] at hnode
              | some w =>
                simp only [hw, Bool.or_eq_true] at hnode
                obtain ⟨hwLt, hwRep, hwSc⟩ := hs.nodeOfSound z w hw
                have hpw : chkPremise c i st w y := ⟨hwRep ▸ hz, by simp [hwSc]⟩
                rcases hnode with hcl | hgm
                · exact False.elim (hs.clashedSound w hwLt hcl y hpw)
                · exact hs.labelsSound w hwLt g (mem_of_contains_hashSet hgm) y hpw
          · rw [ite_eq_right hfok]; exact hs
        · exact hs
      · exact hs
    · exact hs
  | addEdge v srcId w scopeAlls =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hvw
      obtain ⟨hv, hw⟩ := hvw
      split
      · rename_i hsrcMem
        split
        · rename_i r f cnt hrf
          split
          · rename_i hscOk
            simp only [Bool.and_eq_true, beq_iff_eq] at hscOk
            obtain ⟨⟨hrepW, hscSz⟩, hallSc⟩ := hscOk
            have hcntPos : 1 ≤ cnt ∧ ∀ x, chkPremise c i st v x →
                AtLeast cnt (fun y => holdsOriented i (c.role r) x y ∧ holds i y (c.concept f)) := by
              split at hrf
              · rename_i r0 f0 hnd
                simp only [Option.some.injEq, Prod.mk.injEq] at hrf
                obtain ⟨rfl, rfl, rfl⟩ := hrf
                refine ⟨Nat.le_refl 1, fun x hx => ?_⟩
                have h := hs.labelsSound v hv srcId (mem_of_contains_hashSet hsrcMem) x hx
                rw [c.concept_of_node_some hnd] at h
                obtain ⟨y, hyr, hyf⟩ := h
                exact ⟨[y], rfl, nodup_singleton y, fun z hz => by
                  rw [List.mem_singleton.mp hz]; exact ⟨hyr, hyf⟩⟩
              · rename_i n0 r0 f0 hnd
                split at hrf
                · rename_i hn1
                  simp only [Option.some.injEq, Prod.mk.injEq] at hrf
                  obtain ⟨rfl, rfl, rfl⟩ := hrf
                  refine ⟨hn1, fun x hx => ?_⟩
                  have h := hs.labelsSound v hv srcId (mem_of_contains_hashSet hsrcMem) x hx
                  rw [c.concept_of_node_min hnd] at h
                  exact h
                · cases hrf
              · cases hrf
            let newE : CheckedEdge := { role := r, filler := f, target := w, count := cnt, group := (st.out.getD v #[]).size }
            refine ⟨hs.scopeSize, hs.labelsSize, hs.clashedSize, hs.loopsSize,
              by simp [hs.outSize], hs.pathSize, hs.nodeOfSound, hs.labelsSound,
              hs.clashedSound, hs.loopsSound, ?_, ?_, ?_, hs.pathSound⟩
            · intro u hu e he
              have hszGe : (st.out.getD u #[]).size ≤ ((st.out.modify v (·.push newE)).getD u #[]).size := by
                by_cases huo : u < st.out.size
                · have huo' : u < (st.out.modify v (·.push newE)).size := by simpa using huo
                  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem huo',
                    Array.getElem?_eq_getElem huo, Option.getD_some, Array.getElem_modify]
                  split <;> simp
                · simp [Array.getD_eq_getD_getElem?, huo]
              rcases (mem_getD_modify_push st.out v u newE e).mp he with h0 | ⟨rfl, rfl, _⟩
              · obtain ⟨ht, hg⟩ := hs.outTargetLt u hu e h0
                exact ⟨ht, Nat.lt_of_lt_of_le hg hszGe⟩
              · refine ⟨hw, ?_⟩
                have hvu : v < st.out.size := hs.outSize ▸ hv
                have hvu' : v < (st.out.modify v (·.push newE)).size := by simpa using hvu
                have hszPush : ((st.out.modify v (·.push newE)).getD v #[]).size = (st.out.getD v #[]).size + 1 := by
                  simp [Array.getD_eq_getD_getElem?, hvu, hvu', Array.getElem_modify, Array.size_push]
                rw [hszPush]; exact Nat.lt_succ_self _
            · intro u hu e he x hx
              rcases (mem_getD_modify_push st.out v u newE e).mp he with h0 | ⟨rfl, rfl, _⟩
              · exact hs.outCountSound u hu e h0 x hx
              · exact hcntPos.2 x hx
            · intro u hu g ⟨e0, he0, hg0⟩ x hx
              by_cases huv : v = u
              · subst huv
                by_cases hgn : g = (st.out.getD v #[]).size
                · subst hgn
                  obtain ⟨y, hyr, hyf⟩ := atLeast_one_exists (hcntPos.2 x hx) hcntPos.1
                  have hpremW : chkPremise c i st w y := by
                    refine ⟨?_, fun scElem hscElem => ?_⟩
                    · have hrepW' : st.rep.getD w 0 = f := by
                        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw, Option.getD_some]
                        exact hrepW
                      exact hrepW' ▸ hyf
                    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hscElem
                    have hkLt : k < (st.scope.getD w #[]).size := by simpa using hk
                    have hstep := List.all_eq_true.mp hallSc k (List.mem_range.mpr hkLt)
                    simp only [Bool.and_eq_true] at hstep
                    obtain ⟨hallMem, hallNode⟩ := hstep
                    split at hallNode
                    · rename_i s g' hnd
                      simp only [Bool.and_eq_true, beq_iff_eq] at hallNode
                      obtain ⟨hgEq, hsup⟩ := hallNode
                      have hscEq : (st.scope.getD w #[]).getD k 0 = scElem := by
                        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkLt, Option.getD_some]
                        exact hget
                      rw [← hscEq, ← hgEq]
                      have hallH := hs.labelsSound v hv (scopeAlls.getD k 0) (mem_of_contains_hashSet hallMem) x hx
                      rw [c.concept_of_node_all hnd] at hallH
                      exact hallH y (c.index_superRoles_sound i hm (mem_of_contains_array hsup) x y hyr)
                    · cases hallNode
                  refine ⟨y, fun e he hge => ?_⟩
                  rcases (mem_getD_modify_push st.out v v newE e).mp he with h0 | ⟨_, rfl, _⟩
                  · exact absurd hge (Nat.ne_of_lt (hs.outTargetLt v hv e h0).2)
                  · exact ⟨hyr, hyf, hpremW⟩
                · rcases (mem_getD_modify_push st.out v v newE e0).mp he0 with h0 | ⟨_, rfl, _⟩
                  · obtain ⟨y, hy⟩ := hs.outGroupSound v hv g ⟨e0, h0, hg0⟩ x hx
                    refine ⟨y, fun e he hge => ?_⟩
                    rcases (mem_getD_modify_push st.out v v newE e).mp he with h1 | ⟨_, rfl, _⟩
                    · exact hy e h1 hge
                    · exact absurd hge.symm hgn
                  · exact absurd hg0.symm hgn
              · have he0' : e0 ∈ (st.out.getD u #[]).toList := by
                  rcases (mem_getD_modify_push st.out v u newE e0).mp he0 with h0 | ⟨heq, _, _⟩
                  · exact h0
                  · exact absurd heq huv
                obtain ⟨y, hy⟩ := hs.outGroupSound u hu g ⟨e0, he0', hg0⟩ x hx
                refine ⟨y, fun e he hge => ?_⟩
                rcases (mem_getD_modify_push st.out v u newE e).mp he with h1 | ⟨heq, _, _⟩
                · exact hy e h1 hge
                · exact absurd heq huv
          · exact hs
        · exact hs
      · exact hs
    · exact hs
  | upgradeEdgeCount v edgeIdx srcId =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i edge n r f he hnd
        split
        · rename_i hrf
          simp only [Bool.and_eq_true, beq_iff_eq] at hrf
          obtain ⟨rfl, rfl⟩ := hrf
          have hmemMod : ∀ u e, e ∈ ((st.out.modify v (·.modify edgeIdx fun e0 => { e0 with count := max n e0.count })).getD u #[]).toList ↔
              (v = u ∧ u < st.out.size ∧ ∃ idx, ∃ h : idx < (st.out.getD u #[]).size,
                e = if idx = edgeIdx then { (st.out.getD u #[])[idx]'h with count := max n ((st.out.getD u #[])[idx]'h).count }
                    else (st.out.getD u #[])[idx]'h) ∨
              (v ≠ u ∧ e ∈ (st.out.getD u #[]).toList) := by
            intro u e
            by_cases hu : u < st.out.size
            · have hu' : u < (st.out.modify v (·.modify edgeIdx fun e0 => { e0 with count := max n e0.count })).size := by simpa using hu
              simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu',
                Array.getElem?_eq_getElem hu, Option.getD_some, Array.getElem_modify]
              by_cases hvu : v = u
              · subst hvu
                simp only [↓reduceIte, hu, ne_eq, not_true_eq_false, false_and, or_false, true_and]
                constructor
                · intro hmem
                  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
                  have hidx' : idx < st.out[v].size := by simpa using hidx
                  refine ⟨idx, hidx', ?_⟩
                  by_cases hi : idx = edgeIdx
                  · subst hi; simp [Array.getElem_modify]
                  · simp [Array.getElem_modify, hi, Ne.symm hi]
                · rintro ⟨idx, hidx, rfl⟩
                  have hidx' : idx < (st.out[v].modify edgeIdx fun e0 => { e0 with count := max n e0.count }).size := by
                    simpa using hidx
                  have : (st.out[v].modify edgeIdx fun e0 => { e0 with count := max n e0.count })[idx]'hidx' =
                      if idx = edgeIdx then { st.out[v][idx]'hidx with count := max n (st.out[v][idx]'hidx).count }
                      else st.out[v][idx]'hidx := by
                    by_cases hi : idx = edgeIdx
                    · subst hi; simp [Array.getElem_modify]
                    · simp [Array.getElem_modify, hi, Ne.symm hi]
                  rw [← this]
                  exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
              · simp [hvu]
            · simp [Array.getD_eq_getD_getElem?, hu]
          have hszEq : ∀ u, ((st.out.modify v (·.modify edgeIdx fun e0 => { e0 with count := max n e0.count })).getD u #[]).size =
              (st.out.getD u #[]).size := by
            intro u
            by_cases hu : u < st.out.size
            · have hu' : u < (st.out.modify v (·.modify edgeIdx fun e0 => { e0 with count := max n e0.count })).size := by simpa using hu
              simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu',
                Array.getElem?_eq_getElem hu, Option.getD_some, Array.getElem_modify]
              split <;> simp
            · simp [Array.getD_eq_getD_getElem?, hu]
          refine ⟨hs.scopeSize, hs.labelsSize, hs.clashedSize, hs.loopsSize,
            by simp [hs.outSize], hs.pathSize, hs.nodeOfSound, hs.labelsSound,
            hs.clashedSound, hs.loopsSound, ?_, ?_, ?_, hs.pathSound⟩
          · intro u hu e he'
            rcases (hmemMod u e).mp he' with ⟨rfl, _, idx, hidx, rfl⟩ | ⟨_, h0⟩
            · rw [hszEq v]
              have h0 : (st.out.getD v #[])[idx]'hidx ∈ (st.out.getD v #[]).toList :=
                Array.mem_toList_iff.mpr (Array.getElem_mem _)
              by_cases hi : idx = edgeIdx
              · simpa [hi] using hs.outTargetLt v hu _ h0
              · simpa [hi] using hs.outTargetLt v hu _ h0
            · rw [hszEq u]; exact hs.outTargetLt u hu e h0
          · intro u hu e he' x hx
            rcases (hmemMod u e).mp he' with ⟨rfl, _, idx, hidx, rfl⟩ | ⟨_, h0⟩
            · have h0 : (st.out.getD v #[])[idx]'hidx ∈ (st.out.getD v #[]).toList :=
                Array.mem_toList_iff.mpr (Array.getElem_mem _)
              by_cases hi : idx = edgeIdx
              · subst hi
                simp only [↓reduceIte]
                have hgetEq : (st.out.getD v #[])[idx]'hidx = edge := by
                  have h1 := Array.getElem?_eq_getElem hidx; rw [he] at h1; exact Option.some.inj h1.symm
                rw [hgetEq]
                by_cases hle : n ≤ edge.count
                · rw [Nat.max_eq_right hle]
                  exact hs.outCountSound v hu edge (mem_toList_of_getElem? he) x hx
                · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]
                  have hmin := hs.labelsSound v hu srcId (mem_of_contains_hashSet hcond.2) x hx
                  rwa [c.concept_of_node_min hnd] at hmin
              · simp only [hi, ↓reduceIte]; exact hs.outCountSound v hu _ h0 x hx
            · exact hs.outCountSound u hu e h0 x hx
          · intro u hu g ⟨e0, he0, hg0⟩ x hx
            rcases (hmemMod u e0).mp he0 with ⟨rfl, _, idx0, hidx0, rfl⟩ | ⟨hne, h0⟩
            · have h0 : (st.out.getD v #[])[idx0]'hidx0 ∈ (st.out.getD v #[]).toList :=
                Array.mem_toList_iff.mpr (Array.getElem_mem _)
              have hg0' : ((st.out.getD v #[])[idx0]'hidx0).group = g := by
                by_cases hi0 : idx0 = edgeIdx
                · simpa [hi0] using hg0
                · simpa [hi0] using hg0
              obtain ⟨y, hy⟩ := hs.outGroupSound v hu g ⟨_, h0, hg0'⟩ x hx
              refine ⟨y, fun e he' hge => ?_⟩
              rcases (hmemMod v e).mp he' with ⟨_, _, idx, hidx, rfl⟩ | ⟨hne, _⟩
              · have h1 : (st.out.getD v #[])[idx]'hidx ∈ (st.out.getD v #[]).toList :=
                  Array.mem_toList_iff.mpr (Array.getElem_mem _)
                by_cases hi : idx = edgeIdx
                · subst hi
                  simp only [↓reduceIte] at hge ⊢
                  exact hy _ h1 hge
                · simp only [hi, ↓reduceIte] at hge ⊢
                  exact hy _ h1 hge
              · exact absurd rfl hne
            · obtain ⟨y, hy⟩ := hs.outGroupSound u hu g ⟨e0, h0, hg0⟩ x hx
              refine ⟨y, fun e he' hge => ?_⟩
              rcases (hmemMod u e).mp he' with ⟨heq, _, _, _, _⟩ | ⟨_, h1⟩
              · exact absurd heq hne
              · exact hy e h1 hge
        · exact hs
      · exact hs
    · exact hs
  | mergeGroups v funcId eIdx1 eIdx2 =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i s d e1 e2 hnd he1 he2
        split
        · rename_i hok
          simp only [Bool.and_eq_true] at hok
          obtain ⟨⟨hsup1, hd1⟩, ⟨hsup2, hd2⟩⟩ := hok
          have he1Mem : e1 ∈ (st.out.getD v #[]).toList := mem_toList_of_getElem? he1
          have he2Mem : e2 ∈ (st.out.getD v #[]).toList := mem_toList_of_getElem? he2
          let upd := fun (e : CheckedEdge) => if e.group == e2.group then { e with group := e1.group } else e
          have hmemUpd : ∀ u e, e ∈ ((st.out.modify v (·.map upd)).getD u #[]).toList ↔
              (v = u ∧ u < st.out.size ∧ ∃ e0 ∈ (st.out.getD u #[]).toList, e = upd e0) ∨
              (v ≠ u ∧ e ∈ (st.out.getD u #[]).toList) := by
            intro u e
            by_cases hu : u < st.out.size
            · have hu' : u < (st.out.modify v (·.map upd)).size := by simpa using hu
              simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu',
                Array.getElem?_eq_getElem hu, Option.getD_some, Array.getElem_modify]
              by_cases hvu : v = u
              · subst hvu
                simp only [↓reduceIte, Array.toList_map, List.mem_map, hu, ne_eq, not_true_eq_false,
                  false_and, or_false, true_and]
                exact ⟨fun ⟨e0, h0, h1⟩ => ⟨e0, h0, h1.symm⟩, fun ⟨e0, h0, h1⟩ => ⟨e0, h0, h1.symm⟩⟩
              · simp [hvu]
            · have hu' : ¬ u < (st.out.modify v (·.map upd)).size := by simpa using hu
              simp [Array.getD_eq_getD_getElem?, hu, hu']
          refine ⟨hs.scopeSize, hs.labelsSize, hs.clashedSize, hs.loopsSize,
            by simp [hs.outSize], hs.pathSize, hs.nodeOfSound, hs.labelsSound,
            hs.clashedSound, hs.loopsSound, ?_, ?_, ?_, hs.pathSound⟩
          · intro u hu e he
            have hszEq : ((st.out.modify v (·.map upd)).getD u #[]).size = (st.out.getD u #[]).size := by
              by_cases huo : u < st.out.size
              · have huo' : u < (st.out.modify v (·.map upd)).size := by simpa using huo
                simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem huo',
                  Array.getElem?_eq_getElem huo, Option.getD_some, Array.getElem_modify]
                split <;> simp
              · simp [Array.getD_eq_getD_getElem?, huo]
            rcases (hmemUpd u e).mp he with ⟨hvu, _, e0, he0, rfl⟩ | ⟨_, h0⟩
            · subst hvu
              dsimp only [upd] at hszEq ⊢
              rw [hszEq]
              split
              · exact ⟨(hs.outTargetLt v hu e0 he0).1, by
                  simpa [Array.getD_eq_getD_getElem?, hs.outSize ▸ hu] using (hs.outTargetLt v hu e1 he1Mem).2⟩
              · simpa [Array.getD_eq_getD_getElem?, hs.outSize ▸ hu] using hs.outTargetLt v hu e0 he0
            · dsimp only [upd] at hszEq; rw [hszEq]; exact hs.outTargetLt u hu e h0
          · intro u hu e he x hx
            rcases (hmemUpd u e).mp he with ⟨_, _, e0, he0, rfl⟩ | ⟨_, h0⟩
            · have hr : (upd e0).role = e0.role := by unfold upd; split <;> rfl
              have hf : (upd e0).filler = e0.filler := by unfold upd; split <;> rfl
              have hc : (upd e0).count = e0.count := by unfold upd; split <;> rfl
              rw [hr, hf, hc]; exact hs.outCountSound u hu e0 he0 x hx
            · exact hs.outCountSound u hu e h0 x hx
          · intro u hu g ⟨e0, he0, hg0⟩ x hx
            rcases (hmemUpd u e0).mp he0 with ⟨rfl, _, e0', he0', rfl⟩ | ⟨hne, h0⟩
            · by_cases hge1 : g = e1.group
              · subst hge1
                obtain ⟨y1, hy1⟩ := hs.outGroupSound v hcond.1 e1.group ⟨e1, he1Mem, rfl⟩ x hx
                obtain ⟨y2, hy2⟩ := hs.outGroupSound v hcond.1 e2.group ⟨e2, he2Mem, rfl⟩ x hx
                have hyEq : y1 = y2 := by
                  have hfunc := hs.labelsSound v hcond.1 funcId (mem_of_contains_hashSet hcond.2) x hx
                  rw [c.concept_of_node_max hnd] at hfunc
                  obtain ⟨hr1, _, hp1⟩ := hy1 e1 he1Mem rfl
                  obtain ⟨hr2, _, hp2⟩ := hy2 e2 he2Mem rfl
                  have hs1 := c.index_superRoles_sound i hm (mem_of_contains_array hsup1) x y1 hr1
                  have hs2 := c.index_superRoles_sound i hm (mem_of_contains_array hsup2) x y2 hr2
                  have hdy1 := hs.labelsSound e1.target (hs.outTargetLt v hcond.1 e1 he1Mem).1 d
                    (mem_of_contains_hashSet hd1) y1 hp1
                  have hdy2 := hs.labelsSound e2.target (hs.outTargetLt v hcond.1 e2 he2Mem).1 d
                    (mem_of_contains_hashSet hd2) y2 hp2
                  exact Classical.byContradiction fun hne12 =>
                    hfunc ⟨[y1, y2], rfl, by simp [hne12], fun z hz => by
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
                      rcases hz with rfl | rfl
                      · exact ⟨hs1, hdy1⟩
                      · exact ⟨hs2, hdy2⟩⟩
                subst hyEq
                refine ⟨y1, fun e he hge => ?_⟩
                rcases (hmemUpd v e).mp he with ⟨_, _, eo, heo, rfl⟩ | ⟨hne, _⟩
                · unfold upd at hge ⊢
                  split at hge
                  · rename_i heq2
                    simp only [heq2, ↓reduceIte]
                    exact hy2 eo heo (beq_iff_eq.mp heq2)
                  · rename_i hne2
                    simp only [hne2, ↓reduceIte]
                    exact hy1 eo heo hge
                · exact absurd rfl hne
              · have hne2 : e0'.group ≠ e2.group := by
                  intro heq
                  have : (upd e0').group = e1.group := by simp [upd, heq]
                  exact hge1 (hg0.symm.trans this)
                have hgEq : e0'.group = g := by
                  have : (upd e0').group = e0'.group := by simp [upd, hne2]
                  exact this.symm.trans hg0
                obtain ⟨y, hy⟩ := hs.outGroupSound v hcond.1 g ⟨e0', he0', hgEq⟩ x hx
                refine ⟨y, fun e he hge => ?_⟩
                rcases (hmemUpd v e).mp he with ⟨_, _, eo, heo, rfl⟩ | ⟨hne, _⟩
                · have hneo : eo.group ≠ e2.group := by
                    intro heq
                    have : (upd eo).group = e1.group := by simp [upd, heq]
                    exact hge1 (hge.symm.trans this)
                  have hupd : upd eo = eo := by simp [upd, hneo]
                  rw [hupd] at hge ⊢
                  exact hy eo heo hge
                · exact absurd rfl hne
            · obtain ⟨y, hy⟩ := hs.outGroupSound u hu g ⟨e0, h0, hg0⟩ x hx
              refine ⟨y, fun e he hge => ?_⟩
              rcases (hmemUpd u e).mp he with ⟨heq, _, _, _, _⟩ | ⟨_, h1⟩
              · exact absurd heq hne
              · exact hy e h1 hge
        · exact hs
      · exact hs
    · exact hs
  | redirectGroup v g w repJust scopeJusts =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hvw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvw
      obtain ⟨hv, hw⟩ := hvw
      by_cases hok : (checkGroupPremise c c.index st v g (st.rep.getD w 0) repJust &&
          ((st.scope.getD w #[]).size == scopeJusts.size &&
            (List.range (st.scope.getD w #[]).size).all fun k =>
              checkGroupPremise c c.index st v g ((st.scope.getD w #[]).getD k 0)
                (scopeJusts.getD k (0, none)))) = true
      · rw [ite_eq_left hok]
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨hrepOk, hscSz, hallSc⟩ := hok
        let upd := fun (e : CheckedEdge) => if e.group == g then { e with target := w } else e
        have hmemUpd : ∀ u e, e ∈ ((st.out.modify v (·.map upd)).getD u #[]).toList ↔
            (v = u ∧ u < st.out.size ∧ ∃ e0 ∈ (st.out.getD u #[]).toList, e = upd e0) ∨
            (v ≠ u ∧ e ∈ (st.out.getD u #[]).toList) := by
          intro u e
          by_cases hu : u < st.out.size
          · have hu' : u < (st.out.modify v (·.map upd)).size := by simpa using hu
            simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu',
              Array.getElem?_eq_getElem hu, Option.getD_some, Array.getElem_modify]
            by_cases hvu : v = u
            · subst hvu
              simp only [↓reduceIte, Array.toList_map, List.mem_map, hu, ne_eq, not_true_eq_false,
                false_and, or_false, true_and]
              exact ⟨fun ⟨e0, h0, h1⟩ => ⟨e0, h0, h1.symm⟩, fun ⟨e0, h0, h1⟩ => ⟨e0, h0, h1.symm⟩⟩
            · simp [hvu]
          · have hu' : ¬ u < (st.out.modify v (·.map upd)).size := by simpa using hu
            simp [Array.getD_eq_getD_getElem?, hu, hu']
        refine ⟨hs.scopeSize, hs.labelsSize, hs.clashedSize, hs.loopsSize,
          by simp [hs.outSize], hs.pathSize, hs.nodeOfSound, hs.labelsSound,
          hs.clashedSound, hs.loopsSound, ?_, ?_, ?_, hs.pathSound⟩
        · intro u hu e he
          have hszEq : ((st.out.modify v (·.map upd)).getD u #[]).size = (st.out.getD u #[]).size := by
            by_cases huo : u < st.out.size
            · have huo' : u < (st.out.modify v (·.map upd)).size := by simpa using huo
              simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem huo',
                Array.getElem?_eq_getElem huo, Option.getD_some, Array.getElem_modify]
              split <;> simp
            · simp [Array.getD_eq_getD_getElem?, huo]
          dsimp only [upd] at hszEq
          rw [hszEq]
          rcases (hmemUpd u e).mp he with ⟨rfl, _, e0, he0, rfl⟩ | ⟨_, h0⟩
          · dsimp only [upd]; split
            · exact ⟨hw, by
                simpa [Array.getD_eq_getD_getElem?, hs.outSize ▸ hu] using (hs.outTargetLt v hu e0 he0).2⟩
            · simpa [Array.getD_eq_getD_getElem?, hs.outSize ▸ hu] using hs.outTargetLt v hu e0 he0
          · exact hs.outTargetLt u hu e h0
        · intro u hu e he x hx
          rcases (hmemUpd u e).mp he with ⟨_, _, e0, he0, rfl⟩ | ⟨_, h0⟩
          · have hr : (upd e0).role = e0.role := by unfold upd; split <;> rfl
            have hf : (upd e0).filler = e0.filler := by unfold upd; split <;> rfl
            have hc : (upd e0).count = e0.count := by unfold upd; split <;> rfl
            rw [hr, hf, hc]; exact hs.outCountSound u hu e0 he0 x hx
          · exact hs.outCountSound u hu e h0 x hx
        · intro u hu g' ⟨e0, he0, hg0⟩ x hx
          rcases (hmemUpd u e0).mp he0 with ⟨rfl, _, e0', he0', rfl⟩ | ⟨hne, h0⟩
          · have hgEq : e0'.group = g' := by
              have : (upd e0').group = e0'.group := by unfold upd; split <;> rfl
              exact this.symm.trans hg0
            obtain ⟨y, hy⟩ := hs.outGroupSound v hv g' ⟨e0', he0', hgEq⟩ x hx
            refine ⟨y, fun e he hge => ?_⟩
            rcases (hmemUpd v e).mp he with ⟨_, _, eo, heo, rfl⟩ | ⟨hne, _⟩
            · have hgeo : eo.group = g' := by
                have : (upd eo).group = eo.group := by unfold upd; split <;> rfl
                exact this.symm.trans hge
              obtain ⟨hr, hf, hpt⟩ := hy eo heo hgeo
              unfold upd
              split
              · rename_i hgg
                have hgg' : eo.group = g := beq_iff_eq.mp hgg
                have hg'eq : g' = g := hgeo.symm.trans hgg'
                subst hg'eq
                refine ⟨hr, hf, ?_, ?_⟩
                · exact checkGroupPremise_sound hm hs hv hrepOk hx hy
                · intro scElem hscElem
                  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hscElem
                  have hkLt : k < (st.scope.getD w #[]).size := by simpa using hk
                  have hstep := List.all_eq_true.mp hallSc k (List.mem_range.mpr hkLt)
                  have hscEq : (st.scope.getD w #[]).getD k 0 = scElem := by
                    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkLt, Option.getD_some]
                    exact hget
                  rw [← hscEq]
                  exact checkGroupPremise_sound hm hs hv hstep hx hy
              · exact ⟨hr, hf, hpt⟩
            · exact absurd rfl hne
          · obtain ⟨y, hy⟩ := hs.outGroupSound u hu g' ⟨e0, h0, hg0⟩ x hx
            refine ⟨y, fun e he hge => ?_⟩
            rcases (hmemUpd u e).mp he with ⟨heq, _, _, _, _⟩ | ⟨_, h1⟩
            · exact absurd heq hne
            · exact hy e h1 hge
      · rw [ite_eq_right hok]; exact hs
    · exact hs
  | pathNil v q f =>
    unfold checkSatStep; dsimp only
    cases auto? with
    | none => exact hs
    | some auto =>
      dsimp only
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨hv, hf⟩, hnull⟩, hfm⟩ := hcond
        refine addPath_sound hs hv hf fun x hx => ?_
        exact ⟨x, [], AutoWord.nil hnull, rfl, hs.labelsSound v hv f (mem_of_contains_hashSet hfm) x hx⟩
      · exact hs
  | pathEdge v edgeIdx q q' f =>
    unfold checkSatStep; dsimp only
    cases auto? with
    | none => exact hs
    | some auto =>
      dsimp only
      split
      · rename_i hvf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hvf
        split
        · rename_i edge he
          split
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            have heMem : edge ∈ (st.out.getD v #[]).toList := mem_toList_of_getElem? he
            have htLt : edge.target < st.rep.size := (hs.outTargetLt v hvf.1 edge heMem).1
            refine addPath_sound hs hvf.1 hvf.2 fun x hx => ?_
            obtain ⟨y1, hy1⟩ := hs.outGroupSound v hvf.1 edge.group ⟨edge, heMem, rfl⟩ x hx
            obtain ⟨hrel, _, hpt⟩ := hy1 edge heMem rfl
            obtain ⟨y2, w, haw, hpath, hfH⟩ :=
              hs.pathSound auto rfl edge.target htLt (packPathKey q' f)
                (mem_of_contains_hashSet hcond.2) y1 hpt
            rw [unpackPathQ_packPathKey hvf.2] at haw
            rw [unpackPathF_packPathKey hvf.2] at hfH
            exact ⟨y2, edge.role :: w, AutoWord.cons hcond.1 haw, ⟨y1, hrel, hpath⟩, hfH⟩
          · exact hs
        · exact hs
      · exact hs
  | pathLoop v r q q' f =>
    unfold checkSatStep; dsimp only
    cases auto? with
    | none => exact hs
    | some auto =>
      dsimp only
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        obtain ⟨⟨⟨⟨hv, hf⟩, hloop⟩, hstep⟩, hpf⟩ := hcond
        refine addPath_sound hs hv hf fun x hx => ?_
        obtain ⟨y, w, haw, hpath, hfH⟩ :=
          hs.pathSound auto rfl v hv (packPathKey q' f) (mem_of_contains_hashSet hpf) x hx
        rw [unpackPathQ_packPathKey hf] at haw; rw [unpackPathF_packPathKey hf] at hfH
        have hrel := hs.loopsSound v hv r (mem_of_contains_hashSet hloop) x hx
        exact ⟨y, r :: w, AutoWord.cons hstep haw, ⟨x, hrel, hpath⟩, hfH⟩
      · exact hs
  | pathConclude v r f e =>
    unfold checkSatStep; dsimp only
    cases auto? with
    | none => exact hs
    | some auto =>
      dsimp only
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨hv, hr⟩, hf⟩, hpf⟩ := hcond
        have haSound := hauto auto rfl i hm
        split
        · rename_i r' f' hnd
          split
          · rename_i hrf
            simp only [Bool.and_eq_true, beq_iff_eq] at hrf
            obtain ⟨hsup, rfl⟩ := hrf
            refine addLabel_sound hs fun _ x hx => ?_
            obtain ⟨y, w, haw, hpath, hfH⟩ :=
              hs.pathSound auto rfl v hv (packPathKey (auto.init.getD r 0) f')
                (mem_of_contains_hashSet hpf) x hx
            rw [unpackPathQ_packPathKey hf] at haw; rw [unpackPathF_packPathKey hf] at hfH
            rw [c.concept_of_node_some hnd]
            exact ⟨y, c.index_superRoles_sound i hm (mem_of_contains_array hsup) x y
              (haSound r hr w haw x y hpath), hfH⟩
          · exact hs
        · rename_i r' f' hnd
          split
          · rename_i hrf
            simp only [Bool.and_eq_true, beq_iff_eq] at hrf
            obtain ⟨hsup, rfl⟩ := hrf
            refine addLabel_sound hs fun _ x hx => ?_
            obtain ⟨y, w, haw, hpath, hfH⟩ :=
              hs.pathSound auto rfl v hv (packPathKey (auto.init.getD r 0) f')
                (mem_of_contains_hashSet hpf) x hx
            rw [unpackPathQ_packPathKey hf] at haw; rw [unpackPathF_packPathKey hf] at hfH
            rw [c.concept_of_node_min hnd]
            exact ⟨[y], rfl, nodup_singleton y, fun z hz => by
              rw [List.mem_singleton.mp hz]
              exact ⟨c.index_superRoles_sound i hm (mem_of_contains_array hsup) x y
                (haSound r hr w haw x y hpath), hfH⟩⟩
          · exact hs
        · exact hs
      · exact hs
  | pathConcludeAll v r allId =>
    unfold checkSatStep; dsimp only
    cases auto? with
    | none => exact hs
    | some auto =>
      dsimp only
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨hv, hr⟩, hf⟩, hpf⟩ := hcond
        have haSound := hauto auto rfl i hm
        split
        · rename_i rInv g hnd
          split
          · rename_i hsup
            refine addLabel_sound hs fun _ x hx => ?_
            obtain ⟨y, w, haw, hpath, hallH⟩ :=
              hs.pathSound auto rfl v hv (packPathKey (auto.init.getD r 0) allId)
                (mem_of_contains_hashSet hpf) x hx
            rw [unpackPathQ_packPathKey hf] at haw; rw [unpackPathF_packPathKey hf] at hallH
            rw [c.concept_of_node_all hnd] at hallH
            have hrel := haSound r hr w haw x y hpath
            have hinv : holdsOriented i (c.role (c.index.inverse.getD r r)) y x := by
              rw [(c.index_inverse_sound hr).2]
              exact (CoreTBox.holdsOriented_converse i (c.role r) y x).mpr hrel
            exact hallH x (c.index_superRoles_sound i hm (mem_of_contains_array hsup) y x hinv)
          · exact hs
        · exact hs
      · exact hs
  | clashBottom v j =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      refine setClashed_sound hs fun _ x hx => ?_
      have h := hs.labelsSound v hcond.1.1 j (mem_of_contains_hashSet hcond.1.2) x hx
      rw [isBottomNode_concept hcond.2] at h; exact h
    · exact hs
  | clashDual v j1 j2 =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      refine setClashed_sound hs fun _ x hx => ?_
      have h1 := hs.labelsSound v hcond.1.1.1 j1 (mem_of_contains_hashSet hcond.1.1.2) x hx
      have h2 := hs.labelsSound v hcond.1.1.1 j2 (mem_of_contains_hashSet hcond.1.2) x hx
      rw [hcond.2] at h2
      exact holds_dual_false i (c.concept j1) x h1 h2
    · exact hs
  | clashUnit v disj duals =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i hok
        refine setClashed_sound hs fun _ x hx => ?_
        have hd := hs.labelsSound v hcond.1 disj (mem_of_contains_hashSet hcond.2) x hx
        obtain ⟨d, hdMem, hdx⟩ := (flatDisjuncts_holds_iff c i c.table.nodes.size disj x).mp hd
        have hany := List.all_eq_true.mp hok d hdMem
        obtain ⟨idx, hidx, _, _, hpair⟩ := Array.any_iff_exists.mp hany
        simp only [Bool.and_eq_true, beq_iff_eq] at hpair
        obtain ⟨⟨_, hndMem⟩, hndDual⟩ := hpair
        have hndH := hs.labelsSound v hcond.1 (duals[idx]'hidx).2 (mem_of_contains_hashSet hndMem) x hx
        rw [hndDual] at hndH
        exact holds_dual_false i (c.concept d) x hdx hndH
      · exact hs
    · exact hs
  | clashEdge v edgeIdx =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hv
      split
      · rename_i edge he
        split
        · rename_i hcl
          have heMem : edge ∈ (st.out.getD v #[]).toList := mem_toList_of_getElem? he
          have htLt : edge.target < st.rep.size := (hs.outTargetLt v hv edge heMem).1
          refine setClashed_sound hs fun _ x hx => ?_
          obtain ⟨y, hy⟩ := hs.outGroupSound v hv edge.group ⟨edge, heMem, rfl⟩ x hx
          exact hs.clashedSound edge.target htLt hcl y (hy edge heMem rfl).2.2
        · exact hs
      · exact hs
    · exact hs
  | clashDisj v disj =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i l r hnd
        split
        · rename_i vl vr hvl hvr
          split
          · rename_i hcl
            simp only [Bool.and_eq_true] at hcl
            obtain ⟨hvlLt, hvlRep, hvlSc⟩ := hs.nodeOfSound l vl hvl
            obtain ⟨hvrLt, hvrRep, hvrSc⟩ := hs.nodeOfSound r vr hvr
            refine setClashed_sound hs fun _ x hx => ?_
            have hd := hs.labelsSound v hcond.1 disj (mem_of_contains_hashSet hcond.2) x hx
            rw [c.concept_of_node_disj hnd] at hd
            rcases hd with hl | hr
            · exact hs.clashedSound vl hvlLt hcl.1 x ⟨hvlRep ▸ hl, by simp [hvlSc]⟩
            · exact hs.clashedSound vr hvrLt hcl.2 x ⟨hvrRep ▸ hr, by simp [hvrSc]⟩
          · exact hs
        · exact hs
      · exact hs
    · exact hs
  | clashNom v nomId =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i _ nomV hnd hnv
        split
        · rename_i hcl
          obtain ⟨hnvLt, hnvRep, hnvSc⟩ := hs.nodeOfSound nomId nomV hnv
          refine setClashed_sound hs fun _ x hx => ?_
          have hnom := hs.labelsSound v hcond.1 nomId (mem_of_contains_hashSet hcond.2) x hx
          exact hs.clashedSound nomV hnvLt hcl x ⟨hnvRep ▸ hnom, by simp [hnvSc]⟩
        · exact hs
      · exact hs
    · exact hs
  | clashLoopIrrefl v r irreflIdx =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i ρ hir
        split
        · rename_i hsup
          refine setClashed_sound hs fun _ x hx => ?_
          have hrel := c.index_superRoles_sound i hm (mem_of_contains_array hsup) x x
            (hs.loopsSound v hcond.1 r (mem_of_contains_hashSet hcond.2) x hx)
          exact (c.irreflexive_iff i).mpr hm.irreflexive ρ (mem_toList_of_getElem? hir) x hrel
        · exact hs
      · exact hs
    · exact hs
  | clashLoopAsym v r asymIdx =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i ρ has
        split
        · rename_i hsup
          refine setClashed_sound hs fun _ x hx => ?_
          have hrel := c.index_superRoles_sound i hm (mem_of_contains_array hsup) x x
            (hs.loopsSound v hcond.1 r (mem_of_contains_hashSet hcond.2) x hx)
          exact (c.asymmetric_iff i).mpr hm.asymmetric ρ (mem_toList_of_getElem? has) x x hrel hrel
        · exact hs
      · exact hs
    · exact hs
  | clashLoopDisj v r1 r2 disjIdx =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i a b hd
        split
        · rename_i hsup
          simp only [Bool.and_eq_true] at hsup
          refine setClashed_sound hs fun _ x hx => ?_
          have h1 := c.index_superRoles_sound i hm (mem_of_contains_array hsup.1) x x
            (hs.loopsSound v hcond.1.1 r1 (mem_of_contains_hashSet hcond.1.2) x hx)
          have h2 := c.index_superRoles_sound i hm (mem_of_contains_array hsup.2) x x
            (hs.loopsSound v hcond.1.1 r2 (mem_of_contains_hashSet hcond.2) x hx)
          exact (c.disjoint_iff i).mpr hm.disjoint (a, b) (mem_toList_of_getElem? hd) x x ⟨h1, h2⟩
        · exact hs
      · exact hs
    · exact hs
  | clashLoopMax0 v maxId r =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i s d hnd
        split
        · rename_i hsd
          simp only [Bool.and_eq_true] at hsd
          refine setClashed_sound hs fun _ x hx => ?_
          have hmax := hs.labelsSound v hcond.1.1 maxId (mem_of_contains_hashSet hcond.1.2) x hx
          rw [c.concept_of_node_max hnd] at hmax
          have hrel := c.index_superRoles_sound i hm (mem_of_contains_array hsd.1) x x
            (hs.loopsSound v hcond.1.1 r (mem_of_contains_hashSet hcond.2) x hx)
          have hd := hs.labelsSound v hcond.1.1 d (mem_of_contains_hashSet hsd.2) x hx
          exact hmax ⟨[x], rfl, nodup_singleton x, fun z hz => by
            rw [List.mem_singleton.mp hz]; exact ⟨hrel, hd⟩⟩
        · exact hs
      · exact hs
    · exact hs
  | clashLoopNegSelf v negSelfId r =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i rOri hnd
        split
        · rename_i ρ hlr
          split
          · rename_i hsup
            refine setClashed_sound hs fun _ x hx => ?_
            have hneg := hs.labelsSound v hcond.1.1 negSelfId (mem_of_contains_hashSet hcond.1.2) x hx
            rw [c.concept_of_node_atom hnd] at hneg
            have hrel := c.index_superRoles_sound i hm (mem_of_contains_array hsup) x x
              (hs.loopsSound v hcond.1.1 r (mem_of_contains_hashSet hcond.2) x hx)
            have hρ : c.role ρ = rOri := c.role_eq_of_getElem? (Table.lookupRole_spec hlr)
            exact hneg (hρ ▸ hrel)
          · exact hs
        · exact hs
      · exact hs
    · exact hs
  | clashEdgeAsym v edgeIdx asymIdx =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hv
      split
      · rename_i edge ρ he has
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have heMem : edge ∈ (st.out.getD v #[]).toList := mem_toList_of_getElem? he
          refine setClashed_sound hs fun _ x hx => ?_
          obtain ⟨y, hy⟩ := hs.outGroupSound v hv edge.group ⟨edge, heMem, rfl⟩ x hx
          obtain ⟨hrel, _, _⟩ := hy edge heMem rfl
          have h1 := c.index_superRoles_sound i hm (mem_of_contains_array hcond.1.2) x y hrel
          have h2 := c.index_superRoles_sound i hm (mem_of_contains_array hcond.2) x y hrel
          rw [(c.index_inverse_sound hcond.1.1).2] at h2
          have h2' := (CoreTBox.holdsOriented_converse i (c.role ρ) x y).mp h2
          exact (c.asymmetric_iff i).mpr hm.asymmetric ρ (mem_toList_of_getElem? has) x y h1 h2'
        · exact hs
      · exact hs
    · exact hs
  | clashEdgeDisj v edgeIdx disjIdx =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hv
      split
      · rename_i edge a b he hd
        split
        · rename_i hcond
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcond
          have heMem : edge ∈ (st.out.getD v #[]).toList := mem_toList_of_getElem? he
          refine setClashed_sound hs fun _ x hx => ?_
          obtain ⟨y, hy⟩ := hs.outGroupSound v hv edge.group ⟨edge, heMem, rfl⟩ x hx
          obtain ⟨hrel, _, _⟩ := hy edge heMem rfl
          rcases hcond with ⟨ha, hb⟩ | ⟨⟨⟨haLt, hbLt⟩, ha⟩, hb⟩
          · have h1 := c.index_superRoles_sound i hm (mem_of_contains_array ha) x y hrel
            have h2 := c.index_superRoles_sound i hm (mem_of_contains_array hb) x y hrel
            exact (c.disjoint_iff i).mpr hm.disjoint (a, b) (mem_toList_of_getElem? hd) x y ⟨h1, h2⟩
          · have h1 := c.index_superRoles_sound i hm (mem_of_contains_array ha) x y hrel
            have h2 := c.index_superRoles_sound i hm (mem_of_contains_array hb) x y hrel
            rw [(c.index_inverse_sound haLt).2] at h1
            rw [(c.index_inverse_sound hbLt).2] at h2
            have h1' := (CoreTBox.holdsOriented_converse i (c.role a) x y).mp h1
            have h2' := (CoreTBox.holdsOriented_converse i (c.role b) x y).mp h2
            exact (c.disjoint_iff i).mpr hm.disjoint (a, b) (mem_toList_of_getElem? hd) y x ⟨h1', h2'⟩
        · exact hs
      · exact hs
    · exact hs
  | clashCard v maxId edgeIdx allId? =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i m s d edge hnd he
        by_cases hcf : (decide (edge.count > m) && (c.index.superRoles.getD edge.role #[]).contains s &&
            (isTopNode c.table d ||
              (m == 0 && (st.labels.getD edge.target {}).contains d) ||
              edge.filler == d ||
              (match allId? with
              | some allId =>
                (st.labels.getD v {}).contains allId &&
                match c.table.nodes[allId]? with
                | some (.all s' d') => (c.index.superRoles.getD edge.role #[]).contains s' && d' == d
                | _ => false
              | none => false) ||
              match st.nodeOf[edge.filler]? with
              | some wf => st.clashed.getD wf false || (st.labels.getD wf {}).contains d
              | none => false)) = true
        · rw [ite_eq_left hcf]
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcf
          obtain ⟨⟨hgt, hsup⟩, hforced⟩ := hcf
          have heMem : edge ∈ (st.out.getD v #[]).toList := mem_toList_of_getElem? he
          refine setClashed_sound hs fun _ x hx => ?_
          have hmax := hs.labelsSound v hcond.1 maxId (mem_of_contains_hashSet hcond.2) x hx
          rw [c.concept_of_node_max hnd] at hmax
          have hcnt := hs.outCountSound v hcond.1 edge heMem x hx
          rcases hforced with (((htop | ⟨rfl, hdMem⟩) | hfeq) | hscope) | hnode
          · exact hmax (atLeast_mono (Nat.succ_le_of_lt hgt) (fun y ⟨hr, _⟩ =>
              ⟨c.index_superRoles_sound i hm (mem_of_contains_array hsup) x y hr,
               by rw [isTopNode_concept htop]; trivial⟩) hcnt)
          · obtain ⟨y, hy⟩ := hs.outGroupSound v hcond.1 edge.group ⟨edge, heMem, rfl⟩ x hx
            obtain ⟨hrel, _, hpt⟩ := hy edge heMem rfl
            have htLt : edge.target < st.rep.size := (hs.outTargetLt v hcond.1 edge heMem).1
            have hdy := hs.labelsSound edge.target htLt d (mem_of_contains_hashSet hdMem) y hpt
            exact hmax ⟨[y], rfl, nodup_singleton y, fun z hz => by
              rw [List.mem_singleton.mp hz]
              exact ⟨c.index_superRoles_sound i hm (mem_of_contains_array hsup) x y hrel, hdy⟩⟩
          · exact hmax (atLeast_mono (Nat.succ_le_of_lt hgt) (fun y ⟨hr, hf⟩ =>
              ⟨c.index_superRoles_sound i hm (mem_of_contains_array hsup) x y hr, hfeq ▸ hf⟩) hcnt)
          · cases allId? with
            | none => simp at hscope
            | some allId =>
              simp only [Bool.and_eq_true] at hscope
              obtain ⟨hallMem, hndAll⟩ := hscope
              cases hna : c.table.nodes[allId]? with
              | none => simp [hna] at hndAll
              | some nd =>
                cases nd <;> simp [hna] at hndAll
                rename_i s' d'
                obtain ⟨hs', rfl⟩ := hndAll
                have hall := hs.labelsSound v hcond.1 allId (mem_of_contains_hashSet hallMem) x hx
                rw [c.concept_of_node_all hna] at hall
                exact hmax (atLeast_mono (Nat.succ_le_of_lt hgt) (fun y ⟨hr, _⟩ =>
                  ⟨c.index_superRoles_sound i hm (mem_of_contains_array hsup) x y hr,
                   hall y (c.index_superRoles_sound i hm (mem_of_contains_array (by simpa using hs')) x y hr)⟩) hcnt)
          · cases hwf : st.nodeOf[edge.filler]? with
            | none => simp [hwf] at hnode
            | some wf =>
              simp only [hwf, Bool.or_eq_true] at hnode
              obtain ⟨hwfLt, hwfRep, hwfSc⟩ := hs.nodeOfSound edge.filler wf hwf
              exact hmax (atLeast_mono (Nat.succ_le_of_lt hgt) (fun y ⟨hr, hf⟩ => by
                have hpw : chkPremise c i st wf y := ⟨hwfRep ▸ hf, by simp [hwfSc]⟩
                refine ⟨c.index_superRoles_sound i hm (mem_of_contains_array hsup) x y hr, ?_⟩
                rcases hnode with hcl | hdm
                · exact False.elim (hs.clashedSound wf hwfLt hcl y hpw)
                · exact hs.labelsSound wf hwfLt d (mem_of_contains_hashSet hdm) y hpw) hcnt)
        · rw [ite_eq_right hcf]; exact hs
      · exact hs
    · exact hs
  | clashCardNom v edgeIdx nomId allId? =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hv
      split
      · rename_i edge a he hnom
        by_cases hcf : (decide (edge.count > 1) &&
            (edge.filler == nomId ||
              (match allId? with
              | some allId =>
                (st.labels.getD v {}).contains allId &&
                match c.table.nodes[allId]? with
                | some (.all s' d') => (c.index.superRoles.getD edge.role #[]).contains s' && d' == nomId
                | _ => false
              | none => false) ||
              match st.nodeOf[edge.filler]? with
              | some wf => st.clashed.getD wf false || (st.labels.getD wf {}).contains nomId
              | none => false)) = true
        · rw [ite_eq_left hcf]
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcf
          obtain ⟨hgt, hforced⟩ := hcf
          have heMem : edge ∈ (st.out.getD v #[]).toList := mem_toList_of_getElem? he
          refine setClashed_sound hs fun _ x hx => ?_
          have hcnt := hs.outCountSound v hv edge heMem x hx
          have hnomEq : c.concept nomId = .nom a true := c.concept_of_node_atom hnom
          refine atLeast_two_singleton_false (a := i.individuals a) hcnt hgt (fun y ⟨hr, hf⟩ => ?_)
          rcases hforced with (hfeq | hscope) | hnode
          · have hy : holds i y (c.concept nomId) := hfeq ▸ hf
            rw [hnomEq] at hy; exact hy
          · cases allId? with
            | none => simp at hscope
            | some allId =>
              simp only [Bool.and_eq_true] at hscope
              obtain ⟨hallMem, hndAll⟩ := hscope
              cases hna : c.table.nodes[allId]? with
              | none => simp [hna] at hndAll
              | some nd =>
                cases nd <;> simp [hna] at hndAll
                rename_i s' d'
                obtain ⟨hs', rfl⟩ := hndAll
                have hall := hs.labelsSound v hv allId (mem_of_contains_hashSet hallMem) x hx
                rw [c.concept_of_node_all hna] at hall
                have hy := hall y (c.index_superRoles_sound i hm (mem_of_contains_array (by simpa using hs')) x y hr)
                rw [hnomEq] at hy; exact hy
          · cases hwf : st.nodeOf[edge.filler]? with
            | none => simp [hwf] at hnode
            | some wf =>
              simp only [hwf, Bool.or_eq_true] at hnode
              obtain ⟨hwfLt, hwfRep, hwfSc⟩ := hs.nodeOfSound edge.filler wf hwf
              have hpw : chkPremise c i st wf y := ⟨hwfRep ▸ hf, by simp [hwfSc]⟩
              rcases hnode with hcl | hdm
              · exact False.elim (hs.clashedSound wf hwfLt hcl y hpw)
              · have hy := hs.labelsSound wf hwfLt nomId (mem_of_contains_hashSet hdm) y hpw
                rw [hnomEq] at hy; exact hy
        · rw [ite_eq_right hcf]; exact hs
      · exact hs
    · exact hs
  | clashData v dataIds =>
    unfold checkSatStep; dsimp only
    split
    · rename_i hv
      split
      · rename_i hallMem
        split
        · rename_i hcsp
          simp only [Bool.and_eq_true] at hcsp
          obtain ⟨hsq, hnoneB⟩ := hcsp
          have hnone : SROIQD.Termination.solveDataCSP
              (SROIQD.Termination.mkSubjectsDataCSP p [(0, dataIds.toList.map c.concept)] []) = none :=
            Option.isNone_iff_eq_none.mp hnoneB
          refine setClashed_sound hs fun _ x hx => ?_
          have hreal : (SROIQD.Termination.mkSubjectsDataCSP p [(0, dataIds.toList.map c.concept)] []).Realizes
              i (fun _ => x) := by
            refine SROIQD.Termination.mkSubjectsDataCSP_realizes_of_models hm ?_ (fun _ h => by simp at h)
            intro sl hsl cpt hcpt
            simp only [List.mem_singleton] at hsl; subst hsl
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hcpt
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hj
            have hidx' : idx < dataIds.size := by simpa using hidx
            have hjMem : j ∈ st.labels.getD v {} :=
              mem_of_contains_hashSet (hget ▸ Array.all_eq_true.mp hallMem idx hidx')
            exact hs.labelsSound v hv j hjMem x hx
          exact SROIQD.Termination.solveDataCSP_none_unsat hsq hnone hreal
        · exact hs
      · exact hs
    · exact hs

/-- **Headline soundness theorem for `checkSatLog`**: every fact in the checked state
    holds in every `datatypeMap` model of `p`. -/
theorem checkSatLog_sound (c : CoreTBox p) (i : Interpretation datatypeMap) (hm : p.Models i)
    {auto? : Option RoleAuto}
    (hauto : ∀ auto, auto? = some auto → RoleAutoSound c auto)
    (log : Array SatStep) :
    CheckedSound c i auto? (checkSatLog c auto? log) := by
  unfold checkSatLog
  exact foldl_array_inv (CheckedSound c i auto?) (checkedSound_empty c i auto?)
    (fun st hst step _ => checkSatStep_sound c i hm hauto hst step)

/-- If `checkSatStateMatches st chk = true`, then `st` satisfies `SatFactsSound c st i`. -/
theorem checkSatStateMatches_sound {c : CoreTBox p} {i : Interpretation datatypeMap}
    {auto? : Option RoleAuto} {st : State} {chk : CheckedState}
    (hchk : CheckedSound c i auto? chk)
    (hmatch : checkSatStateMatches st chk = true) :
    SatFactsSound c st i := by
  have hall : ∀ (j v : Nat), st.nodeOf[j]? = some v →
      chk.nodeOf[j]? = some v ∧ v < chk.rep.size ∧
      (st.clashed.getD v false = true → chk.clashed.getD v false = true) ∧
      (∀ k ∈ st.labels.getD v {}, k ∈ chk.labels.getD v {}) ∧
      (∀ k ∈ (st.labelList.getD v #[]).toList, k ∈ chk.labels.getD v {}) := by
    intro j v hv
    unfold checkSatStateMatches at hmatch
    have hmem : (j, v) ∈ st.nodeOf.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hv
    have h := List.all_eq_true.mp hmatch (j, v) hmem
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1.1.1.1, h.1.1.1.2, fun hcl => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rcases h.1.1.2 with hf | ht
      · rw [hcl] at hf; cases hf
      · exact ht
    · exact mem_of_contains_hashSet
        (List.all_eq_true.mp h.1.2 k (Std.HashSet.mem_toList.mpr hk))
    · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hk
      have hidx' : idx < (st.labelList.getD v #[]).size := by simpa using hidx
      exact mem_of_contains_hashSet (hget ▸ Array.all_eq_true.mp h.2 idx hidx')
  refine ⟨?_, ?_, ?_⟩
  · intro j v hv _ hcl x hx
    obtain ⟨hno, hvLt, hclImp, _, _⟩ := hall j v hv
    obtain ⟨_, hrep, hsc⟩ := hchk.nodeOfSound j v hno
    exact hchk.clashedSound v hvLt (hclImp hcl) x ⟨hrep ▸ hx, by simp [hsc]⟩
  · intro j v hv _ k hk x hx
    obtain ⟨hno, hvLt, _, hlabImp, _⟩ := hall j v hv
    obtain ⟨_, hrep, hsc⟩ := hchk.nodeOfSound j v hno
    exact hchk.labelsSound v hvLt k (hlabImp k hk) x ⟨hrep ▸ hx, by simp [hsc]⟩
  · intro j v hv k hk x hx
    obtain ⟨hno, hvLt, _, _, hllImp⟩ := hall j v hv
    obtain ⟨_, hrep, hsc⟩ := hchk.nodeOfSound j v hno
    exact hchk.labelsSound v hvLt k (hllImp k hk) x ⟨hrep ▸ hx, by simp [hsc]⟩

/-- If `checkABoxInconsistent c chk abox = true`, then `p` is unsatisfiable. -/
theorem checkABoxInconsistent_sound {c : CoreTBox p} {i : Interpretation datatypeMap}
    (hm : p.Models i) {auto? : Option RoleAuto} {chk : CheckedState} {abox : ABoxSeeds}
    (hchk : CheckedSound c i auto? chk)
    (hinc : checkABoxInconsistent c chk abox = true) : False := by
  unfold checkABoxInconsistent at hinc
  dsimp only at hinc
  simp only [Bool.or_eq_true] at hinc
  have hnomPrem : ∀ (a : Individual) (v : Nat),
      ((c.table.lookup (.nom a true)).bind fun j => chk.nodeOf[j]?) = some v →
      v < chk.rep.size ∧ chkPremise c i chk v (i.individuals a) := by
    intro a v hv
    obtain ⟨j, hj, hno⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨hvLt, hrep, hsc⟩ := hchk.nodeOfSound j v hno
    refine ⟨hvLt, ?_, by simp [hsc]⟩
    rw [hrep, c.concept_eq_of_getElem? (Table.lookup_spec hj)]
    rfl
  have hholdsNom : ∀ (u : Nat) (b : Individual) (x : i.Object),
      u < chk.rep.size → chkPremise c i chk u x →
      (match c.table.lookup (.nom b true) with
        | some j => (chk.labels.getD u {}).contains j | none => false) = true →
      x = i.individuals b := by
    intro u b x hu hpu h
    cases hj : c.table.lookup (.nom b true) with
    | none => simp [hj] at h
    | some j =>
      simp only [hj] at h
      have hjb := hchk.labelsSound u hu j (mem_of_contains_hashSet h) x hpu
      rw [c.concept_eq_of_getElem? (Table.lookup_spec hj)] at hjb
      exact hjb
  rcases hinc with (hind | hdiff) | hneg
  · obtain ⟨idx, hidx, _, _, ha⟩ := Array.any_iff_exists.mp hind
    let a := abox.individuals[idx]'hidx
    cases hv : ((c.table.lookup (.nom a true)).bind fun j => chk.nodeOf[j]?) with
    | none => rw [hv] at ha; cases ha
    | some v =>
      rw [hv] at ha
      obtain ⟨hvLt, hpa⟩ := hnomPrem a v hv
      exact hchk.clashedSound v hvLt ha (i.individuals a) hpa
  · obtain ⟨⟨a, b⟩, hab, hcheck⟩ := List.any_eq_true.mp hdiff
    cases hv : ((c.table.lookup (.nom a true)).bind fun j => chk.nodeOf[j]?) with
    | none => simp [hv] at hcheck
    | some v =>
      simp only [hv, Option.any_some] at hcheck
      obtain ⟨hvLt, hpa⟩ := hnomPrem a v hv
      have heq := hholdsNom v b (i.individuals a) hvLt hpa hcheck
      exact hm.diffInds (a, b) hab heq
  · split at hneg
    · cases hneg
    · obtain ⟨⟨r, a, b⟩, hrab, hcheck⟩ := List.any_eq_true.mp hneg
      cases hρ : c.table.lookupRole (r, false) with
      | none => simp [hρ] at hcheck
      | some ρ =>
        simp only [hρ] at hcheck
        obtain ⟨u, huMem, huOk⟩ := List.any_eq_true.mp hcheck
        obtain ⟨⟨j, u'⟩, hju, hfilt⟩ := List.mem_filterMap.mp huMem
        split at hfilt
        · rename_i cInd hnd
          simp only [Option.some.injEq] at hfilt
          subst hfilt
          have hno : chk.nodeOf[j]? = some u' :=
            Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hju
          obtain ⟨huLt, hrep, hsc⟩ := hchk.nodeOfSound j u' hno
          have hpu : chkPremise c i chk u' (i.individuals cInd) := by
            refine ⟨?_, by simp [hsc]⟩
            rw [hrep, c.concept_of_node_atom hnd]; rfl
          have hρEq : c.role ρ = (r, false) := c.role_eq_of_getElem? (Table.lookupRole_spec hρ)
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huOk
          rcases huOk with ⟨hUa, hloop | hedge⟩ | ⟨⟨hUb, hρLt⟩, hedge⟩
          · have hEqA := hholdsNom u' a (i.individuals cInd) huLt hpu hUa
            have hEqB := hholdsNom u' b (i.individuals cInd) huLt hpu hloop.2
            have hrel := hchk.loopsSound u' huLt ρ (mem_of_contains_hashSet hloop.1) (i.individuals cInd) hpu
            rw [hρEq] at hrel
            exact hm.negObjAssertions (r, a, b) hrab (hEqA ▸ hEqB ▸ hrel)
          · have hEqA := hholdsNom u' a (i.individuals cInd) huLt hpu hUa
            obtain ⟨eIdx, heIdx, _, _, heOk⟩ := Array.any_iff_exists.mp hedge
            let e := (chk.out.getD u' #[])[eIdx]'heIdx
            have heMem : e ∈ (chk.out.getD u' #[]).toList := Array.mem_toList_iff.mpr (Array.getElem_mem _)
            simp only [Bool.and_eq_true] at heOk
            obtain ⟨y, hy⟩ := hchk.outGroupSound u' huLt e.group ⟨e, heMem, rfl⟩ (i.individuals cInd) hpu
            obtain ⟨hrel, _, hpy⟩ := hy e heMem rfl
            have hEqB := hholdsNom e.target b y (hchk.outTargetLt u' huLt e heMem).1 hpy heOk.2
            have hrel' := c.index_superRoles_sound i hm (mem_of_contains_array heOk.1) (i.individuals cInd) y hrel
            rw [hρEq] at hrel'
            exact hm.negObjAssertions (r, a, b) hrab (hEqA ▸ hEqB ▸ hrel')
          · have hEqB := hholdsNom u' b (i.individuals cInd) huLt hpu hUb
            obtain ⟨eIdx, heIdx, _, _, heOk⟩ := Array.any_iff_exists.mp hedge
            let e := (chk.out.getD u' #[])[eIdx]'heIdx
            have heMem : e ∈ (chk.out.getD u' #[]).toList := Array.mem_toList_iff.mpr (Array.getElem_mem _)
            simp only [Bool.and_eq_true] at heOk
            obtain ⟨y, hy⟩ := hchk.outGroupSound u' huLt e.group ⟨e, heMem, rfl⟩ (i.individuals cInd) hpu
            obtain ⟨hrel, _, hpy⟩ := hy e heMem rfl
            have hEqA := hholdsNom e.target a y (hchk.outTargetLt u' huLt e heMem).1 hpy heOk.2
            have hrel' := c.index_superRoles_sound i hm (mem_of_contains_array heOk.1) (i.individuals cInd) y hrel
            rw [(c.index_inverse_sound hρLt).2] at hrel'
            have hrel'' := (CoreTBox.holdsOriented_converse i (c.role ρ) (i.individuals cInd) y).mp hrel'
            rw [hρEq] at hrel''
            exact hm.negObjAssertions (r, a, b) hrab (hEqA ▸ hEqB ▸ hrel'')
        · simp at hfilt

end Soundness

end Sabrina.OWL2.SatGraph.SatCheck
