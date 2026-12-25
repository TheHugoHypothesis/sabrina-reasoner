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
      `w` (`{b}`), and the edge gives `g` because of `just` (`edgeGives`), so `g` holds at `w`. -/
  | nomAllSucc (v edgeIdx just g : Nat)
  /-- Data lower-bound implication: `lowId ∈ labels[v]`, `dataImplies p low ante = some true`. -/
  | dataImp (v lowId anteId : Nat)
  /-- Universal weakening: `∀ρ'.z ∈ labels[v]`, `ρ' ∈ superRoles[ρ]`, `z = g` or `g` at `nodeOf[z]`. -/
  | allWeaken (v allSrcId allTgtId : Nat)
  /-- Witness edge from `srcId ∈ labels[v]` (`∃r.f` or `≥n r.f`, `n ≥ 1`) to `w` with
      `rep[w] = f` and each `scope[w][k]` given by the edge because of `scopeAlls[k]` (`edgeGives`). -/
  | addEdge (v srcId w : Nat) (scopeAlls : Array Nat)
  /-- Upgrade `out[v][edgeIdx].count` from `srcId = ≥n r.f ∈ labels[v]`. -/
  | upgradeEdgeCount (v edgeIdx srcId : Nat)
  /-- Functional merge of the groups of `out[v][eIdx1]` and `out[v][eIdx2]` via `funcId ∈ labels[v]`. -/
  | mergeGroups (v funcId eIdx1 eIdx2 : Nat)
  /-- Redirect all edges in group `g` at `v` to `w`. Each justification `(eIdx, allId?)` shows
      the target premise holds at the group witness either via `labels[out[v][eIdx].target]`
      (`none`) or because the edge gives it (`some just`, `edgeGives`). -/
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

@[inline] def isTopNode (t : Table) (j : Nat) : Bool :=
  match t.nodes[j]? with | some .top => true | _ => false

/-- Every neighbour that a node with labels `lab` has by role `role` is in `g`, because of concept `just`: a label
`∀s.g` of the node, or the left side of an axiom `∃s.⊤ ⊑ g` where `s` leads back to the node (a range). -/
def edgeGives (t : Table) (ix : CoreTBox.Index) (lab : Std.HashSet Nat) (role just g : Nat) : Bool :=
  match t.nodes[just]? with
  | some (.all s g') => lab.contains just && g' == g && (ix.superRoles.getD role #[]).contains s
  | some (.some s f) =>
    isTopNode t f && (ix.told.getD just #[]).contains g &&
      (ix.superRoles.getD (ix.inverse.getD role role) #[]).contains s
  | _ => false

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
      | some just => edgeGives c.table ix (st.labels.getD v {}) e.role just j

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

/-- Every instance of concept `z` is an instance of `g`: the node of `z` is unsatisfiable or has the
    label `g`. -/
@[inline] def nodeForces (st : CheckedState) (z g : Nat) : Bool :=
  match st.nodeOf[z]? with
  | some w => st.clashed.getD w false || (st.labels.getD w {}).contains g
  | none => false

/-- The neighbours of `v` by role `role` are in `d`, because of concept `just?`. -/
@[inline] def allForces (t : Table) (ix : CoreTBox.Index) (st : CheckedState) (v role : Nat)
    (just? : Option Nat) (d : Nat) : Bool :=
  match just? with
  | some just => edgeGives t ix (st.labels.getD v {}) role just d
  | none => false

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
  | .nomAllSucc v edgeIdx just g =>
    if v < st.rep.size && (st.scope.getD v #[]).isEmpty then
      match t.nodes[st.rep.getD v 0]?, (st.out.getD v #[])[edgeIdx]? with
      | some (.atom (.nom _ true)), some edge =>
        if (st.scope.getD edge.target #[]).isEmpty && edgeGives t ix (st.labels.getD v {}) edge.role just g then
          match t.nodes[st.rep.getD edge.target 0]? with
          | some (.atom (.nom _ true)) => addLabel st edge.target g
          | _ => st
        else st
      | _, _ => st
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
          let fillerOk := z == g || nodeForces st z g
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
            (List.range sc.size).all fun k => edgeGives t ix labV r (scopeAlls.getD k 0) (sc.getD k 0)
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
        let forced :=
          isTopNode t d ||
          (m == 0 && (st.labels.getD edge.target {}).contains d) ||
          edge.filler == d ||
          allForces t ix st v edge.role allId? d ||
          nodeForces st edge.filler d
        if edge.count > m && (ix.superRoles.getD edge.role #[]).contains s && forced then
          setClashed st v
        else st
      | _, _ => st
    else st
  | .clashCardNom v edgeIdx nomId allId? =>
    if v < st.rep.size then
      match (st.out.getD v #[])[edgeIdx]?, t.nodes[nomId]? with
      | some edge, some (.atom (.nom _ true)) =>
        let forced :=
          edge.filler == nomId ||
          allForces t ix st v edge.role allId? nomId ||
          nodeForces st edge.filler nomId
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

end Soundness

end Sabrina.OWL2.SatGraph.SatCheck
