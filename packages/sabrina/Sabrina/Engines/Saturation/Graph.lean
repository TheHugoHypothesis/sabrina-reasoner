import Sabrina.Calculi.Saturation.State
import Sabrina.Calculi.Saturation.RoleAuto
import Sabrina.Kernel.SatCheck

/-!
# Global saturation graph

One saturation of the whole interned problem, following Steigmiller & Glimm, *Pay-As-You-Go
Description Logic Reasoning by Coupling Tableau and Saturation Procedures* (JAIR 54, 2015),
§3 and §5.1. Each concept has a shared representative. A witness that needs additional
labels has a scoped representative, shared by equal premises.

The worklist derives Boolean consequences, existential and at-least witnesses, local self
edges, labels from nominal representatives, and existential facts along indexed role chains.
Universals refine successor scopes and propagate to predecessors. At-most-one restrictions
merge qualifying witnesses into one scoped equality group. A separate clash pass propagates
contradictions and removes impossible disjuncts.

The status pass tracks unresolved alternatives, cardinality and role obligations, and nominal
dependencies, then spreads criticality to ancestors. A `complete` row records the absence of
these flags under the implemented rules. `SaturationSoundness` and `SaturationCompleteness` link it to verified answers.
-/

namespace Sabrina.OWL2.SatGraph

open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph.SatCheck

variable {p : Problem}

/-- Precomputed read-only index tables for emitting `SatCheck.SatStep` justifications in O(1). -/
structure LogTables where
  tboxIdx : Std.HashMap (Nat × Nat) Nat := {}
  /-- Maps `selfConceptId` (`∃r.Self`) to `(reflIdx, roleId)` for `SatStep.reflLoop` + `selfIntro`. -/
  reflInfo : Std.HashMap Nat (Nat × Nat) := {}
  irreflIdx : Std.HashMap Nat Nat := {}
  asymIdx : Std.HashMap Nat Nat := {}
  disjIdx : Std.HashMap (Nat × Nat) Nat := {}
  allNodeId : Std.HashMap (Nat × Nat) Nat := {}
  funcNodeId : Std.HashMap (Nat × Nat) Nat := {}
  topId? : Option Nat := none
  /-- Precomputed `i ↦ #[(j, tboxIdx)]` for `ix.told`, avoiding per-step HashMap lookups. -/
  toldWithIdx : Array (Array (Nat × Nat)) := #[]
  /-- For `PathConsequences.buildFromAuto`: maps `(initQ, query)` to array of
      `(r, seedConcept, conclLabel, isAll, toldAllId?)`. -/
  pathConclMeta : Std.HashMap (Nat × Nat) (Array (Nat × Nat × Nat × Bool × Option Nat)) := {}

def LogTables.build (c : CoreTBox p) (ix : CoreTBox.Index)
    (pathConclMeta : Std.HashMap (Nat × Nat) (Array (Nat × Nat × Nat × Bool × Option Nat)) := {}) :
    LogTables := Id.run do
  let t := c.table
  let mut tboxIdx : Std.HashMap (Nat × Nat) Nat := {}
  for idx in [0:c.tbox.size] do
    tboxIdx := tboxIdx.insert c.tbox[idx]! idx
  let toldWithIdx : Array (Array (Nat × Nat)) := ix.told.mapIdx fun i js =>
    js.map fun j => (j, tboxIdx.getD (i, j) c.tbox.size)
  let mut reflInfo : Std.HashMap Nat (Nat × Nat) := {}
  for idx in [0:c.reflexive.size] do
    let ρ := c.reflexive[idx]!
    if let some rOri := t.roles[ρ]? then
      if let some nid := t.lookup (.self rOri true) then
        reflInfo := reflInfo.insert nid (idx, ρ)
  let mut irreflIdx : Std.HashMap Nat Nat := {}
  for idx in [0:c.irreflexive.size] do
    irreflIdx := irreflIdx.insert c.irreflexive[idx]! idx
  let mut asymIdx : Std.HashMap Nat Nat := {}
  for idx in [0:c.asymmetric.size] do
    asymIdx := asymIdx.insert c.asymmetric[idx]! idx
  let mut disjIdx : Std.HashMap (Nat × Nat) Nat := {}
  for idx in [0:c.disjoint.size] do
    disjIdx := disjIdx.insert c.disjoint[idx]! idx
  let mut allNodeId : Std.HashMap (Nat × Nat) Nat := {}
  let mut funcNodeId : Std.HashMap (Nat × Nat) Nat := {}
  for nid in [0:t.nodes.size] do
    match t.nodes[nid]! with
    | .all s g => allNodeId := allNodeId.insert (s, g) nid
    | .max 1 r d => funcNodeId := funcNodeId.insert (r, d) nid
    | _ => pure ()
  return { tboxIdx, reflInfo, irreflIdx, asymIdx, disjIdx, allNodeId, funcNodeId
           topId? := t.lookup .top, toldWithIdx, pathConclMeta }

/-- Flatten nested unions for local unit propagation. The table size bounds descent
    because interned children precede their parent. -/
def disjunctIds (t : Table) : Nat → Nat → Array Nat
  | 0, i => #[i]
  | fuel + 1, i =>
    match t.nodes[i]? with
    | some (.disj l r) => disjunctIds t fuel l ++ disjunctIds t fuel r
    | _ => #[i]

structure DisjunctionIndex where
  complement : Array (Option Nat)
  alternatives : Array (Array Nat)
  /-- For each label, the clauses in which it refutes an alternative. -/
  refutes : Array (Array Nat)

def DisjunctionIndex.build (t : Table) : DisjunctionIndex := Id.run do
  let size := t.nodes.size
  let complement := t.concepts.map fun c => t.lookup c.dual
  let mut clauses : Array (Array Nat) := Array.replicate size #[]
  let mut refutes : Array (Array Nat) := Array.replicate size #[]
  for i in [0:size] do
    if let .disj .. := t.nodes.getD i .top then
      let ls := disjunctIds t size i
      let mut seen : Std.HashSet Nat := {}
      let mut unique := #[]
      for d in ls do
        if !seen.contains d then
          seen := seen.insert d
          unique := unique.push d
          if let some nd := (complement.getD d none) then
            refutes := refutes.modify nd (·.push i)
      clauses := clauses.set! i unique
  return { complement, alternatives := clauses, refutes }

/-- A clause contributes a label only when every other alternative is explicitly false
    at this node. An exhausted clause closes the node. -/
def propagateUnit (ix : DisjunctionIndex) (lab : Std.HashSet Nat) (d : Nat) :
    Option (Option Nat) := Id.run do
  let mut remaining := none
  for a in ix.alternatives.getD d #[] do
    if lab.contains a then return none
    if (ix.complement.getD a none).any lab.contains then continue
    if remaining.isSome then return none
    remaining := some a
  return some remaining

@[noinline] def resolveUnits (ix : DisjunctionIndex) (lab : Std.HashSet Nat)
    (node : Nat) (clauses : Array Nat) (st : State) (log : Array SatStep) :
    State × Array SatStep := Id.run do
  let mut st := st
  let mut log := log
  for d in clauses do
    if lab.contains d then
      match propagateUnit ix lab d with
      | some (some a) =>
        let mut duals : Array (Nat × Nat) := #[]
        for alt in ix.alternatives.getD d #[] do
          if alt != a then
            if let some nd := ix.complement.getD alt none then
              if lab.contains nd then duals := duals.push (alt, nd)
        st := { st with queue := st.queue.push node a }
        log := log.push (.unitProp node d a duals)
      | some none =>
        let mut duals : Array (Nat × Nat) := #[]
        for alt in ix.alternatives.getD d #[] do
          if let some nd := ix.complement.getD alt none then
            if lab.contains nd then duals := duals.push (alt, nd)
        st := { st with clashed := st.clashed.set! node true }
        log := log.push (.clashUnit node d duals)
      | none => pure ()
  return (st, log)

/-- Collect `(id, role)` for `.some r f` / `.min 1 r f` appearing in TBox antecedents. -/
def collectAntecedentExistentials (t : Table) : Nat → List Nat → Std.HashSet Nat →
    Array (Nat × Nat) → Array (Nat × Nat)
  | 0, _, _, acc => acc
  | _, [], _, acc => acc
  | fuel + 1, i :: rest, seen, acc =>
    if seen.contains i then collectAntecedentExistentials t fuel rest seen acc
    else
      let seen' := seen.insert i
      match t.nodes[i]? with
      | some (.conj l r) | some (.disj l r) =>
        collectAntecedentExistentials t fuel (l :: r :: rest) seen' acc
      | some (.some r f) | some (.min 1 r f) =>
        collectAntecedentExistentials t fuel (f :: rest) seen' (acc.push (i, r))
      | _ => collectAntecedentExistentials t fuel rest seen' acc

/-- Existential labels keyed by the role and filler that witness them, restricted to
    existentials relevant to TBox antecedents or disjunction unit propagation. Distinctness
    is unnecessary for an existential or an at-least-one restriction. -/
def witnessedRestrictions (c : CoreTBox p) (disj : DisjunctionIndex) :
    Array (Std.HashMap Nat (Array Nat)) := Id.run do
  let t := c.table
  let roots := c.tbox.toList.map Prod.fst
  let antes := collectAntecedentExistentials t (roots.length + 2 * t.nodes.size + 1) roots {} #[]
  let mut seen : Std.HashSet Nat := {}
  let mut index : Array (Std.HashMap Nat (Array Nat)) := Array.replicate t.nodes.size {}
  for (i, _) in antes do
    if !seen.contains i then
      seen := seen.insert i
      match t.nodes.getD i .top with
      | .some r f | .min 1 r f =>
        index := index.modify f (·.alter r (fun ids => some ((ids.getD #[]).push i)))
      | _ => pure ()
  for i in [0:t.nodes.size] do
    if !(disj.refutes.getD i #[]).isEmpty && !seen.contains i then
      seen := seen.insert i
      match t.nodes.getD i .top with
      | .some r f | .min 1 r f =>
        index := index.modify f (·.alter r (fun ids => some ((ids.getD #[]).push i)))
      | _ => pure ()
  return index

/-- Tail-recursive walk over Boolean subexpressions of TBox premises. -/
def collectDisjAntecedents (t : Table) : Nat → List Nat → Std.HashSet Nat →
    Array (Array (Option Nat × Nat)) → Array (Array (Option Nat × Nat))
  | 0, _, _, triggers => triggers
  | _, [], _, triggers => triggers
  | fuel + 1, i :: rest, seen, triggers =>
    if seen.contains i then collectDisjAntecedents t fuel rest seen triggers
    else
      let seen' := seen.insert i
      match t.nodes.getD i .top with
      | .conj l r => collectDisjAntecedents t fuel (l :: r :: rest) seen' triggers
      | .disj l r =>
        let triggers' := (triggers.modify l (·.push (none, i))).modify r (·.push (none, i))
        collectDisjAntecedents t fuel (l :: r :: rest) seen' triggers'
      | .some _ f | .min 1 _ f => collectDisjAntecedents t fuel (f :: rest) seen' triggers
      | _ => collectDisjAntecedents t fuel rest seen' triggers

/-- Boolean labels used inside TBox premises. Introduce only those that can
    trigger an inclusion, including Boolean subexpressions of a premise. -/
def booleanAntecedents (c : CoreTBox p) : Array (Array (Option Nat × Nat)) :=
  let t := c.table
  let pending := c.tbox.toList.map Prod.fst
  let fuel := pending.length + 2 * t.nodes.size + 1
  collectDisjAntecedents t fuel pending {} (Array.replicate t.nodes.size #[])

/-- The witness predicate is unchanged when it includes the applicable universal fillers.
    This applies to each witness separately, including distinct witnesses of a minimum. -/
theorem scopedWitness_iff {dm : Sabrina.OWL2.DatatypeMap}
    {i : Sabrina.OWL2.Interpretation dm} {x y : i.Object} {r : Sabrina.ALC.OrientedRole}
    {f : Concept} {scope : List Concept}
    (required : ∀ g ∈ scope, ∃ s : Sabrina.ALC.OrientedRole,
      (holdsOriented i r x y → holdsOriented i s x y) ∧
      holds i x (.all s g)) :
    (holdsOriented i r x y ∧ holds i y f) ↔
    (holdsOriented i r x y ∧ holds i y f ∧ ∀ g ∈ scope, holds i y g) := by
  constructor
  · rintro ⟨edge, filler⟩
    refine ⟨edge, filler, ?_⟩
    intro g hg
    obtain ⟨s, includes, universal⟩ := required g hg
    exact universal y (includes edge)
  · exact fun h => ⟨h.1, h.2.1⟩

@[noinline] def modifyPushPair (xs : Array (Array (Nat × Nat))) (v a b : Nat) :
    Array (Array (Nat × Nat)) :=
  xs.modify v (·.push (a, b))

@[noinline] def modifyPushNat (xs : Array (Array Nat)) (v a : Nat) :
    Array (Array Nat) :=
  xs.modify v (·.push a)

@[noinline] def setBoolTrue (xs : Array Bool) (v : Nat) : Array Bool :=
  xs.set! v true

@[noinline] def State.takeQueue (st : State) : WorkQueue × State :=
  (st.queue, { st with queue := {} })

@[noinline] def State.putQueue (st : State) (q : WorkQueue) : State :=
  { st with queue := q.append st.queue }

@[noinline] def State.recordLabel (st : State) (v i : Nat) : State :=
  { st with
    labels := st.labels.modify v (·.insert i)
    labelList := st.labelList.modify v (·.push i) }

@[noinline] def State.markClashed (st : State) (v : Nat) : State :=
  { st with clashed := setBoolTrue st.clashed v }

@[noinline] def State.addFunctional (st : State) (v r d : Nat) : State :=
  { st with functional := modifyPushPair st.functional v r d }

@[noinline] def State.addUniversal (st : State) (v ρ' g : Nat) : State :=
  { st with universals := modifyPushPair st.universals v ρ' g }

@[noinline] def State.addNominalWatch (st : State) (nominal v : Nat) : State :=
  { st with nominalWatch := modifyPushNat st.nominalWatch nominal v }

@[noinline] def State.addDisjWatch (st : State) (vl vr v i : Nat) : State :=
  { st with disjWatch := modifyPushPair (modifyPushPair st.disjWatch vl v i) vr v i }

def State.ensureWitness (st : State) (lt : LogTables) (f : Nat) (scope : Array Nat)
    (initial : Array Nat) (log : Array SatStep) : Nat × State × Array SatStep := Id.run do
  let existing := if scope.isEmpty then st.nodeOf[f]? else st.scopedNodes[(f, scope)]?
  if let some v := existing then return (v, st, log)
  let v := st.rep.size
  let mut st := { st with
    rep := st.rep.push f, universals := st.universals.push #[], functional := st.functional.push #[], loops := st.loops.push {}
    nominalWatch := st.nominalWatch.push #[], disjWatch := st.disjWatch.push #[], pathFacts := st.pathFacts.push {}
    labels := st.labels.push {}, labelList := st.labelList.push #[]
    out := st.out.push #[], inn := st.inn.push #[], clashed := st.clashed.push false
    queue := st.queue.push v f }
  let mut log := (log.push (.newNode f scope)).push (.seedRep v)
  if scope.isEmpty then st := { st with nodeOf := st.nodeOf.insert f v }
  else st := { st with scopedNodes := st.scopedNodes.insert (f, scope) v }
  for tp in initial do
    st := { st with queue := st.queue.push v tp }
    if lt.topId? == some tp then
      log := log.push (.top v tp)
    else if let some (rIdx, ρ) := lt.reflInfo[tp]? then
      log := (log.push (.reflLoop v rIdx ρ)).push (.selfIntro v tp ρ)
  for idx in [0:scope.size] do
    st := { st with queue := st.queue.push v scope[idx]! }
    log := log.push (.seedScope v idx)
  return (v, st, log)

/-- Two qualifying successors of an at-most-one restriction coincide. -/
theorem functionalWitness_eq {dm : Sabrina.OWL2.DatatypeMap}
    {i : Sabrina.OWL2.Interpretation dm} {x a b : i.Object} {r : Sabrina.ALC.OrientedRole}
    {d : Concept} (bound : holds i x (.max 1 r d))
    (ha : holdsOriented i r x a ∧ holds i a d)
    (hb : holdsOriented i r x b ∧ holds i b d) : a = b := by
  exact (Sabrina.OWL2.atMostOne_iff _).mp bound a b ha hb

def State.replaceEdges (st : State) (v : Nat) (edges : Array WitnessEdge) : State := Id.run do
  let previous := st.out.getD v #[]
  let mut st := { st with out := st.out.set! v edges }
  for i in [0:edges.size] do
    let old := previous[i]!
    let edge := edges[i]!
    if old.target == edge.target then continue
    if !edges.any (fun e => e.role == old.role && e.target == old.target) then
      st := { st with inn := st.inn.modify old.target (·.filter (· != (old.role, v))) }
    st := { st with inn := st.inn.modify edge.target fun inc =>
      if inc.contains (edge.role, v) then inc else inc.push (edge.role, v) }
  return st

/-- Apply batched incoming-edge removals and additions to `st.inn` in one pass per affected target. -/
def State.applyInnBatch (st : State)
    (innRem : Std.HashMap Nat (Std.HashSet (Nat × Nat)))
    (innAdd : Std.HashMap Nat (Array (Nat × Nat))) : State := Id.run do
  let mut inn := st.inn
  let st0 := { st with inn := #[] }
  for (w, rem) in innRem do
    inn := inn.modify w (·.filter fun p => !rem.contains p)
  for (w, adds) in innAdd do
    inn := inn.modify w fun inc =>
      if inc.size + adds.size ≤ 16 then
        adds.foldl (init := inc) fun inc p => if inc.contains p then inc else inc.push p
      else
        let initSet : Std.HashSet (Nat × Nat) := inc.foldl (fun s p => s.insert p) {}
        (adds.foldl (init := (inc, initSet)) fun (inc, seen) p =>
          if seen.contains p then (inc, seen) else (inc.push p, seen.insert p)).1
  return { st0 with inn }

/-- Dense O(1) role-subsumption lookup table (`sub ix a b = true → b ∈ ix.superRoles[a]`).
    Uses a flat `ByteArray` when `numRoles ≤ 2048` (≤ 4 MB, ~390 KB for 624 roles),
    falling back to `Array.contains` above that cap. -/
structure RoleSubTable where
  numRoles : Nat := 0
  bits : ByteArray := ByteArray.empty

def RoleSubTable.build (ix : CoreTBox.Index) : RoleSubTable := Id.run do
  let n := ix.superRoles.size
  if n == 0 || n > 2048 then return {}
  let mut data : Array UInt8 := Array.replicate (n * n) 0
  for a in [0:n] do
    for b in ix.superRoles.getD a #[] do
      if b < n then
        data := data.set! (a * n + b) 1
  return { numRoles := n, bits := ByteArray.mk data }

@[inline] def RoleSubTable.sub (m : RoleSubTable) (ix : CoreTBox.Index) (a b : Nat) : Bool :=
  if m.numRoles > 0 then
    if a < m.numRoles && b < m.numRoles then m.bits.get! (a * m.numRoles + b) != 0 else false
  else
    (ix.superRoles.getD a #[]).contains b

def State.scopeFor (st : State) (ix : CoreTBox.Index) (rsub : RoleSubTable) (v r : Nat) : Array Nat :=
  let univs := st.universals.getD v #[]
  if univs.isEmpty then #[]
  else Id.run do
    let mut acc : Option Nat × Option (Std.HashSet Nat) := (none, none)
    for sg in univs do
      if rsub.sub ix r sg.1 then
        match acc.2 with
        | some sc => acc := (acc.1, some (sc.insert sg.2))
        | none =>
          match acc.1 with
          | none => acc := (some sg.2, none)
          | some g0 =>
            if sg.2 != g0 then
              acc := (acc.1, some ((({} : Std.HashSet Nat).insert g0).insert sg.2))
    match acc.2 with
    | some sc => return (sc.toList.mergeSort (· ≤ ·)).toArray
    | none =>
      match acc.1 with
      | some g => return #[g]
      | none => return #[]

/-- Form equality groups from at-most-one restrictions and already known qualifier labels.
    Each merge is permanent. A representative shared by the graph alone proves no equality. -/
def State.mergeFunctional (st : State) (lt : LogTables) (ix : CoreTBox.Index) (rsub : RoleSubTable)
    (v : Nat) (log : Array SatStep) : Array WitnessEdge × Array SatStep := Id.run do
  let mut edges := st.out.getD v #[]
  let mut log := log
  for (r, d) in st.functional.getD v #[] do
    let mut groupRepIdx : Std.HashMap Nat Nat := {}
    for idx in [0:edges.size] do
      let edge := edges[idx]!
      if edge.count == 1 && rsub.sub ix edge.role r &&
          (st.labels.getD edge.target {}).contains d then
        if !groupRepIdx.contains edge.group then
          groupRepIdx := groupRepIdx.insert edge.group idx
    if groupRepIdx.size > 1 then
      let mut minG := edges.size
      let mut minIdx := 0
      for (g, idx) in groupRepIdx do
        if g < minG then
          minG := g
          minIdx := idx
      if let some funcId := lt.funcNodeId[(r, d)]? then
        for (g, idx) in groupRepIdx do
          if g != minG then
            log := log.push (.mergeGroups v funcId minIdx idx)
      edges := edges.map fun edge =>
        if groupRepIdx.contains edge.group then { edge with group := minG } else edge
  return (edges, log)

/-- Find the `allId` on `v` justifying `g ∈ scopeFor v role`. -/
def findScopeAllId (st : State) (lt : LogTables) (ix : CoreTBox.Index) (rsub : RoleSubTable)
    (v role g : Nat) : Option Nat := Id.run do
  for (s, g') in st.universals.getD v #[] do
    if g' == g && rsub.sub ix role s then
      if let some allId := lt.allNodeId[(s, g)]? then
        return some allId
  return none

/-- Compute scopes over entire equality groups before redirecting their edges together. -/
def State.refineEdges (st : State) (lt : LogTables) (ix : CoreTBox.Index) (rsub : RoleSubTable) (v : Nat)
    (initial : Array Nat) (log : Array SatStep) : State × Array WitnessEdge × Array SatStep := Id.run do
  let mut st := st
  let mut log := log
  if (st.functional.getD v #[]).isEmpty then
    let mut edges := st.out.getD v #[]
    for i in [0:edges.size] do
      let edge := edges[i]!
      let scope := st.scopeFor ix rsub v edge.role
      if scope.all (st.labels.getD edge.target {}).contains then continue
      let (target, next, log1) := st.ensureWitness lt edge.filler scope initial log
      st := next
      log := log1
      let scopeJusts := scope.map fun g => (i, findScopeAllId st lt ix rsub v edge.role g)
      log := log.push (.redirectGroup v edge.group target (i, none) scopeJusts)
      edges := edges.set! i { edge with target }
    return (st, edges, log)
  let (edges0, log0) := st.mergeFunctional lt ix rsub v log
  let mut edges := edges0
  log := log0
  let mut groups : Std.HashMap Nat (Array Nat) := {}
  for i in [0:edges.size] do
    groups := groups.alter edges[i]!.group (fun ids => some ((ids.getD #[]).push i))
  for (grp, members) in groups do
    let first := edges[members[0]!]!
    let mut seed := first.filler
    let mut seedIdx := members[0]!
    let mut required : Std.HashSet Nat := {}
    for i in members do
      let edge := edges[i]!
      if edge.filler < seed then
        seed := edge.filler
        seedIdx := i
      required := required.insert edge.filler
      for g in st.scopeFor ix rsub v edge.role do required := required.insert g
    if members.all (fun i => edges[i]!.target == first.target) &&
        required.toArray.all (st.labels.getD first.target {}).contains then continue
    let scope := ((required.toList.filter (· != seed)).mergeSort (· ≤ ·)).toArray
    let (target, next, log1) := st.ensureWitness lt seed scope initial log
    st := next
    log := log1
    let scopeJusts : Array (Nat × Option Nat) := scope.map fun d => Id.run do
      for i in members do
        if edges[i]!.filler == d then return (i, none)
      for i in members do
        if let some allId := findScopeAllId st lt ix rsub v edges[i]!.role d then
          return (i, some allId)
      return (seedIdx, none)
    log := log.push (.redirectGroup v grp target (seedIdx, none) scopeJusts)
    for i in members do edges := edges.modify i fun edge => { edge with target }
  return (st, edges, log)

structure PathConsequences where
  /-- Certified per-role chain automaton, when `p.chains` is non-empty and regular. -/
  auto? : Option RoleAuto := none
  initial : Std.HashMap Nat (Array Nat) := {}
  nextStep : Std.HashMap (Nat × Nat) (Array Nat) := {}
  accepting : Std.HashSet Nat := {}
  continues : Std.HashSet Nat := {}
  /-- A node label to accepting states and queries that can start there. -/
  seeds : Array (Array (Nat × Nat)) := #[]
  /-- Reverse derivative transitions, keyed by the edge role and the state after it. -/
  reverseStep : Std.HashMap (Nat × Nat) (Array Nat) := {}
  /-- Initial derivative state and query to the labels proved at the predecessor. -/
  conclusions : Std.HashMap (Nat × Nat) (Array Nat) := {}
  /-- Dense state-indexed view of `reverseStep`: `revStepByState[after][r] = befores`. -/
  revStepByState : Array (Std.HashMap Nat (Array Nat)) := #[]
  /-- Dense role-indexed view of `reverseStep`: `revStepByRole[r][after] = befores`. -/
  revStepByRole : Array (Std.HashMap Nat (Array Nat)) := #[]
  /-- Dense state-indexed view of `conclusions`: `conclByState[q][query] = labels`. -/
  conclByState : Array (Std.HashMap Nat (Array Nat)) := #[]
  /-- True iff state `q` has at least one incoming reverse transition in `revStepByState`. -/
  canStepBack : Array Bool := #[]
  /-- Metadata for emitting `SatCheck` path derivations from `(initQ, query)`:
      `(r, seedConcept, conclLabel, isAll, toldAllId?)`. -/
  conclMeta : Std.HashMap (Nat × Nat) (Array (Nat × Nat × Nat × Bool × Option Nat)) := {}

/-- Active edge roles: roles that can actually appear on `st.inn` or `st.loops` during saturation. -/
def activeEdgeRoles (c : CoreTBox p) (ix : CoreTBox.Index) : Std.HashSet Nat := Id.run do
  let t := c.table
  let mut active : Std.HashSet Nat := {}
  for i in [0:t.nodes.size] do
    match t.nodes[i]! with
    | .some r _ => active := active.insert r
    | .min n r _ => if n > 0 then active := active.insert r
    | .atom (.self r true) =>
      if let some rid := t.lookupRole r then
        let inv := ix.inverse.getD rid rid
        for s in (ix.superRoles.getD rid #[]) ++ (ix.superRoles.getD inv #[]) do
          active := active.insert s
    | _ => pure ()
  return active

/-- Per-role DFA trimmed to active edge roles, co-accessible states, and Moore-minimized.
    States are compact `0 .. numStates - 1`, and `repOf` maps each surviving original `auto`
    state to its minimized class ID as a simulation certificate. -/
structure TrimmedRoleDFA where
  numStates : Nat
  init : Nat
  nullable : Array Bool
  out : Array (Array (Nat × Nat))
  repOf : Std.HashMap Nat Nat

/-- Certificate check: verifies that every word accepted from `c` in `d` (where `d.repOf[orig]? = some c`)
    is accepted from `orig` in `auto` (`AutoWord auto orig w`). -/
def checkTrimmedRoleDFA (auto : RoleAuto) (q0 : Nat) (d : TrimmedRoleDFA) : Bool :=
  decide (d.init < d.numStates) &&
  d.repOf[q0]? == some d.init &&
  d.repOf.toList.all fun (orig, c) =>
    decide (c < d.numStates) &&
    (!d.nullable.getD c false || auto.nullable.getD orig false) &&
    (d.out.getD c #[]).all fun (a, c') =>
      decide (c' < d.numStates) &&
      match (auto.step.getD orig {})[a]? with
      | some orig' => d.repOf[orig']? == some c'
      | none => false

/-- Trim role `r`'s DFA from `q0` to `activeRoles`-reachable, co-accessible states, skip
    dead or 1-step-only roles (already handled by `replayWitness` / `addWitnessed` / `satStepNode`),
    and Moore-minimize over `activeRoles`. -/
def trimAndMinimizeRoleDFA (auto : RoleAuto) (activeRoles : Std.HashSet Nat) (q0 : Nat) :
    Option TrimmedRoleDFA := Id.run do
  if q0 ≥ auto.numStates then return none
  -- 1. Forward BFS from `q0` over `activeRoles`.
  let mut fwd : Std.HashSet Nat := ({} : Std.HashSet Nat).insert q0
  let mut fq : Array Nat := #[q0]
  let mut fh : Nat := 0
  let mut bwdAdj : Std.HashMap Nat (Array (Nat × Nat)) := {}
  while fh < fq.size do
    let q := fq[fh]!
    fh := fh + 1
    for (a, q') in auto.stepList.getD q #[] do
      if activeRoles.contains a && q' < auto.numStates then
        bwdAdj := bwdAdj.alter q' fun o => some ((o.getD #[]).push (a, q))
        if !fwd.contains q' then
          fwd := fwd.insert q'
          fq := fq.push q'
  -- 2. Backward co-accessibility BFS from nullable states in `fwd`.
  let mut live : Std.HashSet Nat := {}
  let mut liveArr : Array Nat := #[]
  for q in fq do
    if auto.nullable.getD q false then
      live := live.insert q
      liveArr := liveArr.push q
  let mut bh : Nat := 0
  while bh < liveArr.size do
    let q' := liveArr[bh]!
    bh := bh + 1
    for (_, q) in bwdAdj.getD q' #[] do
      if !live.contains q then
        live := live.insert q
        liveArr := liveArr.push q
  if !live.contains q0 then return none
  -- 3. Skip 1-step-only roles (no multi-step path over `activeRoles`).
  let mut hasMultiStep := auto.nullable.getD q0 false
  if !hasMultiStep then
    for q in liveArr do
      for (a, q') in auto.stepList.getD q #[] do
        if activeRoles.contains a && live.contains q' then
          if q != q0 || q' == q0 then hasMultiStep := true
  if !hasMultiStep then return none
  -- 4. Per-role Moore minimization on `liveArr` over `activeRoles`.
  let m := liveArr.size
  let mut localOf : Std.HashMap Nat Nat := {}
  for idx in [0:m] do
    localOf := localOf.insert liveArr[idx]! idx
  let hasNull := liveArr.any fun q => auto.nullable.getD q false
  let hasNonNull := liveArr.any fun q => !auto.nullable.getD q false
  let mut cls : Array Nat := liveArr.map fun q =>
    if auto.nullable.getD q false then (if hasNonNull then 1 else 0) else 0
  let mut numCls : Nat := if hasNull && hasNonNull then 2 else 1
  for _ in [0:m] do
    let mut sigMap : Std.HashMap (Nat × List (Nat × Nat)) Nat := {}
    let mut nextCls : Array Nat := Array.replicate m 0
    let mut nextNum : Nat := 0
    for idx in [0:m] do
      let q := liveArr[idx]!
      let mut pairs : List (Nat × Nat) := []
      for (a, q') in auto.stepList.getD q #[] do
        if activeRoles.contains a && live.contains q' then
          pairs := (a, cls.getD (localOf.getD q' 0) 0) :: pairs
      let sorted := pairs.mergeSort fun x y => x.1 ≤ y.1
      let sig := (cls.getD idx 0, sorted)
      match sigMap[sig]? with
      | some id => nextCls := nextCls.set! idx id
      | none =>
        sigMap := sigMap.insert sig nextNum
        nextCls := nextCls.set! idx nextNum
        nextNum := nextNum + 1
    if nextNum == numCls then break
    cls := nextCls
    numCls := nextNum
  let init := cls.getD (localOf.getD q0 0) 0
  let mut nullable : Array Bool := Array.replicate numCls false
  let mut out : Array (Array (Nat × Nat)) := Array.replicate numCls #[]
  let mut filled : Array Bool := Array.replicate numCls false
  let mut repOf : Std.HashMap Nat Nat := {}
  for idx in [0:m] do
    let q := liveArr[idx]!
    let c := cls.getD idx 0
    repOf := repOf.insert q c
    if auto.nullable.getD q false then nullable := nullable.set! c true
    if !filled.getD c false then
      filled := filled.set! c true
      let mut seenA : Std.HashSet Nat := {}
      let mut row : Array (Nat × Nat) := #[]
      for (a, q') in auto.stepList.getD q #[] do
        if activeRoles.contains a && live.contains q' && !seenA.contains a then
          seenA := seenA.insert a
          row := row.push (a, cls.getD (localOf.getD q' 0) 0)
      out := out.set! c row
  return some { numStates := numCls, init, nullable, out, repOf }

/-- Canonical representative of role `r`'s equivalence class (`r ≡ s` iff `r ⊑* s` and `s ⊑* r`).
    Merging equivalent roles avoids building duplicate DFAs and duplicate path facts for
    inverse-property pairs such as `preceded_by ≡ precedes⁻` or `part_of ≡ has_part⁻`. -/
def equivRoleRep (ix : CoreTBox.Index) (nRoles : Nat) (r : Nat) : Nat :=
  (ix.superRoles.getD r #[]).foldl (init := r) fun best s =>
    if s < best && s < nRoles && (ix.superRoles.getD s #[]).contains r then s else best

/-- For each `.all` concept `u` that only ever enters node labels via direct `ix.told` edges
    (e.g., absorbed `A ⊑ ∀rInv.f` and domain/range `⊤ ⊑ ∀rInv.f`), return its `told` premises `A`
    (capped at 4). Seeding on `A` instead of `u` collapses all absorbed universals sharing the
    same premise `A` and role `r` into a single path-fact query `A`. -/
def toldOnlyAllPreds (c : CoreTBox p) (ix : CoreTBox.Index) : Array (Array Nat) := Id.run do
  let t := c.table
  let n := t.nodes.size
  let mut directUse : Array Bool := Array.replicate n false
  for k in [0:n] do
    match t.nodes[k]! with
    | .conj l r | .disj l r =>
      if l < n then directUse := directUse.set! l true
      if r < n then directUse := directUse.set! r true
    | .some _ f | .min _ _ f | .max _ _ f | .all _ f =>
      if f < n then directUse := directUse.set! f true
    | _ => pure ()
  for (lhs, rhs) in c.tbox do
    if lhs < n then directUse := directUse.set! lhs true
    if rhs < n then
      let directTold :=
        match t.nodes.getD lhs .top with
        | .conj .. | .disj .. => false
        | _ => (ix.told.getD lhs #[]).contains rhs
      if !directTold then directUse := directUse.set! rhs true
  let mut preds : Array (Array Nat) := Array.replicate n #[]
  for a in [0:min ix.told.size n] do
    for sup in ix.told[a]! do
      if sup < n && !directUse.getD sup true then
        if let .all .. := t.nodes[sup]! then
          let cur := preds[sup]!
          if cur.size ≤ 4 && !cur.contains a then
            preds := preds.set! sup (cur.push a)
  return preds

/-- Build `PathConsequences` over a certified `RoleAuto`, indexing only antecedent-relevant
    existentials and chain-affected inverse universals over active-role minimized per-role DFAs. -/
def PathConsequences.buildFromAuto (c : CoreTBox p) (ix : CoreTBox.Index) (auto : RoleAuto) :
    PathConsequences := Id.run do
  let t := c.table
  let affected := chainRoles c ix
  let activeRoles := activeEdgeRoles c ix
  let disj := DisjunctionIndex.build t
  let equivRep : Array Nat := (Array.range t.roles.size).map (equivRoleRep ix t.roles.size)
  let toldPreds := toldOnlyAllPreds c ix
  let mut existentials : Std.HashMap Nat (Array (Nat × Nat × Option Nat)) := {}
  let mut invUniversals : Std.HashMap Nat (Array (Nat × Nat)) := {}
  -- 1. Antecedent-relevant existentials (and disjunction-refuting existentials) on affected roles.
  let witnessed := witnessedRestrictions c disj
  for f in [0:witnessed.size] do
    for (r, ids) in witnessed[f]! do
      if r < t.roles.size && affected.contains r then
        let rRep := equivRep.getD r r
        let rUse := if rRep < t.roles.size && (ix.superRoles.getD rRep #[]).contains r then rRep else r
        for i in ids do
          if i < t.nodes.size then
            match t.nodes[i]! with
            | .some r' f' | .min 1 r' f' =>
              if r' == r && f' == f then
                existentials := existentials.alter rUse (fun old => some ((old.getD #[]).push (f, i, none)))
            | _ => pure ()
  -- 2. Universals `∀rInv.f` whose inverse role `r` is chain-affected.
  --    When `u = ∀rInv.f` only enters labels via `ix.told[a]`, collapse it into `existentials[rUse]`
  --    keyed by `a` so all absorbed/domain/range universals on the same `(rUse, a)` share one query.
  for i in [0:t.nodes.size] do
    if let .all rInv f := t.nodes[i]! then
      if rInv < t.roles.size then
        let r := ix.inverse.getD rInv rInv
        if r < t.roles.size && affected.contains r then
          let rRep := equivRep.getD r r
          let rUse := if rRep < t.roles.size && (ix.superRoles.getD rRep #[]).contains r then rRep else r
          let ps := toldPreds.getD i #[]
          if !ps.isEmpty && ps.size ≤ 4 &&
              ps.all (fun a => decide (a < t.nodes.size) && (ix.told.getD a #[]).contains i) then
            for a in ps do
              if a < t.nodes.size && (ix.told.getD a #[]).contains i then
                existentials := existentials.alter rUse (fun old => some ((old.getD #[]).push (a, f, some i)))
          else
            invUniversals := invUniversals.alter rUse (fun old => some ((old.getD #[]).push (i, f)))
  -- 3. Populate compact active-role minimized per-role automaton transitions, seeds, and conclusions.
  let mut out : PathConsequences := { auto? := some auto, seeds := Array.replicate t.nodes.size #[] }
  let mut nextState : Nat := 0
  for r in [0:t.roles.size] do
    let exList := existentials.getD r #[]
    let unList := invUniversals.getD r #[]
    if exList.isEmpty && unList.isEmpty then continue
    let q0 := auto.init.getD r 0
    if q0 ≥ auto.numStates then continue
    let some d := trimAndMinimizeRoleDFA auto activeRoles q0 | continue
    if !checkTrimmedRoleDFA auto q0 d then continue
    let base := nextState
    let initQ := base + d.init
    for cIdx in [0:d.numStates] do
      for (a, c') in d.out.getD cIdx #[] do
        if c' < d.numStates then
          out := { out with reverseStep :=
            out.reverseStep.alter (a, base + c') (fun old => some ((old.getD #[]).push (base + cIdx))) }
    let accStates : Array Nat := (Array.range d.numStates).filterMap fun cIdx =>
      if d.nullable.getD cIdx false then some (base + cIdx) else none
    let mut seenExF : Std.HashSet Nat := {}
    for (f, label, toldAll?) in exList do
      if !seenExF.contains f then
        seenExF := seenExF.insert f
        for q in accStates do
          out := { out with seeds := out.seeds.modify f (·.push (q, f)) }
      out := { out with
        conclusions := out.conclusions.alter (initQ, f) (fun old => some ((old.getD #[]).push label))
        conclMeta := out.conclMeta.alter (initQ, f) (fun old =>
          some ((old.getD #[]).push (r, f, label, toldAll?.isSome, toldAll?))) }
    for (u, f) in unList do
      let query := t.nodes.size + u
      for q in accStates do
        out := { out with seeds := out.seeds.modify u (·.push (q, query)) }
      out := { out with
        conclusions := out.conclusions.alter (initQ, query) (fun old => some ((old.getD #[]).push f))
        conclMeta := out.conclMeta.alter (initQ, query) (fun old =>
          some ((old.getD #[]).push (r, u, f, true, none))) }
    nextState := base + d.numStates
  if out.seeds.all Array.isEmpty then out := { out with seeds := #[] }
  return out

/-- Fallback per-chain `PathConsequences` builder used when `buildCertifiedRoleAuto` returns `none`. -/
def PathConsequences.buildFromChains (c : CoreTBox p) (ix : CoreTBox.Index) :
    PathConsequences := Id.run do
  if p.chains.isEmpty then return {}
  let t := c.table
  let disj := DisjunctionIndex.build t
  let witnessed := witnessedRestrictions c disj
  let mut existentials : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut universals : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for f in [0:witnessed.size] do
    for (r, ids) in witnessed[f]! do
      for i in ids do
        if i < t.nodes.size then
          match t.nodes[i]! with
          | .some r' f' | .min 1 r' f' =>
            if r' == r && f' == f then
              existentials := existentials.alter r (fun old => some ((old.getD #[]).push (f, i)))
          | _ => pure ()
  for i in [0:t.nodes.size] do
    if let .all r f := t.nodes[i]! then
      universals := universals.alter r (fun old => some ((old.getD #[]).push (i, f)))
  let mut subRoles : Array (Array Nat) := Array.replicate t.roles.size #[]
  for r in [0:t.roles.size] do
    for s in ix.superRoles.getD r #[] do
      subRoles := subRoles.modify s (·.push r)
  let mut out : PathConsequences := { seeds := Array.replicate t.nodes.size #[] }
  let mut next := 0
  for chain in p.chains do
    let some head := t.lookupRole (chain.head, false) | continue
    let some word := chain.body.mapM (fun role => t.lookupRole role) | continue
    if word.length < 2 then continue
    let inverse := ix.inverse.getD head head
    let converse := word.reverse.map fun role => ix.inverse.getD role role
    for (head, word) in [(head, word), (inverse, converse)] do
      let supers := ix.superRoles.getD head #[]
      let mut targets := #[]
      let mut checked := #[]
      for r in supers do
        for (f, label) in existentials.getD r #[] do
          targets := targets.push (f, f, label)
        let reverse := ix.inverse.getD r r
        for (label, f) in universals.getD reverse #[] do
          targets := targets.push (label, t.nodes.size + label, f)
        if universals.contains r then checked := checked.push r
      if targets.isEmpty && checked.isEmpty then continue
      let endState := next + word.length
      let mut steps := word.zipIdx.map fun (letter, i) => (letter, next + i, next + i + 1)
      if word == [head, head] then steps := (head, endState, endState) :: steps
      for (letter, before, after) in steps do
        for a in subRoles.getD letter #[] do
          out := { out with reverseStep :=
            out.reverseStep.alter (a, after) (fun old => some ((old.getD #[]).push before)) }
          if !checked.isEmpty then
            let key := (a, before)
            let nextStep := out.nextStep.insert key ((out.nextStep.getD key #[]).push after)
            out := { out with nextStep, continues := out.continues.insert before }
      for r in checked do
        out := { out with
          initial := out.initial.alter r (fun old => some ((old.getD #[]).push next))
          accepting := out.accepting.insert endState }
      for (seed, query, label) in targets do
        out := { out with
          seeds := out.seeds.modify seed (·.push (endState, query))
          conclusions := out.conclusions.alter (next, query)
            (fun old => some ((old.getD #[]).push label)) }
      next := endState + 1
  if out.seeds.all Array.isEmpty then out := { out with seeds := #[] }
  return out

/-- Build dense state/role-indexed tables (`revStepByState`, `revStepByRole`, `conclByState`,
    `canStepBack`) and deduplicate `seeds` from a constructed `PathConsequences`. -/
def PathConsequences.finalize (p : PathConsequences) : PathConsequences := Id.run do
  let mut maxState := 0
  let mut maxRole := 0
  for ((r, after), befores) in p.reverseStep do
    if r + 1 > maxRole then maxRole := r + 1
    if after + 1 > maxState then maxState := after + 1
    for b in befores do
      if b + 1 > maxState then maxState := b + 1
  for ((q, _), _) in p.conclusions do
    if q + 1 > maxState then maxState := q + 1
  let mut revStepByState : Array (Std.HashMap Nat (Array Nat)) := Array.replicate maxState {}
  let mut revStepByRole : Array (Std.HashMap Nat (Array Nat)) := Array.replicate maxRole {}
  for ((r, after), befores) in p.reverseStep do
    if !befores.isEmpty then
      revStepByState := revStepByState.modify after fun m => m.insert r befores
      revStepByRole := revStepByRole.modify r fun m => m.insert after befores
  let mut conclByState : Array (Std.HashMap Nat (Array Nat)) := Array.replicate maxState {}
  for ((q, query), lbls) in p.conclusions do
    if !lbls.isEmpty then
      conclByState := conclByState.modify q fun m => m.insert query lbls
  let canStepBack : Array Bool := revStepByState.map fun m => !m.isEmpty
  let dedupSeeds : Array (Array (Nat × Nat)) := p.seeds.map fun arr =>
    if arr.size ≤ 1 then arr
    else Id.run do
      let mut seen : Std.HashSet (Nat × Nat) := {}
      let mut out : Array (Nat × Nat) := Array.mkEmpty arr.size
      for x in arr do
        if !seen.contains x then
          seen := seen.insert x
          out := out.push x
      return out
  return { p with seeds := dedupSeeds, revStepByState, revStepByRole, conclByState, canStepBack }

def PathConsequences.buildWithAuto (c : CoreTBox p) (ix : CoreTBox.Index)
    (auto? : Option RoleAuto) : PathConsequences :=
  if p.chains.isEmpty then {}
  else
    let raw := match auto? with
      | some auto => PathConsequences.buildFromAuto c ix auto
      | none => PathConsequences.buildFromChains c ix
    raw.finalize

def PathConsequences.build (c : CoreTBox p) (ix : CoreTBox.Index) :
    PathConsequences :=
  if p.chains.isEmpty then {}
  else PathConsequences.buildWithAuto c ix (buildCertifiedRoleAuto c ix)

/-- Reconstruct a shortest `auto`-accepted witness path from `(v, auto.init[r])` to some `(w, q)`
    with `auto.nullable[q]` and `seedConcept ∈ st.labels[w]`, emitting `SatStep`s for the path
    and the concluding existential or universal label at `v`. -/
def emitPathDerivation (lt : LogTables) (auto : RoleAuto) (st : State)
    (v r seedConcept conclLabel : Nat) (isAll : Bool) (toldAllId? : Option Nat)
    (log : Array SatStep) : Array SatStep := Id.run do
  let q0 := auto.init.getD r 0
  if q0 ≥ auto.numStates then return log
  let mut visited : Std.HashSet (Nat × Nat) := ({} : Std.HashSet (Nat × Nat)).insert (v, q0)
  let mut queue : Array (Nat × Nat) := #[(v, q0)]
  -- parent[(u, q)] = (prevU, prevQ, isLoop, edgeIdxOrRole)
  let mut parent : Std.HashMap (Nat × Nat) (Nat × Nat × Bool × Nat) := {}
  let mut head : Nat := 0
  let mut found? : Option (Nat × Nat) := none
  while head < queue.size && found?.isNone do
    let (u, q) := queue[head]!
    head := head + 1
    if auto.nullable.getD q false && (st.labels.getD u {}).contains seedConcept then
      found? := some (u, q)
      break
    let stepMap := auto.step.getD q {}
    if !stepMap.isEmpty then
      let edges := st.out.getD u #[]
      for eIdx in [0:edges.size] do
        let edge := edges[eIdx]!
        if let some q' := stepMap[edge.role]? then
          let key := (edge.target, q')
          if !visited.contains key then
            visited := visited.insert key
            parent := parent.insert key (u, q, false, eIdx)
            queue := queue.push key
      for role in st.loops.getD u {} do
        if let some q' := stepMap[role]? then
          let key := (u, q')
          if !visited.contains key then
            visited := visited.insert key
            parent := parent.insert key (u, q, true, role)
            queue := queue.push key
  let some (w, qf) := found? | return log
  let factConcept := toldAllId?.getD seedConcept
  let mut log := log
  if let some allId := toldAllId? then
    if let some tIdx := lt.tboxIdx[(seedConcept, allId)]? then
      log := log.push (.tbox w tIdx)
  log := log.push (.pathNil w qf factConcept)
  let mut cur := (w, qf)
  let mut fuel := queue.size + 1
  while fuel > 0 && cur != (v, q0) do
    fuel := fuel - 1
    match parent[cur]? with
    | some (prevU, prevQ, isLoop, idxOrRole) =>
      if isLoop then
        log := log.push (.pathLoop prevU idxOrRole prevQ cur.2 factConcept)
      else
        log := log.push (.pathEdge prevU idxOrRole prevQ cur.2 factConcept)
      cur := (prevU, prevQ)
    | none => break
  if isAll then
    log := log.push (.pathConcludeAll v r factConcept)
  else
    log := log.push (.pathConclude v r factConcept conclLabel)
  return log

/-- Emit `SatStep`s for all newly concluded labels at `(u, state, query)`. -/
def emitPathConclusions (p : PathConsequences) (lt : LogTables) (st : State)
    (u state query : Nat) (newLbls : Array Nat) (log : Array SatStep) : Array SatStep := Id.run do
  let some auto := p.auto? | return log
  if newLbls.isEmpty then return log
  let metas := lt.pathConclMeta.getD (state, query) #[]
  if metas.isEmpty then return log
  let mut log := log
  let mut emitted : Std.HashSet Nat := {}
  for (r, seedConcept, conclLabel, isAll, toldAllId?) in metas do
    if newLbls.contains conclLabel && !emitted.contains conclLabel then
      emitted := emitted.insert conclLabel
      log := emitPathDerivation lt auto st u r seedConcept conclLabel isAll toldAllId? log
  return log

@[noinline] def State.addPathFact (st : State) (v q f : Nat) : State :=
  if f ≥ pathKeyStride then st else
  let k := packPathKey q f
  if (st.pathFacts.getD v {}).contains k then st else
  let pf := st.pathFacts
  let pq := st.pathQueue
  let st0 := { st with pathFacts := #[], pathQueue := {} }
  { st0 with
    pathFacts := pf.modify v (·.insert k)
    pathQueue := pq.push v q f }

/-- Push `(u, state, f)` into `pathFacts`/`pathQueue` if `state` can step back further, or
    directly enqueue its conclusions when `state` is a dead-end (initial) automaton state. -/
@[inline] def PathConsequences.pushPathOrConclude (p : PathConsequences) (lt : LogTables) (st : State)
    (u state f : Nat) (log : Array SatStep) : State × Array SatStep :=
  if p.canStepBack.getD state false then
    (st.addPathFact u state f, log)
  else
    let lbls := (p.conclByState.getD state {}).getD f #[]
    if lbls.isEmpty then (st, log)
    else
      let lab := st.labels.getD u {}
      let (wq, st0) := st.takeQueue
      let (wq', newLbls) := lbls.foldl (init := (wq, #[])) fun (wq, nl) lbl =>
        if !lab.contains lbl then (wq.push u lbl, nl.push lbl) else (wq, nl)
      let log' := emitPathConclusions p lt st0 u state f newLbls log
      ({ st0 with queue := wq' }, log')

def PathConsequences.stepBack (p : PathConsequences) (lt : LogTables) (st : State)
    (u r q f : Nat) (log : Array SatStep) : State × Array SatStep :=
  match (p.revStepByState.getD q {})[r]? with
  | none => (st, log)
  | some befores => befores.foldl (fun (st, log) state => p.pushPathOrConclude lt st u state f log) (st, log)

/-- Replay known paths and label seeds when an edge becomes active. Every inference follows a
    forward witness path, even though the worklist walks it in reverse. -/
def PathConsequences.replay (p : PathConsequences) (lt : LogTables) (st : State) (u r v : Nat)
    (log : Array SatStep) : State × Array SatStep :=
  let qmap := p.revStepByRole.getD r {}
  if qmap.isEmpty then (st, log)
  else
    let (st1, log1) := (st.pathFacts.getD v {}).fold (init := (st, log)) fun (st, log) k =>
      let q := unpackPathQ k
      match qmap[q]? with
      | none => (st, log)
      | some befores =>
        let f := unpackPathF k
        befores.foldl (fun (st, log) state => p.pushPathOrConclude lt st u state f log) (st, log)
    if p.seeds.isEmpty then (st1, log1)
    else (st1.labelList.getD v #[]).foldl (init := (st1, log1)) fun (st, log) lbl =>
      (p.seeds.getD lbl #[]).foldl (init := (st, log)) fun (st, log) (q, query) =>
        match qmap[q]? with
        | none => (st, log)
        | some befores => befores.foldl (fun (st, log) state => p.pushPathOrConclude lt st u state query log) (st, log)

def PathConsequences.advance (p : PathConsequences) (lt : LogTables) (st : State)
    (v q f : Nat) (log : Array SatStep) : State × Array SatStep := Id.run do
  let mut st := st
  let mut log := log
  let lbls := (p.conclByState.getD q {}).getD f #[]
  if !lbls.isEmpty then
    let lab := st.labels.getD v {}
    let (wq, st0) := st.takeQueue
    let (wq', newLbls) := lbls.foldl (init := (wq, #[])) fun (wq, nl) lbl =>
      if !lab.contains lbl then (wq.push v lbl, nl.push lbl) else (wq, nl)
    log := emitPathConclusions p lt st0 v q f newLbls log
    st := { st0 with queue := wq' }
  let rmap := p.revStepByState.getD q {}
  if rmap.isEmpty then return (st, log)
  for (r, parent) in st.inn.getD v #[] do
    if let some befores := rmap[r]? then
      (st, log) := befores.foldl (fun (st, log) state => p.pushPathOrConclude lt st parent state f log) (st, log)
  let lo := st.loops.getD v {}
  if !lo.isEmpty then
    for r in lo do
      if let some befores := rmap[r]? then
        (st, log) := befores.foldl (fun (st, log) state => p.pushPathOrConclude lt st v state f log) (st, log)
  return (st, log)

/-- Detect a prefix of an unprocessed nonlocal universal. A chain needs two edges
    before it can introduce anything beyond ordinary role inclusion. If the two-edge
    path is entirely backward and cannot continue, the predecessor rules cover it.
    Any prefix touching a nominal node is conservatively treated as nonlocal because
    nominal equivalence classes can bridge incoming edges across distinct nodes. -/
def PathConsequences.nonlocalRoots (paths : PathConsequences) (ix : CoreTBox.Index)
    (st : State) (hasNominal : Array Bool) (r : Nat) (roots : Array Nat) : Array Nat := Id.run do
  let some starts := paths.initial[r]?
    | return roots.filter fun v =>
        !(st.out.getD v #[]).isEmpty || !(st.inn.getD v #[]).isEmpty ||
          !(st.loops.getD v {}).isEmpty
  let adjacent := fun v =>
    (st.out.getD v #[]).map (fun edge => (edge.role, edge.target, true)) ++
    (st.inn.getD v #[]).map (fun (role, parent) => (ix.inverse.getD role role, parent, false)) ++
    (st.loops.getD v {}).toArray.map (fun role => (role, v, false))
  let mut answer := #[]
  for v in roots do
    let adjV := adjacent v
    let touched :=
      (hasNominal.getD v false && !adjV.isEmpty) ||
      adjV.any fun (first, u, forward) =>
        starts.any fun initial =>
          let qs := paths.nextStep.getD (first, initial) #[]
          (!qs.isEmpty && hasNominal.getD u false) ||
          qs.any fun q =>
            (adjacent u).any fun (second, _, nextForward) =>
              (paths.nextStep.getD (second, q) #[]).any fun q' =>
                paths.continues.contains q' || ((forward || nextForward) && paths.accepting.contains q')
    if touched then answer := answer.push v
  return answer

/-- Tail-recursive clash propagation along predecessors, nominal watchers, and disjuncts. -/
def propagateClashes (t : Table) : Nat → List Nat → State → Array SatStep → State × Array SatStep
  | 0, _, st, log => (st, log)
  | _, [], st, log => (st, log)
  | fuel + 1, v :: rest, st, log =>
    let nodeAt := fun (i : Nat) => t.nodes.getD i .top
    let (st1, pending1, log1) := (st.inn.getD v #[]).foldl (init := (st, rest, log)) fun (s, pend, lg) (r, u) =>
      if !s.clashed.getD u false then
        let lg' := match (s.out.getD u #[]).findIdx? (fun e => e.role == r && e.target == v) with
          | some eIdx => lg.push (.clashEdge u eIdx)
          | none => match (s.out.getD u #[]).findIdx? (fun e => e.target == v) with
            | some eIdx => lg.push (.clashEdge u eIdx)
            | none => lg
        ({ s with clashed := s.clashed.set! u true }, u :: pend, lg')
      else (s, pend, lg)
    let (st1b, pending1b, log1b) := (st1.nominalWatch.getD v #[]).foldl (init := (st1, pending1, log1)) fun (s, pend, lg) u =>
      if !s.clashed.getD u false then
        ({ s with clashed := s.clashed.set! u true }, u :: pend, lg.push (.clashNom u (s.rep.getD v 0)))
      else (s, pend, lg)
    let (st2, pending2, log2) := (st1b.disjWatch.getD v #[]).foldl (init := (st1b, pending1b, log1b)) fun (s, pend, lg) (u, disj) =>
      if s.clashed.getD u false then (s, pend, lg)
      else match nodeAt disj with
      | .disj l r =>
        let surviving := if s.nodeOf[l]? == some v then r else l
        if (s.nodeOf[surviving]?).any (s.clashed.getD · false) then
          ({ s with clashed := s.clashed.set! u true }, u :: pend, lg.push (.clashDisj u disj))
        else if !(s.labels.getD u {}).contains surviving then
          ({ s with queue := s.queue.push u surviving }, pend, lg.push (.disjElim u disj surviving))
        else (s, pend, lg)
      | _ => (s, pend, lg)
    propagateClashes t fuel pending2 st2 log2

def State.closeClashes (st : State) (lt : LogTables) (t : Table) (ix : CoreTBox.Index) (rsub : RoleSubTable)
    (log : Array SatStep) : State × Array SatStep := Id.run do
  let nodeAt := fun (i : Nat) => t.nodes.getD i .top
  let roleSub := fun (a b : Nat) => rsub.sub ix a b
  let hasMax := t.nodes.any fun nd => match nd with | .max _ _ _ => true | _ => false
  let hasMinGt1 := t.nodes.any fun nd => match nd with | .min n _ _ => decide (n > 1) | _ => false
  let mut st := st
  let mut log := log
  -- A forced edge in a zero bound, a single lower bound exceeding a compatible upper
  -- bound, or an at-least-2 edge forced into a nominal (Condition 5), witnesses a clash.
  if hasMinGt1 || hasMax then
    for v in [0:st.rep.size] do
      let outV := st.out.getD v #[]
      if hasMinGt1 then
        let isNom := fun (k : Nat) => match nodeAt k with | .atom (.nom _ true) => true | _ => false
        for eIdx in [0:outV.size] do
          let edge := outV[eIdx]!
          if decide (edge.count > 1) then
            let fillerLabs := match st.nodeOf[edge.filler]? with
              | some w => st.labelList.getD w #[]
              | none => #[]
            if isNom edge.filler then
              st := { st with clashed := st.clashed.set! v true }
              log := log.push (.clashCardNom v eIdx edge.filler none)
            else if let some nomK := fillerLabs.find? isNom then
              st := { st with clashed := st.clashed.set! v true }
              log := log.push (.clashCardNom v eIdx nomK none)
            else if let some nomK := (st.scopeFor ix rsub v edge.role).find? isNom then
              st := { st with clashed := st.clashed.set! v true }
              log := log.push (.clashCardNom v eIdx nomK (findScopeAllId st lt ix rsub v edge.role nomK))
      if hasMax then
        for upper in st.labelList.getD v #[] do
          let .max m r d := nodeAt upper | continue
          let lab := st.labels.getD v {}
          if m == 0 && (st.loops.getD v {}).contains r && lab.contains d then
            st := { st with clashed := st.clashed.set! v true }
            log := log.push (.clashLoopMax0 v upper r)
          for eIdx in [0:outV.size] do
            let edge := outV[eIdx]!
            if !roleSub edge.role r then continue
            if decide (edge.count > m) then
              if m == 0 then
                if (st.labels.getD edge.target {}).contains d then
                  st := { st with clashed := st.clashed.set! v true }
                  log := log.push (.clashCard v upper eIdx none)
              else
                if edge.filler == d || (st.nodeOf[edge.filler]?).any (fun w => (st.labels.getD w {}).contains d) then
                  st := { st with clashed := st.clashed.set! v true }
                  log := log.push (.clashCard v upper eIdx none)
                else if (st.scopeFor ix rsub v edge.role).contains d then
                  st := { st with clashed := st.clashed.set! v true }
                  log := log.push (.clashCard v upper eIdx (findScopeAllId st lt ix rsub v edge.role d))
  if !st.clashed.any id then return (st, log)
  let pending := (List.range st.rep.size).filter (st.clashed.getD · false)
  return propagateClashes t (st.rep.size + 1) pending st log

/-! ### Data properties

Data values are leaves and are never shared, so a node's data restrictions are decided at the
node: `mkSubjectsDataCSP` collects its lower and upper bounds with the problem's data ranges,
sub-properties, disjointness and functionality, and the exact `solveDataCSP` decides them.
Data restrictions on the left of inclusions (domains: `∃dp.Literal ⊑ C`) are added when one
of the node's lower bounds implies them. -/

/-- Which new labels can affect a node's predecessors: a label that satisfies no existential,
    in a problem without functional restrictions, cannot. Built once, outside the loop. -/
structure Relevance where
  witnessedFillers : Array Bool
  anyFunctional : Bool
  /-- Binary triggers per label: `(other child, conjunction)` for each `.conj` subterm of an
      inclusion's left-hand side that has this label as a child. -/
  binary : Array (Array (Nat × Nat))
  /-- The same triggers keyed by both children, for walking a node's label instead. -/
  pair : Std.HashMap (Nat × Nat) (Array Nat)
  /-- Right-hand sides of inclusions whose left-hand side is a conjunction. -/
  conjTold : Array (Array Nat)

/-- Tail-recursive collection of binary conjunction triggers from TBox premises. -/
def collectConjSubterms (t : Table) : Nat → List Nat → Std.HashSet Nat →
    Array (Array (Nat × Nat)) → Std.HashMap (Nat × Nat) (Array Nat) →
    Std.HashSet Nat × Array (Array (Nat × Nat)) × Std.HashMap (Nat × Nat) (Array Nat)
  | 0, _, seen, binary, pair => (seen, binary, pair)
  | _, [], seen, binary, pair => (seen, binary, pair)
  | fuel + 1, k :: rest, seen, binary, pair =>
    if seen.contains k then collectConjSubterms t fuel rest seen binary pair
    else
      let seen' := seen.insert k
      match t.nodes.getD k .top with
      | .conj l r =>
        let b1 := binary.modify l (·.push (r, k))
        let b2 := if l != r then b1.modify r (·.push (l, k)) else b1
        let p1 := pair.alter (l, r) (fun js => some ((js.getD #[]).push k))
        let p2 := if l != r then p1.alter (r, l) (fun js => some ((js.getD #[]).push k)) else p1
        collectConjSubterms t fuel (l :: r :: rest) seen' b2 p2
      | .disj l r =>
        collectConjSubterms t fuel (l :: r :: rest) seen' binary pair
      | .some _ f | .min 1 _ f =>
        collectConjSubterms t fuel (f :: rest) seen' binary pair
      | _ => collectConjSubterms t fuel rest seen' binary pair

/-- Conjunctive left-hand sides are binarized along their interned `.conj` subterms (ELK):
    when both children of a subterm are labels of a node, the subterm itself is added, which
    holds exactly when both do. -/
def Relevance.build (c : CoreTBox p) (ix : CoreTBox.Index) : Relevance :=
  let t := c.table
  let n := t.nodes.size
  let conjTold := c.tbox.foldl (init := Array.replicate n #[]) fun acc (sub, sup) =>
    if (ix.conjuncts.getD sub #[sub]).size > 1 then
      acc.modify sub (·.push sup)
    else acc
  let roots := c.tbox.toList.map Prod.fst
  let fuel := roots.length + 2 * n + 1
  let (_, binary, pair) := collectConjSubterms t fuel roots {} (Array.replicate n #[]) {}
  let disj := DisjunctionIndex.build t
  { witnessedFillers := (witnessedRestrictions c disj).map fun m => !m.isEmpty
    anyFunctional := t.nodes.any fun nd => match nd with | .max 1 _ _ => true | _ => false
    binary, pair, conjTold }

/-- Fire what adding label `i` to a node (label set `lab`, listed as `labels`) completes:
    conjunction subterms, walking the smaller of `i`'s triggers and the node's labels, and the
    inclusions whose conjunctive left-hand side is `i`. -/
def Relevance.fire (rel : Relevance) (lt : LogTables) (lab : Std.HashSet Nat) (labels : Array Nat)
    (v i : Nat) (adds : WorkQueue) (log : Array SatStep) : WorkQueue × Array SatStep := Id.run do
  let mut adds := adds
  let mut log := log
  let bins := rel.binary.getD i #[]
  if bins.size ≤ labels.size then
    for (other, k) in bins do
      if lab.contains other && !lab.contains k then
        adds := adds.push v k
        log := log.push (.conjIntro v k)
  else
    for o in labels do
      for k in rel.pair.getD (i, o) #[] do
        if !lab.contains k then
          adds := adds.push v k
          log := log.push (.conjIntro v k)
  for j in rel.conjTold.getD i #[] do
    if !lab.contains j then
      adds := adds.push v j
      if let some tIdx := lt.tboxIdx[(i, j)]? then
        log := log.push (.tbox v tIdx)
  return (adds, log)

/-- Precomputed read-only tables used by each step of the saturation worklist. -/
structure SatConfig where
  initial : Array Nat
  forbiddenLoops : List Nat
  disjointLoops : List (Nat × Nat)
  selfLabels : Array (Array (Bool × Nat))
  disjunctions : DisjunctionIndex
  witnessed : Array (Std.HashMap Nat (Array Nat))
  witnessedFillers : Array Bool
  roleSub : RoleSubTable
  booleanTriggers : Array (Array (Option Nat × Nat))
  dataAnte : Array Nat
  dataSupersMap : Std.HashMap IRI (List IRI)
  dataAnteByProp : Std.HashMap IRI (Array Nat)

def SatConfig.build (c : CoreTBox p) (ix : CoreTBox.Index) : SatConfig :=
  let t := c.table
  let initial := ((t.lookup .top).toList ++ (p.chars.reflexive.filterMap fun r =>
    t.lookup (.self (r, false) true))).toArray
  let forbiddenLoops := (p.chars.irreflexive ++ p.chars.asymmetric).filterMap fun r =>
    t.lookupRole (r, false)
  let disjointLoops := p.chars.disjoint.filterMap fun (r, s) => do
    let a ← t.lookupRole r
    let b ← t.lookupRole s
    return (a, b)
  let selfLabels := t.concepts.foldl (init := Array.replicate t.roles.size #[]) fun acc label =>
    match label with
    | .self r positive =>
      match t.lookupRole r, t.lookup label with
      | some id, some i => acc.modify id (·.push (positive, i))
      | _, _ => acc
    | _ => acc
  let disjunctions := DisjunctionIndex.build t
  let witnessed := witnessedRestrictions c disjunctions
  let dataAnte := dataAntecedents c ix
  { initial, forbiddenLoops, disjointLoops, selfLabels
    disjunctions
    witnessed
    witnessedFillers := witnessed.map fun m => !m.isEmpty
    roleSub := RoleSubTable.build ix
    booleanTriggers := booleanAntecedents c
    dataAnte
    dataSupersMap := buildDataSupersMap p
    dataAnteByProp := buildDataAnteByProp t dataAnte }

/-- Mutable worklist cursors carried across `satStep` iterations. -/
structure SatWork where
  st : State
  qi : Nat
  pi : Nat
  forward : Std.HashSet Nat
  clashDirty : Bool
  log : Array SatStep

def addWitnessedLoop (ix : CoreTBox.Index) (witnessed : Array (Std.HashMap Nat (Array Nat)))
    (labV : Std.HashSet Nat) (adds : WorkQueue) (log : Array SatStep) (v ρ f : Nat) :
    WorkQueue × Array SatStep := Id.run do
  let byRole := witnessed.getD f {}
  if byRole.isEmpty then return (adds, log)
  let mut adds := adds
  let mut log := log
  for r in ix.superRoles.getD ρ #[] do
    for label in byRole.getD r #[] do
      if !labV.contains label then
        adds := adds.push v label
        log := log.push (.loopExistIntro v ρ label)
  return (adds, log)

def addWitnessedEdge (ix : CoreTBox.Index) (witnessed : Array (Std.HashMap Nat (Array Nat)))
    (labV : Std.HashSet Nat) (adds : WorkQueue) (log : Array SatStep) (v edgeIdx ρ f : Nat) :
    WorkQueue × Array SatStep := Id.run do
  let byRole := witnessed.getD f {}
  if byRole.isEmpty then return (adds, log)
  let mut adds := adds
  let mut log := log
  for r in ix.superRoles.getD ρ #[] do
    for label in byRole.getD r #[] do
      if !labV.contains label then
        adds := adds.push v label
        log := log.push (.existIntro v edgeIdx label)
  return (adds, log)

def replayWitness (lt : LogTables) (ix : CoreTBox.Index) (rsub : RoleSubTable)
    (witnessed : Array (Std.HashMap Nat (Array Nat)))
    (witnessedFillers : Array Bool)
    (st : State) (adds : WorkQueue) (log : Array SatStep) (v edgeIdx ρ w : Nat) :
    WorkQueue × Array SatStep := Id.run do
  let mut adds := adds
  let mut log := log
  let labV := st.labels.getD v {}
  for j in st.labelList.getD w #[] do
    if witnessedFillers.getD j false then
      (adds, log) := addWitnessedEdge ix witnessed labV adds log v edgeIdx ρ j
  let invρ := ix.inverse.getD ρ ρ
  for (r, g) in st.universals.getD w #[] do
    if rsub.sub ix invρ r && !labV.contains g then
      adds := adds.push v g
      if let some allId := lt.allNodeId[(r, g)]? then
        log := log.push (.allPred v edgeIdx allId)
  return (adds, log)

/-- Flat in-place accumulator threaded through `satStepTriggers`, `satStepNode`, and `satLoopGo`
    so the hot worklist loop avoids per-pop `Prod` and `SatWork` heap allocations. -/
structure StepAcc where
  st : State
  adds : WorkQueue
  forward : Std.HashSet Nat
  log : Array SatStep

@[noinline] def StepAcc.drainStateQueue (acc : StepAcc) : StepAcc :=
  if acc.st.queue.isEmpty then acc
  else
    let (extra, s) := acc.st.takeQueue
    { acc with st := s, adds := acc.adds.append extra }

/-- Phase 1 of processing `(v, i)`: record label `i` at `v` and fire all label-triggered rules. -/
def satStepTriggers (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences) (rel : Relevance)
    (cfg : SatConfig) (lt : LogTables) (acc : StepAcc) (v i : Nat) : StepAcc := Id.run do
  let t := c.table
  let nodeAt := fun (k : Nat) => t.nodes.getD k .top
  let ⟨st0, adds0, fwd0, log0⟩ := acc
  let mut st := st0.recordLabel v i
  let mut adds := adds0
  let mut forward := fwd0
  let mut log := log0
  if !paths.seeds.isEmpty then
    for (q, query) in paths.seeds.getD i #[] do
      (st, log) := paths.advance lt st v q query log
  let lab := st.labels.getD v {}
  let repV := st.rep.getD v 0
  for u in st.nominalWatch.getD v #[] do
    if !(st.labels.getD u {}).contains i then
      adds := adds.push u i
      if (st.labels.getD u {}).contains repV then
        log := log.push (.nomCopy u repV i)
      else
        log := log.push (.nomSymCopy v (st.rep.getD u 0) i)
  let isFiller := rel.witnessedFillers.getD i false
  if isFiller then
    let lo := st.loops.getD v {}
    if !lo.isEmpty then
      for ρ in lo do
        (adds, log) := addWitnessedLoop ix cfg.witnessed lab adds log v ρ i
  let inc := st.inn.getD v #[]
  if isFiller && !inc.isEmpty then
    for (ρ, u) in inc do
      if let some eIdx := (st.out.getD u #[]).findIdx? (fun e => e.role == ρ && e.target == v) then
        (adds, log) := addWitnessedEdge ix cfg.witnessed (st.labels.getD u {}) adds log u eIdx ρ i
  forward := if rel.anyFunctional && !inc.isEmpty then
    inc.foldl (init := forward) fun fwd (_, u) => if !(st.functional.getD u #[]).isEmpty then fwd.insert u else fwd
  else forward
  -- ⊑ and Boolean antecedent triggers.
  for (other, j) in cfg.booleanTriggers.getD i #[] do
    if other.all lab.contains && !lab.contains j then
      adds := adds.push v j
      match nodeAt j with
      | .disj l r =>
        if i == l then log := log.push (.disjIntroL v j)
        else if i == r then log := log.push (.disjIntroR v j)
      | _ => pure ()
  for (j, tIdx) in lt.toldWithIdx.getD i #[] do
    if !lab.contains j then
      adds := adds.push v j
      if tIdx < c.tbox.size then
        log := log.push (.tbox v tIdx)
  (adds, log) := rel.fire lt lab (st.labelList.getD v #[]) v i adds log
  -- Complementary labels force a clash.
  if let some k := cfg.disjunctions.complement.getD i none then
    if lab.contains k then
      st := st.markClashed v
      log := log.push (.clashDual v i k)
  let refutes := cfg.disjunctions.refutes.getD i #[]
  if !refutes.isEmpty then
    (st, log) := resolveUnits cfg.disjunctions lab v refutes st log
  -- Revisit disjunctions watching this node.
  for (u, d) in st.disjWatch.getD v #[] do
    if let .disj l r := nodeAt d then
      let other := if st.nodeOf[l]? == some v then r else l
      if let some ov := st.nodeOf[other]? then
        if (st.labels.getD ov {}).contains i && !(st.labels.getD u {}).contains i then
          adds := adds.push u i
          log := log.push (.disjElim u d i)
  -- Data antecedents implied by a new data lower bound (indexed by super-property).
  if !cfg.dataAnte.isEmpty then
    if let some low := (t.concepts[i]?).bind dataLower then
      let supers := cfg.dataSupersMap[low.1]?.getD [low.1]
      for dp in supers do
        for k in cfg.dataAnteByProp[dp]?.getD #[] do
          if !lab.contains k then
            if let some con := t.concepts[k]? then
              if dataImpliesWith supers low con == some true then
                adds := adds.push v k
                log := log.push (.dataImp v i k)
  return { st, adds, forward, log }

/-- Whether `f` is a positive nominal node `.atom (.nom _ true)` in `t`. -/
def isNomConcept (t : Table) (f : Nat) : Bool :=
  if f < t.nodes.size then
    match t.nodes.getD f .top with
    | .atom (.nom _ true) => true
    | _ => false
  else false

/-- Whether `v` is the canonical (unscoped) node of a positive nominal `{a}`. -/
def isBareNominal (t : Table) (st : State) (v : Nat) : Bool :=
  let rep := st.rep.getD v 0
  if rep < t.nodes.size then
    match t.nodes.getD rep .top with
    | .atom (.nom _ true) => st.nodeOf[rep]? == some v
    | _ => false
  else false

/-- Existential / at-least witness expansion for `(v, srcId, ρ, f, count)`. -/
def satStepExist (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences) (cfg : SatConfig)
    (lt : LogTables) (st : State) (adds : WorkQueue) (forward : Std.HashSet Nat) (log : Array SatStep)
    (v srcId ρ f count : Nat) : State × WorkQueue × Std.HashSet Nat × Array SatStep := Id.run do
  if count == 0 then return (st, adds, forward, log)
  let t := c.table
  let roleSub := fun (a b : Nat) => cfg.roleSub.sub ix a b
  let lab := st.labels.getD v {}
  let mut st := st
  let mut adds := adds
  let mut forward := forward
  let mut log := log
  let outgoing := st.out.getD v #[]
  if let some index := outgoing.findIdx? (fun e => e.role == ρ && e.filler == f) then
    let oldCount := (outgoing[index]!).count
    if count > oldCount then
      st := { st with out := st.out.modify v (·.modify index (fun edge =>
        { edge with count := max count edge.count })) }
      log := log.push (.upgradeEdgeCount v index srcId)
  else if decide (count > 1) ||
      (!((st.loops.getD v {}).contains ρ && lab.contains f) &&
       !outgoing.any (fun edge =>
         roleSub edge.role ρ && (st.labels.getD edge.target {}).contains f)) then
    let scope := st.scopeFor ix cfg.roleSub v ρ
    let nomDirect := isNomConcept t f && isBareNominal t st v
    let effScope := if nomDirect then #[] else scope
    let (w', st1, log1) := st.ensureWitness lt f effScope cfg.initial log
    log := log1
    let edgeIdx := outgoing.size
    let edge : WitnessEdge := { role := ρ, filler := f, target := w', count, group := edgeIdx }
    st := { st1 with
      out := st1.out.modify v (·.push edge)
      inn := st1.inn.modify w' (·.push (ρ, v)) }
    let scopeAlls : Array Nat := effScope.map fun g =>
      (findScopeAllId st lt ix cfg.roleSub v ρ g).getD 0
    log := log.push (.addEdge v srcId w' scopeAlls)
    (st, log) := paths.replay lt st v ρ w' log
    (adds, log) := replayWitness lt ix cfg.roleSub cfg.witnessed cfg.witnessedFillers st adds log v edgeIdx ρ w'
    if nomDirect then
      let wLab := st.labels.getD w' {}
      for g in scope do
        if !wLab.contains g then
          adds := adds.push w' g
          if let some allId := findScopeAllId st lt ix cfg.roleSub v ρ g then
            log := log.push (.nomAllSucc v edgeIdx allId)
  if !(st.functional.getD v #[]).isEmpty then forward := forward.insert v
  return (st, adds, forward, log)

/-- Positive `Self` expansion for `(v, selfId, r)`. -/
def satStepSelf (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences) (cfg : SatConfig)
    (lt : LogTables) (st : State) (adds : WorkQueue) (log : Array SatStep) (v selfId : Nat)
    (r : Sabrina.ALC.OrientedRole) : State × WorkQueue × Array SatStep := Id.run do
  let t := c.table
  let lab := st.labels.getD v {}
  let mut st := st
  let mut adds := adds
  let mut log := log
  if let some role := t.lookupRole r then
    let inv := ix.inverse.getD role role
    let mut loops := st.loops.getD v {}
    for s in (ix.superRoles.getD role #[]) ++ (ix.superRoles.getD inv #[]) do
      if loops.contains s then continue
      loops := loops.insert s
      st := { st with loops := st.loops.set! v loops }
      log := log.push (.selfLoop v selfId s)
      (st, log) := paths.replay lt st v s v log
      for label in st.labelList.getD v #[] do
        (adds, log) := addWitnessedLoop ix cfg.witnessed lab adds log v s label
      for (u, g) in st.universals.getD v #[] do
        if s == u && !lab.contains g then
          adds := adds.push v g
          if let some allId := lt.allNodeId[(u, g)]? then
            log := log.push (.allLoop v allId s)
      for (positive, label) in cfg.selfLabels.getD s #[] do
        if positive then
          if !lab.contains label then
            adds := adds.push v label
            log := log.push (.selfIntro v label s)
        else if lab.contains label then
          st := { st with clashed := st.clashed.set! v true }
          log := log.push (.clashLoopNegSelf v label s)
    let mut clashedLoop := false
    for s in loops do
      if let some idx := lt.irreflIdx[s]? then
        st := { st with clashed := st.clashed.set! v true }
        log := log.push (.clashLoopIrrefl v s idx)
        clashedLoop := true
        break
      else if let some idx := lt.asymIdx[s]? then
        st := { st with clashed := st.clashed.set! v true }
        log := log.push (.clashLoopAsym v s idx)
        clashedLoop := true
        break
    if !clashedLoop then
      for (a, b) in cfg.disjointLoops do
        if loops.contains a && loops.contains b then
          st := { st with clashed := st.clashed.set! v true }
          if let some idx := lt.disjIdx[(a, b)]? then
            log := log.push (.clashLoopDisj v a b idx)
          break
  return (st, adds, log)

/-- Phase 2 of processing `(v, i)`: structural expansion of `nodeAt i`. -/
def satStepNode (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences) (cfg : SatConfig)
    (lt : LogTables) (acc : StepAcc) (v i : Nat) : StepAcc := Id.run do
  let t := c.table
  let nodeAt := fun (k : Nat) => t.nodes.getD k .top
  let roleSub := fun (a b : Nat) => cfg.roleSub.sub ix a b
  let ⟨st0, adds0, fwd0, log0⟩ := acc
  let lab := st0.labels.getD v {}
  let mut st := st0
  let mut adds := adds0
  let mut forward := fwd0
  let mut log := log0
  match nodeAt i with
  | .bottom =>
    st := st.markClashed v
    log := log.push (.clashBottom v i)
  | .conj l r =>
    if !lab.contains l then
      adds := adds.push v l
      log := log.push (.conjElimL v i)
    if !lab.contains r then
      adds := adds.push v r
      log := log.push (.conjElimR v i)
  | .disj l r =>
    (st, log) := resolveUnits cfg.disjunctions lab v #[i] st log
    let (vl, st1, log1) := st.ensureWitness lt l #[] cfg.initial log
    let (vr, st2, log2) := st1.ensureWitness lt r #[] cfg.initial log1
    st := st2.addDisjWatch vl vr v i
    log := log2
    let ll := st.labels.getD vl {}
    for d in st.labelList.getD vr #[] do
      if ll.contains d && !lab.contains d then
        adds := adds.push v d
        log := log.push (.disjElim v i d)
  | .some ρ f =>
    (st, adds, forward, log) := satStepExist c ix paths cfg lt st adds forward log v i ρ f 1
  | .min n ρ f =>
    (st, adds, forward, log) := satStepExist c ix paths cfg lt st adds forward log v i ρ f n
  | .max 1 r d =>
    st := st.addFunctional v r d
    forward := forward.insert v
  | .all ρ' g =>
    if (st.loops.getD v {}).contains ρ' && !lab.contains g then
      adds := adds.push v g
      log := log.push (.allLoop v i ρ')
    st := st.addUniversal v ρ' g
    if isBareNominal t st v then
      let outV := st.out.getD v #[]
      for eIdx in [0:outV.size] do
        let edge := outV[eIdx]!
        if roleSub edge.role ρ' && isBareNominal t st edge.target then
          if !(st.labels.getD edge.target {}).contains g then
            adds := adds.push edge.target g
            log := log.push (.nomAllSucc v eIdx i)
    if (st.out.getD v #[]).any (fun edge => roleSub edge.role ρ') then
      forward := forward.insert v
    for (ρ, u) in st.inn.getD v #[] do
      if roleSub (ix.inverse.getD ρ ρ) ρ' && !(st.labels.getD u {}).contains g then
        adds := adds.push u g
        if let some eIdx := (st.out.getD u #[]).findIdx? (fun e => e.role == ρ && e.target == v) then
          log := log.push (.allPred u eIdx i)
  | .atom (.nom _ true) =>
    let (nominal, next, log1) := st.ensureWitness lt i #[] cfg.initial log
    st := next
    log := log1
    if v != nominal then
      st := st.addNominalWatch nominal v
      for label in st.labelList.getD nominal #[] do
        if !lab.contains label then
          adds := adds.push v label
          log := log.push (.nomCopy v i label)
      if isBareNominal t st v then
        st := st.addNominalWatch v nominal
        let nLab := st.labels.getD nominal {}
        for label in st.labelList.getD v #[] do
          if !nLab.contains label then
            adds := adds.push nominal label
            log := log.push (.nomSymCopy v i label)
  | .atom (.self r true) =>
    (st, adds, log) := satStepSelf c ix paths cfg lt st adds log v i r
  | .atom (.self r false) =>
    if let some ρ := t.lookupRole r then
      if (st.loops.getD v {}).contains ρ then
        st := st.markClashed v
        log := log.push (.clashLoopNegSelf v i ρ)
  | _ => pure ()
  return { st, adds, forward, log }

/-- Process one queue item `(v, i)` in the saturation worklist. -/
def satStepPop (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences) (rel : Relevance)
    (cfg : SatConfig) (lt : LogTables) (st : State) (qi pi : Nat) (forward : Std.HashSet Nat)
    (clashDirty : Bool) (log : Array SatStep) : SatWork :=
  let v := st.queue.nodes[qi]!
  let i := st.queue.labels[qi]!
  let qi := qi + 1
  if (if h : v < st.labels.size then st.labels[v].contains i else false) then
    { st, qi, pi, forward, clashDirty, log }
  else
    let (q, st0) := st.takeQueue
    let acc1 := satStepTriggers c ix paths rel cfg lt ⟨st0, q, forward, log⟩ v i
    let acc2 := satStepNode c ix paths cfg lt acc1 v i
    { st := acc2.st.putQueue acc2.adds
      qi, pi, forward := acc2.forward, clashDirty := true, log := acc2.log }

/-- Process idle work when the main queue is caught up (path queue, clash closure, or edge refinement). -/
def satStepIdle (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences)
    (cfg : SatConfig) (lt : LogTables) (st : State) (qi pi : Nat) (forward : Std.HashSet Nat)
    (clashDirty : Bool) (log : Array SatStep) : SatWork := Id.run do
  let t := c.table
  let mut st := st
  let mut log := log
  if pi < st.pathQueue.size then
    let v := st.pathQueue.nodes[pi]!
    let q := st.pathQueue.states[pi]!
    let f := st.pathQueue.queries[pi]!
    (st, log) := paths.advance lt st v q f log
    return { st, qi, pi := pi + 1, forward, clashDirty, log }
  if forward.isEmpty then
    (st, log) := st.closeClashes lt t ix cfg.roleSub log
    return { st, qi, pi, forward, clashDirty := false, log }
  let mut innRem : Std.HashMap Nat (Std.HashSet (Nat × Nat)) := {}
  let mut innAdd : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for v in forward do
    let previous := st.out.getD v #[]
    let (next, edges, log1) := st.refineEdges lt ix cfg.roleSub v cfg.initial log
    st := next
    log := log1
    if previous == edges then continue
    st := { st with out := st.out.set! v edges }
    for i in [0:edges.size] do
      let old := previous[i]!
      let edge := edges[i]!
      if edge.target != old.target then
        if !edges.any (fun e => e.role == old.role && e.target == old.target) then
          innRem := innRem.alter old.target fun s => some ((s.getD {}).insert (old.role, v))
        innAdd := innAdd.alter edge.target fun a => some ((a.getD #[]).push (edge.role, v))
        (st, log) := paths.replay lt st v edge.role edge.target log
        -- Detach the queue first: passing `st` together with its own queue would share it,
        -- and every push would copy the whole queue.
        let queue := st.queue
        st := { st with queue := {} }
        let (queue', log2) := replayWitness lt ix cfg.roleSub cfg.witnessed cfg.witnessedFillers st queue log v i edge.role edge.target
        log := log2
        st := { st with queue := queue' }
  st := st.applyInnBatch innRem innAdd
  return { st, qi, pi, forward := {}, clashDirty, log }

/-- One iteration of the saturation worklist (queue item, path item, clash closure, or edge refinement). -/
def satStep (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences) (rel : Relevance)
    (cfg : SatConfig) (lt : LogTables) : SatWork → SatWork
  | ⟨st, qi, pi, forward, clashDirty, log⟩ =>
    if qi == st.queue.size then
      satStepIdle c ix paths cfg lt st qi pi forward clashDirty log
    else
      satStepPop c ix paths rel cfg lt st qi pi forward clashDirty log

/-- Tail-recursive fuel-bounded worklist loop keeping the active `WorkQueue` detached in `StepAcc`
    so each pop performs zero `SatWork`/`Prod` heap allocations. -/
def satLoopGo (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences) (rel : Relevance)
    (cfg : SatConfig) (lt : LogTables) : Nat → StepAcc → Nat → Nat → Bool → State × Array SatStep
  | 0, acc, _, _, _ => ({ acc.st.putQueue acc.adds with saturated := false }, acc.log)
  | fuel + 1, acc, qi, pi, clashDirty =>
    if qi < acc.adds.size then
      let v := acc.adds.nodes[qi]!
      let i := acc.adds.labels[qi]!
      let qi' := qi + 1
      if (if h : v < acc.st.labels.size then acc.st.labels[v].contains i else false) then
        satLoopGo c ix paths rel cfg lt fuel acc qi' pi clashDirty
      else
        let acc1 := satStepTriggers c ix paths rel cfg lt acc v i
        let acc2 := satStepNode c ix paths cfg lt acc1 v i
        let acc3 := acc2.drainStateQueue
        satLoopGo c ix paths rel cfg lt fuel acc3 qi' pi true
    else if pi < acc.st.pathQueue.size || !acc.forward.isEmpty || clashDirty then
      let ⟨st', qi', pi', fwd', cd', log'⟩ :=
        satStepIdle c ix paths cfg lt (acc.st.putQueue acc.adds) qi pi acc.forward clashDirty acc.log
      let (q', st0') := st'.takeQueue
      satLoopGo c ix paths rel cfg lt fuel ⟨st0', q', fwd', log'⟩ qi' pi' cd'
    else
      ({ acc.st.putQueue acc.adds with saturated := true }, acc.log)

/-- Tail-recursive fuel-bounded worklist loop. Marks `saturated := true` iff a fixpoint is reached. -/
def satLoop (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences) (rel : Relevance)
    (cfg : SatConfig) (lt : LogTables) (fuel : Nat) (w : SatWork) : State × Array SatStep :=
  let (q, st0) := w.st.takeQueue
  satLoopGo c ix paths rel cfg lt fuel ⟨st0, q, w.forward, w.log⟩ w.qi w.pi w.clashDirty

/-- Post-worklist clash checks: role characteristics on edges and per-node DataCSP. -/
def postClashPass (c : CoreTBox p) (ix : CoreTBox.Index) (cfg : SatConfig) (lt : LogTables)
    (st : State) (log : Array SatStep) : State × Array SatStep := Id.run do
  let t := c.table
  let asymIds := p.chars.asymmetric.filterMap fun r => t.lookupRole (r, false)
  let mut st := st
  let mut log := log
  let mut dataClash := false
  if !asymIds.isEmpty || !cfg.disjointLoops.isEmpty then
    for v in [0:st.rep.size] do
      let outV := st.out.getD v #[]
      for eIdx in [0:outV.size] do
        let edge := outV[eIdx]!
        let sup := ix.superRoles.getD edge.role #[]
        let mut clashedEdge := false
        for r in asymIds do
          if sup.contains r && sup.contains (ix.inverse.getD r r) then
            st := { st with clashed := st.clashed.set! v true }
            if let some idx := lt.asymIdx[r]? then
              log := log.push (.clashEdgeAsym v eIdx idx)
            dataClash := true
            clashedEdge := true
            break
        if !clashedEdge then
          for (a, b) in cfg.disjointLoops do
            if (sup.contains a && sup.contains b) ||
                (sup.contains (ix.inverse.getD a a) && sup.contains (ix.inverse.getD b b)) then
              st := { st with clashed := st.clashed.set! v true }
              if let some idx := lt.disjIdx[(a, b)]? then
                log := log.push (.clashEdgeDisj v eIdx idx)
              dataClash := true
              break
  if t.concepts.any isDataConcept then
    for v in [0:st.rep.size] do
      let ds := nodeData t st v
      if ds.isEmpty then continue
      let csp := SROIQD.Termination.mkSubjectsDataCSP p [(0, ds)] []
      if csp.isSROIQD && (SROIQD.Termination.solveDataCSP csp).isNone then
        st := { st with clashed := st.clashed.set! v true }
        let dataIds := (st.labelList.getD v #[]).filter fun k =>
          match t.concepts[k]? with
          | some cpt => isDataConcept cpt
          | none => false
        log := log.push (.clashData v dataIds)
        dataClash := true
  if dataClash then
    (st, log) := st.closeClashes lt t ix cfg.roleSub log
  return (st, log)

/-! #### `∀`-weakening

`∀r'.Z ⊑ ∀r.X` whenever `r ⊑* r'` and `Z ⊑ X`. The saturation never derives a universal that is
not told, so an antecedent such as `∃r.X ⊓ ∀r.X ⊑ B` (OBO closure axioms) stays undecided at a
node with `∀r'.Z`, which makes the node critical. After the worklist reaches its fixpoint, the
weakened universals that occur as conjuncts of TBox antecedents are queued and the worklist
resumes. `Z ⊑ X` is read off the label of `Z`'s node. -/

/-- `.all` nodes occurring as (nested) conjuncts of a TBox antecedent, keyed by filler. -/
def allWeakenCands (c : CoreTBox p) : Std.HashMap Nat (Array (Nat × Nat)) := Id.run do
  let t := c.table
  let rec go : Nat → Nat → Array Nat → Array Nat
    | 0, _, acc => acc
    | fuel + 1, k, acc =>
      match t.nodes.getD k .top with
      | .conj l r => go fuel r (go fuel l acc)
      | .all _ _ => acc.push k
      | _ => acc
  let mut seen : Std.HashSet Nat := {}
  let mut out : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for e in c.tbox do
    for k in go (t.nodes.size + 1) e.1 #[] do
      if !seen.contains k then
        seen := seen.insert k
        if let .all ρ g := t.nodes.getD k .top then
          out := out.alter g fun o => some ((o.getD #[]).push (k, ρ))
  return out

/-- The checked `∀`-weakening condition: `k = ∀ρ.g`, and `v` has a universal `(ρ', z)` with
    `ρ ⊑* ρ'` and `z = g` or `g` in the label of `z`'s node. -/
def allWeakenOk (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (v k : Nat) : Bool :=
  decide (v < st.rep.size) &&
  match c.table.nodes[k]? with
  | some (.all ρ g) =>
    (st.universals.getD v #[]).any fun rz =>
      (ix.superRoles.getD ρ #[]).contains rz.1 &&
      (rz.2 == g || match st.nodeOf[rz.2]? with
        | some w => (st.labels.getD w {}).contains g
        | none => false)
  | _ => false

/-- Candidate `(v, ∀ρ.g)` pairs missing from labels (filtered by `allWeakenOk` before use).
    Untrusted: the candidate label entries of each filler node are computed once per call, the
    role condition is pre-checked, and duplicates are dropped. -/
def allWeakenAdds (ix : CoreTBox.Index) (cands : Std.HashMap Nat (Array (Nat × Nat)))
    (st : State) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  if cands.isEmpty then return out
  let mut memo : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for v in [0:st.rep.size] do
    let us := st.universals.getD v #[]
    if us.isEmpty || st.clashed.getD v false then continue
    let lab := st.labels.getD v {}
    for (ρ', z) in us do
      let direct := cands.getD z #[]
      let viaNode ← match st.nodeOf[z]? with
        | none => pure #[]
        | some w =>
          match memo[w]? with
          | some m => pure m
          | none =>
            let m := (st.labelList.getD w #[]).foldl (fun acc g => acc ++ cands.getD g #[]) #[]
            memo := memo.insert w m
            pure m
      for (k, ρ) in direct ++ viaNode do
        if !lab.contains k && (ix.superRoles.getD ρ #[]).contains ρ' && !seen.contains (v, k) then
          seen := seen.insert (v, k)
          out := out.push (v, k)
  return out

/-- Queue the checked `∀`-weakening consequences, recording `SatStep.allWeaken`. -/
def allWeakenPush (c : CoreTBox p) (ix : CoreTBox.Index) (lt : LogTables)
    (cands : Std.HashMap Nat (Array (Nat × Nat))) (st : State) (log : Array SatStep) :
    State × Array SatStep := Id.run do
  let mut q := st.queue
  let mut log := log
  for (v, k) in allWeakenAdds ix cands st do
    if allWeakenOk c ix st v k then
      q := q.push v k
      if let some (.all ρ g) := c.table.nodes[k]? then
        for (ρ', z) in st.universals.getD v #[] do
          let ok := (ix.superRoles.getD ρ #[]).contains ρ' &&
            (z == g || match st.nodeOf[z]? with
              | some w => (st.labels.getD w {}).contains g
              | none => false)
          if ok then
            if let some srcId := lt.allNodeId[(ρ', z)]? then
              log := log.push (.allWeaken v srcId k)
            break
  return ({ st with queue := q }, log)

/-- Alternate `∀`-weakening and the worklist until nothing new is queued (at most `rounds`). -/
def allWeakenRounds (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences)
    (rel : Relevance) (cfg : SatConfig) (lt : LogTables) (cands : Std.HashMap Nat (Array (Nat × Nat)))
    (budget : Nat) : Nat → State → Array SatStep → State × Array SatStep
  | 0, st, log => (st, log)
  | n + 1, st, log =>
    let (st', log') := allWeakenPush c ix lt cands st log
    if st'.queue.nodes.size == st.queue.nodes.size then (st, log)
    else
      let (st1, log1) := satLoop c ix paths rel cfg lt budget
        { st := st', qi := st.queue.nodes.size, pi := st'.pathQueue.size, forward := {},
          clashDirty := true, log := log' }
      allWeakenRounds c ix paths rel cfg lt cands budget n st1 log1

/-- Saturate the representative nodes of `seeds` (and every node they reach), returning
    both the final `State` and the `SatCheck.SatStep` derivation log. -/
def saturateWithPathsLogged (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences)
    (rel : Relevance) (seeds : Array Nat) (extra : Array (Nat × Nat) := #[]) :
    State × Array SatStep := Id.run do
  let cfg := SatConfig.build c ix
  let lt := LogTables.build c ix paths.conclMeta
  let mut st : State := {}
  let mut log : Array SatStep := #[]
  for s in seeds do
    let (_, st', log') := st.ensureWitness lt s #[] cfg.initial log
    st := st'
    log := log'
  -- Initial labels of seed nodes (assertions on individuals).
  for (s, l) in extra do
    if let some v := st.nodeOf[s]? then
      st := { st with queue := st.queue.push v l }
      log := log.push (.abox v l)
  let budget := max 20_000_000 (c.table.concepts.size * c.table.concepts.size * 16)
  let (st1, log1) := satLoop c ix paths rel cfg lt budget
    { st, qi := 0, pi := 0, forward := {}, clashDirty := true, log }
  let (st1, log2) := allWeakenRounds c ix paths rel cfg lt (allWeakenCands c) budget 8 st1 log1
  let (st2, log3) := postClashPass c ix cfg lt st1 log2
  return ({ st2 with queue := {}, disjWatch := #[], pathQueue := {}, pathFacts := #[] }, log3)

/-- Saturate the representative nodes of `seeds` (and every node they reach). -/
def saturateWithPaths (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences)
    (rel : Relevance) (seeds : Array Nat) (extra : Array (Nat × Nat) := #[]) : State :=
  (saturateWithPathsLogged c ix paths rel seeds extra).1

def saturate (c : CoreTBox p) (ix : CoreTBox.Index) (seeds : Array Nat) : State :=
  saturateWithPaths c ix (PathConsequences.build c ix) (Relevance.build c ix) seeds

/-- Tail-recursive backward propagation of a boolean node flag along `inn` (and optionally
    `nominalWatch`). Each node flips from `false` to `true` at most once. -/
def spreadFlag (inn : Array (Array (Nat × Nat))) (watch : Array (Array Nat))
    (useWatch : Bool) : Nat → List Nat → Array Bool → Array Bool
  | 0, _, flags => flags
  | _, [], flags => flags
  | fuel + 1, v :: rest, flags =>
    let (flags1, stack1) := (inn.getD v #[]).foldl (init := (flags, rest)) fun (fl, stk) (_, u) =>
      if !fl.getD u false then (fl.set! u true, u :: stk) else (fl, stk)
    let (flags2, stack2) := if useWatch then
      (watch.getD v #[]).foldl (init := (flags1, stack1)) fun (fl, stk) u =>
        if !fl.getD u false then (fl.set! u true, u :: stk) else (fl, stk)
    else (flags1, stack1)
    spreadFlag inn watch useWatch fuel stack2 flags2

/-- Whether a conjunction antecedent `k` is refuted at `lab` (either by an absent positive
    sub-conjunct or by a sub-conjunct whose dual is present in `lab`). Mirrors `conjRefutedBool`
    in `SaturationCompleteness.lean`. -/
private def conjRefutedAt (t : Table) (lab : Std.HashSet Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if decide (k < t.concepts.size) &&
       !isUnsupportedAntecedent t (k + 1) k &&
       !lab.contains k then true
    else if (match t.lookup (t.concepts.getD k .top).dual with
        | some nk => lab.contains nk
        | none => false) then true
    else if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r => conjRefutedAt t lab fuel l || conjRefutedAt t lab fuel r
      | _ => false
    else false

/-- Find a supported positive sub-conjunct of `k` that must appear in `lab` for `k` not to
    be refuted by `conjRefutedAtFast`. -/
private def unsupConjKey (t : Table) (unsupArr : Array Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
    if decide (k < t.concepts.size) && !unsupArr.getD k true then some k
    else if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r => (unsupConjKey t unsupArr fuel l).orElse fun _ => unsupConjKey t unsupArr fuel r
      | _ => none
    else none

/-- `conjRefutedAt` with the per-concept `isUnsupportedAntecedent t (k + 1) k` and dual lookups
    precomputed (`unsupArr`, `dualArr`); same answers, no concept hashing per node. -/
private def conjRefutedAtFast (t : Table) (unsupArr : Array Bool) (dualArr : Array (Option Nat))
    (lab : Std.HashSet Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if decide (k < t.concepts.size) && !unsupArr.getD k true && !lab.contains k then true
    else if (match dualArr.getD k none with
        | some nk => lab.contains nk
        | none => false) then true
    else if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r => conjRefutedAtFast t unsupArr dualArr lab fuel l ||
          conjRefutedAtFast t unsupArr dualArr lab fuel r
      | _ => false
    else false

private structure StatusAcc where
  nominalDependent : Array Bool
  hasNominal : Array Bool
  crit : Array Bool
  tight : Array Bool
  tightBounds : Array (Array (Nat × Nat))
  why : Array Nat
  openDisj : Std.HashMap Nat Nat
  chainUniversals : Std.HashMap (Nat × Nat) (Array Nat)
  negNomWatch : Std.HashMap Nat (Array Nat)
  rsn : Array Nat

@[noinline] private def StatusAcc.mark (a : StatusAcc) (v k : Nat) : StatusAcc :=
  if a.crit.getD v false then a
  else
    { a with
      crit := setBoolTrue a.crit v
      why := a.why.modify (if k ≥ 50 then 5 else k) (· + 1)
      rsn := a.rsn.set! v k }

@[noinline] private def StatusAcc.setHasNominal (a : StatusAcc) (v : Nat) : StatusAcc :=
  { a with hasNominal := setBoolTrue a.hasNominal v }

@[noinline] private def StatusAcc.setNomDep (a : StatusAcc) (v : Nat) : StatusAcc :=
  { a with nominalDependent := setBoolTrue a.nominalDependent v }

@[noinline] private def StatusAcc.addTight (a : StatusAcc) (v s d : Nat) : StatusAcc :=
  { a with
    tight := setBoolTrue a.tight v
    tightBounds := modifyPushPair a.tightBounds v s d }

@[noinline] private def StatusAcc.addOpenDisj (a : StatusAcc) (j : Nat) : StatusAcc :=
  { a with openDisj := a.openDisj.alter j (fun o => some (o.getD 0 + 1)) }

@[noinline] private def StatusAcc.addChainUniv (a : StatusAcc) (ρ' g v : Nat) : StatusAcc :=
  { a with chainUniversals := a.chainUniversals.alter (ρ', g) (fun old => some ((old.getD #[]).push v)) }

@[noinline] private def StatusAcc.addNegNomWatch (a : StatusAcc) (r v : Nat) : StatusAcc :=
  { a with negNomWatch := a.negNomWatch.alter r (fun old => some ((old.getD #[]).push v)) }

/-- Saturation status (Tables 3–4): critical and tight nodes. -/
def statusWithPaths (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences)
    (st : State) : Result := Id.run do
  let t := c.table
  let nodeAt := fun (i : Nat) => t.nodes.getD i .top
  let complementOf : Nat → Option Nat := fun i =>
    match t.concepts[i]? with
    | some con => t.lookup con.dual
    | none => none
  let roleSubTable := RoleSubTable.build ix
  let roleSub := fun (a b : Nat) => roleSubTable.sub ix a b
  let n := st.rep.size
  let affectedRoles := chainRoles c ix
  let hasAnyMax := t.nodes.any fun nd => match nd with | .max _ _ _ => true | _ => false
  let hasAnyNom := t.nodes.any fun nd => match nd with | .atom (.nom _ true) => true | _ => false
  let mut acc : StatusAcc := {
    nominalDependent := Array.replicate n false
    hasNominal := Array.replicate n false
    crit := Array.replicate n false
    tight := Array.replicate n false
    tightBounds := Array.replicate n #[]
    why := Array.replicate 7 0
    openDisj := {}
    chainUniversals := {}
    negNomWatch := {}
    rsn := Array.replicate n 99 }
  -- Track nodes holding any positive nominal and tight at-most restrictions first.
  for v in [0:(if hasAnyMax || hasAnyNom then n else 0)] do
    for j in st.labelList.getD v #[] do
      match nodeAt j with
      | .atom (.nom _ true) => acc := acc.setHasNominal v
      | .max m s d =>
        let k := mergeCandidates c ix st v s d
        if k == m then acc := acc.addTight v s d
        if k > m then acc := acc.mark v 2
      | _ => pure ()
  for v in [0:n] do
    let lab := st.labels.getD v {}
    let outV := st.out.getD v #[]
    for j in st.labelList.getD v #[] do
      match nodeAt j with
      | .disj l r =>
        if !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
          acc := (acc.mark v 0).addOpenDisj j
      | .all ρ' g =>
        if affectedRoles.contains ρ' && !acc.crit.getD v false then
          acc := acc.addChainUniv ρ' g v
        if outV.any (fun edge => roleSub edge.role ρ' && !(st.labels.getD edge.target {}).contains g) then
          acc := acc.mark v 1
      | .max _ s d =>
        if affectedRoles.contains s then acc := acc.mark v 6
        let nd := complementOf d
        if (st.loops.getD v {}).contains s && !lab.contains d && !(nd.map lab.contains).getD false then
          acc := acc.mark v 3
        if outV.any (fun edge =>
            roleSub edge.role s &&
            let lw := st.labels.getD edge.target {}
            !lw.contains d && !(nd.map lw.contains).getD false) then
          acc := acc.mark v 3
      | .atom (.self r false) =>
        if (t.lookupRole r).any affectedRoles.contains then acc := acc.mark v 6
      | .atom (.self ..) => pure ()
      | .atom (.nom _ true) =>
        acc := acc.setNomDep v
        -- Co⩽ applies to every node in a nominal equivalence class (representative or not).
        for k in st.labelList.getD v #[] do
          let .max m r _ := nodeAt k | continue
          let outCount := outV.foldl
            (fun n e => if roleSub e.role r then n + e.count else n) 0
          let selfCanon := (st.labelList.getD v #[]).all fun jn =>
            match nodeAt jn with
            | .atom (.nom _ true) => st.nodeOf[jn]? == some v
            | _ => true
          let incoming := (st.inn.getD v #[]).any fun (ρ, u) =>
            roleSub (ix.inverse.getD ρ ρ) r &&
            !(selfCanon && acc.hasNominal.getD u false &&
              outV.any (fun e' => roleSub e'.role r && e'.target == u))
          let loop := (st.loops.getD v {}).toList.any (roleSub · r)
          if incoming || loop || decide (outCount > m) then
            acc := acc.mark v 51
        match st.nodeOf[j]? with
        | some r =>
          if r != v then
            -- Coo: another node holding the nominal must not know more than the individual.
            let lr := st.labels.getD r {}
            if !(st.labelList.getD v #[]).all lr.contains then acc := acc.mark v 52
        | none => acc := acc.mark v 53
      | .atom (.nom a false) =>
        acc := acc.setNomDep v
        match (t.lookup (.nom a true)).bind (st.nodeOf[·]?) with
        | some r =>
          if st.clashed.getD r false then acc := acc.mark v 53
          else if r != v then acc := acc.addNegNomWatch r v
        | none => acc := acc.mark v 53
      | .atom (.dataSome ..) | .atom (.dataAll ..) | .atom (.dataValue ..)
      | .atom (.dataMin ..) | .atom (.dataMax ..) => pure ()
      | .atom _ => acc := acc.mark v 54
      | _ => pure ()
    -- Upward: an inv(s)-successor with a tight `≤m s.D` that may count or merge `v`.
    if hasAnyNom || hasAnyMax then
      for edge in outV do
        let (ρ, w) := (edge.role, edge.target)
        -- Condition 5: at-least-2 edge targeting a nominal cannot be satisfied by one element.
        if decide (edge.count > 1) && acc.hasNominal.getD w false then
          acc := acc.mark v 51
        if !acc.hasNominal.getD w false then
          for (s, d) in acc.tightBounds.getD w #[] do
            if roleSub ρ (ix.inverse.getD s s) then
              let nd := complementOf d
              if lab.contains d || !(nd.map lab.contains).getD false then acc := acc.mark v 4
  -- Role characteristics (reason 57, counted as 5). In the unravelled model distinct edges
  -- reach distinct elements, except at individuals and when an at-most restriction merges
  -- successors; a reflexive loop makes a node its own neighbour under at-most bounds.
  let selfRoles : List Sabrina.ALC.OrientedRole := t.concepts.toList.filterMap fun
    | .self r _ => some r | _ => none
  let charRoles : Array Nat := ((p.chars.irreflexive ++ p.chars.asymmetric).map (·, false) ++
    p.chars.disjoint.flatMap (fun (r, s) => [r, s]) ++ selfRoles).toArray.filterMap (t.lookupRole ·)
  let charInv := charRoles.map fun r => ix.inverse.getD r r
  let asymIds := p.chars.asymmetric.filterMap fun r => t.lookupRole (r, false)
  let disjIds := p.chars.disjoint.filterMap fun (r, s) => do
    return (← t.lookupRole r, ← t.lookupRole s)
  -- Non-simple role characteristics (only possible outside OWL 2 DL simple-role constraints).
  let nonSimpleChar :=
    (((p.chars.irreflexive ++ p.chars.asymmetric).map (·, false) ++
      p.chars.disjoint.flatMap (fun (r, s) => [r, s])).toArray.filterMap (t.lookupRole ·)).any
      affectedRoles.contains ||
    selfCharAffected c affectedRoles.contains
  let needCharLoop := nonSimpleChar || hasAnyMax
  for v in [0:(if needCharLoop then n else 0)] do
    let edges := st.out.getD v #[]
    if nonSimpleChar && (!edges.isEmpty || !(st.inn.getD v #[]).isEmpty || !(st.loops.getD v {}).isEmpty) then
      acc := acc.mark v 6
    if hasAnyMax then
      let loops := st.loops.getD v {}
      if !disjIds.isEmpty || !asymIds.isEmpty || !loops.isEmpty then
        let maxes := (st.labelList.getD v #[]).filterMap fun k => match nodeAt k with
          | .max _ r _ => some r | _ => none
        let below := fun (e : WitnessEdge) (r : Nat) => (ix.superRoles.getD e.role #[]).contains r
        if !maxes.isEmpty && (disjIds.any (fun (a, b) =>
            (edges.any (below · a) && edges.any (below · b)) ||
            (edges.any (below · (ix.inverse.getD a a)) && edges.any (below · (ix.inverse.getD b b)))) ||
            asymIds.any (fun r => edges.any (below · r) && edges.any (below · (ix.inverse.getD r r)))) then
          acc := acc.mark v 57
        if maxes.any (fun r => loops.toList.any fun l => (ix.superRoles.getD l #[]).contains r) then
          acc := acc.mark v 57
  -- Data: ranges outside the decided fragment, or antecedents a lower bound leaves open.
  let hasData := t.concepts.any isDataConcept
  let dataAnte := if hasData then dataAntecedents c ix else #[]
  let dataSupersTbl := if hasData then buildDataSupersMap p else {}
  let dataAntePropTbl := if hasData then buildDataAnteByProp t dataAnte else {}
  for v in [0:(if hasData then n else 0)] do
    let ds := nodeData t st v
    if ds.isEmpty then continue
    let csp := SROIQD.Termination.mkSubjectsDataCSP p [(0, ds)] []
    if !csp.isSROIQD then acc := acc.mark v 55
    let lab := st.labels.getD v {}
    let mut marked56 := false
    for d in ds do
      if marked56 then break
      let some low := dataLower d | continue
      let supers := dataSupersTbl[low.1]?.getD [low.1]
      for dp in supers do
        if marked56 then break
        for k in dataAntePropTbl[dp]?.getD #[] do
          if lab.contains k then continue
          let some con := t.concepts[k]? | continue
          if (dataImpliesWith supers low con).isNone then
            acc := acc.mark v 56
            marked56 := true
            break
  let mark := fun (crit : Array Bool) (why rsn : Array Nat) (v k : Nat) =>
    if crit.getD v false then (crit, why, rsn)
    else (crit.set! v true, why.modify (if k ≥ 50 then 5 else k) (· + 1), rsn.set! v k)
  let mut nominalDependent := acc.nominalDependent
  let hasNominal := acc.hasNominal
  let mut crit := acc.crit
  let tight := acc.tight
  let mut why := acc.why
  let openDisj := acc.openDisj
  let chainUniversals := acc.chainUniversals
  let negNomWatch := acc.negNomWatch
  let mut rsn := acc.rsn
  -- Unabsorbed existential antecedents & nonlocal universal obligations through role chains.
  let anteRoots := c.tbox.toList.map Prod.fst
  let anteExists := collectAntecedentExistentials t (anteRoots.length + 2 * t.nodes.size + 1) anteRoots {} #[]
  let (crit', why', rsn') := Id.run do
    let mut crit := crit
    let mut why := why
    let mut rsn := rsn
    let alive (cr : Array Bool) (u : Nat) : Bool :=
      !st.clashed.getD u false && !cr.getD u false
    let buildCanon (cr : Array Bool) : Array Nat × Array (Array Nat) := Id.run do
      let mut cArr : Array Nat := Array.range n
      let mut members : Array (Array Nat) := Array.replicate n #[]
      for v in [0:n] do
        if !alive cr v then continue
        if hasNominal.getD v false then
          let mut best : Option Nat := none
          for j in st.labelList.getD v #[] do
            if let .atom (.nom _ true) := nodeAt j then
              if let some r := st.nodeOf[j]? then
                if alive cr r then
                  best := some (match best with | none => r | some cur => min cur r)
          let r := best.getD v
          cArr := cArr.set! v r
          members := members.modify r (·.push v)
        else
          members := members.modify v (·.push v)
      return (cArr, members)
    match paths.auto? with
    | some auto =>
      let revStepMap := buildAutoRevStepMap auto
      -- 1. Antecedent existentials: incoming-edge check for non-affected roles, per-role DFA check for affected roles.
      if !anteExists.isEmpty then
        let mut nonAffByRole : Std.HashMap Nat (Array (Nat × Nat)) := {}
        let mut chainAntesByRole : Std.HashMap Nat (Array Nat) := {}
        let mut chainAntesByRF : Std.HashMap (Nat × Nat) (Array Nat) := {}
        let mut affectedAnteRoles : Std.HashSet Nat := {}
        for (k, r) in anteExists do
          if affectedRoles.contains r then
            match nodeAt k with
            | .some _ f | .min 1 _ f =>
              affectedAnteRoles := affectedAnteRoles.insert r
              chainAntesByRole := chainAntesByRole.alter r (fun o => some ((o.getD #[]).push k))
              chainAntesByRF := chainAntesByRF.alter (r, f) (fun o => some ((o.getD #[]).push k))
            | _ => pure ()
          else
            match nodeAt k with
            | .some _ f | .min 1 _ f =>
              nonAffByRole := nonAffByRole.alter r (fun o => some ((o.getD #[]).push (k, f)))
            | _ => pure ()
        if !nonAffByRole.isEmpty then
          for v in [0:n] do
            if !alive crit v then continue
            let lab := st.labels.getD v {}
            for (ρ, u) in st.inn.getD v #[] do
              let invρ := ix.inverse.getD ρ ρ
              let uLab := st.labels.getD u {}
              for r in ix.superRoles.getD invρ #[] do
                for (k, f) in nonAffByRole.getD r #[] do
                  if !lab.contains k && uLab.contains f then (crit, why, rsn) := mark crit why rsn v 6
        if !affectedAnteRoles.isEmpty then
          let (canonArr, nomMembers) := buildCanon crit
          let canonOf (u : Nat) : Nat := canonArr.getD u u
          -- Collect reachable automaton states and accepting-state filler maps for affected antecedent roles.
          let mut initToRoles : Std.HashMap Nat (Array Nat) := {}
          let mut accStatesForFiller : Std.HashMap Nat (Array Nat) := {}
          for r in affectedAnteRoles do
            if r < t.roles.size then
              let q0 := auto.init.getD r 0
              initToRoles := initToRoles.alter q0 (fun o => some ((o.getD #[]).push r))
              let reach := autoReachableStates auto q0
              let acc := reach.filter fun q => auto.nullable.getD q false
              for k in chainAntesByRole.getD r #[] do
                match nodeAt k with
                | .some _ f | .min 1 _ f =>
                  for q in acc do
                    accStatesForFiller := accStatesForFiller.alter f fun o =>
                      let arr := o.getD #[]
                      some (if arr.contains q then arr else arr.push q)
                | _ => pure ()
          -- Backward BFS for `witnessedAt[cu * qStride + q]` over nominal-collapsed graph steps.
          let qStride := max 1 auto.numStates
          let packUQ (u q : Nat) : Nat := u * qStride + q
          let mut witnessedAt : Std.HashMap Nat (Std.HashSet Nat) := {}
          let mut witU : Array Nat := #[]
          let mut witQ : Array Nat := #[]
          let mut witF : Array Nat := #[]
          for u in [0:n] do
            if !alive crit u then continue
            let cu := canonOf u
            for f in st.labelList.getD u #[] do
              for q in accStatesForFiller.getD f #[] do
                let key := packUQ cu q
                if !(witnessedAt.getD key {}).contains f then
                  witnessedAt := witnessedAt.alter key fun old => some ((old.getD {}).insert f)
                  witU := witU.push cu; witQ := witQ.push q; witF := witF.push f
          let mut wh := 0
          while wh < witU.size do
            let u' := witU[wh]!
            let q' := witQ[wh]!
            let f := witF[wh]!
            wh := wh + 1
            let rmap := revStepMap.getD q' {}
            if rmap.isEmpty then continue
            for w in nomMembers.getD u' #[] do
              for (a, u) in st.inn.getD w #[] do
                if alive crit u then
                  let cu := canonOf u
                  for q in rmap.getD a #[] do
                    let key := packUQ cu q
                    if !(witnessedAt.getD key {}).contains f then
                      witnessedAt := witnessedAt.alter key fun old => some ((old.getD {}).insert f)
                      witU := witU.push cu; witQ := witQ.push q; witF := witF.push f
            for e in st.out.getD u' #[] do
              if alive crit e.target then
                let cu := canonOf e.target
                let a := ix.inverse.getD e.role e.role
                for q in rmap.getD a #[] do
                  let key := packUQ cu q
                  if !(witnessedAt.getD key {}).contains f then
                    witnessedAt := witnessedAt.alter key fun old => some ((old.getD {}).insert f)
                    witU := witU.push cu; witQ := witQ.push q; witF := witF.push f
            for a in st.loops.getD u' {} do
              for q in rmap.getD a #[] do
                let key := packUQ u' q
                if !(witnessedAt.getD key {}).contains f then
                  witnessedAt := witnessedAt.alter key fun old => some ((old.getD {}).insert f)
                  witU := witU.push u'; witQ := witQ.push q; witF := witF.push f
          -- Mark nodes whose missing antecedent existential could be witnessed along `auto`.
          for (key, fs) in witnessedAt do
            let cu := key / qStride
            let q := key % qStride
            for v in nomMembers.getD cu #[] do
              if alive crit v then
                let lab := st.labels.getD v {}
                for r in initToRoles.getD q #[] do
                  for f in fs do
                    for k in chainAntesByRF.getD (r, f) #[] do
                      if !lab.contains k then (crit, why, rsn) := mark crit why rsn v 6
      -- 2. Nonlocal universal obligations: per-`(ρ', g)` backward safe-set BFS over `auto`
      --    using exact nominal-collapsed graph steps.
      if !chainUniversals.isEmpty then
        let (canonArr, nomMembers) := buildCanon crit
        let canonOf (u : Nat) : Nat := canonArr.getD u u
        let mut targetNodesOfRole : Array (Array Nat) := Array.replicate t.roles.size #[]
        for u' in [0:n] do
          if !alive crit u' || canonOf u' != u' then continue
          let mut seenR : Std.HashSet Nat := {}
          for w in nomMembers.getD u' #[] do
            for (a, u) in st.inn.getD w #[] do
              if alive crit u && a < t.roles.size && !seenR.contains a then
                seenR := seenR.insert a
                targetNodesOfRole := targetNodesOfRole.modify a (·.push u')
          for e in st.out.getD u' #[] do
            if alive crit e.target then
              let a := ix.inverse.getD e.role e.role
              if a < t.roles.size && !seenR.contains a then
                seenR := seenR.insert a
                targetNodesOfRole := targetNodesOfRole.modify a (·.push u')
          for a in st.loops.getD u' {} do
            if a < t.roles.size && !seenR.contains a then
              seenR := seenR.insert a
              targetNodesOfRole := targetNodesOfRole.modify a (·.push u')
        -- Inverse of `targetNodesOfRole`, and forward graph steps `x --a--> u'` (the reverse of the
        -- backward steps below), with the node whose aliveness guards the step (`n` = none).
        let mut inRoles : Array (Array Nat) := Array.replicate n #[]
        for a in [0:t.roles.size] do
          for u in targetNodesOfRole.getD a #[] do
            inRoles := inRoles.modify u (·.push a)
        let mut succ : Array (Array (Nat × Nat × Nat)) := Array.replicate n #[]
        for u' in [0:n] do
          if canonOf u' != u' then continue
          for w in nomMembers.getD u' #[] do
            for (a, u) in st.inn.getD w #[] do
              succ := succ.modify (canonOf u) (·.push (a, u', u))
          for e in st.out.getD u' #[] do
            succ := succ.modify (canonOf e.target) (·.push (ix.inverse.getD e.role e.role, u', e.target))
          for a in st.loops.getD u' {} do
            succ := succ.modify u' (·.push (a, u', n))
        let mut fwdStep : Array (Std.HashMap Nat (Array Nat)) := Array.replicate auto.numStates {}
        for q in [0:auto.numStates] do
          for (a, q') in auto.stepList.getD q #[] do
            if q' < auto.numStates then
              fwdStep := fwdStep.modify q fun m => m.alter a fun o => some ((o.getD #[]).push q')
        -- Per `(ρ', g)`: a root `v` is marked iff `(canon v, q0)` reaches a bad seed. Only states
        -- forward-reachable from the roots matter, so explore those, then propagate badness back
        -- within them (same seeds and steps as a whole-graph backward search).
        let qStride := max 1 auto.numStates
        let packUQ (u q : Nat) : Nat := u * qStride + q
        for ((ρ', g), roots) in chainUniversals do
          if ρ' ≥ t.roles.size then continue
          let q0 := auto.init.getD ρ' 0
          let reachSet : Std.HashSet Nat := (autoReachableStates auto q0).foldl (·.insert ·) {}
          let mut idx : Std.HashMap Nat Nat := {}
          let mut stU : Array Nat := #[]
          let mut stQ : Array Nat := #[]
          let mut preds : Array (Array Nat) := #[]
          -- Forward exploration pays off only for sparse roots; dense ones go straight to the
          -- whole-graph backward search (`cap = 0`).
          let cap := if roots.size * 8 < n then n / 4 else 0
          for v in roots do
            if cap > 0 && alive crit v then
              let cv := canonOf v
              let k0 := packUQ cv q0
              if !idx.contains k0 then
                idx := idx.insert k0 stU.size
                stU := stU.push cv; stQ := stQ.push q0
                preds := preds.push #[]
          let mut fh := 0
          while fh < stU.size && stU.size ≤ cap do
            let x := stU[fh]!
            let q := stQ[fh]!
            let i := fh
            fh := fh + 1
            let steps := fwdStep.getD q {}
            if steps.isEmpty then continue
            for (a, u', guard) in succ.getD x #[] do
              if guard == n || alive crit guard then
                for q' in steps.getD a #[] do
                  let k' := packUQ u' q'
                  match idx[k']? with
                  | some j => preds := preds.modify j (·.push i)
                  | none =>
                    idx := idx.insert k' stU.size
                    stU := stU.push u'; stQ := stQ.push q'
                    preds := preds.push #[i]
          if cap == 0 || stU.size > cap then
            -- Forward cone too large: whole-graph backward search instead.
            let reach := autoReachableStates auto q0
            let mut bad : Std.HashSet Nat := {}
            let mut bqU : Array Nat := #[]
            let mut bqQ : Array Nat := #[]
            if auto.nullable.getD q0 false then
              for v in roots do
                let cv := canonOf v
                let k0 := packUQ cv q0
                if alive crit v && !(st.labels.getD cv {}).contains g && !bad.contains k0 then
                  bad := bad.insert k0
                  bqU := bqU.push cv; bqQ := bqQ.push q0
            for q in reach do
              if auto.nullable.getD q false then
                for (a, _) in revStepMap.getD q {} do
                  for u in targetNodesOfRole.getD a #[] do
                    let ku := packUQ u q
                    if alive crit u && !(st.labels.getD u {}).contains g && !bad.contains ku then
                      bad := bad.insert ku
                      bqU := bqU.push u; bqQ := bqQ.push q
            let mut bh := 0
            while bh < bqU.size do
              let u' := bqU[bh]!
              let q' := bqQ[bh]!
              bh := bh + 1
              let rmap := revStepMap.getD q' {}
              if rmap.isEmpty then continue
              for w in nomMembers.getD u' #[] do
                for (a, u) in st.inn.getD w #[] do
                  if alive crit u then
                    let cu := canonOf u
                    for q in rmap.getD a #[] do
                      let ku := packUQ cu q
                      if !bad.contains ku then
                        bad := bad.insert ku
                        bqU := bqU.push cu; bqQ := bqQ.push q
              for e in st.out.getD u' #[] do
                if alive crit e.target then
                  let cu := canonOf e.target
                  let a := ix.inverse.getD e.role e.role
                  for q in rmap.getD a #[] do
                    let ku := packUQ cu q
                    if !bad.contains ku then
                      bad := bad.insert ku
                      bqU := bqU.push cu; bqQ := bqQ.push q
              for a in st.loops.getD u' {} do
                for q in rmap.getD a #[] do
                  let ku := packUQ u' q
                  if !bad.contains ku then
                    bad := bad.insert ku
                    bqU := bqU.push u'; bqQ := bqQ.push q
            for v in roots do
              if alive crit v && bad.contains (packUQ (canonOf v) q0) then
                (crit, why, rsn) := mark crit why rsn v 6
          else
            let mut badA : Array Bool := Array.replicate stU.size false
            let mut bq : Array Nat := #[]
            for j in [0:stU.size] do
              let u := stU[j]!
              let q := stQ[j]!
              if auto.nullable.getD q false && reachSet.contains q && alive crit u &&
                  !(st.labels.getD u {}).contains g then
                let rq := revStepMap.getD q {}
                if (inRoles.getD u #[]).any (fun a => rq.contains a) then
                  badA := badA.set! j true
                  bq := bq.push j
            if auto.nullable.getD q0 false then
              for v in roots do
                let cv := canonOf v
                if alive crit v && !(st.labels.getD cv {}).contains g then
                  if let some j := idx[packUQ cv q0]? then
                    if !badA.getD j true then
                      badA := badA.set! j true
                      bq := bq.push j
            let mut bh := 0
            while bh < bq.size do
              let j := bq[bh]!
              bh := bh + 1
              for i in preds.getD j #[] do
                if !badA.getD i true then
                  badA := badA.set! i true
                  bq := bq.push i
            for v in roots do
              if alive crit v then
                if let some j := idx[packUQ (canonOf v) q0]? then
                  if badA.getD j false then (crit, why, rsn) := mark crit why rsn v 6
    | none =>
      -- Conservative fallback when `RoleAuto` is unavailable (non-regular role hierarchy or empty chains).
      if !anteExists.isEmpty then
        let mut anteByRole : Std.HashMap Nat (Array Nat) := {}
        let mut chainAntes : Array Nat := #[]
        for (k, r) in anteExists do
          anteByRole := anteByRole.alter r (fun o => some ((o.getD #[]).push k))
          if affectedRoles.contains r then chainAntes := chainAntes.push k
        for v in [0:n] do
          let lab := st.labels.getD v {}
          let inc := st.inn.getD v #[]
          if !inc.isEmpty then
            for (ρ, _) in inc do
              let invρ := ix.inverse.getD ρ ρ
              for r in ix.superRoles.getD invρ #[] do
                for k in anteByRole.getD r #[] do
                  if !lab.contains k then (crit, why, rsn) := mark crit why rsn v 6
          if !chainAntes.isEmpty && (!inc.isEmpty || !(st.out.getD v #[]).isEmpty || !(st.loops.getD v {}).isEmpty) then
            for k in chainAntes do
              if !lab.contains k then (crit, why, rsn) := mark crit why rsn v 6
      let composedChain := p.chains.any fun ch =>
        match t.lookupRole (ch.head, false), ch.body.mapM (t.lookupRole ·) with
        | some h, some w =>
          if w == [h, h] then
            p.chains.any fun ch' =>
              ch' != ch && match t.lookupRole (ch'.head, false) with
              | some h' =>
                (ix.superRoles.getD h' #[]).contains h ||
                (ix.superRoles.getD (ix.inverse.getD h' h') #[]).contains h
              | none => true
          else w.any affectedRoles.contains
        | _, _ => true
      for ((r, _), roots) in chainUniversals do
        if composedChain then
          for v in roots do
            if !(st.out.getD v #[]).isEmpty || !(st.inn.getD v #[]).isEmpty || !(st.loops.getD v {}).isEmpty then
              (crit, why, rsn) := mark crit why rsn v 6
        else
          for v in paths.nonlocalRoots ix st hasNominal r roots do
            (crit, why, rsn) := mark crit why rsn v 6
    -- 3. Unsupported TBox antecedents (`≤m`, `≥2`, `∀`, negations): any node whose positive
    --    conjuncts do not refute `lhs` (nor dual-refute it) and that lacks `rhs` is critical.
    --    Key by any supported positive sub-conjunct of `lhs` so each node checks only axioms
    --    whose key is actually present in its label set.
    let unsupTBox := c.tbox.filter fun e => isUnsupportedAntecedent t (t.nodes.size + 1) e.1
    if !unsupTBox.isEmpty then
      let unsupArr : Array Bool :=
        (Array.range t.concepts.size).map fun k => isUnsupportedAntecedent t (k + 1) k
      let dualArr : Array (Option Nat) := t.concepts.map fun con => t.lookup con.dual
      let mut unsupByKey : Array (Array (Nat × Nat)) := Array.replicate t.concepts.size #[]
      let mut unsupKeyless : Array (Nat × Nat) := #[]
      for (lhs, rhs) in unsupTBox do
        match unsupConjKey t unsupArr (t.nodes.size + 1) lhs with
        | some key => unsupByKey := unsupByKey.modify key (·.push (lhs, rhs))
        | none => unsupKeyless := unsupKeyless.push (lhs, rhs)
      for v in [0:n] do
        if !crit.getD v false && !st.clashed.getD v false then
          let lab := st.labels.getD v {}
          let badKeyless := unsupKeyless.any fun (lhs, rhs) =>
            !lab.contains rhs && !conjRefutedAtFast t unsupArr dualArr lab (t.nodes.size + 1) lhs
          let badKeyed := if badKeyless then true else
            (st.labelList.getD v #[]).any fun k =>
              (unsupByKey.getD k #[]).any fun (lhs, rhs) =>
                !lab.contains rhs && !conjRefutedAtFast t unsupArr dualArr lab (t.nodes.size + 1) lhs
          if badKeyed then
            (crit, why, rsn) := mark crit why rsn v 58
    -- 4. Tightened nominal-edge role-characteristic conflicts (reason 57).
    if !charRoles.isEmpty && hasAnyNom then
      let (canonArr, _) := buildCanon crit
      let canonOf (u : Nat) : Nat := canonArr.getD u u
      let hasCharPair := !asymIds.isEmpty || !disjIds.isEmpty
      let mut nomEdgesByPair : Std.HashMap (Nat × Nat) (Array Nat) := {}
      if hasCharPair then
        for v in [0:n] do
          if !alive crit v || !hasNominal.getD v false then continue
          let cv := canonOf v
          for e in st.out.getD v #[] do
            if alive crit e.target && hasNominal.getD e.target false then
              let cw := canonOf e.target
              nomEdgesByPair := nomEdgesByPair.alter (cv, cw) fun old =>
                some ((old.getD #[]).push e.role)
      for v in [0:n] do
        if !alive crit v then continue
        let edges := st.out.getD v #[]
        let vHasNom := hasNominal.getD v false
        let cv := canonOf v
        let mut bad := false
        for e in edges do
          if bad then break
          if !hasNominal.getD e.target false then continue
          let sup := ix.superRoles.getD e.role #[]
          let ce := canonOf e.target
          if vHasNom && cv == ce then
            if charRoles.any sup.contains || charInv.any sup.contains then
              bad := true
          if !bad && hasCharPair then
            for e₂ in edges do
              if bad then break
              if !hasNominal.getD e₂.target false || canonOf e₂.target != ce then continue
              let s2 := ix.superRoles.getD e₂.role #[]
              if asymIds.any (fun ρ => sup.contains ρ && s2.contains (ix.inverse.getD ρ ρ)) ||
                 disjIds.any (fun (a, b) =>
                   (sup.contains a && s2.contains b) ||
                   (sup.contains (ix.inverse.getD a a) && s2.contains (ix.inverse.getD b b))) then
                bad := true
            if !bad then
              for (rIn, u) in st.inn.getD v #[] do
                if bad then break
                if !alive crit u || !hasNominal.getD u false || canonOf u != ce then continue
                let sIn := ix.superRoles.getD rIn #[]
                if asymIds.any (fun ρ =>
                     (sIn.contains ρ && sup.contains ρ) ||
                     (sIn.contains (ix.inverse.getD ρ ρ) && sup.contains (ix.inverse.getD ρ ρ))) ||
                   disjIds.any (fun (a, b) =>
                     (sIn.contains a && sup.contains (ix.inverse.getD b b)) ||
                     (sIn.contains (ix.inverse.getD a a) && sup.contains b) ||
                     (sIn.contains b && sup.contains (ix.inverse.getD a a)) ||
                     (sIn.contains (ix.inverse.getD b b) && sup.contains a)) then
                  bad := true
            if !bad && vHasNom then
              for r₂ in nomEdgesByPair.getD (ce, cv) #[] do
                if bad then break
                let s2 := ix.superRoles.getD r₂ #[]
                if asymIds.any (fun ρ =>
                     (sup.contains ρ && s2.contains ρ) ||
                     (sup.contains (ix.inverse.getD ρ ρ) && s2.contains (ix.inverse.getD ρ ρ))) ||
                   disjIds.any (fun (a, b) =>
                     (sup.contains a && s2.contains (ix.inverse.getD b b)) ||
                     (sup.contains (ix.inverse.getD a a) && s2.contains b)) then
                  bad := true
        if bad then
          (crit, why, rsn) := mark crit why rsn v 57
    return (crit, why, rsn)
  crit := crit'
  why := why'
  rsn := rsn'
  -- Criticality spreads to predecessors and nominal watchers (including negative nominal dependencies).
  let allNomWatch : Array (Array Nat) :=
    if negNomWatch.isEmpty then st.nominalWatch
    else negNomWatch.fold (init := st.nominalWatch) fun acc r vs =>
      acc.modify r (· ++ vs)
  let critInit := (List.range n).filter fun v => crit.getD v false
  crit := spreadFlag st.inn allNomWatch true (n + 1) critInit crit
  let depInit := (List.range n).filter (nominalDependent.getD · false)
  nominalDependent := spreadFlag st.inn #[] false (n + 1) depInit nominalDependent
  return {
    state := st, critical := crit, tight, nominalDependent, reasons := why
    openDisjunctions := openDisj, directReason := rsn }

def status (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) : Result :=
  statusWithPaths c ix (PathConsequences.build c ix) st

/-- Saturate the original named-class signature. Absent positive ids remain visible
    in the report without introducing new axioms into the normalized problem. -/
def run (c : CoreTBox p) (classes : List IRI) : Array (IRI × Option Nat) × Result :=
  let ix := c.index
  let named := classes.toArray.map fun a => (a, c.table.lookup (.lit a true))
  let paths := PathConsequences.build c ix
  let st := saturateWithPaths c ix paths (Relevance.build c ix) (named.filterMap (·.2))
  (named, statusWithPaths c ix paths st)

/-- Saturate the named classes together with the individuals, returning the derivation log
    for `SatCheck.checkSatLog`. Accepts a prebuilt `auto?` so callers can pass a certified
    `RoleAuto` without building it twice. -/
def runWithABoxLogged (c : CoreTBox p) (classes : List IRI) (abox : ABoxSeeds)
    (auto? : Option RoleAuto := none) :
    Array (IRI × Option Nat) × Result × ABoxStatus × Array SatStep := Id.run do
  let t := c.table
  let ix := c.index
  let named := classes.toArray.map fun a => (a, t.lookup (.lit a true))
  let paths := PathConsequences.buildWithAuto c ix auto?
  let nomIds := abox.individuals.map fun a => t.lookup (.nom a true)
  let mut missing := nomIds.any Option.isNone
  let mut extra : Array (Nat × Nat) := #[]
  for (a, cpt) in abox.labels do
    match t.lookup (.nom a true), t.lookup cpt with
    | some n, some l => extra := extra.push (n, l)
    | _, _ => missing := true
  let seeds := named.filterMap (·.2) ++ nomIds.filterMap id
  let (st, log) := saturateWithPathsLogged c ix paths (Relevance.build c ix) seeds extra
  let res := statusWithPaths c ix paths st
  let nodeOfInd := fun (a : Sabrina.OWL2.Individual) =>
    (t.lookup (.nom a true)).bind fun i => st.nodeOf[i]?
  let holdsNom := fun (v : Nat) (b : Sabrina.OWL2.Individual) =>
    match t.lookup (.nom b true) with
    | some j => (st.labels.getD v {}).contains j
    | none => false
  let mut inconsistent := false
  let mut incomplete := missing || !st.saturated
  let mut critReasons : Std.HashMap Nat Nat := {}
  for a in abox.individuals do
    match nodeOfInd a with
    | some v =>
      if st.clashed.getD v false then inconsistent := true
      if res.critical.getD v false then
        incomplete := true
        critReasons := critReasons.alter (res.directReason.getD v 99) (fun o => some (o.getD 0 + 1))
    | none => incomplete := true
  for (a, b) in p.diffInds do
    if (nodeOfInd a).any (holdsNom · b) then inconsistent := true
  if !p.negObjAssertions.isEmpty then
    let nomReps : Array Nat := st.nodeOf.fold (init := #[]) fun acc j u =>
      match t.nodes.getD j .top with
      | .atom (.nom _ true) => acc.push u
      | _ => acc
    for (r, a, b) in p.negObjAssertions do
      match nodeOfInd a, nodeOfInd b, t.lookupRole (r, false) with
      | some _, some _, some ρ =>
        let invρ := ix.inverse.getD ρ ρ
        for u in nomReps do
          if holdsNom u a then
            if (st.loops.getD u {}).contains ρ && holdsNom u b then
              inconsistent := true
            for edge in st.out.getD u #[] do
              if (ix.superRoles.getD edge.role #[]).contains ρ && holdsNom edge.target b then
                inconsistent := true
          if holdsNom u b then
            for edge in st.out.getD u #[] do
              if (ix.superRoles.getD edge.role #[]).contains invρ && holdsNom edge.target a then
                inconsistent := true
      | _, _, _ => incomplete := true
  -- Role chains can derive `r(a,b)` without an edge; keep such negative assertions open.
  if !p.chains.isEmpty && !p.negObjAssertions.isEmpty then incomplete := true
  return (named, res, { incomplete, inconsistent, criticalReasons := critReasons.toList }, log)

/-- Saturate the named classes together with the individuals (JAIR 2015, §3: individuals are
    nominal nodes in the same graph). -/
def runWithABox (c : CoreTBox p) (classes : List IRI) (abox : ABoxSeeds) :
    Array (IRI × Option Nat) × Result × ABoxStatus :=
  let auto? := if p.chains.isEmpty then none else buildCertifiedRoleAuto c c.index
  let (named, res, aboxSt, _) := runWithABoxLogged c classes abox auto?
  (named, res, aboxSt)

end Sabrina.OWL2.SatGraph
