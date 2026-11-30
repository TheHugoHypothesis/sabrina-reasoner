import Sabrina.OWL2.Preprocess.Interned
import Sabrina.OWL2.Tableau.SROIQD.Termination.DataCSP

/-!
# Global saturation graph (architecture v2, V2)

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
these flags under the implemented rules. V3 establishes the link to verified answers.
-/

namespace Sabrina.OWL2.SatGraph

open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned

structure WitnessEdge where
  role : Nat
  filler : Nat
  target : Nat
  count : Nat
  /-- Stable local identity of the equality group forced by functionality. -/
  group : Nat
  deriving Inhabited, BEq

structure State where
  /-- Representative node of each concept id. -/
  nodeOf : Std.HashMap Nat Nat := {}
  /-- The original filler of each representative or scoped witness. -/
  rep : Array Nat := #[]
  /-- A scoped node is shared only for identical filler and sorted universal requirements. -/
  scopedNodes : Std.HashMap (Nat × Array Nat) Nat := {}
  /-- Forward universal restrictions by source node, as pairs of role and filler IDs. -/
  universals : Array (Array (Nat × Nat)) := #[]
  functional : Array (Array (Nat × Nat)) := #[]
  loops : Array (Std.HashSet Nat) := #[]
  /-- Nodes whose nominal label depends on the nominal's global representative. -/
  nominalWatch : Std.HashMap Nat (Array Nat) := {}
  pathFacts : Std.HashMap Nat (Std.HashSet (Nat × Nat)) := {}
  pathQueue : Array (Nat × Nat × Nat) := #[]
  labels : Array (Std.HashSet Nat) := #[]
  labelList : Array (Array Nat) := #[]
  /-- Outgoing existential obligations and incoming `(role, source)` edges. -/
  out : Array (Array WitnessEdge) := #[]
  inn : Array (Array (Nat × Nat)) := #[]
  clashed : Array Bool := #[]
  queue : Array (Nat × Nat) := #[]
  /-- For a disjunct's representative node, the `(node, disjunction id)` pairs to revisit
      when its label grows. -/
  disjWatch : Std.HashMap Nat (Array (Nat × Nat)) := {}

structure Result where
  state : State
  critical : Array Bool
  /-- Nodes with tight at-most restrictions. -/
  tight : Array Bool
  nominalDependent : Array Bool
  /-- Nodes marked critical directly (before spreading), by reason: unresolved disjunction,
      unmet universal, exceeded at-most, undecided at-most successor, tight at-most at a
      predecessor, nominal/data labels, nonlocal role obligations. -/
  reasons : Array Nat := #[]
  /-- Concept ids of unresolved disjunctions that made a node critical, with counts. -/
  openDisjunctions : Std.HashMap Nat Nat := {}
  /-- Each node's direct criticality reason (an index into `reasons`), or 99 when it is
      not directly critical (critical only through a successor, or not critical). -/
  directReason : Array Nat := #[]

variable {p : Problem}

/-- Flatten nested unions for local unit propagation. The table size bounds descent
    because interned children precede their parent. -/
private def disjunctIds (t : Table) : Nat → Nat → Array Nat
  | 0, i => #[i]
  | fuel + 1, i =>
    match t.nodes[i]? with
    | some (.disj l r) => disjunctIds t fuel l ++ disjunctIds t fuel r
    | _ => #[i]

private structure DisjunctionIndex where
  complement : Array (Option Nat)
  alternatives : Array (Array Nat)
  /-- For each label, the clauses in which it refutes an alternative. -/
  refutes : Array (Array Nat)

private def DisjunctionIndex.build (t : Table) : DisjunctionIndex := Id.run do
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
private def propagateUnit (ix : DisjunctionIndex) (lab : Std.HashSet Nat) (d : Nat) :
    Option (Option Nat) := Id.run do
  let mut remaining := none
  for a in ix.alternatives.getD d #[] do
    if lab.contains a then return none
    if (ix.complement.getD a none).any lab.contains then continue
    if remaining.isSome then return none
    remaining := some a
  return some remaining

private def resolveUnits (ix : DisjunctionIndex) (lab : Std.HashSet Nat)
    (node : Nat) (clauses : Array Nat) (st : State) : State := Id.run do
  let mut st := st
  for d in clauses do
    if lab.contains d then
      match propagateUnit ix lab d with
      | some (some a) => st := { st with queue := st.queue.push (node, a) }
      | some none => st := { st with clashed := st.clashed.set! node true }
      | none => pure ()
  return st

/-- Existential labels keyed by the role and filler that witness them. Distinctness
    is unnecessary for an existential or an at-least-one restriction. -/
private def witnessedRestrictions (t : Table) : Std.HashMap (Nat × Nat) (Array Nat) := Id.run do
  let mut index := {}
  for i in [0:t.nodes.size] do
    match t.nodes.getD i .top with
    | .some r f | .min 1 r f =>
      index := index.alter (r, f) (fun ids => some ((ids.getD #[]).push i))
    | _ => pure ()
  return index

/-- Boolean labels used inside TBox premises. Introduce only those that can
    trigger an inclusion, including Boolean subexpressions of a premise. -/
private def booleanAntecedents (c : CoreTBox p) : Array (Array (Option Nat × Nat)) := Id.run do
  let t := c.table
  let mut triggers : Array (Array (Option Nat × Nat)) := Array.replicate t.nodes.size #[]
  let mut pending := c.tbox.toList.map Prod.fst
  let mut seen : Std.HashSet Nat := {}
  while !pending.isEmpty do
    let i := pending.head!
    pending := pending.tail!
    if seen.contains i then continue
    seen := seen.insert i
    match t.nodes.getD i .top with
    | .conj l r =>
      -- Conjunctions are triggered through `Relevance` (binary, smaller-side walk).
      pending := l :: r :: pending
    | .disj l r =>
      triggers := (triggers.modify l (·.push (none, i))).modify r (·.push (none, i))
      pending := l :: r :: pending
    | _ => pure ()
  return triggers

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

private def State.ensureWitness (st : State) (f : Nat) (scope : Array Nat)
    (initial : Array Nat) : Nat × State := Id.run do
  let existing := if scope.isEmpty then st.nodeOf[f]? else st.scopedNodes[(f, scope)]?
  if let some v := existing then return (v, st)
  let v := st.rep.size
  let mut st := { st with
    rep := st.rep.push f, universals := st.universals.push #[], functional := st.functional.push #[], loops := st.loops.push {}
    labels := st.labels.push {}, labelList := st.labelList.push #[]
    out := st.out.push #[], inn := st.inn.push #[], clashed := st.clashed.push false
    queue := st.queue.push (v, f) }
  if scope.isEmpty then st := { st with nodeOf := st.nodeOf.insert f v }
  else st := { st with scopedNodes := st.scopedNodes.insert (f, scope) v }
  for tp in initial do st := { st with queue := st.queue.push (v, tp) }
  for g in scope do st := { st with queue := st.queue.push (v, g) }
  return (v, st)

/-- Two qualifying successors of an at-most-one restriction coincide. -/
theorem functionalWitness_eq {dm : Sabrina.OWL2.DatatypeMap}
    {i : Sabrina.OWL2.Interpretation dm} {x a b : i.Object} {r : Sabrina.ALC.OrientedRole}
    {d : Concept} (bound : holds i x (.max 1 r d))
    (ha : holdsOriented i r x a ∧ holds i a d)
    (hb : holdsOriented i r x b ∧ holds i b d) : a = b := by
  exact (Sabrina.OWL2.atMostOne_iff _).mp bound a b ha hb

private def State.replaceEdges (st : State) (v : Nat) (edges : Array WitnessEdge) : State := Id.run do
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

private def State.scopeFor (st : State) (ix : CoreTBox.Index) (v r : Nat) : Array Nat :=
  let supers := ix.superRoles.getD r #[]
  let scope : Std.HashSet Nat := (st.universals.getD v #[]).foldl (init := {}) fun scope (s, g) =>
    if supers.contains s then scope.insert g else scope
  scope.toArray.qsort (· < ·)

/-- Form equality groups from at-most-one restrictions and already known qualifier labels.
    Each merge is permanent. A representative shared by the graph alone proves no equality. -/
private def State.mergeFunctional (st : State) (ix : CoreTBox.Index) (v : Nat) :
    Array WitnessEdge := Id.run do
  let mut edges := st.out.getD v #[]
  for (r, d) in st.functional.getD v #[] do
    let groups := edges.foldl (init := ({} : Std.HashSet Nat)) fun acc edge =>
      if edge.count == 1 && (ix.superRoles.getD edge.role #[]).contains r &&
          (st.labels.getD edge.target {}).contains d then acc.insert edge.group else acc
    if groups.size > 1 then
      let group := groups.toArray.foldl min edges.size
      edges := edges.map fun edge =>
        if groups.contains edge.group then { edge with group } else edge
  return edges

/-- Compute scopes over entire equality groups before redirecting their edges together. -/
private def State.refineEdges (st : State) (ix : CoreTBox.Index) (v : Nat)
    (initial : Array Nat) : State × Array WitnessEdge := Id.run do
  let mut st := st
  if (st.functional.getD v #[]).isEmpty then
    let mut edges := st.out.getD v #[]
    for i in [0:edges.size] do
      let edge := edges[i]!
      let scope := st.scopeFor ix v edge.role
      if scope.all (st.labels.getD edge.target {}).contains then continue
      let (target, next) := st.ensureWitness edge.filler scope initial
      st := next
      edges := edges.set! i { edge with target }
    return (st, edges)
  let mut edges := st.mergeFunctional ix v
  let mut groups : Std.HashMap Nat (Array Nat) := {}
  for i in [0:edges.size] do
    groups := groups.alter edges[i]!.group (fun ids => some ((ids.getD #[]).push i))
  for (_, members) in groups do
    let first := edges[members[0]!]!
    let mut seed := first.filler
    let mut required : Std.HashSet Nat := {}
    for i in members do
      let edge := edges[i]!
      seed := min seed edge.filler
      required := required.insert edge.filler
      for g in st.scopeFor ix v edge.role do required := required.insert g
    if members.all (fun i => edges[i]!.target == first.target) &&
        required.toArray.all (st.labels.getD first.target {}).contains then continue
    let scope := (required.toArray.filter (· != seed)).qsort (· < ·)
    let (target, next) := st.ensureWitness seed scope initial
    st := next
    for i in members do edges := edges.modify i fun edge => { edge with target }
  return (st, edges)

/-- Roles that may acquire edges through a chain, including converse and super-roles. -/
private def chainRoles (c : CoreTBox p) (ix : CoreTBox.Index) : Std.HashSet Nat := Id.run do
  let mut roles := {}
  for chain in p.chains do
    if let some r := c.table.roleIds[(chain.head, false)]? then
      for s in (ix.superRoles.getD r #[]) ++ (ix.superRoles.getD (ix.inverse.getD r r) #[]) do
        roles := roles.insert s
  return roles

private structure PathConsequences where
  initial : Std.HashMap Nat (Array Nat) := {}
  nextStep : Std.HashMap (Nat × Nat) (Array Nat) := {}
  accepting : Std.HashSet Nat := {}
  continues : Std.HashSet Nat := {}
  /-- A node label to accepting states and queries that can start there. -/
  seeds : Std.HashMap Nat (Array (Nat × Nat)) := {}
  /-- Reverse derivative transitions, keyed by the edge role and the state after it. -/
  reverseStep : Std.HashMap (Nat × Nat) (Array Nat) := {}
  /-- Initial derivative state and query to the labels proved at the predecessor. -/
  conclusions : Std.HashMap (Nat × Nat) (Array Nat) := {}

private def PathConsequences.build (c : CoreTBox p) (ix : CoreTBox.Index) :
    PathConsequences := Id.run do
  if p.chains.isEmpty then return {}
  let t := c.table
  let mut existentials : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut universals : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for i in [0:t.nodes.size] do
    match t.nodes[i]! with
    | .some r f | .min 1 r f =>
      existentials := existentials.alter r (fun old => some ((old.getD #[]).push (f, i)))
    | .all r f =>
      universals := universals.alter r (fun old => some ((old.getD #[]).push (i, f)))
    | _ => pure ()
  let mut subRoles : Array (Array Nat) := Array.replicate t.roles.size #[]
  for r in [0:t.roles.size] do
    for s in ix.superRoles.getD r #[] do
      subRoles := subRoles.modify s (·.push r)
  let mut out : PathConsequences := {}
  let mut next := 0
  for chain in p.chains do
    let some head := t.roleIds[(chain.head, false)]? | continue
    let some word := chain.body.mapM (fun role => t.roleIds[role]?) | continue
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
          seeds := out.seeds.alter seed (fun old => some ((old.getD #[]).push (endState, query)))
          conclusions := out.conclusions.alter (next, query)
            (fun old => some ((old.getD #[]).push label)) }
      next := endState + 1
  return out

private def State.addPathFact (st : State) (v q f : Nat) : State :=
  let facts := st.pathFacts.getD v {}
  if facts.contains (q, f) then st else
  { st with pathFacts := st.pathFacts.insert v (facts.insert (q, f))
            pathQueue := st.pathQueue.push (v, q, f) }

private def PathConsequences.stepBack (p : PathConsequences) (st : State)
    (u r q f : Nat) : State :=
  (p.reverseStep.getD (r, q) #[]).foldl (fun st state => st.addPathFact u state f) st

/-- Replay known paths when an edge becomes active. Every inference follows a
    forward witness path, even though the worklist walks it in reverse. -/
private def PathConsequences.replay (p : PathConsequences) (st : State) (u r v : Nat) : State :=
  (st.pathFacts.getD v {}).fold (fun st (q, f) => p.stepBack st u r q f) st

private def PathConsequences.advance (p : PathConsequences) (st : State)
    (v q f : Nat) : State := Id.run do
  let mut st := st
  for label in p.conclusions.getD (q, f) #[] do
    if !(st.labels.getD v {}).contains label then st := { st with queue := st.queue.push (v, label) }
  for (r, parent) in st.inn.getD v #[] do st := p.stepBack st parent r q f
  for r in st.loops.getD v {} do st := p.stepBack st v r q f
  return st

/-- Detect a prefix of an unprocessed nonlocal universal. A chain needs two edges
    before it can introduce anything beyond ordinary role inclusion. If the two-edge
    path is entirely backward and cannot continue, the predecessor rules cover it. -/
private def PathConsequences.nonlocalRoots (paths : PathConsequences) (ix : CoreTBox.Index)
    (st : State) (r : Nat) (roots : Array Nat) : Array Nat := Id.run do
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
    let touched := (adjacent v).any fun (first, u, forward) =>
      starts.any fun initial =>
        (paths.nextStep.getD (first, initial) #[]).any fun q =>
          (adjacent u).any fun (second, _, nextForward) =>
            (paths.nextStep.getD (second, q) #[]).any fun q' =>
              paths.continues.contains q' || ((forward || nextForward) && paths.accepting.contains q')
    if touched then answer := answer.push v
  return answer

private def State.closeClashes (st : State) (t : Table) (ix : CoreTBox.Index) : State := Id.run do
  let nodeAt := fun (i : Nat) => t.nodes.getD i .top
  let roleSub := fun (a b : Nat) => (ix.superRoles.getD a #[]).contains b
  let mut st := st
  -- A forced edge in a zero bound, or a single lower bound exceeding a compatible
  -- upper bound, witnesses a clash. Independent existential counts cannot be summed.
  for v in [0:st.rep.size] do
    for upper in st.labelList.getD v #[] do
      let .max m r d := nodeAt upper | continue
      let lab := st.labels.getD v {}
      if m == 0 && (st.loops.getD v {}).contains r && lab.contains d then
        st := { st with clashed := st.clashed.set! v true }
      for edge in st.out.getD v #[] do
        if !roleSub edge.role r then continue
        let forced := if m == 0 then (st.labels.getD edge.target {}).contains d
          else edge.filler == d ||
            (st.nodeOf[edge.filler]?).any (fun w => (st.labels.getD w {}).contains d) ||
            (st.scopeFor ix v edge.role).contains d
        if decide (edge.count > m) && forced then st := { st with clashed := st.clashed.set! v true }
  let mut pending := (List.range st.rep.size).filter (st.clashed.getD · false)
  while !pending.isEmpty do
    let v := pending.head!
    pending := pending.tail!
    let predecessors := (st.inn.getD v #[]).map Prod.snd ++ st.nominalWatch.getD v #[]
    for u in predecessors do
      if !st.clashed.getD u false then
        st := { st with clashed := st.clashed.set! u true }
        pending := u :: pending
    for (u, disj) in st.disjWatch.getD v #[] do
      if st.clashed.getD u false then continue
      if let .disj l r := nodeAt disj then
        let surviving := if st.nodeOf[l]? == some v then r else l
        if (st.nodeOf[surviving]?).any (st.clashed.getD · false) then
          st := { st with clashed := st.clashed.set! u true }
          pending := u :: pending
        else if !(st.labels.getD u {}).contains surviving then
          st := { st with queue := st.queue.push (u, surviving) }
  return st

/-! ### Data properties

Data values are leaves and are never shared, so a node's data restrictions are decided at the
node: `mkSubjectsDataCSP` collects its lower and upper bounds with the problem's data ranges,
sub-properties, disjointness and functionality, and the exact `solveDataCSP` decides them.
Data restrictions on the left of inclusions (domains: `∃dp.Literal ⊑ C`) are added when one
of the node's lower bounds implies them. -/

/-- Reflexive-transitive super-properties of a data property. -/
def dataSupers (p : Problem) (d : IRI) : List IRI := Id.run do
  let mut seen : List IRI := [d]
  let mut stack : List IRI := [d]
  while !stack.isEmpty do
    let x := stack.head!
    stack := stack.tail!
    for (a, b) in p.subData do
      if a == x && !seen.contains b then
        seen := b :: seen
        stack := b :: stack
  return seen

/-- A data restriction usable as a lower bound: `(property, range, count)`. -/
def dataLower : Concept → Option (IRI × DataRange × Nat)
  | .dataSome dp d => some (dp, d, 1)
  | .dataMin n dp d => some (dp, d, n)
  | .dataValue dp l true => some (dp, .oneOf [l], 1)
  | _ => none

/-- Data restrictions that occur as left-hand sides or conjuncts of left-hand sides. -/
def dataAntecedents (c : CoreTBox p) (ix : CoreTBox.Index) : Array Nat := Id.run do
  let t := c.table
  let mut out : Std.HashSet Nat := {}
  for (sub, _) in c.tbox do
    for k in ix.conjuncts.getD sub #[sub] do
      match t.concepts[k]? with
      | some (.dataSome ..) | some (.dataMin ..) | some (.dataValue ..)
      | some (.dataAll ..) | some (.dataMax ..) => out := out.insert k
      | _ => pure ()
  return out.toArray

/-- Whether lower bound `low` on property `q` implies antecedent `a`, refutes nothing, or
    leaves it undecided (`none`). Only the same range, or `rdfs:Literal`, is implied. -/
def dataImplies (p : Problem) (low : IRI × DataRange × Nat) (a : Concept) : Option Bool :=
  let (q, range, count) := low
  match a with
  | .dataSome dp d | .dataMin _ dp d =>
    let need := match a with | .dataMin n _ _ => n | _ => 1
    if !(dataSupers p q).contains dp then some false
    else if decide (count ≥ need) && (range == d || d == .datatype literalDatatype) then some true
    else none
  | .dataValue dp l true =>
    if !(dataSupers p q).contains dp then some false
    else if range == .oneOf [l] then some true else none
  | _ => none

/-- Data antecedents with negative polarity hold at nodes without data, so the graph cannot
    add them; their presence voids completeness. -/
def negativeDataAntecedent (c : CoreTBox p) (ix : CoreTBox.Index) : Bool :=
  (dataAntecedents c ix).any fun k => match c.table.concepts[k]? with
    | some (.dataAll ..) | some (.dataMax ..) | some (.dataValue _ _ false) => true
    | _ => false

/-- Data restrictions of a node, as concepts. -/
def isDataConcept : Concept → Bool
  | .dataSome .. | .dataAll .. | .dataValue .. | .dataMin .. | .dataMax .. => true
  | _ => false

private def nodeData (t : Table) (st : State) (v : Nat) : List Concept :=
  (st.labelList.getD v #[]).toList.filterMap fun j =>
    (t.concepts[j]?).filter isDataConcept

/-- Which new labels can affect a node's predecessors: a label that satisfies no existential,
    in a problem without functional restrictions, cannot. Built once, outside the loop. -/
private structure Relevance where
  witnessedFillers : Std.HashSet Nat
  anyFunctional : Bool
  /-- Binary triggers per label: `(other child, conjunction)` for each `.conj` subterm of an
      inclusion's left-hand side that has this label as a child. -/
  binary : Array (Array (Nat × Nat))
  /-- The same triggers keyed by both children, for walking a node's label instead. -/
  pair : Std.HashMap (Nat × Nat) (Array Nat)
  /-- Right-hand sides of inclusions whose left-hand side is a conjunction. -/
  conjTold : Std.HashMap Nat (Array Nat)

/-- Conjunctive left-hand sides are binarized along their interned `.conj` subterms (ELK):
    when both children of a subterm are labels of a node, the subterm itself is added, which
    holds exactly when both do. -/
private def Relevance.build (c : CoreTBox p) (ix : CoreTBox.Index) : Relevance := Id.run do
  let t := c.table
  let n := t.nodes.size
  let mut binary : Array (Array (Nat × Nat)) := Array.replicate n #[]
  let mut pair : Std.HashMap (Nat × Nat) (Array Nat) := {}
  let mut conjTold : Std.HashMap Nat (Array Nat) := {}
  let mut seen : Std.HashSet Nat := {}
  for (sub, sup) in c.tbox do
    if (ix.conjuncts.getD sub #[sub]).size > 1 then
      conjTold := conjTold.alter sub (fun js => some ((js.getD #[]).push sup))
    -- Every conjunction subterm of a premise, also below disjunctions (as `booleanAntecedents`).
    let mut stack := [sub]
    while !stack.isEmpty do
      let k := stack.head!
      stack := stack.tail!
      if seen.contains k then continue
      seen := seen.insert k
      match t.nodes.getD k .top with
      | .conj l r =>
        binary := binary.modify l (·.push (r, k))
        if l != r then binary := binary.modify r (·.push (l, k))
        pair := pair.alter (l, r) (fun js => some ((js.getD #[]).push k))
        if l != r then pair := pair.alter (r, l) (fun js => some ((js.getD #[]).push k))
        stack := l :: r :: stack
      | .disj l r => stack := l :: r :: stack
      | _ => pure ()
  return { witnessedFillers := (witnessedRestrictions t).fold (fun acc key _ => acc.insert key.2) {}
           anyFunctional := t.nodes.any fun nd => match nd with | .max 1 _ _ => true | _ => false
           binary, pair, conjTold }

/-- Fire what adding label `i` to a node (label set `lab`, listed as `labels`) completes:
    conjunction subterms, walking the smaller of `i`'s triggers and the node's labels, and the
    inclusions whose conjunctive left-hand side is `i`. -/
private def Relevance.fire (rel : Relevance) (lab : Std.HashSet Nat) (labels : Array Nat)
    (v i : Nat) (adds : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  let mut adds := adds
  let bins := rel.binary.getD i #[]
  if bins.size ≤ labels.size then
    for (other, k) in bins do
      if lab.contains other then adds := adds.push (v, k)
  else
    for o in labels do
      for k in rel.pair.getD (i, o) #[] do adds := adds.push (v, k)
  for j in rel.conjTold.getD i #[] do adds := adds.push (v, j)
  return adds

/-- Saturate the representative nodes of `seeds` (and every node they reach). -/
private def saturateWithPaths (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences)
    (rel : Relevance) (seeds : Array Nat) (extra : Array (Nat × Nat) := #[]) : State := Id.run do
  let t := c.table
  let nodeAt := fun (i : Nat) => t.nodes.getD i .top
  let initial := ((t.lookup .top).toList ++ (p.chars.reflexive.filterMap fun r =>
    t.lookup (.self (r, false) true))).toArray
  let forbiddenLoops := (p.chars.irreflexive ++ p.chars.asymmetric).filterMap fun r =>
    t.roleIds[(r, false)]?
  let disjointLoops := p.chars.disjoint.filterMap fun (r, s) => do
    let a ← t.roleIds[r]?
    let b ← t.roleIds[s]?
    return (a, b)
  let selfLabels := t.concepts.foldl (init := ({} : Std.HashMap Nat (Array (Bool × Nat)))) fun ix label =>
    match label with
    | .self r positive =>
      match t.roleIds[r]?, t.lookup label with
      | some id, some i => ix.alter id (fun old => some ((old.getD #[]).push (positive, i)))
      | _, _ => ix
    | _ => ix
  let disjunctions := DisjunctionIndex.build t
  let witnessed := witnessedRestrictions t
  let witnessedFillers := rel.witnessedFillers
  let anyFunctional := rel.anyFunctional
  let booleanTriggers := booleanAntecedents c
  let dataAnte := dataAntecedents c ix
  let addWitnessed := fun (adds : Array (Nat × Nat)) (v ρ f : Nat) => Id.run do
    let mut adds := adds
    for r in ix.superRoles.getD ρ #[] do
      for label in witnessed.getD (r, f) #[] do
        adds := adds.push (v, label)
    return adds
  let roleSub := fun (a b : Nat) => (ix.superRoles.getD a #[]).contains b
  let replayWitness := fun (st : State) (adds : Array (Nat × Nat)) (v ρ w : Nat) => Id.run do
    let mut adds := adds
    for j in st.labelList.getD w #[] do
      adds := addWitnessed adds v ρ j
      if let .all r g := nodeAt j then
        if roleSub (ix.inverse.getD ρ ρ) r then adds := adds.push (v, g)
    return adds
  let mut st : State := {}
  let mut forward : Std.HashSet Nat := {}
  for s in seeds do
    st := (st.ensureWitness s #[] initial).2
  -- Initial labels of seed nodes (assertions on individuals).
  for (s, l) in extra do
    if let some v := st.nodeOf[s]? then st := { st with queue := st.queue.push (v, l) }
  let mut qi := 0
  let mut pi := 0
  let mut clashDirty := true
  while qi < st.queue.size || pi < st.pathQueue.size || !forward.isEmpty || clashDirty do
    if qi == st.queue.size then
      if pi < st.pathQueue.size then
        let (v, q, f) := st.pathQueue[pi]!
        pi := pi + 1
        st := paths.advance st v q f
        continue
      if forward.isEmpty then
        st := st.closeClashes t ix
        clashDirty := false
        continue
      for v in forward do
        let previous := st.out.getD v #[]
        let (next, edges) := st.refineEdges ix v initial
        st := next
        if previous == edges then continue
        st := st.replaceEdges v edges
        for i in [0:edges.size] do
          let edge := edges[i]!
          if edge.target != previous[i]!.target then
            st := paths.replay st v edge.role edge.target
            st := { st with queue := replayWitness st st.queue v edge.role edge.target }
      forward := {}
      continue
    let (v, i) := st.queue[qi]!
    qi := qi + 1
    if (st.labels.getD v {}).contains i then continue
    for (q, query) in paths.seeds.getD i #[] do st := st.addPathFact v q query
    clashDirty := true
    st := { st with labels := st.labels.modify v (·.insert i),
                    labelList := st.labelList.modify v (·.push i) }
    let lab := st.labels.getD v {}
    let mut adds : Array (Nat × Nat) := #[]
    for u in st.nominalWatch.getD v #[] do
      adds := adds.push (u, i)
    let isFiller := witnessedFillers.contains i
    for ρ in (if isFiller then st.loops.getD v {} else {}) do
      adds := addWitnessed adds v ρ i
    for (ρ, u) in (if isFiller || anyFunctional then st.inn.getD v #[] else #[]) do
      adds := addWitnessed adds u ρ i
      if !(st.functional.getD u #[]).isEmpty then forward := forward.insert u
    -- ⊑ and Boolean antecedent triggers.
    for (other, j) in booleanTriggers.getD i #[] do
      if other.all lab.contains then adds := adds.push (v, j)
    for j in ix.told.getD i #[] do adds := adds.push (v, j)
    adds := rel.fire lab (st.labelList.getD v #[]) v i adds
    -- Complementary labels force a clash.
    if let some k := disjunctions.complement.getD i none then
      if lab.contains k then st := { st with clashed := st.clashed.set! v true }
    st := resolveUnits disjunctions lab v (disjunctions.refutes.getD i #[]) st
    -- Revisit disjunctions watching this node.
    for (u, d) in st.disjWatch.getD v #[] do
      if let .disj l r := nodeAt d then
        let other := if st.nodeOf[l]? == some v then r else l
        if let some ov := st.nodeOf[other]? then
          if (st.labels.getD ov {}).contains i then adds := adds.push (u, i)
    -- Data antecedents implied by a new data lower bound.
    if let some low := (t.concepts[i]?).bind dataLower then
      for k in dataAnte do
        if let some con := t.concepts[k]? then
          if dataImplies p low con == some true then adds := adds.push (v, k)
    match nodeAt i with
    | .bottom => st := { st with clashed := st.clashed.set! v true }
    | .conj l r => adds := adds.push (v, l) |>.push (v, r)
    | .disj l r =>
      st := resolveUnits disjunctions lab v #[i] st
      let (vl, st1) := st.ensureWitness l #[] initial
      let (vr, st2) := st1.ensureWitness r #[] initial
      st := { st2 with disjWatch := st2.disjWatch.alter vl (fun o => some ((o.getD #[]).push (v, i)))
                                                 |>.alter vr (fun o => some ((o.getD #[]).push (v, i))) }
      let ll := st.labels.getD vl {}
      for d in st.labelList.getD vr #[] do
        if ll.contains d then adds := adds.push (v, d)
    | .some ρ f | .min _ ρ f =>
      let count := match nodeAt i with | .min n _ _ => n | _ => 1
      if count == 0 then
        for a in adds do st := { st with queue := st.queue.push a }
        continue
      let outgoing := st.out.getD v #[]
      if let some index := outgoing.findIdx? (fun e => e.role == ρ && e.filler == f) then
        st := { st with out := st.out.modify v (·.modify index (fun edge =>
          { edge with count := max count edge.count })) }
      else if decide (count > 1) ||
          (!((st.loops.getD v {}).contains ρ && lab.contains f) &&
           !outgoing.any (fun edge =>
             roleSub edge.role ρ && (st.labels.getD edge.target {}).contains f)) then
        let scope := st.scopeFor ix v ρ
        let (w, st1) := st.ensureWitness f scope initial
        let edge : WitnessEdge := { role := ρ, filler := f, target := w, count, group := outgoing.size }
        st := { st1 with
          out := st1.out.modify v (·.push edge)
          inn := st1.inn.modify w (·.push (ρ, v)) }
        st := paths.replay st v ρ w
        adds := replayWitness st adds v ρ w
      if !(st.functional.getD v #[]).isEmpty then forward := forward.insert v
    | .max 1 r d =>
      st := { st with functional := st.functional.modify v (·.push (r, d)) }
      forward := forward.insert v
    | .all ρ' g =>
      if (st.loops.getD v {}).contains ρ' then adds := adds.push (v, g)
      st := { st with universals := st.universals.modify v (·.push (ρ', g)) }
      if (st.out.getD v #[]).any (fun edge => roleSub edge.role ρ') then
        forward := forward.insert v
      for (ρ, u) in st.inn.getD v #[] do
        if roleSub (ix.inverse.getD ρ ρ) ρ' then adds := adds.push (u, g)
    | .atom (.nom _ true) =>
      let (nominal, next) := st.ensureWitness i #[] initial
      st := next
      if v != nominal then
        st := { st with nominalWatch :=
          st.nominalWatch.alter nominal (fun old => some ((old.getD #[]).push v)) }
        for label in st.labelList.getD nominal #[] do adds := adds.push (v, label)
    | .atom (.self r true) =>
      if let some role := t.roleIds[r]? then
        let inv := ix.inverse.getD role role
        let mut loops := st.loops.getD v {}
        for s in (ix.superRoles.getD role #[]) ++ (ix.superRoles.getD inv #[]) do
          if loops.contains s then continue
          loops := loops.insert s
          st := paths.replay st v s v
          for label in st.labelList.getD v #[] do adds := addWitnessed adds v s label
          for (u, g) in st.universals.getD v #[] do
            if s == u then adds := adds.push (v, g)
          for (positive, label) in selfLabels.getD s #[] do
            if positive then adds := adds.push (v, label)
            else if lab.contains label then st := { st with clashed := st.clashed.set! v true }
        if forbiddenLoops.any loops.contains ||
            disjointLoops.any (fun (a, b) => loops.contains a && loops.contains b) then
          st := { st with clashed := st.clashed.set! v true }
        st := { st with loops := st.loops.set! v loops }
    | .atom (.self r false) =>
      if (t.roleIds[r]?).any (st.loops.getD v {}).contains then
        st := { st with clashed := st.clashed.set! v true }
    | _ => pure ()
    for a in adds do st := { st with queue := st.queue.push a }
  -- Role characteristics on edges: an edge whose role lies below both `r` and `inv(r)` for
  -- an asymmetric `r`, or below both roles of a disjoint pair, is a forced violation.
  let asymIds := p.chars.asymmetric.filterMap fun r => t.roleIds[(r, false)]?
  let mut dataClash := false
  for v in [0:st.rep.size] do
    for edge in st.out.getD v #[] do
      let sup := ix.superRoles.getD edge.role #[]
      if asymIds.any (fun r => sup.contains r && sup.contains (ix.inverse.getD r r)) ||
          disjointLoops.any (fun (a, b) => sup.contains a && sup.contains b) then
        st := { st with clashed := st.clashed.set! v true }
        dataClash := true
  -- Data restrictions are decided per node; an unsatisfiable set is a clash.
  for v in [0:st.rep.size] do
    let ds := nodeData t st v
    if ds.isEmpty then continue
    let csp := SROIQD.Termination.mkSubjectsDataCSP p [(0, ds)] []
    if csp.isSROIQD && (SROIQD.Termination.solveDataCSP csp).isNone then
      st := { st with clashed := st.clashed.set! v true }
      dataClash := true
  if dataClash then st := st.closeClashes t ix
  return { st with queue := #[], disjWatch := {}, pathQueue := #[], pathFacts := {} }

def saturate (c : CoreTBox p) (ix : CoreTBox.Index) (seeds : Array Nat) : State :=
  saturateWithPaths c ix (PathConsequences.build c ix) (Relevance.build c ix) seeds

/-- Merging candidates of `v` for `≤m s.D` (Definition 11): at-least counts and existentials
    along sub-roles of `s` whose filler's node holds `D`. -/
def mergeCandidates (_c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (v s d : Nat) :
    Nat := Id.run do
  let mut groups : Std.HashMap Nat Nat := {}
  for edge in st.out.getD v #[] do
    if (ix.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
      groups := groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
  let self := if (st.loops.getD v {}).contains s && (st.labels.getD v {}).contains d then 1 else 0
  return groups.toArray.foldl (fun n entry => n + entry.2) self

/-- An asserted sub-union discharges the enclosing union. Its own obligation is
    checked separately, so nested unions need no synthetic labels in the graph. -/
private def labeledAlternative (t : Table) (lab : Std.HashSet Nat) : Nat → Nat → Bool
  | 0, i => lab.contains i
  | fuel + 1, i =>
    lab.contains i || match t.nodes[i]? with
    | some (.disj l r) => labeledAlternative t lab fuel l || labeledAlternative t lab fuel r
    | _ => false

/-- Saturation status (Tables 3–4): critical and tight nodes. -/
private def statusWithPaths (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences)
    (st : State) : Result := Id.run do
  let t := c.table
  let nodeAt := fun (i : Nat) => t.nodes.getD i .top
  let complementOf : Nat → Option Nat := fun i =>
    match t.concepts[i]? with
    | some con => t.lookup con.dual
    | none => none
  let roleSub := fun (a b : Nat) => (ix.superRoles.getD a #[]).contains b
  let n := st.rep.size
  let affectedRoles := chainRoles c ix
  let mut nominalDependent := Array.replicate n false
  let mut crit : Array Bool := Array.replicate n false
  let mut tight : Array Bool := Array.replicate n false
  let mut tightBounds : Array (Array (Nat × Nat)) := Array.replicate n #[]
  let mut why : Array Nat := Array.replicate 7 0
  let mut openDisj : Std.HashMap Nat Nat := {}
  let mut chainUniversals : Std.HashMap Nat (Array Nat) := {}
  let mut rsn : Array Nat := Array.replicate n 99
  let mark := fun (crit : Array Bool) (why rsn : Array Nat) (v k : Nat) =>
    if crit.getD v false then (crit, why, rsn)
    else (crit.set! v true, why.modify (if k ≥ 50 then 5 else k) (· + 1), rsn.set! v k)
  -- Tight at-most restrictions first (used by the upward rules).
  for v in [0:n] do
    for j in st.labelList.getD v #[] do
      if let .max m s d := nodeAt j then
        let k := mergeCandidates c ix st v s d
        if k == m then
          tight := tight.set! v true
          tightBounds := tightBounds.modify v (·.push (s, d))
        if k > m then (crit, why, rsn) := mark crit why rsn v 2
  for v in [0:n] do
    let lab := st.labels.getD v {}
    for j in st.labelList.getD v #[] do
      match nodeAt j with
      | .disj l r =>
        if !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
          (crit, why, rsn) := mark crit why rsn v 0
          openDisj := openDisj.alter j (fun o => some (o.getD 0 + 1))
      | .all ρ' g =>
        if affectedRoles.contains ρ' && !crit.getD v false then
          chainUniversals := chainUniversals.alter ρ' (fun old => some ((old.getD #[]).push v))
        for edge in st.out.getD v #[] do
          let (ρ, w) := (edge.role, edge.target)
          if roleSub ρ ρ' && !(st.labels.getD w {}).contains g then (crit, why, rsn) := mark crit why rsn v 1
      | .max _ s d =>
        let nd := complementOf d
        if (st.loops.getD v {}).contains s && !lab.contains d && !(nd.map lab.contains).getD false then
          (crit, why, rsn) := mark crit why rsn v 3
        for edge in st.out.getD v #[] do
          let (ρ, w) := (edge.role, edge.target)
          if roleSub ρ s then
            let lw := st.labels.getD w {}
            if !lw.contains d && !(nd.map lw.contains).getD false then (crit, why, rsn) := mark crit why rsn v 3
      | .atom (.self ..) => pure ()
      | .atom (.nom ..) =>
        nominalDependent := nominalDependent.set! v true
        match st.nodeOf[j]? with
        | some r =>
          if r == v then
            -- Co⩽: an at-most restriction at an individual is at risk only when the
            -- individual's possible neighbours exceed it: outgoing edges (with their
            -- counts), incoming edges along an inverse sub-role, and self-loops.
            let sub := fun (a b : Nat) => (ix.superRoles.getD a #[]).contains b
            for k in st.labelList.getD v #[] do
              let .max m r _ := nodeAt k | continue
              let outCount := (st.out.getD v #[]).foldl
                (fun acc e => if sub e.role r then acc + e.count else acc) 0
              let incoming := (st.inn.getD v #[]).any fun (ρ, _) => sub (ix.inverse.getD ρ ρ) r
              let loop := (st.loops.getD v {}).toList.any (sub · r)
              if incoming || loop || decide (outCount > m) then
                (crit, why, rsn) := mark crit why rsn v 51
          else
            -- Coo: another node holding the nominal must not know more than the individual.
            let lr := st.labels.getD r {}
            if !(st.labelList.getD v #[]).all lr.contains then (crit, why, rsn) := mark crit why rsn v 52
        | none => (crit, why, rsn) := mark crit why rsn v 53
      | .atom (.dataSome ..) | .atom (.dataAll ..) | .atom (.dataValue ..)
      | .atom (.dataMin ..) | .atom (.dataMax ..) => pure ()
      | .atom _ => (crit, why, rsn) := mark crit why rsn v 54
      | _ => pure ()
    -- Upward: an inv(s)-successor with a tight `≤m s.D` that may count or merge `v`.
    for edge in st.out.getD v #[] do
      let (ρ, w) := (edge.role, edge.target)
      for (s, d) in tightBounds.getD w #[] do
        if roleSub ρ (ix.inverse.getD s s) then
          let nd := complementOf d
          if lab.contains d || !(nd.map lab.contains).getD false then (crit, why, rsn) := mark crit why rsn v 4
  -- Role characteristics (reason 57, counted as 5). In the unravelled model distinct edges
  -- reach distinct elements, except at individuals and when an at-most restriction merges
  -- successors; a reflexive loop makes a node its own neighbour under at-most bounds.
  let charRoles : Array Nat := ((p.chars.irreflexive ++ p.chars.asymmetric).map (·, false) ++
    p.chars.disjoint.flatMap (fun (r, s) => [r, s])).toArray.filterMap (t.roleIds[·]?)
  let charInv := charRoles.map fun r => ix.inverse.getD r r
  let disjIds := p.chars.disjoint.filterMap fun (r, s) => do
    return (← t.roleIds[r]?, ← t.roleIds[s]?)
  let isNominalNode := fun (w : Nat) => match nodeAt (st.rep.getD w 0) with
    | .atom (.nom ..) => true | _ => false
  for v in [0:n] do
    let edges := st.out.getD v #[]
    let maxes := (st.labelList.getD v #[]).filterMap fun k => match nodeAt k with
      | .max _ r _ => some r | _ => none
    let relevant := fun (e : WitnessEdge) =>
      let sup := ix.superRoles.getD e.role #[]
      charRoles.any sup.contains || charInv.any sup.contains
    if edges.any (fun e => relevant e && isNominalNode e.target) then
      (crit, why, rsn) := mark crit why rsn v 57
    let below := fun (e : WitnessEdge) (r : Nat) => (ix.superRoles.getD e.role #[]).contains r
    if !maxes.isEmpty && disjIds.any (fun (a, b) => edges.any (below · a) && edges.any (below · b)) then
      (crit, why, rsn) := mark crit why rsn v 57
    let loops := st.loops.getD v {}
    if maxes.any (fun r => loops.toList.any fun l => (ix.superRoles.getD l #[]).contains r) then
      (crit, why, rsn) := mark crit why rsn v 57
  -- Data: ranges outside the decided fragment, or antecedents a lower bound leaves open.
  let dataAnte := dataAntecedents c ix
  for v in [0:n] do
    let ds := nodeData t st v
    if ds.isEmpty then continue
    let csp := SROIQD.Termination.mkSubjectsDataCSP p [(0, ds)] []
    if !csp.isSROIQD then (crit, why, rsn) := mark crit why rsn v 55
    let lab := st.labels.getD v {}
    for k in dataAnte do
      if lab.contains k then continue
      let some con := t.concepts[k]? | continue
      if ds.any (fun d => (dataLower d).any fun low => (dataImplies p low con).isNone) then
        (crit, why, rsn) := mark crit why rsn v 56
  for (r, roots) in chainUniversals do
    for v in paths.nonlocalRoots ix st r roots do
      (crit, why, rsn) := mark crit why rsn v 6
  -- Criticality spreads to predecessors.
  let mut stack : List Nat := (List.range n).filter fun v => crit.getD v false
  while !stack.isEmpty do
    let v := stack.head!
    stack := stack.tail!
    for (_, u) in st.inn.getD v #[] do
      if !crit.getD u false then
        crit := crit.set! u true
        stack := u :: stack
  let mut dependent := (List.range n).filter (nominalDependent.getD · false)
  while !dependent.isEmpty do
    let v := dependent.head!
    dependent := dependent.tail!
    for (_, u) in st.inn.getD v #[] do
      if !nominalDependent.getD u false then
        nominalDependent := nominalDependent.set! u true
        dependent := u :: dependent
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

/-- Individuals as nominal seeds: the nominal concept of each individual, and the initial
    labels assertions put on it (`C(a)` gives `C`; `r(a,b)` gives `∃r.{b}`, equivalent because
    `{a}` has one element; `a = b` gives `{b}` and `{a}`). -/
structure ABoxSeeds where
  individuals : Array Sabrina.OWL2.Individual := #[]
  concepts : List Concept := []
  labels : List (Sabrina.OWL2.Individual × Concept) := []

def aboxSeeds (p : Problem) : ABoxSeeds := Id.run do
  let nom := fun (a : Sabrina.OWL2.Individual) => Concept.nom a true
  let mut inds : Array Sabrina.OWL2.Individual := #[]
  let mut seen : Std.HashSet String := {}
  let key := fun (a : Sabrina.OWL2.Individual) => reprStr a
  let mut labels : List (Sabrina.OWL2.Individual × Concept) := []
  let addInd := fun (inds : Array Sabrina.OWL2.Individual) (seen : Std.HashSet String)
      (a : Sabrina.OWL2.Individual) =>
    if seen.contains (key a) then (inds, seen) else (inds.push a, seen.insert (key a))
  for (a, c) in p.classAssertions do
    (inds, seen) := addInd inds seen a
    labels := (a, c) :: labels
  for (r, a, b) in p.objAssertions do
    (inds, seen) := addInd inds seen a
    (inds, seen) := addInd inds seen b
    labels := (a, .some (r, false) (nom b)) :: labels
  for (_, a, b) in p.negObjAssertions do
    (inds, seen) := addInd inds seen a
    (inds, seen) := addInd inds seen b
  for (a, b) in p.sameInds do
    (inds, seen) := addInd inds seen a
    (inds, seen) := addInd inds seen b
    labels := (a, nom b) :: (b, nom a) :: labels
  for (a, b) in p.diffInds do
    (inds, seen) := addInd inds seen a
    (inds, seen) := addInd inds seen b
  for (dp, a, l) in p.dataAssertions do
    (inds, seen) := addInd inds seen a
    labels := (a, .dataValue dp l true) :: labels
  for (dp, a, l) in p.negDataAssertions do
    (inds, seen) := addInd inds seen a
    labels := (a, .dataValue dp l false) :: labels
  let concepts := inds.toList.map nom ++ labels.map (·.2)
  return { individuals := inds, concepts, labels := labels.reverse }

/-- What the individuals tell about the whole knowledge base. -/
structure ABoxStatus where
  /-- Some individual's node is critical or an assertion has no interned form: the
      knowledge base is not certified consistent, so no class is complete. -/
  incomplete : Bool := false
  /-- An individual's node clashed, or `a ≠ b` / `¬r(a,b)` is violated: inconsistent. -/
  inconsistent : Bool := false
  /-- Critical individuals' nodes by direct reason (99: inherited from a successor). -/
  criticalReasons : List (Nat × Nat) := []

/-- Saturate the named classes together with the individuals (JAIR 2015, §3: individuals are
    nominal nodes in the same graph). -/
def runWithABox (c : CoreTBox p) (classes : List IRI) (abox : ABoxSeeds) :
    Array (IRI × Option Nat) × Result × ABoxStatus := Id.run do
  let t := c.table
  let ix := c.index
  let named := classes.toArray.map fun a => (a, t.lookup (.lit a true))
  let paths := PathConsequences.build c ix
  let nomIds := abox.individuals.map fun a => t.lookup (.nom a true)
  let mut missing := nomIds.any Option.isNone
  let mut extra : Array (Nat × Nat) := #[]
  for (a, cpt) in abox.labels do
    match t.lookup (.nom a true), t.lookup cpt with
    | some n, some l => extra := extra.push (n, l)
    | _, _ => missing := true
  let seeds := named.filterMap (·.2) ++ nomIds.filterMap id
  let st := saturateWithPaths c ix paths (Relevance.build c ix) seeds extra
  let res := statusWithPaths c ix paths st
  let nodeOfInd := fun (a : Sabrina.OWL2.Individual) =>
    (t.lookup (.nom a true)).bind fun i => st.nodeOf[i]?
  let holdsNom := fun (v : Nat) (b : Sabrina.OWL2.Individual) =>
    match t.lookup (.nom b true) with
    | some j => (st.labels.getD v {}).contains j
    | none => false
  let mut inconsistent := false
  let mut incomplete := missing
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
  for (r, a, b) in p.negObjAssertions do
    match nodeOfInd a, t.roleIds[(r, false)]? with
    | some v, some ρ =>
      for edge in st.out.getD v #[] do
        if (ix.superRoles.getD edge.role #[]).contains ρ && holdsNom edge.target b then
          inconsistent := true
    | _, _ => incomplete := true
  -- Role chains can derive `r(a,b)` without an edge; keep such negative assertions open.
  if !p.chains.isEmpty && !p.negObjAssertions.isEmpty then incomplete := true
  return (named, res, { incomplete, inconsistent, criticalReasons := critReasons.toList })

/-- Named labels from the source signature. -/
def subsumers (c : CoreTBox p) (r : Result) (signature : Std.HashSet IRI) (i : Nat) :
    Array IRI := Id.run do
  let some v := r.state.nodeOf[i]? | return #[]
  let mut out := #[]
  for j in r.state.labelList.getD v #[] do
    if let .lit a true := c.table.nodes.getD j .top then
      if signature.contains a then out := out.push a
  return out

/-- Normalized problem components outside this graph's current rule set. -/
def omittedFeatures (p : Problem) : List String :=
  [("nonlocal_role_constraints", !p.chains.isEmpty),
   ("keys", !p.keys.isEmpty)].filterMap fun (name, omitted) =>
    if omitted then some name else none

/-- Omitted features that void the saturation's completeness claim: a node is complete only
    when the whole knowledge base is consistent and every constraint that can reach it is
    handled (JAIR 2015, §3.2). Individuals, data-property axioms, keys, role characteristics
    and SWRL rules can make classes unsatisfiable or the ontology inconsistent, so with any of
    them no class is reported complete. Role chains are handled by the graph (nonlocal
    universal paths mark nodes critical), so they do not block. -/
def completenessBlockers (p : Problem) : List String :=
  (omittedFeatures p).filter (· != "nonlocal_role_constraints")

/-- An abstract rendering of a concept's shape (names elided), for diagnostics. -/
partial def shape : Concept → String
  | .top => "⊤" | .bottom => "⊥"
  | .lit _ true => "A" | .lit _ false => "¬A"
  | .conj a b => s!"({shape a} ⊓ {shape b})"
  | .disj a b => s!"({shape a} ⊔ {shape b})"
  | .some _ f => s!"∃r.{shape f}" | .all _ f => s!"∀r.{shape f}"
  | .min n _ f => s!"≥{n}r.{shape f}" | .max n _ f => s!"≤{n}r.{shape f}"
  | _ => "other"

end Sabrina.OWL2.SatGraph
