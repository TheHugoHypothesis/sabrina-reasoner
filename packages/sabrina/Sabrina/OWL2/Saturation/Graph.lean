import Sabrina.OWL2.Preprocess.Interned

/-!
# Global saturation graph (architecture v2, V2)

One saturation of the whole interned problem, following Steigmiller & Glimm, *Pay-As-You-Go
Description Logic Reasoning by Coupling Tableau and Saturation Procedures* (JAIR 54, 2015),
§3. Every concept that needs saturating has one *representative node*, reused by every node
that needs a witness for it. Rules (Table 2):

* ⊑: the told consequences of each label (and conjunction triggers once every conjunct holds);
* ⊓: both conjuncts; ∃ and ≥n (n ≥ 1): an edge to the filler's representative node (counts
  are ignored); witnessed existential labels are propagated along sub-roles;
* ∀: propagated **only to predecessors** (a node `v'` with an edge `v' -ρ-> v` and
  `ρ⁻ ⊑* r` receives `C` for `∀r.C ∈ L(v)`), so reused successors are never changed;
* ⊔: common consequences of the disjuncts' representative nodes, and unit propagation
  when the current node already entails the complements of all other alternatives;
* ⊥: complementary labels, exhausted disjunctions, and clashes of successors.

Then the saturation status (Tables 3–4) marks *critical* nodes, whose saturation may be
incomplete: an unresolved disjunction, a universal not met by a successor, an at-most
restriction that is exceeded or whose successors are undecided, a tight at-most restriction
at a predecessor, nominals, `Self` and data restrictions (handled conservatively). Criticality
spreads to predecessors. The report calls a node with neither flag `complete`. This is a diagnostic status under the
implemented rules. V2 still needs more rules, and V3 will prove when a label is exact.
-/

namespace Sabrina.OWL2.SatGraph

open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned

structure State where
  /-- Representative node of each concept id. -/
  nodeOf : Std.HashMap Nat Nat := {}
  /-- The concept each node represents. -/
  rep : Array Nat := #[]
  labels : Array (Std.HashSet Nat) := #[]
  labelList : Array (Array Nat) := #[]
  /-- Outgoing edges `(role id, target node)` and incoming edges `(role id, source node)`. -/
  out : Array (Array (Nat × Nat)) := #[]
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
  /-- Nodes marked critical directly (before spreading), by reason: unresolved disjunction,
      unmet universal, exceeded at-most, undecided at-most successor, tight at-most at a
      predecessor, nominal/`Self`/data. -/
  reasons : Array Nat := #[]
  /-- Concept ids of unresolved disjunctions that made a node critical, with counts. -/
  openDisjunctions : Std.HashMap Nat Nat := {}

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

/-- Saturate the representative nodes of `seeds` (and every node they reach). -/
def saturate (c : CoreTBox p) (ix : CoreTBox.Index) (seeds : Array Nat) : State := Id.run do
  let t := c.table
  let nodeAt := fun (i : Nat) => t.nodes.getD i .top
  let topId := t.lookup .top
  let disjunctions := DisjunctionIndex.build t
  let witnessed := witnessedRestrictions t
  let addWitnessed := fun (adds : Array (Nat × Nat)) (v ρ f : Nat) => Id.run do
    let mut adds := adds
    for r in ix.superRoles.getD ρ #[] do
      for label in witnessed.getD (r, f) #[] do
        adds := adds.push (v, label)
    return adds
  let roleSub := fun (a b : Nat) => (ix.superRoles.getD a #[]).contains b
  let mut st : State := {}
  -- Create (or find) the representative node of concept `i`.
  let ensure := fun (st : State) (i : Nat) =>
    match st.nodeOf[i]? with
    | some v => (v, st)
    | none =>
      let v := st.rep.size
      let st := { st with
        nodeOf := st.nodeOf.insert i v, rep := st.rep.push i
        labels := st.labels.push {}, labelList := st.labelList.push #[]
        out := st.out.push #[], inn := st.inn.push #[], clashed := st.clashed.push false }
      let st := { st with queue := st.queue.push (v, i) }
      let st := match topId with
        | some tp => { st with queue := st.queue.push (v, tp) }
        | none => st
      (v, st)
  for s in seeds do
    st := (ensure st s).2
  let mut qi := 0
  while qi < st.queue.size do
    let (v, i) := st.queue[qi]!
    qi := qi + 1
    if (st.labels.getD v {}).contains i then continue
    st := { st with labels := st.labels.modify v (·.insert i),
                    labelList := st.labelList.modify v (·.push i) }
    let lab := st.labels.getD v {}
    let mut adds : Array (Nat × Nat) := #[]
    for (ρ, u) in st.inn.getD v #[] do
      adds := addWitnessed adds u ρ i
    -- ⊑ and conjunction triggers.
    for j in ix.told.getD i #[] do adds := adds.push (v, j)
    for (others, j) in ix.conjTriggers.getD i #[] do
      if others.all lab.contains then adds := adds.push (v, j)
    -- ⊥ by complementary literal.
    if let some k := disjunctions.complement.getD i none then
      if lab.contains k then st := { st with clashed := st.clashed.set! v true }
    st := resolveUnits disjunctions lab v (disjunctions.refutes.getD i #[]) st
    -- Revisit disjunctions watching this node.
    for (u, d) in st.disjWatch.getD v #[] do
      if let .disj l r := nodeAt d then
        let other := if st.nodeOf[l]? == some v then r else l
        if let some ov := st.nodeOf[other]? then
          if (st.labels.getD ov {}).contains i then adds := adds.push (u, i)
    match nodeAt i with
    | .bottom => st := { st with clashed := st.clashed.set! v true }
    | .conj l r => adds := adds.push (v, l) |>.push (v, r)
    | .disj l r =>
      st := resolveUnits disjunctions lab v #[i] st
      let (vl, st1) := ensure st l
      let (vr, st2) := ensure st1 r
      st := { st2 with disjWatch := st2.disjWatch.alter vl (fun o => some ((o.getD #[]).push (v, i)))
                                                 |>.alter vr (fun o => some ((o.getD #[]).push (v, i))) }
      let ll := st.labels.getD vl {}
      for d in st.labelList.getD vr #[] do
        if ll.contains d then adds := adds.push (v, d)
    | .some ρ f | .min _ ρ f =>
      let isMin := match nodeAt i with | .min n _ _ => decide (n ≥ 1) | _ => true
      let alreadyWitnessed := (st.out.getD v #[]).any fun (r, w) =>
        roleSub r ρ && (st.labels.getD w {}).contains f
      let needsEdge := match nodeAt i with
        | .min n _ _ => decide (n > 1) || !alreadyWitnessed
        | _ => !alreadyWitnessed
      if isMin && needsEdge then
        let (w, st1) := ensure st f
        st := st1
        if !(st.out.getD v #[]).contains (ρ, w) then
          st := { st with out := st.out.modify v (·.push (ρ, w)), inn := st.inn.modify w (·.push (ρ, v)) }
          -- Replay labels that arrived before the edge.
          for j in st.labelList.getD w #[] do
            adds := addWitnessed adds v ρ j
            if let .all ρ' g := nodeAt j then
              if roleSub (ix.inverse.getD ρ ρ) ρ' then adds := adds.push (v, g)
    | .all ρ' g =>
      for (ρ, u) in st.inn.getD v #[] do
        if roleSub (ix.inverse.getD ρ ρ) ρ' then adds := adds.push (u, g)
    | _ => pure ()
    for a in adds do st := { st with queue := st.queue.push a }
  -- ⊥ propagates to predecessors (to a fixpoint).
  let mut changed := true
  while changed do
    changed := false
    for v in [0:st.rep.size] do
      if st.clashed.getD v false then
        for (_, u) in st.inn.getD v #[] do
          if !st.clashed.getD u false then
            st := { st with clashed := st.clashed.set! u true }
            changed := true
  return st

/-- Merging candidates of `v` for `≤m s.D` (Definition 11): at-least counts and existentials
    along sub-roles of `s` whose filler's node holds `D`. -/
def mergeCandidates (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (v s d : Nat) : Nat := Id.run do
  let nodeAt := fun (i : Nat) => c.table.nodes.getD i .top
  let mut n := 0
  for j in st.labelList.getD v #[] do
    let (cnt, ρ, f) := match nodeAt j with
      | .some ρ f => (1, ρ, f)
      | .min k ρ f => (k, ρ, f)
      | _ => (0, 0, 0)
    if cnt > 0 && (ix.superRoles.getD ρ #[]).contains s then
      if let some w := st.nodeOf[f]? then
        if (st.labels.getD w {}).contains d then n := n + cnt
  return n

/-- An asserted sub-union discharges the enclosing union. Its own obligation is
    checked separately, so nested unions need no synthetic labels in the graph. -/
private def labeledAlternative (t : Table) (lab : Std.HashSet Nat) : Nat → Nat → Bool
  | 0, i => lab.contains i
  | fuel + 1, i =>
    lab.contains i || match t.nodes[i]? with
    | some (.disj l r) => labeledAlternative t lab fuel l || labeledAlternative t lab fuel r
    | _ => false

/-- Saturation status (Tables 3–4): critical and tight nodes. -/
def status (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) : Result := Id.run do
  let t := c.table
  let nodeAt := fun (i : Nat) => t.nodes.getD i .top
  let complementOf : Nat → Option Nat := fun i =>
    match t.concepts[i]? with
    | some con => t.lookup con.dual
    | none => none
  let roleSub := fun (a b : Nat) => (ix.superRoles.getD a #[]).contains b
  let n := st.rep.size
  let mut crit : Array Bool := Array.replicate n false
  let mut tight : Array Bool := Array.replicate n false
  let mut why : Array Nat := Array.replicate 6 0
  let mut openDisj : Std.HashMap Nat Nat := {}
  let mark := fun (crit : Array Bool) (why : Array Nat) (v k : Nat) =>
    if crit.getD v false then (crit, why) else (crit.set! v true, why.modify k (· + 1))
  -- Tight at-most restrictions first (used by the upward rules).
  for v in [0:n] do
    for j in st.labelList.getD v #[] do
      if let .max m s d := nodeAt j then
        let k := mergeCandidates c ix st v s d
        if k == m then tight := tight.set! v true
        if k > m then (crit, why) := mark crit why v 2
  for v in [0:n] do
    let lab := st.labels.getD v {}
    for j in st.labelList.getD v #[] do
      match nodeAt j with
      | .disj l r =>
        if !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
          (crit, why) := mark crit why v 0
          openDisj := openDisj.alter j (fun o => some (o.getD 0 + 1))
      | .all ρ' g =>
        for (ρ, w) in st.out.getD v #[] do
          if roleSub ρ ρ' && !(st.labels.getD w {}).contains g then (crit, why) := mark crit why v 1
      | .max _ s d =>
        let nd := complementOf d
        for (ρ, w) in st.out.getD v #[] do
          if roleSub ρ s then
            let lw := st.labels.getD w {}
            if !lw.contains d && !(nd.map lw.contains).getD false then (crit, why) := mark crit why v 3
      | .atom _ => (crit, why) := mark crit why v 5
      | _ => pure ()
    -- Upward: an inv(s)-successor with a tight `≤m s.D` that may count or merge `v`.
    for (ρ, w) in st.out.getD v #[] do
      if tight.getD w false then
        for j in st.labelList.getD w #[] do
          if let .max _ s d := nodeAt j then
            if roleSub ρ (ix.inverse.getD s s) then
              let nd := complementOf d
              if lab.contains d || !(nd.map lab.contains).getD false then (crit, why) := mark crit why v 4
  -- Criticality spreads to predecessors.
  let mut stack : List Nat := (List.range n).filter fun v => crit.getD v false
  while !stack.isEmpty do
    let v := stack.head!
    stack := stack.tail!
    for (_, u) in st.inn.getD v #[] do
      if !crit.getD u false then
        crit := crit.set! u true
        stack := u :: stack
  return { state := st, critical := crit, tight, reasons := why, openDisjunctions := openDisj }

/-- Saturate the original named-class signature. Absent positive ids remain visible
    in the report without introducing new axioms into the normalized problem. -/
def run (c : CoreTBox p) (classes : List IRI) : Array (IRI × Option Nat) × Result :=
  let ix := c.index
  let named := classes.toArray.map fun a => (a, c.table.lookup (.lit a true))
  let st := saturate c ix (named.filterMap (·.2))
  (named, status c ix st)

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
  [("role_chains", !p.chains.isEmpty),
   ("role_characteristics", !p.chars.reflexive.isEmpty || !p.chars.irreflexive.isEmpty ||
     !p.chars.asymmetric.isEmpty || !p.chars.disjoint.isEmpty),
   ("data_property_axioms", !p.subData.isEmpty || !p.disjointData.isEmpty ||
     !p.funcData.isEmpty || !p.dataRanges.isEmpty),
   ("keys", !p.keys.isEmpty),
   ("individual_axioms", !p.classAssertions.isEmpty || !p.objAssertions.isEmpty ||
     !p.negObjAssertions.isEmpty || !p.sameInds.isEmpty || !p.diffInds.isEmpty ||
     !p.dataAssertions.isEmpty || !p.negDataAssertions.isEmpty)].filterMap fun (name, omitted) =>
    if omitted then some name else none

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
