import Sabrina.Frontend.Preprocess.Interned
import Sabrina.Calculi.Tableau.SROIQD.Termination.DataCSP

/-!
# Saturation graph state, result, and stateless helpers

Pure data structures and stateless helpers shared between the saturation engine
(`Calculi/Saturation/Graph.lean`, later `Engines/Saturation/Graph.lean`) and the
Kernel checkers (`Kernel/SatCheck.lean`, `Kernel/SaturationCompleteness/*`,
`Kernel/LocalModelCheck/*`, `Kernel/RefutationCheck.lean`).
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

/-- Unboxed structure-of-arrays worklist queue: avoids heap-allocating `(Nat × Nat)` pairs
    on every push/pop during saturation. -/
structure WorkQueue where
  nodes : Array Nat := #[]
  labels : Array Nat := #[]
  deriving Inhabited

@[inline] def WorkQueue.size (q : WorkQueue) : Nat := q.nodes.size
@[inline] def WorkQueue.isEmpty (q : WorkQueue) : Bool := q.nodes.isEmpty
@[inline] def WorkQueue.push (q : WorkQueue) (v i : Nat) : WorkQueue :=
  { nodes := q.nodes.push v, labels := q.labels.push i }
@[noinline] def WorkQueue.append (dst src : WorkQueue) : WorkQueue :=
  if src.nodes.isEmpty then dst
  else { nodes := src.nodes.foldl Array.push dst.nodes
         labels := src.labels.foldl Array.push dst.labels }

/-- Unboxed structure-of-arrays path worklist queue: avoids heap-allocating `(Nat × Nat × Nat)`
    triples on every push/pop during role-chain saturation. -/
structure PathQueue where
  nodes : Array Nat := #[]
  states : Array Nat := #[]
  queries : Array Nat := #[]
  deriving Inhabited

@[inline] def PathQueue.size (q : PathQueue) : Nat := q.nodes.size
@[inline] def PathQueue.isEmpty (q : PathQueue) : Bool := q.nodes.isEmpty
@[inline] def PathQueue.push (q : PathQueue) (v s f : Nat) : PathQueue :=
  { nodes := q.nodes.push v, states := q.states.push s, queries := q.queries.push f }

/-- Stride for packing `(state, query)` into a single unboxed scalar `Nat` (`q * stride + f`)
    in `State.pathFacts`. Supports up to `2^30` (> 1 billion) query IDs and `2^32` states
    within Lean 4's 63-bit immediate `Nat` representation. -/
def pathKeyStride : Nat := 1073741824

@[inline] def packPathKey (q f : Nat) : Nat := q * pathKeyStride + f
@[inline] def unpackPathQ (k : Nat) : Nat := k / pathKeyStride
@[inline] def unpackPathF (k : Nat) : Nat := k % pathKeyStride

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
  nominalWatch : Array (Array Nat) := #[]
  pathFacts : Array (Std.HashSet Nat) := #[]
  pathQueue : PathQueue := {}
  labels : Array (Std.HashSet Nat) := #[]
  labelList : Array (Array Nat) := #[]
  /-- Outgoing existential obligations and incoming `(role, source)` edges. -/
  out : Array (Array WitnessEdge) := #[]
  inn : Array (Array (Nat × Nat)) := #[]
  clashed : Array Bool := #[]
  queue : WorkQueue := {}
  /-- For a disjunct's representative node, the `(node, disjunction id)` pairs to revisit
      when its label grows. -/
  disjWatch : Array (Array (Nat × Nat)) := #[]
  /-- True when the saturation worklist reached a fixpoint within the step budget. -/
  saturated : Bool := false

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

/-- Reflexive-transitive super-properties of a data property (reuses `DataCSP.subDataStar`). -/
def dataSupers (p : Problem) (d : IRI) : List IRI :=
  SROIQD.Termination.subDataStar p.subData d

/-- A data restriction usable as a lower bound: `(property, range, count)`. -/
def dataLower : Concept → Option (IRI × DataRange × Nat)
  | .dataSome dp d => some (dp, d, 1)
  | .dataMin n dp d => some (dp, d, n)
  | .dataValue dp l true => some (dp, .oneOf [l], 1)
  | _ => none

/-- Tail-recursive collection of data restrictions inside positive TBox premises. -/
def collectDataAntecedents (t : Table) : Nat → List Nat → Std.HashSet Nat → Std.HashSet Nat →
    Std.HashSet Nat
  | 0, _, _, out => out
  | _, [], _, out => out
  | fuel + 1, k :: rest, seen, out =>
    if seen.contains k then collectDataAntecedents t fuel rest seen out
    else
      let seen' := seen.insert k
      match t.nodes.getD k .top with
      | .conj l r | .disj l r => collectDataAntecedents t fuel (l :: r :: rest) seen' out
      | .some _ f | .min 1 _ f => collectDataAntecedents t fuel (f :: rest) seen' out
      | .atom (.dataSome ..) | .atom (.dataMin ..) | .atom (.dataValue ..)
      | .atom (.dataAll ..) | .atom (.dataMax ..) =>
        collectDataAntecedents t fuel rest seen' (out.insert k)
      | _ => collectDataAntecedents t fuel rest seen' out

/-- Data restrictions that occur anywhere inside positive TBox premises. -/
def dataAntecedents (c : CoreTBox p) (_ix : CoreTBox.Index) : Array Nat :=
  let t := c.table
  let roots := c.tbox.toList.map Prod.fst
  let fuel := roots.length + 2 * t.nodes.size + 1
  (collectDataAntecedents t fuel roots {} {}).toArray

/-- Precomputed super-property table for data properties appearing on the LHS of `p.subData`: `dataSupers`
    for each of them, from one index of the statements.
    Any property not present as a key has no declared super-properties other than itself. -/
def buildDataSupersMap (p : Problem) : Std.HashMap IRI (List IRI) := Id.run do
  let above : Std.HashMap IRI (List IRI) :=
    p.subData.foldr (fun (r, s) m => m.alter r fun l => some (s :: l.getD [])) {}
  let mut out : Std.HashMap IRI (List IRI) := {}
  for (r, _) in above do
    let mut seen : Std.HashSet IRI := ({} : Std.HashSet IRI).insert r
    let mut sups : Array IRI := #[r]
    let mut i := 0
    while i < sups.size do
      for s in above.getD (sups.getD i r) [] do
        if !seen.contains s then
          seen := seen.insert s
          sups := sups.push s
      i := i + 1
    out := out.insert r sups.toList
  return out

/-- Key a concept's data property if it is a positive data antecedent handled by `dataImplies`. -/
def dataAnteProp : Concept → Option IRI
  | .dataSome dp _ | .dataMin _ dp _ | .dataValue dp _ true => some dp
  | _ => none

def buildDataAnteByProp (t : Table) (dataAnte : Array Nat) : Std.HashMap IRI (Array Nat) :=
  dataAnte.foldl (init := {}) fun m k =>
    match (t.concepts[k]?).bind dataAnteProp with
    | some dp => m.alter dp fun old => some ((old.getD #[]).push k)
    | none => m

/-- Core implication test parameterized by precomputed super-properties `supers` of `low.1`. -/
def dataImpliesWith (supers : List IRI) (low : IRI × DataRange × Nat) (a : Concept) : Option Bool :=
  let (_, range, count) := low
  match a with
  | .dataSome dp d | .dataMin _ dp d =>
    let need := match a with | .dataMin n _ _ => n | _ => 1
    if !supers.contains dp then some false
    else if decide (count ≥ need) && (range == d || d == .datatype literalDatatype) then some true
    else match range with
      | .oneOf [l] =>
        if d.isSROIQD then
          match Datatypes.decodeLiteral l with
          | some v =>
            if SROIQD.Termination.evalDataRange d v then
              if decide (count ≥ need) then some true else none
            else some false
          | none => none
        else none
      | _ => none
  | .dataValue dp l true =>
    if !supers.contains dp then some false
    else if decide (count ≥ 1) && range == .oneOf [l] then some true
    else match range with
      | .oneOf [l'] =>
        match Datatypes.decodeLiteral l', Datatypes.decodeLiteral l with
        | some v', some v => if v' = v then none else some false
        | _, _ => none
      | _ => none
  | _ => none

/-- Whether lower bound `low` on property `q` implies antecedent `a` (`some true`), cannot be
    the reason it holds (`some false`), or leaves it undecided (`none`). Handles equal ranges,
    `rdfs:Literal`, and decoded singleton literals `{l}` against any SROIQD range `d` (including
    integer-interval encodings produced by `encodeWiderData`). -/
def dataImplies (p : Problem) (low : IRI × DataRange × Nat) (a : Concept) : Option Bool :=
  dataImpliesWith (dataSupers p low.1) low a

/-- Data restrictions of a node, as concepts. -/
def isDataConcept : Concept → Bool
  | .dataSome .. | .dataAll .. | .dataValue .. | .dataMin .. | .dataMax .. => true
  | _ => false

/-- Positive data restrictions handled by `dataAnteClosed` (negative forms are routed to `unsupTBox`). -/
def isPosDataConcept : Concept → Bool
  | .dataSome .. | .dataValue _ _ true | .dataMin (_ + 1) _ _ => true
  | _ => false

def nodeData (t : Table) (st : State) (v : Nat) : List Concept :=
  (st.labelList.getD v #[]).toList.filterMap fun j =>
    (t.concepts[j]?).filter isDataConcept

/-- Whether a concept id appearing in a TBox premise is outside the positive premise fragment
    handled by the unravelling lemma (negations, universals, at-most, at-least ≥2, zero min). -/
def isUnsupportedAntecedent (t : Table) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    match t.nodes[i]? with
    | some (.conj l r) | some (.disj l r) =>
      isUnsupportedAntecedent t fuel l || isUnsupportedAntecedent t fuel r
    | some .top | some .bottom | some (.lit _ true) => false
    | some (.some _ f) | some (.min 1 _ f) => isUnsupportedAntecedent t fuel f
    | some (.atom (.nom _ true)) | some (.atom (.self _ true)) => false
    | some (.atom (.dataSome ..)) | some (.atom (.dataValue _ _ true)) => false
    | some (.atom (.dataMin (_ + 1) _ _)) => false
    | _ => true

/-- What the ABox adds to the saturation: the individuals as nominal concepts, and the
    labels assertions put on it (`C(a)` gives `C`; `r(a,b)` gives `∃r.{b}`, equivalent because
    `{a}` has one element; `a = b` gives `{b}` and `{a}`). -/
structure ABoxSeeds where
  individuals : Array Sabrina.OWL2.Individual := #[]
  concepts : List Concept := []
  labels : List (Sabrina.OWL2.Individual × Concept) := []

def aboxSeeds (p : Problem) : ABoxSeeds := Id.run do
  let nom := fun (a : Sabrina.OWL2.Individual) => Concept.nom a true
  let mut inds : Array Sabrina.OWL2.Individual := #[]
  -- Keyed by the individual itself: a `reprStr` key re-quoted the whole IRI for every assertion.
  let mut seen : Std.HashSet Sabrina.OWL2.Individual := {}
  let mut labels : List (Sabrina.OWL2.Individual × Concept) := []
  let addInd := fun (inds : Array Sabrina.OWL2.Individual) (seen : Std.HashSet Sabrina.OWL2.Individual)
      (a : Sabrina.OWL2.Individual) =>
    if seen.contains a then (inds, seen) else (inds.push a, seen.insert a)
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

/-- Merging candidates of `v` for `≤m s.D` (Definition 11): at-least counts and existentials
    along sub-roles of `s` whose filler's node holds `D`. -/
def mergeCandidates {p : Problem} (_c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (v s d : Nat) :
    Nat := Id.run do
  let mut groups : Std.HashMap Nat Nat := {}
  for edge in st.out.getD v #[] do
    if (ix.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
      groups := groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
  let self := if (st.loops.getD v {}).contains s && (st.labels.getD v {}).contains d then 1 else 0
  return groups.toArray.foldl (fun n entry => n + entry.2) self

/-- Does the label contain this concept, if there is one? -/
def containsOpt (lab : Std.HashSet Nat) : Option Nat → Bool
  | some k => lab.contains k
  | none => false

/-- An asserted sub-union discharges the enclosing union. Its own obligation is
    checked separately, so nested unions need no synthetic labels in the graph. -/
def labeledAlternative (t : Table) (lab : Std.HashSet Nat) : Nat → Nat → Bool
  | 0, i => lab.contains i
  | fuel + 1, i =>
    lab.contains i || match t.nodes[i]? with
    | some (.disj l r) => labeledAlternative t lab fuel l || labeledAlternative t lab fuel r
    | _ => false

/-- Over-approximating search: does some positive subterm of `a` (through `⊓`, `⊔`, `∃` and
    `≥1` fillers) satisfy `pred`? Returns `true` when `fuel` runs out, so a `false` answer is
    exact. -/
def posSubAny (t : Table) (pred : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, a =>
    pred a || match t.nodes.getD a .top with
      | .conj l r | .disj l r => posSubAny t pred fuel l || posSubAny t pred fuel r
      | .some _ f => posSubAny t pred fuel f
      | .min 1 _ f => posSubAny t pred fuel f
      | _ => false

/-- `Self` restrictions that are unsafe over a non-simple (chain-affected) role: a negative
    `¬∃r.Self` anywhere, or a positive `∃r.Self` occurring positively in a TBox premise. -/
def selfCharAffected {p : Problem} (c : CoreTBox p) (aff : Nat → Bool) : Bool :=
  let t := c.table
  (List.range t.concepts.size).any (fun k => match c.concept k with
    | .self r false => (t.lookupRole r).any aff
    | _ => false) ||
  c.tbox.any fun e => posSubAny t (fun k => match c.concept k with
    | .self r true => (t.lookupRole r).any aff
    | _ => false) (t.nodes.size + 1) e.1

end Sabrina.OWL2.SatGraph
