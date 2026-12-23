import Std.Data.HashSet
import Std.Data.HashMap
import Std.Data.DHashMap
import Sabrina.Frontend.Preprocess.PackedIndex
import Sabrina.Calculi.Tableau.SROIQD.Branch
import Sabrina.Semantics.SROIQD.ConceptHash
import Proofs.Calculi.Tableau.SROIQD.Branch
import Proofs.Calculi.Tableau.SROIQD.Model
import Proofs.Semantics.SROIQD.Semantics

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole InclusionVerdict)
open Sabrina.RoleChains (Graph)
open Sabrina.OWL2.Datatypes (Value FloatVal DateTimeVal datatypeMap decodeLiteral samplePattern)
open Sabrina.OWL2.DataRanges (compile compileSolvedRange SolvedRange)

structure Transition (p : Problem) (s : Branch) where
  branches : List Branch
  preserves : s.Sat p → ∃ t ∈ branches, t.Sat p

def deterministic {p : Problem} {s : Branch} (t : Branch)
    (h : s.Sat p → t.Sat p) : Transition p s :=
  ⟨[t], fun hs => ⟨t, List.mem_singleton.mpr rfl, h hs⟩⟩

def close {p : Problem} {s : Branch} (h : ¬ s.Sat p) : Transition p s :=
  ⟨[], fun hs => (h hs).elim⟩

def add {p : Problem} {s : Branch} (x : Nat) (c : Concept)
    (h : ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env x) c) : Transition p s :=
  deterministic (s.add x c) fun ⟨i, hm, env, hs⟩ =>
    ⟨i, hm, env, Branch.add_realizes hs (h i env hm hs)⟩

def select {p : Problem} {s : Branch} (x : Nat) (a b : Concept)
    (h : ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env x) a ∨ holds i (env x) b) : Transition p s :=
  ⟨[s.add x a, s.add x b], fun ⟨i, hm, env, hs⟩ => by
    rcases h i env hm hs with ha | hb
    · exact ⟨s.add x a, by simp, i, hm, env, Branch.add_realizes hs ha⟩
    · exact ⟨s.add x b, by simp, i, hm, env, Branch.add_realizes hs hb⟩⟩

def addEdge {p : Problem} {s : Branch} (r : OrientedRole) (x y : Nat)
    (h : ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holdsOriented i r (env x) (env y)) : Transition p s :=
  deterministic (s.addOriented r x y) fun ⟨i, hm, env, hs⟩ =>
    ⟨i, hm, env, Branch.addOriented_realizes hs (h i env hm hs)⟩

def addMany {p : Problem} {s : Branch}
    (items : List { xc : Nat × Concept // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env xc.1) xc.2 }) : Transition p s :=
  let newLabels := items.map Subtype.val
  deterministic { s with labels := newLabels ++ s.labels }
    fun ⟨i, hm, env, hs⟩ =>
      ⟨i, hm, env,
        ⟨fun x c hmem =>
          (List.mem_append.mp hmem).elim
            (fun hnew => by
              obtain ⟨⟨⟨x', c'⟩, hpf⟩, _, heq⟩ := List.mem_map.mp hnew
              cases heq; exact hpf i env hm hs)
            (hs.labels x c),
         hs.edges, hs.negEdges, hs.unequal, hs.noms, hs.anons, hs.dataEdges, hs.negDataEdges, hs.dataConstraints⟩⟩

def addManyEdges {p : Problem} {s : Branch}
    (items : List { e : OrientedRole × Nat × Nat // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holdsOriented i e.1 (env e.2.1) (env e.2.2) }) : Transition p s :=
  let newEdges := items.map fun ⟨(r, x, y), _⟩ => if r.2 then (r.1, y, x) else (r.1, x, y)
  deterministic { s with edges := newEdges ++ s.edges }
    fun ⟨i, hm, env, hs⟩ =>
      ⟨i, hm, env,
        ⟨hs.labels,
         fun r x y hmem =>
          (List.mem_append.mp hmem).elim
            (fun hnew => by
              obtain ⟨⟨⟨⟨rn, dir⟩, a, b⟩, hpf⟩, _, heq⟩ := List.mem_map.mp hnew
              cases dir with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
                rcases heq with ⟨rfl, rfl, rfl⟩
                exact hpf i env hm hs
              | true =>
                simp only [↓reduceIte, Prod.mk.injEq] at heq
                rcases heq with ⟨rfl, rfl, rfl⟩
                exact hpf i env hm hs)
            (hs.edges r x y),
         hs.negEdges, hs.unequal, hs.noms, hs.anons, hs.dataEdges, hs.negDataEdges, hs.dataConstraints⟩⟩

private def addManyDataConstraints {p : Problem} {s : Branch}
    (items : List { item : Nat × IRI × DataRange // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → ∀ y, i.dataProperties item.2.1 (env item.1) y → dataHolds i y item.2.2 }) :
    Transition p s :=
  let newDCs := items.map Subtype.val
  deterministic { s with dataConstraints := newDCs ++ s.dataConstraints }
    fun ⟨i, hm, env, hs⟩ =>
      ⟨i, hm, env,
        ⟨hs.labels, hs.edges, hs.negEdges, hs.unequal, hs.noms, hs.anons, hs.dataEdges, hs.negDataEdges,
         fun x dp d hmem =>
          (List.mem_append.mp hmem).elim
            (fun hnew => by
              obtain ⟨⟨⟨x', dp', d'⟩, hpf⟩, _, heq⟩ := List.mem_map.mp hnew
              cases heq; exact hpf i env hm hs)
            (hs.dataConstraints x dp d)⟩⟩

private def addManyDataEdges {p : Problem} {s : Branch}
    (items : List { item : IRI × Nat × Value // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → i.dataProperties item.1 (env item.2.1) (i.embedValue item.2.2) }) :
    Transition p s :=
  let newDEs := items.map Subtype.val
  deterministic { s with dataEdges := newDEs ++ s.dataEdges }
    fun ⟨i, hm, env, hs⟩ =>
      ⟨i, hm, env,
        ⟨hs.labels, hs.edges, hs.negEdges, hs.unequal, hs.noms, hs.anons,
         fun dp x v hmem =>
          (List.mem_append.mp hmem).elim
            (fun hnew => by
              obtain ⟨⟨⟨dp', x', v'⟩, hpf⟩, _, heq⟩ := List.mem_map.mp hnew
              cases heq; exact hpf i env hm hs)
            (hs.dataEdges dp x v),
         hs.negDataEdges, hs.dataConstraints⟩⟩

def allocateManySome {p : Problem} {s : Branch}
    (items : List { item : Nat × OrientedRole × Concept // (item.1, .some item.2.1 item.2.2) ∈ s.labels }) :
    Transition p s :=
  deterministic (s.allocateManySome (items.map Subtype.val)) fun ⟨i, hm, env, hs⟩ =>
    let ⟨env', hh⟩ := Branch.allocateManySome_sound hs (items.map Subtype.val) fun item hmem => by
      obtain ⟨⟨it, hpf⟩, _, rfl⟩ := List.mem_map.mp hmem
      exact hpf
    ⟨i, hm, env', hh⟩

def indKey : Individual → String × String
  | .named a => ("", a)
  | .anonymous d l => (d, l)

local instance instHashableDataRange_Transitions : Hashable DataRange := ⟨hashDataRange⟩

local instance instHashableConcept_Transitions : Hashable Concept := ⟨hashConcept⟩

local instance instLawfulHashableDataRange_Transitions : LawfulHashable DataRange := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

local instance instLawfulHashableConcept_Transitions : LawfulHashable Concept := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

private theorem holdsOriented_of_edge_mem {s : Branch} {i : Interpretation datatypeMap}
    {env : Nat → i.Object} (hs : s.Realizes i env) {r : OrientedRole} {x y : Nat}
    (h : (if r.2 then (r.1, y, x) else (r.1, x, y)) ∈ s.edges) :
    holdsOriented i r (env x) (env y) := by
  rcases r with ⟨rn, _ | _⟩
  · exact hs.edges rn x y h
  · exact hs.edges rn y x h

structure LabelStore (labels : List (Nat × Concept)) where
  map : PackedIndex Nat Concept
  sound : ∀ xc : Nat × Concept, map.containsAt xc.1 xc.2 = true → xc ∈ labels

private def LabelStore.addAll {labels : List (Nat × Concept)}
    (init : PackedIndex Nat Concept)
    (hinit : ∀ y : Nat × Concept, init.containsAt y.1 y.2 = true → y ∈ labels) :
    (rem : List (Nat × Concept)) → (∀ x ∈ rem, x ∈ labels) → LabelStore labels
  | [], _ => ⟨init, hinit⟩
  | x :: xs, hsub =>
    LabelStore.addAll (init.insert x.1 x.2)
      (fun y hy => by
        rw [PackedIndex.contains_insert] at hy
        rcases Bool.or_eq_true_iff.mp hy with heq | hmem
        · have hxy : y = x := beq_iff_eq.mp (show (y == x) = true from heq)
          exact hxy ▸ hsub x (List.mem_cons_self ..)
        · exact hinit y hmem)
      xs (fun z hz => hsub z (List.mem_cons_of_mem _ hz))

private def LabelStore.build (labels : List (Nat × Concept)) : LabelStore labels :=
  LabelStore.addAll (PackedIndex.empty labels.length)
    (fun _ h => by simp at h) labels (fun _ hx => hx)

def LabelStore.extend {oldLabels newLabels : List (Nat × Concept)}
    (st : LabelStore oldLabels) (added : List (Nat × Concept))
    (hOld : ∀ xc ∈ oldLabels, xc ∈ newLabels)
    (hAdded : ∀ xc ∈ added, xc ∈ newLabels) : LabelStore newLabels :=
  LabelStore.addAll st.map (fun y hy => hOld y (st.sound y hy)) added hAdded

def LabelStore.extendSuffix {oldLabels newLabels : List (Nat × Concept)}
    (st : LabelStore oldLabels) (h : oldLabels <:+ newLabels) : LabelStore newLabels :=
  let added := newLabels.take (newLabels.length - oldLabels.length)
  st.extend added (fun _ hx => h.subset hx)
    (fun _ hx => List.mem_of_mem_take hx)

def LabelStore.mem? {labels : List (Nat × Concept)} (st : LabelStore labels)
    (xc : Nat × Concept) : Option (PLift (xc ∈ labels)) :=
  if h : st.map.containsAt xc.1 xc.2 then some ⟨st.sound xc h⟩ else none

def LabelStore.knownProof {s : Branch} (st : LabelStore s.labels) (x : Nat) :
    (c : Concept) → Option (PLift (∀ (i : Interpretation datatypeMap) (env : Nat → i.Object), s.Realizes i env → holds i (env x) c))
  | .top => some ⟨fun _ _ _ => trivial⟩
  | c => (st.mem? (x, c)).map fun ⟨h⟩ => ⟨fun _ _ hs => hs.labels x c h⟩

def LabelStore.fastKnown {labels : List (Nat × Concept)} (st : LabelStore labels) (x : Nat) :
    Concept → Bool
  | .top => true
  | c => st.map.containsAt x c

def LabelStore.knownNodes {labels : List (Nat × Concept)} (st : LabelStore labels) :
    Concept → Nat → Bool
  | .top => fun _ => true
  | c => st.map.lookup c

structure EdgeIndex (edges : List (IRI × Nat × Nat)) where
  edgeMap : Std.DHashMap (IRI × Nat × Nat) (fun e => PLift (e ∈ edges))
  outAdj : Std.HashMap (IRI × Nat) (List Nat)
  inAdj : Std.HashMap (IRI × Nat) (List Nat)
  inEdgesByTarget : Std.HashMap Nat (List (OrientedRole × Nat))
  edgesByRole : Std.HashMap IRI (List (Nat × Nat))
  roleSources : Std.HashMap OrientedRole (List Nat)
  edgeNodes : Array Nat

def EdgeIndex.adj {edges : List (IRI × Nat × Nat)} (eidx : EdgeIndex edges)
    (r : OrientedRole) (x : Nat) : List Nat :=
  if r.2 then eidx.inAdj.getD (r.1, x) [] else eidx.outAdj.getD (r.1, x) []

def EdgeIndex.edgeProof {s : Branch} (eidx : EdgeIndex s.edges) (r : OrientedRole) (x y : Nat) :
    Option (PLift (∀ (i : Interpretation datatypeMap) (env : Nat → i.Object), s.Realizes i env → holdsOriented i r (env x) (env y))) :=
  (eidx.edgeMap.get? (if r.2 then (r.1, y, x) else (r.1, x, y))).map fun ⟨h⟩ =>
    ⟨fun _ _ hs => holdsOriented_of_edge_mem hs h⟩

def buildEdgeIndex (edges : List (IRI × Nat × Nat)) : EdgeIndex edges := Id.run do
  let mut nodeSet : Std.HashSet Nat := {}
  let mut edgeNodes : Array Nat := #[]
  let mut edgeMap : Std.DHashMap (IRI × Nat × Nat) (fun e => PLift (e ∈ edges)) := {}
  let mut outAdj : Std.HashMap (IRI × Nat) (List Nat) := {}
  let mut inAdj : Std.HashMap (IRI × Nat) (List Nat) := {}
  let mut inEdgesByTarget : Std.HashMap Nat (List (OrientedRole × Nat)) := {}
  let mut edgesByRole : Std.HashMap IRI (List (Nat × Nat)) := {}
  let mut roleSources : Std.HashMap OrientedRole (List Nat) := {}
  for ⟨(r, x, y), hmem⟩ in edges.attach do
    if !nodeSet.contains x then nodeSet := nodeSet.insert x; edgeNodes := edgeNodes.push x
    if !nodeSet.contains y then nodeSet := nodeSet.insert y; edgeNodes := edgeNodes.push y
    if !edgeMap.contains (r, x, y) then
      edgeMap := edgeMap.insert (r, x, y) ⟨hmem⟩
      outAdj := outAdj.insert (r, x) (y :: outAdj.getD (r, x) [])
      inAdj := inAdj.insert (r, y) (x :: inAdj.getD (r, y) [])
      inEdgesByTarget := inEdgesByTarget.insert y (((r, false), x) :: inEdgesByTarget.getD y [])
      inEdgesByTarget := inEdgesByTarget.insert x (((r, true), y) :: inEdgesByTarget.getD x [])
      edgesByRole := edgesByRole.insert r ((x, y) :: edgesByRole.getD r [])
      roleSources := roleSources.insert (r, false) (x :: roleSources.getD (r, false) [])
      roleSources := roleSources.insert (r, true) (y :: roleSources.getD (r, true) [])
  return { edgeMap, outAdj, inAdj, inEdgesByTarget, edgesByRole, roleSources, edgeNodes }

structure BranchIndex (s : Branch) where
  nodes : List Nat
  nodeSet : Std.HashSet Nat
  labels : LabelStore s.labels
  expandedSet : Std.HashSet (Nat × Concept)
  eidx : EdgeIndex s.edges
  someLabelNodes : Std.HashMap OrientedRole (List Nat)
  classNodes : Std.HashMap IRI (List Nat)
  negClassNodes : Std.HashMap IRI (List Nat)
  nomNodes : Std.HashMap (String × String) (List Nat)
  nomBinding : Std.HashMap IRI (List Nat)
  anonBinding : Std.HashMap (String × String) (List Nat)
  dataSources : Std.HashMap IRI (List Nat)
  dataTouchNodes : Std.HashMap IRI (List Nat)
  dataByPropNode : Std.HashMap (IRI × Nat) (List Value)
  dataEdgesByPropNode : Std.HashMap (IRI × Nat) (List { d : IRI × Nat × Value // d ∈ s.dataEdges })
  dataConstraintByNodeProp : Std.HashMap (Nat × IRI) (List DataRange)
  dataCardLabels : List (Nat × Concept)
  hasSelfLabel : Bool

def buildBranchIndexWith (s : Branch) (edgeIdx? : Option (EdgeIndex s.edges) := none)
    (labelIdx? : Option (LabelStore s.labels) := none) : BranchIndex s := Id.run do
  let labels := match labelIdx? with
    | some labels => labels
    | none => LabelStore.build s.labels
  let mut nodeSet : Std.HashSet Nat := {}
  let mut nodeArr : Array Nat := #[]
  let mut seenLabel : Std.HashSet (Nat × Concept) := {}
  let mut expandedSet : Std.HashSet (Nat × Concept) := {}
  let mut classNodes : Std.HashMap IRI (List Nat) := {}
  let mut negClassNodes : Std.HashMap IRI (List Nat) := {}
  let mut nomNodes : Std.HashMap (String × String) (List Nat) := {}
  let mut someLabelNodes : Std.HashMap OrientedRole (List Nat) := {}
  let mut dataTouchNodes : Std.HashMap IRI (List Nat) := {}
  let mut dataCardLabels : List (Nat × Concept) := []
  let mut hasSelfLabel := false
  for p in s.expanded do
    expandedSet := expandedSet.insert p
  for (x, c) in s.labels do
    if !nodeSet.contains x then
      nodeSet := nodeSet.insert x
      nodeArr := nodeArr.push x
    if !seenLabel.contains (x, c) then
      seenLabel := seenLabel.insert (x, c)
      match c with
      | .lit cls true => classNodes := classNodes.insert cls (x :: classNodes.getD cls [])
      | .lit cls false => negClassNodes := negClassNodes.insert cls (x :: negClassNodes.getD cls [])
      | .nom ind true =>
        let k := indKey ind
        nomNodes := nomNodes.insert k (x :: nomNodes.getD k [])
      | .some r _ => someLabelNodes := someLabelNodes.insert r (x :: someLabelNodes.getD r [])
      | .self _ _ => hasSelfLabel := true
      | .dataSome dp _ | .dataMin _ dp _ =>
        dataCardLabels := (x, c) :: dataCardLabels
        dataTouchNodes := dataTouchNodes.insert dp (x :: dataTouchNodes.getD dp [])
      | .dataMax _ _ _ => dataCardLabels := (x, c) :: dataCardLabels
      | _ => pure ()
  let eidx := match edgeIdx? with
    | some e => e
    | none => buildEdgeIndex s.edges
  for n in eidx.edgeNodes do
    if !nodeSet.contains n then nodeSet := nodeSet.insert n; nodeArr := nodeArr.push n
  for (_, x, y) in s.negEdges do
    if !nodeSet.contains x then nodeSet := nodeSet.insert x; nodeArr := nodeArr.push x
    if !nodeSet.contains y then nodeSet := nodeSet.insert y; nodeArr := nodeArr.push y
  for (x, y) in s.unequal do
    if !nodeSet.contains x then nodeSet := nodeSet.insert x; nodeArr := nodeArr.push x
    if !nodeSet.contains y then nodeSet := nodeSet.insert y; nodeArr := nodeArr.push y
  let mut nomBinding : Std.HashMap IRI (List Nat) := {}
  for (a, x) in s.noms do
    if !nodeSet.contains x then nodeSet := nodeSet.insert x; nodeArr := nodeArr.push x
    nomBinding := nomBinding.insert a (x :: nomBinding.getD a [])
  let mut anonBinding : Std.HashMap (String × String) (List Nat) := {}
  for (k, x) in s.anons do
    if !nodeSet.contains x then nodeSet := nodeSet.insert x; nodeArr := nodeArr.push x
    anonBinding := anonBinding.insert k (x :: anonBinding.getD k [])
  let mut dataSources : Std.HashMap IRI (List Nat) := {}
  let mut dataByPropNode : Std.HashMap (IRI × Nat) (List Value) := {}
  let mut dataEdgesByPropNode : Std.HashMap (IRI × Nat) (List { d : IRI × Nat × Value // d ∈ s.dataEdges }) := {}
  for ⟨(dp, x, v), hmem⟩ in s.dataEdges.attach do
    if !nodeSet.contains x then nodeSet := nodeSet.insert x; nodeArr := nodeArr.push x
    dataSources := dataSources.insert dp (x :: dataSources.getD dp [])
    dataTouchNodes := dataTouchNodes.insert dp (x :: dataTouchNodes.getD dp [])
    dataByPropNode := dataByPropNode.insert (dp, x) (v :: dataByPropNode.getD (dp, x) [])
    dataEdgesByPropNode := dataEdgesByPropNode.insert (dp, x) (⟨(dp, x, v), hmem⟩ :: dataEdgesByPropNode.getD (dp, x) [])
  for (_, x, _) in s.negDataEdges do
    if !nodeSet.contains x then nodeSet := nodeSet.insert x; nodeArr := nodeArr.push x
  let mut dataConstraintByNodeProp : Std.HashMap (Nat × IRI) (List DataRange) := {}
  for (x, dp, d) in s.dataConstraints do
    if !nodeSet.contains x then nodeSet := nodeSet.insert x; nodeArr := nodeArr.push x
    dataConstraintByNodeProp := dataConstraintByNodeProp.insert (x, dp) (d :: dataConstraintByNodeProp.getD (x, dp) [])
  return {
    nodes := nodeArr.toList
    nodeSet
    labels, expandedSet, eidx,
    someLabelNodes, classNodes, negClassNodes, nomNodes,
    nomBinding, anonBinding, dataSources, dataTouchNodes, dataByPropNode, dataEdgesByPropNode,
    dataConstraintByNodeProp, dataCardLabels, hasSelfLabel
  }

def buildBranchIndex (s : Branch) : BranchIndex s := buildBranchIndexWith s none

/-- List equality that usually stops at pointer equality: unchanged branch fields are
    shared between a branch and its child. A macro rather than a polymorphic function, so that
    `withPtrEq` is used at the concrete element type, which the compiler checks holds no types. -/
local macro "sameList% " a:term:max b:term:max : term =>
  `(@decide ($a = $b) (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) $a $b fun _ => inferInstance))

/-- Index a child branch from its parent's index after a label-only step: only the added
    labels are indexed. The other branch fields must be unchanged (checked, usually by
    pointer); otherwise the child is indexed from scratch. On large ABoxes this replaces
    an O(labels) rebuild, with IRI hashing, on every search step. -/
def extendBranchIndex {s : Branch} (old : BranchIndex s) (b : Branch)
    (hEdges : b.edges = s.edges) (hl : s.labels <:+ b.labels) : BranchIndex b :=
  let labels := old.labels.extendSuffix hl
  let eidx : EdgeIndex b.edges := hEdges ▸ old.eidx
  match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) b.dataEdges s.dataEdges (fun _ => inferInstance) with
  | isTrue hdEq =>
    if sameList% b.negEdges s.negEdges && sameList% b.unequal s.unequal && sameList% b.noms s.noms &&
        sameList% b.anons s.anons && sameList% b.negDataEdges s.negDataEdges &&
        sameList% b.dataConstraints s.dataConstraints then Id.run do
      let added := b.labels.take (b.labels.length - s.labels.length)
      let mut nodeSet := old.nodeSet
      let mut newNodes : Array Nat := #[]
      let mut seen : Std.HashSet (Nat × Concept) := {}
      let mut classNodes := old.classNodes
      let mut negClassNodes := old.negClassNodes
      let mut nomNodes := old.nomNodes
      let mut someLabelNodes := old.someLabelNodes
      let mut dataTouchNodes := old.dataTouchNodes
      let mut dataCardLabels := old.dataCardLabels
      let mut hasSelfLabel := old.hasSelfLabel
      for (x, c) in added do
        if !nodeSet.contains x then
          nodeSet := nodeSet.insert x
          newNodes := newNodes.push x
        if !old.labels.fastKnown x c && !seen.contains (x, c) then
          seen := seen.insert (x, c)
          match c with
          | .lit cls true => classNodes := classNodes.insert cls (x :: classNodes.getD cls [])
          | .lit cls false => negClassNodes := negClassNodes.insert cls (x :: negClassNodes.getD cls [])
          | .nom ind true =>
            let k := indKey ind
            nomNodes := nomNodes.insert k (x :: nomNodes.getD k [])
          | .some r _ => someLabelNodes := someLabelNodes.insert r (x :: someLabelNodes.getD r [])
          | .self _ _ => hasSelfLabel := true
          | .dataSome dp _ | .dataMin _ dp _ =>
            dataCardLabels := (x, c) :: dataCardLabels
            dataTouchNodes := dataTouchNodes.insert dp (x :: dataTouchNodes.getD dp [])
          | .dataMax _ _ _ => dataCardLabels := (x, c) :: dataCardLabels
          | _ => pure ()
      let expandedSet := if sameList% b.expanded s.expanded then old.expandedSet
        else b.expanded.foldl (fun acc q => acc.insert q) {}
      return {
        nodes := if newNodes.isEmpty then old.nodes else old.nodes ++ newNodes.toList
        nodeSet, labels, expandedSet, eidx, someLabelNodes, classNodes, negClassNodes, nomNodes
        nomBinding := old.nomBinding
        anonBinding := old.anonBinding
        dataSources := old.dataSources
        dataTouchNodes
        dataByPropNode := old.dataByPropNode
        dataEdgesByPropNode := hdEq ▸ old.dataEdgesByPropNode
        dataConstraintByNodeProp := old.dataConstraintByNodeProp
        dataCardLabels, hasSelfLabel }
    else buildBranchIndexWith b (some eidx) (some labels)
  | isFalse _ => buildBranchIndexWith b (some eidx) (some labels)

private inductive AnchorKey where
  | cls (c : IRI)
  | role (r : OrientedRole)
  | nom (k : String × String)
  | data (dp : IRI)

private def gciAnchorKey : Concept → Option AnchorKey
  | .nom a true => some (.nom (indKey a))
  | .lit c true => some (.cls c)
  | .some r _ => some (.role r)
  | .dataSome dp _ => some (.data dp)
  | .conj a b => gciAnchorKey a <|> gciAnchorKey b
  | _ => none

structure StaticIndex (p : Problem) where
  disjMap : Std.HashMap IRI (List { pr : IRI × Inclusion // pr.2 ∈ p.tbox })
  tboxBySup : Std.HashMap Concept (List { q : Inclusion // q ∈ p.tbox })
  topAllGCIs : List { pr : Inclusion × OrientedRole × Concept // pr.1 ∈ p.tbox ∧ pr.1.sub = .top ∧ pr.1.sup = .all pr.2.1 pr.2.2 }
  topMaxGCIs : List { pr : Inclusion × Nat × OrientedRole × Concept // pr.1 ∈ p.tbox ∧ pr.1.sub = .top ∧ pr.1.sup = .max pr.2.1 pr.2.2.1 pr.2.2.2 }
  topOtherGCIs : List { q : Inclusion // q ∈ p.tbox ∧ q.sub = .top }
  classGCIs : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox })
  roleGCIs : Std.HashMap OrientedRole (List { q : Inclusion // q ∈ p.tbox })
  nomGCIs : Std.HashMap (String × String) (List { q : Inclusion // q ∈ p.tbox })
  dataGCIs : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox })
  unanchoredGCIs : List { q : Inclusion // q ∈ p.tbox }
  /-- Search order: create existential successors before splitting disjunctions. -/
  succFirst : Bool := false

def buildStaticIndex (p : Problem) : StaticIndex p := Id.run do
  let mut disjMap : Std.HashMap IRI (List { pr : IRI × Inclusion // pr.2 ∈ p.tbox }) := {}
  let mut tboxBySup : Std.HashMap Concept (List { q : Inclusion // q ∈ p.tbox }) := {}
  let mut topAllGCIs : List { pr : Inclusion × OrientedRole × Concept // pr.1 ∈ p.tbox ∧ pr.1.sub = .top ∧ pr.1.sup = .all pr.2.1 pr.2.2 } := []
  let mut topMaxGCIs : List { pr : Inclusion × Nat × OrientedRole × Concept // pr.1 ∈ p.tbox ∧ pr.1.sub = .top ∧ pr.1.sup = .max pr.2.1 pr.2.2.1 pr.2.2.2 } := []
  let mut topOtherGCIs : List { q : Inclusion // q ∈ p.tbox ∧ q.sub = .top } := []
  let mut classGCIs : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox }) := {}
  let mut roleGCIs : Std.HashMap OrientedRole (List { q : Inclusion // q ∈ p.tbox }) := {}
  let mut nomGCIs : Std.HashMap (String × String) (List { q : Inclusion // q ∈ p.tbox }) := {}
  let mut dataGCIs : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox }) := {}
  let mut unanchoredGCIs : List { q : Inclusion // q ∈ p.tbox } := []
  for ⟨q, hq⟩ in p.tbox.attach do
    tboxBySup := tboxBySup.insert q.sup (⟨q, hq⟩ :: tboxBySup.getD q.sup [])
    if q.sup == .bottom then
      match q.sub with
      | .conj (.lit a true) (.lit b true) =>
        disjMap := disjMap.insert a (⟨(b, q), hq⟩ :: disjMap.getD a [])
        disjMap := disjMap.insert b (⟨(a, q), hq⟩ :: disjMap.getD b [])
      | _ => pure ()
    if hsub : q.sub = .top then
      match hsup : q.sup with
      | .all r body => topAllGCIs := ⟨(q, r, body), hq, hsub, hsup⟩ :: topAllGCIs
      | .max n r body => topMaxGCIs := ⟨(q, n, r, body), hq, hsub, hsup⟩ :: topMaxGCIs
      | _ => topOtherGCIs := ⟨q, hq, hsub⟩ :: topOtherGCIs
    else
      match gciAnchorKey q.sub with
      | some (.cls c) => classGCIs := classGCIs.insert c (⟨q, hq⟩ :: classGCIs.getD c [])
      | some (.role r) => roleGCIs := roleGCIs.insert r (⟨q, hq⟩ :: roleGCIs.getD r [])
      | some (.nom k) => nomGCIs := nomGCIs.insert k (⟨q, hq⟩ :: nomGCIs.getD k [])
      | some (.data dp) => dataGCIs := dataGCIs.insert dp (⟨q, hq⟩ :: dataGCIs.getD dp [])
      | none => unanchoredGCIs := ⟨q, hq⟩ :: unanchoredGCIs
  return { disjMap, tboxBySup, topAllGCIs, topMaxGCIs, topOtherGCIs,
           classGCIs, roleGCIs, nomGCIs, dataGCIs, unanchoredGCIs }

def BranchIndex.fastKnown {s : Branch} (idx : BranchIndex s) (x : Nat) : Concept → Bool :=
  idx.labels.fastKnown x

def BranchIndex.knownProof {s : Branch} (idx : BranchIndex s) (x : Nat) (c : Concept) :
    Option (PLift (∀ (i : Interpretation datatypeMap) (env : Nat → i.Object), s.Realizes i env → holds i (env x) c)) :=
  idx.labels.knownProof x c

def BranchIndex.fastEdge {s : Branch} (idx : BranchIndex s) (r : OrientedRole) (x y : Nat) : Bool :=
  if r.2 then idx.eidx.edgeMap.contains (r.1, y, x) else idx.eidx.edgeMap.contains (r.1, x, y)

def BranchIndex.edgeProof {s : Branch} (idx : BranchIndex s) (r : OrientedRole) (x y : Nat) :
    Option (PLift (∀ (i : Interpretation datatypeMap) (env : Nat → i.Object), s.Realizes i env → holdsOriented i r (env x) (env y))) :=
  idx.eidx.edgeProof r x y

def BranchIndex.adj {s : Branch} (idx : BranchIndex s) (r : OrientedRole) (x : Nat) : List Nat :=
  idx.eidx.adj r x

def fastNodeCount (s : Branch) : Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  for n in s.support do
    seen := seen.insert n
  return seen.size

def inequalityClash (p : Problem) (s : Branch) : Option (Transition p s) :=
  s.unequal.attach.findSome? fun ⟨⟨x, y⟩, h⟩ =>
    if he : x = y then some (close fun ⟨_, _, env, hs⟩ => hs.unequal x y h (congrArg env he))
    else none

def labelClash (p : Problem) (s : Branch) (idx : BranchIndex s) : Option (Transition p s) :=
  s.labels.attach.findSome? fun ⟨⟨x, c⟩, h⟩ =>
    if hc : c = .bottom then
      some (close fun ⟨i, _, env, hs⟩ => by
        have he := hs.labels x c h
        rw [hc] at he; exact he)
    else match idx.knownProof x c.dual with
      | some ⟨hd⟩ =>
        some (close fun ⟨i, _, env, hs⟩ =>
          (holds_dual i (env x) c).mp (hd i env hs) (hs.labels x c h))
      | none => none

def negEdgeClash (p : Problem) (s : Branch) (idx : BranchIndex s) : Option (Transition p s) :=
  s.negEdges.attach.findSome? fun ⟨⟨r, x, y⟩, h⟩ =>
    match idx.edgeProof (r, false) x y with
    | some ⟨he⟩ =>
      some (close fun ⟨i, _, env, hs⟩ => hs.negEdges r x y h (he i env hs))
    | none => none

/-- Every currently forced merge of named individuals in one transition. Each pair's
    equality is proved on `s` (a label `{a}` at `x` and the binding `a ↦ y`); the fold keeps
    a renaming `mv` with `env (mv n) = env n`, so the equality still holds between the moved
    nodes. On ABoxes with many `SameIndividual` axioms this replaces one full branch
    rewrite and index rebuild per pair. -/
def batchNominalMerge (p : Problem) (s : Branch) : Option (Transition p s) := Id.run do
  let mut binds : Std.HashMap IRI (List { q : IRI × Nat // q ∈ s.noms }) := {}
  for ⟨q, hq⟩ in s.noms.attach do
    binds := binds.insert q.1 (⟨q, hq⟩ :: binds.getD q.1 [])
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut pairs : List { xy : Nat × Nat // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      s.Realizes i env → env xy.1 = env xy.2 } := []
  for ⟨(x, c), hmem⟩ in s.labels.attach do
    match c, hmem with
    | .nom (.named a) true, hmem =>
      for ⟨(b, y), hn⟩ in binds.getD a [] do
        if hab : a = b then
          if x != y && !seen.contains (min x y, max x y) then
            seen := seen.insert (min x y, max x y)
            pairs := ⟨(x, y), fun i env hs =>
              (hs.labels x (.nom (.named a) true) hmem).trans (hab ▸ hs.noms b y hn).symm⟩ :: pairs
    | _, _ => pure ()
  if pairs.length < 2 then return none
  let init : { st : Branch × (Nat → Nat) // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      s.Realizes i env → st.1.Realizes i env ∧ ∀ n, env (st.2 n) = env n } :=
    ⟨(s, id), fun _ _ hs => ⟨hs, fun _ => rfl⟩⟩
  let final := pairs.foldl (fun acc pr =>
    let b := acc.val.1
    let mv := acc.val.2
    let x' := mv pr.val.1
    let y' := mv pr.val.2
    if x' = y' then acc
    else
      let keep := min x' y'
      let drop := max x' y'
      ⟨(b.merge keep drop, fun n => if mv n = drop then keep else mv n), fun i env hs => by
        obtain ⟨hb, hmv⟩ := acc.property i env hs
        have hxy' : env x' = env y' :=
          ((hmv pr.val.1).trans (pr.property i env hs)).trans (hmv pr.val.2).symm
        have hkd : env keep = env drop := by
          by_cases hle : x' ≤ y'
          · simp only [keep, drop, Nat.min_eq_left hle, Nat.max_eq_right hle]; exact hxy'
          · have h' : y' ≤ x' := Nat.le_of_not_le hle
            simp only [keep, drop, Nat.min_eq_right h', Nat.max_eq_left h']; exact hxy'.symm
        refine ⟨Branch.merge_realizes hb hkd, fun n => ?_⟩
        dsimp only
        split
        · rename_i h; rw [hkd, ← h]; exact hmv n
        · exact hmv n⟩) init
  return some (deterministic final.val.1 fun ⟨i, hm, env, hs⟩ => ⟨i, hm, env, (final.property i env hs).1⟩)

def nominalMergeIndexed (p : Problem) (s : Branch) (idx : BranchIndex s) : Option (Transition p s) :=
  s.labels.attach.findSome? fun ⟨⟨x, c⟩, h⟩ =>
    match c with
    | .nom (.named a) true =>
      if (idx.nomBinding.getD a []).any (· != x) then
        s.noms.attach.findSome? fun ⟨⟨b, y⟩, hn⟩ =>
          if hab : a = b then
            if hxy : x ≠ y then
              let keep := min x y
              let drop := max x y
              some (deterministic (s.merge keep drop) fun ⟨i, hm, env, hs⟩ => by
                have hx : env x = i.individuals (.named a) := hs.labels x (.nom (.named a) true) h
                have hy : env y = i.individuals (.named a) := hab ▸ hs.noms b y hn
                have heq : env keep = env drop := by
                  by_cases hle : x ≤ y
                  · simp only [keep, drop, Nat.min_eq_left hle, Nat.max_eq_right hle]
                    exact hx.trans hy.symm
                  · have hlt : y ≤ x := Nat.le_of_not_le hle
                    simp only [keep, drop, Nat.min_eq_right hlt, Nat.max_eq_left hlt]
                    exact hy.trans hx.symm
                exact ⟨i, hm, env, Branch.merge_realizes hs heq⟩)
            else none
          else none
      else none
    | .nom (.named a) false =>
      if (idx.nomBinding.getD a []).contains x then
        s.noms.attach.findSome? fun ⟨⟨b, y⟩, hn⟩ =>
          if hab : a = b then
            if hxy : x = y then
              some (close fun ⟨i, _, env, hs⟩ => by
                have hx : env x ≠ i.individuals (.named a) := hs.labels x (.nom (.named a) false) h
                have hy : env x = i.individuals (.named a) := hxy ▸ hab ▸ hs.noms b y hn
                exact hx hy)
            else none
          else none
      else none
    | .nom (.anonymous doc lid) true =>
      if (idx.anonBinding.getD (doc, lid) []).any (· != x) then
        s.anons.attach.findSome? fun ⟨⟨k, y⟩, hn⟩ =>
          if hab : (doc, lid) = k then
            if hxy : x ≠ y then
              let keep := min x y
              let drop := max x y
              some (deterministic (s.merge keep drop) fun ⟨i, hm, env, hs⟩ => by
                have hx : env x = i.individuals (.anonymous doc lid) := hs.labels x (.nom (.anonymous doc lid) true) h
                have hy : env y = i.individuals (.anonymous doc lid) := by
                  have hk := hs.anons k y hn
                  rw [← hab] at hk; exact hk
                have heq : env keep = env drop := by
                  by_cases hle : x ≤ y
                  · simp only [keep, drop, Nat.min_eq_left hle, Nat.max_eq_right hle]
                    exact hx.trans hy.symm
                  · have hlt : y ≤ x := Nat.le_of_not_le hle
                    simp only [keep, drop, Nat.min_eq_right hlt, Nat.max_eq_left hlt]
                    exact hy.trans hx.symm
                exact ⟨i, hm, env, Branch.merge_realizes hs heq⟩)
            else none
          else none
      else none
    | .nom (.anonymous doc lid) false =>
      if (idx.anonBinding.getD (doc, lid) []).contains x then
        s.anons.attach.findSome? fun ⟨⟨k, y⟩, hn⟩ =>
          if hab : (doc, lid) = k then
            if hxy : x = y then
              some (close fun ⟨i, _, env, hs⟩ => by
                have hx : env x ≠ i.individuals (.anonymous doc lid) := hs.labels x (.nom (.anonymous doc lid) false) h
                have hy : env x = i.individuals (.anonymous doc lid) := by
                  have hk := hxy ▸ hs.anons k y hn
                  rw [← hab] at hk; exact hk
                exact hx hy)
            else none
          else none
      else none
    | _ => none

def nominalMerge (p : Problem) (s : Branch) : Option (Transition p s) :=
  s.labels.attach.findSome? fun ⟨⟨x, c⟩, h⟩ =>
    match c with
    | .nom (.named a) true =>
      s.noms.attach.findSome? fun ⟨⟨b, y⟩, hn⟩ =>
        if hab : a = b then
          if hxy : x ≠ y then
            let keep := min x y
            let drop := max x y
            some (deterministic (s.merge keep drop) fun ⟨i, hm, env, hs⟩ => by
              have hx : env x = i.individuals (.named a) := hs.labels x (.nom (.named a) true) h
              have hy : env y = i.individuals (.named a) := hab ▸ hs.noms b y hn
              have heq : env keep = env drop := by
                by_cases hle : x ≤ y
                · simp only [keep, drop, Nat.min_eq_left hle, Nat.max_eq_right hle]
                  exact hx.trans hy.symm
                · have hlt : y ≤ x := Nat.le_of_not_le hle
                  simp only [keep, drop, Nat.min_eq_right hlt, Nat.max_eq_left hlt]
                  exact hy.trans hx.symm
              exact ⟨i, hm, env, Branch.merge_realizes hs heq⟩)
          else none
        else none
    | .nom (.named a) false =>
      s.noms.attach.findSome? fun ⟨⟨b, y⟩, hn⟩ =>
        if hab : a = b then
          if hxy : x = y then
            some (close fun ⟨i, _, env, hs⟩ => by
              have hx : env x ≠ i.individuals (.named a) := hs.labels x (.nom (.named a) false) h
              have hy : env x = i.individuals (.named a) := hxy ▸ hab ▸ hs.noms b y hn
              exact hx hy)
          else none
        else none
    | .nom (.anonymous doc lid) true =>
      s.anons.attach.findSome? fun ⟨⟨k, y⟩, hn⟩ =>
        if hab : (doc, lid) = k then
          if hxy : x ≠ y then
            let keep := min x y
            let drop := max x y
            some (deterministic (s.merge keep drop) fun ⟨i, hm, env, hs⟩ => by
              have hx : env x = i.individuals (.anonymous doc lid) := hs.labels x (.nom (.anonymous doc lid) true) h
              have hy : env y = i.individuals (.anonymous doc lid) := by
                have hk := hs.anons k y hn
                rw [← hab] at hk; exact hk
              have heq : env keep = env drop := by
                by_cases hle : x ≤ y
                · simp only [keep, drop, Nat.min_eq_left hle, Nat.max_eq_right hle]
                  exact hx.trans hy.symm
                · have hlt : y ≤ x := Nat.le_of_not_le hle
                  simp only [keep, drop, Nat.min_eq_right hlt, Nat.max_eq_left hlt]
                  exact hy.trans hx.symm
              exact ⟨i, hm, env, Branch.merge_realizes hs heq⟩)
          else none
        else none
    | .nom (.anonymous doc lid) false =>
      s.anons.attach.findSome? fun ⟨⟨k, y⟩, hn⟩ =>
        if hab : (doc, lid) = k then
          if hxy : x = y then
            some (close fun ⟨i, _, env, hs⟩ => by
              have hx : env x ≠ i.individuals (.anonymous doc lid) := hs.labels x (.nom (.anonymous doc lid) false) h
              have hy : env x = i.individuals (.anonymous doc lid) := by
                have hk := hxy ▸ hs.anons k y hn
                rw [← hab] at hk; exact hk
              exact hx hy)
          else none
        else none
    | _ => none

def selfSteps (p : Problem) (s : Branch) : Option (Transition p s) :=
  s.labels.attach.findSome? fun ⟨⟨x, c⟩, h⟩ =>
    match c with
    | .self r true =>
      if s.edge r x x then none
      else some (addEdge r x x fun _ _ _ hs => hs.labels x (.self r true) h)
    | .self r false =>
      if he : s.edge r x x then
        some (close fun ⟨_, _, _, hs⟩ => hs.labels x (.self r false) h (Branch.edge_sound hs he))
      else none
    | _ => none

def roleCharSteps (p : Problem) (s : Branch) (idx : BranchIndex s) : Option (Transition p s) :=
  (p.chars.irreflexive.attach.findSome? fun ⟨r, hr⟩ =>
    (idx.eidx.edgesByRole.getD r []).findSome? fun (x, y) =>
      if x == y then
        match idx.edgeProof (r, false) x x with
        | some ⟨he⟩ =>
          some (close fun ⟨i, hm, env, hs⟩ => hm.irreflexive r hr _ (he i env hs))
        | none => none
      else none) <|>
  (p.chars.asymmetric.attach.findSome? fun ⟨r, hr⟩ =>
    (idx.eidx.edgesByRole.getD r []).findSome? fun (x, y) =>
      match idx.edgeProof (r, false) x y, idx.edgeProof (r, false) y x with
      | some ⟨hxy⟩, some ⟨hyx⟩ =>
        some (close fun ⟨i, hm, env, hs⟩ =>
          hm.asymmetric r hr _ _ (hxy i env hs) (hyx i env hs))
      | _, _ => none) <|>
  (p.chars.disjoint.attach.findSome? fun ⟨(r, t), hd⟩ =>
    (idx.eidx.edgesByRole.getD r.1 []).findSome? fun (u, v) =>
      let x := if r.2 then v else u
      let y := if r.2 then u else v
      match idx.edgeProof r x y, idx.edgeProof t x y with
      | some ⟨hr⟩, some ⟨ht⟩ =>
        some (close fun ⟨i, hm, env, hs⟩ =>
          hm.disjoint (r, t) hd _ _ ⟨hr i env hs, ht i env hs⟩)
      | _, _ => none) <|>
  (p.chars.reflexive.attach.findSome? fun ⟨r, hr⟩ =>
    idx.nodes.findSome? fun x =>
      if idx.eidx.edgeMap.contains (r, x, x) then none
      else some (addEdge (r, false) x x fun _ _ hm _ => hm.reflexive r hr _))

/-- Intersect a data range with all universal data constraints on `(x, dp)`. -/
def combineDataRange (s : Branch) (x : Nat) (dp : IRI) (d : DataRange) : DataRange :=
  let cs := s.dataConstraints.filterMap fun (y, r, e) =>
    if y == x && r == dp then some e else none
  cs.foldl DataRange.intersection d

private theorem combineDataRange_sound {s : Branch} {i : Interpretation datatypeMap}
    {env : Nat → i.Object} {x : Nat} {dp : IRI} {d : DataRange} {y : i.Data}
    (hs : s.Realizes i env) (hedge : i.dataProperties dp (env x) y)
    (hd : dataHolds i y d) : dataHolds i y (combineDataRange s x dp d) := by
  unfold combineDataRange
  have hfold : ∀ (cs : List DataRange) (acc : DataRange),
      (∀ e ∈ cs, dataHolds i y e) → dataHolds i y acc →
      dataHolds i y (cs.foldl DataRange.intersection acc) := by
    intro cs
    induction cs with
    | nil => intro acc _ hacc; exact hacc
    | cons e tail ih =>
      intro acc hall hacc
      exact ih (.intersection acc e)
        (fun e' he' => hall e' (List.mem_cons_of_mem _ he'))
        ⟨hacc, hall e (List.mem_cons_self ..)⟩
  refine hfold _ d ?_ hd
  intro e he
  obtain ⟨⟨a, r, e'⟩, hmem, hif⟩ := List.mem_filterMap.mp he
  cases hcond : (a == x && r == dp) with
  | false => simp [hcond] at hif
  | true =>
    simp only [hcond, ↓reduceIte, Option.some.injEq] at hif
    subst hif
    obtain ⟨hx, hr⟩ := Bool.and_eq_true_iff.mp hcond
    have hx' := beq_iff_eq.mp hx
    have hr' := beq_iff_eq.mp hr
    subst hx' hr'
    exact hs.dataConstraints a r e' hmem y hedge

def dataClash (p : Problem) (s : Branch) : Option (Transition p s) :=
  -- 1. Positive / negative data edge clash
  (s.dataEdges.attach.findSome? fun ⟨⟨dp, x, v⟩, h⟩ =>
    if hn : s.negDataEdges.contains (dp, x, v) then
      some (close fun ⟨_, _, _, hs⟩ =>
        hs.negDataEdges dp x v (List.contains_iff_mem.mp hn) (hs.dataEdges dp x v h))
    else none) <|>
  -- 2. Disjoint data property clash on observed data edges
  (p.disjointData.attach.findSome? fun ⟨⟨r, t⟩, hrt⟩ =>
    s.dataEdges.attach.findSome? fun ⟨⟨dp, x, v⟩, he⟩ =>
      if h1 : dp = r then
        if h2 : s.dataEdges.contains (t, x, v) then
          some (close fun ⟨_, hm, env, hs⟩ =>
            hm.disjointData (r, t) hrt (env x) _
              ⟨h1 ▸ hs.dataEdges dp x v he, hs.dataEdges t x v (List.contains_iff_mem.mp h2)⟩)
        else none
      else none) <|>
  -- 3. Functional data property clash on distinct values
  (p.funcData.attach.findSome? fun ⟨dp, hdp⟩ =>
    s.dataEdges.attach.findSome? fun ⟨⟨dp1, x1, v1⟩, h1⟩ =>
      if hdp1 : dp1 = dp then
        s.dataEdges.attach.findSome? fun ⟨⟨dp2, x2, v2⟩, h2⟩ =>
          if hdp2 : dp2 = dp ∧ x2 = x1 ∧ v1 ≠ v2 then
            some (close fun ⟨i, hm, env, hs⟩ => by
              have e1 := hdp1 ▸ hs.dataEdges dp1 x1 v1 h1
              have e2 := hdp2.2.1 ▸ hdp2.1 ▸ hs.dataEdges dp2 x2 v2 h2
              exact hdp2.2.2 (i.embedValue_injective (hm.funcData dp hdp (env x1) _ _ e1 e2)))
          else none
      else none) <|>
  -- 4. Data constraint violation on a data edge
  (s.dataConstraints.attach.findSome? fun ⟨⟨x, dp, d⟩, hc⟩ =>
    match hcomp : compile d with
    | none => none
    | some comp =>
      s.dataEdges.attach.findSome? fun ⟨⟨dp', x', v⟩, he⟩ =>
        if hmatch : dp' = dp ∧ x' = x then
          if hfail : comp.holds v = false then
            some (close fun ⟨i, _, _, hs⟩ => by
              have hedge := hmatch.2 ▸ hmatch.1 ▸ hs.dataEdges dp' x' v he
              have hdata := hs.dataConstraints x dp d hc _ hedge
              have htrue := (comp.holds_iff i v).mpr hdata
              rw [hfail] at htrue; cases htrue)
          else none
        else none) <|>
  -- 5. dataMax violation on distinct observed data edges
  (s.labels.attach.findSome? fun ⟨⟨x, c⟩, hl⟩ =>
    match c with
    | .dataMax n dp d =>
      match hcomp : compile d with
      | none => none
      | some comp =>
        let vals := (s.dataEdges.filterMap fun (r, y, v) =>
          if r == dp && y == x && comp.holds v then some v else none).eraseDups
        if hlen : n + 1 ≤ vals.length then
          some (close fun ⟨i, _, env, hs⟩ => by
            have hmax := hs.labels x (.dataMax n dp d) hl
            apply hmax
            let takeVals : List Value := vals.take (n + 1)
            let embed : Value → i.Data := i.embedValue
            have hndv : takeVals.Nodup := (List.take_sublist ..).nodup (nodup_eraseDups_list _)
            refine ⟨takeVals.map embed, by simp [takeVals, Nat.min_eq_left hlen],
              nodup_map_inj i.embedValue_injective hndv, ?_⟩
            · intro z hz
              obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
              have hv' := List.mem_eraseDups.mp (List.mem_of_mem_take hv)
              obtain ⟨⟨r, y, v'⟩, hmem, hif⟩ := List.mem_filterMap.mp hv'
              cases hcond : (r == dp && y == x && comp.holds v') with
              | false => simp [hcond] at hif
              | true =>
                simp only [hcond, ↓reduceIte, Option.some.injEq] at hif
                subst hif
                obtain ⟨⟨hr, hy⟩, hch⟩ := Bool.and_eq_true_iff.mp hcond |>.imp_left Bool.and_eq_true_iff.mp
                have hr' := beq_iff_eq.mp hr
                have hy' := beq_iff_eq.mp hy
                subst hr' hy'
                exact ⟨hs.dataEdges r y v' hmem, (comp.holds_iff i v').mp hch⟩)
        else none
    | _ => none) <|>
  -- 6. dataSome / dataMin emptiness, finite-domain exhaustion, or functional conflict
  (s.labels.attach.findSome? fun ⟨⟨x, c⟩, hl⟩ =>
    match c with
    | .dataSome dp d =>
      let comb := combineDataRange s x dp d
      (match hsr : compileSolvedRange comb with
      | none => none
      | some sr =>
        if hemp : sr.isEmpty = true then
          some (close fun ⟨i, _, _, hs⟩ => by
            obtain ⟨y, hy, hd⟩ := hs.labels x (.dataSome dp d) hl
            exact sr.isEmpty_sound hemp i y (combineDataRange_sound hs hy hd))
        else match hfin : sr.finiteValues? with
        | some vs =>
          if hexh : vs.all (fun v => s.negDataEdges.contains (dp, x, v)) = true then
            some (close fun ⟨i, _, _, hs⟩ => by
              obtain ⟨y, hy, hd⟩ := hs.labels x (.dataSome dp d) hl
              obtain ⟨v, hv, rfl⟩ := sr.finiteValues?_sound hfin i y (combineDataRange_sound hs hy hd)
              have hneg := List.all_eq_true.mp hexh v hv
              exact hs.negDataEdges dp x v (List.contains_iff_mem.mp hneg) hy)
          else none
        | none => none) <|>
      (if hfunc : dp ∈ p.funcData then
        match hcomp : compile d with
        | none => none
        | some comp =>
          s.dataEdges.attach.findSome? fun ⟨⟨dp', x', v⟩, he⟩ =>
            if hmatch : dp' = dp ∧ x' = x then
              if hfail : comp.holds v = false then
                some (close fun ⟨i, hm, env, hs⟩ => by
                  obtain ⟨y, hy, hd⟩ := hs.labels x (.dataSome dp d) hl
                  have hedge := hmatch.2 ▸ hmatch.1 ▸ hs.dataEdges dp' x' v he
                  have hyEq : y = i.embedValue v := hm.funcData dp hfunc (env x) y _ hy hedge
                  subst hyEq
                  have htrue := (comp.holds_iff i v).mpr hd
                  rw [hfail] at htrue; cases htrue)
              else none
            else none
      else none)
    | .dataMin (n + 1) dp d =>
      let comb := combineDataRange s x dp d
      (match hsr : compileSolvedRange comb with
      | none => none
      | some sr =>
        if hemp : sr.isEmpty = true then
          some (close fun ⟨i, _, _, hs⟩ => by
            obtain ⟨xs, hlen, _, hq⟩ := hs.labels x (.dataMin (n + 1) dp d) hl
            cases xs with
            | nil => simp at hlen
            | cons y _ =>
              have ⟨hy, hd⟩ := hq y (List.mem_cons_self ..)
              exact sr.isEmpty_sound hemp i y (combineDataRange_sound hs hy hd))
        else match hfin : sr.finiteValues? with
        | some vs =>
          let avail := vs.filter (fun v => !s.negDataEdges.contains (dp, x, v))
          if hlt : avail.length < n + 1 then
            some (close fun ⟨i, _, _, hs⟩ => by
              obtain ⟨xs, hlen, hnd, hq⟩ := hs.labels x (.dataMin (n + 1) dp d) hl
              let embed : Value → i.Data := i.embedValue
              have hsub : ∀ y ∈ xs, y ∈ avail.map embed := fun y hy => by
                have ⟨hedge, hd⟩ := hq y hy
                obtain ⟨v, hv, rfl⟩ := sr.finiteValues?_sound hfin i y (combineDataRange_sound hs hedge hd)
                refine List.mem_map_of_mem (List.mem_filter.mpr ⟨hv, ?_⟩)
                cases hneg : s.negDataEdges.contains (dp, x, v)
                · rfl
                · exact (hs.negDataEdges dp x v (List.contains_iff_mem.mp hneg) hedge).elim
              have hle := hnd.length_le_of_subset hsub
              rw [hlen, List.length_map] at hle
              omega)
          else none
        | none => none) <|>
      (if hfunc : dp ∈ p.funcData then
        if hgt : n + 1 ≥ 2 then
          some (close fun ⟨i, hm, env, hs⟩ => by
            obtain ⟨xs, hlen, hnd, hq⟩ := hs.labels x (.dataMin (n + 1) dp d) hl
            cases xs with
            | nil => simp at hlen
            | cons y1 rest =>
              cases rest with
              | nil => simp at hlen; omega
              | cons y2 _ =>
                have h1 := (hq y1 (List.mem_cons_self ..)).1
                have h2 := (hq y2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
                have heq := hm.funcData dp hfunc (env x) y1 y2 h1 h2
                exact (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self ..))
        else match hcomp : compile d with
        | none => none
        | some comp =>
          s.dataEdges.attach.findSome? fun ⟨⟨dp', x', v⟩, he⟩ =>
            if hmatch : dp' = dp ∧ x' = x then
              if hfail : comp.holds v = false then
                some (close fun ⟨i, hm, env, hs⟩ => by
                  obtain ⟨xs, hlen, _, hq⟩ := hs.labels x (.dataMin (n + 1) dp d) hl
                  cases xs with
                  | nil => simp at hlen
                  | cons y _ =>
                    have ⟨hy, hd⟩ := hq y (List.mem_cons_self ..)
                    have hedge := hmatch.2 ▸ hmatch.1 ▸ hs.dataEdges dp' x' v he
                    have hyEq : y = i.embedValue v := hm.funcData dp hfunc (env x) y _ hy hedge
                    subst hyEq
                    have htrue := (comp.holds_iff i v).mpr hd
                    rw [hfail] at htrue; cases htrue)
              else none
            else none
      else none)
    | _ => none)

def dataClashIndexed (p : Problem) (s : Branch) (idx : BranchIndex s) : Option (Transition p s) :=
  let maybeNeg := !s.negDataEdges.isEmpty && !s.dataEdges.isEmpty
  let maybeDisj := !p.disjointData.isEmpty && !s.dataEdges.isEmpty
  let maybeFunc := !s.dataEdges.isEmpty && p.funcData.any fun dp =>
    (idx.dataSources.getD dp []).any fun x => ((idx.dataByPropNode.getD (dp, x) []).eraseDups).length ≥ 2
  let maybeRange := !s.dataEdges.isEmpty && !s.dataConstraints.isEmpty && (Id.run do
    let mut cache : Std.HashMap DataRange (Option (Value → Bool)) := {}
    for (x, dp, d) in s.dataConstraints do
      let vals := idx.dataByPropNode.getD (dp, x) []
      if vals.isEmpty then continue
      let pred? ← match cache[d]? with
        | some c? => pure c?
        | none =>
          let c? := (compile d).map (·.holds)
          cache := cache.insert d c?
          pure c?
      if let some pred := pred? then
        if vals.any (fun v => !pred v) then return true
    return false)
  let maybeCard := !idx.dataCardLabels.isEmpty && (Id.run do
    let mut srCache : Std.HashMap DataRange (Bool × Option Nat) := {}
    let mut funcSet : Std.HashSet IRI := {}
    for dp in p.funcData do funcSet := funcSet.insert dp
    for (x, c) in idx.dataCardLabels do
      match c with
      | .dataMax n dp _ =>
        if (idx.dataByPropNode.getD (dp, x) []).length ≥ n + 1 then return true
      | .dataSome dp d =>
        if funcSet.contains dp && !(idx.dataByPropNode.getD (dp, x) []).isEmpty then return true
        let cs := idx.dataConstraintByNodeProp.getD (x, dp) []
        let comb := cs.foldl DataRange.intersection d
        let (isEmp, finSz?) ← match srCache[comb]? with
          | some info => pure info
          | none =>
            let info := match compileSolvedRange comb with
              | none => (false, none)
              | some sr => (sr.isEmpty, sr.finiteValues?.map List.length)
            srCache := srCache.insert comb info
            pure info
        if isEmp then return true
        if let some sz := finSz? then
          if sz == 0 || !s.negDataEdges.isEmpty then return true
      | .dataMin (n + 1) dp d =>
        if funcSet.contains dp && (n + 1 ≥ 2 || !(idx.dataByPropNode.getD (dp, x) []).isEmpty) then return true
        let cs := idx.dataConstraintByNodeProp.getD (x, dp) []
        let comb := cs.foldl DataRange.intersection d
        let (isEmp, finSz?) ← match srCache[comb]? with
          | some info => pure info
          | none =>
            let info := match compileSolvedRange comb with
              | none => (false, none)
              | some sr => (sr.isEmpty, sr.finiteValues?.map List.length)
            srCache := srCache.insert comb info
            pure info
        if isEmp then return true
        if let some sz := finSz? then
          if sz < n + 1 || !s.negDataEdges.isEmpty then return true
      | _ => pure ()
    return false)
  if maybeNeg || maybeDisj || maybeFunc || maybeRange || maybeCard then
    dataClash p s
  else none

def dataSteps (p : Problem) (s : Branch) (idx : BranchIndex s) : Option (Transition p s) :=
  -- 1. Extract dataValue labels into dataEdges / negDataEdges
  (s.labels.attach.findSome? fun ⟨⟨x, c⟩, h⟩ =>
    match c with
    | .dataValue dp l true =>
      match hdl : decodeLiteral l with
      | none => none
      | some v =>
        if s.dataEdges.contains (dp, x, v) then none
        else some (deterministic (s.addDataEdge dp x v) fun ⟨i, hm, env, hs⟩ => by
          have hv : i.dataProperties dp (env x) (i.literalValue l) := hs.labels x (.dataValue dp l true) h
          rw [i.lexicalAgreement l v hdl] at hv
          exact ⟨i, hm, env, Branch.addDataEdge_realizes hs hv⟩)
    | .dataValue dp l false =>
      match hdl : decodeLiteral l with
      | none => none
      | some v =>
        if s.negDataEdges.contains (dp, x, v) then none
        else some (deterministic (s.addNegDataEdge dp x v) fun ⟨i, hm, env, hs⟩ => by
          have hv : ¬ i.dataProperties dp (env x) (i.literalValue l) := hs.labels x (.dataValue dp l false) h
          rw [i.lexicalAgreement l v hdl] at hv
          exact ⟨i, hm, env, Branch.addNegDataEdge_realizes hs hv⟩)
    | .dataAll dp d =>
      if s.dataConstraints.contains (x, dp, d) then none
      else some (deterministic (s.addDataConstraint x dp d) fun ⟨i, hm, env, hs⟩ =>
        ⟨i, hm, env, Branch.addDataConstraint_realizes hs (hs.labels x (.dataAll dp d) h)⟩)
    | _ => none) <|>
  -- 2. Lazily propagate DataPropertyRange axioms in ONE batch to nodes that actually touch `dp`
  (Id.run do
    let mut items : List { item : Nat × IRI × DataRange // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
        p.Models i → s.Realizes i env → ∀ y, i.dataProperties item.2.1 (env item.1) y → dataHolds i y item.2.2 } := []
    let mut seen : Std.HashSet (Nat × IRI) := {}
    for ⟨⟨dp, d⟩, hdr⟩ in p.dataRanges.attach do
      for x in idx.dataTouchNodes.getD dp [] do
        if !(idx.dataConstraintByNodeProp.getD (x, dp) []).contains d && !seen.contains (x, dp) then
          if !s.dataConstraints.contains (x, dp, d) then
            seen := seen.insert (x, dp)
            items := ⟨(x, dp, d), fun _ env hm _ => hm.dataRanges (dp, d) hdr (env x)⟩ :: items
    if items.isEmpty then return none else return some (addManyDataConstraints items)) <|>
  -- 3. Propagate SubDataPropertyOf along observed data edges in ONE batch
  (Id.run do
    let mut items : List { item : IRI × Nat × Value // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
        p.Models i → s.Realizes i env → i.dataProperties item.1 (env item.2.1) (i.embedValue item.2.2) } := []
    for ⟨⟨r, t⟩, hrt⟩ in p.subData.attach do
      if !(idx.dataSources.getD r []).isEmpty then
        for ⟨⟨dp, x, v⟩, he⟩ in s.dataEdges.attach do
          if h1 : dp = r then
            if !(idx.dataByPropNode.getD (t, x) []).contains v && !s.dataEdges.contains (t, x, v) then
              items := ⟨(t, x, v), fun _ env hm hs =>
                hm.subData (r, t) hrt (env x) _ (h1 ▸ hs.dataEdges dp x v he)⟩ :: items
    if items.isEmpty then return none else return some (addManyDataEdges items)) <|>
  -- 4. Propagate universal dataConstraints downward along SubDataPropertyOf in ONE batch
  (Id.run do
    let mut items : List { item : Nat × IRI × DataRange // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
        p.Models i → s.Realizes i env → ∀ y, i.dataProperties item.2.1 (env item.1) y → dataHolds i y item.2.2 } := []
    for ⟨⟨r, t⟩, hrt⟩ in p.subData.attach do
      for ⟨⟨x, dp, d⟩, hc⟩ in s.dataConstraints.attach do
        if h1 : dp = t then
          if !(idx.dataConstraintByNodeProp.getD (x, r) []).contains d && !s.dataConstraints.contains (x, r, d) then
            items := ⟨(x, r, d), fun _ env hm hs y hy =>
              hs.dataConstraints x dp d hc y (h1 ▸ hm.subData (r, t) hrt (env x) y hy)⟩ :: items
    if items.isEmpty then return none else return some (addManyDataConstraints items))

/-- Mixed object + data `HasKey` merge rule: if two distinct named nodes `x` and `y`
    satisfy `k.cls` and agree on a named filler for every `r ∈ k.objProps` and a
    decoded value for every `dp ∈ k.dataProps`, merge `max x y` into `min x y`.
    Anonymous individuals (`s.anons`) are intentionally excluded per OWL 2 Direct Semantics. -/
def keyMerge (p : Problem) (s : Branch) : Option (Transition p s) :=
  p.keys.attach.findSome? fun ⟨k, hk⟩ =>
    s.noms.attach.findSome? fun ⟨⟨a, x⟩, hx⟩ =>
      if hkx : s.known x k.cls then
        s.noms.attach.findSome? fun ⟨⟨b, y⟩, hy⟩ =>
          if hxy : x ≠ y then
            if hky : s.known y k.cls then
              let objOk := k.objProps.all fun r =>
                s.noms.any fun (_, z) => s.edge r x z && s.edge r y z
              let dataOk := k.dataProps.all fun dp =>
                s.dataEdges.any fun (r, n, v) =>
                  r == dp && n == x && s.dataEdges.contains (dp, y, v)
              if hok : objOk = true ∧ dataOk = true then
                let keep := min x y
                let drop := max x y
                some (deterministic (s.merge keep drop) fun ⟨i, hm, env, hs⟩ => by
                  have hnx : i.named (env x) := hs.noms a x hx ▸ i.namedIndividual a
                  have hny : i.named (env y) := hs.noms b y hy ▸ i.namedIndividual b
                  have ho : ∀ r ∈ k.objProps, ∃ z, i.named z ∧
                      holdsOriented i r (env x) z ∧ holdsOriented i r (env y) z := by
                    intro r hr
                    have h1 := List.all_eq_true.mp hok.1 r hr
                    obtain ⟨⟨c, z⟩, hz, hboth⟩ := List.any_eq_true.mp h1
                    obtain ⟨hxz, hyz⟩ := Bool.and_eq_true_iff.mp hboth
                    exact ⟨env z, hs.noms c z hz ▸ i.namedIndividual c,
                      Branch.edge_sound hs hxz, Branch.edge_sound hs hyz⟩
                  have hd : ∀ dp ∈ k.dataProps, ∃ z,
                      i.dataProperties dp (env x) z ∧ i.dataProperties dp (env y) z := by
                    intro dp hdp
                    have h1 := List.all_eq_true.mp hok.2 dp hdp
                    obtain ⟨⟨r, n, v⟩, hmem, hcond⟩ := List.any_eq_true.mp h1
                    obtain ⟨⟨hr, hn⟩, hcy⟩ := Bool.and_eq_true_iff.mp hcond |>.imp_left Bool.and_eq_true_iff.mp
                    have hr' := beq_iff_eq.mp hr
                    have hn' := beq_iff_eq.mp hn
                    subst hr' hn'
                    exact ⟨i.embedValue v, hs.dataEdges r n v hmem,
                      hs.dataEdges r y v (List.contains_iff_mem.mp hcy)⟩
                  have heqxy : env x = env y :=
                    hm.keys k hk (env x) (env y) (Branch.known_sound hs hkx)
                      (Branch.known_sound hs hky) hnx hny ho hd
                  have heq : env keep = env drop := by
                    by_cases hle : x ≤ y
                    · simp only [keep, drop, Nat.min_eq_left hle, Nat.max_eq_right hle]; exact heqxy
                    · have hlt : y ≤ x := Nat.le_of_not_le hle
                      simp only [keep, drop, Nat.min_eq_right hlt, Nat.max_eq_left hlt]; exact heqxy.symm
                  exact ⟨i, hm, env, Branch.merge_realizes hs heq⟩)
              else none
            else none
          else none
      else none

def keyMergeIndexed (p : Problem) (s : Branch) (idx : BranchIndex s) : Option (Transition p s) :=
  if p.keys.isEmpty then none
  else p.keys.attach.findSome? fun ⟨k, _⟩ =>
    let matchingNoms := s.noms.filter fun (_, x) => idx.fastKnown x k.cls
    if matchingNoms.length < 2 then none
    else keyMerge p s

def isTriggered (s : Branch) (x : Nat) : Concept → Bool
  | .top => true
  | .bottom => false
  | .lit a true => s.known x (.lit a true)
  | .nom a true => s.known x (.nom a true)
  | .self r true => s.known x (.self r true) || s.edge r x x
  | .dataValue dp l true => s.known x (.dataValue dp l true)
  | .conj a b => isTriggered s x a && isTriggered s x b
  | .disj a b => isTriggered s x a || isTriggered s x b
  | .some r body =>
    s.known x (.some r body) ||
    s.edges.any fun (rn, a, b) =>
      rn == r.1 && (if r.2 then b == x && isTriggered s a body else a == x && isTriggered s b body)
  | .dataSome dp d =>
    s.known x (.dataSome dp d) ||
    s.dataEdges.any fun (r, y, v) =>
      r == dp && y == x &&
      (d == .datatype literalDatatype ||
        match compile d with | some comp => comp.holds v | none => false)
  | c => s.known x c

end Sabrina.OWL2.SROIQD
