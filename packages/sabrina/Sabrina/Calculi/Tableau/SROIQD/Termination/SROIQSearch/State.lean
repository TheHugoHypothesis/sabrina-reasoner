import Std.Data.HashMap
import Std.Data.HashSet.Lemmas
import Sabrina.Semantics.SROIQD.ConceptHash
import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQOps
import Sabrina.Calculi.Tableau.DecisionProcedure

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (PathRegex Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedForest

/-! ### Boolean decidable helpers on `BlockedForest` -/

def edgeBool (b : BlockedForest) (r : OrientedRole) (x y : b.Node) : Bool :=
  (x == y && (b.loops x).contains r.1) ||
  (b.isRoot x && b.isRoot y &&
    (if r.2 then b.rootEdges.contains (r.1, y, x) else b.rootEdges.contains (r.1, x, y))) ||
  (!b.isRoot y && b.parent y == x &&
    (if r.2 then (b.up y).contains r.1 else (b.down y).contains r.1)) ||
  (!b.isRoot x && b.parent x == y &&
    (if r.2 then (b.down x).contains r.1 else (b.up x).contains r.1)) ||
  (b.toRoot x).contains (r, y) ||
  (b.toRoot y).contains (converse r, x)

theorem edgeBool_iff {b : BlockedForest} {r : OrientedRole} {x y : b.Node} :
    b.edgeBool r x y = true ↔ b.Edge r x y := by
  unfold edgeBool Edge Child RootEdge Down
  rcases r with ⟨rn, _ | _⟩ <;>
    simp only [converse, Bool.not_false, Bool.not_true, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq, List.contains_iff_mem, Bool.false_eq_true, ↓reduceIte] <;>
    grind

def boundToBool (b : BlockedForest) (ind : Individual) (x : b.Node) : Bool :=
  match ind with
  | .named a => b.noms.contains (a, x)
  | .anonymous d l => b.anons.contains ((d, l), x)

theorem boundToBool_iff {b : BlockedForest} {ind : Individual} {x : b.Node} :
    b.boundToBool ind x = true ↔ b.BoundTo ind x := by
  cases ind with
  | named a => simp [boundToBool, BoundTo]
  | anonymous d l => simp [boundToBool, BoundTo]

def recordedDistinctBool (b : BlockedForest) (x y : b.Node) : Bool :=
  b.unequal.contains (x, y) || b.unequal.contains (y, x)

theorem recordedDistinctBool_iff {b : BlockedForest} {x y : b.Node} :
    b.recordedDistinctBool x y = true ↔ b.RecordedDistinct x y := by
  simp [recordedDistinctBool, RecordedDistinct]

def isUnblockedBool (b : BlockedForest) (x : b.Node) : Bool :=
  let blocked := b.reblock
  (blocked.blockedBy x).isNone && !(b.ancestors x).any (fun a => (blocked.blockedBy a).isSome)

theorem holds_or_dual (i : Interpretation datatypeMap) (x : i.Object) (c : Concept) :
    holds i x c ∨ holds i x c.dual :=
  (Classical.em (holds i x c)).imp_right (holds_dual i x c).mpr

theorem isUnblockedBool_iff {b : BlockedForest} {x : b.Node} :
    b.isUnblockedBool x = true ↔ b.reblock.Unblocked x := by
  unfold isUnblockedBool Unblocked IndirectlyBlocked DirectlyBlocked
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, Bool.eq_false_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨a, ha, hb⟩
    exact h2 (List.any_eq_true.mpr ⟨a, mem_ancestors.mpr (same_anc_reblock.mp ha), hb⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hany => ?_⟩
    obtain ⟨a, ha, hb⟩ := List.any_eq_true.mp hany
    exact h2 ⟨a, same_anc_reblock.mpr (mem_ancestors.mp ha), hb⟩

theorem edge_admissible_of_edge {b : BlockedForest} {r : OrientedRole} {x y : b.Node}
    (he : b.Edge r x y) : b.EdgeAdmissible x y := by
  rcases he with ⟨rfl, _⟩ | ⟨hx, hy, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | htr | htr
  · exact .inl rfl
  · exact .inr (.inl ⟨hx, hy⟩)
  · exact .inr (.inr (.inl hc))
  · exact .inr (.inr (.inr (.inl hc)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨(b.toRoot_valid x _ htr).1, (b.toRoot_valid x _ htr).2.1⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨(b.toRoot_valid y _ htr).2.1, (b.toRoot_valid y _ htr).1⟩))))

theorem edge_toRoot_left {b : BlockedForest} {r : OrientedRole} {x y : b.Node}
    (he : b.Edge r x y) (hx : b.isRoot x = false) (hy : b.isRoot y = true)
    (hp : b.parent x ≠ y) : (r, y) ∈ b.toRoot x := by
  rcases he with ⟨rfl, _⟩ | ⟨hxr, _, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | htr | htr
  · rw [hx] at hy; cases hy
  · rw [hx] at hxr; cases hxr
  · have h := hc.1; rw [hy] at h; cases h
  · exact (hp hc.2).elim
  · exact htr
  · have h := (b.toRoot_valid y _ htr).1; rw [hy] at h; cases h

theorem edge_toRoot_right {b : BlockedForest} {r : OrientedRole} {x y : b.Node}
    (he : b.Edge r x y) (hx : b.isRoot x = true) (hy : b.isRoot y = false)
    (hp : b.parent y ≠ x) : (converse r, x) ∈ b.toRoot y := by
  rcases he with ⟨rfl, _⟩ | ⟨_, hyr, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | htr | htr
  · rw [hx] at hy; cases hy
  · rw [hy] at hyr; cases hyr
  · exact (hp hc.2).elim
  · have h := hc.1; rw [hx] at h; cases h
  · have h := (b.toRoot_valid x _ htr).1; rw [hx] at h; cases h
  · exact htr

theorem isNamedRoot_iff {b : BlockedForest} {x : b.Node} :
    b.isNamedRoot x = true ↔ ∃ a, (a, x) ∈ b.noms := by
  unfold isNamedRoot
  simp only [List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, y⟩, hm, rfl⟩; exact ⟨a, hm⟩
  · rintro ⟨a, hm⟩; exact ⟨(a, x), hm, rfl⟩

theorem isNamedRoot_isRoot {b : BlockedForest} {x : b.Node} (h : b.isNamedRoot x = true) :
    b.isRoot x = true := by
  obtain ⟨a, ha⟩ := isNamedRoot_iff.mp h
  exact b.noms_valid (a, x) ha

def qualifiedPred (b : BlockedForest) (x : b.Node) (r : OrientedRole) (c : Concept)
    (y : b.Node) : Bool :=
  (!b.isRoot x || b.isRoot y || (!b.isRoot y && b.parent y == x)) &&
  b.edgeBool r x y && (b.labels y).contains c

theorem qualifiedPred_iff {b : BlockedForest} {x y : b.Node} {r : OrientedRole} {c : Concept} :
    b.qualifiedPred x r c y = true ↔
      (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧ b.Edge r x y ∧ c ∈ b.labels y := by
  unfold qualifiedPred Child
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    edgeBool_iff, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun hxr => ?_, h2, h3⟩
    rcases h1 with (hf | hyr) | hch
    · rw [hxr] at hf; cases hf
    · exact .inl hyr
    · exact .inr hch
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, h2⟩, h3⟩
    cases hxr : b.isRoot x with
    | false => exact .inl (.inl rfl)
    | true =>
      rcases h1 hxr with hyr | hch
      · exact .inl (.inr hyr)
      · exact .inr hch

def qualifiedNeighbors (b : BlockedForest) (x : b.Node) (r : OrientedRole) (c : Concept) :
    List b.Node :=
  (List.finRange (b.size + 1)).filter (b.qualifiedPred x r c)

theorem mem_qualifiedNeighbors {b : BlockedForest} {x y : b.Node} {r : OrientedRole} {c : Concept} :
    y ∈ b.qualifiedNeighbors x r c ↔
      (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧ b.Edge r x y ∧ c ∈ b.labels y := by
  simp [qualifiedNeighbors, qualifiedPred_iff]

theorem qualifiedNeighbors_nodup (b : BlockedForest) (x : b.Node) (r : OrientedRole) (c : Concept) :
    (b.qualifiedNeighbors x r c).Nodup :=
  (List.nodup_finRange (b.size + 1)).filter _

/-! ### Search state, strict steps, and checked transitions -/

structure SROIQState (rank : Rank) (p : Problem) where
  forest : BlockedForest
  within : forest.Within rank p
  bindings : forest.BindingsValid p
  geom : forest.ForestGeom rank p
  abox : forest.ABoxSeeded p
  nomsSound : ∀ q ∈ forest.noms, q.1 ∈ p.nominals

def SROIQState.initial (rank : Rank) (p : Problem) : SROIQState rank p where
  forest := BlockedForest.initial p
  within := initial_within rank p
  bindings := initial_bindings p
  geom := initial_geom rank p
  abox := initial_aboxSeeded p
  nomsSound := by
    intro ⟨a, r⟩ hm
    change (a, r) ∈ _ at hm
    dsimp only [BlockedForest.initial] at hm
    obtain ⟨i, _, heq⟩ := List.mem_map.mp hm
    cases heq
    have hm' : (p.nominals.eraseDups).get i ∈ p.nominals.eraseDups := List.get_mem ..
    exact (List.mem_eraseDups.mp hm')

theorem SROIQState.initial_sat_iff (rank : Rank) (p : Problem) :
    (SROIQState.initial rank p).forest.Sat p ↔ p.Sat :=
  BlockedForest.initial_sat_iff p

/-- Strict one-step classification of every transition emitted by `sroiqStep`.
`rootMerge` and `nnExpand` strictly decrease the root-level lexicographic vector;
`enrich`, `blockableMerge`, and `generate` preserve the root set bijectively and
strictly decrease the tree-depth lexicographic vector. -/
inductive SROIQStrictStep (rank : Rank) (p : Problem) (b b' : BlockedForest) : Prop where
  | rootMerge (keep drop : b.Node) (hd : drop ≠ 0) (hk : keep ∈ b.retained drop)
      (hvalid : b.MergeValid keep drop) (hdrop : b.isRoot drop = true)
      (heq : b' = b.mergeForest keep drop hd hk hvalid)
  | nnExpand (m : Nat) (r : b.Node) (hr : b.isRoot r = true)
      (rel : OrientedRole) (c : Concept) (n : Nat)
      (hmax : .max n rel c ∈ sroiqClos p) (hno : ¬ b.HasNNBound r (.max n rel c))
      (hlvl : b.nomLevel r + 1 ≤ sroiqMaxDepth rank p)
      (heq : b' = b.appendNNRoots m r hr rel c)
  | addLabel (x : b.Node) (c : Concept) (hc : c ∈ sroiqClos p) (hno : c ∉ b.labels x)
      (heq : b' = b.addLabel x c)
  | addLabels (items : List (b.Node × Concept)) (hall : ∀ it ∈ items, it.2 ∈ sroiqClos p)
      (x : b.Node) (c : Concept) (hmem : (x, c) ∈ items) (hno : c ∉ b.labels x)
      (heq : b' = b.addLabels items)
  | addGuard (x : b.Node) (g : Guard) (hg : g ∈ sroiqGuards rank p) (hno : g ∉ b.guardLabels x)
      (heq : b' = b.addGuard x g)
  | addGuards (items : List (b.Node × Guard)) (hall : ∀ it ∈ items, it.2 ∈ sroiqGuards rank p)
      (x : b.Node) (g : Guard) (hmem : (x, g) ∈ items) (hno : g ∉ b.guardLabels x)
      (heq : b' = b.addGuards items)
  | addEdge (r : OrientedRole) (x y : b.Node) (hr : r.1 ∈ sroiqRoleNames p)
      (hadm : b.EdgeAdmissible x y) (hno : ¬ b.Edge r x y)
      (heq : b' = b.addEdge r x y)
  | addKeyDisjoint (r₁ r₂ : b.Node) (dp : IRI)
      (hr₁ : b.isRoot r₁ = true) (hr₂ : b.isRoot r₂ = true)
      (hdp : dp ∈ sroiqDataProps p) (hno : (r₁, r₂, dp) ∉ b.keyDisjoint)
      (heq : b' = b.addKeyDisjoint r₁ r₂ dp hr₁ hr₂)
  | blockableMerge (keep drop : b.Node) (hd : drop ≠ 0) (hk : keep ∈ b.retained drop)
      (hvalid : b.MergeValid keep drop) (hdrop : b.isRoot drop = false)
      (hallowed : ¬ b.RecordedDistinct keep drop)
      (heq : b' = b.mergeForest keep drop hd hk hvalid)
  | generate (n : Nat) (x : b.Node) (r : OrientedRole) (c : Concept)
      (hdepth : b.depth x ≤ sroiqMaxDepth rank p) (hr : r.1 ∈ sroiqRoleNames p)
      (hc : c ∈ sroiqClos p)
      (hgen : (.some r c ∈ sroiqClos p ∧ n = 1 ∧ ¬ b.GenProtected x (.some r c)) ∨
              (.min n r c ∈ sroiqClos p ∧ ¬ b.GenProtected x (.min n r c)))
      (heq : b' = b.appendChildren n x r c)

structure SROIQCheckedStep (rank : Rank) (p : Problem) (s : SROIQState rank p) where
  branches : List (SROIQState rank p)
  sound : ∀ i : Interpretation datatypeMap, p.Models i → ∀ env,
    s.forest.Realizes i env → ∃ next ∈ branches, ∃ env', next.forest.Realizes i env'
  strict : ∀ next ∈ branches, SROIQStrictStep rank p s.forest next.forest

structure ExplainedStep (rank : Rank) (p : Problem) (s : SROIQState rank p)
    extends SROIQCheckedStep rank p s where
  localRule : Option (LocalLabelRule p) := none
  clash : Option (NodeClash p) := none

/-! ### State update constructors -/

def stateAddLabel {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (x : s.forest.Node) (c : Concept) (hc : c ∈ sroiqClos p) : SROIQState rank p where
  forest := s.forest.addLabel x c
  within := addLabel_within s.within hc
  bindings := ⟨s.bindings.nomComplete, s.bindings.anonComplete, s.bindings.nomFunctional, s.bindings.anonFunctional⟩
  geom := addLabel_geom s.geom x c
  abox := addLabel_aboxSeeded s.abox x c
  nomsSound := s.nomsSound

def addLabelStep {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (x : s.forest.Node) (c : Concept) (hc : c ∈ sroiqClos p) (hNew : c ∉ s.forest.labels x)
    (premises : List Concept) (hKnown : ∀ d ∈ premises, d ∈ s.forest.labels x)
    (deriveLabel : ∀ (i : Interpretation datatypeMap), p.Models i → ∀ y : i.Object,
      (∀ d ∈ premises, holds i y d) → holds i y c) : ExplainedStep rank p s :=
  let next := stateAddLabel s x c hc
  { branches := [next]
    sound := fun i hm env hr => ⟨next, List.mem_cons_self .., env,
      addLabel_realizes hr (deriveLabel i hm (env x) fun d hd => hr.labels x d (hKnown d hd))⟩
    strict := fun _ hn => by
      obtain rfl := List.mem_singleton.mp hn
      exact .addLabel x c hc hNew rfl
    localRule := some (.unary x.val premises c deriveLabel) }

def stateAddGuard {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (x : s.forest.Node) (g : Guard) (hg : g ∈ sroiqGuards rank p) : SROIQState rank p where
  forest := s.forest.addGuard x g
  within := addGuard_within s.within hg
  bindings := ⟨s.bindings.nomComplete, s.bindings.anonComplete, s.bindings.nomFunctional, s.bindings.anonFunctional⟩
  geom := addGuard_geom s.geom x g
  abox := ⟨s.abox.root, s.abox.classAssertions, s.abox.objAssertions, s.abox.negObjAssertions,
    s.abox.sameInds, s.abox.diffInds, s.abox.dataAssertions, s.abox.negDataAssertions⟩
  nomsSound := s.nomsSound

private def stateAddKeyDisjoint {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (r₁ r₂ : s.forest.Node) (dp : IRI)
    (hr₁ : s.forest.isRoot r₁ = true) (hr₂ : s.forest.isRoot r₂ = true) :
    SROIQState rank p where
  forest := s.forest.addKeyDisjoint r₁ r₂ dp hr₁ hr₂
  within := addKeyDisjoint_within s.within r₁ r₂ dp hr₁ hr₂
  bindings := ⟨s.bindings.nomComplete, s.bindings.anonComplete, s.bindings.nomFunctional, s.bindings.anonFunctional⟩
  geom := addKeyDisjoint_geom s.geom r₁ r₂ dp hr₁ hr₂
  abox := addKeyDisjoint_aboxSeeded s.abox r₁ r₂ dp hr₁ hr₂
  nomsSound := s.nomsSound

def stateAddEdge {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (r : OrientedRole) (x y : s.forest.Node) (hr : r.1 ∈ sroiqRoleNames p)
    (hxy : s.forest.isRoot x = false → s.forest.isRoot y = true → s.forest.parent x ≠ y →
      s.forest.depth x + s.forest.nomLevel y ≤ sroiqMaxDepth rank p)
    (hyx : s.forest.isRoot x = true → s.forest.isRoot y = false → s.forest.parent y ≠ x →
      s.forest.depth y + s.forest.nomLevel x ≤ sroiqMaxDepth rank p) :
    SROIQState rank p where
  forest := s.forest.addEdge r x y
  within := addEdge_within s.within hr x y
  bindings := ⟨s.bindings.nomComplete, s.bindings.anonComplete, s.bindings.nomFunctional, s.bindings.anonFunctional⟩
  geom := addEdge_geom s.geom hxy hyx
  abox := addEdge_aboxSeeded s.abox r x y
  nomsSound := s.nomsSound

def stateAppendChildren {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (n : Nat) (x : s.forest.Node) (r : OrientedRole) (c : Concept)
    (hr : r.1 ∈ sroiqRoleNames p) (hc : c ∈ sroiqClos p)
    (hdepth : s.forest.depth x ≤ sroiqMaxDepth rank p) : SROIQState rank p where
  forest := s.forest.appendChildren n x r c
  within := appendChildren_within s.within hr hc
  bindings := appendChildren_bindings s.bindings n x r c
  geom := appendChildren_geom s.geom hdepth r c
  abox := appendChildren_aboxSeeded s.abox n x r c
  nomsSound := by
    intro ⟨a, y⟩ hm
    obtain ⟨⟨a', u⟩, hu, heq⟩ := List.mem_map.mp hm
    cases heq
    exact s.nomsSound (a, u) hu

def stateAppendNNRoots {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (m : Nat) (r : s.forest.Node) (hr : s.forest.isRoot r = true)
    (rel : OrientedRole) (c : Concept)
    (hrel : rel.1 ∈ sroiqRoleNames p) (hc : c ∈ sroiqClos p)
    (hlvl : s.forest.nomLevel r + 1 ≤ sroiqMaxDepth rank p) : SROIQState rank p where
  forest := s.forest.appendNNRoots m r hr rel c
  within := appendNNRoots_within s.within hr hrel hc
  bindings := appendNNRoots_bindings s.bindings m r hr rel c
  geom := appendNNRoots_geom s.geom hr hlvl rel c
  abox := appendNNRoots_aboxSeeded s.abox m r hr rel c
  nomsSound := by
    intro ⟨a, y⟩ hm
    obtain ⟨⟨a', u⟩, hu, heq⟩ := List.mem_map.mp hm
    cases heq
    exact s.nomsSound (a, u) hu

def stateMerge {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (keep drop : s.forest.Node) (hd : drop ≠ 0) (hk : keep ∈ s.forest.retained drop)
    (hvalid : s.forest.MergeValid keep drop)
    (hbr : s.forest.isRoot keep = true → s.forest.isRoot drop = false →
      s.forest.isRoot (s.forest.parent drop) = false → s.forest.parent (s.forest.parent drop) ≠ keep →
      s.forest.depth (s.forest.parent drop) + s.forest.nomLevel keep ≤ sroiqMaxDepth rank p) :
    SROIQState rank p where
  forest := s.forest.mergeForest keep drop hd hk hvalid
  within := mergeForest_within s.within hd hk hvalid
  bindings := mergeForest_bindings s.bindings hd hk hvalid
  geom := mergeForest_geom s.geom hd hk hvalid hbr
  abox := mergeForest_aboxSeeded s.abox hd hk hvalid
  nomsSound := by
    intro ⟨a, y⟩ hm
    obtain ⟨⟨a', u⟩, hu, hres⟩ := List.mem_filterMap.mp hm
    obtain ⟨u', _, heq⟩ := Option.map_eq_some_iff.mp hres
    cases heq
    exact s.nomsSound (a, u) hu

def closeStep {rank : Rank} {p : Problem} {s : SROIQState rank p}
    (hunsat : ∀ i : Interpretation datatypeMap, p.Models i → ∀ env, ¬ s.forest.Realizes i env)
    (clash : Option (NodeClash p) := none) : ExplainedStep rank p s where
  branches := []
  sound := fun i hm env hr => (hunsat i hm env hr).elim
  strict := fun _ h => (List.not_mem_nil h).elim
  clash := clash

/-! ### Inspection monad for fair rule sweeps -/

inductive Inspection (rank : Rank) (p : Problem) (s : SROIQState rank p) (done : Prop) where
  | step (t : ExplainedStep rank p s)
  | done (h : done)

def Inspection.mapDone {rank : Rank} {p : Problem} {s : SROIQState rank p}
    {P Q : Prop} (f : P → Q) : Inspection rank p s P → Inspection rank p s Q
  | .step t => .step t
  | .done h => .done (f h)

def Inspection.andThen {rank : Rank} {p : Problem} {s : SROIQState rank p}
    {P Q : Prop} (first : Inspection rank p s P) (second : P → Inspection rank p s Q) :
    Inspection rank p s (P ∧ Q) :=
  match first with
  | .step t => .step t
  | .done hp => (second hp).mapDone (fun hq => ⟨hp, hq⟩)

def inspectList {α : Type} {rank : Rank} {p : Problem} {s : SROIQState rank p}
    {P : α → Prop} : (xs : List α) → (∀ a ∈ xs, Inspection rank p s (P a)) →
    Inspection rank p s (∀ a ∈ xs, P a)
  | [], _ => .done (fun _ h => (List.not_mem_nil h).elim)
  | a :: xs, f =>
    match f a (List.mem_cons_self ..) with
    | .step t => .step t
    | .done ha =>
      (inspectList xs (fun b hb => f b (List.mem_cons_of_mem _ hb))).mapDone fun hxs b hb =>
        (List.mem_cons.mp hb).elim (· ▸ ha) (hxs b)

/-- Keep the callback for the original list. As the scan advances, only the
    proof that the uninspected suffix belongs to that list changes. -/
private def inspectListFrom {α : Type} {rank : Rank} {p : Problem} {s : SROIQState rank p}
    {P : α → Prop} (source : List α) (f : ∀ a ∈ source, Inspection rank p s (P a)) :
    (rest : List α) → rest ⊆ source → Inspection rank p s (∀ a ∈ rest, P a)
  | [], _ => .done (fun _ h => (List.not_mem_nil h).elim)
  | a :: rest, sub =>
    match f a (sub (List.mem_cons_self ..)) with
    | .step t => .step t
    | .done ha =>
      (inspectListFrom source f rest (fun _ h => sub (List.mem_cons_of_mem _ h))).mapDone
        fun hrest b hb => (List.mem_cons.mp hb).elim (· ▸ ha) (hrest b)

private theorem inspectListFrom_eq {α : Type} {rank : Rank} {p : Problem}
    {s : SROIQState rank p} {P : α → Prop} (source : List α)
    (f : ∀ a ∈ source, Inspection rank p s (P a)) (rest : List α)
    (sub : rest ⊆ source) :
    inspectListFrom source f rest sub = inspectList rest (fun _ h => f _ (sub h)) := by
  induction rest with
  | nil => rfl
  | cons a rest ih =>
    cases h : f a (sub List.mem_cons_self) with
    | step t => simp only [inspectListFrom, inspectList, h]
    | done ha =>
      simp only [inspectListFrom, inspectList, h]
      have tailSub : rest ⊆ source := fun _ hb => sub (List.mem_cons_of_mem a hb)
      exact congrArg
        (Inspection.mapDone (P := ∀ b ∈ rest, P b) (Q := ∀ b ∈ a :: rest, P b)
          (fun hrest b hb => (List.mem_cons.mp hb).elim (· ▸ ha) (hrest b)))
        (ih tailSub)

private def inspectListShared {α : Type} {rank : Rank} {p : Problem} {s : SROIQState rank p}
    {P : α → Prop} (xs : List α) (f : ∀ a ∈ xs, Inspection rank p s (P a)) :
    Inspection rank p s (∀ a ∈ xs, P a) :=
  inspectListFrom xs f xs (fun _ h => h)

@[csimp] theorem inspectList_eq_shared : @inspectList = @inspectListShared := by
  funext α rank p s P xs f
  exact (inspectListFrom_eq xs f xs (fun _ h => h)).symm

def inspectMatch {α β : Type} {rank : Rank} {p : Problem} {s : SROIQState rank p}
    {P : β → Prop} (xs : List α) (ext : α → Option β)
    (f : ∀ a ∈ xs, ∀ b, ext a = some b → Inspection rank p s (P b)) :
    Inspection rank p s (∀ a ∈ xs, ∀ b, ext a = some b → P b) :=
  inspectList (P := fun a => ∀ b, ext a = some b → P b) xs fun a ha =>
    match h : ext a with
    | some b => (f a ha b h).mapDone fun hb b' h' => (Option.some.inj h') ▸ hb
    | none => .done fun _ h' => by cases h'

def inspectNodes {rank : Rank} {p : Problem} {s : SROIQState rank p}
    {P : s.forest.Node → Prop} (f : ∀ x : s.forest.Node, Inspection rank p s (P x)) :
    Inspection rank p s (∀ x : s.forest.Node, P x) :=
  (inspectList (List.finRange (s.forest.size + 1)) (fun x _ => f x)).mapDone fun h x =>
    h x (List.mem_finRange x)

abbrev UnblockedIndex (b : BlockedForest) :=
  { lookup : b.Node → Bool // ∀ x, lookup x = b.isUnblockedBool x }

/-- Reuse the forest's blocking candidates and cache each node's status across the sweep. -/
def buildUnblockedIndex (b : BlockedForest) : UnblockedIndex b := by
  let blocked := b.reblock
  let rows := Vector.ofFn fun x : b.Node => Thunk.mk fun _ =>
    (blocked.blockedBy x).isNone && !(b.ancestors x).any (fun a => (blocked.blockedBy a).isSome)
  refine ⟨fun x => rows[x.val].get, ?_⟩
  intro x
  dsimp only [rows]
  rw [Vector.getElem_ofFn]
  rfl

theorem UnblockedIndex.isUnblocked {b : BlockedForest} (idx : UnblockedIndex b) {x : b.Node} :
    idx.val x = true ↔ b.reblock.Unblocked x :=
  (congrArg (· = true) (idx.property x)).to_iff.trans isUnblockedBool_iff

private local instance : Hashable Concept := ⟨hashConcept⟩
private local instance : LawfulHashable Concept := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

abbrev ExactLabelIndex (b : BlockedForest) :=
  { contains : b.Node → Concept → Bool // ∀ x c, contains x c = (b.labels x).contains c }

/-- Build a membership row only when a rule queries it. All scans in the sweep
    share the row, and the original lists still determine scan order. -/
def buildExactLabelIndex (b : BlockedForest) : ExactLabelIndex b := by
  let rows := Vector.ofFn fun x : b.Node => Thunk.mk fun _ => Std.HashSet.ofList (b.labels x)
  refine ⟨fun x c => rows[x.val].get.contains c, ?_⟩
  intro x c
  dsimp only [rows]
  rw [Vector.getElem_ofFn]
  exact Std.HashSet.contains_ofList

theorem ExactLabelIndex.contains_iff {b : BlockedForest} (index : ExactLabelIndex b)
    {x : b.Node} {c : Concept} : index.val x c = true ↔ c ∈ b.labels x :=
  (congrArg (· = true) (index.property x c)).to_iff.trans List.contains_iff_mem

private local instance : Hashable Guard :=
  ⟨fun g => mixHash g.state.hashCode (hashConcept g.filler)⟩
private local instance : LawfulHashable Guard := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

/-- Guard membership by hash row. Guard lists are compared structurally (regex trees), so
    linear `contains` in the guard-step scans was quadratic in guards per edge. -/
abbrev GuardIndex (b : BlockedForest) :=
  { contains : b.Node → Guard → Bool // ∀ x g, contains x g = (b.guardLabels x).contains g }

def buildGuardIndex (b : BlockedForest) : GuardIndex b := by
  let rows := Vector.ofFn fun x : b.Node => Thunk.mk fun _ => Std.HashSet.ofList (b.guardLabels x)
  refine ⟨fun x g => rows[x.val].get.contains g, ?_⟩
  intro x g
  dsimp only [rows]
  rw [Vector.getElem_ofFn]
  exact Std.HashSet.contains_ofList

theorem GuardIndex.contains_iff {b : BlockedForest} (index : GuardIndex b)
    {x : b.Node} {g : Guard} : index.val x g = true ↔ g ∈ b.guardLabels x :=
  (congrArg (· = true) (index.property x g)).to_iff.trans List.contains_iff_mem

private def directedEdgePair (x y : α) (r : OrientedRole) : List (α × α × OrientedRole) :=
  [(x, y, r), (y, x, converse r)]

/-- Enumerate stored edges in both orientations from the four parts of the forest. -/
def storedEdges (b : BlockedForest) : List (b.Node × b.Node × OrientedRole) :=
  (b.rootEdges.flatMap fun (r, x, y) => directedEdgePair x y (r, false)) ++
  (List.finRange (b.size + 1)).flatMap fun x =>
    ((b.loops x).flatMap fun r => directedEdgePair x x (r, false)) ++
    (((b.down x).filter fun _ => !b.isRoot x).flatMap
      fun r => directedEdgePair (b.parent x) x (r, false)) ++
    (((b.up x).filter fun _ => !b.isRoot x).flatMap
      fun r => directedEdgePair x (b.parent x) (r, false)) ++
    ((b.toRoot x).flatMap fun (r, y) => directedEdgePair x y r)

theorem mem_storedEdges {b : BlockedForest} {x y : b.Node} {r : OrientedRole} :
    (x, y, r) ∈ storedEdges b ↔ b.Edge r x y := by
  have rootMem (a : IRI) (u v : b.Node) :
      (b.isRoot u = true ∧ b.isRoot v = true ∧ (a, u, v) ∈ b.rootEdges) ↔
        (a, u, v) ∈ b.rootEdges :=
    ⟨fun h => h.2.2, fun h => ⟨(b.rootEdges_valid _ h).1, (b.rootEdges_valid _ h).2.1, h⟩⟩
  have rootMemRev (a : IRI) (u v : b.Node) :
      (b.isRoot u = true ∧ b.isRoot v = true ∧ (a, v, u) ∈ b.rootEdges) ↔
        (a, v, u) ∈ b.rootEdges :=
    ⟨fun h => h.2.2, fun h => ⟨(b.rootEdges_valid _ h).2.1, (b.rootEdges_valid _ h).1, h⟩⟩
  obtain ⟨rn, _ | _⟩ := r <;>
    simp only [storedEdges, directedEdgePair, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.mem_finRange, List.mem_filter, List.not_mem_nil, true_and, or_false,
      Prod.mk.injEq, Prod.exists, Edge, Child, Down, RootEdge, converse,
      Bool.not_eq_true', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
    simp only [rootMem, rootMemRev] <;>
    grind (splits := 25)

/-! ### 1. Clash detection -/

def inspectClash {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (s : SROIQState rank p)
    (rootResult : {r // r = solveDataCSP (s.forest.rootDataCSP p)})
    (labels : ExactLabelIndex s.forest)
    (unblocked : UnblockedIndex s.forest)
    (edges : {es // es = storedEdges s.forest}) :
    Inspection rank p s (s.forest.reblock.BlockedClashFree p) :=
  let b := s.forest
  let hi := p.sroiqdInput hsroiqd
  let c1 : Inspection rank p s (∀ x, .bottom ∉ b.labels x) :=
    inspectNodes fun x =>
      if h : labels.val x .bottom then
        .step (closeStep (fun _ _ _ hr => hr.labels x .bottom (labels.contains_iff.mp h))
          (some (.bottom p x.val)))
      else
        .done fun hm => h (labels.contains_iff.mpr hm)
  let c2 : Inspection rank p s (∀ x a, .lit a true ∈ b.labels x → .lit a false ∉ b.labels x) :=
    inspectNodes fun x =>
      (inspectMatch (b.labels x) (fun | .lit a true => some a | _ => none) fun c hc a ha =>
        have hc' : .lit a true ∈ b.labels x := by
          cases c with
          | lit a' sign => cases sign <;> cases ha; exact hc
          | _ => cases ha
        if h : labels.val x (.lit a false) then
          .step (closeStep (fun _ _ _ hr =>
            hr.labels x (.lit a false) (labels.contains_iff.mp h) (hr.labels x (.lit a true) hc'))
            (some (.dual p x.val (.lit a true))))
        else
          .done fun hm => h (labels.contains_iff.mpr hm)).mapDone fun h a ht hf => h (.lit a true) ht a rfl hf
  let c3 : Inspection rank p s (∀ x, (x, x) ∉ b.unequal) :=
    inspectNodes fun x =>
      if h : b.unequal.contains (x, x) then
        .step (closeStep fun _ _ _ hr => hr.unequal x x (List.contains_iff_mem.mp h) rfl)
      else
        .done fun hm => h (List.contains_iff_mem.mpr hm)
  let c4 : Inspection rank p s (∀ x ind, .nom ind false ∈ b.labels x → ¬ b.BoundTo ind x) :=
    inspectNodes fun x =>
      (inspectMatch (b.labels x) (fun | .nom ind false => some ind | _ => none) fun c hc ind hind =>
        have hc' : .nom ind false ∈ b.labels x := by
          cases c with
          | nom ind' sign => cases sign <;> cases hind; exact hc
          | _ => cases hind
        if h : b.boundToBool ind x then
          .step (closeStep fun i _ env hr => by
            have hneg : env x ≠ i.individuals ind := hr.labels x (.nom ind false) hc'
            have hbd := boundToBool_iff.mp h
            cases ind with
            | named a => exact hneg (hr.noms a x hbd)
            | anonymous d l => exact hneg (hr.anons (d, l) x hbd))
        else
          .done fun hbd => h (boundToBool_iff.mpr hbd)).mapDone fun h ind hnom hbd => h (.nom ind false) hnom ind rfl hbd
  let c5 : Inspection rank p s (∀ r ∈ p.chars.irreflexive, ∀ x, ¬ b.Edge (r, false) x x) :=
    inspectList p.chars.irreflexive fun r hr =>
      inspectNodes fun x =>
        if h : b.edgeBool (r, false) x x then
          .step (closeStep fun i hm env hreal =>
            hm.irreflexive r hr (env x) (hreal.edges (r, false) x x (edgeBool_iff.mp h)))
        else
          .done fun he => h (edgeBool_iff.mpr he)
  -- Asymmetry and role disjointness scan the stored edges (`mem_storedEdges`), not all
  -- node pairs: O(|edges|) instead of O(n²) `edgeBool` calls per step.
  let c6 : Inspection rank p s (∀ r ∈ p.chars.asymmetric, ∀ x y, b.Edge (r, false) x y → ¬ b.Edge (r, false) y x) :=
    (inspectList (P := fun r : IRI =>
        ∀ e ∈ edges.val, e.2.2 = (r, false) → ¬ b.Edge (r, false) e.2.1 e.1) p.chars.asymmetric fun r hr =>
      inspectList (P := fun (x, y, e) => e = (r, false) → ¬ b.Edge (r, false) y x)
        edges.val fun (x, y, e) he =>
          if he' : e = (r, false) then
            if h : b.edgeBool (r, false) y x then
              have h1 : b.Edge (r, false) x y := he' ▸ mem_storedEdges.mp (edges.property ▸ he)
              .step (closeStep fun i hm env hreal =>
                hm.asymmetric r hr (env x) (env y) (hreal.edges (r, false) x y h1)
                  (hreal.edges (r, false) y x (edgeBool_iff.mp h)))
            else
              .done fun _ h2 => h (edgeBool_iff.mpr h2)
          else
            .done fun h => (he' h).elim).mapDone
      fun h r hr x y h1 => h r hr (x, y, (r, false)) (edges.property.symm ▸ mem_storedEdges.mpr h1) rfl
  let c7 : Inspection rank p s (∀ q ∈ p.chars.disjoint, ∀ x y, ¬ (b.Edge q.1 x y ∧ b.Edge q.2 x y)) :=
    (inspectList (P := fun q : OrientedRole × OrientedRole =>
        ∀ e ∈ edges.val, e.2.2 = q.1 → ¬ b.Edge q.2 e.1 e.2.1) p.chars.disjoint fun q hq =>
      inspectList (P := fun (x, y, r) => r = q.1 → ¬ b.Edge q.2 x y)
        edges.val fun (x, y, r) he =>
          if hr : r = q.1 then
            if h2 : b.edgeBool q.2 x y then
              have h1 : b.Edge q.1 x y := hr ▸ mem_storedEdges.mp (edges.property ▸ he)
              .step (closeStep fun i hm env hreal =>
                hm.disjoint q hq (env x) (env y)
                  ⟨hreal.edges q.1 x y h1, hreal.edges q.2 x y (edgeBool_iff.mp h2)⟩)
            else
              .done fun _ he2 => h2 (edgeBool_iff.mpr he2)
          else
            .done fun h => (hr h).elim).mapDone
      fun h q hq x y hxy => h q hq (x, y, q.1) (edges.property.symm ▸ mem_storedEdges.mpr hxy.1) rfl hxy.2
  let c8 : Inspection rank p s (∀ x r, .self r false ∈ b.labels x → ¬ b.Edge r x x) :=
    inspectNodes fun x =>
      (inspectMatch (b.labels x) (fun | .self r false => some r | _ => none) fun c hc r hr =>
        have hc' : .self r false ∈ b.labels x := by
          cases c with
          | self r' sign => cases sign <;> cases hr; exact hc
          | _ => cases hr
        if h : b.edgeBool r x x then
          .step (closeStep fun i _ env hreal =>
            hreal.labels x (.self r false) hc' (hreal.edges r x x (edgeBool_iff.mp h)))
        else
          .done fun he => h (edgeBool_iff.mpr he)).mapDone fun h r hs he => h (.self r false) hs r rfl he
  let c9 : Inspection rank p s ((solveDataCSP (b.rootDataCSP p)).isSome = true) :=
    match hsol : rootResult.val with
    | some _ => .done (by rw [← rootResult.property, hsol]; rfl)
    | none =>
      .step (closeStep fun i hm env hreal =>
        solveDataCSP_none_unsat (b.rootDataCSP_isSROIQD hi s.within.labels)
          (rootResult.property.symm.trans hsol)
          (b.rootDataCSP_realizes hm hreal))
  let c10 : Inspection rank p s (∀ x, b.reblock.Unblocked x → b.isRoot x = false →
      (solveDataCSP (b.nodeDataCSP p x)).isSome = true) :=
    inspectNodes fun x =>
      if hcond : unblocked.val x = true ∧ b.isRoot x = false then
        match hsol : solveDataCSP (b.nodeDataCSP p x) with
        | some _ => .done (fun _ _ => rfl)
        | none =>
          .step (closeStep fun i hm env hreal =>
            solveDataCSP_none_unsat (b.nodeDataCSP_isSROIQD hi s.within.labels x) hsol
              (b.nodeDataCSP_realizes hm hreal x))
      else
        .done fun hux hnr => (hcond ⟨unblocked.isUnblocked.mpr hux, hnr⟩).elim
  (((c1.andThen fun _ => c2).andThen fun _ =>
    (c3.andThen fun _ => c4)).andThen (fun _ =>
      (c5.andThen fun _ => c6).andThen fun _ => (c7.andThen fun _ => c8))).andThen
    (fun _ => c9.andThen fun _ => c10) |>.mapDone
    fun ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩, ⟨h9, h10⟩⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-! ### 2. Root-to-root merge helper -/

private def rootMergeStep {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (r₁ r₂ : s.forest.Node) (hr₁ : s.forest.isRoot r₁ = true) (hr₂ : s.forest.isRoot r₂ = true)
    (hne : r₁ ≠ r₂)
    (heqModel : ∀ i : Interpretation datatypeMap, p.Models i → ∀ env,
      s.forest.Realizes i env → env r₁ = env r₂) :
    ExplainedStep rank p s :=
  if hrec : s.forest.recordedDistinctBool r₁ r₂ then
    closeStep fun i hm env hreal => by
      have heq := heqModel i hm env hreal
      rcases recordedDistinctBool_iff.mp hrec with h | h
      · exact hreal.unequal r₁ r₂ h heq
      · exact hreal.unequal r₂ r₁ h heq.symm
  else
    let spec := orientRootMerge_spec hne s.geom.nomLevel0
    let pair := s.forest.orientRootMerge r₁ r₂
    let keep := pair.1
    let drop := pair.2
    have hcases : (keep = r₁ ∧ drop = r₂) ∨ (keep = r₂ ∧ drop = r₁) := spec.1
    have hkd : keep ≠ drop := spec.2.1
    have hd0 : drop ≠ 0 := spec.2.2.1
    have hlvl : s.forest.nomLevel keep ≤ s.forest.nomLevel drop := spec.2.2.2
    have hkr : s.forest.isRoot keep = true := hcases.elim (fun h => h.1 ▸ hr₁) (fun h => h.1 ▸ hr₂)
    have hdr : s.forest.isRoot drop = true := hcases.elim (fun h => h.2 ▸ hr₂) (fun h => h.2 ▸ hr₁)
    have hk : keep ∈ s.forest.retained drop := retained_of_isRoot hkr hkd
    have hvalid : s.forest.MergeValid keep drop := .inl ⟨hkr, fun _ => hlvl⟩
    let next := stateMerge s keep drop hd0 hk hvalid (fun _ hf => by rw [hdr] at hf; cases hf)
    { branches := [next]
      sound := fun i hm env hreal => by
        have heq := heqModel i hm env hreal
        have heq' : env keep = env drop := hcases.elim
          (fun h => by rw [h.1, h.2]; exact heq)
          (fun h => by rw [h.1, h.2]; exact heq.symm)
        exact ⟨next, List.mem_cons_self .., _, mergeForest_realizes hreal hd0 hk hvalid heq'⟩
      strict := fun b' hb' => by
        obtain rfl := List.mem_singleton.mp hb'
        exact .rootMerge keep drop hd0 hk hvalid hdr rfl }

/-! ### 3. Positive nominal merging (`nomPos`) -/

private def findBoundRoot (b : BlockedForest) : Individual → Option b.Node
  | .named a => (b.noms.find? (fun q => q.1 == a)).map Prod.snd
  | .anonymous d l => (b.anons.find? (fun q => q.1 == (d, l))).map Prod.snd

private theorem findBoundRoot_some {b : BlockedForest} {ind : Individual} {r : b.Node}
    (h : b.findBoundRoot ind = some r) : b.BoundTo ind r := by
  cases ind with
  | named a =>
    obtain ⟨⟨a', r'⟩, hfind, heq⟩ := Option.map_eq_some_iff.mp h
    dsimp at heq; subst heq
    have ha : a' = a := beq_iff_eq.mp (List.find?_some (p := fun q : IRI × b.Node => q.1 == a) hfind)
    exact ha ▸ List.mem_of_find?_eq_some hfind
  | anonymous d l =>
    obtain ⟨⟨k', r'⟩, hfind, heq⟩ := Option.map_eq_some_iff.mp h
    dsimp at heq; subst heq
    have hk : k' = (d, l) := beq_iff_eq.mp (List.find?_some (p := fun q : (String × String) × b.Node => q.1 == (d, l)) hfind)
    have hmem := List.mem_of_find?_eq_some hfind
    rw [hk] at hmem; exact hmem

private theorem findBoundRoot_none {b : BlockedForest} {ind : Individual}
    (h : b.findBoundRoot ind = none) {r : b.Node} : ¬ b.BoundTo ind r := by
  cases ind with
  | named a =>
    intro hm
    cases hf : b.noms.find? (fun q => q.1 == a) with
    | some q => simp [findBoundRoot, hf] at h
    | none =>
      have hbad := List.find?_eq_none.mp hf (a, r) hm
      simp at hbad
  | anonymous d l =>
    intro hm
    cases hf : b.anons.find? (fun q => q.1 == (d, l)) with
    | some q => simp [findBoundRoot, hf] at h
    | none =>
      have hbad := List.find?_eq_none.mp hf ((d, l), r) hm
      simp at hbad

def inspectNomPos {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (unblocked : UnblockedIndex s.forest) :
    Inspection rank p s (∀ x, s.forest.reblock.Unblocked x →
      ∀ ind r, .nom ind true ∈ s.forest.labels x → s.forest.BoundTo ind r → x = r) :=
  let b := s.forest
  inspectNodes fun x =>
    if hux : unblocked.val x then
      (inspectMatch (P := fun ind => ∀ r, b.BoundTo ind r → x = r)
        (b.labels x) (fun | .nom ind true => some ind | _ => none) fun c hc ind hind =>
        have hc' : .nom ind true ∈ b.labels x := by
          cases c with
          | nom ind' sign => cases sign <;> cases hind; exact hc
          | _ => cases hind
        match hfind : b.findBoundRoot ind with
        | none => .done fun r hbd => (findBoundRoot_none hfind hbd).elim
        | some r =>
          have hbd : b.BoundTo ind r := findBoundRoot_some hfind
          have heqModel : ∀ i : Interpretation datatypeMap, p.Models i → ∀ env,
              b.Realizes i env → env x = env r := fun i _ env hreal => by
            have hx : env x = i.individuals ind := hreal.labels x (.nom ind true) hc'
            have hr : env r = i.individuals ind := by
              cases ind with
              | named a => exact hreal.noms a r hbd
              | anonymous d l => exact hreal.anons (d, l) r hbd
            exact hx.trans hr.symm
          if hxr : x = r then
            .done fun r' hbd' => hxr.trans (s.bindings.ind_unique hbd hbd')
          else if hrx : b.isRoot x = true then
            .step (rootMergeStep s x r hrx hbd.isRoot hxr heqModel)
          else
            if hrec : b.recordedDistinctBool r x then
              .step (closeStep fun i hm env hreal => by
                have heq := heqModel i hm env hreal
                rcases recordedDistinctBool_iff.mp hrec with h | h
                · exact hreal.unequal r x h heq.symm
                · exact hreal.unequal x r h heq)
            else
              have hxnr : b.isRoot x = false := Bool.eq_false_iff.mpr hrx
              have hx0 : x ≠ 0 := fun h => by rw [h, b.root0] at hxnr; cases hxnr
              have hk : r ∈ b.retained x := retained_of_isRoot hbd.isRoot (Ne.symm hxr)
              have hvalid : b.MergeValid r x := .inl ⟨hbd.isRoot, fun h => by rw [hxnr] at h; cases h⟩
              have hlvl0 : b.nomLevel r = 0 := by
                cases ind with
                | named a => exact s.geom.boundNomZero a r hbd
                | anonymous d l => exact s.geom.boundAnonZero (d, l) r hbd
              have hbr : b.isRoot r = true → b.isRoot x = false →
                  b.isRoot (b.parent x) = false → b.parent (b.parent x) ≠ r →
                  b.depth (b.parent x) + b.nomLevel r ≤ sroiqMaxDepth rank p := fun _ _ _ _ => by
                have hdx : b.depth x ≤ sroiqMaxDepth rank p :=
                  unblocked_depth_le s.within (unblocked.isUnblocked.mp hux)
                have hch : b.Child (b.parent x) x := ⟨hxnr, rfl⟩
                have hdp := depth_child hch
                omega
              let next := stateMerge s r x hx0 hk hvalid hbr
              .step {
                branches := [next]
                sound := fun i hm env hreal =>
                  ⟨next, List.mem_cons_self .., _,
                    mergeForest_realizes hreal hx0 hk hvalid (heqModel i hm env hreal).symm⟩
                strict := fun b' hb' => by
                  obtain rfl := List.mem_singleton.mp hb'
                  exact .blockableMerge r x hx0 hk hvalid hxnr
                    (fun h => hrec (recordedDistinctBool_iff.mpr h)) rfl }).mapDone fun h _ ind r hnom hbd =>
        h (.nom ind true) hnom ind rfl r hbd
    else
      .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim

/-! ### 4. `HasKey` rules (`keyCls`, `keyObjSplit`, `keyMerge`) -/

def inspectKeyCls {rank : Rank} {p : Problem} (s : SROIQState rank p) :
    Inspection rank p s (∀ k ∈ p.keys, ∀ x, s.forest.isNamedRoot x = true →
      k.cls ∈ s.forest.labels x ∨ k.cls.dual ∈ s.forest.labels x) :=
  let b := s.forest
  inspectList p.keys fun k hk =>
    inspectNodes fun x =>
      if hnr : b.isNamedRoot x = true then
        if h1 : (b.labels x).contains k.cls then
          .done fun _ => .inl (List.contains_iff_mem.mp h1)
        else if h2 : (b.labels x).contains k.cls.dual then
          .done fun _ => .inr (List.contains_iff_mem.mp h2)
        else
          have ⟨hc1, hc2⟩ := key_cls_mem_sroiqClos hk
          let s1 := stateAddLabel s x k.cls hc1
          let s2 := stateAddLabel s x k.cls.dual hc2
          .step {
            branches := [s1, s2]
            sound := fun i _ env hreal => by
              rcases holds_or_dual i (env x) k.cls with h | h
              · exact ⟨s1, List.mem_cons_self .., env, addLabel_realizes hreal h⟩
              · exact ⟨s2, List.mem_cons_of_mem _ (List.mem_cons_self ..), env, addLabel_realizes hreal h⟩
            strict := fun b' hb' => by
              rcases List.mem_cons.mp hb' with rfl | hb'
              · exact .addLabel x k.cls hc1 (fun hm => h1 (List.contains_iff_mem.mpr hm)) rfl
              · obtain rfl := List.mem_singleton.mp hb'
                exact .addLabel x k.cls.dual hc2 (fun hm => h2 (List.contains_iff_mem.mpr hm)) rfl
            localRule := some (.split p x.val k.cls) }
      else
        .done fun h => (hnr h).elim

def inspectKeyObjSplit {rank : Rank} {p : Problem} (s : SROIQState rank p) :
    Inspection rank p s (∀ k ∈ p.keys, ∀ r ∈ k.objProps, ∀ x, s.forest.isNamedRoot x = true →
      ∀ a z, (a, z) ∈ s.forest.noms →
        s.forest.Edge r x z ∨ .all r (.nom (.named a) false) ∈ s.forest.labels x) :=
  let b := s.forest
  inspectList p.keys fun k hk =>
    inspectList k.objProps fun r hr =>
      inspectNodes fun x =>
        if hnr : b.isNamedRoot x = true then
          (inspectList (P := fun q =>
              b.Edge r x q.2 ∨ .all r (.nom (.named q.1) false) ∈ b.labels x)
            b.noms fun q hq =>
            let a := q.1
            let z := q.2
            if he : b.edgeBool r x z then
              .done (.inl (edgeBool_iff.mp he))
            else if ha : (b.labels x).contains (.all r (.nom (.named a) false)) then
              .done (.inr (List.contains_iff_mem.mp ha))
            else
              have hxr : b.isRoot x = true := isNamedRoot_isRoot hnr
              have hzr : b.isRoot z = true := b.noms_valid q hq
              have hrn : r.1 ∈ sroiqRoleNames p := sroiqRoleNames_of_key hk hr
              have hcl : .all r (.nom (.named a) false) ∈ sroiqClos p :=
                key_objSplit_mem_sroiqClos hk hr (s.nomsSound q hq)
              let s1 := stateAddEdge s r x z hrn
                (fun hf => by rw [hxr] at hf; cases hf)
                (fun _ hf => by rw [hzr] at hf; cases hf)
              let s2 := stateAddLabel s x (.all r (.nom (.named a) false)) hcl
              .step {
                branches := [s1, s2]
                sound := fun i _ env hreal => by
                  by_cases hrel : holdsOriented i r (env x) (env z)
                  · exact ⟨s1, List.mem_cons_self .., env, addEdge_realizes hreal hrel⟩
                  · refine ⟨s2, List.mem_cons_of_mem _ (List.mem_cons_self ..), env,
                      addLabel_realizes hreal ?_⟩
                    intro w hw heqw
                    have hz : env z = i.individuals (.named a) := hreal.noms a z hq
                    exact hrel (heqw.trans hz.symm ▸ hw)
                strict := fun b' hb' => by
                  rcases List.mem_cons.mp hb' with rfl | hb'
                  · exact .addEdge r x z hrn (.inr (.inl ⟨hxr, hzr⟩))
                      (fun h => he (edgeBool_iff.mpr h)) rfl
                  · obtain rfl := List.mem_singleton.mp hb'
                    exact .addLabel x _ hcl (fun h => ha (List.contains_iff_mem.mpr h)) rfl }).mapDone
            fun h _ a z haz => h (a, z) haz
        else
          .done fun h => (hnr h).elim

private def keyMatches (b : BlockedForest) (k : KeyAxiom) (x y : b.Node) : Bool :=
  k.objProps.all fun r =>
    (List.finRange (b.size + 1)).any fun z =>
      b.isNamedRoot z && b.edgeBool r x z && b.edgeBool r y z

private theorem keyMatches_iff {b : BlockedForest} {k : KeyAxiom} {x y : b.Node} :
    b.keyMatches k x y = true ↔
      ∀ r ∈ k.objProps, ∃ z, b.isNamedRoot z = true ∧ b.Edge r x z ∧ b.Edge r y z := by
  unfold keyMatches
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, edgeBool_iff,
    List.mem_finRange, true_and]
  constructor
  · intro h r hr; obtain ⟨z, ⟨hz, h1⟩, h2⟩ := h r hr; exact ⟨z, hz, h1, h2⟩
  · intro h r hr; obtain ⟨z, hz, h1, h2⟩ := h r hr; exact ⟨z, ⟨hz, h1⟩, h2⟩

private def keyDataBranches {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (k : KeyAxiom) (hk : k ∈ p.keys) (x y : s.forest.Node)
    (hxr : s.forest.isRoot x = true) (hyr : s.forest.isRoot y = true) :
    (dps : List IRI) → (∀ dp ∈ dps, dp ∈ k.dataProps ∧ (x, y, dp) ∉ s.forest.keyDisjoint) →
    { bs : List (SROIQState rank p) //
      (∀ dp ∈ dps, ∃ next ∈ bs, ∀ i env, s.forest.Realizes i env →
        (∀ z : i.Data, ¬ (i.dataProperties dp (env x) z ∧ i.dataProperties dp (env y) z)) →
        ∃ env', next.forest.Realizes i env') ∧
      (∀ next ∈ bs, SROIQStrictStep rank p s.forest next.forest) }
  | [], _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | dp :: dps, hsub =>
    let tail := keyDataBranches s k hk x y hxr hyr dps
      (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
    have ⟨hdpMem, hdpNo⟩ := hsub dp (List.mem_cons_self ..)
    have hdpIn : dp ∈ sroiqDataProps p := key_dataProp_mem_sroiqDataProps hk hdpMem
    let head := stateAddKeyDisjoint s x y dp hxr hyr
    ⟨head :: tail.1,
      fun d hd => by
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact ⟨head, List.mem_cons_self .., fun i env hreal hdisj =>
            ⟨env, addKeyDisjoint_realizes hreal hxr hyr hdisj⟩⟩
        · obtain ⟨next, hmem, hmk⟩ := tail.2.1 d hd'
          exact ⟨next, List.mem_cons_of_mem _ hmem, hmk⟩,
      fun b' hb' => by
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact .addKeyDisjoint x y dp hxr hyr hdpIn hdpNo rfl
        · exact tail.2.2 b' hb'⟩

def inspectKeyMerge {rank : Rank} {p : Problem} (s : SROIQState rank p) :
    Inspection rank p s (∀ k ∈ p.keys, ∀ x y, s.forest.isNamedRoot x = true →
      s.forest.isNamedRoot y = true → k.cls ∈ s.forest.labels x → k.cls ∈ s.forest.labels y →
      (∀ r ∈ k.objProps, ∃ z, s.forest.isNamedRoot z = true ∧
        s.forest.Edge r x z ∧ s.forest.Edge r y z) →
      x = y ∨ ∃ dp ∈ k.dataProps, (x, y, dp) ∈ s.forest.keyDisjoint) :=
  let b := s.forest
  inspectList p.keys fun k hk =>
    inspectNodes fun x =>
      inspectNodes fun y =>
        if hcond : x ≠ y ∧ b.isNamedRoot x = true ∧ b.isNamedRoot y = true ∧
            (b.labels x).contains k.cls = true ∧ (b.labels y).contains k.cls = true ∧
            b.keyMatches k x y = true ∧
            k.dataProps.any (fun dp => b.keyDisjoint.contains (x, y, dp)) = false then
          have hxr : b.isRoot x = true := isNamedRoot_isRoot hcond.2.1
          have hyr : b.isRoot y = true := isNamedRoot_isRoot hcond.2.2.1
          have hnoData : ∀ dp ∈ k.dataProps, dp ∈ k.dataProps ∧ (x, y, dp) ∉ b.keyDisjoint := by
            intro dp hdp
            refine ⟨hdp, fun hmem => ?_⟩
            have hany : k.dataProps.any (fun d => b.keyDisjoint.contains (x, y, d)) = true :=
              List.any_eq_true.mpr ⟨dp, hdp, List.contains_iff_mem.mpr hmem⟩
            rw [hcond.2.2.2.2.2.2] at hany
            cases hany
          let dataBs := keyDataBranches s k hk x y hxr hyr k.dataProps hnoData
          have hmodelOr : ∀ i : Interpretation datatypeMap, p.Models i → ∀ env,
              b.Realizes i env →
              env x = env y ∨
              ∃ dp ∈ k.dataProps, ∀ z : i.Data,
                ¬ (i.dataProperties dp (env x) z ∧ i.dataProperties dp (env y) z) := by
            intro i hm env hreal
            classical
            by_cases hall : ∀ dp ∈ k.dataProps, ∃ z : i.Data,
                i.dataProperties dp (env x) z ∧ i.dataProperties dp (env y) z
            · left
              obtain ⟨ax, hax⟩ := isNamedRoot_iff.mp hcond.2.1
              obtain ⟨ay, hay⟩ := isNamedRoot_iff.mp hcond.2.2.1
              have hnx : i.named (env x) := (hreal.noms ax x hax).symm ▸ i.namedIndividual ax
              have hny : i.named (env y) := (hreal.noms ay y hay).symm ▸ i.namedIndividual ay
              have hcx := hreal.labels x k.cls (List.contains_iff_mem.mp hcond.2.2.2.1)
              have hcy := hreal.labels y k.cls (List.contains_iff_mem.mp hcond.2.2.2.2.1)
              have hobj : ∀ r ∈ k.objProps, ∃ z, i.named z ∧
                  holdsOriented i r (env x) z ∧ holdsOriented i r (env y) z := by
                intro r hr
                obtain ⟨z, hzn, hxz, hyz⟩ := keyMatches_iff.mp hcond.2.2.2.2.2.1 r hr
                obtain ⟨az, haz⟩ := isNamedRoot_iff.mp hzn
                exact ⟨env z, (hreal.noms az z haz).symm ▸ i.namedIndividual az,
                  hreal.edges r x z hxz, hreal.edges r y z hyz⟩
              exact hm.keys k hk (env x) (env y) hcx hcy hnx hny hobj hall
            · right
              obtain ⟨dp, hnotImp⟩ := Classical.not_forall.mp hall
              have hdp : dp ∈ k.dataProps :=
                Classical.byContradiction fun hndp => hnotImp fun h => (hndp h).elim
              have hnoZ : ¬ ∃ z, i.dataProperties dp (env x) z ∧ i.dataProperties dp (env y) z :=
                fun hex => hnotImp fun _ => hex
              exact ⟨dp, hdp, fun z hz => hnoZ ⟨z, hz⟩⟩
          if hrec : b.recordedDistinctBool x y then
            .step {
              branches := dataBs.1
              sound := fun i hm env hreal => by
                rcases hmodelOr i hm env hreal with heq | ⟨dp, hdp, hdisj⟩
                · exfalso
                  rcases recordedDistinctBool_iff.mp hrec with h | h
                  · exact hreal.unequal x y h heq
                  · exact hreal.unequal y x h heq.symm
                · obtain ⟨next, hmem, hmk⟩ := dataBs.2.1 dp hdp
                  exact ⟨next, hmem, hmk i env hreal hdisj⟩
              strict := dataBs.2.2 }
          else
            let spec := orientRootMerge_spec hcond.1 s.geom.nomLevel0
            let pair := b.orientRootMerge x y
            let keep := pair.1
            let drop := pair.2
            have hcases : (keep = x ∧ drop = y) ∨ (keep = y ∧ drop = x) := spec.1
            have hkd : keep ≠ drop := spec.2.1
            have hd0 : drop ≠ 0 := spec.2.2.1
            have hlvl : b.nomLevel keep ≤ b.nomLevel drop := spec.2.2.2
            have hkr : b.isRoot keep = true := hcases.elim (fun h => h.1 ▸ hxr) (fun h => h.1 ▸ hyr)
            have hdr : b.isRoot drop = true := hcases.elim (fun h => h.2 ▸ hyr) (fun h => h.2 ▸ hxr)
            have hk : keep ∈ b.retained drop := retained_of_isRoot hkr hkd
            have hvalid : b.MergeValid keep drop := .inl ⟨hkr, fun _ => hlvl⟩
            let mergeNext := stateMerge s keep drop hd0 hk hvalid (fun _ hf => by rw [hdr] at hf; cases hf)
            .step {
              branches := mergeNext :: dataBs.1
              sound := fun i hm env hreal => by
                rcases hmodelOr i hm env hreal with heq | ⟨dp, hdp, hdisj⟩
                · have heq' : env keep = env drop := hcases.elim
                    (fun h => by rw [h.1, h.2]; exact heq)
                    (fun h => by rw [h.1, h.2]; exact heq.symm)
                  exact ⟨mergeNext, List.mem_cons_self .., _,
                    mergeForest_realizes hreal hd0 hk hvalid heq'⟩
                · obtain ⟨next, hmem, hmk⟩ := dataBs.2.1 dp hdp
                  exact ⟨next, List.mem_cons_of_mem _ hmem, hmk i env hreal hdisj⟩
              strict := fun b' hb' => by
                rcases List.mem_cons.mp hb' with rfl | hb'
                · exact .rootMerge keep drop hd0 hk hvalid hdr rfl
                · exact dataBs.2.2 b' hb' }
        else
          .done fun hx hy hcx hcy hm => by
            by_cases hxy : x = y
            · exact .inl hxy
            · right
              cases hany : k.dataProps.any (fun dp => b.keyDisjoint.contains (x, y, dp)) with
              | true =>
                obtain ⟨dp, hdp, hmem⟩ := List.any_eq_true.mp hany
                exact ⟨dp, hdp, List.contains_iff_mem.mp hmem⟩
              | false =>
                exact (hcond ⟨hxy, hx, hy, List.contains_iff_mem.mpr hcx,
                  List.contains_iff_mem.mpr hcy, keyMatches_iff.mpr hm, hany⟩).elim


end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
