import Std.Data.HashMap
import Std.Data.HashSet.Lemmas
import Sabrina.Semantics.SROIQD.ConceptHash
import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQOps
import Sabrina.Calculi.Tableau.DecisionProcedure

/-!
Checked tableau search, fairness, strict step classification, and fuel-free
accessibility-driven decision procedure for full cyclic `SROIQ` (TBox, RBox
with regular role chains, inverse roles, qualified number restrictions,
nominals, ABox assertions, `HasKey` axioms, and the NN-rule).
-/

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

private theorem holds_or_dual (i : Interpretation datatypeMap) (x : i.Object) (c : Concept) :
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

private structure ExplainedStep (rank : Rank) (p : Problem) (s : SROIQState rank p)
    extends SROIQCheckedStep rank p s where
  localRule : Option (LocalLabelRule p) := none
  clash : Option (NodeClash p) := none

/-! ### State update constructors -/

private def stateAddLabel {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (x : s.forest.Node) (c : Concept) (hc : c ∈ sroiqClos p) : SROIQState rank p where
  forest := s.forest.addLabel x c
  within := addLabel_within s.within hc
  bindings := ⟨s.bindings.nomComplete, s.bindings.anonComplete, s.bindings.nomFunctional, s.bindings.anonFunctional⟩
  geom := addLabel_geom s.geom x c
  abox := addLabel_aboxSeeded s.abox x c
  nomsSound := s.nomsSound

private def addLabelStep {rank : Rank} {p : Problem} (s : SROIQState rank p)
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

private def stateAddGuard {rank : Rank} {p : Problem} (s : SROIQState rank p)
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

private def stateAddEdge {rank : Rank} {p : Problem} (s : SROIQState rank p)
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

private def stateAppendChildren {rank : Rank} {p : Problem} (s : SROIQState rank p)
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

private def stateAppendNNRoots {rank : Rank} {p : Problem} (s : SROIQState rank p)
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

private def stateMerge {rank : Rank} {p : Problem} (s : SROIQState rank p)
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

private def closeStep {rank : Rank} {p : Problem} {s : SROIQState rank p}
    (hunsat : ∀ i : Interpretation datatypeMap, p.Models i → ∀ env, ¬ s.forest.Realizes i env)
    (clash : Option (NodeClash p) := none) : ExplainedStep rank p s where
  branches := []
  sound := fun i hm env hr => (hunsat i hm env hr).elim
  strict := fun _ h => (List.not_mem_nil h).elim
  clash := clash

/-! ### Inspection monad for fair rule sweeps -/

private inductive Inspection (rank : Rank) (p : Problem) (s : SROIQState rank p) (done : Prop) where
  | step (t : ExplainedStep rank p s)
  | done (h : done)

private def Inspection.mapDone {rank : Rank} {p : Problem} {s : SROIQState rank p}
    {P Q : Prop} (f : P → Q) : Inspection rank p s P → Inspection rank p s Q
  | .step t => .step t
  | .done h => .done (f h)

private def Inspection.andThen {rank : Rank} {p : Problem} {s : SROIQState rank p}
    {P Q : Prop} (first : Inspection rank p s P) (second : P → Inspection rank p s Q) :
    Inspection rank p s (P ∧ Q) :=
  match first with
  | .step t => .step t
  | .done hp => (second hp).mapDone (fun hq => ⟨hp, hq⟩)

private def inspectList {α : Type} {rank : Rank} {p : Problem} {s : SROIQState rank p}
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

@[csimp] private theorem inspectList_eq_shared : @inspectList = @inspectListShared := by
  funext α rank p s P xs f
  exact (inspectListFrom_eq xs f xs (fun _ h => h)).symm

private def inspectMatch {α β : Type} {rank : Rank} {p : Problem} {s : SROIQState rank p}
    {P : β → Prop} (xs : List α) (ext : α → Option β)
    (f : ∀ a ∈ xs, ∀ b, ext a = some b → Inspection rank p s (P b)) :
    Inspection rank p s (∀ a ∈ xs, ∀ b, ext a = some b → P b) :=
  inspectList (P := fun a => ∀ b, ext a = some b → P b) xs fun a ha =>
    match h : ext a with
    | some b => (f a ha b h).mapDone fun hb b' h' => (Option.some.inj h') ▸ hb
    | none => .done fun _ h' => by cases h'

private def inspectNodes {rank : Rank} {p : Problem} {s : SROIQState rank p}
    {P : s.forest.Node → Prop} (f : ∀ x : s.forest.Node, Inspection rank p s (P x)) :
    Inspection rank p s (∀ x : s.forest.Node, P x) :=
  (inspectList (List.finRange (s.forest.size + 1)) (fun x _ => f x)).mapDone fun h x =>
    h x (List.mem_finRange x)

private abbrev UnblockedIndex (b : BlockedForest) :=
  { lookup : b.Node → Bool // ∀ x, lookup x = b.isUnblockedBool x }

/-- Reuse the forest's blocking candidates and cache each node's status across the sweep. -/
private def buildUnblockedIndex (b : BlockedForest) : UnblockedIndex b := by
  let blocked := b.reblock
  let rows := Vector.ofFn fun x : b.Node => Thunk.mk fun _ =>
    (blocked.blockedBy x).isNone && !(b.ancestors x).any (fun a => (blocked.blockedBy a).isSome)
  refine ⟨fun x => rows[x.val].get, ?_⟩
  intro x
  dsimp only [rows]
  rw [Vector.getElem_ofFn]
  rfl

private theorem UnblockedIndex.isUnblocked {b : BlockedForest} (idx : UnblockedIndex b) {x : b.Node} :
    idx.val x = true ↔ b.reblock.Unblocked x :=
  (congrArg (· = true) (idx.property x)).to_iff.trans isUnblockedBool_iff

private local instance : Hashable Concept := ⟨hashConcept⟩
private local instance : LawfulHashable Concept := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

private abbrev ExactLabelIndex (b : BlockedForest) :=
  { contains : b.Node → Concept → Bool // ∀ x c, contains x c = (b.labels x).contains c }

/-- Build a membership row only when a rule queries it. All scans in the sweep
    share the row, and the original lists still determine scan order. -/
private def buildExactLabelIndex (b : BlockedForest) : ExactLabelIndex b := by
  let rows := Vector.ofFn fun x : b.Node => Thunk.mk fun _ => Std.HashSet.ofList (b.labels x)
  refine ⟨fun x c => rows[x.val].get.contains c, ?_⟩
  intro x c
  dsimp only [rows]
  rw [Vector.getElem_ofFn]
  exact Std.HashSet.contains_ofList

private theorem ExactLabelIndex.contains_iff {b : BlockedForest} (index : ExactLabelIndex b)
    {x : b.Node} {c : Concept} : index.val x c = true ↔ c ∈ b.labels x :=
  (congrArg (· = true) (index.property x c)).to_iff.trans List.contains_iff_mem

private local instance : Hashable Guard :=
  ⟨fun g => mixHash g.state.hashCode (hashConcept g.filler)⟩
private local instance : LawfulHashable Guard := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

/-- Guard membership by hash row. Guard lists are compared structurally (regex trees), so
    linear `contains` in the guard-step scans was quadratic in guards per edge. -/
private abbrev GuardIndex (b : BlockedForest) :=
  { contains : b.Node → Guard → Bool // ∀ x g, contains x g = (b.guardLabels x).contains g }

private def buildGuardIndex (b : BlockedForest) : GuardIndex b := by
  let rows := Vector.ofFn fun x : b.Node => Thunk.mk fun _ => Std.HashSet.ofList (b.guardLabels x)
  refine ⟨fun x g => rows[x.val].get.contains g, ?_⟩
  intro x g
  dsimp only [rows]
  rw [Vector.getElem_ofFn]
  exact Std.HashSet.contains_ofList

private theorem GuardIndex.contains_iff {b : BlockedForest} (index : GuardIndex b)
    {x : b.Node} {g : Guard} : index.val x g = true ↔ g ∈ b.guardLabels x :=
  (congrArg (· = true) (index.property x g)).to_iff.trans List.contains_iff_mem

private def directedEdgePair (x y : α) (r : OrientedRole) : List (α × α × OrientedRole) :=
  [(x, y, r), (y, x, converse r)]

/-- Enumerate stored edges in both orientations from the four parts of the forest. -/
private def storedEdges (b : BlockedForest) : List (b.Node × b.Node × OrientedRole) :=
  (b.rootEdges.flatMap fun (r, x, y) => directedEdgePair x y (r, false)) ++
  (List.finRange (b.size + 1)).flatMap fun x =>
    ((b.loops x).flatMap fun r => directedEdgePair x x (r, false)) ++
    (((b.down x).filter fun _ => !b.isRoot x).flatMap
      fun r => directedEdgePair (b.parent x) x (r, false)) ++
    (((b.up x).filter fun _ => !b.isRoot x).flatMap
      fun r => directedEdgePair x (b.parent x) (r, false)) ++
    ((b.toRoot x).flatMap fun (r, y) => directedEdgePair x y r)

private theorem mem_storedEdges {b : BlockedForest} {x y : b.Node} {r : OrientedRole} :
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

private def inspectClash {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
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

private def inspectNomPos {rank : Rank} {p : Problem} (s : SROIQState rank p)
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

private def inspectKeyCls {rank : Rank} {p : Problem} (s : SROIQState rank p) :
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

private def inspectKeyObjSplit {rank : Rank} {p : Problem} (s : SROIQState rank p) :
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

private def inspectKeyMerge {rank : Rank} {p : Problem} (s : SROIQState rank p) :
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

/-! ### 5. Local enrichment rules (labels, TBox, rules, reflexivity, guards) -/

private abbrev RoleLanguageLookup (rank : Rank) (p : Problem) :=
  { lookup : OrientedRole → PathRegex // lookup = roleLanguage rank p }

/-- Share lazy compilations for universal restrictions in the problem closure. -/
private def buildRoleLanguageLookup (rank : Rank) (p : Problem) : RoleLanguageLookup rank p := by
  let roles := ((sroiqClos p).filterMap fun
    | .all r _ => some r
    | _ => none).eraseDups
  let entries := roles.map fun r => (r, Thunk.mk fun _ => roleLanguage rank p r)
  refine ⟨fun r => match entries.lookup r with
    | some cached => cached.get
    | none => roleLanguage rank p r, ?_⟩
  funext r
  split
  · rename_i cached hit
    obtain ⟨_, _, eqEntries, _⟩ := List.lookup_eq_some_iff.mp hit
    have mem : (r, cached) ∈ entries := by simp [eqEntries]
    obtain ⟨role, _, eqEntry⟩ := List.mem_map.mp mem
    have hr := congrArg Prod.fst eqEntry
    have hc := congrArg Prod.snd eqEntry
    exact (congrArg Thunk.get hc).symm.trans (congrArg (roleLanguage rank p) hr)
  · rfl

/-- Role-automaton transitions computed once per decision. The states are the residuals of
    the role languages of universal restrictions, shared by pointer, so guard comparisons
    usually stop at pointer equality. Each entry is the cached derivative (`Vector.ofFn`). -/
private abbrev GuardAdvance := { f : Guard → OrientedRole → List Guard // f = Guard.advance }

private def canonState (states : Array PathRegex) (index : Std.HashMap PathRegex Nat)
    (q : PathRegex) : { q' : PathRegex // q' = q } :=
  match index[q]? with
  | some k =>
    if hk : k < states.size then
      if hq : states[k] = q then ⟨states[k], hq⟩ else ⟨q, rfl⟩
    else ⟨q, rfl⟩
  | none => ⟨q, rfl⟩

private theorem map_canonState (states : Array PathRegex) (index : Std.HashMap PathRegex Nat)
    (l : List PathRegex) : l.map (fun q => (canonState states index q).val) = l := by
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left (fun q _ => (canonState states index q).property)

private def guardAdvanceTable (states : Array PathRegex) (roles : Array OrientedRole) :
    GuardAdvance :=
  let index : Std.HashMap PathRegex Nat :=
    states.toList.zipIdx.foldl (fun m (q, k) => m.insertIfNew q k) {}
  let roleIndex : Std.HashMap OrientedRole Nat :=
    roles.toList.zipIdx.foldl (fun m (r, k) => m.insertIfNew r k) {}
  let rows : Vector (Thunk (Vector (Thunk (List PathRegex)) roles.size)) states.size :=
    Vector.ofFn fun i => Thunk.mk fun _ => Vector.ofFn fun j => Thunk.mk fun _ =>
      (states[i].derivative roles[j]).map fun q => (canonState states index q).val
  ⟨fun g r =>
    match index[g.state]?, roleIndex[r]? with
    | some i, some j =>
      if hi : i < states.size then
        if hj : j < roles.size then
          if hs : states[i] = g.state ∧ roles[j] = r then
            ((rows[i].get)[j].get).map fun state => (⟨state, g.filler⟩ : Guard)
          else g.advance r
        else g.advance r
      else g.advance r
    | _, _ => g.advance r, by
    funext g r
    split
    · split
      · split
        · split
          · rename_i hs
            simp only [rows, Vector.getElem_ofFn, Thunk.get, map_canonState, Fin.getElem_fin]
            rw [Guard.advance, ← hs.1, ← hs.2]
          · rfl
        · rfl
      · rfl
    · rfl⟩

private def buildGuardAdvance (rank : Rank) (p : Problem) (languages : RoleLanguageLookup rank p) :
    GuardAdvance :=
  let univRoles := ((sroiqClos p).filterMap fun
    | .all r _ => some r
    | _ => none).eraseDups
  if univRoles.isEmpty then ⟨Guard.advance, rfl⟩
  else
    let states := (univRoles.flatMap fun r =>
      let e := languages.val r
      e :: e.residuals).eraseDups.toArray
    let roles := ((sroiqRoleNames p).eraseDups.flatMap fun r => [(r, false), (r, true)]).toArray
    guardAdvanceTable states roles

private def inspectLabels {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (s : SROIQState rank p) (languages : RoleLanguageLookup rank p)
    (labels : ExactLabelIndex s.forest) (guards : GuardIndex s.forest)
    (unblocked : UnblockedIndex s.forest) :
    Inspection rank p s (
      (∀ x, s.forest.reblock.Unblocked x → ∀ a c, .conj a c ∈ s.forest.labels x →
        a ∈ s.forest.labels x ∧ c ∈ s.forest.labels x) ∧
      (∀ x, s.forest.reblock.Unblocked x → ∀ a c, .disj a c ∈ s.forest.labels x →
        a ∈ s.forest.labels x ∨ c ∈ s.forest.labels x) ∧
      (∀ x, s.forest.reblock.Unblocked x → ∀ r c, .all r c ∈ s.forest.labels x →
        (⟨roleLanguage rank p r, c⟩ : Guard) ∈ s.forest.guardLabels x) ∧
      (∀ x, s.forest.reblock.Unblocked x → ∀ r, .self r true ∈ s.forest.labels x →
        s.forest.Edge r x x)) :=
  let b := s.forest
  let pConj : Inspection rank p s (∀ x, b.reblock.Unblocked x → ∀ a c, .conj a c ∈ b.labels x →
      a ∈ b.labels x ∧ c ∈ b.labels x) :=
    inspectNodes fun x =>
      if hux : unblocked.val x then
        (inspectMatch (P := fun q => q.1 ∈ b.labels x ∧ q.2 ∈ b.labels x)
          (b.labels x) (fun | .conj a c => some (a, c) | _ => none) fun d hd q hq =>
          have hd' : .conj q.1 q.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
          let a := q.1
          let c := q.2
          if ha : labels.val x a then
            if hc : labels.val x c then
              .done ⟨labels.contains_iff.mp ha, labels.contains_iff.mp hc⟩
            else
              have hcClos : c ∈ sroiqClos p := sroiqClos_operands (s.within.labels x hd') (by simp [operands, c])
              .step (addLabelStep s x c hcClos (fun hm => hc (labels.contains_iff.mpr hm))
                [.conj a c] (fun _ h => (List.mem_singleton.mp h).symm ▸ hd')
                (fun _ _ _ hp => (hp (.conj a c) (by simp)).2))
          else
            have haClos : a ∈ sroiqClos p := sroiqClos_operands (s.within.labels x hd') (by simp [operands, a])
            .step (addLabelStep s x a haClos (fun hm => ha (labels.contains_iff.mpr hm))
              [.conj a c] (fun _ h => (List.mem_singleton.mp h).symm ▸ hd')
              (fun _ _ _ hp => (hp (.conj a c) (by simp)).1))).mapDone
          fun h _ a c hm => h (.conj a c) hm (a, c) rfl
      else
        .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim
  let pDisj (_ : Unit) : Inspection rank p s (∀ x, b.reblock.Unblocked x → ∀ a c, .disj a c ∈ b.labels x →
      a ∈ b.labels x ∨ c ∈ b.labels x) :=
    inspectNodes fun x =>
      if hux : unblocked.val x then
        (inspectMatch (P := fun q => q.1 ∈ b.labels x ∨ q.2 ∈ b.labels x)
          (b.labels x) (fun | .disj a c => some (a, c) | _ => none) fun d hd q hq =>
          have hd' : .disj q.1 q.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
          let a := q.1
          let c := q.2
          if ha : labels.val x a then
            .done (.inl (labels.contains_iff.mp ha))
          else if hc : labels.val x c then
            .done (.inr (labels.contains_iff.mp hc))
          else
            have haClos : a ∈ sroiqClos p := sroiqClos_operands (s.within.labels x hd') (by simp [operands, a])
            have hcClos : c ∈ sroiqClos p := sroiqClos_operands (s.within.labels x hd') (by simp [operands, c])
            if hna : labels.val x a.dual then
              .step (addLabelStep s x c hcClos (fun hm => hc (labels.contains_iff.mpr hm))
                [.disj a c, a.dual] (by simpa using And.intro hd' (labels.contains_iff.mp hna))
                (fun i _ y hp =>
                  (hp (.disj a c) (by simp)).resolve_left ((holds_dual i y a).mp (hp a.dual (by simp)))))
            else if hnc : labels.val x c.dual then
              .step (addLabelStep s x a haClos (fun hm => ha (labels.contains_iff.mpr hm))
                [.disj a c, c.dual] (by simpa using And.intro hd' (labels.contains_iff.mp hnc))
                (fun i _ y hp =>
                  (hp (.disj a c) (by simp)).resolve_right ((holds_dual i y c).mp (hp c.dual (by simp)))))
            else
              let s1 := stateAddLabel s x a haClos
              let s2 := stateAddLabel s x c hcClos
              .step {
                branches := [s1, s2]
                sound := fun i _ env hreal => by
                  rcases hreal.labels x (.disj a c) hd' with h1 | h2
                  · exact ⟨s1, List.mem_cons_self .., env, addLabel_realizes hreal h1⟩
                  · exact ⟨s2, List.mem_cons_of_mem _ (List.mem_cons_self ..), env, addLabel_realizes hreal h2⟩
                strict := fun b' hb' => by
                  rcases List.mem_cons.mp hb' with rfl | hb'
                  · exact .addLabel x a haClos (fun hm => ha (labels.contains_iff.mpr hm)) rfl
                  · obtain rfl := List.mem_singleton.mp hb'
                    exact .addLabel x c hcClos (fun hm => hc (labels.contains_iff.mpr hm)) rfl
                localRule := some (.binary x.val [.disj a c] a c fun _ _ _ hp =>
                  hp (.disj a c) (by simp)) }).mapDone
          fun h _ a c hm => h (.disj a c) hm (a, c) rfl
      else
        .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim
  let pAll (_ : Unit) : Inspection rank p s (∀ x, b.reblock.Unblocked x → ∀ r c, .all r c ∈ b.labels x →
      (⟨roleLanguage rank p r, c⟩ : Guard) ∈ b.guardLabels x) :=
    inspectNodes fun x =>
      if hux : unblocked.val x then
        (inspectMatch (P := fun q => (⟨roleLanguage rank p q.1, q.2⟩ : Guard) ∈ b.guardLabels x)
          (b.labels x) (fun | .all r c => some (r, c) | _ => none) fun d hd q hq =>
          have hd' : .all q.1 q.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
          let g : Guard := ⟨languages.val q.1, q.2⟩
          have hgEq : g = ⟨roleLanguage rank p q.1, q.2⟩ :=
            congrArg (fun lookup => (⟨lookup q.1, q.2⟩ : Guard)) languages.property
          if hg : guards.val x g then
            .done (hgEq ▸ guards.contains_iff.mp hg)
          else
            have hgIn : g ∈ sroiqGuards rank p :=
              hgEq.symm ▸ sroiq_initial_guard_mem (s.within.labels x hd')
            let next := stateAddGuard s x g hgIn
            .step {
              branches := [next]
              sound := fun i hm env hreal =>
                ⟨next, List.mem_cons_self .., env,
                  addGuard_realizes hreal
                    (hgEq.symm ▸ initial_guard_sound (p.sroiqdInput hsroiqd).regular hm
                      (hreal.labels x (.all q.1 q.2) hd'))⟩
              strict := fun b' hb' => by
                obtain rfl := List.mem_singleton.mp hb'
                exact .addGuard x g hgIn (fun h => hg (guards.contains_iff.mpr h)) rfl }).mapDone
          fun h _ r c hm => h (.all r c) hm (r, c) rfl
      else
        .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim
  let pSelf (_ : Unit) : Inspection rank p s (∀ x, b.reblock.Unblocked x → ∀ r, .self r true ∈ b.labels x →
      b.Edge r x x) :=
    inspectNodes fun x =>
      if hux : unblocked.val x then
        (inspectMatch (b.labels x) (fun | .self r true => some r | _ => none) fun d hd r hr =>
          have hd' : .self r true ∈ b.labels x := by
            cases d with
            | self r' sign => cases sign <;> cases hr; exact hd
            | _ => cases hr
          if he : b.edgeBool r x x then
            .done (edgeBool_iff.mp he)
          else
            have hrn : r.1 ∈ sroiqRoleNames p :=
              (sroiqRoleNames_of_concept (s.within.labels x hd')).2.2.2.2 r true rfl
            let next := stateAddEdge s r x x hrn
              (fun h1 h2 => by rw [h1] at h2; cases h2)
              (fun h1 h2 => by rw [h1] at h2; cases h2)
            .step {
              branches := [next]
              sound := fun i _ env hreal =>
                ⟨next, List.mem_cons_self .., env, addEdge_realizes hreal (hreal.labels x (.self r true) hd')⟩
              strict := fun b' hb' => by
                obtain rfl := List.mem_singleton.mp hb'
                exact .addEdge r x x hrn (.inl rfl) (fun h => he (edgeBool_iff.mpr h)) rfl }).mapDone
          fun h _ r hm => h (.self r true) hm r rfl
      else
        .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim
  ((pConj.andThen fun _ => pDisj ()).andThen fun _ => pAll ()).andThen (fun _ => pSelf ())
    |>.mapDone fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩

/-- The choose rule for qualified at-most restrictions: every `r`-neighbour of a node with
    `≤n r.c` gets `c` or its dual. It runs last in the sweep, after the deterministic rules,
    upper-bound merging and witness generation, so it splits only once nothing else applies. -/
private def inspectMaxQual {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (labels : ExactLabelIndex s.forest) (unblocked : UnblockedIndex s.forest) :
    Inspection rank p s (∀ x, s.forest.reblock.Unblocked x → ∀ n r c, .max n r c ∈ s.forest.labels x →
      ∀ y, s.forest.Edge r x y → c ∈ s.forest.labels y ∨ c.dual ∈ s.forest.labels y) :=
  let b := s.forest
  inspectNodes fun x =>
    if hux : unblocked.val x then
      (inspectMatch (P := fun q => ∀ y, b.Edge q.2.1 x y → q.2.2 ∈ b.labels y ∨ q.2.2.dual ∈ b.labels y)
        (b.labels x) (fun | .max n r c => some (n, r, c) | _ => none) fun d hd q hq =>
        have hd' : .max q.1 q.2.1 q.2.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
        let r := q.2.1
        let c := q.2.2
        inspectNodes (P := fun y => b.Edge r x y → c ∈ b.labels y ∨ c.dual ∈ b.labels y) fun y =>
          if he : b.edgeBool r x y then
            if h1 : labels.val y c then
              .done fun _ => .inl (labels.contains_iff.mp h1)
            else if h2 : labels.val y c.dual then
              .done fun _ => .inr (labels.contains_iff.mp h2)
            else
              have hc1 : c ∈ sroiqClos p := sroiqClos_operands (s.within.labels x hd') (by simp [operands, c])
              have hc2 : c.dual ∈ sroiqClos p := sroiqClos_operands (s.within.labels x hd') (by simp [operands, c])
              let s1 := stateAddLabel s y c hc1
              let s2 := stateAddLabel s y c.dual hc2
              .step {
                branches := [s1, s2]
                sound := fun i _ env hreal => by
                  rcases holds_or_dual i (env y) c with h | h
                  · exact ⟨s1, List.mem_cons_self .., env, addLabel_realizes hreal h⟩
                  · exact ⟨s2, List.mem_cons_of_mem _ (List.mem_cons_self ..), env, addLabel_realizes hreal h⟩
                strict := fun b' hb' => by
                  rcases List.mem_cons.mp hb' with rfl | hb'
                  · exact .addLabel y c hc1 (fun hm => h1 (labels.contains_iff.mpr hm)) rfl
                  · obtain rfl := List.mem_singleton.mp hb'
                    exact .addLabel y c.dual hc2 (fun hm => h2 (labels.contains_iff.mpr hm)) rfl
                localRule := some (.split p y.val c) }
          else
            .done fun h => (he (edgeBool_iff.mpr h)).elim).mapDone fun h _ n r c hm y hy =>
        h (.max n r c) hm (n, r, c) rfl y hy
    else
      .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim

private def forceTBoxLabel {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (index : ExactLabelIndex s.forest)
    (x : s.forest.Node) (q : Inclusion) (hq : q ∈ p.tbox)
    (hsub : q.sub.dual ∉ s.forest.labels x) (hsup : q.sup ∉ s.forest.labels x) :
    Option (ExplainedStep rank p s) :=
  have ⟨hc1, hc2⟩ := tbox_mem_sroiqClos hq
  if hNotSup : index.val x q.sup.dual then
    some (addLabelStep s x q.sub.dual hc1 hsub
      [q.sup.dual] (fun _ h => (List.mem_singleton.mp h).symm ▸ index.contains_iff.mp hNotSup)
      (fun i hm y hp => (holds_dual i y q.sub).mpr fun sub =>
        (holds_dual i y q.sup).mp (hp _ (by simp)) (hm.tbox q hq y sub)))
  else if let some support := q.sub.triggeringPremises (index.val x) then
    some (addLabelStep s x q.sup hc2 hsup
      support.val (fun c hc => index.contains_iff.mp (support.property.1 c hc))
      (fun i hm y hp => hm.tbox q hq y (support.property.2 i y hp)))
  else none

private structure ForcedTBoxIndex (p : Problem) where
  unconditional : List { q : Inclusion // q ∈ p.tbox } := []
  byLabel : Std.HashMap Concept (List { q : Inclusion // q ∈ p.tbox }) := {}

-- Index direct and absorbable antecedents and negated consequents. Every
-- candidate still needs label membership proofs before it can force a step.
private def buildForcedTBoxIndex (p : Problem) : ForcedTBoxIndex p := Id.run do
  let mut idx : ForcedTBoxIndex p := {}
  for entry in p.tbox.attach do
    let q := entry.val
    let premises := q.sub.absorptionPremises
    if premises == some [] then
      idx := {idx with unconditional := entry :: idx.unconditional}
    let triggers := q.sub :: q.sup.dual :: ((premises.bind List.head?).toList)
    for c in eraseConceptDups triggers do
      idx := {idx with byLabel := idx.byLabel.insert c (entry :: idx.byLabel.getD c [])}
  return idx

private abbrev FillerImplication (p : Problem) (sub sup : Concept) :=
  { _witness : Unit // ∀ (i : Interpretation datatypeMap), p.Models i → ∀ x : i.Object,
    holds i x sub → holds i x sup }

private abbrev AtomicSuperclass (p : Problem) (start : IRI) :=
  { name : IRI // ∀ (i : Interpretation datatypeMap), p.Models i → ∀ x : i.Object,
    holds i x (.lit start true) → holds i x (.lit name true) }

/-- Look for a path of told atomic inclusions. Every queued class carries its implication
    from the starting class. Exhausting the traversal leaves the regular tableau rules in use. -/
private def atomicFillerImplication? {p : Problem} (idx : ForcedTBoxIndex p) (start target : IRI) :
    Option (FillerImplication p (.lit start true) (.lit target true)) :=
  let rec visit : Nat → List (AtomicSuperclass p start) → Std.HashSet IRI →
      Option (FillerImplication p (.lit start true) (.lit target true))
    | 0, _, _ | _, [], _ => none
    | fuel + 1, current :: pending, seen =>
      if hit : current.val = target then
        some ⟨(), by simpa only [hit] using current.property⟩
      else if seen.contains current.val then
        visit fuel pending seen
      else
        let successors : List (AtomicSuperclass p start) :=
          (idx.byLabel.getD (.lit current.val true) []).filterMap fun entry =>
            match hsub : entry.val.sub, hsup : entry.val.sup with
            | .lit source true, .lit targetName true =>
              if same : source = current.val then
                some ⟨targetName, fun i hm x hx => by
                  have h := hm.tbox entry.val entry.property x
                  rw [hsub, hsup, same] at h
                  exact h (current.property i hm x hx)⟩
              else none
            | _, _ => none
        visit fuel (successors ++ pending) (seen.insert current.val)
  visit (p.tbox.length + 1) [⟨start, fun _ _ _ h => h⟩] {}

private def countingFillerImplication? {p : Problem} (idx : ForcedTBoxIndex p) (sub sup : Concept) :
    Option (FillerImplication p sub sup) :=
  if eq : sub = sup then some ⟨(), fun _ _ _ h => eq ▸ h⟩
  else match sub, sup with
    | _, .top => some ⟨(), fun _ _ _ _ => trivial⟩
    | .lit a true, .lit b true => atomicFillerImplication? idx a b
    | _, _ => none

/-- Conflicting bounds on the same role can close the node before creating successors.
    The explanation needs only the two labels, so it is valid in earlier search states
    whenever those same labels already hold there. -/
private def countingClash? {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (idx : ForcedTBoxIndex p) : Option (ExplainedStep rank p s) := do
  let clash ← (List.finRange (s.forest.size + 1)).findSome? fun x =>
    let labels := s.forest.labels x
    labels.findSome? fun
      | .min lower r sub => labels.findSome? fun
        | .max upper t sup => do
          if bounds : t = r ∧ upper < lower then
            let implied ← countingFillerImplication? idx sub sup
            return {
              node := x.val
              premises := [.min lower r sub, .max upper t sup]
              sound := fun i hm obj facts => by
                have hmin : AtLeast lower (fun y => holdsOriented i r obj y ∧ holds i y sub) :=
                  facts (.min lower r sub) (by simp)
                have hmax : ¬ AtLeast (upper + 1) (fun y => holdsOriented i t obj y ∧ holds i y sup) :=
                  facts (.max upper t sup) (by simp)
                obtain ⟨ws, hlen, hnd, hmem⟩ := hmin
                apply hmax
                refine ⟨ws.take (upper + 1), by simp [hlen, Nat.min_eq_left (by omega : upper + 1 ≤ lower)],
                  hnd.sublist (List.take_sublist _ _), ?_⟩
                intro y hy
                obtain ⟨hedge, hfiller⟩ := hmem y (List.mem_of_mem_take hy)
                exact ⟨bounds.1.symm ▸ hedge, implied.property i hm y hfiller⟩ }
          else none
        | _ => none
      | _ => none
  let checked ← s.forest.checkNodeClash clash
  return closeStep checked.property (some clash)

/-- Lazy unfolding test: a positive named conjunct of `q.sub` is absent at `x`. -/
private def lazySkips {b : BlockedForest} (index : ExactLabelIndex b) (x : b.Node) (q : Inclusion) :
    Bool :=
  q.sub.lazyTriggers.any fun a => !index.val x (.lit a true)

private theorem lazySkips_spec {b : BlockedForest} {index : ExactLabelIndex b} {x : b.Node}
    {q : Inclusion} (h : lazySkips index x q = true) :
    ∃ a ∈ q.sub.lazyTriggers, Concept.lit a true ∉ b.labels x := by
  obtain ⟨a, ha, hn⟩ := List.any_eq_true.mp h
  refine ⟨a, ha, fun hm => ?_⟩
  rw [index.contains_iff.mpr hm] at hn
  cases hn

private def inspectForcedTBox {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (unblocked : s.forest.Node → Bool) (idx : ForcedTBoxIndex p)
    (index : ExactLabelIndex s.forest) :
    Option (ExplainedStep rank p s) := Id.run do
  let b := s.forest
  for x in List.finRange (b.size + 1) do
    if unblocked x then
      let force (entry : { q : Inclusion // q ∈ p.tbox }) : Option (ExplainedStep rank p s) :=
        let ⟨q, hq⟩ := entry
        if hsub : index.val x q.sub.dual then none
        else if hsup : index.val x q.sup then none
        else if lazySkips index x q then none
        else
          forceTBoxLabel s index x q hq (fun h => hsub (index.contains_iff.mpr h))
            (fun h => hsup (index.contains_iff.mpr h))
      if let some step := idx.unconditional.findSome? force then return some step
      for label in b.labels x do
        if let some step := (idx.byLabel.getD label []).findSome? force then return some step
  return none

/-- TBox inclusions by their first lazy trigger. A node only needs the inclusions whose
    first trigger it holds, plus the untriggered ones. -/
private structure TriggerIndex (p : Problem) where
  untriggered : List { q : Inclusion // q ∈ p.tbox }
  buckets : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox })
  complete : ∀ q (hq : q ∈ p.tbox),
    (q.sub.lazyTriggers = [] → ⟨q, hq⟩ ∈ untriggered) ∧
    (∀ a rest, q.sub.lazyTriggers = a :: rest → ⟨q, hq⟩ ∈ buckets.getD a [])

private def triggerStep {p : Problem} (m : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox }))
    (e : { q : Inclusion // q ∈ p.tbox }) : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox }) :=
  match e.1.sub.lazyTriggers with
  | [] => m
  | a :: _ => m.insert a (e :: m.getD a [])

private theorem triggerStep_mono {p : Problem} (m : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox }))
    (e e' : { q : Inclusion // q ∈ p.tbox }) (k : IRI) (h : e' ∈ m.getD k []) :
    e' ∈ (triggerStep m e).getD k [] := by
  unfold triggerStep
  split
  · exact h
  · rename_i a _ _
    rw [Std.HashMap.getD_insert]
    split
    · rename_i hak
      have : a = k := beq_iff_eq.mp hak
      subst this
      exact List.mem_cons_of_mem _ h
    · exact h

private theorem triggerFold_mono {p : Problem} :
    ∀ (xs : List { q : Inclusion // q ∈ p.tbox }) (m : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox }))
      (e' : { q : Inclusion // q ∈ p.tbox }) (k : IRI), e' ∈ m.getD k [] →
      e' ∈ (xs.foldl triggerStep m).getD k []
  | [], _, _, _, h => h
  | e :: rest, m, e', k, h => triggerFold_mono rest (triggerStep m e) e' k (triggerStep_mono m e e' k h)

private theorem triggerFold_complete {p : Problem} :
    ∀ (xs : List { q : Inclusion // q ∈ p.tbox }) (m : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox })),
      ∀ e ∈ xs, ∀ a rest, e.1.sub.lazyTriggers = a :: rest → e ∈ (xs.foldl triggerStep m).getD a []
  | [], _, _, he, _, _, _ => absurd he (List.not_mem_nil)
  | e :: rest, m, e', he', a, r, ht => by
    rcases List.mem_cons.mp he' with rfl | hin
    · apply triggerFold_mono rest
      unfold triggerStep
      rw [ht]
      simp only
      rw [Std.HashMap.getD_insert]
      simp
    · exact triggerFold_complete rest (triggerStep m e) e' hin a r ht

private def buildTriggerIndex (p : Problem) : TriggerIndex p where
  untriggered := p.tbox.attach.filter fun e => e.1.sub.lazyTriggers.isEmpty
  buckets := p.tbox.attach.foldl triggerStep {}
  complete := fun q hq =>
    ⟨fun h => List.mem_filter.mpr ⟨List.mem_attach _ _, by simp [h]⟩,
     fun a rest h => triggerFold_complete _ {} ⟨q, hq⟩ (List.mem_attach _ _) a rest h⟩

private def litTrue? : Concept → Option IRI
  | .lit a true => some a
  | _ => none

/-- One TBox inclusion at one unblocked node: satisfied, lazily skipped, forced, or split. -/
private def inspectInclusionAt {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (index : ExactLabelIndex s.forest) (q : Inclusion) (hq : q ∈ p.tbox) (x : s.forest.Node) :
    Inspection rank p s (q.sub.dual ∈ s.forest.labels x ∨ q.sup ∈ s.forest.labels x ∨
      ∃ a ∈ q.sub.lazyTriggers, Concept.lit a true ∉ s.forest.labels x) :=
  if h1 : index.val x q.sub.dual then
    .done (.inl (index.contains_iff.mp h1))
  else if h2 : index.val x q.sup then
    .done (.inr (.inl (index.contains_iff.mp h2)))
  -- Lazy unfolding: an absent positive named conjunct makes `q.sub` false here.
  else if h3 : lazySkips index x q then
    .done (.inr (.inr (lazySkips_spec h3)))
  else
    let hsub := fun hm => h1 (index.contains_iff.mpr hm)
    let hsup := fun hm => h2 (index.contains_iff.mpr hm)
    if let some step := forceTBoxLabel s index x q hq hsub hsup then
      .step step
    else
      have ⟨hc1, hc2⟩ := tbox_mem_sroiqClos hq
      let s1 := stateAddLabel s x q.sub.dual hc1
      let s2 := stateAddLabel s x q.sup hc2
      .step {
        branches := [s1, s2]
        sound := fun i hm env hreal => by
          rcases holds_or_dual i (env x) q.sub with hsub | hdual
          · exact ⟨s2, List.mem_cons_of_mem _ (List.mem_cons_self ..), env,
              addLabel_realizes hreal (hm.tbox q hq (env x) hsub)⟩
          · exact ⟨s1, List.mem_cons_self .., env, addLabel_realizes hreal hdual⟩
        strict := fun b' hb' => by
          rcases List.mem_cons.mp hb' with rfl | hb'
          · exact .addLabel x q.sub.dual hc1 hsub rfl
          · obtain rfl := List.mem_singleton.mp hb'
            exact .addLabel x q.sup hc2 hsup rfl
        localRule := some (.gci x.val q hq) }

private def inspectTBox {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (forced : ForcedTBoxIndex p) (triggers : TriggerIndex p) (index : ExactLabelIndex s.forest)
    (unblocked : UnblockedIndex s.forest) :
    Inspection rank p s (∀ q ∈ p.tbox, ∀ x, s.forest.reblock.Unblocked x →
      q.sub.dual ∈ s.forest.labels x ∨ q.sup ∈ s.forest.labels x ∨
      ∃ a ∈ q.sub.lazyTriggers, Concept.lit a true ∉ s.forest.labels x) :=
  let b := s.forest
  let Concl := fun (q : Inclusion) (x : b.Node) =>
    q.sub.dual ∈ b.labels x ∨ q.sup ∈ b.labels x ∨
      ∃ a ∈ q.sub.lazyTriggers, Concept.lit a true ∉ b.labels x
  -- Node-major sweep: per node, the untriggered inclusions and those whose first
  -- trigger is one of the node's atoms. Every other inclusion is lazily satisfied.
  let inspect := inspectNodes (P := fun x => b.reblock.Unblocked x → ∀ q ∈ p.tbox, Concl q x)
    fun x =>
      if hux : unblocked.val x then
        let untrig := inspectList (P := fun e : { q : Inclusion // q ∈ p.tbox } => Concl e.1 x)
          triggers.untriggered fun e _ => inspectInclusionAt s index e.1 e.2 x
        let atoms := (b.labels x).filterMap litTrue?
        let trig := inspectList (P := fun a => ∀ e ∈ triggers.buckets.getD a [], Concl e.1 x) atoms
          fun a _ => inspectList (P := fun e : { q : Inclusion // q ∈ p.tbox } => Concl e.1 x)
            (triggers.buckets.getD a []) fun e _ => inspectInclusionAt s index e.1 e.2 x
        (untrig.andThen fun _ => trig).mapDone fun ⟨hu, ht⟩ _ q hq => by
          rcases hlt : q.sub.lazyTriggers with _ | ⟨a, rest⟩
          · exact hu ⟨q, hq⟩ ((triggers.complete q hq).1 hlt)
          · by_cases hm : Concept.lit a true ∈ b.labels x
            · exact ht a (List.mem_filterMap.mpr ⟨_, hm, rfl⟩) ⟨q, hq⟩
                ((triggers.complete q hq).2 a rest hlt)
            · exact .inr (.inr ⟨a, by rw [hlt]; exact List.mem_cons_self .., hm⟩)
      else
        .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim
  -- Only scan for additional forced labels when the ordinary sweep would split.
  match inspect with
  | .step t =>
    if t.branches.length == 2 then .step ((inspectForcedTBox s unblocked.val forced index).getD t)
    else .step t
  | .done done => .done fun q hq x hu => done x hu q hq


private def inspectRules {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (edges : {es // es = storedEdges s.forest}) :
    Inspection rank p s (∀ q ∈ p.rules, ∀ x y, s.forest.Edge q.1 x y → s.forest.Edge q.2 x y) :=
  let b := s.forest
  (inspectList (P := fun q : OrientedRole × OrientedRole =>
      ∀ e ∈ edges.val, e.2.2 = q.1 → b.Edge q.2 e.1 e.2.1) p.rules fun q hq =>
    inspectList (P := fun (x, y, r) => r = q.1 → b.Edge q.2 x y)
      edges.val fun (x, y, r) he =>
        if hr : r = q.1 then
          if h2 : b.edgeBool q.2 x y then
            .done fun _ => edgeBool_iff.mp h2
          else
            have he1 : b.Edge q.1 x y := hr ▸ mem_storedEdges.mp (edges.property ▸ he)
            have hrn : q.2.1 ∈ sroiqRoleNames p := (sroiqRoleNames_of_rule hq).2
            let next := stateAddEdge s q.2 x y hrn
              (fun hxf hyt hp => s.geom.toRootBound x (q.1, y) (edge_toRoot_left he1 hxf hyt hp))
              (fun hxt hyf hp => s.geom.toRootBound y (converse q.1, x) (edge_toRoot_right he1 hxt hyf hp))
            .step {
              branches := [next]
              sound := fun i hm env hreal =>
                ⟨next, List.mem_cons_self .., env,
                  addEdge_realizes hreal (hm.rules q hq (env x) (env y) (hreal.edges q.1 x y he1))⟩
              strict := fun b' hb' => by
                obtain rfl := List.mem_singleton.mp hb'
                exact .addEdge q.2 x y hrn (edge_admissible_of_edge he1)
                  (fun h => h2 (edgeBool_iff.mpr h)) rfl }
        else
          .done fun h => (hr h).elim).mapDone
    fun h q hq x y he => h q hq (x, y, q.1) (edges.property.symm ▸ mem_storedEdges.mpr he) rfl

private def inspectReflexive {rank : Rank} {p : Problem} (s : SROIQState rank p) :
    Inspection rank p s (∀ r ∈ p.chars.reflexive, ∀ x, s.forest.Edge (r, false) x x) :=
  let b := s.forest
  inspectList p.chars.reflexive fun r hr =>
    inspectNodes fun x =>
      if he : b.edgeBool (r, false) x x then
        .done (edgeBool_iff.mp he)
      else
        have hrn : r ∈ sroiqRoleNames p := sroiqRoleNames_of_refl hr
        let next := stateAddEdge s (r, false) x x hrn
          (fun h1 h2 => by rw [h1] at h2; cases h2)
          (fun h1 h2 => by rw [h1] at h2; cases h2)
        .step {
          branches := [next]
          sound := fun i hm env hreal =>
            ⟨next, List.mem_cons_self .., env, addEdge_realizes hreal (hm.reflexive r hr (env x))⟩
          strict := fun b' hb' => by
            obtain rfl := List.mem_singleton.mp hb'
            exact .addEdge (r, false) x x hrn (.inl rfl) (fun h => he (edgeBool_iff.mpr h)) rfl }

private def inspectGuardSteps {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (edges : {es // es = storedEdges s.forest}) (adv : GuardAdvance) (guards : GuardIndex s.forest) :
    Inspection rank p s (∀ x y r, s.forest.Edge r x y →
      ∀ g ∈ s.forest.guardLabels x, ∀ k ∈ g.advance r, k ∈ s.forest.guardLabels y) :=
  let b := s.forest
  (inspectList (P := fun (x, y, r) =>
      ∀ g ∈ b.guardLabels x, ∀ k ∈ g.advance r, k ∈ b.guardLabels y)
    edges.val fun (x, y, r) he =>
      (inspectList (b.guardLabels x) fun g hg =>
        (inspectList (adv.val g r) fun k hk' =>
          have hk : k ∈ g.advance r := adv.property ▸ hk'
          if hky : guards.val y k then
            .done (guards.contains_iff.mp hky)
          else
            have hkIn : k ∈ sroiqGuards rank p := sroiq_guards_closed (s.within.guards x hg) r hk
            let next := stateAddGuard s y k hkIn
            .step {
              branches := [next]
              sound := fun i _ env hreal =>
                ⟨next, List.mem_cons_self .., env,
                  addGuard_realizes hreal
                    (guard_step_sound (hreal.guards x g hg)
                      (hreal.edges r x y (mem_storedEdges.mp (edges.property ▸ he))) hk)⟩
              strict := fun b' hb' => by
                obtain rfl := List.mem_singleton.mp hb'
                exact .addGuard y k hkIn (fun h => hky (guards.contains_iff.mpr h)) rfl }).mapDone
          fun h k hk => h k (adv.property.symm ▸ hk))).mapDone
    fun h x y r he g hg k hk => h (x, y, r) (edges.property.symm ▸ mem_storedEdges.mpr he) g hg k hk

private def inspectGuardAccept {rank : Rank} {p : Problem} (s : SROIQState rank p) :
    Inspection rank p s (∀ x, ∀ g ∈ s.forest.guardLabels x,
      g.state.nullable = true → g.filler ∈ s.forest.labels x) :=
  let b := s.forest
  let labels := buildExactLabelIndex b
  inspectNodes fun x =>
    inspectList (b.guardLabels x) fun g hg =>
      if hnull : g.state.nullable = true then
        if hf : labels.val x g.filler then
          .done fun _ => labels.contains_iff.mp hf
        else
          have hfClos : g.filler ∈ sroiqClos p := sroiq_guard_filler_mem (s.within.guards x hg)
          let next := stateAddLabel s x g.filler hfClos
          .step {
            branches := [next]
            sound := fun i _ env hreal =>
              ⟨next, List.mem_cons_self .., env,
                addLabel_realizes hreal (guard_accept_sound (hreal.guards x g hg) hnull)⟩
            strict := fun b' hb' => by
              obtain rfl := List.mem_singleton.mp hb'
              exact .addLabel x g.filler hfClos (fun h => hf (labels.contains_iff.mpr h)) rfl }
      else
        .done fun h => (hnull h).elim

/-! ### 6. The NN-rule (`inspectNN`) -/

private def nnMergeBranches {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (x y : s.forest.Node) (r : OrientedRole) (c : Concept)
    (ts : List s.forest.Node) (hm : (x, r, c, ts) ∈ s.forest.nnBounds)
    (hy_nr : s.forest.isRoot y = false)
    (hdepthSum : s.forest.depth y + s.forest.nomLevel x ≤ sroiqMaxDepth rank p) :
    (xs : List s.forest.Node) → (∀ o ∈ xs, o ∈ ts) →
    { bs : List (SROIQState rank p) //
      (∀ o ∈ xs, ¬ s.forest.RecordedDistinct o y →
        ∃ next ∈ bs, ∀ i env, s.forest.Realizes i env → env o = env y →
          ∃ env', next.forest.Realizes i env') ∧
      (∀ next ∈ bs, SROIQStrictStep rank p s.forest next.forest) }
  | [], _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | o :: xs, hsub =>
    let tail := nnMergeBranches s x y r c ts hm hy_nr hdepthSum xs (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
    if hrec : s.forest.recordedDistinctBool o y then
      ⟨tail.1,
        fun w hw hnot => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact (hnot (recordedDistinctBool_iff.mp hrec)).elim
          · exact tail.2.1 w hw' hnot,
        tail.2.2⟩
    else
      have hoMem : o ∈ ts := hsub o (List.mem_cons_self ..)
      have ⟨hor, holvl⟩ := (s.forest.nnBounds_valid _ hm).2 o hoMem
      have hy0 : y ≠ 0 := fun h => by rw [h, s.forest.root0] at hy_nr; cases hy_nr
      have hoy : o ≠ y := fun h => by rw [h, hy_nr] at hor; cases hor
      have hk : o ∈ s.forest.retained y := retained_of_isRoot hor hoy
      have hvalid : s.forest.MergeValid o y := .inl ⟨hor, fun h => by rw [hy_nr] at h; cases h⟩
      have hbr : s.forest.isRoot o = true → s.forest.isRoot y = false →
          s.forest.isRoot (s.forest.parent y) = false → s.forest.parent (s.forest.parent y) ≠ o →
          s.forest.depth (s.forest.parent y) + s.forest.nomLevel o ≤ sroiqMaxDepth rank p := fun _ _ _ _ => by
        have hch : s.forest.Child (s.forest.parent y) y := ⟨hy_nr, rfl⟩
        have hdp := depth_child hch
        dsimp only at holvl
        omega
      let next := stateMerge s o y hy0 hk hvalid hbr
      ⟨next :: tail.1,
        fun w hw hnot => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨next, List.mem_cons_self .., fun i env hreal heq =>
              ⟨_, mergeForest_realizes hreal hy0 hk hvalid heq⟩⟩
          · obtain ⟨b', hb', hsound⟩ := tail.2.1 w hw' hnot
            exact ⟨b', List.mem_cons_of_mem _ hb', hsound⟩,
        fun b' hb' => by
          rcases List.mem_cons.mp hb' with rfl | hb'
          · exact .blockableMerge o y hy0 hk hvalid hy_nr
              (fun h => hrec (recordedDistinctBool_iff.mpr h)) rfl
          · exact tail.2.2 b' hb'⟩

private def inspectNN {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (unblocked : UnblockedIndex s.forest) :
    Inspection rank p s (∀ x, s.forest.isRoot x = true →
      ∀ n r c, .max n r c ∈ s.forest.labels x →
      ∀ y, s.forest.reblock.Unblocked y → s.forest.isRoot y = false → s.forest.parent y ≠ x →
      s.forest.Edge r x y → c ∉ s.forest.labels y) :=
  let b := s.forest
  inspectNodes fun x =>
    if hxr : b.isRoot x = true then
      (inspectMatch (P := fun q =>
          ∀ y, b.reblock.Unblocked y → b.isRoot y = false → b.parent y ≠ x →
            b.Edge q.2.1 x y → q.2.2 ∉ b.labels y)
        (b.labels x) (fun | .max n r c => some (n, r, c) | _ => none) fun d hd q hq =>
        have hd' : .max q.1 q.2.1 q.2.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
        let n := q.1
        let r := q.2.1
        let c := q.2.2
        inspectNodes fun y =>
          if hcond : unblocked.val y = true ∧ b.isRoot y = false ∧ b.parent y ≠ x ∧
              b.edgeBool r x y = true ∧ (b.labels y).contains c = true then
            have hy_nr : b.isRoot y = false := hcond.2.1
            have hpy : b.parent y ≠ x := hcond.2.2.1
            have hed : b.Edge r x y := edgeBool_iff.mp hcond.2.2.2.1
            have hcy : c ∈ b.labels y := List.contains_iff_mem.mp hcond.2.2.2.2
            have htr : (converse r, x) ∈ b.toRoot y := edge_toRoot_right hed hxr hy_nr hpy
            have hdepthSum : b.depth y + b.nomLevel x ≤ sroiqMaxDepth rank p := s.geom.toRootBound y _ htr
            let pred (e : b.Node × OrientedRole × Concept × List b.Node) : Bool :=
              e.1 == x && e.2.1 == r && e.2.2.1 == c
            match hfind : b.nnBounds.find? pred with
            | some e =>
              have hm0 : e ∈ b.nnBounds := List.mem_of_find?_eq_some hfind
              have heq : pred e = true := List.find?_some (p := pred) hfind
              have hm : (x, r, c, e.2.2.2) ∈ b.nnBounds := by
                simp only [pred, Bool.and_eq_true, beq_iff_eq] at heq
                rcases e with ⟨u, s', d', ts⟩
                simp only at heq
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
                exact hm0
              let res := nnMergeBranches s x y r c e.2.2.2 hm hy_nr hdepthSum e.2.2.2 (fun _ h => h)
              .step {
                branches := res.1
                sound := fun i _ env hreal => by
                  obtain ⟨o, ho, heqo⟩ := hreal.nnBounds (x, r, c, e.2.2.2) hm (env y)
                    (hreal.edges r x y hed) (hreal.labels y c hcy)
                  have hnotRec : ¬ b.RecordedDistinct o y := fun hrec => by
                    rcases hrec with h | h
                    · exact hreal.unequal o y h heqo.symm
                    · exact hreal.unequal y o h heqo
                  obtain ⟨next, hmem, hmk⟩ := res.2.1 o ho hnotRec
                  exact ⟨next, hmem, hmk i env hreal heqo.symm⟩
                strict := res.2.2 }
            | none =>
              have hnoNN : ¬ b.HasNNBound x (.max n r c) := by
                rintro ⟨ts, hts⟩
                have hbad := List.find?_eq_none.mp hfind (x, r, c, ts) hts
                simp [pred] at hbad
              if hn0 : n = 0 then
                .step (closeStep fun i _ env hreal => by
                  have hmax := hreal.labels x (.max n r c) hd'
                  rw [hn0] at hmax
                  exact hmax ⟨[env y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun z hz => by
                    obtain rfl := List.mem_singleton.mp hz
                    exact ⟨hreal.edges r x y hed, hreal.labels y c hcy⟩⟩)
              else
                have hch : b.Child (b.parent y) y := ⟨hy_nr, rfl⟩
                have hdy : b.depth y = b.depth (b.parent y) + 1 := depth_child hch
                have hlvl : b.nomLevel x + 1 ≤ sroiqMaxDepth rank p := by omega
                have hmaxClos : .max n r c ∈ sroiqClos p := s.within.labels x hd'
                have hrn : r.1 ∈ sroiqRoleNames p := edge_role_within s.within.roles hed
                have hcClos : c ∈ sroiqClos p := s.within.labels y hcy
                let ms := (List.range n).map (· + 1)
                let branches := ms.map fun m => stateAppendNNRoots s m x hxr r c hrn hcClos hlvl
                .step {
                  branches := branches
                  sound := fun i _ env hreal => by
                    let P (z : i.Object) : Prop := holdsOriented i r (env x) z ∧ holds i z c
                    have h1 : AtLeast 1 P := ⟨[env y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun z hz => by
                      obtain rfl := List.mem_singleton.mp hz
                      exact ⟨hreal.edges r x y hed, hreal.labels y c hcy⟩⟩
                    have hmax : ¬ AtLeast (n + 1) P := hreal.labels x (.max n r c) hd'
                    obtain ⟨m, hm1, hm2, ws, hlen, hnd, hsp, hcov⟩ := exists_maximal_witnesses h1 hmax
                    have hmMem : m ∈ ms := List.mem_map.mpr ⟨m - 1, List.mem_range.mpr (by omega), by omega⟩
                    refine ⟨stateAppendNNRoots s m x hxr r c hrn hcClos hlvl,
                      List.mem_map.mpr ⟨m, hmMem, rfl⟩, ?_⟩
                    exact appendNNRoots_realizes hreal hxr hlen hnd hsp
                      (fun z hz1 hz2 => hcov z ⟨hz1, hz2⟩)
                  strict := fun b' hb' => by
                    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hb'
                    exact .nnExpand m x hxr r c n hmaxClos hnoNN hlvl rfl }
          else
            .done fun huy hynr hpy hed hcy =>
              hcond ⟨unblocked.isUnblocked.mpr huy, hynr, hpy, edgeBool_iff.mpr hed,
                List.contains_iff_mem.mpr hcy⟩).mapDone fun h _ n r c hm y huy hynr hpy hed hcy =>
        h (.max n r c) hm (n, r, c) rfl y huy hynr hpy hed hcy
    else
      .done fun h => (hxr h).elim

/-! ### 7. Qualified upper-bound merging (`inspectUpperBounds`) -/

private theorem neighbor_of_blockable_cases {b : BlockedForest} {r : OrientedRole}
    {x w : b.Node} (hx : b.isRoot x = false) (he : b.Edge r x w) :
    (b.isRoot w = true ∧ (w = b.parent x ∨ (r, w) ∈ b.toRoot x)) ∨
    (b.isRoot w = false ∧ (w = x ∨ w = b.parent x ∨ b.Child x w)) := by
  rcases he with ⟨rfl, _⟩ | ⟨hxr, _, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | htr | htr
  · exact .inr ⟨hx, .inl rfl⟩
  · rw [hx] at hxr; cases hxr
  · exact .inr ⟨hc.1, .inr (.inr hc)⟩
  · cases hw : b.isRoot w with
    | true => exact .inl ⟨rfl, .inl hc.2.symm⟩
    | false => exact .inr ⟨rfl, .inr (.inl hc.2.symm)⟩
  · exact .inl ⟨(b.toRoot_valid x _ htr).2.1, .inr htr⟩
  · have h := (b.toRoot_valid w _ htr).2.1; rw [hx] at h; cases h

private theorem retained_of_depth_lt {b : BlockedForest} {u v : b.Node}
    (h : b.depth u < b.depth v) : u ∈ b.retained v := by
  refine mem_retained.mpr ⟨fun heq => Nat.lt_irrefl _ (heq ▸ h), fun hanc => ?_⟩
  exact Nat.lt_asymm h hanc.depth_lt

private theorem retained_of_same_depth {b : BlockedForest} {u v : b.Node}
    (hne : u ≠ v) (h : b.depth u = b.depth v) : u ∈ b.retained v := by
  refine mem_retained.mpr ⟨hne, fun hanc => ?_⟩
  have hlt := hanc.depth_lt
  omega

private def orientNeighborMerge {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (x u v : s.forest.Node) (r : OrientedRole) (c : Concept)
    (hu : u ∈ s.forest.qualifiedNeighbors x r c)
    (hv : v ∈ s.forest.qualifiedNeighbors x r c)
    (hne : u ≠ v) (hnotRec : ¬ s.forest.RecordedDistinct u v) :
    { next : SROIQState rank p //
      (∀ i env, s.forest.Realizes i env → env u = env v → ∃ env', next.forest.Realizes i env') ∧
      SROIQStrictStep rank p s.forest next.forest } :=
  let b := s.forest
  have huSpec := mem_qualifiedNeighbors.mp hu
  have hvSpec := mem_qualifiedNeighbors.mp hv
  if hur : b.isRoot u = true then
    if hvr : b.isRoot v = true then
      let spec := orientRootMerge_spec hne s.geom.nomLevel0
      let pair := b.orientRootMerge u v
      let keep := pair.1
      let drop := pair.2
      have hcases : (keep = u ∧ drop = v) ∨ (keep = v ∧ drop = u) := spec.1
      have hkr : b.isRoot keep = true := hcases.elim (fun h => h.1 ▸ hur) (fun h => h.1 ▸ hvr)
      have hdr : b.isRoot drop = true := hcases.elim (fun h => h.2 ▸ hvr) (fun h => h.2 ▸ hur)
      have hk : keep ∈ b.retained drop := retained_of_isRoot hkr spec.2.1
      have hvalid : b.MergeValid keep drop := .inl ⟨hkr, fun _ => spec.2.2.2⟩
      let next := stateMerge s keep drop spec.2.2.1 hk hvalid
        (fun _ hf => by rw [hdr] at hf; cases hf)
      ⟨next,
        fun i env hreal heq => by
          have heq' : env keep = env drop :=
            hcases.elim (fun h => by rw [h.1, h.2]; exact heq) (fun h => by rw [h.1, h.2]; exact heq.symm)
          exact ⟨_, mergeForest_realizes hreal spec.2.2.1 hk hvalid heq'⟩,
        .rootMerge keep drop spec.2.2.1 hk hvalid hdr rfl⟩
    else
      have hvnr : b.isRoot v = false := Bool.eq_false_iff.mpr hvr
      have hv0 : v ≠ 0 := fun h => by rw [h, b.root0] at hvnr; cases hvnr
      have hk : u ∈ b.retained v := retained_of_isRoot hur hne
      have hvalid : b.MergeValid u v := .inl ⟨hur, fun h => by rw [hvnr] at h; cases h⟩
      have hbr : b.isRoot u = true → b.isRoot v = false →
          b.isRoot (b.parent v) = false → b.parent (b.parent v) ≠ u →
          b.depth (b.parent v) + b.nomLevel u ≤ sroiqMaxDepth rank p := by
        intro _ _ hpnr hpp
        cases hxr : b.isRoot x with
        | true =>
          rcases hvSpec.1 hxr with hvrt | hch
          · rw [hvrt] at hvnr; cases hvnr
          · rw [hch.2, hxr] at hpnr; cases hpnr
        | false =>
          rcases neighbor_of_blockable_cases hxr huSpec.2.1 with ⟨_, hup | hutr⟩ | ⟨huf, _⟩
          · rcases neighbor_of_blockable_cases hxr hvSpec.2.1 with ⟨hvrt, _⟩ | ⟨_, rfl | rfl | hch⟩
            · rw [hvrt] at hvnr; cases hvnr
            · rw [← hup, hur] at hpnr; cases hpnr
            · exact (hne hup).elim
            · exact (hpp (by rw [hch.2, hup])).elim
          · have htb : b.depth x + b.nomLevel u ≤ sroiqMaxDepth rank p := s.geom.toRootBound x (r, u) hutr
            rcases neighbor_of_blockable_cases hxr hvSpec.2.1 with ⟨hvrt, _⟩ | ⟨_, rfl | rfl | hch⟩
            · rw [hvrt] at hvnr; cases hvnr
            · have hlt := (Anc.parent (⟨hvnr, rfl⟩ : b.Child (b.parent v) v)).depth_lt
              omega
            · have h1 := (Anc.parent (⟨hvnr, rfl⟩ : b.Child (b.parent (b.parent x)) (b.parent x))).depth_lt
              have h2 := (Anc.parent (⟨hxr, rfl⟩ : b.Child (b.parent x) x)).depth_lt
              omega
            · rw [hch.2]; exact htb
          · rw [hur] at huf; cases huf
      let next := stateMerge s u v hv0 hk hvalid hbr
      ⟨next,
        fun i env hreal heq => ⟨_, mergeForest_realizes hreal hv0 hk hvalid heq⟩,
        .blockableMerge u v hv0 hk hvalid hvnr hnotRec rfl⟩
  else if hvr : b.isRoot v = true then
    have hunr : b.isRoot u = false := Bool.eq_false_iff.mpr hur
    have hu0 : u ≠ 0 := fun h => by rw [h, b.root0] at hunr; cases hunr
    have hk : v ∈ b.retained u := retained_of_isRoot hvr (Ne.symm hne)
    have hvalid : b.MergeValid v u := .inl ⟨hvr, fun h => by rw [hunr] at h; cases h⟩
    have hbr : b.isRoot v = true → b.isRoot u = false →
        b.isRoot (b.parent u) = false → b.parent (b.parent u) ≠ v →
        b.depth (b.parent u) + b.nomLevel v ≤ sroiqMaxDepth rank p := by
      intro _ _ hpnr hpp
      cases hxr : b.isRoot x with
      | true =>
        rcases huSpec.1 hxr with hurt | hch
        · rw [hurt] at hunr; cases hunr
        · rw [hch.2, hxr] at hpnr; cases hpnr
      | false =>
        rcases neighbor_of_blockable_cases hxr hvSpec.2.1 with ⟨_, hvp | hvtr⟩ | ⟨hvf, _⟩
        · rcases neighbor_of_blockable_cases hxr huSpec.2.1 with ⟨hurt, _⟩ | ⟨_, rfl | rfl | hch⟩
          · rw [hurt] at hunr; cases hunr
          · rw [← hvp, hvr] at hpnr; cases hpnr
          · exact (hne hvp.symm).elim
          · exact (hpp (by rw [hch.2, hvp])).elim
        · have htb : b.depth x + b.nomLevel v ≤ sroiqMaxDepth rank p := s.geom.toRootBound x (r, v) hvtr
          rcases neighbor_of_blockable_cases hxr huSpec.2.1 with ⟨hurt, _⟩ | ⟨_, rfl | rfl | hch⟩
          · rw [hurt] at hunr; cases hunr
          · have hlt := (Anc.parent (⟨hunr, rfl⟩ : b.Child (b.parent u) u)).depth_lt
            omega
          · have h1 := (Anc.parent (⟨hunr, rfl⟩ : b.Child (b.parent (b.parent x)) (b.parent x))).depth_lt
            have h2 := (Anc.parent (⟨hxr, rfl⟩ : b.Child (b.parent x) x)).depth_lt
            omega
          · rw [hch.2]; exact htb
        · rw [hvr] at hvf; cases hvf
    let next := stateMerge s v u hu0 hk hvalid hbr
    ⟨next,
      fun i env hreal heq => ⟨_, mergeForest_realizes hreal hu0 hk hvalid heq.symm⟩,
      .blockableMerge v u hu0 hk hvalid hunr (fun h => hnotRec h.symm) rfl⟩
  else
    have hunr : b.isRoot u = false := Bool.eq_false_iff.mpr hur
    have hvnr : b.isRoot v = false := Bool.eq_false_iff.mpr hvr
    have hu0 : u ≠ 0 := fun h => by rw [h, b.root0] at hunr; cases hunr
    have hv0 : v ≠ 0 := fun h => by rw [h, b.root0] at hvnr; cases hvnr
    if hpar : b.parent u = b.parent v then
      have hk : u ∈ b.retained v := retained_of_same_depth hne (by
        have h1 : b.Child (b.parent u) u := ⟨hunr, rfl⟩
        have h2 : b.Child (b.parent v) v := ⟨hvnr, rfl⟩
        rw [depth_child h1, depth_child h2, hpar])
      have hvalid : b.MergeValid u v := .inr ⟨hunr, hvnr, .inl hpar⟩
      let next := stateMerge s u v hv0 hk hvalid (fun hf => by rw [hunr] at hf; cases hf)
      ⟨next,
        fun i env hreal heq => ⟨_, mergeForest_realizes hreal hv0 hk hvalid heq⟩,
        .blockableMerge u v hv0 hk hvalid hvnr hnotRec rfl⟩
    else if hch1 : b.parent v = u then
      have hch : b.Child u v := ⟨hvnr, hch1⟩
      have hk : u ∈ b.retained v := retained_of_depth_lt (Anc.parent hch).depth_lt
      have hvalid : b.MergeValid u v := .inr ⟨hunr, hvnr, .inr (.inl hch)⟩
      let next := stateMerge s u v hv0 hk hvalid (fun hf => by rw [hunr] at hf; cases hf)
      ⟨next,
        fun i env hreal heq => ⟨_, mergeForest_realizes hreal hv0 hk hvalid heq⟩,
        .blockableMerge u v hv0 hk hvalid hvnr hnotRec rfl⟩
    else if hch2 : b.parent u = v then
      have hch : b.Child v u := ⟨hunr, hch2⟩
      have hk : v ∈ b.retained u := retained_of_depth_lt (Anc.parent hch).depth_lt
      have hvalid : b.MergeValid v u := .inr ⟨hvnr, hunr, .inr (.inl hch)⟩
      let next := stateMerge s v u hu0 hk hvalid (fun hf => by rw [hvnr] at hf; cases hf)
      ⟨next,
        fun i env hreal heq => ⟨_, mergeForest_realizes hreal hu0 hk hvalid heq.symm⟩,
        .blockableMerge v u hu0 hk hvalid hunr (fun h => hnotRec h.symm) rfl⟩
    else if hgp1 : b.isRoot (b.parent v) = false ∧ b.parent (b.parent v) = u then
      have hgp : b.Child u (b.parent v) := hgp1
      have hanc : b.Anc u v := .step (.parent hgp) ⟨hvnr, rfl⟩
      have hk : u ∈ b.retained v := retained_of_depth_lt hanc.depth_lt
      have hvalid : b.MergeValid u v := .inr ⟨hunr, hvnr, .inr (.inr hgp)⟩
      let next := stateMerge s u v hv0 hk hvalid (fun hf => by rw [hunr] at hf; cases hf)
      ⟨next,
        fun i env hreal heq => ⟨_, mergeForest_realizes hreal hv0 hk hvalid heq⟩,
        .blockableMerge u v hv0 hk hvalid hvnr hnotRec rfl⟩
    else
      have hgp2 : b.Child v (b.parent u) := by
        cases hxr : b.isRoot x with
        | true =>
          rcases huSpec.1 hxr with hu1 | hcu
          · rw [hu1] at hunr; cases hunr
          · rcases hvSpec.1 hxr with hv1 | hcv
            · rw [hv1] at hvnr; cases hvnr
            · exact (hpar (hcu.2.trans hcv.2.symm)).elim
        | false =>
          rcases neighbor_of_blockable_cases hxr huSpec.2.1 with ⟨hu1, _⟩ | ⟨_, rfl | rfl | hcu⟩
          · rw [hu1] at hunr; cases hunr
          · rcases neighbor_of_blockable_cases hxr hvSpec.2.1 with ⟨hv1, _⟩ | ⟨_, rfl | rfl | hcv⟩
            · rw [hv1] at hvnr; cases hvnr
            · exact (hne rfl).elim
            · exact (hch2 rfl).elim
            · exact (hch1 hcv.2).elim
          · rcases neighbor_of_blockable_cases hxr hvSpec.2.1 with ⟨hv1, _⟩ | ⟨_, rfl | rfl | hcv⟩
            · rw [hv1] at hvnr; cases hvnr
            · exact (hch1 rfl).elim
            · exact (hne rfl).elim
            · exact (hgp1 ⟨hcv.2.symm ▸ hxr, by rw [hcv.2]⟩).elim
          · rcases neighbor_of_blockable_cases hxr hvSpec.2.1 with ⟨hv1, _⟩ | ⟨_, rfl | rfl | hcv⟩
            · rw [hv1] at hvnr; cases hvnr
            · exact (hch2 hcu.2).elim
            · exact ⟨hcu.2.symm ▸ hxr, by rw [hcu.2]⟩
            · exact (hpar (hcu.2.trans hcv.2.symm)).elim
      have hanc : b.Anc v u := .step (.parent hgp2) ⟨hunr, rfl⟩
      have hk : v ∈ b.retained u := retained_of_depth_lt hanc.depth_lt
      have hvalid : b.MergeValid v u := .inr ⟨hvnr, hunr, .inr (.inr hgp2)⟩
      let next := stateMerge s v u hu0 hk hvalid (fun hf => by rw [hvnr] at hf; cases hf)
      ⟨next,
        fun i env hreal heq => ⟨_, mergeForest_realizes hreal hu0 hk hvalid heq.symm⟩,
        .blockableMerge v u hu0 hk hvalid hunr (fun h => hnotRec h.symm) rfl⟩

private def upperBoundBranches {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (x : s.forest.Node) (r : OrientedRole) (c : Concept) :
    (xs : List s.forest.Node) → (∀ w ∈ xs, w ∈ s.forest.qualifiedNeighbors x r c) →
    { bs : List (SROIQState rank p) //
      (∀ u ∈ xs, ∀ v ∈ xs, u.val < v.val → ¬ s.forest.RecordedDistinct u v →
        ∃ next ∈ bs, ∀ i env, s.forest.Realizes i env → env u = env v →
          ∃ env', next.forest.Realizes i env') ∧
      (∀ next ∈ bs, SROIQStrictStep rank p s.forest next.forest) }
  | [], _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | u :: xs, hsub =>
    have hu : u ∈ s.forest.qualifiedNeighbors x r c := hsub u (List.mem_cons_self ..)
    let tail := upperBoundBranches s x r c xs (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
    let rec pairWith : (ys : List s.forest.Node) →
        (∀ w ∈ ys, w ∈ s.forest.qualifiedNeighbors x r c) →
        { bs : List (SROIQState rank p) //
          (∀ v ∈ ys, u ≠ v → ¬ s.forest.RecordedDistinct u v →
            ∃ next ∈ bs, ∀ i env, s.forest.Realizes i env → env u = env v →
              ∃ env', next.forest.Realizes i env') ∧
          (∀ next ∈ bs, SROIQStrictStep rank p s.forest next.forest) }
      | [], _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
      | v :: ys, hys =>
        let rest := pairWith ys (fun w hw => hys w (List.mem_cons_of_mem _ hw))
        if hcond : u ≠ v ∧ ¬ s.forest.recordedDistinctBool u v = true then
          let one := orientNeighborMerge s x u v r c hu (hys v (List.mem_cons_self ..))
            hcond.1 (fun h => hcond.2 (recordedDistinctBool_iff.mpr h))
          ⟨one.1 :: rest.1,
            fun w hw hne hnot => by
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact ⟨one.1, List.mem_cons_self .., one.2.1⟩
              · obtain ⟨b', hb', hmk⟩ := rest.2.1 w hw' hne hnot
                exact ⟨b', List.mem_cons_of_mem _ hb', hmk⟩,
            fun b' hb' => by
              rcases List.mem_cons.mp hb' with rfl | hb'
              · exact one.2.2
              · exact rest.2.2 b' hb'⟩
        else
          ⟨rest.1,
            fun w hw hne hnot => by
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact (hcond ⟨hne, fun h => hnot (recordedDistinctBool_iff.mp h)⟩).elim
              · exact rest.2.1 w hw' hne hnot,
            rest.2.2⟩
    let head := pairWith xs (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
    ⟨head.1 ++ tail.1,
      fun a ha b' hb' hlt hnot => by
        rcases List.mem_cons.mp ha with haeq | ha'
        · subst a
          rcases List.mem_cons.mp hb' with hbeq | hb''
          · subst b'; exact (Nat.lt_irrefl _ hlt).elim
          · obtain ⟨next, hmem, hmk⟩ := head.2.1 b' hb'' (fun h => Nat.lt_irrefl _ (h ▸ hlt)) hnot
            exact ⟨next, List.mem_append_left _ hmem, hmk⟩
        · rcases List.mem_cons.mp hb' with hbeq | hb''
          · subst b'
            obtain ⟨next, hmem, hmk⟩ := head.2.1 a ha' (fun h => Nat.lt_irrefl _ (h ▸ hlt)) (fun h => hnot h.symm)
            exact ⟨next, List.mem_append_left _ hmem, fun i env hreal heq => hmk i env hreal heq.symm⟩
          · obtain ⟨next, hmem, hmk⟩ := tail.2.1 a ha' b' hb'' hlt hnot
            exact ⟨next, List.mem_append_right _ hmem, hmk⟩,
      fun next hmem => (List.mem_append.mp hmem).elim (head.2.2 next) (tail.2.2 next)⟩

private theorem not_nodup_map_exists_pair {α β : Type} {xs : List α} {f : α → β}
    (hnd : xs.Nodup) (hnot : ¬ (xs.map f).Nodup) :
    ∃ u ∈ xs, ∃ v ∈ xs, u ≠ v ∧ f u = f v := by
  induction xs with
  | nil => exact (hnot List.nodup_nil).elim
  | cons a xs ih =>
    have ⟨ha, hxs⟩ := List.nodup_cons.mp hnd
    by_cases hmem : f a ∈ xs.map f
    · obtain ⟨v, hv, hfv⟩ := List.mem_map.mp hmem
      exact ⟨a, List.mem_cons_self .., v, List.mem_cons_of_mem _ hv,
        fun h => ha (h ▸ hv), hfv.symm⟩
    · have hnot' : ¬ (xs.map f).Nodup := fun h => hnot (List.nodup_cons.mpr ⟨hmem, h⟩)
      obtain ⟨u, hu, v, hv, hne, heq⟩ := ih hxs hnot'
      exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, hne, heq⟩

private def inspectUpperBounds {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (unblocked : UnblockedIndex s.forest) :
    Inspection rank p s (∀ x, s.forest.reblock.Unblocked x →
      ∀ n r c, .max n r c ∈ s.forest.labels x →
      ¬ AtLeast (n + 1) (fun y =>
        (s.forest.isRoot x = true → s.forest.isRoot y = true ∨ s.forest.Child x y) ∧
        s.forest.Edge r x y ∧ c ∈ s.forest.labels y)) :=
  let b := s.forest
  inspectNodes fun x =>
    if hux : unblocked.val x then
      (inspectMatch (P := fun q =>
          ¬ AtLeast (q.1 + 1) (fun y =>
            (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧ b.Edge q.2.1 x y ∧ q.2.2 ∈ b.labels y))
        (b.labels x) (fun | .max n r c => some (n, r, c) | _ => none) fun d hd q hq =>
        have hd' : .max q.1 q.2.1 q.2.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
        let n := q.1
        let r := q.2.1
        let c := q.2.2
        let ys := b.qualifiedNeighbors x r c
        if hge : n + 1 ≤ ys.length then
          let res := upperBoundBranches s x r c ys (fun _ h => h)
          .step {
            branches := res.1
            sound := fun i _ env hreal => by
              have hmax : ¬ AtLeast (n + 1) (fun z => holdsOriented i r (env x) z ∧ holds i z c) :=
                hreal.labels x (.max n r c) hd'
              have hnotNd : ¬ (ys.map env).Nodup := by
                intro hnd
                apply hmax
                refine ⟨(ys.map env).take (n + 1), by simp [hge], hnd.sublist (List.take_sublist _ _), ?_⟩
                intro z hz
                have hz' := List.mem_of_mem_take hz
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz'
                have hySpec := mem_qualifiedNeighbors.mp hy
                exact ⟨hreal.edges r x y hySpec.2.1, hreal.labels y c hySpec.2.2⟩
              obtain ⟨u, hu, v, hv, hne, heq⟩ :=
                not_nodup_map_exists_pair (qualifiedNeighbors_nodup b x r c) hnotNd
              have hord : (u.val < v.val ∧ u ∈ ys ∧ v ∈ ys ∧ env u = env v) ∨
                          (v.val < u.val ∧ v ∈ ys ∧ u ∈ ys ∧ env v = env u) := by
                rcases Nat.lt_trichotomy u.val v.val with h1 | h2 | h3
                · exact .inl ⟨h1, hu, hv, heq⟩
                · exact (hne (Fin.ext h2)).elim
                · exact .inr ⟨h3, hv, hu, heq.symm⟩
              rcases hord with ⟨hlt, hu', hv', heq'⟩ | ⟨hlt, hv', hu', heq'⟩
              · have hnotRec : ¬ b.RecordedDistinct u v := fun hrec =>
                  hrec.elim (fun h => hreal.unequal u v h heq') (fun h => hreal.unequal v u h heq'.symm)
                obtain ⟨next, hmem, hmk⟩ := res.2.1 u hu' v hv' hlt hnotRec
                exact ⟨next, hmem, hmk i env hreal heq'⟩
              · have hnotRec : ¬ b.RecordedDistinct v u := fun hrec =>
                  hrec.elim (fun h => hreal.unequal v u h heq') (fun h => hreal.unequal u v h heq'.symm)
                obtain ⟨next, hmem, hmk⟩ := res.2.1 v hv' u hu' hlt hnotRec
                exact ⟨next, hmem, hmk i env hreal heq'⟩
            strict := res.2.2 }
        else
          .done fun ⟨ws, hlen, hnd, hsp⟩ => by
            have hsub : ws ⊆ ys := fun w hw => mem_qualifiedNeighbors.mpr (hsp w hw)
            have hle := hnd.length_le_of_subset hsub
            omega).mapDone fun h _ n r c hm => h (.max n r c) hm (n, r, c) rfl
    else
      .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim

/-! ### 8. Witness generation (`inspectWitnesses`) -/

private def inspectWitnesses {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (unblocked : UnblockedIndex s.forest) (skip : Nat → List Concept → OrientedRole → Concept → Bool) :
    Inspection rank p s (
      (∀ x, s.forest.reblock.Unblocked x → ∀ r c, .some r c ∈ s.forest.labels x → skip (s.forest.depth x) (s.forest.labels x) r c = true ∨
        ∃ y, (s.forest.isRoot x = true → s.forest.isRoot y = true ∨ s.forest.Child x y) ∧
          s.forest.Edge r x y ∧ c ∈ s.forest.labels y) ∧
      (∀ x, s.forest.reblock.Unblocked x → ∀ n r c, .min n r c ∈ s.forest.labels x →
        AtLeast n (fun y => (s.forest.isRoot x = true → s.forest.isRoot y = true ∨ s.forest.Child x y) ∧
          s.forest.Edge r x y ∧ c ∈ s.forest.labels y))) :=
  let b := s.forest
  let pSome : Inspection rank p s (∀ x, b.reblock.Unblocked x → ∀ r c, .some r c ∈ b.labels x →
      skip (b.depth x) (b.labels x) r c = true ∨
      ∃ y, (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧ b.Edge r x y ∧ c ∈ b.labels y) :=
    inspectNodes fun x =>
      if hux : unblocked.val x then
        (inspectMatch (P := fun q => skip (b.depth x) (b.labels x) q.1 q.2 = true ∨
            ∃ y, (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧ b.Edge q.1 x y ∧ q.2 ∈ b.labels y)
          (b.labels x) (fun | .some r c => some (r, c) | _ => none) fun d hd q hq =>
          have hd' : .some q.1 q.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
          let r := q.1
          let c := q.2
          let ys := b.qualifiedNeighbors x r c
          -- A skipped witness is left to an external cached model; the result is then
          -- only a candidate, and the caller must check the grafted model.
          if hsk : skip (b.depth x) (b.labels x) r c = true then .done (.inl hsk) else
          match hys : ys with
          | y :: _ =>
            .done (.inr ⟨y, mem_qualifiedNeighbors.mp (by change y ∈ ys; rw [hys]; exact List.mem_cons_self ..)⟩)
          | [] =>
            have hdx : b.depth x ≤ sroiqMaxDepth rank p :=
              unblocked_depth_le s.within (unblocked.isUnblocked.mp hux)
            have hsClos : .some r c ∈ sroiqClos p := s.within.labels x hd'
            have hrn : r.1 ∈ sroiqRoleNames p := (sroiqRoleNames_of_concept hsClos).1 r c rfl
            have hcClos : c ∈ sroiqClos p := sroiqClos_operands hsClos (by simp [operands])
            have hnotProt : ¬ b.GenProtected x (.some r c) := by
              rintro ⟨ws, hlen, _, _, hsp⟩
              cases ws with
              | nil => cases hlen
              | cons w _ =>
                have hm : w ∈ ys := mem_qualifiedNeighbors.mpr (hsp w (List.mem_cons_self ..))
                rw [hys] at hm; cases hm
            let next := stateAppendChildren s 1 x r c hrn hcClos hdx
            .step {
              branches := [next]
              sound := fun i _ env hreal => by
                obtain ⟨w, hw1, hw2⟩ := hreal.labels x (.some r c) hd'
                refine ⟨next, List.mem_cons_self .., ?_⟩
                exact appendChildren_realizes hreal ⟨[w], rfl,
                  List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
                  fun z hz => by obtain rfl := List.mem_singleton.mp hz; exact ⟨hw1, hw2⟩⟩
              strict := fun b' hb' => by
                obtain rfl := List.mem_singleton.mp hb'
                exact .generate 1 x r c hdx hrn hcClos (.inl ⟨hsClos, rfl, hnotProt⟩) rfl }).mapDone
          fun h _ r c hm => h (.some r c) hm (r, c) rfl
      else
        .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim
  let pMin : Inspection rank p s (∀ x, b.reblock.Unblocked x → ∀ n r c, .min n r c ∈ b.labels x →
      AtLeast n (fun y => (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧ b.Edge r x y ∧ c ∈ b.labels y)) :=
    inspectNodes fun x =>
      if hux : unblocked.val x then
        (inspectMatch (P := fun q =>
            AtLeast q.1 (fun y => (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧ b.Edge q.2.1 x y ∧ q.2.2 ∈ b.labels y))
          (b.labels x) (fun | .min n r c => some (n, r, c) | _ => none) fun d hd q hq =>
          have hd' : .min q.1 q.2.1 q.2.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
          let n := q.1
          let r := q.2.1
          let c := q.2.2
          let ys := b.qualifiedNeighbors x r c
          if hge : n ≤ ys.length then
            .done ⟨ys.take n, by simp [n, hge],
              (qualifiedNeighbors_nodup b x r c).sublist (List.take_sublist _ _),
              fun y hy => mem_qualifiedNeighbors.mp (List.mem_of_mem_take hy)⟩
          else
            have hdx : b.depth x ≤ sroiqMaxDepth rank p :=
              unblocked_depth_le s.within (unblocked.isUnblocked.mp hux)
            have hmClos : .min n r c ∈ sroiqClos p := s.within.labels x hd'
            have hrn : r.1 ∈ sroiqRoleNames p := (sroiqRoleNames_of_concept hmClos).2.2.1 n r c rfl
            have hcClos : c ∈ sroiqClos p := sroiqClos_operands hmClos (by simp [operands])
            have hnotProt : ¬ b.GenProtected x (.min n r c) := by
              rintro ⟨ws, hlen, hnd, _, hsp⟩
              have hsub : ws ⊆ ys := fun w hw => mem_qualifiedNeighbors.mpr (hsp w hw)
              have hle := hnd.length_le_of_subset hsub
              omega
            let next := stateAppendChildren s n x r c hrn hcClos hdx
            .step {
              branches := [next]
              sound := fun i _ env hreal =>
                ⟨next, List.mem_cons_self .., appendChildren_realizes hreal (hreal.labels x (.min n r c) hd')⟩
              strict := fun b' hb' => by
                obtain rfl := List.mem_singleton.mp hb'
                exact .generate n x r c hdx hrn hcClos (.inr ⟨hmClos, hnotProt⟩) rfl }).mapDone
          fun h _ n r c hm => h (.min n r c) hm (n, r, c) rfl
      else
        .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim
  pSome.andThen fun _ => pMin

/-! ### Full fair `sroiqStep` sweep -/

private def sroiqSweep {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (s : SROIQState rank p)
    (rootResult : {r // r = solveDataCSP (s.forest.rootDataCSP p)}) (forced : ForcedTBoxIndex p)
    (triggers : TriggerIndex p) (languages : RoleLanguageLookup rank p) (adv : GuardAdvance)
    (labels : ExactLabelIndex s.forest) (guards : GuardIndex s.forest) (unblocked : UnblockedIndex s.forest)
    (edges : Thunk {es // es = storedEdges s.forest}) (skip : Nat → List Concept → OrientedRole → Concept → Bool) :
    Inspection rank p s ((∀ d ls r c, skip d ls r c = false) →
      s.forest.reblock.BlockedClashFree p ∧ s.forest.reblock.BlockedSaturated rank p) :=
  let all :=
    (((((((((((inspectClash hsroiqd s rootResult labels unblocked edges.get).andThen fun _ => inspectNomPos s unblocked).andThen
      fun _ => inspectKeyCls s).andThen
      fun _ => inspectKeyObjSplit s).andThen
      fun _ => inspectKeyMerge s).andThen
      fun _ => inspectLabels hsroiqd s languages labels guards unblocked).andThen
      fun _ => inspectTBox s forced triggers labels unblocked).andThen
      fun _ => inspectRules s edges.get).andThen
      fun _ => inspectReflexive s).andThen
      fun _ => inspectGuardSteps s edges.get adv guards).andThen
      fun _ => inspectGuardAccept s).andThen
      fun _ => (inspectNN s unblocked).andThen fun _ =>
        (inspectUpperBounds s unblocked).andThen fun _ =>
          (inspectWitnesses s unblocked skip).andThen fun _ => inspectMaxQual s labels unblocked
  all.mapDone fun ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcf, hnomPos⟩, hkeyCls⟩, hkeyObj⟩, hkeyMerge⟩,
      ⟨hconj, hdisj, hguardStart, hselfPos⟩⟩, htbox⟩, hrules⟩, hrefl⟩, hguardStep⟩, hguardAcc⟩,
      ⟨hnn, hmaxBound, ⟨hsome, hmin⟩, hmaxQual⟩⟩ => fun hskip =>
    have hbv : s.forest.reblock.BlockingValid := reblock_valid s.forest
    have hrootUnb : ∀ x y, s.forest.isRoot x = true →
        (s.forest.isRoot y = true ∨ s.forest.Child x y) → s.forest.reblock.Unblocked y := by
      intro x y hxr h
      rcases h with hyr | hch
      · exact root_unblocked hbv hyr
      · exact child_of_root_unblocked hbv hxr hch
    ⟨hcf, {
      blocking := hbv
      bindings := reblock_bindings s.bindings
      root := s.abox.root
      classAssertions := s.abox.classAssertions
      objAssertions := s.abox.objAssertions
      negObjAssertions := s.abox.negObjAssertions
      sameInds := fun ab hm r₁ r₂ h1 h2 =>
        hnomPos r₁ (root_unblocked hbv h1.isRoot) ab.2 r₂ (s.abox.sameInds ab hm r₁ h1) h2
      diffInds := s.abox.diffInds
      dataAssertions := s.abox.dataAssertions
      negDataAssertions := s.abox.negDataAssertions
      nomPos := hnomPos
      conj := hconj
      disj := hdisj
      some := fun x hux r c hm => by
        rcases hsome x hux r c hm with hsk | ⟨y, hy1, hy2, hy3⟩
        · rw [hskip _ _ r c] at hsk; cases hsk
        exact ⟨y, fun hxr => hrootUnb x y hxr (hy1 hxr), hy2, hy3⟩
      min := fun x hux n r c hm => by
        obtain ⟨ws, hlen, hnd, hsp⟩ := hmin x hux n r c hm
        exact ⟨ws, hlen, hnd, fun y hy =>
          ⟨fun hxr => hrootUnb x y hxr ((hsp y hy).1 hxr), (hsp y hy).2.1, (hsp y hy).2.2⟩⟩
      maxQual := hmaxQual
      nnEliminated := hnn
      maxBound := hmaxBound
      selfPos := hselfPos
      tbox := htbox
      rules := hrules
      reflexive := hrefl
      guardStart := hguardStart
      guardStep := hguardStep
      guardAccept := hguardAcc
      keyCls := hkeyCls
      keyObjSplit := hkeyObj
      keyMerge := hkeyMerge }⟩

/-! ### Batched deterministic labels -/

/-- A label every model-realization of the state forces at node `x`. -/
private structure ForcedLabel (rank : Rank) (p : Problem) (s : SROIQState rank p) where
  x : s.forest.Node
  c : Concept
  hc : c ∈ sroiqClos p
  hno : c ∉ s.forest.labels x
  sound : ∀ i : Interpretation datatypeMap, p.Models i → ∀ env,
    s.forest.Realizes i env → holds i (env x) c

private def stateAddLabels {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (items : List (s.forest.Node × Concept)) (hall : ∀ it ∈ items, it.2 ∈ sroiqClos p) :
    SROIQState rank p where
  forest := s.forest.addLabels items
  within := addLabels_within s.within hall
  bindings := ⟨s.bindings.nomComplete, s.bindings.anonComplete, s.bindings.nomFunctional,
    s.bindings.anonFunctional⟩
  geom := addLabels_geom s.geom items
  abox := addLabels_aboxSeeded s.abox items
  nomsSound := s.nomsSound

/-- Add every collected forced label in one transition. -/
private def batchLabelStep {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (head : ForcedLabel rank p s) (rest : List (ForcedLabel rank p s)) : ExplainedStep rank p s :=
  let all := head :: rest
  let pairs := all.map fun it => (it.x, it.c)
  have hall : ∀ it ∈ pairs, it.2 ∈ sroiqClos p := by
    intro it hit
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hit
    exact f.hc
  let next := stateAddLabels s pairs hall
  { branches := [next]
    sound := fun i hm env hr => ⟨next, List.mem_cons_self .., env,
      addLabels_realizes hr fun it hit => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hit
        exact f.sound i hm env hr⟩
    strict := fun _ hn => by
      obtain rfl := List.mem_singleton.mp hn
      exact .addLabels pairs hall head.x head.c
        (List.mem_map.mpr ⟨head, List.mem_cons_self .., rfl⟩) head.hno rfl }

/-- Forced labels: guard-accept fillers at any node, plus conjunction parts and consequents of
    triggered TBox inclusions at unblocked nodes. Each carries its own soundness proof. -/
private def collectForcedLabels {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (triggers : TriggerIndex p) (labels : ExactLabelIndex s.forest)
    (unblocked : UnblockedIndex s.forest) : List (ForcedLabel rank p s) := Id.run do
  let b := s.forest
  let mut out : Array (ForcedLabel rank p s) := #[]
  let mut seen : Std.HashSet (Nat × Concept) := {}
  -- Newest nodes first: new forced items almost always sit there, and any
  -- non-empty batch is a valid step, so stop after a small window once found.
  let mut scanned := 0
  for x in (List.finRange (b.size + 1)).reverse do
    if out.size > 0 && scanned ≥ 16 then break
    scanned := scanned + 1
    for ⟨g, hg⟩ in (b.guardLabels x).attach do
      if hnull : g.state.nullable = true then
        if hf : labels.val x g.filler then pure () else
          if !seen.contains (x.val, g.filler) then
            seen := seen.insert (x.val, g.filler)
            out := out.push {
              x := x, c := g.filler
              hc := sroiq_guard_filler_mem (s.within.guards x hg)
              hno := fun hm => hf (labels.contains_iff.mpr hm)
              sound := fun i _ env hr => guard_accept_sound (hr.guards x g hg) hnull }
    -- Blocked nodes are scanned too: a forced item is sound and strict at any node,
    -- and skipping them would force a full blocking recomputation every step.
    if true then
      for ⟨d, hd⟩ in (b.labels x).attach do
        match d, hd with
        | .conj a c, hd =>
          if ha : labels.val x a then pure () else
            if !seen.contains (x.val, a) then
              seen := seen.insert (x.val, a)
              out := out.push {
                x := x, c := a
                hc := sroiqClos_operands (s.within.labels x hd) (by simp [operands])
                hno := fun hm => ha (labels.contains_iff.mpr hm)
                sound := fun i _ env hr => (hr.labels x _ hd).1 }
          if hc : labels.val x c then pure () else
            if !seen.contains (x.val, c) then
              seen := seen.insert (x.val, c)
              out := out.push {
                x := x, c := c
                hc := sroiqClos_operands (s.within.labels x hd) (by simp [operands])
                hno := fun hm => hc (labels.contains_iff.mpr hm)
                sound := fun i _ env hr => (hr.labels x _ hd).2 }
        | _, _ => pure ()
      let atoms := (b.labels x).filterMap litTrue?
      let cands := triggers.untriggered ++ atoms.flatMap fun a => triggers.buckets.getD a []
      for ⟨q, hq⟩ in cands do
        if hsup : labels.val x q.sup then pure () else
          if lazySkips labels x q then pure () else
            match q.sub.triggeringPremises (labels.val x) with
            | some support =>
              if !seen.contains (x.val, q.sup) then
                seen := seen.insert (x.val, q.sup)
                out := out.push {
                  x := x, c := q.sup
                  hc := (tbox_mem_sroiqClos hq).2
                  hno := fun hm => hsup (labels.contains_iff.mpr hm)
                  sound := fun i hm env hr => hm.tbox q hq (env x) (support.property.2 i (env x)
                    fun d hd => hr.labels x d (labels.contains_iff.mp (support.property.1 d hd))) }
            | none => pure ()
  return out.toList

private structure ForcedGuard (rank : Rank) (p : Problem) (s : SROIQState rank p) where
  x : s.forest.Node
  g : Guard
  hg : g ∈ sroiqGuards rank p
  hno : g ∉ s.forest.guardLabels x
  sound : ∀ i : Interpretation datatypeMap, p.Models i → ∀ env,
    s.forest.Realizes i env → g.Holds i (env x)

private def stateAddGuards {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (items : List (s.forest.Node × Guard)) (hall : ∀ it ∈ items, it.2 ∈ sroiqGuards rank p) :
    SROIQState rank p where
  forest := s.forest.addGuards items
  within := addGuards_within s.within hall
  bindings := ⟨s.bindings.nomComplete, s.bindings.anonComplete, s.bindings.nomFunctional,
    s.bindings.anonFunctional⟩
  geom := addGuards_geom s.geom items
  abox := ⟨s.abox.root, s.abox.classAssertions, s.abox.objAssertions, s.abox.negObjAssertions,
    s.abox.sameInds, s.abox.diffInds, s.abox.dataAssertions, s.abox.negDataAssertions⟩
  nomsSound := s.nomsSound

/-- Add every collected forced guard in one transition. -/
private def batchGuardStep {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (head : ForcedGuard rank p s) (rest : List (ForcedGuard rank p s)) : ExplainedStep rank p s :=
  let all := head :: rest
  let pairs := all.map fun it => (it.x, it.g)
  have hall : ∀ it ∈ pairs, it.2 ∈ sroiqGuards rank p := by
    intro it hit
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hit
    exact f.hg
  let next := stateAddGuards s pairs hall
  { branches := [next]
    sound := fun i hm env hr => ⟨next, List.mem_cons_self .., env,
      addGuards_realizes hr fun it hit => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hit
        exact f.sound i hm env hr⟩
    strict := fun _ hn => by
      obtain rfl := List.mem_singleton.mp hn
      exact .addGuards pairs hall head.x head.g
        (List.mem_map.mpr ⟨head, List.mem_cons_self .., rfl⟩) head.hno rfl }

/-- Forced guards: initial guards for `∀ r. c` at unblocked nodes and guard transitions along
    stored edges. Each carries its own soundness proof. -/
private def collectForcedGuards {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (s : SROIQState rank p) (unblocked : UnblockedIndex s.forest)
    (languages : RoleLanguageLookup rank p) (adv : GuardAdvance) (guards : GuardIndex s.forest)
    (edges : {es // es = storedEdges s.forest}) :
    List (ForcedGuard rank p s) := Id.run do
  let b := s.forest
  let mut out : Array (ForcedGuard rank p s) := #[]
  let mut addedByNode : Array (Array Guard) := Array.replicate (b.size + 1) #[]
  -- Newest nodes first: new forced items almost always sit there, and any
  -- non-empty batch is a valid step, so stop after a small window once found.
  let mut scanned := 0
  for x in (List.finRange (b.size + 1)).reverse do
    if out.size > 0 && scanned ≥ 16 then break
    scanned := scanned + 1
    -- Blocked nodes are scanned too: a forced item is sound and strict at any node,
    -- and skipping them would force a full blocking recomputation every step.
    if true then
      for ⟨d, hd⟩ in (b.labels x).attach do
        match d, hd with
        | .all r c, hd =>
          let g : Guard := ⟨languages.val r, c⟩
          have hgEq : g = ⟨roleLanguage rank p r, c⟩ :=
            congrArg (fun lookup => (⟨lookup r, c⟩ : Guard)) languages.property
          if hg : guards.val x g then pure () else
            if !(addedByNode[x.val]!).contains g then
              addedByNode := addedByNode.modify x.val (·.push g)
              out := out.push {
                x := x, g := g
                hg := hgEq.symm ▸ sroiq_initial_guard_mem (s.within.labels x hd)
                hno := fun hm => hg (guards.contains_iff.mpr hm)
                sound := fun _ hm _ hr =>
                  hgEq.symm ▸ initial_guard_sound (p.sroiqdInput hsroiqd).regular hm
                    (hr.labels x (.all r c) hd) }
        | _, _ => pure ()
  if out.size > 0 then return out.toList
  for ⟨(x, y, r), he⟩ in edges.val.attach do
    for ⟨g, hg⟩ in (b.guardLabels x).attach do
      for ⟨k, hk'⟩ in (adv.val g r).attach do
        have hk : k ∈ g.advance r := adv.property ▸ hk'
        if hky : guards.val y k then pure () else
          if !(addedByNode[y.val]!).contains k then
            addedByNode := addedByNode.modify y.val (·.push k)
            out := out.push {
              x := y, g := k
              hg := sroiq_guards_closed (s.within.guards x hg) r hk
              hno := fun hm => hky (guards.contains_iff.mpr hm)
              sound := fun _ _ _ hr =>
                guard_step_sound (hr.guards x g hg)
                  (hr.edges r x y (mem_storedEdges.mp (edges.property ▸ he))) hk }
  return out.toList

private def sroiqStepWith {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (s : SROIQState rank p)
    (rootResult : {r // r = solveDataCSP (s.forest.rootDataCSP p)}) (forced : ForcedTBoxIndex p)
    (triggers : TriggerIndex p) (languages : RoleLanguageLookup rank p) (adv : GuardAdvance)
    (skip : Nat → List Concept → OrientedRole → Concept → Bool) :
    Option (ExplainedStep rank p s) :=
  -- Apply every currently forced label, or else every forced guard, in one transition.
  -- The full sweep runs only when nothing is forced; the indexes are built once per step.
  let labels := buildExactLabelIndex s.forest
  let guards := buildGuardIndex s.forest
  let unblocked := buildUnblockedIndex s.forest
  let edges : Thunk {es // es = storedEdges s.forest} :=
    Thunk.mk fun _ => ⟨storedEdges s.forest, rfl⟩
  match countingClash? s forced with
  | some clash => some clash
  | none =>
    match collectForcedLabels s triggers labels unblocked with
    | head :: rest => some (batchLabelStep s head rest)
    | [] =>
      match collectForcedGuards hsroiqd s unblocked languages adv guards edges.get with
      | head :: rest => some (batchGuardStep s head rest)
      | [] =>
        match sroiqSweep hsroiqd s rootResult forced triggers languages adv labels guards unblocked edges skip with
        | .step t => some t
        | .done _ => none

/-- Single fair search step for full `SROIQ(D)`: returns `none` iff the reblocked
forest is clash-free and fully saturated; otherwise emits a sound, strictly
progressing branching transition. -/
def sroiqStepCached {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (skip : Nat → List Concept → OrientedRole → Concept → Bool) (s : SROIQState rank p) : Option (SROIQCheckedStep rank p s) :=
  (sroiqStepWith hsroiqd s ⟨solveDataCSP (s.forest.rootDataCSP p), rfl⟩ (buildForcedTBoxIndex p)
    (buildTriggerIndex p)
    ⟨roleLanguage rank p, rfl⟩ ⟨Guard.advance, rfl⟩ skip).map
    (·.toSROIQCheckedStep)

def sroiqStep {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (s : SROIQState rank p) : Option (SROIQCheckedStep rank p s) :=
  sroiqStepCached hsroiqd (fun _ _ _ _ => false) s

private theorem sroiqStepWith_eq {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (s : SROIQState rank p) (result : {r // r = solveDataCSP (s.forest.rootDataCSP p)})
    (forced : {f // f = buildForcedTBoxIndex p}) (triggers : {t // t = buildTriggerIndex p})
    (languages : RoleLanguageLookup rank p) (adv : GuardAdvance)
    (skip : Nat → List Concept → OrientedRole → Concept → Bool) :
    (sroiqStepWith hsroiqd s result forced.val triggers.val languages adv skip).map
      (·.toSROIQCheckedStep) =
      sroiqStepCached hsroiqd skip s := by
  obtain ⟨_, rfl⟩ := forced
  obtain ⟨_, rfl⟩ := triggers
  have hLanguage : languages = ⟨roleLanguage rank p, rfl⟩ := Subtype.ext languages.property
  have hAdv : adv = ⟨Guard.advance, rfl⟩ := Subtype.ext adv.property
  unfold sroiqStepCached
  rw [hLanguage, hAdv, show result = ⟨solveDataCSP (s.forest.rootDataCSP p), rfl⟩ from
    Subtype.ext result.property]

theorem sroiqStep_fair {rank : Rank} {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    {s : SROIQState rank p} (h : sroiqStep hsroiqd s = none) :
    s.forest.reblock.BlockedClashFree p ∧ s.forest.reblock.BlockedSaturated rank p := by
  unfold sroiqStep sroiqStepCached sroiqStepWith at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hd _
          exact hd (fun _ _ _ _ => rfl)

/-! ### Search relation, refutations, verdicts, and fuel-free `decideSROIQDAccessible` -/

inductive SROIQFollows {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true) :
    SROIQState rank p → SROIQState rank p → Prop where
  | child {s next : SROIQState rank p} {t : SROIQCheckedStep rank p s}
      (hstep : sroiqStep hsroiqd s = some t) (hmem : next ∈ t.branches) :
      SROIQFollows hsroiqd next s

theorem SROIQFollows.strictStep {rank : Rank} {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    {next s : SROIQState rank p} (h : SROIQFollows hsroiqd next s) :
    SROIQStrictStep rank p s.forest next.forest := by
  cases h with
  | child _ hmem => exact ‹SROIQCheckedStep rank p s›.strict next hmem

structure SROIQOpenLeaf (rank : Rank) (p : Problem) where
  forest : BlockedForest
  clashFree : forest.BlockedClashFree p
  saturated : forest.BlockedSaturated rank p

inductive SROIQRefutation {rank : Rank} {p : Problem} : SROIQState rank p → Prop where
  | step {s : SROIQState rank p} (t : SROIQCheckedStep rank p s)
      (closed : ∀ next ∈ t.branches, SROIQRefutation next) : SROIQRefutation s

theorem SROIQRefutation.sound {rank : Rank} {p : Problem} {s : SROIQState rank p}
    (ref : SROIQRefutation s) : ¬ s.forest.Sat p := by
  induction ref with
  | step t _ ih =>
    rintro ⟨i, hm, env, hreal⟩
    obtain ⟨next, hmem, env', hnext⟩ := t.sound i hm env hreal
    exact ih next hmem ⟨i, hm, env', hnext⟩

inductive SROIQVerdict {rank : Rank} {p : Problem} (s : SROIQState rank p) where
  | sat (leaf : SROIQOpenLeaf rank p)
  | unsat (ref : SROIQRefutation s)

private structure RootDataMemo where
  problem : DataCSP
  result : Option (List DataEdge)
  correct : result = solveDataCSP problem

private def solveRootData (problem : DataCSP) (memo : Option RootDataMemo) :
    {entry : RootDataMemo // entry.problem = problem} :=
  match memo with
  | none => ⟨⟨problem, solveDataCSP problem, rfl⟩, rfl⟩
  | some previous =>
    if h : previous.problem = problem then ⟨previous, h⟩
    else ⟨⟨problem, solveDataCSP problem, rfl⟩, rfl⟩

private def refreshLookups (forest : BlockedForest) : BlockedForest := forest

private def snapshotLookup {n : Nat} {α : Type} (get : Fin n → α) :
    { lookup : Fin n → α // lookup = get } :=
  let table := Vector.ofFn get
  ⟨fun x => table[x.val], funext fun x => Vector.getElem_ofFn x.isLt⟩

private theorem snapshotLookup_eq {n : Nat} {α : Type} (get : Fin n → α) :
    snapshotLookup get = ⟨get, rfl⟩ :=
  Subtype.ext (snapshotLookup get).property

private def refreshLookupsIndexed (forest : BlockedForest) : BlockedForest :=
  let isRoot := snapshotLookup forest.isRoot
  let nomLevel := snapshotLookup forest.nomLevel
  let parent := snapshotLookup forest.parent
  let labels := snapshotLookup forest.labels
  let guardLabels := snapshotLookup forest.guardLabels
  let down := snapshotLookup forest.down
  let up := snapshotLookup forest.up
  let loops := snapshotLookup forest.loops
  let toRoot := snapshotLookup forest.toRoot
  let blockedBy := snapshotLookup forest.blockedBy
  { forest with
    isRoot := isRoot.val
    nomLevel := nomLevel.val
    parent := parent.val
    labels := labels.val
    guardLabels := guardLabels.val
    down := down.val
    up := up.val
    loops := loops.val
    toRoot := toRoot.val
    blockedBy := blockedBy.val
    root0 := by simpa only [isRoot.property] using forest.root0
    parent_lt := by simpa only [isRoot.property, parent.property] using forest.parent_lt
    rootEdges_valid := by simpa only [isRoot.property] using forest.rootEdges_valid
    toRoot_valid := by simpa only [isRoot.property, parent.property, toRoot.property] using forest.toRoot_valid
    noms_valid := by simpa only [isRoot.property] using forest.noms_valid
    anons_valid := by simpa only [isRoot.property] using forest.anons_valid
    nnBounds_valid := by simpa only [isRoot.property, nomLevel.property] using forest.nnBounds_valid
    keyDisjoint_valid := by simpa only [isRoot.property] using forest.keyDisjoint_valid }

@[csimp] private theorem refreshLookups_eq_indexed : refreshLookups = refreshLookupsIndexed := by
  funext forest
  simp only [refreshLookups, refreshLookupsIndexed, snapshotLookup_eq]

-- Bound closure lookup depth while amortizing snapshot construction across steps.
private def refreshState {rank : Rank} {p : Problem} (state : SROIQState rank p)
    (depth : Nat) : SROIQState rank p :=
  if depth % 1 = 0 then { state with forest := refreshLookups state.forest } else state

private theorem refreshState_eq {rank : Rank} {p : Problem} (state : SROIQState rank p)
    (depth : Nat) : refreshState state depth = state := by
  unfold refreshState
  split
  · cases state; rfl
  · rfl

private inductive BranchCheck {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (xs : List (SROIQState rank p)) where
  | sat (leaf : SROIQOpenLeaf rank p)
  | jump (clash : { _c : NodeClash p // ∀ (i : Interpretation datatypeMap), p.Models i →
      ∀ env, ¬ s.forest.Realizes i env })
  | closed (proof : ∀ next ∈ xs, SROIQRefutation next) (clashes : List (Option (NodeClash p)))

private def checkBranches {rank : Rank} {p : Problem} {s : SROIQState rank p}
    (t : SROIQCheckedStep rank p s)
    (visit : ∀ next ∈ t.branches, List (NodeClash p) →
      SROIQVerdict next × Option (NodeClash p) × List (NodeClash p)) :
    (xs : List (SROIQState rank p)) → (∀ next ∈ xs, next ∈ t.branches) → List (NodeClash p) →
      BranchCheck s xs × List (NodeClash p)
  | [], _, cache => (.closed (fun _ h => (List.not_mem_nil h).elim) [], cache)
  | x :: xs, hsub, cache =>
    match visit x (hsub x (List.mem_cons_self ..)) cache with
    | (.sat leaf, _, cache') => (.sat leaf, cache')
    | (.unsat ref, clash, cache') =>
      let cache' := match clash with
        | some c => (c :: cache').take 32
        | none => cache'
      if let some jump := clash.bind s.forest.checkNodeClash then
        (.jump jump, cache')
      else
        match checkBranches t visit xs (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) cache' with
        | (.sat leaf, c) => (.sat leaf, c)
        | (.jump jump, c) => (.jump jump, c)
        | (.closed rest clashes, c) =>
          (.closed (fun y hy =>
            match List.mem_cons.mp hy with
            | .inl h => h ▸ ref
            | .inr h => rest y h) (clash :: clashes), c)

-- The problem-level indexes are parameters so they are built once per decision,
-- not once per search step.
@[noinline] private def decideSROIQDAccessibleWith {rank : Rank} {p : Problem}
    (hsroiqd : p.isSROIQD rank = true)
    (forced : {f // f = buildForcedTBoxIndex p}) (triggers : {t // t = buildTriggerIndex p})
    (languages : RoleLanguageLookup rank p) (adv : GuardAdvance)
    {s : SROIQState rank p} (acc : Acc (SROIQFollows hsroiqd) s) : SROIQVerdict s := by
  let A := { state : SROIQState rank p // Acc (SROIQFollows hsroiqd) state }
  let less : A → A → Prop := InvImage (SROIQFollows hsroiqd) Subtype.val
  let wf : WellFounded less := ⟨fun a => InvImage.accessible Subtype.val a.property⟩
  let run (state : A)
      (visit : ∀ next, less next state → Option RootDataMemo → Nat → List (NodeClash p) →
        SROIQVerdict next.val × Option (NodeClash p) × List (NodeClash p))
      (memo : Option RootDataMemo) (depth : Nat) (cache : List (NodeClash p)) :
      SROIQVerdict state.val × Option (NodeClash p) × List (NodeClash p) :=
    let current := refreshState state.val depth
    have hcurrent : current = state.val := refreshState_eq state.val depth
    -- A label set refuted earlier in this decision closes any state where it reappears.
    match cache.findSome? current.forest.checkClashAnywhere with
    | some clash =>
      let closed := (closeStep (s := current) clash.property).toSROIQCheckedStep
      (.unsat (hcurrent ▸ .step closed fun _ h => nomatch h), some clash.val, cache)
    | none =>
    let problem := current.forest.rootDataCSP p
    let saved := solveRootData problem memo
    let result : {r // r = solveDataCSP problem} :=
      ⟨saved.val.result, saved.val.correct.trans (congrArg solveDataCSP saved.property)⟩
    match h : sroiqStepWith hsroiqd current result forced.val triggers.val languages adv (fun _ _ _ _ => false) with

    | none =>
      let complete := sroiqStep_fair ((sroiqStepWith_eq hsroiqd current result forced triggers languages adv (fun _ _ _ _ => false)).symm.trans
        (congrArg (Option.map (·.toSROIQCheckedStep)) h))
      (.sat ⟨current.forest.reblock, complete.1, complete.2⟩, none, cache)
    | some t =>
      let step := t.toSROIQCheckedStep
      match checkBranches step
        (fun next hn c =>
          have hstep := (sroiqStepWith_eq hsroiqd current result forced triggers languages adv (fun _ _ _ _ => false)).symm.trans
            (congrArg (Option.map (·.toSROIQCheckedStep)) h)
          have smaller : SROIQFollows hsroiqd next state.val :=
            hcurrent ▸ SROIQFollows.child hstep hn
          visit ⟨next, state.property.inv smaller⟩ smaller
            (some saved.val) (depth + 1) c)
        t.branches (fun _ h => h) cache with
      | (.sat leaf, c) => (.sat leaf, none, c)
      | (.jump clash, c) =>
        let closed := (closeStep (s := current) clash.property).toSROIQCheckedStep
        (.unsat (hcurrent ▸ .step closed fun _ h => nomatch h), some clash.val, c)
      | (.closed proof clashes, c) =>
        let expl := t.clash <|> (t.localRule.bind (·.resolve clashes))
        let c := match expl with
          | some e => (e :: c).take 32
          | none => c
        (.unsat (hcurrent ▸ .step step proof), expl, c)
  exact (wf.fix run ⟨s, acc⟩ none 1 []).1

/-- Fuel-free decision procedure for any accessible `SROIQ(D)` search state. -/
def decideSROIQDAccessible {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    {s : SROIQState rank p} (acc : Acc (SROIQFollows hsroiqd) s) : SROIQVerdict s :=
  decideSROIQDAccessibleWith hsroiqd ⟨buildForcedTBoxIndex p, rfl⟩ ⟨buildTriggerIndex p, rfl⟩
    (buildRoleLanguageLookup rank p) (buildGuardAdvance rank p (buildRoleLanguageLookup rank p)) acc

theorem decideSROIQDAccessible_sat_iff {rank : Rank} {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    (a : Acc (SROIQFollows hsroiqd) (SROIQState.initial rank p)) :
    (∃ leaf, decideSROIQDAccessible hsroiqd a = .sat leaf) ↔ p.Sat := by
  cases h : decideSROIQDAccessible hsroiqd a with
  | sat leaf =>
    exact ⟨fun _ => sroiqd_blocked_saturated_sat hsroiqd leaf.clashFree leaf.saturated, fun _ => ⟨leaf, rfl⟩⟩
  | unsat ref =>
    exact ⟨by rintro ⟨_, h⟩; contradiction,
      fun hp => (ref.sound ((SROIQState.initial_sat_iff rank p).mpr hp)).elim⟩

theorem decideSROIQDAccessible_unsat_iff {rank : Rank} {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    (a : Acc (SROIQFollows hsroiqd) (SROIQState.initial rank p)) :
    (∃ ref, decideSROIQDAccessible hsroiqd a = .unsat ref) ↔ ¬ p.Sat := by
  cases h : decideSROIQDAccessible hsroiqd a with
  | sat leaf =>
    exact ⟨by rintro ⟨_, h⟩; contradiction,
      fun h => (h (sroiqd_blocked_saturated_sat hsroiqd leaf.clashFree leaf.saturated)).elim⟩
  | unsat ref =>
    exact ⟨fun _ hp => ref.sound ((SROIQState.initial_sat_iff rank p).mpr hp), fun _ => ⟨ref, rfl⟩⟩

theorem decideSROIQDAccessible_ontology_iff {rank : Rank} {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    (a : Acc (SROIQFollows hsroiqd) (SROIQState.initial rank p))
    (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top) :
    ((∃ leaf, decideSROIQDAccessible hsroiqd a = .sat leaf) ↔ Satisfiable datatypeMap o) ∧
    ((∃ ref, decideSROIQDAccessible hsroiqd a = .unsat ref) ↔ ¬ Satisfiable datatypeMap o) := by
  have spec := (Normalize.normalizeWithDefs_sat_iff hnorm).trans (satisfiable_iff_sat p hroot)
  exact ⟨(decideSROIQDAccessible_sat_iff a).trans spec.symm,
    (decideSROIQDAccessible_unsat_iff a).trans (not_congr spec.symm)⟩

def decideSROIQAccessible {rank : Rank} {p : Problem} (hsroiq : p.isSROIQ rank = true)
    {s : SROIQState rank p}
    (acc : Acc (SROIQFollows (p.isSROIQ_implies_isSROIQD hsroiq)) s) : SROIQVerdict s :=
  decideSROIQDAccessible (p.isSROIQ_implies_isSROIQD hsroiq) acc

theorem decideSROIQAccessible_sat_iff {rank : Rank} {p : Problem} {hsroiq : p.isSROIQ rank = true}
    (a : Acc (SROIQFollows (p.isSROIQ_implies_isSROIQD hsroiq)) (SROIQState.initial rank p)) :
    (∃ leaf, decideSROIQAccessible hsroiq a = .sat leaf) ↔ p.Sat :=
  decideSROIQDAccessible_sat_iff a

theorem decideSROIQAccessible_unsat_iff {rank : Rank} {p : Problem} {hsroiq : p.isSROIQ rank = true}
    (a : Acc (SROIQFollows (p.isSROIQ_implies_isSROIQD hsroiq)) (SROIQState.initial rank p)) :
    (∃ ref, decideSROIQAccessible hsroiq a = .unsat ref) ↔ ¬ p.Sat :=
  decideSROIQDAccessible_unsat_iff a

theorem decideSROIQAccessible_ontology_iff {rank : Rank} {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} {hsroiq : p.isSROIQ rank = true}
    (a : Acc (SROIQFollows (p.isSROIQ_implies_isSROIQD hsroiq)) (SROIQState.initial rank p))
    (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top) :
    ((∃ leaf, decideSROIQAccessible hsroiq a = .sat leaf) ↔ Satisfiable datatypeMap o) ∧
    ((∃ ref, decideSROIQAccessible hsroiq a = .unsat ref) ↔ ¬ Satisfiable datatypeMap o) :=
  decideSROIQDAccessible_ontology_iff a hnorm hroot

/-! ### Cached search: skipped witnesses, proof-carrying refutations -/

/-- One step of the cached search relation. -/
def CachedFollows {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (skip : Nat → List Concept → OrientedRole → Concept → Bool) (next s : SROIQState rank p) : Prop :=
  ∃ t, sroiqStepCached hsroiqd skip s = some t ∧ next ∈ t.branches

theorem CachedFollows.strictStep {rank : Rank} {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    {skip : Nat → List Concept → OrientedRole → Concept → Bool} {next s : SROIQState rank p} (h : CachedFollows hsroiqd skip next s) :
    SROIQStrictStep rank p s.forest next.forest := by
  obtain ⟨t, _, hm⟩ := h
  exact t.strict next hm

/-- A cached search either refutes the state with a proof built from sound steps, or stops
    at an open forest. An open forest may rely on skipped witnesses, so it only proposes
    a model, which the caller must check. -/
inductive CachedVerdict {rank : Rank} {p : Problem} (s : SROIQState rank p) where
  | unsat (ref : SROIQRefutation s)
  | opened (forest : BlockedForest)
  /-- The step budget ran out before a verdict. -/
  | exhausted

/-- Verdicts of the branches of one cached step. A refuted branch whose clash explanation
    already holds in the parent refutes the parent directly (backjumping), as in the exact
    search. -/
private inductive CachedBranches {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (xs : List (SROIQState rank p)) where
  | stopped (forest : Option BlockedForest)
  | jump (clash : { _c : NodeClash p // ∀ (i : Interpretation datatypeMap), p.Models i →
      ∀ env, ¬ s.forest.Realizes i env })
  | closed (refs : ∀ x ∈ xs, SROIQRefutation x) (clashes : List (Option (NodeClash p)))

/-- Unsatisfiable label sets found so far in one search, newest first. -/
private abbrev ClashCache (p : Problem) := List (NodeClash p)

private def ClashCache.add {p : Problem} (cache : ClashCache p) : Option (NodeClash p) → ClashCache p
  | some c => (c :: cache).take 32
  | none => cache

private def collectBranchVerdicts {rank : Rank} {p : Problem} (s : SROIQState rank p) :
    (xs : List (SROIQState rank p)) →
      (∀ x ∈ xs, Nat → ClashCache p → CachedVerdict x × Nat × Option (NodeClash p) × ClashCache p) →
      Nat → ClashCache p → CachedBranches s xs × Nat × ClashCache p
  | [], _, fuel, cache => (.closed (fun _ h => (List.not_mem_nil h).elim) [], fuel, cache)
  | x :: rest, v, fuel, cache =>
    match v x (List.mem_cons_self ..) fuel cache with
    | (.opened f, fuel', _, cache') => (.stopped (some f), fuel', cache')
    | (.exhausted, fuel', _, cache') => (.stopped none, fuel', cache')
    | (.unsat ref, fuel', clash, cache') =>
      let cache' := cache'.add clash
      if let some jump := clash.bind s.forest.checkNodeClash then (.jump jump, fuel', cache') else
      match collectBranchVerdicts s rest (fun y hy => v y (List.mem_cons_of_mem _ hy)) fuel' cache' with
      | (.stopped f, fuel'', c) => (.stopped f, fuel'', c)
      | (.jump jump, fuel'', c) => (.jump jump, fuel'', c)
      | (.closed refs clashes, fuel'', c) => (.closed (fun y hy =>
        match List.mem_cons.mp hy with
        | .inl h => h ▸ ref
        | .inr h => refs y h) (clash :: clashes), fuel'', c)

/-- A cached unsatisfiable label set present at some node of `s`. -/
private def cachedClash {rank : Rank} {p : Problem} (s : SROIQState rank p) (cache : ClashCache p) :
    Option { _c : NodeClash p // ∀ (i : Interpretation datatypeMap), p.Models i →
      ∀ env, ¬ s.forest.Realizes i env } :=
  cache.findSome? s.forest.checkClashAnywhere

/-- Cached search from `s` with at most `fuel` steps over the whole search tree. The
    problem-level indexes are built once. Refuted branches report a clash explanation, so a
    conflict that does not depend on the latest choice closes the parent without visiting
    its remaining branches. Explanations are also kept in an unsatisfiability cache: a
    state where some node holds a cached label set closes at once. -/
def decideCachedWith {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (skip : Nat → List Concept → OrientedRole → Concept → Bool) (wf : WellFounded (CachedFollows hsroiqd skip))
    (fuel : Nat) (s : SROIQState rank p) : CachedVerdict s :=
  let forced : {f // f = buildForcedTBoxIndex p} := ⟨buildForcedTBoxIndex p, rfl⟩
  let triggers : {t // t = buildTriggerIndex p} := ⟨buildTriggerIndex p, rfl⟩
  let languages := buildRoleLanguageLookup rank p
  let adv := buildGuardAdvance rank p languages
  (wf.fix (C := fun s => Nat → Nat → ClashCache p →
      CachedVerdict s × Nat × Option (NodeClash p) × ClashCache p)
      (fun state visit fuel depth cache =>
    match fuel with
    | 0 => (.exhausted, 0, none, cache)
    | fuel + 1 =>
    -- Use the same equality-checked snapshots as exact search. Generations and merges can
    -- otherwise leave long lookup chains even when the live forest has only a few nodes.
    let current := refreshState state depth
    have hcurrent : current = state := refreshState_eq state depth
    match cachedClash current cache with
    | some clash =>
      let closed := (closeStep (s := current) clash.property).toSROIQCheckedStep
      (.unsat (hcurrent ▸ .step closed fun _ h => nomatch h), fuel, some clash.val, cache)
    | none =>
    let result : {r // r = solveDataCSP (current.forest.rootDataCSP p)} :=
      ⟨solveDataCSP (current.forest.rootDataCSP p), rfl⟩
    match h : sroiqStepWith hsroiqd current result forced.val triggers.val languages adv skip with
    | none => (.opened current.forest.reblock, fuel, none, cache)
    | some t =>
      let step := t.toSROIQCheckedStep
      have hstep : sroiqStepCached hsroiqd skip current = some step :=
        (sroiqStepWith_eq hsroiqd current result forced triggers languages adv skip).symm.trans
          (congrArg (Option.map (·.toSROIQCheckedStep)) h)
      match collectBranchVerdicts current step.branches
          (fun next hn rest c => visit next (hcurrent ▸ ⟨step, hstep, hn⟩) rest (depth + 1) c)
          fuel cache with
      | (.stopped (some f), fuel', c) => (.opened f, fuel', none, c)
      | (.stopped none, fuel', c) => (.exhausted, fuel', none, c)
      | (.jump clash, fuel', c) =>
        let closed := (closeStep (s := current) clash.property).toSROIQCheckedStep
        (.unsat (hcurrent ▸ .step closed fun _ h => nomatch h), fuel', some clash.val, c)
      | (.closed refs clashes, fuel', c) =>
        let expl := t.clash <|> (t.localRule.bind (·.resolve clashes))
        (.unsat (hcurrent ▸ .step step refs), fuel', expl, c.add expl))
    s fuel 1 []).1

#print axioms refreshLookups_eq_indexed
#print axioms inspectList_eq_shared
#print axioms sroiqStep_fair
#print axioms SROIQFollows.strictStep
#print axioms decideSROIQDAccessible_sat_iff
#print axioms decideSROIQDAccessible_unsat_iff
#print axioms decideSROIQDAccessible_ontology_iff

end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
