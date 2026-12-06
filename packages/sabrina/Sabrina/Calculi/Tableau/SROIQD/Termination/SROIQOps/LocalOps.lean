import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQOps.Initial

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedForest

/-! ### Depth invariance across same-tree updates -/

theorem depth_eq_of_same_shape {b₁ b₂ : BlockedForest}
    (hs : b₁.size = b₂.size)
    (hr : ∀ x : b₁.Node, b₁.isRoot x = b₂.isRoot ⟨x.val, hs ▸ x.isLt⟩)
    (hp : ∀ x : b₁.Node, b₁.isRoot x = false →
      (b₁.parent x).val = (b₂.parent ⟨x.val, hs ▸ x.isLt⟩).val)
    (x : b₁.Node) : b₁.depth x = b₂.depth ⟨x.val, hs ▸ x.isLt⟩ := by
  by_cases hrx : b₁.isRoot x = true
  · have hrx2 : b₂.isRoot ⟨x.val, hs ▸ x.isLt⟩ = true := (hr x).symm.trans hrx
    rw [depth_root hrx, depth_root hrx2]
  · have hfx : b₁.isRoot x = false := Bool.eq_false_iff.mpr hrx
    have hfx2 : b₂.isRoot ⟨x.val, hs ▸ x.isLt⟩ = false := (hr x).symm.trans hfx
    have hc1 : b₁.Child (b₁.parent x) x := ⟨hfx, rfl⟩
    have hc2 : b₂.Child ⟨(b₁.parent x).val, hs ▸ (b₁.parent x).isLt⟩ ⟨x.val, hs ▸ x.isLt⟩ :=
      ⟨hfx2, Fin.ext (hp x hfx).symm⟩
    rw [depth_child hc1, depth_child hc2]
    exact congrArg Nat.succ (depth_eq_of_same_shape hs hr hp (b₁.parent x))
termination_by x.val
decreasing_by exact b₁.parent_lt x (Bool.eq_false_iff.mpr hrx)

theorem reblock_depth (b : BlockedForest) (x : b.Node) : b.reblock.depth x = b.depth x :=
  depth_eq_of_same_shape (b₁ := b.reblock) (b₂ := b) rfl (fun _ => rfl) (fun _ _ => rfl) x

theorem reblock_within {b : BlockedForest} {rank : Rank} {p : Problem}
    (h : b.Within rank p) : b.reblock.Within rank p :=
  ⟨h.labels, h.guards, h.roles⟩

theorem reblock_bindings {b : BlockedForest} {p : Problem}
    (h : b.BindingsValid p) : b.reblock.BindingsValid p :=
  ⟨h.nomComplete, h.anonComplete, h.nomFunctional, h.anonFunctional⟩

theorem reblock_geom {b : BlockedForest} {rank : Rank} {p : Problem}
    (h : b.ForestGeom rank p) : b.reblock.ForestGeom rank p :=
  ⟨h.nomLevel0, h.boundNomZero, h.boundAnonZero,
    fun x => (reblock_depth b x).symm ▸ h.depthBound x,
    h.nomLevelBound,
    fun x e he => (reblock_depth b x).symm ▸ h.toRootBound x e he⟩

theorem reblock_aboxSeeded {b : BlockedForest} {p : Problem}
    (h : b.ABoxSeeded p) : b.reblock.ABoxSeeded p :=
  ⟨h.root, h.classAssertions, h.objAssertions, h.negObjAssertions, h.sameInds, h.diffInds,
    h.dataAssertions, h.negDataAssertions⟩

theorem reblock_realizes {b : BlockedForest} {i : Interpretation datatypeMap}
    {env : b.Node → i.Object} : b.reblock.Realizes i env ↔ b.Realizes i env :=
  ⟨fun h => ⟨h.labels, h.edges, h.guards, h.unequal, h.noms, h.anons, h.nnBounds, h.keyDisjoint⟩,
   fun h => ⟨h.labels, h.edges, h.guards, h.unequal, h.noms, h.anons, h.nnBounds, h.keyDisjoint⟩⟩

/-! ### Local enrichments: `addLabel`, `addGuard`, `addEdge` -/

def addLabel (b : BlockedForest) (x : b.Node) (c : Concept) : BlockedForest :=
  { b with labels := fun y => if y = x then c :: b.labels y else b.labels y }

theorem addLabel_mem {b : BlockedForest} {x y : b.Node} {c d : Concept} :
    d ∈ (b.addLabel x c).labels y ↔ (y = x ∧ d = c) ∨ d ∈ b.labels y := by
  by_cases hy : y = x
  · subst hy; simp [addLabel]
  · simp [addLabel, hy]

theorem addLabel_realizes {b : BlockedForest} {i : Interpretation datatypeMap}
    {env : b.Node → i.Object} (hr : b.Realizes i env) {x : b.Node} {c : Concept}
    (hc : holds i (env x) c) : (b.addLabel x c).Realizes i env :=
  { hr with labels := fun y d hd =>
      (addLabel_mem.mp hd).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hc) (hr.labels y d) }

/-- An unsatisfiable label set applies at any node: return the first node whose labels
    contain the premises, with the clash moved to that node. This is the proof-carrying
    unsatisfiability cache. -/
def checkClashAnywhere {p : Problem} (b : BlockedForest) (clash : NodeClash p) :
    Option { _c : NodeClash p // ∀ (i : Interpretation datatypeMap), p.Models i →
      ∀ env, ¬ b.Realizes i env } :=
  (List.finRange (b.size + 1)).findSome? fun x =>
    if h : clash.premises.all (b.labels x).contains then
      some ⟨{ clash with node := x.val }, fun i hm env hr =>
        clash.sound i hm (env x) fun c hc => hr.labels x c
          (List.contains_iff_mem.mp (List.all_eq_true.mp h c hc))⟩
    else none

/-- A conflict learned deeper in search can close this forest when all its
    premises already hold at one of this forest's nodes. -/
def checkNodeClash {p : Problem} (b : BlockedForest) (clash : NodeClash p) :
    Option { _c : NodeClash p // ∀ (i : Interpretation datatypeMap), p.Models i →
      ∀ env, ¬ b.Realizes i env } := do
  if hnode : clash.node < b.size + 1 then
    let x : b.Node := ⟨clash.node, hnode⟩
    if h : clash.premises.all (b.labels x).contains then
      return ⟨clash, fun i hm env hr =>
        clash.sound i hm (env x) fun c hc => hr.labels x c
          (List.contains_iff_mem.mp (List.all_eq_true.mp h c hc))⟩
    else none
  else none

theorem addLabel_within {b : BlockedForest} {rank : Rank} {p : Problem}
    (hw : b.Within rank p) {x : b.Node} {c : Concept} (hc : c ∈ sroiqClos p) :
    (b.addLabel x c).Within rank p :=
  { hw with labels := fun y _ hd =>
      (addLabel_mem.mp hd).elim (fun ⟨_, h2⟩ => h2 ▸ hc) (fun hm => hw.labels y hm) }

theorem addLabel_depth (b : BlockedForest) (x : b.Node) (c : Concept) (z : b.Node) :
    (b.addLabel x c).depth z = b.depth z :=
  depth_eq_of_same_shape (b₁ := b.addLabel x c) (b₂ := b) rfl (fun _ => rfl) (fun _ _ => rfl) z

theorem addLabel_geom {b : BlockedForest} {rank : Rank} {p : Problem}
    (hg : b.ForestGeom rank p) (x : b.Node) (c : Concept) :
    (b.addLabel x c).ForestGeom rank p :=
  ⟨hg.nomLevel0, hg.boundNomZero, hg.boundAnonZero,
    fun z => (addLabel_depth b x c z).symm ▸ hg.depthBound z,
    hg.nomLevelBound,
    fun z e he => (addLabel_depth b x c z).symm ▸ hg.toRootBound z e he⟩

theorem addLabel_aboxSeeded {b : BlockedForest} {p : Problem}
    (ha : b.ABoxSeeded p) (x : b.Node) (c : Concept) :
    (b.addLabel x c).ABoxSeeded p :=
  ⟨addLabel_mem.mpr (.inr ha.root),
    fun ac h r hr => addLabel_mem.mpr (.inr (ha.classAssertions ac h r hr)),
    ha.objAssertions,
    fun rab h r hr => addLabel_mem.mpr (.inr (ha.negObjAssertions rab h r hr)),
    fun ab h r hr => addLabel_mem.mpr (.inr (ha.sameInds ab h r hr)),
    fun ab h r hr => addLabel_mem.mpr (.inr (ha.diffInds ab h r hr)),
    fun dal h r hr => addLabel_mem.mpr (.inr (ha.dataAssertions dal h r hr)),
    fun dal h r hr => addLabel_mem.mpr (.inr (ha.negDataAssertions dal h r hr))⟩

theorem addLabel_protected {b : BlockedForest} {x : b.Node} {c : Concept}
    {z : b.Node} {r : OrientedRole} {d : Concept} {n : Nat}
    (hp : b.ProtectedWitnesses z r d n) : (b.addLabel x c).ProtectedWitnesses z r d n := by
  obtain ⟨ys, hlen, hnd, hdist, hspec⟩ := hp
  exact ⟨ys, hlen, hnd, hdist, fun y hy =>
    ⟨(hspec y hy).1, (hspec y hy).2.1, addLabel_mem.mpr (.inr (hspec y hy).2.2)⟩⟩

/-- Add several labels in one structure update; the node set is unchanged. -/
def addLabels (b : BlockedForest) (items : List (b.Node × Concept)) : BlockedForest :=
  { b with labels := fun y => (items.filterMap fun it => if it.1 = y then some it.2 else none) ++ b.labels y }

theorem addLabels_mem {b : BlockedForest} {items : List (b.Node × Concept)} {y : b.Node} {d : Concept} :
    d ∈ (b.addLabels items).labels y ↔ (y, d) ∈ items ∨ d ∈ b.labels y := by
  simp only [addLabels, List.mem_append, List.mem_filterMap]
  constructor
  · rintro (⟨⟨z, e⟩, hm, he⟩ | h)
    · simp only at he
      split at he
      · rename_i hz; cases he; subst hz; exact .inl hm
      · cases he
    · exact .inr h
  · rintro (h | h)
    · exact .inl ⟨(y, d), h, by simp⟩
    · exact .inr h

theorem addLabels_realizes {b : BlockedForest} {i : Interpretation datatypeMap}
    {env : b.Node → i.Object} (hr : b.Realizes i env) {items : List (b.Node × Concept)}
    (hitems : ∀ it ∈ items, holds i (env it.1) it.2) : (b.addLabels items).Realizes i env :=
  { hr with labels := fun y d hd =>
      (addLabels_mem.mp hd).elim (fun hm => hitems _ hm) (hr.labels y d) }

theorem addLabels_within {b : BlockedForest} {rank : Rank} {p : Problem}
    (hw : b.Within rank p) {items : List (b.Node × Concept)} (hc : ∀ it ∈ items, it.2 ∈ sroiqClos p) :
    (b.addLabels items).Within rank p :=
  { hw with labels := fun y _ hd =>
      (addLabels_mem.mp hd).elim (fun hm => hc _ hm) (fun hm => hw.labels y hm) }

theorem addLabels_depth (b : BlockedForest) (items : List (b.Node × Concept)) (z : b.Node) :
    (b.addLabels items).depth z = b.depth z :=
  depth_eq_of_same_shape (b₁ := b.addLabels items) (b₂ := b) rfl (fun _ => rfl) (fun _ _ => rfl) z

theorem addLabels_geom {b : BlockedForest} {rank : Rank} {p : Problem}
    (hg : b.ForestGeom rank p) (items : List (b.Node × Concept)) :
    (b.addLabels items).ForestGeom rank p :=
  ⟨hg.nomLevel0, hg.boundNomZero, hg.boundAnonZero,
    fun z => (addLabels_depth b items z).symm ▸ hg.depthBound z,
    hg.nomLevelBound,
    fun z e he => (addLabels_depth b items z).symm ▸ hg.toRootBound z e he⟩

theorem addLabels_aboxSeeded {b : BlockedForest} {p : Problem}
    (ha : b.ABoxSeeded p) (items : List (b.Node × Concept)) :
    (b.addLabels items).ABoxSeeded p :=
  ⟨addLabels_mem.mpr (.inr ha.root),
    fun ac h r hr => addLabels_mem.mpr (.inr (ha.classAssertions ac h r hr)),
    ha.objAssertions,
    fun rab h r hr => addLabels_mem.mpr (.inr (ha.negObjAssertions rab h r hr)),
    fun ab h r hr => addLabels_mem.mpr (.inr (ha.sameInds ab h r hr)),
    fun ab h r hr => addLabels_mem.mpr (.inr (ha.diffInds ab h r hr)),
    fun dal h r hr => addLabels_mem.mpr (.inr (ha.dataAssertions dal h r hr)),
    fun dal h r hr => addLabels_mem.mpr (.inr (ha.negDataAssertions dal h r hr))⟩

theorem addLabels_protected {b : BlockedForest} {items : List (b.Node × Concept)}
    {z : b.Node} {r : OrientedRole} {d : Concept} {n : Nat}
    (hp : b.ProtectedWitnesses z r d n) : (b.addLabels items).ProtectedWitnesses z r d n := by
  obtain ⟨ys, hlen, hnd, hdist, hspec⟩ := hp
  exact ⟨ys, hlen, hnd, hdist, fun y hy =>
    ⟨(hspec y hy).1, (hspec y hy).2.1, addLabels_mem.mpr (.inr (hspec y hy).2.2)⟩⟩

def addGuard (b : BlockedForest) (x : b.Node) (g : Guard) : BlockedForest :=
  { b with guardLabels := fun y => if y = x then g :: b.guardLabels y else b.guardLabels y }

theorem addGuard_mem {b : BlockedForest} {x y : b.Node} {g k : Guard} :
    k ∈ (b.addGuard x g).guardLabels y ↔ (y = x ∧ k = g) ∨ k ∈ b.guardLabels y := by
  by_cases hy : y = x
  · subst hy; simp [addGuard]
  · simp [addGuard, hy]

theorem addGuard_realizes {b : BlockedForest} {i : Interpretation datatypeMap}
    {env : b.Node → i.Object} (hr : b.Realizes i env) {x : b.Node} {g : Guard}
    (hg : g.Holds i (env x)) : (b.addGuard x g).Realizes i env :=
  { hr with guards := fun y k hk =>
      (addGuard_mem.mp hk).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hg) (hr.guards y k) }

theorem addGuard_within {b : BlockedForest} {rank : Rank} {p : Problem}
    (hw : b.Within rank p) {x : b.Node} {g : Guard} (hg : g ∈ sroiqGuards rank p) :
    (b.addGuard x g).Within rank p :=
  { hw with guards := fun y _ hk =>
      (addGuard_mem.mp hk).elim (fun ⟨_, h2⟩ => h2 ▸ hg) (fun hm => hw.guards y hm) }

theorem addGuard_depth (b : BlockedForest) (x : b.Node) (g : Guard) (z : b.Node) :
    (b.addGuard x g).depth z = b.depth z :=
  depth_eq_of_same_shape (b₁ := b.addGuard x g) (b₂ := b) rfl (fun _ => rfl) (fun _ _ => rfl) z

theorem addGuard_geom {b : BlockedForest} {rank : Rank} {p : Problem}
    (hg : b.ForestGeom rank p) (x : b.Node) (g : Guard) :
    (b.addGuard x g).ForestGeom rank p :=
  ⟨hg.nomLevel0, hg.boundNomZero, hg.boundAnonZero,
    fun z => (addGuard_depth b x g z).symm ▸ hg.depthBound z,
    hg.nomLevelBound,
    fun z e he => (addGuard_depth b x g z).symm ▸ hg.toRootBound z e he⟩

/-- Add several guards in one structure update; the node set is unchanged. -/
def addGuards (b : BlockedForest) (items : List (b.Node × Guard)) : BlockedForest :=
  { b with guardLabels := fun y => (items.filterMap fun it => if it.1 = y then some it.2 else none) ++ b.guardLabels y }

theorem addGuards_mem {b : BlockedForest} {items : List (b.Node × Guard)} {y : b.Node} {k : Guard} :
    k ∈ (b.addGuards items).guardLabels y ↔ (y, k) ∈ items ∨ k ∈ b.guardLabels y := by
  simp only [addGuards, List.mem_append, List.mem_filterMap]
  constructor
  · rintro (⟨⟨z, g⟩, hm, hg⟩ | h)
    · simp only at hg
      split at hg
      · rename_i hz; cases hg; subst hz; exact .inl hm
      · cases hg
    · exact .inr h
  · rintro (h | h)
    · exact .inl ⟨(y, k), h, by simp⟩
    · exact .inr h

theorem addGuards_realizes {b : BlockedForest} {i : Interpretation datatypeMap}
    {env : b.Node → i.Object} (hr : b.Realizes i env) {items : List (b.Node × Guard)}
    (hitems : ∀ it ∈ items, it.2.Holds i (env it.1)) : (b.addGuards items).Realizes i env :=
  { hr with guards := fun y k hk =>
      (addGuards_mem.mp hk).elim (fun hm => hitems _ hm) (hr.guards y k) }

theorem addGuards_within {b : BlockedForest} {rank : Rank} {p : Problem}
    (hw : b.Within rank p) {items : List (b.Node × Guard)} (hg : ∀ it ∈ items, it.2 ∈ sroiqGuards rank p) :
    (b.addGuards items).Within rank p :=
  { hw with guards := fun y _ hk =>
      (addGuards_mem.mp hk).elim (fun hm => hg _ hm) (fun hm => hw.guards y hm) }

theorem addGuards_depth (b : BlockedForest) (items : List (b.Node × Guard)) (z : b.Node) :
    (b.addGuards items).depth z = b.depth z :=
  depth_eq_of_same_shape (b₁ := b.addGuards items) (b₂ := b) rfl (fun _ => rfl) (fun _ _ => rfl) z

theorem addGuards_geom {b : BlockedForest} {rank : Rank} {p : Problem}
    (hg : b.ForestGeom rank p) (items : List (b.Node × Guard)) :
    (b.addGuards items).ForestGeom rank p :=
  ⟨hg.nomLevel0, hg.boundNomZero, hg.boundAnonZero,
    fun z => (addGuards_depth b items z).symm ▸ hg.depthBound z,
    hg.nomLevelBound,
    fun z e he => (addGuards_depth b items z).symm ▸ hg.toRootBound z e he⟩

def addKeyDisjoint (b : BlockedForest) (r₁ r₂ : b.Node) (dp : IRI)
    (hr₁ : b.isRoot r₁ = true) (hr₂ : b.isRoot r₂ = true) : BlockedForest :=
  { b with
    keyDisjoint := (r₁, r₂, dp) :: b.keyDisjoint
    keyDisjoint_valid := by
      intro e he
      rcases List.mem_cons.mp he with rfl | hm
      · exact ⟨hr₁, hr₂⟩
      · exact b.keyDisjoint_valid e hm }

theorem addKeyDisjoint_realizes {b : BlockedForest} {i : Interpretation datatypeMap}
    {env : b.Node → i.Object} (hr : b.Realizes i env) {r₁ r₂ : b.Node} {dp : IRI}
    (hr₁ : b.isRoot r₁ = true) (hr₂ : b.isRoot r₂ = true)
    (hkd : ∀ y : i.Data, ¬ (i.dataProperties dp (env r₁) y ∧ i.dataProperties dp (env r₂) y)) :
    (b.addKeyDisjoint r₁ r₂ dp hr₁ hr₂).Realizes i env := by
  refine { hr with keyDisjoint := fun e he y => ?_ }
  rcases List.mem_cons.mp he with rfl | hm
  · exact hkd y
  · exact hr.keyDisjoint e hm y

theorem addKeyDisjoint_within {b : BlockedForest} {rank : Rank} {p : Problem}
    (hw : b.Within rank p) (r₁ r₂ : b.Node) (dp : IRI)
    (hr₁ : b.isRoot r₁ = true) (hr₂ : b.isRoot r₂ = true) :
    (b.addKeyDisjoint r₁ r₂ dp hr₁ hr₂).Within rank p :=
  ⟨hw.labels, hw.guards, hw.roles⟩

theorem addKeyDisjoint_depth (b : BlockedForest) (r₁ r₂ : b.Node) (dp : IRI)
    (hr₁ : b.isRoot r₁ = true) (hr₂ : b.isRoot r₂ = true) (z : b.Node) :
    (b.addKeyDisjoint r₁ r₂ dp hr₁ hr₂).depth z = b.depth z :=
  depth_eq_of_same_shape (b₁ := b.addKeyDisjoint r₁ r₂ dp hr₁ hr₂) (b₂ := b)
    rfl (fun _ => rfl) (fun _ _ => rfl) z

theorem addKeyDisjoint_geom {b : BlockedForest} {rank : Rank} {p : Problem}
    (hg : b.ForestGeom rank p) (r₁ r₂ : b.Node) (dp : IRI)
    (hr₁ : b.isRoot r₁ = true) (hr₂ : b.isRoot r₂ = true) :
    (b.addKeyDisjoint r₁ r₂ dp hr₁ hr₂).ForestGeom rank p :=
  ⟨hg.nomLevel0, hg.boundNomZero, hg.boundAnonZero,
    fun z => (addKeyDisjoint_depth b r₁ r₂ dp hr₁ hr₂ z).symm ▸ hg.depthBound z,
    hg.nomLevelBound,
    fun z e he => (addKeyDisjoint_depth b r₁ r₂ dp hr₁ hr₂ z).symm ▸ hg.toRootBound z e he⟩

theorem addKeyDisjoint_aboxSeeded {b : BlockedForest} {p : Problem}
    (ha : b.ABoxSeeded p) (r₁ r₂ : b.Node) (dp : IRI)
    (hr₁ : b.isRoot r₁ = true) (hr₂ : b.isRoot r₂ = true) :
    (b.addKeyDisjoint r₁ r₂ dp hr₁ hr₂).ABoxSeeded p :=
  ⟨ha.root, ha.classAssertions, ha.objAssertions, ha.negObjAssertions,
    ha.sameInds, ha.diffInds, ha.dataAssertions, ha.negDataAssertions⟩

theorem addKeyDisjoint_protected {b : BlockedForest} {r₁ r₂ : b.Node} {dp : IRI}
    {hr₁ : b.isRoot r₁ = true} {hr₂ : b.isRoot r₂ = true}
    {z : b.Node} {r : OrientedRole} {d : Concept} {n : Nat}
    (hp : b.ProtectedWitnesses z r d n) :
    (b.addKeyDisjoint r₁ r₂ dp hr₁ hr₂).ProtectedWitnesses z r d n := by
  obtain ⟨ys, hlen, hnd, hdist, hspec⟩ := hp
  exact ⟨ys, hlen, hnd, hdist, hspec⟩

/-- Geometric admissibility for adding an edge `(r, x, y)` in a forest:
loop, root-to-root, parent-child, or blockable-to-root (non-parent). -/
def EdgeAdmissible (b : BlockedForest) (x y : b.Node) : Prop :=
  x = y ∨ (b.isRoot x = true ∧ b.isRoot y = true) ∨ b.Child x y ∨ b.Child y x ∨
  (b.isRoot x = false ∧ b.isRoot y = true) ∨ (b.isRoot x = true ∧ b.isRoot y = false)

theorem Edge.admissible {b : BlockedForest} {r : OrientedRole} {x y : b.Node}
    (h : b.Edge r x y) : b.EdgeAdmissible x y := by
  rcases h with ⟨h, _⟩ | ⟨hx, hy, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | htr | htr
  · exact .inl h
  · exact .inr (.inl ⟨hx, hy⟩)
  · exact .inr (.inr (.inl hc))
  · exact .inr (.inr (.inr (.inl hc)))
  · have ⟨hx, hy, _⟩ := b.toRoot_valid x _ htr
    exact .inr (.inr (.inr (.inr (.inl ⟨hx, hy⟩))))
  · have ⟨hy, hx, _⟩ := b.toRoot_valid y _ htr
    exact .inr (.inr (.inr (.inr (.inr ⟨hx, hy⟩))))

/-- Add an oriented edge `r` from `x` to `y` into the unique disjoint edge
bucket matching their geometric relationship. Preserves `size`, `isRoot`,
`parent`, `nomLevel`, `labels`, `guardLabels`, `noms`, `anons`, `unequal`,
and `nnBounds` definitionally. -/
def addEdge (b : BlockedForest) (r : OrientedRole) (x y : b.Node) : BlockedForest :=
  { b with
    loops := fun z =>
      if x = y ∧ z = x then r.1 :: b.loops z else b.loops z
    rootEdges :=
      if x ≠ y ∧ b.isRoot x = true ∧ b.isRoot y = true then
        (if r.2 then (r.1, y, x) else (r.1, x, y)) :: b.rootEdges
      else b.rootEdges
    rootEdges_valid := by
      intro e he
      split at he
      · rename_i h
        rcases List.mem_cons.mp he with rfl | hm
        · cases r.2 <;> simp [h.1, h.1.symm, h.2.1, h.2.2]
        · exact b.rootEdges_valid e hm
      · exact b.rootEdges_valid e he
    down := fun z =>
      if (b.isRoot y = false ∧ b.parent y = x ∧ z = y ∧ r.2 = false) ∨
         (b.isRoot x = false ∧ b.parent x = y ∧ z = x ∧ r.2 = true) then
        r.1 :: b.down z
      else b.down z
    up := fun z =>
      if (b.isRoot y = false ∧ b.parent y = x ∧ z = y ∧ r.2 = true) ∨
         (b.isRoot x = false ∧ b.parent x = y ∧ z = x ∧ r.2 = false) then
        r.1 :: b.up z
      else b.up z
    toRoot := fun z =>
      if b.isRoot x = false ∧ b.isRoot y = true ∧ b.parent x ≠ y ∧ z = x then
        (r, y) :: b.toRoot z
      else if b.isRoot x = true ∧ b.isRoot y = false ∧ b.parent y ≠ x ∧ z = y then
        (converse r, x) :: b.toRoot z
      else b.toRoot z
    toRoot_valid := by
      intro z e he
      split at he
      · rename_i h
        rcases List.mem_cons.mp he with rfl | hm
        · exact ⟨h.2.2.2 ▸ h.1, h.2.1, h.2.2.2 ▸ h.2.2.1⟩
        · exact b.toRoot_valid z e hm
      · split at he
        · rename_i h
          rcases List.mem_cons.mp he with rfl | hm
          · exact ⟨h.2.2.2 ▸ h.2.1, h.1, h.2.2.2 ▸ h.2.2.1⟩
          · exact b.toRoot_valid z e hm
        · exact b.toRoot_valid z e he }

theorem addEdge_depth (b : BlockedForest) (r : OrientedRole) (x y z : b.Node) :
    (b.addEdge r x y).depth z = b.depth z :=
  depth_eq_of_same_shape (b₁ := b.addEdge r x y) (b₂ := b) rfl (fun _ => rfl) (fun _ _ => rfl) z

theorem addEdge_monotone {b : BlockedForest} {r : OrientedRole} {x y : b.Node} :
    (∀ z, b.down z ⊆ (b.addEdge r x y).down z) ∧
    (∀ z, b.up z ⊆ (b.addEdge r x y).up z) ∧
    (∀ z, b.loops z ⊆ (b.addEdge r x y).loops z) ∧
    (b.rootEdges ⊆ (b.addEdge r x y).rootEdges) ∧
    (∀ z, b.toRoot z ⊆ (b.addEdge r x y).toRoot z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z s hs; dsimp [addEdge]; split; exact List.mem_cons_of_mem _ hs; exact hs
  · intro z s hs; dsimp [addEdge]; split; exact List.mem_cons_of_mem _ hs; exact hs
  · intro z s hs; dsimp [addEdge]; split; exact List.mem_cons_of_mem _ hs; exact hs
  · intro e he; dsimp [addEdge]; split; exact List.mem_cons_of_mem _ he; exact he
  · intro z e he; dsimp [addEdge]
    split
    · exact List.mem_cons_of_mem _ he
    · split; exact List.mem_cons_of_mem _ he; exact he

theorem addEdge_retains {b : BlockedForest} {r s : OrientedRole} {x y u v : b.Node}
    (he : b.Edge s u v) : (b.addEdge r x y).Edge s u v := by
  have ⟨hd, hu, hl, hr, ht⟩ := addEdge_monotone (b := b) (r := r) (x := x) (y := y)
  rcases he with ⟨rfl, h⟩ | ⟨hu', hv', h⟩ | ⟨hc, h⟩ | ⟨hc, h⟩ | h | h
  · exact .inl ⟨rfl, hl _ h⟩
  · refine .inr (.inl ⟨hu', hv', ?_⟩); rcases s with ⟨_, _ | _⟩ <;> exact hr h
  · refine .inr (.inr (.inl ⟨hc, ?_⟩))
    rcases s with ⟨_, _ | _⟩
    · exact hd _ h
    · exact hu _ h
  · refine .inr (.inr (.inr (.inl ⟨hc, ?_⟩)))
    rcases s with ⟨_, _ | _⟩
    · exact hu _ h
    · exact hd _ h
  · exact .inr (.inr (.inr (.inr (.inl (ht _ h)))))
  · exact .inr (.inr (.inr (.inr (.inr (ht _ h)))))

theorem addEdge_has_edge {b : BlockedForest} {r : OrientedRole} {x y : b.Node}
    (hadm : b.EdgeAdmissible x y) : (b.addEdge r x y).Edge r x y := by
  rcases hadm with rfl | ⟨hx, hy⟩ | hcy | hcx | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact .inl ⟨rfl, by simp [addEdge]⟩
  · by_cases hxy : x = y
    · subst hxy; exact .inl ⟨rfl, by simp [addEdge]⟩
    · refine .inr (.inl ⟨hx, hy, ?_⟩)
      rcases r with ⟨rn, _ | _⟩
      · change (rn, x, y) ∈ if x ≠ y ∧ b.isRoot x = true ∧ b.isRoot y = true then (rn, x, y) :: b.rootEdges else b.rootEdges
        rw [ite_eq_left ⟨hxy, hx, hy⟩]; exact List.mem_cons_self ..
      · change (rn, y, x) ∈ if x ≠ y ∧ b.isRoot x = true ∧ b.isRoot y = true then (rn, y, x) :: b.rootEdges else b.rootEdges
        rw [ite_eq_left ⟨hxy, hx, hy⟩]; exact List.mem_cons_self ..
  · refine .inr (.inr (.inl ⟨hcy, ?_⟩))
    rcases r with ⟨rn, _ | _⟩ <;> simp [Down, addEdge, hcy.1, hcy.2]
  · refine .inr (.inr (.inr (.inl ⟨hcx, ?_⟩)))
    rcases r with ⟨rn, _ | _⟩ <;> simp [Down, converse, addEdge, hcx.1, hcx.2]
  · by_cases hp : b.parent x = y
    · refine .inr (.inr (.inr (.inl ⟨⟨hx, hp⟩, ?_⟩)))
      rcases r with ⟨rn, _ | _⟩ <;> simp [Down, converse, addEdge, hx, hp]
    · refine .inr (.inr (.inr (.inr (.inl ?_))))
      change (r, y) ∈ if b.isRoot x = false ∧ b.isRoot y = true ∧ b.parent x ≠ y ∧ x = x then
        (r, y) :: b.toRoot x else _
      rw [ite_eq_left ⟨hx, hy, hp, rfl⟩]; exact List.mem_cons_self ..
  · by_cases hp : b.parent y = x
    · refine .inr (.inr (.inl ⟨⟨hy, hp⟩, ?_⟩))
      rcases r with ⟨rn, _ | _⟩ <;> simp [Down, addEdge, hy, hp]
    · refine .inr (.inr (.inr (.inr (.inr ?_))))
      have hnot : ¬ (b.isRoot x = false ∧ b.isRoot y = true ∧ b.parent x ≠ y ∧ y = x) := by
        intro h; rw [hx] at h; cases h.1
      change (converse r, x) ∈ if b.isRoot x = false ∧ b.isRoot y = true ∧ b.parent x ≠ y ∧ y = x then
        (r, y) :: b.toRoot y
        else if b.isRoot x = true ∧ b.isRoot y = false ∧ b.parent y ≠ x ∧ y = y then
        (converse r, x) :: b.toRoot y else b.toRoot y
      rw [ite_eq_right hnot, ite_eq_left ⟨hx, hy, hp, rfl⟩]; exact List.mem_cons_self ..

theorem addEdge_realizes {b : BlockedForest} {i : Interpretation datatypeMap}
    {env : b.Node → i.Object} (hr : b.Realizes i env) {r : OrientedRole} {x y : b.Node}
    (he : holdsOriented i r (env x) (env y)) : (b.addEdge r x y).Realizes i env := by
  refine { hr with edges := fun s u v huv => ?_ }
  rcases huv with ⟨rfl, hl⟩ | ⟨hu, hv, hre⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | htr | htr
  · dsimp [addEdge] at hl
    split at hl
    · rename_i h
      rcases List.mem_cons.mp hl with hsr | hm
      · obtain ⟨hxy, hux⟩ := h
        rw [hux]
        have he' : holdsOriented i r (env x) (env x) := hxy ▸ he
        rcases r with ⟨rn, _ | _⟩ <;> rcases s with ⟨sn, _ | _⟩ <;>
          (dsimp at hsr; subst hsr; exact he')
      · exact hr.edges s u u (.inl ⟨rfl, hm⟩)
    · exact hr.edges s u u (.inl ⟨rfl, hl⟩)
  · have rootCase (sn : IRI) (a c : b.Node) (h : (sn, a, c) ∈ (b.addEdge r x y).rootEdges) :
        holdsOriented i (sn, false) (env a) (env c) := by
      dsimp [addEdge] at h
      split at h
      · rename_i hcond
        rcases List.mem_cons.mp h with hnew | hold
        · rcases r with ⟨rn, _ | _⟩ <;> simp at hnew
          · obtain ⟨rfl, rfl, rfl⟩ := hnew; exact he
          · obtain ⟨rfl, rfl, rfl⟩ := hnew; exact (orientation_flip i (sn, false) _ _).mp he
        · exact hr.edges (sn, false) a c (.inr (.inl ⟨(b.rootEdges_valid _ hold).1, (b.rootEdges_valid _ hold).2.1, hold⟩))
      · exact hr.edges (sn, false) a c (.inr (.inl ⟨(b.rootEdges_valid _ h).1, (b.rootEdges_valid _ h).2.1, h⟩))
    rcases s with ⟨sn, _ | _⟩
    · exact rootCase sn u v hre
    · exact (orientation_flip i (sn, false) _ _).mpr (rootCase sn v u hre)
  · have downCase (s' : OrientedRole) (a c : b.Node) (hc' : b.Child a c)
        (hd' : (b.addEdge r x y).Down s' c) : holdsOriented i s' (env a) (env c) := by
      rcases s' with ⟨sn, _ | _⟩
      · dsimp [Down, addEdge] at hd'
        split at hd'
        · rename_i hcond
          rcases List.mem_cons.mp hd' with hsr | hm
          · subst hsr
            rcases hcond with ⟨_, hpy, rfl, hr2⟩ | ⟨_, hpx, rfl, hr2⟩
            · have ha : a = x := hc'.2.symm.trans hpy
              subst ha; rcases r with ⟨rn, _ | _⟩; exact he; cases hr2
            · have ha : a = y := hc'.2.symm.trans hpx
              subst ha; rcases r with ⟨rn, _ | _⟩; cases hr2; exact (orientation_flip i (rn, false) _ _).mp he
          · exact hr.edges (sn, false) a c (.inr (.inr (.inl ⟨hc', hm⟩)))
        · exact hr.edges (sn, false) a c (.inr (.inr (.inl ⟨hc', hd'⟩)))
      · dsimp [Down, addEdge] at hd'
        split at hd'
        · rename_i hcond
          rcases List.mem_cons.mp hd' with hsr | hm
          · subst hsr
            rcases hcond with ⟨_, hpy, rfl, hr2⟩ | ⟨_, hpx, rfl, hr2⟩
            · have ha : a = x := hc'.2.symm.trans hpy
              subst ha; rcases r with ⟨rn, _ | _⟩; cases hr2; exact he
            · have ha : a = y := hc'.2.symm.trans hpx
              subst ha; rcases r with ⟨rn, _ | _⟩; exact (orientation_flip i (rn, false) _ _).mpr he; cases hr2
          · exact hr.edges (sn, true) a c (.inr (.inr (.inl ⟨hc', hm⟩)))
        · exact hr.edges (sn, true) a c (.inr (.inr (.inl ⟨hc', hd'⟩)))
    exact downCase s u v hc hd
  · have downCase (s' : OrientedRole) (a c : b.Node) (hc' : b.Child a c)
        (hd' : (b.addEdge r x y).Down s' c) : holdsOriented i s' (env a) (env c) := by
      rcases s' with ⟨sn, _ | _⟩
      · dsimp [Down, addEdge] at hd'
        split at hd'
        · rename_i hcond
          rcases List.mem_cons.mp hd' with hsr | hm
          · subst hsr
            rcases hcond with ⟨_, hpy, rfl, hr2⟩ | ⟨_, hpx, rfl, hr2⟩
            · have ha : a = x := hc'.2.symm.trans hpy
              subst ha; rcases r with ⟨rn, _ | _⟩; exact he; cases hr2
            · have ha : a = y := hc'.2.symm.trans hpx
              subst ha; rcases r with ⟨rn, _ | _⟩; cases hr2; exact (orientation_flip i (rn, false) _ _).mp he
          · exact hr.edges (sn, false) a c (.inr (.inr (.inl ⟨hc', hm⟩)))
        · exact hr.edges (sn, false) a c (.inr (.inr (.inl ⟨hc', hd'⟩)))
      · dsimp [Down, addEdge] at hd'
        split at hd'
        · rename_i hcond
          rcases List.mem_cons.mp hd' with hsr | hm
          · subst hsr
            rcases hcond with ⟨_, hpy, rfl, hr2⟩ | ⟨_, hpx, rfl, hr2⟩
            · have ha : a = x := hc'.2.symm.trans hpy
              subst ha; rcases r with ⟨rn, _ | _⟩; cases hr2; exact he
            · have ha : a = y := hc'.2.symm.trans hpx
              subst ha; rcases r with ⟨rn, _ | _⟩; exact (orientation_flip i (rn, false) _ _).mpr he; cases hr2
          · exact hr.edges (sn, true) a c (.inr (.inr (.inl ⟨hc', hm⟩)))
        · exact hr.edges (sn, true) a c (.inr (.inr (.inl ⟨hc', hd'⟩)))
    exact (orientation_flip i s _ _).mp (downCase (converse s) v u hc hd)
  · dsimp [addEdge] at htr
    split at htr
    · rename_i h; rcases List.mem_cons.mp htr with hnew | hm
      · cases hnew; rw [h.2.2.2]; exact he
      · exact hr.edges s u v (.inr (.inr (.inr (.inr (.inl hm)))))
    · split at htr
      · rename_i h; rcases List.mem_cons.mp htr with hnew | hm
        · cases hnew; rw [h.2.2.2]; exact (orientation_flip i r _ _).mpr he
        · exact hr.edges s u v (.inr (.inr (.inr (.inr (.inl hm)))))
      · exact hr.edges s u v (.inr (.inr (.inr (.inr (.inl htr)))))
  · dsimp [addEdge] at htr
    split at htr
    · rename_i h; rcases List.mem_cons.mp htr with hnew | hm
      · have hsr : s = converse r := by
          have := congrArg converse (congrArg Prod.fst hnew); simpa [converse_converse] using this
        have huv : u = y := congrArg Prod.snd hnew
        rw [hsr, huv, h.2.2.2]; exact (orientation_flip i r _ _).mpr he
      · exact hr.edges s u v (.inr (.inr (.inr (.inr (.inr hm)))))
    · split at htr
      · rename_i h; rcases List.mem_cons.mp htr with hnew | hm
        · have hsr : s = r := by
            have := congrArg converse (congrArg Prod.fst hnew); simpa [converse_converse] using this
          have huv : u = x := congrArg Prod.snd hnew
          rw [hsr, huv, h.2.2.2]; exact he
        · exact hr.edges s u v (.inr (.inr (.inr (.inr (.inr hm)))))
      · exact hr.edges s u v (.inr (.inr (.inr (.inr (.inr htr)))))

theorem addEdge_within {b : BlockedForest} {rank : Rank} {p : Problem}
    (hw : b.Within rank p) {r : OrientedRole} (hr : r.1 ∈ sroiqRoleNames p) (x y : b.Node) :
    (b.addEdge r x y).Within rank p := by
  refine ⟨hw.labels, hw.guards, ⟨?_, ?_, ?_⟩⟩
  · intro z
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
    · dsimp [addEdge] at hs; split at hs
      · exact (List.mem_cons.mp hs).elim (fun h => h ▸ hr) (fun h => (hw.roles.1 z).1 h)
      · exact (hw.roles.1 z).1 hs
    · dsimp [addEdge] at hs; split at hs
      · exact (List.mem_cons.mp hs).elim (fun h => h ▸ hr) (fun h => (hw.roles.1 z).2.1 h)
      · exact (hw.roles.1 z).2.1 hs
    · dsimp [addEdge] at hs; split at hs
      · exact (List.mem_cons.mp hs).elim (fun h => h ▸ hr) (fun h => (hw.roles.1 z).2.2 h)
      · exact (hw.roles.1 z).2.2 hs
  · intro e he; dsimp [addEdge] at he; split at he
    · rcases List.mem_cons.mp he with rfl | hm
      · cases r.2 <;> exact hr
      · exact hw.roles.2.1 e hm
    · exact hw.roles.2.1 e he
  · intro z e he; dsimp [addEdge] at he; split at he
    · rcases List.mem_cons.mp he with rfl | hm
      · exact hr
      · exact hw.roles.2.2 z e hm
    · split at he
      · rcases List.mem_cons.mp he with rfl | hm
        · rcases r with ⟨rn, _ | _⟩ <;> exact hr
        · exact hw.roles.2.2 z e hm
      · exact hw.roles.2.2 z e he

theorem addEdge_geom {b : BlockedForest} {rank : Rank} {p : Problem}
    (hg : b.ForestGeom rank p) {r : OrientedRole} {x y : b.Node}
    (hxy : b.isRoot x = false → b.isRoot y = true → b.parent x ≠ y →
      b.depth x + b.nomLevel y ≤ sroiqMaxDepth rank p)
    (hyx : b.isRoot x = true → b.isRoot y = false → b.parent y ≠ x →
      b.depth y + b.nomLevel x ≤ sroiqMaxDepth rank p) :
    (b.addEdge r x y).ForestGeom rank p := by
  refine ⟨hg.nomLevel0, hg.boundNomZero, hg.boundAnonZero,
    fun z => (addEdge_depth b r x y z).symm ▸ hg.depthBound z,
    hg.nomLevelBound, fun z e he => ?_⟩
  rw [addEdge_depth b r x y z]
  dsimp [addEdge] at he
  split at he
  · rename_i h
    rcases List.mem_cons.mp he with rfl | hm
    · rw [h.2.2.2]; exact hxy h.1 h.2.1 h.2.2.1
    · exact hg.toRootBound z e hm
  · split at he
    · rename_i h
      rcases List.mem_cons.mp he with rfl | hm
      · rw [h.2.2.2]; exact hyx h.1 h.2.1 h.2.2.1
      · exact hg.toRootBound z e hm
    · exact hg.toRootBound z e he

theorem addEdge_aboxSeeded {b : BlockedForest} {p : Problem}
    (ha : b.ABoxSeeded p) (r : OrientedRole) (x y : b.Node) :
    (b.addEdge r x y).ABoxSeeded p :=
  ⟨ha.root, ha.classAssertions,
    fun rab hm r₁ r₂ h1 h2 => addEdge_retains (ha.objAssertions rab hm r₁ r₂ h1 h2),
    ha.negObjAssertions, ha.sameInds, ha.diffInds, ha.dataAssertions, ha.negDataAssertions⟩

theorem addEdge_protected {b : BlockedForest} {r : OrientedRole} {x y : b.Node}
    {z : b.Node} {s : OrientedRole} {c : Concept} {n : Nat}
    (hp : b.ProtectedWitnesses z s c n) : (b.addEdge r x y).ProtectedWitnesses z s c n := by
  obtain ⟨ys, hlen, hnd, hdist, hspec⟩ := hp
  exact ⟨ys, hlen, hnd, hdist, fun w hw =>
    ⟨(hspec w hw).1, addEdge_retains (hspec w hw).2.1, (hspec w hw).2.2⟩⟩


end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
