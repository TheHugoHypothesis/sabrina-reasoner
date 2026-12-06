import Sabrina.Calculi.Tableau.SROIQD.Termination.ForestUnraveling
import Std.Data.HashMap.Lemmas

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedForest

theorem orientation_flip (i : Interpretation datatypeMap) (r : OrientedRole)
    (x y : i.Object) : holdsOriented i (converse r) y x ↔ holdsOriented i r x y := by
  rcases r with ⟨r, _ | _⟩ <;> rfl

theorem ite_none_some_eq_some {α : Type} {P : Prop} {inst : Decidable P} {a b : α}
    (h : (@ite _ P inst none (some a)) = some b) : ¬ P ∧ a = b := by
  cases inst with
  | isTrue hp => cases h
  | isFalse hnp => cases h; exact ⟨hnp, rfl⟩

/-! ### Shared search invariants and witness predicates -/

/-- Geometric invariants maintained across all reachable `SROIQ` search states:
1. root `0` always has nominal level `0`,
2. all roots bound to input individuals have nominal level `0`,
3. every node has depth `≤ sroiqMaxDepth rank p + 1`,
4. every root has `nomLevel ≤ sroiqMaxDepth rank p`,
5. every non-child `toRoot` edge from blockable `x` to root `r` satisfies
   `depth x + nomLevel r ≤ sroiqMaxDepth rank p`. -/
structure ForestGeom (rank : Rank) (p : Problem) (b : BlockedForest) : Prop where
  nomLevel0 : b.nomLevel 0 = 0
  boundNomZero : ∀ a r, (a, r) ∈ b.noms → b.nomLevel r = 0
  boundAnonZero : ∀ k r, (k, r) ∈ b.anons → b.nomLevel r = 0
  depthBound : ∀ x : b.Node, b.depth x ≤ sroiqMaxDepth rank p + 1
  nomLevelBound : ∀ r : b.Node, b.isRoot r = true → b.nomLevel r ≤ sroiqMaxDepth rank p
  toRootBound : ∀ x : b.Node, ∀ e ∈ b.toRoot x, b.depth x + b.nomLevel e.2 ≤ sroiqMaxDepth rank p

/-- ABox constraints carried across all reachable search states. -/
structure ABoxSeeded (p : Problem) (b : BlockedForest) : Prop where
  root : p.root ∈ b.labels 0
  classAssertions : ∀ ac ∈ p.classAssertions, ∀ r, b.BoundTo ac.1 r → ac.2 ∈ b.labels r
  objAssertions : ∀ rab ∈ p.objAssertions, ∀ r₁ r₂,
    b.BoundTo rab.2.1 r₁ → b.BoundTo rab.2.2 r₂ → b.Edge (rab.1, false) r₁ r₂
  negObjAssertions : ∀ rab ∈ p.negObjAssertions, ∀ r₁,
    b.BoundTo rab.2.1 r₁ → .all (rab.1, false) (.nom rab.2.2 false) ∈ b.labels r₁
  sameInds : ∀ ab ∈ p.sameInds, ∀ r₁,
    b.BoundTo ab.1 r₁ → .nom ab.2 true ∈ b.labels r₁
  diffInds : ∀ ab ∈ p.diffInds, ∀ r₁,
    b.BoundTo ab.1 r₁ → .nom ab.2 false ∈ b.labels r₁
  dataAssertions : ∀ dal ∈ p.dataAssertions, ∀ r,
    b.BoundTo dal.2.1 r → .dataValue dal.1 dal.2.2 true ∈ b.labels r
  negDataAssertions : ∀ dal ∈ p.negDataAssertions, ∀ r,
    b.BoundTo dal.2.1 r → .dataValue dal.1 dal.2.2 false ∈ b.labels r

/-- Explicit inequality between two template nodes (symmetric). -/
def RecordedDistinct (b : BlockedForest) (x y : b.Node) : Prop :=
  (x, y) ∈ b.unequal ∨ (y, x) ∈ b.unequal

theorem RecordedDistinct.symm {b : BlockedForest} {x y : b.Node}
    (h : b.RecordedDistinct x y) : b.RecordedDistinct y x :=
  h.elim Or.inr Or.inl

instance (b : BlockedForest) (x y : b.Node) : Decidable (b.RecordedDistinct x y) := by
  unfold RecordedDistinct; infer_instance

/-- Witness list for `(x, r, c, n)` where witnesses are pairwise recorded
distinct and, when `x` is a root, every witness is either a root or a direct
child of `x` (guaranteeing unblockedness and survival across subtree prunes). -/
def ProtectedWitnesses (b : BlockedForest) (x : b.Node) (r : OrientedRole)
    (c : Concept) (n : Nat) : Prop :=
  ∃ ys : List b.Node, ys.length = n ∧ ys.Nodup ∧
    ys.Pairwise b.RecordedDistinct ∧
    ∀ y ∈ ys, (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧
      b.Edge r x y ∧ c ∈ b.labels y

/-- Whether a generating concept `some`/`min` already has protected witnesses. -/
def GenProtected (b : BlockedForest) (x : b.Node) : Concept → Prop
  | .some r c => b.ProtectedWitnesses x r c 1
  | .min n r c => b.ProtectedWitnesses x r c n
  | _ => True

/-- Whether an upper-bound concept `.max _ r c` already has an NN-rule entry at `x`. -/
def HasNNBound (b : BlockedForest) (x : b.Node) : Concept → Prop
  | .max _ r c => ∃ ts, (x, r, c, ts) ∈ b.nnBounds
  | _ => True

/-! ### Helper lemmas for alphabets and membership -/

theorem sroiqRoleNames_of_concept {p : Problem} {c : Concept} (hc : c ∈ sroiqClos p) :
    (∀ r d, c = .some r d → r.1 ∈ sroiqRoleNames p) ∧
    (∀ r d, c = .all r d → r.1 ∈ sroiqRoleNames p) ∧
    (∀ n r d, c = .min n r d → r.1 ∈ sroiqRoleNames p) ∧
    (∀ n r d, c = .max n r d → r.1 ∈ sroiqRoleNames p) ∧
    (∀ r s, c = .self r s → r.1 ∈ sroiqRoleNames p) := by
  have mem_rn (r : IRI) (h : r ∈ (sroiqClos p).flatMap sroiqConceptRoles) : r ∈ sroiqRoleNames p := by
    simp only [sroiqRoleNames, List.mem_eraseDups, List.mem_append]
    grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro r d rfl; exact mem_rn r.1 (List.mem_flatMap.mpr ⟨.some r d, hc, by simp [sroiqConceptRoles]⟩)
  · rintro r d rfl; exact mem_rn r.1 (List.mem_flatMap.mpr ⟨.all r d, hc, by simp [sroiqConceptRoles]⟩)
  · rintro n r d rfl; exact mem_rn r.1 (List.mem_flatMap.mpr ⟨.min n r d, hc, by simp [sroiqConceptRoles]⟩)
  · rintro n r d rfl; exact mem_rn r.1 (List.mem_flatMap.mpr ⟨.max n r d, hc, by simp [sroiqConceptRoles]⟩)
  · rintro r s rfl; exact mem_rn r.1 (List.mem_flatMap.mpr ⟨.self r s, hc, by simp [sroiqConceptRoles]⟩)

theorem sroiqRoleNames_of_rule {p : Problem} {q : OrientedRole × OrientedRole}
    (hq : q ∈ p.rules) : q.1.1 ∈ sroiqRoleNames p ∧ q.2.1 ∈ sroiqRoleNames p := by
  have h1 : q.1.1 ∈ p.rules.flatMap (fun (r, s) => [r.1, s.1]) :=
    List.mem_flatMap.mpr ⟨q, hq, by simp⟩
  have h2 : q.2.1 ∈ p.rules.flatMap (fun (r, s) => [r.1, s.1]) :=
    List.mem_flatMap.mpr ⟨q, hq, by simp⟩
  simp only [sroiqRoleNames, List.mem_eraseDups, List.mem_append]
  grind

theorem sroiqRoleNames_of_refl {p : Problem} {r : IRI} (hr : r ∈ p.chars.reflexive) :
    r ∈ sroiqRoleNames p := by
  simp only [sroiqRoleNames, List.mem_eraseDups, List.mem_append]
  grind

theorem sroiqRoleNames_of_objAssertion {p : Problem} {rab : IRI × Individual × Individual}
    (h : rab ∈ p.objAssertions) : rab.1 ∈ sroiqRoleNames p := by
  have hm : rab.1 ∈ p.objAssertions.map Prod.fst := List.mem_map.mpr ⟨rab, h, rfl⟩
  simp only [sroiqRoleNames, List.mem_eraseDups, List.mem_append]
  grind

theorem sroiqRoleNames_of_key {p : Problem} {k : KeyAxiom} (hk : k ∈ p.keys)
    {r : OrientedRole} (hr : r ∈ k.objProps) : r.1 ∈ sroiqRoleNames p := by
  have hm : r.1 ∈ p.keys.flatMap (fun k => k.objProps.map Prod.fst) :=
    List.mem_flatMap.mpr ⟨k, hk, List.mem_map_of_mem hr⟩
  simp only [sroiqRoleNames, List.mem_eraseDups, List.mem_append]
  grind

theorem root_mem_sroiqClos (p : Problem) : p.root ∈ sroiqClos p :=
  sroiqSeed_mem_clos (base_seed_mem_sroiqSeeds (by simp [seeds]))

theorem tbox_mem_sroiqClos {p : Problem} {q : Inclusion} (hq : q ∈ p.tbox) :
    q.sub.dual ∈ sroiqClos p ∧ q.sup ∈ sroiqClos p := by
  have hsub : q.sub ∈ seeds p := by
    have hm : q.sub ∈ p.tbox.flatMap (fun a => [a.sub, a.sup]) :=
      List.mem_flatMap.mpr ⟨q, hq, by simp⟩
    simp [seeds, hm]
  have hsup : q.sup ∈ seeds p := by
    have hm : q.sup ∈ p.tbox.flatMap (fun a => [a.sub, a.sup]) :=
      List.mem_flatMap.mpr ⟨q, hq, by simp⟩
    simp [seeds, hm]
  exact ⟨sroiqSeed_dual_mem_clos (base_seed_mem_sroiqSeeds hsub),
    sroiqSeed_mem_clos (base_seed_mem_sroiqSeeds hsup)⟩

theorem classAssertion_mem_sroiqClos {p : Problem} {ac : Individual × Concept}
    (h : ac ∈ p.classAssertions) : ac.2 ∈ sroiqClos p := by
  have hm : ac.2 ∈ seeds p := by
    have m : ac.2 ∈ p.classAssertions.map Prod.snd := List.mem_map.mpr ⟨ac, h, rfl⟩
    simp [seeds, m]
  exact sroiqSeed_mem_clos (base_seed_mem_sroiqSeeds hm)

theorem negObjAssertion_mem_sroiqClos {p : Problem} {rab : IRI × Individual × Individual}
    (h : rab ∈ p.negObjAssertions) :
    .all (rab.1, false) (.nom rab.2.2 false) ∈ sroiqClos p := by
  apply sroiqSeed_mem_clos
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨rab, h, rfl⟩

theorem allInd_nom_mem_sroiqClos {p : Problem} {ind : Individual} (h : ind ∈ p.allIndividuals) :
    Concept.nom ind true ∈ sroiqClos p ∧ Concept.nom ind false ∈ sroiqClos p := by
  have hm : Concept.nom ind true ∈ seeds p := by
    have m : Concept.nom ind true ∈ p.allIndividuals.map (fun a => Concept.nom a true) :=
      List.mem_map.mpr ⟨ind, h, rfl⟩
    simp [seeds, m]
  exact ⟨sroiqSeed_mem_clos (base_seed_mem_sroiqSeeds hm),
    sroiqSeed_dual_mem_clos (base_seed_mem_sroiqSeeds hm)⟩

theorem key_cls_mem_sroiqClos {p : Problem} {k : KeyAxiom} (hk : k ∈ p.keys) :
    k.cls ∈ sroiqClos p ∧ k.cls.dual ∈ sroiqClos p := by
  have hm : k.cls ∈ seeds p := by
    have m : k.cls ∈ p.keys.map KeyAxiom.cls := List.mem_map.mpr ⟨k, hk, rfl⟩
    simp [seeds, m]
  exact ⟨sroiqSeed_mem_clos (base_seed_mem_sroiqSeeds hm),
    sroiqSeed_dual_mem_clos (base_seed_mem_sroiqSeeds hm)⟩

theorem key_objSplit_mem_sroiqClos {p : Problem} {k : KeyAxiom} (hk : k ∈ p.keys)
    {r : OrientedRole} (hr : r ∈ k.objProps) {a : IRI} (ha : a ∈ p.nominals) :
    .all r (.nom (.named a) false) ∈ sroiqClos p := by
  apply sroiqSeed_mem_clos
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨k, hk, List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨a, ha, rfl⟩⟩⟩

theorem dataAssertion_mem_sroiqClos {p : Problem} {dal : IRI × Individual × Literal}
    (h : dal ∈ p.dataAssertions) : .dataValue dal.1 dal.2.2 true ∈ sroiqClos p := by
  apply sroiqSeed_mem_clos
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨dal, h, rfl⟩

theorem negDataAssertion_mem_sroiqClos {p : Problem} {dal : IRI × Individual × Literal}
    (h : dal ∈ p.negDataAssertions) : .dataValue dal.1 dal.2.2 false ∈ sroiqClos p := by
  apply sroiqSeed_mem_clos
  apply List.mem_append_right
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨dal, h, rfl⟩

theorem edge_role_within {b : BlockedForest} {p : Problem} (hw : b.RolesWithin p)
    {r : OrientedRole} {x y : b.Node} (he : b.Edge r x y) :
    r.1 ∈ sroiqRoleNames p := by
  rcases he with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h
  · exact (hw.1 x).2.2 h
  · rcases r with ⟨r, _ | _⟩
    · exact hw.2.1 _ h
    · exact hw.2.1 _ h
  · rcases r with ⟨r, _ | _⟩
    · exact (hw.1 y).1 h
    · exact (hw.1 y).2.1 h
  · rcases r with ⟨r, _ | _⟩
    · exact (hw.1 x).2.1 h
    · exact (hw.1 x).1 h
  · exact hw.2.2 x _ h
  · exact hw.2.2 y _ h

def sroiqOrientedRoles (p : Problem) : List OrientedRole :=
  (sroiqRoleNames p).flatMap (fun r => [(r, false), (r, true)])

theorem mem_sroiqOrientedRoles {p : Problem} {r : OrientedRole}
    (h : r.1 ∈ sroiqRoleNames p) : r ∈ sroiqOrientedRoles p := by
  rcases r with ⟨r, _ | _⟩ <;> exact List.mem_flatMap.mpr ⟨r, h, by simp⟩

/-! ### Initial forest construction -/

private def initNoms (p : Problem) : List IRI := p.nominals.eraseDups
private def initAnons (p : Problem) : List (String × String) := p.anons.eraseDups

private theorem initNoms_nodup (p : Problem) : (initNoms p).Nodup := nodup_eraseDups_list _
private theorem initAnons_nodup (p : Problem) : (initAnons p).Nodup := nodup_eraseDups_list _

private def initNomPairs (p : Problem) :
    List (IRI × Fin ((initNoms p).length + (initAnons p).length + 1)) :=
  let names := (initNoms p).toArray
  (List.finRange (initNoms p).length).map fun i =>
    (names[i.val]'(by simp [names]), ⟨i.val + 1, by omega⟩)

private def initAnonPairs (p : Problem) :
    List ((String × String) × Fin ((initNoms p).length + (initAnons p).length + 1)) :=
  let names := (initAnons p).toArray
  let offset := (initNoms p).length
  (List.finRange (initAnons p).length).map fun i =>
    (names[i.val]'(by simp [names]), ⟨offset + i.val + 1, by dsimp [offset]; omega⟩)

private def initNodeInd (p : Problem)
    (x : Fin ((initNoms p).length + (initAnons p).length + 1)) : Option Individual :=
  if _h0 : x.val = 0 then none
  else if h1 : x.val - 1 < (initNoms p).length then
    some (.named ((initNoms p).get ⟨x.val - 1, h1⟩))
  else
    have hlt : x.val - 1 - (initNoms p).length < (initAnons p).length := by
      have hx := x.isLt; omega
    let k := (initAnons p).get ⟨x.val - 1 - (initNoms p).length, hlt⟩
    some (.anonymous k.1 k.2)

private theorem mem_initNomPairs_iff {p : Problem} {a : IRI}
    {x : Fin ((initNoms p).length + (initAnons p).length + 1)} :
    (a, x) ∈ initNomPairs p ↔ initNodeInd p x = some (.named a) := by
  constructor
  · intro h
    obtain ⟨i, _, heq⟩ := List.mem_map.mp h
    have ha : (initNoms p).get i = a := congrArg Prod.fst heq
    have hx : (⟨i.val + 1, by omega⟩ : Fin _) = x := congrArg Prod.snd heq
    subst hx; subst ha
    have h0 : ¬ (i.val + 1 = 0) := by omega
    have h1 : i.val + 1 - 1 < (initNoms p).length := by omega
    simp only [initNodeInd, h0, ↓reduceDIte, h1]
    have hi : (⟨i.val + 1 - 1, h1⟩ : Fin (initNoms p).length) = i := Fin.ext (by simp)
    rw [hi]
  · intro h
    unfold initNodeInd at h
    split at h
    · cases h
    · split at h
      · rename_i h0 h1
        have ha : (initNoms p).get ⟨x.val - 1, h1⟩ = a := by
          have := Option.some.inj h; cases this; rfl
        refine List.mem_map.mpr ⟨⟨x.val - 1, h1⟩, List.mem_finRange _, ?_⟩
        apply Prod.ext
        · exact ha
        · apply Fin.ext; dsimp; omega
      · cases h

private theorem mem_initAnonPairs_iff {p : Problem} {k : String × String}
    {x : Fin ((initNoms p).length + (initAnons p).length + 1)} :
    (k, x) ∈ initAnonPairs p ↔ initNodeInd p x = some (.anonymous k.1 k.2) := by
  constructor
  · intro h
    obtain ⟨i, _, heq⟩ := List.mem_map.mp h
    have hk : (initAnons p).get i = k := congrArg Prod.fst heq
    have hx : (⟨(initNoms p).length + i.val + 1, by omega⟩ : Fin _) = x := congrArg Prod.snd heq
    subst hx; subst hk
    have h0 : ¬ ((initNoms p).length + i.val + 1 = 0) := by omega
    have h1 : ¬ ((initNoms p).length + i.val + 1 - 1 < (initNoms p).length) := by omega
    simp only [initNodeInd, h0, ↓reduceDIte, h1]
    have hi : (⟨(initNoms p).length + i.val + 1 - 1 - (initNoms p).length, by omega⟩ :
        Fin (initAnons p).length) = i := Fin.ext (by dsimp; omega)
    rw [hi]
  · intro h
    unfold initNodeInd at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i h0 h1
        have hlt : x.val - 1 - (initNoms p).length < (initAnons p).length := by
          have hx := x.isLt; omega
        have hk : (initAnons p).get ⟨x.val - 1 - (initNoms p).length, hlt⟩ = k := by
          have := Option.some.inj h
          rcases k with ⟨d, l⟩
          cases this; rfl
        refine List.mem_map.mpr ⟨⟨x.val - 1 - (initNoms p).length, hlt⟩, List.mem_finRange _, ?_⟩
        apply Prod.ext
        · exact hk
        · apply Fin.ext; dsimp; omega

private def initLookupInd (p : Problem) :
    Individual → Option (Fin ((initNoms p).length + (initAnons p).length + 1))
  | .named a => (initNomPairs p).lookup a
  | .anonymous d l => (initAnonPairs p).lookup (d, l)

private def initLabelsFor (p : Problem) : Option Individual → List Concept
  | none => [p.root]
  | some ind =>
    (p.classAssertions.filterMap fun (a, c) => if a == ind then some c else none) ++
    (p.negObjAssertions.filterMap fun (r, a, b) =>
      if a == ind then some (.all (r, false) (.nom b false)) else none) ++
    (p.sameInds.filterMap fun (a, b) => if a == ind then some (.nom b true) else none) ++
    (p.diffInds.filterMap fun (a, b) => if a == ind then some (.nom b false) else none) ++
    (p.dataAssertions.filterMap fun (dp, a, l) =>
      if a == ind then some (.dataValue dp l true) else none) ++
    (p.negDataAssertions.filterMap fun (dp, a, l) =>
      if a == ind then some (.dataValue dp l false) else none)

private def initLabels (p : Problem)
    (x : Fin ((initNoms p).length + (initAnons p).length + 1)) : List Concept :=
  initLabelsFor p (initNodeInd p x)

private def initLoopsFor (p : Problem) : Option Individual → List IRI
  | none => []
  | some ind =>
    p.objAssertions.filterMap fun (r, a, b) => if a == ind && b == ind then some r else none

private def initLoops (p : Problem)
    (x : Fin ((initNoms p).length + (initAnons p).length + 1)) : List IRI :=
  initLoopsFor p (initNodeInd p x)

private def initRootEdges (p : Problem) :
    List (IRI × Fin ((initNoms p).length + (initAnons p).length + 1) ×
      Fin ((initNoms p).length + (initAnons p).length + 1)) :=
  p.objAssertions.filterMap fun (r, a, b) =>
    match initLookupInd p a, initLookupInd p b with
    | some x, some y => if x ≠ y then some (r, x, y) else none
    | _, _ => none

private theorem nodup_keys_initNomPairs (p : Problem) :
    ((initNomPairs p).map Prod.fst).Nodup := by
  have heq : (initNomPairs p).map Prod.fst = initNoms p := by
    apply List.ext_getElem
    · simp [initNomPairs]
    · intro i h1 h2
      simp [initNomPairs]
  rw [heq]
  exact initNoms_nodup p

private theorem nodup_keys_initAnonPairs (p : Problem) :
    ((initAnonPairs p).map Prod.fst).Nodup := by
  have heq : (initAnonPairs p).map Prod.fst = initAnons p := by
    apply List.ext_getElem
    · simp [initAnonPairs]
    · intro i h1 h2
      simp [initAnonPairs]
  rw [heq]
  exact initAnons_nodup p

private theorem list_lookup_eq_some_of_nodup {α β : Type} [DecidableEq α]
    {xs : List (α × β)} (hnd : (xs.map Prod.fst).Nodup) {a : α} {b : β}
    (hm : (a, b) ∈ xs) : xs.lookup a = some b := by
  induction xs with
  | nil => cases hm
  | cons hd tl ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hm with rfl | htl
    · simp [List.lookup]
    · have hne : (a == hd.1) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        exact hna (heq ▸ List.mem_map.mpr ⟨(a, b), htl, rfl⟩)
      simp only [List.lookup, hne]
      exact ih hnd' htl

private theorem list_mem_of_lookup_eq_some {α β : Type} [DecidableEq α]
    {xs : List (α × β)} {a : α} {b : β} (h : xs.lookup a = some b) : (a, b) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    simp only [List.lookup] at h
    cases heq : (a == hd.1) with
    | true =>
      simp only [heq] at h
      have h1 : a = hd.1 := beq_iff_eq.mp heq
      have h2 : hd.2 = b := Option.some.inj h
      have hpair : (a, b) = hd := Prod.ext h1 h2.symm
      rw [hpair]
      exact List.mem_cons_self ..
    | false =>
      simp only [heq] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem hashLookup_eq_listLookup {α β : Type} [DecidableEq α] [Hashable α]
    [LawfulHashable α] {entries : List (α × β)} (hnd : (entries.map Prod.fst).Nodup)
    (key : α) : (Std.HashMap.ofList entries)[key]? = entries.lookup key := by
  cases h : entries.lookup key with
  | none =>
    apply Std.HashMap.getElem?_ofList_of_contains_eq_false
    apply Bool.eq_false_iff.mpr
    intro hmem
    obtain ⟨pair, hp, hk⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
    have hne := List.lookup_eq_none_iff.mp h pair hp
    simp [hk] at hne
  | some value =>
    apply Std.HashMap.getElem?_ofList_of_mem (show key == key by simp)
    · simpa [List.Nodup, List.pairwise_map, beq_eq_false_iff_ne] using hnd
    · exact list_mem_of_lookup_eq_some h

private def initRootEdgesIndexed (p : Problem) :
    List (IRI × Fin ((initNoms p).length + (initAnons p).length + 1) ×
      Fin ((initNoms p).length + (initAnons p).length + 1)) :=
  let named := Std.HashMap.ofList (initNomPairs p)
  let anonymous := Std.HashMap.ofList (initAnonPairs p)
  let lookup := fun
    | Individual.named iri => named[iri]?
    | Individual.anonymous doc label => anonymous[(doc, label)]?
  p.objAssertions.filterMap fun (r, a, b) =>
    match lookup a, lookup b with
    | some x, some y => if x ≠ y then some (r, x, y) else none
    | _, _ => none

@[csimp] private theorem initRootEdges_eq_indexed : initRootEdges = initRootEdgesIndexed := by
  funext p
  have lookup_eq (ind : Individual) :
      (match ind with
      | .named iri => (Std.HashMap.ofList (initNomPairs p))[iri]?
      | .anonymous doc label => (Std.HashMap.ofList (initAnonPairs p))[(doc, label)]?) =
      initLookupInd p ind := by
    cases ind with
    | named iri => exact hashLookup_eq_listLookup (nodup_keys_initNomPairs p) iri
    | anonymous doc label =>
      exact hashLookup_eq_listLookup (nodup_keys_initAnonPairs p) (doc, label)
  let edges (lookup : Individual → Option (Fin ((initNoms p).length + (initAnons p).length + 1))) :=
    p.objAssertions.filterMap fun (r, a, b) =>
      match lookup a, lookup b with
      | some x, some y => if x ≠ y then some (r, x, y) else none
      | _, _ => none
  exact congrArg edges (funext fun ind => (lookup_eq ind).symm)

/-- Initial nominal-rooted blocked forest for a `SROIQ` problem.
Node `0` carries `p.root`; each distinct named or anonymous individual in `p`
gets a dedicated level-0 root node seeded with its ABox assertions. -/
def initial (p : Problem) : BlockedForest where
  size := (initNoms p).length + (initAnons p).length
  isRoot _ := true
  root0 := rfl
  nomLevel _ := 0
  parent _ := 0
  parent_lt _ h := by cases h
  labels := initLabels p
  guardLabels _ := []
  down _ := []
  up _ := []
  loops := initLoops p
  rootEdges := initRootEdges p
  rootEdges_valid := by
    intro e he
    obtain ⟨⟨r, a, b⟩, _, hm⟩ := List.mem_filterMap.mp he
    cases ha : initLookupInd p a <;> cases hb : initLookupInd p b <;> simp [ha, hb] at hm
    rcases hm with ⟨hne, rfl⟩
    exact ⟨rfl, rfl, hne⟩
  toRoot _ := []
  toRoot_valid _ _ h := (List.not_mem_nil h).elim
  noms := initNomPairs p
  noms_valid _ _ := rfl
  anons := initAnonPairs p
  anons_valid _ _ := rfl
  unequal := []
  nnBounds := []
  nnBounds_valid _ h := (List.not_mem_nil h).elim
  blockedBy _ := none

private def nodeIndFromArrays (named : Array IRI) (anonymous : Array (String × String))
    (node : Nat) : Option Individual :=
  if node = 0 then none
  else if h : node - 1 < named.size then some (.named named[node - 1])
  else anonymous[node - 1 - named.size]?.map fun (doc, label) => .anonymous doc label

private theorem nodeIndFromArrays_eq (p : Problem) (x : (initial p).Node) :
    nodeIndFromArrays (initNoms p).toArray (initAnons p).toArray x.val = initNodeInd p x := by
  by_cases hz : x.val = 0
  · simp [nodeIndFromArrays, initNodeInd, hz]
  by_cases hn : x.val - 1 < (initNoms p).length
  · simp [nodeIndFromArrays, initNodeInd, hz, hn]
  have ha : x.val - 1 - (initNoms p).length < (initAnons p).length := by
    have hx : x.val < (initNoms p).length + (initAnons p).length + 1 := x.isLt
    omega
  simp [nodeIndFromArrays, initNodeInd, hz, hn, List.getElem?_eq_getElem ha]

private def indexedSeeds (p : Problem) : Vector (List Concept × List IRI) ((initial p).size + 1) :=
  let named := (initNoms p).toArray
  let anonymous := (initAnons p).toArray
  Vector.ofFn fun x =>
    let ind := nodeIndFromArrays named anonymous x.val
    (initLabelsFor p ind, initLoopsFor p ind)

private theorem indexedSeeds_get (p : Problem) (x : (initial p).Node) :
    (indexedSeeds p)[x.val] = ((initial p).labels x, (initial p).loops x) := by
  unfold indexedSeeds
  rw [Vector.getElem_ofFn]
  change (initLabelsFor p _, initLoopsFor p _) =
    (initLabelsFor p (initNodeInd p x), initLoopsFor p (initNodeInd p x))
  rw [nodeIndFromArrays_eq p x]

private def setInitialSeeds (forest : BlockedForest)
    (labels : forest.Node → List Concept) (loops : forest.Node → List IRI) : BlockedForest :=
  { forest with labels, loops }

private theorem setInitialSeeds_self (forest : BlockedForest) :
    setInitialSeeds forest forest.labels forest.loops = forest := by
  cases forest
  rfl

private def initialIndexed (p : Problem) : BlockedForest :=
  let seeds := indexedSeeds p
  setInitialSeeds (initial p) (fun x => seeds[x.val].1) (fun x => seeds[x.val].2)

-- Keep the logical initializer available to the existing forest theorems.
-- The compiled solver builds and reuses the assertion seeds once per forest.
@[csimp] private theorem initial_eq_indexed : initial = initialIndexed := by
  funext p
  have labels : (fun x : (initial p).Node => (indexedSeeds p)[x.val].1) =
      (initial p).labels :=
    funext fun x => congrArg Prod.fst (indexedSeeds_get p x)
  have loops : (fun x : (initial p).Node => (indexedSeeds p)[x.val].2) =
      (initial p).loops :=
    funext fun x => congrArg Prod.snd (indexedSeeds_get p x)
  unfold initialIndexed
  dsimp only
  rw [labels, loops]
  exact (setInitialSeeds_self (initial p)).symm

theorem initial_boundTo_iff {p : Problem} {ind : Individual} {x : (initial p).Node} :
    (initial p).BoundTo ind x ↔ initNodeInd p x = some ind := by
  cases ind with
  | named a =>
    dsimp only [BoundTo, initial]
    exact mem_initNomPairs_iff
  | anonymous d l =>
    dsimp only [BoundTo, initial]
    exact mem_initAnonPairs_iff

private theorem initLookupInd_eq_some_iff {p : Problem} {ind : Individual}
    {x : Fin ((initNoms p).length + (initAnons p).length + 1)} :
    initLookupInd p ind = some x ↔ (initial p).BoundTo ind x := by
  cases ind with
  | named a =>
    change (initNomPairs p).lookup a = some x ↔ (a, x) ∈ initNomPairs p
    exact ⟨list_mem_of_lookup_eq_some, list_lookup_eq_some_of_nodup (nodup_keys_initNomPairs p)⟩
  | anonymous d l =>
    change (initAnonPairs p).lookup (d, l) = some x ↔ ((d, l), x) ∈ initAnonPairs p
    exact ⟨list_mem_of_lookup_eq_some, list_lookup_eq_some_of_nodup (nodup_keys_initAnonPairs p)⟩

theorem initial_bindings (p : Problem) : (initial p).BindingsValid p := by
  constructor
  · intro a ha
    have hm : a ∈ initNoms p := List.mem_eraseDups.mpr ha
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
    have hlt : i + 1 < (initNoms p).length + (initAnons p).length + 1 := by omega
    refine ⟨⟨i + 1, hlt⟩, ?_⟩
    change (a, ⟨i + 1, hlt⟩) ∈ initNomPairs p
    exact List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, Prod.ext (by simp [heq]) rfl⟩
  · intro k hk
    have hm : k ∈ initAnons p := List.mem_eraseDups.mpr hk
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
    have hlt : (initNoms p).length + i + 1 < (initNoms p).length + (initAnons p).length + 1 := by omega
    refine ⟨⟨(initNoms p).length + i + 1, hlt⟩, ?_⟩
    change (k, ⟨(initNoms p).length + i + 1, hlt⟩) ∈ initAnonPairs p
    exact List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, Prod.ext (by simp [heq]) rfl⟩
  · intro a r₁ r₂ h1 h2
    dsimp only [initial] at h1 h2
    have l1 := list_lookup_eq_some_of_nodup (nodup_keys_initNomPairs p) h1
    have l2 := list_lookup_eq_some_of_nodup (nodup_keys_initNomPairs p) h2
    exact Option.some.inj (l1.symm.trans l2)
  · intro k r₁ r₂ h1 h2
    dsimp only [initial] at h1 h2
    have l1 := list_lookup_eq_some_of_nodup (nodup_keys_initAnonPairs p) h1
    have l2 := list_lookup_eq_some_of_nodup (nodup_keys_initAnonPairs p) h2
    exact Option.some.inj (l1.symm.trans l2)

theorem initial_within (rank : Rank) (p : Problem) : (initial p).Within rank p := by
  refine ⟨?_, fun _ _ h => (List.not_mem_nil h).elim, ?_⟩
  · intro x c hc
    change c ∈ initLabels p x at hc
    unfold initLabels initLabelsFor at hc
    cases h : initNodeInd p x with
    | none =>
      simp only [h, List.mem_singleton] at hc
      subst hc; exact root_mem_sroiqClos p
    | some ind =>
      simp only [h, List.mem_append, List.mem_filterMap] at hc
      rcases hc with ((((⟨⟨a, d⟩, hm, hd⟩ | ⟨⟨r, a, b⟩, hm, hd⟩) | ⟨⟨a, b⟩, hm, hd⟩) |
          ⟨⟨a, b⟩, hm, hd⟩) | ⟨⟨dp, a, l⟩, hm, hd⟩) | ⟨⟨dp, a, l⟩, hm, hd⟩
      · split at hd
        · cases hd; exact classAssertion_mem_sroiqClos hm
        · cases hd
      · split at hd
        · cases hd; exact negObjAssertion_mem_sroiqClos hm
        · cases hd
      · split at hd
        · cases hd
          have hb : b ∈ p.allIndividuals := by
            have m : b ∈ p.sameInds.flatMap (fun (x, y) => [x, y]) :=
              List.mem_flatMap.mpr ⟨(a, b), hm, by simp⟩
            simp [Problem.allIndividuals, m]
          exact (allInd_nom_mem_sroiqClos hb).1
        · cases hd
      · split at hd
        · cases hd
          have hb : b ∈ p.allIndividuals := by
            have m : b ∈ p.diffInds.flatMap (fun (x, y) => [x, y]) :=
              List.mem_flatMap.mpr ⟨(a, b), hm, by simp⟩
            simp [Problem.allIndividuals, m]
          exact (allInd_nom_mem_sroiqClos hb).2
        · cases hd
      · split at hd
        · cases hd; exact dataAssertion_mem_sroiqClos hm
        · cases hd
      · split at hd
        · cases hd; exact negDataAssertion_mem_sroiqClos hm
        · cases hd
  · refine ⟨fun x => ⟨fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim, ?_⟩, ?_, fun _ _ h => (List.not_mem_nil h).elim⟩
    · intro r hr
      change r ∈ initLoops p x at hr
      unfold initLoops initLoopsFor at hr
      cases h : initNodeInd p x with
      | none => simp [h] at hr
      | some ind =>
        simp only [h, List.mem_filterMap] at hr
        obtain ⟨⟨r', a, b⟩, hm, hres⟩ := hr
        split at hres
        · cases hres; exact sroiqRoleNames_of_objAssertion hm
        · cases hres
    · intro e he
      dsimp only [initial] at he
      obtain ⟨⟨r, a, b⟩, hm, hres⟩ := List.mem_filterMap.mp he
      cases ha : initLookupInd p a <;> cases hb : initLookupInd p b <;> simp [ha, hb] at hres
      · rename_i u v
        by_cases hne : u = v
        · simp [hne] at hres
        · simp [hne] at hres; cases hres; exact sroiqRoleNames_of_objAssertion hm

theorem initial_geom (rank : Rank) (p : Problem) : (initial p).ForestGeom rank p :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun x => by rw [depth_root rfl]; exact Nat.zero_le _,
    fun _ _ => Nat.zero_le _,
    fun _ _ h => (List.not_mem_nil h).elim⟩

theorem initial_aboxSeeded (p : Problem) : (initial p).ABoxSeeded p := by
  constructor
  · change p.root ∈ initLabels p 0
    simp [initLabels, initLabelsFor, initNodeInd]
  · intro ⟨a, c⟩ hm r hr
    have hi := initial_boundTo_iff.mp hr
    change c ∈ initLabels p r
    simp only [initLabels, initLabelsFor, hi, List.mem_append, List.mem_filterMap]
    exact .inl (.inl (.inl (.inl (.inl ⟨(a, c), hm, by simp⟩))))
  · intro ⟨r, a, b⟩ hm r₁ r₂ h1 h2
    by_cases heq : r₁ = r₂
    · subst heq
      apply (edge_loop_iff (initial p) (r, false) r₁).mpr
      have hi1 := initial_boundTo_iff.mp h1
      have hi2 := initial_boundTo_iff.mp h2
      have hab : a = b := Option.some.inj (hi1.symm.trans hi2)
      change r ∈ initLoops p r₁
      simp only [initLoops, initLoopsFor, hi1, List.mem_filterMap]
      exact ⟨(r, a, b), hm, by simp [hab]⟩
    · apply (edge_root_iff (b := initial p) rfl rfl heq).mpr
      dsimp only [RootEdge, initial, initRootEdges]
      refine List.mem_filterMap.mpr ⟨(r, a, b), hm, ?_⟩
      dsimp only
      have hl1 : initLookupInd p a = some r₁ := initLookupInd_eq_some_iff.mpr h1
      have hl2 : initLookupInd p b = some r₂ := initLookupInd_eq_some_iff.mpr h2
      rw [hl1, hl2]; dsimp only; exact ite_eq_left heq
  · intro ⟨r, a, b⟩ hm r₁ h1
    have hi := initial_boundTo_iff.mp h1
    change .all (r, false) (.nom b false) ∈ initLabels p r₁
    simp only [initLabels, initLabelsFor, hi, List.mem_append, List.mem_filterMap]
    exact .inl (.inl (.inl (.inl (.inr ⟨(r, a, b), hm, by simp⟩))))
  · intro ⟨a, b⟩ hm r₁ h1
    have hi := initial_boundTo_iff.mp h1
    change .nom b true ∈ initLabels p r₁
    simp only [initLabels, initLabelsFor, hi, List.mem_append, List.mem_filterMap]
    exact .inl (.inl (.inl (.inr ⟨(a, b), hm, by simp⟩)))
  · intro ⟨a, b⟩ hm r₁ h1
    have hi := initial_boundTo_iff.mp h1
    change .nom b false ∈ initLabels p r₁
    simp only [initLabels, initLabelsFor, hi, List.mem_append, List.mem_filterMap]
    exact .inl (.inl (.inr ⟨(a, b), hm, by simp⟩))
  · intro ⟨dp, a, l⟩ hm r₁ h1
    have hi := initial_boundTo_iff.mp h1
    change .dataValue dp l true ∈ initLabels p r₁
    simp only [initLabels, initLabelsFor, hi, List.mem_append, List.mem_filterMap]
    exact .inl (.inr ⟨(dp, a, l), hm, by simp⟩)
  · intro ⟨dp, a, l⟩ hm r₁ h1
    have hi := initial_boundTo_iff.mp h1
    change .dataValue dp l false ∈ initLabels p r₁
    simp only [initLabels, initLabelsFor, hi, List.mem_append, List.mem_filterMap]
    exact .inr ⟨(dp, a, l), hm, by simp⟩

theorem initial_sat_iff (p : Problem) : (initial p).Sat p ↔ p.Sat := by
  constructor
  · rintro ⟨i, hm, env, hr⟩
    exact ⟨i, hm, env 0, hr.labels 0 p.root (initial_aboxSeeded p).root⟩
  · rintro ⟨i, hm, w, hw⟩
    let env : (initial p).Node → i.Object := fun x =>
      match initNodeInd p x with
      | none => w
      | some ind => i.individuals ind
    refine ⟨i, hm, env, ?_⟩
    constructor
    case labels =>
      intro x c hc
      change c ∈ initLabels p x at hc
      unfold initLabels initLabelsFor at hc
      cases h : initNodeInd p x with
      | none =>
        simp only [h, List.mem_singleton] at hc
        subst hc; simpa [env, h] using hw
      | some ind =>
        simp only [h, List.mem_append, List.mem_filterMap] at hc
        rcases hc with ((((⟨⟨a, d⟩, hmem, hd⟩ | ⟨⟨r, a, b⟩, hmem, hd⟩) | ⟨⟨a, b⟩, hmem, hd⟩) |
            ⟨⟨a, b⟩, hmem, hd⟩) | ⟨⟨dp, a, l⟩, hmem, hd⟩) | ⟨⟨dp, a, l⟩, hmem, hd⟩
        · split at hd
          · cases hd; rename_i heq
            have ha : a = ind := beq_iff_eq.mp heq
            simpa [env, h, ha] using hm.classAssertions (a, d) hmem
          · cases hd
        · split at hd
          · cases hd; rename_i heq
            have ha : a = ind := beq_iff_eq.mp heq
            intro z hz hzb
            have hneg := hm.negObjAssertions (r, a, b) hmem
            simp only [env, h] at hz
            rw [← ha] at hz
            exact hneg (hzb ▸ hz)
          · cases hd
        · split at hd
          · cases hd; rename_i heq
            have ha : a = ind := beq_iff_eq.mp heq
            have hs := hm.sameInds (a, b) hmem
            simp only [holds, env, h, ← ha]; exact hs
          · cases hd
        · split at hd
          · cases hd; rename_i heq
            have ha : a = ind := beq_iff_eq.mp heq
            have hd' := hm.diffInds (a, b) hmem
            simp only [holds, env, h, ← ha]; exact hd'
          · cases hd
        · split at hd
          · cases hd; rename_i heq
            have ha : a = ind := beq_iff_eq.mp heq
            have hda := hm.dataAssertions (dp, a, l) hmem
            simp only [holds, env, h, ← ha]; exact hda
          · cases hd
        · split at hd
          · cases hd; rename_i heq
            have ha : a = ind := beq_iff_eq.mp heq
            have hnda := hm.negDataAssertions (dp, a, l) hmem
            simp only [holds, env, h, ← ha]; exact hnda
          · cases hd
    case edges =>
      intro r x y he
      rcases he with ⟨rfl, hl⟩ | ⟨_, _, hre⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | htr | htr
      · dsimp only [initial] at hl
        unfold initLoops initLoopsFor at hl
        cases h : initNodeInd p x with
        | none => simp [h] at hl
        | some ind =>
          simp only [h, List.mem_filterMap] at hl
          obtain ⟨⟨rn, a, b⟩, hmem, hres⟩ := hl
          split at hres
          · rename_i heq
            have hrn : rn = r.1 := Option.some.inj hres
            simp only [Bool.and_eq_true, beq_iff_eq] at heq
            have ho := hm.objAssertions (rn, a, b) hmem
            have hab : a = b := heq.1.trans heq.2.symm
            subst hab
            rcases r with ⟨r0, _ | _⟩
            · dsimp at hrn; subst hrn; simpa [holdsOriented, env, h, ← heq.1] using ho
            · dsimp at hrn; subst hrn; simpa [holdsOriented, env, h, ← heq.1] using ho
          · cases hres
      · have getRoot (s : IRI) (u v : (initial p).Node) (h : (s, u, v) ∈ initRootEdges p) :
            holdsOriented i (s, false) (env u) (env v) := by
          obtain ⟨⟨rn, a, b⟩, hmem, hres⟩ := List.mem_filterMap.mp h
          cases ha : initLookupInd p a <;> cases hb : initLookupInd p b <;> simp [ha, hb] at hres
          rename_i u' v'
          by_cases hne : u' = v'
          · simp [hne] at hres
          · simp [hne] at hres
            obtain ⟨rfl, rfl, rfl⟩ := hres
            have hu := initial_boundTo_iff.mp (initLookupInd_eq_some_iff.mp ha)
            have hv := initial_boundTo_iff.mp (initLookupInd_eq_some_iff.mp hb)
            simpa [env, hu, hv, holdsOriented] using hm.objAssertions (s, a, b) hmem
        rcases r with ⟨s, _ | _⟩
        · exact getRoot s x y hre
        · exact (orientation_flip i (s, false) (env y) (env x)).mp (getRoot s y x hre)
      · cases hc.1
      · cases hc.1
      · cases htr
      · cases htr
    case guards => intro _ _ h; cases h
    case unequal => intro _ _ h; cases h
    case noms =>
      intro a x h
      dsimp only [initial] at h
      have hi := mem_initNomPairs_iff.mp h
      simp [env, hi]
    case anons =>
      intro k x h
      dsimp only [initial] at h
      have hi := mem_initAnonPairs_iff.mp h
      simp [env, hi]
    case nnBounds => intro _ h; cases h
    case keyDisjoint => intro _ h; cases h


end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
