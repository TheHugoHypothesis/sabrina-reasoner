import Sabrina.Calculi.Tableau.SROIQD.Termination.ForestUnraveling
import Std.Data.HashMap.Lemmas
import Proofs.Calculi.Tableau.SROIQD.Model

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedForest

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

def sroiqOrientedRoles (p : Problem) : List OrientedRole :=
  (sroiqRoleNames p).flatMap (fun r => [(r, false), (r, true)])

/-! ### Initial forest construction -/

def initNoms (p : Problem) : List IRI := p.nominals.eraseDups

def initAnons (p : Problem) : List (String × String) := p.anons.eraseDups

private theorem initNoms_nodup (p : Problem) : (initNoms p).Nodup := nodup_eraseDups_list _

private theorem initAnons_nodup (p : Problem) : (initAnons p).Nodup := nodup_eraseDups_list _

def initNomPairs (p : Problem) :
    List (IRI × Fin ((initNoms p).length + (initAnons p).length + 1)) :=
  let names := (initNoms p).toArray
  (List.finRange (initNoms p).length).map fun i =>
    (names[i.val]'(by simp [names]), ⟨i.val + 1, by omega⟩)

def initAnonPairs (p : Problem) :
    List ((String × String) × Fin ((initNoms p).length + (initAnons p).length + 1)) :=
  let names := (initAnons p).toArray
  let offset := (initNoms p).length
  (List.finRange (initAnons p).length).map fun i =>
    (names[i.val]'(by simp [names]), ⟨offset + i.val + 1, by dsimp [offset]; omega⟩)

def initNodeInd (p : Problem)
    (x : Fin ((initNoms p).length + (initAnons p).length + 1)) : Option Individual :=
  if _h0 : x.val = 0 then none
  else if h1 : x.val - 1 < (initNoms p).length then
    some (.named ((initNoms p).get ⟨x.val - 1, h1⟩))
  else
    have hlt : x.val - 1 - (initNoms p).length < (initAnons p).length := by
      have hx := x.isLt; omega
    let k := (initAnons p).get ⟨x.val - 1 - (initNoms p).length, hlt⟩
    some (.anonymous k.1 k.2)

def initLookupInd (p : Problem) :
    Individual → Option (Fin ((initNoms p).length + (initAnons p).length + 1))
  | .named a => (initNomPairs p).lookup a
  | .anonymous d l => (initAnonPairs p).lookup (d, l)

def initLabelsFor (p : Problem) : Option Individual → List Concept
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

def initLabels (p : Problem)
    (x : Fin ((initNoms p).length + (initAnons p).length + 1)) : List Concept :=
  initLabelsFor p (initNodeInd p x)

def initLoopsFor (p : Problem) : Option Individual → List IRI
  | none => []
  | some ind =>
    p.objAssertions.filterMap fun (r, a, b) => if a == ind && b == ind then some r else none

def initLoops (p : Problem)
    (x : Fin ((initNoms p).length + (initAnons p).length + 1)) : List IRI :=
  initLoopsFor p (initNodeInd p x)

def initRootEdges (p : Problem) :
    List (IRI × Fin ((initNoms p).length + (initAnons p).length + 1) ×
      Fin ((initNoms p).length + (initAnons p).length + 1)) :=
  p.objAssertions.filterMap fun (r, a, b) =>
    match initLookupInd p a, initLookupInd p b with
    | some x, some y => if x ≠ y then some (r, x, y) else none
    | _, _ => none

theorem nodup_keys_initNomPairs (p : Problem) :
    ((initNomPairs p).map Prod.fst).Nodup := by
  have heq : (initNomPairs p).map Prod.fst = initNoms p := by
    apply List.ext_getElem
    · simp [initNomPairs]
    · intro i h1 h2
      simp [initNomPairs]
  rw [heq]
  exact initNoms_nodup p

theorem nodup_keys_initAnonPairs (p : Problem) :
    ((initAnonPairs p).map Prod.fst).Nodup := by
  have heq : (initAnonPairs p).map Prod.fst = initAnons p := by
    apply List.ext_getElem
    · simp [initAnonPairs]
    · intro i h1 h2
      simp [initAnonPairs]
  rw [heq]
  exact initAnons_nodup p

theorem list_mem_of_lookup_eq_some {α β : Type} [DecidableEq α]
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

end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
