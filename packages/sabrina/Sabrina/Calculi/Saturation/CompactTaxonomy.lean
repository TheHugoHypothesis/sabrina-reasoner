import Sabrina.Semantics.OWL2.RealHierarchy

/-! # Parallel ranges and the compact taxonomy

`allRangePar` and `mapRangePar` with their specifications, and `taxonomyOf`: the counted arrays of a
`CompactELHierarchy` (unsatisfiable classes, superclass rows, direct parents, equivalence groups)
from a decided subsumption relation. `taxonomyOf_spec` proves every array exact and duplicate-free,
so the counts `--summary-only` prints are the counts of the relation. -/

namespace Sabrina.OWL2.ParallelEL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification

/-! ### 1. Verified Parallel Range Primitives (`Task.spawn`) -/

/-- Check `f i = true` for all `i ∈ [lo, hi)` sequentially. -/
@[inline] def allRangeSeq (f : Nat → Bool) (lo hi : Nat) : Bool :=
  let rec @[specialize] go (i fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | k + 1 => if f i then go (i + 1) k else false
  go lo (hi - lo)

/-- Multi-threaded range predicate check using `Task.spawn` across `numWorkers` shards.
    Because `(Task.spawn g).get = g ()` is definitional in the Lean 4 kernel,
    `allRangePar_iff` requires zero extra axioms. -/
@[inline] def allRangePar (n : Nat) (f : Nat → Bool) (numWorkers : Nat := 8) : Bool :=
  if n < 256 || numWorkers ≤ 1 then
    allRangeSeq f 0 n
  else
    let chunk := (n + numWorkers - 1) / numWorkers
    let tasks := (List.range numWorkers).map fun w =>
      let lo := min (w * chunk) n
      let hi := min ((w + 1) * chunk) n
      Task.spawn fun () => allRangeSeq f lo hi
    tasks.all fun t => t.get

/-- `f lo, …, f (hi - 1)`. -/
@[inline] def mapRangeSeq {α : Type} (f : Nat → α) (lo hi : Nat) : Array α :=
  let rec @[specialize] go (i fuel : Nat) (out : Array α) : Array α :=
    match fuel with
    | 0 => out
    | k + 1 => go (i + 1) k (out.push (f i))
  go lo (hi - lo) (Array.mkEmpty (hi - lo))

/-- Parallel `Array.ofFn`-equivalent using `Task.spawn`. -/
@[inline] def mapRangePar {α : Type} (n : Nat) (f : Nat → α) (numWorkers : Nat := 8) : Array α :=
  if n < 256 || numWorkers ≤ 1 then
    mapRangeSeq f 0 n
  else
    let chunk := (n + numWorkers - 1) / numWorkers
    let tasks := (List.range numWorkers).map fun w =>
      let lo := min (w * chunk) n
      let hi := min ((w + 1) * chunk) n
      Task.spawn fun () => mapRangeSeq f lo hi
    tasks.foldl (fun out t => out ++ t.get) (Array.mkEmpty n)

/-! ### 2. The compact taxonomy -/

/-- Compact $\mathcal{EL}^{++}$ taxonomy representation.
    Uses dense integer indices into `classes` with sparse superclass lists and
    direct-parent DAG, avoiding $O(N^2)$ memory blowup at 100k–350k classes. -/
structure CompactELHierarchy where
  consistent    : Bool
  classes       : Array IRI
  classIds      : Array Nat          -- interned ID for each `classes[i]`
  unsatisfiable : Array Nat          -- indices into `classes`
  /-- For each index `i < classes.size` with `i ∉ unsatisfiable`, all entailed
      superclass indices `j < classes.size`. -/
  superClasses  : Array (Array Nat)
  /-- Equivalence classes of satisfiable named classes (indices into `classes`). -/
  equivalences  : Array (Array Nat)
  /-- Transitive-reduction direct strict superclasses (indices into `classes`, empty means `owl:Thing`). -/
  directParents : Array (Array Nat)

/-- The hierarchy of an inconsistent ontology: every class is unsatisfiable. -/
def CompactELHierarchy.inconsistent (classes : Array IRI) (classIds : Array Nat) :
    CompactELHierarchy :=
  { consistent := false, classes, classIds
    unsatisfiable := Array.range classes.size
    superClasses := #[], equivalences := #[], directParents := #[] }

/-- Entailed (sub, super) pairs with a satisfiable subclass. -/
def CompactELHierarchy.subsumptionCount (h : CompactELHierarchy) : Nat :=
  h.superClasses.foldl (fun acc row => acc + row.size) 0

/-- Direct-parent edges of the satisfiable classes; one without a named parent has `owl:Thing`. -/
def CompactELHierarchy.directParentEdges (h : CompactELHierarchy) : Nat :=
  h.directParents.foldl (fun acc row => acc + if row.isEmpty then 1 else row.size) 0 -
    h.unsatisfiable.size

/-- `p` is a strict superclass of `i` with no class strictly between them. -/
def DirectSup (n : Nat) (E : Nat → Nat → Prop) (i p : Nat) : Prop :=
  p < n ∧ E i p ∧ ¬ E p i ∧ ¬ ∃ m, m < n ∧ E i m ∧ ¬ E m i ∧ E m p ∧ ¬ E p m

/-- The arrays of `h` are exact and duplicate-free for the relation `E` on `0, …, n - 1` with
    unsatisfiable elements `U`. -/
structure TaxonomySpec (n : Nat) (U : Nat → Prop) (E : Nat → Nat → Prop)
    (h : CompactELHierarchy) : Prop where
  unsat : ∀ i, i ∈ h.unsatisfiable.toList ↔ i < n ∧ U i
  unsatNodup : h.unsatisfiable.toList.Nodup
  supSize : h.superClasses.size = n
  sup : ∀ i, i < n → ∀ j, j ∈ (h.superClasses.getD i #[]).toList ↔ ¬ U i ∧ j < n ∧ E i j
  supNodup : ∀ i, (h.superClasses.getD i #[]).toList.Nodup
  parentSize : h.directParents.size = n
  parent : ∀ i, i < n → ∀ p, p ∈ (h.directParents.getD i #[]).toList ↔ ¬ U i ∧ DirectSup n E i p
  parentNodup : ∀ i, (h.directParents.getD i #[]).toList.Nodup
  /-- Each group is the equivalence class of a satisfiable class. -/
  group : ∀ g ∈ h.equivalences.toList, ∃ i, i < n ∧ ¬ U i ∧
    ∀ j, j ∈ g.toList ↔ j < n ∧ E i j ∧ E j i
  groupNodup : ∀ g ∈ h.equivalences.toList, g.toList.Nodup
  /-- Every satisfiable class is in a group. -/
  covered : ∀ i, i < n → ¬ U i → ∃ g ∈ h.equivalences.toList, i ∈ g.toList
  /-- No class is in two groups. -/
  disjoint : h.equivalences.toList.Pairwise fun g g' => ∀ j, j ∈ g.toList → j ∉ g'.toList

/-- Superclasses `b` of some `mid ∈ strict` that lie strictly above it.

    This runs in every worker, and each use of a shared object updates its reference count, for
    which the workers wait on each other. So a marked `b` is not tested again (`sub` reads shared
    rows), and `@[specialize]` keeps `sub` from being one closure that all workers call. -/
@[specialize] def dominatedSet (rows : Array (Array Nat)) (sub : Nat → Nat → Bool)
    (strict : Array Nat) : Std.HashSet Nat :=
  strict.foldl (fun dom mid =>
    (rows.getD mid #[]).foldl (fun dom b =>
      if dom.contains b || sub b mid then dom else dom.insert b) dom) {}

/-- Direct parents of one satisfiable class: quadratic for up to 64 strict superclasses, else by
    marking everything strictly above one of them (some classes have over 100k superclasses). -/
@[inline] def directRow (rows : Array (Array Nat)) (sub : Nat → Nat → Bool) (i : Nat) : Array Nat :=
  let strict := (rows.getD i #[]).filter fun p => !sub p i
  if strict.size ≤ 64 then
    strict.filter fun p => !strict.any fun mid => sub mid p && !sub p mid
  else
    let dom := dominatedSet rows sub strict
    strict.filter fun p => !dom.contains p

/-- The equivalence group of `i`, given only when `i` is its least element. -/
@[inline] def groupRow (rows : Array (Array Nat)) (sub : Nat → Nat → Bool) (i : Nat) :
    Option (Array Nat) :=
  let row := rows.getD i #[]
  if row.any fun j => j < i && sub j i then none else some (row.filter fun j => sub j i)

/-- The compact hierarchy of a decided relation: `bot i` for unsatisfiable `i`, `row i` the
    superclasses of a satisfiable `i`, and `sub i j` the relation itself. -/
@[inline] def taxonomyOf (classes : Array IRI) (classIds : Array Nat) (bot : Nat → Bool)
    (row : Nat → Array Nat) (sub : Nat → Nat → Bool) (numWorkers : Nat) : CompactELHierarchy :=
  let n := classes.size
  let flags := mapRangePar n bot numWorkers
  let rows := mapRangePar n (fun i => if flags.getD i true then #[] else row i) numWorkers
  let groups := mapRangePar n
    (fun i => if flags.getD i true then none else groupRow rows sub i) numWorkers
  { consistent := true, classes, classIds
    unsatisfiable := (Array.range n).filter fun i => flags.getD i true
    superClasses := rows
    equivalences := groups.filterMap id
    directParents := mapRangePar n
      (fun i => if flags.getD i true then #[] else directRow rows sub i) numWorkers }

/-! ### 3. Correctness against an ontology -/

/-- `o ⊨ NC[i] ⊑ ⊥`. -/
def UnsatAt (dm : DatatypeMap) (o : Ontology) (NC : List IRI) (i : Nat) : Prop :=
  Entails dm o [.subClassOf (.named (NC.getD i thing)) (.named nothing)]

/-- `o ⊨ NC[i] ⊑ NC[j]`. -/
def SubAt (dm : DatatypeMap) (o : Ontology) (NC : List IRI) (i j : Nat) : Prop :=
  Entails dm o [.subClassOf (.named (NC.getD i thing)) (.named (NC.getD j thing))]

/-- What a compact hierarchy of `o` over the classes `NC` has to satisfy: the compact counterpart
    of `HierarchyCorrect`, and also exact for direct parents and equivalence groups. -/
def CompactCorrect (dm : DatatypeMap) (o : Ontology) (NC : List IRI) (h : CompactELHierarchy) :
    Prop :=
  h.classes = NC.toArray ∧
  (h.consistent = false → ¬ Satisfiable dm o ∧ h.unsatisfiable = Array.range NC.length) ∧
  (h.consistent = true → Satisfiable dm o ∧ NC.Nodup ∧
    TaxonomySpec NC.length (UnsatAt dm o NC) (SubAt dm o NC) h)

end Sabrina.OWL2.ParallelEL
