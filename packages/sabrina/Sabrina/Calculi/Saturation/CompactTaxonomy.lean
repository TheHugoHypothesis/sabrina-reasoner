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

private theorem allRangeSeq_go_iff (f : Nat → Bool) (lo fuel : Nat) :
    allRangeSeq.go f lo fuel = true ↔ ∀ i, lo ≤ i → i < lo + fuel → f i = true := by
  induction fuel generalizing lo with
  | zero =>
    simp only [allRangeSeq.go, true_iff]
    intro i h1 h2; omega
  | succ k ih =>
    simp only [allRangeSeq.go]
    cases hf : f lo with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      intro h
      have := h lo (Nat.le_refl _) (by omega)
      rw [hf] at this; exact Bool.false_ne_true this
    | true =>
      simp only [↓reduceIte, ih]
      constructor
      · intro h i h1 h2
        by_cases heq : i = lo
        · subst heq; exact hf
        · exact h i (by omega) (by omega)
      · intro h i h1 h2
        exact h i (by omega) (by omega)

theorem allRangeSeq_iff (f : Nat → Bool) (lo hi : Nat) :
    allRangeSeq f lo hi = true ↔ ∀ i, lo ≤ i → i < hi → f i = true := by
  unfold allRangeSeq
  rw [allRangeSeq_go_iff]
  constructor
  · intro h i h1 h2; exact h i h1 (by omega)
  · intro h i h1 h2; exact h i h1 (by omega)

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

theorem allRangePar_iff (n : Nat) (f : Nat → Bool) (numWorkers : Nat := 8) :
    allRangePar n f numWorkers = true ↔ ∀ i, i < n → f i = true := by
  unfold allRangePar
  by_cases hsmall : n < 256 ∨ numWorkers ≤ 1
  · have hc : (n < 256 || numWorkers ≤ 1) = true := by
      rcases hsmall with h | h <;> simp [h]
    simp only [hc, ↓reduceIte, allRangeSeq_iff]
    exact ⟨fun h i hi => h i (Nat.zero_le _) hi, fun h i _ hi => h i hi⟩
  · have hn : 256 ≤ n := by omega
    have hw : 2 ≤ numWorkers := by omega
    have hc : (n < 256 || numWorkers ≤ 1) = false := by
      simp [Nat.not_lt.mpr hn, Nat.not_le.mpr (by omega : 1 < numWorkers)]
    simp only [hc, Bool.false_eq_true, ↓reduceIte, List.all_map, List.all_eq_true,
      List.mem_range, Function.comp_def]
    have hchunk_pos : 0 < (n + numWorkers - 1) / numWorkers := by
      exact Nat.div_pos (by omega) (by omega)
    have hcover : n ≤ numWorkers * ((n + numWorkers - 1) / numWorkers) := by
      have hdiv := Nat.div_add_mod (n + numWorkers - 1) numWorkers
      have hmod := Nat.mod_lt (n + numWorkers - 1) (by omega : 0 < numWorkers)
      omega
    constructor
    · intro h i hi
      let chunk := (n + numWorkers - 1) / numWorkers
      let w := i / chunk
      have hw_lt : w < numWorkers := by
        refine Classical.byContradiction fun hge => ?_
        have hge' : numWorkers ≤ i / chunk := Nat.le_of_not_lt hge
        have hmul : numWorkers * chunk ≤ (i / chunk) * chunk := Nat.mul_le_mul_right chunk hge'
        have hle : (i / chunk) * chunk ≤ i := by
          rw [Nat.mul_comm]; exact Nat.mul_div_le i chunk
        exact Nat.not_lt.mpr (Nat.le_trans hcover (Nat.le_trans hmul hle)) hi
      have hseq := h w hw_lt
      change allRangeSeq f (min (w * chunk) n) (min ((w + 1) * chunk) n) = true at hseq
      rw [allRangeSeq_iff] at hseq
      have hlo : w * chunk ≤ i := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le i chunk
      have hhi : i < (w + 1) * chunk := by
        have hdm : chunk * w + i % chunk = i := Nat.div_add_mod i chunk
        have hml : i % chunk < chunk := Nat.mod_lt i hchunk_pos
        have hmul : (w + 1) * chunk = chunk * w + chunk := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      exact hseq i (Nat.le_trans (Nat.min_le_left _ _) hlo) (Nat.lt_min.mpr ⟨hhi, hi⟩)
    · intro h w _
      change allRangeSeq f _ _ = true
      rw [allRangeSeq_iff]
      intro i _ hhi
      exact h i (Nat.lt_of_lt_of_le hhi (Nat.min_le_right _ _))

/-- `f lo, …, f (hi - 1)`. -/
@[inline] def mapRangeSeq {α : Type} (f : Nat → α) (lo hi : Nat) : Array α :=
  let rec @[specialize] go (i fuel : Nat) (out : Array α) : Array α :=
    match fuel with
    | 0 => out
    | k + 1 => go (i + 1) k (out.push (f i))
  go lo (hi - lo) (Array.mkEmpty (hi - lo))

private theorem mapRangeSeq_go {α : Type} (f : Nat → α) (fuel : Nat) :
    ∀ (i : Nat) (out : Array α),
      (mapRangeSeq.go f i fuel out).toList = out.toList ++ (List.range' i fuel).map f := by
  induction fuel with
  | zero => intro i out; simp [mapRangeSeq.go]
  | succ k ih => intro i out; simp [mapRangeSeq.go, ih, List.range'_succ]

theorem mapRangeSeq_toList {α : Type} (f : Nat → α) (lo hi : Nat) :
    (mapRangeSeq f lo hi).toList = (List.range' lo (hi - lo)).map f := by
  simp [mapRangeSeq, mapRangeSeq_go]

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

private theorem foldl_append_toList {α β : Type} (g : β → Array α) :
    ∀ (xs : List β) (out : Array α),
      (xs.foldl (fun o x => o ++ g x) out).toList = out.toList ++ xs.flatMap fun x => (g x).toList
  | [], out => by simp
  | x :: xs, out => by simp [foldl_append_toList g xs]

private theorem range_chunks (n chunk : Nat) : ∀ k : Nat,
    ((List.range k).flatMap fun w =>
      List.range' (min (w * chunk) n) (min ((w + 1) * chunk) n - min (w * chunk) n)) =
      List.range' 0 (min (k * chunk) n)
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, range_chunks n chunk k]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hle : min (k * chunk) n ≤ min ((k + 1) * chunk) n := by
      have : k * chunk ≤ (k + 1) * chunk := Nat.mul_le_mul_right _ (Nat.le_succ k)
      omega
    have h := List.range'_append_1 (s := 0) (m := min (k * chunk) n)
      (n := min ((k + 1) * chunk) n - min (k * chunk) n)
    rw [Nat.zero_add, Nat.add_sub_cancel' hle] at h
    exact h

theorem mapRangePar_toList {α : Type} (n : Nat) (f : Nat → α) (w : Nat) :
    (mapRangePar n f w).toList = (List.range n).map f := by
  unfold mapRangePar
  split
  · rw [mapRangeSeq_toList, List.range_eq_range']; simp
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Nat.not_le] at hc
    obtain ⟨hn, hw⟩ := hc
    have hcover : n ≤ w * ((n + w - 1) / w) := by
      have hdiv := Nat.div_add_mod (n + w - 1) w
      have hmod := Nat.mod_lt (n + w - 1) (by omega : 0 < w)
      omega
    dsimp only
    rw [foldl_append_toList (fun t : Task (Array α) => t.get)]
    simp only [List.flatMap_map, Task.spawn, mapRangeSeq_toList]
    rw [← List.map_flatMap, range_chunks, Nat.min_eq_right hcover, List.range_eq_range']
    simp

theorem mapRangePar_size {α : Type} (n : Nat) (f : Nat → α) (w : Nat) :
    (mapRangePar n f w).size = n := by
  rw [← Array.length_toList, mapRangePar_toList]; simp

theorem mapRangePar_getElem? {α : Type} (n : Nat) (f : Nat → α) (w i : Nat) :
    (mapRangePar n f w)[i]? = if i < n then some (f i) else none := by
  rw [← Array.getElem?_toList, mapRangePar_toList]
  split <;> rename_i h <;> simp [h]

theorem mapRangePar_getD {α : Type} {n : Nat} (f : Nat → α) (w : Nat) {i : Nat} (h : i < n)
    (d : α) : (mapRangePar n f w).getD i d = f i := by
  rw [Array.getD_eq_getD_getElem?, mapRangePar_getElem?, ite_eq_left h]; rfl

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

theorem TaxonomySpec.congr {n : Nat} {U U' : Nat → Prop} {E E' : Nat → Nat → Prop}
    {h : CompactELHierarchy} (hs : TaxonomySpec n U E h)
    (hU : ∀ i, i < n → (U i ↔ U' i)) (hE : ∀ i j, i < n → j < n → (E i j ↔ E' i j)) :
    TaxonomySpec n U' E' h where
  unsat i := (hs.unsat i).trans (and_congr_right fun hi => hU i hi)
  unsatNodup := hs.unsatNodup
  supSize := hs.supSize
  sup i hi j := (hs.sup i hi j).trans
    (and_congr (not_congr (hU i hi)) (and_congr_right fun hj => hE i j hi hj))
  supNodup := hs.supNodup
  parentSize := hs.parentSize
  parent i hi p := (hs.parent i hi p).trans (and_congr (not_congr (hU i hi)) (by
    unfold DirectSup
    refine and_congr_right fun hp => and_congr (hE i p hi hp) (and_congr (not_congr (hE p i hp hi))
      (not_congr (exists_congr fun m => and_congr_right fun hm => ?_)))
    rw [hE i m hi hm, hE m i hm hi, hE m p hm hp, hE p m hp hm]))
  parentNodup := hs.parentNodup
  group g hg := by
    obtain ⟨i, hi, hu, hj⟩ := hs.group g hg
    exact ⟨i, hi, fun h => hu ((hU i hi).mpr h), fun j => (hj j).trans
      (and_congr_right fun h => and_congr (hE i j hi h) (hE j i h hi))⟩
  groupNodup := hs.groupNodup
  covered i hi hu := hs.covered i hi fun h => hu ((hU i hi).mp h)
  disjoint := hs.disjoint

private theorem foldl_size_eq : ∀ (rows : List (Array Nat)) (k : Nat),
    rows.foldl (fun acc row => acc + row.size) k = k + (rows.map Array.size).sum
  | [], k => by simp
  | r :: rows, k => by
    rw [List.foldl_cons, foldl_size_eq rows, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- **The printed subsumption count is the number of entailed pairs**: it is the length of a
    duplicate-free list of exactly the pairs in `E` with a satisfiable subclass. -/
theorem TaxonomySpec.subsumptionCount_eq {n : Nat} {U : Nat → Prop} {E : Nat → Nat → Prop}
    {h : CompactELHierarchy} (hs : TaxonomySpec n U E h) :
    ∃ pairs : List (Nat × Nat), pairs.Nodup ∧
      (∀ i j, (i, j) ∈ pairs ↔ i < n ∧ ¬ U i ∧ j < n ∧ E i j) ∧
      h.subsumptionCount = pairs.length := by
  refine ⟨(List.range n).flatMap fun i => (h.superClasses.getD i #[]).toList.map (i, ·),
    ?_, fun i j => ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (hs.supNodup i).imp fun hne h => hne (Prod.mk.inj h).2
    · refine List.nodup_range.imp fun hne x hx y hy hxy => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact hne (Prod.mk.inj hxy).1
  · simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨i', hi, j', hj, rfl, rfl⟩; exact ⟨hi, (hs.sup _ hi _).mp hj⟩
    · rintro ⟨hi, hj⟩; exact ⟨i, hi, j, (hs.sup i hi j).mpr hj, rfl, rfl⟩
  · have hrows : h.superClasses.toList =
        (List.range n).map fun i => h.superClasses.getD i #[] := by
      apply List.ext_getElem
      · simp [hs.supSize]
      · intro i h1 h2
        simp only [Array.length_toList] at h1
        simp [Array.getD_eq_getD_getElem?, h1]
    unfold CompactELHierarchy.subsumptionCount
    rw [← Array.foldl_toList, foldl_size_eq, hrows, List.length_flatMap, List.map_map, Nat.zero_add]
    simp [Function.comp_def]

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

private theorem foldl_mark {rows : Array (Array Nat)} {sub : Nat → Nat → Bool} (b : Nat) :
    ∀ (xs : List Nat) (dom : Std.HashSet Nat),
      (xs.foldl (fun dom mid =>
        (rows.getD mid #[]).foldl (fun dom b =>
          if dom.contains b || sub b mid then dom else dom.insert b) dom)
          dom).contains b = true ↔
      dom.contains b = true ∨ ∃ mid ∈ xs, b ∈ (rows.getD mid #[]).toList ∧ sub b mid = false := by
  have inner : ∀ (mid : Nat) (ys : List Nat) (dom : Std.HashSet Nat),
      (ys.foldl (fun dom b =>
        if dom.contains b || sub b mid then dom else dom.insert b) dom).contains b = true ↔
      dom.contains b = true ∨ (b ∈ ys ∧ sub b mid = false) := by
    intro mid ys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      intro dom
      rw [List.foldl_cons, ih]
      have hstep : (if dom.contains y || sub y mid then dom else dom.insert y).contains b = true ↔
          dom.contains b = true ∨ (b = y ∧ sub y mid = false) := by
        cases hd : dom.contains y with
        | true =>
          simp only [Bool.true_or, ↓reduceIte]
          exact ⟨.inl, fun h => h.elim id fun h => h.1 ▸ hd⟩
        | false =>
          cases hs : sub y mid with
          | true =>
            simp only [Bool.or_true, ↓reduceIte]
            exact ⟨.inl, fun h => h.elim id fun h => nomatch h.2⟩
          | false =>
            simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, Std.HashSet.contains_insert,
              Bool.or_eq_true, beq_iff_eq]
            exact ⟨fun h => h.elim (fun h => .inr ⟨h.symm, trivial⟩) .inl,
              fun h => h.elim .inr fun h => .inl h.1.symm⟩
      rw [hstep, List.mem_cons]
      constructor
      · rintro ((h | ⟨rfl, h⟩) | ⟨h, h'⟩)
        · exact .inl h
        · exact .inr ⟨.inl rfl, h⟩
        · exact .inr ⟨.inr h, h'⟩
      · rintro (h | ⟨rfl | h, h'⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr ⟨rfl, h'⟩)
        · exact .inr ⟨h, h'⟩
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro dom
    rw [List.foldl_cons, ih, ← Array.foldl_toList, inner]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem dominatedSet_contains {rows : Array (Array Nat)} {sub : Nat → Nat → Bool}
    {strict : Array Nat} {b : Nat} :
    (dominatedSet rows sub strict).contains b = true ↔
      ∃ mid ∈ strict.toList, b ∈ (rows.getD mid #[]).toList ∧ sub b mid = false := by
  unfold dominatedSet
  rw [← Array.foldl_toList, foldl_mark]
  simp

/-- **`taxonomyOf` is exact.** `E` is a preorder on `0, …, n - 1` whose upper sets avoid the
    unsatisfiable elements `U`, and `bot`, `row`, `sub` decide it. -/
theorem taxonomyOf_spec {classes : Array IRI} {classIds : Array Nat} {bot : Nat → Bool}
    {row : Nat → Array Nat} {sub : Nat → Nat → Bool} {nw : Nat}
    {U : Nat → Prop} {E : Nat → Nat → Prop}
    (hbot : ∀ i, i < classes.size → (bot i = true ↔ U i))
    (hrow : ∀ i, i < classes.size → ¬ U i → ∀ j, j ∈ (row i).toList ↔ j < classes.size ∧ E i j)
    (hnd : ∀ i, i < classes.size → ¬ U i → (row i).toList.Nodup)
    (hsub : ∀ i j, i < classes.size → j < classes.size → ¬ U i → (sub i j = true ↔ E i j))
    (hrefl : ∀ i, i < classes.size → E i i)
    (htrans : ∀ i j k, i < classes.size → j < classes.size → k < classes.size →
      E i j → E j k → E i k)
    (hup : ∀ i j, i < classes.size → j < classes.size → ¬ U i → E i j → ¬ U j) :
    TaxonomySpec classes.size U E (taxonomyOf classes classIds bot row sub nw) := by
  have hflag : ∀ i, i < classes.size →
      ((mapRangePar classes.size bot nw).getD i true = true ↔ U i) := fun i hi => by
    rw [mapRangePar_getD _ _ hi]; exact hbot i hi
  let rows := mapRangePar classes.size (fun i =>
    if (mapRangePar classes.size bot nw).getD i true then #[] else row i) nw
  have hget : ∀ {α : Type} (f : Nat → Array α) (i : Nat), ¬ i < classes.size →
      (mapRangePar classes.size f nw).getD i #[] = #[] := fun f i hi => by
    rw [Array.getD_eq_getD_getElem?, mapRangePar_getElem?, ite_eq_right hi]; rfl
  have hrows : ∀ i, i < classes.size → ∀ j,
      j ∈ (rows.getD i #[]).toList ↔ ¬ U i ∧ j < classes.size ∧ E i j := by
    intro i hi j
    rw [mapRangePar_getD _ _ hi]
    by_cases hu : U i
    · simp [(hflag i hi).mpr hu, hu]
    · rw [ite_eq_right fun h => hu ((hflag i hi).mp h), hrow i hi hu j]
      simp [hu]
  have hrowsNd : ∀ i, (rows.getD i #[]).toList.Nodup := by
    intro i
    by_cases hi : i < classes.size
    · rw [mapRangePar_getD _ _ hi]
      by_cases hu : U i
      · simp [(hflag i hi).mpr hu]
      · rw [ite_eq_right fun h => hu ((hflag i hi).mp h)]; exact hnd i hi hu
    · rw [hget _ i hi]; simp
  have hstrict : ∀ i, i < classes.size → ¬ U i → ∀ p,
      p ∈ ((rows.getD i #[]).filter fun p => !sub p i).toList ↔
        p < classes.size ∧ E i p ∧ ¬ E p i := by
    intro i hi hu p
    simp only [Array.toList_filter, List.mem_filter, hrows i hi, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨_, hp, he⟩, hs⟩
      refine ⟨hp, he, fun h => ?_⟩
      rw [(hsub p i hp hi (hup i p hi hp hu he)).mpr h] at hs; cases hs
    · rintro ⟨hp, he, hn⟩
      exact ⟨⟨hu, hp, he⟩, Bool.eq_false_iff.mpr fun h =>
        hn ((hsub p i hp hi (hup i p hi hp hu he)).mp h)⟩
  have hdirect : ∀ i, i < classes.size → ¬ U i → ∀ p,
      p ∈ (directRow rows sub i).toList ↔ DirectSup classes.size E i p := by
    intro i hi hu p
    have key : ∀ (q : Nat → Bool), (∀ p, p < classes.size → E i p → ¬ E p i →
          (q p = true ↔ ∃ m, m < classes.size ∧ E i m ∧ ¬ E m i ∧ E m p ∧ ¬ E p m)) →
        (p ∈ (((rows.getD i #[]).filter fun p => !sub p i).filter fun p => !q p).toList ↔
          DirectSup classes.size E i p) := by
      intro q hq
      rw [Array.toList_filter, List.mem_filter, hstrict i hi hu]
      constructor
      · rintro ⟨⟨hp, he, hn⟩, h⟩
        refine ⟨hp, he, hn, fun hm => ?_⟩
        rw [(hq p hp he hn).mpr hm] at h; cases h
      · rintro ⟨hp, he, hn, hm⟩
        refine ⟨⟨hp, he, hn⟩, ?_⟩
        rw [Bool.not_eq_true', Bool.eq_false_iff]
        exact fun h => hm ((hq p hp he hn).mp h)
    unfold directRow
    dsimp only
    split
    · refine key _ fun p hp he hn => ?_
      rw [← Array.any_toList, List.any_eq_true]
      constructor
      · rintro ⟨m, hm, h⟩
        obtain ⟨hm, hem, hnm⟩ := (hstrict i hi hu m).mp hm
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        refine ⟨m, hm, hem, hnm, (hsub m p hm hp (hup i m hi hm hu hem)).mp h.1, fun hc => ?_⟩
        rw [(hsub p m hp hm (hup i p hi hp hu he)).mpr hc] at h; cases h.2
      · rintro ⟨m, hm, hem, hnm, hmp, hpm⟩
        refine ⟨m, (hstrict i hi hu m).mpr ⟨hm, hem, hnm⟩, ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨(hsub m p hm hp (hup i m hi hm hu hem)).mpr hmp, Bool.eq_false_iff.mpr fun h =>
          hpm ((hsub p m hp hm (hup i p hi hp hu he)).mp h)⟩
    · refine key _ fun p hp he hn => ?_
      rw [dominatedSet_contains]
      constructor
      · rintro ⟨m, hm, hr, hs⟩
        obtain ⟨hm, hem, hnm⟩ := (hstrict i hi hu m).mp hm
        obtain ⟨_, _, hmp⟩ := (hrows m hm p).mp hr
        refine ⟨m, hm, hem, hnm, hmp, fun hc => ?_⟩
        rw [(hsub p m hp hm (hup i p hi hp hu he)).mpr hc] at hs; cases hs
      · rintro ⟨m, hm, hem, hnm, hmp, hpm⟩
        exact ⟨m, (hstrict i hi hu m).mpr ⟨hm, hem, hnm⟩,
          (hrows m hm p).mpr ⟨hup i m hi hm hu hem, hp, hmp⟩, Bool.eq_false_iff.mpr fun h =>
          hpm ((hsub p m hp hm (hup i p hi hp hu he)).mp h)⟩
  have hdirectNd : ∀ i, (directRow rows sub i).toList.Nodup := by
    intro i
    unfold directRow
    dsimp only
    split <;> simp only [Array.toList_filter] <;>
      exact ((hrowsNd i).filter _).filter _
  have hgroup : ∀ i, i < classes.size → ¬ U i → ∀ g, groupRow rows sub i = some g →
      (∀ j, j < i → ¬ (E i j ∧ E j i)) ∧
      ∀ j, j ∈ g.toList ↔ j < classes.size ∧ E i j ∧ E j i := by
    intro i hi hu g hg
    unfold groupRow at hg
    dsimp only at hg
    split at hg
    · cases hg
    · rename_i hmin
      cases hg
      constructor
      · rintro j hj ⟨hij, hji⟩
        have hjn : j < classes.size := by omega
        apply hmin
        rw [← Array.any_toList, List.any_eq_true]
        exact ⟨j, (hrows i hi j).mpr ⟨hu, hjn, hij⟩, by
          simp [hj, (hsub j i hjn hi (hup i j hi hjn hu hij)).mpr hji]⟩
      · intro j
        rw [Array.toList_filter, List.mem_filter, hrows i hi]
        constructor
        · rintro ⟨⟨_, hj, hij⟩, h⟩
          exact ⟨hj, hij, (hsub j i hj hi (hup i j hi hj hu hij)).mp h⟩
        · rintro ⟨hj, hij, hji⟩
          exact ⟨⟨hu, hj, hij⟩, (hsub j i hj hi (hup i j hi hj hu hij)).mpr hji⟩
  let grp : Nat → Option (Array Nat) := fun i =>
    if (mapRangePar classes.size bot nw).getD i true then none else groupRow rows sub i
  have hgrps : ((mapRangePar classes.size grp nw).filterMap id).toList =
      (List.range classes.size).filterMap grp := by
    rw [Array.toList_filterMap, mapRangePar_toList, List.filterMap_map]; rfl
  have hgrp : ∀ i g, i < classes.size → grp i = some g → ¬ U i ∧ groupRow rows sub i = some g := by
    intro i g hi h
    by_cases hu : U i
    · simp only [grp, (hflag i hi).mpr hu, ↓reduceIte] at h; cases h
    · simp only [grp, ite_eq_right fun h => hu ((hflag i hi).mp h)] at h; exact ⟨hu, h⟩
  refine ⟨?_, ?_, ?_, hrows, hrowsNd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [taxonomyOf, Array.toList_filter, Array.toList_range, List.mem_filter, List.mem_range]
    exact and_congr_right fun hi => hflag i hi
  · simp only [taxonomyOf, Array.toList_filter, Array.toList_range]
    exact List.nodup_range.filter _
  · exact mapRangePar_size _ _ _
  · exact mapRangePar_size _ _ _
  · intro i hi p
    show p ∈ ((mapRangePar classes.size (fun i =>
      if (mapRangePar classes.size bot nw).getD i true then #[] else directRow rows sub i) nw).getD
        i #[]).toList ↔ _
    rw [mapRangePar_getD _ _ hi]
    by_cases hu : U i
    · simp [(hflag i hi).mpr hu, hu]
    · rw [ite_eq_right fun h => hu ((hflag i hi).mp h), hdirect i hi hu]
      simp [hu]
  · intro i
    show ((mapRangePar classes.size (fun i =>
      if (mapRangePar classes.size bot nw).getD i true then #[] else directRow rows sub i) nw).getD
        i #[]).toList.Nodup
    by_cases hi : i < classes.size
    · rw [mapRangePar_getD _ _ hi]
      split
      · simp
      · exact hdirectNd i
    · rw [hget _ i hi]; simp
  · intro g hg
    change g ∈ ((mapRangePar classes.size grp nw).filterMap id).toList at hg
    rw [hgrps] at hg
    obtain ⟨i, hi, h⟩ := List.mem_filterMap.mp hg
    have hi := List.mem_range.mp hi
    obtain ⟨hu, h⟩ := hgrp i g hi h
    exact ⟨i, hi, hu, (hgroup i hi hu g h).2⟩
  · intro g hg
    change g ∈ ((mapRangePar classes.size grp nw).filterMap id).toList at hg
    rw [hgrps] at hg
    obtain ⟨i, hi, h⟩ := List.mem_filterMap.mp hg
    have h := (hgrp i g (List.mem_range.mp hi) h).2
    unfold groupRow at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      rw [Array.toList_filter]
      exact (hrowsNd i).filter _
  · intro i hi hu
    show ∃ g ∈ ((mapRangePar classes.size grp nw).filterMap id).toList, _
    rw [hgrps]
    -- The least element of the group of `i`.
    have hleast : ∀ k, ∀ m, m ≤ k → m < classes.size → E i m → E m i →
        ∃ m, m < classes.size ∧ E i m ∧ E m i ∧ ∀ j, j < m → ¬ (E m j ∧ E j m) := by
      intro k
      induction k with
      | zero =>
        intro m hm hmn h1 h2
        exact ⟨m, hmn, h1, h2, fun j hj => by omega⟩
      | succ k ih =>
        intro m hm hmn h1 h2
        by_cases hx : ∃ j, j < m ∧ E m j ∧ E j m
        · obtain ⟨j, hj, h3, h4⟩ := hx
          have hjn : j < classes.size := by omega
          exact ih j (by omega) hjn (htrans i m j hi hmn hjn h1 h3) (htrans j m i hjn hmn hi h4 h2)
        · exact ⟨m, hmn, h1, h2, fun j hj h => hx ⟨j, hj, h⟩⟩
    obtain ⟨m, hm, him, hmi, hmin⟩ := hleast i i (Nat.le_refl _) hi (hrefl i hi) (hrefl i hi)
    have hum := hup i m hi hm hu him
    have hsome : ∃ g, groupRow rows sub m = some g := by
      unfold groupRow
      dsimp only
      split
      · rename_i hany
        rw [← Array.any_toList, List.any_eq_true] at hany
        obtain ⟨j, hj, h⟩ := hany
        obtain ⟨_, hjn, hmj⟩ := (hrows m hm j).mp hj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact absurd ⟨hmj, (hsub j m hjn hm (hup m j hm hjn hum hmj)).mp h.2⟩ (hmin j h.1)
      · exact ⟨_, rfl⟩
    obtain ⟨g, hg⟩ := hsome
    refine ⟨g, List.mem_filterMap.mpr ⟨m, List.mem_range.mpr hm, ?_⟩,
      ((hgroup m hm hum g hg).2 i).mpr ⟨hi, hmi, him⟩⟩
    simp only [grp, ite_eq_right fun h => hum ((hflag m hm).mp h)]
    exact hg
  · show ((mapRangePar classes.size grp nw).filterMap id).toList.Pairwise _
    rw [hgrps, List.pairwise_filterMap]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b ha hb hab g hg g' hg' j hj hj'
    have ha := List.mem_range.mp ha
    have hb := List.mem_range.mp hb
    obtain ⟨hua, hg⟩ := hgrp a g ha hg
    obtain ⟨hub, hg'⟩ := hgrp b g' hb hg'
    obtain ⟨hjn, h1, h2⟩ := ((hgroup a ha hua g hg).2 j).mp hj
    obtain ⟨_, h3, h4⟩ := ((hgroup b hb hub g' hg').2 j).mp hj'
    exact (hgroup b hb hub g' hg').1 a hab
      ⟨htrans b j a hb hjn ha h3 h2, htrans a j b ha hjn hb h1 h4⟩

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

theorem entails_sub_refl {dm : DatatypeMap} {o : Ontology} (a : IRI) :
    Entails dm o [.subClassOf (.named a) (.named a)] := by
  rintro i ⟨assign, _⟩
  refine ⟨assign, fun q hq => ?_⟩
  rw [List.mem_singleton.mp hq]
  exact fun _ h => h

theorem entails_sub_trans {dm : DatatypeMap} {o : Ontology} {a b c : IRI}
    (h1 : Entails dm o [.subClassOf (.named a) (.named b)])
    (h2 : Entails dm o [.subClassOf (.named b) (.named c)]) :
    Entails dm o [.subClassOf (.named a) (.named c)] := by
  intro i hm
  obtain ⟨s1, h1⟩ := h1 i hm
  obtain ⟨s2, h2⟩ := h2 i hm
  refine ⟨s1, fun q hq => ?_⟩
  rw [List.mem_singleton.mp hq]
  exact fun x hx => h2 _ (List.mem_singleton_self _) x (h1 _ (List.mem_singleton_self _) x hx)

theorem entails_sub_of_unsat {dm : DatatypeMap} {o : Ontology} {a : IRI} (b : IRI)
    (h : Entails dm o [.subClassOf (.named a) (.named nothing)]) :
    Entails dm o [.subClassOf (.named a) (.named b)] := by
  intro i hm
  obtain ⟨s, h⟩ := h i hm
  refine ⟨s, fun q hq => ?_⟩
  rw [List.mem_singleton.mp hq]
  exact fun x hx => (i.nothingExt x (h _ (List.mem_singleton_self _) x hx)).elim

/-- `taxonomyOf` for the subsumption relation of an ontology. -/
theorem taxonomyOf_correct {dm : DatatypeMap} {o : Ontology} {NC : List IRI}
    {ids : Array Nat} {bot : Nat → Bool} {row : Nat → Array Nat} {sub : Nat → Nat → Bool} {nw : Nat}
    (hsat : Satisfiable dm o) (hNC : NC.Nodup)
    (hbot : ∀ i, i < NC.length → (bot i = true ↔ UnsatAt dm o NC i))
    (hrow : ∀ i, i < NC.length → ¬ UnsatAt dm o NC i → ∀ j,
      j ∈ (row i).toList ↔ j < NC.length ∧ SubAt dm o NC i j)
    (hnd : ∀ i, i < NC.length → ¬ UnsatAt dm o NC i → (row i).toList.Nodup)
    (hsub : ∀ i j, i < NC.length → j < NC.length → ¬ UnsatAt dm o NC i →
      (sub i j = true ↔ SubAt dm o NC i j)) :
    CompactCorrect dm o NC (taxonomyOf NC.toArray ids bot row sub nw) := by
  refine ⟨rfl, (fun h => by cases h), fun _ => ⟨hsat, hNC, ?_⟩⟩
  have := taxonomyOf_spec (classes := NC.toArray) (classIds := ids) (nw := nw) (bot := bot)
    (row := row) (sub := sub) (U := UnsatAt dm o NC) (E := SubAt dm o NC)
  simp only [List.size_toArray] at this
  exact this hbot hrow hnd hsub (fun i _ => entails_sub_refl _)
    (fun _ _ _ _ _ _ => entails_sub_trans) (fun _ _ _ _ hu he h => hu (entails_sub_trans he h))

theorem CompactCorrect.inconsistent {dm : DatatypeMap} {o : Ontology} {NC : List IRI}
    {ids : Array Nat} (h : ¬ Satisfiable dm o) :
    CompactCorrect dm o NC (.inconsistent NC.toArray ids) :=
  ⟨rfl, fun _ => ⟨h, by simp [CompactELHierarchy.inconsistent]⟩, fun h => by cases h⟩

/-- Correctness carries over to an ontology with the same consistency and named subsumptions. -/
theorem CompactCorrect.transfer {dm : DatatypeMap} {o o' : Ontology} {NC : List IRI}
    {h : CompactELHierarchy} (hc : CompactCorrect dm o NC h)
    (hs : Satisfiable dm o ↔ Satisfiable dm o')
    (he : ∀ a ∈ NC, ∀ b, (b ∈ NC ∨ b = nothing) →
      (Entails dm o [.subClassOf (.named a) (.named b)] ↔
        Entails dm o' [.subClassOf (.named a) (.named b)])) : CompactCorrect dm o' NC h := by
  have hm : ∀ i, i < NC.length → NC.getD i thing ∈ NC := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  refine ⟨hc.1, fun h0 => ⟨fun h => (hc.2.1 h0).1 (hs.mpr h), (hc.2.1 h0).2⟩, fun h1 => ?_⟩
  obtain ⟨hsat, hnd, hsp⟩ := hc.2.2 h1
  exact ⟨hs.mp hsat, hnd, hsp.congr (fun i hi => he _ (hm i hi) _ (.inr rfl))
    fun i j hi hj => he _ (hm i hi) _ (.inl (hm j hj))⟩

end Sabrina.OWL2.ParallelEL
