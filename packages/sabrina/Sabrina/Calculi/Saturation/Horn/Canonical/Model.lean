import Std.Data.HashMap
import Std.Data.HashSet
import Sabrina.Semantics.OWL2.ClassHierarchy
import Sabrina.Calculi.Saturation.ParallelEL
import Sabrina.Frontend.Preprocess.Locality
import Sabrina.Calculi.Saturation.Horn.Saturate

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

/-! ### 1. `CBCanonicalModel` & Exact Interpretation Bridge -/

/-- Compact finite model indexed by node IDs `0 .. numNodes - 1`.
    `outAdj` is the authoritative object-property relation; `inAdj`, `clsNodes`,
    `roleOutNodes`, and `roleInNodes` are fast inverted indices verified by
    `checkAdjConsistent` so axiom checking runs in $O(|\mathcal{O}| \cdot \text{support})$
    instead of $O(|\mathcal{O}| \cdot |V|)$. -/
structure CBCanonicalModel where
  numNodes : Nat
  nodeClasses : Array (Std.HashSet IRI)
  outAdj : Array (Std.HashMap IRI (Array Nat))
  inAdj : Array (Std.HashMap IRI (Array Nat))
  clsNodes : Std.HashMap IRI (Array Nat) := {}
  roleOutNodes : Std.HashMap IRI (Array Nat) := {}
  roleInNodes : Std.HashMap IRI (Array Nat) := {}
  deriving Inhabited

/-- $O(\log n)$ binary search on a sorted `Array Nat`.
    Soundness (`binSearchContains_mem`) holds unconditionally for any array. -/
def binSearchContains (xs : Array Nat) (v : Nat) : Bool :=
  go xs v 0 xs.size xs.size
where
  go (xs : Array Nat) (v lo hi : Nat) : Nat → Bool
    | 0 => false
    | fuel + 1 =>
      if lo >= hi then false
      else
        let mid := lo + (hi - lo) / 2
        match xs[mid]? with
        | none => false
        | some u =>
          if u == v then true
          else if u < v then go xs v (mid + 1) hi fuel
          else go xs v lo mid fuel

private theorem binSearchContains_go_mem {xs : Array Nat} {v lo hi fuel : Nat}
    (h : binSearchContains.go xs v lo hi fuel = true) : v ∈ xs.toList := by
  induction fuel generalizing lo hi with
  | zero => cases h
  | succ fuel ih =>
    unfold binSearchContains.go at h
    split at h
    · cases h
    · cases hmid : xs[lo + (hi - lo) / 2]? with
      | none => simp [hmid] at h
      | some u =>
        simp only [hmid] at h
        split at h
        · rename_i heq
          have heq' : u = v := beq_iff_eq.mp heq
          subst heq'
          obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hmid
          have hmem : xs[lo + (hi - lo) / 2] ∈ xs.toList := List.getElem_mem (by simpa using hlt)
          rwa [hget] at hmem
        · split at h
          · exact ih h
          · exact ih h

theorem binSearchContains_mem {xs : Array Nat} {v : Nat}
    (h : binSearchContains xs v = true) : v ∈ xs.toList :=
  binSearchContains_go_mem h

def CBCanonicalModel.hasCls (m : CBCanonicalModel) (c : IRI) (x : Nat) : Bool :=
  if c == thing then true
  else if c == nothing then false
  else (m.nodeClasses.getD x {}).contains c

def CBCanonicalModel.outNeighbors (m : CBCanonicalModel) (r : IRI) (x : Nat) : Array Nat :=
  (m.outAdj.getD x {}).getD r #[]

def CBCanonicalModel.inNeighbors (m : CBCanonicalModel) (r : IRI) (x : Nat) : Array Nat :=
  (m.inAdj.getD x {}).getD r #[]

def CBCanonicalModel.hasNamedEdge (m : CBCanonicalModel) (r : IRI) (x y : Nat) : Bool :=
  if r == topObjectProperty then true
  else if r == bottomObjectProperty then false
  else (m.outNeighbors r x).contains y

def CBCanonicalModel.hasObjEdge (m : CBCanonicalModel) (r : ObjectProperty) (x y : Nat) : Bool :=
  match r with
  | .named p => m.hasNamedEdge p x y
  | .inverse p => m.hasNamedEdge p y x

/-- Strictly ascending check on `Array Nat` — implies both `Nodup` and `< bound`. -/
def isStrictSortedLt (xs : Array Nat) (bound : Nat) : Bool :=
  allRangeSeq (fun j =>
    match xs[j]? with
    | none => false
    | some v =>
      v < bound &&
      if j == 0 then true
      else match xs[j - 1]? with
        | some prev => prev < v
        | none => false) 0 xs.size

theorem strictSorted_lt_of_mem {xs : Array Nat} {bound : Nat}
    (hs : isStrictSortedLt xs bound = true) {v : Nat} (hv : v ∈ xs.toList) :
    v < bound := by
  unfold isStrictSortedLt at hs
  rw [allRangeSeq_iff] at hs
  obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem hv
  have hjlt' : j < xs.size := by simpa using hjlt
  have hj := hs j (Nat.zero_le _) hjlt'
  rw [Array.getElem?_eq_getElem hjlt'] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  exact hj.1

private theorem strictSorted_mono {xs : Array Nat} {bound : Nat}
    (hs : isStrictSortedLt xs bound = true) {i j : Nat}
    (hi : i < xs.size) (hj : j < xs.size) (hlt : i < j) :
    xs[i] < xs[j] := by
  unfold isStrictSortedLt at hs
  rw [allRangeSeq_iff] at hs
  induction j with
  | zero => omega
  | succ k ih =>
    have hk_step := hs (k + 1) (Nat.zero_le _) hj
    rw [Array.getElem?_eq_getElem hj] at hk_step
    have hklt : k < xs.size := by omega
    have hprev : xs[k]? = some xs[k] := Array.getElem?_eq_getElem hklt
    simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel, hprev,
      Bool.and_eq_true, decide_eq_true_eq] at hk_step
    by_cases heq : i = k
    · subst heq; exact hk_step.2
    · exact Nat.lt_trans (ih hklt (by omega)) hk_step.2

private theorem strictSorted_nodup {xs : Array Nat} {bound : Nat}
    (hs : isStrictSortedLt xs bound = true) : xs.toList.Nodup := by
  have hpw : ∀ (k : Nat), k ≤ xs.size →
      (xs.toList.drop (xs.size - k)).Pairwise (· ≠ ·) := by
    intro k hk
    induction k with
    | zero => simp [List.drop_of_length_le]
    | succ m ih =>
      let idx := xs.size - (m + 1)
      have hidxLt : idx < xs.size := by omega
      have hdrop : xs.toList.drop idx = xs[idx] :: xs.toList.drop (xs.size - m) := by
        have hlen : idx < xs.toList.length := by simpa using hidxLt
        have heq : xs.size - m = idx + 1 := by omega
        rw [heq, ← List.getElem_cons_drop hlen]
        rfl
      rw [hdrop]
      refine List.pairwise_cons.mpr ⟨fun y hy heq => ?_, ih (by omega)⟩
      obtain ⟨j, hjlt, hjEq⟩ := List.getElem_of_mem hy
      have hjLt' : (xs.size - m) + j < xs.size := by
        simp only [List.length_drop, Array.length_toList] at hjlt; omega
      have hval : xs[(xs.size - m) + j] = y := by
        simpa [List.getElem_drop] using hjEq
      have hlt := strictSorted_mono hs hidxLt hjLt' (by omega)
      rw [hval] at hlt
      exact Nat.ne_of_lt hlt heq
  have h0 := hpw xs.size (Nat.le_refl _)
  simp only [Nat.sub_self, List.drop_zero] at h0
  exact h0

/-- Build an OWL 2 `Interpretation dm` (for arbitrary `dm : DatatypeMap`) from `m`. -/
def CBCanonicalModel.toInterpretation (dm : DatatypeMap) (m : CBCanonicalModel)
    (hne : 0 < m.numNodes) : Interpretation dm where
  Object := Fin m.numNodes
  objectNonempty := ⟨⟨0, hne⟩⟩
  Data := Option dm.Value
  dataNonempty := ⟨none⟩
  embedValue := some
  embedValue_injective := fun h => Option.some.inj h
  classes c x := m.hasCls c x.val = true
  objectProperties r x y := m.hasNamedEdge r x.val y.val = true
  dataProperties p _ _ := p = topDataProperty
  individuals _ := ⟨0, hne⟩
  datatypes r y :=
    if r = literalDatatype then True
    else match y with
      | some v => dm.valueSpace r v
      | none => False
  literalValue l := dm.lexicalValue l
  lexicalAgreement _ _ h := h
  named _ := True
  namedIndividual _ := trivial
  thingExt := fun x => by simp [CBCanonicalModel.hasCls]
  nothingExt := fun x => by simp [CBCanonicalModel.hasCls, thing, nothing]
  topObjectExt := fun x y => by simp [CBCanonicalModel.hasNamedEdge]
  bottomObjectExt := fun x y => by
    simp [CBCanonicalModel.hasNamedEdge, topObjectProperty, bottomObjectProperty]
  topDataExt := fun _ _ => rfl
  bottomDataExt := fun _ _ h => by simp [topDataProperty, bottomDataProperty] at h
  literalDatatypeExt := fun _ => by simp
  datatypeAgreement := fun r hr y => by
    have hne' : r ≠ literalDatatype := fun he => dm.literal_not_builtin (he ▸ hr)
    simp only [hne', ↓reduceIte]
    cases y with
    | none => simp
    | some v =>
      constructor
      · intro hv; exact ⟨v, hv, rfl⟩
      · rintro ⟨w, hw, heq⟩; cases heq; exact hw

/-! ### 2. Adjacency Consistency & Fast Exact `ClassExpr` Evaluator -/

/-- Verify that `outAdj` and `inAdj` are strictly sorted, bounded by `numNodes`,
    exact converses of each other, and complete with respect to the inverted
    indices `clsNodes`, `roleOutNodes`, and `roleInNodes`. -/
def checkAdjConsistent (m : CBCanonicalModel) (numWorkers : Nat := 8) : Bool :=
  m.numNodes > 0 &&
  m.outAdj.size == m.numNodes &&
  m.inAdj.size == m.numNodes &&
  allRangePar m.numNodes (fun x =>
    let clsOk := (m.nodeClasses.getD x {}).toList.all fun c =>
      binSearchContains (m.clsNodes.getD c #[]) x
    let outOk := (m.outAdj.getD x {}).toList.all fun (r, ys) =>
      isStrictSortedLt ys m.numNodes &&
      (ys.isEmpty || binSearchContains (m.roleOutNodes.getD r #[]) x) &&
      ys.all fun y => binSearchContains (m.inNeighbors r y) x
    let inOk := (m.inAdj.getD x {}).toList.all fun (r, ys) =>
      isStrictSortedLt ys m.numNodes &&
      (ys.isEmpty || binSearchContains (m.roleInNodes.getD r #[]) x) &&
      ys.all fun y => binSearchContains (m.outNeighbors r y) x
    clsOk && outOk && inOk) numWorkers

private theorem array_contains_iff' {α : Type} [BEq α] [LawfulBEq α] {xs : Array α} {a : α} :
    xs.contains a = true ↔ a ∈ xs.toList := by
  rw [Array.contains_iff_mem, Array.mem_def]

theorem array_all_iff' {α : Type} {xs : Array α} {p : α → Bool} :
    xs.all p = true ↔ ∀ x ∈ xs.toList, p x = true := by
  rw [← Array.all_toList, List.all_eq_true]

private theorem array_any_iff' {α : Type} {xs : Array α} {p : α → Bool} :
    xs.any p = true ↔ ∃ x ∈ xs.toList, p x = true := by
  rw [← Array.any_toList, List.any_eq_true]

private theorem mem_toList_of_getD {m : Std.HashMap IRI (Array Nat)} {r : IRI} {y : Nat}
    (hy : (m.getD r #[]).contains y = true) :
    ∃ ys, (r, ys) ∈ m.toList ∧ y ∈ ys.toList := by
  cases hm : m[r]? with
  | none =>
    have hget : m.getD r #[] = #[] := by simp [Std.HashMap.getD_eq_getD_getElem?, hm]
    rw [hget] at hy; simp at hy
  | some ys =>
    have hget : m.getD r #[] = ys := by simp [Std.HashMap.getD_eq_getD_getElem?, hm]
    rw [hget] at hy
    exact ⟨ys, Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hm, array_contains_iff'.mp hy⟩

theorem adjConsistent_in_iff {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) (r : IRI) {x y : Nat}
    (hx : x < m.numNodes) (hy : y < m.numNodes) :
    (m.inNeighbors r x).contains y = true ↔ (m.outNeighbors r y).contains x = true := by
  unfold checkAdjConsistent at hadj
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allRangePar_iff] at hadj
  obtain ⟨⟨⟨_, _⟩, _⟩, hnodes⟩ := hadj
  constructor
  · intro hin
    obtain ⟨ys, hmem, hyin⟩ := mem_toList_of_getD hin
    have hnx := hnodes x hx
    have hpair := List.all_eq_true.mp hnx.2 (r, ys) hmem
    have hback := (Bool.and_eq_true _ _).mp hpair
    exact array_contains_iff'.mpr (binSearchContains_mem (array_all_iff'.mp hback.2 y hyin))
  · intro hout
    obtain ⟨ys, hmem, hxin⟩ := mem_toList_of_getD hout
    have hny := hnodes y hy
    have hpair := List.all_eq_true.mp hny.1.2 (r, ys) hmem
    have hback := (Bool.and_eq_true _ _).mp hpair
    exact array_contains_iff'.mpr (binSearchContains_mem (array_all_iff'.mp hback.2 x hxin))

theorem adjConsistent_out_sorted {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) (r : IRI) {x : Nat} (hx : x < m.numNodes) :
    isStrictSortedLt (m.outNeighbors r x) m.numNodes = true := by
  unfold checkAdjConsistent at hadj
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allRangePar_iff] at hadj
  obtain ⟨⟨⟨_, _⟩, _⟩, hnodes⟩ := hadj
  unfold CBCanonicalModel.outNeighbors
  cases hm : (m.outAdj.getD x {})[r]? with
  | none =>
    have hget : (m.outAdj.getD x {}).getD r #[] = #[] := by
      rw [Std.HashMap.getD_eq_getD_getElem?, hm]; rfl
    rw [hget]; simp [isStrictSortedLt, allRangeSeq, allRangeSeq.go]
  | some ys =>
    have hget : (m.outAdj.getD x {}).getD r #[] = ys := by
      rw [Std.HashMap.getD_eq_getD_getElem?, hm]; rfl
    rw [hget]
    have hnx := hnodes x hx
    have hpair := List.all_eq_true.mp hnx.1.2 (r, ys)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hm)
    exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hpair).1).1

theorem adjConsistent_in_sorted {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) (r : IRI) {x : Nat} (hx : x < m.numNodes) :
    isStrictSortedLt (m.inNeighbors r x) m.numNodes = true := by
  unfold checkAdjConsistent at hadj
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allRangePar_iff] at hadj
  obtain ⟨⟨⟨_, _⟩, _⟩, hnodes⟩ := hadj
  unfold CBCanonicalModel.inNeighbors
  cases hm : (m.inAdj.getD x {})[r]? with
  | none =>
    have hget : (m.inAdj.getD x {}).getD r #[] = #[] := by
      rw [Std.HashMap.getD_eq_getD_getElem?, hm]; rfl
    rw [hget]; simp [isStrictSortedLt, allRangeSeq, allRangeSeq.go]
  | some ys =>
    have hget : (m.inAdj.getD x {}).getD r #[] = ys := by
      rw [Std.HashMap.getD_eq_getD_getElem?, hm]; rfl
    rw [hget]
    have hnx := hnodes x hx
    have hpair := List.all_eq_true.mp hnx.2 (r, ys)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hm)
    exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hpair).1).1

theorem adjConsistent_cls_mem {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) {c : IRI} {x : Nat}
    (hx : x < m.numNodes) (hct : (m.nodeClasses.getD x {}).contains c = true) :
    x ∈ (m.clsNodes.getD c #[]).toList := by
  unfold checkAdjConsistent at hadj
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allRangePar_iff] at hadj
  have hnx := (hadj.2 x hx).1.1
  have hmem : c ∈ (m.nodeClasses.getD x {}).toList :=
    Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hct)
  exact binSearchContains_mem (List.all_eq_true.mp hnx c hmem)

theorem adjConsistent_roleOut_mem {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) {r : IRI} {x y : Nat}
    (hx : x < m.numNodes) (hy : (m.outNeighbors r x).contains y = true) :
    x ∈ (m.roleOutNodes.getD r #[]).toList := by
  unfold checkAdjConsistent at hadj
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allRangePar_iff] at hadj
  obtain ⟨ys, hmem, hyin⟩ := mem_toList_of_getD hy
  have hnx := (hadj.2 x hx).1.2
  have hpair := List.all_eq_true.mp hnx (r, ys) hmem
  have hor := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hpair).1).2
  cases hemp : ys.isEmpty with
  | true =>
    have hsz : ys.size = 0 := by simpa [Array.isEmpty] using hemp
    have : ys.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz)
    rw [this] at hyin; cases hyin
  | false =>
    simp only [hemp, Bool.false_or] at hor
    exact binSearchContains_mem hor

theorem adjConsistent_roleIn_mem {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) {r : IRI} {x y : Nat}
    (hx : x < m.numNodes) (hy : (m.inNeighbors r x).contains y = true) :
    x ∈ (m.roleInNodes.getD r #[]).toList := by
  unfold checkAdjConsistent at hadj
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allRangePar_iff] at hadj
  obtain ⟨ys, hmem, hyin⟩ := mem_toList_of_getD hy
  have hnx := (hadj.2 x hx).2
  have hpair := List.all_eq_true.mp hnx (r, ys) hmem
  have hor := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hpair).1).2
  cases hemp : ys.isEmpty with
  | true =>
    have hsz : ys.size = 0 := by simpa [Array.isEmpty] using hemp
    have : ys.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz)
    rw [this] at hyin; cases hyin
  | false =>
    simp only [hemp, Bool.false_or] at hor
    exact binSearchContains_mem hor

/-- Neighbors of `x` along oriented property `r` (returns `none` for `topObjectProperty`,
    which ranges over all `0 .. m.numNodes - 1`). -/
def CBCanonicalModel.neighbors? (m : CBCanonicalModel) (r : ObjectProperty) (x : Nat) :
    Option (Array Nat) :=
  match r with
  | .named p =>
    if p == topObjectProperty then none
    else if p == bottomObjectProperty then some #[]
    else some (m.outNeighbors p x)
  | .inverse p =>
    if p == topObjectProperty then none
    else if p == bottomObjectProperty then some #[]
    else some (m.inNeighbors p x)

theorem neighbors?_spec {dm : DatatypeMap} {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) (hne : 0 < m.numNodes)
    (r : ObjectProperty) (x : Fin m.numNodes) :
    match m.neighbors? r x.val with
    | none => ∀ y : Fin m.numNodes, objectHolds (m.toInterpretation dm hne) r x y
    | some ys =>
      isStrictSortedLt ys m.numNodes = true ∧
      ∀ y : Fin m.numNodes, objectHolds (m.toInterpretation dm hne) r x y ↔ y.val ∈ ys.toList := by
  cases r with
  | named p =>
    unfold CBCanonicalModel.neighbors?
    by_cases ht : p = topObjectProperty
    · subst ht; simp [objectHolds, CBCanonicalModel.toInterpretation, CBCanonicalModel.hasNamedEdge]
    · by_cases hb : p = bottomObjectProperty
      · subst hb
        have hne' : (bottomObjectProperty == topObjectProperty) = false := by decide
        simp [hne', isStrictSortedLt, allRangeSeq, allRangeSeq.go, objectHolds,
              CBCanonicalModel.toInterpretation, CBCanonicalModel.hasNamedEdge]
      · have hnt : (p == topObjectProperty) = false := beq_false_of_ne ht
        have hnb : (p == bottomObjectProperty) = false := beq_false_of_ne hb
        simp only [hnt, hnb, Bool.false_eq_true, ↓reduceIte]
        refine ⟨adjConsistent_out_sorted hadj p x.isLt, fun y => ?_⟩
        simp only [objectHolds, CBCanonicalModel.toInterpretation, CBCanonicalModel.hasNamedEdge,
          hnt, hnb, Bool.false_eq_true, ↓reduceIte, array_contains_iff']
  | inverse p =>
    unfold CBCanonicalModel.neighbors?
    by_cases ht : p = topObjectProperty
    · subst ht; simp [objectHolds, CBCanonicalModel.toInterpretation, CBCanonicalModel.hasNamedEdge]
    · by_cases hb : p = bottomObjectProperty
      · subst hb
        have hne' : (bottomObjectProperty == topObjectProperty) = false := by decide
        simp [hne', isStrictSortedLt, allRangeSeq, allRangeSeq.go, objectHolds,
              CBCanonicalModel.toInterpretation, CBCanonicalModel.hasNamedEdge]
      · have hnt : (p == topObjectProperty) = false := beq_false_of_ne ht
        have hnb : (p == bottomObjectProperty) = false := beq_false_of_ne hb
        simp only [hnt, hnb, Bool.false_eq_true, ↓reduceIte]
        refine ⟨adjConsistent_in_sorted hadj p x.isLt, fun y => ?_⟩
        simp only [objectHolds, CBCanonicalModel.toInterpretation, CBCanonicalModel.hasNamedEdge,
          hnt, hnb, Bool.false_eq_true, ↓reduceIte]
        rw [← adjConsistent_in_iff hadj p x.isLt y.isLt, array_contains_iff']

/-- Count elements of `xs` for which `p y = some true`, returning `none` if any returns `none`. -/
def countOptArray (xs : Array Nat) (p : Nat → Option Bool) : Option Nat :=
  xs.foldl (fun acc y =>
    match acc, p y with
    | some cnt, some true => some (cnt + 1)
    | some cnt, some false => some cnt
    | _, _ => none) (some 0)

/-- Count `y ∈ [0, n)` for which `p y = some true`. -/
def countOptRange (n : Nat) (p : Nat → Option Bool) : Option Nat :=
  let rec go (i fuel acc : Nat) : Option Nat :=
    match fuel with
    | 0 => some acc
    | k + 1 =>
      match p i with
      | some true => go (i + 1) k (acc + 1)
      | some false => go (i + 1) k acc
      | none => none
  go 0 n 0

/-- Exact 2-valued evaluator for Horn-$\mathcal{SHIQ}$ `ClassExpr`s on `CBCanonicalModel`.
    Returns `none` on unsupported constructors (nominals, data expressions). -/
def evalClassExpr (m : CBCanonicalModel) (x : Nat) : ClassExpr → Option Bool
  | .named c => some (m.hasCls c x)
  | .complement c => (evalClassExpr m x c).map (! ·)
  | .intersection a b =>
    match evalClassExpr m x a with
    | some false => some false
    | some true => evalClassExpr m x b
    | none => none
  | .union a b =>
    match evalClassExpr m x a with
    | some true => some true
    | some false => evalClassExpr m x b
    | none => none
  | .objectSome r f =>
    match m.neighbors? r x with
    | some ys =>
      ys.foldl (fun acc y =>
        match acc with
        | some true => some true
        | some false => evalClassExpr m y f
        | none => none) (some false)
    | none =>
      (countOptRange m.numNodes (fun y => evalClassExpr m y f)).map (· ≥ 1)
  | .objectAll r f =>
    match m.neighbors? r x with
    | some ys =>
      ys.foldl (fun acc y =>
        match acc with
        | some false => some false
        | some true => evalClassExpr m y f
        | none => none) (some true)
    | none =>
      (countOptRange m.numNodes (fun y => evalClassExpr m y f)).map (· == m.numNodes)
  | .objectSelf r => some (m.hasObjEdge r x x)
  | .objectMin n r f =>
    match m.neighbors? r x with
    | some ys => (countOptArray ys (fun y => evalClassExpr m y f)).map (· ≥ n)
    | none => (countOptRange m.numNodes (fun y => evalClassExpr m y f)).map (· ≥ n)
  | .objectMax n r f =>
    match m.neighbors? r x with
    | some ys => (countOptArray ys (fun y => evalClassExpr m y f)).map (· ≤ n)
    | none => (countOptRange m.numNodes (fun y => evalClassExpr m y f)).map (· ≤ n)
  | .objectExact n r f =>
    match m.neighbors? r x with
    | some ys => (countOptArray ys (fun y => evalClassExpr m y f)).map (· == n)
    | none => (countOptRange m.numNodes (fun y => evalClassExpr m y f)).map (· == n)
  | _ => none

/-! ### 3. Soundness Proofs for `evalClassExpr` -/

private theorem foldl_or_opt {ys : List Nat} {p : Nat → Option Bool} {b : Bool} :
    ∀ {init : Bool},
      ys.foldl (fun acc y =>
        match acc with
        | some true => some true
        | some false => p y
        | none => none) (some init) = some b →
      (∀ y ∈ ys, ∀ v, p y = some v → True) →
      (b = true ↔ init = true ∨ ∃ y ∈ ys, p y = some true) ∧
      (b = false → init = false ∧ ∀ y ∈ ys, p y = some false) := by
  induction ys with
  | nil =>
    intro init h _
    have := Option.some.inj h; subst this
    cases init <;> simp
  | cons y tl ih =>
    intro init h _
    simp only [List.foldl_cons] at h
    cases init with
    | true =>
      have h' : tl.foldl (fun acc y => match acc with | some true => some true | some false => p y | none => none)
          (some true) = some b := h
      have hres := ih h' (fun _ _ _ _ => trivial)
      constructor
      · simp [hres.1]
      · intro hbf; have := (hres.2 hbf).1; cases this
    | false =>
      cases hpy : p y with
      | none =>
        rw [hpy] at h
        have hnone : ∀ (ls : List Nat), ls.foldl (fun acc y =>
            match acc with | some true => some true | some false => p y | none => none) none = none := by
          intro ls; induction ls with | nil => rfl | cons _ _ ih' => exact ih'
        rw [hnone] at h; cases h
      | some v =>
        rw [hpy] at h
        have hres := ih h (fun _ _ _ _ => trivial)
        cases v with
        | true =>
          constructor
          · constructor
            · intro _; exact Or.inr ⟨y, List.mem_cons_self .., hpy⟩
            · intro _; exact hres.1.mpr (Or.inl rfl)
          · intro hbf; have := (hres.2 hbf).1; cases this
        | false =>
          constructor
          · rw [hres.1]; simp [hpy]
          · intro hbf
            obtain ⟨_, htl⟩ := hres.2 hbf
            refine ⟨rfl, fun z hz => ?_⟩
            rcases List.mem_cons.mp hz with rfl | hmem
            · exact hpy
            · exact htl z hmem

private theorem foldl_and_opt {ys : List Nat} {p : Nat → Option Bool} {b : Bool} :
    ∀ {init : Bool},
      ys.foldl (fun acc y =>
        match acc with
        | some false => some false
        | some true => p y
        | none => none) (some init) = some b →
      (b = true → init = true ∧ ∀ y ∈ ys, p y = some true) ∧
      (b = false → init = false ∨ ∃ y ∈ ys, p y = some false) := by
  induction ys with
  | nil =>
    intro init h
    have := Option.some.inj h; subst this
    cases init <;> simp
  | cons y tl ih =>
    intro init h
    simp only [List.foldl_cons] at h
    cases init with
    | false =>
      have hres := ih h
      constructor
      · intro hbt; have := (hres.1 hbt).1; cases this
      · intro _; exact Or.inl rfl
    | true =>
      cases hpy : p y with
      | none =>
        rw [hpy] at h
        have hnone : ∀ (ls : List Nat), ls.foldl (fun acc y =>
            match acc with | some false => some false | some true => p y | none => none) none = none := by
          intro ls; induction ls with | nil => rfl | cons _ _ ih' => exact ih'
        rw [hnone] at h; cases h
      | some v =>
        rw [hpy] at h
        have hres := ih h
        cases v with
        | false =>
          constructor
          · intro hbt; have := (hres.1 hbt).1; cases this
          · intro _; exact Or.inr ⟨y, List.mem_cons_self .., hpy⟩
        | true =>
          constructor
          · intro hbt
            obtain ⟨_, htl⟩ := hres.1 hbt
            refine ⟨rfl, fun z hz => ?_⟩
            rcases List.mem_cons.mp hz with rfl | hmem
            · exact hpy
            · exact htl z hmem
          · intro hbf
            rcases hres.2 hbf with h | ⟨z, hz, hpz⟩
            · cases h
            · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hpz⟩

private theorem foldl_count_list {ys : List Nat} {p : Nat → Option Bool} :
    ∀ {init cnt : Nat},
      ys.foldl (fun acc y =>
        match acc, p y with
        | some c, some true => some (c + 1)
        | some c, some false => some c
        | _, _ => none) (some init) = some cnt →
      (∀ y ∈ ys, ∃ v, p y = some v) ∧
      cnt = init + (ys.filter fun y => p y == some true).length := by
  induction ys with
  | nil =>
    intro init cnt h
    have := Option.some.inj h; subst this
    exact ⟨(fun _ h => nomatch h), by simp⟩
  | cons y tl ih =>
    intro init cnt h
    simp only [List.foldl_cons] at h
    cases hpy : p y with
    | none =>
      rw [hpy] at h
      have hnone : ∀ (ls : List Nat), ls.foldl (fun acc y =>
          match acc, p y with
          | some c, some true => some (c + 1)
          | some c, some false => some c
          | _, _ => none) none = none := by
        intro ls; induction ls with | nil => rfl | cons _ _ ih' => exact ih'
      rw [hnone] at h; cases h
    | some v =>
      rw [hpy] at h
      cases v with
      | true =>
        obtain ⟨htl, hcnt⟩ := ih h
        refine ⟨fun z hz => ?_, ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hmem
          · exact ⟨true, hpy⟩
          · exact htl z hmem
        · simp [hpy]; omega
      | false =>
        obtain ⟨htl, hcnt⟩ := ih h
        refine ⟨fun z hz => ?_, ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hmem
          · exact ⟨false, hpy⟩
          · exact htl z hmem
        · simp [hpy]; omega

private theorem countOptRange_go_spec {p : Nat → Option Bool} :
    ∀ {i fuel acc cnt : Nat},
      countOptRange.go p i fuel acc = some cnt →
      (∀ y, i ≤ y → y < i + fuel → ∃ v, p y = some v) ∧
      cnt = acc + ((List.range fuel).filter fun k => p (i + k) == some true).length := by
  intro i fuel
  induction fuel generalizing i with
  | zero =>
    intro acc cnt h
    simp only [countOptRange.go] at h
    have := Option.some.inj h; subst this
    exact ⟨fun _ h1 h2 => by omega, by simp⟩
  | succ k ih =>
    intro acc cnt h
    simp only [countOptRange.go] at h
    cases hpi : p i with
    | none => rw [hpi] at h; cases h
    | some v =>
      rw [hpi] at h
      have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
        rw [List.range_succ_eq_map]
      have hmap : ((List.range k).map (· + 1)).filter (fun j => p (i + j) == some true) =
          ((List.range k).filter (fun j => p (i + 1 + j) == some true)).map (· + 1) := by
        rw [List.filter_map]
        have hfun : (fun j => p (i + j) == some true) ∘ (· + 1) =
            (fun j => p (i + 1 + j) == some true) := by
          funext j; simp only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1 j]
        rw [hfun]
      cases v with
      | true =>
        obtain ⟨htl, hcnt⟩ := ih h
        refine ⟨fun y h1 h2 => ?_, ?_⟩
        · by_cases heq : y = i
          · subst heq; exact ⟨true, hpi⟩
          · exact htl y (by omega) (by omega)
        · have h0t : (p (i + 0) == some true) = true := by simp [hpi]
          simp only [hrange, List.filter_cons, h0t, ↓reduceIte, List.length_cons, hmap, List.length_map]
          omega
      | false =>
        obtain ⟨htl, hcnt⟩ := ih h
        refine ⟨fun y h1 h2 => ?_, ?_⟩
        · by_cases heq : y = i
          · subst heq; exact ⟨false, hpi⟩
          · exact htl y (by omega) (by omega)
        · have h0f : (p (i + 0) == some true) = false := by simp [hpi]
          simp only [hrange, List.filter_cons, h0f, Bool.false_eq_true, ↓reduceIte, hmap, List.length_map]
          omega

private theorem nodup_filter' {α : Type} {xs : List α} (p : α → Bool) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    obtain ⟨hanot, htl⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun hm => hanot (List.mem_filter.mp hm).1, ih htl⟩
    · exact ih htl

theorem nodup_map_inj' {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {xs : List α} (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    obtain ⟨hanot, htl⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih htl⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    exact hanot (hinj b a hfb ▸ hb)

theorem nodup_of_map' {α β : Type} (f : α → β) {xs : List α} (h : (xs.map f).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    obtain ⟨hanot, htl⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => hanot (List.mem_map_of_mem hm), ih htl⟩

private theorem nodup_take' {α : Type} {xs : List α} (n : Nat) (h : xs.Nodup) :
    (xs.take n).Nodup := by
  induction xs generalizing n with
  | nil => simp
  | cons a tl ih =>
    cases n with
    | zero => simp
    | succ k =>
      obtain ⟨hanot, htl⟩ := List.nodup_cons.mp h
      exact List.nodup_cons.mpr ⟨fun hm => hanot (List.mem_of_mem_take hm), ih k htl⟩

private def listToFins (num : Nat) : (ls : List Nat) → (∀ y ∈ ls, y < num) → List (Fin num)
  | [], _ => []
  | y :: tl, h =>
    ⟨y, h y (List.mem_cons_self ..)⟩ ::
      listToFins num tl (fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem listToFins_length (num : Nat) (ls : List Nat) (h : ∀ y ∈ ls, y < num) :
    (listToFins num ls h).length = ls.length := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => simp [listToFins, ih]

private theorem listToFins_map_val (num : Nat) (ls : List Nat) (h : ∀ y ∈ ls, y < num) :
    (listToFins num ls h).map Fin.val = ls := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => simp [listToFins, ih]

private theorem filter_length_eq_imp {α : Type} {ls : List α} {p : α → Bool}
    (hlen : (ls.filter p).length = ls.length) : ∀ x ∈ ls, p x = true := by
  induction ls with
  | nil => intro _ h; cases h
  | cons a tl ih =>
    simp only [List.filter_cons] at hlen
    have hle : (tl.filter p).length ≤ tl.length := List.length_filter_le p tl
    cases hpa : p a with
    | false =>
      simp only [hpa, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
      omega
    | true =>
      simp only [hpa, ↓reduceIte, List.length_cons] at hlen
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hpa
      · exact ih (by omega) x hmem

private theorem atLeast_iff_filter_length {n num : Nat} {ys : List Nat}
    (hnodup : ys.Nodup) (hlt : ∀ y ∈ ys, y < num)
    {P : Fin num → Prop} {p : Nat → Bool}
    (hiff : ∀ y : Fin num, P y ↔ y.val ∈ ys ∧ p y.val = true) :
    AtLeast n P ↔ n ≤ (ys.filter p).length := by
  let filtered := ys.filter p
  have hfnodup : filtered.Nodup := nodup_filter' p hnodup
  have hfsub : ∀ y ∈ filtered, y < num := fun y hy => hlt y (List.mem_filter.mp hy).1
  constructor
  · rintro ⟨xs, hlen, hnd, hP⟩
    have hsub : ∀ x ∈ xs.map Fin.val, x ∈ filtered := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have ⟨hym, hyp⟩ := (hiff y).mp (hP y hy)
      exact List.mem_filter.mpr ⟨hym, hyp⟩
    have hnd_map : (xs.map Fin.val).Nodup :=
      nodup_map_inj' (fun _ _ h => Fin.ext h) hnd
    have hle : (xs.map Fin.val).length ≤ filtered.length := by
      have hcard : ∀ (as bs : List Nat), as.Nodup → (∀ a ∈ as, a ∈ bs) → as.length ≤ bs.length := by
        intro as
        induction as with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons a rest ih =>
          intro bs hnda hsub'
          obtain ⟨hanot, hndr⟩ := List.nodup_cons.mp hnda
          have haIn : a ∈ bs := hsub' a (List.mem_cons_self ..)
          have hrest : ∀ x ∈ rest, x ∈ bs.erase a := by
            intro x hx
            have hne : x ≠ a := fun he => hanot (he ▸ hx)
            exact (List.mem_erase_of_ne hne).mpr (hsub' x (List.mem_cons_of_mem _ hx))
          have hlen_r := ih (bs.erase a) hndr hrest
          have hlen_e : (bs.erase a).length + 1 = bs.length := by
            rw [List.length_erase_of_mem haIn]
            have hpos : 0 < bs.length := List.length_pos_of_mem haIn
            omega
          simp only [List.length_cons]; omega
      exact hcard _ _ hnd_map hsub
    simpa [hlen] using hle
  · intro hle
    let taken := filtered.take n
    have htlen : taken.length = n := by
      simp only [taken, List.length_take]; exact Nat.min_eq_left hle
    have htnodup : taken.Nodup := nodup_take' n hfnodup
    have htsub : ∀ y ∈ taken, y ∈ filtered := fun y hy => List.mem_of_mem_take hy
    let fins := listToFins num taken (fun y hy => hfsub y (htsub y hy))
    refine ⟨fins, by rw [listToFins_length, htlen], ?_, ?_⟩
    · have hmap := listToFins_map_val num taken (fun y hy => hfsub y (htsub y hy))
      have : (fins.map Fin.val).Nodup := hmap ▸ htnodup
      exact nodup_of_map' Fin.val this
    · intro x hx
      have hxv : x.val ∈ taken := by
        have hmap := listToFins_map_val num taken (fun y hy => hfsub y (htsub y hy))
        rw [← hmap]; exact List.mem_map_of_mem hx
      have ⟨hym, hyp⟩ := List.mem_filter.mp (htsub x.val hxv)
      exact (hiff x).mpr ⟨hym, hyp⟩

/-- Exact correspondence between `evalClassExpr m x e = some b` and OWL 2 Direct Semantics
    `classHolds (m.toInterpretation dm hne) x e`. -/
theorem evalClassExpr_iff (dm : DatatypeMap) {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) (hne : 0 < m.numNodes) :
    ∀ (e : ClassExpr) (x : Fin m.numNodes) (b : Bool),
      evalClassExpr m x.val e = some b →
      (b = true ↔ classHolds (m.toInterpretation dm hne) x e)
  | .named c, x, b, he => by
    simp only [evalClassExpr, Option.some.injEq] at he
    subst he; simp [classHolds, CBCanonicalModel.toInterpretation]
  | .complement c, x, b, he => by
    simp only [evalClassExpr, Option.map_eq_some_iff] at he
    obtain ⟨v, hv, rfl⟩ := he
    have ih := evalClassExpr_iff dm hadj hne c x v hv
    simp only [classHolds, Bool.not_eq_true']
    cases v <;> simp at ih ⊢ <;> exact ih
  | .intersection e1 e2, x, b, he => by
    simp only [evalClassExpr] at he
    cases h1 : evalClassExpr m x.val e1 with
    | none => rw [h1] at he; cases he
    | some v1 =>
      rw [h1] at he
      have ih1 := evalClassExpr_iff dm hadj hne e1 x v1 h1
      cases v1 with
      | false =>
        cases he; simp only [Bool.false_eq_true, false_iff, classHolds]
        intro ⟨h1', _⟩; exact Bool.false_ne_true (ih1.mpr h1')
      | true =>
        have ih2 := evalClassExpr_iff dm hadj hne e2 x b he
        simp only [classHolds]
        exact ⟨fun hb => ⟨ih1.mp rfl, ih2.mp hb⟩, fun ⟨_, h2'⟩ => ih2.mpr h2'⟩
  | .union e1 e2, x, b, he => by
    simp only [evalClassExpr] at he
    cases h1 : evalClassExpr m x.val e1 with
    | none => rw [h1] at he; cases he
    | some v1 =>
      rw [h1] at he
      have ih1 := evalClassExpr_iff dm hadj hne e1 x v1 h1
      cases v1 with
      | true =>
        cases he; simp only [true_iff, classHolds]
        exact Or.inl (ih1.mp rfl)
      | false =>
        have ih2 := evalClassExpr_iff dm hadj hne e2 x b he
        simp only [classHolds]
        exact ⟨fun hb => Or.inr (ih2.mp hb),
               fun h => h.elim (fun h1' => absurd (ih1.mpr h1') Bool.false_ne_true) ih2.mpr⟩
  | .objectSome r f, x, b, he => by
    simp only [evalClassExpr] at he
    have hnb := neighbors?_spec (dm := dm) hadj hne r x
    cases hnr : m.neighbors? r x.val with
    | some ys =>
      rw [hnr] at he hnb; dsimp only at he
      obtain ⟨hsort, hiff⟩ := hnb
      rw [← Array.foldl_toList] at he
      obtain ⟨hbt, hbf⟩ := foldl_or_opt he (fun _ _ _ _ => trivial)
      simp only [classHolds]
      constructor
      · intro hb
        rcases hbt.mp hb with h | ⟨y, hy, hpy⟩
        · cases h
        · let yf : Fin m.numNodes := ⟨y, strictSorted_lt_of_mem hsort hy⟩
          exact ⟨yf, (hiff yf).mpr hy, (evalClassExpr_iff dm hadj hne f yf true hpy).mp rfl⟩
      · rintro ⟨y, hry, hyf⟩
        apply Classical.byContradiction; intro hnot
        have hbf' : b = false := by cases b <;> simp_all
        have hpy := (hbf hbf').2 y.val ((hiff y).mp hry)
        exact Bool.false_ne_true ((evalClassExpr_iff dm hadj hne f y false hpy).mpr hyf)
    | none =>
      rw [hnr] at he hnb; dsimp only at he
      simp only [Option.map_eq_some_iff] at he
      obtain ⟨cnt, hcnt, rfl⟩ := he
      obtain ⟨hdef, hlen⟩ := countOptRange_go_spec hcnt
      simp only [Nat.zero_add] at hlen
      have hge := atLeast_iff_filter_length (n := 1) (num := m.numNodes) (ys := List.range m.numNodes)
        List.nodup_range (fun y hy => List.mem_range.mp hy)
        (P := fun y => objectHolds (m.toInterpretation dm hne) r x y ∧
                       classHolds (m.toInterpretation dm hne) y f)
        (p := fun y => evalClassExpr m y f == some true) (fun y => by
          obtain ⟨v, hv⟩ := hdef y.val (Nat.zero_le _) (by simp [y.isLt])
          have ih := evalClassExpr_iff dm hadj hne f y v hv
          simp only [hnb y, true_and, List.mem_range, y.isLt, hv, beq_iff_eq, Option.some.injEq]
          exact ih.symm)
      simp only [classHolds, decide_eq_true_eq, hlen]
      constructor
      · intro h
        obtain ⟨xs, hl, _, hp⟩ := hge.mpr (by omega)
        cases xs with
        | nil => simp at hl
        | cons y _ => exact ⟨y, hp y (List.mem_cons_self ..)⟩
      · rintro ⟨y, hy⟩
        have h1 : 1 ≤ (List.filter (fun k => evalClassExpr m k f == some true) (List.range m.numNodes)).length :=
          hge.mp ⟨[(y : Fin m.numNodes)], rfl, List.pairwise_singleton _ _, fun z hz => (List.mem_singleton.mp hz) ▸ hy⟩
        omega
  | .objectAll r f, x, b, he => by
    simp only [evalClassExpr] at he
    have hnb := neighbors?_spec (dm := dm) hadj hne r x
    cases hnr : m.neighbors? r x.val with
    | some ys =>
      rw [hnr] at he hnb; dsimp only at he
      obtain ⟨hsort, hiff⟩ := hnb
      rw [← Array.foldl_toList] at he
      obtain ⟨hbt, hbf⟩ := foldl_and_opt he
      simp only [classHolds]
      constructor
      · intro hb y hry
        have hpy := (hbt hb).2 y.val ((hiff y).mp hry)
        exact (evalClassExpr_iff dm hadj hne f y true hpy).mp rfl
      · intro hall
        apply Classical.byContradiction; intro hnot
        have hbf' : b = false := by cases b <;> simp_all
        rcases hbf hbf' with h | ⟨y, hy, hpy⟩
        · cases h
        · let yf : Fin m.numNodes := ⟨y, strictSorted_lt_of_mem hsort hy⟩
          have hyf := hall yf ((hiff yf).mpr hy)
          exact Bool.false_ne_true ((evalClassExpr_iff dm hadj hne f yf false hpy).mpr hyf)
    | none =>
      rw [hnr] at he hnb
      simp only [Option.map_eq_some_iff] at he
      obtain ⟨cnt, hcnt, rfl⟩ := he
      obtain ⟨hdef, hlen⟩ := countOptRange_go_spec hcnt
      simp only [Nat.zero_add] at hlen
      simp only [classHolds, beq_iff_eq, hlen]
      constructor
      · intro hfull y _
        have hall_eq : ((List.range m.numNodes).filter (fun k => evalClassExpr m k f == some true)).length =
            (List.range m.numNodes).length := by rw [hfull, List.length_range]
        have hpred := filter_length_eq_imp hall_eq y.val (List.mem_range.mpr y.isLt)
        exact (evalClassExpr_iff dm hadj hne f y true (beq_iff_eq.mp hpred)).mp rfl
      · intro hall
        have hallp : ∀ k ∈ List.range m.numNodes, (evalClassExpr m k f == some true) = true := by
          intro k hk
          have hklt := List.mem_range.mp hk
          obtain ⟨v, hv⟩ := hdef k (Nat.zero_le _) (by simpa using hklt)
          have htrue := (evalClassExpr_iff dm hadj hne f ⟨k, hklt⟩ v hv).mpr (hall ⟨k, hklt⟩ (hnb ⟨k, hklt⟩))
          rw [hv, htrue]; rfl
        rw [List.filter_eq_self.mpr hallp, List.length_range]
  | .objectSelf r, x, b, he => by
    simp only [evalClassExpr, Option.some.injEq] at he
    subst he
    cases r <;> simp [classHolds, objectHolds, CBCanonicalModel.toInterpretation, CBCanonicalModel.hasObjEdge]
  | .objectMin n r f, x, b, he => by
    simp only [evalClassExpr] at he
    have hnb := neighbors?_spec (dm := dm) hadj hne r x
    cases hnr : m.neighbors? r x.val with
    | some ys =>
      rw [hnr] at he hnb
      obtain ⟨hsort, hiff⟩ := hnb
      simp only [Option.map_eq_some_iff, countOptArray, ← Array.foldl_toList] at he
      obtain ⟨cnt, hcnt, rfl⟩ := he
      obtain ⟨hdef, hlen⟩ := foldl_count_list hcnt
      simp only [Nat.zero_add] at hlen
      simp only [classHolds, decide_eq_true_eq, hlen]
      exact (atLeast_iff_filter_length (strictSorted_nodup hsort)
        (fun y hy => strictSorted_lt_of_mem hsort hy) (fun y => by
          constructor
          · intro ⟨hry, hyf⟩
            have hyin := (hiff y).mp hry
            obtain ⟨v, hv⟩ := hdef y.val hyin
            have hvt := (evalClassExpr_iff dm hadj hne f y v hv).mpr hyf
            exact ⟨hyin, by rw [hv, hvt]; rfl⟩
          · intro ⟨hyin, hpy⟩
            exact ⟨(hiff y).mpr hyin, (evalClassExpr_iff dm hadj hne f y true (beq_iff_eq.mp hpy)).mp rfl⟩)).symm
    | none =>
      rw [hnr] at he hnb
      simp only [Option.map_eq_some_iff] at he
      obtain ⟨cnt, hcnt, rfl⟩ := he
      obtain ⟨hdef, hlen⟩ := countOptRange_go_spec hcnt
      simp only [Nat.zero_add] at hlen
      simp only [classHolds, decide_eq_true_eq, hlen]
      exact (atLeast_iff_filter_length List.nodup_range (fun y hy => List.mem_range.mp hy) (fun y => by
        obtain ⟨v, hv⟩ := hdef y.val (Nat.zero_le _) (by simp [y.isLt])
        have ih := evalClassExpr_iff dm hadj hne f y v hv
        simp only [hnb y, true_and, List.mem_range, y.isLt, hv, beq_iff_eq, Option.some.injEq]
        exact ih.symm)).symm
  | .objectMax n r f, x, b, he => by
    simp only [evalClassExpr] at he
    have hnb := neighbors?_spec (dm := dm) hadj hne r x
    cases hnr : m.neighbors? r x.val with
    | some ys =>
      rw [hnr] at he hnb
      obtain ⟨hsort, hiff⟩ := hnb
      simp only [Option.map_eq_some_iff, countOptArray, ← Array.foldl_toList] at he
      obtain ⟨cnt, hcnt, rfl⟩ := he
      obtain ⟨hdef, hlen⟩ := foldl_count_list hcnt
      simp only [Nat.zero_add] at hlen
      have hge := atLeast_iff_filter_length (n := n + 1) (strictSorted_nodup hsort)
        (fun y hy => strictSorted_lt_of_mem hsort hy) (P := fun y => objectHolds (m.toInterpretation dm hne) r x y ∧
          classHolds (m.toInterpretation dm hne) y f)
        (p := fun y => evalClassExpr m y f == some true) (fun y => by
          constructor
          · intro ⟨hry, hyf⟩
            have hyin := (hiff y).mp hry
            obtain ⟨v, hv⟩ := hdef y.val hyin
            have hvt := (evalClassExpr_iff dm hadj hne f y v hv).mpr hyf
            exact ⟨hyin, by rw [hv, hvt]; rfl⟩
          · intro ⟨hyin, hpy⟩
            exact ⟨(hiff y).mpr hyin, (evalClassExpr_iff dm hadj hne f y true (beq_iff_eq.mp hpy)).mp rfl⟩)
      simp only [classHolds, decide_eq_true_eq, hlen]
      constructor
      · intro h hgt; have := hge.mp hgt; omega
      · intro hnot
        exact Nat.le_of_not_lt fun hlt => hnot (hge.mpr hlt)
    | none =>
      rw [hnr] at he hnb
      simp only [Option.map_eq_some_iff] at he
      obtain ⟨cnt, hcnt, rfl⟩ := he
      obtain ⟨hdef, hlen⟩ := countOptRange_go_spec hcnt
      simp only [Nat.zero_add] at hlen
      have hge := atLeast_iff_filter_length (n := n + 1) List.nodup_range (fun y hy => List.mem_range.mp hy)
        (P := fun y => objectHolds (m.toInterpretation dm hne) r x y ∧
          classHolds (m.toInterpretation dm hne) y f)
        (p := fun y => evalClassExpr m y f == some true) (fun y => by
          obtain ⟨v, hv⟩ := hdef y.val (Nat.zero_le _) (by simp [y.isLt])
          have ih := evalClassExpr_iff dm hadj hne f y v hv
          simp only [hnb y, true_and, List.mem_range, y.isLt, hv, beq_iff_eq, Option.some.injEq]
          exact ih.symm)
      simp only [classHolds, decide_eq_true_eq, hlen]
      constructor
      · intro h hgt; have := hge.mp hgt; omega
      · intro hnot
        exact Nat.le_of_not_lt fun hlt => hnot (hge.mpr hlt)
  | .objectExact n r f, x, b, he => by
    simp only [evalClassExpr] at he
    have hnb := neighbors?_spec (dm := dm) hadj hne r x
    cases hnr : m.neighbors? r x.val with
    | some ys =>
      rw [hnr] at he hnb
      obtain ⟨hsort, hiff⟩ := hnb
      simp only [Option.map_eq_some_iff, countOptArray, ← Array.foldl_toList] at he
      obtain ⟨cnt, hcnt, rfl⟩ := he
      obtain ⟨hdef, hlen⟩ := foldl_count_list hcnt
      simp only [Nat.zero_add] at hlen
      have hgeN := atLeast_iff_filter_length (n := n) (strictSorted_nodup hsort)
        (fun y hy => strictSorted_lt_of_mem hsort hy) (P := fun y => objectHolds (m.toInterpretation dm hne) r x y ∧
          classHolds (m.toInterpretation dm hne) y f)
        (p := fun y => evalClassExpr m y f == some true) (fun y => by
          constructor
          · intro ⟨hry, hyf⟩
            have hyin := (hiff y).mp hry
            obtain ⟨v, hv⟩ := hdef y.val hyin
            have hvt := (evalClassExpr_iff dm hadj hne f y v hv).mpr hyf
            exact ⟨hyin, by rw [hv, hvt]; rfl⟩
          · intro ⟨hyin, hpy⟩
            exact ⟨(hiff y).mpr hyin, (evalClassExpr_iff dm hadj hne f y true (beq_iff_eq.mp hpy)).mp rfl⟩)
      have hgeS := atLeast_iff_filter_length (n := n + 1) (strictSorted_nodup hsort)
        (fun y hy => strictSorted_lt_of_mem hsort hy) (P := fun y => objectHolds (m.toInterpretation dm hne) r x y ∧
          classHolds (m.toInterpretation dm hne) y f)
        (p := fun y => evalClassExpr m y f == some true) (fun y => by
          constructor
          · intro ⟨hry, hyf⟩
            have hyin := (hiff y).mp hry
            obtain ⟨v, hv⟩ := hdef y.val hyin
            have hvt := (evalClassExpr_iff dm hadj hne f y v hv).mpr hyf
            exact ⟨hyin, by rw [hv, hvt]; rfl⟩
          · intro ⟨hyin, hpy⟩
            exact ⟨(hiff y).mpr hyin, (evalClassExpr_iff dm hadj hne f y true (beq_iff_eq.mp hpy)).mp rfl⟩)
      simp only [classHolds, Exactly, beq_iff_eq, hlen]
      constructor
      · intro h
        exact ⟨hgeN.mpr (by omega), fun hgt => by have := hgeS.mp hgt; omega⟩
      · rintro ⟨h1, h2⟩
        have h1' := hgeN.mp h1
        have h2' : ¬ (n + 1 ≤ (List.filter (fun y => evalClassExpr m y f == some true) ys.toList).length) :=
          fun hlt => h2 (hgeS.mpr hlt)
        omega
    | none =>
      rw [hnr] at he hnb
      simp only [Option.map_eq_some_iff] at he
      obtain ⟨cnt, hcnt, rfl⟩ := he
      obtain ⟨hdef, hlen⟩ := countOptRange_go_spec hcnt
      simp only [Nat.zero_add] at hlen
      have hgeN := atLeast_iff_filter_length (n := n) List.nodup_range (fun y hy => List.mem_range.mp hy)
        (P := fun y => objectHolds (m.toInterpretation dm hne) r x y ∧
          classHolds (m.toInterpretation dm hne) y f)
        (p := fun y => evalClassExpr m y f == some true) (fun y => by
          obtain ⟨v, hv⟩ := hdef y.val (Nat.zero_le _) (by simp [y.isLt])
          have ih := evalClassExpr_iff dm hadj hne f y v hv
          simp only [hnb y, true_and, List.mem_range, y.isLt, hv, beq_iff_eq, Option.some.injEq]
          exact ih.symm)
      have hgeS := atLeast_iff_filter_length (n := n + 1) List.nodup_range (fun y hy => List.mem_range.mp hy)
        (P := fun y => objectHolds (m.toInterpretation dm hne) r x y ∧
          classHolds (m.toInterpretation dm hne) y f)
        (p := fun y => evalClassExpr m y f == some true) (fun y => by
          obtain ⟨v, hv⟩ := hdef y.val (Nat.zero_le _) (by simp [y.isLt])
          have ih := evalClassExpr_iff dm hadj hne f y v hv
          simp only [hnb y, true_and, List.mem_range, y.isLt, hv, beq_iff_eq, Option.some.injEq]
          exact ih.symm)
      simp only [classHolds, Exactly, beq_iff_eq, hlen]
      constructor
      · intro h
        exact ⟨hgeN.mpr (by omega), fun hgt => by have := hgeS.mp hgt; omega⟩
      · rintro ⟨h1, h2⟩
        have h1' := hgeN.mp h1
        have h2' : ¬ (n + 1 ≤ (List.filter (fun y => evalClassExpr m y f == some true) (List.range m.numNodes)).length) :=
          fun hlt => h2 (hgeS.mpr hlt)
        omega
  | .oneOf _, _, _, he => by cases he
  | .objectValue _ _, _, _, he => by cases he
  | .dataSome _ _, _, _, he => by cases he
  | .dataAll _ _, _, _, he => by cases he
  | .dataValue _ _, _, _, he => by cases he
  | .dataMin _ _ _, _, _, he => by cases he
  | .dataMax _ _ _, _, _, he => by cases he
  | .dataExact _ _ _, _, _, he => by cases he


end Sabrina.OWL2.HornCB
