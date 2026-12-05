import Sabrina.Calculi.Tableau.SROIQD.Termination.RealNormalization
import Sabrina.Frontend.Preprocess.Normalize
import Sabrina.Calculi.Tableau.SROIQD.CoreCompleteness

/-! Deterministic saturation of non-Horn class constraints. A context keeps
    only certain labels. Unrefuted alternatives are possible labels, and a
    clause requests a choice only while none of its possible labels is certain.
    Neither possible labels nor an exhausted saturation count as evidence. -/

namespace Sabrina.OWL2.HornCB.NonHorn

open Sabrina.OWL2.SROIQD Sabrina.OWL2.Datatypes Sabrina.OWL2.DataRanges
open Sabrina.OWL2.SROIQD.Termination.WiderData (lowerSmallRanges_real_iff)

abbrev Clause := List Concept

private def disjuncts : Concept → Clause
  | .disj a b => disjuncts a ++ disjuncts b
  | c => [c]

private def conjuncts : Concept → List Concept
  | .conj a b => conjuncts a ++ conjuncts b
  | c => [c]

private theorem disjuncts_holds (i : Interpretation realDatatypeMap) (x : i.Object) (c : Concept) :
    (∃ v ∈ disjuncts c, holds i x v) ↔ holds i x c := by
  induction c <;> simp [disjuncts, holds, List.mem_append, or_and_right, exists_or, *]

private theorem conjuncts_holds (i : Interpretation realDatatypeMap) (x : i.Object) (c : Concept) :
    (∀ v ∈ conjuncts c, holds i x v) ↔ holds i x c := by
  induction c <;> simp [conjuncts, holds, List.mem_append, or_imp, forall_and, *]

private def implication (a b : ClassExpr) : List Clause :=
  (conjuncts (Normalize.normClassExpr a).dual).flatMap fun neg =>
    (conjuncts (Normalize.normClassExpr b)).map fun pos =>
      disjuncts neg ++ disjuncts pos

private theorem implication_sound (i : Interpretation realDatatypeMap) (x : i.Object)
    {a b : ClassExpr} (h : classHolds i x a → classHolds i x b)
    {cl : Clause} (hc : cl ∈ implication a b) : ∃ v ∈ cl, holds i x v := by
  classical
  obtain ⟨neg, hn, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨c, hm, rfl⟩ := List.mem_map.mp hc
  by_cases ha : classHolds i x a
  · obtain ⟨v, hv, ho⟩ := (disjuncts_holds i x c).mpr
      ((conjuncts_holds i x _).mpr
        ((Normalize.normClassExpr_iff_with lowerSmallRanges_real_iff i x b).mp (h ha)) c hm)
    exact ⟨v, List.mem_append_right _ hv, ho⟩
  · have hneg := (holds_dual i x _).mpr
      (fun hv => ha ((Normalize.normClassExpr_iff_with lowerSmallRanges_real_iff i x a).mpr hv))
    obtain ⟨v, hv, ho⟩ := (disjuncts_holds i x neg).mpr
      ((conjuncts_holds i x _).mpr hneg neg hn)
    exact ⟨v, List.mem_append_left _ hv, ho⟩

private def clausesOf : Axiom → List Clause
  | .subClassOf a b => implication a b
  | .equivalentClasses cs => cs.flatMap fun a => cs.flatMap (implication a)
  | _ => []

def compile (o : Ontology) : List Clause := o.flatMap clausesOf

private theorem compile_sound {o : Ontology} {i : Interpretation realDatatypeMap}
    (hi : satisfies i o) (x : i.Object) {cl : Clause} (hc : cl ∈ compile o) :
    ∃ v ∈ cl, holds i x v := by
  obtain ⟨ax, hm, hc⟩ := List.mem_flatMap.mp hc
  cases ax <;> try contradiction
  case subClassOf a b => exact implication_sound i x (hi _ hm x) hc
  case equivalentClasses cs =>
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
    exact implication_sound i x (hi _ hm a ha b hb x).mp hc

private theorem atLeast_weaken {α : Type} {P : α → Prop} {m n : Nat} (h : m ≤ n) :
    AtLeast n P → AtLeast m P := by
  rintro ⟨xs, size, distinct, all⟩
  have hs := List.take_sublist m xs
  exact ⟨xs.take m, List.length_take_of_le (size ▸ h), hs.nodup distinct,
    fun y hy => all y (hs.subset hy)⟩

/-- The deterministic cardinality relation within a fixed oriented role and
    qualifier: a counting restriction implied by a stronger one on the same role and
    filler. Different roles or qualifiers require separate evidence. -/
def countImplies (a b : Concept) : Bool :=
  match a, b with
  | .min m r c, .min n s d => r == s && c == d && decide (n ≤ m)
  | .max m r c, .max n s d => r == s && c == d && decide (m ≤ n)
  | .dataMin m r c, .dataMin n s d => r == s && c == d && decide (n ≤ m)
  | .dataMax m r c, .dataMax n s d => r == s && c == d && decide (m ≤ n)
  | _, _ => false

def implies (a b : Concept) : Bool :=
  a == b || countImplies a b

theorem implies_sound (i : Interpretation realDatatypeMap) (x : i.Object)
    {a b : Concept} (h : implies a b = true) : holds i x a → holds i x b := by
  rcases Bool.or_eq_true_iff.mp h with he | he
  · rw [beq_iff_eq.mp he]
    exact id
  · unfold countImplies at he
    cases a <;> cases b <;> try contradiction
    all_goals
      obtain ⟨pair, bound⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨role, filler⟩ := Bool.and_eq_true_iff.mp pair
      have hr := beq_iff_eq.mp role
      have hf := beq_iff_eq.mp filler
      subst_vars
      have hb := of_decide_eq_true bound
      first
      | exact atLeast_weaken hb
      | exact fun ha hn => ha (atLeast_weaken (Nat.succ_le_succ hb) hn)

def certain (labels : List Concept) (c : Concept) : Bool :=
  c == .top || labels.any (fun a => a == .bottom || implies a c)

private theorem certain_sound (i : Interpretation realDatatypeMap) (x : i.Object)
    {labels : List Concept} (known : ∀ a ∈ labels, holds i x a) {c : Concept}
    (h : certain labels c = true) : holds i x c := by
  rcases Bool.or_eq_true_iff.mp h with he | he
  · rw [beq_iff_eq.mp he]; trivial
  · obtain ⟨a, ha, he⟩ := List.any_eq_true.mp he
    rcases Bool.or_eq_true_iff.mp he with hb | hb
    · exact ((beq_iff_eq.mp hb) ▸ known a ha).elim
    · exact implies_sound i x hb (known a ha)

def possible (labels : List Concept) (c : Concept) : Bool :=
  !certain labels c.dual

def alternatives (labels : List Concept) (cl : Clause) : Clause :=
  cl.filter (possible labels)

private theorem alternatives_sound (i : Interpretation realDatatypeMap) (x : i.Object)
    {labels : List Concept} (known : ∀ a ∈ labels, holds i x a) {cl : Clause}
    (h : ∃ a ∈ cl, holds i x a) : ∃ a ∈ alternatives labels cl, holds i x a := by
  obtain ⟨a, ha, hh⟩ := h
  refine ⟨a, List.mem_filter.mpr ⟨ha, ?_⟩, hh⟩
  change (!certain labels a.dual) = true
  cases hc : certain labels a.dual
  · rfl
  · exact ((holds_dual i x a).mp (certain_sound i x known hc) hh).elim

private def advance (labels : List Concept) (cl : Clause) : List Concept :=
  if cl.any (certain labels) then labels else
  match alternatives labels cl with
  | [] => .bottom :: labels
  | [c] => c :: labels
  | _ => labels

private theorem advance_sound (i : Interpretation realDatatypeMap) (x : i.Object)
    {labels : List Concept} (known : ∀ a ∈ labels, holds i x a) {cl : Clause}
    (valid : ∃ v ∈ cl, holds i x v) : ∀ v ∈ advance labels cl, holds i x v := by
  intro v hv
  unfold advance at hv
  split at hv
  · exact known v hv
  have hp := alternatives_sound i x known valid
  split at hv
  · obtain ⟨_, hm, _⟩ := hp
    simp_all
  · rename_i one he
    rcases List.mem_cons.mp hv with rfl | hv
    · obtain ⟨a, hm, ha⟩ := hp
      rw [he] at hm
      exact (List.mem_singleton.mp hm) ▸ ha
    · exact known v hv
  · exact known v hv

private def rounds (program : List Clause) : Nat → List Concept → List Concept
  | 0, labels => labels
  | n + 1, labels =>
    let next := program.foldl advance labels
    if next.length == labels.length || next.head? == some .bottom then next
    else rounds program n next

private theorem rounds_sound (i : Interpretation realDatatypeMap) (x : i.Object)
    {program : List Clause} (valid : ∀ cl ∈ program, ∃ a ∈ cl, holds i x a)
    (n : Nat) {labels : List Concept} (known : ∀ a ∈ labels, holds i x a) :
    ∀ a ∈ rounds program n labels, holds i x a := by
  have pass (p : List Clause) {ls : List Concept} (l : ∀ a ∈ ls, holds i x a)
      (hp : ∀ cl ∈ p, ∃ a ∈ cl, holds i x a) :
      ∀ a ∈ p.foldl advance ls, holds i x a := by
    induction p generalizing ls with
    | nil => exact l
    | cons c p ih =>
      exact ih (advance_sound i x l (hp c (List.mem_cons_self ..)))
        (fun q hq => hp q (List.mem_cons_of_mem _ hq))
  induction n generalizing labels with
  | zero => exact known
  | succ n ih =>
    simp only [rounds]
    split
    · exact pass program known valid
    · exact ih (pass program known valid)

/-- Each productive pass adds a new clause literal or bottom. The number of
    literal occurrences therefore bounds the finite worklist without a tuned
    search budget. -/
def saturate (program : List Clause) (seed : Concept) : List Concept :=
  rounds program ((program.map List.length).sum + 1) [seed]

/-- Reports unresolved clauses with multiple possible alternatives. Other
    constraints or a checked model may still settle them without branching. -/
def choices (program : List Clause) (labels : List Concept) : List Clause :=
  (program.filter fun cl => !cl.any (certain labels)).filterMap fun cl =>
    let rest := alternatives labels cl
    if rest.length ≥ 2 then some rest else none

theorem saturate_sound {o : Ontology} {i : Interpretation realDatatypeMap}
    (hi : satisfies i o) (x : i.Object) {seed c : Concept} (hs : holds i x seed)
    (h : certain (saturate (compile o) seed) c = true) : holds i x c :=
  certain_sound i x (rounds_sound i x (fun _ hc => compile_sound hi x hc) _
    (fun _ hm => (List.mem_singleton.mp hm).symm ▸ hs)) h

def namedContext (o : Ontology) (a : IRI) : List Concept :=
  saturate (compile o) (Normalize.normClassExpr (.named a))

def namedConsequencesFrom (labels : List Concept) (targets : List IRI) : List IRI :=
  targets.filter fun b => certain labels (Normalize.normClassExpr (.named b))

def namedConsequences (o : Ontology) (a : IRI) (targets : List IRI) : List IRI :=
  namedConsequencesFrom (namedContext o a) targets

theorem namedConsequences_sound {o : Ontology} {a b : IRI} {targets : List IRI}
    (h : b ∈ namedConsequences o a targets) :
    Entails realDatatypeMap o [.subClassOf (.named a) (.named b)] := by
  rintro i ⟨assign, model⟩
  apply satisfies_models (i := i)
  intro ax ha
  cases List.mem_singleton.mp ha
  intro x hx
  let j := i.withAnonymous assign
  change classHolds j x (.named a) at hx
  change classHolds j x (.named b)
  exact (Normalize.normClassExpr_iff_with lowerSmallRanges_real_iff j x _).mpr
    (saturate_sound model x
      ((Normalize.normClassExpr_iff_with lowerSmallRanges_real_iff j x _).mp hx)
      (List.mem_filter.mp h).2)

/-! ### Indexed labels

`certain` scans the label list with structural comparisons, and saturation calls it for every
literal of every clause on every pass. `LabelIx` mirrors the labels in a hash set (`hashConcept`
is a computed field, so hashing is constant time) and keeps, per counting restriction without
its count, the strongest bound among the labels. `LabelIx.certain` then answers with hash
lookups, `certain_eq` proves it equal to `certain` on the mirrored labels, and
`saturate_eq_fast` (`@[csimp]`) runs the indexed saturation in compiled code while every proof
keeps reasoning about `saturate`. -/

local instance : Hashable Concept := ⟨hashConcept⟩
local instance : LawfulHashable Concept := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

/-- A counting restriction as `(is at-least, restriction with count 0, count)`. -/
def countKey : Concept → Option (Bool × Concept × Nat)
  | .min n r c => some (true, .min 0 r c, n)
  | .max n r c => some (false, .max 0 r c, n)
  | .dataMin n r d => some (true, .dataMin 0 r d, n)
  | .dataMax n r d => some (false, .dataMax 0 r d, n)
  | _ => none

/-- The bound order: a larger at-least, or a smaller at-most, is stronger. -/
def stronger (t : Bool) (m n : Nat) : Prop := if t then n ≤ m else m ≤ n

instance (t : Bool) (m n : Nat) : Decidable (stronger t m n) := by
  unfold stronger; split <;> infer_instance

theorem countImplies_iff (a c : Concept) :
    countImplies a c = true ↔
      ∃ t k m n, countKey a = some (t, k, m) ∧ countKey c = some (t, k, n) ∧ stronger t m n := by
  cases a <;> cases c <;> simp only [countImplies, countKey, stronger, reduceCtorEq, false_and,
    and_false, exists_false, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, true_and, ↓reduceIte] <;>
  first
  | exact Iff.rfl
  | (constructor
     · rintro ⟨⟨h1, h2⟩, h3⟩; subst h1; subst h2; exact ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, h3⟩
     · rintro ⟨t, k, m, n, ⟨rfl, rfl, rfl⟩, ⟨h1, h2, rfl⟩, h3⟩
       simp_all)
  | simp_all

structure LabelIx where
  labels : List Concept := []
  set : Std.HashSet Concept := {}
  minB : Std.HashMap Concept Nat := {}
  maxB : Std.HashMap Concept Nat := {}

def LabelIx.bound (ix : LabelIx) (t : Bool) : Std.HashMap Concept Nat :=
  if t then ix.minB else ix.maxB

/-- The index mirrors `labels`: the set holds exactly the labels, each counting label is
    dominated by the stored bound for its key, and every stored bound is a label's count. -/
structure LabelIx.Mirror (ix : LabelIx) : Prop where
  set : ∀ a, ix.set.contains a = true ↔ a ∈ ix.labels
  dom : ∀ a ∈ ix.labels, ∀ t k m, countKey a = some (t, k, m) →
    ∃ m', (ix.bound t)[k]? = some m' ∧ stronger t m' m
  src : ∀ t k m', (ix.bound t)[k]? = some m' → ∃ a ∈ ix.labels, countKey a = some (t, k, m')

def LabelIx.combine (t : Bool) (m : Nat) : Option Nat → Option Nat
  | some b => some (if t then max b m else min b m)
  | none => some m

def LabelIx.push (ix : LabelIx) (a : Concept) : LabelIx :=
  let ix' := { ix with labels := a :: ix.labels, set := ix.set.insert a }
  match countKey a with
  | some (true, k, m) => { ix' with minB := ix.minB.alter k (LabelIx.combine true m) }
  | some (false, k, m) => { ix' with maxB := ix.maxB.alter k (LabelIx.combine false m) }
  | none => ix'

theorem LabelIx.mirror_empty : ({} : LabelIx).Mirror :=
  ⟨fun a => by simp, fun a ha => by simp at ha,
    fun t k m h => by cases t <;> simp [LabelIx.bound] at h⟩

/-- The bound for `t` after pushing `a`: changed only at `a`'s key and kind. -/
theorem LabelIx.bound_push (ix : LabelIx) (a : Concept) (t : Bool) (k : Concept) :
    ((ix.push a).bound t)[k]? =
      match countKey a with
      | some (t', k', m) => if t' = t ∧ k' = k then LabelIx.combine t m ((ix.bound t)[k]?)
        else (ix.bound t)[k]?
      | none => (ix.bound t)[k]? := by
  unfold LabelIx.push
  cases hk : countKey a with
  | none => simp [LabelIx.bound]
  | some v =>
    obtain ⟨t', k', m⟩ := v
    cases t' <;> cases t <;>
      simp [LabelIx.bound, Std.HashMap.getElem?_alter, beq_iff_eq] <;>
      by_cases hkk : k' = k <;> simp [hkk]

theorem LabelIx.labels_push (ix : LabelIx) (a : Concept) : (ix.push a).labels = a :: ix.labels := by
  unfold LabelIx.push; split <;> rfl

theorem LabelIx.set_push (ix : LabelIx) (a : Concept) : (ix.push a).set = ix.set.insert a := by
  unfold LabelIx.push; split <;> rfl

theorem stronger_trans {t : Bool} {a b c : Nat} (h1 : stronger t a b) (h2 : stronger t b c) :
    stronger t a c := by
  cases t <;> simp [stronger] at * <;> omega

theorem stronger_combine (t : Bool) (b m : Nat) :
    stronger t (if t then max b m else min b m) b ∧ stronger t (if t then max b m else min b m) m := by
  cases t <;> simp [stronger] <;> omega

theorem combine_cases (t : Bool) (b m : Nat) :
    (if t then max b m else min b m) = b ∨ (if t then max b m else min b m) = m := by
  cases t <;> simp <;> omega

theorem LabelIx.Mirror.push {ix : LabelIx} (h : ix.Mirror) (a : Concept) : (ix.push a).Mirror := by
  refine ⟨fun c => ?_, fun c hc t k m hck => ?_, fun t k m' hb => ?_⟩
  · rw [LabelIx.set_push, LabelIx.labels_push, Std.HashSet.contains_insert, Bool.or_eq_true,
      beq_iff_eq, h.set, List.mem_cons, eq_comm]
  · rw [LabelIx.labels_push] at hc
    rw [LabelIx.bound_push]
    cases ha : countKey a with
    | none =>
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [ha] at hck; cases hck
      · exact h.dom c hc t k m hck
    | some v =>
      obtain ⟨t', k', ma⟩ := v
      simp only
      by_cases hkk : t' = t ∧ k' = k
      · obtain ⟨rfl, rfl⟩ := hkk
        simp only [and_self, ↓reduceIte]
        rcases List.mem_cons.mp hc with rfl | hc
        · rw [ha] at hck
          cases hck
          cases hb0 : (ix.bound t')[k']? with
          | none => exact ⟨m, rfl, by cases t' <;> simp [stronger]⟩
          | some b => exact ⟨_, rfl, (stronger_combine t' b m).2⟩
        · obtain ⟨m', hm', hs⟩ := h.dom c hc t' k' m hck
          rw [hm']
          exact ⟨_, rfl, stronger_trans (stronger_combine t' m' ma).1 hs⟩
      · simp only [hkk, ↓reduceIte]
        rcases List.mem_cons.mp hc with rfl | hc
        · rw [ha] at hck
          cases hck
          exact absurd ⟨rfl, rfl⟩ hkk
        · exact h.dom c hc t k m hck
  · rw [LabelIx.bound_push] at hb
    rw [LabelIx.labels_push]
    cases ha : countKey a with
    | none =>
      rw [ha] at hb
      obtain ⟨c, hc, hck⟩ := h.src t k m' hb
      exact ⟨c, List.mem_cons_of_mem _ hc, hck⟩
    | some v =>
      obtain ⟨t', k', ma⟩ := v
      rw [ha] at hb
      simp only at hb
      by_cases hkk : t' = t ∧ k' = k
      · obtain ⟨rfl, rfl⟩ := hkk
        simp only [and_self, ↓reduceIte] at hb
        cases hb0 : (ix.bound t')[k']? with
        | none =>
          rw [hb0] at hb
          simp only [LabelIx.combine, Option.some.injEq] at hb
          subst hb
          exact ⟨a, List.mem_cons_self .., ha⟩
        | some b =>
          rw [hb0] at hb
          simp only [LabelIx.combine, Option.some.injEq] at hb
          rcases combine_cases t' b ma with he | he
          · rw [he] at hb
            subst hb
            obtain ⟨c, hc, hck⟩ := h.src t' k' b hb0
            exact ⟨c, List.mem_cons_of_mem _ hc, hck⟩
          · rw [he] at hb
            subst hb
            exact ⟨a, List.mem_cons_self .., ha⟩
      · simp only [hkk, ↓reduceIte] at hb
        obtain ⟨c, hc, hck⟩ := h.src t k m' hb
        exact ⟨c, List.mem_cons_of_mem _ hc, hck⟩

def LabelIx.certain (ix : LabelIx) (c : Concept) : Bool :=
  c == .top || ix.set.contains .bottom || ix.set.contains c ||
    match countKey c with
    | some (t, k, n) =>
      match (ix.bound t)[k]? with
      | some m => decide (stronger t m n)
      | none => false
    | none => false

theorem any_or3 {α : Type} (l : List α) (p q r : α → Bool) :
    l.any (fun a => p a || (q a || r a)) = (l.any p || (l.any q || l.any r)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, ih]
    cases p a <;> cases q a <;> cases r a <;> simp

theorem LabelIx.Mirror.certain_eq {ix : LabelIx} (h : ix.Mirror) (c : Concept) :
    ix.certain c = NonHorn.certain ix.labels c := by
  unfold LabelIx.certain NonHorn.certain implies
  rw [any_or3]
  have hb : ix.set.contains .bottom = ix.labels.any (· == .bottom) := by
    apply Bool.eq_iff_iff.mpr
    rw [h.set, List.any_eq_true]
    simp
  have hc : ix.set.contains c = ix.labels.any (· == c) := by
    apply Bool.eq_iff_iff.mpr
    rw [h.set, List.any_eq_true]
    simp
  have hcount : (match countKey c with
      | some (t, k, n) =>
        match (ix.bound t)[k]? with
        | some m => decide (stronger t m n)
        | none => false
      | none => false) = ix.labels.any (fun a => countImplies a c) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    simp only [countImplies_iff]
    cases hk : countKey c with
    | none => simp
    | some v =>
      obtain ⟨t, k, n⟩ := v
      simp only
      constructor
      · intro hm
        cases hbd : (ix.bound t)[k]? with
        | none => rw [hbd] at hm; cases hm
        | some m =>
          rw [hbd] at hm
          obtain ⟨a, ha, hka⟩ := h.src t k m hbd
          exact ⟨a, ha, t, k, m, n, hka, rfl, of_decide_eq_true hm⟩
      · rintro ⟨a, ha, t', k', m, n', hka, hck, hs⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hck
        obtain ⟨ht, hkk, hn⟩ := hck
        subst ht hkk hn
        obtain ⟨m', hm', hs'⟩ := h.dom a ha t k m hka
        rw [hm']
        exact decide_eq_true (stronger_trans hs' hs)
  rw [hb, hc, hcount]
  simp only [Bool.or_assoc]

/-! #### Indexed saturation, equal to `saturate` -/

def advanceIx (ix : LabelIx) (cl : Clause) : LabelIx :=
  if cl.any ix.certain then ix else
  match cl.filter (fun c => !ix.certain c.dual) with
  | [] => ix.push .bottom
  | [c] => ix.push c
  | _ => ix

theorem advanceIx_spec {ix : LabelIx} (h : ix.Mirror) (cl : Clause) :
    (advanceIx ix cl).Mirror ∧ (advanceIx ix cl).labels = advance ix.labels cl := by
  have hc : ix.certain = NonHorn.certain ix.labels := funext h.certain_eq
  unfold advanceIx advance alternatives possible
  rw [hc]
  by_cases hany : cl.any (NonHorn.certain ix.labels) = true
  · simp only [hany, ↓reduceIte]
    exact ⟨h, by first | rfl | trivial⟩
  · simp only [hany, Bool.false_eq_true, ↓reduceIte]
    generalize List.filter (fun c => !NonHorn.certain ix.labels c.dual) cl = alts
    rcases alts with _ | ⟨c, _ | ⟨d, rest⟩⟩
    · exact ⟨h.push _, LabelIx.labels_push _ _⟩
    · exact ⟨h.push _, LabelIx.labels_push _ _⟩
    · exact ⟨h, rfl⟩

theorem foldl_advanceIx_spec (program : List Clause) :
    ∀ {ix : LabelIx}, ix.Mirror →
      (program.foldl advanceIx ix).Mirror ∧ (program.foldl advanceIx ix).labels =
        program.foldl advance ix.labels := by
  induction program with
  | nil => intro ix h; exact ⟨h, rfl⟩
  | cons cl rest ih =>
    intro ix h
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := advanceIx_spec h cl
    rw [← h2]
    exact ih h1

def roundsIx (program : List Clause) : Nat → LabelIx → LabelIx
  | 0, ix => ix
  | n + 1, ix =>
    let next := program.foldl advanceIx ix
    if next.labels.length == ix.labels.length || next.labels.head? == some .bottom then next
    else roundsIx program n next

theorem roundsIx_spec (program : List Clause) :
    ∀ (n : Nat) {ix : LabelIx}, ix.Mirror →
      (roundsIx program n ix).Mirror ∧ (roundsIx program n ix).labels = rounds program n ix.labels := by
  intro n
  induction n with
  | zero => intro ix h; exact ⟨h, rfl⟩
  | succ n ih =>
    intro ix h
    obtain ⟨h1, h2⟩ := foldl_advanceIx_spec program h
    simp only [roundsIx, rounds]
    rw [← h2]
    split
    · exact ⟨h1, rfl⟩
    · exact ih h1

def saturateFast (program : List Clause) (seed : Concept) : List Concept :=
  (roundsIx program ((program.map List.length).sum + 1) (({} : LabelIx).push seed)).labels

@[csimp] theorem saturate_eq_fast : @saturate = @saturateFast := by
  funext program seed
  have h0 := LabelIx.mirror_empty.push seed
  have hl : (({} : LabelIx).push seed).labels = [seed] := LabelIx.labels_push _ _
  unfold saturate saturateFast
  rw [(roundsIx_spec program _ h0).2, hl]

/-- Index a label list (in the same order). -/
def LabelIx.ofList (labels : List Concept) : LabelIx :=
  labels.foldr (fun a ix => ix.push a) {}

theorem LabelIx.ofList_spec : ∀ (labels : List Concept),
    (LabelIx.ofList labels).Mirror ∧ (LabelIx.ofList labels).labels = labels := by
  intro labels
  induction labels with
  | nil => exact ⟨LabelIx.mirror_empty, rfl⟩
  | cons a rest ih =>
    simp only [LabelIx.ofList, List.foldr_cons] at ih ⊢
    exact ⟨ih.1.push a, by rw [LabelIx.labels_push, ih.2]⟩

def namedConsequencesFromFast (labels : List Concept) (targets : List IRI) : List IRI :=
  let ix := LabelIx.ofList labels
  targets.filter fun b => ix.certain (Normalize.normClassExpr (.named b))

@[csimp] theorem namedConsequencesFrom_eq_fast :
    @namedConsequencesFrom = @namedConsequencesFromFast := by
  funext labels targets
  obtain ⟨hm, hl⟩ := LabelIx.ofList_spec labels
  unfold namedConsequencesFrom namedConsequencesFromFast
  simp only [hm.certain_eq, hl]

#print axioms saturate_sound
#print axioms namedConsequences_sound
#print axioms saturate_eq_fast
#print axioms namedConsequencesFrom_eq_fast

end Sabrina.OWL2.HornCB.NonHorn
