import Sabrina.OWL2.SROIQD.Termination.RealNormalization
import Sabrina.OWL2.Normalize

/-! Deterministic saturation of non-Horn class constraints. A context keeps
    only certain labels. Unrefuted alternatives are possible labels, and a
    clause requests a choice only while none of its possible labels is certain.
    Neither possible labels nor an exhausted saturation count as evidence. -/

namespace Sabrina.OWL2.FastCB.NonHorn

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
    qualifier. Different roles or qualifiers require separate evidence. -/
def implies (a b : Concept) : Bool :=
  a == b ||
    match a, b with
    | .min m r c, .min n s d => r == s && c == d && decide (n ≤ m)
    | .max m r c, .max n s d => r == s && c == d && decide (m ≤ n)
    | .dataMin m r c, .dataMin n s d => r == s && c == d && decide (n ≤ m)
    | .dataMax m r c, .dataMax n s d => r == s && c == d && decide (m ≤ n)
    | _, _ => false

theorem implies_sound (i : Interpretation realDatatypeMap) (x : i.Object)
    {a b : Concept} (h : implies a b = true) : holds i x a → holds i x b := by
  rcases Bool.or_eq_true_iff.mp h with he | he
  · rw [beq_iff_eq.mp he]
    exact id
  · cases a <;> cases b <;> try contradiction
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

#print axioms saturate_sound
#print axioms namedConsequences_sound

end Sabrina.OWL2.FastCB.NonHorn
