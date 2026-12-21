import Sabrina.Frontend.Preprocess.BinaryAbsorption

/-!
# P-ABSN: Nominal absorption

Rewrites GCIs and definitions whose antecedent contains a nominal conjunct (`oneOf inds`) or a
has-value conjunct (`objectValue r a`) into direct ABox assertions anchored on those individuals,
with zero fresh class IRIs:

* `SubClassOf(lhs, rhs)` with flattened conjuncts containing `.oneOf inds` and remaining `rest`:
  rewrites to `inds.map fun a => .classAssertion (addNegatedConjuncts rhs rest) a`.
* `SubClassOf(lhs, rhs)` with flattened conjuncts containing `.objectValue r a` and remaining `rest`:
  rewrites to `[.classAssertion (.objectAll r.converse (addNegatedConjuncts rhs rest)) a]`.
* `EquivalentClasses([.named X, e])` / `EquivalentClasses([e, .named X])` where `e` matches either
  shape above: splits into `.subClassOf (.named X) e` plus the nominal-absorbed reverse axioms.

Because no fresh class names are introduced, every rewrite is strictly equivalent in every
interpretation `i` over every `DatatypeMap D` (`nominalAbsorb_models_iff`,
`nominalAbsorb_sat_iff`, `nominalAbsorb_entails_iff`).
-/

namespace Sabrina.OWL2.NominalAbsorption

open Sabrina.OWL2
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.RoleAbsorption
open Sabrina.OWL2.BinaryAbsorption

/-- Extract the first `.oneOf inds` from a list of conjuncts, preserving the rest. -/
def extractOneOf? : List ClassExpr → Option (List Individual × List ClassExpr)
  | [] => none
  | .oneOf inds :: rest => some (inds, rest)
  | c :: rest =>
    match extractOneOf? rest with
    | some (inds, tail) => some (inds, c :: tail)
    | none => none

/-- Extract the first `.objectValue r a` from a list of conjuncts, preserving the rest. -/
def extractObjectValue? : List ClassExpr → Option (ObjectProperty × Individual × List ClassExpr)
  | [] => none
  | .objectValue r a :: rest => some (r, a, rest)
  | c :: rest =>
    match extractObjectValue? rest with
    | some (r, a, tail) => some (r, a, c :: tail)
    | none => none

theorem extractOneOf?_spec {D : DatatypeMap} (i : Interpretation D) (x : i.Object)
    {cs rest : List ClassExpr} {inds : List Individual}
    (h : extractOneOf? cs = some (inds, rest)) :
    (∀ c ∈ cs, classHolds i x c) ↔
      (∃ a ∈ inds, i.individuals a = x) ∧ (∀ c ∈ rest, classHolds i x c) := by
  induction cs generalizing rest with
  | nil => cases h
  | cons c cs ih =>
    cases c with
    | oneOf inds' =>
      simp only [extractOneOf?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [classHolds]
    | _ =>
      unfold extractOneOf? at h
      cases hsub : extractOneOf? cs with
      | none => rw [hsub] at h; cases h
      | some p =>
        rw [hsub] at h; dsimp only at h
        cases h
        have ih' := ih hsub
        simp only [List.mem_cons, forall_eq_or_imp, ih']
        exact ⟨fun ⟨hc, h1, h2⟩ => ⟨h1, hc, h2⟩, fun ⟨h1, hc, h2⟩ => ⟨hc, h1, h2⟩⟩

theorem extractObjectValue?_spec {D : DatatypeMap} (i : Interpretation D) (x : i.Object)
    {cs rest : List ClassExpr} {r : ObjectProperty} {a : Individual}
    (h : extractObjectValue? cs = some (r, a, rest)) :
    (∀ c ∈ cs, classHolds i x c) ↔
      objectHolds i r x (i.individuals a) ∧ (∀ c ∈ rest, classHolds i x c) := by
  induction cs generalizing rest with
  | nil => cases h
  | cons c cs ih =>
    cases c with
    | objectValue r' a' =>
      simp only [extractObjectValue?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [classHolds]
    | _ =>
      unfold extractObjectValue? at h
      cases hsub : extractObjectValue? cs with
      | none => rw [hsub] at h; cases h
      | some p =>
        rw [hsub] at h; dsimp only at h
        cases h
        have ih' := ih hsub
        simp only [List.mem_cons, forall_eq_or_imp, ih']
        exact ⟨fun ⟨hc, h1, h2⟩ => ⟨h1, hc, h2⟩, fun ⟨h1, hc, h2⟩ => ⟨hc, h1, h2⟩⟩

/-- Rewrite a `SubClassOf(lhs, rhs)` into individual-anchored `ClassAssertion`s when `lhs`
    contains a `.oneOf` or `.objectValue` conjunct. -/
def absorbSubClass? (lhs rhs : ClassExpr) : Option (List Axiom) :=
  let cs := conjunctsOf lhs
  match extractOneOf? cs with
  | some (inds, rest) =>
    let head := addNegatedConjuncts rhs rest
    some (inds.map fun a => .classAssertion head a)
  | none =>
    match extractObjectValue? cs with
    | some (r, a, rest) =>
      let head := addNegatedConjuncts rhs rest
      some [.classAssertion (.objectAll r.converse head) a]
    | none => none

theorem absorbSubClass?_sound {D : DatatypeMap} (i : Interpretation D)
    {lhs rhs : ClassExpr} {axs : List Axiom}
    (h : absorbSubClass? lhs rhs = some axs) :
    (∀ ax ∈ axs, axiomHolds i ax) ↔ axiomHolds i (.subClassOf lhs rhs) := by
  unfold absorbSubClass? at h
  dsimp only at h
  cases h1 : extractOneOf? (conjunctsOf lhs) with
  | some p =>
    rcases p with ⟨inds, rest⟩
    rw [h1] at h; cases h
    have hL : ∀ x, classHolds i x lhs ↔ (∃ a ∈ inds, i.individuals a = x) ∧ ∀ c ∈ rest, classHolds i x c :=
      fun x => (classHolds_iff_forall_conjunctsOf i x lhs).trans (extractOneOf?_spec i x h1)
    constructor
    · intro hax x hx
      obtain ⟨⟨a, ha, rfl⟩, hrest⟩ := (hL x).mp hx
      have hca : axiomHolds i (.classAssertion (addNegatedConjuncts rhs rest) a) :=
        hax _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
      rcases (classHolds_addNegatedConjuncts i (i.individuals a) rhs rest).mp hca with hr | ⟨d, hd, hnd⟩
      · exact hr
      · exact absurd (hrest d hd) hnd
    · intro hsub b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      change classHolds i (i.individuals a) (addNegatedConjuncts rhs rest)
      rw [classHolds_addNegatedConjuncts]
      by_cases hrest : ∀ d ∈ rest, classHolds i (i.individuals a) d
      · exact .inl (hsub (i.individuals a) ((hL _).mpr ⟨⟨a, ha, rfl⟩, hrest⟩))
      · obtain ⟨d, hd⟩ := Classical.not_forall.mp hrest
        exact .inr ⟨d, Classical.not_imp.mp hd⟩
  | none =>
    rw [h1] at h; dsimp only at h
    cases h2 : extractObjectValue? (conjunctsOf lhs) with
    | none => rw [h2] at h; cases h
    | some p =>
      rcases p with ⟨r, a, rest⟩
      rw [h2] at h; cases h
      have hL : ∀ x, classHolds i x lhs ↔ objectHolds i r x (i.individuals a) ∧ ∀ c ∈ rest, classHolds i x c :=
        fun x => (classHolds_iff_forall_conjunctsOf i x lhs).trans (extractObjectValue?_spec i x h2)
      constructor
      · intro hax x hx
        obtain ⟨hxr, hrest⟩ := (hL x).mp hx
        have hca : axiomHolds i (.classAssertion (.objectAll r.converse (addNegatedConjuncts rhs rest)) a) :=
          hax _ (by simp)
        have hax' := hca x ((objectHolds_converse i r (i.individuals a) x).mpr hxr)
        rcases (classHolds_addNegatedConjuncts i x rhs rest).mp hax' with hr | ⟨d, hd, hnd⟩
        · exact hr
        · exact absurd (hrest d hd) hnd
      · intro hsub b hb
        rw [List.mem_singleton.mp hb]
        intro x hxr
        rw [classHolds_addNegatedConjuncts]
        have hxr' := (objectHolds_converse i r (i.individuals a) x).mp hxr
        by_cases hrest : ∀ d ∈ rest, classHolds i x d
        · exact .inl (hsub x ((hL x).mpr ⟨hxr', hrest⟩))
        · obtain ⟨d, hd⟩ := Classical.not_forall.mp hrest
          exact .inr ⟨d, Classical.not_imp.mp hd⟩

/-- Rewrite one axiom if it is an eligible `SubClassOf` or `EquivalentClasses`. -/
def nominalAbsorbAxiom? : Axiom → Option (List Axiom)
  | .subClassOf lhs rhs => absorbSubClass? lhs rhs
  | .equivalentClasses [.named X, e] =>
    (absorbSubClass? e (.named X)).map fun axs => .subClassOf (.named X) e :: axs
  | .equivalentClasses [e, .named X] =>
    (absorbSubClass? e (.named X)).map fun axs => .subClassOf (.named X) e :: axs
  | _ => none

private theorem equiv_pair_iff_subclasses {D : DatatypeMap} (i : Interpretation D)
    (a b : ClassExpr) :
    axiomHolds i (.equivalentClasses [a, b]) ↔
      axiomHolds i (.subClassOf a b) ∧ axiomHolds i (.subClassOf b a) := by
  constructor
  · intro h
    exact ⟨fun x hx => (h a (by simp) b (by simp) x).mp hx,
           fun x hx => (h b (by simp) a (by simp) x).mp hx⟩
  · rintro ⟨hab, hba⟩ u hu v hv x
    have hiff : classHolds i x a ↔ classHolds i x b := ⟨hab x, hba x⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Iff.rfl
    · exact hiff
    · exact hiff.symm
    · exact Iff.rfl

theorem nominalAbsorbAxiom?_sound {D : DatatypeMap} (i : Interpretation D)
    {ax : Axiom} {axs : List Axiom} (h : nominalAbsorbAxiom? ax = some axs) :
    (∀ b ∈ axs, axiomHolds i b) ↔ axiomHolds i ax := by
  unfold nominalAbsorbAxiom? at h
  split at h
  · exact absorbSubClass?_sound i h
  · rename_i X e
    cases hsub : absorbSubClass? e (.named X) with
    | none => rw [hsub] at h; cases h
    | some rs =>
      rw [hsub] at h; cases h
      simp only [List.mem_cons, forall_eq_or_imp, absorbSubClass?_sound i hsub,
        equiv_pair_iff_subclasses i (.named X) e]
  · rename_i e X _
    cases hsub : absorbSubClass? e (.named X) with
    | none => rw [hsub] at h; cases h
    | some rs =>
      rw [hsub] at h; cases h
      simp only [List.mem_cons, forall_eq_or_imp, absorbSubClass?_sound i hsub,
        equiv_pair_iff_subclasses i e (.named X), and_comm]
  · cases h

/-- P-ABSN nominal absorption pass (zero fresh class IRIs; strictly equivalent in every model). -/
def nominalAbsorb (o : Ontology) : Ontology :=
  o.flatMap fun ax => (nominalAbsorbAxiom? ax).getD [ax]

theorem nominalAbsorb_models_iff {D : DatatypeMap} (i : Interpretation D) (o : Ontology) :
    (∀ ax ∈ nominalAbsorb o, axiomHolds i ax) ↔ (∀ ax ∈ o, axiomHolds i ax) := by
  unfold nominalAbsorb
  simp only [List.mem_flatMap]
  constructor
  · intro h ax hax
    cases habs : nominalAbsorbAxiom? ax with
    | none =>
      exact h ax ⟨ax, hax, by simp [habs]⟩
    | some axs =>
      exact (nominalAbsorbAxiom?_sound i habs).mp fun b hb => h b ⟨ax, hax, by simp [habs, hb]⟩
  · rintro h b ⟨ax, hax, hb⟩
    cases habs : nominalAbsorbAxiom? ax with
    | none =>
      rw [habs] at hb; simp only [Option.getD_none, List.mem_singleton] at hb
      subst hb; exact h b hax
    | some axs =>
      rw [habs] at hb; simp only [Option.getD_some] at hb
      exact (nominalAbsorbAxiom?_sound i habs).mpr (h ax hax) b hb

theorem nominalAbsorb_sat_iff {D : DatatypeMap} (o : Ontology) :
    Satisfiable D (nominalAbsorb o) ↔ Satisfiable D o := by
  constructor
  · rintro ⟨i, assign, hs⟩
    exact ⟨i, assign, (nominalAbsorb_models_iff (i.withAnonymous assign) o).mp hs⟩
  · rintro ⟨i, assign, hs⟩
    exact ⟨i, assign, (nominalAbsorb_models_iff (i.withAnonymous assign) o).mpr hs⟩

theorem nominalAbsorb_entails_iff {D : DatatypeMap} (o q : Ontology) :
    Entails D (nominalAbsorb o) q ↔ Entails D o q := by
  constructor
  · intro h i ⟨assign, hs⟩
    exact h i ⟨assign, (nominalAbsorb_models_iff (i.withAnonymous assign) o).mpr hs⟩
  · intro h i ⟨assign, hs⟩
    exact h i ⟨assign, (nominalAbsorb_models_iff (i.withAnonymous assign) o).mp hs⟩

/-- Headline soundness theorem for P-ABSN over the official `realDatatypeMap`. -/
theorem nominalAbsorb_sound (o : Ontology) :
    Satisfiable realDatatypeMap o ↔ Satisfiable realDatatypeMap (nominalAbsorb o) :=
  (nominalAbsorb_sat_iff (D := realDatatypeMap) o).symm

end Sabrina.OWL2.NominalAbsorption
