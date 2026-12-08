import Sabrina.Frontend.Preprocess.Normalize
import Sabrina.Semantics.OWL2.QueryEntailment
import Std.Data.String.ToNat

/-!
Role absorption for definitions `X ≡ D ⊓ ∃R.F` (also `X ≡ D ⊓ (∃R.F ⊓ T)`).

The tableau handles the reverse direction `D ⊓ ∃R.F ⊑ X` badly: every node holding `D`
must split on it. Konclude-style role absorption rewrites the definition into

* `X ⊑ D ⊓ ∃R.F` (the forward direction, unchanged),
* `F ⊑ ∀R⁻.Y`, and
* `D ⊓ Y ⊑ X`,

with a fresh class `Y`. Now the reverse direction only fires at nodes that hold `F`, and
reaches `X` through the backward propagation of `Y`. The rewrite preserves satisfiability.
A model of the rewritten ontology satisfies the definition, and a model of the original
extends by interpreting `Y` as `∃R.F` (`absorbOntology_sat_iff`). All fresh names share
the prefix `absorbPrefix`. The rewrite applies only when no class in the ontology uses it.
-/

namespace Sabrina.OWL2.RoleAbsorption

open Sabrina.OWL2
open Sabrina.OWL2.Normalize

def absorbPrefix : String := "urn:sabrina:absorb:"

def absorbName (k : Nat) : IRI := absorbPrefix ++ Nat.repr k

theorem absorbName_inj {j k : Nat} (h : absorbName j = absorbName k) : j = k :=
  Nat.repr_injective ((String.append_right_inj absorbPrefix).mp h)

theorem absorbName_startsWith (k : Nat) : (absorbName k).startsWith absorbPrefix = true := by
  simp [absorbName]

/-! ### Prefix-free ontologies -/

def exprUsesPrefix (pre : String) : ClassExpr → Bool
  | .named c => c.startsWith pre
  | .complement a => exprUsesPrefix pre a
  | .intersection a b | .union a b => exprUsesPrefix pre a || exprUsesPrefix pre b
  | .oneOf _ | .objectValue _ _ | .objectSelf _ | .dataSome _ _
  | .dataAll _ _ | .dataValue _ _ | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => false
  | .objectSome _ a | .objectAll _ a | .objectMin _ _ a | .objectMax _ _ a | .objectExact _ _ a =>
    exprUsesPrefix pre a

def axiomUsesPrefix (pre : String) : Axiom → Bool
  | .subClassOf a b => exprUsesPrefix pre a || exprUsesPrefix pre b
  | .equivalentClasses cs | .disjointClasses cs => cs.any (exprUsesPrefix pre)
  | .disjointUnion h cs => h.startsWith pre || cs.any (exprUsesPrefix pre)
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .hasKey c _ _ | .classAssertion c _ => exprUsesPrefix pre c
  | _ => false

theorem exprUsesClass_of_prefix {pre Y : String} (hY : Y.startsWith pre = true) :
    ∀ {e : ClassExpr}, exprUsesPrefix pre e = false → exprUsesClass Y e = false := by
  intro e
  induction e with
  | named c =>
    intro h
    simp only [exprUsesPrefix] at h
    simp only [exprUsesClass]
    cases hc : (c == Y)
    · rfl
    · rw [beq_iff_eq.mp hc] at h
      rw [hY] at h
      cases h
  | complement a ih => intro h; exact ih h
  | intersection a b iha ihb =>
    intro h
    simp only [exprUsesPrefix, Bool.or_eq_false_iff] at h
    simp [exprUsesClass, iha h.1, ihb h.2]
  | union a b iha ihb =>
    intro h
    simp only [exprUsesPrefix, Bool.or_eq_false_iff] at h
    simp [exprUsesClass, iha h.1, ihb h.2]
  | objectSome _ a ih | objectAll _ a ih | objectMin _ _ a ih | objectMax _ _ a ih
  | objectExact _ _ a ih => intro h; exact ih h
  | _ => intro _; rfl

theorem any_exprUsesClass_of_prefix {pre Y : String} (hY : Y.startsWith pre = true)
    {cs : List ClassExpr} (h : cs.any (exprUsesPrefix pre) = false) :
    cs.any (exprUsesClass Y) = false := by
  rw [List.any_eq_false] at h ⊢
  intro c hc hcu
  have := exprUsesClass_of_prefix hY (Bool.eq_false_iff.mpr (h c hc))
  rw [this] at hcu
  cases hcu

theorem axiomUsesClass_of_prefix {pre Y : String} (hY : Y.startsWith pre = true)
    {ax : Axiom} (h : axiomUsesPrefix pre ax = false) : axiomUsesClass Y ax = false := by
  cases ax with
  | subClassOf a b =>
    simp only [axiomUsesPrefix, Bool.or_eq_false_iff] at h
    simp [axiomUsesClass, exprUsesClass_of_prefix hY h.1, exprUsesClass_of_prefix hY h.2]
  | equivalentClasses cs => exact any_exprUsesClass_of_prefix hY h
  | disjointClasses cs => exact any_exprUsesClass_of_prefix hY h
  | disjointUnion hd cs =>
    simp only [axiomUsesPrefix, Bool.or_eq_false_iff] at h
    simp only [axiomUsesClass, Bool.or_eq_false_iff]
    refine ⟨?_, any_exprUsesClass_of_prefix hY h.2⟩
    cases hc : (hd == Y)
    · rfl
    · rw [beq_iff_eq.mp hc, hY] at h; cases h.1
  | objectPropertyDomain _ c => exact exprUsesClass_of_prefix hY h
  | objectPropertyRange _ c => exact exprUsesClass_of_prefix hY h
  | dataPropertyDomain _ c => exact exprUsesClass_of_prefix hY h
  | hasKey c _ _ => exact exprUsesClass_of_prefix hY h
  | classAssertion c _ => exact exprUsesClass_of_prefix hY h
  | _ => rfl

/-! ### The rewrite -/

/-- Split a definition body into the remaining conjuncts and one existential. -/
def existsShape? : ClassExpr → Option (ClassExpr × ObjectProperty × ClassExpr)
  | .intersection d (.objectSome r f) => some (d, r, f)
  | .intersection d (.intersection (.objectSome r f) t) => some (.intersection d t, r, f)
  | .intersection (.objectSome r f) d => some (d, r, f)
  | _ => none

theorem existsShape_spec {D : DatatypeMap} {e rest f : ClassExpr} {r : ObjectProperty}
    (h : existsShape? e = some (rest, r, f)) (i : Interpretation D) (x : i.Object) :
    classHolds i x e ↔ classHolds i x rest ∧ ∃ y, objectHolds i r x y ∧ classHolds i y f := by
  unfold existsShape? at h
  split at h
  · cases h; simp only [classHolds]
  · cases h; simp only [classHolds]
    exact ⟨fun ⟨hd, hs, ht⟩ => ⟨⟨hd, ht⟩, hs⟩, fun ⟨⟨hd, ht⟩, hs⟩ => ⟨hd, hs, ht⟩⟩
  · cases h; simp only [classHolds]
    exact ⟨fun ⟨hs, hd⟩ => ⟨hd, hs⟩, fun ⟨hd, hs⟩ => ⟨hs, hd⟩⟩
  · simp at h

theorem existsShape_usesPrefix {pre : String} {e rest f : ClassExpr} {r : ObjectProperty}
    (h : existsShape? e = some (rest, r, f)) (he : exprUsesPrefix pre e = false) :
    exprUsesPrefix pre rest = false ∧ exprUsesPrefix pre f = false := by
  unfold existsShape? at h
  split at h
  · cases h
    simp only [exprUsesPrefix, Bool.or_eq_false_iff] at he
    exact ⟨he.1, he.2⟩
  · cases h
    simp only [exprUsesPrefix, Bool.or_eq_false_iff] at he
    exact ⟨by simp [exprUsesPrefix, he.1, he.2.2], he.2.1⟩
  · cases h
    simp only [exprUsesPrefix, Bool.or_eq_false_iff] at he
    exact ⟨he.2, he.1⟩
  · simp at h

/-- A qualified at-least or exact restriction with a positive count, as `(r, f)`: it implies
    `∃r.f`. -/
def countConjunct? : ClassExpr → Option (ObjectProperty × ClassExpr)
  | .objectMin (_ + 1) r f | .objectExact (_ + 1) r f => some (r, f)
  | _ => none

theorem exists_of_atLeast_succ {α : Type} {n : Nat} {p : α → Prop} (h : AtLeast (n + 1) p) :
    ∃ y, p y := by
  obtain ⟨xs, hlen, _, hall⟩ := h
  match xs, hlen with
  | y :: _, _ => exact ⟨y, hall y (by simp)⟩

theorem countConjunct_spec {D : DatatypeMap} {c f : ClassExpr} {r : ObjectProperty}
    (h : countConjunct? c = some (r, f)) (i : Interpretation D) (x : i.Object)
    (hc : classHolds i x c) : ∃ y, objectHolds i r x y ∧ classHolds i y f := by
  unfold countConjunct? at h
  split at h
  · cases h; exact exists_of_atLeast_succ hc
  · cases h; exact exists_of_atLeast_succ hc.1
  · simp at h

theorem countConjunct_usesPrefix {pre : String} {c f : ClassExpr} {r : ObjectProperty}
    (h : countConjunct? c = some (r, f)) (hc : exprUsesPrefix pre c = false) :
    exprUsesPrefix pre f = false := by
  unfold countConjunct? at h
  split at h
  · cases h; simpa [exprUsesPrefix] using hc
  · cases h; simpa [exprUsesPrefix] using hc
  · simp at h

/-- The conjuncts of a class expression, flattening nested intersections. -/
def conjunctsOf : ClassExpr → List ClassExpr
  | .intersection a b => conjunctsOf a ++ conjunctsOf b
  | e => [e]

theorem holds_of_mem_conjunctsOf {D : DatatypeMap} (i : Interpretation D) (x : i.Object) :
    ∀ {e c : ClassExpr}, c ∈ conjunctsOf e → classHolds i x e → classHolds i x c := by
  intro e
  induction e with
  | intersection a b iha ihb =>
    intro c hc he
    simp only [conjunctsOf, List.mem_append] at hc
    exact hc.elim (fun h => iha h he.1) (fun h => ihb h he.2)
  | _ =>
    intro c hc he
    simp only [conjunctsOf, List.mem_singleton] at hc
    subst hc; exact he

theorem usesPrefix_of_mem_conjunctsOf {pre : String} :
    ∀ {e c : ClassExpr}, c ∈ conjunctsOf e → exprUsesPrefix pre e = false →
      exprUsesPrefix pre c = false := by
  intro e
  induction e with
  | intersection a b iha ihb =>
    intro c hc he
    simp only [conjunctsOf, List.mem_append] at hc
    simp only [exprUsesPrefix, Bool.or_eq_false_iff] at he
    exact hc.elim (fun h => iha h he.1) (fun h => ihb h he.2)
  | _ =>
    intro c hc he
    simp only [conjunctsOf, List.mem_singleton] at hc
    subst hc; exact he

theorem mem_of_findSome_countConjunct :
    ∀ {l : List ClassExpr} {rf : ObjectProperty × ClassExpr},
      l.findSome? countConjunct? = some rf → ∃ c ∈ l, countConjunct? c = some rf := by
  intro l
  induction l with
  | nil => intro rf h; simp at h
  | cons c l ih =>
    intro rf h
    cases hc : countConjunct? c with
    | some rf' =>
      simp [List.findSome?, hc] at h
      exact ⟨c, by simp, by rw [hc, h]⟩
    | none =>
      simp [List.findSome?, hc] at h
      obtain ⟨c', hm, hc'⟩ := ih h
      exact ⟨c', by simp [hm], hc'⟩

/-- Cardinality absorption: a definition body with a counted conjunct `≥n r.f` or `=n r.f`
    (`n ≥ 1`) implies `∃r.f`, so it equals itself conjoined with `∃r.f`. The whole body stays
    as the remaining part, and the reverse direction is guarded by the backward marker of
    `f`: it fires only at nodes with an `r`-successor in `f`, instead of splitting at every
    node holding the body's named part (Uberon's `=2 connects` joint definitions). -/
def countShape? (e : ClassExpr) : Option (ClassExpr × ObjectProperty × ClassExpr) :=
  ((conjunctsOf e).findSome? countConjunct?).map fun (r, f) => (e, r, f)

theorem countShape_spec {D : DatatypeMap} {e rest f : ClassExpr} {r : ObjectProperty}
    (h : countShape? e = some (rest, r, f)) (i : Interpretation D) (x : i.Object) :
    classHolds i x e ↔ classHolds i x rest ∧ ∃ y, objectHolds i r x y ∧ classHolds i y f := by
  unfold countShape? at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨r', f'⟩, hfind, rfl, rfl, rfl⟩ := h
  obtain ⟨c, hm, hc⟩ := mem_of_findSome_countConjunct hfind
  exact ⟨fun he => ⟨he, countConjunct_spec hc i x (holds_of_mem_conjunctsOf i x hm he)⟩,
    fun h => h.1⟩

theorem countShape_usesPrefix {pre : String} {e rest f : ClassExpr} {r : ObjectProperty}
    (h : countShape? e = some (rest, r, f)) (he : exprUsesPrefix pre e = false) :
    exprUsesPrefix pre rest = false ∧ exprUsesPrefix pre f = false := by
  unfold countShape? at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨r', f'⟩, hfind, rfl, rfl, rfl⟩ := h
  obtain ⟨c, hm, hc⟩ := mem_of_findSome_countConjunct hfind
  exact ⟨he, countConjunct_usesPrefix hc (usesPrefix_of_mem_conjunctsOf hm he)⟩

/-- The shape used for definitions: an existential conjunct (`existsShape?`), else a counted
    one (`countShape?`). -/
def absorbShape? (e : ClassExpr) : Option (ClassExpr × ObjectProperty × ClassExpr) :=
  match existsShape? e with
  | some t => some t
  | none => countShape? e

theorem absorbShape_spec {D : DatatypeMap} {e rest f : ClassExpr} {r : ObjectProperty}
    (h : absorbShape? e = some (rest, r, f)) (i : Interpretation D) (x : i.Object) :
    classHolds i x e ↔ classHolds i x rest ∧ ∃ y, objectHolds i r x y ∧ classHolds i y f := by
  unfold absorbShape? at h
  split at h
  · cases h; exact existsShape_spec (by assumption) i x
  · exact countShape_spec h i x

theorem absorbShape_usesPrefix {pre : String} {e rest f : ClassExpr} {r : ObjectProperty}
    (h : absorbShape? e = some (rest, r, f)) (he : exprUsesPrefix pre e = false) :
    exprUsesPrefix pre rest = false ∧ exprUsesPrefix pre f = false := by
  unfold absorbShape? at h
  split at h
  · cases h; exact existsShape_usesPrefix (by assumption) he
  · exact countShape_usesPrefix h he

def absorbedAxioms (X : IRI) (e rest : ClassExpr) (r : ObjectProperty) (f : ClassExpr) (Y : IRI) :
    List Axiom :=
  [.subClassOf (.named X) e,
   .subClassOf f (.objectAll r.converse (.named Y)),
   .subClassOf (.intersection rest (.named Y)) (.named X)]

def absorbAxiom? (k : Nat) : Axiom → Option (List Axiom)
  | .equivalentClasses [.named X, e] =>
    if (thing == absorbName k) = false ∧ (nothing == absorbName k) = false then
      match absorbShape? e with
      | some (rest, r, f) => some (absorbedAxioms X e rest r f (absorbName k))
      | none => none
    else none
  | _ => none

def absorbList : Nat → List Axiom → List Axiom
  | _, [] => []
  | k, ax :: rest => ((absorbAxiom? k ax).getD [ax]) ++ absorbList (k + 1) rest

/-- Absorb every eligible definition when no class of `o` uses the reserved prefix. -/
private def absorbDefinitions (o : Ontology) : Ontology :=
  if o.all (fun ax => !axiomUsesPrefix absorbPrefix ax) then absorbList 0 o else o

/-! ### Satisfiability preservation -/

theorem satisfiable_congr_mem {D : DatatypeMap} {o o' : Ontology} (h : ∀ a, a ∈ o ↔ a ∈ o') :
    Satisfiable D o ↔ Satisfiable D o' := by
  constructor
  · rintro ⟨i, assign, hs⟩; exact ⟨i, assign, fun a ha => hs a ((h a).mpr ha)⟩
  · rintro ⟨i, assign, hs⟩; exact ⟨i, assign, fun a ha => hs a ((h a).mp ha)⟩

/-- The absorbed axioms imply the definition. -/
theorem definition_of_absorbed {D : DatatypeMap} (i : Interpretation D) {X Y : IRI}
    {e rest f : ClassExpr} {r : ObjectProperty} (hshape : absorbShape? e = some (rest, r, f))
    (hs : ∀ ax ∈ absorbedAxioms X e rest r f Y, axiomHolds i ax) :
    axiomHolds i (.equivalentClasses [.named X, e]) := by
  have hfwd : ∀ x, classHolds i x (.named X) → classHolds i x e :=
    hs (.subClassOf (.named X) e) (by simp [absorbedAxioms])
  have hprop : ∀ y, classHolds i y f → classHolds i y (.objectAll r.converse (.named Y)) :=
    hs (.subClassOf f (.objectAll r.converse (.named Y))) (by simp [absorbedAxioms])
  have hback : ∀ x, classHolds i x (.intersection rest (.named Y)) → classHolds i x (.named X) :=
    hs (.subClassOf (.intersection rest (.named Y)) (.named X)) (by simp [absorbedAxioms])
  have hiff : ∀ x, classHolds i x (.named X) ↔ classHolds i x e := fun x =>
    ⟨hfwd x, fun he => by
      obtain ⟨hrest, y, hxy, hfy⟩ := (absorbShape_spec hshape i x).mp he
      have hY : classHolds i x (.named Y) :=
        hprop y hfy x ((objectHolds_converse i r y x).mpr hxy)
      exact hback x ⟨hrest, hY⟩⟩
  intro a ha b hb x
  rcases List.mem_cons.mp ha with rfl | ha2 <;> rcases List.mem_cons.mp hb with rfl | hb2
  · exact Iff.rfl
  · rcases List.mem_singleton.mp hb2 with rfl; exact hiff x
  · rcases List.mem_singleton.mp ha2 with rfl; exact (hiff x).symm
  · rcases List.mem_singleton.mp ha2 with rfl; rcases List.mem_singleton.mp hb2 with rfl; exact Iff.rfl

/-- One absorption step preserves satisfiability when `Y` is fresh. -/
theorem absorbStep_sat_iff {D : DatatypeMap} {k : Nat} {ax : Axiom} {axs : List Axiom}
    (h : absorbAxiom? k ax = some axs) (hax : axiomUsesPrefix absorbPrefix ax = false)
    {o : Ontology} (ho : ontologyUsesClass (absorbName k) o = false) :
    Satisfiable D (axs ++ o) ↔ Satisfiable D (ax :: o) := by
  -- Recover the shape of `ax`.
  unfold absorbAxiom? at h
  split at h
  · rename_i X e
    split at h
    case isFalse => cases h
    rename_i hreserved
    split at h
    · rename_i rest r f hshape
      cases h
      have he : exprUsesPrefix absorbPrefix e = false := by
        simp only [axiomUsesPrefix, List.any_cons, List.any_nil, Bool.or_false,
          Bool.or_eq_false_iff] at hax
        exact hax.2
      have hX : X.startsWith absorbPrefix = false := by
        simp only [axiomUsesPrefix, List.any_cons, List.any_nil, Bool.or_false,
          Bool.or_eq_false_iff, exprUsesPrefix] at hax
        exact hax.1
      have ⟨hrestP, hfP⟩ := absorbShape_usesPrefix hshape he
      have hY := absorbName_startsWith k
      have heY := exprUsesClass_of_prefix hY he
      have hrestY := exprUsesClass_of_prefix hY hrestP
      have hfY := exprUsesClass_of_prefix hY hfP
      have hXY : (X == absorbName k) = false := by
        cases hc : (X == absorbName k)
        · rfl
        · rw [beq_iff_eq.mp hc, hY] at hX; cases hX
      constructor
      · rintro ⟨i, assign, hs⟩
        let j := i.withAnonymous assign
        refine ⟨i, assign, fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact definition_of_absorbed j hshape (fun b hb => hs b (List.mem_append_left _ hb))
        · exact hs a (List.mem_append_right _ hmem)
      · rintro ⟨i, assign, hs⟩
        let j := i.withAnonymous assign
        let P := fun x : j.Object => ∃ y, objectHolds j r x y ∧ classHolds j y f
        let jY := withClass j (absorbName k) hreserved.1 hreserved.2 P
        have hkeep : ∀ c, exprUsesClass (absorbName k) c = false → ∀ x,
            classHolds jY x c ↔ classHolds j x c := fun c hc x =>
          classHolds_withClass_of_not_uses j _ _ _ P hc x
        have hjY : ∀ x, classHolds jY x (.named (absorbName k)) ↔ P x := fun x =>
          classHolds_withClass_self j _ _ _ P x
        have hdef : ∀ x, classHolds j x (.named X) ↔ classHolds j x e := fun x =>
          hs _ (List.mem_cons_self ..) (.named X) (by simp) e (by simp) x
        have hXkeep : ∀ x, classHolds jY x (.named X) ↔ classHolds j x (.named X) := fun x =>
          hkeep (.named X) (by simp [exprUsesClass, hXY]) x
        refine ⟨jY, satisfies_models ?_⟩
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · simp only [absorbedAxioms, List.mem_cons, List.mem_nil_iff, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · intro x hx
            exact (hkeep e heY x).mpr ((hdef x).mp ((hXkeep x).mp hx))
          · intro y hy x hxy
            have hy' := (hkeep f hfY y).mp hy
            have hxy' : objectHolds j r x y := (objectHolds_converse j r y x).mp hxy
            exact (hjY x).mpr ⟨y, hxy', hy'⟩
          · intro x ⟨hrest, hYx⟩
            obtain ⟨y, hxy, hfy⟩ := (hjY x).mp hYx
            have hrest' := (hkeep rest hrestY x).mp hrest
            exact (hXkeep x).mpr ((hdef x).mpr ((absorbShape_spec hshape j x).mpr ⟨hrest', y, hxy, hfy⟩))
        · have hmem : axiomUsesClass (absorbName k) a = false := by
            cases hc : axiomUsesClass (absorbName k) a
            · rfl
            · have hany := List.any_eq_true.mpr ⟨a, ha, hc⟩
              simp only [ontologyUsesClass] at ho
              rw [ho] at hany
              cases hany
          exact (axiomHolds_withClass_of_not_uses j _ _ _ P hmem).mpr
            (hs a (List.mem_cons_of_mem _ ha))
    · cases h
  · cases h

/-- Axioms produced from index `m` onward never use the names of earlier indices. -/
theorem absorbList_not_uses {k : Nat} :
    ∀ (m : Nat) (L : List Axiom), k < m → (∀ ax ∈ L, axiomUsesPrefix absorbPrefix ax = false) →
      ∀ a ∈ absorbList m L, axiomUsesClass (absorbName k) a = false
  | _, [], _, _, _, ha => by simp [absorbList] at ha
  | m, ax :: rest, hkm, hL, a, ha => by
    simp only [absorbList, List.mem_append] at ha
    have hax := hL ax (List.mem_cons_self ..)
    rcases ha with ha | ha
    · cases h : absorbAxiom? m ax with
      | none =>
        rw [h] at ha
        simp only [Option.getD_none, List.mem_singleton] at ha
        subst ha
        exact axiomUsesClass_of_prefix (absorbName_startsWith k) hax
      | some axs =>
        rw [h] at ha
        simp only [Option.getD_some] at ha
        unfold absorbAxiom? at h
        split at h
        · rename_i X e
          split at h
          case isFalse => cases h
          split at h
          · rename_i rest' r f hshape
            cases h
            have hY := absorbName_startsWith k
            have he : exprUsesPrefix absorbPrefix e = false := by
              simp only [axiomUsesPrefix, List.any_cons, List.any_nil, Bool.or_false,
                Bool.or_eq_false_iff] at hax
              exact hax.2
            have hX : X.startsWith absorbPrefix = false := by
              simp only [axiomUsesPrefix, List.any_cons, List.any_nil, Bool.or_false,
                Bool.or_eq_false_iff, exprUsesPrefix] at hax
              exact hax.1
            have ⟨hrestP, hfP⟩ := absorbShape_usesPrefix hshape he
            have hXk : (X == absorbName k) = false := by
              cases hc : (X == absorbName k)
              · rfl
              · rw [beq_iff_eq.mp hc, hY] at hX; cases hX
            have hmk : (absorbName m == absorbName k) = false := by
              cases hc : (absorbName m == absorbName k)
              · rfl
              · exact absurd (absorbName_inj (beq_iff_eq.mp hc)) (by omega)
            simp only [absorbedAxioms, List.mem_cons, List.mem_nil_iff, or_false] at ha
            rcases ha with rfl | rfl | rfl <;>
              simp [axiomUsesClass, exprUsesClass, hXk, hmk,
                exprUsesClass_of_prefix hY he, exprUsesClass_of_prefix hY hrestP,
                exprUsesClass_of_prefix hY hfP]
          · cases h
        · cases h
    · exact absorbList_not_uses (m + 1) rest (by omega)
        (fun b hb => hL b (List.mem_cons_of_mem _ hb)) a ha

theorem absorbList_sat_iff {D : DatatypeMap} :
    ∀ (k : Nat) (L ctx : List Axiom), (∀ ax ∈ L, axiomUsesPrefix absorbPrefix ax = false) →
      (∀ ax ∈ ctx, axiomUsesPrefix absorbPrefix ax = false) →
      (Satisfiable D (absorbList k L ++ ctx) ↔ Satisfiable D (L ++ ctx))
  | _, [], _, _, _ => by simp [absorbList]
  | k, ax :: rest, ctx, hL, hctx => by
    have hax := hL ax (List.mem_cons_self ..)
    have hrest : ∀ b ∈ rest, axiomUsesPrefix absorbPrefix b = false :=
      fun b hb => hL b (List.mem_cons_of_mem _ hb)
    have hctx' : ∀ b ∈ ctx ++ [ax], axiomUsesPrefix absorbPrefix b = false := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hctx b hb
      · rw [List.mem_singleton.mp hb]; exact hax
    -- `ax :: (X ++ ctx)` has the same members as `X ++ (ctx ++ [ax])`.
    have reorder : ∀ X : List Axiom,
        Satisfiable D (ax :: (X ++ ctx)) ↔ Satisfiable D (X ++ (ctx ++ [ax])) := fun X =>
      satisfiable_congr_mem fun a => by
        simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
    have ih := absorbList_sat_iff (D := D) (k + 1) rest (ctx ++ [ax]) hrest hctx'
    have tail : Satisfiable D (ax :: (absorbList (k + 1) rest ++ ctx)) ↔
        Satisfiable D (ax :: (rest ++ ctx)) :=
      (reorder _).trans (ih.trans (reorder _).symm)
    simp only [absorbList, List.cons_append]
    cases h : absorbAxiom? k ax with
    | none =>
      simp only [Option.getD_none, List.singleton_append]
      exact tail
    | some axs =>
      simp only [Option.getD_some, List.append_assoc]
      have hfresh : ontologyUsesClass (absorbName k) (absorbList (k + 1) rest ++ ctx) = false := by
        simp only [ontologyUsesClass, List.any_append, Bool.or_eq_false_iff, List.any_eq_false]
        refine ⟨fun a ha hu => ?_, fun a ha hu => ?_⟩
        · rw [absorbList_not_uses (k + 1) rest (by omega) hrest a ha] at hu; cases hu
        · rw [axiomUsesClass_of_prefix (absorbName_startsWith k) (hctx a ha)] at hu; cases hu
      exact (absorbStep_sat_iff h hax hfresh).trans tail

/-- Absorption preserves satisfiability. -/
private theorem absorbDefinitions_sat_iff {D : DatatypeMap} (o : Ontology) :
    Satisfiable D (absorbDefinitions o) ↔ Satisfiable D o := by
  unfold absorbDefinitions
  split
  · rename_i hall
    have hL : ∀ ax ∈ o, axiomUsesPrefix absorbPrefix ax = false := fun ax hax => by
      have := List.all_eq_true.mp hall ax hax
      simpa using this
    simpa using absorbList_sat_iff (D := D) 0 o [] hL (by simp)
  · exact Iff.rfl

/-- Absorbing an ontology preserves satisfiability under any added prefix-free axioms, such
    as the witness axiom of a subsumption query. -/
private theorem absorbDefinitions_append_sat_iff {D : DatatypeMap} (o q : Ontology)
    (hq : ∀ ax ∈ q, axiomUsesPrefix absorbPrefix ax = false) :
    Satisfiable D (absorbDefinitions o ++ q) ↔ Satisfiable D (o ++ q) := by
  unfold absorbDefinitions
  split
  · rename_i hall
    have hL : ∀ ax ∈ o, axiomUsesPrefix absorbPrefix ax = false := fun ax hax => by
      have := List.all_eq_true.mp hall ax hax
      simpa using this
    exact absorbList_sat_iff (D := D) 0 o q hL hq
  · exact Iff.rfl

/-! ### Absorbing existentials in inclusion antecedents

Each pass rewrites `lhs ⊑ X`, where the conjunction `lhs` contains an existential `∃r.f`,
into `f ⊑ ∀r⁻.Y` and `rest ⊓ Y ⊑ X` with a fresh `Y` under the pass's own prefix. Repeated
passes peel off one existential each, so definitions with several existentials become
deterministic triggers. -/

/-- One existential inside a conjunction tree, with the remaining conjunction. -/
def pullExists : ClassExpr → Option (ClassExpr × ObjectProperty × ClassExpr)
  | .intersection a b =>
    match b with
    | .objectSome r f => some (a, r, f)
    | _ =>
      match a with
      | .objectSome r f => some (b, r, f)
      | _ =>
        match pullExists a with
        | some (ra, r, f) => some (.intersection ra b, r, f)
        | none =>
          match pullExists b with
          | some (rb, r, f) => some (.intersection a rb, r, f)
          | none => none
  | _ => none

theorem pullExists_spec {D : DatatypeMap} (i : Interpretation D) :
    ∀ {e rest f : ClassExpr} {r : ObjectProperty}, pullExists e = some (rest, r, f) →
      ∀ x, classHolds i x e ↔ classHolds i x rest ∧ ∃ y, objectHolds i r x y ∧ classHolds i y f := by
  intro e
  induction e with
  | intersection a b iha ihb =>
    intro rest f r h x
    simp only [pullExists] at h
    split at h
    · cases h; simp only [classHolds]
    · split at h
      · cases h; simp only [classHolds]
        exact ⟨fun ⟨hs, hb⟩ => ⟨hb, hs⟩, fun ⟨hb, hs⟩ => ⟨hs, hb⟩⟩
      · split at h
        · rename_i ra r' f' hpa
          cases h
          simp only [classHolds]
          rw [iha hpa x]
          exact ⟨fun ⟨⟨hra, hs⟩, hb⟩ => ⟨⟨hra, hb⟩, hs⟩, fun ⟨⟨hra, hb⟩, hs⟩ => ⟨⟨hra, hs⟩, hb⟩⟩
        · split at h
          · rename_i rb r' f' hpb
            cases h
            simp only [classHolds]
            rw [ihb hpb x]
            exact ⟨fun ⟨ha, hrb, hs⟩ => ⟨⟨ha, hrb⟩, hs⟩, fun ⟨⟨ha, hrb⟩, hs⟩ => ⟨ha, hrb, hs⟩⟩
          · cases h
  | _ => intro rest f r h; simp [pullExists] at h

theorem pullExists_usesPrefix {pre : String} :
    ∀ {e rest f : ClassExpr} {r : ObjectProperty}, pullExists e = some (rest, r, f) →
      exprUsesPrefix pre e = false → exprUsesPrefix pre rest = false ∧ exprUsesPrefix pre f = false := by
  intro e
  induction e with
  | intersection a b iha ihb =>
    intro rest f r h he
    simp only [exprUsesPrefix, Bool.or_eq_false_iff] at he
    simp only [pullExists] at h
    split at h
    · cases h; exact ⟨he.1, he.2⟩
    · split at h
      · cases h; exact ⟨he.2, he.1⟩
      · split at h
        · rename_i ra r' f' hpa
          cases h
          have := iha hpa he.1
          exact ⟨by simp [exprUsesPrefix, this.1, he.2], this.2⟩
        · split at h
          · rename_i rb r' f' hpb
            cases h
            have := ihb hpb he.2
            exact ⟨by simp [exprUsesPrefix, he.1, this.1], this.2⟩
          · cases h
  | _ => intro rest f r h; simp [pullExists] at h

def prefixedName (pre : String) (k : Nat) : IRI := pre ++ Nat.repr k

theorem prefixedName_inj {pre : String} {j k : Nat} (h : prefixedName pre j = prefixedName pre k) :
    j = k :=
  Nat.repr_injective ((String.append_right_inj pre).mp h)

theorem prefixedName_startsWith (pre : String) (k : Nat) :
    (prefixedName pre k).startsWith pre = true := by
  simp [prefixedName]

def subAbsorbedAxioms (sup : ClassExpr) (rest : ClassExpr) (r : ObjectProperty) (f : ClassExpr) (Y : IRI) :
    List Axiom :=
  [.subClassOf f (.objectAll r.converse (.named Y)),
   .subClassOf (.intersection rest (.named Y)) sup]

def subAbsorbAxiom? (pre : String) (k : Nat) : Axiom → Option (List Axiom)
  | .subClassOf lhs sup =>
    if (thing == prefixedName pre k) = false ∧ (nothing == prefixedName pre k) = false then
      match pullExists lhs with
      | some (rest, r, f) => some (subAbsorbedAxioms sup rest r f (prefixedName pre k))
      | none => none
    else none
  | _ => none

def subAbsorbList (pre : String) : Nat → List Axiom → List Axiom
  | _, [] => []
  | k, ax :: rest => ((subAbsorbAxiom? pre k ax).getD [ax]) ++ subAbsorbList pre (k + 1) rest

theorem subAbsorbStep_sat_iff {D : DatatypeMap} {pre : String} {k : Nat} {ax : Axiom}
    {axs : List Axiom} (h : subAbsorbAxiom? pre k ax = some axs)
    (hax : axiomUsesPrefix pre ax = false)
    {o : Ontology} (ho : ontologyUsesClass (prefixedName pre k) o = false) :
    Satisfiable D (axs ++ o) ↔ Satisfiable D (ax :: o) := by
  unfold subAbsorbAxiom? at h
  split at h
  · rename_i lhs sup
    split at h
    case isFalse => cases h
    rename_i hreserved
    split at h
    · rename_i rest r f hshape
      cases h
      have hl : exprUsesPrefix pre lhs = false := by
        simp only [axiomUsesPrefix, Bool.or_eq_false_iff] at hax; exact hax.1
      have hsup : exprUsesPrefix pre sup = false := by
        simp only [axiomUsesPrefix, Bool.or_eq_false_iff] at hax; exact hax.2
      have ⟨hrestP, hfP⟩ := pullExists_usesPrefix hshape hl
      have hY := prefixedName_startsWith pre k
      have hsupY := exprUsesClass_of_prefix hY hsup
      have hrestY := exprUsesClass_of_prefix hY hrestP
      have hfY := exprUsesClass_of_prefix hY hfP
      constructor
      · rintro ⟨i, assign, hs⟩
        let j := i.withAnonymous assign
        refine ⟨i, assign, fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | hmem
        · have hprop : ∀ y, classHolds j y f →
              classHolds j y (.objectAll r.converse (.named (prefixedName pre k))) :=
            hs (.subClassOf f (.objectAll r.converse (.named (prefixedName pre k))))
              (by simp [subAbsorbedAxioms])
          have hback : ∀ x, classHolds j x (.intersection rest (.named (prefixedName pre k))) →
              classHolds j x sup :=
            hs (.subClassOf (.intersection rest (.named (prefixedName pre k))) sup)
              (by simp [subAbsorbedAxioms])
          intro x hx
          obtain ⟨hrest, y, hxy, hfy⟩ := (pullExists_spec j hshape x).mp hx
          exact hback x ⟨hrest, hprop y hfy x ((objectHolds_converse j r y x).mpr hxy)⟩
        · exact hs a (List.mem_append_right _ hmem)
      · rintro ⟨i, assign, hs⟩
        let j := i.withAnonymous assign
        let P := fun x : j.Object => ∃ y, objectHolds j r x y ∧ classHolds j y f
        let jY := withClass j (prefixedName pre k) hreserved.1 hreserved.2 P
        have hkeep : ∀ c, exprUsesClass (prefixedName pre k) c = false → ∀ x,
            classHolds jY x c ↔ classHolds j x c := fun c hc x =>
          classHolds_withClass_of_not_uses j _ _ _ P hc x
        have hjY : ∀ x, classHolds jY x (.named (prefixedName pre k)) ↔ P x := fun x =>
          classHolds_withClass_self j _ _ _ P x
        have hsub : ∀ x, classHolds j x lhs → classHolds j x sup :=
          hs _ (List.mem_cons_self ..)
        have hsupKeep : ∀ x, classHolds jY x sup ↔ classHolds j x sup := fun x =>
          hkeep sup hsupY x
        refine ⟨jY, satisfies_models ?_⟩
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · simp only [subAbsorbedAxioms, List.mem_cons, List.mem_nil_iff, or_false] at ha
          rcases ha with rfl | rfl
          · intro y hy x hxy
            have hy' := (hkeep f hfY y).mp hy
            have hxy' : objectHolds j r x y := (objectHolds_converse j r y x).mp hxy
            exact (hjY x).mpr ⟨y, hxy', hy'⟩
          · intro x ⟨hrest, hYx⟩
            obtain ⟨y, hxy, hfy⟩ := (hjY x).mp hYx
            have hrest' := (hkeep rest hrestY x).mp hrest
            exact (hsupKeep x).mpr (hsub x ((pullExists_spec j hshape x).mpr ⟨hrest', y, hxy, hfy⟩))
        · have hmem : axiomUsesClass (prefixedName pre k) a = false := by
            cases hc : axiomUsesClass (prefixedName pre k) a
            · rfl
            · have hany := List.any_eq_true.mpr ⟨a, ha, hc⟩
              simp only [ontologyUsesClass] at ho
              rw [ho] at hany
              cases hany
          exact (axiomHolds_withClass_of_not_uses j _ _ _ P hmem).mpr
            (hs a (List.mem_cons_of_mem _ ha))
    · cases h
  · cases h

theorem subAbsorbList_not_uses {pre : String} {k : Nat} :
    ∀ (m : Nat) (L : List Axiom), k < m → (∀ ax ∈ L, axiomUsesPrefix pre ax = false) →
      ∀ a ∈ subAbsorbList pre m L, axiomUsesClass (prefixedName pre k) a = false
  | _, [], _, _, _, ha => by simp [subAbsorbList] at ha
  | m, ax :: rest, hkm, hL, a, ha => by
    simp only [subAbsorbList, List.mem_append] at ha
    have hax := hL ax (List.mem_cons_self ..)
    have hY := prefixedName_startsWith pre k
    rcases ha with ha | ha
    · cases h : subAbsorbAxiom? pre m ax with
      | none =>
        rw [h] at ha
        simp only [Option.getD_none, List.mem_singleton] at ha
        subst ha
        exact axiomUsesClass_of_prefix hY hax
      | some axs =>
        rw [h] at ha
        simp only [Option.getD_some] at ha
        unfold subAbsorbAxiom? at h
        split at h
        · rename_i lhs sup
          split at h
          case isFalse => cases h
          split at h
          · rename_i rest' r f hshape
            cases h
            have hl : exprUsesPrefix pre lhs = false := by
              simp only [axiomUsesPrefix, Bool.or_eq_false_iff] at hax; exact hax.1
            have hsup : exprUsesPrefix pre sup = false := by
              simp only [axiomUsesPrefix, Bool.or_eq_false_iff] at hax; exact hax.2
            have ⟨hrestP, hfP⟩ := pullExists_usesPrefix hshape hl
            have hmk : (prefixedName pre m == prefixedName pre k) = false := by
              cases hc : (prefixedName pre m == prefixedName pre k)
              · rfl
              · exact absurd (prefixedName_inj (beq_iff_eq.mp hc)) (by omega)
            simp only [subAbsorbedAxioms, List.mem_cons, List.mem_nil_iff, or_false] at ha
            rcases ha with rfl | rfl <;>
              simp [axiomUsesClass, exprUsesClass, hmk,
                exprUsesClass_of_prefix hY hsup,
                exprUsesClass_of_prefix hY hrestP, exprUsesClass_of_prefix hY hfP]
          · cases h
        · cases h
    · exact subAbsorbList_not_uses (m + 1) rest (by omega)
        (fun b hb => hL b (List.mem_cons_of_mem _ hb)) a ha

theorem subAbsorbList_sat_iff {D : DatatypeMap} {pre : String} :
    ∀ (k : Nat) (L ctx : List Axiom), (∀ ax ∈ L, axiomUsesPrefix pre ax = false) →
      (∀ ax ∈ ctx, axiomUsesPrefix pre ax = false) →
      (Satisfiable D (subAbsorbList pre k L ++ ctx) ↔ Satisfiable D (L ++ ctx))
  | _, [], _, _, _ => by simp [subAbsorbList]
  | k, ax :: rest, ctx, hL, hctx => by
    have hax := hL ax (List.mem_cons_self ..)
    have hrest : ∀ b ∈ rest, axiomUsesPrefix pre b = false :=
      fun b hb => hL b (List.mem_cons_of_mem _ hb)
    have hctx' : ∀ b ∈ ctx ++ [ax], axiomUsesPrefix pre b = false := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hctx b hb
      · rw [List.mem_singleton.mp hb]; exact hax
    have reorder : ∀ X : List Axiom,
        Satisfiable D (ax :: (X ++ ctx)) ↔ Satisfiable D (X ++ (ctx ++ [ax])) := fun X =>
      satisfiable_congr_mem fun a => by
        simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
    have ih := subAbsorbList_sat_iff (D := D) (pre := pre) (k + 1) rest (ctx ++ [ax]) hrest hctx'
    have tail : Satisfiable D (ax :: (subAbsorbList pre (k + 1) rest ++ ctx)) ↔
        Satisfiable D (ax :: (rest ++ ctx)) :=
      (reorder _).trans (ih.trans (reorder _).symm)
    simp only [subAbsorbList, List.cons_append]
    cases h : subAbsorbAxiom? pre k ax with
    | none =>
      simp only [Option.getD_none, List.singleton_append]
      exact tail
    | some axs =>
      simp only [Option.getD_some, List.append_assoc]
      have hfresh : ontologyUsesClass (prefixedName pre k)
          (subAbsorbList pre (k + 1) rest ++ ctx) = false := by
        simp only [ontologyUsesClass, List.any_append, Bool.or_eq_false_iff, List.any_eq_false]
        refine ⟨fun a ha hu => ?_, fun a ha hu => ?_⟩
        · rw [subAbsorbList_not_uses (k + 1) rest (by omega) hrest a ha] at hu; cases hu
        · rw [axiomUsesClass_of_prefix (prefixedName_startsWith pre k) (hctx a ha)] at hu; cases hu
      exact (subAbsorbStep_sat_iff h hax hfresh).trans tail

/-- One inclusion-absorption pass; it applies only when no class of `o` uses `pre`. -/
def subAbsorbPass (pre : String) (o : Ontology) : Ontology :=
  if o.all (fun ax => !axiomUsesPrefix pre ax) then subAbsorbList pre 0 o else o

theorem subAbsorbPass_append_sat_iff {D : DatatypeMap} (pre : String) (o q : Ontology)
    (hq : ∀ ax ∈ q, axiomUsesPrefix pre ax = false) :
    Satisfiable D (subAbsorbPass pre o ++ q) ↔ Satisfiable D (o ++ q) := by
  unfold subAbsorbPass
  split
  · rename_i hall
    have hL : ∀ ax ∈ o, axiomUsesPrefix pre ax = false := fun ax hax => by
      have := List.all_eq_true.mp hall ax hax
      simpa using this
    exact subAbsorbList_sat_iff (D := D) 0 o q hL hq
  · exact Iff.rfl

/-- An existential antecedent `∃r.f ⊑ e` holds exactly when `f ⊑ ∀r⁻.e` does. -/
private def absorbBareExistential : ClassExpr → ClassExpr → Axiom
  | .objectSome r f, sup => .subClassOf f (.objectAll r.converse sup)
  | sub, sup => .subClassOf sub sup

private theorem absorbBareExistential_holds {D : DatatypeMap} (i : Interpretation D)
    (sub sup : ClassExpr) :
    axiomHolds i (absorbBareExistential sub sup) ↔ axiomHolds i (.subClassOf sub sup) := by
  cases sub <;> try rfl
  rename_i r f
  simp only [absorbBareExistential, axiomHolds, classHolds]
  exact ⟨fun h x ⟨y, hxy, hy⟩ => h y hy x ((objectHolds_converse i r y x).mpr hxy),
    fun h y hy x hyx => h x ⟨y, (objectHolds_converse i r y x).mp hyx, hy⟩⟩

/-- Move an existential conjunct to its filler, with the consequence propagated backwards. -/
private def absorbConjunctiveInclusion (sub sup : ClassExpr) : Axiom :=
  match existsShape? sub with
  | some (rest, r, f) => .subClassOf f (.objectAll r.converse (.union (.complement rest) sup))
  | none => absorbBareExistential sub sup

private theorem absorbConjunctiveInclusion_holds {D : DatatypeMap} (i : Interpretation D)
    (sub sup : ClassExpr) :
    axiomHolds i (absorbConjunctiveInclusion sub sup) ↔ axiomHolds i (.subClassOf sub sup) := by
  unfold absorbConjunctiveInclusion
  split
  · rename_i rest r f hshape
    constructor
    · intro h x hx
      obtain ⟨hrest, y, hxy, hfy⟩ := (existsShape_spec hshape i x).mp hx
      exact (h y hfy x ((objectHolds_converse i r y x).mpr hxy)).resolve_left
        (fun hn => hn hrest)
    · intro h y hy x hyx
      by_cases hrest : classHolds i x rest
      · exact .inr (h x ((existsShape_spec hshape i x).mpr
          ⟨hrest, y, (objectHolds_converse i r y x).mp hyx, hy⟩))
      · exact .inl hrest
  · exact absorbBareExistential_holds i sub sup

/-- Disjointness with an existential is a backward universal restriction. -/
private theorem existentialDisjoint_holds {D : DatatypeMap} (i : Interpretation D)
    (a f : ClassExpr) (r : ObjectProperty) :
    axiomHolds i (.subClassOf f (.objectAll r.converse (.complement a))) ↔
      axiomHolds i (.disjointClasses [a, .objectSome r f]) := by
  simp [axiomHolds, classHolds]
  exact ⟨fun h x ha y hxy hf => h y hf x ((objectHolds_converse i r y x).mpr hxy) ha,
    fun h y hf x hyx ha => h x ha y ((objectHolds_converse i r y x).mp hyx) hf⟩

/-- Distribute union antecedents and discard inclusions out of the empty class. -/
private def splitUnionInclusion (sub sup : ClassExpr) : List Axiom :=
  match sub with
  | .union a b => splitUnionInclusion a sup ++ splitUnionInclusion b sup
  | .named c => if c = nothing then [] else [.subClassOf (.named c) sup]
  | _ => [absorbConjunctiveInclusion sub sup]

private theorem satisfies_append_iff {D : DatatypeMap} (i : Interpretation D) (o q : Ontology) :
    satisfies i (o ++ q) ↔ satisfies i o ∧ satisfies i q := by
  simp only [satisfies, List.mem_append]
  exact ⟨fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩,
    fun ⟨h₁, h₂⟩ a ha => ha.elim (h₁ a) (h₂ a)⟩

private theorem satisfies_singleton_iff {D : DatatypeMap} (i : Interpretation D) (ax : Axiom) :
    satisfies i [ax] ↔ axiomHolds i ax := by
  simp [satisfies]

private theorem splitUnionInclusion_holds {D : DatatypeMap} (i : Interpretation D)
    (sub sup : ClassExpr) :
    satisfies i (splitUnionInclusion sub sup) ↔ axiomHolds i (.subClassOf sub sup) := by
  induction sub <;>
    try exact (satisfies_singleton_iff _ _).trans (absorbConjunctiveInclusion_holds _ _ _)
  case named c =>
    by_cases h : c = nothing
    · subst c
      simp [splitUnionInclusion, satisfies, axiomHolds, classHolds, i.nothingExt]
    · simpa [splitUnionInclusion, h] using
        (satisfies_singleton_iff i (.subClassOf (.named c) sup))
  case union a b ha hb =>
    rw [splitUnionInclusion, satisfies_append_iff, ha, hb]
    change ((∀ x, classHolds i x a → classHolds i x sup) ∧
        (∀ x, classHolds i x b → classHolds i x sup)) ↔
        ∀ x, classHolds i x a ∨ classHolds i x b → classHolds i x sup
    exact ⟨fun ⟨h₁, h₂⟩ x h => h.elim (h₁ x) (h₂ x),
      fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩⟩

private theorem equivalentPair_holds {D : DatatypeMap} (i : Interpretation D) (a b : ClassExpr) :
    axiomHolds i (.equivalentClasses [a, b]) ↔
      axiomHolds i (.subClassOf a b) ∧ axiomHolds i (.subClassOf b a) := by
  constructor
  · intro h
    exact ⟨fun x => (h _ (by simp) _ (by simp) x).mp,
      fun x => (h _ (by simp) _ (by simp) x).mpr⟩
  · rintro ⟨hab, hba⟩ c hc e he x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc he
    rcases hc with rfl | rfl <;> rcases he with rfl | rfl
    · rfl
    · exact ⟨hab x, hba x⟩
    · exact ⟨hba x, hab x⟩
    · rfl

private theorem converseRange_holds {D : DatatypeMap} (i : Interpretation D)
    (r : ObjectProperty) (c : ClassExpr) :
    axiomHolds i (.objectPropertyRange r.converse c) ↔ axiomHolds i (.objectPropertyDomain r c) := by
  exact ⟨fun h x y hxy => h y x ((objectHolds_converse i r y x).mpr hxy),
    fun h x y hxy => h y x ((objectHolds_converse i r x y).mp hxy)⟩

private def isPositiveExpr : ClassExpr → Bool
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _
  | .dataSome _ _ | .dataValue _ _ | .dataMin (_ + 1) _ _ => true
  | .intersection a b | .union a b => isPositiveExpr a && isPositiveExpr b
  | .objectSome _ f | .objectMin 1 _ f => isPositiveExpr f
  | _ => false

private theorem existentialDisjoint_holds_sym {D : DatatypeMap} (i : Interpretation D)
    (f b : ClassExpr) (r : ObjectProperty) :
    axiomHolds i (.subClassOf f (.objectAll r.converse (.complement b))) ↔
      axiomHolds i (.disjointClasses [.objectSome r f, b]) := by
  simp [axiomHolds, classHolds]
  exact ⟨fun h x y hxy hf hb => h y hf x ((objectHolds_converse i r y x).mpr hxy) hb,
    fun h y hf x hyx hb => h x y ((objectHolds_converse i r y x).mp hyx) hf hb⟩

private def rewriteDisjointPair (a b : ClassExpr) : Axiom :=
  match a, b with
  | .objectSome r f, .objectSome s g =>
    if !isPositiveExpr g && isPositiveExpr f then
      .subClassOf f (.objectAll r.converse (.complement (.objectSome s g)))
    else
      .subClassOf g (.objectAll s.converse (.complement (.objectSome r f)))
  | a, .objectSome s g =>
    if isPositiveExpr g then
      .subClassOf g (.objectAll s.converse (.complement a))
    else
      .disjointClasses [a, .objectSome s g]
  | .objectSome r f, b =>
    if isPositiveExpr f then
      .subClassOf f (.objectAll r.converse (.complement b))
    else
      .disjointClasses [.objectSome r f, b]
  | _, _ => .disjointClasses [a, b]

private theorem rewriteDisjointPair_holds {D : DatatypeMap} (i : Interpretation D)
    (a b : ClassExpr) :
    axiomHolds i (rewriteDisjointPair a b) ↔ ∀ x, ¬ (classHolds i x a ∧ classHolds i x b) := by
  have equivalent :
      axiomHolds i (.disjointClasses [a, b]) ↔ ∀ x, ¬ (classHolds i x a ∧ classHolds i x b) := by
    rw [axiomHolds, List.pairwise_cons]
    simp only [List.mem_singleton, forall_eq, List.pairwise_singleton, and_true]
  apply Iff.trans _ equivalent
  unfold rewriteDisjointPair
  split
  · split
    · exact existentialDisjoint_holds_sym _ _ _ _
    · exact existentialDisjoint_holds _ _ _ _
  · split
    · exact existentialDisjoint_holds _ _ _ _
    · rfl
  · split
    · exact existentialDisjoint_holds_sym _ _ _ _
    · rfl
  · rfl

private def rewriteDisjoint : List ClassExpr → List Axiom
  | [] => []
  | a :: cs => cs.map (rewriteDisjointPair a) ++ rewriteDisjoint cs

private theorem rewriteDisjoint_holds {D : DatatypeMap} (i : Interpretation D) (cs : List ClassExpr) :
    satisfies i (rewriteDisjoint cs) ↔ axiomHolds i (.disjointClasses cs) := by
  induction cs with
  | nil => simp [rewriteDisjoint, satisfies, axiomHolds]
  | cons a cs ih =>
    simp only [rewriteDisjoint, satisfies_append_iff, ih, axiomHolds, List.pairwise_cons]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h b hb
      exact (rewriteDisjointPair_holds i a b).mp (h _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
    · intro h ax ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (rewriteDisjointPair_holds i a b).mpr (h b hb)

private def isNamedExpr : ClassExpr → Bool
  | .named _ => true
  | _ => false

private def rewriteExactInclusions : Axiom → List Axiom
  | .subClassOf a b => splitUnionInclusion a b
  | .equivalentClasses [.union a b, c] =>
    splitUnionInclusion (.union a b) c ++ splitUnionInclusion c (.union a b)
  | .equivalentClasses [a, .union b c] =>
    splitUnionInclusion a (.union b c) ++ splitUnionInclusion (.union b c) a
  | .equivalentClasses [a, b] =>
    if isNamedExpr a || isNamedExpr b then [.equivalentClasses [a, b]]
    else splitUnionInclusion a b ++ splitUnionInclusion b a
  | .disjointClasses cs =>
    if (cs.countP fun | .objectSome _ _ => true | _ => false) ≥ 2 then
      rewriteDisjoint cs
    else [.disjointClasses cs]
  | .objectPropertyDomain r c => [.objectPropertyRange r.converse c]
  | ax => [ax]

private theorem rewriteExactInclusions_holds {D : DatatypeMap} (i : Interpretation D) (ax : Axiom) :
    satisfies i (rewriteExactInclusions ax) ↔ axiomHolds i ax := by
  unfold rewriteExactInclusions
  split
  · exact splitUnionInclusion_holds _ _ _
  · rw [satisfies_append_iff, splitUnionInclusion_holds, splitUnionInclusion_holds, equivalentPair_holds]
  · rw [satisfies_append_iff, splitUnionInclusion_holds, splitUnionInclusion_holds, equivalentPair_holds]
  · split
    · exact satisfies_singleton_iff _ _
    · rw [satisfies_append_iff, splitUnionInclusion_holds, splitUnionInclusion_holds, equivalentPair_holds]
  · split
    · exact rewriteDisjoint_holds _ _
    · exact satisfies_singleton_iff _ _
  · exact (satisfies_singleton_iff _ _).trans (converseRange_holds _ _ _)
  · exact satisfies_singleton_iff _ _

private theorem satisfies_exactInclusions {D : DatatypeMap} (i : Interpretation D) (o : Ontology) :
    satisfies i (o.flatMap rewriteExactInclusions) ↔ satisfies i o := by
  constructor
  · intro h a ha
    apply (rewriteExactInclusions_holds i a).mp
    intro b hb
    exact h _ (List.mem_flatMap.mpr ⟨a, ha, hb⟩)
  · intro h b hb
    obtain ⟨a, ha, hab⟩ := List.mem_flatMap.mp hb
    exact (rewriteExactInclusions_holds i a).mpr (h _ ha) _ hab

private theorem exactInclusions_append_sat_iff {D : DatatypeMap} (o q : Ontology) :
    Satisfiable D (o.flatMap rewriteExactInclusions ++ q) ↔ Satisfiable D (o ++ q) := by
  unfold Satisfiable models
  apply exists_congr
  intro i
  apply exists_congr
  intro assign
  rw [satisfies_append_iff, satisfies_append_iff, satisfies_exactInclusions]

def subAbsorbBasePrefix : String := "urn:sabrina:absorbs:"

def subAbsorbRoundPrefix (r : Nat) : String :=
  subAbsorbBasePrefix ++ Nat.repr r ++ ":"

private theorem startsWith_append_false {s p suf : String} (h : s.startsWith p = false) :
    s.startsWith (p ++ suf) = false := by
  cases h2 : s.startsWith (p ++ suf)
  · rfl
  · exfalso
    simp only [Bool.eq_false_iff, ne_eq] at h
    have hp : (p ++ suf).toList <+: s.toList := by simpa using h2
    obtain ⟨t, ht⟩ := hp
    have h1 : s.startsWith p = true := by
      have hp' : p.toList <+: s.toList := ⟨suf.toList ++ t, by simpa [String.toList_append, List.append_assoc] using ht⟩
      simpa using hp'
    exact h h1

private theorem exprUsesPrefix_append_false {p suf : String} :
    ∀ {e : ClassExpr}, exprUsesPrefix p e = false → exprUsesPrefix (p ++ suf) e = false := by
  intro e
  induction e with
  | named c => intro h; exact startsWith_append_false h
  | complement a ih => intro h; exact ih h
  | intersection a b iha ihb =>
    intro h; simp only [exprUsesPrefix, Bool.or_eq_false_iff] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | union a b iha ihb =>
    intro h; simp only [exprUsesPrefix, Bool.or_eq_false_iff] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | objectSome _ a ih | objectAll _ a ih | objectMin _ _ a ih | objectMax _ _ a ih
  | objectExact _ _ a ih => intro h; exact ih h
  | _ => intro _; rfl

private theorem any_exprUsesPrefix_append_false {p suf : String} {cs : List ClassExpr}
    (h : cs.any (exprUsesPrefix p) = false) : cs.any (exprUsesPrefix (p ++ suf)) = false := by
  rw [List.any_eq_false] at h ⊢
  intro c hc hcu
  have := exprUsesPrefix_append_false (suf := suf) (Bool.eq_false_iff.mpr (h c hc))
  rw [this] at hcu; cases hcu

private theorem axiomUsesPrefix_append_false {p suf : String} {ax : Axiom}
    (h : axiomUsesPrefix p ax = false) : axiomUsesPrefix (p ++ suf) ax = false := by
  cases ax with
  | subClassOf a b =>
    simp only [axiomUsesPrefix, Bool.or_eq_false_iff] at h ⊢
    exact ⟨exprUsesPrefix_append_false h.1, exprUsesPrefix_append_false h.2⟩
  | equivalentClasses cs => exact any_exprUsesPrefix_append_false h
  | disjointClasses cs => exact any_exprUsesPrefix_append_false h
  | disjointUnion hd cs =>
    simp only [axiomUsesPrefix, Bool.or_eq_false_iff] at h ⊢
    exact ⟨startsWith_append_false h.1, any_exprUsesPrefix_append_false h.2⟩
  | objectPropertyDomain _ c | objectPropertyRange _ c | dataPropertyDomain _ c
  | hasKey c _ _ | classAssertion c _ => exact exprUsesPrefix_append_false h
  | _ => rfl

/-- Run up to `n` rounds of inclusion absorption with distinct prefixes under
    `subAbsorbBasePrefix`, stopping early once no `subClassOf` antecedent contains
    an absorbable existential conjunct. -/
def subAbsorbIter : Nat → Ontology → Ontology
  | 0, o => o
  | r + 1, o =>
    if o.any (fun | .subClassOf lhs _ => (pullExists lhs).isSome | _ => false) then
      subAbsorbIter r (subAbsorbPass (subAbsorbRoundPrefix r) o)
    else o

private theorem subAbsorbIter_append_sat_iff {D : DatatypeMap} (n : Nat) (o q : Ontology)
    (hq : ∀ ax ∈ q, axiomUsesPrefix subAbsorbBasePrefix ax = false) :
    Satisfiable D (subAbsorbIter n o ++ q) ↔ Satisfiable D (o ++ q) := by
  induction n generalizing o with
  | zero => exact Iff.rfl
  | succ r ih =>
    unfold subAbsorbIter
    split
    · have hqr : ∀ ax ∈ q, axiomUsesPrefix (subAbsorbRoundPrefix r) ax = false := fun ax hax => by
        have h := axiomUsesPrefix_append_false (suf := Nat.repr r ++ ":") (hq ax hax)
        simpa [subAbsorbRoundPrefix, String.append_assoc] using h
      exact (ih _).trans (subAbsorbPass_append_sat_iff (subAbsorbRoundPrefix r) o q hqr)
    · exact Iff.rfl

/-- Definition absorption, iterative existential absorption (up to 32 rounds with early exit),
    and final exact-inclusion rewrites. -/
def absorbOntology (o : Ontology) : Ontology :=
  (subAbsorbIter 32 (absorbDefinitions o)).flatMap rewriteExactInclusions

/-- All passes preserve satisfiability under added axioms that use none of the reserved
    prefixes, such as the witness axiom of a subsumption query. -/
theorem absorbOntology_append_sat_iff {D : DatatypeMap} (o q : Ontology)
    (hq : ∀ ax ∈ q, axiomUsesPrefix absorbPrefix ax = false)
    (hqSub : ∀ ax ∈ q, axiomUsesPrefix subAbsorbBasePrefix ax = false) :
    Satisfiable D (absorbOntology o ++ q) ↔ Satisfiable D (o ++ q) :=
  (exactInclusions_append_sat_iff _ q).trans <|
    (subAbsorbIter_append_sat_iff 32 _ q hqSub).trans <|
    absorbDefinitions_append_sat_iff o q hq

/-- All passes preserve satisfiability. -/
theorem absorbOntology_sat_iff {D : DatatypeMap} (o : Ontology) :
    Satisfiable D (absorbOntology o) ↔ Satisfiable D o := by
  simpa using absorbOntology_append_sat_iff (D := D) o [] (by simp) (by simp)

/-! ### Subsumption queries through absorption -/

section
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.Datatypes (datatypeMap)

/-- Whether an IRI uses any of the reserved fresh prefixes introduced by
    `RoleAbsorption.absorbOntology`. -/
def usesAbsorbPrefix (s : IRI) : Bool :=
  s.startsWith absorbPrefix ||
  s.startsWith subAbsorbBasePrefix

private theorem not_usesPrefix_of_not_usesAbsorbPrefix {s : IRI} (h : usesAbsorbPrefix s = false) :
    s.startsWith absorbPrefix = false ∧
    s.startsWith subAbsorbBasePrefix = false := by
  unfold usesAbsorbPrefix at h
  simp only [Bool.or_eq_false_iff] at h
  exact h

private theorem entails_iff_not_sat_counter {O : Ontology} {qAx wAx : Axiom}
    (hneg : negateQueryAxiom qAx = some wAx) :
    Entails datatypeMap O [qAx] ↔ ¬ Satisfiable datatypeMap (wAx :: O) := by
  rw [counterexample_sat_iff O hneg]
  exact Classical.not_not.symm

private theorem not_prefix_thing_of_head_u {pre : String} (hhead : pre.toList.head? = some 'u') :
    ¬ pre.toList <+: thing.toList := by
  intro ⟨t, ht⟩
  cases hpl : pre.toList with
  | nil => rw [hpl] at hhead; cases hhead
  | cons c cs =>
    rw [hpl] at hhead ht
    injection hhead with hc
    subst hc
    have hthing : thing.toList.head? = some 'h' := by decide
    rw [← ht] at hthing
    cases hthing

theorem absorbOntology_entails_subClass_iff {o : Ontology} {a b : IRI}
    (ha : usesAbsorbPrefix a = false) (hb : usesAbsorbPrefix b = false) :
    Entails datatypeMap (absorbOntology o) [.subClassOf (.named a) (.named b)] ↔
      Entails datatypeMap o [.subClassOf (.named a) (.named b)] := by
  have hneg : negateQueryAxiom (.subClassOf (.named a) (.named b)) =
      some (existsWitnessAxiom (.intersection (.named a) (.complement (.named b)))) := rfl
  rw [entails_iff_not_sat_counter hneg, entails_iff_not_sat_counter hneg]
  apply not_congr
  let wAx := existsWitnessAxiom (.intersection (.named a) (.complement (.named b)))
  have hcons : ∀ O : Ontology, Satisfiable datatypeMap (wAx :: O) ↔ Satisfiable datatypeMap (O ++ [wAx]) := fun O =>
    satisfiable_congr_mem fun ax => by simp [or_comm]
  rw [hcons (absorbOntology o), hcons o]
  obtain ⟨ha0, ha1⟩ := not_usesPrefix_of_not_usesAbsorbPrefix ha
  obtain ⟨hb0, hb1⟩ := not_usesPrefix_of_not_usesAbsorbPrefix hb
  have hw : ∀ pre : String, pre.toList.head? = some 'u' →
      a.startsWith pre = false → b.startsWith pre = false →
      ∀ ax ∈ [wAx], axiomUsesPrefix pre ax = false := by
    intro pre hhead hpa hpb ax hax
    rw [List.mem_singleton.mp hax]
    simp [wAx, existsWitnessAxiom, axiomUsesPrefix, exprUsesPrefix, hpa, hpb,
      not_prefix_thing_of_head_u hhead]
  exact absorbOntology_append_sat_iff o [wAx]
    (hw absorbPrefix (by decide) ha0 hb0)
    (hw subAbsorbBasePrefix (by decide) ha1 hb1)

private theorem entails_unsat_iff_not_sat_witness (O : Ontology) (a : IRI) :
    Entails datatypeMap O [.subClassOf (.named a) (.named nothing)] ↔
      ¬ Satisfiable datatypeMap (existsWitnessAxiom (.named a) :: O) := by
  have hneg : negateQueryAxiom (.subClassOf (.named a) (.named nothing)) =
      some (existsWitnessAxiom (.intersection (.named a) (.complement (.named nothing)))) := rfl
  rw [entails_iff_not_sat_counter hneg]
  apply not_congr
  constructor
  · rintro ⟨i, assign, hsat⟩
    refine ⟨i, assign, fun ax hax => ?_⟩
    rcases List.mem_cons.mp hax with rfl | htail
    · intro x hx
      obtain ⟨y, hxy, hy⟩ := hsat _ (List.mem_cons_self ..) x hx
      exact ⟨y, hxy, hy.1⟩
    · exact hsat ax (List.mem_cons_of_mem _ htail)
  · rintro ⟨i, assign, hsat⟩
    refine ⟨i, assign, fun ax hax => ?_⟩
    rcases List.mem_cons.mp hax with rfl | htail
    · intro x hx
      obtain ⟨y, hxy, hy⟩ := hsat _ (List.mem_cons_self ..) x hx
      exact ⟨y, hxy, hy, (i.withAnonymous assign).nothingExt y⟩
    · exact hsat ax (List.mem_cons_of_mem _ htail)

theorem absorbOntology_entails_unsat_iff {o : Ontology} {a : IRI}
    (ha : usesAbsorbPrefix a = false) :
    Entails datatypeMap (absorbOntology o) [.subClassOf (.named a) (.named nothing)] ↔
      Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] := by
  rw [entails_unsat_iff_not_sat_witness, entails_unsat_iff_not_sat_witness]
  apply not_congr
  let wAx := existsWitnessAxiom (.named a)
  have hcons : ∀ O : Ontology, Satisfiable datatypeMap (wAx :: O) ↔ Satisfiable datatypeMap (O ++ [wAx]) := fun O =>
    satisfiable_congr_mem fun ax => by simp [or_comm]
  rw [hcons (absorbOntology o), hcons o]
  obtain ⟨ha0, ha1⟩ := not_usesPrefix_of_not_usesAbsorbPrefix ha
  have hw : ∀ pre : String, pre.toList.head? = some 'u' →
      a.startsWith pre = false →
      ∀ ax ∈ [wAx], axiomUsesPrefix pre ax = false := by
    intro pre hhead hpa ax hax
    rw [List.mem_singleton.mp hax]
    simp [wAx, existsWitnessAxiom, axiomUsesPrefix, exprUsesPrefix, hpa,
      not_prefix_thing_of_head_u hhead]
  exact absorbOntology_append_sat_iff o [wAx]
    (hw absorbPrefix (by decide) ha0)
    (hw subAbsorbBasePrefix (by decide) ha1)

end

#print axioms absorbOntology_sat_iff
#print axioms absorbOntology_append_sat_iff

end Sabrina.OWL2.RoleAbsorption
