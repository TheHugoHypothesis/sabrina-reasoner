import Sabrina.OWL2.Normalize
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
def absorbShape? : ClassExpr → Option (ClassExpr × ObjectProperty × ClassExpr)
  | .intersection d (.objectSome r f) => some (d, r, f)
  | .intersection d (.intersection (.objectSome r f) t) => some (.intersection d t, r, f)
  | _ => none

theorem absorbShape_spec {D : DatatypeMap} {e rest f : ClassExpr} {r : ObjectProperty}
    (h : absorbShape? e = some (rest, r, f)) (i : Interpretation D) (x : i.Object) :
    classHolds i x e ↔ classHolds i x rest ∧ ∃ y, objectHolds i r x y ∧ classHolds i y f := by
  unfold absorbShape? at h
  split at h
  · cases h; simp only [classHolds]
  · cases h; simp only [classHolds]
    exact ⟨fun ⟨hd, hs, ht⟩ => ⟨⟨hd, ht⟩, hs⟩, fun ⟨⟨hd, ht⟩, hs⟩ => ⟨hd, hs, ht⟩⟩
  · simp at h

theorem absorbShape_usesPrefix {pre : String} {e rest f : ClassExpr} {r : ObjectProperty}
    (h : absorbShape? e = some (rest, r, f)) (he : exprUsesPrefix pre e = false) :
    exprUsesPrefix pre rest = false ∧ exprUsesPrefix pre f = false := by
  unfold absorbShape? at h
  split at h
  · cases h
    simp only [exprUsesPrefix, Bool.or_eq_false_iff] at he
    exact ⟨he.1, he.2⟩
  · cases h
    simp only [exprUsesPrefix, Bool.or_eq_false_iff] at he
    exact ⟨by simp [exprUsesPrefix, he.1, he.2.2], he.2.1⟩
  · simp at h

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

/-- Move an existential conjunct to its filler, with the consequence propagated backwards. -/
private def absorbConjunctiveInclusion (sub sup : ClassExpr) : Axiom :=
  match absorbShape? sub with
  | some (rest, r, f) => .subClassOf f (.objectAll r.converse (.union (.complement rest) sup))
  | none => .subClassOf sub sup

private theorem absorbConjunctiveInclusion_holds {D : DatatypeMap} (i : Interpretation D)
    (sub sup : ClassExpr) :
    axiomHolds i (absorbConjunctiveInclusion sub sup) ↔ axiomHolds i (.subClassOf sub sup) := by
  unfold absorbConjunctiveInclusion
  split
  · rename_i rest r f hshape
    constructor
    · intro h x hx
      obtain ⟨hrest, y, hxy, hfy⟩ := (absorbShape_spec hshape i x).mp hx
      exact (h y hfy x ((objectHolds_converse i r y x).mpr hxy)).resolve_left
        (fun hn => hn hrest)
    · intro h y hy x hyx
      by_cases hrest : classHolds i x rest
      · exact .inr (h x ((absorbShape_spec hshape i x).mpr
          ⟨hrest, y, (objectHolds_converse i r y x).mp hyx, hy⟩))
      · exact .inl hrest
  · rfl

/-- Disjointness with an existential is a backward universal restriction. -/
private theorem existentialDisjoint_holds {D : DatatypeMap} (i : Interpretation D)
    (a f : ClassExpr) (r : ObjectProperty) :
    axiomHolds i (.subClassOf f (.objectAll r.converse (.complement a))) ↔
      axiomHolds i (.disjointClasses [a, .objectSome r f]) := by
  simp [axiomHolds, classHolds]
  exact ⟨fun h x ha y hxy hf => h y hf x ((objectHolds_converse i r y x).mpr hxy) ha,
    fun h y hf x hyx ha => h x ha y ((objectHolds_converse i r y x).mp hyx) hf⟩

/-- Distribute union antecedents without introducing fresh names. -/
private def splitUnionInclusion (sub sup : ClassExpr) : List Axiom :=
  match sub with
  | .union a b => splitUnionInclusion a sup ++ splitUnionInclusion b sup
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

private def rewriteDisjointPair (a b : ClassExpr) : Axiom :=
  match a, b with
  | .objectSome r f, .objectSome s g =>
    .subClassOf g (.objectAll s.converse (.complement (.objectSome r f)))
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
  · exact existentialDisjoint_holds _ _ _ _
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

private def rewriteExactInclusions : Axiom → List Axiom
  | .subClassOf a b => splitUnionInclusion a b
  | .equivalentClasses [.union a b, c] =>
    splitUnionInclusion (.union a b) c ++ splitUnionInclusion c (.union a b)
  | .equivalentClasses [a, .union b c] =>
    splitUnionInclusion a (.union b c) ++ splitUnionInclusion (.union b c) a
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

/-- Absorb definitions and replace complex antecedents and domains by model-equivalent axioms. -/
def absorbOntology (o : Ontology) : Ontology :=
  (absorbDefinitions o).flatMap rewriteExactInclusions

/-- Both absorption passes preserve satisfiability. -/
theorem absorbOntology_sat_iff {D : DatatypeMap} (o : Ontology) :
    Satisfiable D (absorbOntology o) ↔ Satisfiable D o := by
  have h : Satisfiable D (absorbOntology o) ↔ Satisfiable D (absorbDefinitions o) := by
    simpa [absorbOntology] using exactInclusions_append_sat_iff (D := D) (absorbDefinitions o) []
  exact h.trans (absorbDefinitions_sat_iff o)

/-- Both passes preserve satisfiability under added prefix-free query axioms. -/
theorem absorbOntology_append_sat_iff {D : DatatypeMap} (o q : Ontology)
    (hq : ∀ ax ∈ q, axiomUsesPrefix absorbPrefix ax = false) :
    Satisfiable D (absorbOntology o ++ q) ↔ Satisfiable D (o ++ q) :=
  (exactInclusions_append_sat_iff (absorbDefinitions o) q).trans (absorbDefinitions_append_sat_iff o q hq)

#print axioms absorbOntology_sat_iff
#print axioms absorbOntology_append_sat_iff

end Sabrina.OWL2.RoleAbsorption
