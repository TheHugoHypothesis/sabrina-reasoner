import Proofs.Frontend.Preprocess.Trivial
import Sabrina.Frontend.Preprocess.RoleAbsorption
import Proofs.Frontend.Preprocess.Normalize
import Proofs.Semantics.OWL2.QueryEntailment

/-! Proofs about `Sabrina.Frontend.Preprocess.RoleAbsorption`. -/

namespace Sabrina.OWL2.RoleAbsorption

open Sabrina.OWL2
open Sabrina.OWL2.Normalize

theorem absorbName_inj {j k : Nat} (h : absorbName j = absorbName k) : j = k :=
  Nat.repr_injective ((String.append_right_inj absorbPrefix).mp h)

theorem absorbName_startsWith (k : Nat) : (absorbName k).startsWith absorbPrefix = true := by
  simp [absorbName]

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

/-! ### Satisfiability preservation -/

theorem satisfiable_congr_mem {D : DatatypeMap} {o o' : Ontology} (h : ∀ a, a ∈ o ↔ a ∈ o') :
    Satisfiable D o ↔ Satisfiable D o' := by
  constructor
  · rintro ⟨i, assign, hs⟩; exact ⟨i, assign, fun a ha => hs a ((h a).mpr ha)⟩
  · rintro ⟨i, assign, hs⟩; exact ⟨i, assign, fun a ha => hs a ((h a).mp ha)⟩

/-- The fillers of the collected existentials do not use the prefix when `e` does not. -/
theorem collect_free {pre : String} {skip : Std.HashSet IRI} {e : ClassExpr} :
    ∀ {conj : Bool} {es : Existentials}, exprUsesPrefix pre e = false →
      (∀ p ∈ es.all, exprUsesPrefix pre p.2 = false) →
      ∀ p ∈ (Existentials.collect skip conj e es).all, exprUsesPrefix pre p.2 = false := by
  induction e with
  | intersection a b iha ihb =>
    intro conj es he hes
    simp only [exprUsesPrefix, Bool.or_eq_false_iff] at he
    exact ihb he.2 (iha he.1 hes)
  | objectSome r f ih =>
    intro conj es he hes
    simp only [Existentials.collect]
    split
    · intro p hp
      rcases Array.mem_push.mp hp with hp | rfl
      · exact ih he hes p hp
      · exact he
    · exact hes
  | _ => intro conj es _ hes; exact hes

theorem collectAll_free {pre : String} (skip : Std.HashSet IRI) (o : Ontology)
    (ho : ∀ ax ∈ o, axiomUsesPrefix pre ax = false) :
    ∀ es : Existentials, (∀ p ∈ es.all, exprUsesPrefix pre p.2 = false) →
      ∀ p ∈ (o.foldl (collectAxiom skip) es).all, exprUsesPrefix pre p.2 = false := by
  induction o with
  | nil => exact fun _ hes => hes
  | cons ax rest ih =>
    intro es hes
    refine ih (fun b hb => ho b (List.mem_cons_of_mem _ hb)) _ ?_
    have hax := ho ax (List.mem_cons_self ..)
    unfold collectAxiom
    split
    · simp only [axiomUsesPrefix, Bool.or_eq_false_iff] at hax
      exact collect_free hax.1 hes
    · exact hes

theorem name?_spec {es : Existentials} {r : ObjectProperty} {f : ClassExpr} {Y : IRI}
    (h : es.name? r f = some Y) : ∃ k, es.all[k]? = some (r, f) ∧ Y = absorbName k := by
  unfold Existentials.name? at h
  split at h
  · rename_i k _
    split at h
    · rename_i hk; cases h; exact ⟨k, hk, rfl⟩
    · cases h
  · cases h

theorem mem_axioms {es : Existentials} {ax : Axiom} :
    ax ∈ es.axioms ↔ ∃ k r f, es.all[k]? = some (r, f) ∧
      ax = .subClassOf (es.antecedent f) (.objectAll r.converse (.named (absorbName k))) := by
  simp only [Existentials.axioms, List.mem_map, Prod.exists, List.mem_zipIdx_iff_getElem?, Array.getElem?_toList]
  constructor
  · rintro ⟨r, f, k, hk, rfl⟩; exact ⟨k, r, f, hk, rfl⟩
  · rintro ⟨k, r, f, hk, rfl⟩; exact ⟨r, f, k, hk, rfl⟩

theorem antecedent_of_replace {D : DatatypeMap} {i : Interpretation D} {es : Existentials} {e : ClassExpr}
    {x : i.Object} (h : classHolds i x e → classHolds i x (es.replace e)) (hx : classHolds i x e) :
    classHolds i x (es.antecedent e) := by
  cases e with
  | intersection a b => exact h hx
  | _ => exact hx

/-- Where the axioms of the names hold, an expression implies its replacement. The filler of an existential
    is a smaller expression, so its own names are already known to be right. -/
theorem replace_of_axioms {D : DatatypeMap} {i : Interpretation D} {es : Existentials}
    (h : ∀ ax ∈ es.axioms, axiomHolds i ax) :
    ∀ (e : ClassExpr) (x : i.Object), classHolds i x e → classHolds i x (es.replace e) := by
  intro e
  induction e with
  | intersection a b iha ihb => exact fun x hx => ⟨iha x hx.1, ihb x hx.2⟩
  | objectSome r f ih =>
    intro x hx
    simp only [Existentials.replace]
    split
    · rename_i Y hY
      obtain ⟨k, hk, rfl⟩ := name?_spec hY
      obtain ⟨y, hxy, hy⟩ := hx
      exact h _ (mem_axioms.mpr ⟨k, r, f, hk, rfl⟩) y (antecedent_of_replace (ih y) hy) x
        ((objectHolds_converse i r y x).mpr hxy)
    · exact hx
  | _ => exact fun _ hx => hx

/-- Each of the first `n` names holds exactly where its existential does. -/
def NamesHold {D : DatatypeMap} (i : Interpretation D) (es : Existentials) (n : Nat) : Prop :=
  ∀ k < n, ∀ r f, es.all[k]? = some (r, f) →
    ∀ x, classHolds i x (.named (absorbName k)) ↔ classHolds i x (.objectSome r f)

theorem replace_iff_of_namesHold {D : DatatypeMap} {i : Interpretation D} {es : Existentials}
    (h : NamesHold i es es.all.size) :
    ∀ (e : ClassExpr) (x : i.Object), classHolds i x (es.replace e) ↔ classHolds i x e := by
  intro e
  induction e with
  | intersection a b iha ihb => exact fun x => and_congr (iha x) (ihb x)
  | objectSome r f _ =>
    intro x
    simp only [Existentials.replace]
    split
    · rename_i Y hY
      obtain ⟨k, hk, rfl⟩ := name?_spec hY
      exact h k (Array.getElem?_eq_some_iff.mp hk).1 r f hk x
    · exact Iff.rfl
  | _ => exact fun _ => Iff.rfl

theorem antecedent_iff_of_namesHold {D : DatatypeMap} {i : Interpretation D} {es : Existentials}
    (h : NamesHold i es es.all.size) (e : ClassExpr) (x : i.Object) :
    classHolds i x (es.antecedent e) ↔ classHolds i x e := by
  cases e with
  | intersection a b => exact replace_iff_of_namesHold h (.intersection a b) x
  | _ => exact Iff.rfl

theorem beq_absorbName_false {s : IRI} (hs : s.toList.head? = some 'h') (k : Nat) :
    (s == absorbName k) = false := by
  cases hc : (s == absorbName k)
  · rfl
  · rw [beq_iff_eq.mp hc] at hs
    simp [absorbName, absorbPrefix, String.toList_append] at hs

/-- A model of axioms without the prefix has an extension where the names hold. -/
theorem exists_namesHold {D : DatatypeMap} {es : Existentials} {o : Ontology}
    (hes : ∀ p ∈ es.all, exprUsesPrefix absorbPrefix p.2 = false)
    (ho : ∀ ax ∈ o, axiomUsesPrefix absorbPrefix ax = false)
    (h : ∃ i : Interpretation D, satisfies i o) :
    ∀ n, ∃ i : Interpretation D, satisfies i o ∧ NamesHold i es n := by
  intro n
  induction n with
  | zero => obtain ⟨i, hi⟩ := h; exact ⟨i, hi, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨i, hi, hn⟩ := ih
    cases hp : es.all[n]? with
    | none =>
      refine ⟨i, hi, fun k hk r f hkf => ?_⟩
      have hne : k ≠ n := fun e => by rw [e, hp] at hkf; cases hkf
      exact hn k (by omega) r f hkf
    | some p =>
      let P := fun x : i.Object => classHolds i x (.objectSome p.1 p.2)
      have h1 : (thing == absorbName n) = false := beq_absorbName_false (by decide) n
      have h2 : (nothing == absorbName n) = false := beq_absorbName_false (by decide) n
      have hY := absorbName_startsWith n
      refine ⟨withClass i (absorbName n) h1 h2 P, fun ax hax =>
        (axiomHolds_withClass_of_not_uses i _ _ _ P (axiomUsesClass_of_prefix hY (ho ax hax))).mpr (hi ax hax),
        fun k hk r f hkf x => ?_⟩
      have hf : exprUsesPrefix absorbPrefix (.objectSome r f) = false :=
        hes (r, f) (Array.mem_of_getElem? hkf)
      refine Iff.trans ?_ (classHolds_withClass_of_not_uses i _ h1 h2 P (exprUsesClass_of_prefix hY hf) x).symm
      by_cases hkn : k = n
      · subst hkn
        rw [hp] at hkf
        cases hkf
        exact classHolds_withClass_self i _ h1 h2 P x
      · have hne : exprUsesClass (absorbName n) (.named (absorbName k)) = false := by
          simp only [exprUsesClass, beq_eq_false_iff_ne]
          exact fun e => hkn (absorbName_inj e)
        exact (classHolds_withClass_of_not_uses i _ h1 h2 P hne x).trans (hn k (by omega) r f hkf x)

/-- Naming the existentials preserves satisfiability under added axioms without the prefix. -/
theorem nameExistentials_append_sat_iff {D : DatatypeMap} (o q : Ontology)
    (hq : ∀ ax ∈ q, axiomUsesPrefix absorbPrefix ax = false) (skip : Std.HashSet IRI := {}) :
    Satisfiable D (nameExistentials o skip ++ q) ↔ Satisfiable D (o ++ q) := by
  unfold nameExistentials
  split
  case isFalse => exact Iff.rfl
  rename_i hall
  have ho : ∀ ax ∈ o, axiomUsesPrefix absorbPrefix ax = false := fun ax hax => by
    simpa using List.all_eq_true.mp hall ax hax
  have hes := collectAll_free skip o ho {} (by simp)
  generalize o.foldl (collectAxiom skip) {} = es at hes
  constructor
  · rintro ⟨i, assign, hs⟩
    refine ⟨i, assign, fun ax hax => ?_⟩
    rcases List.mem_append.mp hax with hax | hax
    · have hs' := hs (es.inclusion ax) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hax)))
      have names := replace_of_axioms (i := i.withAnonymous assign) (es := es) fun b hb =>
        hs b (List.mem_append_left _ (List.mem_append_right _ hb))
      cases ax with
      | subClassOf lhs sup => exact fun x hx => hs' x (antecedent_of_replace (names lhs x) hx)
      | _ => exact hs'
    · exact hs ax (List.mem_append_right _ hax)
  · rintro ⟨i, assign, hs⟩
    obtain ⟨j, hj, names⟩ := exists_namesHold (es := es) hes
      (fun ax hax => (List.mem_append.mp hax).elim (ho ax) (hq ax)) ⟨i.withAnonymous assign, hs⟩ es.all.size
    refine ⟨j, satisfies_models fun ax hax => ?_⟩
    rcases List.mem_append.mp hax with hax | hax
    · rcases List.mem_append.mp hax with hax | hax
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hax
        have hb' := hj b (List.mem_append_left _ hb)
        cases b with
        | subClassOf lhs sup => exact fun x hx => hb' x ((antecedent_iff_of_namesHold names lhs x).mp hx)
        | _ => exact hb'
      · obtain ⟨k, r, f, hk, rfl⟩ := mem_axioms.mp hax
        exact fun y hy x hyx => (names k (Array.getElem?_eq_some_iff.mp hk).1 r f hk x).mpr
          ⟨y, (objectHolds_converse j r y x).mp hyx, (antecedent_iff_of_namesHold names f y).mp hy⟩
    · exact hj ax (List.mem_append_right _ hax)

private theorem absorbBareExistential_holds {D : DatatypeMap} (i : Interpretation D)
    (skip : Std.HashSet IRI) (sub sup : ClassExpr) :
    axiomHolds i (absorbBareExistential skip sub sup) ↔ axiomHolds i (.subClassOf sub sup) := by
  cases sub <;> try rfl
  rename_i r f
  simp only [absorbBareExistential]
  split
  · simp only [axiomHolds, classHolds]
    exact ⟨fun h x ⟨y, hxy, hy⟩ => h y hy x ((objectHolds_converse i r y x).mpr hxy),
      fun h y hy x hyx => h x ⟨y, (objectHolds_converse i r y x).mp hyx, hy⟩⟩
  · rfl

private theorem absorbConjunctiveInclusion_holds {D : DatatypeMap} (i : Interpretation D)
    (skip : Std.HashSet IRI) (sub sup : ClassExpr) :
    axiomHolds i (absorbConjunctiveInclusion skip sub sup) ↔ axiomHolds i (.subClassOf sub sup) := by
  unfold absorbConjunctiveInclusion
  split
  · rename_i rest r f hshape
    split
    · constructor
      · intro h x hx
        obtain ⟨hrest, y, hxy, hfy⟩ := (existsShape_spec hshape i x).mp hx
        exact (h y hfy x ((objectHolds_converse i r y x).mpr hxy)).resolve_left
          (fun hn => hn hrest)
      · intro h y hy x hyx
        by_cases hrest : classHolds i x rest
        · exact .inr (h x ((existsShape_spec hshape i x).mpr
            ⟨hrest, y, (objectHolds_converse i r y x).mp hyx, hy⟩))
        · exact .inl hrest
    · exact absorbBareExistential_holds i skip sub sup
  · exact absorbBareExistential_holds i skip sub sup

/-- Disjointness with an existential is a backward universal restriction. -/
private theorem existentialDisjoint_holds {D : DatatypeMap} (i : Interpretation D)
    (a f : ClassExpr) (r : ObjectProperty) :
    axiomHolds i (.subClassOf f (.objectAll r.converse (.complement a))) ↔
      axiomHolds i (.disjointClasses [a, .objectSome r f]) := by
  simp [axiomHolds, classHolds]
  exact ⟨fun h x ha y hxy hf => h y hf x ((objectHolds_converse i r y x).mpr hxy) ha,
    fun h y hf x hyx ha => h x ha y ((objectHolds_converse i r y x).mp hyx) hf⟩

private theorem satisfies_append_iff {D : DatatypeMap} (i : Interpretation D) (o q : Ontology) :
    satisfies i (o ++ q) ↔ satisfies i o ∧ satisfies i q := by
  simp only [satisfies, List.mem_append]
  exact ⟨fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩,
    fun ⟨h₁, h₂⟩ a ha => ha.elim (h₁ a) (h₂ a)⟩

private theorem satisfies_singleton_iff {D : DatatypeMap} (i : Interpretation D) (ax : Axiom) :
    satisfies i [ax] ↔ axiomHolds i ax := by
  simp [satisfies]

private theorem splitUnionInclusion_holds {D : DatatypeMap} (i : Interpretation D)
    (skip : Std.HashSet IRI) (sub sup : ClassExpr) :
    satisfies i (splitUnionInclusion skip sub sup) ↔ axiomHolds i (.subClassOf sub sup) := by
  induction sub <;>
    try exact (satisfies_singleton_iff _ _).trans (absorbConjunctiveInclusion_holds _ _ _ _)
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

theorem equivalentPair_holds {D : DatatypeMap} (i : Interpretation D) (a b : ClassExpr) :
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

private theorem existentialDisjoint_holds_sym {D : DatatypeMap} (i : Interpretation D)
    (f b : ClassExpr) (r : ObjectProperty) :
    axiomHolds i (.subClassOf f (.objectAll r.converse (.complement b))) ↔
      axiomHolds i (.disjointClasses [.objectSome r f, b]) := by
  simp [axiomHolds, classHolds]
  exact ⟨fun h x y hxy hf hb => h y hf x ((objectHolds_converse i r y x).mpr hxy) hb,
    fun h y hf x hyx hb => h x y ((objectHolds_converse i r y x).mp hyx) hf hb⟩

private theorem rewriteDisjointPair_holds {D : DatatypeMap} (i : Interpretation D)
    (skip : Std.HashSet IRI) (a b : ClassExpr) :
    axiomHolds i (rewriteDisjointPair skip a b) ↔ ∀ x, ¬ (classHolds i x a ∧ classHolds i x b) := by
  have equivalent :
      axiomHolds i (.disjointClasses [a, b]) ↔ ∀ x, ¬ (classHolds i x a ∧ classHolds i x b) := by
    rw [axiomHolds, List.pairwise_cons]
    simp only [List.mem_singleton, forall_eq, List.pairwise_singleton, and_true]
  apply Iff.trans _ equivalent
  unfold rewriteDisjointPair
  split
  · dsimp only
    split
    · exact existentialDisjoint_holds_sym _ _ _ _
    · split
      · exact existentialDisjoint_holds _ _ _ _
      · rfl
  · split
    · exact existentialDisjoint_holds _ _ _ _
    · rfl
  · split
    · exact existentialDisjoint_holds_sym _ _ _ _
    · rfl
  · rfl

private theorem rewriteDisjoint_holds {D : DatatypeMap} (i : Interpretation D)
    (skip : Std.HashSet IRI) (cs : List ClassExpr) :
    satisfies i (rewriteDisjoint skip cs) ↔ axiomHolds i (.disjointClasses cs) := by
  induction cs with
  | nil => simp [rewriteDisjoint, satisfies, axiomHolds]
  | cons a cs ih =>
    simp only [rewriteDisjoint, satisfies_append_iff, ih, axiomHolds, List.pairwise_cons]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h b hb
      exact (rewriteDisjointPair_holds i skip a b).mp (h _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
    · intro h ax ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (rewriteDisjointPair_holds i skip a b).mpr (h b hb)

private theorem rewriteExactInclusions_holds {D : DatatypeMap} (i : Interpretation D)
    (skip : Std.HashSet IRI) (ax : Axiom) :
    satisfies i (rewriteExactInclusions skip ax) ↔ axiomHolds i ax := by
  unfold rewriteExactInclusions
  split
  · exact splitUnionInclusion_holds _ _ _ _
  · rw [satisfies_append_iff, splitUnionInclusion_holds, splitUnionInclusion_holds, equivalentPair_holds]
  · rw [satisfies_append_iff, splitUnionInclusion_holds, splitUnionInclusion_holds, equivalentPair_holds]
  · split
    · exact satisfies_singleton_iff _ _
    · rw [satisfies_append_iff, splitUnionInclusion_holds, splitUnionInclusion_holds, equivalentPair_holds]
  · split
    · exact rewriteDisjoint_holds _ _ _
    · exact satisfies_singleton_iff _ _
  · split
    · exact (satisfies_singleton_iff _ _).trans (converseRange_holds _ _ _)
    · exact satisfies_singleton_iff _ _
  · exact satisfies_singleton_iff _ _

private theorem splitDefinition_holds {D : DatatypeMap} (i : Interpretation D) (ax : Axiom) :
    satisfies i (splitDefinition ax) ↔ axiomHolds i ax := by
  unfold splitDefinition
  split
  · rename_i X e
    split
    · rename_i rest r f hshape
      rw [equivalentPair_holds, show ∀ a b : Axiom, [a, b] = [a] ++ [b] from fun _ _ => rfl, satisfies_append_iff,
        satisfies_singleton_iff, satisfies_singleton_iff]
      refine and_congr_right fun _ => ⟨fun h x hx => h x ((absorbShape_spec hshape i x).mp hx),
        fun h x hx => h x ((absorbShape_spec hshape i x).mpr hx)⟩
    · exact satisfies_singleton_iff _ _
  · exact satisfies_singleton_iff _ _

/-- Rewriting each axiom to axioms with the same meaning preserves satisfiability. -/
private theorem flatMap_append_sat_iff {D : DatatypeMap} {g : Axiom → List Axiom}
    (hg : ∀ (i : Interpretation D) ax, satisfies i (g ax) ↔ axiomHolds i ax) (o q : Ontology) :
    Satisfiable D (o.flatMap g ++ q) ↔ Satisfiable D (o ++ q) := by
  unfold Satisfiable models
  refine exists_congr fun i => exists_congr fun assign => ?_
  rw [satisfies_append_iff, satisfies_append_iff]
  refine and_congr_left fun _ => ⟨fun h a ha => (hg _ a).mp fun b hb => h _ (List.mem_flatMap.mpr ⟨a, ha, hb⟩),
    fun h b hb => ?_⟩
  obtain ⟨a, ha, hab⟩ := List.mem_flatMap.mp hb
  exact (hg _ a).mpr (h _ ha) _ hab

/-- Absorption (skipping `skip` roles) preserves satisfiability under added prefix-free axioms. -/
theorem absorbOntologyWithSkip_append_sat_iff {D : DatatypeMap} (skip : Std.HashSet IRI)
    (o q : Ontology) (hq : ∀ ax ∈ q, axiomUsesPrefix absorbPrefix ax = false) :
    Satisfiable D (absorbOntologyWithSkip skip o ++ q) ↔ Satisfiable D (o ++ q) :=
  (flatMap_append_sat_iff (fun i ax => rewriteExactInclusions_holds i skip ax) _ q).trans <|
    (nameExistentials_append_sat_iff _ q hq skip).trans <|
    (flatMap_append_sat_iff splitDefinition_holds _ q).trans <|
    flatMap_append_sat_iff Trivial.simplified_holds o q

/-- Absorption preserves satisfiability under added axioms that do not use the reserved
    prefix, such as the witness axiom of a subsumption query. -/
theorem absorbOntology_append_sat_iff {D : DatatypeMap} (o q : Ontology)
    (hq : ∀ ax ∈ q, axiomUsesPrefix absorbPrefix ax = false) :
    Satisfiable D (absorbOntology o ++ q) ↔ Satisfiable D (o ++ q) :=
  absorbOntologyWithSkip_append_sat_iff {} o q hq

theorem absorbOntologySat_append_sat_iff {D : DatatypeMap} (o q : Ontology)
    (hq : ∀ ax ∈ q, axiomUsesPrefix absorbPrefix ax = false) :
    Satisfiable D (absorbOntologySat o ++ q) ↔ Satisfiable D (o ++ q) :=
  absorbOntologyWithSkip_append_sat_iff {} o q hq

/-- Absorption preserves satisfiability. -/
theorem absorbOntology_sat_iff {D : DatatypeMap} (o : Ontology) :
    Satisfiable D (absorbOntology o) ↔ Satisfiable D o := by
  simpa using absorbOntology_append_sat_iff (D := D) o [] (by simp)

theorem absorbOntologySat_sat_iff {D : DatatypeMap} (o : Ontology) :
    Satisfiable D (absorbOntologySat o) ↔ Satisfiable D o := by
  simpa using absorbOntologySat_append_sat_iff (D := D) o [] (by simp)

section
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.Datatypes (datatypeMap)

theorem entails_iff_not_sat_counter {O : Ontology} {qAx wAx : Axiom}
    (hneg : negateQueryAxiom qAx = some wAx) :
    Entails datatypeMap O [qAx] ↔ ¬ Satisfiable datatypeMap (wAx :: O) := by
  rw [counterexample_sat_iff O hneg]
  exact Classical.not_not.symm

theorem not_prefix_thing_of_head_u {pre : String} (hhead : pre.toList.head? = some 'u') :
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
  have hw : ∀ pre : String, pre.toList.head? = some 'u' →
      a.startsWith pre = false → b.startsWith pre = false →
      ∀ ax ∈ [wAx], axiomUsesPrefix pre ax = false := by
    intro pre hhead hpa hpb ax hax
    rw [List.mem_singleton.mp hax]
    simp [wAx, existsWitnessAxiom, axiomUsesPrefix, exprUsesPrefix, hpa, hpb,
      not_prefix_thing_of_head_u hhead]
  exact absorbOntology_append_sat_iff o [wAx] (hw absorbPrefix (by decide) ha hb)

theorem entails_unsat_iff_not_sat_witness (O : Ontology) (a : IRI) :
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
  have hw : ∀ pre : String, pre.toList.head? = some 'u' →
      a.startsWith pre = false →
      ∀ ax ∈ [wAx], axiomUsesPrefix pre ax = false := by
    intro pre hhead hpa ax hax
    rw [List.mem_singleton.mp hax]
    simp [wAx, existsWitnessAxiom, axiomUsesPrefix, exprUsesPrefix, hpa,
      not_prefix_thing_of_head_u hhead]
  exact absorbOntology_append_sat_iff o [wAx] (hw absorbPrefix (by decide) ha)

theorem absorbOntologySat_entails_subClass_iff {o : Ontology} {a b : IRI}
    (ha : usesAbsorbPrefix a = false) (hb : usesAbsorbPrefix b = false) :
    Entails datatypeMap (absorbOntologySat o) [.subClassOf (.named a) (.named b)] ↔
      Entails datatypeMap o [.subClassOf (.named a) (.named b)] := by
  have hneg : negateQueryAxiom (.subClassOf (.named a) (.named b)) =
      some (existsWitnessAxiom (.intersection (.named a) (.complement (.named b)))) := rfl
  rw [entails_iff_not_sat_counter hneg, entails_iff_not_sat_counter hneg]
  apply not_congr
  let wAx := existsWitnessAxiom (.intersection (.named a) (.complement (.named b)))
  have hcons : ∀ O : Ontology, Satisfiable datatypeMap (wAx :: O) ↔ Satisfiable datatypeMap (O ++ [wAx]) := fun O =>
    satisfiable_congr_mem fun ax => by simp [or_comm]
  rw [hcons (absorbOntologySat o), hcons o]
  have hw : ∀ pre : String, pre.toList.head? = some 'u' →
      a.startsWith pre = false → b.startsWith pre = false →
      ∀ ax ∈ [wAx], axiomUsesPrefix pre ax = false := by
    intro pre hhead hpa hpb ax hax
    rw [List.mem_singleton.mp hax]
    simp [wAx, existsWitnessAxiom, axiomUsesPrefix, exprUsesPrefix, hpa, hpb,
      not_prefix_thing_of_head_u hhead]
  exact absorbOntologySat_append_sat_iff o [wAx] (hw absorbPrefix (by decide) ha hb)

theorem absorbOntologySat_entails_unsat_iff {o : Ontology} {a : IRI}
    (ha : usesAbsorbPrefix a = false) :
    Entails datatypeMap (absorbOntologySat o) [.subClassOf (.named a) (.named nothing)] ↔
      Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] := by
  rw [entails_unsat_iff_not_sat_witness, entails_unsat_iff_not_sat_witness]
  apply not_congr
  let wAx := existsWitnessAxiom (.named a)
  have hcons : ∀ O : Ontology, Satisfiable datatypeMap (wAx :: O) ↔ Satisfiable datatypeMap (O ++ [wAx]) := fun O =>
    satisfiable_congr_mem fun ax => by simp [or_comm]
  rw [hcons (absorbOntologySat o), hcons o]
  have hw : ∀ pre : String, pre.toList.head? = some 'u' →
      a.startsWith pre = false →
      ∀ ax ∈ [wAx], axiomUsesPrefix pre ax = false := by
    intro pre hhead hpa ax hax
    rw [List.mem_singleton.mp hax]
    simp [wAx, existsWitnessAxiom, axiomUsesPrefix, exprUsesPrefix, hpa,
      not_prefix_thing_of_head_u hhead]
  exact absorbOntologySat_append_sat_iff o [wAx] (hw absorbPrefix (by decide) ha)

end

#print axioms absorbOntology_sat_iff

#print axioms absorbOntology_append_sat_iff

end Sabrina.OWL2.RoleAbsorption
