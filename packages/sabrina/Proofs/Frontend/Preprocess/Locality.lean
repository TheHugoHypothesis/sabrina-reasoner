import Init.Internal.Order.While
import Sabrina.Frontend.Preprocess.Locality
import Proofs.Semantics.OWL2.Profile

/-! Proofs about `Sabrina.Frontend.Preprocess.Locality`. -/

namespace Sabrina.OWL2.ModuleExtraction

open Sabrina.OWL2
open Sabrina.OWL2.Profile

/-! ### 1. Anti-Monotonicity & Least-Fixed-Point Minimality of `extractBotModule` -/

/-- On the symbols of `s`, those of `σ₁` are in `σ₂`. -/
private def SubsetOn (s σ₁ σ₂ : Sig) : Prop :=
  (∀ c, s.hasCls c = true → σ₁.hasCls c = true → σ₂.hasCls c = true) ∧
  (∀ r, s.hasObj r = true → σ₁.hasObj r = true → σ₂.hasObj r = true) ∧
  (∀ p, s.hasData p = true → σ₁.hasData p = true → σ₂.hasData p = true)

private theorem SubsetOn.mono {s s' σ₁ σ₂ : Sig} (h : SubsetOn s σ₁ σ₂) (hs : s'.Subset s) :
    SubsetOn s' σ₁ σ₂ :=
  ⟨fun c hc => h.1 c (hs.1 c hc), fun c hc => h.2.1 c (hs.2.1 c hc), fun c hc => h.2.2 c (hs.2.2 c hc)⟩

private theorem isBotObjProp_on {s σ₁ σ₂ : Sig} {r : ObjectProperty}
    (hr : objPropIRI r ≠ topObjectProperty → objPropIRI r ≠ bottomObjectProperty → s.hasObj (objPropIRI r) = true)
    (hsub : SubsetOn s σ₁ σ₂) (h : isBotObjProp σ₂ r = true) : isBotObjProp σ₁ r = true := by
  simp only [isBotObjProp, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', beq_iff_eq] at h ⊢
  by_cases hb : objPropIRI r = bottomObjectProperty
  · exact Or.inl hb
  · obtain ⟨h2, h3⟩ := h.resolve_left hb
    refine Or.inr ⟨h2, ?_⟩
    cases h1 : σ₁.hasObj (objPropIRI r)
    · rfl
    · exact absurd (hsub.2.1 _ (hr h2 hb) h1) (by simp [h3])

private theorem isBotDataProp_on {s σ₁ σ₂ : Sig} {p : IRI}
    (hp : p ≠ topDataProperty → p ≠ bottomDataProperty → s.hasData p = true)
    (hsub : SubsetOn s σ₁ σ₂) (h : isBotDataProp σ₂ p = true) : isBotDataProp σ₁ p = true := by
  simp only [isBotDataProp, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', beq_iff_eq] at h ⊢
  by_cases hb : p = bottomDataProperty
  · exact Or.inl hb
  · obtain ⟨h2, h3⟩ := h.resolve_left hb
    refine Or.inr ⟨h2, ?_⟩
    cases h1 : σ₁.hasData p
    · rfl
    · exact absurd (hsub.2.2 _ (hp h2 hb) h1) (by simp [h3])

private theorem isBotNamed_on {s σ₁ σ₂ : Sig} {c : IRI}
    (hc : c ≠ thing → c ≠ nothing → s.hasCls c = true)
    (hsub : SubsetOn s σ₁ σ₂) (h : isBotExpr σ₂ (.named c) = true) : isBotExpr σ₁ (.named c) = true := by
  simp only [isBotExpr, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', beq_iff_eq] at h ⊢
  by_cases hb : c = nothing
  · exact Or.inl hb
  · obtain ⟨h2, h3⟩ := h.resolve_left hb
    refine Or.inr ⟨h2, ?_⟩
    cases h1 : σ₁.hasCls c
    · rfl
    · exact absurd (hsub.1 _ (hc h2 hb) h1) (by simp [h3])

private theorem isBotTopExpr_on {σ₁ σ₂ : Sig} (c : ClassExpr) (hsub : SubsetOn (exprSig c) σ₁ σ₂) :
    (isBotExpr σ₂ c = true → isBotExpr σ₁ c = true) ∧
    (isTopExpr σ₂ c = true → isTopExpr σ₁ c = true) := by
  induction c with
  | named cn => exact ⟨isBotNamed_on (Sig.hasCls_addCls_self _ _) hsub, id⟩
  | complement a ih =>
    exact ⟨(ih hsub).2, (ih hsub).1⟩
  | intersection a b iha ihb =>
    have iha := iha (hsub.mono (Sig.subset_union_left _ _))
    have ihb := ihb (hsub.mono (Sig.subset_union_right _ _))
    constructor
    · intro h
      simp only [isBotExpr, Bool.or_eq_true] at h ⊢
      exact h.elim (Or.inl ∘ iha.1) (Or.inr ∘ ihb.1)
    · intro h
      simp only [isTopExpr, Bool.and_eq_true] at h ⊢
      exact ⟨iha.2 h.1, ihb.2 h.2⟩
  | union a b iha ihb =>
    have iha := iha (hsub.mono (Sig.subset_union_left _ _))
    have ihb := ihb (hsub.mono (Sig.subset_union_right _ _))
    constructor
    · intro h
      simp only [isBotExpr, Bool.and_eq_true] at h ⊢
      exact ⟨iha.1 h.1, ihb.1 h.2⟩
    · intro h
      simp only [isTopExpr, Bool.or_eq_true] at h ⊢
      exact h.elim (Or.inl ∘ iha.2) (Or.inr ∘ ihb.2)
  | oneOf _ => exact ⟨id, id⟩
  | objectSome r a ih =>
    have ih := ih (hsub.mono (Sig.subset_addObj _ _))
    constructor
    · intro h
      simp only [isBotExpr, Bool.or_eq_true] at h ⊢
      exact h.elim (Or.inl ∘ isBotObjProp_on (Sig.hasObj_addObj_self _ _) hsub) (Or.inr ∘ ih.1)
    · intro h; exact h
  | objectAll r a ih =>
    have ih := ih (hsub.mono (Sig.subset_addObj _ _))
    constructor
    · intro h; exact h
    · intro h
      simp only [isTopExpr, Bool.or_eq_true] at h ⊢
      exact h.elim (Or.inl ∘ isBotObjProp_on (Sig.hasObj_addObj_self _ _) hsub) (Or.inr ∘ ih.2)
  | objectValue r _ => exact ⟨isBotObjProp_on (Sig.hasObj_addObj_self _ _) hsub, id⟩
  | objectSelf r => exact ⟨isBotObjProp_on (Sig.hasObj_addObj_self _ _) hsub, id⟩
  | objectMin n r a ih =>
    have ih := ih (hsub.mono (Sig.subset_addObj _ _))
    constructor
    · intro h
      simp only [isBotExpr, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      exact ⟨h.1, h.2.elim (Or.inl ∘ isBotObjProp_on (Sig.hasObj_addObj_self _ _) hsub) (Or.inr ∘ ih.1)⟩
    · intro h; exact h
  | objectMax n r a ih =>
    have ih := ih (hsub.mono (Sig.subset_addObj _ _))
    constructor
    · intro h; exact h
    · intro h
      simp only [isTopExpr, Bool.or_eq_true] at h ⊢
      exact h.elim (Or.inl ∘ isBotObjProp_on (Sig.hasObj_addObj_self _ _) hsub) (Or.inr ∘ ih.1)
  | objectExact n r a ih =>
    have ih := ih (hsub.mono (Sig.subset_addObj _ _))
    constructor
    · intro h
      simp only [isBotExpr, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      exact ⟨h.1, h.2.elim (Or.inl ∘ isBotObjProp_on (Sig.hasObj_addObj_self _ _) hsub) (Or.inr ∘ ih.1)⟩
    · intro h; exact h
  | dataSome p _ => exact ⟨isBotDataProp_on (Sig.hasData_addData_self _ _) hsub, id⟩
  | dataAll p _ => exact ⟨id, isBotDataProp_on (Sig.hasData_addData_self _ _) hsub⟩
  | dataValue p _ => exact ⟨isBotDataProp_on (Sig.hasData_addData_self _ _) hsub, id⟩
  | dataMin n p _ =>
    constructor
    · intro h
      simp only [isBotExpr, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, isBotDataProp_on (Sig.hasData_addData_self _ _) hsub h.2⟩
    · intro h; exact h
  | dataMax n p _ => exact ⟨id, isBotDataProp_on (Sig.hasData_addData_self _ _) hsub⟩
  | dataExact n p _ =>
    constructor
    · intro h
      simp only [isBotExpr, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, isBotDataProp_on (Sig.hasData_addData_self _ _) hsub h.2⟩
    · intro h; exact h

private theorem atMostOne_antitone {α : Type} {p q : α → Bool} {xs : List α}
    (hpq : ∀ x ∈ xs, p x = true → q x = true) (h : atMostOne q xs = true) :
    atMostOne p xs = true := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    simp only [atMostOne] at h ⊢
    cases hqx : q x
    · simp only [hqx, Bool.false_eq_true, ↓reduceIte] at h
      have hpx : p x = false := by
        cases hp : p x
        · rfl
        · exact absurd (hpq x (List.mem_cons_self ..) hp) (by simp [hqx])
      simp only [hpx, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun y hy => hpq y (List.mem_cons_of_mem _ hy)) h
    · simp only [hqx, ↓reduceIte, List.all_eq_true, Bool.not_eq_true'] at h
      have htail : ∀ y ∈ tail, p y = false := fun y hy => by
        cases hp : p y
        · rfl
        · exact absurd (hpq y (List.mem_cons_of_mem _ hy) hp) (by simp [h y hy])
      cases hpx : p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        clear h hqx hpx ih hpq
        induction tail with
        | nil => rfl
        | cons z rest ihr =>
          simp only [atMostOne, htail z (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]
          exact ihr (fun y hy => htail y (List.mem_cons_of_mem _ hy))
      · simp only [↓reduceIte, List.all_eq_true, Bool.not_eq_true']
        exact htail

/-- Whether an axiom is ⊥-local depends on its own symbols only. -/
private theorem isBotLocalAxiom_on {σ₁ σ₂ : Sig} {a : Axiom} (hsub : SubsetOn (axiomSig a) σ₁ σ₂)
    (h : isBotLocalAxiom σ₂ a = true) : isBotLocalAxiom σ₁ a = true := by
  cases a with
  | subClassOf c1 c2 =>
    simp only [isBotLocalAxiom, Bool.or_eq_true] at h ⊢
    exact h.elim (Or.inl ∘ (isBotTopExpr_on c1 (hsub.mono (Sig.subset_union_left _ _))).1) (Or.inr ∘ (isBotTopExpr_on c2 (hsub.mono (Sig.subset_union_right _ _))).2)
  | equivalentClasses cs =>
    simp only [isBotLocalAxiom, Bool.or_eq_true, List.all_eq_true] at h ⊢
    exact h.elim (fun hb => Or.inl fun c hc => (isBotTopExpr_on c (hsub.mono (exprListSig_mem hc))).1 (hb c hc))
      (fun ht => Or.inr fun c hc => (isBotTopExpr_on c (hsub.mono (exprListSig_mem hc))).2 (ht c hc))
  | disjointClasses cs =>
    refine atMostOne_antitone (fun c hm hc => ?_) h
    simp only [Bool.not_eq_true'] at hc ⊢
    cases hb : isBotExpr σ₂ c
    · rfl
    · exact absurd ((isBotTopExpr_on c (hsub.mono (exprListSig_mem hm))).1 hb) (by simp [hc])
  | disjointUnion hd cs =>
    simp only [isBotLocalAxiom, Bool.and_eq_true, List.all_eq_true] at h ⊢
    exact ⟨isBotNamed_on (Sig.hasCls_addCls_self _ _) hsub h.1, fun c hc => (isBotTopExpr_on c (hsub.mono ((exprListSig_mem hc).trans (Sig.subset_addCls _ _)))).1 (h.2 c hc)⟩
  | subObjectProperty r s =>
    simp only [isBotLocalAxiom, Bool.or_eq_true] at h ⊢
    exact h.elim (Or.inl ∘ isBotObjProp_on (fun h1 h2 => (Sig.subset_addObj _ _).2.1 _ (Sig.hasObj_addObj_self _ _ h1 h2)) hsub) Or.inr
  | subObjectPropertyChain rs s =>
    simp only [isBotLocalAxiom, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h ⊢
    exact h.elim (fun ⟨hne, r, hr, hbot⟩ => Or.inl ⟨hne, r, hr, isBotObjProp_on (fun h1 h2 => (Sig.subset_addObj _ _).2.1 _ (objListSig_mem hr h1 h2)) hsub hbot⟩) Or.inr
  | equivalentObjectProperties rs =>
    simp only [isBotLocalAxiom, Bool.or_eq_true, List.all_eq_true] at h ⊢
    exact h.elim (fun hb => Or.inl fun r hr => isBotObjProp_on (objListSig_mem hr) hsub (hb r hr)) Or.inr
  | disjointObjectProperties rs =>
    refine atMostOne_antitone (fun r hm hr => ?_) h
    simp only [Bool.not_eq_true'] at hr ⊢
    cases hb : isBotObjProp σ₂ r
    · rfl
    · exact absurd (isBotObjProp_on (objListSig_mem hm) hsub hb) (by simp [hr])
  | inverseObjectProperties r s =>
    simp only [isBotLocalAxiom, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    exact h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨isBotObjProp_on (fun h1 h2 => (Sig.subset_addObj _ _).2.1 _ (Sig.hasObj_addObj_self _ _ h1 h2)) hsub h1, isBotObjProp_on (Sig.hasObj_addObj_self _ _) hsub h2⟩) Or.inr
  | objectPropertyDomain r c | objectPropertyRange r c =>
    simp only [isBotLocalAxiom, Bool.or_eq_true] at h ⊢
    exact h.elim (Or.inl ∘ isBotObjProp_on (Sig.hasObj_addObj_self _ _) hsub) (Or.inr ∘ (isBotTopExpr_on c (hsub.mono (Sig.subset_addObj _ _))).2)
  | functionalObjectProperty r | inverseFunctionalObjectProperty r
  | irreflexiveObjectProperty r | symmetricObjectProperty r
  | asymmetricObjectProperty r | transitiveObjectProperty r =>
    exact isBotObjProp_on (Sig.hasObj_addObj_self _ _) hsub h
  | reflexiveObjectProperty _ => exact h
  | subDataProperty r s =>
    simp only [isBotLocalAxiom, Bool.or_eq_true] at h ⊢
    exact h.elim (Or.inl ∘ isBotDataProp_on (fun h1 h2 => (Sig.subset_addData _ _).2.2 _ (Sig.hasData_addData_self _ _ h1 h2)) hsub) Or.inr
  | equivalentDataProperties rs =>
    simp only [isBotLocalAxiom, Bool.or_eq_true, List.all_eq_true] at h ⊢
    exact h.elim (fun hb => Or.inl fun p hp => isBotDataProp_on (dataListSig_mem hp) hsub (hb p hp)) Or.inr
  | disjointDataProperties rs =>
    refine atMostOne_antitone (fun p hm hp => ?_) h
    simp only [Bool.not_eq_true'] at hp ⊢
    cases hb : isBotDataProp σ₂ p
    · rfl
    · exact absurd (isBotDataProp_on (dataListSig_mem hm) hsub hb) (by simp [hp])
  | dataPropertyDomain r c =>
    simp only [isBotLocalAxiom, Bool.or_eq_true] at h ⊢
    exact h.elim (Or.inl ∘ isBotDataProp_on (Sig.hasData_addData_self _ _) hsub) (Or.inr ∘ (isBotTopExpr_on c (hsub.mono (Sig.subset_addData _ _))).2)
  | dataPropertyRange r _ | functionalDataProperty r =>
    exact isBotDataProp_on (Sig.hasData_addData_self _ _) hsub h
  | datatypeDefinition _ _ | sameIndividuals _ | differentIndividuals _ => exact h
  | hasKey c rs ds =>
    simp only [isBotLocalAxiom, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with (hc | ⟨r, hr, hrb⟩) | ⟨p, hp, hpb⟩
    · exact Or.inl (Or.inl ((isBotTopExpr_on c (hsub.mono ((Sig.subset_union_left _ _).trans (Sig.subset_union_left _ _)))).1 hc))
    · exact Or.inl (Or.inr ⟨r, hr, isBotObjProp_on (fun h1 h2 => ((Sig.subset_union_right _ _).trans (Sig.subset_union_left _ _)).2.1 _
        (objListSig_mem hr h1 h2)) hsub hrb⟩)
    · exact Or.inr ⟨p, hp, isBotDataProp_on (fun h1 h2 => (Sig.subset_union_right _ _).2.2 _ (dataListSig_mem hp h1 h2)) hsub hpb⟩
  | classAssertion c _ => exact (isBotTopExpr_on c hsub).2 h
  | objectAssertion _ _ _ | dataAssertion _ _ _ => exact h
  | negativeObjectAssertion r _ _ => exact isBotObjProp_on (Sig.hasObj_addObj_self _ _) hsub h
  | negativeDataAssertion p _ _ => exact isBotDataProp_on (Sig.hasData_addData_self _ _) hsub h

/-- Syntactic ⊥-locality is anti-monotone with respect to signature inclusion:
    shrinking `σ` can only preserve ⊥-locality. -/
theorem isBotLocalAxiom_antitone {σ₁ σ₂ : Sig} (hsub : σ₁.Subset σ₂) {a : Axiom}
    (h : isBotLocalAxiom σ₂ a = true) : isBotLocalAxiom σ₁ a = true :=
  isBotLocalAxiom_on ⟨fun c _ => hsub.1 c, fun r _ => hsub.2.1 r, fun p _ => hsub.2.2 p⟩ h

/-- An axiom ⊥-local for `σ₁` is ⊥-local for a signature that has no symbol of the axiom outside `σ₁`. -/
theorem isBotLocalAxiom_of_shared {σ σ₁ : Sig} {a : Axiom} (h : isBotLocalAxiom σ₁ a = true)
    (hc : ∀ c ∈ (axiomSig a).cls, σ.hasCls c = true → σ₁.hasCls c = true)
    (hr : ∀ r ∈ (axiomSig a).obj, σ.hasObj r = true → σ₁.hasObj r = true)
    (hp : ∀ p ∈ (axiomSig a).data, σ.hasData p = true → σ₁.hasData p = true) : isBotLocalAxiom σ a = true :=
  isBotLocalAxiom_on ⟨fun c h => hc c (List.contains_iff_mem.mp h), fun c h => hr c (List.contains_iff_mem.mp h),
    fun c h => hp c (List.contains_iff_mem.mp h)⟩ h

theorem ValidBotModule.models_ext {d : DatatypeMap} {o : Ontology} {seed : Sig} {M : Ontology} {σ : Sig}
    (hv : ValidBotModule o seed M σ) {i : Interpretation d} (hmod : models i M) :
    models (restrictToSig i σ) o := by
  obtain ⟨assign, hsat⟩ := hmod
  refine ⟨assign, fun a ha => ?_⟩
  rw [restrictToSig_withAnonymous]
  by_cases hin : a ∈ M
  · exact (restrictToSig_axiomHolds (i.withAnonymous assign) (hv.modSig a hin)).mpr (hsat a hin)
  · exact isBotLocalAxiom_sound (i.withAnonymous assign) σ (hv.localRest a ha hin)

theorem ValidBotModule.sat_iff {d : DatatypeMap} {o : Ontology} {seed : Sig} {M : Ontology} {σ : Sig}
    (hv : ValidBotModule o seed M σ) :
    Satisfiable d o ↔ Satisfiable d M := by
  constructor
  · rintro ⟨i, assign, hsat⟩
    exact ⟨i, assign, fun a ha => hsat a (hv.subset a ha)⟩
  · rintro ⟨i, hmod⟩
    exact ⟨restrictToSig i σ, hv.models_ext hmod⟩

theorem ValidBotModule.entails_iff {d : DatatypeMap} {o Q : Ontology} {seed : Sig} {M : Ontology} {σ : Sig}
    (hv : ValidBotModule o seed M σ) (hQ : ∀ q ∈ Q, (axiomSig q).Subset seed) :
    Entails d o Q ↔ Entails d M Q := by
  constructor
  · intro hent i hmod
    have hfull := hv.models_ext hmod
    obtain ⟨assign, hq⟩ := hent (restrictToSig i σ) hfull
    let assign' : String → String → i.Object := assign
    refine ⟨assign', fun q hqm => ?_⟩
    have hqsub := Sig.Subset.trans (hQ q hqm) hv.seedSub
    exact (restrictToSig_axiomHolds (i.withAnonymous assign') hqsub).mp (hq q hqm)
  · intro hent i ⟨assign, hsat⟩
    exact hent i ⟨assign, fun a ha => hsat a (hv.subset a ha)⟩

/-- A query may use the whole certified module signature, including symbols added
    while closing the seed under locality. -/
theorem ValidBotModule.entails_iff_of_signature {d : DatatypeMap} {o Q : Ontology}
    {seed : Sig} {M : Ontology} {σ : Sig} (hv : ValidBotModule o seed M σ)
    (hQ : ∀ q ∈ Q, (axiomSig q).Subset σ) : Entails d o Q ↔ Entails d M Q :=
  (⟨hv.subset, Sig.Subset.refl σ, hv.modSig, hv.localRest⟩ : ValidBotModule o σ M σ).entails_iff hQ

/-- If the seed preserves a satisfiable subclass and omits the superclass from its
    closed signature, the bottom extension gives a counterexample. -/
theorem ValidBotModule.not_entails_sub_of_absent {d : DatatypeMap} {o M : Ontology}
    {σ : Sig} {a b : IRI} (hv : ValidBotModule o (exprSig (.named a)) M σ)
    (ha : ¬ Entails d o [.subClassOf (.named a) (.named nothing)])
    (hb : σ.hasCls b = false) (hTop : b ≠ thing) :
    ¬ Entails d o [.subClassOf (.named a) (.named b)] := by
  intro hab
  apply ha
  intro i hi
  obtain ⟨assign, hsat⟩ := hi
  have hmod : models i M := ⟨assign, fun ax hax => hsat ax (hv.subset ax hax)⟩
  obtain ⟨assign', hsub⟩ := hab _ (hv.models_ext hmod)
  refine ⟨assign', ?_⟩
  intro ax hax
  simp only [List.mem_singleton] at hax
  subst ax
  intro x hx
  have hleft := (restrictToSig_classHolds i hv.seedSub x).mpr hx
  have hright := hsub _ (List.mem_singleton.mpr rfl) x hleft
  change (restrictToSig i σ).classes b x at hright
  simp [restrictToSig, hTop, hb] at hright

/-- `extractBotModule o seed` is a valid ⊥-local module. -/
theorem extractBotModule_valid (o : Ontology) (seed : Sig) :
    ValidBotModule o seed (extractBotModule o seed).1 (extractBotModule o seed).2 :=
  ⟨extractBotModule_subset o seed, extractBotModule_seed_subset o seed,
   extractBotModule_mod_sig o seed, extractBotModule_local o seed⟩

private theorem mem_foldl_addUnique_iff (xs ys : List IRI) (x : IRI) :
    x ∈ ys.foldl addUnique xs ↔ x ∈ xs ∨ x ∈ ys := by
  induction ys generalizing xs with
  | nil => simp
  | cons y tl ih =>
    simp only [List.foldl_cons, ih, mem_addUnique, List.mem_cons]
    exact ⟨fun h => h.elim (fun h1 => h1.elim (fun e => Or.inr (Or.inl e)) Or.inl) (fun h2 => Or.inr (Or.inr h2)),
           fun h => h.elim (fun h1 => Or.inl (Or.inr h1)) (fun h2 => h2.elim (fun e => Or.inl (Or.inl e)) Or.inr)⟩

private theorem sig_subset_union_of {a b c : Sig} (ha : a.Subset c) (hb : b.Subset c) :
    (a.union b).Subset c := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Sig.hasCls, Sig.union, List.contains_iff_mem, mem_foldl_addUnique_iff] at hx
    exact hx.elim (fun h1 => ha.1 x (List.contains_iff_mem.mpr h1))
      (fun h2 => hb.1 x (List.contains_iff_mem.mpr h2))
  · intro x hx
    simp only [Sig.hasObj, Sig.union, List.contains_iff_mem, mem_foldl_addUnique_iff] at hx
    exact hx.elim (fun h1 => ha.2.1 x (List.contains_iff_mem.mpr h1))
      (fun h2 => hb.2.1 x (List.contains_iff_mem.mpr h2))
  · intro x hx
    simp only [Sig.hasData, Sig.union, List.contains_iff_mem, mem_foldl_addUnique_iff] at hx
    exact hx.elim (fun h1 => ha.2.2 x (List.contains_iff_mem.mpr h1))
      (fun h2 => hb.2.2 x (List.contains_iff_mem.mpr h2))

namespace ModuleSig

private theorem hashSet_contains_eq_toList (m : Std.HashSet IRI) (x : IRI) :
    m.contains x = m.toList.contains x := by
  apply Bool.eq_iff_iff.mpr
  rw [Std.HashSet.contains_iff_mem, List.contains_iff_mem, Std.HashSet.mem_toList]

theorem hasCls_eq (fs : ModuleSig) (c : IRI) : fs.hasCls c = fs.toSig.hasCls c :=
  hashSet_contains_eq_toList fs.cls c

theorem hasObj_eq (fs : ModuleSig) (r : IRI) : fs.hasObj r = fs.toSig.hasObj r :=
  hashSet_contains_eq_toList fs.obj r

theorem hasData_eq (fs : ModuleSig) (p : IRI) : fs.hasData p = fs.toSig.hasData p :=
  hashSet_contains_eq_toList fs.data p

theorem coversSig_iff (fs : ModuleSig) (σ : Sig) :
    fs.coversSig σ = true ↔ σ.Subset fs.toSig := by
  simp only [coversSig, Bool.and_eq_true, List.all_eq_true, hasCls_eq, hasObj_eq, hasData_eq,
    Sig.Subset, Sig.hasCls, Sig.hasObj, Sig.hasData, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨hc, ho⟩, hd⟩
    exact ⟨fun x hx => hc x hx, fun x hx => ho x hx, fun x hx => hd x hx⟩
  · rintro ⟨hc, ho, hd⟩
    exact ⟨⟨fun x hx => hc x hx, fun x hx => ho x hx⟩, fun x hx => hd x hx⟩

private theorem mem_foldl_insert (xs : List IRI) (m : Std.HashSet IRI) (x : IRI) :
    x ∈ xs.foldl (fun s y => s.insert y) m ↔ x ∈ m ∨ x ∈ xs := by
  induction xs generalizing m with
  | nil => simp
  | cons y tl ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    exact ⟨fun h => h.elim (fun h1 => h1.elim (fun e => Or.inr (Or.inl e.symm)) Or.inl) (fun h2 => Or.inr (Or.inr h2)),
           fun h => h.elim (fun h1 => Or.inl (Or.inr h1)) (fun h2 => h2.elim (fun e => Or.inl (Or.inl e.symm)) Or.inr)⟩

theorem insertSig_subset_of {fs : ModuleSig} {σ tgt : Sig}
    (h1 : fs.toSig.Subset tgt) (h2 : σ.Subset tgt) :
    (fs.insertSig σ).toSig.Subset tgt := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [toSig, insertSig, Sig.hasCls, List.contains_iff_mem, Std.HashSet.mem_toList,
      mem_foldl_insert] at hx
    exact hx.elim
      (fun hm => h1.1 x (by simp [toSig, Sig.hasCls, Std.HashSet.mem_toList, hm]))
      (fun hl => h2.1 x (List.contains_iff_mem.mpr hl))
  · intro x hx
    simp only [toSig, insertSig, Sig.hasObj, List.contains_iff_mem, Std.HashSet.mem_toList,
      mem_foldl_insert] at hx
    exact hx.elim
      (fun hm => h1.2.1 x (by simp [toSig, Sig.hasObj, Std.HashSet.mem_toList, hm]))
      (fun hl => h2.2.1 x (List.contains_iff_mem.mpr hl))
  · intro x hx
    simp only [toSig, insertSig, Sig.hasData, List.contains_iff_mem, Std.HashSet.mem_toList,
      mem_foldl_insert] at hx
    exact hx.elim
      (fun hm => h1.2.2 x (by simp [toSig, Sig.hasData, Std.HashSet.mem_toList, hm]))
      (fun hl => h2.2.2 x (List.contains_iff_mem.mpr hl))

theorem ofSig_subset (σ : Sig) : (ofSig σ).toSig.Subset σ := by
  have hempty : ModuleSig.empty.toSig.Subset σ := by
    refine ⟨?_, ?_, ?_⟩ <;> intro x hx <;>
      simp [ModuleSig.empty, toSig, Sig.hasCls, Sig.hasObj, Sig.hasData] at hx
  exact insertSig_subset_of hempty (Sig.Subset.refl σ)

theorem subset_ofSig (σ : Sig) : σ.Subset (ofSig σ).toSig := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x hx <;>
    simp only [Sig.hasCls, Sig.hasObj, Sig.hasData, List.contains_iff_mem] at hx <;>
    simp [toSig, ofSig, Sig.hasCls, Sig.hasObj, Sig.hasData, mem_foldl_insert, hx]

theorem ofSig_cls_contains (σ : Sig) (c : IRI) : (ofSig σ).cls.contains c = σ.hasCls c := by
  have h : (ofSig σ).hasCls c = σ.hasCls c := by
    rw [hasCls_eq]
    exact Bool.eq_iff_iff.mpr ⟨(ofSig_subset σ).1 c, (subset_ofSig σ).1 c⟩
  exact h

end ModuleSig

private theorem isBotObjPropFast_eq (fs : ModuleSig) (r : ObjectProperty) :
    isBotObjPropFast fs r = isBotObjProp fs.toSig r := by
  simp [isBotObjPropFast, isBotObjProp, ModuleSig.hasObj_eq]

private theorem isBotDataPropFast_eq (fs : ModuleSig) (p : IRI) :
    isBotDataPropFast fs p = isBotDataProp fs.toSig p := by
  simp [isBotDataPropFast, isBotDataProp, ModuleSig.hasData_eq]

private theorem isBotTopExprFast_eq (fs : ModuleSig) (c : ClassExpr) :
    isBotExprFast fs c = isBotExpr fs.toSig c ∧ isTopExprFast fs c = isTopExpr fs.toSig c := by
  induction c with
  | named cn =>
    simp [isBotExprFast, isBotExpr, isTopExprFast, isTopExpr, ModuleSig.hasCls_eq]
  | complement a ih =>
    simp [isBotExprFast, isBotExpr, isTopExprFast, isTopExpr, ih.1, ih.2]
  | intersection a b iha ihb | union a b iha ihb =>
    simp [isBotExprFast, isBotExpr, isTopExprFast, isTopExpr, iha.1, iha.2, ihb.1, ihb.2]
  | oneOf _ => exact ⟨rfl, rfl⟩
  | objectSome r a ih | objectAll r a ih | objectMin _ r a ih | objectMax _ r a ih | objectExact _ r a ih =>
    simp [isBotExprFast, isBotExpr, isTopExprFast, isTopExpr, isBotObjPropFast_eq, ih.1, ih.2]
  | objectValue r _ | objectSelf r =>
    simp [isBotExprFast, isBotExpr, isTopExprFast, isTopExpr, isBotObjPropFast_eq]
  | dataSome p _ | dataAll p _ | dataValue p _ | dataMin _ p _ | dataMax _ p _ | dataExact _ p _ =>
    simp [isBotExprFast, isBotExpr, isTopExprFast, isTopExpr, isBotDataPropFast_eq]

private theorem list_all_congr {α : Type} {p q : α → Bool} (h : ∀ x, p x = q x) (xs : List α) :
    xs.all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons x tl ih => simp [h x, ih]

private theorem atMostOne_congr {α : Type} {p q : α → Bool} (h : ∀ x, p x = q x) (xs : List α) :
    atMostOne p xs = atMostOne q xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    have hall : tl.all (fun y => !p y) = tl.all (fun y => !q y) :=
      list_all_congr (fun y => congrArg (!·) (h y)) tl
    cases hp : p x <;> simp [atMostOne, ← h x, hp, hall, ih]

private theorem list_any_congr {α : Type} {p q : α → Bool} (h : ∀ x, p x = q x) (xs : List α) :
    xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons x tl ih => simp [h x, ih]

/-- Exact extensional equality between hash-backed `isBotLocalAxiomFast` and
    specification `isBotLocalAxiom`. -/
theorem isBotLocalAxiomFast_eq (fs : ModuleSig) (a : Axiom) :
    isBotLocalAxiomFast fs a = isBotLocalAxiom fs.toSig a := by
  cases a with
  | subClassOf c1 c2 =>
    simp [isBotLocalAxiomFast, isBotLocalAxiom, (isBotTopExprFast_eq fs c1).1, (isBotTopExprFast_eq fs c2).2]
  | equivalentClasses cs =>
    simp only [isBotLocalAxiomFast, isBotLocalAxiom,
      list_all_congr (fun c => (isBotTopExprFast_eq fs c).1),
      list_all_congr (fun c => (isBotTopExprFast_eq fs c).2)]
  | disjointClasses cs =>
    exact atMostOne_congr (fun c => by rw [(isBotTopExprFast_eq fs c).1]) cs
  | disjointUnion hd cs =>
    simp only [isBotLocalAxiomFast, isBotLocalAxiom, (isBotTopExprFast_eq fs (.named hd)).1,
      list_all_congr (fun c => (isBotTopExprFast_eq fs c).1)]
  | subObjectProperty r s =>
    simp [isBotLocalAxiomFast, isBotLocalAxiom, isBotObjPropFast_eq]
  | subObjectPropertyChain rs s =>
    simp only [isBotLocalAxiomFast, isBotLocalAxiom, list_any_congr (isBotObjPropFast_eq fs)]
  | equivalentObjectProperties rs =>
    simp only [isBotLocalAxiomFast, isBotLocalAxiom, list_all_congr (isBotObjPropFast_eq fs)]
  | disjointObjectProperties rs =>
    exact atMostOne_congr (fun r => by rw [isBotObjPropFast_eq]) rs
  | inverseObjectProperties r s =>
    simp [isBotLocalAxiomFast, isBotLocalAxiom, isBotObjPropFast_eq]
  | objectPropertyDomain r c | objectPropertyRange r c =>
    simp [isBotLocalAxiomFast, isBotLocalAxiom, isBotObjPropFast_eq, (isBotTopExprFast_eq fs c).2]
  | functionalObjectProperty r | inverseFunctionalObjectProperty r
  | reflexiveObjectProperty r | irreflexiveObjectProperty r
  | symmetricObjectProperty r | asymmetricObjectProperty r | transitiveObjectProperty r =>
    simp [isBotLocalAxiomFast, isBotLocalAxiom, isBotObjPropFast_eq]
  | subDataProperty r s =>
    simp [isBotLocalAxiomFast, isBotLocalAxiom, isBotDataPropFast_eq]
  | equivalentDataProperties rs =>
    simp only [isBotLocalAxiomFast, isBotLocalAxiom, list_all_congr (isBotDataPropFast_eq fs)]
  | disjointDataProperties rs =>
    exact atMostOne_congr (fun p => by rw [isBotDataPropFast_eq]) rs
  | dataPropertyDomain r c =>
    simp [isBotLocalAxiomFast, isBotLocalAxiom, isBotDataPropFast_eq, (isBotTopExprFast_eq fs c).2]
  | dataPropertyRange r _ | functionalDataProperty r =>
    simp [isBotLocalAxiomFast, isBotLocalAxiom, isBotDataPropFast_eq]
  | datatypeDefinition _ _ | sameIndividuals _ | differentIndividuals _ => rfl
  | hasKey c rs ds =>
    simp only [isBotLocalAxiomFast, isBotLocalAxiom, (isBotTopExprFast_eq fs c).1,
      list_any_congr (isBotObjPropFast_eq fs), list_any_congr (isBotDataPropFast_eq fs)]
  | classAssertion c _ =>
    simp [isBotLocalAxiomFast, isBotLocalAxiom, (isBotTopExprFast_eq fs c).2]
  | objectAssertion _ _ _ | dataAssertion _ _ _ => rfl
  | negativeObjectAssertion r _ _ =>
    simp [isBotLocalAxiomFast, isBotLocalAxiom, isBotObjPropFast_eq]
  | negativeDataAssertion p _ _ =>
    simp [isBotLocalAxiomFast, isBotLocalAxiom, isBotDataPropFast_eq]

private theorem verifyMaskAux_sound (mark : Array Bool) (fs : ModuleSig) :
    ∀ (i : Nat) (xs acc mod : List Axiom),
      verifyMaskAux mark fs i xs acc = some mod →
      (∀ a ∈ mod, a ∈ acc ∨ (∃ (k : Nat) (hk : k < xs.length), xs[k] = a ∧ mark.getD (i + k) false = true ∧ (axiomSig a).Subset fs.toSig)) ∧
      (∀ a ∈ acc, a ∈ mod) ∧
      (∀ a ∈ xs, a ∈ mod ∨ isBotLocalAxiom fs.toSig a = true) := by
  intro i xs
  induction xs generalizing i with
  | nil =>
    intro acc mod h
    simp only [verifyMaskAux, Option.some.injEq] at h
    subst h
    refine ⟨fun a ha => Or.inl (List.mem_reverse.mp ha),
      fun a ha => List.mem_reverse.mpr ha, fun _ ha => by cases ha⟩
  | cons a rest ih =>
    intro acc mod h
    simp only [verifyMaskAux] at h
    cases hmk : mark.getD i false
    · simp only [hmk, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hloc
        rw [isBotLocalAxiomFast_eq] at hloc
        obtain ⟨h1, h2, h3⟩ := ih (i + 1) acc mod h
        refine ⟨fun x hx => ?_, h2, fun x hx => ?_⟩
        · rcases h1 x hx with ha' | ⟨k, hk, heq, hmk', hxs⟩
          · exact Or.inl ha'
          · refine Or.inr ⟨k + 1, by simp; omega, by simpa using heq, ?_, hxs⟩
            have : i + (k + 1) = i + 1 + k := by omega
            simpa [this] using hmk'
        · rcases List.mem_cons.mp hx with rfl | hr
          · exact Or.inr hloc
          · exact h3 x hr
      · cases h
    · simp only [hmk, ↓reduceIte] at h
      split at h
      · rename_i hcov
        have hsub := (ModuleSig.coversSig_iff fs (axiomSig a)).mp hcov
        obtain ⟨h1, h2, h3⟩ := ih (i + 1) (a :: acc) mod h
        refine ⟨fun x hx => ?_, fun x hx => h2 x (List.mem_cons_of_mem _ hx), fun x hx => ?_⟩
        · rcases h1 x hx with ha' | ⟨k, hk, heq, hmk', hxs⟩
          · rcases List.mem_cons.mp ha' with rfl | hacc
            · exact Or.inr ⟨0, by simp, rfl, by simpa using hmk, hsub⟩
            · exact Or.inl hacc
          · refine Or.inr ⟨k + 1, by simp; omega, by simpa using heq, ?_, hxs⟩
            have : i + (k + 1) = i + 1 + k := by omega
            simpa [this] using hmk'
        · rcases List.mem_cons.mp hx with rfl | hr
          · exact Or.inl (h2 x (List.mem_cons_self ..))
          · exact h3 x hr
      · cases h

private theorem array_getD_setIfInBounds {α : Type} (arr : Array α) (i j : Nat) (v d : α) :
    (arr.setIfInBounds i v).getD j d = if j = i ∧ i < arr.size then v else arr.getD j d := by
  by_cases hi : i < arr.size
  · simp only [Array.setIfInBounds, hi, ↓reduceDIte, Array.getD, Array.size_set, and_true]
    by_cases hj : j < arr.size
    · simp only [hj, ↓reduceDIte]
      by_cases heq : j = i
      · subst heq; simp
      · simp only [heq, ↓reduceIte]
        exact Array.getElem_set_ne hi hj (Ne.symm heq)
    · have hne : j ≠ i := fun h => hj (h ▸ hi)
      simp [hj, hne]
  · simp only [Array.setIfInBounds, hi, ↓reduceDIte, and_false, ↓reduceIte]

private theorem verifyMinimalBuild_sound {o M : Ontology} {seed σ : Sig}
    (hv : ValidBotModule o seed M σ) :
    ∀ (order : List Nat) (fs : ModuleSig) (mark mark' : Array Bool),
      fs.toSig.Subset σ →
      mark.size = o.toArray.size →
      (∀ j (hj : j < o.toArray.size), mark.getD j false = true → o.toArray[j] ∈ M) →
      verifyMinimalBuild o.toArray fs order mark = some mark' →
      ∀ j (hj : j < o.toArray.size), mark'.getD j false = true → o.toArray[j] ∈ M := by
  intro order
  induction order with
  | nil =>
    intro fs mark mark' _ _ hmk h
    simp only [verifyMinimalBuild, Option.some.injEq] at h
    subst h; exact hmk
  | cons i rest ih =>
    intro fs mark mark' hsub hsz hmk h
    simp only [verifyMinimalBuild] at h
    split at h; rotate_left; · cases h
    rename_i hi
    split at h; rotate_left; · cases h
    rename_i hnonloc
    simp only [Bool.not_eq_true', isBotLocalAxiomFast_eq] at hnonloc
    have hi_o : o.toArray[i] ∈ o := by
      have hi' : i < o.length := by simpa using hi
      simp [List.getElem_mem hi']
    have hi_M : o.toArray[i] ∈ M := by
      by_cases hin : o.toArray[i] ∈ M
      · exact hin
      · have hloc := isBotLocalAxiom_antitone hsub (hv.localRest _ hi_o hin)
        rw [hnonloc] at hloc; cases hloc
    have hsub' : (fs.insertSig (axiomSig o.toArray[i])).toSig.Subset σ :=
      ModuleSig.insertSig_subset_of hsub (hv.modSig _ hi_M)
    have hsz' : (mark.setIfInBounds i true).size = o.toArray.size := by
      simp [Array.size_setIfInBounds, hsz]
    have hmk' : ∀ j (hj : j < o.toArray.size),
        (mark.setIfInBounds i true).getD j false = true → o.toArray[j] ∈ M := by
      intro j hj hget
      rw [array_getD_setIfInBounds] at hget
      by_cases hji : j = i ∧ i < mark.size
      · obtain ⟨rfl, _⟩ := hji; exact hi_M
      · simp only [hji, ↓reduceIte] at hget
        exact hmk j hj hget
    exact ih _ _ mark' hsub' hsz' hmk' h

private theorem extractByScan_valid (idx : LocalityIndex) (o : Ontology) (seed : Sig) :
    ValidBotModule o seed (extractByScan idx o seed).1 (extractByScan idx o seed).2 := by
  unfold extractByScan
  dsimp only
  split
  · rename_i hseed
    split
    · rename_i mark _
      split
      · rename_i mod hmask
        obtain ⟨h1, _, h3⟩ := verifyMaskAux_sound mark _ 0 o [] mod hmask
        refine ⟨fun a ha => ?_, (ModuleSig.coversSig_iff _ seed).mp hseed,
          fun a ha => ?_, fun a ha hnot => (h3 a ha).elim (fun hin => absurd hin hnot) id⟩
        · rcases h1 a ha with h | ⟨k, hk, rfl, _, _⟩
          · cases h
          · exact List.getElem_mem hk
        · rcases h1 a ha with h | ⟨_, _, _, _, hsub⟩
          · cases h
          · exact hsub
      · exact extractBotModule_valid o seed
    · exact extractBotModule_valid o seed
  · exact extractBotModule_valid o seed

private theorem hasSorted_mem (arr : Array Nat) (k lo hi : Nat) (h : hasSorted arr k lo hi = true) :
    k ∈ arr := by
  fun_induction hasSorted arr k lo hi with
  | case1 => cases h
  | case2 lo hi _ mid v hv he => rw [← beq_iff_eq.mp he]; exact Array.mem_of_getElem? hv
  | case3 _ _ _ _ _ _ _ _ ih => exact ih h
  | case4 _ _ _ _ _ _ _ _ ih => exact ih h
  | case5 => cases h

private theorem listed_mem {m : Std.HashMap IRI (Array Nat)} {i : Nat} {x : IRI} (h : listed m i x = true) :
    ∃ hits, m[x]? = some hits ∧ i ∈ hits := by
  unfold listed at h
  split at h
  · rename_i hits hm; exact ⟨hits, hm, hasSorted_mem _ _ _ _ h⟩
  · cases h

/-- What the indexed extraction checked. -/
private theorem extractIndexed?_spec {idx : LocalityIndex} {o : Ontology} {seed : Sig} {r : Ontology × Sig}
    (h : extractIndexed? idx o seed = some r) : ∃ (picked : List Nat) (fs : ModuleSig),
      idx.axioms = o.toArray ∧ idx.toSymbolIndex.complete idx.axioms = true ∧ fs.coversSig seed = true ∧
      minimalOrder idx.axioms (ModuleSig.ofSig seed) picked = true ∧ closedUnder idx fs picked = true ∧
      (∀ a, a ∈ r.1 ↔ ∃ i ∈ picked, idx.axioms[i]? = some a) ∧ r.2 = fs.toSig := by
  unfold extractIndexed? at h
  split at h
  · rename_i hc
    simp only [withPtrEq, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hax, hcomp⟩ := idx.checked.2 hc.1.1
    dsimp only at h
    split at h
    · rename_i hk
      simp only [Bool.and_eq_true] at hk
      cases h
      exact ⟨_, _, hc.2 ▸ hax, hcomp, hk.1.1, hk.1.2, hk.2, fun a => by
        simp only [List.mem_filterMap, List.mem_mergeSort], rfl⟩
    · cases h
  · cases h

private theorem extractIndexed?_valid {idx : LocalityIndex} {o : Ontology} {seed : Sig} {r : Ontology × Sig}
    (h : extractIndexed? idx o seed = some r) : ValidBotModule o seed r.1 r.2 := by
  obtain ⟨picked, fs, hax, hcomp, hseed, -, hcl, hmem, hsig⟩ := extractIndexed?_spec h
  have hget : ∀ {i : Nat} {a : Axiom}, idx.axioms[i]? = some a → a ∈ o := fun h => by
    rw [hax] at h; simpa using Array.mem_of_getElem? h
  unfold closedUnder at hcl
  simp only [Bool.and_eq_true, List.all_eq_true, Array.all_eq_true_iff_forall_mem] at hcl
  obtain ⟨⟨⟨⟨hcov, halw⟩, hcls⟩, hobj⟩, hdata⟩ := hcl
  have hokAt : ∀ {i a}, idx.axioms[i]? = some a → a ∉ r.1 →
      ((Std.HashSet.ofList picked).contains i || match idx.axioms[i]? with
        | some a => isBotLocalAxiomFast fs a
        | none => true) = true → isBotLocalAxiom fs.toSig a = true := by
    intro i a hi hn hok
    rw [Bool.or_eq_true, hi] at hok
    rcases hok with hin | hl
    · rw [Std.HashSet.contains_ofList] at hin
      exact absurd ((hmem a).mpr ⟨i, List.contains_iff_mem.mp hin, hi⟩) hn
    · exact (isBotLocalAxiomFast_eq fs a).symm.trans hl
  refine ⟨fun a ha => ?_, ?_, fun a ha => ?_, fun a ha hn => ?_⟩
  · obtain ⟨i, _, hi⟩ := (hmem a).mp ha; exact hget hi
  · rw [hsig]; exact (ModuleSig.coversSig_iff fs seed).mp hseed
  · obtain ⟨i, hi, hia⟩ := (hmem a).mp ha
    have := hcov i hi
    rw [hia] at this
    rw [hsig]; exact (ModuleSig.coversSig_iff fs _).mp this
  · rw [hsig]
    obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp ha
    have hia : idx.axioms[i]? = some a := by rw [hax]; simp [hi, hia]
    have hlist : idx.toSymbolIndex.lists i a = true := by
      unfold SymbolIndex.complete at hcomp
      have := List.all_eq_true.mp hcomp i (List.mem_range.mpr (by rw [hax]; simpa using hi))
      rwa [hia] at this
    unfold SymbolIndex.lists at hlist
    rw [Bool.or_eq_true] at hlist
    rcases hlist with hal | hloc
    · exact hokAt hia hn (halw i (hasSorted_mem _ _ _ _ hal))
    -- An axiom the index lists under a symbol of the module was looked at.
    have look : ∀ {m : Std.HashMap IRI (Array Nat)} {c : IRI}, listed m i c = true →
        (match m[c]? with
          | some hits => hits.all fun i => (Std.HashSet.ofList picked).contains i || match idx.axioms[i]? with
            | some a => isBotLocalAxiomFast fs a
            | none => true
          | none => true) = true → isBotLocalAxiom fs.toSig a = true := by
      intro m c hl hh
      obtain ⟨hits, hm, hih⟩ := listed_mem hl
      rw [hm] at hh
      exact hokAt hia hn (Array.all_eq_true_iff_forall_mem.mp hh i hih)
    refine Classical.byContradiction fun hnl => hnl (isBotLocalAxiom_of_shared hloc ?_ ?_ ?_) <;>
      intro c hcm hcs <;>
      refine List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hcm, ?_⟩) <;>
      rw [Bool.not_eq_true'] <;>
      refine Bool.eq_false_iff.mpr fun hl => hnl ?_
    · exact look hl (hcls c (List.contains_iff_mem.mp hcs))
    · exact look hl (hobj c (List.contains_iff_mem.mp hcs))
    · exact look hl (hdata c (List.contains_iff_mem.mp hcs))

/-- `extractBotModuleWithIndex` always produces a kernel-certified `ValidBotModule`,
    regardless of how `idx` was constructed. -/
theorem extractBotModuleWithIndex_valid (idx : LocalityIndex) (o : Ontology) (seed : Sig) :
    ValidBotModule o seed (extractBotModuleWithIndex idx o seed).1 (extractBotModuleWithIndex idx o seed).2 := by
  unfold extractBotModuleWithIndex
  split
  · rename_i h; exact extractIndexed?_valid h
  · exact extractByScan_valid idx o seed

/-- `extractBotModuleFast` always produces a kernel-certified `ValidBotModule`. -/
theorem extractBotModuleFast_valid (o : Ontology) (seed : Sig) :
    ValidBotModule o seed (extractBotModuleFast o seed).1 (extractBotModuleFast o seed).2 :=
  extractBotModuleWithIndex_valid (LocalityIndex.buildUnchecked o) o seed

/-- Kernel-checked satisfiability preservation for `extractBotModuleWithIndex`. -/
theorem extractBotModuleWithIndex_sat_iff {d : DatatypeMap} (idx : LocalityIndex) (o : Ontology) (seed : Sig) :
    Satisfiable d o ↔ Satisfiable d (extractBotModuleWithIndex idx o seed).1 :=
  (extractBotModuleWithIndex_valid idx o seed).sat_iff

/-- Kernel-checked entailment conservativity for `extractBotModuleWithIndex`. -/
theorem extractBotModuleWithIndex_entails_iff {d : DatatypeMap} (idx : LocalityIndex) (o Q : Ontology) (seed : Sig)
    (hQ : ∀ q ∈ Q, (axiomSig q).Subset seed) :
    Entails d o Q ↔ Entails d (extractBotModuleWithIndex idx o seed).1 Q :=
  (extractBotModuleWithIndex_valid idx o seed).entails_iff hQ

/-- Kernel-checked satisfiability preservation for `extractBotModuleFast`. -/
theorem extractBotModuleFast_sat_iff {d : DatatypeMap} (o : Ontology) (seed : Sig) :
    Satisfiable d o ↔ Satisfiable d (extractBotModuleFast o seed).1 :=
  (extractBotModuleFast_valid o seed).sat_iff

/-- Kernel-checked entailment conservativity for `extractBotModuleFast`:
    for any query ontology `Q` covered by `seed`, `o ⊨ Q` iff the fast hash-indexed
    ⊥-local module entails `Q`. -/
theorem extractBotModuleFast_entails_iff {d : DatatypeMap} (o Q : Ontology) (seed : Sig)
    (hQ : ∀ q ∈ Q, (axiomSig q).Subset seed) :
    Entails d o Q ↔ Entails d (extractBotModuleFast o seed).1 Q :=
  (extractBotModuleFast_valid o seed).entails_iff hQ

/-! ### 6. Minimality & Exact Set-Equality with `extractBotModule` -/

private theorem extractStep_least {o M : Ontology} {seed σ : Sig}
    (hv : ValidBotModule o seed M σ) (rem : Ontology) (s : Sig)
    (hrem : ∀ a ∈ rem, a ∈ o) (hs : s.Subset σ) :
    (∀ a ∈ (extractStep rem s).1, a ∈ M) ∧ (extractStep rem s).2.2.Subset σ := by
  have go : ∀ (xs ad kp : Ontology) (st : Sig),
      (∀ a ∈ xs, a ∈ o) → (∀ a ∈ ad, a ∈ M) → st.Subset σ →
      let res := xs.foldl (fun (ad, kp, st) a =>
        if isBotLocalAxiom st a then (ad, a :: kp, st)
        else (a :: ad, kp, st.union (axiomSig a))) (ad, kp, st)
      (∀ a ∈ res.1, a ∈ M) ∧ res.2.2.Subset σ := by
    intro xs
    induction xs with
    | nil => intro ad kp st _ had hst; exact ⟨had, hst⟩
    | cons a tl ih =>
      intro ad kp st hxs had hst
      simp only [List.foldl_cons]
      by_cases hloc : isBotLocalAxiom st a = true
      · simp only [hloc, ↓reduceIte]
        exact ih ad (a :: kp) st (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) had hst
      · simp only [hloc, Bool.false_eq_true, ↓reduceIte]
        have haM : a ∈ M := by
          by_cases hin : a ∈ M
          · exact hin
          · exact absurd (isBotLocalAxiom_antitone hst (hv.localRest a (hxs a (List.mem_cons_self ..)) hin)) hloc
        exact ih (a :: ad) kp (st.union (axiomSig a))
          (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
          (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ haM) (had x))
          (sig_subset_union_of hst (hv.modSig a haM))
  exact go rem [] [] s hrem (fun _ h => by cases h) hs

private theorem extractLoop_least {o M : Ontology} {seed σ : Sig}
    (hv : ValidBotModule o seed M σ) (picked rem : Ontology) (s : Sig)
    (hpick : ∀ a ∈ picked, a ∈ M) (hrem : ∀ a ∈ rem, a ∈ o) (hs : s.Subset σ) :
    (∀ a ∈ (extractLoop picked rem s).1, a ∈ M) ∧ (extractLoop picked rem s).2.Subset σ := by
  unfold extractLoop
  dsimp only
  split
  · exact ⟨fun a ha => hpick a (List.mem_reverse.mp ha), hs⟩
  · rename_i hne
    have hprops := extractStep_props rem s
    have hlt : (extractStep rem s).2.1.length < rem.length := by
      have hlen := hprops.1
      cases h1 : (extractStep rem s).1 with
      | nil => simp [h1] at hne
      | cons _ _ => rw [h1] at hlen; simp at hlen; omega
    obtain ⟨hadM, hs'⟩ := extractStep_least hv rem s hrem hs
    exact extractLoop_least hv ((extractStep rem s).1 ++ picked) (extractStep rem s).2.1 (extractStep rem s).2.2
      (fun a ha => (List.mem_append.mp ha).elim (hadM a) (hpick a))
      (fun a ha => hrem a (hprops.2.2.2.1 a ha)) hs'
termination_by rem.length

/-- Least-fixed-point minimality of `extractBotModule`: any valid ⊥-local module `(M, σ)`
    for `(o, seed)` must contain every axiom extracted by `extractBotModule o seed`. -/
theorem extractBotModule_least {o : Ontology} {seed : Sig} {M : Ontology} {σ : Sig}
    (hv : ValidBotModule o seed M σ) :
    (∀ a ∈ (extractBotModule o seed).1, a ∈ M) ∧
    (extractBotModule o seed).2.Subset σ :=
  extractLoop_least hv [] o seed (fun _ h => by cases h) (fun _ h => h) hv.seedSub

private theorem minimalOrder_mem {o M : Ontology} {seed σ : Sig} {axioms : Array Axiom}
    (hv : ValidBotModule o seed M σ) (hax : axioms = o.toArray) :
    ∀ (order : List Nat) (fs : ModuleSig), fs.toSig.Subset σ → minimalOrder axioms fs order = true →
      ∀ i ∈ order, ∀ a, axioms[i]? = some a → a ∈ M
  | [], _, _, _, _, hi, _, _ => nomatch hi
  | j :: rest, fs, hsub, h, i, hi, a, ha => by
    unfold minimalOrder at h
    split at h
    · rename_i b hb
      simp only [Bool.and_eq_true, Bool.not_eq_true', isBotLocalAxiomFast_eq] at h
      have hbo : b ∈ o := by rw [hax] at hb; simpa using Array.mem_of_getElem? hb
      have hbM : b ∈ M := Classical.byContradiction fun hin => by
        have := isBotLocalAxiom_antitone hsub (hv.localRest b hbo hin)
        rw [h.1] at this; cases this
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [hb] at ha; cases ha; exact hbM
      · exact minimalOrder_mem hv hax rest _ (ModuleSig.insertSig_subset_of hsub (hv.modSig b hbM)) h.2 i hi a ha
    · cases h

/-- Kernel-checked exact module equality: `extractBotModuleWithIndex idx o seed`
    extracts the exact same set of axioms as `extractBotModule o seed`. -/
theorem extractBotModuleWithIndex_mem_iff (idx : LocalityIndex) (o : Ontology) (seed : Sig) (a : Axiom) :
    a ∈ (extractBotModuleWithIndex idx o seed).1 ↔ a ∈ (extractBotModule o seed).1 := by
  constructor
  · intro ha
    unfold extractBotModuleWithIndex at ha
    split at ha
    · rename_i r hr
      obtain ⟨picked, fs, hax, -, -, hmin, -, hmem, -⟩ := extractIndexed?_spec hr
      obtain ⟨i, hi, hia⟩ := (hmem a).mp ha
      have hspec := extractBotModule_valid o seed
      exact minimalOrder_mem hspec hax picked _
        (Sig.Subset.trans (ModuleSig.ofSig_subset seed) hspec.seedSub) hmin i hi a hia
    unfold extractByScan at ha
    dsimp only at ha
    split at ha
    · split at ha
      · rename_i mark hmin
        split at ha
        · rename_i mod hmask
          obtain ⟨h1, _, _⟩ := verifyMaskAux_sound mark _ 0 o [] mod hmask
          rcases h1 a ha with h | ⟨k, hk, rfl, hmk, _⟩
          · cases h
          · have hspec := extractBotModule_valid o seed
            have h0 : ∀ j (hj : j < o.toArray.size),
                (Array.replicate o.toArray.size false).getD j false = true →
                o.toArray[j] ∈ (extractBotModule o seed).1 := by
              intro j _ hget
              simp [Array.getD] at hget
            have hmarkM := verifyMinimalBuild_sound hspec _ (ModuleSig.ofSig seed)
              (Array.replicate o.toArray.size false) mark
              (Sig.Subset.trans (ModuleSig.ofSig_subset seed) hspec.seedSub)
              (by simp) h0 hmin
            have hk_arr : k < o.toArray.size := by simpa using hk
            have hget : mark.getD k false = true := by simpa using hmk
            have hmem := hmarkM k hk_arr hget
            simpa using hmem
        · exact ha
      · exact ha
    · exact ha
  · intro ha
    exact (extractBotModule_least (extractBotModuleWithIndex_valid idx o seed)).1 a ha

/-- Kernel-checked exact module equality: `extractBotModuleFast o seed` extracts
    the exact same set of axioms as the quadratic specification `extractBotModule o seed`. -/
theorem extractBotModuleFast_mem_iff (o : Ontology) (seed : Sig) (a : Axiom) :
    a ∈ (extractBotModuleFast o seed).1 ↔ a ∈ (extractBotModule o seed).1 :=
  extractBotModuleWithIndex_mem_iff (LocalityIndex.buildUnchecked o) o seed a

/-! ### 7. Multiplicity Bound (No Duplicated Axioms in Extracted Modules) -/

private theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, l₂, hnd, hsub => by
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ rest, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (h : x = a) => hna (h ▸ hx))).mpr
        (hsub x (List.mem_cons_of_mem _ hx))
    have hle := nodup_length_le_of_subset hnd' hsub'
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem countP_range_insert_le {s : Std.HashSet Nat} {i : Nat} :
    ∀ (xs : List Nat),
      xs.countP (fun j => !(s.insert i).contains j) ≤ xs.countP (fun j => !s.contains j)
  | [] => Nat.le_refl _
  | x :: xs => by
    simp only [List.countP_cons]
    have ih := countP_range_insert_le (s := s) (i := i) xs
    by_cases hx : s.contains x = true
    · have hxi : (s.insert i).contains x = true := by
        rw [Std.HashSet.contains_insert, hx, Bool.or_true]
      simp only [hx, hxi, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · have hxf : s.contains x = false := Bool.eq_false_iff.mpr hx
      cases hxi : (s.insert i).contains x <;>
        simp only [hxf, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem countP_range_insert_lt {s : Std.HashSet Nat} {i : Nat}
    (hnot : s.contains i = false) :
    ∀ {xs : List Nat}, i ∈ xs →
      xs.countP (fun j => !(s.insert i).contains j) < xs.countP (fun j => !s.contains j)
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [List.countP_cons]
    rcases List.mem_cons.mp h with rfl | hxs
    · have hle := countP_range_insert_le (s := s) (i := i) xs
      have hin : (s.insert i).contains i = true := by simp [Std.HashSet.contains_insert]
      simp only [hin, hnot, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hlt := countP_range_insert_lt hnot hxs
      by_cases hx : s.contains x = true
      · have hxi : (s.insert i).contains x = true := by
          rw [Std.HashSet.contains_insert, hx, Bool.or_true]
        simp only [hx, hxi, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hlt
      · have hxf : s.contains x = false := Bool.eq_false_iff.mpr hx
        cases hxi : (s.insert i).contains x <;>
          simp only [hxf, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem nodup_push_of_not_mem {xs : Array Nat} {i : Nat}
    (hnd : xs.toList.Nodup) (hni : i ∉ xs.toList) : (xs.push i).toList.Nodup := by
  rw [Array.toList_push, List.nodup_append]
  refine ⟨hnd, by simp, fun a ha b hb hEq => ?_⟩
  rw [List.mem_singleton.mp hb] at hEq
  exact hni (hEq ▸ ha)

/-- The `picked` array returned by `runWorklist` with a `Std.HashSet Nat` has no duplicate
    axiom indices. -/
theorem runWorklist_nodup (idx : LocalityIndex) (seed : Sig) :
    (idx.runWorklist seed ({} : Std.HashSet Nat) (·.contains ·) (·.insert ·)).1.toList.Nodup := by
  let State := ModuleSig × Std.HashSet Nat × Std.HashSet Nat × SymbolIndex ×
    Array Nat × Array Nat × Nat
  let body : Unit → State → Id (ForInStep State) :=
    fun _ __s =>
      have sig := __s.1
      have inMod := __s.2.1
      have waits := __s.2.2.1
      have waiting := __s.2.2.2.1
      have queue := __s.2.2.2.2.1
      have picked := __s.2.2.2.2.2.1
      have head := __s.2.2.2.2.2.2
      if head < queue.size then
        have i := queue[head]!
        have head := head + 1
        if inMod.contains i = true then
          pure (.yield (sig, inMod, waits, waiting, queue, picked, head))
        else if hi : i < idx.axioms.size then
          have ax := idx.axioms[i]
          have isLocal := isBotLocalAxiomFast sig ax
          if (isLocal && waits.contains i) = true then
            pure (.yield (sig, inMod, waits, waiting, queue, picked, head))
          else
            have asig := axiomSig ax
            have new : Sig := {
              cls := asig.cls.filter (!sig.hasCls ·)
              obj := asig.obj.filter (!sig.hasObj ·)
              data := asig.data.filter (!sig.hasData ·) }
            if isLocal = true then
              have waits := waits.insert i
              have waiting := waiting.add new i
              pure (.yield (sig, inMod, waits, waiting, queue, picked, head))
            else
              have inMod := inMod.insert i
              have picked := picked.push i
              have sig := sig.insertSig new
              have queue := waiting.hits new (idx.hits new queue)
              pure (.yield (sig, inMod, waits, waiting, queue, picked, head))
        else pure (.yield (sig, inMod, waits, waiting, queue, picked, head))
      else pure (.done (sig, inMod, waits, waiting, queue, picked, head))
  have hstep : ∀ (st : State),
      (Lean.Loop.forIn (m := Id) Lean.Loop.mk st body).run =
        match (body () st).run with
        | .done v => v
        | .yield v => (Lean.Loop.forIn (m := Id) Lean.Loop.mk v body).run := fun st => by
    rw [Lean.Loop.forIn_eq_of_monadTail]
    rfl
  have hloop : ∀ (k m : Nat) (sig : ModuleSig) (inMod waits : Std.HashSet Nat)
      (waiting : SymbolIndex) (queue picked : Array Nat) (head : Nat),
      (List.range idx.axioms.size).countP (fun j => !inMod.contains j) ≤ k →
      queue.size - head ≤ m →
      picked.toList.Nodup →
      (∀ x ∈ picked.toList, inMod.contains x = true) →
      (Lean.Loop.forIn (m := Id) Lean.Loop.mk
        (sig, inMod, waits, waiting, queue, picked, head) body).run.2.2.2.2.2.1.toList.Nodup := by
    intro k
    induction k with
    | zero =>
      intro m
      induction m with
      | zero =>
        intro sig inMod waits waiting queue picked head _ hm hnd _
        rw [hstep]
        have hge : ¬ head < queue.size := by omega
        have hdone : (body () (sig, inMod, waits, waiting, queue, picked, head)).run =
            .done (sig, inMod, waits, waiting, queue, picked, head) := by
          dsimp only [body]; rw [ite_eq_right hge]; rfl
        rw [hdone]
        exact hnd
      | succ m ihm =>
        intro sig inMod waits waiting queue picked head hk hm hnd hinv
        rw [hstep]
        by_cases hlt : head < queue.size
        · let i := queue[head]!
          by_cases hin : inMod.contains i = true
          · have hy : (body () (sig, inMod, waits, waiting, queue, picked, head)).run =
                .yield (sig, inMod, waits, waiting, queue, picked, head + 1) := by
              dsimp only [body]; rw [ite_eq_left hlt, ite_eq_left hin]; rfl
            rw [hy]
            exact ihm sig inMod waits waiting queue picked (head + 1) hk (by omega) hnd hinv
          · by_cases hi : i < idx.axioms.size
            · have hnot : inMod.contains i = false := Bool.eq_false_iff.mpr hin
              have hpos := countP_range_insert_lt (s := inMod) hnot (List.mem_range.mpr hi)
              omega
            · have hy : (body () (sig, inMod, waits, waiting, queue, picked, head)).run =
                  .yield (sig, inMod, waits, waiting, queue, picked, head + 1) := by
                dsimp only [body]; rw [ite_eq_left hlt, ite_eq_right hin, dite_eq_right hi]; rfl
              rw [hy]
              exact ihm sig inMod waits waiting queue picked (head + 1) hk (by omega) hnd hinv
        · have hdone : (body () (sig, inMod, waits, waiting, queue, picked, head)).run =
              .done (sig, inMod, waits, waiting, queue, picked, head) := by
            dsimp only [body]; rw [ite_eq_right hlt]; rfl
          rw [hdone]
          exact hnd
    | succ k ihk =>
      intro m
      induction m with
      | zero =>
        intro sig inMod waits waiting queue picked head _ hm hnd _
        rw [hstep]
        have hge : ¬ head < queue.size := by omega
        have hdone : (body () (sig, inMod, waits, waiting, queue, picked, head)).run =
            .done (sig, inMod, waits, waiting, queue, picked, head) := by
          dsimp only [body]; rw [ite_eq_right hge]; rfl
        rw [hdone]
        exact hnd
      | succ m ihm =>
        intro sig inMod waits waiting queue picked head hk hm hnd hinv
        rw [hstep]
        by_cases hlt : head < queue.size
        · let i := queue[head]!
          by_cases hin : inMod.contains i = true
          · have hy : (body () (sig, inMod, waits, waiting, queue, picked, head)).run =
                .yield (sig, inMod, waits, waiting, queue, picked, head + 1) := by
              dsimp only [body]; rw [ite_eq_left hlt, ite_eq_left hin]; rfl
            rw [hy]
            exact ihm sig inMod waits waiting queue picked (head + 1) hk (by omega) hnd hinv
          · by_cases hi : i < idx.axioms.size
            · let ax := idx.axioms[i]
              let isLocal := isBotLocalAxiomFast sig ax
              by_cases hw : (isLocal && waits.contains i) = true
              · have hy : (body () (sig, inMod, waits, waiting, queue, picked, head)).run =
                    .yield (sig, inMod, waits, waiting, queue, picked, head + 1) := by
                  dsimp only [body]
                  rw [ite_eq_left hlt, ite_eq_right hin, dite_eq_left hi, ite_eq_left hw]; rfl
                rw [hy]
                exact ihm sig inMod waits waiting queue picked (head + 1) hk (by omega) hnd hinv
              · let asig := axiomSig ax
                let new : Sig := {
                  cls := asig.cls.filter (!sig.hasCls ·)
                  obj := asig.obj.filter (!sig.hasObj ·)
                  data := asig.data.filter (!sig.hasData ·) }
                by_cases hloc : isLocal = true
                · have hy : (body () (sig, inMod, waits, waiting, queue, picked, head)).run =
                      .yield (sig, inMod, waits.insert i, waiting.add new i, queue, picked,
                        head + 1) := by
                    dsimp only [body]
                    rw [ite_eq_left hlt, ite_eq_right hin, dite_eq_left hi,
                      ite_eq_right hw, ite_eq_left hloc]; rfl
                  rw [hy]
                  exact ihm sig inMod (waits.insert i) (waiting.add new i) queue picked (head + 1)
                    hk (by omega) hnd hinv
                · have hy : (body () (sig, inMod, waits, waiting, queue, picked, head)).run =
                      .yield (sig.insertSig new, inMod.insert i, waits, waiting,
                        waiting.hits new (idx.hits new queue), picked.push i, head + 1) := by
                    dsimp only [body]
                    rw [ite_eq_left hlt, ite_eq_right hin, dite_eq_left hi,
                      ite_eq_right hw, ite_eq_right hloc]; rfl
                  rw [hy]
                  have hnot : inMod.contains i = false := Bool.eq_false_iff.mpr hin
                  have hlt_k := countP_range_insert_lt (s := inMod) hnot (List.mem_range.mpr hi)
                  have hni : i ∉ picked.toList := fun hm' => hin (hinv i hm')
                  have hnd' := nodup_push_of_not_mem hnd hni
                  have hinv' : ∀ x ∈ (picked.push i).toList,
                      (inMod.insert i).contains x = true := by
                    intro x hx
                    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                    rcases hx with hx | rfl
                    · rw [Std.HashSet.contains_insert, hinv x hx, Bool.or_true]
                    · simp [Std.HashSet.contains_insert]
                  exact ihk _ _ (inMod.insert i) waits waiting _ (picked.push i) (head + 1)
                    (by omega) (Nat.le_refl _) hnd' hinv'
            · have hy : (body () (sig, inMod, waits, waiting, queue, picked, head)).run =
                  .yield (sig, inMod, waits, waiting, queue, picked, head + 1) := by
                dsimp only [body]; rw [ite_eq_left hlt, ite_eq_right hin, dite_eq_right hi]; rfl
              rw [hy]
              exact ihm sig inMod waits waiting queue picked (head + 1) hk (by omega) hnd hinv
        · have hdone : (body () (sig, inMod, waits, waiting, queue, picked, head)).run =
              .done (sig, inMod, waits, waiting, queue, picked, head) := by
            dsimp only [body]; rw [ite_eq_right hlt]; rfl
          rw [hdone]
          exact hnd
  exact hloop _ _ (ModuleSig.ofSig seed) {} {} {} (idx.hits seed idx.alwaysNonLocal) #[] 0
    (Nat.le_refl _) (Nat.le_refl _) List.nodup_nil (fun _ h => nomatch h)

private theorem countP_range_getElem? {α : Type} (xs : List α) (P : α → Bool) :
    (List.range xs.length).countP (fun i => match xs[i]? with | some a => P a | none => false) =
      xs.countP P := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map,
      List.countP_cons]
    simp only [List.getElem?_cons_zero, Function.comp_def, List.getElem?_cons_succ]
    rw [ih]

private theorem countP_filterMap_getElem?_le {α : Type} (xs : List α) (P : α → Bool)
    {idxs : List Nat} (hnd : idxs.Nodup) :
    (idxs.filterMap (xs.toArray[·]?)).countP P ≤ xs.countP P := by
  let f : Nat → Bool := fun i => match xs[i]? with | some a => P a | none => false
  have h1 : ∀ (l : List Nat), (l.filterMap (xs[·]?)).countP P = l.countP f := by
    intro l
    induction l with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.filterMap_cons, List.countP_cons]
      cases hi : xs[i]? with
      | none => simp only [f, hi, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih
      | some a => simp only [f, hi, List.countP_cons]; rw [ih]
  simp only [List.getElem?_toArray]
  rw [h1 idxs, ← countP_range_getElem? xs P, List.countP_eq_length_filter,
    List.countP_eq_length_filter]
  apply nodup_length_le_of_subset (hnd.filter f)
  intro i hi
  obtain ⟨_, hfi⟩ := List.mem_filter.mp hi
  refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, hfi⟩
  by_cases hlt : i < xs.length
  · exact hlt
  · have hnone : xs[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
    simp [f, hnone] at hfi

private theorem verifyMaskAux_countP_le (mark : Array Bool) (fs : ModuleSig) (P : Axiom → Bool) :
    ∀ (i : Nat) (xs acc mod : List Axiom),
      verifyMaskAux mark fs i xs acc = some mod →
      mod.countP P ≤ acc.countP P + xs.countP P
  | _, [], acc, mod, h => by
    simp only [verifyMaskAux, Option.some.injEq] at h
    subst h
    simp [List.countP_reverse]
  | i, a :: rest, acc, mod, h => by
    simp only [verifyMaskAux] at h
    split at h
    · split at h
      · have hle := verifyMaskAux_countP_le mark fs P (i + 1) rest (a :: acc) mod h
        simp only [List.countP_cons] at hle ⊢
        omega
      · cases h
    · split at h
      · have hle := verifyMaskAux_countP_le mark fs P (i + 1) rest acc mod h
        simp only [List.countP_cons]
        omega
      · cases h

private theorem extractStep_countP (rem : Ontology) (σ : Sig) (P : Axiom → Bool) :
    (extractStep rem σ).1.countP P + (extractStep rem σ).2.1.countP P = rem.countP P := by
  have go : ∀ (xs ad kp : Ontology) (st : Sig),
      let res := xs.foldl (fun (ad, kp, st) a =>
        if isBotLocalAxiom st a then (ad, a :: kp, st)
        else (a :: ad, kp, st.union (axiomSig a))) (ad, kp, st)
      res.1.countP P + res.2.1.countP P = ad.countP P + kp.countP P + xs.countP P := by
    intro xs
    induction xs with
    | nil => intro ad kp st; simp
    | cons a tail ih =>
      intro ad kp st
      simp only [List.foldl_cons, List.countP_cons]
      split
      · have h := ih ad (a :: kp) st
        simp only [List.countP_cons] at h
        omega
      · have h := ih (a :: ad) kp (st.union (axiomSig a))
        simp only [List.countP_cons] at h
        omega
  simpa [extractStep] using go rem [] [] σ

private theorem extractLoop_countP_le (picked rem : Ontology) (σ : Sig) (P : Axiom → Bool) :
    (extractLoop picked rem σ).1.countP P ≤ picked.countP P + rem.countP P := by
  unfold extractLoop
  dsimp only
  split
  · simp [List.countP_reverse]
  · rename_i hne
    have hprops := extractStep_props rem σ
    have hlt : (extractStep rem σ).2.1.length < rem.length := by
      have hlen := hprops.1
      cases h1 : (extractStep rem σ).1 with
      | nil => simp [h1] at hne
      | cons _ _ => rw [h1] at hlen; simp at hlen; omega
    have ih := extractLoop_countP_le ((extractStep rem σ).1 ++ picked)
      (extractStep rem σ).2.1 (extractStep rem σ).2.2 P
    have hstep := extractStep_countP rem σ P
    rw [List.countP_append] at ih
    omega
termination_by rem.length

theorem extractBotModule_countP_le (o : Ontology) (seed : Sig) (P : Axiom → Bool) :
    (extractBotModule o seed).1.countP P ≤ o.countP P := by
  simpa [extractBotModule] using extractLoop_countP_le [] o seed P

/-- `extractBotModuleWithIndex` never duplicates axioms of `o`: for every predicate `P`,
    the module contains at most as many `P`-axioms as `o`. -/
theorem extractBotModuleWithIndex_countP_le (idx : LocalityIndex) (o : Ontology) (seed : Sig)
    (P : Axiom → Bool) :
    (extractBotModuleWithIndex idx o seed).1.countP P ≤ o.countP P := by
  unfold extractBotModuleWithIndex
  split
  · rename_i r hr
    unfold extractIndexed? at hr
    split at hr
    · rename_i hc
      simp only [withPtrEq, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hax : idx.axioms = o.toArray := hc.2 ▸ (idx.checked.2 hc.1.1).1
      dsimp only at hr
      split at hr
      · cases hr
        rw [hax]
        have hnd := runWorklist_nodup idx seed
        have hperm := List.mergeSort_perm
          (idx.runWorklist seed ({} : Std.HashSet Nat) (·.contains ·) (·.insert ·)).1.toList
          (· ≤ ·)
        exact countP_filterMap_getElem?_le o P (hperm.nodup_iff.mpr hnd)
      · cases hr
    · cases hr
  · unfold extractByScan
    dsimp only
    split
    · split
      · split
        · rename_i mod hmask
          simpa using verifyMaskAux_countP_le _ _ P 0 o [] mod hmask
        · exact extractBotModule_countP_le o seed P
      · exact extractBotModule_countP_le o seed P
    · exact extractBotModule_countP_le o seed P

end Sabrina.OWL2.ModuleExtraction
