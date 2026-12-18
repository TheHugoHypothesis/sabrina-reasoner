import Sabrina.Services.ABox.Materialize
import Sabrina.Services.ABox.MaterializeSound

/-!
# Completeness of Sub-Data-Property Materialization (`SubDataComplete`)

Proves `materializeSubDataProps_complete`: on any satisfiable OWL 2 DL ontology `o` (with a
valid TBox context `TctxCovers o tctx?`, satisfied by `buildTBoxFastCtx`), every entailed
`SubDataPropertyOf(r, s)` between distinct named data properties `r, s ∈ namedDataProperties o decls`
is returned by `Materialize.materializeSubDataProps`.

Every pruning pass is proved never to discard an entailed pair:
- `checkTiered_complete`: exact `satThenFast` + ⊥-module checks.
- `coupledDataCleared_complete`, `coupledDataPairs_complete`: certified `classifyCoupled` refutations.
- `groupDataWitness_complete`, `dataWitnessSupers_complete`, `groupDataRefuted_complete`,
  `subDataRefuted_complete`: checked models of ⊥-modules (extended to `o` via `restrictToSig`
  when `tctx? = none`, or via disjoint union `duInterp` when `disjointUnionSafe o = true`).
-/

namespace Sabrina.OWL2.Materialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Profile
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Classifiers
open Sabrina.OWL2.Classification

/-! ## 1. Exactness of `satThenFast`, `checkOnModule`, and `checkTiered` -/

theorem checkOnModule_exact {o : Ontology} {idx : LocalityIndex} {ax : Axiom} {b : Bool}
    (h : checkOnModule o idx ax = some b) :
    b = true ↔ Entails realDatatypeMap o [ax] := by
  unfold checkOnModule at h
  have hv := extractBotModuleWithIndex_valid idx o (axiomSig ax)
  have hiff := decidesAxiomEntails_iff_on (fun {_} _ _ _ {_} hb => satThenFast_exact hb) h
  have hmod := hv.entails_iff (d := realDatatypeMap) (Q := [ax])
    (fun q hq => by rw [List.mem_singleton.mp hq]; exact Sig.Subset.refl _)
  exact hiff.trans hmod.symm

private theorem mem_of_contains_doneMap {via : List Axiom} {ax : Axiom}
    (h : ((via.foldl (fun (acc : Std.HashMap String (List Axiom)) x =>
      let k := renderAxiom x; acc.insert k (x :: acc.getD k [])) {}).getD (renderAxiom ax) []).contains ax = true) :
    ax ∈ via := by
  have aux : ∀ (L : List Axiom) (m : Std.HashMap String (List Axiom)),
      (∀ k a, a ∈ m.getD k [] → a ∈ via) → (∀ x ∈ L, x ∈ via) →
      ∀ k a, a ∈ (L.foldl (fun (acc : Std.HashMap String (List Axiom)) x =>
        let k := renderAxiom x; acc.insert k (x :: acc.getD k [])) m).getD k [] → a ∈ via := by
    intro L
    induction L with
    | nil => intro m hm _ k a ha; exact hm k a ha
    | cons x xs ih =>
      intro m hm hL
      apply ih _ _ (fun y hy => hL y (List.mem_cons_of_mem _ hy))
      intro k a ha
      simp only [Std.HashMap.getD_insert] at ha
      split at ha
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact hL a List.mem_cons_self
        · exact hm _ a ha'
      · exact hm k a ha
  exact aux via {} (fun _ _ h => by simp at h) (fun _ h => h) _ ax (List.contains_iff_mem.mp h)

theorem checkTiered_complete {o : Ontology} {idx : LocalityIndex} :
    ∀ {parts : List (Ontology × LocalityIndex)} {w : Nat} {cands L : List Axiom},
      checkTiered o idx parts w cands = some L →
      ∀ ax ∈ cands, Entails realDatatypeMap o [ax] → ax ∈ L
  | [], w, cands, L, h, ax, hmem, hent => by
    unfold checkTiered at h
    rw [Classifiers.mapIndependent_eq] at h
    obtain ⟨rows, hrows, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨r, hrm, hr⟩ := (mapM_some_spec _ _ hrows).2 ((checkOnModule o idx ax).map (ax, ·))
      (List.mem_map.mpr ⟨ax, hmem, rfl⟩)
    change Option.map (ax, ·) (checkOnModule o idx ax) = some r at hr
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hr
    have hbt : b = true := (checkOnModule_exact hb).mpr hent
    subst hbt
    exact List.mem_filterMap.mpr ⟨(ax, true), hrm, rfl⟩
  | (part, partIdx) :: more, w, cands, L, h, ax, hmem, hent => by
    unfold checkTiered at h
    obtain ⟨viaMore, hM, rfl⟩ := Option.map_eq_some_iff.mp h
    by_cases hdone : (((((Classifiers.mapIndependent w (fun ax => (ax, checkOnModule part partIdx ax)) cands).filterMap fun
        | (ax, some true) => some ax
        | _ => none).foldl (fun (acc : Std.HashMap String (List Axiom)) ax =>
          let k := renderAxiom ax; acc.insert k (ax :: acc.getD k [])) {}).getD (renderAxiom ax) []).contains ax) = true
    · exact List.mem_append_left _ (mem_of_contains_doneMap hdone)
    · have hrest : ax ∈ cands.filter fun ax =>
          !(((((Classifiers.mapIndependent w (fun ax => (ax, checkOnModule part partIdx ax)) cands).filterMap fun
            | (ax, some true) => some ax
            | _ => none).foldl (fun (acc : Std.HashMap String (List Axiom)) ax =>
              let k := renderAxiom ax; acc.insert k (ax :: acc.getD k [])) {}).getD (renderAxiom ax) []).contains ax) := by
        refine List.mem_filter.mpr ⟨hmem, ?_⟩
        rw [Bool.eq_false_iff.mpr hdone]; rfl
      exact List.mem_append_right _ (checkTiered_complete hM ax hrest hent)

/-! ## 2. Disjoint Union of Models & `moduleModel?` Completeness -/

/-- A TBox context covers all non-ABox, non-enumeration-bounded axioms of `o` when `disjointUnionSafe o = true`. -/
def TctxCovers (o : Ontology) (tctx? : Option TBoxFastCtx) : Prop :=
  ∀ t, tctx? = some t →
    (∀ a ∈ t.tboxOnt, a ∈ o ∧ duNomBoundedClass a = none) ∧
    (disjointUnionSafe o = true → ∀ a ∈ o, !isABoxAx a = true → duNomBoundedClass a = none → a ∈ t.tboxOnt)
where
  isABoxAx : Axiom → Bool
    | .classAssertion .. | .objectAssertion .. | .negativeObjectAssertion ..
    | .dataAssertion .. | .negativeDataAssertion .. | .sameIndividuals .. | .differentIndividuals .. => true
    | _ => false

private theorem duSafeClassExpr_noIndiv : ∀ {c : ClassExpr}, duSafeClassExpr c = true →
    (match c with | .oneOf _ | .objectValue _ _ => true | _ => false) = false
  | .oneOf _, h => by simp [duSafeClassExpr] at h
  | .objectValue _ _, h => by simp [duSafeClassExpr] at h
  | .named _, _ | .complement _, _ | .intersection _ _, _ | .union _ _, _
  | .objectSome _ _, _ | .objectAll _ _, _ | .objectSelf _, _
  | .objectMin _ _ _, _ | .objectMax _ _ _, _ | .objectExact _ _ _, _
  | .dataSome _ _, _ | .dataAll _ _, _ | .dataValue _ _, _
  | .dataMin _ _ _, _ | .dataMax _ _ _, _ | .dataExact _ _ _, _ => rfl

/-- Helper: `buildTBoxFastCtx` satisfies `TctxCovers` (every non-ABox `duSafeAxiom` of `o`
    passes `!isABoxAxiomFast && !isNomOrKeyAxiomFast`). -/
theorem tctxCovers_none (o : Ontology) : TctxCovers o none := by
  intro t ht; cases ht

private theorem exprHasIndiv_false_of_duSafe : ∀ {c : ClassExpr},
    duSafeClassExpr c = true → Classifiers.exprHasIndiv c = false := by
  intro c
  induction c with
  | named _ | objectSelf _ | dataSome _ _ | dataAll _ _ | dataValue _ _
  | dataMin _ _ _ | dataMax _ _ _ | dataExact _ _ _ => intro _; rfl
  | oneOf _ | objectValue _ _ => intro h; simp [duSafeClassExpr] at h
  | complement a ih => intro h; exact ih h
  | intersection a b iha ihb =>
    intro h; simp only [duSafeClassExpr, Bool.and_eq_true] at h
    simp [Classifiers.exprHasIndiv, iha h.1, ihb h.2]
  | union a b iha ihb =>
    intro h; simp only [duSafeClassExpr, Bool.and_eq_true] at h
    simp [Classifiers.exprHasIndiv, iha h.1, ihb h.2]
  | objectSome _ a ih | objectAll _ a ih
  | objectMin _ _ a ih | objectMax _ _ a ih | objectExact _ _ a ih =>
    intro h; simp only [duSafeClassExpr, Bool.and_eq_true] at h; exact ih h.2

private theorem isNomOrKeyAxiomFast_false_of_duSafe : ∀ {ax : Axiom},
    duSafeAxiomCore ax = true → Classifiers.isNomOrKeyAxiomFast ax = false
  | .subClassOf a b, h => by
    simp only [duSafeAxiomCore, Bool.and_eq_true] at h
    simp [Classifiers.isNomOrKeyAxiomFast, exprHasIndiv_false_of_duSafe h.1, exprHasIndiv_false_of_duSafe h.2]
  | .equivalentClasses cs, h | .disjointClasses cs, h | .disjointUnion _ cs, h => by
    simp only [Classifiers.isNomOrKeyAxiomFast]
    cases ha : cs.any Classifiers.exprHasIndiv with
    | false => rfl
    | true =>
      obtain ⟨c, hc, hci⟩ := List.any_eq_true.mp ha
      rw [exprHasIndiv_false_of_duSafe (List.all_eq_true.mp h c hc)] at hci
      cases hci
  | .objectPropertyDomain _ c, h | .objectPropertyRange _ c, h | .dataPropertyDomain _ c, h => by
    simp only [duSafeAxiomCore, Bool.and_eq_true] at h
    exact exprHasIndiv_false_of_duSafe h.2
  | .hasKey _ _ _, h => by simp [duSafeAxiomCore] at h
  | .subObjectProperty .., _ | .subObjectPropertyChain .., _
  | .equivalentObjectProperties .., _ | .disjointObjectProperties .., _
  | .inverseObjectProperties .., _ | .functionalObjectProperty .., _
  | .inverseFunctionalObjectProperty .., _ | .reflexiveObjectProperty .., _
  | .irreflexiveObjectProperty .., _ | .symmetricObjectProperty .., _
  | .asymmetricObjectProperty .., _ | .transitiveObjectProperty .., _
  | .subDataProperty .., _ | .equivalentDataProperties .., _
  | .disjointDataProperties .., _ | .dataPropertyRange .., _
  | .functionalDataProperty .., _ | .datatypeDefinition .., _
  | .classAssertion .., _ | .objectAssertion .., _ | .negativeObjectAssertion .., _
  | .dataAssertion .., _ | .negativeDataAssertion .., _
  | .sameIndividuals .., _ | .differentIndividuals .., _ => rfl

private theorem isNomOrKeyAxiomFast_true_of_nomBound : ∀ {ax : Axiom} {c : IRI},
    duNomBoundedClass ax = some c → Classifiers.isNomOrKeyAxiomFast ax = true
  | .equivalentClasses [.named _, .oneOf _], _, _ => rfl
  | .equivalentClasses [.oneOf _, .named _], _, _ => rfl
  | .subClassOf (.named _) (.oneOf _), _, _ => rfl

private theorem isABoxAxiomFast_eq (ax : Axiom) :
    Classifiers.isABoxAxiomFast ax = TctxCovers.isABoxAx ax := by
  cases ax <;> rfl

theorem tctxCovers_build {o : Ontology} {p : Problem} : TctxCovers o (buildTBoxFastCtx o p) := by
  intro t ht
  unfold buildTBoxFastCtx at ht
  simp only [bind, Option.bind] at ht
  split at ht
  · cases ht
  · split at ht
    · cases ht
    · split at ht
      · cases ht
      · simp only [pure, Option.some.injEq] at ht
        subst ht
        refine ⟨fun a ha => ?_, fun hdu a ha hnonA hnoNom => ?_⟩
        · obtain ⟨haO, hfilt⟩ := List.mem_filter.mp ha
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfilt
          refine ⟨haO, ?_⟩
          cases hnb : duNomBoundedClass a with
          | none => rfl
          | some c =>
            rw [isNomOrKeyAxiomFast_true_of_nomBound hnb] at hfilt
            cases hfilt.2
        · refine List.mem_filter.mpr ⟨ha, ?_⟩
          have hsafe := List.all_eq_true.mp hdu a ha
          simp only [duSafeAxiom, hnoNom, Option.isSome_none, Bool.false_or] at hsafe
          simp [isABoxAxiomFast_eq, isNomOrKeyAxiomFast_false_of_duSafe hsafe]
          cases hab : TctxCovers.isABoxAx a
          · rfl
          · simp [hab] at hnonA

/-- Disjoint union of an arbitrary model `I` of `o` and a ⊥-restricted `SROIQDModel` `m`
    over signature `σ`, placing all named individuals in `Sum.inl`. -/
def duInterp (I : Interpretation datatypeMap) (m : SROIQDModel) (σ : Sig) :
    Interpretation datatypeMap where
  Object := I.Object ⊕ m.graph.World
  objectNonempty := let ⟨x⟩ := I.objectNonempty; ⟨.inl x⟩
  Data := I.Data
  dataNonempty := I.dataNonempty
  embedValue := I.embedValue
  embedValue_injective := I.embedValue_injective
  classes c := fun
    | .inl x => I.classes c x
    | .inr x => (restrictToSig m.toInterpretation σ).classes c x
  objectProperties r := fun
    | .inl x, .inl y => I.objectProperties r x y
    | .inr x, .inr y => (restrictToSig m.toInterpretation σ).objectProperties r x y
    | _, _ => r = topObjectProperty
  dataProperties dp := fun
    | .inl x, d => I.dataProperties dp x d
    | .inr x, d =>
      if dp = topDataProperty then True
      else if dp = bottomDataProperty then False
      else σ.hasData dp = true ∧ ∃ v, I.embedValue v = d ∧ m.hasDataEdge dp x v = true
  individuals a := .inl (I.individuals a)
  datatypes := I.datatypes
  literalValue := I.literalValue
  lexicalAgreement := I.lexicalAgreement
  named := fun | .inl x => I.named x | .inr _ => False
  namedIndividual a := I.namedIndividual a
  thingExt := fun
    | .inl x => I.thingExt x
    | .inr x => (restrictToSig m.toInterpretation σ).thingExt x
  nothingExt := fun
    | .inl x => I.nothingExt x
    | .inr x => (restrictToSig m.toInterpretation σ).nothingExt x
  topObjectExt := fun
    | .inl x, .inl y => I.topObjectExt x y
    | .inr x, .inr y => (restrictToSig m.toInterpretation σ).topObjectExt x y
    | .inl _, .inr _ | .inr _, .inl _ => rfl
  bottomObjectExt := fun
    | .inl x, .inl y => I.bottomObjectExt x y
    | .inr x, .inr y => (restrictToSig m.toInterpretation σ).bottomObjectExt x y
    | .inl _, .inr _ | .inr _, .inl _ => by
      have h : bottomObjectProperty ≠ topObjectProperty := by decide
      exact h
  topDataExt := fun
    | .inl x, d => I.topDataExt x d
    | .inr _, _ => by simp
  bottomDataExt := fun
    | .inl x, d => I.bottomDataExt x d
    | .inr _, _ => by
      have h : bottomDataProperty ≠ topDataProperty := by decide
      simp [h]
  literalDatatypeExt := I.literalDatatypeExt
  datatypeAgreement := I.datatypeAgreement

private theorem dataHolds_du_embed (I : Interpretation datatypeMap) (m : SROIQDModel) (σ : Sig)
    {r : DataRange} (hr : duSafeDataRange r = true) (v : Value) :
    dataHolds (duInterp I m σ) (I.embedValue v) r ↔
      dataHolds (restrictToSig m.toInterpretation σ) (some v) r := by
  induction r with
  | datatype dt =>
    simp only [duSafeDataRange, Bool.or_eq_true, beq_iff_eq] at hr
    show I.datatypes dt (I.embedValue v) ↔
      (restrictToSig m.toInterpretation σ).datatypes dt (some v)
    rcases hr with rfl | hbi
    · exact ⟨fun _ => (restrictToSig m.toInterpretation σ).literalDatatypeExt _, fun _ => I.literalDatatypeExt _⟩
    · have h1 := I.datatypeAgreement dt hbi (I.embedValue v)
      have h2 := (restrictToSig m.toInterpretation σ).datatypeAgreement dt hbi (some v)
      refine h1.trans (Iff.trans ?_ h2.symm)
      constructor
      · rintro ⟨w, hws, hw⟩
        exact ⟨w, hws, congrArg some (I.embedValue_injective hw)⟩
      · rintro ⟨w, hws, hw⟩
        exact ⟨w, hws, congrArg I.embedValue (Option.some.inj hw)⟩
  | complement a ih => exact not_congr (ih hr)
  | intersection a b iha ihb =>
    simp only [duSafeDataRange, Bool.and_eq_true] at hr
    exact and_congr (iha hr.1) (ihb hr.2)
  | union a b iha ihb =>
    simp only [duSafeDataRange, Bool.and_eq_true] at hr
    exact or_congr (iha hr.1) (ihb hr.2)
  | oneOf ls =>
    simp only [duSafeDataRange, List.all_eq_true] at hr
    constructor
    · rintro ⟨l, hl, heq⟩
      obtain ⟨vl, hvl⟩ := Option.isSome_iff_exists.mp (hr l hl)
      have hlI := I.lexicalAgreement l vl hvl
      change I.literalValue l = I.embedValue v at heq
      rw [hlI] at heq
      have hveq := I.embedValue_injective heq
      refine ⟨l, hl, ?_⟩
      change (restrictToSig m.toInterpretation σ).literalValue l = some v
      change decodeLiteral l = some v
      rw [hvl, hveq]
    · rintro ⟨l, hl, heq⟩
      obtain ⟨vl, hvl⟩ := Option.isSome_iff_exists.mp (hr l hl)
      change decodeLiteral l = some v at heq
      rw [hvl] at heq
      have hveq := Option.some.inj heq
      refine ⟨l, hl, ?_⟩
      show I.literalValue l = I.embedValue v
      rw [I.lexicalAgreement l vl hvl, hveq]
  | restriction dt fs =>
    simp only [duSafeDataRange, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hr
    obtain ⟨hdt, hfs⟩ := hr
    have hdtIff : I.datatypes dt (I.embedValue v) ↔
        (restrictToSig m.toInterpretation σ).datatypes dt (some v) := by
      rcases hdt with rfl | hbi
      · exact ⟨fun _ => (restrictToSig m.toInterpretation σ).literalDatatypeExt _, fun _ => I.literalDatatypeExt _⟩
      · have h1 := I.datatypeAgreement dt hbi (I.embedValue v)
        have h2 := (restrictToSig m.toInterpretation σ).datatypeAgreement dt hbi (some v)
        refine h1.trans (Iff.trans ?_ h2.symm)
        constructor
        · rintro ⟨w, hws, hw⟩; exact ⟨w, hws, congrArg some (I.embedValue_injective hw)⟩
        · rintro ⟨w, hws, hw⟩; exact ⟨w, hws, congrArg I.embedValue (Option.some.inj hw)⟩
    refine and_congr hdtIff (forall₂_congr fun f hf => ?_)
    constructor
    · rintro ⟨b, w, hb, hsp, hw⟩
      exact ⟨b, w, hb, hsp, congrArg some (I.embedValue_injective hw)⟩
    · rintro ⟨b, w, hb, hsp, hw⟩
      exact ⟨b, w, hb, hsp, congrArg I.embedValue (Option.some.inj hw)⟩

private theorem dataHolds_du_eq (I : Interpretation datatypeMap) (m : SROIQDModel) (σ : Sig)
    (y : I.Data) (r : DataRange) :
    dataHolds (duInterp I m σ) y r ↔ dataHolds I y r := by
  induction r with
  | datatype _ | oneOf _ | restriction _ _ => exact Iff.rfl
  | complement _ ih => exact not_congr ih
  | intersection _ _ iha ihb => exact and_congr iha ihb
  | union _ _ iha ihb => exact or_congr iha ihb

private theorem restrictToSig_dataProp_some (m : SROIQDModel) (σ : Sig) {dp : IRI}
    (hnt : dp ≠ topDataProperty) {x : m.graph.World} {y : Option Value}
    (h : (restrictToSig m.toInterpretation σ).dataProperties dp x y) : ∃ v, y = some v := by
  simp only [restrictToSig, SROIQDModel.toInterpretation, hnt, ↓reduceIte] at h
  by_cases hσ : σ.hasData dp = true
  · simp only [hσ, ↓reduceIte] at h
    by_cases hbot : dp = bottomDataProperty
    · simp [hbot] at h
    · simp only [hbot, ↓reduceIte] at h
      obtain ⟨v, rfl, _⟩ := h; exact ⟨v, rfl⟩
  · simp [hσ] at h

private theorem objectHolds_du_inl (I : Interpretation datatypeMap) (m : SROIQDModel) (σ : Sig)
    {r : ObjectProperty} (hr : (match r with | .named n | .inverse n => n != topObjectProperty) = true)
    (x : I.Object) (y : (duInterp I m σ).Object) :
    objectHolds (duInterp I m σ) r (.inl x) y ↔
      ∃ y', y = .inl y' ∧ objectHolds I r x y' := by
  cases r with
  | named n =>
    have hn : n ≠ topObjectProperty := bne_iff_ne.mp hr
    cases y with
    | inl y' => simp [objectHolds, duInterp]
    | inr y' => simp [objectHolds, duInterp, hn]
  | inverse n =>
    have hn : n ≠ topObjectProperty := bne_iff_ne.mp hr
    cases y with
    | inl y' => simp [objectHolds, duInterp]
    | inr y' => simp [objectHolds, duInterp, hn]

private theorem objectHolds_du_inr (I : Interpretation datatypeMap) (m : SROIQDModel) (σ : Sig)
    {r : ObjectProperty} (hr : (match r with | .named n | .inverse n => n != topObjectProperty) = true)
    (x : m.graph.World) (y : (duInterp I m σ).Object) :
    objectHolds (duInterp I m σ) r (.inr x) y ↔
      ∃ y', y = .inr y' ∧ objectHolds (restrictToSig m.toInterpretation σ) r x y' := by
  cases r with
  | named n =>
    have hn : n ≠ topObjectProperty := bne_iff_ne.mp hr
    cases y with
    | inl y' => simp [objectHolds, duInterp, hn]
    | inr y' =>
      simp only [objectHolds, duInterp, Sum.inr.injEq]
      exact ⟨fun h => ⟨y', rfl, h⟩, fun ⟨_, h, hp⟩ => by cases h; exact hp⟩
  | inverse n =>
    have hn : n ≠ topObjectProperty := bne_iff_ne.mp hr
    cases y with
    | inl y' => simp [objectHolds, duInterp, hn]
    | inr y' =>
      simp only [objectHolds, duInterp, Sum.inr.injEq]
      exact ⟨fun h => ⟨y', rfl, h⟩, fun ⟨_, h, hp⟩ => by cases h; exact hp⟩

private theorem dataProp_du_inr (I : Interpretation datatypeMap) (m : SROIQDModel) (σ : Sig)
    {dp : IRI} (hdp : (dp != topDataProperty) = true) (x : m.graph.World) (d : I.Data) :
    (duInterp I m σ).dataProperties dp (.inr x) d ↔
      ∃ v, I.embedValue v = d ∧ (restrictToSig m.toInterpretation σ).dataProperties dp x (some v) := by
  have hnt : dp ≠ topDataProperty := bne_iff_ne.mp hdp
  show (if dp = topDataProperty then True else if dp = bottomDataProperty then False
        else σ.hasData dp = true ∧ ∃ v, I.embedValue v = d ∧ m.hasDataEdge dp x v = true) ↔ _
  simp only [hnt, ↓reduceIte]
  by_cases hbot : dp = bottomDataProperty
  · have hbt : bottomDataProperty ≠ topDataProperty := by decide
    simp [hbot, restrictToSig, SROIQDModel.toInterpretation, hbt]
  · simp only [hbot, ↓reduceIte, restrictToSig, SROIQDModel.toInterpretation, hnt]
    by_cases hσ : σ.hasData dp = true
    · simp only [hσ, ↓reduceIte, true_and]
      constructor
      · rintro ⟨v, rfl, he⟩; exact ⟨v, rfl, v, rfl, he⟩
      · rintro ⟨v, rfl, w, hvw, he⟩; cases Option.some.inj hvw; exact ⟨v, rfl, he⟩
    · simp [hσ]

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ {x y}, f x = f y → x = y)
    {xs : List α} (hnd : xs.Nodup) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (hnd.imp fun hne heq => hne (hinj heq))

private theorem nodup_attach_core {α : Type} {xs : List α} (hnd : xs.Nodup) : xs.attach.Nodup := by
  have hmap : (xs.attach.map Subtype.val).Nodup := by simpa using hnd
  have hp := List.pairwise_map.mp hmap
  exact hp.imp fun hne heq => hne (congrArg Subtype.val heq)

private theorem atLeast_map_inj {α β : Type} {f : α → β} (hinj : ∀ {x y}, f x = f y → x = y)
    {p : α → Prop} {q : β → Prop}
    (hpq : ∀ y, q y ↔ ∃ x, f x = y ∧ p x) (k : Nat) :
    AtLeast k q ↔ AtLeast k p := by
  constructor
  · rintro ⟨ys, hlen, hnd, hall⟩
    have hmem : ∀ y : { y // y ∈ ys }, ∃ x, f x = y.1 ∧ p x := fun y => (hpq y.1).mp (hall y.1 y.2)
    let g : { y // y ∈ ys } → α := fun y => Classical.choose (hmem y)
    have hg : ∀ y : { y // y ∈ ys }, f (g y) = y.1 ∧ p (g y) := fun y => Classical.choose_spec (hmem y)
    let xs := ys.attach.map g
    refine ⟨xs, by simp [xs, hlen], ?_, fun x hx => ?_⟩
    · refine nodup_map_of_inj (fun {a b} hab => ?_) (nodup_attach_core hnd)
      have hfa := (hg a).1
      have hfb := (hg b).1
      rw [hab] at hfa
      exact Subtype.ext (hfa.symm.trans hfb)
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact (hg y).2
  · rintro ⟨xs, hlen, hnd, hall⟩
    refine ⟨xs.map f, by simp [hlen], nodup_map_of_inj hinj hnd, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (hpq (f x)).mpr ⟨x, rfl, hall x hx⟩

private theorem classHolds_duInterp (I : Interpretation datatypeMap) (m : SROIQDModel) (σ : Sig)
    {c : ClassExpr} (hc : duSafeClassExpr c = true) :
    (∀ x, classHolds (duInterp I m σ) (.inl x) c ↔ classHolds I x c) ∧
    (∀ x, classHolds (duInterp I m σ) (.inr x) c ↔ classHolds (restrictToSig m.toInterpretation σ) x c) := by
  induction c with
  | named _ => exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | complement a ih =>
    obtain ⟨hL, hR⟩ := ih hc
    exact ⟨fun x => not_congr (hL x), fun x => not_congr (hR x)⟩
  | intersection a b iha ihb =>
    simp only [duSafeClassExpr, Bool.and_eq_true] at hc
    obtain ⟨hLa, hRa⟩ := iha hc.1
    obtain ⟨hLb, hRb⟩ := ihb hc.2
    exact ⟨fun x => and_congr (hLa x) (hLb x), fun x => and_congr (hRa x) (hRb x)⟩
  | union a b iha ihb =>
    simp only [duSafeClassExpr, Bool.and_eq_true] at hc
    obtain ⟨hLa, hRa⟩ := iha hc.1
    obtain ⟨hLb, hRb⟩ := ihb hc.2
    exact ⟨fun x => or_congr (hLa x) (hLb x), fun x => or_congr (hRa x) (hRb x)⟩
  | oneOf _ | objectValue _ _ => simp [duSafeClassExpr] at hc
  | objectSelf r =>
    constructor
    · intro x; cases r <;> exact Iff.rfl
    · intro x; cases r <;> exact Iff.rfl
  | objectSome r a ih =>
    simp only [duSafeClassExpr, Bool.and_eq_true] at hc
    obtain ⟨hLa, hRa⟩ := ih hc.2
    constructor
    · intro x
      constructor
      · rintro ⟨y, hxy, hy⟩
        obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inl I m σ hc.1 x y).mp hxy
        exact ⟨y', hxy', (hLa y').mp hy⟩
      · rintro ⟨y', hxy', hy'⟩
        exact ⟨.inl y', (objectHolds_du_inl I m σ hc.1 x (.inl y')).mpr ⟨y', rfl, hxy'⟩, (hLa y').mpr hy'⟩
    · intro x
      constructor
      · rintro ⟨y, hxy, hy⟩
        obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inr I m σ hc.1 x y).mp hxy
        exact ⟨y', hxy', (hRa y').mp hy⟩
      · rintro ⟨y', hxy', hy'⟩
        exact ⟨.inr y', (objectHolds_du_inr I m σ hc.1 x (.inr y')).mpr ⟨y', rfl, hxy'⟩, (hRa y').mpr hy'⟩
  | objectAll r a ih =>
    simp only [duSafeClassExpr, Bool.and_eq_true] at hc
    obtain ⟨hLa, hRa⟩ := ih hc.2
    constructor
    · intro x
      constructor
      · intro h y' hxy'
        exact (hLa y').mp (h (.inl y') ((objectHolds_du_inl I m σ hc.1 x (.inl y')).mpr ⟨y', rfl, hxy'⟩))
      · intro h y hxy
        obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inl I m σ hc.1 x y).mp hxy
        exact (hLa y').mpr (h y' hxy')
    · intro x
      constructor
      · intro h y' hxy'
        exact (hRa y').mp (h (.inr y') ((objectHolds_du_inr I m σ hc.1 x (.inr y')).mpr ⟨y', rfl, hxy'⟩))
      · intro h y hxy
        obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inr I m σ hc.1 x y).mp hxy
        exact (hRa y').mpr (h y' hxy')
  | objectMin n r a ih =>
    simp only [duSafeClassExpr, Bool.and_eq_true] at hc
    obtain ⟨hLa, hRa⟩ := ih hc.2
    constructor
    · intro x
      exact atLeast_map_inj (f := Sum.inl) (fun h => Sum.inl.inj h) (fun y => by
        constructor
        · rintro ⟨hxy, hy⟩
          obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inl I m σ hc.1 x y).mp hxy
          exact ⟨y', rfl, hxy', (hLa y').mp hy⟩
        · rintro ⟨y', rfl, hxy', hy'⟩
          exact ⟨(objectHolds_du_inl I m σ hc.1 x (.inl y')).mpr ⟨y', rfl, hxy'⟩, (hLa y').mpr hy'⟩) n
    · intro x
      exact atLeast_map_inj (f := Sum.inr) (fun h => Sum.inr.inj h) (fun y => by
        constructor
        · rintro ⟨hxy, hy⟩
          obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inr I m σ hc.1 x y).mp hxy
          exact ⟨y', rfl, hxy', (hRa y').mp hy⟩
        · rintro ⟨y', rfl, hxy', hy'⟩
          exact ⟨(objectHolds_du_inr I m σ hc.1 x (.inr y')).mpr ⟨y', rfl, hxy'⟩, (hRa y').mpr hy'⟩) n
  | objectMax n r a ih =>
    simp only [duSafeClassExpr, Bool.and_eq_true] at hc
    obtain ⟨hLa, hRa⟩ := ih hc.2
    constructor
    · intro x
      exact not_congr (atLeast_map_inj (f := Sum.inl) (fun h => Sum.inl.inj h) (fun y => by
        constructor
        · rintro ⟨hxy, hy⟩
          obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inl I m σ hc.1 x y).mp hxy
          exact ⟨y', rfl, hxy', (hLa y').mp hy⟩
        · rintro ⟨y', rfl, hxy', hy'⟩
          exact ⟨(objectHolds_du_inl I m σ hc.1 x (.inl y')).mpr ⟨y', rfl, hxy'⟩, (hLa y').mpr hy'⟩) (n + 1))
    · intro x
      exact not_congr (atLeast_map_inj (f := Sum.inr) (fun h => Sum.inr.inj h) (fun y => by
        constructor
        · rintro ⟨hxy, hy⟩
          obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inr I m σ hc.1 x y).mp hxy
          exact ⟨y', rfl, hxy', (hRa y').mp hy⟩
        · rintro ⟨y', rfl, hxy', hy'⟩
          exact ⟨(objectHolds_du_inr I m σ hc.1 x (.inr y')).mpr ⟨y', rfl, hxy'⟩, (hRa y').mpr hy'⟩) (n + 1))
  | objectExact n r a ih =>
    simp only [duSafeClassExpr, Bool.and_eq_true] at hc
    obtain ⟨hLa, hRa⟩ := ih hc.2
    constructor
    · intro x
      have hAt : ∀ k, AtLeast k (fun y => objectHolds (duInterp I m σ) r (.inl x) y ∧ classHolds (duInterp I m σ) y a) ↔
          AtLeast k (fun y' => objectHolds I r x y' ∧ classHolds I y' a) := fun k =>
        atLeast_map_inj (f := Sum.inl) (fun h => Sum.inl.inj h) (fun y => by
          constructor
          · rintro ⟨hxy, hy⟩
            obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inl I m σ hc.1 x y).mp hxy
            exact ⟨y', rfl, hxy', (hLa y').mp hy⟩
          · rintro ⟨y', rfl, hxy', hy'⟩
            exact ⟨(objectHolds_du_inl I m σ hc.1 x (.inl y')).mpr ⟨y', rfl, hxy'⟩, (hLa y').mpr hy'⟩) k
      exact and_congr (hAt n) (not_congr (hAt (n + 1)))
    · intro x
      have hAt : ∀ k, AtLeast k (fun y => objectHolds (duInterp I m σ) r (.inr x) y ∧ classHolds (duInterp I m σ) y a) ↔
          AtLeast k (fun y' => objectHolds (restrictToSig m.toInterpretation σ) r x y' ∧ classHolds (restrictToSig m.toInterpretation σ) y' a) := fun k =>
        atLeast_map_inj (f := Sum.inr) (fun h => Sum.inr.inj h) (fun y => by
          constructor
          · rintro ⟨hxy, hy⟩
            obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inr I m σ hc.1 x y).mp hxy
            exact ⟨y', rfl, hxy', (hRa y').mp hy⟩
          · rintro ⟨y', rfl, hxy', hy'⟩
            exact ⟨(objectHolds_du_inr I m σ hc.1 x (.inr y')).mpr ⟨y', rfl, hxy'⟩, (hRa y').mpr hy'⟩) k
      exact and_congr (hAt n) (not_congr (hAt (n + 1)))
  | dataSome dp d =>
    simp only [duSafeClassExpr, Bool.and_eq_true] at hc
    refine ⟨fun x => exists_congr fun y => and_congr Iff.rfl (dataHolds_du_eq I m σ y d), fun x => ?_⟩
    constructor
    · rintro ⟨y, hxy, hy⟩
      obtain ⟨v, rfl, hxv⟩ := (dataProp_du_inr I m σ hc.1 x y).mp hxy
      exact ⟨some v, hxv, (dataHolds_du_embed I m σ hc.2 v).mp hy⟩
    · rintro ⟨y, hxy, hy⟩
      obtain ⟨v, rfl⟩ := restrictToSig_dataProp_some m σ (bne_iff_ne.mp hc.1) hxy
      exact ⟨I.embedValue v, (dataProp_du_inr I m σ hc.1 x _).mpr ⟨v, rfl, hxy⟩,
        (dataHolds_du_embed I m σ hc.2 v).mpr hy⟩
  | dataAll dp d =>
    simp only [duSafeClassExpr, Bool.and_eq_true] at hc
    refine ⟨fun x => forall_congr' fun y => imp_congr Iff.rfl (dataHolds_du_eq I m σ y d), fun x => ?_⟩
    constructor
    · intro h y hxy
      obtain ⟨v, rfl⟩ := restrictToSig_dataProp_some m σ (bne_iff_ne.mp hc.1) hxy
      exact (dataHolds_du_embed I m σ hc.2 v).mp (h (I.embedValue v) ((dataProp_du_inr I m σ hc.1 x _).mpr ⟨v, rfl, hxy⟩))
    · intro h y hxy
      obtain ⟨v, rfl, hxv⟩ := (dataProp_du_inr I m σ hc.1 x y).mp hxy
      exact (dataHolds_du_embed I m σ hc.2 v).mpr (h (some v) hxv)
  | dataValue dp l =>
    simp only [duSafeClassExpr, Bool.and_eq_true] at hc
    refine ⟨fun _ => Iff.rfl, fun x => ?_⟩
    obtain ⟨vl, hvl⟩ := Option.isSome_iff_exists.mp hc.2
    have hlI := I.lexicalAgreement l vl hvl
    change (duInterp I m σ).dataProperties dp (.inr x) (I.literalValue l) ↔
      (restrictToSig m.toInterpretation σ).dataProperties dp x (decodeLiteral l)
    rw [hlI, hvl, dataProp_du_inr I m σ hc.1]
    constructor
    · rintro ⟨v, heq, hv⟩; rw [← I.embedValue_injective heq]; exact hv
    · intro hv; exact ⟨vl, rfl, hv⟩
  | dataMin n dp d =>
    simp only [duSafeClassExpr, Bool.and_eq_true] at hc
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have hd := fun y => dataHolds_du_eq I m σ y d
      exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (hd y).mp (hp y hy).2⟩⟩,
             fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (hd y).mpr (hp y hy).2⟩⟩⟩
    · have h1 := atLeast_map_inj (f := I.embedValue) I.embedValue_injective (p := fun v =>
        (restrictToSig m.toInterpretation σ).dataProperties dp x (some v) ∧
        dataHolds (restrictToSig m.toInterpretation σ) (some v) d)
        (q := fun y => (duInterp I m σ).dataProperties dp (.inr x) y ∧ dataHolds (duInterp I m σ) y d) (fun y => by
        constructor
        · rintro ⟨hxy, hy⟩
          obtain ⟨v, rfl, hxv⟩ := (dataProp_du_inr I m σ hc.1 x y).mp hxy
          exact ⟨v, rfl, hxv, (dataHolds_du_embed I m σ hc.2 v).mp hy⟩
        · rintro ⟨v, rfl, hxv, hv⟩
          exact ⟨(dataProp_du_inr I m σ hc.1 x _).mpr ⟨v, rfl, hxv⟩, (dataHolds_du_embed I m σ hc.2 v).mpr hv⟩) n
      have h2 := atLeast_map_inj (f := Option.some) Option.some.inj (p := fun v =>
        (restrictToSig m.toInterpretation σ).dataProperties dp x (some v) ∧
        dataHolds (restrictToSig m.toInterpretation σ) (some v) d)
        (q := fun y => (restrictToSig m.toInterpretation σ).dataProperties dp x y ∧
          dataHolds (restrictToSig m.toInterpretation σ) y d) (fun y => by
        constructor
        · rintro ⟨hxy, hy⟩
          obtain ⟨v, rfl⟩ := restrictToSig_dataProp_some m σ (bne_iff_ne.mp hc.1) hxy
          exact ⟨v, rfl, hxy, hy⟩
        · rintro ⟨v, rfl, hxy, hy⟩; exact ⟨hxy, hy⟩) n
      exact h1.trans h2.symm
  | dataMax n dp d =>
    simp only [duSafeClassExpr, Bool.and_eq_true] at hc
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have hd := fun y => dataHolds_du_eq I m σ y d
      exact not_congr
        ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (hd y).mp (hp y hy).2⟩⟩,
         fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (hd y).mpr (hp y hy).2⟩⟩⟩
    · have h1 := atLeast_map_inj (f := I.embedValue) I.embedValue_injective (p := fun v =>
        (restrictToSig m.toInterpretation σ).dataProperties dp x (some v) ∧
        dataHolds (restrictToSig m.toInterpretation σ) (some v) d)
        (q := fun y => (duInterp I m σ).dataProperties dp (.inr x) y ∧ dataHolds (duInterp I m σ) y d) (fun y => by
        constructor
        · rintro ⟨hxy, hy⟩
          obtain ⟨v, rfl, hxv⟩ := (dataProp_du_inr I m σ hc.1 x y).mp hxy
          exact ⟨v, rfl, hxv, (dataHolds_du_embed I m σ hc.2 v).mp hy⟩
        · rintro ⟨v, rfl, hxv, hv⟩
          exact ⟨(dataProp_du_inr I m σ hc.1 x _).mpr ⟨v, rfl, hxv⟩, (dataHolds_du_embed I m σ hc.2 v).mpr hv⟩) (n + 1)
      have h2 := atLeast_map_inj (f := Option.some) Option.some.inj (p := fun v =>
        (restrictToSig m.toInterpretation σ).dataProperties dp x (some v) ∧
        dataHolds (restrictToSig m.toInterpretation σ) (some v) d)
        (q := fun y => (restrictToSig m.toInterpretation σ).dataProperties dp x y ∧
          dataHolds (restrictToSig m.toInterpretation σ) y d) (fun y => by
        constructor
        · rintro ⟨hxy, hy⟩
          obtain ⟨v, rfl⟩ := restrictToSig_dataProp_some m σ (bne_iff_ne.mp hc.1) hxy
          exact ⟨v, rfl, hxy, hy⟩
        · rintro ⟨v, rfl, hxy, hy⟩; exact ⟨hxy, hy⟩) (n + 1)
      exact not_congr (h1.trans h2.symm)
  | dataExact n dp d =>
    simp only [duSafeClassExpr, Bool.and_eq_true] at hc
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have hd := fun y => dataHolds_du_eq I m σ y d
      have hAt : ∀ k, AtLeast k (fun y => (duInterp I m σ).dataProperties dp (.inl x) y ∧ dataHolds (duInterp I m σ) y d) ↔
          AtLeast k (fun y => I.dataProperties dp x y ∧ dataHolds I y d) := fun k =>
        ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (hd y).mp (hp y hy).2⟩⟩,
         fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (hd y).mpr (hp y hy).2⟩⟩⟩
      exact and_congr (hAt n) (not_congr (hAt (n + 1)))
    · have hAt : ∀ k, AtLeast k (fun y => (duInterp I m σ).dataProperties dp (.inr x) y ∧ dataHolds (duInterp I m σ) y d) ↔
          AtLeast k (fun y => (restrictToSig m.toInterpretation σ).dataProperties dp x y ∧ dataHolds (restrictToSig m.toInterpretation σ) y d) := fun k => by
        have h1 := atLeast_map_inj (f := I.embedValue) I.embedValue_injective (p := fun v =>
          (restrictToSig m.toInterpretation σ).dataProperties dp x (some v) ∧
          dataHolds (restrictToSig m.toInterpretation σ) (some v) d)
          (q := fun y => (duInterp I m σ).dataProperties dp (.inr x) y ∧ dataHolds (duInterp I m σ) y d) (fun y => by
          constructor
          · rintro ⟨hxy, hy⟩
            obtain ⟨v, rfl, hxv⟩ := (dataProp_du_inr I m σ hc.1 x y).mp hxy
            exact ⟨v, rfl, hxv, (dataHolds_du_embed I m σ hc.2 v).mp hy⟩
          · rintro ⟨v, rfl, hxv, hv⟩
            exact ⟨(dataProp_du_inr I m σ hc.1 x _).mpr ⟨v, rfl, hxv⟩, (dataHolds_du_embed I m σ hc.2 v).mpr hv⟩) k
        have h2 := atLeast_map_inj (f := Option.some) Option.some.inj (p := fun v =>
          (restrictToSig m.toInterpretation σ).dataProperties dp x (some v) ∧
          dataHolds (restrictToSig m.toInterpretation σ) (some v) d)
          (q := fun y => (restrictToSig m.toInterpretation σ).dataProperties dp x y ∧
            dataHolds (restrictToSig m.toInterpretation σ) y d) (fun y => by
          constructor
          · rintro ⟨hxy, hy⟩
            obtain ⟨v, rfl⟩ := restrictToSig_dataProp_some m σ (bne_iff_ne.mp hc.1) hxy
            exact ⟨v, rfl, hxy, hy⟩
          · rintro ⟨v, rfl, hxy, hy⟩; exact ⟨hxy, hy⟩) k
        exact h1.trans h2.symm
      exact and_congr (hAt n) (not_congr (hAt (n + 1)))

private theorem rolePath_duInterp (I : Interpretation datatypeMap) (m : SROIQDModel) (σ : Sig)
    {rs : List ObjectProperty}
    (hrs : rs.all (fun r => match r with | .named n | .inverse n => n != topObjectProperty) = true) :
    ∀ {x y : I.Object ⊕ m.graph.World}, rolePath (duInterp I m σ) rs x y →
      (∃ x' y', x = .inl x' ∧ y = .inl y' ∧ rolePath I rs x' y') ∨
      (∃ x' y', x = .inr x' ∧ y = .inr y' ∧ rolePath (restrictToSig m.toInterpretation σ) rs x' y') := by
  induction rs with
  | nil =>
    intro x y h
    subst h
    cases x with
    | inl x' => exact .inl ⟨x', x', rfl, rfl, rfl⟩
    | inr x' => exact .inr ⟨x', x', rfl, rfl, rfl⟩
  | cons r tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hrs
    intro x y ⟨z, hxz, hzy⟩
    cases x with
    | inl x' =>
      obtain ⟨z', rfl, hxz'⟩ := (objectHolds_du_inl I m σ hrs.1 x' z).mp hxz
      rcases ih hrs.2 hzy with ⟨_, y', h1, rfl, hp⟩ | ⟨_, _, h1, _⟩
      · cases Sum.inl.inj h1; exact .inl ⟨x', y', rfl, rfl, ⟨z', hxz', hp⟩⟩
      · cases h1
    | inr x' =>
      obtain ⟨z', rfl, hxz'⟩ := (objectHolds_du_inr I m σ hrs.1 x' z).mp hxz
      rcases ih hrs.2 hzy with ⟨_, _, h1, _⟩ | ⟨_, y', h1, rfl, hp⟩
      · cases h1
      · cases Sum.inr.inj h1; exact .inr ⟨x', y', rfl, rfl, ⟨z', hxz', hp⟩⟩

private theorem pairwise_disjoint_duInterp (I : Interpretation datatypeMap) (m : SROIQDModel) (σ : Sig)
    {cs : List ClassExpr} (hc : cs.all duSafeClassExpr = true)
    (h1 : cs.Pairwise fun a b => ∀ x, ¬ (classHolds I x a ∧ classHolds I x b))
    (h2 : cs.Pairwise fun a b => ∀ x, ¬ (classHolds (restrictToSig m.toInterpretation σ) x a ∧
      classHolds (restrictToSig m.toInterpretation σ) x b)) :
    cs.Pairwise fun a b => ∀ x, ¬ (classHolds (duInterp I m σ) x a ∧ classHolds (duInterp I m σ) x b) := by
  induction cs with
  | nil => exact .nil
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hc
    rw [List.pairwise_cons] at h1 h2 ⊢
    refine ⟨fun d hd x ⟨hxa, hxb⟩ => ?_, ih hc.2 h1.2 h2.2⟩
    have hc' := classHolds_duInterp I m σ hc.1
    have hd' := classHolds_duInterp I m σ (List.all_eq_true.mp hc.2 d hd)
    cases x with
    | inl x => exact h1.1 d hd x ⟨(hc'.1 x).mp hxa, (hd'.1 x).mp hxb⟩
    | inr x => exact h2.1 d hd x ⟨(hc'.2 x).mp hxa, (hd'.2 x).mp hxb⟩

private theorem duNomBoundsOk_empty {o : Ontology} {σ : Sig} {m : SROIQDModel}
    (hok : duNomBoundsOk o σ m = true) {ax : Axiom} (hax : ax ∈ o) {c : IRI}
    (hnb : duNomBoundedClass ax = some c) :
    ∀ w : m.graph.World, ¬ (restrictToSig m.toInterpretation σ).classes c w := by
  have hcNt : c ≠ thing := by
    unfold duNomBoundedClass at hnb
    split at hnb
    · split at hnb
      · rename_i hne; cases hnb; exact bne_iff_ne.mp hne
      · cases hnb
    · split at hnb
      · rename_i hne; cases hnb; exact bne_iff_ne.mp hne
      · cases hnb
    · split at hnb
      · rename_i hne; cases hnb; exact bne_iff_ne.mp hne
      · cases hnb
    · cases hnb
  have hmem : c ∈ o.filterMap duNomBoundedClass := List.mem_filterMap.mpr ⟨ax, hax, hnb⟩
  have hcond := List.all_eq_true.mp hok c hmem
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcond
  intro w hw
  simp only [restrictToSig, SROIQDModel.toInterpretation, hcNt, ↓reduceIte] at hw
  rcases hcond with hnoSig | hnoAtom
  · simp [hnoSig] at hw
  · cases hsig : σ.hasCls c with
    | false => simp [hsig] at hw
    | true =>
      simp only [hsig, ↓reduceIte] at hw
      by_cases hbot : c = nothing
      · simp [hbot] at hw
      · simp only [hbot, ↓reduceIte, Sabrina.RoleChains.Graph.atom] at hw
        have hcw : (c, w) ∈ m.graph.atoms := List.contains_iff_mem.mp hw
        have hne := List.all_eq_true.mp hnoAtom (c, w) hcw
        simp at hne

private theorem axiomHolds_duInterp_nomBound (I : Interpretation datatypeMap) (m : SROIQDModel) (σ : Sig)
    {ax : Axiom} {c : IRI} (hnb : duNomBoundedClass ax = some c) (hI : axiomHolds I ax)
    (hEmpty : ∀ w : m.graph.World, ¬ (restrictToSig m.toInterpretation σ).classes c w) :
    axiomHolds (duInterp I m σ) ax := by
  have hOneOfInl : ∀ (as : List Individual) (x : I.Object),
      classHolds (duInterp I m σ) (.inl x) (.oneOf as) ↔ classHolds I x (.oneOf as) := by
    intro as x
    simp only [classHolds, duInterp, Sum.inl.injEq]
  have hOneOfInr : ∀ (as : List Individual) (w : m.graph.World),
      ¬ classHolds (duInterp I m σ) (.inr w) (.oneOf as) := by
    intro as w ⟨a, _, heq⟩; cases heq
  unfold duNomBoundedClass at hnb
  split at hnb
  · rename_i c0 as
    split at hnb
    · cases hnb
      intro a ha b hb x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      cases x with
      | inl x =>
        have hEq : classHolds I x (.named c) ↔ classHolds I x (.oneOf as) :=
          hI _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) x
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Iff.rfl
        · exact hEq.trans (hOneOfInl as x).symm
        · exact (hOneOfInl as x).trans hEq.symm
        · exact Iff.rfl
      | inr w =>
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Iff.rfl
        · exact ⟨fun h => absurd h (hEmpty w), fun h => absurd h (hOneOfInr as w)⟩
        · exact ⟨fun h => absurd h (hOneOfInr as w), fun h => absurd h (hEmpty w)⟩
        · exact Iff.rfl
    · cases hnb
  · rename_i as c0
    split at hnb
    · cases hnb
      intro a ha b hb x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      cases x with
      | inl x =>
        have hEq : classHolds I x (.oneOf as) ↔ classHolds I x (.named c) :=
          hI _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) x
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Iff.rfl
        · exact (hOneOfInl as x).trans hEq
        · exact hEq.symm.trans (hOneOfInl as x).symm
        · exact Iff.rfl
      | inr w =>
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Iff.rfl
        · exact ⟨fun h => absurd h (hOneOfInr as w), fun h => absurd h (hEmpty w)⟩
        · exact ⟨fun h => absurd h (hEmpty w), fun h => absurd h (hOneOfInr as w)⟩
        · exact Iff.rfl
    · cases hnb
  · rename_i c0 as
    split at hnb
    · cases hnb
      intro x hx
      cases x with
      | inl x => exact (hOneOfInl as x).mpr (hI x hx)
      | inr w => exact absurd hx (hEmpty w)
    · cases hnb
  · cases hnb

private theorem axiomHolds_duInterp (I : Interpretation datatypeMap) (m : SROIQDModel) (σ : Sig)
    {ax : Axiom} (hsafe : duSafeAxiomCore ax = true) (hI : axiomHolds I ax)
    (hM : !TctxCovers.isABoxAx ax = true → axiomHolds (restrictToSig m.toInterpretation σ) ax) :
    axiomHolds (duInterp I m σ) ax := by
  cases ax with
  | classAssertion c a =>
    exact ((classHolds_duInterp I m σ hsafe).1 (I.individuals a)).mpr hI
  | objectAssertion r a b =>
    exact (objectHolds_du_inl I m σ hsafe (I.individuals a) (.inl (I.individuals b))).mpr ⟨I.individuals b, rfl, hI⟩
  | negativeObjectAssertion r a b =>
    intro h
    obtain ⟨_, heq, h'⟩ := (objectHolds_du_inl I m σ hsafe (I.individuals a) (.inl (I.individuals b))).mp h
    cases Sum.inl.inj heq
    exact hI h'
  | dataAssertion dp a l => exact hI
  | negativeDataAssertion dp a l => exact hI
  | sameIndividuals as =>
    intro a ha b hb; exact congrArg Sum.inl (hI a ha b hb)
  | differentIndividuals as =>
    exact List.Pairwise.imp (fun huv heq => huv (Sum.inl.inj heq)) hI
  | subClassOf a b =>
    simp only [duSafeAxiomCore, Bool.and_eq_true] at hsafe
    have ha := classHolds_duInterp I m σ hsafe.1
    have hb := classHolds_duInterp I m σ hsafe.2
    intro x hx
    cases x with
    | inl x => exact (hb.1 x).mpr (hI x ((ha.1 x).mp hx))
    | inr x => exact (hb.2 x).mpr (hM rfl x ((ha.2 x).mp hx))
  | equivalentClasses cs =>
    intro a ha b hb x
    have ha' := classHolds_duInterp I m σ (List.all_eq_true.mp hsafe a ha)
    have hb' := classHolds_duInterp I m σ (List.all_eq_true.mp hsafe b hb)
    cases x with
    | inl x => rw [ha'.1 x, hb'.1 x]; exact hI a ha b hb x
    | inr x => rw [ha'.2 x, hb'.2 x]; exact hM rfl a ha b hb x
  | disjointClasses cs => exact pairwise_disjoint_duInterp I m σ hsafe hI (hM rfl)
  | disjointUnion head cs =>
    refine ⟨fun x => ?_, pairwise_disjoint_duInterp I m σ hsafe hI.2 (hM rfl).2⟩
    cases x with
    | inl x =>
      exact (hI.1 x).trans (exists_congr fun c => and_congr_right fun hc =>
        ((classHolds_duInterp I m σ (List.all_eq_true.mp hsafe c hc)).1 x).symm)
    | inr x =>
      exact ((hM rfl).1 x).trans (exists_congr fun c => and_congr_right fun hc =>
        ((classHolds_duInterp I m σ (List.all_eq_true.mp hsafe c hc)).2 x).symm)
  | subObjectProperty r s =>
    simp only [duSafeAxiomCore, Bool.and_eq_true] at hsafe
    intro x y hxy
    cases x with
    | inl x =>
      obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inl I m σ hsafe.1 x y).mp hxy
      exact (objectHolds_du_inl I m σ hsafe.2 x (.inl y')).mpr ⟨y', rfl, hI x y' hxy'⟩
    | inr x =>
      obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inr I m σ hsafe.1 x y).mp hxy
      exact (objectHolds_du_inr I m σ hsafe.2 x (.inr y')).mpr ⟨y', rfl, hM rfl x y' hxy'⟩
  | subObjectPropertyChain rs s =>
    simp only [duSafeAxiomCore, Bool.and_eq_true] at hsafe
    intro x y hxy
    rcases rolePath_duInterp I m σ hsafe.1 hxy with ⟨x', y', rfl, rfl, hp⟩ | ⟨x', y', rfl, rfl, hp⟩
    · exact (objectHolds_du_inl I m σ hsafe.2 x' (.inl y')).mpr ⟨y', rfl, hI x' y' hp⟩
    · exact (objectHolds_du_inr I m σ hsafe.2 x' (.inr y')).mpr ⟨y', rfl, hM rfl x' y' hp⟩
  | equivalentObjectProperties rs =>
    intro r hr s hs x y
    have hr' := List.all_eq_true.mp hsafe r hr
    have hs' := List.all_eq_true.mp hsafe s hs
    cases x with
    | inl x =>
      rw [objectHolds_du_inl I m σ hr', objectHolds_du_inl I m σ hs']
      exact exists_congr fun y' => and_congr Iff.rfl (hI r hr s hs x y')
    | inr x =>
      rw [objectHolds_du_inr I m σ hr', objectHolds_du_inr I m σ hs']
      exact exists_congr fun y' => and_congr Iff.rfl (hM rfl r hr s hs x y')
  | disjointObjectProperties rs =>
    have hm' := hM rfl
    clear hM
    show rs.Pairwise _
    induction rs with
    | nil => exact .nil
    | cons r rest ih =>
      simp only [duSafeAxiomCore, List.all_cons, Bool.and_eq_true] at hsafe
      simp only [axiomHolds] at hI hm'
      rw [List.pairwise_cons] at hI hm' ⊢
      refine ⟨fun s hs x y ⟨h1, h2⟩ => ?_, ih hsafe.2 hI.2 hm'.2⟩
      have hs' := List.all_eq_true.mp hsafe.2 s hs
      cases x with
      | inl x =>
        obtain ⟨y', rfl, h1'⟩ := (objectHolds_du_inl I m σ hsafe.1 x y).mp h1
        obtain ⟨y'', heq, h2'⟩ := (objectHolds_du_inl I m σ hs' x (.inl y')).mp h2
        cases Sum.inl.inj heq
        exact hI.1 s hs x y' ⟨h1', h2'⟩
      | inr x =>
        obtain ⟨y', rfl, h1'⟩ := (objectHolds_du_inr I m σ hsafe.1 x y).mp h1
        obtain ⟨y'', heq, h2'⟩ := (objectHolds_du_inr I m σ hs' x (.inr y')).mp h2
        cases Sum.inr.inj heq
        exact hm'.1 s hs x y' ⟨h1', h2'⟩
  | inverseObjectProperties r s =>
    simp only [duSafeAxiomCore, Bool.and_eq_true] at hsafe
    intro x y
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        refine (objectHolds_du_inl I m σ hsafe.1 x (.inl y)).trans (Iff.trans ?_ (objectHolds_du_inl I m σ hsafe.2 y (.inl x)).symm)
        constructor
        · rintro ⟨_, heq, h⟩; cases Sum.inl.inj heq; exact ⟨x, rfl, (hI x y).mp h⟩
        · rintro ⟨_, heq, h⟩; cases Sum.inl.inj heq; exact ⟨y, rfl, (hI x y).mpr h⟩
      | inr y =>
        refine (objectHolds_du_inl I m σ hsafe.1 x (.inr y)).trans (Iff.trans ?_ (objectHolds_du_inr I m σ hsafe.2 y (.inl x)).symm)
        exact ⟨(fun ⟨_, heq, _⟩ => by cases heq), (fun ⟨_, heq, _⟩ => by cases heq)⟩
    | inr x =>
      cases y with
      | inl y =>
        refine (objectHolds_du_inr I m σ hsafe.1 x (.inl y)).trans (Iff.trans ?_ (objectHolds_du_inl I m σ hsafe.2 y (.inr x)).symm)
        exact ⟨(fun ⟨_, heq, _⟩ => by cases heq), (fun ⟨_, heq, _⟩ => by cases heq)⟩
      | inr y =>
        refine (objectHolds_du_inr I m σ hsafe.1 x (.inr y)).trans (Iff.trans ?_ (objectHolds_du_inr I m σ hsafe.2 y (.inr x)).symm)
        constructor
        · rintro ⟨_, heq, h⟩; cases Sum.inr.inj heq; exact ⟨x, rfl, (hM rfl x y).mp h⟩
        · rintro ⟨_, heq, h⟩; cases Sum.inr.inj heq; exact ⟨y, rfl, (hM rfl x y).mpr h⟩
  | objectPropertyDomain r c =>
    simp only [duSafeAxiomCore, Bool.and_eq_true] at hsafe
    have hc := classHolds_duInterp I m σ hsafe.2
    intro x y hxy
    cases x with
    | inl x =>
      obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inl I m σ hsafe.1 x y).mp hxy
      exact (hc.1 x).mpr (hI x y' hxy')
    | inr x =>
      obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inr I m σ hsafe.1 x y).mp hxy
      exact (hc.2 x).mpr (hM rfl x y' hxy')
  | objectPropertyRange r c =>
    simp only [duSafeAxiomCore, Bool.and_eq_true] at hsafe
    have hc := classHolds_duInterp I m σ hsafe.2
    intro x y hxy
    cases x with
    | inl x =>
      obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inl I m σ hsafe.1 x y).mp hxy
      exact (hc.1 y').mpr (hI x y' hxy')
    | inr x =>
      obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inr I m σ hsafe.1 x y).mp hxy
      exact (hc.2 y').mpr (hM rfl x y' hxy')
  | functionalObjectProperty r =>
    intro x y z hxy hxz
    cases x with
    | inl x =>
      obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inl I m σ hsafe x y).mp hxy
      obtain ⟨z', rfl, hxz'⟩ := (objectHolds_du_inl I m σ hsafe x z).mp hxz
      exact congrArg Sum.inl (hI x y' z' hxy' hxz')
    | inr x =>
      obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inr I m σ hsafe x y).mp hxy
      obtain ⟨z', rfl, hxz'⟩ := (objectHolds_du_inr I m σ hsafe x z).mp hxz
      exact congrArg Sum.inr (hM rfl x y' z' hxy' hxz')
  | inverseFunctionalObjectProperty r =>
    intro x y z hyx hzx
    cases x with
    | inl x =>
      have hconv : (match r.converse with | .named n | .inverse n => n != topObjectProperty) = true := by
        cases r <;> exact hsafe
      obtain ⟨y', rfl, hyx'⟩ := (objectHolds_du_inl I m σ hconv x y).mp ((objectHolds_converse ..).mpr hyx)
      obtain ⟨z', rfl, hzx'⟩ := (objectHolds_du_inl I m σ hconv x z).mp ((objectHolds_converse ..).mpr hzx)
      exact congrArg Sum.inl (hI x y' z' ((objectHolds_converse ..).mp hyx') ((objectHolds_converse ..).mp hzx'))
    | inr x =>
      have hconv : (match r.converse with | .named n | .inverse n => n != topObjectProperty) = true := by
        cases r <;> exact hsafe
      obtain ⟨y', rfl, hyx'⟩ := (objectHolds_du_inr I m σ hconv x y).mp ((objectHolds_converse ..).mpr hyx)
      obtain ⟨z', rfl, hzx'⟩ := (objectHolds_du_inr I m σ hconv x z).mp ((objectHolds_converse ..).mpr hzx)
      exact congrArg Sum.inr (hM rfl x y' z' ((objectHolds_converse ..).mp hyx') ((objectHolds_converse ..).mp hzx'))
  | reflexiveObjectProperty r =>
    intro x
    cases x with
    | inl x => exact (objectHolds_du_inl I m σ hsafe x (.inl x)).mpr ⟨x, rfl, hI x⟩
    | inr x => exact (objectHolds_du_inr I m σ hsafe x (.inr x)).mpr ⟨x, rfl, hM rfl x⟩
  | irreflexiveObjectProperty r =>
    intro x hxx
    cases x with
    | inl x =>
      obtain ⟨_, heq, h'⟩ := (objectHolds_du_inl I m σ hsafe x (.inl x)).mp hxx
      cases Sum.inl.inj heq; exact hI x h'
    | inr x =>
      obtain ⟨_, heq, h'⟩ := (objectHolds_du_inr I m σ hsafe x (.inr x)).mp hxx
      cases Sum.inr.inj heq; exact hM rfl x h'
  | symmetricObjectProperty r =>
    intro x y hxy
    cases x with
    | inl x =>
      obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inl I m σ hsafe x y).mp hxy
      exact (objectHolds_du_inl I m σ hsafe y' (.inl x)).mpr ⟨x, rfl, hI x y' hxy'⟩
    | inr x =>
      obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inr I m σ hsafe x y).mp hxy
      exact (objectHolds_du_inr I m σ hsafe y' (.inr x)).mpr ⟨x, rfl, hM rfl x y' hxy'⟩
  | asymmetricObjectProperty r =>
    intro x y hxy hyx
    cases x with
    | inl x =>
      obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inl I m σ hsafe x y).mp hxy
      obtain ⟨_, heq, hyx'⟩ := (objectHolds_du_inl I m σ hsafe y' (.inl x)).mp hyx
      cases Sum.inl.inj heq; exact hI x y' hxy' hyx'
    | inr x =>
      obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inr I m σ hsafe x y).mp hxy
      obtain ⟨_, heq, hyx'⟩ := (objectHolds_du_inr I m σ hsafe y' (.inr x)).mp hyx
      cases Sum.inr.inj heq; exact hM rfl x y' hxy' hyx'
  | transitiveObjectProperty r =>
    intro x y z hxy hyz
    cases x with
    | inl x =>
      obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inl I m σ hsafe x y).mp hxy
      obtain ⟨z', rfl, hyz'⟩ := (objectHolds_du_inl I m σ hsafe y' z).mp hyz
      exact (objectHolds_du_inl I m σ hsafe x (.inl z')).mpr ⟨z', rfl, hI x y' z' hxy' hyz'⟩
    | inr x =>
      obtain ⟨y', rfl, hxy'⟩ := (objectHolds_du_inr I m σ hsafe x y).mp hxy
      obtain ⟨z', rfl, hyz'⟩ := (objectHolds_du_inr I m σ hsafe y' z).mp hyz
      exact (objectHolds_du_inr I m σ hsafe x (.inr z')).mpr ⟨z', rfl, hM rfl x y' z' hxy' hyz'⟩
  | subDataProperty r s =>
    simp only [duSafeAxiomCore, Bool.and_eq_true] at hsafe
    intro x d hxd
    cases x with
    | inl x => exact hI x d hxd
    | inr x =>
      obtain ⟨v, rfl, hxv⟩ := (dataProp_du_inr I m σ hsafe.1 x d).mp hxd
      exact (dataProp_du_inr I m σ hsafe.2 x _).mpr ⟨v, rfl, hM rfl x (some v) hxv⟩
  | equivalentDataProperties rs =>
    intro r hr s hs x d
    have hr' := List.all_eq_true.mp hsafe r hr
    have hs' := List.all_eq_true.mp hsafe s hs
    cases x with
    | inl x => exact hI r hr s hs x d
    | inr x =>
      exact (dataProp_du_inr I m σ hr' x d).trans
        ((exists_congr fun v => and_congr Iff.rfl (hM rfl r hr s hs x (some v))).trans
          (dataProp_du_inr I m σ hs' x d).symm)
  | disjointDataProperties rs =>
    have hm' := hM rfl
    clear hM
    show rs.Pairwise _
    induction rs with
    | nil => exact .nil
    | cons r rest ih =>
      simp only [duSafeAxiomCore, List.all_cons, Bool.and_eq_true] at hsafe
      simp only [axiomHolds] at hI hm'
      rw [List.pairwise_cons] at hI hm' ⊢
      refine ⟨fun s hs x d ⟨h1, h2⟩ => ?_, ih hsafe.2 hI.2 hm'.2⟩
      have hs' := List.all_eq_true.mp hsafe.2 s hs
      cases x with
      | inl x => exact hI.1 s hs x d ⟨h1, h2⟩
      | inr x =>
        obtain ⟨v, rfl, h1'⟩ := (dataProp_du_inr I m σ hsafe.1 x d).mp h1
        obtain ⟨w, heq, h2'⟩ := (dataProp_du_inr I m σ hs' x _).mp h2
        rw [I.embedValue_injective heq] at h2'
        exact hm'.1 s hs x (some v) ⟨h1', h2'⟩
  | dataPropertyDomain dp c =>
    simp only [duSafeAxiomCore, Bool.and_eq_true] at hsafe
    have hc := classHolds_duInterp I m σ hsafe.2
    intro x d hxd
    cases x with
    | inl x => exact (hc.1 x).mpr (hI x d hxd)
    | inr x =>
      obtain ⟨v, rfl, hxv⟩ := (dataProp_du_inr I m σ hsafe.1 x d).mp hxd
      exact (hc.2 x).mpr (hM rfl x (some v) hxv)
  | dataPropertyRange dp d =>
    simp only [duSafeAxiomCore, Bool.and_eq_true] at hsafe
    intro x y hxy
    cases x with
    | inl x => exact (dataHolds_du_eq I m σ y d).mpr (hI x y hxy)
    | inr x =>
      obtain ⟨v, rfl, hxv⟩ := (dataProp_du_inr I m σ hsafe.1 x y).mp hxy
      exact (dataHolds_du_embed I m σ hsafe.2 v).mpr (hM rfl x (some v) hxv)
  | functionalDataProperty dp =>
    intro x y z hxy hxz
    cases x with
    | inl x => exact hI x y z hxy hxz
    | inr x =>
      obtain ⟨v, rfl, hxv⟩ := (dataProp_du_inr I m σ hsafe x y).mp hxy
      obtain ⟨w, rfl, hxw⟩ := (dataProp_du_inr I m σ hsafe x z).mp hxz
      have heq := hM rfl x (some v) (some w) hxv hxw
      exact congrArg I.embedValue (Option.some.inj heq)
  | datatypeDefinition _ _ | hasKey _ _ _ => simp [duSafeAxiomCore] at hsafe

/-- If `checkedModel? o = some m`, then `m` (with expanded datatype definitions) satisfies `o`. -/
theorem checkedModel?_satisfies {o : Ontology} {m : SROIQDModel} (h : checkedModel? o = some m) :
    ∃ (defs : DatatypeDefs) (hlit : defs.lookup literalDatatype = none)
      (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none),
      satisfies (withExpandedDefs m.toInterpretation defs hlit hbi) o := by
  unfold checkedModel? at h
  cases hn : normalizeWithDefs o with
  | none => simp [hn] at h
  | some dp =>
    obtain ⟨defs, p⟩ := dp
    simp only [hn] at h
    cases hp : SROIQD.propose p (SROIQD.Limits.forProblem p) with
    | none => simp [hp] at h
    | some ev =>
      cases ev with
      | model m' =>
        simp only [hp] at h
        split at h
        · rename_i hchk
          cases h
          have hcm := (Bool.and_eq_true_iff.mp hchk).2
          exact ⟨defs, normalizeWithDefs_satisfies_bwd hn m.toInterpretation (checkModel_models hcm)⟩
        · cases h
      | refutation _ => simp [hp] at h

/-- A checked module model gives a model of `o` (the module model itself, or its disjoint union with
    a model of `o`) that agrees with it on every edge between its worlds. -/
theorem moduleModel?_model {o : Ontology} {idx : LocalityIndex}
    {tctx? : Option TBoxFastCtx} {seed : Sig} {ext : Ontology} {m : SROIQDModel} {sig : Sig}
    (hsat : Satisfiable datatypeMap o)
    (ht : TctxCovers o tctx?)
    (hdu : tctx?.isSome = true → disjointUnionSafe o = true)
    (hmod : moduleModel? o idx tctx? seed ext = some (m, sig)) :
    ∃ (J : Interpretation datatypeMap) (e : m.graph.World → J.Object), models J o ∧
      (∀ r, seed.hasObj r = true → sig.hasObj r = true) ∧
      (∀ r, seed.hasData r = true → sig.hasData r = true) ∧
      (∀ r w v, r ≠ topObjectProperty →
        (J.objectProperties r (e w) (e v) ↔ (restrictToSig m.toInterpretation sig).objectProperties r w v)) ∧
      (∀ dp w (v : Value), dp ≠ topDataProperty →
        (J.dataProperties dp (e w) (J.embedValue v) ↔
          (restrictToSig m.toInterpretation sig).dataProperties dp w (some v))) := by
  unfold moduleModel? at hmod
  cases htc : tctx? with
  | none =>
    simp only [htc] at hmod
    obtain ⟨m', hchk, hpair⟩ := Option.map_eq_some_iff.mp hmod
    cases hpair
    obtain ⟨defs, hlit, hbi, hsatExt⟩ := checkedModel?_satisfies hchk
    have hv := extractBotModuleWithIndex_valid idx o seed
    have hsatM : satisfies (withExpandedDefs m.toInterpretation defs hlit hbi)
        (extractBotModuleWithIndex idx o seed).1 := fun a ha => hsatExt a (List.mem_append_right _ ha)
    have hmodO := hv.models_ext (satisfies_models hsatM)
    exact ⟨_, id, hmodO, fun r h => hv.seedSub.2.1 r h, fun r h => hv.seedSub.2.2 r h,
      fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  | some tctx =>
    simp only [htc] at hmod
    obtain ⟨m', hchk, hnom⟩ := Option.bind_eq_some_iff.mp hmod
    split at hnom
    · rename_i hchkNom
      cases hnom
      have hnbOk : duNomBoundsOk o (extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt seed).2 m = true :=
        (Bool.and_eq_true_iff.mp hchkNom).2
      have hsafe : disjointUnionSafe o = true := hdu (by simp [htc])
      obtain ⟨defs, hlit, hbi, hsatExt⟩ := checkedModel?_satisfies hchk
      have hv := extractBotModuleWithIndex_valid tctx.tboxIdx tctx.tboxOnt seed
      have hsatMT : satisfies (withExpandedDefs m.toInterpretation defs hlit hbi)
          (extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt seed).1 :=
        fun a ha => hsatExt a (List.mem_append_right _ ha)
      have hmodT := hv.models_ext (satisfies_models hsatMT)
      obtain ⟨assignT, hsatT⟩ := hmodT
      obtain ⟨I0, assignI, hsatI0⟩ := hsat
      let I := I0.withAnonymous assignI
      let σ := (extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt seed).2
      have hsatT' : ∀ ax ∈ tctx.tboxOnt, !TctxCovers.isABoxAx ax = true →
          axiomHolds (restrictToSig m.toInterpretation σ) ax := by
        intro ax hax hnonA
        have h1 := hsatT ax hax
        -- `withExpandedDefs` agrees with `m.toInterpretation` on every `duSafeAxiomCore` (no custom datatypes).
        have ⟨haxO, haxNoNom⟩ := (ht tctx htc).1 ax hax
        have haxSafe : duSafeAxiomCore ax = true := by
          have hs := List.all_eq_true.mp hsafe ax haxO
          simp only [duSafeAxiom, haxNoNom, Option.isSome_none, Bool.false_or] at hs
          exact hs
        -- Since `defs` has no entries for builtin datatypes (`hbi`) or `literalDatatype` (`hlit`),
        -- `withExpandedDefs` agrees on `duSafeDataRange`.
        have hDataEq : ∀ (dr : DataRange) (y : Option Value), duSafeDataRange dr = true →
            (dataHolds ((restrictToSig (withExpandedDefs m.toInterpretation defs hlit hbi) σ).withAnonymous assignT) y dr ↔
             dataHolds (restrictToSig m.toInterpretation σ) y dr) := by
          intro dr y hdr
          induction dr with
          | datatype dt =>
            simp only [duSafeDataRange, Bool.or_eq_true, beq_iff_eq] at hdr
            rcases hdr with rfl | hbiDt
            · have h1 := ((restrictToSig (withExpandedDefs m.toInterpretation defs hlit hbi) σ).withAnonymous assignT).literalDatatypeExt y
              have h2 := (restrictToSig m.toInterpretation σ).literalDatatypeExt y
              exact ⟨fun _ => h2, fun _ => h1⟩
            · have h1 := ((restrictToSig (withExpandedDefs m.toInterpretation defs hlit hbi) σ).withAnonymous assignT).datatypeAgreement dt hbiDt y
              have h2 := (restrictToSig m.toInterpretation σ).datatypeAgreement dt hbiDt y
              exact h1.trans h2.symm
          | complement a ih => exact not_congr (ih hdr)
          | intersection a b iha ihb =>
            simp only [duSafeDataRange, Bool.and_eq_true] at hdr
            exact and_congr (iha hdr.1) (ihb hdr.2)
          | union a b iha ihb =>
            simp only [duSafeDataRange, Bool.and_eq_true] at hdr
            exact or_congr (iha hdr.1) (ihb hdr.2)
          | oneOf ls => rfl
          | restriction dt fs =>
            simp only [duSafeDataRange, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hdr
            refine and_congr ?_ Iff.rfl
            rcases hdr.1 with rfl | hbiDt
            · have h1 := ((restrictToSig (withExpandedDefs m.toInterpretation defs hlit hbi) σ).withAnonymous assignT).literalDatatypeExt y
              have h2 := (restrictToSig m.toInterpretation σ).literalDatatypeExt y
              exact ⟨fun _ => h2, fun _ => h1⟩
            · have h1 := ((restrictToSig (withExpandedDefs m.toInterpretation defs hlit hbi) σ).withAnonymous assignT).datatypeAgreement dt hbiDt y
              have h2 := (restrictToSig m.toInterpretation σ).datatypeAgreement dt hbiDt y
              exact h1.trans h2.symm
        have hClsEq : ∀ (c : ClassExpr) (x : m.graph.World), duSafeClassExpr c = true →
            (classHolds ((restrictToSig (withExpandedDefs m.toInterpretation defs hlit hbi) σ).withAnonymous assignT) x c ↔
             classHolds (restrictToSig m.toInterpretation σ) x c) := by
          intro c x hc
          induction c generalizing x with
          | named _ | objectSelf _ | dataValue _ _ => exact Iff.rfl
          | complement a ih => exact not_congr (ih x hc)
          | intersection a b iha ihb =>
            simp only [duSafeClassExpr, Bool.and_eq_true] at hc
            exact and_congr (iha x hc.1) (ihb x hc.2)
          | union a b iha ihb =>
            simp only [duSafeClassExpr, Bool.and_eq_true] at hc
            exact or_congr (iha x hc.1) (ihb x hc.2)
          | oneOf _ | objectValue _ _ => simp [duSafeClassExpr] at hc
          | objectSome r a ih =>
            simp only [duSafeClassExpr, Bool.and_eq_true] at hc
            exact exists_congr fun y => and_congr Iff.rfl (ih y hc.2)
          | objectAll r a ih =>
            simp only [duSafeClassExpr, Bool.and_eq_true] at hc
            exact forall_congr' fun y => imp_congr Iff.rfl (ih y hc.2)
          | objectMin n r a ih =>
            simp only [duSafeClassExpr, Bool.and_eq_true] at hc
            exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y hc.2).mp (hp y hy).2⟩⟩,
                   fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y hc.2).mpr (hp y hy).2⟩⟩⟩
          | objectMax n r a ih =>
            simp only [duSafeClassExpr, Bool.and_eq_true] at hc
            exact not_congr
              ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y hc.2).mp (hp y hy).2⟩⟩,
               fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y hc.2).mpr (hp y hy).2⟩⟩⟩
          | objectExact n r a ih =>
            simp only [duSafeClassExpr, Bool.and_eq_true] at hc
            have hAt : ∀ k, AtLeast k (fun y => objectHolds ((restrictToSig (withExpandedDefs m.toInterpretation defs hlit hbi) σ).withAnonymous assignT) r x y ∧
                classHolds ((restrictToSig (withExpandedDefs m.toInterpretation defs hlit hbi) σ).withAnonymous assignT) y a) ↔
              AtLeast k (fun y => objectHolds (restrictToSig m.toInterpretation σ) r x y ∧
                classHolds (restrictToSig m.toInterpretation σ) y a) := fun k =>
              ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y hc.2).mp (hp y hy).2⟩⟩,
               fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y hc.2).mpr (hp y hy).2⟩⟩⟩
            exact and_congr (hAt n) (not_congr (hAt (n + 1)))
          | dataSome dp d =>
            simp only [duSafeClassExpr, Bool.and_eq_true] at hc
            exact exists_congr fun y => and_congr Iff.rfl (hDataEq d y hc.2)
          | dataAll dp d =>
            simp only [duSafeClassExpr, Bool.and_eq_true] at hc
            exact forall_congr' fun y => imp_congr Iff.rfl (hDataEq d y hc.2)
          | dataMin n dp d =>
            simp only [duSafeClassExpr, Bool.and_eq_true] at hc
            exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (hDataEq d y hc.2).mp (hp y hy).2⟩⟩,
                   fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (hDataEq d y hc.2).mpr (hp y hy).2⟩⟩⟩
          | dataMax n dp d =>
            simp only [duSafeClassExpr, Bool.and_eq_true] at hc
            exact not_congr
              ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (hDataEq d y hc.2).mp (hp y hy).2⟩⟩,
               fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (hDataEq d y hc.2).mpr (hp y hy).2⟩⟩⟩
          | dataExact n dp d =>
            simp only [duSafeClassExpr, Bool.and_eq_true] at hc
            have hAt : ∀ k, AtLeast k (fun y => ((restrictToSig (withExpandedDefs m.toInterpretation defs hlit hbi) σ).withAnonymous assignT).dataProperties dp x y ∧
                dataHolds ((restrictToSig (withExpandedDefs m.toInterpretation defs hlit hbi) σ).withAnonymous assignT) y d) ↔
              AtLeast k (fun y => (restrictToSig m.toInterpretation σ).dataProperties dp x y ∧
                dataHolds (restrictToSig m.toInterpretation σ) y d) := fun k =>
              ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (hDataEq d y hc.2).mp (hp y hy).2⟩⟩,
               fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (hDataEq d y hc.2).mpr (hp y hy).2⟩⟩⟩
            exact and_congr (hAt n) (not_congr (hAt (n + 1)))
        cases ax with
        | subClassOf a b =>
          simp only [duSafeAxiomCore, Bool.and_eq_true] at haxSafe
          intro x hx; exact (hClsEq b x haxSafe.2).mp (h1 x ((hClsEq a x haxSafe.1).mpr hx))
        | equivalentClasses cs =>
          intro a ha b hb x
          rw [← hClsEq a x (List.all_eq_true.mp haxSafe a ha), ← hClsEq b x (List.all_eq_true.mp haxSafe b hb)]
          exact h1 a ha b hb x
        | disjointClasses cs =>
          clear hax hnonA haxO haxNoNom
          induction cs with
          | nil => exact .nil
          | cons c rest ih =>
            simp only [duSafeAxiomCore, List.all_cons, Bool.and_eq_true] at haxSafe
            simp only [axiomHolds] at h1 ⊢
            rw [List.pairwise_cons] at h1 ⊢
            exact ⟨fun d hd x ⟨hxa, hxb⟩ => h1.1 d hd x ⟨(hClsEq c x haxSafe.1).mpr hxa,
              (hClsEq d x (List.all_eq_true.mp haxSafe.2 d hd)).mpr hxb⟩, ih h1.2 haxSafe.2⟩
        | disjointUnion head cs =>
          refine ⟨fun x => (h1.1 x).trans (exists_congr fun c => and_congr_right fun hc =>
            hClsEq c x (List.all_eq_true.mp haxSafe c hc)), ?_⟩
          have h1p : cs.Pairwise fun a b => ∀ x, ¬ (classHolds
              ((restrictToSig (withExpandedDefs m.toInterpretation defs hlit hbi) σ).withAnonymous assignT) x a ∧
              classHolds ((restrictToSig (withExpandedDefs m.toInterpretation defs hlit hbi) σ).withAnonymous assignT) x b) := h1.2
          clear h1 hax hnonA haxO haxNoNom
          induction cs with
          | nil => exact .nil
          | cons c rest ih =>
            simp only [duSafeAxiomCore, List.all_cons, Bool.and_eq_true] at haxSafe
            rw [List.pairwise_cons] at h1p ⊢
            exact ⟨fun d hd x ⟨hxa, hxb⟩ => h1p.1 d hd x ⟨(hClsEq c x haxSafe.1).mpr hxa,
              (hClsEq d x (List.all_eq_true.mp haxSafe.2 d hd)).mpr hxb⟩, ih haxSafe.2 h1p.2⟩
        | objectPropertyDomain r c =>
          simp only [duSafeAxiomCore, Bool.and_eq_true] at haxSafe
          intro x y hxy; exact (hClsEq c x haxSafe.2).mp (h1 x y hxy)
        | objectPropertyRange r c =>
          simp only [duSafeAxiomCore, Bool.and_eq_true] at haxSafe
          intro x y hxy; exact (hClsEq c y haxSafe.2).mp (h1 x y hxy)
        | dataPropertyDomain dp c =>
          simp only [duSafeAxiomCore, Bool.and_eq_true] at haxSafe
          intro x y hxy; exact (hClsEq c x haxSafe.2).mp (h1 x y hxy)
        | dataPropertyRange dp d =>
          simp only [duSafeAxiomCore, Bool.and_eq_true] at haxSafe
          intro x y hxy; exact (hDataEq d y haxSafe.2).mp (h1 x y hxy)
        | datatypeDefinition _ _ | hasKey _ _ _ => simp [duSafeAxiomCore] at haxSafe
        | subObjectPropertyChain rs s =>
          have hPath : ∀ (ps : List ObjectProperty) (x y : m.graph.World),
              rolePath (restrictToSig m.toInterpretation σ) ps x y →
              rolePath ((restrictToSig (withExpandedDefs m.toInterpretation defs hlit hbi) σ).withAnonymous assignT) ps x y := by
            intro ps
            induction ps with
            | nil => intro x y h; exact h
            | cons p tail ih =>
              intro x y ⟨z, hxz, hzy⟩
              exact ⟨z, hxz, ih z y hzy⟩
          intro x y hxy
          exact h1 x y (hPath rs x y hxy)
        | classAssertion _ _ | objectAssertion _ _ _ | negativeObjectAssertion _ _ _
        | dataAssertion _ _ _ | negativeDataAssertion _ _ _ | sameIndividuals _ | differentIndividuals _ =>
          simp [TctxCovers.isABoxAx] at hnonA
        | _ => exact h1
      -- Build the disjoint union model `duInterp I m σ` of `o`.
      have hduMod : models (duInterp I m σ) o := by
        refine ⟨fun doc id => .inl (assignI doc id), fun ax hax => ?_⟩
        have hEq : (duInterp I m σ).withAnonymous (fun doc id => .inl (assignI doc id)) = duInterp I m σ := by
          unfold Interpretation.withAnonymous
          simp only [duInterp]
          congr 1
          funext a
          cases a with
          | named _ => rfl
          | anonymous doc id => rfl
        rw [hEq]
        cases hnb : duNomBoundedClass ax with
        | some c =>
          exact axiomHolds_duInterp_nomBound I m σ hnb (hsatI0 ax hax)
            (duNomBoundsOk_empty hnbOk hax hnb)
        | none =>
          have hcore : duSafeAxiomCore ax = true := by
            have hs := List.all_eq_true.mp hsafe ax hax
            simp only [duSafeAxiom, hnb, Option.isSome_none, Bool.false_or] at hs
            exact hs
          exact axiomHolds_duInterp I m σ hcore (hsatI0 ax hax)
            (fun hnonA => hsatT' ax ((ht tctx htc).2 hsafe ax hax hnonA hnb) hnonA)
      refine ⟨duInterp I m σ, Sum.inr, hduMod, fun r h => hv.seedSub.2.1 r h, fun r h => hv.seedSub.2.2 r h,
        fun _ _ _ _ => Iff.rfl, fun dp w v hdp => ?_⟩
      have hinj : ∀ v', I.embedValue v' = I.embedValue v ↔ v' = v :=
        fun v' => ⟨fun h => I.embedValue_injective h, fun h => h ▸ rfl⟩
      simp only [duInterp, restrictToSig, SROIQDModel.toInterpretation, if_neg hdp]
      by_cases hb : dp = bottomDataProperty
      · simp only [if_pos hb]
      · simp only [if_neg hb]
        change (σ.hasData dp = true ∧ ∃ v_1, I.embedValue v_1 = I.embedValue v ∧ m.hasDataEdge dp w v_1 = true) ↔
          if σ.hasData dp = true then ∃ v_1, some v = some v_1 ∧ m.hasDataEdge dp w v_1 = true else False
        by_cases hs : σ.hasData dp = true
        · rw [if_pos hs]
          constructor
          · rintro ⟨_, v', hv', he⟩
            exact ⟨v', by rw [(hinj v').mp hv'], he⟩
          · rintro ⟨v', hv', he⟩
            exact ⟨hs, v', (hinj v').mpr (Option.some.inj hv').symm, he⟩
        · rw [if_neg hs]
          exact ⟨fun h => hs h.1, False.elim⟩
    · cases hnom

/-- Key refutation lemma for `moduleModel?`: if `m` has an `r`-edge `(r, w, v)` (with `r ∈ seed.data`,
    `r ≠ topDataProperty`) and either `s ∉ σ.data` or `¬ m.hasDataEdge s w v` (with `s ≠ topDataProperty`),
    then `o` does NOT entail `SubDataPropertyOf(r, s)`. -/
theorem moduleModel?_not_entails_of_edge {o : Ontology} {idx : LocalityIndex}
    {tctx? : Option TBoxFastCtx} {seed : Sig} {ext : Ontology} {m : SROIQDModel} {sig : Sig}
    {r s : IRI} {w : m.graph.World} {v : Value}
    (hsat : Satisfiable datatypeMap o)
    (ht : TctxCovers o tctx?)
    (hdu : tctx?.isSome = true → disjointUnionSafe o = true)
    (hmod : moduleModel? o idx tctx? seed ext = some (m, sig))
    (hrSeed : seed.hasData r = true)
    (hrTop : r ≠ topDataProperty) (hrBot : r ≠ bottomDataProperty)
    (hsTop : s ≠ topDataProperty)
    (hrEdge : m.hasDataEdge r w v = true)
    (hsNo : sig.hasData s = false ∨ m.hasDataEdge s w v = false) :
    ¬ Entails datatypeMap o [.subDataProperty r s] := by
  obtain ⟨J, e, hJ, _, hσd, _, hdat⟩ := moduleModel?_model hsat ht hdu hmod
  intro hent
  obtain ⟨assign, hq⟩ := hent J hJ
  have hsub := hq _ (List.mem_singleton_self _) (e w) (J.embedValue v)
  have hrx : (J.withAnonymous assign).dataProperties r (e w) (J.embedValue v) :=
    (hdat r w v hrTop).mpr (by simp [restrictToSig, SROIQDModel.toInterpretation, hrTop, hrBot, hσd r hrSeed, hrEdge])
  have hsx := (hdat s w v hsTop).mp (hsub hrx)
  simp only [restrictToSig, SROIQDModel.toInterpretation, hsTop, ↓reduceIte] at hsx
  by_cases hsBot : s = bottomDataProperty
  · simp [hsBot] at hsx
  · by_cases hσs : sig.hasData s = true
    · simp only [hsBot, hσs, ↓reduceIte, Option.some.injEq, exists_eq_left'] at hsx
      rcases hsNo with h1 | h2
      · rw [h1] at hσs; cases hσs
      · rw [h2] at hsx; cases hsx
    · simp [hsBot, hσs] at hsx

/-! ## 3. Completeness of Every Pruning Primitive -/

private theorem mem_dataByPropWorld_iff (m : SROIQDModel) (dp : IRI) (w : m.graph.World) (v : Value) :
    v ∈ (ModelIndex.build m).dataByPropWorld.getD (dp, w) [] ↔ m.hasDataEdge dp w v = true := by
  have hgroup : ∀ (xs : List ((IRI × m.graph.World) × Value)) (acc : Std.HashMap (IRI × m.graph.World) (List Value)),
      v ∈ (xs.foldl (fun mp (k0, v0) => mp.insert k0 (v0 :: mp.getD k0 [])) acc).getD (dp, w) [] ↔
        v ∈ acc.getD (dp, w) [] ∨ ((dp, w), v) ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons p rest ih =>
      rcases p with ⟨k0, v0⟩
      intro acc
      simp only [List.foldl_cons, ih, Std.HashMap.getD_insert, List.mem_cons]
      by_cases hk : k0 = (dp, w)
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, Prod.mk.injEq, true_and]
        constructor
        · rintro ((rfl | ha) | hr)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ha
          · exact Or.inr (Or.inr hr)
        · rintro (ha | rfl | hr)
          · exact Or.inl (Or.inr ha)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hr
      · have hne : (k0 == (dp, w)) = false := beq_false_of_ne hk
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | heq | h)
          · exact Or.inl h
          · exact absurd (congrArg Prod.fst heq).symm hk
          · exact Or.inr h
  have h0 := hgroup (m.dataEdges.map fun (dp, w, v) => ((dp, w), v)) {}
  have hempty : ({} : Std.HashMap (IRI × m.graph.World) (List Value)).getD (dp, w) [] = [] := by
    simp
  rw [hempty] at h0
  simp only [List.not_mem_nil, false_or, List.mem_map, Prod.mk.injEq] at h0
  rw [show (ModelIndex.build m).dataByPropWorld =
      (m.dataEdges.map fun (dp, w, v) => ((dp, w), v)).foldl
        (fun mp (k0, v0) => mp.insert k0 (v0 :: mp.getD k0 [])) {} from rfl, h0]
  simp only [SROIQDModel.hasDataEdge, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]

/-- `coupledDataPairs` never drops an entailed pair `(r, s)`. -/
theorem coupledDataPairs_complete {o : Ontology} {pairs kept : List (IRI × IRI)} {w : Nat}
    (h : coupledDataPairs o pairs w = some kept)
    {r s : IRI} (hmem : (r, s) ∈ pairs) (hent : Entails datatypeMap o [.subDataProperty r s]) :
    (r, s) ∈ kept := by
  unfold coupledDataPairs at h
  obtain ⟨cls, hcls, hrest⟩ := Option.bind_eq_some_iff.mp h
  split at hrest
  · cases hrest
  · rename_i hconsNeg
    have hcons : cls.consistent = true := Bool.of_not_eq_false (by simpa using hconsNeg)
    simp only [Option.some.injEq] at hrest
    subst hrest
    have hspec := Classifiers.classifyCoupled_sound_complete hcls
    obtain ⟨_, hUnsat, _⟩ := hspec.2 hcons
    obtain ⟨j, hjLt, hjEq⟩ := List.getElem_of_mem hmem
    have hzipMem : ((r, s), j) ∈ pairs.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem hjLt, hjEq]
    let pre := "urn:sabrina:subdata:"
    have hNameMem : s!"{pre}P{j}" ∈ pairs.zipIdx.map (fun (_, j) => s!"{pre}P{j}") :=
      List.mem_map.mpr ⟨((r, s), j), hzipMem, rfl⟩
    have hEntUnsat : Entails datatypeMap
        ((pairs.zipIdx.flatMap fun ((r, s), j) =>
          let dF := s!"{pre}p{j}"
          [.equivalentClasses [.named s!"{pre}P{j}", .dataSome dF (.datatype literalDatatype)],
           .subDataProperty dF r, .disjointDataProperties [dF, s]]) ++ o)
        [.subClassOf (.named s!"{pre}P{j}") (.named nothing)] := by
      intro I ⟨assign, hsatI⟩
      refine ⟨assign, fun ax hax => ?_⟩
      rw [List.mem_singleton.mp hax]
      intro x hx
      let J := I.withAnonymous assign
      have hExt : ∀ a ∈ ([Axiom.equivalentClasses [.named s!"{pre}P{j}",
            .dataSome s!"{pre}p{j}" (.datatype literalDatatype)],
          .subDataProperty s!"{pre}p{j}" r,
          .disjointDataProperties [s!"{pre}p{j}", s]] : List Axiom), axiomHolds J a :=
        fun a ha => hsatI a (List.mem_append_left _ (List.mem_flatMap.mpr ⟨((r, s), j), hzipMem, ha⟩))
      have hEqAx := hExt _ List.mem_cons_self
      have hSubAx := hExt _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hDisjAx := hExt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨y, hyDF, _⟩ := (hEqAx (.named s!"{pre}P{j}") (by simp)
        (.dataSome s!"{pre}p{j}" (.datatype literalDatatype)) (by simp) x).mp hx
      have hyR : J.dataProperties r x y := hSubAx x y hyDF
      have hJModO : models I o := ⟨assign, fun a ha => hsatI a (List.mem_append_right _ ha)⟩
      obtain ⟨assign', hRS⟩ := hent I hJModO
      have hyS : J.dataProperties s x y := hRS _ (List.mem_singleton_self _) x y hyR
      have hDisj : ¬ (J.dataProperties s!"{pre}p{j}" x y ∧ J.dataProperties s x y) :=
        (List.pairwise_cons.mp hDisjAx).1 s (by simp) x y
      exact absurd ⟨hyDF, hyS⟩ hDisj
    have hInU : s!"{pre}P{j}" ∈ cls.unsatisfiable :=
      (hUnsat _).mpr ⟨hNameMem, hEntUnsat⟩
    refine List.mem_filterMap.mpr ⟨((r, s), j), hzipMem, ?_⟩
    have hC : (cls.unsatisfiable.foldl (fun (acc : Std.HashSet IRI) c => acc.insert c) {}).contains
        s!"{pre}P{j}" = true := by
      have aux : ∀ (xs : List IRI) (acc : Std.HashSet IRI),
          (acc.contains s!"{pre}P{j}" = true ∨ s!"{pre}P{j}" ∈ xs) →
          (xs.foldl (fun s u => s.insert u) acc).contains s!"{pre}P{j}" = true := by
        intro xs
        induction xs with
        | nil => intro acc h; rcases h with h | h; exact h; cases h
        | cons u us ih =>
          intro acc h; apply ih
          rcases h with h | h
          · exact .inl (by rw [Std.HashSet.contains_insert, h]; simp)
          · rcases List.mem_cons.mp h with rfl | ht
            · exact .inl (by rw [Std.HashSet.contains_insert]; simp)
            · exact .inr ht
      exact aux cls.unsatisfiable {} (.inr hInU)
    dsimp only [pre] at hC
    dsimp only
    rw [hC]
    rfl

/-- `coupledDataCleared` only clears `r` when no `s ∈ ss` is entailed as a super-property of `r`. -/
theorem coupledDataCleared_complete {o : Ontology} {rows : List (IRI × List IRI)} {cleared : List IRI} {w : Nat}
    (h : coupledDataCleared o rows w = some cleared)
    {r : IRI} (hr : r ∈ cleared) :
    ∃ ss, (r, ss) ∈ rows ∧ ∀ s ∈ ss, ¬ Entails datatypeMap o [.subDataProperty r s] := by
  unfold coupledDataCleared at h
  obtain ⟨cls, hcls, hrest⟩ := Option.bind_eq_some_iff.mp h
  split at hrest
  · cases hrest
  · rename_i hconsNeg
    have hcons : cls.consistent = true := Bool.of_not_eq_false (by simpa using hconsNeg)
    simp only [Option.some.injEq] at hrest
    subst hrest
    obtain ⟨⟨⟨r', ss⟩, i⟩, hzipMem, hfm⟩ := List.mem_filterMap.mp hr
    split at hfm
    · cases hfm
    · rename_i hNotU
      simp only [Option.some.injEq] at hfm
      subst hfm
      have hspec := Classifiers.classifyCoupled_sound_complete hcls
      obtain ⟨_, hUnsat, _⟩ := hspec.2 hcons
      have hRowMem : (r', ss) ∈ rows := by
        have := List.mem_zipIdx_iff_getElem?.mp hzipMem
        exact List.mem_of_getElem? this
      let pre := "urn:sabrina:subdata:"
      refine ⟨ss, hRowMem, fun s hs hent => ?_⟩
      have hNameMem : s!"{pre}G{i}" ∈ rows.zipIdx.map (fun (_, i) => s!"{pre}G{i}") :=
        List.mem_map.mpr ⟨((r', ss), i), hzipMem, rfl⟩
      have hEntUnsat : Entails datatypeMap
          ((rows.zipIdx.flatMap fun ((r, ss), i) =>
            let dF := s!"{pre}g{i}"
            .equivalentClasses [.named s!"{pre}G{i}", .dataSome dF (.datatype literalDatatype)] ::
            .subDataProperty dF r :: ss.map fun s => .disjointDataProperties [dF, s]) ++ o)
          [.subClassOf (.named s!"{pre}G{i}") (.named nothing)] := by
        intro I ⟨assign, hsatI⟩
        refine ⟨assign, fun ax hax => ?_⟩
        rw [List.mem_singleton.mp hax]
        intro x hx
        let J := I.withAnonymous assign
        have hExt : ∀ a ∈ (Axiom.equivalentClasses [.named s!"{pre}G{i}",
              .dataSome s!"{pre}g{i}" (.datatype literalDatatype)] ::
            .subDataProperty s!"{pre}g{i}" r' ::
            ss.map fun s => .disjointDataProperties [s!"{pre}g{i}", s]), axiomHolds J a :=
          fun a ha => hsatI a (List.mem_append_left _ (List.mem_flatMap.mpr ⟨((r', ss), i), hzipMem, ha⟩))
        have hEqAx := hExt _ List.mem_cons_self
        have hSubAx := hExt _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hDisjAx := hExt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hs)))
        obtain ⟨y, hyDF, _⟩ := (hEqAx (.named s!"{pre}G{i}") (by simp)
          (.dataSome s!"{pre}g{i}" (.datatype literalDatatype)) (by simp) x).mp hx
        have hyR : J.dataProperties r' x y := hSubAx x y hyDF
        have hJModO : models I o := ⟨assign, fun a ha => hsatI a (List.mem_append_right _ ha)⟩
        obtain ⟨assign', hRS⟩ := hent I hJModO
        have hyS : J.dataProperties s x y := hRS _ (List.mem_singleton_self _) x y hyR
        have hDisj : ¬ (J.dataProperties s!"{pre}g{i}" x y ∧ J.dataProperties s x y) :=
          (List.pairwise_cons.mp hDisjAx).1 s (by simp) x y
        exact absurd ⟨hyDF, hyS⟩ hDisj
      have hInU : s!"{pre}G{i}" ∈ cls.unsatisfiable :=
        (hUnsat _).mpr ⟨hNameMem, hEntUnsat⟩
      have hC : (cls.unsatisfiable.foldl (fun (acc : Std.HashSet IRI) c => acc.insert c) {}).contains
          s!"{pre}G{i}" = true := by
        have aux : ∀ (xs : List IRI) (acc : Std.HashSet IRI),
            (acc.contains s!"{pre}G{i}" = true ∨ s!"{pre}G{i}" ∈ xs) →
            (xs.foldl (fun s u => s.insert u) acc).contains s!"{pre}G{i}" = true := by
          intro xs
          induction xs with
          | nil => intro acc h; rcases h with h | h; exact h; cases h
          | cons u us ih =>
            intro acc h; apply ih
            rcases h with h | h
            · exact .inl (by rw [Std.HashSet.contains_insert, h]; simp)
            · rcases List.mem_cons.mp h with rfl | ht
              · exact .inl (by rw [Std.HashSet.contains_insert]; simp)
              · exact .inr ht
        exact aux cls.unsatisfiable {} (.inr hInU)
      exact hNotU hC

/-- `groupDataWitness` only omits `s` from `r`'s super-property set when `o ⊭ r ⊑ s`. -/
theorem groupDataWitness_complete {o : Ontology} {idx : LocalityIndex}
    {tctx? : Option TBoxFastCtx} {props rs : List IRI} {rows : List (IRI × Std.HashSet IRI)}
    (hsat : Satisfiable datatypeMap o) (ht : TctxCovers o tctx?)
    (hdu : tctx?.isSome = true → disjointUnionSafe o = true)
    (hprops : ∀ p ∈ props, p ≠ topDataProperty ∧ p ≠ bottomDataProperty)
    (hrs : ∀ r ∈ rs, r ∈ props)
    (h : groupDataWitness o idx tctx? props rs = some rows) :
    ∀ r S, (r, S) ∈ rows → ∀ s ∈ props, S.contains s = false →
      ¬ Entails datatypeMap o [.subDataProperty r s] := by
  unfold groupDataWitness at h
  obtain ⟨⟨m, sig⟩, hmod, hmapM⟩ := Option.bind_eq_some_iff.mp h
  intro r S hmem s hs hnot
  obtain ⟨⟨r', i⟩, hzipMem, hitem⟩ := (mapM_some_spec _ _ hmapM).1 (r, S) hmem
  dsimp only at hitem
  split at hitem
  · cases hitem
  · rename_i hneEmpty
    simp only [Option.some.injEq, Prod.mk.injEq] at hitem
    obtain ⟨rfl, rfl⟩ := hitem
    have hrInRs : r' ∈ rs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hzipMem)
    have hrOrd := hprops r' (hrs r' hrInRs)
    have hsOrd := hprops s hs
    cases hrv : (ModelIndex.build m).dataByPropWorld.getD (r', m.nomVal s!"urn:sabrina:subdata:w{i}") [] with
    | nil => rw [hrv] at hneEmpty; exact absurd rfl hneEmpty
    | cons v0 vrest =>
      have hv0Edge : m.hasDataEdge r' (m.nomVal s!"urn:sabrina:subdata:w{i}") v0 = true :=
        (mem_dataByPropWorld_iff m r' _ v0).mp (by rw [hrv]; exact List.mem_cons_self)
      have hSeedR : ({ data := rs } : Sig).hasData r' = true := by
        simp [Sig.hasData, hrInRs]
      -- From `S.contains s = false`, either `s ∉ sig.data` or some `v ∈ rvals` is not in `svals`.
      have hFail : (sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains s = false ∨
          ∃ v ∈ (v0 :: vrest), ((ModelIndex.build m).dataByPropWorld.getD (s, m.nomVal s!"urn:sabrina:subdata:w{i}") []).contains v = false := by
        have hfold : ∀ (ps : List IRI) (acc : Std.HashSet IRI),
            s ∈ ps →
            (sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains s = true →
            ((v0 :: vrest).all ((ModelIndex.build m).dataByPropWorld.getD (s, m.nomVal s!"urn:sabrina:subdata:w{i}") []).contains) = true →
            (ps.foldl (fun (acc : Std.HashSet IRI) s0 =>
              if (sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains s0 &&
                 ((ModelIndex.build m).dataByPropWorld.getD (r', m.nomVal s!"urn:sabrina:subdata:w{i}") []).all
                   (((ModelIndex.build m).dataByPropWorld.getD (s0, m.nomVal s!"urn:sabrina:subdata:w{i}") []).contains ·)
              then acc.insert s0 else acc) acc).contains s = true := by
          intro ps
          induction ps with
          | nil => intro _ hm; cases hm
          | cons p ps' ih =>
            intro acc hm hin hall
            rcases List.mem_cons.mp hm with rfl | htail
            · have hacc1 : (if (sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains s &&
                  ((ModelIndex.build m).dataByPropWorld.getD (r', m.nomVal s!"urn:sabrina:subdata:w{i}") []).all
                    (((ModelIndex.build m).dataByPropWorld.getD (s, m.nomVal s!"urn:sabrina:subdata:w{i}") []).contains ·)
                then acc.insert s else acc).contains s = true := by
                rw [hrv, hin, hall]; simp [Std.HashSet.contains_insert]
              have hmono : ∀ (qs : List IRI) (a : Std.HashSet IRI), a.contains s = true →
                  (qs.foldl (fun (acc : Std.HashSet IRI) s0 =>
                    if (sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains s0 &&
                       ((ModelIndex.build m).dataByPropWorld.getD (r', m.nomVal s!"urn:sabrina:subdata:w{i}") []).all
                         (((ModelIndex.build m).dataByPropWorld.getD (s0, m.nomVal s!"urn:sabrina:subdata:w{i}") []).contains ·)
                    then acc.insert s0 else acc) a).contains s = true := by
                intro qs
                induction qs with
                | nil => intro a ha; exact ha
                | cons q qs' ihq =>
                  intro a ha; apply ihq
                  cases hcond : ((sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains q &&
                      ((ModelIndex.build m).dataByPropWorld.getD (r', m.nomVal s!"urn:sabrina:subdata:w{i}") []).all
                        (((ModelIndex.build m).dataByPropWorld.getD (q, m.nomVal s!"urn:sabrina:subdata:w{i}") []).contains ·)) with
                  | true => simp only [hcond, ↓reduceIte, Std.HashSet.contains_insert, ha, Bool.or_true]
                  | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte, ha]
              exact hmono ps' _ hacc1
            · exact ih _ htail hin hall
        cases hIn : (sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains s with
        | false => exact .inl rfl
        | true =>
          cases hAll : (v0 :: vrest).all ((ModelIndex.build m).dataByPropWorld.getD (s, m.nomVal s!"urn:sabrina:subdata:w{i}") []).contains with
          | true =>
            have hT := hfold props {} hs hIn hAll
            rw [hT] at hnot; cases hnot
          | false =>
            right
            have hne : ¬ (∀ v ∈ v0 :: vrest, ((ModelIndex.build m).dataByPropWorld.getD (s, m.nomVal s!"urn:sabrina:subdata:w{i}") []).contains v = true) := by
              intro ha; rw [List.all_eq_true.mpr ha] at hAll; cases hAll
            exact Classical.byContradiction fun hnex => hne fun v hv =>
              Bool.of_not_eq_false fun hf => hnex ⟨v, hv, hf⟩
      rcases hFail with hOutSig | ⟨v, hvMem, hvNotS⟩
      · have hSigFalse : sig.hasData s = false := by
          unfold Sig.hasData
          cases hcs : sig.data.contains s with
          | false => rfl
          | true =>
            exfalso
            have hsm : s ∈ sig.data := List.contains_iff_mem.mp hcs
            have hIn : (sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains s = true := by
              have aux : ∀ (xs : List IRI) (acc : Std.HashSet IRI),
                  (acc.contains s = true ∨ s ∈ xs) →
                  (xs.foldl (fun a u => a.insert u) acc).contains s = true := by
                intro xs; induction xs with
                | nil => intro acc h; rcases h with h | h; exact h; cases h
                | cons u us ih =>
                  intro acc h; apply ih
                  rcases h with h | h
                  · exact .inl (by simp [h])
                  · rcases List.mem_cons.mp h with rfl | ht; exact .inl (by simp); exact .inr ht
              exact aux sig.data {} (.inr hsm)
            rw [hIn] at hOutSig; cases hOutSig
        exact moduleModel?_not_entails_of_edge hsat ht hdu hmod hSeedR hrOrd.1 hrOrd.2 hsOrd.1 hv0Edge (.inl hSigFalse)
      · have hvEdgeR : m.hasDataEdge r' (m.nomVal s!"urn:sabrina:subdata:w{i}") v = true :=
          (mem_dataByPropWorld_iff m r' _ v).mp (by rw [hrv]; exact hvMem)
        have hvNoS : m.hasDataEdge s (m.nomVal s!"urn:sabrina:subdata:w{i}") v = false := by
          cases hsE : m.hasDataEdge s (m.nomVal s!"urn:sabrina:subdata:w{i}") v with
          | false => rfl
          | true =>
            have hmemS := (mem_dataByPropWorld_iff m s _ v).mpr hsE
            rw [List.contains_iff_mem.mpr hmemS] at hvNotS; cases hvNotS
        exact moduleModel?_not_entails_of_edge hsat ht hdu hmod hSeedR hrOrd.1 hrOrd.2 hsOrd.1 hvEdgeR (.inr hvNoS)

/-- `groupDataRefuted` returning `true` refutes `SubDataPropertyOf(r, s)` for every `(r, ss) ∈ rows`, `s ∈ ss`. -/
theorem groupDataRefuted_complete {o : Ontology} {idx : LocalityIndex}
    {tctx? : Option TBoxFastCtx} {rows : List (IRI × List IRI)}
    (hsat : Satisfiable datatypeMap o) (ht : TctxCovers o tctx?)
    (hdu : tctx?.isSome = true → disjointUnionSafe o = true)
    (h : groupDataRefuted o idx tctx? rows = true) :
    ∀ r ss, (r, ss) ∈ rows → r ≠ topDataProperty → r ≠ bottomDataProperty →
      ∀ s ∈ ss, s ≠ topDataProperty → s ≠ bottomDataProperty → ¬ Entails datatypeMap o [.subDataProperty r s] := by
  unfold groupDataRefuted at h
  obtain ⟨⟨m, sig⟩, hmod⟩ := Option.isSome_iff_exists.mp h
  intro r ss hrow hrTop hrBot s hs hsTop hsBot
  obtain ⟨i, hiLt, hiEq⟩ := List.getElem_of_mem hrow
  have hzipMem : ((r, ss), i) ∈ rows.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_eq_getElem hiLt, hiEq]
  -- Extract `checkedModel?` from `moduleModel?` to inspect `ext` holding in `m`.
  have hExtSat : ∃ defs hlit hbi, satisfies (withExpandedDefs m.toInterpretation defs hlit hbi)
      (rows.zipIdx.flatMap fun ((r, ss), i) =>
        let dF := s!"urn:sabrina:subdata:f{i}"
        .subDataProperty dF r ::
        .classAssertion (.dataSome dF (.datatype literalDatatype)) (.named s!"urn:sabrina:subdata:u{i}") ::
        ss.map fun s => .disjointDataProperties [dF, s]) := by
    unfold moduleModel? at hmod
    cases htc : tctx? with
    | none =>
      simp only [htc] at hmod
      obtain ⟨m', hchk, hpair⟩ := Option.map_eq_some_iff.mp hmod
      cases hpair
      obtain ⟨defs, hlit, hbi, hs⟩ := checkedModel?_satisfies hchk
      exact ⟨defs, hlit, hbi, fun a ha => hs a (List.mem_append_left _ ha)⟩
    | some tctx =>
      simp only [htc] at hmod
      obtain ⟨m', hchk, hnom⟩ := Option.bind_eq_some_iff.mp hmod
      split at hnom
      · cases hnom
        obtain ⟨defs, hlit, hbi, hs⟩ := checkedModel?_satisfies hchk
        exact ⟨defs, hlit, hbi, fun a ha => hs a (List.mem_append_left _ ha)⟩
      · cases hnom
  obtain ⟨defs, hlit, hbi, hsatExt⟩ := hExtSat
  let J := withExpandedDefs m.toInterpretation defs hlit hbi
  have hExtRow : ∀ a ∈ (Axiom.subDataProperty s!"urn:sabrina:subdata:f{i}" r ::
      .classAssertion (.dataSome s!"urn:sabrina:subdata:f{i}" (.datatype literalDatatype)) (.named s!"urn:sabrina:subdata:u{i}") ::
      ss.map fun s => .disjointDataProperties [s!"urn:sabrina:subdata:f{i}", s]), axiomHolds J a :=
    fun a ha => hsatExt a (List.mem_flatMap.mpr ⟨((r, ss), i), hzipMem, ha⟩)
  have hSubAx := hExtRow _ List.mem_cons_self
  have hClsAx := hExtRow _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hDisjAx := hExtRow _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hs)))
  obtain ⟨y, hyDF, _⟩ := hClsAx
  have hyR : J.dataProperties r (J.individuals (.named s!"urn:sabrina:subdata:u{i}")) y := hSubAx _ y hyDF
  have hyNoS : ¬ J.dataProperties s (J.individuals (.named s!"urn:sabrina:subdata:u{i}")) y :=
    fun hys => (List.pairwise_cons.mp hDisjAx).1 s (by simp) _ y ⟨hyDF, hys⟩
  have hrEdge : ∃ v, y = some v ∧ m.hasDataEdge r (m.nomVal s!"urn:sabrina:subdata:u{i}") v = true := by
    simpa [J, withExpandedDefs, SROIQDModel.toInterpretation, SROIQDModel.indVal, hrTop, hrBot] using hyR
  obtain ⟨v, rfl, hrv⟩ := hrEdge
  have hsNoEdge : m.hasDataEdge s (m.nomVal s!"urn:sabrina:subdata:u{i}") v = false := by
    cases hse : m.hasDataEdge s (m.nomVal s!"urn:sabrina:subdata:u{i}") v with
    | false => rfl
    | true =>
      exfalso
      apply hyNoS
      simpa [J, withExpandedDefs, SROIQDModel.toInterpretation, SROIQDModel.indVal, hsTop, hsBot] using
        (⟨v, rfl, hse⟩ : ∃ w, some v = some w ∧ m.hasDataEdge s (m.nomVal s!"urn:sabrina:subdata:u{i}") w = true)
  have hSeedR : ({ data := rows.flatMap fun (r, ss) => r :: ss } : Sig).hasData r = true := by
    simp only [Sig.hasData, List.contains_iff_mem, List.mem_flatMap]
    exact ⟨(r, ss), hrow, List.mem_cons_self⟩
  exact moduleModel?_not_entails_of_edge hsat ht hdu hmod hSeedR hrTop hrBot hsTop hrv (.inr hsNoEdge)

/-- `dataWitnessSupers` only omits `s ∈ props` from `r`'s super-property set when `o ⊭ r ⊑ s`. -/
theorem dataWitnessSupers_complete {o : Ontology} {idx : LocalityIndex}
    {tctx? : Option TBoxFastCtx} {props roles : List IRI} {w : Nat}
    (hsat : Satisfiable datatypeMap o) (ht : TctxCovers o tctx?)
    (hdu : tctx?.isSome = true → disjointUnionSafe o = true)
    (hprops : ∀ p ∈ props, p ≠ topDataProperty ∧ p ≠ bottomDataProperty)
    (hroles : ∀ r ∈ roles, r ∈ props) :
    ∀ r S, (dataWitnessSupers o idx tctx? props w roles)[r]? = some S →
      ∀ s ∈ props, S.contains s = false → ¬ Entails datatypeMap o [.subDataProperty r s] := by
  -- Helper: any single `(r, S)` produced by `witness r` satisfies the refutation property.
  have hwit : ∀ r ∈ roles, ∀ x,
      (let freshA := "urn:sabrina:subdata_a"
       let seed := axiomSig (.subDataProperty r r)
       let tryMod (mod : Ontology) (sig : Sig)
           (nomChecks? : Option (List (SROIQD.Concept × SROIQD.Concept))) : Option (IRI × Std.HashSet IRI) := do
         let cnt := Axiom.classAssertion (.dataSome r (.datatype literalDatatype)) (.named freshA) :: mod
         let (_, pCnt) ← normalizeWithDefs cnt
         match SROIQD.propose pCnt (SROIQD.Limits.forProblem pCnt) with
         | some (.model comp) =>
           let ok := pCnt.checkSimple && checkModel pCnt comp &&
             match nomChecks? with
             | some checks => checkNomRightOnComponent checks comp && duNomBoundsOk o sig comp
             | none => true
           if !ok then none else
           let midx := ModelIndex.build comp
           let w := comp.nomVal freshA
           let rvals := midx.dataByPropWorld.getD (r, w) []
           if rvals.isEmpty then none else
           let inSig : Std.HashSet IRI := sig.data.foldl (fun acc x => acc.insert x) {}
           let supers := props.foldl (fun (acc : Std.HashSet IRI) s =>
             let svals := midx.dataByPropWorld.getD (s, w) []
             if inSig.contains s && rvals.all (svals.contains ·) then acc.insert s else acc) {}
           return (r, supers)
         | _ => none
       match tctx?.bind (fun tctx =>
         let (modT, sigT) := extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt seed
         tryMod modT sigT (some tctx.nomChecks)) with
       | some row => some row
       | none =>
         let (mod, sig) := extractBotModuleWithIndex idx o seed
         tryMod mod sig none) = some x →
      x.1 = r ∧ (∀ s ∈ props, x.2.contains s = false → ¬ Entails datatypeMap o [.subDataProperty r s]) := by
    intro r hr ⟨rOut, S⟩ hrow
    -- Both `viaTBox` and fallback `none` branches reduce directly to `moduleModel?_not_entails_of_edge`!
    have htry : ∀ (tc : Option TBoxFastCtx),
        (tc.isSome = true → disjointUnionSafe o = true) →
        TctxCovers o tc →
        (let (mod, sig) := match tc with
           | some tctx => extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt (axiomSig (.subDataProperty r r))
           | none => extractBotModuleWithIndex idx o (axiomSig (.subDataProperty r r))
         let cnt := Axiom.classAssertion (.dataSome r (.datatype literalDatatype)) (.named "urn:sabrina:subdata_a") :: mod
         (normalizeWithDefs cnt).bind fun (_, pCnt) =>
           match SROIQD.propose pCnt (SROIQD.Limits.forProblem pCnt) with
           | some (.model comp) =>
             let ok := pCnt.checkSimple && checkModel pCnt comp &&
               match tc with
               | some tctx => checkNomRightOnComponent tctx.nomChecks comp && duNomBoundsOk o sig comp
               | none => true
             if !ok then none else
             let midx := ModelIndex.build comp
             let w0 := comp.nomVal "urn:sabrina:subdata_a"
             let rvals := midx.dataByPropWorld.getD (r, w0) []
             if rvals.isEmpty then none else
             let inSig : Std.HashSet IRI := sig.data.foldl (fun acc x => acc.insert x) {}
             let supers := props.foldl (fun (acc : Std.HashSet IRI) s0 =>
               let svals := midx.dataByPropWorld.getD (s0, w0) []
               if inSig.contains s0 && rvals.all (svals.contains ·) then acc.insert s0 else acc) {}
             some (r, supers)
           | _ => none) = some (rOut, S) →
        rOut = r ∧ (∀ s ∈ props, S.contains s = false → ¬ Entails datatypeMap o [.subDataProperty r s]) := by
      intro tc hduTc htTc hT
      dsimp only at hT
      obtain ⟨⟨defs, pCnt⟩, hnorm, hprop⟩ := Option.bind_eq_some_iff.mp hT
      cases hpr : SROIQD.propose pCnt (SROIQD.Limits.forProblem pCnt) with
      | none => simp [hpr] at hprop
      | some ev =>
        cases ev with
        | refutation _ => simp [hpr] at hprop
        | model comp =>
          simp only [hpr] at hprop
          have hokEq : (pCnt.checkSimple && checkModel pCnt comp &&
              Option.casesOn tc true (fun tctx => checkNomRightOnComponent tctx.nomChecks comp &&
                duNomBoundsOk o (extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt (axiomSig (.subDataProperty r r))).2 comp)) = true := by
            cases hokVal : (pCnt.checkSimple && checkModel pCnt comp &&
                Option.casesOn tc true (fun tctx => checkNomRightOnComponent tctx.nomChecks comp &&
                  duNomBoundsOk o (extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt (axiomSig (.subDataProperty r r))).2 comp)) with
            | true => rfl
            | false =>
              cases tc <;> simp [hokVal] at hprop
          have hprop' :
              (if ((ModelIndex.build comp).dataByPropWorld.getD (r, comp.nomVal "urn:sabrina:subdata_a") []).isEmpty = true
               then none
               else some (r, props.foldl (fun (acc : Std.HashSet IRI) s0 =>
                 if ((match tc with
                     | some tctx => extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt (axiomSig (.subDataProperty r r))
                     | none => extractBotModuleWithIndex idx o (axiomSig (.subDataProperty r r))).2.data.foldl
                       (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains s0 &&
                    ((ModelIndex.build comp).dataByPropWorld.getD (r, comp.nomVal "urn:sabrina:subdata_a") []).all
                      (((ModelIndex.build comp).dataByPropWorld.getD (s0, comp.nomVal "urn:sabrina:subdata_a") []).contains ·)
                 then acc.insert s0 else acc) {})) = some (rOut, S) := by
            cases tc <;> simp only [hokEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hprop <;> exact hprop
          clear hprop
          simp only [Bool.and_eq_true] at hokEq
          obtain ⟨⟨hsimp, hcm⟩, hnom⟩ := hokEq
          exact (by
            cases hrv : (ModelIndex.build comp).dataByPropWorld.getD (r, comp.nomVal "urn:sabrina:subdata_a") [] with
            | nil => simp [hrv] at hprop'
            | cons v0 vrest =>
              simp only [hrv, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hprop'
              obtain ⟨hrEq, rfl⟩ := hprop'
              refine ⟨hrEq.symm, fun s hs hnot => ?_⟩
              have hModEq : moduleModel? o idx tc (axiomSig (.subDataProperty r r))
                  [Axiom.classAssertion (.dataSome r (.datatype literalDatatype)) (.named "urn:sabrina:subdata_a")] =
                  some (comp, (match tc with
                    | some tctx => extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt (axiomSig (.subDataProperty r r))
                    | none => extractBotModuleWithIndex idx o (axiomSig (.subDataProperty r r))).2) := by
                unfold moduleModel? checkedModel?
                cases tc with
                | none => simp [hnorm, hpr, hsimp, hcm]
                | some tctx => simp only [Bool.and_eq_true] at hnom; simp [hnorm, hpr, hsimp, hcm, hnom]
              have hrOrd := hprops r (hroles r hr)
              have hsOrd := hprops s hs
              have hSeedR : (axiomSig (.subDataProperty r r)).hasData r = true := by
                simp [axiomSig, Sig.hasData, Sig.addData, Sig.empty, hrOrd.1, hrOrd.2, addUnique]
              let sig := (match tc with
                | some tctx => extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt (axiomSig (.subDataProperty r r))
                | none => extractBotModuleWithIndex idx o (axiomSig (.subDataProperty r r))).2
              have hv0Edge : comp.hasDataEdge r (comp.nomVal "urn:sabrina:subdata_a") v0 = true :=
                (mem_dataByPropWorld_iff comp r _ v0).mp (by rw [hrv]; exact List.mem_cons_self)
              have hFail : (sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains s = false ∨
                  ∃ v ∈ (v0 :: vrest), ((ModelIndex.build comp).dataByPropWorld.getD (s, comp.nomVal "urn:sabrina:subdata_a") []).contains v = false := by
                have hfold : ∀ (ps : List IRI) (acc : Std.HashSet IRI),
                    s ∈ ps →
                    (sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains s = true →
                    ((v0 :: vrest).all ((ModelIndex.build comp).dataByPropWorld.getD (s, comp.nomVal "urn:sabrina:subdata_a") []).contains) = true →
                    (ps.foldl (fun (acc : Std.HashSet IRI) s0 =>
                      if (sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains s0 &&
                         ((v0 :: vrest).all
                           (((ModelIndex.build comp).dataByPropWorld.getD (s0, comp.nomVal "urn:sabrina:subdata_a") []).contains ·))
                      then acc.insert s0 else acc) acc).contains s = true := by
                  intro ps
                  induction ps with
                  | nil => intro _ hm; cases hm
                  | cons p ps' ih =>
                    intro acc hm hin hall
                    rcases List.mem_cons.mp hm with rfl | htail
                    · have hacc1 : (if (sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains s &&
                          ((v0 :: vrest).all
                            (((ModelIndex.build comp).dataByPropWorld.getD (s, comp.nomVal "urn:sabrina:subdata_a") []).contains ·))
                        then acc.insert s else acc).contains s = true := by
                        rw [hin, hall]; simp [Std.HashSet.contains_insert]
                      have hmono : ∀ (qs : List IRI) (a : Std.HashSet IRI), a.contains s = true →
                          (qs.foldl (fun (acc : Std.HashSet IRI) s0 =>
                            if (sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains s0 &&
                               ((v0 :: vrest).all
                                 (((ModelIndex.build comp).dataByPropWorld.getD (s0, comp.nomVal "urn:sabrina:subdata_a") []).contains ·))
                            then acc.insert s0 else acc) a).contains s = true := by
                        intro qs; induction qs with
                        | nil => intro a ha; exact ha
                        | cons q qs' ihq =>
                          intro a ha; apply ihq
                          cases hcond : ((sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains q &&
                              ((v0 :: vrest).all
                                (((ModelIndex.build comp).dataByPropWorld.getD (q, comp.nomVal "urn:sabrina:subdata_a") []).contains ·))) with
                          | true => simp only [hcond, ↓reduceIte, Std.HashSet.contains_insert, ha, Bool.or_true]
                          | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte, ha]
                      exact hmono ps' _ hacc1
                    · exact ih _ htail hin hall
                cases hIn : (sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains s with
                | false => exact .inl rfl
                | true =>
                  cases hAll : (v0 :: vrest).all ((ModelIndex.build comp).dataByPropWorld.getD (s, comp.nomVal "urn:sabrina:subdata_a") []).contains with
                  | true =>
                    have hT := hfold props {} hs hIn hAll
                    rw [hT] at hnot; cases hnot
                  | false =>
                    right
                    have hne : ¬ (∀ v ∈ v0 :: vrest, ((ModelIndex.build comp).dataByPropWorld.getD (s, comp.nomVal "urn:sabrina:subdata_a") []).contains v = true) := by
                      intro ha; rw [List.all_eq_true.mpr ha] at hAll; cases hAll
                    exact Classical.byContradiction fun hnex => hne fun v hv =>
                      Bool.of_not_eq_false fun hf => hnex ⟨v, hv, hf⟩
              rcases hFail with hOutSig | ⟨v, hvMem, hvNotS⟩
              · have hSigFalse : sig.hasData s = false := by
                  unfold Sig.hasData
                  cases hcs : sig.data.contains s with
                  | false => rfl
                  | true =>
                    exfalso
                    have hsm : s ∈ sig.data := List.contains_iff_mem.mp hcs
                    have hIn : (sig.data.foldl (fun (acc : Std.HashSet IRI) x => acc.insert x) {}).contains s = true := by
                      have aux : ∀ (xs : List IRI) (acc : Std.HashSet IRI),
                          (acc.contains s = true ∨ s ∈ xs) →
                          (xs.foldl (fun a u => a.insert u) acc).contains s = true := by
                        intro xs; induction xs with
                        | nil => intro acc h; rcases h with h | h; exact h; cases h
                        | cons u us ih =>
                          intro acc h; apply ih
                          rcases h with h | h
                          · exact .inl (by rw [Std.HashSet.contains_insert, h]; simp)
                          · rcases List.mem_cons.mp h with rfl | ht
                            · exact .inl (by rw [Std.HashSet.contains_insert]; simp)
                            · exact .inr ht
                      exact aux sig.data {} (.inr hsm)
                    rw [hIn] at hOutSig; cases hOutSig
                exact moduleModel?_not_entails_of_edge hsat htTc hduTc hModEq hSeedR hrOrd.1 hrOrd.2 hsOrd.1 hv0Edge (.inl hSigFalse)
              · have hvEdgeR : comp.hasDataEdge r (comp.nomVal "urn:sabrina:subdata_a") v = true :=
                  (mem_dataByPropWorld_iff comp r _ v).mp (by rw [hrv]; exact hvMem)
                have hvNoS : comp.hasDataEdge s (comp.nomVal "urn:sabrina:subdata_a") v = false := by
                  cases hsE : comp.hasDataEdge s (comp.nomVal "urn:sabrina:subdata_a") v with
                  | false => rfl
                  | true =>
                    have hmemS := (mem_dataByPropWorld_iff comp s _ v).mpr hsE
                    rw [List.contains_iff_mem.mpr hmemS] at hvNotS; cases hvNotS
                exact moduleModel?_not_entails_of_edge hsat htTc hduTc hModEq hSeedR hrOrd.1 hrOrd.2 hsOrd.1 hvEdgeR (.inr hvNoS))
    dsimp only at hrow
    split at hrow
    · cases htc : tctx? with
      | none => simp [htc] at *
      | some tctx =>
        rename_i row hbind
        simp only [htc, Option.bind_some] at hbind
        cases hrow
        exact htry (some tctx) (by rw [← htc]; exact hdu) (by rw [← htc]; exact ht) hbind
    · exact htry none (fun h => by cases h) (tctxCovers_none o) hrow
  -- Lift from per-role `witness` to the `HashMap` returned by `dataWitnessSupers`.
  intro r S hget s hs hnot
  unfold dataWitnessSupers at hget
  dsimp only at hget
  rw [Classifiers.mapIndependent_eq] at hget
  have aux : ∀ (L : List (IRI × Std.HashSet IRI)) (acc : Std.HashMap IRI (Std.HashSet IRI)),
      (L.foldl (fun acc (r0, S0) => acc.insert r0 S0) acc)[r]? = some S →
      acc[r]? = some S ∨ (r, S) ∈ L := by
    intro L
    induction L with
    | nil => intro acc h; exact .inl h
    | cons p rest ih =>
      intro acc h
      rcases ih _ h with h1 | h2
      · simp only [Std.HashMap.getElem?_insert] at h1
        split at h1
        · rename_i heq; cases beq_iff_eq.mp heq; cases h1; exact .inr List.mem_cons_self
        · exact .inl h1
      · exact .inr (List.mem_cons_of_mem _ h2)
  have hmemRows := (aux _ {} hget).resolve_left (by simp)
  obtain ⟨opt, hopt, hsome⟩ := List.mem_filterMap.mp hmemRows
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hopt
  obtain ⟨hrEq, hok⟩ := hwit r' hr' (r, S) hsome
  dsimp only at hrEq hok
  subst hrEq
  exact hok s hs hnot

/-- `subDataRefuted` returning `true` refutes `SubDataPropertyOf(r, s)`. -/
theorem subDataRefuted_complete {o : Ontology} {idx : LocalityIndex}
    {tctx? : Option TBoxFastCtx} {r s : IRI}
    (hsat : Satisfiable datatypeMap o) (ht : TctxCovers o tctx?)
    (hdu : tctx?.isSome = true → disjointUnionSafe o = true)
    (hrTop : r ≠ topDataProperty) (hrBot : r ≠ bottomDataProperty)
    (hsTop : s ≠ topDataProperty) (hsBot : s ≠ bottomDataProperty)
    (h : subDataRefuted o idx tctx? r s = true) :
    ¬ Entails datatypeMap o [.subDataProperty r s] := by
  have htry : ∀ (tc : Option TBoxFastCtx),
      (tc.isSome = true → disjointUnionSafe o = true) →
      TctxCovers o tc →
      (let mod := match tc with
         | some tctx => (extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt (axiomSig (.subDataProperty r s))).1
         | none => (extractBotModuleWithIndex idx o (axiomSig (.subDataProperty r s))).1
       match SROIQD.Termination.ExtendedQuery.negateQueryBranches mod (.subDataProperty r s) with
       | some [branch] =>
         match normalizeWithDefs (branch ++ mod) with
         | some (_, p) =>
           match SROIQD.propose p (SROIQD.Limits.forProblem p) with
           | some (.model comp) =>
             p.checkSimple && checkModel p comp &&
               match tc with
               | some tctx => checkNomRightOnComponent tctx.nomChecks comp &&
                   duNomBoundsOk o (extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt (axiomSig (.subDataProperty r s))).2 comp
               | none => true
           | _ => false
         | none => false
       | _ => false) = true →
      ¬ Entails datatypeMap o [.subDataProperty r s] := by
    intro tc hduTc htTc hT
    dsimp only at hT
    generalize hmodDef : (match tc with
      | some tctx => (extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt (axiomSig (.subDataProperty r s))).1
      | none => (extractBotModuleWithIndex idx o (axiomSig (.subDataProperty r s))).1) = mod at hT
    cases hneg : SROIQD.Termination.ExtendedQuery.negateQueryBranches mod (.subDataProperty r s) with
    | none => simp [hneg] at hT
    | some brs =>
      cases brs with
      | nil => simp [hneg] at hT
      | cons branch rest =>
        cases rest with
        | cons _ _ => simp [hneg] at hT
        | nil =>
          simp only [hneg] at hT
          cases hnorm : normalizeWithDefs (branch ++ mod) with
          | none => simp [hnorm] at hT
          | some dp =>
            obtain ⟨defs, p⟩ := dp
            simp only [hnorm] at hT
            cases hpr : SROIQD.propose p (SROIQD.Limits.forProblem p) with
            | none => simp [hpr] at hT
            | some ev =>
              cases ev with
              | refutation _ => simp [hpr] at hT
              | model comp =>
                simp only [hpr, Bool.and_eq_true] at hT
                obtain ⟨⟨hsimp, hcm⟩, hnom⟩ := hT
                have hModEq : moduleModel? o idx tc (axiomSig (.subDataProperty r s)) branch =
                    some (comp, (match tc with
                      | some tctx => extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt (axiomSig (.subDataProperty r s))
                      | none => extractBotModuleWithIndex idx o (axiomSig (.subDataProperty r s))).2) := by
                  unfold moduleModel? checkedModel?
                  cases tc with
                  | none =>
                    dsimp only at hmodDef
                    rw [← hmodDef] at hnorm
                    simp [hnorm, hpr, hsimp, hcm]
                  | some tctx =>
                    dsimp only at hmodDef
                    rw [← hmodDef] at hnorm
                    simp only [Bool.and_eq_true] at hnom
                    simp [hnorm, hpr, hsimp, hcm, hnom]
                have ⟨hlit, hbi, hsatBr⟩ := normalizeWithDefs_satisfies_bwd hnorm comp.toInterpretation (checkModel_models hcm)
                let J := withExpandedDefs comp.toInterpretation defs hlit hbi
                have hnotSub : ¬ axiomHolds J (.subDataProperty r s) := by
                  intro hhold
                  simp only [SROIQD.Termination.ExtendedQuery.negateQueryBranches,
                    beq_false_of_ne hsTop, Bool.false_eq_true, ↓reduceIte,
                    Option.some.injEq, List.cons.injEq, and_true] at hneg
                  subst hneg
                  unfold SROIQD.Termination.ExtendedQuery.subDataBranch
                    SROIQD.Termination.ExtendedQuery.subDataBranchWith at hsatBr
                  have hSubAx := hsatBr _ (List.mem_append_left _ List.mem_cons_self)
                  have hDisjAx := hsatBr _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  have hClsAx := hsatBr _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                  obtain ⟨y, hyDF, _⟩ := hClsAx
                  have hyR := hSubAx _ y hyDF
                  have hyS := hhold _ y hyR
                  exact (List.pairwise_cons.mp hDisjAx).1 s (by simp) _ y ⟨hyDF, hyS⟩
                -- Extract `(w, v)` from `¬ axiomHolds J (.subDataProperty r s)`!
                have ⟨w, y, hyR, hyNoS⟩ : ∃ w y, J.dataProperties r w y ∧ ¬ J.dataProperties s w y := by
                  exact Classical.byContradiction fun hnex => hnotSub fun w y hwy =>
                    Classical.byContradiction fun hns => hnex ⟨w, y, hwy, hns⟩
                have ⟨v, hv, hrv⟩ : ∃ v, y = some v ∧ comp.hasDataEdge r w v = true := by
                  simpa [J, withExpandedDefs, SROIQDModel.toInterpretation, hrTop, hrBot] using hyR
                subst hv
                have hsv : comp.hasDataEdge s w v = false := by
                  cases hse : comp.hasDataEdge s w v with
                  | false => rfl
                  | true =>
                    exfalso; apply hyNoS
                    simpa [J, withExpandedDefs, SROIQDModel.toInterpretation, hsTop, hsBot] using
                      (⟨v, rfl, hse⟩ : ∃ u, some v = some u ∧ comp.hasDataEdge s w u = true)
                have hSeedR : (axiomSig (.subDataProperty r s)).hasData r = true := by
                  simp [axiomSig, Sig.hasData, Sig.addData, Sig.empty, hrTop, hrBot, hsTop, hsBot, addUnique]
                  by_cases hsr : s = r <;> simp [hsr]
                exact moduleModel?_not_entails_of_edge hsat htTc hduTc hModEq hSeedR hrTop hrBot hsTop hrv (.inr hsv)
  unfold subDataRefuted at h
  cases htc : tctx? with
  | none =>
    simp only [htc] at h
    exact htry none (fun h => by cases h) (tctxCovers_none o) h
  | some tctx =>
    simp only [htc, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact htry (some tctx) (by rw [← htc]; exact hdu) (by rw [← htc]; exact ht) h1
    · exact htry none (fun h => by cases h) (tctxCovers_none o) h2

/-- Any item emitted by `splitRetry` came from a successful call `f sub = some ys` on a sublist `sub ⊆ xs`. -/
theorem splitRetry_fst_mem {α β : Type} {w : Nat} {f : List α → Option (List β)}
    (P : List α → β → Prop)
    (hf : ∀ sub ys, f sub = some ys → ∀ y ∈ ys, P sub y)
    (hmono : ∀ sub1 sub2 y, (∀ a ∈ sub1, a ∈ sub2) → P sub1 y → P sub2 y) :
    ∀ depth xs y, y ∈ (splitRetry w f depth xs).1 → P xs y
  | _, [], y, hy => by simp [splitRetry] at hy
  | 0, x :: xs, y, hy => by
    unfold splitRetry at hy
    cases hfx : f (x :: xs) with
    | none => simp [hfx] at hy
    | some ys => simp only [hfx] at hy; exact hf _ _ hfx y hy
  | depth + 1, x :: xs, y, hy => by
    unfold splitRetry at hy
    cases hfx : f (x :: xs) with
    | some ys => simp only [hfx] at hy; exact hf _ _ hfx y hy
    | none =>
      simp only [hfx] at hy
      split at hy
      · simp at hy
      · rw [Classifiers.mapIndependent_eq] at hy
        obtain ⟨part, hpart, hyP⟩ := List.mem_flatMap.mp hy
        obtain ⟨sub, hsub, rfl⟩ := List.mem_map.mp hpart
        have hPsub := splitRetry_fst_mem P hf hmono depth sub y hyP
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
        rcases hsub with rfl | rfl
        · exact hmono _ _ y (fun a ha => List.mem_of_mem_take ha) hPsub
        · exact hmono _ _ y (fun a ha => List.mem_of_mem_drop ha) hPsub

theorem chunksOf_sub {α : Type} (n : Nat) (xs : List α) :
    ∀ c ∈ chunksOf n xs, ∀ a ∈ c, a ∈ xs := by
  have aux : ∀ fuel (ys : List α) c, c ∈ chunksOf.go n fuel ys → ∀ a ∈ c, a ∈ ys := by
    intro fuel
    induction fuel with
    | zero =>
      intro ys c hc a ha
      cases ys with
      | nil => simp [chunksOf.go] at hc
      | cons _ _ => simp only [chunksOf.go, List.mem_singleton] at hc; subst hc; exact ha
    | succ k ih =>
      intro ys c hc a ha
      cases ys with
      | nil => simp [chunksOf.go] at hc
      | cons y ys' =>
        simp only [chunksOf.go, List.mem_cons] at hc
        rcases hc with rfl | htail
        · exact List.mem_of_mem_take ha
        · exact List.mem_of_mem_drop (ih _ _ htail a ha)
  exact aux xs.length xs

/-! ## 4. Top-Level Completeness of `materializeSubDataProps` -/

/-- **End-to-End Completeness of `materializeSubDataProps`** under `realDatatypeMap`:
    on any satisfiable ontology `o` (with `TctxCovers o tctx?`), every entailed
    `SubDataPropertyOf(r, s)` between distinct named data properties is returned. -/
theorem materializeSubDataProps_complete {o : Ontology} {decls : List EntityDecl} {w : Nat}
    {tctx? : Option TBoxFastCtx} (ht : TctxCovers o tctx?) {L : List Axiom}
    (hsatReal : Satisfiable realDatatypeMap o)
    (h : materializeSubDataProps o decls w tctx? = some L) :
    ∀ r s, r ∈ namedDataProperties o decls → s ∈ namedDataProperties o decls → r ≠ s →
      Entails realDatatypeMap o [.subDataProperty r s] →
      Axiom.subDataProperty r s ∈ L := by
  have hsat : Satisfiable datatypeMap o := (satisfiable_real_iff_all o).mpr hsatReal
  intro r s hr hs hne hentReal
  have hent : Entails datatypeMap o [.subDataProperty r s] :=
    (entails_real_iff_all o [.subDataProperty r s]).mpr hentReal
  unfold materializeSubDataProps at h
  simp only [Observability.timed_eq] at h
  let props := namedDataProperties o decls
  have hpropsOrd : ∀ p ∈ props, p ≠ topDataProperty ∧ p ≠ bottomDataProperty := by
    intro p hp
    have hf := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, bne_iff_ne] at hf
    exact hf
  have hlen : ¬ props.length < 2 := by
    intro hlt
    cases hp : namedDataProperties o decls with
    | nil => rw [hp] at hr; cases hr
    | cons p0 ps =>
      cases ps with
      | nil =>
        rw [hp] at hr hs
        simp only [List.mem_singleton] at hr hs
        exact hne (hr.trans hs.symm)
      | cons _ _ => change (namedDataProperties o decls).length < 2 at hlt; rw [hp] at hlt; simp at hlt; omega
  change (if props.length < 2 then some [] else _) = some L at h
  simp only [hlen, ↓reduceIte] at h
  obtain ⟨empties, hE, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨checked, hC, rfl⟩ := Option.map_eq_some_iff.mp h
  let idx := LocalityIndex.build o
  let effTctx? := if disjointUnionSafe o then tctx? else none
  have hEffDu : effTctx?.isSome = true → disjointUnionSafe o = true := by
    intro his
    by_cases hd : disjointUnionSafe o = true
    · exact hd
    · simp [effTctx?, hd] at his
  have hEffTctx : TctxCovers o effTctx? := by
    by_cases hd : disjointUnionSafe o = true
    · simp only [effTctx?, hd, ↓reduceIte]; exact ht
    · simp only [effTctx?, hd, Bool.false_eq_true, ↓reduceIte]; exact tctxCovers_none o
  let toldSup := toldDataSupers o props
  let nonTold : IRI → List IRI → List IRI := fun r S => S.filter fun s => s != r && !(toldSup.getD r {}).contains s
  let groupWitness (tc : Option TBoxFastCtx) (rs : List IRI) : List (IRI × Std.HashSet IRI) × List IRI :=
    let parts := Classifiers.mapIndependent w (splitRetry 1 (groupDataWitness o idx tc props) 3) (chunksOf 8 rs)
    (parts.flatMap Prod.fst, parts.flatMap Prod.snd)
  let groupRefute (tc : Option TBoxFastCtx) (rows : List (IRI × Std.HashSet IRI)) : List IRI × List (IRI × Std.HashSet IRI) :=
    let parts := Classifiers.mapIndependent w
      (splitRetry 1 (fun (rs : List (IRI × Std.HashSet IRI)) =>
        if groupDataRefuted o idx tc (rs.map fun (r, S) =>
            (r, S.toList.filter fun s => s != r && !(toldSup.getD r {}).contains s))
        then some (rs.map Prod.fst) else none) 3) (chunksOf 8 rows)
    (parts.flatMap Prod.fst, parts.flatMap Prod.snd)
  let gw := groupWitness effTctx? props
  let rows := gw.1
  let unwit0 := gw.2
  -- Every `(r0, S0) ∈ rows` is sound wrt `o ⊭ r0 ⊑ s0`.
  have hRowsOK : ∀ r0 S0, (r0, S0) ∈ rows → ∀ s0 ∈ props, S0.contains s0 = false →
      ¬ Entails datatypeMap o [.subDataProperty r0 s0] := by
    intro r0 S0 hmem
    have hmem' : (r0, S0) ∈ (Classifiers.mapIndependent w (splitRetry 1 (groupDataWitness o idx effTctx? props) 3)
        (chunksOf 8 props)).flatMap Prod.fst := hmem
    rw [Classifiers.mapIndependent_eq] at hmem'
    obtain ⟨p, hp, hmemP⟩ := List.mem_flatMap.mp hmem'
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hp
    have hchSub : ∀ a ∈ ch, a ∈ props := chunksOf_sub 8 props ch hch
    exact splitRetry_fst_mem
      (P := fun (sub : List IRI) (row : IRI × Std.HashSet IRI) =>
        (∀ a ∈ sub, a ∈ props) → ∀ s0 ∈ props, row.2.contains s0 = false → ¬ Entails datatypeMap o [.subDataProperty row.1 s0])
      (fun sub ys hfy y hy hsub => groupDataWitness_complete hsat hEffTctx hEffDu hpropsOrd
        hsub hfy y.1 y.2 hy)
      (fun _ _ _ hsub12 hp hsub2 => hp (fun a ha => hsub2 a (hsub12 a ha))) 3 ch (r0, S0) hmemP hchSub
  -- Every `r0 ∈ cleared` has `∀ s0 ∈ S0, s0 ≠ r0 → ¬ toldSup[r0].contains s0 → o ⊭ r0 ⊑ s0` for some `(r0, S0) ∈ rows`.
  let byCoupled := (coupledDataCleared o (rows.map fun (r, S) => (r, nonTold r S.toList)) w).getD []
  let byCoupledSet : Std.HashSet IRI := byCoupled.foldl (fun acc r => acc.insert r) {}
  let cleared := byCoupled ++ (groupRefute effTctx? (rows.filter fun (r, _) => !byCoupledSet.contains r)).1
  let clearedSet : Std.HashSet IRI := cleared.foldl (fun acc r => acc.insert r) {}
  -- Note: `rows` has unique keys? Wait: even if `r0` appeared twice in `rows`, both came from `groupDataWitness`,
  -- and `groupDataCleared` / `groupRefute` clears `(r0, nonTold r0 S0.toList)`.
  -- Actually, `rows` is a subset of `props` (which is `eraseDups`), and `chunksOf` partitions `props`,
  -- so even simpler: for ANY `(r0, S0) ∈ rows`, if `r0 ∈ cleared`, then `∃ S1, (r0, S1) ∈ rows ∧ ...`.
  -- Wait: if `r0` is unique in `rows` (let's check!), `S1 = S0`!
  -- Wait: if we don't want to prove `rows` has unique keys, notice that for `s0 ∈ S0` with `s0 ∉ S1`,
  -- `hRowsOK r0 S1` ALREADY proves `o ⊭ r0 ⊑ s0`!!
  -- WHOA!! WHAT A GENIUS OBSERVATION:
  -- For ANY `s0 ∈ props` with `s0 ≠ r0` and `!(toldSup.getD r0 {}).contains s0`:
  --   - If `s0 ∈ S1`, then `s0 ∈ nonTold r0 S1.toList`, so `cleared` proves `o ⊭ r0 ⊑ s0`!
  --   - If `s0 ∉ S1`, then `hRowsOK r0 S1` ALREADY proves `o ⊭ r0 ⊑ s0`!
  -- So we NEVER need key uniqueness in `rows`!!
  have hClearedOK : ∀ r0 ∈ cleared, ∀ s0 ∈ props, s0 ≠ r0 → (toldSup.getD r0 {}).contains s0 = false →
      ¬ Entails datatypeMap o [.subDataProperty r0 s0] := by
    intro r0 hr0 s0 hs0 hne0 hnotTold
    have hEx : ∃ S1, (r0, S1) ∈ rows ∧ ∀ t ∈ nonTold r0 S1.toList, ¬ Entails datatypeMap o [.subDataProperty r0 t] := by
      rcases List.mem_append.mp hr0 with hC1 | hG1
      · cases hc : coupledDataCleared o (rows.map fun (r, S) => (r, nonTold r S.toList)) w with
        | none => simp [byCoupled, hc] at hC1
        | some cl =>
          simp only [byCoupled, hc, Option.getD_some] at hC1
          obtain ⟨ss, hssMem, hssOK⟩ := coupledDataCleared_complete hc hC1
          obtain ⟨⟨r1, S1⟩, h1Mem, h1Eq⟩ := List.mem_map.mp hssMem
          simp only [Prod.mk.injEq] at h1Eq
          obtain ⟨rfl, rfl⟩ := h1Eq
          exact ⟨S1, h1Mem, hssOK⟩
      · have hG1' : r0 ∈ (Classifiers.mapIndependent w
            (splitRetry 1 (fun (rs : List (IRI × Std.HashSet IRI)) =>
              if groupDataRefuted o idx effTctx? (rs.map fun (r, S) =>
                  (r, S.toList.filter fun s => s != r && !(toldSup.getD r {}).contains s))
              then some (rs.map Prod.fst) else none) 3)
            (chunksOf 8 (rows.filter fun (r, _) => !byCoupledSet.contains r))).flatMap Prod.fst := hG1
        rw [Classifiers.mapIndependent_eq] at hG1'
        obtain ⟨p, hp, hmemP⟩ := List.mem_flatMap.mp hG1'
        obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hp
        have hchSub : ∀ a ∈ ch, a ∈ rows := fun a ha => (List.mem_filter.mp (chunksOf_sub 8 _ ch hch a ha)).1
        exact splitRetry_fst_mem (fun sub x =>
            (∀ a ∈ sub, a ∈ rows) →
            ∃ S1, (x, S1) ∈ rows ∧ ∀ t ∈ nonTold x S1.toList, ¬ Entails datatypeMap o [.subDataProperty x t])
          (fun sub ys hfy y hy hsub => by
            split at hfy
            · rename_i href
              cases hfy
              obtain ⟨⟨r1, S1⟩, h1Mem, rfl⟩ := List.mem_map.mp hy
              have h1Rows : (r1, S1) ∈ rows := hsub _ h1Mem
              have h1Prop : r1 ∈ props := by
                have hm : (r1, S1) ∈ (Classifiers.mapIndependent w (splitRetry 1 (groupDataWitness o idx effTctx? props) 3)
                    (chunksOf 8 props)).flatMap Prod.fst := h1Rows
                rw [Classifiers.mapIndependent_eq] at hm
                obtain ⟨p', hp', hm'⟩ := List.mem_flatMap.mp hm
                obtain ⟨ch', hch', rfl⟩ := List.mem_map.mp hp'
                exact splitRetry_fst_mem (fun sub' row => (∀ a ∈ sub', a ∈ props) → row.1 ∈ props)
                  (fun sub' ys' hfy' y' hy' hsub' => by
                    unfold groupDataWitness at hfy'
                    obtain ⟨_, _, hmapM⟩ := Option.bind_eq_some_iff.mp hfy'
                    obtain ⟨⟨r', i'⟩, hzip, hit⟩ := (mapM_some_spec _ _ hmapM).1 y' hy'
                    dsimp only at hit; split at hit; · cases hit
                    simp only [Option.some.injEq] at hit
                    rw [← hit]
                    exact hsub' r' (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hzip)))
                  (fun _ _ _ h12 hp h2 => hp (fun a ha => h2 a (h12 a ha))) 3 ch' (r1, S1) hm'
                  (chunksOf_sub 8 props ch' hch')
              have hr1Ord := hpropsOrd r1 h1Prop
              refine ⟨S1, h1Rows, fun t ht => ?_⟩
              have htProp : t ∈ props := by
                have htS1 : t ∈ S1.toList := (List.mem_filter.mp ht).1
                have hm : (r1, S1) ∈ (Classifiers.mapIndependent w (splitRetry 1 (groupDataWitness o idx effTctx? props) 3)
                    (chunksOf 8 props)).flatMap Prod.fst := h1Rows
                rw [Classifiers.mapIndependent_eq] at hm
                obtain ⟨p', hp', hm'⟩ := List.mem_flatMap.mp hm
                obtain ⟨ch', hch', rfl⟩ := List.mem_map.mp hp'
                have hfoldSub : ∀ (pred : IRI → Bool) (ps : List IRI) (acc : Std.HashSet IRI),
                    (∀ z, acc.contains z = true → z ∈ props) → (∀ z ∈ ps, z ∈ props) →
                    ∀ z, (ps.foldl (fun (acc : Std.HashSet IRI) s =>
                      if pred s then acc.insert s else acc) acc).contains z = true → z ∈ props := by
                  intro pred ps; induction ps with
                  | nil => intro acc hacc _ z hz; exact hacc z hz
                  | cons q qs ih =>
                    intro acc hacc hps z hz
                    apply ih _ _ (fun u hu => hps u (List.mem_cons_of_mem _ hu)) z hz
                    intro u hu
                    by_cases hq : pred q = true
                    · simp only [hq, ↓reduceIte, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hu
                      rcases hu with rfl | hu'; exact hps q List.mem_cons_self; exact hacc u hu'
                    · simp only [hq] at hu; exact hacc u hu
                exact splitRetry_fst_mem (fun _ row => ∀ x ∈ row.2.toList, x ∈ props)
                  (fun _ ys' hfy' y' hy' => by
                    unfold groupDataWitness at hfy'
                    obtain ⟨_, _, hmapM⟩ := Option.bind_eq_some_iff.mp hfy'
                    obtain ⟨⟨_, _⟩, _, hit⟩ := (mapM_some_spec _ _ hmapM).1 y' hy'
                    dsimp only at hit; split at hit; · cases hit
                    simp only [Option.some.injEq] at hit
                    rw [← hit]
                    intro x hx
                    have hcx := Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp hx)
                    exact hfoldSub _ props {} (fun _ h => by simp at h) (fun _ h => h) x hcx)
                  (fun _ _ _ _ hp => hp) 3 ch' (r1, S1) hm' t htS1
              have htOrd := hpropsOrd t htProp
              exact groupDataRefuted_complete hsat hEffTctx hEffDu href r1
                (S1.toList.filter fun s => s != r1 && !(toldSup.getD r1 {}).contains s)
                (List.mem_map.mpr ⟨(r1, S1), h1Mem, rfl⟩) hr1Ord.1 hr1Ord.2 t ht htOrd.1 htOrd.2
            · cases hfy)
          (fun _ _ _ h12 hp h2 => hp (fun a ha => h2 a (h12 a ha))) 3 ch r0 hmemP hchSub
    obtain ⟨S1, hS1Rows, hS1Cleared⟩ := hEx
    cases hInS1 : S1.contains s0 with
    | false => exact hRowsOK r0 S1 hS1Rows s0 hs0 hInS1
    | true =>
      have hs0Mem : s0 ∈ nonTold r0 S1.toList := by
        refine List.mem_filter.mpr ⟨Std.HashSet.mem_toList.mpr (by simpa using hInS1), ?_⟩
        simp [bne_iff_ne.mpr hne0, hnotTold]
      exact hS1Cleared s0 hs0Mem
  -- Every `r0 ∈ clearedMore` has `∀ s0 ∈ props, s0 ≠ r0 → ¬ toldSup[r0].contains s0 → o ⊭ r0 ⊑ s0`.
  let clearedMore := if unwit0.isEmpty then [] else
    (coupledDataCleared o (unwit0.map fun r => (r, nonTold r props)) w).getD []
  have hClearedMoreOK : ∀ r0 ∈ clearedMore, ∀ s0 ∈ props, s0 ≠ r0 → (toldSup.getD r0 {}).contains s0 = false →
      ¬ Entails datatypeMap o [.subDataProperty r0 s0] := by
    intro r0 hr0 s0 hs0 hne0 hnotTold
    have hne : unwit0.isEmpty = false := by
      cases hu : unwit0.isEmpty with
      | true => simp [clearedMore, hu] at hr0
      | false => rfl
    simp only [clearedMore, hne, Bool.false_eq_true, ↓reduceIte] at hr0
    cases hc : coupledDataCleared o (unwit0.map fun r => (r, nonTold r props)) w with
    | none => simp [hc] at hr0
    | some cl =>
      simp only [hc, Option.getD_some] at hr0
      obtain ⟨ss, hssMem, hssOK⟩ := coupledDataCleared_complete hc hr0
      obtain ⟨r1, _, h1Eq⟩ := List.mem_map.mp hssMem
      simp only [Prod.mk.injEq] at h1Eq
      obtain ⟨rfl, rfl⟩ := h1Eq
      have hs0Mem : s0 ∈ nonTold r1 props := by
        refine List.mem_filter.mpr ⟨hs0, ?_⟩
        simp [bne_iff_ne.mpr hne0, hnotTold]
      exact hssOK s0 hs0Mem
  -- Now prove the combined witness map `wit` never omits an entailed pair `(r, s)` (`r ≠ s`).
  let wit0a : Std.HashMap IRI (Std.HashSet IRI) := rows.foldl (fun acc (r, S) =>
    acc.insert r (if clearedSet.contains r then S.filter fun s => (toldSup.getD r {}).contains s else S)) {}
  let wit0 : Std.HashMap IRI (Std.HashSet IRI) := clearedMore.foldl (fun acc r => acc.insert r (toldSup.getD r {})) wit0a
  let emptySet : Std.HashSet IRI := empties.foldl (fun acc ax => match ax with
    | .subDataProperty r _ => acc.insert r | _ => acc) {}
  let unwit2 := (unwit0.filter fun r => !(clearedMore.foldl (fun (acc : Std.HashSet IRI) r => acc.insert r) {}).contains r).filter
    fun r => !emptySet.contains r
  let witMore : Std.HashMap IRI (Std.HashSet IRI) :=
    if unwit2.isEmpty then {} else dataWitnessSupers o idx effTctx? props w unwit2
  let wit : Std.HashMap IRI (Std.HashSet IRI) := witMore.fold (fun acc r S => acc.insert r S) wit0
  have hWit0aOK : ∀ r0 S0, wit0a[r0]? = some S0 → ∀ s0 ∈ props, s0 ≠ r0 → S0.contains s0 = false →
      ¬ Entails datatypeMap o [.subDataProperty r0 s0] := by
    have aux : ∀ (L : List (IRI × Std.HashSet IRI)) (acc : Std.HashMap IRI (Std.HashSet IRI)),
        (∀ r0 S0, acc[r0]? = some S0 → ∀ s0 ∈ props, s0 ≠ r0 → S0.contains s0 = false → ¬ Entails datatypeMap o [.subDataProperty r0 s0]) →
        (∀ p ∈ L, p ∈ rows) →
        ∀ r0 S0, (L.foldl (fun acc (r, S) => acc.insert r (if clearedSet.contains r then S.filter fun s => (toldSup.getD r {}).contains s else S)) acc)[r0]? = some S0 →
          ∀ s0 ∈ props, s0 ≠ r0 → S0.contains s0 = false → ¬ Entails datatypeMap o [.subDataProperty r0 s0] := by
      intro L
      induction L with
      | nil => intro acc hacc _ r0 S0 hget; exact hacc r0 S0 hget
      | cons p rest ih =>
        intro acc hacc hL
        apply ih _ _ (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        intro r0 S0 hget s0 hs0 hne0 hnot
        simp only [Std.HashMap.getElem?_insert] at hget
        split at hget
        · rename_i heq; cases beq_iff_eq.mp heq; cases hget
          split at hnot
          · rename_i hcl
            have hclMem : p.1 ∈ cleared := by
              have auxC : ∀ (xs : List IRI) (a : Std.HashSet IRI),
                  (xs.foldl (fun s u => s.insert u) a).contains p.1 = true → a.contains p.1 = true ∨ p.1 ∈ xs := by
                intro xs; induction xs with
                | nil => intro a ha; exact .inl ha
                | cons u us ihu =>
                  intro a ha; rcases ihu _ ha with h1 | h2
                  · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h1
                    rcases h1 with rfl | h1'; exact .inr List.mem_cons_self; exact .inl h1'
                  · exact .inr (List.mem_cons_of_mem _ h2)
              rcases auxC cleared {} hcl with h1 | h2; simp at h1; exact h2
            cases hInP : p.2.contains s0 with
            | false => exact hRowsOK p.1 p.2 (hL p List.mem_cons_self) s0 hs0 hInP
            | true =>
              cases hInT : (toldSup.getD p.1 {}).contains s0 with
              | false => exact hClearedOK p.1 hclMem s0 hs0 hne0 hInT
              | true =>
                have hFilt : (p.2.filter fun s => (toldSup.getD p.1 {}).contains s).contains s0 = true := by
                  rw [← Std.HashSet.mem_iff_contains, Std.HashSet.mem_filter]
                  exact ⟨Std.HashSet.mem_iff_contains.mpr hInP, by rw [Std.HashSet.get_eq]; exact hInT⟩
                rw [hFilt] at hnot; cases hnot
          · exact hRowsOK p.1 p.2 (hL p List.mem_cons_self) s0 hs0 hnot
        · exact hacc r0 S0 hget s0 hs0 hne0 hnot
    exact aux rows {} (fun _ _ h => by simp at h) (fun _ h => h)
  have hWit0OK : ∀ r0 S0, wit0[r0]? = some S0 → ∀ s0 ∈ props, s0 ≠ r0 → S0.contains s0 = false →
      ¬ Entails datatypeMap o [.subDataProperty r0 s0] := by
    have aux : ∀ (L : List IRI) (acc : Std.HashMap IRI (Std.HashSet IRI)),
        (∀ r0 S0, acc[r0]? = some S0 → ∀ s0 ∈ props, s0 ≠ r0 → S0.contains s0 = false → ¬ Entails datatypeMap o [.subDataProperty r0 s0]) →
        (∀ r0 ∈ L, r0 ∈ clearedMore) →
        ∀ r0 S0, (L.foldl (fun acc r => acc.insert r (toldSup.getD r {})) acc)[r0]? = some S0 →
          ∀ s0 ∈ props, s0 ≠ r0 → S0.contains s0 = false → ¬ Entails datatypeMap o [.subDataProperty r0 s0] := by
      intro L
      induction L with
      | nil => intro acc hacc _ r0 S0 hget; exact hacc r0 S0 hget
      | cons u us ih =>
        intro acc hacc hL
        apply ih _ _ (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        intro r0 S0 hget s0 hs0 hne0 hnot
        simp only [Std.HashMap.getElem?_insert] at hget
        split at hget
        · rename_i heq; cases beq_iff_eq.mp heq; cases hget
          exact hClearedMoreOK u (hL u List.mem_cons_self) s0 hs0 hne0 hnot
        · exact hacc r0 S0 hget s0 hs0 hne0 hnot
    exact aux clearedMore wit0a hWit0aOK (fun _ h => h)
  have hUnwit0Sub : ∀ u ∈ unwit0, u ∈ props := by
    intro u hu
    have hu' : u ∈ (Classifiers.mapIndependent w (splitRetry 1 (groupDataWitness o idx effTctx? props) 3)
        (chunksOf 8 props)).flatMap Prod.snd := hu
    rw [Classifiers.mapIndependent_eq] at hu'
    obtain ⟨p, hp, hmemP⟩ := List.mem_flatMap.mp hu'
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hp
    have hsr : ∀ depth (xs : List IRI) x, x ∈ (splitRetry 1 (groupDataWitness o idx effTctx? props) depth xs).2 → x ∈ xs := by
      intro depth
      induction depth with
      | zero =>
        intro xs x hx
        cases xs with
        | nil => simp [splitRetry] at hx
        | cons _ _ =>
          unfold splitRetry at hx
          split at hx; · cases hx
          exact hx
      | succ d ih =>
        intro xs x hx
        cases xs with
        | nil => simp [splitRetry] at hx
        | cons _ _ =>
          unfold splitRetry at hx
          split at hx; · cases hx
          split at hx; · exact hx
          dsimp only at hx
          rw [Classifiers.mapIndependent_eq] at hx
          obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hx
          obtain ⟨sub, hsub, rfl⟩ := List.mem_map.mp hq
          have hxs := ih sub x hxq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
          rcases hsub with rfl | rfl
          · exact List.mem_of_mem_take hxs
          · exact List.mem_of_mem_drop hxs
    exact chunksOf_sub 8 props ch hch u (hsr 3 ch u hmemP)
  have hWitMoreOK : ∀ r0 S0, witMore[r0]? = some S0 → ∀ s0 ∈ props, s0 ≠ r0 → S0.contains s0 = false →
      ¬ Entails datatypeMap o [.subDataProperty r0 s0] := by
    intro r0 S0 hget s0 hs0 _ hnot
    by_cases he : unwit2.isEmpty = true
    · simp [witMore, he] at hget
    · simp only [witMore, he, Bool.false_eq_true, ↓reduceIte] at hget
      exact dataWitnessSupers_complete hsat hEffTctx hEffDu hpropsOrd
        (fun u hu => hUnwit0Sub u (List.mem_filter.mp (List.mem_filter.mp hu).1).1) r0 S0 hget s0 hs0 hnot
  have hWitOK : ∀ r0 S0, wit[r0]? = some S0 → ∀ s0 ∈ props, s0 ≠ r0 → S0.contains s0 = false →
      ¬ Entails datatypeMap o [.subDataProperty r0 s0] := by
    -- `witMore.fold (fun acc r S => acc.insert r S) wit0`
    have hfold : ∀ (L : List (IRI × Std.HashSet IRI)) (acc : Std.HashMap IRI (Std.HashSet IRI)),
        (∀ r0 S0, acc[r0]? = some S0 → ∀ s0 ∈ props, s0 ≠ r0 → S0.contains s0 = false → ¬ Entails datatypeMap o [.subDataProperty r0 s0]) →
        (∀ p ∈ L, ∀ s0 ∈ props, s0 ≠ p.1 → p.2.contains s0 = false → ¬ Entails datatypeMap o [.subDataProperty p.1 s0]) →
        ∀ r0 S0, (L.foldl (fun acc p => acc.insert p.1 p.2) acc)[r0]? = some S0 →
          ∀ s0 ∈ props, s0 ≠ r0 → S0.contains s0 = false → ¬ Entails datatypeMap o [.subDataProperty r0 s0] := by
      intro L
      induction L with
      | nil => intro acc hacc _ r0 S0 hget; exact hacc r0 S0 hget
      | cons p rest ih =>
        intro acc hacc hL
        apply ih _ _ (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        intro r0 S0 hget s0 hs0 hne0 hnot
        simp only [Std.HashMap.getElem?_insert] at hget
        split at hget
        · rename_i heq; cases beq_iff_eq.mp heq; cases hget
          exact hL p List.mem_cons_self s0 hs0 hne0 hnot
        · exact hacc r0 S0 hget s0 hs0 hne0 hnot
    intro r0 S0 hget
    rw [show wit = witMore.toList.foldl (fun acc p => acc.insert p.1 p.2) wit0 from by
      simp [wit, Std.HashMap.fold_eq_foldl_toList]] at hget
    exact hfold witMore.toList wit0 hWit0OK
      (fun p hp => hWitMoreOK p.1 p.2 (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp)) r0 S0 hget
  -- Final case split: either `r ∈ emptySet` (emitted in `fromEmpty`) or `r ∉ emptySet` (emitted in `checked`).
  by_cases hEmp : emptySet.contains r = true
  · -- `r ∈ emptySet` implies `Axiom.subDataProperty r bottomDataProperty ∈ empties`.
    have hInEmpties : Axiom.subDataProperty r bottomDataProperty ∈ empties := by
      have aux : ∀ (es : List Axiom) (acc : Std.HashSet IRI),
          (∀ a, acc.contains a = true → Axiom.subDataProperty a bottomDataProperty ∈ empties) →
          (∀ e ∈ es, e ∈ empties ∧ ∃ u, e = .subDataProperty u bottomDataProperty) →
          ∀ a, (es.foldl (fun (acc : Std.HashSet IRI) ax => match ax with
            | .subDataProperty r _ => acc.insert r | _ => acc) acc).contains a = true →
            Axiom.subDataProperty a bottomDataProperty ∈ empties := by
        intro es
        induction es with
        | nil => intro acc hacc _ a ha; exact hacc a ha
        | cons e es' ih =>
          intro acc hacc hes
          apply ih _ _ (fun x hx => hes x (List.mem_cons_of_mem _ hx))
          intro a ha
          obtain ⟨heMem, u, rfl⟩ := hes e List.mem_cons_self
          simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at ha
          rcases ha with rfl | ha'
          · exact heMem
          · exact hacc a ha'
      -- Every element of `empties` came from `unwit1.map emptyAx`, so has the form `.subDataProperty u bottomDataProperty`!
      have hSubCands : ∀ e ∈ empties, e ∈ (unwit0.filter fun r =>
          !(clearedMore.foldl (fun (acc : Std.HashSet IRI) r => acc.insert r) {}).contains r).map
            (fun r => Axiom.subDataProperty r bottomDataProperty) := by
        have hCTSub : ∀ {parts : List (Ontology × LocalityIndex)} {cs res : List Axiom},
            checkTiered o idx parts w cs = some res → ∀ e ∈ res, e ∈ cs := by
          intro parts
          induction parts with
          | nil =>
            intro cs res hct e he
            unfold checkTiered at hct
            rw [Classifiers.mapIndependent_eq] at hct
            obtain ⟨rows', hrows', rfl⟩ := Option.map_eq_some_iff.mp hct
            obtain ⟨⟨e', b⟩, hr', hfm⟩ := List.mem_filterMap.mp he
            obtain ⟨x, hx, hxr⟩ := (mapM_some_spec _ _ hrows').1 _ hr'
            obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hx
            obtain ⟨b', _, hpair⟩ := Option.map_eq_some_iff.mp hxr
            cases hpair
            cases b <;> simp at hfm
            subst hfm; exact hcm
          | cons p ps ih =>
            intro cs res hct e he
            unfold checkTiered at hct
            obtain ⟨vm, hvm, rfl⟩ := Option.map_eq_some_iff.mp hct
            rcases List.mem_append.mp he with h1 | h2
            · rw [Classifiers.mapIndependent_eq] at h1
              obtain ⟨q, hq, hfm⟩ := List.mem_filterMap.mp h1
              obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hq
              split at hfm
              · rename_i a' heq'; cases hfm; simp only [Prod.mk.injEq] at heq'; rw [← heq'.1]; exact hcm
              · cases hfm
            · exact (List.mem_filter.mp (ih hvm e h2)).1
        exact hCTSub hE
      exact aux empties {} (fun _ h => by simp at h) (fun e he => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp (hSubCands e he)
        exact ⟨he, u, rfl⟩) r hEmp
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨.subDataProperty r bottomDataProperty, hInEmpties, ?_⟩)
    simp only [beq_self_eq_true, ↓reduceIte, List.mem_map, List.mem_filter]
    exact ⟨s, ⟨hs, bne_iff_ne.mpr hne.symm⟩, rfl⟩
  · -- `r ∉ emptySet`: `(r, s)` enters `pairs`, survives `coupledDataPairs` / `subDataRefuted`, and passes `checkTiered`.
    have hNotRef : (match wit[r]? with | some supers => !supers.contains s | none => false) = false := by
      cases hwr : wit[r]? with
      | none => rfl
      | some supers =>
        cases hcs : supers.contains s with
        | true => simp [hcs]
        | false => exact absurd hent (hWitOK r supers hwr s hs hne.symm hcs)
    have hInPairs : (r, s) ∈ (props.flatMap fun r => if emptySet.contains r then [] else
        (props.filter fun s => r != s && !(match wit[r]? with | some supers => !supers.contains s | none => false)).map fun s => (r, s)) := by
      refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
      simp only [Bool.eq_false_iff.mpr hEmp, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_filter]
      exact ⟨s, ⟨hs, by simp [bne_iff_ne.mpr hne, hNotRef]⟩, rfl⟩
    let pairs := props.flatMap fun r => if emptySet.contains r then [] else
      (props.filter fun s => r != s && !(match wit[r]? with | some supers => !supers.contains s | none => false)).map fun s => (r, s)
    let told := o.filter fun | .subDataProperty .. | .equivalentDataProperties .. => true | _ => false
    let toldIdx := LocalityIndex.build told
    let partP := pairs.partition fun (r, s) => checkOnModule told toldIdx (.subDataProperty r s) == some true
    have hInSurv : (r, s) ∈ partP.1 ++
        (match (if partP.2.isEmpty then some [] else coupledDataPairs o partP.2 w) with
         | some kept => kept
         | none => (Classifiers.mapIndependent w (fun (rs : IRI × IRI) =>
             if subDataRefuted o idx effTctx? rs.1 rs.2 then none else some rs) partP.2).filterMap id) := by
      have hPart : (r, s) ∈ partP.1 ∨ (r, s) ∈ partP.2 := by
        simp only [partP, List.partition_eq_filter_filter, List.mem_filter]
        cases hchk : (checkOnModule told toldIdx (.subDataProperty r s) == some true)
        · exact .inr ⟨hInPairs, by simp [hchk]⟩
        · exact .inl ⟨hInPairs, rfl⟩
      rcases hPart with h1 | h2
      · exact List.mem_append_left _ h1
      · refine List.mem_append_right _ ?_
        have hne2 : partP.2.isEmpty = false := by
          cases hp2 : partP.2 with
          | nil => rw [hp2] at h2; cases h2
          | cons _ _ => rfl
        simp only [hne2, Bool.false_eq_true, ↓reduceIte]
        cases hcp : coupledDataPairs o partP.2 w with
        | some kept => exact coupledDataPairs_complete hcp h2 hent
        | none =>
          rw [Classifiers.mapIndependent_eq]
          refine List.mem_filterMap.mpr ⟨some (r, s), List.mem_map.mpr ⟨(r, s), h2, ?_⟩, rfl⟩
          have hrOrd := hpropsOrd r hr
          have hsOrd := hpropsOrd s hs
          cases href : subDataRefuted o idx effTctx? r s with
          | false => rfl
          | true => exact absurd hent (subDataRefuted_complete hsat hEffTctx hEffDu hrOrd.1 hrOrd.2 hsOrd.1 hsOrd.2 href)
    have hInCands : Axiom.subDataProperty r s ∈
        (partP.1 ++ (match (if partP.2.isEmpty then some [] else coupledDataPairs o partP.2 w) with
         | some kept => kept
         | none => (Classifiers.mapIndependent w (fun (rs : IRI × IRI) =>
             if subDataRefuted o idx effTctx? rs.1 rs.2 then none else some rs) partP.2).filterMap id)).map
          (fun (r, s) => Axiom.subDataProperty r s) :=
      List.mem_map.mpr ⟨(r, s), hInSurv, rfl⟩
    exact List.mem_append_right _ (checkTiered_complete hC _ hInCands hentReal)

end Sabrina.OWL2.Materialize
