import Sabrina.Services.ABox.Materialize
import Sabrina.Services.ABox.MaterializeSound
import Sabrina.Services.ABox.CoupledMaterialize
import Sabrina.Services.ABox.ABoxAbstraction
import Sabrina.Services.ABox.SubDataComplete
import Sabrina.Services.ABox.RuntimeComplete
import Sabrina.Services.Rules.SWRLReduction.RuleClassifySound

/-!
# End-to-End Materialization Completeness (`MaterializeComplete`)

Defines the 7-category specification `MaterializeComplete opts o decls out` under `realDatatypeMap`,
proves that every CLI post-processing step preserves completeness:
- `filterFreshInferred_mem_or_asserted` / `filterFreshInferred_entails` (fresh-axiom + guard-class filter),
- `boundedRecheck_preserves_entailed` (bounded-successor recheck filter),
- `selectSubProperties_preserves_nonSubProp` / `selectSubProperties_preserves_allSubData` /
  `selectSubProperties_preserves_allSubObj` (direct vs. `--all-inferred` sub-property selection),
- `filterAndSelectMaterialized_preserves_entails`,

and proves the top-level theorem `materializeRuleFreePipeline_sound_complete` for the full
rule-free `MATERIALIZED` pipeline (`ABoxAbstraction` → `CoupledMaterialize` → `materializeOntologyRuntime`
fallback + `materializeSubDataProps` + `filterAndSelectMaterialized`):
- Whenever `res.consistent = false`, `o` is unsatisfiable under `realDatatypeMap`.
- Whenever `res.consistent = true`, `o` is satisfiable and every emitted axiom is entailed by `o`.
- Whenever `res.consistent = true`, `MaterializeCoreComplete` holds (sub-classes, types,
  sub-object-properties, same individuals, sub-data-properties), whichever engine ran.
- Whenever `res.consistent = true` and `res.assertionsComplete = true`, `MaterializeComplete` holds
  across all seven materialized axiom categories under `realDatatypeMap`.
-/

namespace Sabrina.OWL2.Materialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.Profile
open Sabrina.OWL2.Classifiers
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-! ## 1. Specification `MaterializeComplete` -/

/-- Complete materialization specification across all seven OWL 2 axiom categories under
    `realDatatypeMap`: for every requested category, every entailed axiom over the named signature
    follows from the hierarchy facts of the input and `out` (`hierarchyFacts`), with verbatim
    membership for object property assertions, data property assertions up to value equality, and
    `--all-inferred` sub-data-properties. Entailment from all of `o ++ out` would be vacuous:
    `o` alone entails the axiom (`completeness_not_vacuous`). -/
structure MaterializeComplete (opts : MaterializeOptions) (o : Ontology) (decls : List EntityDecl)
    (out : List Axiom) : Prop where
  subClasses :
    CoupledMaterialize.wantSub opts = true →
    ∀ a b, a ∈ CoupledMaterialize.matClasses o decls → b ∈ CoupledMaterialize.matClasses o decls →
      Entails realDatatypeMap o [.subClassOf (.named a) (.named b)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.subClassOf (.named a) (.named b)]
  classAssertions :
    CoupledMaterialize.wantTypes opts = true →
    ∀ a c, a ∈ Classification.collectNamedIndividuals o decls → c ∈ CoupledMaterialize.matClasses o decls →
      Entails realDatatypeMap o [.classAssertion (.named c) (.named a)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.classAssertion (.named c) (.named a)]
  subObjectProperties :
    opts.includeSubObjectProperties = true →
    ∀ r s, r ∈ collectNamedObjectProperties o decls → s ∈ collectNamedObjectProperties o decls → r ≠ s →
      Entails realDatatypeMap o [.subObjectProperty (.named r) (.named s)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.subObjectProperty (.named r) (.named s)]
  sameIndividuals :
    opts.includeSameIndividuals = true →
    ∀ a b, a ∈ Classification.collectNamedIndividuals o decls →
      b ∈ Classification.collectNamedIndividuals o decls → a ≠ b →
      Entails realDatatypeMap o [.sameIndividuals [.named a, .named b]] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.sameIndividuals [.named a, .named b]]
  objectPropertyAssertions :
    opts.includeObjectPropertyAssertions = true →
    ∀ r a b, r ∈ collectNamedObjectProperties o decls →
      a ∈ Classification.collectNamedIndividuals o decls →
      b ∈ Classification.collectNamedIndividuals o decls →
      Entails realDatatypeMap o [.objectAssertion (.named r) (.named a) (.named b)] →
      Axiom.objectAssertion (.named r) (.named a) (.named b) ∈ o ++ out
  dataPropertyAssertions :
    opts.includeDataPropertyAssertions = true →
    ∀ dp a v x, dp ∈ namedDataProperties o decls →
      a ∈ Classification.collectNamedIndividuals o decls →
      realDatatypeMap.lexicalValue v = some x →
      Entails realDatatypeMap o [.dataAssertion dp (.named a) v] →
      ∃ l, realDatatypeMap.lexicalValue l = some x ∧ Axiom.dataAssertion dp (.named a) l ∈ o ++ out
  subDataProperties :
    opts.includeSubDataProperties = true →
    ∀ r s, r ∈ namedDataProperties o decls → s ∈ namedDataProperties o decls → r ≠ s →
      Entails realDatatypeMap o [.subDataProperty r s] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.subDataProperty r s] ∧
        (opts.includeAllSubDataProperties = true → Axiom.subDataProperty r s ∈ o ++ out)

/-- The categories every engine of the rule-free pipeline writes completely, the runtime fallback
    included: sub-classes, types, sub-object-properties, same individuals and sub-data-properties.
    Property assertions are complete only when `assertionsComplete = true` (`MaterializeComplete`). -/
structure MaterializeCoreComplete (opts : MaterializeOptions) (o : Ontology) (decls : List EntityDecl)
    (out : List Axiom) : Prop where
  subClasses :
    CoupledMaterialize.wantSub opts = true →
    ∀ a b, a ∈ CoupledMaterialize.matClasses o decls → b ∈ CoupledMaterialize.matClasses o decls →
      Entails realDatatypeMap o [.subClassOf (.named a) (.named b)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.subClassOf (.named a) (.named b)]
  classAssertions :
    CoupledMaterialize.wantTypes opts = true →
    ∀ a c, a ∈ Classification.collectNamedIndividuals o decls → c ∈ CoupledMaterialize.matClasses o decls →
      Entails realDatatypeMap o [.classAssertion (.named c) (.named a)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.classAssertion (.named c) (.named a)]
  subObjectProperties :
    opts.includeSubObjectProperties = true →
    ∀ r s, r ∈ collectNamedObjectProperties o decls → s ∈ collectNamedObjectProperties o decls → r ≠ s →
      Entails realDatatypeMap o [.subObjectProperty (.named r) (.named s)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.subObjectProperty (.named r) (.named s)]
  sameIndividuals :
    opts.includeSameIndividuals = true →
    ∀ a b, a ∈ Classification.collectNamedIndividuals o decls →
      b ∈ Classification.collectNamedIndividuals o decls → a ≠ b →
      Entails realDatatypeMap o [.sameIndividuals [.named a, .named b]] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.sameIndividuals [.named a, .named b]]
  subDataProperties :
    opts.includeSubDataProperties = true →
    ∀ r s, r ∈ namedDataProperties o decls → s ∈ namedDataProperties o decls → r ≠ s →
      Entails realDatatypeMap o [.subDataProperty r s] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.subDataProperty r s] ∧
        (opts.includeAllSubDataProperties = true → Axiom.subDataProperty r s ∈ o ++ out)

/-- **The completeness fields are not vacuous**: an ontology entails a sub-class axiom that its
    hierarchy facts with an empty output do not. So `subClasses` of `MaterializeCoreComplete`,
    `MaterializeComplete` and `SWRLCoreComplete` fails for `out = []` (with the two classes
    materialized), unlike the earlier `Entails (o ++ out)` form, which every output met. -/
theorem completeness_not_vacuous :
    ∃ (o : Ontology) (a b : IRI), Entails realDatatypeMap o [.subClassOf (.named a) (.named b)] ∧
      ¬ Entails realDatatypeMap (hierarchyFacts (o ++ [])) [.subClassOf (.named a) (.named b)] :=
  ⟨vacuityWitness "urn:sabrina:spec#A" "urn:sabrina:spec#B" "urn:sabrina:spec#C" "urn:sabrina:spec#r",
   "urn:sabrina:spec#A", "urn:sabrina:spec#C", vacuityWitness_entails _ _ _ _,
   vacuityWitness_not_entails_hierarchyFacts (d := realDatatypeMap) (Sum.inl (.boolean true))
     (by decide) (by decide) (by decide)⟩

/-! ## 2. CLI Post-Processing Glue Theorems -/

private theorem mem_of_contains_assertedMap {asserted : List Axiom} {ax : Axiom}
    (h : ((asserted.foldl (fun (m : Std.HashMap String (List Axiom)) a =>
      let k := renderAxiom a; m.insert k (a :: m.getD k [])) {}).getD (renderAxiom ax) []).contains ax = true) :
    ax ∈ asserted := by
  have aux : ∀ (L : List Axiom) (m : Std.HashMap String (List Axiom)),
      (∀ k a, a ∈ m.getD k [] → a ∈ asserted) → (∀ x ∈ L, x ∈ asserted) →
      ∀ k a, a ∈ (L.foldl (fun (acc : Std.HashMap String (List Axiom)) x =>
        let k := renderAxiom x; acc.insert k (x :: acc.getD k [])) m).getD k [] → a ∈ asserted := by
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
  exact aux asserted {} (fun _ _ h => by simp at h) (fun _ h => h) _ ax (List.contains_iff_mem.mp h)

/-- Every axiom emitted by `filterFreshInferred` came from `raw`. -/
theorem mem_filterFreshInferred {asserted raw : List Axiom} {keep : Axiom → Bool} {ax : Axiom}
    (h : ax ∈ filterFreshInferred asserted raw keep) : ax ∈ raw :=
  (List.mem_filter.mp h).1

/-- `filterFreshInferred` keeps every axiom of `raw` passing `keep` unless it is already in `asserted`. -/
theorem filterFreshInferred_mem_or_asserted {asserted raw : List Axiom} {keep : Axiom → Bool}
    {ax : Axiom} (hmem : ax ∈ raw) (hkeep : keep ax = true) :
    ax ∈ asserted ++ filterFreshInferred asserted raw keep := by
  unfold filterFreshInferred
  by_cases hc : ((asserted.foldl (fun (m : Std.HashMap String (List Axiom)) a =>
      let k := renderAxiom a; m.insert k (a :: m.getD k [])) {}).getD (renderAxiom ax) []).contains ax = true
  · exact List.mem_append_left _ (mem_of_contains_assertedMap hc)
  · refine List.mem_append_right _ (List.mem_filter.mpr ⟨hmem, ?_⟩)
    simp only [hkeep, Bool.and_true, Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr hc

/-- `asserted ++ filterFreshInferred asserted raw keep` entails `asserted ++ raw` whenever every
    axiom of `raw` passes `keep` (e.g. `keep = fun _ => true` or SWRL guard-class exclusion). -/
theorem filterFreshInferred_entails {dm : DatatypeMap} {asserted raw : List Axiom} {keep : Axiom → Bool}
    (hkeep : ∀ ax ∈ raw, keep ax = true) :
    Entails dm (asserted ++ filterFreshInferred asserted raw keep) (asserted ++ raw) := by
  intro I ⟨assign, hsat⟩
  refine ⟨assign, fun ax hax => ?_⟩
  rcases List.mem_append.mp hax with ha | hr
  · exact hsat ax (List.mem_append_left _ ha)
  · exact hsat ax (filterFreshInferred_mem_or_asserted hr (hkeep ax hr))

/-- The bounded-successor recheck (`filterM`) preserves every axiom `ax ∈ raw` that is either
    directly transferred (`transfers ax = true`) or confirmed entailed by an exact checker `check`. -/
theorem boundedRecheck_preserves_entailed {ε : Type} {P : Axiom → Prop}
    {transfers : Axiom → Bool} {check : Axiom → Except ε Bool}
    (hcheck : ∀ ax b, check ax = .ok b → (b = true ↔ P ax))
    {raw kept : List Axiom}
    (h : raw.filterM (fun ax => if transfers ax then pure true else check ax) = .ok kept)
    {ax : Axiom} (hmem : ax ∈ raw) (hP : P ax) : ax ∈ kept := by
  have aux : ∀ (xs acc res : List Axiom),
      List.filterAuxM (fun ax => if transfers ax then (pure true : Except ε Bool) else check ax) xs acc = .ok res →
      (ax ∈ acc ∨ ax ∈ xs) → ax ∈ res := by
    intro xs
    induction xs with
    | nil =>
      intro acc res haux hm
      simp only [List.filterAuxM, pure, Except.pure, Except.ok.injEq] at haux
      subst haux
      rcases hm with h1 | h2
      · exact h1
      · cases h2
    | cons x xs ih =>
      intro acc res haux hm
      simp only [List.filterAuxM, bind, Except.bind] at haux
      cases hfx : (if transfers x then (pure true : Except ε Bool) else check x) with
      | error e => simp [hfx] at haux
      | ok b =>
        simp only [hfx] at haux
        apply ih _ _ haux
        rcases hm with hacc | hxs
        · left; cases b <;> simp [hacc]
        · rcases List.mem_cons.mp hxs with rfl | htail
          · have hbt : b = true := by
              by_cases ht : transfers ax = true
              · simp only [ht, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hfx
                exact hfx.symm
              · simp only [ht] at hfx
                exact (hcheck ax b hfx).mpr hP
            subst hbt; left; exact List.mem_cons_self
          · exact Or.inr htail
  unfold List.filterM at h
  cases haux : List.filterAuxM (fun ax => if transfers ax then (pure true : Except ε Bool) else check ax) raw [] with
  | error e => rw [haux] at h; cases h
  | ok rev =>
    rw [haux] at h
    cases h
    exact List.mem_reverse.mpr (aux raw [] rev haux (Or.inr hmem))

/-- `directBy` keeps every axiom for which `pair ax = none`. -/
theorem directBy_mem_of_pair_none {pair : Axiom → Option (IRI × IRI)} {asserted inferred : List Axiom}
    {ax : Axiom} (hmem : ax ∈ inferred) (hnone : pair ax = none) :
    ax ∈ directBy pair asserted inferred := by
  unfold directBy
  dsimp only
  split
  · exact hmem
  · exact List.mem_filter.mpr ⟨hmem, by simp [hnone]⟩

/-- `selectSubProperties` preserves every non-sub-property axiom verbatim. -/
theorem selectSubProperties_preserves_nonSubProp {opts : MaterializeOptions} {asserted inferred : List Axiom}
    {ax : Axiom} (hmem : ax ∈ inferred)
    (hnoObj : subPropPair ax = none) (hnoData : subDataPropPair ax = none) :
    ax ∈ selectSubProperties opts asserted inferred := by
  unfold selectSubProperties
  dsimp only
  have hobj : ax ∈ (if opts.includeAllSubObjectProperties then inferred
      else directBy subPropPair asserted inferred) := by
    split
    · exact hmem
    · exact directBy_mem_of_pair_none hmem hnoObj
  split
  · exact hobj
  · exact directBy_mem_of_pair_none hobj hnoData

/-- When `opts.includeAllSubDataProperties = true`, `selectSubProperties` preserves every
    `SubDataPropertyOf` axiom verbatim. -/
theorem selectSubProperties_preserves_allSubData {opts : MaterializeOptions} {asserted inferred : List Axiom}
    (hall : opts.includeAllSubDataProperties = true) {r s : IRI}
    (hmem : Axiom.subDataProperty r s ∈ inferred) :
    Axiom.subDataProperty r s ∈ selectSubProperties opts asserted inferred := by
  unfold selectSubProperties
  simp only [hall, ↓reduceIte]
  split
  · exact hmem
  · exact directBy_mem_of_pair_none hmem rfl

/-- When `opts.includeAllSubObjectProperties = true`, `selectSubProperties` preserves every
    `SubObjectPropertyOf` axiom verbatim. -/
theorem selectSubProperties_preserves_allSubObj {opts : MaterializeOptions} {asserted inferred : List Axiom}
    (hall : opts.includeAllSubObjectProperties = true) {r s : IRI}
    (hmem : Axiom.subObjectProperty (.named r) (.named s) ∈ inferred) :
    Axiom.subObjectProperty (.named r) (.named s) ∈ selectSubProperties opts asserted inferred := by
  unfold selectSubProperties
  simp only [hall, ↓reduceIte]
  split
  · exact hmem
  · exact directBy_mem_of_pair_none hmem rfl

/-- `filterAndSelectMaterialized` preserves entailment of `asserted ++ raw ++ subData`
    whenever every axiom of `raw ++ subData` passes `keep`. -/
theorem filterAndSelectMaterialized_entails {dm : DatatypeMap} {opts : MaterializeOptions}
    {asserted raw subData : List Axiom} {keep : Axiom → Bool}
    (hkeep : ∀ ax ∈ raw ++ subData, keep ax = true) :
    Entails dm (asserted ++ filterAndSelectMaterialized opts asserted raw subData keep)
      (asserted ++ (raw ++ subData)) := by
  have h2 := filterFreshInferred_entails (dm := dm) (asserted := asserted) (raw := raw ++ subData) hkeep
  intro I ⟨assign1, hsat1⟩
  have hI1 : models I (asserted ++ filterFreshInferred asserted (raw ++ subData) keep) :=
    ⟨assign1, fun ax hax => by
      rcases List.mem_append.mp hax with ha | hf
      · exact hsat1 ax (List.mem_append_left _ ha)
      · exact selectSubProperties_complete (I.withAnonymous assign1) opts hsat1 ax hf⟩
  exact h2 I hI1

/-- Helper: `Entails` transitivity for singleton queries via `filterAndSelectMaterialized`. -/
theorem entails_of_filterAndSelect {dm : DatatypeMap} {opts : MaterializeOptions}
    {o raw subData : List Axiom} {ax : Axiom}
    (h : Entails dm (o ++ raw) [ax]) :
    Entails dm (o ++ filterAndSelectMaterialized opts o raw subData) [ax] := by
  have hfs := filterAndSelectMaterialized_entails (dm := dm) (opts := opts)
    (asserted := o) (raw := raw) (subData := subData) (keep := fun _ => true) (fun _ _ => rfl)
  intro I hI
  obtain ⟨assign, hsat⟩ := hfs I hI
  have hMod : models I (o ++ raw) := ⟨assign, fun a ha => by
    rcases List.mem_append.mp ha with ho | hr
    · exact hsat a (List.mem_append_left _ ho)
    · exact hsat a (List.mem_append_right _ (List.mem_append_left _ hr))⟩
  exact h I hMod

/-- `entails_of_filterAndSelect` for hierarchy facts: the post-processing keeps every
    consequence of the asserted and raw hierarchy facts. -/
theorem entails_hf_of_filterAndSelect_all {dm : DatatypeMap} {opts : MaterializeOptions}
    {o raw subData : List Axiom} {ax : Axiom}
    (h : Entails dm (hierarchyFacts (o ++ (raw ++ subData))) [ax]) :
    Entails dm (hierarchyFacts (o ++ filterAndSelectMaterialized opts o raw subData)) [ax] := by
  rintro I ⟨assign, hs⟩
  have hall : ∀ a ∈ o ++ filterAndSelectMaterialized opts o raw subData,
      a.isHierarchyFact = true → axiomHolds (I.withAnonymous assign) a :=
    fun a ha hf => holds_of_hierarchyFacts hs ha hf
  have hsel := selectSubProperties_complete_hf (I.withAnonymous assign) opts
    (asserted := o) (inferred := filterFreshInferred o (raw ++ subData) fun _ => true) hall
  refine h I ⟨assign, fun a ha => ?_⟩
  obtain ⟨hm, hf⟩ := mem_hierarchyFacts.mp ha
  rcases List.mem_append.mp hm with ho | hr
  · exact hall a (List.mem_append_left _ ho) hf
  · rcases List.mem_append.mp (filterFreshInferred_mem_or_asserted (asserted := o)
      (raw := raw ++ subData) (keep := fun _ => true) hr rfl) with ho | hfr
    · exact hall a (List.mem_append_left _ ho) hf
    · exact hsel a hfr hf

theorem entails_hf_of_filterAndSelect {dm : DatatypeMap} {opts : MaterializeOptions}
    {o raw subData : List Axiom} {ax : Axiom}
    (h : Entails dm (hierarchyFacts (o ++ raw)) [ax]) :
    Entails dm (hierarchyFacts (o ++ filterAndSelectMaterialized opts o raw subData)) [ax] :=
  entails_hf_of_filterAndSelect_all (entails_hierarchyFacts_mono (fun a ha _ => by
    rcases List.mem_append.mp ha with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ h)) h)

private theorem mem_of_filterAndSelect_nonSubProp {opts : MaterializeOptions}
    {o raw subData : List Axiom} {ax : Axiom}
    (hmem : ax ∈ o ++ raw) (hnoObj : subPropPair ax = none) (hnoData : subDataPropPair ax = none) :
    ax ∈ o ++ filterAndSelectMaterialized opts o raw subData := by
  rcases List.mem_append.mp hmem with ho | hr
  · exact List.mem_append_left _ ho
  · have hf := filterFreshInferred_mem_or_asserted (asserted := o) (raw := raw ++ subData)
      (keep := fun _ => true) (List.mem_append_left _ hr) rfl
    rcases List.mem_append.mp hf with ho | hf'
    · exact List.mem_append_left _ ho
    · exact List.mem_append_right _ (selectSubProperties_preserves_nonSubProp hf' hnoObj hnoData)

/-! ## 3. Sub-Data-Property Step with Per-Pair Fallback -/

theorem mem_filterM_option {α : Type} {p : α → Option Bool} {xs ys : List α}
    (h : xs.filterM p = some ys) {x : α} : x ∈ ys ↔ x ∈ xs ∧ p x = some true := by
  have aux : ∀ (xs acc res : List α), List.filterAuxM p xs acc = some res →
      (x ∈ res ↔ x ∈ acc ∨ (x ∈ xs ∧ p x = some true)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc res h
      simp only [List.filterAuxM, pure, Option.some.injEq] at h
      subst h; simp
    | cons y ys ih =>
      intro acc res h
      simp only [List.filterAuxM, bind, Option.bind] at h
      cases hy : p y with
      | none => rw [hy] at h; cases h
      | some b =>
        rw [hy] at h
        rw [ih _ _ h]
        cases b <;> by_cases hxy : x = y <;> simp_all
  unfold List.filterM at h
  simp only [bind, Option.bind] at h
  cases haux : List.filterAuxM p xs [] with
  | none => rw [haux] at h; cases h
  | some rev =>
    rw [haux] at h
    simp only [pure, Option.some.injEq] at h
    subst h
    rw [List.mem_reverse, aux xs [] rev haux]
    simp

/-- One verified rule-free entailment decision: `some b` only when `entailsWithRulesClassify`
    (with no rules) returns a verified verdict. -/
def verifiedEntails? (o : Ontology) (decls : List EntityDecl) (w : Nat) (strategy : Strategy)
    (ax : Axiom) : Option Bool :=
  match SWRL.entailsWithRulesClassify o decls [] ax w strategy .dlSafe with
  | .ok (v, _, true) => some (v == .entailed)
  | _ => none

theorem verifiedEntails?_exact {o : Ontology} {decls : List EntityDecl} {w : Nat} {strategy : Strategy}
    {ax : Axiom} {b : Bool} (hsat : Satisfiable realDatatypeMap o) (hax : axiomAnonDocs ax = [])
    (h : verifiedEntails? o decls w strategy ax = some b) :
    b = true ↔ Entails realDatatypeMap o [ax] := by
  unfold verifiedEntails? at h
  split at h
  case h_2 => cases h
  rename_i v e heq
  cases h
  have hs := SWRL.entailsWithRulesClassify_sound heq
  cases v with
  | entailed =>
    simp only [SWRL.FastVerdictSpec] at hs
    exact ⟨fun _ => (SWRL.entailsWithRules_nil_iff _ _ _ _).mp hs.2, fun _ => rfl⟩
  | inconsistent =>
    simp only [SWRL.FastVerdictSpec] at hs
    exact (hs ((SWRL.satisfiableWithRules_nil_iff _ _ _).mpr hsat)).elim
  | refuted =>
    simp only [SWRL.FastVerdictSpec] at hs
    refine ⟨fun hf => (by cases hf), fun hent => (hs.2 ((SWRL.satisfiableWithRules_nil_iff _ _ _).mpr ?_)).elim⟩
    obtain ⟨i, assign, hsi⟩ := hsat
    obtain ⟨assign', hs'⟩ := hent i ⟨assign, hsi⟩
    refine ⟨i, assign, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (axiomHolds_withAnonymous_agree i (a1 := assign) (a2 := assign')
        (fun d hd => by simp [hax] at hd)).mpr (hs' a (List.mem_singleton.mpr rfl))
    · exact hsi a ha
  | independent =>
    simp only [SWRL.FastVerdictSpec] at hs
    exact ⟨fun hf => (by cases hf), fun hent => (hs.2 ((SWRL.entailsWithRules_nil_iff _ _ _ _).mpr hent)).elim⟩

/-- Every candidate sub-data-property pair decided one by one (`verifiedEntails?`); `none` when a
    pair is not decided with a verified verdict. -/
def subDataFallback (o : Ontology) (decls : List EntityDecl) (w : Nat) (strategy : Strategy) :
    Option (List Axiom) :=
  let props := namedDataProperties o decls
  let cands := props.flatMap fun r => (props.filter (· != r)).map fun s => Axiom.subDataProperty r s
  cands.filterM (verifiedEntails? o decls w strategy)

theorem subDataFallback_spec {o : Ontology} {decls : List EntityDecl} {w : Nat} {strategy : Strategy}
    {sd : List Axiom} (hsat : Satisfiable realDatatypeMap o)
    (h : subDataFallback o decls w strategy = some sd) :
    (∀ ax ∈ sd, Entails realDatatypeMap o [ax]) ∧
    (∀ r s, r ∈ namedDataProperties o decls → s ∈ namedDataProperties o decls → r ≠ s →
      Entails realDatatypeMap o [.subDataProperty r s] → Axiom.subDataProperty r s ∈ sd) := by
  unfold subDataFallback at h
  dsimp only at h
  have hanon : ∀ ax ∈ (namedDataProperties o decls).flatMap fun r =>
      ((namedDataProperties o decls).filter (· != r)).map fun s => Axiom.subDataProperty r s,
      axiomAnonDocs ax = [] := by
    intro ax hax
    obtain ⟨r, _, hax⟩ := List.mem_flatMap.mp hax
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hax
    simp [axiomAnonDocs]
  refine ⟨fun ax hax => ?_, fun r s hr hs hne hent => ?_⟩
  · obtain ⟨hc, hp⟩ := (mem_filterM_option h).mp hax
    exact (verifiedEntails?_exact hsat (hanon ax hc) hp).mp rfl
  · have hc : Axiom.subDataProperty r s ∈ (namedDataProperties o decls).flatMap fun r =>
        ((namedDataProperties o decls).filter (· != r)).map fun s => Axiom.subDataProperty r s :=
      List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, by simpa using Ne.symm hne⟩, rfl⟩⟩
    refine (mem_filterM_option h).mpr ⟨hc, ?_⟩
    cases hp : verifiedEntails? o decls w strategy (.subDataProperty r s) with
    | some b =>
      rw [(verifiedEntails?_exact hsat (hanon _ hc) hp).mpr hent]
    | none =>
      -- `filterM` succeeded, so every candidate was decided.
      exfalso
      have : ∀ (xs acc : List Axiom), Axiom.subDataProperty r s ∈ xs →
          List.filterAuxM (verifiedEntails? o decls w strategy) xs acc = none := by
        intro xs
        induction xs with
        | nil => intro _ h; cases h
        | cons y ys ih =>
          intro acc hm
          simp only [List.filterAuxM, bind, Option.bind]
          rcases List.mem_cons.mp hm with rfl | hm
          · rw [hp]
          · cases verifiedEntails? o decls w strategy y with
            | none => rfl
            | some _ => exact ih _ hm
      unfold List.filterM at h
      simp only [bind, Option.bind] at h
      rw [this _ [] hc] at h
      cases h

/-- The sub-data-property step of `--materialize`: `materializeSubDataProps`, or, when it declines,
    every candidate pair decided by `verifiedEntails?`. -/
def subDataStep (o : Ontology) (decls : List EntityDecl) (opts : MaterializeOptions) (numWorkers : Nat)
    (strategy : Strategy) : Option (List Axiom) :=
  if !opts.includeSubDataProperties then some [] else
    let tctx? := if (namedDataProperties o decls).length < 2 then none
      else (normalizeWithDefs o).bind fun (_, p) => buildTBoxFastCtx o p
    match materializeSubDataProps o decls numWorkers tctx? with
    | some sd => some sd
    | none => subDataFallback o decls numWorkers strategy

theorem subDataStep_spec {o : Ontology} {decls : List EntityDecl} {opts : MaterializeOptions} {w : Nat}
    {strategy : Strategy} {sd : List Axiom} (hsat : Satisfiable realDatatypeMap o)
    (h : subDataStep o decls opts w strategy = some sd) :
    (∀ ax ∈ sd, Entails realDatatypeMap o [ax]) ∧
    (opts.includeSubDataProperties = true →
      ∀ r s, r ∈ namedDataProperties o decls → s ∈ namedDataProperties o decls → r ≠ s →
        Entails realDatatypeMap o [.subDataProperty r s] → Axiom.subDataProperty r s ∈ sd) := by
  unfold subDataStep at h
  by_cases hinc : opts.includeSubDataProperties = true
  · simp only [hinc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    refine And.imp_right (fun hc _ => hc) ?_
    let tctx? := if (namedDataProperties o decls).length < 2 then none
      else (normalizeWithDefs o).bind fun (_, p) => buildTBoxFastCtx o p
    have hTctxCovers : TctxCovers o tctx? := by
      dsimp only [tctx?]
      split
      · exact tctxCovers_none o
      · cases normalizeWithDefs o with
        | none => simp only [Option.bind_none]; exact tctxCovers_none o
        | some dp => simp only [Option.bind_some]; exact tctxCovers_build
    change (match materializeSubDataProps o decls w tctx? with
      | some sd => some sd | none => subDataFallback o decls w strategy) = some sd at h
    cases hm : materializeSubDataProps o decls w tctx? with
    | some L =>
      rw [hm] at h; cases h
      have hTctxOK : TctxOK o tctx? := fun t ht a ha => ((hTctxCovers t ht).1 a ha).1
      exact ⟨fun ax hax => (materializeSubDataProps_sound hTctxOK hm ax hax).1,
        materializeSubDataProps_complete hTctxCovers hsat hm⟩
    | none =>
      rw [hm] at h
      exact subDataFallback_spec hsat h
  · simp only [Bool.eq_false_iff.mpr hinc, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨fun _ h => (by cases h), fun h => (hinc h).elim⟩

/-! ## 4. Rule-Free Materialization Pipeline & Top-Level Theorem -/

/-- The exact rule-free materialization pipeline executed by the CLI (`runMaterializeDocument`
    when `closure.rules.isEmpty`):
    1. Try certified ABox abstraction (`ABoxAbstraction.materializeWithAbstractionRuntime`).
    2. Otherwise try coupled materialization (`CoupledMaterialize.coupledMaterializeWith`).
    3. Otherwise fall back to `materializeOntologyRuntime` (which sets `assertionsComplete := false`;
       the CLI then completes the property assertions, `AssertionFill.complete`).
    4. If consistent, run `subDataStep` (`materializeSubDataProps`, else the per-pair fallback).
    5. Apply `filterAndSelectMaterialized` (fresh-axiom filter + direct/all sub-property selection). -/
def materializeRuleFreePipeline (o : Ontology) (decls : List EntityDecl := [])
    (opts : MaterializeOptions := {}) (numWorkers : Nat := 8) (strategy : Strategy := {}) :
    Option MaterializeResult :=
  let absMat? := ABoxAbstraction.materializeWithAbstractionRuntime o decls opts numWorkers none strategy
  let coupledRes? :=
    if absMat?.isNone && strategy.useCoupled && o.realFreeUnfolded then
      (CoupledMaterialize.coupledMaterializeWith o decls opts numWorkers strategy.coupled).map (·.2)
    else none
  let engRes? := match absMat? with
    | some r => some r
    | none => match coupledRes? with
      | some r => some r
      | none =>
        materializeOntologyRuntime o decls opts numWorkers (auxiliaryClass? := none)
          (strategy := if strategy.useCoupled then { strategy with useCoupled := false } else strategy)
  engRes?.bind fun res =>
    if !res.consistent then
      some {
        consistent := false
        assertedAxioms := o
        inferredAxioms := []
        materializedOntology := if opts.includeAsserted then o else []
        assertionsComplete := false
      }
    else
      (subDataStep o decls opts numWorkers strategy).map fun subData =>
        let out := filterAndSelectMaterialized opts o res.inferredAxioms subData
        {
          consistent := true
          assertedAxioms := o
          inferredAxioms := out
          materializedOntology := if opts.includeAsserted then o ++ out else out
          assertionsComplete := res.assertionsComplete
        }

theorem materializeOntologyRuntime_assertionsComplete_false {o : Ontology}
    {decls : List EntityDecl} {opts : MaterializeOptions} {w : Nat} {aux : Option IRI}
    {strategy : Strategy} {res : MaterializeResult}
    (h : materializeOntologyRuntime o decls opts w aux strategy = some res) :
    res.assertionsComplete = false := by
  unfold materializeOntologyRuntime at h
  simp only [bind, Option.bind] at h
  cases hcls : classifyOntologyFastWithModelRuntime o decls w (proposeVerifiedModel o |>.map Prod.fst) aux (strategy := strategy) with
  | none => simp [hcls] at h
  | some hier =>
    simp only [hcls] at h
    split at h
    · simp only [pure, Option.some.injEq] at h; subst h; rfl
    · cases hreal : realizeFromHierarchyWithModelRuntime o decls hier w (proposeVerifiedModel o |>.map Prod.fst) aux
          (proposeVerifiedModel o |>.map Prod.snd) with
      | none => simp [hreal] at h
      | some real =>
        simp only [hreal] at h
        obtain ⟨extra, _, h'⟩ := Option.bind_eq_some_iff.mp h
        simp only [pure, Option.some.injEq] at h'
        subst h'; rfl

theorem matClasses_sub_collectOutputClasses (o : Ontology) (decls : List EntityDecl) :
    ∀ c ∈ CoupledMaterialize.matClasses o decls, c ∈ Classifiers.collectOutputClasses o decls none := by
  intro c hc
  have hm := (List.mem_filter.mp hc).1
  unfold Classifiers.collectOutputClasses
  simp [hm]

theorem coupledMaterializeWith_real_assertions_complete {o : Ontology}
    {decls : List EntityDecl} {opts : MaterializeOptions} {w : Nat}
    {params : SatGraph.Coupled.CoupledParams} {m : CoupledMaterialize.CoupledMatOut}
    {res : MaterializeResult}
    (hm : CoupledMaterialize.coupledMaterializeWith o decls opts w params = some (m, res))
    (hc : res.assertionsComplete = true) :
    (opts.includeObjectPropertyAssertions = true →
      ∀ r a b, r ∈ collectNamedObjectProperties o decls →
        a ∈ Classification.collectNamedIndividuals o decls →
        b ∈ Classification.collectNamedIndividuals o decls →
        Entails realDatatypeMap o [.objectAssertion (.named r) (.named a) (.named b)] →
        Axiom.objectAssertion (.named r) (.named a) (.named b) ∈ o ++ res.inferredAxioms) ∧
    (opts.includeDataPropertyAssertions = true →
      ∀ dp a v x, dp ∈ namedDataProperties o decls →
        a ∈ Classification.collectNamedIndividuals o decls →
        realDatatypeMap.lexicalValue v = some x →
        Entails realDatatypeMap o [.dataAssertion dp (.named a) v] →
        ∃ l, realDatatypeMap.lexicalValue l = some x ∧
          Axiom.dataAssertion dp (.named a) l ∈ o ++ res.inferredAxioms) := by
  have hspec := CoupledMaterialize.coupledMaterializeWith_spec hm
  have hac := CoupledMaterialize.coupledMaterializeWith_assertions_complete hm hc
  have hraw := (hspec.2.1 hac.1).2.2.2
  constructor
  · intro hopt r a b hr ha hb hent
    have hentD := (entails_real_iff_all o [.objectAssertion (.named r) (.named a) (.named b)]).mpr hent
    have hmemM := hac.2.1 hopt r a b hr ha hb hentD
    have hmemRaw : Axiom.objectAssertion (.named r) (.named a) (.named b) ∈
        CoupledMaterialize.rawComplete m opts := by
      unfold CoupledMaterialize.rawComplete
      apply List.mem_append_left
      unfold CoupledMaterialize.rawInferred
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      simp only [hopt, ↓reduceIte]
      exact List.mem_map.mpr ⟨(r, a, b), hmemM, rfl⟩
    rcases hraw _ hmemRaw with ho | hi
    · exact List.mem_append_left _ ho
    · exact List.mem_append_right _ hi
  · intro hopt dp a v x hdp ha hlex hent
    have hentD := (entails_real_iff_all o [.dataAssertion dp (.named a) v]).mpr hent
    have hLexV : ∃ y, datatypeMap.lexicalValue v = some y ∧ x = .inl y := by
      change (Datatypes.decodeLiteral v).map Sum.inl = some x at hlex
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hlex
      exact ⟨y, hy, rfl⟩
    obtain ⟨y, hvy, rfl⟩ := hLexV
    obtain ⟨l, hly, hmemM⟩ := hac.2.2 hopt dp a v y hdp ha hvy hentD
    have hmemRaw : Axiom.dataAssertion dp (.named a) l ∈ CoupledMaterialize.rawComplete m opts := by
      unfold CoupledMaterialize.rawComplete
      apply List.mem_append_left
      unfold CoupledMaterialize.rawInferred
      apply List.mem_append_left
      apply List.mem_append_right
      simp only [hopt, ↓reduceIte]
      exact List.mem_map.mpr ⟨(dp, a, l), hmemM, rfl⟩
    refine ⟨l, realDatatypeMap_lexical l y hly, ?_⟩
    rcases hraw _ hmemRaw with ho | hi
    · exact List.mem_append_left _ ho
    · exact List.mem_append_right _ hi

/-- **Top-Level Soundness & Completeness of the Rule-Free `MATERIALIZED` Pipeline** under
    `realDatatypeMap`:
    - If `res.consistent = false`, `o` is unsatisfiable under `realDatatypeMap`.
    - If `res.consistent = true`, `o` is satisfiable under `realDatatypeMap`, every written
      inferred axiom is entailed by `o`, and `MaterializeCoreComplete` holds on every engine.
    - If `res.consistent = true` and `res.assertionsComplete = true`, `MaterializeComplete` holds
      across all seven materialized axiom categories (classes, types, sub-object-properties,
      same-individuals, object property assertions, data property assertions up to value equality,
      and sub-data-properties). -/
theorem materializeRuleFreePipeline_sound_complete {o : Ontology} {decls : List EntityDecl}
    {opts : MaterializeOptions} {w : Nat} {strategy : Strategy} {res : MaterializeResult}
    (h : materializeRuleFreePipeline o decls opts w strategy = some res) :
    (res.consistent = false → ¬ Satisfiable realDatatypeMap o) ∧
    (res.consistent = true →
      Satisfiable realDatatypeMap o ∧
      (∀ ax ∈ res.inferredAxioms, Entails realDatatypeMap o [ax]) ∧
      MaterializeCoreComplete opts o decls res.inferredAxioms ∧
      (res.assertionsComplete = true → MaterializeComplete opts o decls res.inferredAxioms)) := by
  unfold materializeRuleFreePipeline at h
  let absMat? := ABoxAbstraction.materializeWithAbstractionRuntime o decls opts w none strategy
  let coupledRes? :=
    if absMat?.isNone && strategy.useCoupled && o.realFreeUnfolded then
      (CoupledMaterialize.coupledMaterializeWith o decls opts w strategy.coupled).map (·.2)
    else none
  let engRes? := match absMat? with
    | some r => some r
    | none => match coupledRes? with
      | some r => some r
      | none =>
        materializeOntologyRuntime o decls opts w (auxiliaryClass? := none)
          (strategy := if strategy.useCoupled then { strategy with useCoupled := false } else strategy)
  change (engRes?.bind fun base => _) = some res at h
  obtain ⟨base, heng, h⟩ := Option.bind_eq_some_iff.mp h
  exact (by
    -- Soundness of `base` (inconsistent or consistent + entailed inferred axioms)
    have hBaseSound : (base.consistent = false → ¬ Satisfiable realDatatypeMap o) ∧
        (base.consistent = true → Satisfiable realDatatypeMap o ∧
          ∀ ax ∈ base.inferredAxioms, Entails realDatatypeMap o [ax]) := by
      cases habs : absMat? with
      | some r =>
        simp only [engRes?, habs] at heng
        cases heng
        have hs := ABoxAbstraction.materializeWithAbstractionRuntime_sound habs
        exact ⟨(fun hf => by rw [hs.1] at hf; cases hf),
               fun _ => ⟨hs.2.1, fun ax hax => (hs.2.2 ax hax).1⟩⟩
      | none =>
        cases hcpl : coupledRes? with
        | some r =>
          simp only [engRes?, habs, hcpl] at heng
          cases heng
          simp only [coupledRes?, habs, Option.isNone_none, Bool.true_and] at hcpl
          split at hcpl
          · obtain ⟨⟨m, r'⟩, hm, rfl⟩ := Option.map_eq_some_iff.mp hcpl
            have hs := CoupledMaterialize.coupledMaterializeWith_spec hm
            exact ⟨fun hf => fun hsat => hs.1 hf ((satisfiable_real_iff_all o).mpr hsat),
                   fun ht => ⟨(satisfiable_real_iff_all o).mp (hs.2.1 ht).1,
                     fun ax hax => (entails_real_iff_all o [ax]).mp ((hs.2.1 ht).2.1 ax hax).1⟩⟩
          · cases hcpl
        | none =>
          simp only [engRes?, habs, hcpl] at heng
          have hs := materializeOntologyRuntime_sound_all heng
          exact ⟨fun hf => hs.1 hf,
                 fun ht => ⟨(hs.2 ht).1, fun ax hax => ((hs.2 ht).2.1 ax hax).1⟩⟩
    cases hcons : base.consistent with
    | false =>
      simp only [hcons, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨fun _ => hBaseSound.1 hcons, fun hf => by cases hf⟩
    | true =>
      simp only [hcons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hsd : subDataStep o decls opts w strategy with
      | none =>
        change (subDataStep o decls opts w strategy).map _ = some res at h
        rw [hsd] at h; cases h
      | some subData =>
        change (subDataStep o decls opts w strategy).map _ = some res at h
        rw [hsd] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        refine ⟨(fun hf => by cases hf), fun _ => ?_⟩
        obtain ⟨hsatReal, hBaseEnt⟩ := hBaseSound.2 hcons
        obtain ⟨hSubSound, hSubComp⟩ := subDataStep_spec hsatReal hsd
        have hOutSound : ∀ ax ∈ filterAndSelectMaterialized opts o base.inferredAxioms subData,
            Entails realDatatypeMap o [ax] := by
          intro ax hax
          have hm := mem_filterFreshInferred (mem_selectSubProperties hax)
          rcases List.mem_append.mp hm with h1 | h2
          · exact hBaseEnt ax h1
          · exact hSubSound ax h2
        refine ⟨hsatReal, hOutSound, ?_⟩
        have hSubDataComp : opts.includeSubDataProperties = true →
            ∀ r s, r ∈ namedDataProperties o decls → s ∈ namedDataProperties o decls → r ≠ s →
              Entails realDatatypeMap o [.subDataProperty r s] →
              Entails realDatatypeMap (hierarchyFacts (o ++ filterAndSelectMaterialized opts o base.inferredAxioms subData))
                [.subDataProperty r s] ∧
              (opts.includeAllSubDataProperties = true →
                Axiom.subDataProperty r s ∈ o ++ filterAndSelectMaterialized opts o base.inferredAxioms subData) := by
          intro hinc r s hr hs hne hent
          have hmemSD := hSubComp hinc r s hr hs hne hent
          constructor
          · exact entails_hf_of_filterAndSelect_all (entails_hierarchyFacts_of_mem
              (List.mem_append_right _ (List.mem_append_right _ hmemSD)) rfl)
          · intro hall
            have hf := filterFreshInferred_mem_or_asserted (asserted := o)
              (raw := base.inferredAxioms ++ subData) (keep := fun _ => true)
              (List.mem_append_right _ hmemSD) rfl
            rcases List.mem_append.mp hf with ho' | hf'
            · exact List.mem_append_left _ ho'
            · exact List.mem_append_right _ (selectSubProperties_preserves_allSubData hall hf')
        have hCore : MaterializeCoreComplete opts o decls
            (filterAndSelectMaterialized opts o base.inferredAxioms subData) := by
          cases habs : absMat? with
          | some r =>
            simp only [engRes?, habs] at heng
            cases heng
            have hc := ABoxAbstraction.materializeWithAbstractionRuntime_complete habs
            refine ⟨?_, ?_, ?_, ?_, hSubDataComp⟩
            · intro hopt a b ha hb hent
              exact entails_hf_of_filterAndSelect (hc.2.2.1 hopt a b
                (matClasses_sub_collectOutputClasses o decls a ha)
                (matClasses_sub_collectOutputClasses o decls b hb) hent)
            · intro hopt a c ha hc' hent
              exact entails_hf_of_filterAndSelect (hc.2.2.2.1 hopt a c ha
                (matClasses_sub_collectOutputClasses o decls c hc') hent)
            · intro hopt r0 s0 hr0 hs0 hne0 hent
              exact entails_hf_of_filterAndSelect (hc.2.2.2.2.1 hopt r0 s0 hr0 hs0 hne0 hent)
            · intro hopt a b ha hb hne0 hent
              exact entails_hf_of_filterAndSelect (hc.2.2.2.2.2.1 hopt a b ha hb hne0 hent)
          | none =>
            cases hcpl : coupledRes? with
            | some r =>
              simp only [engRes?, habs, hcpl] at heng
              cases heng
              simp only [coupledRes?, habs, Option.isNone_none, Bool.true_and] at hcpl
              split at hcpl
              · obtain ⟨⟨m, r'⟩, hm, rfl⟩ := Option.map_eq_some_iff.mp hcpl
                have hcc := CoupledMaterialize.coupledMaterializeWith_complete (D := realDatatypeMap) hm hcons
                refine ⟨?_, ?_, ?_, ?_, hSubDataComp⟩
                · intro hopt a b ha hb hent
                  have hd := hcc.1 hopt a b ha hb ((entails_real_iff_all o _).mpr hent)
                  exact entails_hf_of_filterAndSelect hd
                · intro hopt a c ha hc' hent
                  have hd := hcc.2.1 hopt a c ha hc' ((entails_real_iff_all o _).mpr hent)
                  exact entails_hf_of_filterAndSelect hd
                · intro hopt r0 s0 hr0 hs0 hne0 hent
                  have hd := hcc.2.2.2 hopt r0 s0 hr0 hs0 hne0 ((entails_real_iff_all o _).mpr hent)
                  exact entails_hf_of_filterAndSelect hd
                · intro hopt a b ha hb hne0 hent
                  have hd := hcc.2.2.1 hopt a b ha hb hne0 ((entails_real_iff_all o _).mpr hent)
                  exact entails_hf_of_filterAndSelect hd
              · cases hcpl
            | none =>
              simp only [engRes?, habs, hcpl] at heng
              have hc := materializeOntologyRuntime_core_complete heng hcons
              refine ⟨?_, ?_, ?_, ?_, hSubDataComp⟩
              · intro hopt a b ha hb hent
                exact entails_hf_of_filterAndSelect (hc.1 hopt a b
                  (matClasses_sub_collectOutputClasses o decls a ha)
                  (matClasses_sub_collectOutputClasses o decls b hb) hent)
              · intro hopt a c ha hc' hent
                exact entails_hf_of_filterAndSelect (hc.2.1 hopt a c ha
                  (matClasses_sub_collectOutputClasses o decls c hc') hent)
              · intro hopt r0 s0 hr0 hs0 hne0 hent
                exact entails_hf_of_filterAndSelect (hc.2.2.1 hopt r0 s0 hr0 hs0 hne0 hent)
              · intro hopt a b ha hb hne0 hent
                exact entails_hf_of_filterAndSelect (hc.2.2.2 hopt a b ha hb hne0 hent)
        refine ⟨hCore, fun hAC => ?_⟩
        cases habs : absMat? with
        | some r =>
          simp only [engRes?, habs] at heng
          cases heng
          have hc := ABoxAbstraction.materializeWithAbstractionRuntime_complete habs
          refine ⟨hCore.1, hCore.2, hCore.3, hCore.4, ?_, ?_, hSubDataComp⟩
          · intro hopt r0 a b hr0 ha hb hent
            exact mem_of_filterAndSelect_nonSubProp ((hc.2.2.2.2.2.2 rfl).1 hopt r0 a b hr0 ha hb hent) rfl rfl
          · intro hopt dp a v x hdp ha hlex hent
            obtain ⟨l, hlx, hmem⟩ := (hc.2.2.2.2.2.2 rfl).2 hopt dp a v x hdp ha hlex hent
            exact ⟨l, hlx, mem_of_filterAndSelect_nonSubProp hmem rfl rfl⟩
        | none =>
          cases hcpl : coupledRes? with
          | some r =>
            simp only [engRes?, habs, hcpl] at heng
            cases heng
            simp only [coupledRes?, habs, Option.isNone_none, Bool.true_and] at hcpl
            split at hcpl
            · obtain ⟨⟨m, r'⟩, hm, rfl⟩ := Option.map_eq_some_iff.mp hcpl
              have hac := coupledMaterializeWith_real_assertions_complete hm hAC
              refine ⟨hCore.1, hCore.2, hCore.3, hCore.4, ?_, ?_, hSubDataComp⟩
              · intro hopt r0 a b hr0 ha hb hent
                exact mem_of_filterAndSelect_nonSubProp (hac.1 hopt r0 a b hr0 ha hb hent) rfl rfl
              · intro hopt dp a v x hdp ha hlex hent
                obtain ⟨l, hlx, hmem⟩ := hac.2 hopt dp a v x hdp ha hlex hent
                exact ⟨l, hlx, mem_of_filterAndSelect_nonSubProp hmem rfl rfl⟩
            · cases hcpl
          | none =>
            simp only [engRes?, habs, hcpl] at heng
            have hfalse := materializeOntologyRuntime_assertionsComplete_false heng
            rw [hfalse] at hAC; cases hAC)

end Sabrina.OWL2.Materialize
