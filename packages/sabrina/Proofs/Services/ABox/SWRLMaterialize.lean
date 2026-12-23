import Sabrina.Services.ABox.SWRLMaterialize
import Proofs.Services.ABox.SWRLAbstraction
import Proofs.Services.Rules.SWRLReduction.SubDataRules

/-! Proofs about `Sabrina.Services.ABox.SWRLMaterialize`. -/

namespace Sabrina.OWL2.Materialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.Classifiers
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SWRL
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

theorem engineClass_out {L : Ontology} {decls : List EntityDecl} {aux? : Option IRI} {c : IRI}
    (h : EngineClass L decls aux? c) : c ∈ collectOutputClasses L decls aux? := by
  have hc := matClasses_sub_collectOutputClasses L decls c h.1
  unfold collectOutputClasses at hc ⊢
  cases haux : aux? with
  | none => exact hc
  | some g =>
    exact List.mem_filter.mpr ⟨hc, by simpa using h.2 g haux⟩

theorem engineSpec_runtime {L : Ontology} {decls : List EntityDecl} {opts : MaterializeOptions}
    {w : Nat} {aux? : Option IRI} {st : Strategy} {res : MaterializeResult}
    (h : materializeOntologyRuntime L decls opts w aux? st = some res) :
    EngineSpec L decls opts aux? res := by
  have hs := materializeOntologyRuntime_sound_all h
  refine ⟨hs.1, fun hcons => ?_⟩
  have hc := materializeOntologyRuntime_core_complete h hcons
  refine ⟨(hs.2 hcons).1, (hs.2 hcons).2.1, ?_, ?_, hc.2.2.2, hc.2.2.1, fun hAC => ?_⟩
  · intro hopt a b ha hb hent
    exact hc.1 hopt a b (engineClass_out ha) (engineClass_out hb) hent
  · intro hopt a c ha hc' hent
    exact hc.2.1 hopt a c ha (engineClass_out hc') hent
  · rw [materializeOntologyRuntime_assertionsComplete_false h] at hAC
    cases hAC

theorem engineSpec_abstraction {L : Ontology} {decls : List EntityDecl} {opts : MaterializeOptions}
    {w : Nat} {aux? : Option IRI} {strategy : Strategy} {res : MaterializeResult}
    (h : ABoxAbstraction.materializeWithAbstractionRuntime L decls opts w aux? strategy = some res) :
    EngineSpec L decls opts aux? res := by
  have hs := ABoxAbstraction.materializeWithAbstractionRuntime_sound h
  have hc := ABoxAbstraction.materializeWithAbstractionRuntime_complete h
  refine ⟨fun hf => (by rw [hs.1] at hf; cases hf), fun _ =>
    ⟨hs.2.1, hs.2.2, ?_, ?_, ?_, hc.2.2.2.2.1, ?_⟩⟩
  · intro hopt a b ha hb hent
    exact hc.2.2.1 hopt a b (engineClass_out ha) (engineClass_out hb) hent
  · intro hopt a c ha hc' hent
    exact hc.2.2.2.1 hopt a c ha (engineClass_out hc') hent
  · exact hc.2.2.2.2.2.1
  · exact fun _ => hc.2.2.2.2.2.2 rfl

theorem engineSpec_coupled {L : Ontology} {decls : List EntityDecl} {opts : MaterializeOptions}
    {w : Nat} {params : SatGraph.Coupled.CoupledParams} {m : CoupledMaterialize.CoupledMatOut}
    {res : MaterializeResult}
    (hcm : CoupledMaterialize.coupledMaterializeWith L decls opts w params = some (m, res)) :
    EngineSpec L decls opts none res := by
  have hs := CoupledMaterialize.coupledMaterializeWith_spec hcm
  refine ⟨fun hf hsat => hs.1 hf ((satisfiable_real_iff_all L).mpr hsat), fun hcons => ?_⟩
  have hcc := CoupledMaterialize.coupledMaterializeWith_complete (D := realDatatypeMap) hcm hcons
  obtain ⟨hsat, hsnd, -, -⟩ := hs.2.1 hcons
  refine ⟨(satisfiable_real_iff_all L).mp hsat,
    fun ax hax => ⟨(entails_real_iff_all L [ax]).mp (hsnd ax hax).1, (hsnd ax hax).2⟩,
    ?_, ?_, ?_, ?_, fun hAC => coupledMaterializeWith_real_assertions_complete hcm hAC⟩
  · intro hopt a b ha hb hent
    exact hcc.1 hopt a b ha.1 hb.1 ((entails_real_iff_all L _).mpr hent)
  · intro hopt a c ha hc' hent
    exact hcc.2.1 hopt a c ha hc'.1 ((entails_real_iff_all L _).mpr hent)
  · intro hopt a b ha hb hne hent
    exact hcc.2.2.1 hopt a b ha hb hne ((entails_real_iff_all L _).mpr hent)
  · intro hopt r s hr hs hne hent
    exact hcc.2.2.2 hopt r s hr hs hne ((entails_real_iff_all L _).mpr hent)

theorem engineSpec_ruleSummary {o L : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {prov : List (Axiom × SWRLRule)} {opts : MaterializeOptions} {w : Nat} {g? : Option IRI}
    {strategy : Strategy} {res : MaterializeResult}
    (hlow : lowerForServices o decls rules = .ok (L, prov, g?, false))
    (hx : loweringExact o rules g? false = true)
    (h : materializeRuleSummary o decls rules L g? false false opts w strategy = some res) :
    EngineSpec L decls opts g? res := by
  have hs := materializeRuleSummary_sound hlow hx h
  have hc := materializeRuleSummary_complete hlow hx h
  refine ⟨fun hf => (by rw [hs.1] at hf; cases hf), fun _ =>
    ⟨hs.2.1, hs.2.2, ?_, ?_, hc.2.2.2.1, hc.2.2.1, hc.2.2.2.2⟩⟩
  · intro hopt a b ha hb hent
    exact hc.1 hopt a b (engineClass_out ha) (engineClass_out hb) hent
  · intro hopt a c ha hc' hent
    exact hc.2.1 hopt a c ha (engineClass_out hc') hent

/-- An answer of `swrlEngine` is the summary's or meets the engines' specification. -/
theorem swrlEngine_cases {L : Ontology} {decls : List EntityDecl} {opts : MaterializeOptions}
    {w : Nat} {strategy : Strategy} {aux? : Option IRI} {res : MaterializeResult}
    {summary : Unit → Option MaterializeResult}
    (h : swrlEngine L decls opts w strategy aux? summary = some res) :
    summary () = some res ∨ EngineSpec L decls opts aux? res := by
  unfold swrlEngine at h
  dsimp only at h
  have hAbs : ∀ r, (ABoxAbstraction.materializeWithAbstractionRuntime L decls opts w aux? strategy).orElse summary = some r →
      summary () = some r ∨ EngineSpec L decls opts aux? r := by
    intro r hr
    cases habs : ABoxAbstraction.materializeWithAbstractionRuntime L decls opts w aux? strategy with
    | some r' =>
      rw [habs] at hr
      cases hr
      exact .inr (engineSpec_abstraction habs)
    | none =>
      rw [habs] at hr
      exact .inl hr
  cases habs : (ABoxAbstraction.materializeWithAbstractionRuntime L decls opts w aux? strategy).orElse summary with
  | some r =>
    rw [habs] at h
    cases h
    exact hAbs _ habs
  | none =>
    rw [habs] at h
    simp only [Option.isNone_none, Bool.true_and] at h
    by_cases hcp : (aux?.isNone && strategy.useCoupled && L.realFreeUnfolded) = true
    · simp only [hcp, ↓reduceIte] at h
      have hauxN : aux? = none := by
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcp
        exact hcp.1.1
      cases hcm : CoupledMaterialize.coupledMaterializeWith L decls opts w strategy.coupled with
      | some mr =>
        rw [hcm] at h
        obtain ⟨m, r⟩ := mr
        simp only [Option.map_some] at h
        cases h
        rw [hauxN]
        exact .inr (engineSpec_coupled hcm)
      | none =>
        rw [hcm] at h
        exact .inr (engineSpec_runtime h)
    · simp only [hcp, Bool.false_eq_true, ↓reduceIte] at h
      exact .inr (engineSpec_runtime h)

theorem swrlEngine_spec {L : Ontology} {decls : List EntityDecl} {opts : MaterializeOptions}
    {w : Nat} {strategy : Strategy} {aux? : Option IRI} {res : MaterializeResult}
    {summary : Unit → Option MaterializeResult}
    (hsum : ∀ r, summary () = some r → EngineSpec L decls opts aux? r)
    (h : swrlEngine L decls opts w strategy aux? summary = some res) :
    EngineSpec L decls opts aux? res :=
  (swrlEngine_cases h).elim (hsum res) id

/-- **Soundness of the fallback**: the verdict is that of the original with its rules, and the
    original with its rules entails every written axiom that `loweredTransfers` accepts, as well as
    every such axiom the lowering entails. -/
theorem materializeLoweredRules_sound {o L : Ontology} {decls : List EntityDecl}
    {rules : List SWRLRule} {prov : List (Axiom × SWRLRule)} {guard? : Option IRI}
    {boundedOnly bounded : Bool} {opts : MaterializeOptions} {w : Nat} {strategy : Strategy}
    {res : MaterializeResult}
    (hlow : lowerForServices o decls rules boundedOnly = .ok (L, prov, guard?, bounded))
    (hx : loweringExact o rules guard? bounded = true)
    (h : materializeLoweredRules o decls rules L guard? boundedOnly bounded opts w strategy =
      some res) :
    let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
    (res.consistent = false → ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules) ∧
    (res.consistent = true → SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules) ∧
    ∀ ax, loweredTransfers guard? bounded ax = true →
      (res.consistent = true ∧ ax ∈ res.inferredAxioms) ∨ Entails realDatatypeMap L [ax] →
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules [ax] := by
  intro N
  have hL := lowerForServices_exact hlow hx
  have hS : (res.consistent = false → ¬ Satisfiable realDatatypeMap L) ∧
      (res.consistent = true → Satisfiable realDatatypeMap L ∧
        ∀ ax ∈ res.inferredAxioms, Inferred L ax) := by
    rcases swrlEngine_cases h with hs | hE
    · have hs := materializeRuleSummary_sound hlow hx hs
      exact ⟨fun hf => (by rw [hs.1] at hf; cases hf), fun _ => hs.2⟩
    · exact ⟨hE.1, fun hc => ⟨(hE.2 hc).1, (hE.2 hc).2.1⟩⟩
  refine ⟨fun hf hs => hS.1 hf (hL.sat.mpr hs), fun hc => hL.sat.mp (hS.2 hc).1,
    fun ax ht hax => lowerForServices_transfers hlow hx ht ?_⟩
  rcases hax with ⟨hc, hm⟩ | he
  · exact ((hS.2 hc).2 ax hm).1
  · exact he

theorem declaredInds_ruleDecls (rules : List SWRLRule) :
    SWRL.declaredInds (ruleDecls rules) = rules.flatMap SWRLRule.namedIndividuals := by
  have h0 : ∀ (k : FunctionalSyntax.EntityKind), k ≠ .namedIndividual → ∀ l : List IRI,
      (l.map (⟨k, ·⟩ : IRI → EntityDecl)).filterMap
        (fun d => if d.kind == .namedIndividual then some d.iri else none) = [] := by
    intro k hk l
    rw [List.filterMap_map, List.filterMap_eq_nil_iff]
    intro x _
    simp [hk]
  unfold SWRL.declaredInds ruleDecls
  dsimp only
  rw [List.filterMap_append, List.filterMap_append, List.filterMap_append, h0 _ (by decide),
    h0 _ (by decide), h0 _ (by decide), List.filterMap_map]
  simp [Function.comp_def]

/-- Declaring the names of the rules leaves the individuals the rules range over. -/
theorem collectNamedIndividuals_ruleDecls (o : Ontology) (decls : List EntityDecl)
    (rules : List SWRLRule) :
    SWRL.collectNamedIndividuals o rules (SWRL.declaredInds (decls ++ ruleDecls rules)) =
      SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls) := by
  have h : SWRL.declaredInds (decls ++ ruleDecls rules) =
      SWRL.declaredInds decls ++ rules.flatMap SWRLRule.namedIndividuals := by
    rw [← declaredInds_ruleDecls]; simp only [SWRL.declaredInds, List.filterMap_append]
  unfold SWRL.collectNamedIndividuals
  rw [h, ← List.append_assoc, List.eraseDups_append]
  have : (rules.flatMap SWRLRule.namedIndividuals).removeAll
      (o.flatMap SWRL.axiomNamedInds ++ rules.flatMap SWRLRule.namedIndividuals ++
        SWRL.declaredInds decls) = [] := by
    unfold List.removeAll
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.elem_eq_mem, decide_eq_true_eq]
    exact List.mem_append_left _ (List.mem_append_right _ hx)
  rw [this]; simp

theorem mem_ruleDecls_class {rules : List SWRLRule} {r : SWRLRule} {c : IRI} {x : SWRL.IArg}
    (hr : r ∈ rules) (h : .classAtom (.named c) x ∈ r.body ++ r.head) (hc : c ≠ thing ∧ c ≠ nothing) :
    c ∈ Classification.collectNamedClasses [] (ruleDecls rules) := by
  refine Classification.mem_collectNamedClasses.mpr ⟨hc, .inr ⟨⟨.cls, c⟩, ?_, rfl, rfl⟩⟩
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (Classification.mem_dedupIRIs_iff.mpr (List.mem_flatMap.mpr
      ⟨_, List.mem_flatMap.mpr ⟨r, hr, List.mem_filterMap.mpr ⟨_, h, rfl⟩⟩, ?_⟩)))))
  simp [StrictTyping.axiomClasses, StrictTyping.classClasses]

/-! ## 4. Proof -/

theorem swrlKeep_spec {g? : Option IRI} {ax : Axiom} (h : swrlKeep g? ax = true) :
    SWRL.GuardFree g? ax ∧ axiomAnonDocs ax = [] := by
  unfold swrlKeep at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  refine ⟨fun g hg => ?_, h.2⟩
  subst hg
  simpa using h.1

theorem mem_filterFreshInferred_keep {asserted raw : List Axiom} {keep : Axiom → Bool} {ax : Axiom}
    (h : ax ∈ filterFreshInferred asserted raw keep) : ax ∈ raw ∧ keep ax = true := by
  unfold filterFreshInferred at h
  obtain ⟨hm, hk⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true] at hk
  exact ⟨hm, hk.2⟩

theorem swrlSigCovered_spec {o L : Ontology} {decls : List EntityDecl} {g? : Option IRI}
    (h : swrlSigCovered o L decls g? = true) :
    (∀ c ∈ CoupledMaterialize.matClasses o decls, EngineClass L decls g? c) ∧
    (∀ a ∈ Classification.collectNamedIndividuals o decls,
      a ∈ Classification.collectNamedIndividuals L decls) ∧
    (∀ r ∈ collectNamedObjectProperties o decls, r ∈ collectNamedObjectProperties L decls) ∧
    (∀ d ∈ namedDataProperties o decls, d ∈ namedDataProperties L decls) := by
  unfold swrlSigCovered at h
  simp only [Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨hc, hi⟩, hp⟩, hd⟩ := h
  refine ⟨fun c hcm => ⟨(hc c hcm).1, fun g hg => ?_⟩, hi, hp, hd⟩
  have := (hc c hcm).2
  subst hg
  simp only [Option.all_some, bne_iff_ne, ne_eq] at this
  exact fun he => this he.symm

theorem swrlSubDataExtra_spec {o : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {opts : MaterializeOptions} {subData extra : List Axiom}
    (h : swrlSubDataExtra o decls rules opts subData = some extra) :
    let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
    (∀ ax ∈ extra, EntailsWithRules realDatatypeMap realBuiltinSem N o rules [ax]) ∧
    (opts.includeSubDataProperties = true →
      ∀ r s, r ∈ namedDataProperties o decls → s ∈ namedDataProperties o decls → r ≠ s →
        (SWRL.concreteSourceProps o rules).contains r = true →
        Axiom.subDataProperty r s ∉ subData →
        EntailsWithRules realDatatypeMap realBuiltinSem N o rules [.subDataProperty r s] →
        Axiom.subDataProperty r s ∈ extra) := by
  intro N
  unfold swrlSubDataExtra at h
  obtain ⟨rows, hrows, rfl⟩ := Option.map_eq_some_iff.mp h
  have hsp := Classifiers.mapM_some_spec _ rows hrows
  constructor
  · intro ax hax
    obtain ⟨row, hrow, hax'⟩ := List.mem_flatten.mp hax
    obtain ⟨⟨r, s⟩, -, hf⟩ := hsp.1 row hrow
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hf
    cases b with
    | false => simp at hax'
    | true =>
      simp only [cond_true, List.mem_singleton] at hax'
      subst hax'
      exact (SWRL.subDataRuleCheck_sound hb).mp rfl
  · intro hinc r s hr hs hne hP hnot hent
    have hc : (r, s) ∈ swrlSubDataCands o decls rules opts subData := by
      unfold swrlSubDataCands
      simp only [hinc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
        List.mem_filter, List.mem_map]
      refine ⟨r, ⟨hr, hP⟩, s, ⟨hs, ?_⟩, rfl⟩
      simp [hnot, Ne.symm hne]
    obtain ⟨row, hrow, hf⟩ := hsp.2 _ hc
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hf
    have hbt := (SWRL.subDataRuleCheck_sound hb).mpr hent
    subst hbt
    exact List.mem_flatten.mpr ⟨_, hrow, by simp⟩

theorem anonDocs_of_hierarchyFact {ax : Axiom} (h : ax.isHierarchyFact = true) :
    axiomAnonDocs ax = [] := by
  unfold Axiom.isHierarchyFact at h
  split at h
  all_goals first
    | rfl
    | (simp [axiomAnonDocs]; done)
    | (cases h; done)
    | (simp only [List.all_eq_true] at h
       simp only [axiomAnonDocs, List.flatMap_eq_nil_iff]
       intro c hc
       have := h c hc
       cases c <;> first | rfl | cases this)

theorem isNamedFact_of_hierarchyFact {ax : Axiom} (h : ax.isHierarchyFact = true) :
    isNamedFact ax = true := by
  unfold isNamedFact
  split
  · rfl
  · rfl
  · exact h

theorem guardFactsOk_spec {g : IRI} {xs : List Axiom} (h : guardFactsOk (some g) xs = true)
    {a : Axiom} (ha : a ∈ xs) (hf : a.isHierarchyFact = true) (hg : SWRL.axiomHasClass g a = true) :
    ∃ b, a = .classAssertion (.named g) (.named b) := by
  simp only [guardFactsOk, Option.all_some, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h a ha with (h1 | h1) | h1
  · rw [hf] at h1; cases h1
  · rw [hg] at h1; cases h1
  · unfold isGuardAssertion at h1
    split at h1
    · rename_i c b
      simp only [beq_iff_eq] at h1
      subst h1
      exact ⟨b, rfl⟩
    · cases h1

/-- **Soundness and completeness of materialization with DL-safe SWRL rules** under
    `realDatatypeMap` and `realBuiltinSem`, over the individuals the rules range over. -/
theorem materializeDLSafeSWRL_sound_complete {o : Ontology} {decls : List EntityDecl}
    {rules : List SWRLRule} {opts : MaterializeOptions} {w : Nat} {strategy : Strategy}
    {res : MaterializeResult}
    (h : materializeDLSafeSWRLPipeline o decls rules opts w strategy = some res) :
    let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
    (res.consistent = false → ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules) ∧
    (res.consistent = true →
      SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules ∧
      (∀ ax ∈ res.inferredAxioms, EntailsWithRules realDatatypeMap realBuiltinSem N o rules [ax]) ∧
      SWRLCoreComplete N opts o decls rules res.inferredAxioms ∧
      (res.assertionsComplete = true → SWRLAssertionsComplete N opts o decls rules res.inferredAxioms)) := by
  intro N
  unfold materializeDLSafeSWRLPipeline at h
  cases hemp : rules.isEmpty
  case true => simp [hemp] at h
  simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
  cases hlow : SWRL.lowerRulesGuarded o decls rules with
  | error e => rw [hlow] at h; cases h
  | ok v =>
  obtain ⟨L, prov, g?⟩ := v
  rw [hlow] at h
  dsimp only at h
  by_cases hck : (SWRL.concreteGroundingExact o rules &&
      g?.all (fun g => SWRL.guardFresh g o rules []) && swrlSigCovered o L decls g?) = true
  case neg =>
    simp only [Bool.not_eq_true] at hck
    simp [hck] at h
  simp only [hck, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  simp only [Bool.and_eq_true] at hck
  obtain ⟨⟨hx, hfr⟩, hsig⟩ := hck
  have hfresh : ∀ g, g? = some g → SWRL.guardFresh g o rules [] = true := fun g hg => by
    subst hg; simpa using hfr
  obtain ⟨guardAxs, encAxs, more, rfl, hL⟩ := lowerRulesGuarded_ok hemp hlow hfresh
  obtain ⟨res0, heng, h⟩ := Option.bind_eq_some_iff.mp h
  have hE := swrlEngine_spec (fun r hr => engineSpec_ruleSummary (prov := prov)
    (by unfold lowerForServices; simp [hlow]) (by simp [loweringExact, hx, hfr]) hr) heng
  obtain ⟨hcls, hinds, hprops, hdps⟩ := swrlSigCovered_spec hsig
  cases hcons : res0.consistent
  case false =>
    simp only [hcons, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hs => hE.1 hcons ((SWRL.lowered_sat_iff hL hx).mpr hs), fun hc => by cases hc⟩
  simp only [hcons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hgf : guardFactsOk g? (SWRL.loweredOnt o guardAxs encAxs more ++ res0.inferredAxioms)
  case false =>
    simp only [hgf, Bool.not_false, ↓reduceIte] at h
    cases h
  simp only [hgf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨hsatL, hinf, hsub, htyp, hsame, hsubObj, hasr⟩ := hE.2 hcons
  obtain ⟨subData, hsd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨extra, hext, rfl⟩ := Option.map_eq_some_iff.mp h
  have hExt := swrlSubDataExtra_spec hext
  have hsdS := (subDataStep_spec hsatL hsd).1
  have hsdC := (subDataStep_spec hsatL hsd).2
  generalize hLd : SWRL.loweredOnt o guardAxs encAxs more = L' at *
  have hoL : ∀ a ∈ o, a ∈ L' := fun a ha => by
    rw [← hLd]; simp [SWRL.loweredOnt, ha]
  generalize hraw : res0.inferredAxioms ++ subData ++ L'.filter isNamedFact = raw
  have hRawEnt : ∀ ax ∈ raw, Entails realDatatypeMap L' [ax] := by
    intro ax hax
    rw [← hraw] at hax
    rcases List.mem_append.mp hax with hax | hax
    · rcases List.mem_append.mp hax with h1 | h2
      · exact (hinf ax h1).1
      · exact hsdS ax h2
    · exact entails_of_mem (List.mem_filter.mp hax).1
  generalize hout : selectSubProperties opts o (filterFreshInferred o raw (swrlKeep g?)) = out
  have hOutMem : ∀ ax ∈ out, ax ∈ raw ∧ swrlKeep g? ax = true := fun ax hax => by
    rw [← hout] at hax
    exact mem_filterFreshInferred_keep (mem_selectSubProperties hax)
  dsimp only
  have hMono : ∀ q, Entails realDatatypeMap (hierarchyFacts (o ++ out)) [q] →
      Entails realDatatypeMap (hierarchyFacts (o ++ (out ++ extra))) [q] :=
    fun q => entails_hierarchyFacts_mono fun a ha _ => by
      rcases List.mem_append.mp ha with h1 | h1
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_append_left _ h1)
  have hMemMono : ∀ q, q ∈ o ++ out → q ∈ o ++ (out ++ extra) := by
    intro q hq
    rcases List.mem_append.mp hq with h1 | h1
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_append_left _ h1)
  -- Every guard-free hierarchy fact of `raw` holds where the written hierarchy facts hold.
  have hFree : ∀ (J : Interpretation realDatatypeMap), satisfies J (hierarchyFacts (o ++ out)) →
      ∀ a ∈ raw, a.isHierarchyFact = true → SWRL.GuardFree g? a → axiomHolds J a := by
    intro J hJ a hr hf hga
    have hk : swrlKeep g? a = true := by
      unfold swrlKeep
      simp only [anonDocs_of_hierarchyFact hf, List.isEmpty_nil, Bool.and_true]
      cases hgd : g? with
      | none => rfl
      | some g => simp [hga g hgd]
    rcases List.mem_append.mp (filterFreshInferred_mem_or_asserted (asserted := o) hr hk)
      with ho | hfr
    · exact holds_of_hierarchyFacts hJ (List.mem_append_left _ ho) hf
    · refine selectSubProperties_complete_hf J opts (asserted := o)
        (fun b hb hbf => holds_of_hierarchyFacts hJ ?_ hbf) a hfr hf
      rcases List.mem_append.mp hb with ho | hs
      · exact List.mem_append_left _ ho
      · exact List.mem_append_right _ (by rw [← hout]; exact hs)
  have hRawOf : ∀ a ∈ L' ++ res0.inferredAxioms, a.isHierarchyFact = true → a ∈ raw := by
    intro a ha hf
    rw [← hraw]
    rcases List.mem_append.mp ha with hl | hi
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hl, isNamedFact_of_hierarchyFact hf⟩)
    · exact List.mem_append_left _ (List.mem_append_left _ hi)
  -- The engines' hierarchy facts without the guard, with the guard read as `owl:Thing`.
  have hLift : ∀ q, SWRL.GuardFree g? q → axiomAnonDocs q = [] →
      Entails realDatatypeMap (hierarchyFacts (L' ++ res0.inferredAxioms)) [q] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [q] := by
    intro q hg hno hq
    refine entails_hierarchyFacts_of_holds fun J hJ => ?_
    cases hgd : g? with
    | none =>
      have hs : satisfies J (hierarchyFacts (L' ++ res0.inferredAxioms)) := fun a ha => by
        obtain ⟨hm, hf⟩ := mem_hierarchyFacts.mp ha
        exact hFree J hJ a (hRawOf a hm hf) hf (fun g hg => by rw [hgd] at hg; cases hg)
      have := entails_to_axiomHolds_of_noAnon (assign := fun d l => J.individuals (.anonymous d l))
        hno hq (by rw [SWRL.Interpretation.withAnonymous_self']; exact hs)
      rwa [SWRL.Interpretation.withAnonymous_self'] at this
    | some g =>
      have hguard := hL.guard
      rw [hgd] at hguard
      obtain ⟨-, hT, hN, -, -⟩ := hguard
      let J1 := SWRL.withClassExt J g hT hN (fun _ => True)
      have hs : satisfies J1 (hierarchyFacts (L' ++ res0.inferredAxioms)) := fun a ha => by
        obtain ⟨hm, hf⟩ := mem_hierarchyFacts.mp ha
        cases hga : SWRL.axiomHasClass g a
        · exact (SWRL.axiomHolds_withClassExt_of_unused J hT hN _ a hga).mpr
            (hFree J hJ a (hRawOf a hm hf) hf (fun g' hg' => by
              rw [hgd] at hg'; cases hg'; exact hga))
        · rw [hgd] at hgf
          obtain ⟨b, rfl⟩ := guardFactsOk_spec hgf hm hf hga
          simp [J1, SWRL.withClassExt, axiomHolds, classHolds]
      have := entails_to_axiomHolds_of_noAnon (assign := fun d l => J1.individuals (.anonymous d l))
        hno hq (by rw [SWRL.Interpretation.withAnonymous_self']; exact hs)
      rw [SWRL.Interpretation.withAnonymous_self'] at this
      exact (SWRL.axiomHolds_withClassExt_of_unused J hT hN _ q (hg g hgd)).mp this
  have hMemLift : ∀ q, isNamedFact q = true → swrlKeep g? q = true → subPropPair q = none →
      subDataPropPair q = none → q ∈ L' ++ res0.inferredAxioms → q ∈ o ++ out := by
    intro q hf hk h1 h2 hq
    have hr : q ∈ raw := by
      rw [← hraw]
      rcases List.mem_append.mp hq with hl | hi
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hl, hf⟩)
      · exact List.mem_append_left _ (List.mem_append_left _ hi)
    rcases List.mem_append.mp (filterFreshInferred_mem_or_asserted (asserted := o) hr hk)
      with ho | hfr
    · exact List.mem_append_left _ ho
    · exact List.mem_append_right _ (by
        rw [← hout]; exact selectSubProperties_preserves_nonSubProp hfr h1 h2)
  have hIn : ∀ q nq, negateQueryAxiom q = some nq →
      SWRL.DataQuiet (SWRL.concreteSourceProps o rules) [nq] →
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules [q] →
      Entails realDatatypeMap L' [q] := fun q nq hn hq he => by
    rw [← hLd]; exact SWRL.lowered_entails_complete hL hx hn hq he
  refine ⟨fun hf => (by cases hf), fun _ =>
    ⟨(SWRL.lowered_sat_iff hL hx).mp (hLd ▸ hsatL), fun ax hax => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
      fun hAC => ⟨?_, ?_⟩⟩⟩
  · rcases List.mem_append.mp hax with hax | hax
    · obtain ⟨hr, hk⟩ := hOutMem ax hax
      have hk' := swrlKeep_spec hk
      exact SWRL.lowered_entails_sound hL (SWRL.concreteAtomsOK_of_exact hx) hk'.1 hk'.2 (hLd ▸ hRawEnt ax hr)
    · exact hExt.1 ax hax
  · intro hopt a b ha hb hent
    have hL1 := hIn _ _ (SWRL.negate_named_sub a b) (SWRL.subWitness_quiet _ a b) hent
    refine hMono _ (hLift _ (fun g hg => ?_) (by simp [axiomAnonDocs, classAnonDocs])
      (hsub hopt a b (hcls a ha) (hcls b hb) hL1))
    have h1 := (hcls a ha).2 g hg
    have h2 := (hcls b hb).2 g hg
    simp [SWRL.axiomHasClass, SWRL.classExprHasClass, h1, h2]
  · intro hopt a c ha hc hent
    have hn : negateQueryAxiom (.classAssertion (.named c) (.named a)) =
        some (.classAssertion (.complement (.named c)) (.named a)) := by
      simp [negateQueryAxiom, hasNoAnonIndsClassExpr]
    have hL1 := hIn _ _ hn (dataQuiet_single (by simp [SWRL.axiomDataOpen, SWRL.dataOpenIn])
      (by simp [SWRL.axiomDataValues, SWRL.classDataValues]) rfl) hent
    refine hMono _ (hLift _ (fun g hg => ?_) (by simp [axiomAnonDocs, classAnonDocs, indAnonDocs])
      (htyp hopt a c (hinds a ha) (hcls c hc) hL1))
    have h1 := (hcls c hc).2 g hg
    simp [SWRL.axiomHasClass, SWRL.classExprHasClass, h1]
  · intro hopt a b ha hb hne hent
    have hL1 := hIn _ _ rfl (dataQuiet_single rfl rfl rfl) hent
    exact hMono _ (hLift _ (fun g _ => by simp [SWRL.axiomHasClass])
      (by simp [axiomAnonDocs, indAnonDocs]) (hsame hopt a b (hinds a ha) (hinds b hb) hne hL1))
  · intro hopt r s hr hs hne hent
    have hL1 : Entails realDatatypeMap L' [.subObjectProperty (.named r) (.named s)] := by
      rw [← hLd]; exact SWRL.lowered_entails_subObject_complete hL hx hent
    exact hMono _ (hLift _ (fun g _ => by simp [SWRL.axiomHasClass]) (by simp [axiomAnonDocs])
      (hsubObj hopt r s (hprops r hr) (hprops s hs) hne hL1))
  · intro hopt r s hr hs hne hent
    have hk : swrlKeep g? (.subDataProperty r s) = true := by
      simp [swrlKeep, SWRL.axiomHasClass, axiomAnonDocs]
    by_cases hm : Axiom.subDataProperty r s ∈ subData
    · have hL1 : Entails realDatatypeMap L' [.subDataProperty r s] := hsdS _ hm
      have hr' : Axiom.subDataProperty r s ∈ raw := by
        rw [← hraw]; exact List.mem_append_left _ (List.mem_append_right _ hm)
      refine ⟨hMono _ (entails_hierarchyFacts_of_holds fun J hJ =>
          hFree J hJ _ hr' rfl (fun g _ => by simp [SWRL.axiomHasClass])),
        fun hall => hMemMono _ ?_⟩
      rcases List.mem_append.mp (filterFreshInferred_mem_or_asserted (asserted := o) hr' hk)
        with ho | hf
      · exact List.mem_append_left _ ho
      · exact List.mem_append_right _ (by
          rw [← hout]; exact selectSubProperties_preserves_allSubData hall hf)
    · cases hP : (SWRL.concreteSourceProps o rules).contains r
      · exfalso
        have hL1 : Entails realDatatypeMap L' [.subDataProperty r s] := by
          rw [← hLd]; exact SWRL.lowered_entails_subData_complete hL hx hP hent
        exact hm (hsdC hopt r s (hdps r hr) (hdps s hs) hne hL1)
      · have he := hExt.2 hopt r s hr hs hne hP hm hent
        have hmem : Axiom.subDataProperty r s ∈ o ++ (out ++ extra) :=
          List.mem_append_right _ (List.mem_append_right _ he)
        exact ⟨entails_hierarchyFacts_of_mem hmem rfl, fun _ => hmem⟩
  · intro hopt r a b hr ha hb hent
    have hL1 := hIn _ _ rfl (dataQuiet_single rfl rfl rfl) hent
    exact hMemMono _ <| hMemLift _ rfl
      (by simp [swrlKeep, SWRL.axiomHasClass, axiomAnonDocs, indAnonDocs]) rfl rfl
      ((hasr hAC).1 hopt r a b (hprops r hr) (hinds a ha) (hinds b hb) hL1)
  · intro hopt dp a v x hdp ha hlex hent
    have hL1 := hIn _ _ rfl (dataQuiet_single rfl rfl rfl) hent
    obtain ⟨l, hl, hm⟩ := (hasr hAC).2 hopt dp a v x (hdps dp hdp) (hinds a ha) hlex hL1
    exact ⟨l, hl, hMemMono _ (hMemLift _ rfl
      (by simp [swrlKeep, SWRL.axiomHasClass, axiomAnonDocs, indAnonDocs]) rfl rfl hm)⟩

end Sabrina.OWL2.Materialize
