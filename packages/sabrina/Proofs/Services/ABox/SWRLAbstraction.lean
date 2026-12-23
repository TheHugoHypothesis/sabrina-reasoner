import Sabrina.Services.ABox.SWRLAbstraction
import Proofs.Services.ABox.MaterializeComplete
import Proofs.Services.Rules.SWRLReduction.LoweringTransfer
import Proofs.Services.Rules.SWRLBoundedAdmission

/-! Proofs about `Sabrina.Services.ABox.SWRLAbstraction`. -/

namespace Sabrina.OWL2.Materialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.Classifiers
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SWRL
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery
open Sabrina.OWL2.ABoxAbstraction (abstractAxiom abstractInd SummaryValid SummaryPartition
  SummaryTransfer SummaryPropTransfer)

theorem dataQuiet_single {P : List IRI} {ax : Axiom} (h1 : SWRL.axiomDataOpen P ax = false)
    (h2 : SWRL.axiomDataValues ax = []) (h3 : SWRL.axiomDataEdges ax = []) : SWRL.DataQuiet P [ax] := by
  intro a ha
  rw [List.mem_singleton.mp ha]
  exact ⟨h1, by simp [h2], by simp [h3]⟩

theorem lowerRulesGuarded_ok {o : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {L : Ontology} {prov : List (Axiom × SWRLRule)} {g? : Option IRI}
    (hne : rules.isEmpty = false)
    (h : SWRL.lowerRulesGuarded o decls rules = .ok (L, prov, g?))
    (hfresh : ∀ g, g? = some g → SWRL.guardFresh g o rules [] = true) :
    ∃ guardAxs encAxs more, L = SWRL.loweredOnt o guardAxs encAxs more ∧
      SWRL.LoweringOK o (SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)) rules g?
        guardAxs encAxs [] more := by
  unfold SWRL.lowerRulesGuarded at h
  simp only [hne, Bool.false_eq_true, ↓reduceIte, List.append_nil, bind, Except.bind, pure,
    Except.pure] at h
  split at h
  · cases h
  rename_i res hres
  obtain ⟨g', guardAxs, prov'⟩ := res
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨encAxs, more, hprov, hL⟩ := SWRL.lowerGuarded_ok hres hfresh
  exact ⟨guardAxs, encAxs, more, by simp [SWRL.loweredOnt, hprov], hL⟩

theorem lowerExact_eager {o : Ontology} {N : List IRI} {rules : List SWRLRule} {g? : Option IRI}
    {guardAxs encAxs : List Axiom} {more : List (Axiom × SWRLRule)} {S : Axiom → Prop}
    (hL : SWRL.LoweringOK o N rules g? guardAxs encAxs [] more)
    (hx : SWRL.concreteGroundingExact o rules = true) :
    LowerExact (NotGuard g?) S N o rules (SWRL.loweredOnt o guardAxs encAxs more) := by
  refine ⟨fun ax hax => by simp [SWRL.loweredOnt, hax], SWRL.lowered_sat_iff hL hx,
    fun q hq h => ?_, fun q hq _ h => SWRL.lowered_entails_sound hL (SWRL.concreteAtomsOK_of_exact hx) (fun g hg => ?_) ?_ h⟩
  · cases hq
    case sub =>
      exact SWRL.lowered_entails_complete hL hx (SWRL.negate_named_sub _ _)
        (SWRL.subWitness_quiet _ _ _) h
    case inst c a _ =>
      exact SWRL.lowered_entails_complete hL hx
        (nq := .classAssertion (.complement (.named c)) (.named a))
        (by simp [negateQueryAxiom, hasNoAnonIndsClassExpr])
        (dataQuiet_single (by simp [SWRL.axiomDataOpen, SWRL.dataOpenIn])
          (by simp [SWRL.axiomDataValues, SWRL.classDataValues]) rfl) h
    case subObj => exact SWRL.lowered_entails_subObject_complete hL hx h
    all_goals exact SWRL.lowered_entails_complete hL hx rfl (dataQuiet_single rfl rfl rfl) h
  · cases hq
    case sub ha hb _ => simp [SWRL.axiomHasClass, SWRL.classExprHasClass, ha g hg, hb g hg]
    case inst hc _ => simp [SWRL.axiomHasClass, SWRL.classExprHasClass, hc g hg]
    all_goals simp [SWRL.axiomHasClass]
  · cases hq <;> simp [axiomAnonDocs, classAnonDocs, indAnonDocs]

theorem lowerExact_bounded {o : Ontology} {N : List IRI} {rules : List SWRLRule}
    {plan : SWRL.ValueBounds.BoundedInput} {L : Ontology} {G : IRI → Prop}
    (h : SWRL.ValueBounds.lowerBounded o rules N = some (plan, L)) :
    LowerExact G (LowerScope true) N o rules L where
  base := SWRL.ValueBounds.lowerBounded_sub h
  sat := SWRL.ValueBounds.lowerBounded_sat_iff h
  complete := fun _ _ => SWRL.ValueBounds.lowerBounded_entails_of h
  sound := fun q hq hs he => by
    refine (SWRL.ValueBounds.lowerBounded_entails_iff h (hs rfl) fun i assign => ?_).mp he
    have := axiomHolds_withAnonymous_agree i (a1 := assign)
      (a2 := fun d k => i.individuals (.anonymous d k)) (ax := q) fun d hd => by
        cases hq <;> simp [axiomAnonDocs, classAnonDocs, indAnonDocs] at hd
    rwa [SWRL.Interpretation.withAnonymous_self'] at this

/-- How `lowerForServices` answers: no rules, the bounded-successor reduction, or the guarded eager
    grounding. -/
theorem lowerForServices_cases {o : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {boundedOnly bounded : Bool} {L : Ontology} {prov : List (Axiom × SWRLRule)} {g? : Option IRI}
    (h : lowerForServices o decls rules boundedOnly = .ok (L, prov, g?, bounded)) :
    (rules = [] ∧ L = o) ∨
    (bounded = true ∧ ∃ plan, SWRL.ValueBounds.lowerBounded o rules
      (SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)) = some (plan, L)) ∨
    (rules.isEmpty = false ∧ bounded = false ∧
      SWRL.lowerRulesGuarded o decls rules = .ok (L, prov, g?)) := by
  cases hemp : rules.isEmpty with
  | true =>
    have hr := List.isEmpty_iff.mp hemp
    subst hr
    simp only [lowerForServices, SWRL.lowerRulesGuarded, List.isEmpty_nil, Bool.not_true,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    exact .inl ⟨rfl, h.1.symm⟩
  | false =>
  simp only [lowerForServices, hemp, Bool.not_false, Bool.true_and, List.append_nil] at h
  split at h
  · split at h
    · rename_i hb
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -, rfl⟩ := h
      exact .inr (.inl ⟨rfl, _, hb⟩)
    · cases h
  · split at h
    · rename_i hlow
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact .inr (.inr ⟨rfl, rfl, hlow⟩)
    · split at h
      · split at h
        · rename_i hb
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -, rfl⟩ := h
          exact .inr (.inl ⟨rfl, _, hb⟩)
        · cases h
      · cases h

/-- **`lowerForServices` is exact** where `loweringExact` holds. -/
theorem lowerForServices_exact {o : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {boundedOnly bounded : Bool} {L : Ontology} {prov : List (Axiom × SWRLRule)} {g? : Option IRI}
    (h : lowerForServices o decls rules boundedOnly = .ok (L, prov, g?, bounded))
    (hx : loweringExact o rules g? bounded = true) :
    LowerExact (NotGuard g?) (LowerScope bounded)
      (SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)) o rules L := by
  rcases lowerForServices_cases h with ⟨rfl, rfl⟩ | ⟨rfl, plan, hb⟩ | ⟨hemp, rfl, hlow⟩
  · refine ⟨fun _ h => h, ?_, fun q _ h => (entailsWithRules_nil_iff _ _ _ _).mp h,
      fun q _ _ h => (entailsWithRules_nil_iff _ _ _ _).mpr h⟩
    constructor
    · rintro ⟨i, a, hs⟩; exact ⟨i, a, hs, fun _ h => nomatch h⟩
    · rintro ⟨i, a, hs, -⟩; exact ⟨i, a, hs⟩
  · exact lowerExact_bounded hb
  · simp only [loweringExact, hemp, Bool.false_or, Bool.and_eq_true] at hx
    obtain ⟨guardAxs, encAxs, more, rfl, hL⟩ := lowerRulesGuarded_ok hemp hlow fun g hg => by
      have := hx.2; rw [hg] at this; simpa using this
    exact lowerExact_eager hL hx.1

theorem lowerBounded_transfers {o : Ontology} {N : List IRI} {rules : List SWRLRule}
    {plan : SWRL.ValueBounds.BoundedInput} {L : Ontology} {ax : Axiom}
    (h : SWRL.ValueBounds.lowerBounded o rules N = some (plan, L))
    (ht : boundedTransfers ax = true) (he : Entails realDatatypeMap L [ax]) :
    EntailsWithRules realDatatypeMap realBuiltinSem N o rules [ax] := by
  unfold boundedTransfers at ht
  split at ht
  · exact (SWRL.ValueBounds.lowerBounded_subObjectProperty_iff h _ _).mp he
  · rename_i cs
    have hn : ∀ c ∈ cs, ∃ a, c = .named a := fun c hc => by
      have := List.all_eq_true.mp ht c hc
      split at this
      · exact ⟨_, rfl⟩
      · cases this
    refine (SWRL.ValueBounds.lowerBounded_entails_iff h ?_ fun i assign => ?_).mp he
    · simp only [SWRL.ValueBounds.transferable, List.all_eq_true]
      intro c hc
      obtain ⟨a, rfl⟩ := hn c hc
      rfl
    · have := axiomHolds_withAnonymous_agree i (a1 := assign)
        (a2 := fun d k => i.individuals (.anonymous d k)) (ax := .equivalentClasses cs) fun d hd => by
          simp only [axiomAnonDocs, List.mem_flatMap] at hd
          obtain ⟨c, hc, hd⟩ := hd
          obtain ⟨a, rfl⟩ := hn c hc
          simp [classAnonDocs] at hd
      rwa [SWRL.Interpretation.withAnonymous_self'] at this
  · simp only [Bool.and_eq_true, Option.isSome_iff_exists] at ht
    obtain ⟨ht, nq, hnq⟩ := ht
    exact (SWRL.ValueBounds.lowerBounded_query_entails_iff h ht hnq).mp he

/-- What a lowering entails carries over to the original with its rules, for every axiom
    `loweredTransfers` accepts. -/
theorem lowerForServices_transfers {o : Ontology} {decls : List EntityDecl}
    {rules : List SWRLRule} {boundedOnly bounded : Bool} {L : Ontology}
    {prov : List (Axiom × SWRLRule)} {g? : Option IRI} {ax : Axiom}
    (h : lowerForServices o decls rules boundedOnly = .ok (L, prov, g?, bounded))
    (hx : loweringExact o rules g? bounded = true)
    (ht : loweredTransfers g? bounded ax = true) (he : Entails realDatatypeMap L [ax]) :
    EntailsWithRules realDatatypeMap realBuiltinSem
      (SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)) o rules [ax] := by
  rcases lowerForServices_cases h with ⟨hr, rfl⟩ | ⟨rfl, plan, hb⟩ | ⟨hemp, rfl, hlow⟩
  · subst hr; exact (entailsWithRules_nil_iff _ _ _ _).mpr he
  · exact lowerBounded_transfers hb (by simpa [loweredTransfers] using ht) he
  · simp only [loweringExact, hemp, Bool.false_or, Bool.and_eq_true] at hx
    obtain ⟨guardAxs, encAxs, more, rfl, hL⟩ := lowerRulesGuarded_ok hemp hlow fun g hg => by
      have := hx.2; rw [hg] at this; simpa using this
    simp only [loweredTransfers, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      List.isEmpty_iff] at ht
    refine SWRL.lowered_entails_sound hL (SWRL.concreteAtomsOK_of_exact hx.1) (fun g hg => ?_) ht.2 he
    have := ht.1
    rw [hg] at this
    simpa using this

/-! ## 2. From a lowering to the lowering of its summary -/

theorem satisfiableWithRules_names_mono {N M : List IRI} {o : Ontology} {rules : List SWRLRule}
    (hs : ∀ a ∈ N, a ∈ M) (h : SatisfiableWithRules realDatatypeMap realBuiltinSem M o rules) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  obtain ⟨i, assign, ho, hr⟩ := h
  exact ⟨i, assign, ho, fun r hm σI σD hsafe => hr r hm σI σD fun v hv => by
    obtain ⟨a, ha, hv'⟩ := hsafe v hv; exact ⟨a, hs a ha, hv'⟩⟩

theorem entailsWithRules_names_mono {N M : List IRI} {o q : Ontology} {rules : List SWRLRule}
    (hs : ∀ a ∈ N, a ∈ M) (h : EntailsWithRules realDatatypeMap realBuiltinSem N o rules q) :
    EntailsWithRules realDatatypeMap realBuiltinSem M o rules q := by
  intro i ⟨assign, ho, hr⟩
  exact h i ⟨assign, ho, fun r hm σI σD hsafe => hr r hm σI σD fun v hv => by
    obtain ⟨a, ha, hv'⟩ := hsafe v hv; exact ⟨a, hs a ha, hv'⟩⟩

/-- **The summary's lowering bounds the original's.** -/
theorem lowered_abstract_entails {f : IRI → IRI} {G G' : IRI → Prop} {S S' : Axiom → Prop}
    {N NS : List IRI} {o oS L LS : Ontology} {rules : List SWRLRule}
    (hL : LowerExact G S N o rules L) (hLS : LowerExact G' S' NS oS rules LS)
    (hv : SummaryValid f o rules) (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ oS)
    (hN : ∀ a ∈ N, f a ∈ NS) {q : Axiom} (hq : NamedQ G q) (hs : S q)
    (h : Entails realDatatypeMap L [q]) : Entails realDatatypeMap LS [abstractAxiom f q] := by
  have hR := ABoxAbstraction.entailsWithRules_abstract_of_entails realBuiltinSem
    ABoxAbstraction.realBuiltinSem_pullbackInd hv
    (by cases hq <;> simp [ABoxAbstraction.axiomPinnedInds, ABoxAbstraction.classExprNamedInds])
    hcov (hL.sound q hq hs h)
  refine hLS.complete _ ?_ (entailsWithRules_names_mono (fun a ha => ?_) hR)
  · cases hq <;> constructor <;> trivial
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha; exact hN b hb

theorem lowered_abstract_sat {f : IRI → IRI} {G G' : IRI → Prop} {S S' : Axiom → Prop}
    {N NS : List IRI} {o oS L LS : Ontology} {rules : List SWRLRule}
    (hL : LowerExact G S N o rules L) (hLS : LowerExact G' S' NS oS rules LS)
    (hv : SummaryValid f o rules) (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ oS)
    (hN : ∀ a ∈ N, f a ∈ NS) (h : Satisfiable realDatatypeMap LS) :
    Satisfiable realDatatypeMap L :=
  hL.sat.mpr (ABoxAbstraction.satisfiableWithRules_of_abstract realBuiltinSem
    ABoxAbstraction.realBuiltinSem_pullbackInd hv hcov
    (satisfiableWithRules_names_mono (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha; exact hN b hb) (hLS.sat.mp h)))

theorem lowered_transfer {f : IRI → IRI} {G G' : IRI → Prop} {bounded : Bool} {S' : Axiom → Prop}
    {N NS : List IRI} {o oS L LS : Ontology} {rules : List SWRLRule}
    (hL : LowerExact G (LowerScope bounded) N o rules L) (hLS : LowerExact G' S' NS oS rules LS)
    (hv : SummaryValid f o rules) (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ oS)
    (hN : ∀ a ∈ N, f a ∈ NS) : SummaryTransfer f G L LS where
  sat := lowered_abstract_sat hL hLS hv hcov hN
  sub := fun ha hb => lowered_abstract_entails hL hLS hv hcov hN (.sub ha hb) fun _ => rfl
  inst := fun hc => lowered_abstract_entails hL hLS hv hcov hN (.inst hc) fun _ => rfl

theorem lowered_propTransfer {f : IRI → IRI} {G G' : IRI → Prop} {S' : Axiom → Prop}
    {N NS : List IRI} {o oS L LS : Ontology} {rules : List SWRLRule}
    (hL : LowerExact G (LowerScope false) N o rules L) (hLS : LowerExact G' S' NS oS rules LS)
    (hv : SummaryValid f o rules) (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ oS)
    (hN : ∀ a ∈ N, f a ∈ NS) : SummaryPropTransfer f L LS where
  same := lowered_abstract_entails hL hLS hv hcov hN .same fun h => nomatch h
  subObj := lowered_abstract_entails hL hLS hv hcov hN .subObj fun h => nomatch h
  obj := lowered_abstract_entails hL hLS hv hcov hN .obj fun h => nomatch h
  dat := lowered_abstract_entails hL hLS hv hcov hN .dat fun h => nomatch h

theorem solveRuleSummary_spec {o : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {boundedOnly needExact enforceRatio : Bool} {namedClasses : List IRI} {w : Nat}
    {strategy : Strategy} {n : Nat} {part : SummaryPartition} {s : RuleSummary}
    (h : solveRuleSummary o decls rules boundedOnly needExact enforceRatio namedClasses w strategy
      n part = some s) :
    SummaryValid s.part.apply o rules ∧
    (∀ a ∈ SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls), s.part.apply a ∈
      SWRL.collectNamedIndividuals (ABoxAbstraction.abstractOntologyDedup s.part.apply o) rules
        (SWRL.declaredInds s.decls)) ∧
    (needExact = true → LowerExact (NotGuard s.guard?) (LowerScope s.bounded)
      (SWRL.collectNamedIndividuals (ABoxAbstraction.abstractOntologyDedup s.part.apply o) rules
        (SWRL.declaredInds s.decls))
      (ABoxAbstraction.abstractOntologyDedup s.part.apply o) rules s.ont) ∧
    HierarchyCorrect realDatatypeMap s.ont namedClasses s.hier ∧
    s.hier.consistent = true ∧
    (∀ e ∈ s.real.entries, ∀ c, c ∈ e.allTypes ↔ c ∈ collectOutputClasses s.ont s.decls s.guard? ∧
      Entails realDatatypeMap s.ont [.classAssertion (.named c) (.named e.individual)]) ∧
    s.real.individuals = Classification.collectNamedIndividuals s.ont s.decls := by
  induction n generalizing part with
  | zero => simp [solveRuleSummary] at h
  | succ n ih =>
    unfold solveRuleSummary at h
    simp only [Observability.timed_eq] at h
    split at h; · cases h
    split at h; · cases h
    rename_i hval
    split at h; · cases h
    rename_i hnames
    split at h; · cases h
    rename_i LS prov gS? bS hlow
    split at h; · cases h
    rename_i hex
    split at h; · cases h
    rename_i hierS hcls
    split at h
    · split at h
      · exact ih h
      · cases h
      · cases h
    rename_i hcon
    split at h; · cases h
    rename_i realS hreal
    split at h
    case isFalse => cases h
    rename_i hrc
    simp only [Option.some.injEq] at h
    subst h
    have hA := RealAgree.universal LS
    have hh := classifyOntologyFastWithModelRuntime_correct hA (fun _ hm => by cases hm) hcls
    simp only [Option.getD_some] at hh
    have hr := realizeFromHierarchyWithModelRuntime_correct hA hh (fun _ hm => by cases hm)
      (fun _ hp => by cases hp) hreal
    refine ⟨ABoxAbstraction.checkSummaryValid_sound (by simpa using hval), fun a ha => ?_,
      fun hn => ?_, hh, by simpa using hcon, fun e he => ((hr.2 hrc).2.1 e he).2.1,
      realizeFromHierarchyWithModelRuntime_individuals hreal⟩
    · simp only [Bool.not_eq_true', Bool.not_eq_false] at hnames
      exact ABoxAbstraction.mem_of_contains_foldl_insert (List.all_eq_true.mp hnames a ha)
    · subst hn
      exact lowerForServices_exact hlow (by simpa using hex)

theorem directTypes_exact {o : Ontology} {NC : List IRI} {hier : ClassHierarchy}
    (hH : HierarchyCorrect realDatatypeMap o NC hier) (hc : hier.consistent = true)
    {all direct : List IRI} (hall : ∀ c ∈ all, c ∈ NC)
    (hd : direct = computeDirectTypesFast all (Classifiers.setOfPairs hier.subsumptions)) :
    ∀ c, c ∈ direct ↔ c ∈ all ∧ ∀ d ∈ all,
      Entails realDatatypeMap o [.subClassOf (.named d) (.named c)] →
      Entails realDatatypeMap o [.subClassOf (.named c) (.named d)] := by
  intro c
  have hs := (hH.2 hc).2.2
  rw [hd, mem_computeDirectTypesFast]
  refine and_congr_right fun hca => forall_congr' fun d => imp_congr_right fun hda => ?_
  rw [hs, hs]
  simp [hall c hca, hall d hda]

theorem ruleSandwich_spec {o L : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {prov : List (Axiom × SWRLRule)} {guard? : Option IRI} {boundedOnly bounded : Bool} {w : Nat}
    {strategy : Strategy} {minInds maxRounds : Nat} {s : RuleSummary} {hier : ClassHierarchy}
    {real : RealizationResult} {idx : ModuleExtraction.LocalityIndex} {ego? : Option ABoxEgoIndex}
    (hlow : lowerForServices o decls rules boundedOnly = .ok (L, prov, guard?, bounded))
    (hx : loweringExact o rules guard? bounded = true)
    (h : ruleSandwich o decls rules L guard? boundedOnly bounded w strategy minInds maxRounds =
      some (s, hier, real, idx, ego?)) :
    (bounded = false → SummaryPropTransfer s.part.apply L s.ont) ∧
    HierarchyCorrect realDatatypeMap s.ont (collectOutputClasses L decls guard?) s.hier ∧
    s.hier.consistent = true ∧
    s.real.individuals = Classification.collectNamedIndividuals s.ont s.decls ∧
    EgoOK L ego? ∧
    HierarchyCorrect realDatatypeMap L (collectOutputClasses L decls guard?) hier ∧
    real.consistent = true ∧
    RealizeExactO L (collectOutputClasses L decls guard?)
      (Classification.collectNamedIndividuals L decls) real := by
  unfold ruleSandwich at h
  simp only [Observability.timed_eq] at h
  split at h; · cases h
  obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tboxHier, htb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hier', hcls, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨real', hreal, h⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rw [hx] at hs
  obtain ⟨hv, hN, hLS, hhS, hcS, hRS, hIS⟩ := solveRuleSummary_spec hs
  have hL := lowerForServices_exact hlow hx
  have hcov : ∀ ax ∈ o, abstractAxiom s'.part.apply ax ∈
      ABoxAbstraction.abstractOntologyDedup s'.part.apply o :=
    fun _ => ABoxAbstraction.mem_abstractOntologyDedup
  have hT := lowered_transfer hL (hLS rfl) hv hcov hN
  have hNG : ∀ c ∈ collectOutputClasses L decls guard?, NotGuard guard? c := by
    intro c hc g hg
    subst hg
    simpa using (List.mem_filter.mp hc).2
  have hhT := classifyOntologyFastWithModelRuntime_correct
    (RealAgree.universal (ABoxAbstraction.tboxOf o)) (fun _ hm => by cases hm) htb
  simp only [Option.getD_some] at hhT
  have hG0 : NotGuard guard? nothing := by
    intro g hg he
    subst hg
    cases hemp : rules.isEmpty with
    | true =>
      have hr := List.isEmpty_iff.mp hemp
      subst hr
      simp [lowerForServices, SWRL.lowerRulesGuarded, pure, Except.pure] at hlow
    | false =>
      cases bounded with
      | true =>
        have : (some g : Option IRI) = none := by
          unfold lowerForServices at hlow
          dsimp only at hlow
          repeat' split at hlow
          all_goals simp_all
        cases this
      | false =>
        simp only [loweringExact, hemp, Bool.false_or, Option.all_some, Bool.and_eq_true] at hx
        exact (SWRL.guardFresh_spec hx.2).2.1 he.symm
  have hH := ABoxAbstraction.classifyFromSummary_correct hT hNG hG0
    (fun ax hax => hL.base ax (ABoxAbstraction.tboxOf_sub o hax)) hhS hhT hcls
  have hEgo : EgoOK L (if (Classification.collectNamedIndividuals L decls).length ≥ 32 then
      some (ABoxEgoIndex.build L) else none) := by
    split
    · exact egoSound_build L
    · trivial
  have hR := ABoxAbstraction.realizeFromSummary_correct (RealAgree.universal L) hEgo hT hNG hH
    (fun _ => hRS) (fun c hc => ABoxAbstraction.mem_of_contains_foldl_insert hc) hreal
  have hI := ABoxAbstraction.realizeFromSummary_inds_mem hreal
  have hcH : hier'.consistent = true := by
    cases hc : hier'.consistent with
    | true => rfl
    | false => exact absurd hR.2.1 (hH.1 hc)
  refine ⟨fun hb => ?_, hhS, hcS, hIS, hEgo, hH, hR.1, fun hf => ?_, fun _ => ⟨hR.2.1, hI.1, fun e he => ?_, hI.2⟩⟩
  · subst hb; exact lowered_propTransfer hL (hLS rfl) hv hcov hN
  · rw [hR.1] at hf; cases hf
  · obtain ⟨h1, h2, -⟩ := hR.2.2 e he
    exact ⟨h1, h2, directTypes_exact hH hcH (fun c hc => ((h2 c).mp hc).1)
      (ABoxAbstraction.realizeFromSummary_direct hreal e he)⟩

theorem realizeOntologyFastRuntime_exact {o : Ontology} {decls : List EntityDecl} {w : Nat}
    {aux? : Option IRI} {r : RealizationResult}
    (h : realizeOntologyFastRuntime o decls w aux? = some r) :
    RealizeExactO o (collectOutputClasses o decls aux?)
      (Classification.collectNamedIndividuals o decls) r := by
  unfold realizeOntologyFastRuntime at h
  dsimp only at h
  obtain ⟨hier, hcls, hreal⟩ := Option.bind_eq_some_iff.mp h
  have hA := RealAgree.universal o
  have hm : ∀ m, (proposeVerifiedModel o).map Prod.fst = some m → ModelOf o m := by
    intro m hm
    obtain ⟨⟨m', q⟩, hq, he⟩ := Option.map_eq_some_iff.mp hm
    cases he
    exact proposeVerifiedModel_modelOf hq
  have hp : ∀ p, (proposeVerifiedModel o).map Prod.snd = some p →
      ∃ defs, Normalize.normalizeWithDefs o = some (defs, p) := by
    intro p hp
    obtain ⟨⟨m', q⟩, hq, he⟩ := Option.map_eq_some_iff.mp hp
    cases he
    exact proposeVerifiedModel_normalize hq
  have hh := classifyOntologyFastWithModelRuntime_correct hA hm hcls
  simp only [Option.getD_none] at hh
  have hR := realizeFromHierarchyWithModelRuntime_correct hA hh hm hp hreal
  refine ⟨hR.1, fun hc => ⟨(hR.2 hc).1, realizeFromHierarchyWithModelRuntime_individuals hreal,
    fun e he => ?_, (hR.2 hc).2.2⟩⟩
  obtain ⟨h1, h2, -⟩ := (hR.2 hc).2.1 e he
  have hcH : hier.consistent = true := by
    cases hcc : hier.consistent with
    | true => rfl
    | false => exact absurd (hR.2 hc).1 (hh.1 hcc)
  exact ⟨h1, h2, directTypes_exact hh hcH (fun c hc => ((h2 c).mp hc).1)
    (realizeFromHierarchyWithModelRuntime_direct hreal e he)⟩

/-- The rule-free abstraction route, direct types included. -/
theorem realizeWithAbstractionRuntime_exact {o : Ontology} {decls : List EntityDecl} {w : Nat}
    {aux : Option IRI} {strategy : Strategy} {minInds maxRounds : Nat} {r : RealizationResult}
    (h : ABoxAbstraction.realizeWithAbstractionRuntime o decls w aux strategy minInds maxRounds =
      some r) :
    RealizeExactO o (collectOutputClasses o decls aux)
      (Classification.collectNamedIndividuals o decls) r := by
  have hR := ABoxAbstraction.realizeWithAbstractionRuntime_correct h
  obtain ⟨hier, part, realS, cls, idx, hH, hreal⟩ :=
    ABoxAbstraction.realizeWithAbstractionRuntime_parts h
  have hI := ABoxAbstraction.realizeFromSummary_inds_mem hreal
  have hcH : hier.consistent = true := by
    cases hcc : hier.consistent with
    | true => rfl
    | false => exact absurd hR.2.1 (hH.1 hcc)
  refine ⟨fun hf => ?_, fun _ => ⟨hR.2.1, hI.1, fun e he => ?_, hI.2⟩⟩
  · rw [hR.1] at hf; cases hf
  · obtain ⟨h1, h2, -⟩ := hR.2.2 e he
    exact ⟨h1, h2, directTypes_exact hH hcH (fun c hc => ((h2 c).mp hc).1)
      (ABoxAbstraction.realizeFromSummary_direct hreal e he)⟩

/-- **Realization with DL-safe rules is exact**, on every route of `realizeLowered`: the verdict,
    every type of every individual, and the direct types are those of the original ontology with
    its rules, under the official semantics. -/
theorem realizeLowered_correct {o L : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {prov : List (Axiom × SWRLRule)} {guard? : Option IRI} {boundedOnly bounded : Bool} {w : Nat}
    {strategy : Strategy} {minInds : Nat} {r : RealizationResult}
    (hlow : lowerForServices o decls rules boundedOnly = .ok (L, prov, guard?, bounded))
    (hx : loweringExact o rules guard? bounded = true)
    (h : realizeLowered o decls rules L guard? boundedOnly bounded w strategy minInds = some r) :
    let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
    RealizeExact (SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules)
      (fun c a => EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.classAssertion (.named c) (.named a)])
      (fun a b => EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.subClassOf (.named a) (.named b)])
      (collectOutputClasses L decls guard?) (Classification.collectNamedIndividuals L decls) r := by
  intro N
  have hL := lowerForServices_exact hlow hx
  have hO : RealizeExactO L (collectOutputClasses L decls guard?)
      (Classification.collectNamedIndividuals L decls) r := by
    unfold realizeLowered at h
    dsimp only at h
    split at h
    · rename_i r' habs
      cases h
      split at habs
      · exact realizeWithAbstractionRuntime_exact habs
      · obtain ⟨⟨s, hier, real, idx, ego?⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp habs
        exact (ruleSandwich_spec hlow hx hs).2.2.2.2.2.2.2
    · exact realizeOntologyFastRuntime_exact h
  have hNG : ∀ c ∈ collectOutputClasses L decls guard?, NotGuard guard? c := by
    intro c hc g hg
    subst hg
    simpa using (List.mem_filter.mp hc).2
  refine ⟨fun hc hs => hO.1 hc (hL.sat.mpr hs), fun hc => ?_⟩
  obtain ⟨hs, hi, he, hcov⟩ := hO.2 hc
  refine ⟨hL.sat.mp hs, hi, fun e hem => ?_, hcov⟩
  obtain ⟨h1, h2, h3⟩ := he e hem
  refine ⟨h1, fun c => ?_, fun c => ?_⟩
  · rw [h2]
    exact and_congr_right fun hcN =>
      ⟨hL.sound _ (.inst (hNG c hcN)) fun _ => rfl, hL.complete _ (.inst trivial)⟩
  · rw [h3]
    refine and_congr_right fun hca => forall_congr' fun d => imp_congr_right fun hda => ?_
    have hcN := hNG c ((h2 c).mp hca).1
    have hdN := hNG d ((h2 d).mp hda).1
    have key : ∀ {a b}, NotGuard guard? a → NotGuard guard? b →
        (Entails realDatatypeMap L [.subClassOf (.named a) (.named b)] ↔
          EntailsWithRules realDatatypeMap realBuiltinSem N o rules
            [.subClassOf (.named a) (.named b)]) := fun ha hb =>
      ⟨hL.sound _ (.sub ha hb) fun _ => rfl, hL.complete _ (.sub trivial trivial)⟩
    exact imp_congr (key hdN hcN) (key hcN hdN)

/-- `realizeLowered` covers every named class (other than the guard) and every named individual of
    the original ontology and its declarations. -/
theorem realizeLowered_signature {o L : Ontology} {decls : List EntityDecl}
    {rules : List SWRLRule} {prov : List (Axiom × SWRLRule)} {guard? : Option IRI}
    {boundedOnly bounded : Bool}
    (hlow : lowerForServices o decls rules boundedOnly = .ok (L, prov, guard?, bounded))
    (hx : loweringExact o rules guard? bounded = true) :
    (∀ c ∈ collectNamedClasses o decls, NotGuard guard? c → c ∈ collectOutputClasses L decls guard?) ∧
    ∀ a ∈ Classification.collectNamedIndividuals o decls,
      a ∈ Classification.collectNamedIndividuals L decls := by
  have hb := (lowerForServices_exact hlow hx).base
  refine ⟨fun c hc hg => ?_, fun a ha => ?_⟩
  · have hc' : c ∈ collectNamedClasses L decls := by
      rw [mem_collectNamedClasses] at hc ⊢
      exact ⟨hc.1, hc.2.imp (fun ⟨x, hx, h⟩ => ⟨x, hb x hx, h⟩) id⟩
    unfold collectOutputClasses
    cases hgd : guard? with
    | none => exact hc'
    | some g => exact List.mem_filter.mpr ⟨hc', by simpa using hg g hgd⟩
  · unfold Classification.collectNamedIndividuals at ha ⊢
    rw [mem_dedupIRIs_iff, List.mem_append, List.mem_flatMap] at ha ⊢
    exact ha.imp (fun ⟨x, hx, h⟩ => ⟨x, hb x hx, h⟩) id

/-! ## 5. Materialization -/

/-- The runtime passes, given the verified model they expect, write every entailed inclusion
    between the object properties `props` and, in one direction, every entailed equality between
    the individuals `inds`. -/
theorem materializeExtraRuntime_core {o : Ontology} {decls : List EntityDecl} {props inds : List IRI}
    {hier : ClassHierarchy} {opts : MaterializeOptions} {w : Nat} {L : List Axiom}
    (hsat : Satisfiable realDatatypeMap o)
    (h : materializeExtraRuntime o decls props inds hier opts (proposeVerifiedModel o) w = some L) :
    (opts.includeSubObjectProperties = true →
      (∀ p ∈ props, p ≠ topObjectProperty ∧ p ≠ bottomObjectProperty) →
      ∀ r s, r ∈ props → s ∈ props → r ≠ s →
        Entails realDatatypeMap o [.subObjectProperty (.named r) (.named s)] →
        Axiom.subObjectProperty (.named r) (.named s) ∈ L) ∧
    (opts.includeSameIndividuals = true → ∀ a b, a ∈ inds → b ∈ inds → a ≠ b →
      Entails realDatatypeMap o [.sameIndividuals [.named a, .named b]] →
      Axiom.sameIndividuals [.named a, .named b] ∈ L ∨
        Axiom.sameIndividuals [.named b, .named a] ∈ L) := by
  have hTc : TctxCovers o (extraTctx o (proposeVerifiedModel o)) := by
    unfold extraTctx
    cases proposeVerifiedModel o with
    | none => exact tctxCovers_none o
    | some mp => exact tctxCovers_build
  have hMi : MidxModel o (extraMidx (proposeVerifiedModel o)) := by
    intro m p mi hmi
    unfold extraMidx at hmi
    obtain ⟨⟨m', q⟩, hq, he⟩ := Option.map_eq_some_iff.mp hmi
    cases he
    exact ⟨proposeVerifiedModel_modelOf hq, rfl⟩
  unfold materializeExtraRuntime at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨sub, hsub, obj, -, same, hsame, dat, -, rfl⟩ := h
  refine ⟨fun hi hp r s hr hs hne he => ?_, fun hi a b ha hb hne he => ?_⟩
  · unfold optPart at hsub
    simp only [hi, ↓reduceIte] at hsub
    have := materializeSubProps_complete ((satisfiable_real_iff_all o).mpr hsat) hTc hMi hp hsub
      r s hr hs hne he
    simp [this]
  · unfold optPart at hsame
    simp only [hi, ↓reduceIte] at hsame
    rcases materializeSameInds_complete hMi hsame a b ha hb hne he with h | h
    · exact .inl (by simp [h])
    · exact .inr (by simp [h])

theorem extraUpper_of_runtime {L : Ontology} {decls : List EntityDecl} {s : RuleSummary}
    {opts : MaterializeOptions} {w : Nat} {axs? : Option (List Axiom)}
    (hX : SummaryPropTransfer s.part.apply L s.ont) (hsat : Satisfiable realDatatypeMap s.ont)
    (hI : s.real.individuals = Classification.collectNamedIndividuals s.ont s.decls)
    (h : summaryExtraRuntime L decls s opts w = some axs?)
    (hneed : (opts.includeSubObjectProperties || opts.includeObjectPropertyAssertions ||
      opts.includeSameIndividuals || opts.includeDataPropertyAssertions) = true) :
    ∃ axs, axs? = some axs ∧ ABoxAbstraction.ExtraUpper L decls s.part opts axs false := by
  unfold summaryExtraRuntime at h
  simp only [Observability.timed_eq, hneed, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h; · cases h
  rename_i hps
  obtain ⟨hInds, hProps, -⟩ := ABoxAbstraction.checkPartitionAndSig_sound (by simpa using hps)
  obtain ⟨extra, hex, h⟩ := Option.map_eq_some_iff.mp h
  have hC := materializeExtraRuntime_core hsat hex
  refine ⟨_, h.symm, ⟨fun a ha => (hInds a ha).2, fun hi r t hr ht hne he => ?_,
    fun hi a b ha hb hne he => ?_, (fun hf => nomatch hf), (fun hf => nomatch hf)⟩⟩
  · have := hC.1 hi (fun p hp => by
        simp only [hi, Bool.true_or, ↓reduceIte] at hp
        exact collectNamedObjectProperties_ne hp) r t
      (by simpa [hi] using hProps r hr) (by simpa [hi] using hProps t ht) hne (hX.subObj he)
    simp [this]
  · rcases hC.2 hi _ _ (hI ▸ (hInds a ha).1) (hI ▸ (hInds b hb).1) hne (hX.same he) with h | h
    · simp [h]
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_filterMap.mpr ⟨_, h, rfl⟩))

/-- **Soundness**: the answer is consistent, `L` is satisfiable and entails every written axiom. -/
theorem materializeRuleSummary_sound {o L : Ontology} {decls : List EntityDecl}
    {rules : List SWRLRule} {prov : List (Axiom × SWRLRule)} {guard? : Option IRI}
    {boundedOnly bounded : Bool} {opts : MaterializeOptions} {w : Nat} {strategy : Strategy}
    {minInds : Nat} {res : MaterializeResult}
    (hlow : lowerForServices o decls rules boundedOnly = .ok (L, prov, guard?, bounded))
    (hx : loweringExact o rules guard? bounded = true)
    (h : materializeRuleSummary o decls rules L guard? boundedOnly bounded opts w strategy
      minInds = some res) :
    res.consistent = true ∧ Satisfiable realDatatypeMap L ∧
      ∀ ax ∈ res.inferredAxioms, Inferred L ax := by
  unfold materializeRuleSummary at h
  obtain ⟨⟨s, hier, real, idx, ego?⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨-, -, -, -, hEgo, hH, hc, hR⟩ := ruleSandwich_spec hlow hx hs
  have key : ∀ {axs : Option (List Axiom)} {flag : Bool},
      ABoxAbstraction.materializeFromSummary L decls s.part hier real axs opts w (some idx) ego?
        flag = some res → _ := fun h =>
    ABoxAbstraction.materializeFromSummary_sound hEgo hH (fun _ e he =>
      ⟨((hR.2 hc).2.2.1 e he).2.1, fun c hd => (((hR.2 hc).2.2.1 e he).2.2 c |>.mp hd).1⟩) h
  dsimp only at h
  split at h
  · rename_i r hr
    cases h
    obtain ⟨axs, -, hr⟩ := Option.bind_eq_some_iff.mp hr
    exact key hr
  · obtain ⟨axs, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact key h

/-- **Completeness**: every requested subsumption, type, property inclusion and equality that `L`
    entails is written, and every property assertion when `assertionsComplete` is set. -/
theorem materializeRuleSummary_complete {o L : Ontology} {decls : List EntityDecl}
    {rules : List SWRLRule} {prov : List (Axiom × SWRLRule)} {guard? : Option IRI}
    {boundedOnly : Bool} {opts : MaterializeOptions} {w : Nat} {strategy : Strategy}
    {minInds : Nat} {res : MaterializeResult}
    (hlow : lowerForServices o decls rules boundedOnly = .ok (L, prov, guard?, false))
    (hx : loweringExact o rules guard? false = true)
    (h : materializeRuleSummary o decls rules L guard? boundedOnly false opts w strategy
      minInds = some res) :
    ABoxAbstraction.MatComplete L decls opts guard? res.assertionsComplete res := by
  unfold materializeRuleSummary at h
  obtain ⟨⟨s, hier, real, idx, ego?⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hP, hhS, hcS, hIS, -, hH, hc, hR⟩ := ruleSandwich_spec hlow hx hs
  obtain ⟨-, hI, he, hcov⟩ := hR.2 hc
  dsimp only at h
  split at h
  · rename_i r hr
    cases h
    obtain ⟨axs, haxs, hr⟩ := Option.bind_eq_some_iff.mp hr
    have := ABoxAbstraction.materializeFromSummary_complete hH (fun e hem => (he e hem).2.1) hI hcov
      (ABoxAbstraction.extraUpper_of_core (hP rfl) haxs) hr
    rw [this.2.1]; exact this.2.2
  · obtain ⟨axs, haxs, h⟩ := Option.bind_eq_some_iff.mp h
    have := ABoxAbstraction.materializeFromSummary_complete hH (fun e hem => (he e hem).2.1) hI hcov
      (extraUpper_of_runtime (hP rfl) (hhS.2 hcS).1 hIS haxs) h
    rw [this.2.1]; exact this.2.2

end Sabrina.OWL2.Materialize
