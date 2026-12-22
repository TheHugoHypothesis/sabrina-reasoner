import Sabrina.Services.Rules.SWRLReduction.RuleClassify
import Sabrina.Strategy.Pipeline.FastRuntimeSound
import Sabrina.Procedures.Classification.Taxonomy

/-!
# Rule-aware classification is exact under the official semantics

On inputs with `real_semantics_certified` (`classifyCert`), every hierarchy the checked
classifier (`classifyWithRulesAt true`) returns for an output signature `NC` is exact for the
ontology with its DL-safe rules under `realDatatypeMap` and `realBuiltinSem`
(`classifyWithRulesAt_correct`, `HierarchyCorrectR`); so is every answer `classifyWithRulesV`
reports verified (`classifyWithRulesV_correct`), and every verified verdict of
`entailsWithRulesClassify` (`entailsWithRulesClassify_sound`).
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.ALC (InclusionVerdict)

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.Classification (ClassHierarchy HierarchyCorrect)

/-! ## 1. The specification -/

/-- A hierarchy over the classes `NC` is exact for `o` with `rules` under the official semantics:
    the consistency verdict, the unsatisfiable classes and the subsumptions. -/
def HierarchyCorrectR (N : List IRI) (o : Ontology) (rules : List SWRLRule) (NC : List IRI)
    (h : ClassHierarchy) : Prop :=
  (h.consistent = false → ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules) ∧
  (h.consistent = true →
    SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules ∧
    (∀ c, c ∈ h.unsatisfiable ↔
      c ∈ NC ∧ EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.subClassOf (.named c) (.named nothing)]) ∧
    (∀ a b, (a, b) ∈ h.subsumptions ↔
      a ∈ NC ∧ b ∈ NC ∧ EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.subClassOf (.named a) (.named b)]))

/-- The answer printed for a hierarchy that is exact for `o` with `rules`. -/
theorem HierarchyCorrectR.answer {N : List IRI} {o : Ontology} {rules : List SWRLRule}
    {NC : List IRI} {h : ClassHierarchy} {nw : Nat} (hc : HierarchyCorrectR N o rules NC h) :
    Classification.AnswerCorrect (SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules) NC
      (fun c => EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.subClassOf (.named c) (.named nothing)])
      (fun a b => EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.subClassOf (.named a) (.named b)]) (h.answer (fun _ => NC) nw) := by
  have htrans : ∀ a b c : IRI,
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules [.subClassOf (.named a) (.named b)] →
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules [.subClassOf (.named b) (.named c)] →
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.subClassOf (.named a) (.named c)] := by
    intro a b c h1 h2 i hm
    obtain ⟨s1, h1⟩ := h1 i hm
    obtain ⟨s2, h2⟩ := h2 i hm
    refine ⟨s1, fun q hq => ?_⟩
    rw [List.mem_singleton.mp hq]
    exact fun x hx => h2 _ (List.mem_singleton_self _) x (h1 _ (List.mem_singleton_self _) x hx)
  refine Classification.answer_correct hc.1 hc.2 (fun a i hm => ?_) htrans
    (fun a b => htrans a b nothing)
  obtain ⟨s, _⟩ := hm
  refine ⟨s, fun q hq => ?_⟩
  rw [List.mem_singleton.mp hq]
  exact fun _ h => h

theorem negate_named_sub (a b : IRI) :
    negateQueryAxiom (.subClassOf (.named a) (.named b)) = some (subWitness a b) := by
  simp [negateQueryAxiom, hasNoAnonIndsClassExpr]

theorem satisfiable_append_comm {dm : DatatypeMap} {a b : Ontology} :
    Satisfiable dm (a ++ b) ↔ Satisfiable dm (b ++ a) := by
  have key : ∀ a b : Ontology, Satisfiable dm (a ++ b) → Satisfiable dm (b ++ a) := by
    rintro a b ⟨i, assign, h⟩
    exact ⟨i, assign, fun ax hax => h ax (by
      rcases List.mem_append.mp hax with hx | hx
      · exact List.mem_append_right _ hx
      · exact List.mem_append_left _ hx)⟩
  exact ⟨key a b, key b a⟩

/-- The extra axioms the transfer needs: none, or one `a ⋢ b` witness over the output classes
    (with `owl:Nothing` for unsatisfiability). -/
def TransferExtra (NC : List IRI) (extra : List Axiom) : Prop :=
  extra = [] ∨ ∃ a b, extra = [subWitness a b] ∧ a ∈ NC ∧ (b ∈ NC ∨ b = nothing)

theorem entailsR_iff_of_exact {N : List IRI} {o L : Ontology} {rules : List SWRLRule}
    {NC : List IRI} {a b : IRI} (ha : a ∈ NC) (hb : b ∈ NC ∨ b = nothing)
    (hx : ∀ extra, TransferExtra NC extra →
      (SatisfiableWithRules realDatatypeMap realBuiltinSem N (extra ++ o) rules ↔
        Satisfiable realDatatypeMap (L ++ extra))) :
    Entails realDatatypeMap L [.subClassOf (.named a) (.named b)] ↔
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.subClassOf (.named a) (.named b)] := by
  have h1 := counterexample_satWithRules_iff realBuiltinSem N o rules (negate_named_sub a b)
  have h2 := counterexample_sat_iff (dm := realDatatypeMap) L (negate_named_sub a b)
  have h3 := hx [subWitness a b] (.inr ⟨a, b, rfl, ha, hb⟩)
  have h4 : Satisfiable realDatatypeMap (L ++ [subWitness a b]) ↔
      Satisfiable realDatatypeMap (subWitness a b :: L) := satisfiable_append_comm
  constructor
  · intro he
    exact Classical.byContradiction fun hn => (h2.mp (h4.mp (h3.mp (h1.mpr hn)))) he
  · intro he
    exact Classical.byContradiction fun hn => (h1.mp (h3.mpr (h4.mpr (h2.mpr hn)))) he

/-- A hierarchy exact for `L` is exact for `o` with `rules` when `L` and `o` with `rules` agree on
    consistency with every transfer extra. -/
theorem hierarchyCorrectR_of_exact {N : List IRI} {o L : Ontology} {rules : List SWRLRule}
    {NC : List IRI} {h : ClassHierarchy}
    (hx : ∀ extra, TransferExtra NC extra →
      (SatisfiableWithRules realDatatypeMap realBuiltinSem N (extra ++ o) rules ↔
        Satisfiable realDatatypeMap (L ++ extra)))
    (hc : HierarchyCorrect realDatatypeMap L NC h) : HierarchyCorrectR N o rules NC h := by
  have h0 := hx [] (.inl rfl)
  simp only [List.nil_append, List.append_nil] at h0
  obtain ⟨hinc, hcons⟩ := hc
  refine ⟨fun hf hs => hinc hf (h0.mp hs), fun ht => ?_⟩
  obtain ⟨hsat, hunsat, hsub⟩ := hcons ht
  refine ⟨h0.mpr hsat, fun c => ?_, fun a b => ?_⟩
  · rw [hunsat c]
    constructor
    · rintro ⟨hc, he⟩; exact ⟨hc, (entailsR_iff_of_exact hc (.inr rfl) hx).mp he⟩
    · rintro ⟨hc, he⟩; exact ⟨hc, (entailsR_iff_of_exact hc (.inr rfl) hx).mpr he⟩
  · rw [hsub a b]
    constructor
    · rintro ⟨ha, hb, he⟩; exact ⟨ha, hb, (entailsR_iff_of_exact ha (.inl hb) hx).mp he⟩
    · rintro ⟨ha, hb, he⟩; exact ⟨ha, hb, (entailsR_iff_of_exact ha (.inl hb) hx).mpr he⟩

/-- A hierarchy exact for `L` is exact for `o` with `rules` when they agree on consistency and on
    the named subsumptions over `NC` (and unsatisfiability). -/
theorem hierarchyCorrectR_of_iffs {N : List IRI} {o L : Ontology} {rules : List SWRLRule}
    {NC : List IRI} {h : ClassHierarchy}
    (hs : SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules ↔
      Satisfiable realDatatypeMap L)
    (he : ∀ a b, a ∈ NC → (b ∈ NC ∨ b = nothing) →
      (Entails realDatatypeMap L [.subClassOf (.named a) (.named b)] ↔
        EntailsWithRules realDatatypeMap realBuiltinSem N o rules
          [.subClassOf (.named a) (.named b)]))
    (hc : HierarchyCorrect realDatatypeMap L NC h) : HierarchyCorrectR N o rules NC h := by
  obtain ⟨hinc, hcons⟩ := hc
  refine ⟨fun hf hsat => hinc hf (hs.mp hsat), fun ht => ?_⟩
  obtain ⟨hsat, hunsat, hsub⟩ := hcons ht
  refine ⟨hs.mpr hsat, fun c => ?_, fun a b => ?_⟩
  · rw [hunsat c]
    constructor
    · rintro ⟨hc, he'⟩; exact ⟨hc, (he c nothing hc (.inr rfl)).mp he'⟩
    · rintro ⟨hc, he'⟩; exact ⟨hc, (he c nothing hc (.inr rfl)).mpr he'⟩
  · rw [hsub a b]
    constructor
    · rintro ⟨ha, hb, he'⟩; exact ⟨ha, hb, (he a b ha (.inl hb)).mp he'⟩
    · rintro ⟨ha, hb, he'⟩; exact ⟨ha, hb, (he a b ha (.inl hb)).mpr he'⟩

/-! ## 2. The inconsistent-base shortcut and the bounded-successor reduction -/

theorem shortcut_correct {N : List IRI} {o : Ontology} {rules : List SWRLRule} {NC : List IRI}
    (ho : o.realFree = true) (h : Classifiers.isOntologyInconsistentBySat o = true)
    (cls : List IRI) :
    HierarchyCorrectR N o rules NC
      { consistent := false, classes := cls, unsatisfiable := cls, subsumptions := [],
        equivalences := [], directParents := [] } := by
  refine ⟨fun _ => unsatisfiable_withRules_of_base realBuiltinSem ?_, fun hf => by cases hf⟩
  exact fun hs => Classifiers.isOntologyInconsistentBySat_unsat h ((satisfiable_real_iff ho).mpr hs)

theorem bounded_correct {N : List IRI} {o : Ontology} {rules : List SWRLRule} {NC : List IRI}
    {plan : ValueBounds.BoundedInput} {lowered : Ontology} {h : ClassHierarchy}
    (hb : ValueBounds.lowerBounded o rules N = some (plan, lowered))
    (hc : HierarchyCorrect realDatatypeMap lowered NC h) :
    HierarchyCorrectR N o rules NC h :=
  hierarchyCorrectR_of_iffs (ValueBounds.lowerBounded_sat_iff hb).symm
    (fun a b _ _ => ValueBounds.lowerBounded_subsumption_iff hb a b) hc

/-! ## 3. Guarded lowering -/

section Lowering

theorem satR_of_interp {dm : DatatypeMap} {bSem : BuiltinSemantics dm} {N : List IRI}
    {o : Ontology} {rules : List SWRLRule} (j : Interpretation dm) (hs : satisfies j o)
    (hr : ∀ r ∈ rules, satisfiesDLSafeRule bSem N j r) :
    SatisfiableWithRules dm bSem N o rules :=
  ⟨j, fun d l => j.individuals (.anonymous d l),
    by rw [Interpretation.withAnonymous_self']; exact hs,
    by rw [Interpretation.withAnonymous_self']; exact hr⟩

theorem sat_of_interp {dm : DatatypeMap} {o : Ontology} (j : Interpretation dm)
    (hs : satisfies j o) : Satisfiable dm o :=
  ⟨j, fun d l => j.individuals (.anonymous d l),
    by rw [Interpretation.withAnonymous_self']; exact hs⟩

/-- The guard expression of a lowering: the guard class, or the nominal over the individuals. -/
def guardExprOf (N : List IRI) : Option IRI → ClassExpr
  | some g => .named g
  | none => .oneOf (N.map Individual.named)

theorem guardExact_oneOf {dm : DatatypeMap} (N : List IRI) (j : Interpretation dm) :
    GuardExact N j (.oneOf (N.map Individual.named)) := by
  intro x
  simp only [classHolds, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

/-- Interpreting a fresh guard class as the named individuals keeps every axiom and rule without
    it, and makes the guard exact. -/
theorem guard_ext (N : List IRI) (j : Interpretation realDatatypeMap) {g : IRI}
    (hT : g ≠ thing) (hN : g ≠ nothing) :
    ∃ j' : Interpretation realDatatypeMap,
      (∀ ax, axiomHasClass g ax = false → (axiomHolds j' ax ↔ axiomHolds j ax)) ∧
      (∀ r, ruleHasClass g r = false →
        (satisfiesDLSafeRule realBuiltinSem N j' r ↔ satisfiesDLSafeRule realBuiltinSem N j r)) ∧
      GuardExact N j' (.named g) := by
  let ext : j.Object → Prop := fun x => ∃ a ∈ N, x = j.individuals (.named a)
  refine ⟨withClassExt j g hT hN ext, fun ax hax => axiomHolds_withClassExt_of_unused j hT hN ext ax hax,
    fun r hr => ?_, fun x => ?_⟩
  · simp only [ruleHasClass, Bool.or_eq_false_iff, List.any_eq_false] at hr
    have hat : ∀ a, atomHasClass g a = false → ∀ σI σD,
        (atomHolds realBuiltinSem (withClassExt j g hT hN ext) σI σD a ↔
          atomHolds realBuiltinSem j σI σD a) := fun a ha σI σD =>
      atomHolds_withClassExt_of_unused realBuiltinSem j hT hN ext
        (realBuiltinSem_withClassExt j g hT hN ext) σI σD a ha
    constructor
    · intro h σI σD hb hbody a ha
      exact (hat a (Bool.eq_false_iff.mpr (hr.2 a ha)) σI σD).mp
        (h σI σD hb (fun b hb' => (hat b (Bool.eq_false_iff.mpr (hr.1 b hb')) σI σD).mpr
          (hbody b hb')) a ha)
    · intro h σI σD hb hbody a ha
      exact (hat a (Bool.eq_false_iff.mpr (hr.2 a ha)) σI σD).mpr
        (h σI σD hb (fun b hb' => (hat b (Bool.eq_false_iff.mpr (hr.1 b hb')) σI σD).mp
          (hbody b hb')) a ha)
  · simp [classHolds, withClassExt, ext]

/-- Every axiom of `axs` comes from the encoding of a rule of `rs`. -/
def FromEncodings (N : List IRI) (guard : ClassExpr) (rs : List SWRLRule) (axs : List Axiom) :
    Prop :=
  ∀ ax ∈ axs, ∃ r ∈ rs, ∃ fuel budget rAxs,
    encodeRuleSmartAuxWithGuard N guard fuel budget r = some rAxs ∧ ax ∈ rAxs

/-- Every rule of `rs` is lazy or encoded into `axs`. -/
def EncodedOrLazy (N : List IRI) (guard : ClassExpr) (rs lazy : List SWRLRule)
    (axs : List Axiom) : Prop :=
  ∀ r ∈ rs, r ∈ lazy ∨ ∃ fuel budget rAxs,
    encodeRuleSmartAuxWithGuard N guard fuel budget r = some rAxs ∧ ∀ ax ∈ rAxs, ax ∈ axs

theorem fromEncodings_holds {dm : DatatypeMap} (bSem : BuiltinSemantics dm) {N : List IRI}
    {guard : ClassExpr} {rs : List SWRLRule} {axs : List Axiom} {j : Interpretation dm}
    (hE : FromEncodings N guard rs axs) (hex : GuardExact N j guard)
    (hr : ∀ r ∈ rs, satisfiesDLSafeRule bSem N j r) : satisfies j axs := by
  intro ax hax
  obtain ⟨r, hr', fuel, budget, rAxs, henc, hin⟩ := hE ax hax
  exact encodeRuleSmartAuxWithGuard_complete bSem hex fuel budget henc (hr r hr') ax hin

theorem encodedOrLazy_rules {dm : DatatypeMap} (bSem : BuiltinSemantics dm) {N : List IRI}
    {guard : ClassExpr} {rs lazy : List SWRLRule} {axs : List Axiom} {j : Interpretation dm}
    (hE : EncodedOrLazy N guard rs lazy axs) (hcov : GuardCovers N j guard)
    (hs : satisfies j axs) (hl : ∀ r ∈ lazy, satisfiesDLSafeRule bSem N j r) :
    ∀ r ∈ rs, satisfiesDLSafeRule bSem N j r := by
  intro r hr
  rcases hE r hr with h | ⟨fuel, budget, rAxs, henc, hin⟩
  · exact hl r h
  · exact encodeRuleSmartAuxWithGuard_sound bSem hcov fuel budget henc fun ax hax => hs ax (hin ax hax)

/-- The guard of a lowering: a fresh guard class with its assertions, or none. -/
def GuardOK (o : Ontology) (N : List IRI) (rules0 : List SWRLRule) :
    Option IRI → List Axiom → Prop
  | some g, guardAxs => guardAxs = dlSafeGuardAssertions g N ∧ g ≠ thing ∧ g ≠ nothing ∧
      ontologyHasClass g o = false ∧ rulesHaveClass g rules0 = false
  | none, guardAxs => guardAxs = []

/-- A model of `extra ++ o` with the rules gives one in which the guard is exact and its
    assertions hold. -/
theorem guard_model {o : Ontology} {N : List IRI} {rules0 : List SWRLRule} {extra : List Axiom}
    {guardAxs : List Axiom} :
    ∀ {guard? : Option IRI}, GuardOK o N rules0 guard? guardAxs →
      (∀ g, guard? = some g → ontologyHasClass g extra = false) →
      ∀ j0 : Interpretation realDatatypeMap, satisfies j0 (extra ++ o) →
      (∀ r ∈ rules0, satisfiesDLSafeRule realBuiltinSem N j0 r) →
      ∃ j : Interpretation realDatatypeMap,
        (∀ ax ∈ extra ++ o, axiomHolds j ax) ∧
        (∀ r ∈ rules0, satisfiesDLSafeRule realBuiltinSem N j r) ∧
        GuardExact N j (guardExprOf N guard?) ∧ satisfies j guardAxs
  | none, hguard, _, j0, hs0, hr0 => by
    refine ⟨j0, hs0, hr0, guardExact_oneOf N _, ?_⟩
    simp only [GuardOK] at hguard
    rw [hguard]; intro _ h; cases h
  | some g, hguard, hg, j0, hs0, hr0 => by
    obtain ⟨hga, hT, hN, ho, hrs⟩ := hguard
    obtain ⟨j, hjax, hjr, hjex⟩ := guard_ext N j0 hT hN
    refine ⟨j, fun ax hax => ?_, fun r hr => ?_, hjex, ?_⟩
    · refine (hjax ax ?_).mpr (hs0 ax hax)
      rcases List.mem_append.mp hax with hax | hax
      · have := hg g rfl
        simp only [ontologyHasClass, List.any_eq_false] at this
        exact Bool.eq_false_iff.mpr (this ax hax)
      · simp only [ontologyHasClass, List.any_eq_false] at ho
        exact Bool.eq_false_iff.mpr (ho ax hax)
    · refine (hjr r ?_).mpr (hr0 r hr)
      simp only [rulesHaveClass, List.any_eq_false] at hrs
      exact Bool.eq_false_iff.mpr (hrs r hr)
    · rw [hga]
      intro ax hax
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hax
      exact hjex.covers a ha

/-- The facts about one guarded lowering of `rules0` that the proofs use. -/
structure LoweringOK (o : Ontology) (N : List IRI) (rules0 : List SWRLRule) (guard? : Option IRI)
    (guardAxs encAxs : List Axiom) (lazy : List SWRLRule) (more : List (Axiom × SWRLRule)) :
    Prop where
  part : ∃ concrete static,
    (rules0.map fun r => (r, rollupLocalDataVars r)).partition
      (fun (_, r) => needsConcreteGrounding r) = (concrete, static) ∧
    groundConcreteRules o N concrete
      (static.flatMap fun (_, r) => headDataCandidates r) = .ok more ∧
    FromEncodings N (guardExprOf N guard?) (static.map Prod.snd) encAxs ∧
    EncodedOrLazy N (guardExprOf N guard?) (static.map Prod.snd) lazy encAxs ∧
    ∀ r ∈ lazy, r ∈ static.map Prod.snd
  guard : GuardOK o N rules0 guard? guardAxs

theorem mem_partition_snd {rules0 : List SWRLRule}
    {concrete static : List (SWRLRule × SWRLRule)}
    (hpart : (rules0.map fun r => (r, rollupLocalDataVars r)).partition
      (fun (_, r) => needsConcreteGrounding r) = (concrete, static)) :
    (∀ p ∈ concrete, ∃ r ∈ rules0, p.2 = rollupLocalDataVars r ∧
        needsConcreteGrounding p.2 = true) ∧
      ∀ p ∈ static, ∃ r ∈ rules0, p.2 = rollupLocalDataVars r := by
  rw [List.partition_eq_filter_filter] at hpart
  simp only [Prod.mk.injEq] at hpart
  obtain ⟨hc, hs⟩ := hpart
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rw [← hc] at hp
    obtain ⟨hp, hn⟩ := List.mem_filter.mp hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact ⟨r, hr, rfl, hn⟩
  · rw [← hs] at hp
    obtain ⟨hp, -⟩ := List.mem_filter.mp hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact ⟨r, hr, rfl⟩

/-- The body atoms of the rules grounded concretely are covered. This part of
    `concreteGroundingExact` is enough for the lowering to be sound. -/
def concreteAtomsOK (rules : List SWRLRule) : Bool :=
  ((rules.map rollupLocalDataVars).filter needsConcreteGrounding).all (·.body.all SWRLAtom.concreteOK)

theorem concreteAtomsOK_of_exact {o : Ontology} {rules : List SWRLRule}
    (hx : concreteGroundingExact o rules = true) : concreteAtomsOK rules = true := by
  unfold concreteGroundingExact at hx
  simp only [Bool.and_eq_true] at hx
  exact hx.2

theorem atomOK_of_atomsOK {rules0 : List SWRLRule} (hx : concreteAtomsOK rules0 = true)
    {r : SWRLRule} (hr : r ∈ rules0) (hn : needsConcreteGrounding (rollupLocalDataVars r) = true) :
    ∀ a ∈ (rollupLocalDataVars r).body, AtomOK a := by
  unfold concreteAtomsOK at hx
  simp only [List.all_eq_true] at hx
  intro a ha
  exact atomOK_of_concreteOK (hx _ (List.mem_filter.mpr ⟨List.mem_map_of_mem hr, hn⟩) a ha)

theorem atomOK_of_exact {o : Ontology} {rules0 : List SWRLRule}
    (hx : concreteGroundingExact o rules0 = true) {r : SWRLRule} (hr : r ∈ rules0)
    (hn : needsConcreteGrounding (rollupLocalDataVars r) = true) :
    ∀ a ∈ (rollupLocalDataVars r).body, AtomOK a :=
  atomOK_of_atomsOK (concreteAtomsOK_of_exact hx) hr hn

/-- **Soundness of a guarded lowering**: a model of `extra ++ o` with the rules gives a model of
    the lowered axioms, the guard assertions and `extra` in which the rules (so the lazy rules)
    still hold. -/
theorem lowering_sound {o : Ontology} {N : List IRI} {rules0 : List SWRLRule} {guard? : Option IRI}
    {guardAxs encAxs : List Axiom} {lazy : List SWRLRule} {more : List (Axiom × SWRLRule)}
    {extra : List Axiom} (hL : LoweringOK o N rules0 guard? guardAxs encAxs lazy more)
    (hx : concreteGroundingExact o rules0 = true)
    (hg : ∀ g, guard? = some g → ontologyHasClass g extra = false)
    (h : SatisfiableWithRules realDatatypeMap realBuiltinSem N (extra ++ o) rules0) :
    ∃ j : Interpretation realDatatypeMap,
      satisfies j (o ++ guardAxs ++ encAxs ++ more.map Prod.fst ++ extra) ∧
      ∀ r ∈ rules0.map rollupLocalDataVars, satisfiesDLSafeRule realBuiltinSem N j r := by
  obtain ⟨concrete, static, hpart, hground, hfrom, -, -⟩ := hL.part
  obtain ⟨hcm, hsm⟩ := mem_partition_snd hpart
  obtain ⟨i, assign, hs0, hr0⟩ := h
  obtain ⟨j, hax', hrule, hex⟩ := guard_model hL.guard hg _ hs0 hr0
  have hrolled : ∀ r ∈ rules0.map rollupLocalDataVars,
      satisfiesDLSafeRule realBuiltinSem N j r := by
    intro r hr
    obtain ⟨r0, hr0', rfl⟩ := List.mem_map.mp hr
    exact (rollupLocalDataVars_real_holds_iff N j r0).mpr (hrule r0 hr0')
  have henc : satisfies j encAxs := fromEncodings_holds realBuiltinSem hfrom hex.1 fun r hr => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨r0, hr0', he⟩ := hsm p hp
    rw [he]; exact hrolled _ (List.mem_map_of_mem hr0')
  have hmore := groundConcreteRules_sound (I := j) (fun p hp => by
    obtain ⟨r0, hr0', he, hn⟩ := hcm p hp
    rw [he] at hn ⊢
    exact ⟨atomOK_of_exact hx hr0' hn, hrolled _ (List.mem_map_of_mem hr0')⟩) hground
  refine ⟨j, fun ax hax => ?_, hrolled⟩
  simp only [List.mem_append, List.mem_map] at hax
  rcases hax with (((hax | hax) | hax) | ⟨p, hp, rfl⟩) | hax
  · exact hax' ax (List.mem_append_right _ hax)
  · exact hex.2 ax hax
  · exact henc ax hax
  · exact hmore p hp
  · exact hax' ax (List.mem_append_left _ hax)

/-- Extra axioms that leave the concrete grounding's source properties alone. -/
def DataQuiet (P : List IRI) (extra : List Axiom) : Prop :=
  ∀ a ∈ extra, axiomDataOpen P a = false ∧
    (∀ q ∈ axiomDataValues a, P.contains q.1 = false) ∧
    ∀ e ∈ axiomDataEdges a, P.contains e.2 = false

theorem satWithRules_append_comm {dm : DatatypeMap} {bSem : BuiltinSemantics dm} {N : List IRI}
    {a b : Ontology} {R : List SWRLRule} (h : SatisfiableWithRules dm bSem N (a ++ b) R) :
    SatisfiableWithRules dm bSem N (b ++ a) R :=
  satWithRules_sub h fun ax hax => by
    rcases List.mem_append.mp hax with hx | hx
    · exact List.mem_append_right _ hx
    · exact List.mem_append_left _ hx

/-- **Completeness of a guarded lowering**: a model of the lowered axioms, the guard assertions
    and `extra` in which the lazy rules hold gives a model of `extra ++ o` with the rules, when
    concrete grounding is exact and `extra` leaves its source properties alone. -/
theorem lowering_complete {o : Ontology} {N : List IRI} {rules0 : List SWRLRule}
    {guard? : Option IRI} {guardAxs encAxs : List Axiom} {lazy : List SWRLRule}
    {more : List (Axiom × SWRLRule)} {extra : List Axiom}
    (hL : LoweringOK o N rules0 guard? guardAxs encAxs lazy more)
    (hx : concreteGroundingExact o rules0 = true)
    (hq : DataQuiet (concreteSourceProps o rules0) extra)
    (j : Interpretation realDatatypeMap)
    (hs : satisfies j (o ++ guardAxs ++ encAxs ++ more.map Prod.fst ++ extra))
    (hl : ∀ r ∈ lazy, satisfiesDLSafeRule realBuiltinSem N j r) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N (extra ++ o) rules0 := by
  obtain ⟨concrete, static, hpart, hground, -, henc, -⟩ := hL.part
  have mem : ∀ {ax}, ax ∈ o ∨ ax ∈ guardAxs ∨ ax ∈ encAxs ∨ ax ∈ more.map Prod.fst ∨ ax ∈ extra →
      axiomHolds j ax := fun {ax} h => hs ax (by
    simp only [List.mem_append]
    rcases h with h | h | h | h | h
    · exact .inl (.inl (.inl (.inl h)))
    · exact .inl (.inl (.inl (.inr h)))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h)
  have hcov : GuardCovers N j (guardExprOf N guard?) := by
    have hguard := hL.guard
    cases hgd : guard? with
    | none => exact (guardExact_oneOf N j).covers
    | some g =>
      rw [hgd] at hguard
      obtain ⟨hga, -⟩ := hguard
      intro a ha
      have := mem (ax := .classAssertion (.named g) (.named a)) (.inr (.inl (by
        rw [hga]; exact List.mem_map_of_mem (f := fun a => Axiom.classAssertion (.named g) (.named a)) ha)))
      exact this
  have hstatic := encodedOrLazy_rules realBuiltinSem henc hcov
    (fun ax hax => mem (.inr (.inr (.inl hax)))) hl
  have hsat0 : SatisfiableWithRules realDatatypeMap realBuiltinSem N
      (o ++ more.map Prod.fst ++ extra) (static.map Prod.snd) := by
    refine satR_of_interp j (fun ax hax => ?_) hstatic
    simp only [List.mem_append] at hax
    rcases hax with (hax | hax) | hax
    · exact mem (.inl hax)
    · exact mem (.inr (.inr (.inr (.inl hax))))
    · exact mem (.inr (.inr (.inr (.inr hax))))
  obtain ⟨i, assign, hs1, hr1⟩ := concreteGrounding_complete_ext hx hpart hground hq hsat0
  refine satWithRules_append_comm ⟨i, assign, hs1, fun r hr => ?_⟩
  exact (rollupLocalDataVars_real_holds_iff N _ r).mp (hr1 _ (List.mem_map_of_mem hr))

/-- **Completeness of a guarded lowering**, as a model: a model `j` of the lowered axioms, the
    guard assertions and `extra` in which the lazy rules hold, with its data edges restricted on
    the concrete grounding's source properties only, is a model of `o ++ extra` and the rules. -/
theorem lowering_complete_model {o : Ontology} {N : List IRI} {rules0 : List SWRLRule}
    {guard? : Option IRI} {guardAxs encAxs : List Axiom} {lazy : List SWRLRule}
    {more : List (Axiom × SWRLRule)} {extra : List Axiom}
    (hL : LoweringOK o N rules0 guard? guardAxs encAxs lazy more)
    (hx : concreteGroundingExact o rules0 = true)
    (hq : DataQuiet (concreteSourceProps o rules0) extra)
    (j : Interpretation realDatatypeMap)
    (hs : satisfies j (o ++ guardAxs ++ encAxs ++ more.map Prod.fst ++ extra))
    (hl : ∀ r ∈ lazy, satisfiesDLSafeRule realBuiltinSem N j r) :
    ∃ (keep : IRI → j.Data → Prop) (htop : ∀ y, keep topDataProperty y),
      (∀ p, (concreteSourceProps o rules0).contains p = false → ∀ y, keep p y) ∧
      satisfies (restrictData j keep htop) (o ++ extra) ∧
      ∀ r ∈ rules0, satisfiesDLSafeRule realBuiltinSem N (restrictData j keep htop) r := by
  obtain ⟨concrete, static, hpart, hground, -, henc, -⟩ := hL.part
  have mem : ∀ {ax}, ax ∈ o ∨ ax ∈ guardAxs ∨ ax ∈ encAxs ∨ ax ∈ more.map Prod.fst ∨ ax ∈ extra →
      axiomHolds j ax := fun {ax} h => hs ax (by
    simp only [List.mem_append]
    rcases h with h | h | h | h | h
    · exact .inl (.inl (.inl (.inl h)))
    · exact .inl (.inl (.inl (.inr h)))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h)
  have hcov : GuardCovers N j (guardExprOf N guard?) := by
    have hguard := hL.guard
    cases hgd : guard? with
    | none => exact (guardExact_oneOf N j).covers
    | some g =>
      rw [hgd] at hguard
      obtain ⟨hga, -⟩ := hguard
      intro a ha
      have := mem (ax := .classAssertion (.named g) (.named a)) (.inr (.inl (by
        rw [hga]; exact List.mem_map_of_mem (f := fun a => Axiom.classAssertion (.named g) (.named a)) ha)))
      exact this
  have hstatic := encodedOrLazy_rules realBuiltinSem henc hcov
    (fun ax hax => mem (.inr (.inr (.inl hax)))) hl
  obtain ⟨keep, htop, hP, hsat, hr⟩ := concreteGrounding_complete_model hx hpart hground hq j
    (fun ax hax => by
      simp only [List.mem_append] at hax
      rcases hax with (hax | hax) | hax
      · exact mem (.inl hax)
      · exact mem (.inr (.inr (.inr (.inl hax))))
      · exact mem (.inr (.inr (.inr (.inr hax)))))
    hstatic
  exact ⟨keep, htop, hP, hsat, fun r hr0 =>
    (rollupLocalDataVars_real_holds_iff N _ r).mp (hr _ (List.mem_map_of_mem hr0))⟩

end Lowering

/-! ## 4. Eager guarded grounding -/

section Eager

theorem flatMapM_except_ok {α β ε : Type} {f : α → Except ε (List β)} :
    ∀ {l : List α} {out : List β}, l.flatMapM f = .ok out →
      (∀ x ∈ l, ∃ ys, f x = .ok ys ∧ ∀ y ∈ ys, y ∈ out) ∧
      (∀ y ∈ out, ∃ x ∈ l, ∃ ys, f x = .ok ys ∧ y ∈ ys)
  | [], out, h => by
    rw [List.flatMapM_nil] at h
    cases h
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | x :: l, out, h => by
    rw [List.flatMapM_cons] at h
    cases hx : f x with
    | error e => rw [hx] at h; cases h
    | ok ys =>
      rw [hx] at h
      cases hl : l.flatMapM f with
      | error e => simp [hl, bind, Except.bind] at h
      | ok zs =>
        simp only [hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨ih1, ih2⟩ := flatMapM_except_ok hl
        refine ⟨fun x' hx' => ?_, fun y hy => ?_⟩
        · rcases List.mem_cons.mp hx' with rfl | hx'
          · exact ⟨ys, hx, fun y hy => List.mem_append_left _ hy⟩
          · obtain ⟨ys', h1, h2⟩ := ih1 x' hx'
            exact ⟨ys', h1, fun y hy => List.mem_append_right _ (h2 y hy)⟩
        · rcases List.mem_append.mp hy with hy | hy
          · exact ⟨x, List.mem_cons_self .., ys, hx, hy⟩
          · obtain ⟨x', hx', ys', h1, h2⟩ := ih2 y hy
            exact ⟨x', List.mem_cons_of_mem _ hx', ys', h1, h2⟩

theorem lowerGuarded_ok {o : Ontology} {N : List IRI} {rules : List SWRLRule} {F : List IRI}
    {guard? : Option IRI} {guardAxs : List Axiom} {prov : List (Axiom × SWRLRule)}
    (h : lowerSWRLRulesGuardedWithProvenance o N rules F = .ok (guard?, guardAxs, prov))
    (hfresh : ∀ g, guard? = some g → guardFresh g o rules F = true) :
    ∃ encAxs more, prov.map Prod.fst = encAxs ++ more.map Prod.fst ∧
      LoweringOK o N rules guard? guardAxs encAxs [] more := by
  unfold lowerSWRLRulesGuardedWithProvenance at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  generalize hpart : List.partition (fun x => needsConcreteGrounding x.snd)
    (List.map (fun r => (r, rollupLocalDataVars r)) rules) = pr at h
  obtain ⟨concrete, static⟩ := pr
  dsimp only at h
  generalize hg0 : (if (decide (N.length > 1) && static.any fun x => !x.snd.iVars.isEmpty) = true
    then some (freshGuardClass o rules F) else none) = g0 at h
  split at h
  · cases h
  rename_i v hv
  split at h
  · cases h
  rename_i v1 hground
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨hcov, hback⟩ := flatMapM_except_ok hv
  refine ⟨v.map Prod.fst, v1, by simp, ⟨concrete, static, ?_, hground, ?_, ?_, fun _ h => nomatch h⟩, ?_⟩
  · simpa using hpart
  · intro ax hax
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hax
    obtain ⟨x, hx, ys, hfx, hyin⟩ := hback y hy
    split at hfx
    · rename_i axs he
      cases hfx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hyin
      exact ⟨x.snd, List.mem_map_of_mem hx, _, _, axs, he, ha⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at hfx
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ys, hfx, hyin⟩ := hcov x hx
    split at hfx
    · rename_i axs he
      cases hfx
      refine .inr ⟨_, _, axs, he, fun a ha => ?_⟩
      exact List.mem_map.mpr ⟨(a, x.fst), hyin _ (List.mem_map_of_mem ha), rfl⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at hfx
  · cases g0 with
    | none => rfl
    | some g =>
      have := hfresh g rfl
      simp only [guardFresh, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
      exact ⟨rfl, this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2⟩

theorem subWitness_quiet (P : List IRI) (a b : IRI) : DataQuiet P [subWitness a b] := by
  intro ax hax
  rw [List.mem_singleton.mp hax]
  simp [axiomDataOpen, existsWitnessAxiom, dataOpenIn, axiomDataValues, classDataValues,
    axiomDataEdges]

theorem transferExtra_quiet {NC : List IRI} {extra : List Axiom} (P : List IRI)
    (h : TransferExtra NC extra) : DataQuiet P extra := by
  rcases h with rfl | ⟨a, b, rfl, -, -⟩
  · intro _ h; cases h
  · exact subWitness_quiet P a b

theorem transferExtra_noGuard {NC : List IRI} {extra : List Axiom} {g : IRI}
    (hT : g ≠ thing) (hN : g ≠ nothing) (hNC : g ∉ NC) (h : TransferExtra NC extra) :
    ontologyHasClass g extra = false := by
  rcases h with rfl | ⟨a, b, rfl, ha, hb⟩
  · rfl
  · have hga : (a == g) = false := beq_false_of_ne fun e => hNC (e ▸ ha)
    have hgb : (b == g) = false := by
      rcases hb with hb | rfl
      · exact beq_false_of_ne fun e => hNC (e ▸ hb)
      · exact beq_false_of_ne fun e => hN e.symm
    have hgt : (thing == g) = false := beq_false_of_ne fun e => hT e.symm
    simp [ontologyHasClass, axiomHasClass, existsWitnessAxiom, classExprHasClass, hga, hgb, hgt]

theorem guardFresh_spec {g : IRI} {o : Ontology} {rules : List SWRLRule} {F : List IRI}
    (h : guardFresh g o rules F = true) :
    g ≠ thing ∧ g ≠ nothing ∧ ontologyHasClass g o = false ∧ rulesHaveClass g rules = false ∧
      g ∉ F := by
  simp only [guardFresh, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, ?_⟩
  intro hm
  have := h.2
  simp at this
  exact this hm

theorem satisfiable_of_sub {dm : DatatypeMap} {a b : Ontology} (h : Satisfiable dm a)
    (hs : ∀ x ∈ b, x ∈ a) : Satisfiable dm b :=
  let ⟨i, assign, hi⟩ := h
  ⟨i, assign, fun x hx => hi x (hs x hx)⟩

/-- **The eager branch**: the fast classifier on the guarded lowering gives an exact hierarchy
    for the ontology with its rules, when the lowering is real-free and its guard is fresh (also
    from the output classes). -/
theorem eager_correct {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {rules : List SWRLRule} {NC : List IRI} {L : Ontology} {prov : List (Axiom × SWRLRule)}
    {guard? : Option IRI} {h : ClassHierarchy}
    (hx : concreteGroundingExact o rules = true)
    (hlow : lowerRulesGuarded o decls rules [] NC = .ok (L, prov, guard?))
    (hfresh : ∀ g, guard? = some g → guardFresh g o rules NC = true)
    (hc : HierarchyCorrect realDatatypeMap L NC h) :
    HierarchyCorrectR (collectNamedIndividuals o rules (declaredInds decls)) o rules NC h := by
  refine hierarchyCorrectR_of_exact (fun extra hte => ?_) hc
  unfold lowerRulesGuarded at hlow
  split at hlow
  · rename_i hemp
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlow
    obtain ⟨rfl, -, -⟩ := hlow
    rw [List.isEmpty_iff] at hemp
    subst hemp
    constructor
    · rintro ⟨i, assign, hs, -⟩
      exact satisfiable_append_comm.mp ⟨i, assign, hs⟩
    · rintro ⟨i, assign, hs⟩
      exact ⟨i, assign, fun ax hax => hs ax (by
        rcases List.mem_append.mp hax with h | h
        · exact List.mem_append_right _ h
        · exact List.mem_append_left _ h), fun _ h => nomatch h⟩
  · simp only [List.append_nil, bind, Except.bind, pure, Except.pure] at hlow
    split at hlow
    · cases hlow
    rename_i res hres
    obtain ⟨g?, guardAxs, prov'⟩ := res
    simp only [Except.ok.injEq, Prod.mk.injEq] at hlow
    obtain ⟨rfl, rfl, rfl⟩ := hlow
    obtain ⟨encAxs, more, hprov, hL⟩ := lowerGuarded_ok hres hfresh
    have hg : ∀ g, g? = some g → ontologyHasClass g extra = false := fun g hg => by
      obtain ⟨hT, hN, -, -, hF⟩ := guardFresh_spec (hfresh g hg)
      exact transferExtra_noGuard hT hN hF hte
    rw [hprov]
    constructor
    · intro hsat
      obtain ⟨j, hj, -⟩ := lowering_sound hL hx hg hsat
      refine sat_of_interp j fun ax hax => hj ax ?_
      simp only [List.append_assoc, List.mem_append] at hax ⊢
      exact hax
    · rintro ⟨i, assign, hs⟩
      refine lowering_complete hL hx (transferExtra_quiet _ hte) _ (fun ax hax => hs ax ?_)
        (fun _ h => nomatch h)
      simp only [List.append_assoc, List.mem_append] at hax ⊢
      exact hax

end Eager

/-! ## 5. Lazy CEGAR classification -/

section Cegar

theorem splitEagerLazy_ok (N : List IRI) (gE : ClassExpr) (budget : Nat) :
    ∀ rs : List SWRLRule,
      FromEncodings N gE rs (splitEagerLazy N gE budget rs).1 ∧
      EncodedOrLazy N gE rs (splitEagerLazy N gE budget rs).2 (splitEagerLazy N gE budget rs).1 ∧
      ∀ r ∈ (splitEagerLazy N gE budget rs).2, r ∈ rs
  | [] => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | r :: rs => by
    obtain ⟨ih1, ih2, ih3⟩ := splitEagerLazy_ok N gE budget rs
    have liftF : FromEncodings N gE rs (splitEagerLazy N gE budget rs).1 →
        FromEncodings N gE (r :: rs) (splitEagerLazy N gE budget rs).1 := fun h ax hax => by
      obtain ⟨r', hr', rest⟩ := h ax hax
      exact ⟨r', List.mem_cons_of_mem _ hr', rest⟩
    simp only [splitEagerLazy]
    split
    · refine ⟨liftF ih1, fun r' hr' => ?_, fun r' hr' => ?_⟩
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact .inl (List.mem_cons_self ..)
        · rcases ih2 r' hr' with h | h
          · exact .inl (List.mem_cons_of_mem _ h)
          · exact .inr h
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih3 r' hr')
    · split
      · rename_i axs he
        refine ⟨fun ax hax => ?_, fun r' hr' => ?_, fun r' hr' => List.mem_cons_of_mem _ (ih3 r' hr')⟩
        · rcases List.mem_append.mp hax with hax | hax
          · exact ⟨r, List.mem_cons_self .., _, _, axs, he, hax⟩
          · exact liftF ih1 ax hax
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · exact .inr ⟨_, _, axs, he, fun ax hax => List.mem_append_left _ hax⟩
          · rcases ih2 r' hr' with h | ⟨f, b, rAxs, he', hin⟩
            · exact .inl h
            · exact .inr ⟨f, b, rAxs, he', fun ax hax => List.mem_append_right _ (hin ax hax)⟩
      · refine ⟨liftF ih1, fun r' hr' => ?_, fun r' hr' => ?_⟩
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · exact .inl (List.mem_cons_self ..)
          · rcases ih2 r' hr' with h | h
            · exact .inl (List.mem_cons_of_mem _ h)
            · exact .inr h
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih3 r' hr')

theorem partitionCEGAR_ok {o : Ontology} {N : List IRI} {rules : List SWRLRule} {F : List IRI}
    {budget : Nat} {guard? : Option IRI} {guardAxs eagerAxs : List Axiom} {lazy : List SWRLRule}
    (h : partitionSWRLRulesForCEGAR o N rules F budget = .ok (guard?, guardAxs, eagerAxs, lazy))
    (hfresh : ∀ g, guard? = some g → guardFresh g o rules F = true) :
    ∃ encAxs more, eagerAxs = encAxs ++ more.map Prod.fst ∧
      LoweringOK o N (dropInertHeadObjPropRules o rules) guard? guardAxs encAxs lazy more := by
  unfold partitionSWRLRulesForCEGAR at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  generalize hpart : List.partition (fun x => needsConcreteGrounding x.snd)
    (List.map (fun r => (r, rollupLocalDataVars r)) (dropInertHeadObjPropRules o rules)) = pr at h
  obtain ⟨concrete, static⟩ := pr
  dsimp only at h
  generalize hg0 : (if (decide (N.length > 1) && static.any fun x => !x.snd.iVars.isEmpty) = true
    then some (freshGuardClass o (dropInertHeadObjPropRules o rules) F) else none) = g0 at h
  split at h
  · cases h
  rename_i v1 hground
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := splitEagerLazy_ok N (guardExprOf N g0) budget (static.map Prod.snd)
  refine ⟨_, v1, rfl, ⟨concrete, static, by simpa using hpart, hground, h1, h2, h3⟩, ?_⟩
  cases g0 with
  | none => rfl
  | some g =>
    obtain ⟨hT, hN, ho, hr, -⟩ := guardFresh_spec (hfresh g rfl)
    refine ⟨rfl, hT, hN, ho, ?_⟩
    simp only [rulesHaveClass, List.any_eq_false] at hr ⊢
    exact fun r hr' => hr r (List.mem_filter.mp hr').1

theorem existsWitness_of {dm : DatatypeMap} (j : Interpretation dm) {e : ClassExpr}
    {y : j.Object} (hy : classHolds j y e) : axiomHolds j (existsWitnessAxiom e) := by
  simp only [existsWitnessAxiom, axiomHolds, classHolds, objectHolds, j.thingExt, j.topObjectExt,
    true_and, true_implies]
  exact fun _ => ⟨y, hy⟩

theorem mem_violated_fold {grs : List SWRLRule} :
    ∀ {acc : List Axiom} {ax : Axiom},
      ax ∈ grs.foldl (fun acc gr => match encodeGroundRuleSmart gr with
        | some gAxs => acc ++ gAxs | none => acc) acc →
      ax ∈ acc ∨ ax ∈ (grs.filterMap encodeGroundRuleSmart).flatten := by
  induction grs with
  | nil => intro acc ax h; exact .inl h
  | cons gr grs ih =>
    intro acc ax h
    simp only [List.foldl_cons] at h
    rcases ih h with h | h
    · split at h
      · rename_i gAxs he
        rcases List.mem_append.mp h with h | h
        · exact .inl h
        · exact .inr (List.mem_flatten.mpr ⟨gAxs, List.mem_filterMap.mpr ⟨gr, List.mem_cons_self .., he⟩, h⟩)
      · exact .inl h
    · right
      obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp h
      obtain ⟨g', hg', he⟩ := List.mem_filterMap.mp hl
      exact List.mem_flatten.mpr ⟨l, List.mem_filterMap.mpr ⟨g', List.mem_cons_of_mem _ hg', he⟩, hx⟩

/-- Axioms a probe adds for violated instances hold wherever the lazy rules do. -/
theorem probe_violated {P : Ontology} {N : List IRI} {lazy : List SWRLRule} {axs : List Axiom}
    (h : proposeAndVerifyModelForCEGAR P N lazy = .violated axs)
    (j : Interpretation realDatatypeMap)
    (hr : ∀ r ∈ lazy, satisfiesDLSafeRule realBuiltinSem N j r) : satisfies j axs := by
  unfold proposeAndVerifyModelForCEGAR at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i grs _ hRules
      split at h
      · cases h
      · simp only [CEGARProbeResult.violated.injEq] at h
        subst h
        intro ax hax
        rcases mem_violated_fold hax with h | h
        · cases h
        · exact encodeViolated_sound hRules hr ax h
    · cases h

/-- A refuting probe refutes its ontology. -/
theorem probe_refuted {P : Ontology} {N : List IRI} {lazy : List SWRLRule}
    (h : proposeAndVerifyModelForCEGAR P N lazy = .refuted) : ¬ Satisfiable datatypeMap P := by
  unfold proposeAndVerifyModelForCEGAR at h
  split at h
  · cases h
  rename_i defs p hn
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i ev hprop
  split at h
  · cases h
  rename_i hchk
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hchk
  have hc := SROIQD.checkEvidence_sound hchk.2
  intro hs
  have hp := (problemSat_iff hn).mpr hs
  split at h
  · rename_i hm
    simp only [Bool.not_eq_true'] at hm
    simp only [SROIQD.evidenceClaim, hm, Bool.false_eq_true, ↓reduceIte] at hc
    exact hc hp
  · split at h
    · simp [SROIQD.evidenceClaim, SROIQD.Evidence.isModel] at hc
      exact hc hp
    · split at h
      · cases h
      · split at h <;> cases h
      · cases h

/-- A verified probe model: an interpretation of its ontology in which the lazy rules hold, whose
    named classes are the model's atoms. -/
theorem probe_verified {P : Ontology} {N : List IRI} {lazy : List SWRLRule} {m : SROIQDModel}
    (h : proposeAndVerifyModelForCEGAR P N lazy = .verifiedModel m) :
    ∃ j : Interpretation datatypeMap, satisfies j P ∧
      (∀ r ∈ lazy, satisfiesDLSafeRule stdBuiltinSem N j r) ∧
      (∀ c, c ≠ thing → c ≠ nothing → modelWitnessesClassSat m c = true →
        ∃ x, classHolds j x (.named c)) ∧
      (∀ a b, a ≠ thing → a ≠ nothing → b ≠ thing → b ≠ nothing →
        modelWitnessesNonSub m a b = true →
        ∃ x, classHolds j x (.intersection (.named a) (.complement (.named b)))) := by
  unfold proposeAndVerifyModelForCEGAR at h
  split at h
  · cases h
  rename_i defs p hn
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i ev hprop
  split at h
  · cases h
  rename_i hchk
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hchk
  split at h
  · cases h
  split at h
  · cases h
  rename_i m' _
  split at h
  · rename_i hRules
    simp only [CEGARProbeResult.verifiedModel.injEq] at h
    subst h
    have hcm : checkModel p m' = true := hchk.2
    obtain ⟨hlit, hbi, hsat⟩ := Normalize.normalizeWithDefs_satisfies_bwd hn _ (checkModel_models hcm)
    refine ⟨Normalize.withExpandedDefs m'.toInterpretation defs hlit hbi, hsat,
      findViolatedGroundRules_sound hRules defs hlit hbi, ?_, ?_⟩
    · intro c hT hN hw
      simp only [modelWitnessesClassSat, List.any_eq_true] at hw
      obtain ⟨x, -, hx⟩ := hw
      exact ⟨x, by simp [classHolds, hT, hN, hx]⟩
    · intro a b haT haN hbT hbN hw
      simp only [modelWitnessesNonSub, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hw
      obtain ⟨x, -, hxa, hxb⟩ := hw
      exact ⟨x, by simp [classHolds, haT, haN, hbT, hbN, hxa, hxb]⟩
  · split at h <;> cases h
  · cases h

theorem bodyImpliesClass_mono {o extra : Ontology} {body : List SWRLAtom} {v : IRI}
    {c : ClassExpr} (h : bodyImpliesClass o body v c = true) :
    bodyImpliesClass (extra ++ o) body v c = true := by
  unfold bodyImpliesClass at h ⊢
  obtain ⟨x, hx, hfx⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨x, hx, ?_⟩
  split at hfx
  · exact hfx
  · simp only [List.any_append, Bool.or_eq_true, Bool.and_eq_true] at hfx ⊢
    rcases hfx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, .inr h2⟩
    · exact .inr ⟨h1, .inr h2⟩
  · cases hfx

/-- Extra axioms that mention no object property other than `owl:topObjectProperty`. -/
def ObjQuiet (extra : List Axiom) : Prop :=
  ∀ ax ∈ extra, ∀ s, s ≠ topObjectProperty → axiomHasObjProp s ax = false

theorem isInert_mono {o extra : Ontology} {rules : List SWRLRule} {r : SWRLRule}
    (h : isInertHeadObjPropRule o rules r = true) (hex : ObjQuiet extra) :
    isInertHeadObjPropRule (extra ++ o) rules r = true := by
  unfold isInertHeadObjPropRule at h ⊢
  split at h
  · rename_i s vx vz hhead
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at h ⊢
    obtain ⟨⟨⟨⟨hT, hB⟩, hb⟩, hr⟩, ho⟩ := h
    refine ⟨⟨⟨⟨hT, hB⟩, hb⟩, hr⟩, fun ax hax => ?_⟩
    rcases List.mem_append.mp hax with hax | hax
    · exact .inl (hex ax hax s hT)
    · rcases ho ax hax with h1 | h1
      · exact .inl h1
      · right
        split at h1
        · simp only [Bool.and_eq_true] at h1 ⊢
          exact ⟨h1.1, bodyImpliesClass_mono h1.2⟩
        · simp only [Bool.and_eq_true] at h1 ⊢
          exact ⟨h1.1, bodyImpliesClass_mono h1.2⟩
        · exact h1
        · exact h1
  · cases h

/-- Dropping the inert rules keeps consistency with extra axioms that mention no other object
    property. -/
theorem dropInert_satR_extra {N : List IRI} {o : Ontology} {rules : List SWRLRule}
    {extra : List Axiom} (hex : ObjQuiet extra)
    (h : SatisfiableWithRules realDatatypeMap realBuiltinSem N (extra ++ o)
      (dropInertHeadObjPropRules o rules)) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N (extra ++ o) rules := by
  obtain ⟨i, assign, hs, hr⟩ := h
  obtain ⟨i', -, hs', hr'⟩ := dropInertHeadObjPropRules_models_extend realBuiltinSem
    (fun i s hT hB e b xs => realBuiltinSem_extendObjProp i s hT hB e b xs)
    (o := extra ++ o) (i.withAnonymous assign) hs (fun r hr0 => by
      apply hr
      simp only [dropInertHeadObjPropRules, List.mem_filter, Bool.not_eq_true'] at hr0 ⊢
      refine ⟨hr0.1, ?_⟩
      cases hi : isInertHeadObjPropRule o rules r
      · rfl
      · rw [isInert_mono hi hex] at hr0; exact absurd hr0.2 (by simp))
  exact satR_of_interp i' hs' hr'

theorem subWitness_objQuiet (a b : IRI) : ObjQuiet [subWitness a b] := by
  intro ax hax s hs
  rw [List.mem_singleton.mp hax]
  have : (topObjectProperty == s) = false := beq_false_of_ne fun e => hs e.symm
  simp [axiomHasObjProp, existsWitnessAxiom, classExprHasObjProp, objPropMentions, this]

theorem transferExtra_objQuiet {NC : List IRI} {extra : List Axiom} (h : TransferExtra NC extra) :
    ObjQuiet extra := by
  rcases h with rfl | ⟨a, b, rfl, -, -⟩
  · intro _ h; cases h
  · exact subWitness_objQuiet a b

theorem contains_foldl_insert {α : Type} [BEq α] [LawfulBEq α] [Hashable α] (l : List α) (x : α) :
    ∀ s : Std.HashSet α, (l.foldl (fun acc v => acc.insert v) s).contains x = true →
      s.contains x = true ∨ x ∈ l := by
  induction l with
  | nil => intro s h; exact .inl h
  | cons a rest ih =>
    intro s h
    rcases ih _ h with h | h
    · rw [Std.HashSet.contains_insert] at h
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h
      · exact .inr (List.mem_cons_self ..)
      · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_of_contains_fold {α : Type} [BEq α] [LawfulBEq α] [Hashable α] {l : List α} {x : α}
    (h : (l.foldl (fun acc v => acc.insert v) ({} : Std.HashSet α)).contains x = true) : x ∈ l := by
  rcases contains_foldl_insert l x _ h with h | h
  · simp at h
  · exact h

theorem array_any_mem {α : Type} {p : α → Bool} {as : Array α} (h : as.any p = true) :
    ∃ m ∈ as, p m = true := by
  obtain ⟨i, hi, hp⟩ := Array.any_eq_true.mp h
  exact ⟨as[i], Array.getElem_mem hi, hp⟩

theorem satWithRules_rules_sub {dm : DatatypeMap} {bSem : BuiltinSemantics dm} {N : List IRI}
    {o : Ontology} {R S : List SWRLRule} (h : SatisfiableWithRules dm bSem N o R)
    (hs : ∀ r ∈ S, r ∈ R) : SatisfiableWithRules dm bSem N o S :=
  let ⟨i, assign, h1, h2⟩ := h
  ⟨i, assign, h1, fun r hr => h2 r (hs r hr)⟩

theorem entails_sub_refl {dm : DatatypeMap} (L : Ontology) (a : IRI) :
    Entails dm L [.subClassOf (.named a) (.named a)] := by
  intro i _
  exact ⟨fun _ _ => i.individuals (.named thing), fun ax hax => by
    rw [List.mem_singleton.mp hax]; exact fun _ h => h⟩

theorem entails_sub_of_bot {dm : DatatypeMap} {L : Ontology} {a : IRI} (b : IRI)
    (h : Entails dm L [.subClassOf (.named a) (.named nothing)]) :
    Entails dm L [.subClassOf (.named a) (.named b)] := by
  intro i hm
  obtain ⟨assign, hs⟩ := h i hm
  refine ⟨assign, fun ax hax => ?_⟩
  rw [List.mem_singleton.mp hax]
  intro x hx
  have := hs _ (List.mem_singleton_self _) x hx
  exact absurd this ((i.withAnonymous assign).nothingExt x)

/-- The active axioms of a CEGAR run hold wherever the lazy rules do. -/
def ActOK (N : List IRI) (lazy : List SWRLRule) (act : List Axiom) : Prop :=
  ∀ j : Interpretation realDatatypeMap,
    (∀ r ∈ lazy, satisfiesDLSafeRule realBuiltinSem N j r) → satisfies j act

/-- What the CEGAR proofs know about one run. -/
structure CegarCtx (o : Ontology) (N : List IRI) (rules : List SWRLRule) (NC : List IRI)
    (baseOnt : Ontology) (lazy : List SWRLRule) : Prop where
  low : ∃ g? guardAxs encAxs more, baseOnt = o ++ guardAxs ++ (encAxs ++ more.map Prod.fst) ∧
    LoweringOK o N (dropInertHeadObjPropRules o rules) g? guardAxs encAxs lazy more ∧
    ∀ g, g? = some g → g ∉ NC
  exact : concreteGroundingExact o (dropInertHeadObjPropRules o rules) = true
  lazySafe : rulesRealSafeBuiltins lazy = true

theorem guardOK_ne {o : Ontology} {N : List IRI} {rules0 : List SWRLRule} {g : IRI}
    {guardAxs : List Axiom} (h : GuardOK o N rules0 (some g) guardAxs) :
    g ≠ thing ∧ g ≠ nothing := ⟨h.2.1, h.2.2.1⟩

/-- **CEGAR soundness**: a model of `extra ++ o` with the rules gives a model of the current
    CEGAR ontology with `extra`. -/
theorem cegar_sound {o : Ontology} {N : List IRI} {rules : List SWRLRule} {NC : List IRI}
    {baseOnt : Ontology} {lazy : List SWRLRule} {act extra : List Axiom}
    (ctx : CegarCtx o N rules NC baseOnt lazy) (hact : ActOK N lazy act)
    (hte : TransferExtra NC extra)
    (h : SatisfiableWithRules realDatatypeMap realBuiltinSem N (extra ++ o) rules) :
    Satisfiable realDatatypeMap (baseOnt ++ act ++ extra) := by
  obtain ⟨g?, guardAxs, encAxs, more, rfl, hL, hgNC⟩ := ctx.low
  have hg : ∀ g, g? = some g → ontologyHasClass g extra = false := fun g hg => by
    have hguard := hL.guard
    rw [hg] at hguard
    exact transferExtra_noGuard (guardOK_ne hguard).1 (guardOK_ne hguard).2 (hgNC g hg) hte
  have h' := satWithRules_rules_sub (S := dropInertHeadObjPropRules o rules) h
    fun r hr => (List.mem_filter.mp hr).1
  obtain ⟨j, hj, hrolled⟩ := lowering_sound hL ctx.exact hg h'
  obtain ⟨concrete, static, hpart, -, -, -, hlazy⟩ := hL.part
  have hlz : ∀ r ∈ lazy, satisfiesDLSafeRule realBuiltinSem N j r := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hlazy r hr)
    obtain ⟨r0, hr0, he⟩ := (mem_partition_snd hpart).2 p hp
    rw [he]; exact hrolled _ (List.mem_map_of_mem hr0)
  have ha := hact j hlz
  refine sat_of_interp j fun ax hax => ?_
  simp only [List.mem_append, List.mem_map] at hax
  rcases hax with ((((hax | hax) | hax | hax) | hax) | hax)
  · exact hj ax (by simp [hax])
  · exact hj ax (by simp [hax])
  · exact hj ax (by simp [hax])
  · obtain ⟨p, hp, rfl⟩ := hax
    exact hj _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp)))
  · exact ha ax hax
  · exact hj ax (by simp [hax])

/-- **CEGAR completeness**: a `datatypeMap` model of the current CEGAR ontology with `extra` in
    which the lazy rules hold gives a model of `extra ++ o` with the rules under the official
    semantics, when the CEGAR ontology with `extra` is real-free. -/
theorem cegar_complete {o : Ontology} {N : List IRI} {rules : List SWRLRule} {NC : List IRI}
    {baseOnt : Ontology} {lazy : List SWRLRule} {act extra : List Axiom}
    (ctx : CegarCtx o N rules NC baseOnt lazy) (hte : TransferExtra NC extra)
    (hrf : (baseOnt ++ act ++ extra).realFree = true)
    (h : SatisfiableWithRules datatypeMap stdBuiltinSem N (baseOnt ++ act ++ extra) lazy) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N (extra ++ o) rules := by
  obtain ⟨g?, guardAxs, encAxs, more, rfl, hL, -⟩ := ctx.low
  obtain ⟨i, assign, hs, hr⟩ := (satisfiableWithRules_real_iff_builtins N hrf ctx.lazySafe).mp h
  have hsat := lowering_complete hL ctx.exact (transferExtra_quiet _ hte) _
    (fun ax hax => hs ax (by
      simp only [List.mem_append, List.mem_map] at hax ⊢
      rcases hax with (((hax | hax) | hax) | hax) | hax
      · exact .inl (.inl (.inl (.inl hax)))
      · exact .inl (.inl (.inl (.inr hax)))
      · exact .inl (.inl (.inr (.inl hax)))
      · exact .inl (.inl (.inr (.inr hax)))
      · exact .inr hax)) hr
  exact dropInert_satR_extra (transferExtra_objQuiet hte) hsat

/-- A pair or class witnessed for the current CEGAR ontology. -/
def ProbeSat (curOnt : Ontology) (N : List IRI) (lazy : List SWRLRule) (a b : IRI) : Prop :=
  SatisfiableWithRules datatypeMap stdBuiltinSem N (curOnt ++ [subWitness a b]) lazy

/-- A collected model: its class and non-subsumption witnesses hold for the current ontology. -/
def GoodModel (curOnt : Ontology) (N : List IRI) (lazy : List SWRLRule) (m : SROIQDModel) : Prop :=
  (∀ a, a ≠ thing → a ≠ nothing → modelWitnessesClassSat m a = true →
    ProbeSat curOnt N lazy a nothing) ∧
  (∀ a b, a ≠ thing → a ≠ nothing → b ≠ thing → b ≠ nothing →
    modelWitnessesNonSub m a b = true → ProbeSat curOnt N lazy a b)

theorem probeSat_of_interp {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule} {a b : IRI}
    (j : Interpretation datatypeMap) (hs : ∀ ax ∈ curOnt, axiomHolds j ax)
    (hr : ∀ r ∈ lazy, satisfiesDLSafeRule stdBuiltinSem N j r) {y : j.Object}
    (hy : classHolds j y (.intersection (.named a) (.complement (.named b)))) :
    ProbeSat curOnt N lazy a b :=
  satR_of_interp j (fun ax hax => by
    rcases List.mem_append.mp hax with hax | hax
    · exact hs ax hax
    · rw [List.mem_singleton.mp hax]; exact existsWitness_of j hy) hr

theorem goodModel_of_probe {P curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {m : SROIQDModel} (h : proposeAndVerifyModelForCEGAR P N lazy = .verifiedModel m)
    (hsub : ∀ ax ∈ curOnt, ax ∈ P) : GoodModel curOnt N lazy m := by
  obtain ⟨j, hs, hr, hcls, hnon⟩ := probe_verified h
  refine ⟨fun a hT hN hw => ?_, fun a b haT haN hbT hbN hw => ?_⟩
  · obtain ⟨x, hx⟩ := hcls a hT hN hw
    exact probeSat_of_interp j (fun ax hax => hs ax (hsub ax hax)) hr
      (y := x) ⟨hx, (j.nothingExt x)⟩
  · obtain ⟨x, hx⟩ := hnon a b haT haN hbT hbN hw
    exact probeSat_of_interp j (fun ax hax => hs ax (hsub ax hax)) hr hx

theorem probeSat_of_assertion {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {C : ClassExpr} {f : IRI} {m : SROIQDModel} {a b : IRI}
    (h : proposeAndVerifyModelForCEGAR (curOnt ++ [.classAssertion C (.named f)]) N lazy =
      .verifiedModel m)
    (hC : ∀ (j : Interpretation datatypeMap) y, classHolds j y C →
      classHolds j y (.intersection (.named a) (.complement (.named b)))) :
    ProbeSat curOnt N lazy a b := by
  obtain ⟨j, hs, hr, -, -⟩ := probe_verified h
  have hc := hs _ (List.mem_append_right _ (List.mem_singleton_self _))
  exact probeSat_of_interp j (fun ax hax => hs ax (List.mem_append_left _ hax)) hr (hC j _ hc)

theorem cegarVerifyPairs_violated {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {fresh : IRI} {subSet : Std.HashSet (IRI × IRI)} {a : IRI} :
    ∀ (ms : Array SROIQDModel) (bs : List IRI) (axs : List Axiom),
      cegarVerifyPairs curOnt N lazy fresh subSet a ms bs = .violated axs → ActOK N lazy axs
  | ms, [], axs, h => by simp [cegarVerifyPairs] at h
  | ms, b :: bs, axs, h => by
    unfold cegarVerifyPairs at h
    split at h
    · exact cegarVerifyPairs_violated _ _ _ h
    · split at h
      · exact cegarVerifyPairs_violated _ _ _ h
      · rename_i axs' hp
        cases h
        exact fun j hr => probe_violated hp j hr
      · cases h

theorem plainClass_spec {c : IRI} (h : plainClass c = true) : c ≠ thing ∧ c ≠ nothing := by
  simp only [plainClass, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact h

theorem cegarVerifyPairs_ok {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {fresh : IRI} {subSet : Std.HashSet (IRI × IRI)} {a : IRI} :
    ∀ (ms : Array SROIQDModel) (bs : List IRI) (ms' : Array SROIQDModel),
      (∀ m ∈ ms, GoodModel curOnt N lazy m) →
      cegarVerifyPairs curOnt N lazy fresh subSet a ms bs = .ok ms' →
      (∀ m ∈ ms', GoodModel curOnt N lazy m) ∧
      ∀ b ∈ bs, a ≠ b → subSet.contains (a, b) = false → ProbeSat curOnt N lazy a b
  | ms, [], ms', hg, h => by
    simp only [cegarVerifyPairs, CegarVerify.ok.injEq] at h
    subst h
    exact ⟨hg, fun _ h => nomatch h⟩
  | ms, b :: bs, ms', hg, h => by
    unfold cegarVerifyPairs at h
    split at h
    · rename_i hc
      obtain ⟨hg', hrest⟩ := cegarVerifyPairs_ok ms bs ms' hg h
      refine ⟨hg', fun b' hb' hne hcon => ?_⟩
      rcases List.mem_cons.mp hb' with rfl | hb'
      · simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hc
        rcases hc with (hc | hc) | ⟨⟨ha, hb⟩, hc⟩
        · exact absurd hc hne
        · rw [hc] at hcon; cases hcon
        · obtain ⟨m, hm, hw⟩ := array_any_mem hc
          exact (hg m hm).2 a b' (plainClass_spec ha).1 (plainClass_spec ha).2
            (plainClass_spec hb).1 (plainClass_spec hb).2 hw
      · exact hrest b' hb' hne hcon
    · split at h
      · rename_i m hp
        have hgm : GoodModel curOnt N lazy m :=
          goodModel_of_probe hp fun ax hax => List.mem_append_left _ hax
        obtain ⟨hg', hrest⟩ := cegarVerifyPairs_ok (ms.push m) bs ms'
          (fun m' hm' => by
            rcases Array.mem_push.mp hm' with hm' | rfl
            · exact hg m' hm'
            · exact hgm) h
        refine ⟨hg', fun b' hb' hne hcon => ?_⟩
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact probeSat_of_assertion hp fun _ _ hy => hy
        · exact hrest b' hb' hne hcon
      · cases h
      · cases h

theorem cegarWitnessClass_ok {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {fresh : IRI} {ms ms' : Array SROIQDModel} {a : IRI}
    (hg : ∀ m ∈ ms, GoodModel curOnt N lazy m)
    (h : cegarWitnessClass curOnt N lazy fresh ms a = .ok ms') :
    (∀ m ∈ ms', GoodModel curOnt N lazy m) ∧ ProbeSat curOnt N lazy a nothing := by
  unfold cegarWitnessClass at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨m, hm, hw⟩ := array_any_mem hc.2
    exact ⟨hg, (hg m hm).1 a (plainClass_spec hc.1).1 (plainClass_spec hc.1).2 hw⟩
  · split at h
    · rename_i m hp
      cases h
      refine ⟨fun m' hm' => ?_, probeSat_of_assertion hp fun j y hy => ⟨hy, j.nothingExt y⟩⟩
      rcases Array.mem_push.mp hm' with hm' | rfl
      · exact hg m' hm'
      · exact goodModel_of_probe hp fun ax hax => List.mem_append_left _ hax
    · cases h
    · cases h

theorem cegarWitnessClass_violated {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {fresh : IRI} {ms : Array SROIQDModel} {a : IRI} {axs : List Axiom}
    (h : cegarWitnessClass curOnt N lazy fresh ms a = .violated axs) : ActOK N lazy axs := by
  unfold cegarWitnessClass at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i axs' hp
      cases h
      exact fun j hr => probe_violated hp j hr
    · cases h

theorem cegarVerifyClasses_violated {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {fresh : IRI} {subSet : Std.HashSet (IRI × IRI)} {cls : List IRI} :
    ∀ (ms : Array SROIQDModel) (as : List IRI) (axs : List Axiom),
      cegarVerifyClasses curOnt N lazy fresh subSet cls ms as = .violated axs → ActOK N lazy axs
  | ms, [], axs, h => by simp [cegarVerifyClasses] at h
  | ms, a :: as, axs, h => by
    unfold cegarVerifyClasses at h
    split at h
    · split at h
      · exact cegarVerifyClasses_violated _ _ _ h
      · exact cegarVerifyPairs_violated _ _ _ h
    · exact cegarWitnessClass_violated h

theorem cegarVerifyClasses_ok {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {fresh : IRI} {subSet : Std.HashSet (IRI × IRI)} {cls : List IRI} :
    ∀ (ms : Array SROIQDModel) (as : List IRI) (ms' : Array SROIQDModel),
      (∀ m ∈ ms, GoodModel curOnt N lazy m) →
      cegarVerifyClasses curOnt N lazy fresh subSet cls ms as = .ok ms' →
      ∀ a ∈ as, ProbeSat curOnt N lazy a nothing ∧
        ∀ b ∈ cls, a ≠ b → subSet.contains (a, b) = false → ProbeSat curOnt N lazy a b
  | ms, [], ms', _, _ => fun _ h => nomatch h
  | ms, a :: as, ms', hg, h => by
    unfold cegarVerifyClasses at h
    split at h
    · rename_i ms1 hw
      obtain ⟨hg1, hsat⟩ := cegarWitnessClass_ok hg hw
      split at h
      · rename_i ms2 hp
        obtain ⟨hg2, hpairs⟩ := cegarVerifyPairs_ok ms1 cls ms2 hg1 hp
        have ih := cegarVerifyClasses_ok ms2 as ms' hg2 h
        intro a' ha'
        rcases List.mem_cons.mp ha' with rfl | ha'
        · exact ⟨hsat, hpairs⟩
        · exact ih a' ha'
      · rename_i hne
        exact absurd h (hne ms')
    · rename_i hne
      exact absurd h (hne ms')

theorem parMapCEGAR_eq {α β : Type} (numWorkers : Nat) (f : α → β) (xs : List α) :
    parMapCEGAR numWorkers f xs = xs.map f := by
  unfold parMapCEGAR
  split
  · rfl
  · simp [List.map_map, Task.spawn]

/-- Invariant for `CegarWitnessCache`: every cached class and non-subsumption pair is a sound
    witness for `curOnt` with `lazy`. -/
def CacheGood (curOnt : Ontology) (N : List IRI) (lazy : List SWRLRule)
    (cache : CegarWitnessCache) : Prop :=
  (∀ a, cache.sat.contains a = true → ProbeSat curOnt N lazy a nothing) ∧
  (∀ a b, cache.nonSub.contains (a, b) = true → ProbeSat curOnt N lazy a b)

theorem cacheGood_empty (curOnt : Ontology) (N : List IRI) (lazy : List SWRLRule) :
    CacheGood curOnt N lazy {} :=
  ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩

theorem CegarWitnessCache.addModel_good {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {cls : List IRI} {subSet : Std.HashSet (IRI × IRI)} {cache : CegarWitnessCache}
    {m : SROIQDModel} (hc : CacheGood curOnt N lazy cache) (hm : GoodModel curOnt N lazy m) :
    CacheGood curOnt N lazy (cache.addModel cls subSet m) := by
  unfold CegarWitnessCache.addModel
  dsimp only
  constructor
  · have hsat : ∀ (l : List IRI) (s : Std.HashSet IRI),
        (∀ a, s.contains a = true → ProbeSat curOnt N lazy a nothing) →
        (∀ a ∈ l, a ≠ thing ∧ a ≠ nothing) →
        ∀ a, (l.foldl (fun s c =>
          if s.contains c || ((SROIQD.ModelIndex.build m).atomWorlds.getD c []).isEmpty then s
          else s.insert c) s).contains a = true → ProbeSat curOnt N lazy a nothing := by
      intro l
      induction l with
      | nil => intro s hs _ a ha; exact hs a ha
      | cons c rest ih =>
        intro s hs hplain a ha
        refine ih (if s.contains c || ((SROIQD.ModelIndex.build m).atomWorlds.getD c []).isEmpty then s
          else s.insert c) ?_ (fun x hx => hplain x (List.mem_cons_of_mem c hx)) a ha
        intro x hx
        split at hx
        · exact hs x hx
        · rename_i hcond
          rw [Std.HashSet.contains_insert] at hx
          rcases Bool.or_eq_true _ _ |>.mp hx with heq | hx'
          · rw [beq_iff_eq] at heq; subst heq
            have hne := hplain c (List.mem_cons_self ..)
            cases hws : (SROIQD.ModelIndex.build m).atomWorlds.getD c [] with
            | nil => simp [hws] at hcond
            | cons w ws =>
              have hw : m.graph.atom c w = true :=
                (SROIQD.ModelIndex.mem_atomWorlds_iff m c w).mp (by rw [hws]; simp)
              exact hm.1 c hne.1 hne.2 (List.any_eq_true.mpr ⟨w, List.mem_finRange w, hw⟩)
          · exact hs x hx'
    exact hsat (cls.filter plainClass) cache.sat hc.1
      (fun a ha => plainClass_spec (List.mem_filter.mp ha).2)
  · have hinner : ∀ (a : IRI) (l : List IRI) (s : Std.HashSet (IRI × IRI)),
        a ≠ thing → a ≠ nothing →
        (∀ x y, s.contains (x, y) = true → ProbeSat curOnt N lazy x y) →
        (∀ b ∈ l, b ≠ thing ∧ b ≠ nothing) →
        ∀ x y, (l.foldl (fun acc' b =>
          if a == b || subSet.contains (a, b) || acc'.contains (a, b) then acc'
          else if ((SROIQD.ModelIndex.build m).atomWorlds.getD a []).any
              (fun w => !(SROIQD.ModelIndex.build m).atomSet.lookup b w)
          then acc'.insert (a, b) else acc') s).contains (x, y) = true →
        ProbeSat curOnt N lazy x y := by
      intro a l
      induction l with
      | nil => intro s _ _ hs _ x y hxy; exact hs x y hxy
      | cons b rest ih =>
        intro s haT haN hs hplain x y hxy
        refine ih (if a == b || subSet.contains (a, b) || s.contains (a, b) then s
          else if ((SROIQD.ModelIndex.build m).atomWorlds.getD a []).any
              (fun w => !(SROIQD.ModelIndex.build m).atomSet.lookup b w)
          then s.insert (a, b) else s) haT haN ?_ (fun z hz => hplain z (List.mem_cons_of_mem b hz)) x y hxy
        intro u v huv
        split at huv
        · exact hs u v huv
        · split at huv
          · rename_i hany
            rw [Std.HashSet.contains_insert] at huv
            rcases Bool.or_eq_true _ _ |>.mp huv with heq | huv'
            · simp only [beq_iff_eq, Prod.mk.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
              have hb := hplain b (List.mem_cons_self ..)
              obtain ⟨w, hwA, hwNotB⟩ := List.any_eq_true.mp hany
              have hA : m.graph.atom a w = true :=
                (SROIQD.ModelIndex.mem_atomWorlds_iff m a w).mp hwA
              have hB : m.graph.atom b w = false := by
                rw [← SROIQD.ModelIndex.atomSet_eq m b w, ← PackedIndex.lookup_eq_containsAt]
                simpa using hwNotB
              exact hm.2 a b haT haN hb.1 hb.2
                (List.any_eq_true.mpr ⟨w, List.mem_finRange w, by simp [hA, hB]⟩)
            · exact hs u v huv'
          · exact hs u v huv
    have houter : ∀ (l : List IRI) (s : Std.HashSet (IRI × IRI)),
        (∀ x y, s.contains (x, y) = true → ProbeSat curOnt N lazy x y) →
        (∀ a ∈ l, a ≠ thing ∧ a ≠ nothing) →
        ∀ x y, (l.foldl (fun acc a =>
          let ws := (SROIQD.ModelIndex.build m).atomWorlds.getD a []
          if ws.isEmpty then acc
          else (cls.filter plainClass).foldl (fun acc' b =>
            if a == b || subSet.contains (a, b) || acc'.contains (a, b) then acc'
            else
              let hasAtom := (SROIQD.ModelIndex.build m).atomSet.lookup b
              if ws.any (fun w => !hasAtom w) then acc'.insert (a, b) else acc') acc) s).contains
          (x, y) = true → ProbeSat curOnt N lazy x y := by
      intro l
      induction l with
      | nil => intro s hs _ x y hxy; exact hs x y hxy
      | cons a rest ih =>
        intro s hs hplain x y hxy
        refine ih _ ?_ (fun z hz => hplain z (List.mem_cons_of_mem a hz)) x y hxy
        intro u v huv
        dsimp only at huv
        split at huv
        · exact hs u v huv
        · have ha := hplain a (List.mem_cons_self ..)
          exact hinner a (cls.filter plainClass) s ha.1 ha.2 hs
            (fun z hz => plainClass_spec (List.mem_filter.mp hz).2) u v huv
    exact houter (cls.filter plainClass) cache.nonSub hc.2
      (fun a ha => plainClass_spec (List.mem_filter.mp ha).2)

private theorem takeMatching_acc_subset {α : Type} (keep : α → Bool) :
    ∀ (rem : Nat) (xs acc : List α) {batch rest : List α},
      takeMatching keep rem xs acc = (batch, rest) → ∀ z ∈ acc, z ∈ batch
  | 0, _, _, _, _, h, z, hz => by
    simp only [takeMatching, Prod.mk.injEq] at h
    rw [← h.1]; exact List.mem_reverse.mpr hz
  | _ + 1, [], _, _, _, h, z, hz => by
    simp only [takeMatching, Prod.mk.injEq] at h
    rw [← h.1]; exact List.mem_reverse.mpr hz
  | rem + 1, x :: xs, acc, _, _, h, z, hz => by
    unfold takeMatching at h
    split at h
    · exact takeMatching_acc_subset keep rem xs (x :: acc) h z (List.mem_cons_of_mem x hz)
    · exact takeMatching_acc_subset keep (rem + 1) xs acc h z hz

theorem takeMatching_empty_rest {α : Type} (keep : α → Bool) :
    ∀ (rem : Nat) (xs acc : List α) {rest : List α},
      0 < rem → takeMatching keep rem xs acc = ([], rest) → rest = []
  | 0, _, _, _, hr, _ => absurd hr (Nat.lt_irrefl 0)
  | _ + 1, [], _, _, _, h => by
    simp only [takeMatching, Prod.mk.injEq] at h; exact h.2.symm
  | rem + 1, x :: xs, acc, rest, _, h => by
    unfold takeMatching at h
    split at h
    · exfalso
      have := takeMatching_acc_subset keep rem xs (x :: acc) h x (List.mem_cons_self ..)
      cases this
    · exact takeMatching_empty_rest keep (rem + 1) xs acc (Nat.succ_pos rem) h

theorem takeMatching_spec {α : Type} (keep : α → Bool) :
    ∀ (rem : Nat) (xs acc : List α) {batch rest : List α},
      takeMatching keep rem xs acc = (batch, rest) →
      (∀ x ∈ batch, x ∈ acc ∨ (x ∈ xs ∧ keep x = true)) ∧
      (∀ x ∈ rest, x ∈ xs) ∧
      (∀ x ∈ xs, x ∈ batch ∨ x ∈ rest ∨ keep x = false)
  | 0, xs, acc, batch, rest, h => by
    simp only [takeMatching, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => .inl (List.mem_reverse.mp hx), fun _ hx => hx, fun _ hx => .inr (.inl hx)⟩
  | _ + 1, [], acc, batch, rest, h => by
    simp only [takeMatching, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => .inl (List.mem_reverse.mp hx), fun _ hx => (by cases hx), fun _ hx => (by cases hx)⟩
  | rem + 1, x :: xs, acc, batch, rest, h => by
    unfold takeMatching at h
    split at h
    · rename_i hk
      obtain ⟨hb, hr, hcov⟩ := takeMatching_spec keep rem xs (x :: acc) h
      refine ⟨fun y hy => ?_, fun y hy => List.mem_cons_of_mem x (hr y hy), fun y hy => ?_⟩
      · rcases hb y hy with hy' | ⟨hy', hky⟩
        · rcases List.mem_cons.mp hy' with rfl | hy'
          · exact .inr ⟨List.mem_cons_self .., hk⟩
          · exact .inl hy'
        · exact .inr ⟨List.mem_cons_of_mem x hy', hky⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact .inl (takeMatching_acc_subset keep rem xs (y :: acc) h y (List.mem_cons_self ..))
        · rcases hcov y hy with h1 | h2 | h3
          · exact .inl h1
          · exact .inr (.inl h2)
          · exact .inr (.inr h3)
    · rename_i hk
      simp only [Bool.not_eq_true] at hk
      obtain ⟨hb, hr, hcov⟩ := takeMatching_spec keep (rem + 1) xs acc h
      refine ⟨fun y hy => ?_, fun y hy => List.mem_cons_of_mem x (hr y hy), fun y hy => ?_⟩
      · rcases hb y hy with hy' | ⟨hy', hky⟩
        · exact .inl hy'
        · exact .inr ⟨List.mem_cons_of_mem x hy', hky⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact .inr (.inr hk)
        · rcases hcov y hy with h1 | h2 | h3
          · exact .inl h1
          · exact .inr (.inl h2)
          · exact .inr (.inr h3)

theorem mergeBatchResults_violated {cls : List IRI} {subSet : Std.HashSet (IRI × IRI)}
    {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule} :
    ∀ {α : Type} {f : α → Ontology} (xs : List α) (cache : CegarWitnessCache) (axs : List Axiom),
      (∀ x ∈ xs, ∀ ax ∈ curOnt, ax ∈ f x) →
      mergeBatchResults cls subSet cache
        (xs.map fun x => proposeAndVerifyModelForCEGAR (f x) N lazy) = .error (some axs) →
      ActOK N lazy axs
  | _, _, [], _, _, _, h => by simp [mergeBatchResults] at h
  | _, f, x :: xs, cache, axs, hsub, h => by
    simp only [List.map_cons] at h
    cases hp : proposeAndVerifyModelForCEGAR (f x) N lazy with
    | verifiedModel m =>
      rw [hp, mergeBatchResults] at h
      exact mergeBatchResults_violated xs (cache.addModel cls subSet m) axs
        (fun y hy => hsub y (List.mem_cons_of_mem x hy)) h
    | violated axs' =>
      rw [hp, mergeBatchResults] at h
      cases h
      exact fun j hr => probe_violated hp j hr
    | refuted =>
      rw [hp] at h; simp [mergeBatchResults] at h
    | unknown =>
      rw [hp] at h; simp [mergeBatchResults] at h

theorem mergeBatchResults_ok {α : Type} {cls : List IRI} {subSet : Std.HashSet (IRI × IRI)}
    {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule} {f : α → Ontology} :
    ∀ (xs : List α) (cache cache' : CegarWitnessCache),
      CacheGood curOnt N lazy cache →
      (∀ x ∈ xs, ∀ ax ∈ curOnt, ax ∈ f x) →
      mergeBatchResults cls subSet cache
        (xs.map fun x => proposeAndVerifyModelForCEGAR (f x) N lazy) = .ok cache' →
      CacheGood curOnt N lazy cache' ∧
      ∀ x ∈ xs, ∃ m, proposeAndVerifyModelForCEGAR (f x) N lazy = .verifiedModel m
  | [], cache, cache', hc, _, h => by
    simp only [List.map_nil, mergeBatchResults, Except.ok.injEq] at h
    subst h; exact ⟨hc, fun _ hx => nomatch hx⟩
  | x :: xs, cache, cache', hc, hsub, h => by
    simp only [List.map_cons] at h
    cases hp : proposeAndVerifyModelForCEGAR (f x) N lazy with
    | verifiedModel m =>
      rw [hp, mergeBatchResults] at h
      have hgm := goodModel_of_probe hp (hsub x (List.mem_cons_self ..))
      obtain ⟨hc', hall⟩ := mergeBatchResults_ok xs (cache.addModel cls subSet m) cache'
        (CegarWitnessCache.addModel_good hc hgm)
        (fun y hy => hsub y (List.mem_cons_of_mem x hy)) h
      exact ⟨hc', fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨m, hp⟩
        · exact hall y hy⟩
    | violated _ => rw [hp] at h; simp [mergeBatchResults] at h
    | refuted => rw [hp] at h; simp [mergeBatchResults] at h
    | unknown => rw [hp] at h; simp [mergeBatchResults] at h

theorem cegarVerifySatBatched_violated {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {fresh : IRI} {cls : List IRI} {subSet : Std.HashSet (IRI × IRI)} {numWorkers : Nat} :
    ∀ (fuel : Nat) (cache : CegarWitnessCache) (xs : List IRI) (probes : Nat) (axs : List Axiom),
      cegarVerifySatBatched curOnt N lazy fresh cls subSet numWorkers fuel cache xs probes =
        .violated axs → ActOK N lazy axs
  | 0, _, _, _, _, h => by simp [cegarVerifySatBatched] at h
  | _ + 1, _, [], _, _, h => by simp [cegarVerifySatBatched] at h
  | fuel + 1, cache, x :: xs, probes, axs, h => by
    unfold cegarVerifySatBatched at h
    dsimp only at h
    split at h
    · rw [Observability.emit_eq] at h; cases h
    · rw [parMapCEGAR_eq] at h
      split at h
      · exact cegarVerifySatBatched_violated fuel _ _ _ axs h
      · rename_i hm
        rw [Observability.emit_eq] at h; cases h
        exact mergeBatchResults_violated _ cache axs
          (fun _ _ ax hax => List.mem_append_left _ hax) hm
      · rw [Observability.emit_eq] at h; cases h

theorem cegarVerifySatBatched_ok {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {fresh : IRI} {cls : List IRI} {subSet : Std.HashSet (IRI × IRI)} {numWorkers : Nat} :
    ∀ (fuel : Nat) (cache cache' : CegarWitnessCache) (xs : List IRI) (probes : Nat),
      CacheGood curOnt N lazy cache →
      cegarVerifySatBatched curOnt N lazy fresh cls subSet numWorkers fuel cache xs probes =
        .ok cache' →
      CacheGood curOnt N lazy cache' ∧ ∀ a ∈ xs, ProbeSat curOnt N lazy a nothing
  | 0, _, _, _, _, _, h => by simp [cegarVerifySatBatched] at h
  | _ + 1, cache, cache', [], _, hc, h => by
    simp only [cegarVerifySatBatched, CegarCacheVerify.ok.injEq] at h
    subst h; exact ⟨hc, fun _ ha => nomatch ha⟩
  | fuel + 1, cache, cache', x :: xs, probes, hc, h => by
    unfold cegarVerifySatBatched at h
    dsimp only at h
    split at h
    · rename_i hemp
      rw [Observability.emit_eq] at h; cases h
      refine ⟨hc, fun a ha => ?_⟩
      cases htm : takeMatching (fun a => !(plainClass a && cache.sat.contains a))
          (max 1 numWorkers) (x :: xs) [] with
      | mk batch rest =>
        simp only [htm] at hemp
        have hbn : batch = [] := List.isEmpty_iff.mp hemp
        subst hbn
        have hrn : rest = [] := takeMatching_empty_rest _ _ _ _ (Nat.lt_of_lt_of_le (Nat.zero_lt_one) (Nat.le_max_left 1 numWorkers)) htm
        subst hrn
        obtain ⟨-, -, hcov⟩ := takeMatching_spec _ _ _ _ htm
        rcases hcov a ha with h1 | h2 | h3
        · cases h1
        · cases h2
        · simp only [Bool.not_eq_false', Bool.and_eq_true] at h3
          exact hc.1 a h3.2
    · rw [parMapCEGAR_eq] at h
      split at h
      · rename_i cache1 hm
        obtain ⟨hc1, hbatch⟩ := mergeBatchResults_ok _ cache cache1 hc
          (fun _ _ ax hax => List.mem_append_left _ hax) hm
        obtain ⟨hc', hrest⟩ := cegarVerifySatBatched_ok fuel cache1 cache' _ _ hc1 h
        cases htm : takeMatching (fun a => !(plainClass a && cache.sat.contains a))
            (max 1 numWorkers) (x :: xs) [] with
        | mk batch rest =>
          simp only [htm] at hbatch hrest
          obtain ⟨-, -, hcov⟩ := takeMatching_spec _ _ _ _ htm
          refine ⟨hc', fun a ha => ?_⟩
          rcases hcov a ha with h1 | h2 | h3
          · obtain ⟨m, hp⟩ := hbatch a h1
            exact probeSat_of_assertion hp fun j y hy => ⟨hy, j.nothingExt y⟩
          · exact hrest a h2
          · simp only [Bool.not_eq_false', Bool.and_eq_true] at h3
            exact hc.1 a h3.2
      · rw [Observability.emit_eq] at h; cases h
      · rw [Observability.emit_eq] at h; cases h

theorem cegarVerifyPairsBatched_violated {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {fresh : IRI} {cls : List IRI} {subSet : Std.HashSet (IRI × IRI)} {numWorkers : Nat} :
    ∀ (fuel : Nat) (cache : CegarWitnessCache) (xs : List (IRI × IRI)) (probes : Nat)
      (axs : List Axiom),
      cegarVerifyPairsBatched curOnt N lazy fresh cls subSet numWorkers fuel cache xs probes =
        .violated axs → ActOK N lazy axs
  | 0, _, _, _, _, h => by simp [cegarVerifyPairsBatched] at h
  | _ + 1, _, [], _, _, h => by simp [cegarVerifyPairsBatched] at h
  | fuel + 1, cache, x :: xs, probes, axs, h => by
    unfold cegarVerifyPairsBatched at h
    dsimp only at h
    split at h
    · rw [Observability.emit_eq] at h; cases h
    · rw [parMapCEGAR_eq] at h
      split at h
      · exact cegarVerifyPairsBatched_violated fuel _ _ _ axs h
      · rename_i hm
        rw [Observability.emit_eq] at h; cases h
        exact mergeBatchResults_violated _ cache axs
          (fun _ _ ax hax => List.mem_append_left _ hax) hm
      · rw [Observability.emit_eq] at h; cases h

theorem cegarVerifyPairsBatched_ok {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {fresh : IRI} {cls : List IRI} {subSet : Std.HashSet (IRI × IRI)} {numWorkers : Nat} :
    ∀ (fuel : Nat) (cache cache' : CegarWitnessCache) (xs : List (IRI × IRI)) (probes : Nat),
      CacheGood curOnt N lazy cache →
      cegarVerifyPairsBatched curOnt N lazy fresh cls subSet numWorkers fuel cache xs probes =
        .ok cache' →
      CacheGood curOnt N lazy cache' ∧
      ∀ p ∈ xs, p.1 ≠ p.2 → subSet.contains p = false → ProbeSat curOnt N lazy p.1 p.2
  | 0, _, _, _, _, _, h => by simp [cegarVerifyPairsBatched] at h
  | _ + 1, cache, cache', [], _, hc, h => by
    simp only [cegarVerifyPairsBatched, CegarCacheVerify.ok.injEq] at h
    subst h; exact ⟨hc, fun _ hp => nomatch hp⟩
  | fuel + 1, cache, cache', x :: xs, probes, hc, h => by
    unfold cegarVerifyPairsBatched at h
    dsimp only at h
    split at h
    · rename_i hemp
      rw [Observability.emit_eq] at h; cases h
      refine ⟨hc, fun p hp hne hns => ?_⟩
      cases htm : takeMatching (fun (p : IRI × IRI) =>
          p.1 != p.2 && !subSet.contains p && !(plainClass p.1 && plainClass p.2 && cache.nonSub.contains p))
          (max 1 numWorkers) (x :: xs) [] with
      | mk batch rest =>
        simp only [htm] at hemp
        have hbn : batch = [] := List.isEmpty_iff.mp hemp
        subst hbn
        have hrn : rest = [] := takeMatching_empty_rest _ _ _ _ (Nat.lt_of_lt_of_le (Nat.zero_lt_one) (Nat.le_max_left 1 numWorkers)) htm
        subst hrn
        obtain ⟨-, -, hcov⟩ := takeMatching_spec _ _ _ _ htm
        rcases hcov p hp with h1 | h2 | h3
        · cases h1
        · cases h2
        · simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false',
            Bool.and_eq_true] at h3
          rcases h3 with (h3 | h3) | h3
          · exact absurd h3 hne
          · rw [h3] at hns; cases hns
          · exact hc.2 p.1 p.2 h3.2
    · rw [parMapCEGAR_eq] at h
      split at h
      · rename_i cache1 hm
        obtain ⟨hc1, hbatch⟩ := mergeBatchResults_ok _ cache cache1 hc
          (fun _ _ ax hax => List.mem_append_left _ hax) hm
        obtain ⟨hc', hrest⟩ := cegarVerifyPairsBatched_ok fuel cache1 cache' _ _ hc1 h
        cases htm : takeMatching (fun (p : IRI × IRI) =>
            p.1 != p.2 && !subSet.contains p && !(plainClass p.1 && plainClass p.2 && cache.nonSub.contains p))
            (max 1 numWorkers) (x :: xs) [] with
        | mk batch rest =>
          simp only [htm] at hbatch hrest
          obtain ⟨-, -, hcov⟩ := takeMatching_spec _ _ _ _ htm
          refine ⟨hc', fun p hp hne hns => ?_⟩
          rcases hcov p hp with h1 | h2 | h3
          · obtain ⟨m, hp'⟩ := hbatch p h1
            exact probeSat_of_assertion hp' fun _ _ hy => hy
          · exact hrest p h2 hne hns
          · simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false',
              Bool.and_eq_true] at h3
            rcases h3 with (h3 | h3) | h3
            · exact absurd h3 hne
            · rw [h3] at hns; cases hns
            · exact hc.2 p.1 p.2 h3.2
      · rw [Observability.emit_eq] at h; cases h
      · rw [Observability.emit_eq] at h; cases h

theorem cegarVerifyClassesCached_violated {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {fresh : IRI} {subSet : Std.HashSet (IRI × IRI)} {cls : List IRI} {numWorkers : Nat}
    {cache0 : CegarWitnessCache} {satClasses : List IRI} {axs : List Axiom}
    (h : cegarVerifyClassesCached curOnt N lazy fresh subSet cls numWorkers cache0 satClasses =
      .violated axs) : ActOK N lazy axs := by
  unfold cegarVerifyClassesCached at h
  split at h
  · exact cegarVerifyPairsBatched_violated _ _ _ _ axs h
  · exact cegarVerifySatBatched_violated _ _ _ _ axs h

theorem cegarVerifyClassesCached_ok {curOnt : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {fresh : IRI} {subSet : Std.HashSet (IRI × IRI)} {cls : List IRI} {numWorkers : Nat}
    {cache0 cache' : CegarWitnessCache} {satClasses : List IRI}
    (hc0 : CacheGood curOnt N lazy cache0)
    (h : cegarVerifyClassesCached curOnt N lazy fresh subSet cls numWorkers cache0 satClasses =
      .ok cache') :
    ∀ a ∈ satClasses, ProbeSat curOnt N lazy a nothing ∧
      ∀ b ∈ cls, a ≠ b → subSet.contains (a, b) = false → ProbeSat curOnt N lazy a b := by
  unfold cegarVerifyClassesCached at h
  split at h
  · rename_i cache1 hsat
    obtain ⟨hc1, hsatAll⟩ := cegarVerifySatBatched_ok _ cache0 cache1 satClasses 0 hc0 hsat
    obtain ⟨-, hpairs⟩ := cegarVerifyPairsBatched_ok _ cache1 cache' _ 0 hc1 h
    intro a ha
    refine ⟨hsatAll a ha, fun b hb hne hns => ?_⟩
    exact hpairs (a, b) (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩) hne hns
  · rename_i hne
    exact absurd h (hne cache')

theorem contains_fold_of_mem {α : Type} [BEq α] [LawfulBEq α] [Hashable α] {x : α} :
    ∀ (l : List α) (s : Std.HashSet α), (x ∈ l ∨ s.contains x = true) →
      (l.foldl (fun acc v => acc.insert v) s).contains x = true
  | [], _, h => by
    rcases h with h | h
    · cases h
    · exact h
  | a :: rest, s, h => by
    refine contains_fold_of_mem rest _ ?_
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr (by simp)
      · exact .inl h
    · exact .inr (by rw [Std.HashSet.contains_insert]; simp [h])

theorem subWitness_realFree {L : Ontology} (a b : IRI) (h : L.realFree = true) :
    (L ++ [subWitness a b]).realFree = true :=
  realFree_append h (by
    simp [Ontology.realFree, Axiom.realFree, existsWitnessAxiom, ClassExpr.realFree])

/-- An entailment of the current CEGAR ontology is an entailment with the rules. -/
theorem entR_of_cegar {o : Ontology} {N : List IRI} {rules : List SWRLRule} {NC : List IRI}
    {baseOnt : Ontology} {lazy : List SWRLRule} {act : List Axiom} {a b : IRI}
    (ctx : CegarCtx o N rules NC baseOnt lazy) (hact : ActOK N lazy act) (ha : a ∈ NC)
    (hb : b ∈ NC ∨ b = nothing)
    (he : Entails realDatatypeMap (baseOnt ++ act) [.subClassOf (.named a) (.named b)]) :
    EntailsWithRules realDatatypeMap realBuiltinSem N o rules
      [.subClassOf (.named a) (.named b)] := by
  refine Classical.byContradiction fun hn => ?_
  have h1 := (counterexample_satWithRules_iff realBuiltinSem N o rules (negate_named_sub a b)).mpr hn
  have h2 := cegar_sound ctx hact (.inr ⟨a, b, rfl, ha, hb⟩) h1
  exact (counterexample_sat_iff (dm := realDatatypeMap) _ (negate_named_sub a b)).mp
    (satisfiable_append_comm.mp h2) he

/-- A probe witness of `a ⋢ b` refutes the entailment with the rules. -/
theorem notEntR_of_probe {o : Ontology} {N : List IRI} {rules : List SWRLRule} {NC : List IRI}
    {baseOnt : Ontology} {lazy : List SWRLRule} {act : List Axiom} {a b : IRI}
    (ctx : CegarCtx o N rules NC baseOnt lazy) (ha : a ∈ NC) (hb : b ∈ NC ∨ b = nothing)
    (hrf : (baseOnt ++ act).realFree = true) (hp : ProbeSat (baseOnt ++ act) N lazy a b) :
    ¬ EntailsWithRules realDatatypeMap realBuiltinSem N o rules
      [.subClassOf (.named a) (.named b)] :=
  (counterexample_satWithRules_iff realBuiltinSem N o rules (negate_named_sub a b)).mp
    (cegar_complete ctx (.inr ⟨a, b, rfl, ha, hb⟩) (subWitness_realFree a b hrf) hp)

theorem notSatR_of_cegar {o : Ontology} {N : List IRI} {rules : List SWRLRule} {NC : List IRI}
    {baseOnt : Ontology} {lazy : List SWRLRule} {act : List Axiom}
    (ctx : CegarCtx o N rules NC baseOnt lazy) (hact : ActOK N lazy act)
    (hn : ¬ Satisfiable realDatatypeMap (baseOnt ++ act)) :
    ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := fun hs => by
  have := cegar_sound ctx hact (.inl rfl) (extra := []) hs
  rw [List.append_nil] at this
  exact hn this

theorem actOK_append {N : List IRI} {lazy : List SWRLRule} {a b : List Axiom}
    (ha : ActOK N lazy a) (hb : ActOK N lazy b) : ActOK N lazy (a ++ b) := fun j hr ax hax => by
  rcases List.mem_append.mp hax with h | h
  · exact ha j hr ax h
  · exact hb j hr ax h

/-- **The CEGAR loop is exact** on certified inputs: every hierarchy it returns over `NC` is exact
    for `o` with the rules under the official semantics. -/
theorem cegarLoop_correct {o : Ontology} {N : List IRI} {rules : List SWRLRule} {NC : List IRI}
    {baseOnt : Ontology} {lazy : List SWRLRule} (ctx : CegarCtx o N rules NC baseOnt lazy)
    {decls : List FunctionalSyntax.EntityDecl} {guard? : Option IRI} {fresh : IRI} {w : Nat}
    {pp : Bool} {strategy : Strategy} :
    ∀ (n : Nat) (active : List Axiom) (h : ClassHierarchy) (g : Option IRI),
      ActOK N lazy active →
      cegarClassifyLoop baseOnt decls N lazy guard? fresh w pp strategy (some NC) true n active =
        some (h, g) →
      HierarchyCorrectR N o rules NC h
  | 0, _, _, _, _, hl => by simp [cegarClassifyLoop] at hl
  | n + 1, active, h, g, hact, hl => by
    unfold cegarClassifyLoop at hl
    simp only [Bool.true_and] at hl
    split at hl
    · cases hl
    rename_i hrf
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hrf
    split at hl
    · cases hl
    rename_i h0 hcl
    have hc := Classifiers.classifyOntologyFastRuntime_correct (Classification.RealAgree.of_realFree hrf) hcl
    simp only [Option.getD_some] at hc
    split at hl
    · -- inconsistent
      rename_i hcons
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, -⟩ := hl
      simp only [Bool.not_eq_true'] at hcons
      refine ⟨fun _ => notSatR_of_cegar ctx hact (hc.1 hcons), fun ht => ?_⟩
      rw [hcons] at ht; cases ht
    rename_i hcons
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hcons
    split at hl
    · rename_i m0 hm0
      split at hl
      · -- verified
        rename_i cache' hver
        rw [Observability.timed_eq] at hver
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, -⟩ := hl
        obtain ⟨hsat0, hunsat, hsub⟩ := hc.2 hcons
        have hg0 : GoodModel (baseOnt ++ active) N lazy m0 :=
          goodModel_of_probe hm0 fun _ h => h
        have hc0 : CacheGood (baseOnt ++ active) N lazy
            (CegarWitnessCache.addModel NC (h0.subsumptions.foldl (fun s p => s.insert p) {}) {} m0) :=
          CegarWitnessCache.addModel_good (cacheGood_empty _ _ _) hg0
        have hv := cegarVerifyClassesCached_ok hc0 hver
        -- a class outside the unsatisfiable list is witnessed
        have hwit : ∀ a ∈ NC, a ∉ h0.unsatisfiable →
            ProbeSat (baseOnt ++ active) N lazy a nothing ∧
            ∀ b ∈ NC, a ≠ b → (a, b) ∉ h0.subsumptions → ProbeSat (baseOnt ++ active) N lazy a b := by
          intro a ha hau
          have hmem : a ∈ NC.filter fun c =>
              !(h0.unsatisfiable.foldl (fun s c => s.insert c) ({} : Std.HashSet IRI)).contains c := by
            refine List.mem_filter.mpr ⟨ha, ?_⟩
            simp only [Bool.not_eq_true']
            cases hct : (h0.unsatisfiable.foldl (fun s c => s.insert c)
                ({} : Std.HashSet IRI)).contains a
            · rfl
            · exact absurd (mem_of_contains_fold hct) hau
          obtain ⟨hs1, hs2⟩ := hv a hmem
          refine ⟨hs1, fun b hb hne hns => hs2 b hb hne ?_⟩
          cases hct : (h0.subsumptions.foldl (fun s p => s.insert p)
              ({} : Std.HashSet (IRI × IRI))).contains (a, b)
          · rfl
          · exact absurd (mem_of_contains_fold hct) hns
        refine ⟨fun hf => (by rw [hcons] at hf; cases hf), fun _ => ⟨?_, fun c => ?_, fun a b => ?_⟩⟩
        · obtain ⟨j, hs, hr, -, -⟩ := probe_verified hm0
          have := cegar_complete ctx (.inl rfl) (extra := []) (by rw [List.append_nil]; exact hrf)
            (by rw [List.append_nil]; exact satR_of_interp j hs hr)
          simpa using this
        · rw [hunsat c]
          constructor
          · rintro ⟨hc', he⟩; exact ⟨hc', entR_of_cegar ctx hact hc' (.inr rfl) he⟩
          · rintro ⟨hc', he⟩
            refine ⟨hc', Classical.byContradiction fun hn => ?_⟩
            have hnu : c ∉ h0.unsatisfiable := fun hu => hn ((hunsat c).mp hu).2
            exact notEntR_of_probe ctx hc' (.inr rfl) hrf (hwit c hc' hnu).1 he
        · rw [hsub a b]
          constructor
          · rintro ⟨ha, hb, he⟩; exact ⟨ha, hb, entR_of_cegar ctx hact ha (.inl hb) he⟩
          · rintro ⟨ha, hb, he⟩
            refine ⟨ha, hb, Classical.byContradiction fun hn => ?_⟩
            have hns : (a, b) ∉ h0.subsumptions := fun hs => hn ((hsub a b).mp hs).2.2
            by_cases hab : a = b
            · subst hab; exact hn (entails_sub_refl _ a)
            by_cases hau : a ∈ h0.unsatisfiable
            · exact hn (entails_sub_of_bot b ((hunsat a).mp hau).2)
            exact notEntR_of_probe ctx ha (.inl hb) hrf ((hwit a ha hau).2 b hb hab hns) he
      · rename_i axs hver
        rw [Observability.timed_eq] at hver
        exact cegarLoop_correct ctx n _ h g
          (actOK_append hact (cegarVerifyClassesCached_violated hver)) hl
      · cases hl
    · rename_i axs hp
      exact cegarLoop_correct ctx n _ h g
        (actOK_append hact fun j hr => probe_violated hp j hr) hl
    · -- refuted
      rename_i hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, -⟩ := hl
      refine ⟨fun _ => notSatR_of_cegar ctx hact fun hs =>
        probe_refuted hp ((satisfiable_real_iff hrf).mpr hs), fun ht => by cases ht⟩
    · cases hl

/-- **Lazy CEGAR classification is exact** on certified inputs, for restricted classification. -/
theorem classifyRulesCEGAR_correct {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {rules : List SWRLRule} {NC : List IRI} {w : Nat} {pp : Bool} {rounds budget : Nat}
    {strategy : Strategy} {h : ClassHierarchy} {g : Option IRI}
    (hcl : classifyRulesCEGAR o decls rules w pp rounds budget strategy (some NC) true =
      some (h, g)) :
    HierarchyCorrectR (collectNamedIndividuals o rules (declaredInds decls)) o rules NC h := by
  unfold classifyRulesCEGAR at hcl
  simp only [Option.getD_some, Bool.not_true, Bool.false_or] at hcl
  split at hcl
  · cases hcl
  rename_i guard? guardAxs eagerAxs lazy hpart
  split at hcl
  · cases hcl
  rename_i hgate
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Option.all_eq_true] at hgate
  obtain ⟨⟨hfresh, hexact⟩, hsafe⟩ := hgate
  have hfresh' : ∀ g, guard? = some g → guardFresh g o rules NC = true := fun g hg => by
    have := hfresh; rw [hg] at this; exact this g rfl
  obtain ⟨encAxs, more, heq, hL⟩ := partitionCEGAR_ok hpart hfresh'
  have ctx : CegarCtx o (collectNamedIndividuals o rules (declaredInds decls)) rules NC
      (o ++ guardAxs ++ eagerAxs) lazy :=
    ⟨⟨guard?, guardAxs, encAxs, more, by rw [heq], hL,
      fun g hg => (guardFresh_spec (hfresh' g hg)).2.2.2.2⟩, hexact, hsafe⟩
  split at hcl
  · rename_i hemp
    rw [List.isEmpty_iff] at hemp
    subst hemp
    split at hcl
    · cases hcl
    rename_i hrf
    simp only [Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hrf
    obtain ⟨h', hcl', hh⟩ := Option.map_eq_some_iff.mp hcl
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, -⟩ := hh
    have hc := Classifiers.classifyOntologyFastRuntime_correct (Classification.RealAgree.of_realFree hrf) hcl'
    simp only [Option.getD_some] at hc
    have hact : ActOK (collectNamedIndividuals o rules (declaredInds decls)) [] [] :=
      fun _ _ _ h => nomatch h
    refine hierarchyCorrectR_of_exact (fun extra hte => ⟨fun hs => ?_, fun hs => ?_⟩) hc
    · have := cegar_sound ctx hact hte hs
      simpa using this
    · have hrf' : (o ++ guardAxs ++ eagerAxs ++ [] ++ extra).realFree = true := by
        rw [List.append_nil]
        rcases hte with rfl | ⟨a, b, rfl, -, -⟩
        · simpa using hrf
        · exact subWitness_realFree a b hrf
      refine cegar_complete ctx hte hrf' ?_
      obtain ⟨i, assign, hi⟩ := (satisfiable_real_iff hrf').mpr (by simpa using hs)
      exact ⟨i, assign, hi, fun _ h => nomatch h⟩
  · exact cegarLoop_correct ctx _ [] h g (fun _ _ _ h => nomatch h) hcl

end Cegar


/-! ## 6. The exact `owl:real` tableau -/

section RealDecide

theorem realDecide_entailed {L : Ontology} {a b : IRI} {e : Bool}
    (h : (Termination.WiderData.decideRealOntology? (subWitness a b :: L)).map (!·) = some e) :
    e = true ↔ Entails realDatatypeMap L [.subClassOf (.named a) (.named b)] := by
  obtain ⟨ans, hans, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := Termination.WiderData.decideRealOntology_iff hans
  have h2 := counterexample_sat_iff (dm := realDatatypeMap) L (negate_named_sub a b)
  cases ans
  · simp only [Bool.not_false, true_iff]
    exact Classical.byContradiction fun hn => absurd (h1.mpr (h2.mpr hn)) (by simp)
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    exact h2.mp (h1.mp rfl)

/-- **The `owl:real` tableau classification is exact.** -/
theorem classifyByRealDecide_correct {L : Ontology} {NC : List IRI} {h : ClassHierarchy}
    (hcl : classifyByRealDecide L NC = some h) : HierarchyCorrect realDatatypeMap L NC h := by
  simp only [classifyByRealDecide, bind, Option.bind_eq_some_iff] at hcl
  obtain ⟨cons, hcons, hcl⟩ := hcl
  have hc := Termination.WiderData.decideRealOntology_iff hcons
  split at hcl
  · rename_i hf
    simp only [pure, Option.some.injEq] at hcl
    subst hcl
    simp only [Bool.not_eq_true'] at hf
    subst hf
    exact ⟨fun _ hs => absurd (hc.mpr hs) (by simp), fun ht => by cases ht⟩
  rename_i ht
  simp only [Bool.not_eq_true', Bool.not_eq_false] at ht
  subst ht
  simp only [Option.bind_eq_some_iff] at hcl
  obtain ⟨unsat, hu, hcl⟩ := hcl
  obtain ⟨subs, hs, hcl⟩ := hcl
  simp only [pure, Option.some.injEq] at hcl
  subst hcl
  obtain ⟨hu1, hu2⟩ := mem_mapM_some hu
  obtain ⟨hs1, hs2⟩ := mem_mapM_some hs
  refine ⟨fun hf => (by cases hf), fun _ => ⟨hc.mp rfl, fun c => ?_, fun a b => ?_⟩⟩
  · simp only [List.mem_filterMap]
    constructor
    · rintro ⟨⟨c', e⟩, hm, he⟩
      split at he
      · rename_i het
        cases he
        obtain ⟨x, hx, hfx⟩ := hu2 _ hm
        obtain ⟨e', he', hp⟩ := Option.map_eq_some_iff.mp hfx
        simp only [Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨hx, (realDecide_entailed he').mp het⟩
      · cases he
    · rintro ⟨hc', he⟩
      obtain ⟨y, hy, hfy⟩ := hu1 c hc'
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp hfy
      exact ⟨_, hy, by simp [(realDecide_entailed he').mpr he]⟩
  · simp only [List.mem_filterMap]
    constructor
    · rintro ⟨⟨p, e⟩, hm, he⟩
      split at he
      · rename_i het
        cases he
        obtain ⟨⟨xa, xb⟩, hx, hfx⟩ := hs2 _ hm
        obtain ⟨e', he', hp⟩ := Option.map_eq_some_iff.mp hfx
        simp only [Prod.mk.injEq] at hp
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
        simp only [List.mem_flatMap, List.mem_map] at hx
        obtain ⟨a', ha', b', hb', hx⟩ := hx
        cases hx
        exact ⟨ha', hb', (realDecide_entailed he').mp het⟩
      · cases he
    · rintro ⟨ha, hb, he⟩
      obtain ⟨y, hy, hfy⟩ := hs1 (a, b) (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩)
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp hfy
      exact ⟨_, hy, by simp [(realDecide_entailed he').mpr he]⟩

end RealDecide


/-! ## 7. Rule-aware classification -/

section Top

theorem classifyLowered_correct {L : Ontology} {NC : List IRI} {run : Unit → Option ClassHierarchy}
    {h : ClassHierarchy}
    (hrun : Classification.RealAgree L → run () = some h → HierarchyCorrect realDatatypeMap L NC h)
    (hcl : classifyLowered true NC L run = some h) : HierarchyCorrect realDatatypeMap L NC h :=
  hrun (Classification.RealAgree.universal L) hcl

theorem classifyCert_realFree {o : Ontology} {rules : List SWRLRule}
    (h : classifyCert o rules = true) : o.realFree = true := by
  simp only [classifyCert, fastCert, Bool.and_eq_true] at h
  exact h.1.1

theorem classifyCert_exact {o : Ontology} {rules : List SWRLRule}
    (h : classifyCert o rules = true) : concreteGroundingExact o rules = true := by
  simp only [classifyCert, Bool.and_eq_true] at h
  exact h.2

theorem classifyEager_correct {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {rules : List SWRLRule} {NC : List IRI} {w : Nat} {pp : Bool} {strategy : Strategy}
    {cegar : Unit → Option (ClassHierarchy × String)} {h : ClassHierarchy} {eng : String}
    (hcert : classifyCert o rules = true)
    (hcg : ∀ r, cegar () = some r →
      HierarchyCorrectR (collectNamedIndividuals o rules (declaredInds decls)) o rules NC r.1)
    (hcl : classifyEager o decls rules w pp strategy (some NC) true cegar = .ok (h, eng)) :
    HierarchyCorrectR (collectNamedIndividuals o rules (declaredInds decls)) o rules NC h := by
  unfold classifyEager at hcl
  simp only [Option.getD_some, Bool.not_true, Bool.false_or] at hcl
  split at hcl
  · rename_i ont prov g? hlow
    split at hlow
    · rename_i ont' prov' g' hlow'
      split at hlow
      · rename_i hfresh
        simp only [Except.ok.injEq, Prod.mk.injEq] at hlow
        obtain ⟨rfl, rfl, rfl⟩ := hlow
        split at hcl
        · rename_i h0 hcl0
          simp only [Except.ok.injEq, Prod.mk.injEq] at hcl
          obtain ⟨rfl, -⟩ := hcl
          refine (eager_correct (classifyCert_exact hcert) hlow'
            (fun g hg => by rw [hg] at hfresh; simpa using hfresh) ?_)
          refine classifyLowered_correct (fun hA hrun => ?_) hcl0
          have := Classifiers.classifyOntologyFastRuntime_correct hA hrun
          simpa using this
        · cases hcl
      · cases hlow
    · cases hlow
  · split at hcl
    · split at hcl
      · rename_i r hr
        simp only [Except.ok.injEq] at hcl
        subst hcl
        exact hcg _ hr
      · cases hcl
    · cases hcl

/-- **Rule-aware classification is exact under the official semantics** for restricted
    classification (`out? = some NC`) of a certified input: the consistency verdict, the
    unsatisfiable classes of `NC` and the subsumptions between them all agree with
    `SatisfiableWithRules` / `EntailsWithRules` under `realDatatypeMap` and `realBuiltinSem`. -/
theorem classifyWithRulesAt_correct {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {rules : List SWRLRule} {w : Nat} {pp : Bool} {strategy : Strategy} {prof : SWRLProfile}
    {NC : List IRI} {h : ClassHierarchy} {eng : String}
    (hcert : classifyCert o rules = true)
    (hcl : classifyWithRulesAt true o decls rules w pp strategy prof (some NC) = .ok (h, eng)) :
    HierarchyCorrectR (collectNamedIndividuals o rules (declaredInds decls)) o rules NC h := by
  have hcg : ∀ r, ((classifyRulesCEGAR o decls rules w pp (strategy := strategy)
      (out? := some NC) (cert := true)).map fun (h, _) => (h, "swrl-lazy-cegar")) =
        some r →
      HierarchyCorrectR (collectNamedIndividuals o rules (declaredInds decls)) o rules NC r.1 := by
    intro r hr
    obtain ⟨⟨h', g'⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact classifyRulesCEGAR_correct hc
  unfold classifyWithRulesAt at hcl
  simp only [Option.getD_some] at hcl
  split at hcl
  · exact classifyEager_correct hcert hcg hcl
  split at hcl
  · cases hcl
  split at hcl
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hcl
    obtain ⟨rfl, -⟩ := hcl
    exact shortcut_correct (classifyCert_realFree hcert) (by assumption) _
  split at hcl
  · rename_i plan lowered hb
    split at hcl
    · rename_i h0 hcl0
      simp only [Except.ok.injEq, Prod.mk.injEq] at hcl
      obtain ⟨rfl, -⟩ := hcl
      have hb' : ValueBounds.lowerBounded o rules
          (collectNamedIndividuals o rules (declaredInds decls)) = some (plan, lowered) := by
        split at hb
        · exact hb
        · cases hb
      refine bounded_correct hb' (classifyLowered_correct (fun hA hrun => ?_) hcl0)
      have := Classifiers.classifyLoweredRulesRuntime_correct_agree hA hrun
      simpa using this
    · cases hcl
  split at hcl
  · cases hcl
  split at hcl
  · rename_i r hr
    simp only [Except.ok.injEq] at hcl
    subst hcl
    split at hr
    · exact hcg _ hr
    · cases hr
  · exact classifyEager_correct hcert hcg hcl

/-- **Rule-aware classification is exact under the official semantics** whenever it reports its
    answer verified: restricted classification (`out? = some NC`) of a certified input. The
    consistency verdict, the unsatisfiable classes of `NC` and the subsumptions between them all
    agree with `SatisfiableWithRules` / `EntailsWithRules` under `realDatatypeMap` and
    `realBuiltinSem`. -/
theorem classifyWithRulesV_correct {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {rules : List SWRLRule} {w : Nat} {pp : Bool} {strategy : Strategy} {prof : SWRLProfile}
    {NC : List IRI} {h : ClassHierarchy} {eng : String}
    (hcl : classifyWithRulesV o decls rules w pp strategy prof (some NC) = .ok (h, eng, true)) :
    HierarchyCorrectR (collectNamedIndividuals o rules (declaredInds decls)) o rules NC h := by
  have plain : ∀ (x : Except String (ClassHierarchy × String)),
      (x.map fun (h, e) => (h, e, false)) ≠ .ok (h, eng, true) := by
    intro x hx
    cases x with
    | error _ => cases hx
    | ok r => simp [Except.map] at hx
  unfold classifyWithRulesV at hcl
  simp only [Option.getD_some] at hcl
  split at hcl
  · rename_i hc
    split at hcl
    · rename_i h0 e0 hat
      simp only [Except.ok.injEq, Prod.mk.injEq] at hcl
      obtain ⟨rfl, -⟩ := hcl
      exact classifyWithRulesAt_correct hc hat
    · exact absurd hcl (plain _)
  · exact absurd hcl (plain _)

/-- **Unrestricted rule-aware classification (`--classify`, `out? = none`) is exact under the
    official semantics** whenever `classifyWithRulesV` reports its answer verified: the
    consistency verdict, unsatisfiable classes, and subsumptions over `ruleOutputClasses o decls rules`
    all agree with `SatisfiableWithRules` / `EntailsWithRules` under `realDatatypeMap` and
    `realBuiltinSem`. -/
theorem classifyWithRulesV_unrestricted_correct {o : Ontology}
    {decls : List FunctionalSyntax.EntityDecl} {rules : List SWRLRule}
    {w : Nat} {pp : Bool} {strategy : Strategy} {prof : SWRLProfile}
    {h : ClassHierarchy} {eng : String}
    (hcl : classifyWithRulesV o decls rules w pp strategy prof none = .ok (h, eng, true)) :
    HierarchyCorrectR (collectNamedIndividuals o rules (declaredInds decls)) o rules
      (ruleOutputClasses o decls rules) h := by
  have plain : ∀ (x : Except String (ClassHierarchy × String)),
      (x.map fun (h, e) => (h, e, false)) ≠ .ok (h, eng, true) := by
    intro x hx
    cases x with
    | error _ => cases hx
    | ok r => simp [Except.map] at hx
  unfold classifyWithRulesV at hcl
  simp only [Option.getD_none] at hcl
  split at hcl
  · rename_i hc
    split at hcl
    · rename_i h0 e0 hat
      simp only [Except.ok.injEq, Prod.mk.injEq] at hcl
      obtain ⟨rfl, -⟩ := hcl
      exact classifyWithRulesAt_correct hc hat
    · exact absurd hcl (plain _)
  · exact absurd hcl (plain _)

end Top


/-- **Everything a verified rule-aware `--classify` prints is exact under the official
    semantics**, as in `Classifiers.classifyOntologyFastRuntime_answer`. -/
theorem classifyWithRulesV_answer {o : Ontology}
    {decls : List FunctionalSyntax.EntityDecl} {rules : List SWRLRule}
    {w nw : Nat} {pp : Bool} {strategy : Strategy} {prof : SWRLProfile}
    {h : ClassHierarchy} {eng : String}
    (hcl : classifyWithRulesV o decls rules w pp strategy prof none = .ok (h, eng, true)) :
    let N := collectNamedIndividuals o rules (declaredInds decls)
    Classification.AnswerCorrect (SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules)
      (ruleOutputClasses o decls rules)
      (fun c => EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.subClassOf (.named c) (.named nothing)])
      (fun a b => EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.subClassOf (.named a) (.named b)])
      (h.answer (fun _ => ruleOutputClasses o decls rules) nw) :=
  (classifyWithRulesV_unrestricted_correct hcl).answer

/-! ## 8. Rule-aware entailment -/

section Query

theorem negate_inds {qAx negAx : Axiom} (h : negateQueryAxiom qAx = some negAx) :
    ∀ x ∈ axiomNamedInds negAx, x ∈ axiomNamedInds qAx := by
  intro x hx
  unfold negateQueryAxiom at h
  split at h <;> (try split at h) <;> (try cases h) <;>
    simp_all [axiomNamedInds, existsWitnessAxiom, classExprNamedInds] <;>
    rcases hx with h | h | h <;> simp [h]

theorem declaredInds_query (decls : List FunctionalSyntax.EntityDecl) (qAx : Axiom) :
    declaredInds (decls ++ queryDecls qAx) = declaredInds decls ++ axiomNamedInds qAx := by
  simp only [declaredInds, queryDecls, List.filterMap_append, List.filterMap_map]
  congr 1
  induction axiomNamedInds qAx with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, Function.comp_apply, beq_self_eq_true, ↓reduceIte]
    exact congrArg _ ih

/-- The consistency checks of the query: exact over the declared and query individuals when
    verified. -/
theorem decideWithRulesClassify_sound {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {rules : List SWRLRule} {w : Nat} {strategy : Strategy} {prof : SWRLProfile} {qAx : Axiom}
    {extra : List Axiom} {b : Bool} {e : String}
    (hx : ∀ a ∈ extra, ∀ x ∈ axiomNamedInds a, x ∈ axiomNamedInds qAx)
    (h : decideWithRulesClassify o (decls ++ queryDecls qAx) rules w strategy prof extra =
      .ok (b, e, true)) :
    b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem
      (collectNamedIndividuals o rules (declaredInds decls ++ axiomNamedInds qAx)) (extra ++ o)
      rules := by
  unfold decideWithRulesClassify at h
  cases hc : classifyWithRulesV (extra ++ o) (decls ++ queryDecls qAx) rules w false strategy prof
      (some []) with
  | error err => rw [hc] at h; cases h
  | ok r =>
    rw [hc] at h
    obtain ⟨h0, e0, v0⟩ := r
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    have hcr := classifyWithRulesV_correct hc
    rw [declaredInds_query] at hcr
    have hN : ∀ x, x ∈ collectNamedIndividuals (extra ++ o) rules
        (declaredInds decls ++ axiomNamedInds qAx) ↔
        x ∈ collectNamedIndividuals o rules (declaredInds decls ++ axiomNamedInds qAx) :=
      mem_collect_extra fun a ha x hxa => by
        simp [collectNamedIndividuals, List.mem_eraseDups, List.mem_append, hx a ha x hxa]
    rw [← satWithRules_names_congr realBuiltinSem hN]
    cases hcons : h0.consistent
    · simp only [Bool.false_eq_true, false_iff]
      exact hcr.1 hcons
    · simp only [true_iff]
      exact (hcr.2 hcons).1

theorem verdictByConsistency_sound {N : List IRI} {o : Ontology} {rules : List SWRLRule}
    {qAx negAx : Axiom} {decide : List Axiom → Except String (Bool × String × Bool)}
    {v : InclusionVerdict} {e : String} (hneg : negateQueryAxiom qAx = some negAx)
    (hd : ∀ extra ∈ [[], [negAx], [qAx]], ∀ b e, decide extra = .ok (b, e, true) →
      (b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem N (extra ++ o) rules))
    (h : verdictByConsistency decide qAx negAx = .ok (v, e, true)) :
    FastVerdictSpec N o rules qAx v := by
  have hcex := counterexample_satWithRules_iff realBuiltinSem N o rules hneg
  unfold verdictByConsistency at h
  rcases hd0 : decide [] with err | ⟨b0, e0, v0⟩
  · rw [hd0] at h; cases h
  rw [hd0] at h
  cases b0
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact fun hs => absurd ((hd [] (by simp) false e0 hd0).mpr hs) (by simp)
  dsimp only at h
  rcases hd1 : decide [negAx] with err | ⟨b1, e1, v1⟩
  · rw [hd1] at h; cases h
  rw [hd1] at h
  cases b1
  · simp only [Except.ok.injEq, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨rfl, -, rfl, rfl⟩ := h
    have hs0 := (hd [] (by simp) true e0 hd0).mp rfl
    exact ⟨hs0, Classical.byContradiction fun hn =>
      absurd ((hd [negAx] (by simp) false e1 hd1).mpr (hcex.mpr hn)) (by simp)⟩
  dsimp only at h
  rcases hd2 : decide [qAx] with err | ⟨wq, e2, v2⟩
  · rw [hd2] at h; cases h
  rw [hd2] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, Bool.and_eq_true] at h
  obtain ⟨rfl, -, ⟨rfl, rfl⟩, rfl⟩ := h
  have hs0 := (hd [] (by simp) true e0 hd0).mp rfl
  have hn := hcex.mp ((hd [negAx] (by simp) true e1 hd1).mp rfl)
  have hq := hd [qAx] (by simp) wq e2 hd2
  cases wq
  · exact ⟨hs0, fun hs => absurd (hq.mpr hs) (by simp)⟩
  · exact ⟨hq.mp rfl, hn⟩

/-- **Rule-aware entailment queries are exact under the official semantics** whenever the answer
    is reported verified: every verdict states what `FastVerdictSpec` says, over the declared
    individuals and the query's. -/
theorem entailsWithRulesClassify_sound {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {rules : List SWRLRule} {qAx : Axiom} {w : Nat} {strategy : Strategy} {prof : SWRLProfile}
    {v : InclusionVerdict} {e : String}
    (h : entailsWithRulesClassify o decls rules qAx w strategy prof = .ok (v, e, true)) :
    FastVerdictSpec (collectNamedIndividuals o rules (declaredInds decls ++ axiomNamedInds qAx))
      o rules qAx v := by
  unfold entailsWithRulesClassify at h
  split at h
  · cases h
  rename_i negAx hneg
  have hd : ∀ extra ∈ [[], [negAx], [qAx]], ∀ b e,
      decideWithRulesClassify o (decls ++ queryDecls qAx) rules w strategy prof extra =
        .ok (b, e, true) →
      (b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem
        (collectNamedIndividuals o rules (declaredInds decls ++ axiomNamedInds qAx)) (extra ++ o)
        rules) := by
    intro extra hm b e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact decideWithRulesClassify_sound (fun _ h => nomatch h) he
    · exact decideWithRulesClassify_sound
        (fun a ha => by rw [List.mem_singleton.mp ha]; exact negate_inds hneg) he
    · exact decideWithRulesClassify_sound
        (fun a ha => by rw [List.mem_singleton.mp ha]; exact fun _ h => h) he
  have general := fun (h : verdictByConsistency (decideWithRulesClassify o
      (decls ++ queryDecls qAx) rules w strategy prof) qAx negAx = .ok (v, e, true)) =>
    verdictByConsistency_sound hneg hd h
  dsimp only at h
  split at h
  · rename_i a b
    split at h
    · split at h
      · rename_i h0 e0 v0 hcl
        have hcr0 := fun (hv : v0 = true) => by
          subst hv
          have := classifyWithRulesV_correct hcl
          rw [declaredInds_query] at this
          exact this
        split at h
        · rename_i hf
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          simp only [Bool.not_eq_true'] at hf
          exact (hcr0 rfl).1 hf
        rename_i hcons
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hcons
        have hmem : a ∈ [a, b].eraseDups ∧ b ∈ [a, b].eraseDups := by
          simp [List.mem_eraseDups]
        split at h
        · rename_i hab
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          obtain ⟨hsat, -, hsub⟩ := (hcr0 rfl).2 hcons
          refine ⟨hsat, ?_⟩
          simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hab
          rcases hab with rfl | hab
          · intro i hm
            obtain ⟨assign, -⟩ := hm
            exact ⟨fun _ _ => i.individuals (.named thing), fun ax hax => by
              rw [List.mem_singleton.mp hax]; exact fun _ h => h⟩
          · exact ((hsub a b).mp hab).2.2
        · rename_i hab
          simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, not_or] at hab
          split at h
          · cases h
          · rename_i wq e2 v2 h2
            simp only [Except.ok.injEq, Prod.mk.injEq, Bool.and_eq_true] at h
            obtain ⟨rfl, -, rfl, rfl⟩ := h
            obtain ⟨hsat, -, hsub⟩ := (hcr0 rfl).2 hcons
            have hne : ¬ EntailsWithRules realDatatypeMap realBuiltinSem
                (collectNamedIndividuals o rules
                  (declaredInds decls ++ axiomNamedInds (.subClassOf (.named a) (.named b)))) o
                rules [.subClassOf (.named a) (.named b)] := fun he =>
              hab.2 ((hsub a b).mpr ⟨hmem.1, hmem.2, he⟩)
            have hq := hd [.subClassOf (.named a) (.named b)] (by simp) wq e2 h2
            cases wq
            · exact ⟨hsat, fun hs => absurd (hq.mpr hs) (by simp)⟩
            · exact ⟨hq.mp rfl, hne⟩
      · exact general h
    · exact general h
  · exact general h

end Query


/-! ## 9. A lower bound for entailment -/

section LowerBound

theorem entails_of_subset {dm : DatatypeMap} {o o' q : Ontology} (hsub : ∀ ax ∈ o', ax ∈ o)
    (h : Entails dm o' q) : Entails dm o q := fun i ⟨assign, hs⟩ =>
  h i ⟨assign, fun ax hax => hs ax (hsub ax hax)⟩

theorem entailsWithRules_of_entails {dm : DatatypeMap} {bSem : BuiltinSemantics dm}
    {N : List IRI} {o q : Ontology} {rules : List SWRLRule} (h : Entails dm o q) :
    EntailsWithRules dm bSem N o rules q := fun i ⟨assign, hs, _⟩ => h i ⟨assign, hs⟩

theorem tboxEntailsByConsistency_sound {o : Ontology} {qAx : Axiom}
    (h : tboxEntailsByConsistency (Profile.extractBotModule (tboxOf o) (Profile.axiomSig qAx)).1 qAx = true)
    (N : List IRI) (rules : List SWRLRule) :
    EntailsWithRules realDatatypeMap realBuiltinSem N o rules [qAx] := by
  unfold tboxEntailsByConsistency at h
  split at h
  · split at h
    · rename_i negAx hneg
      have hfc : Classification.fastConsistencyCheck
          (negAx :: (Profile.extractBotModule (tboxOf o) (Profile.axiomSig qAx)).1) = some false :=
        beq_iff_eq.mp h
      have hunsat : ¬ Satisfiable realDatatypeMap
          (negAx :: (Profile.extractBotModule (tboxOf o) (Profile.axiomSig qAx)).1) := fun hs =>
        absurd ((Classification.fastConsistencyCheck_exact hfc).mpr hs) (by simp)
      have hm : Entails realDatatypeMap
          (Profile.extractBotModule (tboxOf o) (Profile.axiomSig qAx)).1 [qAx] :=
        Classical.byContradiction fun hne => hunsat ((counterexample_sat_iff _ hneg).mpr hne)
      have ht := (Profile.extractBotModule_entails_iff (d := realDatatypeMap) (tboxOf o)
        [qAx] _ (fun q hq => by
          rw [List.mem_singleton.mp hq]; exact Profile.Sig.Subset.refl _)).mpr hm
      exact entailsWithRules_of_entails
        (entails_of_subset (fun ax hax => (List.mem_filter.mp hax).1) ht)
    · cases h
  · cases h

/-- **The TBox lower bound is sound**: a query it accepts is entailed by the ontology with any
    rules, under the official semantics. -/
theorem tboxEntails_sound {o : Ontology} {qAx : Axiom} (h : tboxEntails o qAx = true)
    (N : List IRI) (rules : List SWRLRule) :
    EntailsWithRules realDatatypeMap realBuiltinSem N o rules [qAx] := by
  unfold tboxEntails at h
  split at h
  · rename_i a b
    dsimp only at h
    split at h
    · rename_i hrf
      split at h
      · rename_i hier hc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at h
        have hcor := Classifiers.classifyOntologyFastRuntime_correct (Classification.RealAgree.of_realFree hrf) hc
        simp only [Option.getD_some] at hcor
        obtain ⟨-, -, hsub⟩ := hcor.2 h.1
        have hm := ((hsub a b).mp h.2).2.2
        have ht := (Profile.extractBotModule_entails_iff (d := realDatatypeMap) (tboxOf o)
          [.subClassOf (.named a) (.named b)] _ (fun q hq => by
            rw [List.mem_singleton.mp hq]; exact Profile.Sig.Subset.refl _)).mpr hm
        exact entailsWithRules_of_entails
          (entails_of_subset (fun ax hax => (List.mem_filter.mp hax).1) ht)
      · exact tboxEntailsByConsistency_sound h N rules
    · exact tboxEntailsByConsistency_sound h N rules
  · rename_i a b
    dsimp only at h
    split at h
    · rename_i hrf
      split at h
      · rename_i hier hc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at h
        have hcor := Classifiers.classifyOntologyFastRuntime_correct (Classification.RealAgree.of_realFree hrf) hc
        simp only [Option.getD_some] at hcor
        obtain ⟨-, -, hsub⟩ := hcor.2 h.1.1
        have hab := ((hsub a b).mp h.1.2).2.2
        have hba := ((hsub b a).mp h.2).2.2
        have hm : Entails realDatatypeMap
            (Profile.extractBotModule (tboxOf o)
              (Profile.axiomSig (.equivalentClasses [.named a, .named b]))).1
            [.equivalentClasses [.named a, .named b]] := by
          intro i hmod
          obtain ⟨assign, hs1⟩ := hab i hmod
          obtain ⟨_, hs2⟩ := hba i hmod
          refine ⟨assign, fun ax hax => ?_⟩
          rw [List.mem_singleton.mp hax]
          have h1 := hs1 _ (List.mem_singleton_self _)
          have h2 := hs2 _ (List.mem_singleton_self _)
          intro c1 hc1 c2 hc2 x
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1 hc2
          rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
          · exact Iff.rfl
          · exact ⟨h1 x, h2 x⟩
          · exact ⟨h2 x, h1 x⟩
          · exact Iff.rfl
        have ht := (Profile.extractBotModule_entails_iff (d := realDatatypeMap) (tboxOf o)
          [.equivalentClasses [.named a, .named b]] _ (fun q hq => by
            rw [List.mem_singleton.mp hq]; exact Profile.Sig.Subset.refl _)).mpr hm
        exact entailsWithRules_of_entails
          (entails_of_subset (fun ax hax => (List.mem_filter.mp hax).1) ht)
      · exact tboxEntailsByConsistency_sound h N rules
    · exact tboxEntailsByConsistency_sound h N rules
  · exact tboxEntailsByConsistency_sound h N rules
  · exact tboxEntailsByConsistency_sound h N rules
  · exact tboxEntailsByConsistency_sound h N rules
  · cases h

end LowerBound

end Sabrina.OWL2.SWRL
