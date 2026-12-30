import Sabrina.Strategy.Pipeline.FallbackSound
import Sabrina.Strategy.Pipeline.Reference
import Sabrina.Procedures.Classification.CoupledClassifier
import Sabrina.Procedures.Classification.ModularClassifier
import Sabrina.Procedures.Classification.ExactClassifier
import Sabrina.Procedures.Classification.SaturationClassifier
import Sabrina.Semantics.OWL2.RealHierarchy
import Sabrina.Frontend.Preprocess.RealUnfold
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Procedures.Classification.Taxonomy
import Proofs.Strategy.Pipeline.FallbackSound
import Proofs.Strategy.Pipeline.RealSemantics
import Proofs.Calculi.Saturation.ELNormalizeSound
import Proofs.Procedures.Classification.ModularClassifier
import Proofs.Procedures.Classification.Taxonomy

/-! # The fast classification pipeline is sound and complete

`classifyOntologyFastWithModelRuntime` tries, in order, parallel EL++ and single-pass EL++ on
`normalizeEL`, the coupled saturation-tableau classifier, pure saturation, Horn-SHIQ, and the
per-class tableau fallback seeded by saturation and a verified model. Each engine has its own
theorem; this file composes them. On a real-free ontology, with a caller-supplied model that is a
model of the ontology, the returned hierarchy is exact under the OWL 2 semantics
(`classifyOntologyFastWithModelRuntime_correct`). -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.EL

/-- The model `proposeVerifiedModel` returns passed `checkModel`, so it is a model. -/
theorem proposeVerifiedModel_modelOf {o : Ontology} {m : SROIQDModel} {q : Problem}
    (h : proposeVerifiedModel o = some (m, q)) : ModelOf o m := by
  unfold proposeVerifiedModel at h
  cases hn : normalizeWithDefs o with
  | none => simp [hn] at h
  | some dp =>
    obtain ⟨defs, p⟩ := dp
    simp only [hn] at h
    split at h
    · split at h
      · split at h
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact modelOf_of_checkModel hn hc
        · cases h
      · cases h
    · cases h

theorem fallbackSeedModel_modelOf {o : Ontology} {initModel? : Option SROIQDModel} {k : Nat}
    (hm : ∀ m, initModel? = some m → ModelOf o m) :
    ∀ m, fallbackSeedModel o initModel? k = some m → ModelOf o m := by
  intro m h
  unfold fallbackSeedModel at h
  cases hi : initModel? with
  | some m' => rw [hi] at h; cases h; exact hm _ hi
  | none =>
    rw [hi] at h
    dsimp only at h
    split at h
    · cases h
    · simp only [Observability.timed_eq] at h
      obtain ⟨⟨m', q⟩, hp, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact proposeVerifiedModel_modelOf hp

/-- The seeds `analyzeSaturation` proves sound are valid seeds for the fallback. -/
theorem satSeedValid_of_sound {o : Ontology} {NC : List IRI} {s : SatSeedResult}
    (h : SatSeedSound o NC s) : SatSeedValid o NC s := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun a b hb => (h2 a b hb).2, fun hc => ?_⟩
  obtain ⟨hn, hne⟩ := h3 hc
  exact ⟨fun a ha _ => ⟨(hn a ha).2.1, fun b hb he => .inr (.inr (((hn a ha).2.2 b hb).mp he))⟩, hne⟩

/-- A hierarchy exact for the normalized EL++ axioms is exact for the input. -/
theorem hierarchyCorrect_of_normalizeEL {dm : DatatypeMap} {o : Ontology} {NC : List IRI}
    {axs : List ELAxiom} {h : ClassHierarchy} (hn : normalizeEL o NC = some axs)
    (hc : HierarchyCorrect dm (elOntology axs) NC h) : HierarchyCorrect dm o NC h := by
  obtain ⟨hinc, hcons⟩ := hc
  have hs := normalizeEL_sat_iff (d := dm) hn
  refine ⟨fun hf hr => hinc hf (hs.mpr hr), fun ht => ?_⟩
  obtain ⟨hsat, hun, hsub⟩ := hcons ht
  refine ⟨hs.mp hsat, fun c => ?_, fun a b => ?_⟩
  · rw [hun c]
    constructor
    · rintro ⟨hc, he⟩; exact ⟨hc, (normalizeEL_entails_sub_iff hn hc (.inr rfl)).mp he⟩
    · rintro ⟨hc, he⟩; exact ⟨hc, (normalizeEL_entails_sub_iff hn hc (.inr rfl)).mpr he⟩
  · rw [hsub a b]
    constructor
    · rintro ⟨ha, hb, he⟩; exact ⟨ha, hb, (normalizeEL_entails_sub_iff hn ha (.inl hb)).mp he⟩
    · rintro ⟨ha, hb, he⟩; exact ⟨ha, hb, (normalizeEL_entails_sub_iff hn ha (.inl hb)).mpr he⟩

/-- **The fast classification pipeline is sound and complete for the OWL 2 semantics** on an
    ontology where the two datatype maps agree on named queries (`RealAgree`: real-free, real-free
    after unfolding, or with a wider data encoding), given that the caller's model, if any, is a model of the ontology. -/
theorem classifyOntologyFastWithModelRuntime_correct {o : Ontology}
    {decls : List FunctionalSyntax.EntityDecl} {w : Nat} {initModel? : Option SROIQDModel}
    {aux : Option IRI} {pp : Bool} {strategy : Strategy} {out? : Option (List IRI)}
    {hier : ClassHierarchy} (hA : RealAgree o)
    (hm : ∀ m, initModel? = some m → ModelOf o m)
    (h : classifyOntologyFastWithModelRuntime o decls w initModel? aux pp strategy out? = some hier) :
    HierarchyCorrect realDatatypeMap o (out?.getD (collectOutputClasses o decls aux)) hier := by
  unfold classifyOntologyFastWithModelRuntime at h
  generalize out?.getD (collectOutputClasses o decls aux) = NC at h ⊢
  have hfb : ∀ sat? hier, (∀ s, sat? = some s → SatSeedValid o NC s) →
      pipelineFallback o NC w initModel? strategy sat? = some hier →
      HierarchyCorrect realDatatypeMap o NC hier := by
    intro sat? hier hs h
    unfold pipelineFallback at h
    simp only [Observability.timed_eq] at h
    have hseed : ∀ m, (if NC.isEmpty then initModel? else fallbackSeedModel o initModel? strategy.modelSeedMaxAxioms) = some m →
        ModelOf o m := by
      intro m hsm
      split at hsm
      · exact hm m hsm
      · exact fallbackSeedModel_modelOf hm m hsm
    exact classifyTableauFallback_correct hA hseed hs h
  have hnone : ∀ s, (none : Option SatSeedResult) = some s → SatSeedValid o NC s :=
    fun _ h => by cases h
  simp only [Observability.timed_eq, Observability.gaveBack_eq, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · split at h
    · rename_i elAxs hn
      split at h
      · split at h
        · rename_i hp
          cases h
          exact hierarchyCorrect_of_normalizeEL hn
            (ParallelEL.classifyParallelELToHierarchy_sound_complete (dm := realDatatypeMap) hp)
        · split at h
          · rename_i hp
            cases h
            exact hierarchyCorrect_of_normalizeEL hn
              (classifyELSinglePass_sound_complete (dm := realDatatypeMap) hp)
          · exact hfb none hier hnone h
      · exact hfb none hier hnone h
    · exact hfb none hier hnone h
  · split at h
    · rename_i hElABox
      split at hElABox
      · cases h
        exact ELABox.classifyELWithSimpleABox_sound_complete (dm := realDatatypeMap) hElABox
      · cases hElABox
    have hcSound : ∀ (cp : SatGraph.Coupled.CoupledParams) s,
        (if strategy.useCoupled then classifyCoupledOrModular o NC w cp strategy.useBinaryAbsorption strategy.useNominalAbsorption else none) = some s →
        SatSeedSound o NC s ∧
        ∀ h, s.pureHierarchy? = some h →
          (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
          (h.consistent = true →
            Satisfiable datatypeMap o ∧
            (∀ c, c ∈ h.unsatisfiable ↔
              c ∈ NC ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
            (∀ a b, (a, b) ∈ h.subsumptions ↔
              a ∈ NC ∧ b ∈ NC ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
      intro cp s hs
      split at hs
      · exact classifyCoupledOrModular_sound hs
      · cases hs
    split at h
    · split at h
      · rename_i b htc
        cases h
        split at htc
        · rename_i hemp
          have hNC : NC = [] := List.isEmpty_iff.mp hemp
          subst hNC
          unfold tryTableauConsistency at htc
          split at htc
          · cases htc
          · split at htc
            · rename_i defs p hn
              have hsat := Classification.tableauBranchWithLimits_sound_real hn htc
              refine ⟨fun hf => ?_, fun ht => ⟨hsat.mp ht, ?_, ?_⟩⟩
              · dsimp only at hf; rw [hf] at hsat; intro hs; exact Bool.false_ne_true (hsat.mpr hs)
              · intro c; simp
              · intro a b; simp
            · cases htc
        · cases htc
      · split at h
        · rename_i hhorn
          cases h
          split at hhorn
          · exact HornCB.classifyHornCB_sound_complete (dm := realDatatypeMap) hhorn
          · cases hhorn
        · split at h
          · rename_i hc
            cases h
            obtain ⟨s, hs, hp⟩ := Option.bind_eq_some_iff.mp hc
            exact HierarchyCorrect.toRealAgree hA ((hcSound _ s hs).2 _ hp)
          · have hsat : ∀ s, (match (if strategy.useCoupled then classifyCoupledOrModular o NC w strategy.coupled strategy.useBinaryAbsorption strategy.useNominalAbsorption else none) with
                | some seed => some seed
                | none => if strategy.useSaturation then analyzeSaturation o NC else none) = some s →
                SatSeedSound o NC s ∧
                ∀ h, s.pureHierarchy? = some h →
                  (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
                (h.consistent = true →
                  Satisfiable datatypeMap o ∧
                  (∀ c, c ∈ h.unsatisfiable ↔
                    c ∈ NC ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
                  (∀ a b, (a, b) ∈ h.subsumptions ↔
                    a ∈ NC ∧ b ∈ NC ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
              intro s hs
              split at hs
              · rename_i seed hcs
                injection hs with hEq; subst hEq
                exact hcSound _ seed hcs
              · split at hs
                · exact analyzeSaturation_sound hs
                · cases hs
            split at h
            · rename_i hp
              cases h
              obtain ⟨s, hs, hps⟩ := Option.bind_eq_some_iff.mp hp
              exact HierarchyCorrect.toRealAgree hA ((hsat s hs).2 _ hps)
            · have hval : ∀ s, (match (if strategy.useCoupled then classifyCoupledOrModular o NC w strategy.coupled strategy.useBinaryAbsorption strategy.useNominalAbsorption else none) with
                  | some seed => some seed
                  | none => if strategy.useSaturation then analyzeSaturation o NC else none) = some s →
                  SatSeedValid o NC s := fun s hs => satSeedValid_of_sound (hsat s hs).1
              have finish : ∀ (c : Bool) (sat? : Option SatSeedResult),
                  (∀ s, sat? = some s → SatSeedValid o NC s) →
                  (if c = true then
                    match HornCB.classifyHornCB o NC w with
                    | some h => some h
                    | none => pipelineFallback o NC w initModel? strategy sat?
                  else pipelineFallback o NC w initModel? strategy sat?) = some hier →
                  HierarchyCorrect realDatatypeMap o NC hier := by
                intro c sat? hv h
                split at h
                · split at h
                  · rename_i hp
                    cases h
                    exact HornCB.classifyHornCB_sound_complete (dm := realDatatypeMap) hp
                  · exact hfb _ hier hv h
                · exact hfb _ hier hv h
              exact finish _ _ hval h
    · split at h
      · rename_i hc
        cases h
        obtain ⟨s, hs, hp⟩ := Option.bind_eq_some_iff.mp hc
        exact HierarchyCorrect.toRealAgree hA ((hcSound _ s hs).2 _ hp)
      · exact hfb _ hier (fun s hs => satSeedValid_of_sound (hcSound _ s hs).1) h

/-- **`classifyOntologyFastRuntime` is sound and complete for the OWL 2 semantics** where
    `RealAgree` holds. -/
theorem classifyOntologyFastRuntime_correct {o : Ontology}
    {decls : List FunctionalSyntax.EntityDecl} {w : Nat} {aux : Option IRI} {pp : Bool}
    {strategy : Strategy} {out? : Option (List IRI)} {hier : ClassHierarchy}
    (hA : RealAgree o)
    (h : classifyOntologyFastRuntime o decls w aux pp strategy out? = some hier) :
    HierarchyCorrect realDatatypeMap o (out?.getD (collectOutputClasses o decls aux)) hier :=
  classifyOntologyFastWithModelRuntime_correct hA (fun _ h => by cases h) h

/-- **Everything a rule-free `--classify` prints is exact under the official semantics**: the
    consistency verdict, the class list, the unsatisfiable classes, the subsumptions and their
    count, the direct parents and the equivalence groups. -/
theorem classifyOntologyFastRuntime_answer {o : Ontology}
    {decls : List FunctionalSyntax.EntityDecl} {w nw : Nat} {pp : Bool} {strategy : Strategy}
    {hier : ClassHierarchy}
    (h : classifyOntologyFastRuntime o decls w none pp strategy none = some hier) :
    AnswerCorrect (Satisfiable realDatatypeMap o) (collectOutputClasses o decls none)
      (fun c => Entails realDatatypeMap o [.subClassOf (.named c) (.named nothing)])
      (fun a b => Entails realDatatypeMap o [.subClassOf (.named a) (.named b)])
      (hier.answer (fun _ => collectOutputClasses o decls none) nw) :=
  (classifyOntologyFastRuntime_correct (RealAgree.universal o) h).answer

/-- **`consistencyFastRuntime` decides consistency under the OWL 2 semantics** where
    `RealAgree` holds. -/
theorem consistencyFastRuntime_correct {o : Ontology} {w : Nat} {strategy : Strategy} {b : Bool}
    (hA : RealAgree o) (h : consistencyFastRuntime o w strategy = some b) :
    (b = true ↔ Satisfiable realDatatypeMap o) := by
  unfold consistencyFastRuntime at h
  obtain ⟨hier, hh, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hinc, hcons⟩ := classifyOntologyFastWithModelRuntime_correct hA (fun _ h => by cases h) hh
  cases hc : hier.consistent with
  | true => exact ⟨fun _ => (hcons hc).1, fun _ => rfl⟩
  | false => exact ⟨fun h => Bool.noConfusion h, fun hs => absurd hs (hinc hc)⟩

/-- **The modular `--summary-only` route is sound and complete for the OWL 2 semantics.** -/
theorem classifyOntologyModularRuntime_correct {o : Ontology}
    {decls : List FunctionalSyntax.EntityDecl} {w : Nat} {pp : Bool} {strategy : Strategy}
    {h : ParallelEL.CompactELHierarchy}
    (hcls : classifyOntologyModularRuntime o decls w pp strategy = some h) :
    CompactAnswer realDatatypeMap o decls h :=
  ⟨_, fun _ => Iff.rfl, ELCoreModular.classifyELCoreModularCompact_correct
    (fun _ hc => (ne_of_mem_collectNamedClasses hc).1)
    (fun m out _ hr => classifyOntologyFastWithModelRuntime_correct (out? := some out) (RealAgree.universal m)
      (fun _ h => by cases h) hr) hcls⟩

end Sabrina.OWL2.Classifiers
