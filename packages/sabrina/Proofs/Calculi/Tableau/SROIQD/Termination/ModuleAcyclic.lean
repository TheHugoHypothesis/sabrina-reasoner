import Sabrina.Calculi.Tableau.SROIQD.Termination.RegularOWL2DLDecision
import Proofs.Calculi.Tableau.SROIQD.Termination.RegularOWL2DLDecision
import Proofs.Calculi.Tableau.SROIQD.Termination.HierarchyRank
import Proofs.Frontend.Preprocess.NormalizeModule

/-! Monotonicity of `AcyclicOWL2DLInput` under field-wise `Problem` containment and
    invariance under prepending a named-class subsumption witness axiom, yielding
    `decideRealOntology?` totality (`isSome = true`) on ⊥-locality modules and their
    subsumption-witness queries. -/

namespace Sabrina.OWL2.RoleHierarchy.Unified

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.ExactQuery (existsWitnessAxiom)
open Sabrina.ALC (OrientedRole)
open Sabrina.RoleChains (Chain Ranked exists_ranked_iff_acyclicDependencies)
open Sabrina.RoleChains.SimpleRoles (Reachable)

/-! ### 1. Monotonicity of `checkSimpleWithTop` and `AcyclicOWL2DLHierarchy` -/

theorem checkSimpleWithTop_of_subset {p q : Problem}
    (hsim : p.checkSimpleWithTop = true)
    (hrules : ∀ rs ∈ q.rules, rs ∈ p.rules)
    (hchains : ∀ c ∈ q.chains, c ∈ p.chains)
    (hsimple : ∀ r ∈ q.simpleRoles, r ∈ p.simpleRoles) :
    q.checkSimpleWithTop = true := by
  have hpSim : p.checkSimple = true := (Bool.and_eq_true_iff.mp hsim).1
  have hreachMono : ∀ {a b : OrientedRole}, Reachable q.rules a b → Reachable p.rules a b := by
    intro a b hr
    induction hr with
    | refl => exact .refl _
    | step hs =>
      apply Reachable.step
      rcases List.mem_append.mp hs with h1 | h2
      · exact List.mem_append_left _ (hrules _ h1)
      · obtain ⟨e, he, heq⟩ := List.mem_map.mp h2
        exact List.mem_append_right _ (List.mem_map.mpr ⟨e, hrules _ he, heq⟩)
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  apply checkSimple_implies_checkSimpleWithTop
  rw [Problem.checkSimple_iff] at hpSim ⊢
  intro r hr s hs hc
  apply hpSim r (hsimple r hr) s (hreachMono hs)
  rcases hc with hb | ⟨c, hcm, hlen, hhd⟩
  · exact Or.inl hb
  · exact Or.inr ⟨c, hchains c hcm, hlen, hhd⟩

theorem acyclicOWL2DLHierarchy_of_subset {p q : Problem}
    (h : AcyclicOWL2DLHierarchy p.rules p.chains)
    (hrules : ∀ rs ∈ q.rules, rs ∈ p.rules)
    (hchains : ∀ c ∈ q.chains, c ∈ p.chains) :
    AcyclicOWL2DLHierarchy q.rules q.chains := by
  refine ⟨fun c hc => h.1 c (hchains c hc), ?_⟩
  obtain ⟨rank, hrank⟩ := exists_ranked_iff_acyclicDependencies.mpr h.2
  refine exists_ranked_iff_acyclicDependencies.mp ⟨rank, ?_, ?_⟩
  · intro r s hrs
    have hf := List.mem_filter.mp hrs
    exact hrank.1 r s (List.mem_filter.mpr ⟨hrules (r, s) hf.1, hf.2⟩)
  · intro c hc
    have hf := List.mem_filter.mp hc
    exact hrank.2 c (List.mem_filter.mpr ⟨hchains c hf.1, hf.2⟩)

/-! ### 2. `AcyclicOWL2DLInput` under `ProblemFieldSubset` -/

theorem acyclicOWL2DLInput_of_fieldSubset {p q : Problem}
    (hp : AcyclicOWL2DLInput p) (hsub : ProblemFieldSubset q p) :
    AcyclicOWL2DLInput q := by
  have hallC : ∀ c ∈ q.allConcepts, c ∈ p.allConcepts := by
    intro c hc
    simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_flatMap,
      List.mem_map, List.not_mem_nil, or_false] at hc ⊢
    rcases hc with rfl | ((⟨inc, hinc, hci⟩ | ⟨k, hk, rfl⟩) | ⟨ac, hac, rfl⟩)
    · exact Or.inl hsub.root
    · exact Or.inr (Or.inl (Or.inl ⟨inc, hsub.tbox inc hinc, hci⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨k, hsub.keys k hk, rfl⟩))
    · exact Or.inr (Or.inr ⟨ac, hsub.classAssertions ac hac, rfl⟩)
  have hsimple : ∀ r ∈ q.simpleRoles, r ∈ p.simpleRoles := by
    intro r hr
    simp only [Problem.simpleRoles, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with ((((h1 | ⟨inc, hinc, hri⟩) | ⟨k, hk, hrk⟩) | ⟨ac, hac, hrac⟩) |
        ⟨n, hn, rfl⟩) | ⟨rs, hrs, hrm⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hsub.root ▸ h1)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨inc, hsub.tbox inc hinc, hri⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, hsub.keys k hk, hrk⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨ac, hsub.classAssertions ac hac, hrac⟩))
    · refine Or.inl (Or.inr ⟨n, ?_, rfl⟩)
      exact hn.elim (Or.inl ∘ hsub.irreflexive n) (Or.inr ∘ hsub.asymmetric n)
    · exact Or.inr ⟨rs, hsub.disjoint rs hrs, hrm⟩
  refine ⟨fun c hc => hp.coreClasses c (hallC c hc), ?_, ?_,
    checkSimpleWithTop_of_subset hp.simple hsub.rules hsub.chains hsimple,
    acyclicOWL2DLHierarchy_of_subset hp.acyclic hsub.rules hsub.chains⟩
  · intro l hl
    apply hp.literals l
    simp only [Problem.allDataLiterals, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
      List.mem_map] at hl ⊢
    rcases hl with (⟨c, hc, hlc⟩ | ⟨dal, hdal, rfl⟩) | ⟨dal, hdal, rfl⟩
    · exact Or.inl (Or.inl ⟨c, hallC c hc, hlc⟩)
    · exact Or.inl (Or.inr ⟨dal, hsub.dataAssertions dal hdal, rfl⟩)
    · exact Or.inr ⟨dal, hsub.negDataAssertions dal hdal, rfl⟩
  · intro d hd
    apply hp.dataRanges d
    simp only [Problem.allDataRanges, List.mem_append, List.mem_flatMap, List.mem_map] at hd ⊢
    rcases hd with ⟨c, hc, hdc⟩ | ⟨rd, hrd, rfl⟩
    · exact Or.inl ⟨c, hallC c hc, hdc⟩
    · exact Or.inr ⟨rd, hsub.dataRanges rd hrd, rfl⟩

/-! ### 3. `AcyclicOWL2DLInput` under prepending `existsWitnessAxiom (a ⊓ ¬b)` -/

private theorem normNamed_props (c : IRI) :
    (normClassExpr (.named c)).coreClasses = true ∧
    (normClassExpr (.named c)).dual.coreClasses = true ∧
    (normClassExpr (.named c)).dataLiteralsOf = [] ∧
    (normClassExpr (.named c)).dual.dataLiteralsOf = [] ∧
    (normClassExpr (.named c)).dataRangesOf = [] ∧
    (normClassExpr (.named c)).dual.dataRangesOf = [] ∧
    (normClassExpr (.named c)).countedRoles = [] ∧
    (normClassExpr (.named c)).dual.countedRoles = [] := by
  unfold normClassExpr
  by_cases hT : c = thing
  · subst hT
    simp [Concept.dual, Concept.coreClasses, Concept.dataLiteralsOf,
      Concept.dataRangesOf, Concept.countedRoles]
  · by_cases hN : c = nothing
    · subst hN
      have hNT : (nothing == thing) = false := by decide
      simp [hNT, Concept.dual, Concept.coreClasses, Concept.dataLiteralsOf,
        Concept.dataRangesOf, Concept.countedRoles]
    · have hbT : (c == thing) = false := beq_false_of_ne hT
      have hbN : (c == nothing) = false := beq_false_of_ne hN
      simp [hbT, hbN, Concept.dual, Concept.coreClasses, isCoreClassIRI, hT, hN,
        Concept.dataLiteralsOf, Concept.dataRangesOf, Concept.countedRoles]

private theorem namedWitnessInclusion_props (a b : IRI) :
    (namedWitnessInclusion a b).sub.coreClasses = true ∧
    (namedWitnessInclusion a b).sup.coreClasses = true ∧
    (namedWitnessInclusion a b).sub.dataLiteralsOf = [] ∧
    (namedWitnessInclusion a b).sup.dataLiteralsOf = [] ∧
    (namedWitnessInclusion a b).sub.dataRangesOf = [] ∧
    (namedWitnessInclusion a b).sup.dataRangesOf = [] ∧
    (namedWitnessInclusion a b).sub.countedRoles = [] ∧
    (namedWitnessInclusion a b).sup.countedRoles = [] := by
  have ha := normNamed_props a
  have hb := normNamed_props b
  simp [namedWitnessInclusion, Concept.coreClasses, Concept.dataLiteralsOf,
    Concept.dataRangesOf, Concept.countedRoles, ha, hb]

theorem acyclicOWL2DLInput_cons_namedWitness {M : Ontology} {defsM : DatatypeDefs} {pM : Problem}
    (hn : normalizeWithDefs M = some (defsM, pM)) (hroot : pM.root = .top)
    (hacyc : AcyclicOWL2DLInput pM) (a b : IRI) :
    ∃ pW,
      normalizeWithDefs
        (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) :: M) =
        some (defsM, pW) ∧
      pW.root = .top ∧ AcyclicOWL2DLInput pW := by
  obtain ⟨pW, hnW, hrootW, htbox, hrules, hchains, hirr, hasym, hdisj, hdr, hkeys, hca,
    hda, hnda⟩ := normalizeWithDefs_cons_namedWitness hn a b
  have hw := namedWitnessInclusion_props a b
  have hallC : ∀ c ∈ pW.allConcepts,
      c ∈ pM.allConcepts ∨
      c = (namedWitnessInclusion a b).sub ∨ c = (namedWitnessInclusion a b).sup := by
    intro c hc
    simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_flatMap,
      List.mem_map, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ((⟨inc, hinc, hci⟩ | ⟨k, hk, rfl⟩) | ⟨ac, hac, rfl⟩)
    · exact Or.inl (by simp [Problem.allConcepts, hrootW, hroot])
    · rcases htbox inc hinc with hincM | rfl
      · exact Or.inl (by
          simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_flatMap,
            List.not_mem_nil, or_false]
          exact Or.inr (Or.inl (Or.inl ⟨inc, hincM, hci⟩)))
      · exact Or.inr hci
    · exact Or.inl (by
        simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inl (Or.inr ⟨k, hkeys k hk, rfl⟩)))
    · exact Or.inl (by
        simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inr ⟨ac, hca ac hac, rfl⟩))
  have hsimple : ∀ r ∈ pW.simpleRoles, r ∈ pM.simpleRoles := by
    intro r hr
    simp only [Problem.simpleRoles, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with ((((h1 | ⟨inc, hinc, hri⟩) | ⟨k, hk, hrk⟩) | ⟨ac, hac, hrac⟩) |
        ⟨n, hn', rfl⟩) | ⟨rs, hrs, hrm⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by rw [hrootW] at h1; rw [hroot]; exact h1)))))
    · rcases htbox inc hinc with hincM | rfl
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨inc, hincM, hri⟩))))
      · rcases hri with hsub | hsup
        · rw [hw.2.2.2.2.2.2.1] at hsub; cases hsub
        · rw [hw.2.2.2.2.2.2.2] at hsup; cases hsup
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, hkeys k hk, hrk⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨ac, hca ac hac, hrac⟩))
    · refine Or.inl (Or.inr ⟨n, ?_, rfl⟩)
      exact hn'.elim (Or.inl ∘ hirr n) (Or.inr ∘ hasym n)
    · exact Or.inr ⟨rs, hdisj rs hrs, hrm⟩
  refine ⟨pW, hnW, hrootW, ⟨?_, ?_, ?_,
    checkSimpleWithTop_of_subset hacyc.simple hrules hchains hsimple,
    acyclicOWL2DLHierarchy_of_subset hacyc.acyclic hrules hchains⟩⟩
  · intro c hc
    rcases hallC c hc with hM | rfl | rfl
    · exact hacyc.coreClasses c hM
    · exact hw.1
    · exact hw.2.1
  · intro l hl
    apply hacyc.literals l
    simp only [Problem.allDataLiterals, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
      List.mem_map] at hl ⊢
    rcases hl with (⟨c, hc, hlc⟩ | ⟨dal, hdal, rfl⟩) | ⟨dal, hdal, rfl⟩
    · rcases hallC c hc with hM | rfl | rfl
      · exact Or.inl (Or.inl ⟨c, hM, hlc⟩)
      · rw [hw.2.2.1] at hlc; cases hlc
      · rw [hw.2.2.2.1] at hlc; cases hlc
    · exact Or.inl (Or.inr ⟨dal, hda dal hdal, rfl⟩)
    · exact Or.inr ⟨dal, hnda dal hdal, rfl⟩
  · intro d hd
    apply hacyc.dataRanges d
    simp only [Problem.allDataRanges, List.mem_append, List.mem_flatMap, List.mem_map] at hd ⊢
    rcases hd with ⟨c, hc, hdc⟩ | ⟨rd, hrd, rfl⟩
    · rcases hallC c hc with hM | rfl | rfl
      · exact Or.inl ⟨c, hM, hdc⟩
      · rw [hw.2.2.2.2.1] at hdc; cases hdc
      · rw [hw.2.2.2.2.2.1] at hdc; cases hdc
    · exact Or.inr ⟨rd, hdr rd hrd, rfl⟩

/-! ### 4. Totality (`isSome = true`) of `decideRealOntology?` on ⊥-modules -/

theorem decideRealOntology_isSome_of_botModule {o M : Ontology} {seed σ : Sig}
    {defs : DatatypeDefs} {p : Problem}
    (hn : normalizeWithDefs o = some (defs, p))
    (hacyc : AcyclicOWL2DLInput p) (hv : ValidBotModule o seed M σ)
    (hcntM : ∀ P : Axiom → Bool, M.countP P ≤ o.countP P) :
    (decideRealOntology? M).isSome = true := by
  obtain ⟨_, _, hnM, hrootM, hsubP⟩ := normalizeWithDefs_of_botModule hn hv hcntM
  exact decideRealOntology_isSome_of_acyclic hnM hrootM
    (acyclicOWL2DLInput_of_fieldSubset hacyc hsubP)

theorem decideRealOntology_isSome_of_botModule_witness {o M : Ontology} {seed σ : Sig}
    {defs : DatatypeDefs} {p : Problem}
    (hn : normalizeWithDefs o = some (defs, p))
    (hacyc : AcyclicOWL2DLInput p) (hv : ValidBotModule o seed M σ)
    (hcntM : ∀ P : Axiom → Bool, M.countP P ≤ o.countP P) (a b : IRI) :
    (decideRealOntology?
      (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) :: M)).isSome =
      true := by
  obtain ⟨_, _, hnM, hrootM, hsubP⟩ := normalizeWithDefs_of_botModule hn hv hcntM
  obtain ⟨_, hnW, hrootW, hacycW⟩ :=
    acyclicOWL2DLInput_cons_namedWitness hnM hrootM
      (acyclicOWL2DLInput_of_fieldSubset hacyc hsubP) a b
  exact decideRealOntology_isSome_of_acyclic hnW hrootW hacycW

theorem decideRealOntology_isSome_of_extractBotModuleWithIndex {o : Ontology}
    {defs : DatatypeDefs} {p : Problem}
    (hn : normalizeWithDefs o = some (defs, p))
    (hacyc : AcyclicOWL2DLInput p) (idx : LocalityIndex) (seed : Sig) :
    (decideRealOntology? (extractBotModuleWithIndex idx o seed).1).isSome = true :=
  decideRealOntology_isSome_of_botModule hn hacyc
    (extractBotModuleWithIndex_valid idx o seed)
    (extractBotModuleWithIndex_countP_le idx o seed)

theorem decideRealOntology_isSome_of_extractBotModuleWithIndex_witness {o : Ontology}
    {defs : DatatypeDefs} {p : Problem}
    (hn : normalizeWithDefs o = some (defs, p))
    (hacyc : AcyclicOWL2DLInput p) (idx : LocalityIndex) (seed : Sig) (a b : IRI) :
    (decideRealOntology?
      (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) ::
        (extractBotModuleWithIndex idx o seed).1)).isSome = true :=
  decideRealOntology_isSome_of_botModule_witness hn hacyc
    (extractBotModuleWithIndex_valid idx o seed)
    (extractBotModuleWithIndex_countP_le idx o seed) a b

end Sabrina.OWL2.RoleHierarchy.Unified
