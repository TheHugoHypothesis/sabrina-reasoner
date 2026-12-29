#!/usr/bin/env python3
"""Standalone foundational-axiom and zero-sorry audit for SABRINA."""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# The programs. Every printed `lean_verified: true` carries a proof (`CLI/Claim.lean`), so the
# axioms of a program are those of every proof behind its answers.
ENTRY_POINTS = [
    "Sabrina.CLI.OFNQuery.run",
    "Sabrina.CLI.OFNQuery.runClassify",
    "Sabrina.CLI.OFNQuery.runRealize",
    "Sabrina.CLI.OFNQuery.runMaterialize",
    "Sabrina.CLI.OFNQuery.runExplain",
    "Sabrina.CLI.DataQuery.run",
    "Sabrina.CLI.SROIQDQuery.run",
    "Sabrina.CLI.Query.run",
    "Sabrina.CLI.SessionMain.run",
]

HEADLINE_MODULES = [
    "Sabrina.CLI.SessionMain",
    "Sabrina.CLI.Query",
    "Sabrina",
    "Proofs",
    "Sabrina.Semantics.Data.Datatypes.StandardsCorrespondence",
    "Sabrina.Semantics.Data.Datatypes.XMLCorrespondence",
    "Sabrina.Semantics.Data.Datatypes.RegexGrammarCorrespondence",
    "Sabrina.Frontend.IO.RDF.Graph",
    "Sabrina.Frontend.IO.RDF.OWLMapping",
    "Sabrina.Frontend.Preprocess.PackedIndex",
    "Sabrina.Frontend.Preprocess.Interned",
    "Sabrina.Frontend.Preprocess.BinaryAbsorption",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.ExtendedQueryDecision",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer",
    "Sabrina.Services.Explain.RuleExplain",
    "Sabrina.Strategy.Pipeline.FallbackSound",
    "Sabrina.Strategy.Pipeline.ClosureCheck",
    "Sabrina.Strategy.Pipeline.RealizeSound",
    "Sabrina.Services.ABox.MaterializeSound",
    "Sabrina.Services.Rules.SWRLReduction.ConcreteSound",
    "Sabrina.Services.Rules.SWRLReduction.ConcreteComplete",
    "Sabrina.Services.Rules.SWRLReduction.FastCheckSound",
    "Sabrina.Services.Rules.SWRLReduction.FastQuery",
    "Sabrina.Procedures.Classification.Hierarchy",
    "Sabrina.Procedures.Validation.StrictTypedOWL2DL",
    "Sabrina.Calculi.Tableau.SROIQD.OntologyQueries",
    "Sabrina.Calculi.Saturation.ParallelEL",
    "Sabrina.Calculi.Saturation.State",
    "Sabrina.Calculi.Saturation.RoleAuto",
    "Sabrina.Kernel.SatCheck",
    "Sabrina.Kernel.SaturationCompleteness",
    "Sabrina.Kernel.LocalModelCheck",
    "Sabrina.Kernel.RefutationCheck",
    "Sabrina.Procedures.Classification.SaturationClassifier",
    "Sabrina.Procedures.Classification.CoupledClassifier",
    "Sabrina.Calculi.Saturation.Horn",
    "Sabrina.Strategy.Pipeline",
    "Sabrina.Strategy.Pipeline.Runtime",
    "Sabrina.Services.ABox.Materialize",
    "Sabrina.Services.ABox.CoupledMaterialize",
    "Sabrina.Services.ABox.ABoxAbstraction",
    "Sabrina.Services.ABox.SubDataComplete",
    "Sabrina.Services.ABox.MaterializeComplete",
    "Sabrina.Services.Explain.Justification",
    "Sabrina.Services.Explain.MinimalSets",
    "Sabrina.Frontend.Preprocess.Locality",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.ObjectHierarchyBoundary",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.RegularObjectDecision",
    "Sabrina.Calculi.Tableau.SROIQD.Termination.RegularOWL2DLDecision",
    "SabrinaExamples.RegularOWL2DLExamples",
    "Sabrina.Semantics.Rules.SWRL",
    "Sabrina.Semantics.Rules.SWRLBuiltins",
    "Sabrina.Services.Rules.SWRLReduction",
    "Sabrina.Services.Rules.SWRLValueBounds",
    "Sabrina.Services.Rules.SWRLDataTransport",
    "Sabrina.Services.Rules.SWRLBoundedModel",
    "Sabrina.Services.Rules.SWRLBoundedAdmission",
    "Sabrina.Semantics.Rules.SWRLTab",
    "Sabrina.Services.Rules.SWRLTabExpand",
    "Sabrina.Semantics.Rules.QueryEntailment",
]

HEADLINE_THEOREMS = [
    "Sabrina.OWL2.SROIQD.Termination.BlockedForest.decideSROIQBool_ontology_iff",
    "Sabrina.OWL2.RoleHierarchy.GrammarBoundary.grammarOntology_sat_iff",
    "Sabrina.OWL2.RoleHierarchy.GrammarBoundary.grammarOntology_writtenRegular",
    "Sabrina.OWL2.RoleHierarchy.GrammarBoundary.grammarSubclass_entails_iff",
    "Sabrina.OWL2.RoleHierarchy.Unified.decideRegularOWL2DLReal_ontology_iff",
    "Sabrina.OWL2.StrictOWL2DL.checkStrictOWL2DL_iff",
    "Sabrina.OWL2.StrictOWL2DL.diagnoseStrictOWL2DL_isNone_iff",
    "Sabrina.OWL2.StrictOWL2DL.decideStrictOWL2DLReal_iff",
    "Sabrina.OWL2.StrictTyping.checkTyping_iff",
    "Sabrina.OWL2.StrictTyping.diagnoseTyping_isNone_iff",
    "Sabrina.OWL2.StrictTyping.checkStrictTypedOWL2DL_iff",
    "Sabrina.OWL2.StrictTyping.diagnoseStrictTypedOWL2DL_isNone_iff",
    "Sabrina.OWL2.StrictTyping.decideStrictTypedOWL2DLReal_iff",
    "Sabrina.OWL2.Datatypes.StandardsCorrespondence.parseHexBinary_iff",
    "Sabrina.OWL2.Datatypes.StandardsCorrespondence.parseHexBinary_encodeHex",
    "Sabrina.OWL2.Datatypes.StandardsCorrespondence.roundTiesEven_iff",
    "Sabrina.OWL2.Datatypes.StandardsCorrespondence.parseDateTime_valid",
    "Sabrina.OWL2.Datatypes.StandardsCorrespondence.matchesLangRange_iff",
    "Sabrina.OWL2.Datatypes.XMLCorrespondence.renderExcC14N_simpleText_canonical",
    "Sabrina.OWL2.Datatypes.XMLCorrespondence.excC14N_normative_correspondence",
    "Sabrina.OWL2.Datatypes.RegexGrammarCorrespondence.GrammarRegExp.compile_matches_iff",
    "Sabrina.OWL2.Datatypes.RegexGrammarCorrespondence.matchesPattern_denotes_iff",
    "Sabrina.OWL2.RDF.parseRDFList_encodeRDFListWith",
    "Sabrina.OWL2.RDF.OWLMapping.owl2_rdf_mapping_roundtrip_correspondence",
    "Sabrina.OWL2.SROIQD.Termination.ExtendedQuery.counterexample_branches_sat_iff",
    "Sabrina.OWL2.SROIQD.Termination.ExtendedQuery.classifyExtendedQueryWith_sound",
    "Sabrina.OWL2.SROIQD.Termination.ExtendedQuery.decideRealExtendedQuery_sound",
    "Sabrina.OWL2.Classification.classifyOntologyWith_sound_complete",
    "Sabrina.OWL2.Classification.classifyOntologyReal_sound_complete",
    "Sabrina.OWL2.Classification.realizeOntologyReal_sound_complete",
    "Sabrina.OWL2.ParallelEL.allRangePar_iff",
    "Sabrina.OWL2.ParallelEL.checkCertSound_entails_sub",
    "Sabrina.OWL2.ParallelEL.checkCertSound_inconsistent",
    "Sabrina.OWL2.ParallelEL.checkCanonicalModel_sound",
    "Sabrina.OWL2.ParallelEL.checkCanonicalModel_counter_sub",
    "Sabrina.OWL2.ParallelEL.classifyParallelELCore_sound_complete",
    "Sabrina.OWL2.ParallelEL.classifyParallelELToHierarchy_sound_complete",
    "Sabrina.OWL2.Classification.answer_correct",
    "Sabrina.OWL2.Classifiers.classifyOntologyFastRuntime_answer",
    "Sabrina.OWL2.ABoxAbstraction.classifyWithAbstractionRuntime_answer",
    "Sabrina.OWL2.SWRL.classifyWithRulesV_answer",
    "Sabrina.OWL2.HornCB.extractHornSHIQ_sound",
    "Sabrina.OWL2.HornCB.checkCBSound_holds",
    "Sabrina.OWL2.HornCB.runHornCB_subs_sound",
    "Sabrina.OWL2.HornCB.runHornCB_unsats_sound",
    "Sabrina.OWL2.HornCB.runHornCB_workers_eq",
    "Sabrina.OWL2.HornCB.checkCBCanonicalModel_sound",
    "Sabrina.OWL2.HornCB.checkCBCanonicalModel_counter_sub",
    "Sabrina.OWL2.HornCB.checkCBCanonicalModel_witness_sat",
    "Sabrina.OWL2.HornCB.classifyHornCB_workers_eq",
    "Sabrina.OWL2.SatGraph.certifyRoleAuto_sound",
    "Sabrina.OWL2.SatGraph.certifyRoleAutoSound_sound",
    "Sabrina.OWL2.SatGraph.buildCertifiedRoleAuto_sound",
    "Sabrina.OWL2.SatGraph.SatCheck.checkSatStep_sound",
    "Sabrina.OWL2.SatGraph.SatCheck.checkSatLog_sound",
    "Sabrina.OWL2.SatGraph.SatCheck.checkSatStateMatches_sound",
    "Sabrina.OWL2.SatGraph.SatCheck.checkABoxInconsistent_sound",
    "Sabrina.OWL2.SatGraph.Verification.unravel_models",
    "Sabrina.OWL2.SatGraph.Verification.unravel_named_iff",
    "Sabrina.OWL2.SatGraph.Verification.unravel_root_sat_and_complete",
    "Sabrina.OWL2.SatGraph.Verification.certifyCoreProblem_sound",
    "Sabrina.OWL2.SatGraph.Verification.certifySatClosed_sound",
    "Sabrina.OWL2.SatGraph.Verification.satFacts_subsumers_sound",
    "Sabrina.OWL2.SatGraph.Verification.satFacts_clashed_unsat",
    "Sabrina.OWL2.SatGraph.Verification.certified_noncritical_sat",
    "Sabrina.OWL2.SatGraph.Verification.certified_sat_of_active",
    "Sabrina.OWL2.SatGraph.Verification.certified_noncritical_subsumers_iff",
    "Sabrina.OWL2.Classifiers.classifyPureSaturation_sound_complete",
    "Sabrina.OWL2.SatGraph.Coupled.checkLocalModel_sound",
    "Sabrina.OWL2.SatGraph.Coupled.checkLocalModel_sat_and_nonEntails",
    "Sabrina.OWL2.SatGraph.Coupled.checkLocalModel_sound_at",
    "Sabrina.OWL2.SatGraph.Coupled.checkLocalModel_sat_and_nonEntails_at",
    "Sabrina.OWL2.SatGraph.Coupled.checkIntRefute_sound",
    "Sabrina.OWL2.Classifiers.classifyCoupled_sound_complete",
    "Sabrina.OWL2.Classifiers.classifyCoupled_workers_eq",
    "Sabrina.OWL2.Classifiers.classifyELSinglePass_sound_complete",
    "Sabrina.OWL2.Classifiers.classifyDirectEL_sound_complete",
    "Sabrina.OWL2.Classifiers.classifyEnhancedWith_sound_complete",
    "Sabrina.OWL2.Classifiers.classifyEnhancedReal_sound_complete",
    "Sabrina.OWL2.Classifiers.harvestModelPairs_sound",
    "Sabrina.OWL2.Classifiers.classifyEnhancedStd_sound_complete",
    "Sabrina.OWL2.Materialize.decidesAxiomEntails_iff",
    "Sabrina.OWL2.Materialize.materializeWith_entailed",
    "Sabrina.OWL2.Materialize.materializeReal_entailed",
    "Sabrina.OWL2.CoupledMaterialize.coupledMatCore_sound_complete",
    "Sabrina.OWL2.CoupledMaterialize.coupledMaterializeWith_spec",
    "Sabrina.OWL2.CoupledMaterialize.coupledMatChecked_complete",
    "Sabrina.OWL2.CoupledMaterialize.coupledMaterializeWith_assertions_complete",
    "Sabrina.OWL2.CoupledMaterialize.coupledMaterializeWith_complete",
    "Sabrina.OWL2.Materialize.selectSubProperties_entails",
    "Sabrina.OWL2.Materialize.materializeSubDataProps_sound",
    "Sabrina.OWL2.CoupledMaterialize.axiomHolds_withDefs",
    "Sabrina.OWL2.CoupledMaterialize.entails_type_iff",
    "Sabrina.OWL2.CoupledMaterialize.entails_same_iff",
    "Sabrina.OWL2.CoupledMaterialize.entails_subprop_iff",
    "Sabrina.OWL2.CoupledMaterialize.entails_objAssert_iff",
    "Sabrina.OWL2.CoupledMaterialize.entails_dataAssert_iff",
    "Sabrina.OWL2.ABoxAbstraction.no_sameInd_of_noEquality",
    "Sabrina.OWL2.ABoxAbstraction.materializeWithAbstractionRuntime_sound",
    "Sabrina.OWL2.ABoxAbstraction.materializeWithAbstractionRuntime_complete",
    "Sabrina.OWL2.ConclusionEntailment.entails_iff_groups",
    "Sabrina.OWL2.ConclusionEntailment.entailsWithRules_iff_groups",
    "Sabrina.OWL2.ConclusionEntailment.rollUpGroup?_models",
    "Sabrina.OWL2.ConclusionEntailment.rollUpGroup?_entails",
    "Sabrina.OWL2.ConclusionEntailment.rollUpGroup?_entailsWithRules",
    "Sabrina.OWL2.ConclusionEntailment.rollUpGroup?_refutes",
    "Sabrina.OWL2.Justification.enumerateMinimal_spec",
    "Sabrina.OWL2.Justification.explainMinimal_spec",
    "Sabrina.OWL2.Justification.explainMinimal_workers_eq",
    "Sabrina.OWL2.Justification.explainInconsistencyWith_correct",
    "Sabrina.OWL2.Justification.explainEntailmentWith_correct",
    "Sabrina.OWL2.SROIQD.Concept.absorptionPremises_sound",
    "Sabrina.OWL2.SROIQD.Concept.nominalDisj?_sound",
    "Sabrina.OWL2.SROIQD.Concept.nominalGuard?_sound",
    "Sabrina.OWL2.PackedIndex.contains_ofList",
    "Sabrina.OWL2.PackedIndex.lookup_eq_containsAt",
    "Sabrina.OWL2.SROIQD.checkModel_sound",
    "Sabrina.OWL2.SROIQD.checkModel_models",
    "Sabrina.OWL2.Normalize.normalizeWithDefs_satisfies_bwd",
    "Sabrina.OWL2.SROIQD.checkEvidence_sound",
    "Sabrina.OWL2.ModuleExtraction.isBotLocalAxiom_antitone",
    "Sabrina.OWL2.ModuleExtraction.extractBotModule_least",
    "Sabrina.OWL2.ModuleExtraction.extractBotModuleFast_mem_iff",
    "Sabrina.OWL2.ModuleExtraction.extractBotModuleFast_sat_iff",
    "Sabrina.OWL2.ModuleExtraction.extractBotModuleFast_entails_iff",
    "Sabrina.OWL2.ModuleExtraction.ValidBotModule.entails_iff_of_signature",
    "Sabrina.OWL2.ModuleExtraction.ValidBotModule.not_entails_sub_of_absent",
    "Sabrina.OWL2.RDF.OWLMapping.owl2_rdf_swrl_roundtrip",
    "Sabrina.OWL2.RDF.OWLMapping.owl2_rdf_anon_fresh_label_roundtrip",
    "Sabrina.OWL2.SWRL.modelsWithRules_nil_iff",
    "Sabrina.OWL2.SWRL.atomHolds_subst_iff",
    "Sabrina.OWL2.SWRL.atomHolds_ground_irrel",
    "Sabrina.OWL2.SWRL.SWRLTab.instantiate_of_no_meta",
    "Sabrina.OWL2.SWRL.SWRLTab.expandRule_iff",
    "Sabrina.OWL2.SWRL.satisfiesDLSafeRule_ground_instance",
    "Sabrina.OWL2.SWRL.findViolatedGroundRules_sound",
    "Sabrina.OWL2.SWRL.satisfiableWithRules_of_checkModel",
    "Sabrina.OWL2.SWRL.FastWitness.satisfies_sound",
    "Sabrina.OWL2.SWRL.FastWitness.satisfiesPatched_sound",
    "Sabrina.OWL2.satisfiable_real_iff",
    "Sabrina.OWL2.entails_real_iff",
    "Sabrina.OWL2.Classification.HierarchyCorrect.toReal",
    "Sabrina.OWL2.SWRL.satisfiableWithRules_real_iff",
    "Sabrina.OWL2.SWRL.entailsWithRules_real_iff",
    "Sabrina.OWL2.SWRL.satisfiesDLSafeRule_transfer",
    "Sabrina.OWL2.SWRL.satisfiableWithRules_real_iff_builtins",
    "Sabrina.OWL2.SWRL.entailsWithRules_real_iff_builtins",
    "Sabrina.OWL2.SWRL.satisfiesDLSafeRule_iff_groundAxiom",
    "Sabrina.OWL2.SWRL.satisfiableWithRules_real_iff_ground",
    "Sabrina.OWL2.SWRL.entailsWithRules_real_iff_ground",
    "Sabrina.OWL2.SWRL.unfoldRuled_sat_iff",
    "Sabrina.OWL2.SWRL.ent_unfoldRuled_iff",
    "Sabrina.OWL2.SWRL.realBuiltinSem_pull",
    "Sabrina.OWL2.SWRL.stdBuiltinSem_pull",
    "Sabrina.OWL2.SWRL.realBuiltinSem_output",
    "Sabrina.OWL2.SWRL.stdBuiltinSem_output",
    "Sabrina.OWL2.Justification.explainInconsistencyRuntime_correct",
    "Sabrina.OWL2.Justification.explainEntailmentRuntime_correct",
    "Sabrina.OWL2.Justification.freeSolve_exact",
    "Sabrina.OWL2.Justification.exists_case",
    "Sabrina.OWL2.Justification.explainCheck_exact",
    "Sabrina.OWL2.Justification.ruleUnsat?_exact",
    "Sabrina.OWL2.Justification.ruleEntails?_exact",
    "Sabrina.OWL2.Justification.explainRuleInconsistency_correct",
    "Sabrina.OWL2.Justification.explainRuleEntailment_correct",
    "Sabrina.OWL2.Classification.sat_real_iff_of_guard",
    "Sabrina.OWL2.Classification.fastConsistencyCheck_exact",
    "Sabrina.OWL2.Classification.fastConsistencyCheck_isSome_of_decideReal",
    "Sabrina.OWL2.Classification.RealAgree.of_wider",
    "Sabrina.OWL2.FunctionalSyntaxSpec.Denotes_unique",
    "Sabrina.OWL2.FunctionalSyntaxSpec.Reads_unique",
    "Sabrina.OWL2.FunctionalSyntaxSpec.Denotes_imp_Reads",
    "Sabrina.OWL2.FunctionalSyntaxSpec.decodeLiteral_plainLiteral_eq_xsdString",
    "Sabrina.OWL2.Classification.classifyExtendedQuery_fast_exact",
    "Sabrina.OWL2.Classifiers.fast_decides_mod",
    "Sabrina.OWL2.Classifiers.fast_decides_inst_mod",
    "Sabrina.OWL2.Justification.decidesAxiomEntails_fast",
    "Sabrina.OWL2.Classifiers.classifyTableauFallback_correct",
    "Sabrina.OWL2.Classifiers.classifyTableauFallback_correct_plain",
    "Sabrina.OWL2.Classifiers.classifyTableauFallback_isSome_of_strict",
    "Sabrina.OWL2.Classifiers.classifyLoweredRulesRuntime_correct",
    "Sabrina.OWL2.Classifiers.classifyOntologyFastWithModelRuntime_correct",
    "Sabrina.OWL2.Classifiers.classifyOntologyFastRuntime_correct",
    "Sabrina.OWL2.Classifiers.classifyOntologyFastRuntime_isSome_of_strict",
    "Sabrina.OWL2.Classifiers.classifyOntologyFastRuntime_exists_correct_of_strict",
    "Sabrina.OWL2.Classifiers.consistencyFastRuntime_correct",
    "Sabrina.OWL2.Classifiers.consistencyFastRuntime_isSome_of_strict",
    "Sabrina.OWL2.Classifiers.consistencyFastRuntime_exists_correct_of_strict",
    "Sabrina.OWL2.Classifiers.classifyOntologyFastRuntime_strict_nonvacuous",
    "Sabrina.OWL2.SpecDL.admitted_of_spec",
    "Sabrina.OWL2.SpecDL.ex06MixedCycle_OWL2DL",
    "Sabrina.OWL2.SpecDL.ex06MixedCycle_not_OWL2DLRegular",
    "Sabrina.OWL2.SpecDL.ex01AnonTwoNamedOnNonroot_OWL2DLRegular",
    "Sabrina.OWL2.SpecDL.ex02HasKeyInverse_OWL2DLRegular",
    "Sabrina.OWL2.SpecDL.ex04DuplicateAnonEdge_OWL2DLRegular",
    "Sabrina.OWL2.Classifiers.classifyOntologyFastRuntime_isSome_of_spec",
    "Sabrina.OWL2.Classifiers.classifyOntologyFastRuntime_exists_correct_of_spec",
    "Sabrina.OWL2.Classifiers.consistencyFastRuntime_isSome_of_spec",
    "Sabrina.OWL2.Classifiers.consistencyFastRuntime_exists_correct_of_spec",
    "Sabrina.OWL2.Classifiers.classifyOntologyFastRuntime_spec_nonvacuous",
    "Sabrina.OWL2.ModuleExtraction.extractBotModuleWithIndex_countP_le",
    "Sabrina.OWL2.Classifiers.analyzeSaturation_sound",
    "Sabrina.OWL2.HornCB.classifyHornCB_sound_complete",
    "Sabrina.OWL2.EL.normalizeEL_entails_sub_iff",
    "Sabrina.OWL2.Classifiers.checkClosureLog_sound",
    "Sabrina.OWL2.Classifiers.checkedClosureTypes_sound",
    "Sabrina.OWL2.Classifiers.realizeFromHierarchyWithModelRuntime_correct",
    "Sabrina.OWL2.Materialize.materializeExtraRuntime_sound",
    "Sabrina.OWL2.Materialize.materializeOntologyRuntime_sound",
    "Sabrina.OWL2.Materialize.tctxCovers_build",
    "Sabrina.OWL2.Materialize.materializeSubDataProps_complete",
    "Sabrina.OWL2.Materialize.filterFreshInferred_entails",
    "Sabrina.OWL2.Materialize.boundedRecheck_preserves_entailed",
    "Sabrina.OWL2.Materialize.filterAndSelectMaterialized_entails",
    "Sabrina.OWL2.Materialize.materializeRuleFreePipeline_sound_complete",
    "Sabrina.OWL2.Materialize.completeness_not_vacuous",
    "Sabrina.OWL2.Materialize.entails_hf_of_filterAndSelect",
    "Sabrina.OWL2.vacuityWitness_not_entails_hierarchyFacts",
    "Sabrina.OWL2.Materialize.verifiedEntails?_exact",
    "Sabrina.OWL2.Materialize.subDataFallback_spec",
    "Sabrina.OWL2.Materialize.subDataStep_spec",
    "Sabrina.OWL2.Materialize.materializeSubProps_complete",
    "Sabrina.OWL2.Materialize.materializeSameInds_complete",
    "Sabrina.OWL2.Materialize.materializeOntologyRuntime_core_complete",
    "Sabrina.OWL2.Materialize.moduleModel?_model",
    "Sabrina.OWL2.SWRL.lowering_model",
    "Sabrina.OWL2.SWRL.lowered_entails_sound_ext",
    "Sabrina.OWL2.SWRL.lowered_entails_complete",
    "Sabrina.OWL2.SWRL.lowering_complete_model",
    "Sabrina.OWL2.SWRL.concreteGrounding_complete_model",
    "Sabrina.OWL2.SWRL.lowered_entails_subObject_complete",
    "Sabrina.OWL2.SWRL.lowered_entails_subData_complete",
    "Sabrina.OWL2.SWRL.subDataRuleBranch_sat_iff",
    "Sabrina.OWL2.SWRL.subDataRuleCheck_sound",
    "Sabrina.OWL2.SWRL.subDataRuleRepCheck_sound",
    "Sabrina.OWL2.SWRL.satisfiesDLSafeRule_withAnonymous_agree",
    "Sabrina.OWL2.SWRL.freshRuleAnonDoc_spec",
    "Sabrina.OWL2.SWRL.branchAt_sat_of_branch",
    "Sabrina.OWL2.SWRL.repCover_sound",
    "Sabrina.OWL2.modelsWithRules_swap",
    "Sabrina.OWL2.modelsWithRulesAt_relabel",
    "Sabrina.OWL2.Materialize.swrlSubDataExtra_spec",
    "Sabrina.OWL2.SWRL.lowered_sat_iff",
    "Sabrina.OWL2.Materialize.swrlEngine_spec",
    "Sabrina.OWL2.Materialize.materializeDLSafeSWRL_sound_complete",
    "Sabrina.OWL2.Materialize.lowerForServices_exact",
    "Sabrina.OWL2.Materialize.realizeLowered_correct",
    "Sabrina.OWL2.Materialize.materializeRuleSummary_sound",
    "Sabrina.OWL2.Materialize.materializeRuleSummary_complete",
    "Sabrina.OWL2.Materialize.materializeLoweredRules_sound",
    "Sabrina.OWL2.MaterializeCertify.materializeCertified_sound_complete",
    "Sabrina.OWL2.MaterializeCertify.reachSet_sound",
    "Sabrina.OWL2.SWRL.realBuiltinSem_cut",
    "Sabrina.OWL2.SWRL.mem_openLemmas_holds",
    "Sabrina.OWL2.SWRL.openDecide_sat_sound",
    "Sabrina.OWL2.SWRL.openDecide_unsat_sound",
    "Sabrina.OWL2.SWRL.symDecide_sat",
    "Sabrina.OWL2.SWRL.symDecide_unsat_sound",
    "Sabrina.OWL2.SWRL.theory_sound",
    "Sabrina.OWL2.SWRL.Linear.refute_sound",
    "Sabrina.OWL2.SWRL.decideOpenRules_sound",
    "Sabrina.OWL2.OpenServices.openClassify_correct",
    "Sabrina.OWL2.OpenServices.openClassify_answer",
    "Sabrina.OWL2.OpenServices.openRealize_correct",
    "Sabrina.CLI.satC_withAxioms",
    "Sabrina.CLI.entC_someone",
    "Sabrina.CLI.modelC_withInds",
    "Sabrina.CLI.satC_rlNames",
    "Sabrina.CLI.readsText_of_parseDocumentWithId",
    "Sabrina.CLI.dropSQWRLQueries_eq_of_zero",
    "Sabrina.CLI.readDocumentWithOriginals_eq_of_empty",
    "Sabrina.CLI.prepareSWRLProfile_eq",
    "Sabrina.OWL2.OpenServices.openMaterialize_correct",
    "Sabrina.OWL2.AssertionFill.decideAll_spec",
    "Sabrina.OWL2.AssertionFill.complete_sound",
    "Sabrina.OWL2.AssertionFill.complete_correct",
    "Sabrina.OWL2.MaterializeCertify.not_entails_of_model",
    "Sabrina.OWL2.SWRL.groundConcreteRules_sound",
    "Sabrina.OWL2.SWRL.groundConcreteRules_complete",
    "Sabrina.OWL2.SWRL.concreteGrounding_sat_iff",
    "Sabrina.OWL2.SWRL.encodeGroundRuleSmart_sound",
    "Sabrina.OWL2.SWRL.cegarLoop_sound",
    "Sabrina.OWL2.SWRL.staticPass_iff",
    "Sabrina.OWL2.SWRL.decideWithSWRLFastWitness_sound",
    "Sabrina.OWL2.SWRL.decideWithSWRLFast_sound",
    "Sabrina.OWL2.SWRL.concreteGrounding_complete_ext",
    "Sabrina.OWL2.SWRL.fastWitness_sound",
    "Sabrina.OWL2.SWRL.fastSat_sound",
    "Sabrina.OWL2.SWRL.fastEntailsConsistent_sound",
    "Sabrina.OWL2.SWRL.entailsFast_sound",
    "Sabrina.OWL2.SWRL.classifyRulesCEGAR_correct",
    "Sabrina.OWL2.SWRL.classifyWithRulesAt_correct",
    "Sabrina.OWL2.SWRL.classifyWithRulesV_correct",
    "Sabrina.OWL2.SWRL.classifyBetween_correct",
    "Sabrina.OWL2.SWRL.beside_of_entailsWithRules",
    "Sabrina.OWL2.SWRL.entailsWithRulesClassify_sound",
    "Sabrina.OWL2.SWRL.satWithRules_witnessAssertion_of_existsWitness",
    "Sabrina.OWL2.SWRL.entailsWithRules_of_witnessAssertion_unsat",
    "Sabrina.OWL2.SWRL.tboxEntails_sound",
    "Sabrina.OWL2.Classification.fastConsistencyCheck_sound_of",
    "Sabrina.OWL2.Classification.fastConsistencyCheck_sound_wider",
    "Sabrina.OWL2.SWRL.realBuiltinSem_values_iff",
    "Sabrina.OWL2.Classifiers.collectToldSups_sound",
    "Sabrina.OWL2.Classifiers.harvestInitModelInfo_ok",
    "Sabrina.OWL2.Materialize.decidesAxiomEntails_iff_on",
    "Sabrina.OWL2.SROIQD.Termination.ExtendedQuery.negateQueryBranches_realFree",
    "Sabrina.OWL2.SROIQD.Termination.WiderData.satisfiable_real_iff_wider",
    "Sabrina.OWL2.SROIQD.Termination.WiderData.entails_subClass_real_iff_wider",
    "Sabrina.OWL2.SROIQD.Termination.WiderData.entails_classAssertion_real_iff_wider",
    "Sabrina.OWL2.SWRL.rulesRealSafe_of_realFree",
    "Sabrina.OWL2.Classifiers.classifyCoupled_real",
    "Sabrina.OWL2.Classifiers.classifyEnhancedStd_real",
    "Sabrina.OWL2.Classifiers.classifyExact_real",
    "Sabrina.OWL2.Classifiers.classifyPureSaturation_real",
    "Sabrina.OWL2.BinaryAbsorption.binaryAbsorb_sound",
    "Sabrina.OWL2.BinaryAbsorption.binaryAbsorb_sat_iff",
    "Sabrina.OWL2.Normalize.normalizeWithDefs_satisfiable_iff_models",
    "Sabrina.OWL2.Normalize.normalizeWithDefs_entails_subClass_iff_models",
    "Sabrina.OWL2.Normalize.unfoldOntology_entails_iff_with",
    "Sabrina.OWL2.satisfiable_real_iff_unfold",
    "Sabrina.OWL2.entails_real_iff_unfold",
    "Sabrina.OWL2.satisfiable_real_iff'",
    "Sabrina.OWL2.entails_real_iff'",
    "Sabrina.OWL2.Classification.HierarchyCorrect.toReal'",
    "Sabrina.OWL2.realFreeUnfolded_cons_fixed",
    "Sabrina.OWL2.EL.normalizeEL_sat_iff",
    "Sabrina.OWL2.EL.decideELConsistency_sound_with",
    "Sabrina.OWL2.Normalize.normalizeWithDefs_witness_sat_iff",
    "Sabrina.OWL2.Classification.tableauBranch_sound",
    "Sabrina.OWL2.Classification.elBranch_sound",
    "Sabrina.OWL2.Classification.counterBranch_sound",
    "Sabrina.OWL2.Classification.fastConsistencyCheck_sound",
    "Sabrina.OWL2.Classification.fastConsistencyCheck_sound_datatypeMap",
    "Sabrina.OWL2.Classification.classifyOntologyRuntime_sound_complete",
    "Sabrina.OWL2.Classification.realizeOntologyRuntime_sound_complete",
    "Sabrina.OWL2.SWRL.evalBuiltinRel_of_output",
    "Sabrina.OWL2.SWRL.realBuiltinSem_add_nat_succ_iff",
    "Sabrina.OWL2.SWRL.ValueBounds.compact_preserves_add_one",
    "Sabrina.OWL2.SWRL.ValueBounds.finite_slots",
    "Sabrina.OWL2.SWRL.ValueBounds.functional_named_slots",
    "Sabrina.OWL2.SWRL.DataTransport.Transport.classHolds_iff",
    "Sabrina.OWL2.SWRL.DataTransport.Transport.satisfies",
    "Sabrina.OWL2.SWRL.ValueBounds.exists_named_compaction",
    "Sabrina.OWL2.SWRL.ValueBounds.NamedCompaction.successor_edge",
    "Sabrina.OWL2.SWRL.ValueBounds.NamedCompaction.integerRange",
    "Sabrina.OWL2.SWRL.ValueBounds.NamedCompaction.satisfies_bounded_extension",
    "Sabrina.OWL2.SWRL.ValueBounds.checkSlot_sound",
    "Sabrina.OWL2.SWRL.ValueBounds.successorAtoms_sound",
    "Sabrina.OWL2.SWRL.ValueBounds.admitInput_model_bound",
    "Sabrina.OWL2.SWRL.ValueBounds.admitInput_bounded_owl_sat_iff",
    "Sabrina.OWL2.SWRL.ValueBounds.checkRule_transport",
    "Sabrina.OWL2.SWRL.ValueBounds.admitInput_bounded_swrl_sat_iff",
    "Sabrina.OWL2.SWRL.groundAllRulesNominalSelf_holds_iff",
    "Sabrina.OWL2.SWRL.ValueBounds.lowerBounded_sat_iff",
    "Sabrina.OWL2.SWRL.ValueBounds.lowerBounded_subsumption_iff",
    "Sabrina.OWL2.SWRL.ValueBounds.lowerBounded_entails_iff",
    "Sabrina.OWL2.SWRL.ValueBounds.lowerBounded_query_entails_iff",
    "Sabrina.OWL2.SWRL.ValueBounds.lowerBounded_subObjectProperty_iff",
    "Sabrina.OWL2.SWRL.counterexample_satWithRules_iff",
    "Sabrina.OWL2.SROIQD.Problem.allIndividuals_eq_fast",
    "Sabrina.OWL2.SWRL.builtinToDataRange_equal_iff",
    "Sabrina.OWL2.SWRL.builtinToDataRange_notEqual_iff",
    "Sabrina.OWL2.SWRL.builtinToDataRange_real_iff",
    "Sabrina.OWL2.SWRL.encodeGroundAtom_holds_iff",
    "Sabrina.OWL2.SWRL.encodeGroundRule_holds_iff",
    "Sabrina.OWL2.SWRL.encodeSingleIndGroundRule_holds_iff",
    "Sabrina.OWL2.SWRL.encodeUnaryRule_holds_iff",
    "Sabrina.OWL2.SWRL.rollupOneIndVar_holds_iff",
    "Sabrina.OWL2.SWRL.rollupLocalIndVars_holds_iff",
    "Sabrina.OWL2.SWRL.groundRuleAll_holds_iff",
    "Sabrina.OWL2.SWRL.encodeDLSafeRule_holds_iff",
    "Sabrina.OWL2.SWRL.groundAllRules_holds_iff",
    "Sabrina.OWL2.SWRL.groundAllRules_sat_iff",
    "Sabrina.OWL2.SWRL.groundAllRules_entails_iff",
    "Sabrina.OWL2.SWRL.rollupOneDataVar_holds_iff",
    "Sabrina.OWL2.SWRL.decideRealWithSWRL_iff",
    "Sabrina.OWL2.FunctionalSyntaxSpec.Denotes_unique",
    "Sabrina.OWL2.FunctionalSyntaxSpec.Reads_unique",
    "Sabrina.OWL2.FunctionalSyntaxSpec.Denotes_imp_Reads",
    "Sabrina.OWL2.FunctionalSyntaxSpec.decodeLiteral_plainLiteral_eq_xsdString",
    "Sabrina.OWL2.FunctionalSyntaxComplete.tokenize_iff",
    "Sabrina.OWL2.FunctionalSyntaxComplete.parseDocumentUnbounded_iff",
    "Sabrina.OWL2.FunctionalSyntaxComplete.parseDocumentUnbounded_of_Denotes",
    "Sabrina.OWL2.FunctionalSyntaxComplete.parseDocumentWithId_sound",
    "Sabrina.OWL2.FunctionalSyntaxComplete.parseDocumentWithId_complete_or_budget",
    "Sabrina.OWL2.FunctionalSyntaxComplete.parseDocumentWithId_of_Denotes_or_budget",
    "Sabrina.OWL2.FunctionalSyntaxFast.parseDocumentWithId_ok_iff",
    "Sabrina.OWL2.FunctionalSyntaxFast.parseDocumentWithId_sound",
    "Sabrina.OWL2.FunctionalSyntaxFast.parseDocumentWithId_complete_or_budget",
    "Sabrina.OWL2.FunctionalSyntaxFast.parseDocumentWithId_of_Denotes_or_budget",
    "Sabrina.OWL2.FunctionalSyntaxFast.parseDocument_ok_iff",
]


def strip_lean_comments(text: str) -> str:
    """Remove Lean line comments (--) and nested block comments (/- ... -/) while preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i:i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i:i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def scan_source() -> list[str]:
    violations: list[str] = []
    for pkg in ("packages/sabrina",):
        for p in sorted((ROOT / pkg).rglob("*.lean")):
            if ".lake" in p.parts:
                continue
            cleaned = strip_lean_comments(p.read_text(encoding="utf-8"))
            for idx, line in enumerate(cleaned.splitlines(), 1):
                stripped = line.strip()
                if re.search(r"\b(?:sorry|admit)\b", stripped):
                    violations.append(f"{p.relative_to(ROOT)}:{idx}: contains sorry/admit")
                if re.match(r"^(?:private\s+|protected\s+)?axiom\s+", stripped):
                    violations.append(f"{p.relative_to(ROOT)}:{idx}: declares custom axiom")
    return violations


def check_kernel_axioms() -> list[str]:
    imports = "\n".join(f"import {m}" for m in ("Lean", *HEADLINE_MODULES))
    theorems = ", ".join(f"`{name}" for name in HEADLINE_THEOREMS + ENTRY_POINTS)
    allowed = ", ".join(f"`{name}" for name in sorted(ALLOWED_AXIOMS))
    source = f"""{imports}

open Lean Elab Command

run_cmd do
  let allowed : List Name := [{allowed}]
  for name in ([{theorems}] : List Name) do
    unless (← getEnv).contains name do
      logError m!"Unknown declaration: {{name}}"
      continue
    let axioms ← collectAxioms name
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    if unexpected.isEmpty then
      logInfo m!"{{name}} depends on {{axioms}}"
    else
      logError m!"{{name}} depends on non-standard axioms: {{unexpected}}"
"""
    cmd = ["lake", "env", "lean", "--stdin"]
    proc = subprocess.run(cmd, input=source, cwd=ROOT, text=True, capture_output=True)
    if proc.returncode != 0:
        return [f"lean kernel axiom check failed:\n{proc.stderr}\n{proc.stdout}"]
    print(proc.stdout, end="")
    return []


def main() -> int:
    print("[1/2] Scanning all Lean source files for sorry/admit/custom axioms...")
    src_err = scan_source()
    if src_err:
        for e in src_err:
            print("ERROR:", e)
        return 1
    print("  OK: zero sorry/admit/custom axioms across SABRINA.")

    print("[2/2] Auditing Lean 4 kernel axiom dependencies for headline theorems...")
    ax_err = check_kernel_axioms()
    if ax_err:
        for e in ax_err:
            print("ERROR:", e)
        return 1
    print("  OK: strictly standard Lean core axioms (propext, Classical.choice, Quot.sound).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
