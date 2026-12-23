import Sabrina.CLI.Routes
import Proofs.Calculi.Tableau.SROIQD.Search.Transitions
import Proofs.Calculi.Tableau.SROIQD.Search.Propose
import Proofs.Kernel.Data.DataCertificates
import Proofs.Services.ABox.MaterializeComplete
import Proofs.Services.ABox.SWRLMaterialize
import Proofs.Services.Explain.RuleExplain
import Proofs.Strategy.Pipeline.CompactEL
import Proofs.Calculi.Tableau.SROIQD.OntologyQueries
import Proofs.Calculi.Tableau.SROIQD.Termination.OWLUniversal
import Proofs.Calculi.Tableau.SROIQD.Termination.ObjectRoleBounds
import Proofs.Frontend.Preprocess.Locality
import Proofs.Procedures.Classification.FastConsistencySound
import Proofs.Services.ABox.AssertionFill
import Proofs.Services.ABox.MaterializeCertify
import Proofs.Services.ABox.OpenServices
import Proofs.Services.Explain.RuntimeSound
import Proofs.Services.Rules.SWRLReduction.FastQuery
import Proofs.Semantics.Rules.ConclusionEntailment
import Proofs.Services.Rules.SWRLReduction.RuleClassifySound
import Proofs.Strategy.Pipeline.FastRuntimeSound

/-! Proofs about `Sabrina.CLI.Routes`. -/

namespace Sabrina.CLI

open Sabrina.OWL2 Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax (ResolvedOFNClosure EntityDecl)
open Sabrina.OWL2.SWRL (realBuiltinSem)
open Sabrina.OWL2.SROIQD.Termination.ExactQuery (queryVerdictClaimWith)
open Sabrina.ALC (InclusionVerdict)

section Free

variable {c : ResolvedOFNClosure}

theorem isEmpty_nil {α : Type} {l : List α} (h : l.isEmpty = true) : l = [] :=
  List.isEmpty_iff.mp h

/-- A checked tableau certificate for the normalized ontology decides consistency. -/
theorem consistency_evidence (hr : c.rules = []) {defs : Normalize.DatatypeDefs}
    {p : SROIQD.Problem} {e : SROIQD.Evidence}
    (hn : Normalize.normalizeWithDefs c.ontology = some (defs, p))
    (he : SROIQD.evidenceClaim p e) : (Claim.consistency c e.isModel).Holds := by
  refine consistency_std hr ?_
  rw [Normalize.normalizeWithDefs_sat_iff hn,
    SROIQD.satisfiable_iff_sat p (Normalize.normalizeWithDefs_root hn)]
  cases e <;> simpa [SROIQD.evidenceClaim, SROIQD.Evidence.isModel] using he

/-- The ⊥-module of `profileQueryFast` and `profileQueryWithIndex`. -/
theorem profileQueryFast_module (o : Ontology) (q : Axiom) :
    ModuleExtraction.ValidBotModule o (Profile.axiomSig q)
      (ModuleExtraction.profileQueryFast o (some q)).extractedModule
      (ModuleExtraction.extractBotModuleFast o (Profile.axiomSig q)).2 :=
  ModuleExtraction.extractBotModuleFast_valid o _

theorem profileQueryWithIndex_module (idx : ModuleExtraction.LocalityIndex) (o : Ontology)
    (q : Axiom) : ModuleExtraction.ValidBotModule o (Profile.axiomSig q)
      (ModuleExtraction.profileQueryWithIndex idx o (some q)).extractedModule
      (ModuleExtraction.extractBotModuleWithIndex idx o (Profile.axiomSig q)).2 :=
  ModuleExtraction.extractBotModuleWithIndex_valid idx o _

/-- A consistency answer of an inconsistent document decides every query. -/
theorem query_inconsistent {q : Axiom} (h : ¬ SatC c) : (Claim.query c q .inconsistent).Holds :=
  fun hs => h (Materialize.satisfiableWithRules_names_mono (fun x hx => by
    simp only [ruleInds, SWRL.collectNamedIndividuals, List.mem_eraseDups, List.mem_append,
      List.append_nil] at hx ⊢
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)) hs)

end Free

section Rules

variable {c : ResolvedOFNClosure}

/-! ### Justifications -/

/-- A document with a model has no justification of inconsistency. -/
theorem explain_consistent (h : SatC c) :
    (Claim.explainInconsistency c ⟨false, [], true⟩).Holds := by
  have h0 : (false = true ↔ ¬ SatC c) := ⟨fun h => (nomatch h), fun h' => absurd h h'⟩
  refine ⟨h0, fun _ h => (nomatch h), .nil, fun _ J hJ => absurd ?_ hJ.2.1⟩
  obtain ⟨i, hi⟩ := h
  refine ⟨i, Justification.modelsWithRules_of_subset hJ.1 ?_⟩
  rw [Justification.axiomsOf_sourcesOf, Justification.rulesOf_sourcesOf]
  exact hi

end Rules

end Sabrina.CLI
