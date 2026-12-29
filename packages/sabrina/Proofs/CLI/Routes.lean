import Sabrina.CLI.Routes
import Sabrina.CLI.SQWRL
import Sabrina.CLI.Reading
import Sabrina.CLI.SWRLProfiles
import Proofs.Frontend.IO.FunctionalSyntaxFastComplete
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
  fun hs => h (SWRL.satisfiableWithRules_names_mono (fun x hx => by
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

section TextClaim

/-- A self-contained `.ofn` document accepted by `FunctionalSyntaxFast.parseDocumentWithId`
    satisfies `ReadsText` for its closure via `parseDocumentWithId_sound`. -/
theorem readsText_of_parseDocumentWithId (docText : String) (workers : Nat)
    (doc : FunctionalSyntax.ParsedDocument)
    (hp : FunctionalSyntaxFast.parseDocumentWithId "doc:0" docText workers = .ok doc)
    (himp : doc.imports = []) :
    ReadsText docText (FunctionalSyntax.closureOfParsed doc) :=
  ⟨doc, FunctionalSyntaxFast.parseDocumentWithId_sound "doc:0" docText workers doc hp,
    himp, rfl, rfl, rfl⟩

private theorem partition_snd_of_fst_nil {α : Type} (p : α → Bool) (l : List α)
    (h : (l.partition p).1 = []) : (l.partition p).2 = l := by
  rw [List.partition_eq_filter_filter] at h ⊢
  simp only at h ⊢
  refine List.filter_eq_self.mpr fun a ha => ?_
  have hfalse : p a = false := by
    cases hpa : p a
    · rfl
    · have := List.mem_filter.mpr ⟨ha, hpa⟩
      rw [h] at this; cases this
  simp [hfalse]

/-- Dropping zero SQWRL queries leaves the closure unchanged. -/
theorem dropSQWRLQueries_eq_of_zero {c : ResolvedOFNClosure}
    (h : (dropSQWRLQueries c).2 = 0) : (dropSQWRLQueries c).1 = c := by
  unfold dropSQWRLQueries at h ⊢
  dsimp only at h ⊢
  have hnil : (c.rules.partition isSQWRLQuery).1 = [] := List.eq_nil_of_length_eq_zero h
  have hsnd : (c.rules.partition isSQWRLQuery).2 = c.rules := partition_snd_of_fst_nil _ _ hnil
  cases c
  dsimp only at hsnd ⊢
  rw [hsnd]

/-- When `readDocumentWithOriginals` reports no unread invalid restrictions, it leaves the closure
    unchanged. -/
theorem readDocumentWithOriginals_eq_of_empty {strict : Bool} {c : ResolvedOFNClosure}
    (h : (readDocumentWithOriginals strict c).2.1 = []) :
    (readDocumentWithOriginals strict c).1 = c := by
  unfold readDocumentWithOriginals at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hc; simp [hc]
  · rename_i hc
    simp only [hc]
    split at h
    · exfalso
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', not_or, not_and] at hc
      have hbad : (c.ontology.any fun ax => (InvalidRestrictions.axiomRanges ax).any isBad) = true ∨
          (c.rules.any fun r => (InvalidRestrictions.ruleRanges r).any isBad) = true := by
        cases h1 : c.ontology.any fun ax => (InvalidRestrictions.axiomRanges ax).any isBad
        · cases h2 : c.rules.any fun r => (InvalidRestrictions.ruleRanges r).any isBad
          · exfalso; exact hc.2 (by simp [h1]) (by simp [h2])
          · exact .inr rfl
        · exact .inl rfl
      have hex : ∃ d ∈ c.ontology.flatMap InvalidRestrictions.axiomRanges ++ c.rules.flatMap InvalidRestrictions.ruleRanges,
          InvalidRestrictions.invalid d ≠ [] := by
        rcases hbad with h1 | h2
        · obtain ⟨ax, hax, hd⟩ := List.any_eq_true.mp h1
          obtain ⟨d, hd', hne⟩ := List.any_eq_true.mp hd
          exact ⟨d, List.mem_append_left _ (List.mem_flatMap.mpr ⟨ax, hax, hd'⟩),
            fun hemp => by simp [isBad, hemp] at hne⟩
        · obtain ⟨r, hr, hd⟩ := List.any_eq_true.mp h2
          obtain ⟨d, hd', hne⟩ := List.any_eq_true.mp hd
          exact ⟨d, List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hd'⟩),
            fun hemp => by simp [isBad, hemp] at hne⟩
      obtain ⟨d, hd, hne⟩ := hex
      dsimp only at h
      have hmem : ∀ x, x ∈ InvalidRestrictions.invalid d → False := fun x hx => by
        have := List.mem_flatMap.mpr ⟨d, hd, hx⟩
        rw [h] at this; cases this
      cases hinv : InvalidRestrictions.invalid d with
      | nil => exact hne hinv
      | cons x _ => exact hmem x (by simp [hinv])
    · rename_i hav; simp [hav]

/-- When no SWRLTab meta-rule expansion takes place, `prepareSWRLProfile` leaves the closure
    unchanged. -/
theorem prepareSWRLProfile_eq {prof : SWRLProfile} {c c' : ResolvedOFNClosure} {w : Nat}
    {fields : List (String × Lean.Json)}
    (hno : (!(prof == .swrltab && c.rules.any SWRL.SWRLTab.hasMetaBuiltin)) = true)
    (h : prepareSWRLProfile prof c w = .ok (c', fields)) : c' = c := by
  unfold prepareSWRLProfile at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h; rfl
  · split at h
    · rename_i hbad; simp [hbad] at hno
    · split at h
      · cases h
      · cases h; rfl

end TextClaim

end Sabrina.CLI
