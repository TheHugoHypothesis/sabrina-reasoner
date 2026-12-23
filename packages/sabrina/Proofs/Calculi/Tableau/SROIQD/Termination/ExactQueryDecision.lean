import Sabrina.Calculi.Tableau.SROIQD.Termination.ExactQueryDecision
import Proofs.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.Parser
import Proofs.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.RoundTrip
import Proofs.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.ImportsAndDecide
import Proofs.Semantics.OWL2.QueryEntailment

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.ExactQueryDecision`. -/

namespace Sabrina.OWL2.SROIQD.Termination.ExactQuery

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.WellFormed
open Sabrina.ALC (InclusionVerdict)
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.XMLLiteral
open Sabrina.OWL2.SROIQD.Termination.SourceImport

theorem decideRealQuery_sound {o : Ontology} {qAx : Axiom} {v : InclusionVerdict}
    (h : decideRealQuery? o qAx = some v) :
    queryVerdictClaimWith realDatatypeMap o qAx v :=
  classifyQueryWith_sound decideRealOntology_iff h

theorem decideWiderQuery_sound {o : Ontology} {qAx : Axiom} {v : InclusionVerdict}
    (h : decideWiderQuery? o qAx = some v) :
    Normalize.queryVerdictClaim o qAx v :=
  (queryVerdictClaimWith_std_iff o qAx v).mp (classifyQueryWith_sound decideWithWiderDataRanges_iff h)

theorem decideRealSourceQuery_sound
    {rootOFN query : String} {library : List (IRI × String)}
    {closure : ResolvedImportClosure} {qAx : Axiom} {v : InclusionVerdict}
    (h : decideRealSourceQuery? rootOFN query library = some (closure, qAx, v)) :
    resolveSourceImports rootOFN library = some closure ∧
    WellFormedOntology closure.flattened ∧
    WellFormedOntology (qAx :: closure.flattened) ∧
    ontologyXMLLiteralsValid true (qAx :: closure.flattened) = true ∧
    parseSourceQuery closure.root.prefixes query = some qAx ∧
    queryVerdictClaimWith realDatatypeMap closure.flattened qAx v := by
  simp only [decideRealSourceQuery?, Option.bind_eq_some_iff] at h
  obtain ⟨cl, hcl, q, hparse, hrest⟩ := h
  split at hrest
  · rename_i hgate
    obtain ⟨⟨hwf1, hwf2⟩, hxml⟩ := Bool.and_eq_true_iff.mp hgate |>.imp Bool.and_eq_true_iff.mp id
    obtain ⟨v', hv', hpair⟩ := Option.map_eq_some_iff.mp hrest
    cases hpair
    exact ⟨hcl, (checkWellFormedOntology_iff _).mp hwf1, (checkWellFormedOntology_iff _).mp hwf2,
      hxml, hparse, decideRealQuery_sound hv'⟩
  · contradiction

theorem decideWiderSourceQuery_sound
    {rootOFN query : String} {library : List (IRI × String)}
    {closure : ResolvedImportClosure} {qAx : Axiom} {v : InclusionVerdict}
    (h : decideWiderSourceQuery? rootOFN query library = some (closure, qAx, v)) :
    resolveSourceImports rootOFN library = some closure ∧
    WellFormedOntology closure.flattened ∧
    WellFormedOntology (qAx :: closure.flattened) ∧
    ontologyXMLLiteralsValid true (qAx :: closure.flattened) = true ∧
    parseSourceQuery closure.root.prefixes query = some qAx ∧
    Normalize.queryVerdictClaim closure.flattened qAx v := by
  simp only [decideWiderSourceQuery?, Option.bind_eq_some_iff] at h
  obtain ⟨cl, hcl, q, hparse, hrest⟩ := h
  split at hrest
  · rename_i hgate
    obtain ⟨⟨hwf1, hwf2⟩, hxml⟩ := Bool.and_eq_true_iff.mp hgate |>.imp Bool.and_eq_true_iff.mp id
    obtain ⟨v', hv', hpair⟩ := Option.map_eq_some_iff.mp hrest
    cases hpair
    exact ⟨hcl, (checkWellFormedOntology_iff _).mp hwf1, (checkWellFormedOntology_iff _).mp hwf2,
      hxml, hparse, decideWiderQuery_sound hv'⟩
  · contradiction

#print axioms negateQueryAxiom_spec

#print axioms counterexample_sat_iff

#print axioms classifyQueryWith_sound

#print axioms decideRealQuery_sound

#print axioms decideWiderQuery_sound

#print axioms decideRealSourceQuery_sound

#print axioms decideWiderSourceQuery_sound

end Sabrina.OWL2.SROIQD.Termination.ExactQuery
