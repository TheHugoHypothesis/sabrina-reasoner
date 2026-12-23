import Sabrina.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.Parser
import Proofs.Semantics.OWL2.WellFormed
import Proofs.Calculi.Tableau.SROIQD.Termination.RealDecision
import Proofs.Calculi.Tableau.SROIQD.Termination.XMLLiteralValidation

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.Parser`. -/

namespace Sabrina.OWL2.SROIQD.Termination.SourceImport

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.WellFormed
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.XMLLiteral

/-! ### 3. Universal Document-Scope Invariant for Arbitrary Source Text -/

/-- Successful parsing checks the document identifier and the scope of all
anonymous individuals before exposing the typed document. -/
theorem parseSourceDocument_inScope {docId : String} {input : String} {doc : SourceDocument}
    (h : parseSourceDocument docId input = some doc) :
    doc.docId = docId ∧ docInScope docId doc.ontology = true := by
  simp only [parseSourceDocument, Option.bind_eq_some_iff] at h
  obtain ⟨tokens, _, parsed, _, hresult⟩ := h
  split at hresult
  · rename_i hscope
    cases hresult
    simpa only [Bool.and_eq_true, beq_iff_eq] using hscope
  · contradiction

end Sabrina.OWL2.SROIQD.Termination.SourceImport
