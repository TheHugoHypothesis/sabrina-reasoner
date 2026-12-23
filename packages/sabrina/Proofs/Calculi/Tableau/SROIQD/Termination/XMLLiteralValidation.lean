import Sabrina.Calculi.Tableau.SROIQD.Termination.XMLLiteralValidation
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Partition
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Reverse
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Forward
import Proofs.Semantics.Data.Datatypes.XMLLiteral

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.XMLLiteralValidation`. -/

namespace Sabrina.OWL2.SROIQD.Termination.XMLLiteral

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.WiderData

theorem decideWithStrictXMLLiterals_iff {o : Ontology} {b : Bool}
    (h : decideWithStrictXMLLiterals? o = some b) :
    ontologyXMLLiteralsValid true o = true ∧ (b = true ↔ Satisfiable datatypeMap o) := by
  unfold decideWithStrictXMLLiterals? at h
  split at h
  · rename_i hxml
    exact ⟨hxml, decideWithWiderDataRanges_iff h⟩
  · cases h

/-! ### 5. Live `#guard` regressions for XML 1.0, Namespaces in XML 1.0, & Exc-C14N -/

#print axioms canonicalXMLLiteral_implies_wellFormed

#print axioms xmlContentNoNS_accepts_undeclared_prefix

#print axioms datatypeMap_xmlLiteral_iff

#print axioms datatypeMap_valueSpace_xmlLiteral_iff

#print axioms datatypeMap_validLiteral_xmlLiteral_iff

#print axioms datatypeMap_rejects_malformed_xml

#print axioms datatypeMap_rejects_illFormed_namespaces

#print axioms datatypeMap_rejects_noncanonical_xml

#print axioms ontologyXMLLiteralsValid_iff

#print axioms decideWithStrictXMLLiterals_iff

end Sabrina.OWL2.SROIQD.Termination.XMLLiteral
