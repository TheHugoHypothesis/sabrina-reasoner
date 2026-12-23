import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction
import Sabrina.Semantics.Data.Datatypes.XMLLiteral

/-!
Connects the source-level `rdf:XMLLiteral` gate (`Semantics/Data/Datatypes/XMLLiteral`) to the
wider-datatype decision procedure, with regressions for XML 1.0, Namespaces and Exc-C14N.
-/

namespace Sabrina.OWL2.SROIQD.Termination.XMLLiteral

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.WiderData

/-- Wider-datatype decision adapter that requires each XML literal to already be
in strict Exc-C14N canonical lexical form (`checkCanonicalXMLLiteral`). -/
def decideWithStrictXMLLiterals? (o : Ontology) : Option Bool :=
  if ontologyXMLLiteralsValid true o then decideWithWiderDataRanges? o else none

end Sabrina.OWL2.SROIQD.Termination.XMLLiteral
