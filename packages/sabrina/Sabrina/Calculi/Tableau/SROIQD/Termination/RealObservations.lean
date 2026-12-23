import Sabrina.Semantics.Data.Datatypes.RealDatatype
import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataAlgebra

/-! OWL facet bounds are literals. A finite set of atoms can observe only
the position of an irrational value relative to its rational endpoints.
This module relates those observations to the executable datatype map. -/

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Datatypes

def rationalEndpoints : DataRange → List Rat
  | .restriction _ fs => fs.filterMap fun f =>
      match decodeLiteral f.bound with
      | some (.number b) => some b
      | _ => none
  | _ => []

end Sabrina.OWL2.SROIQD.Termination.WiderData
