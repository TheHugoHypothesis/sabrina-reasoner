import Sabrina.Kernel.SaturationCompleteness.ClosedRel

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

/-! ### 5. Cardinality (`AtLeast` / `AtMost`) and `mergeCandidates` -/

/-- Object-quantifier nesting depth of a `Concept`; preserved identically by `Concept.dual`. -/
def objQuantDepth : Concept → Nat
  | .top | .bottom | .lit .. | .nom .. | .self ..
  | .dataSome .. | .dataAll .. | .dataValue .. | .dataMin .. | .dataMax .. => 0
  | .conj a b | .disj a b => max (objQuantDepth a) (objQuantDepth b)
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => 1 + objQuantDepth c

end Sabrina.OWL2.SatGraph.Verification
