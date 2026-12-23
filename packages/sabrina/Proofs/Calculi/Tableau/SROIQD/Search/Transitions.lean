import Sabrina.Calculi.Tableau.SROIQD.Search.Transitions
import Proofs.Calculi.Tableau.SROIQD.Branch
import Proofs.Semantics.SROIQD.Semantics

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Search.Transitions`. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole InclusionVerdict)
open Sabrina.RoleChains (Graph)
open Sabrina.OWL2.Datatypes (Value FloatVal DateTimeVal datatypeMap decodeLiteral samplePattern)
open Sabrina.OWL2.DataRanges (compile compileSolvedRange SolvedRange)

attribute [local instance] instHashableDataRange_Transitions

attribute [local instance] instHashableConcept_Transitions

attribute [local instance] instLawfulHashableDataRange_Transitions

attribute [local instance] instLawfulHashableConcept_Transitions

theorem Branch.add_edges_eq (s : Branch) (x : Nat) (c : Concept) :
    (s.add x c).edges = s.edges := by
  unfold Branch.add
  split <;> rfl

end Sabrina.OWL2.SROIQD
