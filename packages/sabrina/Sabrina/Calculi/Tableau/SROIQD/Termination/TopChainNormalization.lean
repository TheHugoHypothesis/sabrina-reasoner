import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQDecidable

namespace Sabrina.OWL2.RoleHierarchy

open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.OWL2.SROIQD.Termination.BlockedForest
  (decideAdmittedOntology?)

def isTopHeadedChain : Axiom → Bool
  | .subObjectPropertyChain body (.named head) =>
    decide (2 ≤ body.length) && head == topObjectProperty
  | _ => false

/-- The top relation already contains every composition. Preserve malformed
chain lengths so that lowering cannot bypass the source arity check. -/
def eraseTopHeadedChains (o : Ontology) : Ontology :=
  o.filter fun a => !isTopHeadedChain a

/-- Use the existing solver after removing only the tautological chains.
All its usual admission checks apply to the remaining ontology. -/
def decideAfterErasingTopChains? (o : Ontology) : Option Bool :=
  decideAdmittedOntology? (eraseTopHeadedChains o)

end Sabrina.OWL2.RoleHierarchy
