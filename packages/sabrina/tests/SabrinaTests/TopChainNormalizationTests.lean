import Proofs.Calculi.Tableau.SROIQD.Termination.TopChainNormalization

/-! Checks of `Sabrina.Calculi.Tableau.SROIQD.Termination.TopChainNormalization` on concrete inputs. -/

namespace SabrinaTests.TopChainNormalization

open Sabrina
open Sabrina.OWL2
open Sabrina.OWL2.RoleHierarchy
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.OWL2.SROIQD.Termination.BlockedForest
  (decideAdmittedOntology?)

private def topChain : Axiom :=
  .subObjectPropertyChain [.named "r", .named topObjectProperty, .named "r"]
    (.named topObjectProperty)

private def malformedTopChain : Axiom :=
  .subObjectPropertyChain [.named "r"] (.named topObjectProperty)

#guard decideAdmittedOntology? [topChain] == none

#guard decideAfterErasingTopChains? [topChain] == some true

#guard decideAfterErasingTopChains? [topChain, .subClassOf (.named thing) (.named nothing)] ==
  some false

#guard decideAfterErasingTopChains? [malformedTopChain] == none

end SabrinaTests.TopChainNormalization
