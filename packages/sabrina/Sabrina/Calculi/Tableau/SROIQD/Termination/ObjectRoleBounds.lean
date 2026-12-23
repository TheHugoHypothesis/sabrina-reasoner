import Sabrina.Calculi.Tableau.SROIQD.Termination.UniversalRoleAxioms
import Sabrina.Semantics.OWL2.Profile
import Sabrina.Semantics.OWL2.WellFormed

/-! Certified object reasoning when the input role box has no validated rank.
Locality preserves satisfiability exactly. For the remaining chains, a ranked
relaxation can certify inconsistency and a ranked strengthening can certify a
model. Inconclusive combinations have no verdict. -/

namespace Sabrina.OWL2.ObjectRoleBounds

open Datatypes (datatypeMap)
open SROIQD.Termination.BlockedForest (decideWithTopRoleAxioms?)

def relax : Axiom → List Axiom
  | .subObjectPropertyChain .. => []
  | ax => [ax]

def strengthen : Axiom → List Axiom
  | .subObjectPropertyChain [] h => [.reflexiveObjectProperty h]
  | .subObjectPropertyChain (r :: rs) h =>
    .transitiveObjectProperty h :: ((r :: rs).map fun s => .subObjectProperty s h)
  | ax => [ax]

def decideBounds? (o : Ontology) : Option Bool :=
  if decideWithTopRoleAxioms? (o.flatMap relax) = some false then some false
  else if decideWithTopRoleAxioms? (o.flatMap strengthen) = some true then some true
  else none

/-- Keep the original simplicity/structure checks before extracting a module.
Try the exact ranked model construction on a strictly smaller module first. -/
def decideObjectHierarchy? (o : Ontology) : Option Bool := do
  let (defs, p) ← Normalize.normalizeWithDefs o
  if (Profile.profileOntology o).hasData || !(o.all (WellFormed.checkAxiom defs) && p.checkSimpleWithTop) then none
  else
    let m := (Profile.extractBotModule o {}).1
    (if m.length < o.length then decideWithTopRoleAxioms? m else none) <|> decideBounds? m

end Sabrina.OWL2.ObjectRoleBounds
