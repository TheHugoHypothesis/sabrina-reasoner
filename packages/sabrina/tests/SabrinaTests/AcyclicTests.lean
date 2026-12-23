import Proofs.Calculi.Tableau.SROIQD.Termination.Acyclic

/-! Checks of `Sabrina.Calculi.Tableau.SROIQD.Termination.Acyclic` on concrete inputs. -/

namespace SabrinaTests.Acyclic

open Sabrina
open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.Acyclic
open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.OWL2.DecisionProcedure
open Sabrina.OWL2.Normalize (DatatypeDefs normalizeWithDefs)

#guard (match run topConjunction with | .sat _ => true | .unsat _ => false)

end SabrinaTests.Acyclic
