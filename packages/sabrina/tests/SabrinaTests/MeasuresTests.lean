import Proofs.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Measures

/-! Checks of `Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Measures` on concrete inputs. -/

namespace SabrinaTests.Measures

open Sabrina
open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.BlockedBranch
open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

#guard (match decideAccessible infiniteChainFragment infiniteChainAccessible with
  | .sat _ => true
  | .unsat _ => false)

#guard (match decideAccessible collisionFragment collisionAccessible with
  | .sat _ => false
  | .unsat _ => true)

end SabrinaTests.Measures
