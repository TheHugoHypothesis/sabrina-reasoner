import Proofs.Calculi.Tableau.SROIQD.Termination.SRIQDecidable

/-! Checks of `Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQDecidable` on concrete inputs. -/

namespace SabrinaTests.SRIQDecidable

open Sabrina
open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.BlockedBranch
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)

/-- Transitive role chain with universal restriction across two hops:
`R ∘ R ⊑ R`, root has `∀ R. A ⊓ ∃ R. ∃ R. ¬ A` (unsatisfiable). -/
private def transRoleName : IRI := "urn:sabrina:termination:transR"

private def transRole : ALC.OrientedRole := (transRoleName, false)

private def transAtom : IRI := "urn:sabrina:termination:A"

def transChainProblem : Problem where
  root := .conj (.all transRole (.lit transAtom true))
    (.some transRole (.some transRole (.lit transAtom false)))
  chains := [Sabrina.RoleChains.Chain.named [transRoleName, transRoleName] transRoleName]

/-- Grandparent-merge satisfiability regression:
`⊤ ⊑ ≤ 2 R. ⊤`, root has `∃ R⁻. (≥ 2 R. ⊤)` — satisfiable via grandparent merge
preserving `≥ 2` witnesses without clash. -/
def grandparentMergeProblem : Problem where
  root := .some (ALC.converse collisionRole) (.min 2 collisionRole .top)
  tbox := [⟨.top, .max 2 collisionRole .top⟩]

private theorem transChainFragment : transChainProblem.isSRIQ (fun _ => 0) = true := by decide

private theorem grandparentMergeFragment : grandparentMergeProblem.isSRIQ (fun _ => 0) = true := by
  decide

#guard decideSRIQBool infiniteChainFragment == true

#guard decideSRIQBool collisionFragment == false

#guard decideSRIQBool collisionSourceFragment' == false

#guard decideSRIQBool transChainFragment == false

#guard decideSRIQBool grandparentMergeFragment == true

end SabrinaTests.SRIQDecidable
