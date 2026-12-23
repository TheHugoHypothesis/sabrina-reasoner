import Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQDecidable
import Sabrina.Calculi.Tableau.SROIQD.Termination.TextbookSRIQBridge

namespace Sabrina.OWL2.SROIQD.TextbookSRIQ

open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank checkRegular findRank)
open Termination.BlockedBranch (decideSRIQBool)

/-- Exact boundary of the decision adapter after translating the reference
syntax. Textbook well-formedness is specified separately in `WellFormed`. -/
def TBoxRBox.Admitted (o : TBoxRBox) : Prop :=
  ∃ (defs : Normalize.DatatypeDefs) (p : Problem) (rank : Rank),
    Normalize.normalizeWithDefs o.toOWL = some (defs, p) ∧
    p.root = .top ∧ p.isSRIQ rank = true

/-- Terminating satisfiability decision for an admitted typed TBox/RBox.
`none` means the adapter could not admit the input. -/
def TBoxRBox.decide? (o : TBoxRBox) : Option Bool :=
  (Normalize.normalizeWithDefs o.toOWL).bind fun (_, p) =>
    (findRank p.rules p.chains).bind fun rank =>
      if h : p.root = .top ∧ p.isSRIQ rank = true then
        some (decideSRIQBool h.2)
      else none

end Sabrina.OWL2.SROIQD.TextbookSRIQ
