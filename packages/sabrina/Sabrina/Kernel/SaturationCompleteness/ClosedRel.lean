import Sabrina.Kernel.SaturationCompleteness.UnravelDomain

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

/-! ### 4. `ClosedRel`, universal propagation, and role characteristics -/

/-- Raw-edge path labeled by a list of interned role IDs. -/
def rawIdPath (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) :
    List Nat → UnravelObj c st crit v₀ hcl → UnravelObj c st crit v₀ hcl → Prop
  | [], x, y => x = y
  | a :: rest, x, y =>
      ∃ z, a < c.table.roles.size ∧ rawRel c st crit v₀ hcl (c.role a) x z ∧
        rawIdPath c st crit v₀ hcl rest z y

end Sabrina.OWL2.SatGraph.Verification
