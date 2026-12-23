import Sabrina.Calculi.Saturation.State
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# Shared Kernel helpers for saturation checking and completeness

Pure `ForIn`/`foldl`/`Array`/`HashMap`/`HashSet` invariant combinators, cardinality
helpers, and data-implication soundness lemmas. Depends only on `Calculi/Saturation/State.lean`
(never on the saturation engine `Graph.lean`).
-/

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph

/-! ### 1. Reusable `ForIn` / `foldl` invariant combinators -/

abbrev stepInv {β : Type} (P : β → Prop) (s : ForInStep β) : Prop :=
  ForInStep.casesOn (motive := fun _ => Prop) s P P

variable {p : Problem}

end Sabrina.OWL2.SatGraph.Verification
