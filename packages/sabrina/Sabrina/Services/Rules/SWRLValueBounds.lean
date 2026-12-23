import Sabrina.Semantics.Rules.SWRLBuiltins
import Init.Data.List.Count
import Init.Data.List.OfFn
import Init.Omega

/-!
A finite value bound for natural number slots subject to equality, order, and
successor constraints. This is the arithmetic part of a finite reduction for
recursive SWRL rules using `add(output, input, 1)`.

The slots contain the values in one putative model, including any literals
compared by successor. The anchor fixes all smaller values exactly. This bound
does not by itself establish that changing a model's data values preserves OWL
axioms.
-/

namespace Sabrina.OWL2.SWRL.ValueBounds

open Sabrina.OWL2.Datatypes

def distinct : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

def marks (anchor : Nat) (slots : List Nat) : List Nat :=
  distinct ((slots.flatMap fun x => [x, x + 1]).filter fun x => anchor < x)

/-- Keep the prefix through `anchor` and count the observed values and their
    immediate successors beyond it. The successor marks prevent the compression
    from making two formerly nonadjacent observed values adjacent. -/
def compact (anchor : Nat) (slots : List Nat) (x : Nat) : Nat :=
  min anchor x + (marks anchor slots).countP (fun m => m ≤ x)

end Sabrina.OWL2.SWRL.ValueBounds
