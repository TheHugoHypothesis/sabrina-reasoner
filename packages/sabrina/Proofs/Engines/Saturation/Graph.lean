import Sabrina.Engines.Saturation.Graph
import Proofs.Frontend.Preprocess.Interned
import Proofs.Calculi.Tableau.SROIQD.Termination.DataCSP
import Proofs.Calculi.Saturation.RoleAuto
import Proofs.Kernel.SatCheck

/-! Proofs about `Sabrina.Engines.Saturation.Graph`. -/

namespace Sabrina.OWL2.SatGraph

open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph.SatCheck

variable {p : Problem}

/-- The witness predicate is unchanged when it includes the applicable universal fillers.
    This applies to each witness separately, including distinct witnesses of a minimum. -/
theorem scopedWitness_iff {dm : Sabrina.OWL2.DatatypeMap}
    {i : Sabrina.OWL2.Interpretation dm} {x y : i.Object} {r : Sabrina.ALC.OrientedRole}
    {f : Concept} {scope : List Concept}
    (required : ∀ g ∈ scope, ∃ s : Sabrina.ALC.OrientedRole,
      (holdsOriented i r x y → holdsOriented i s x y) ∧
      holds i x (.all s g)) :
    (holdsOriented i r x y ∧ holds i y f) ↔
    (holdsOriented i r x y ∧ holds i y f ∧ ∀ g ∈ scope, holds i y g) := by
  constructor
  · rintro ⟨edge, filler⟩
    refine ⟨edge, filler, ?_⟩
    intro g hg
    obtain ⟨s, includes, universal⟩ := required g hg
    exact universal y (includes edge)
  · exact fun h => ⟨h.1, h.2.1⟩

/-- Two qualifying successors of an at-most-one restriction coincide. -/
theorem functionalWitness_eq {dm : Sabrina.OWL2.DatatypeMap}
    {i : Sabrina.OWL2.Interpretation dm} {x a b : i.Object} {r : Sabrina.ALC.OrientedRole}
    {d : Concept} (bound : holds i x (.max 1 r d))
    (ha : holdsOriented i r x a ∧ holds i a d)
    (hb : holdsOriented i r x b ∧ holds i b d) : a = b := by
  exact (Sabrina.OWL2.atMostOne_iff _).mp bound a b ha hb

end Sabrina.OWL2.SatGraph
