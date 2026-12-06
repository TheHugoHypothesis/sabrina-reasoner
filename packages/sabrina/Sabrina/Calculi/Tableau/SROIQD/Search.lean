import Sabrina.Calculi.Tableau.SROIQD.Search.Transitions
import Sabrina.Calculi.Tableau.SROIQD.Search.MergeAndNext
import Sabrina.Calculi.Tableau.SROIQD.Search.Propose

/-! Unified SROIQ(D) tableau transitions, mixed object+data HasKey merging,
quotient-model extraction, and proof-carrying search / certificate verification.

Umbrella module re-exporting:
- `Transitions`: `Transition` structure, data-range combination, and trigger rules.
- `MergeAndNext`: `isTriggered_sound`, `mergeChoices`, `next`, and quotient-model proposals.
- `Propose`: `Limits`, `Evidence`, `checkClosed_sound`, fast search, `checkEvidence_sound`,
  and `checkInclusion_sound`.
-/
