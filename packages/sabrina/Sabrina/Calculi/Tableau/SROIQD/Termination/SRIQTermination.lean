import Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Core
import Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Rules
import Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Measures

/-! Search semantics, fair rules, and finite blocking bounds for the object-only SRIQ fragment.

Umbrella module re-exporting:
- `Core`: `BlockedBranch` semantics, `Within`, `initial`, `BlockedTransition`, `reblock`, and `appendChildren`.
- `Rules`: local edges, clash/activity checks, `Inspection`, `sweep`, `mergeSiblings`, and ancestor merges.
- `Measures`: witness persistence and well-founded termination step classification (`sriqStep`).
-/
