import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQOps.Initial
import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQOps.LocalOps
import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQOps.Expansion
import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQOps.Merge

/-! Verified forest operations for the full `SROIQ` decision procedure.

Umbrella module re-exporting:
- `Initial`: `ForestGeom`, alphabet/membership helpers, and initial forest construction.
- `LocalOps`: depth invariance, `addLabel`, `addGuard`, and `addEdge`.
- `Expansion`: `appendChildren` and `appendNNRoots`.
- `Merge`: subtree pruning, `mergeForest`, and maximal finite witness extraction for the NN-rule.
-/
