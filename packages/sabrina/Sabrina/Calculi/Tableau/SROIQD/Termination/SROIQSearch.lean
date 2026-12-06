import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQSearch.State
import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQSearch.Rules
import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQSearch.Decide

/-! Fair SROIQ(D) forest search, refutations, and fuel-free verified decision procedures.

Umbrella module re-exporting:
- `State`: `SROIQState`, strict steps, inspection monad, clash detection, nominal and `HasKey` rules.
- `Rules`: local enrichment rules, `inspectNN`, `inspectUpperBounds`, and `inspectWitnesses`.
- `Decide`: `sroiqStep`, batched deterministic labels, `decideSROIQDAccessible`, `decideSROIQAccessible`,
  and cached search (`decideCachedWith`).
-/
