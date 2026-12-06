import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataCore.Numeric
import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataCore.Strings
import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataCore.Fragment
import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataCore.Coverage

/-! Core exact wider-datatype algebra, witness generators, and coverage proofs.

Umbrella module re-exporting:
- `Numeric`: `Rat` order helpers, dense rational/decimal witnesses, and `NumericKind`.
- `Strings`: `NatBounds`, length-bounded string/binary witnesses, and string subtype hierarchy.
- `Fragment`: unified wider exact `DataRange` fragment, candidate generation, and length-facet helpers.
- `Coverage`: standalone per-sort atom evaluators and base coverage theorems.
-/
