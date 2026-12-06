import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Partition
import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Reverse
import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Forward

/-! Verified equisatisfiable reduction from wider OWL 2 datatypes to integer-interval SROIQ(D).

Umbrella module re-exporting:
- `Partition`: base-10 literals, problem data collection, pruned Venn partitions, and encoding.
- `Reverse`: encoding invariants and reverse soundness (`p'.Sat → p.Sat`).
- `Forward`: finite witness extraction (`p.Sat → p'.Sat`) and composed verified decision adapter.
-/
