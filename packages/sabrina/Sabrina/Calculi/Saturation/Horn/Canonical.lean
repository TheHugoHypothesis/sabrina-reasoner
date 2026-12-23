import Sabrina.Calculi.Saturation.Horn.Canonical.Model
import Sabrina.Calculi.Saturation.Horn.Canonical.Checker
import Sabrina.Calculi.Saturation.Horn.Canonical.UnravelModel
import Sabrina.Calculi.Saturation.Horn.Canonical.Builder

/-! # Verified Horn-SHIQ canonical model and zero-tableau classification

Umbrella module re-exporting:
- `Model`: `CBCanonicalModel`, interpretation bridge, and exact `ClassExpr` evaluator soundness.
- `Checker`: parallel axiom checker (`checkCBCanonicalModel`) and soundness proof.
- `Builder`: `buildCBCanonicalModel` and `classifyHornCB`.
-/
