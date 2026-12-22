import Sabrina.Calculi.Saturation.Horn.Canonical.Model
import Sabrina.Calculi.Saturation.Horn.Canonical.Checker
import Sabrina.Calculi.Saturation.Horn.Canonical.UnravelModel
import Sabrina.Calculi.Saturation.Horn.Canonical.Builder
import Sabrina.Calculi.Saturation.Horn.Canonical.PartialModel
import Sabrina.Calculi.Saturation.Horn.Canonical.DisjointPartial
import Sabrina.Calculi.Saturation.Horn.Canonical.DisjointPartialAPI

/-! # Verified Horn-SHIQ canonical model and zero-tableau classification

Umbrella module re-exporting:
- `Model`: `CBCanonicalModel`, interpretation bridge, and exact `ClassExpr` evaluator soundness.
- `Checker`: parallel axiom checker (`checkCBCanonicalModel`) and soundness proof.
- `Builder`: `buildCBCanonicalModel` and `classifyHornCB`.
- `PartialModel`: nearly-Horn partial-model ⊥-locality refutation (`checkCBPartialModel`).
- `DisjointPartial`: disjoint-union TBox+ABox partial-model verification lemmas.
- `DisjointPartialAPI`: headline soundness/countermodel/worker-invariance theorems and signature builder.
-/
