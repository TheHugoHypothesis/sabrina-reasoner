import Sabrina.Kernel.SaturationCompleteness.Spec
import Sabrina.Kernel.SaturationCompleteness.UnravelDomain
import Sabrina.Kernel.SaturationCompleteness.ClosedRel
import Sabrina.Kernel.SaturationCompleteness.Cardinality
import Sabrina.Kernel.SaturationCompleteness.TruthLemma
import Sabrina.Kernel.SaturationCompleteness.ModelTheorem
import Sabrina.Kernel.SaturationCompleteness.CertifyCore
import Sabrina.Kernel.SaturationCompleteness.CertifyLabels
import Sabrina.Kernel.SaturationCompleteness.CertifySatClosed

/-!
# Completeness and certified closure checking for global saturation

Umbrella module re-exporting the kernel-verified saturation completeness proofs:
- `Spec`: semantic role hierarchy, `CoreProblem`, and `SatClosed` specification.
- `UnravelDomain`: canonical nominal representatives and tree unravelling domain.
- `ClosedRel`: `ClosedRel`, universal propagation, and role characteristics.
- `Cardinality`: `AtLeast` / `AtMost` bounds and `mergeCandidates`.
- `TruthLemma`: Truth Lemma (`unravel_holds_label`) and data/individual helpers.
- `ModelTheorem`: positive antecedents, Model Theorem (`unravel_models`), and `aboxSeeds`.
- `CertifyCore`: executable check combinators, `certifyCoreProblem`, hashed membership
  indices, `certEdges`, `certLoopsAndChars`, chain-all helpers, and `rootOkB`.
- `CertifyLabels`: `certLabelsBasic`, `certLabelsChainMax`, `certNominals`, `certData`,
  and `checkChainExistAuto`.
- `CertifySatClosed`: `certTBox`, `certABox`, `certTBoxAnte`, `certifySatClosed`,
  `certifySatClosedStrict`, and combined soundness/completeness headline theorems.
-/
