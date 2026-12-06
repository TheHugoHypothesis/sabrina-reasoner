import Sabrina.Kernel.LocalModelCheck.Graph
import Sabrina.Kernel.LocalModelCheck.CertCtx
import Sabrina.Kernel.LocalModelCheck.Checker
import Sabrina.Kernel.LocalModelCheck.SoundnessHelpers
import Sabrina.Kernel.LocalModelCheck.Soundness

/-!
# Certified local completion-graph models (grafted onto global saturation)

Umbrella module re-exporting the kernel-verified local model checker:
- `Graph`: `LocalGraph`, virtual grafted state, and graft indexing lemmas.
- `CertCtx`: precomputed one-time saturation context (`LocalCertCtx`) and its certification.
- `Checker`: O(|g|) executable local model checker (`checkLocalModel`).
- `SoundnessHelpers`: canonicalization, merge-candidate, and reachability helper lemmas.
- `Soundness`: `checkLocalModel_satClosed`, `localRootOk_sound`, and headline soundness /
  bulk countermodel theorems (`checkLocalModel_sound`, `checkLocalModel_sat_and_nonEntails`).
-/
