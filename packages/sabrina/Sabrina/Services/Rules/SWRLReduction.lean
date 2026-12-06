import Sabrina.Services.Rules.SWRLReduction.GroundAndRollup
import Sabrina.Services.Rules.SWRLReduction.DLSafeEncode
import Sabrina.Services.Rules.SWRLReduction.DataAndCEGAR

/-! Verified DL-safe SWRL reduction, roll-up, built-in grounding, and lazy CEGAR decision procedures.

Umbrella module re-exporting:
- `GroundAndRollup`: exact ground encoding, exhaustive grounding, unary encoding, and tree roll-up.
- `DLSafeEncode`: unified data-variable-free DL-safe encoding and nominal/guard encodings.
- `DataAndCEGAR`: local data-variable roll-up, `swrlb:*` grounding, verified decision, and lazy CEGAR.
-/
