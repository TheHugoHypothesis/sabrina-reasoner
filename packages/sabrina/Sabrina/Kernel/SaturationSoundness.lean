import Sabrina.Kernel.SaturationSoundness.Helpers
import Sabrina.Kernel.SaturationSoundness.Precompute
import Sabrina.Kernel.SaturationSoundness.PathConsequences
import Sabrina.Kernel.SaturationSoundness.StateOps
import Sabrina.Kernel.SaturationSoundness.EdgeReplace
import Sabrina.Kernel.SaturationSoundness.StepRules
import Sabrina.Kernel.SaturationSoundness.Loop

/-!
# Soundness of global saturation

Umbrella module re-exporting the kernel-verified saturation soundness proofs:
- `Helpers`: `ForIn` / `foldl` invariant combinators and `Array` / `HashMap` lemmas.
- `Precompute`: soundness of `DisjunctionIndex`, `witnessedRestrictions`, `booleanAntecedents`,
  and `dataImplies`.
- `PathConsequences`: soundness of the role-chain path automaton (`PathConsequences.build`).
- `StateOps`: `StateSoundWith` invariant and preservation under `ensureWitness`, `scopeFor`,
  `mergeFunctional`, and `refineEdges`.
- `EdgeReplace`: preservation under `replaceEdges` and `closeClashes`.
- `StepRules`: soundness of `satStepExist`, `satStepSelf`, and `satStepTriggers`.
- `Loop`: soundness of `satStepNode`, `satStepPop`, `satStepIdle`, `satLoop`, `postClashPass`,
  and the headline theorems (`saturateWithPaths_sound`, `saturate_labels_sound`,
  `saturate_clashed_unsat`, `run_subsumers_sound`, `runWithABox_inconsistent_unsat`).
-/
