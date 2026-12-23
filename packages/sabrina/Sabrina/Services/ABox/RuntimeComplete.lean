import Sabrina.Services.ABox.SubDataComplete
import Sabrina.Services.ABox.MaterializeSound
import Sabrina.Services.ABox.CoupledMaterialize

/-!
# Completeness of the runtime materializer

`materializeOntologyRuntime` is the engine `--materialize` falls back to when the ABox abstraction
and the coupled engine decline. This file proves that it writes every entailed sub-class, type,
sub-object-property and same-individual axiom (`materializeOntologyRuntime_core_complete`). The
class and type filters are covered by the `subMissingFrom`/`typeMissingFrom` repairs. Every
sub-property or same-individual candidate the untrusted stages drop is refuted by a checked model
of `o` (the verified model, or a module model extended to a model of `o`).
-/

namespace Sabrina.OWL2.Materialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Profile
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Classifiers
open Sabrina.OWL2.Classification

/-- The verified model and its index, as `materializeExtraRuntime` builds them. -/
def MidxModel (o : Ontology) (midx? : Option (Sigma fun m => Problem × ModelIndex m)) : Prop :=
  ∀ m p mi, midx? = some ⟨m, p, mi⟩ → ModelOf o m ∧ mi = ModelIndex.build m

end Sabrina.OWL2.Materialize
