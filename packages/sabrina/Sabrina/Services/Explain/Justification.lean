import Sabrina.Frontend.Preprocess.Locality
import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Services.ABox.Materialize
import Sabrina.Services.Explain.MinimalSets
import Sabrina.Services.Explain.FreeDatatypes

/-!
# Minimal justifications of entailments and inconsistencies

A justification of `o ⊨ q` is a minimal part of `o` that entails `q`; one of an inconsistency is a
minimal inconsistent part. The explainers extract the ⊥-locality module of the query, which keeps
every justification (`ValidBotModule.filter`), and list minimal subsets of it
(`explainMinimal`, `Services/Explain/MinimalSets.lean`).

`explainInconsistencyWith_correct` and `explainEntailmentWith_correct` prove, for any exact
consistency check: the verdict is exact, every listed set is a justification, none is listed twice,
an answer with `complete = true` lists **every** justification, and without a limit every answer is
complete. `RuntimeSound.lean` instantiates them for the runtime check, and `RuleExplain.lean`
extends them to ontologies with SWRL rules.
-/

namespace Sabrina.OWL2.Justification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Materialize

/-! ### 1. Justifications -/

/-- `J` is a minimal justification for the inconsistency of `o`:
    `J ⊆ o`, `J` is unsatisfiable, and removing any axiom from `J` yields a
    satisfiable ontology. -/
def IsMinimalUnsatJustification (dm : DatatypeMap) (o J : Ontology) : Prop :=
  (∀ a ∈ J, a ∈ o) ∧
  ¬ Satisfiable dm J ∧
  (∀ a ∈ J, Satisfiable dm (J.filter (· != a)))

/-- `J` is a minimal justification for `o ⊨ qAx`:
    `J ⊆ o`, `J ⊨ qAx`, and removing any axiom from `J` breaks entailment. -/
def IsMinimalJustification (dm : DatatypeMap) (o : Ontology) (qAx : Axiom) (J : Ontology) : Prop :=
  (∀ a ∈ J, a ∈ o) ∧
  Entails dm J [qAx] ∧
  (∀ a ∈ J, ¬ Entails dm (J.filter (· != a)) [qAx])

/-! ### 2. The explainers -/

def unsatPred (solve : Ontology → Option Bool) (o : Ontology) : Option Bool :=
  (solve o).map (!·)

/-- Decide whether `o` is inconsistent and list its justifications: at most `limit`, or all of them
    without a limit. -/
def explainInconsistencyWith (solve : Ontology → Option Bool) (o : Ontology)
    (limit : Option Nat := some 5) (numWorkers : Nat := 8) : Option (Explained Axiom) :=
  explainMinimal (unsatPred solve) (extractBotModuleFast o Sig.empty).1 limit numWorkers

/-- Decide whether `o ⊨ qAx` and list the justifications: at most `limit`, or all of them without a
    limit. -/
def explainEntailmentWith (solve : Ontology → Option Bool) (o : Ontology) (qAx : Axiom)
    (limit : Option Nat := some 5) (numWorkers : Nat := 8) : Option (Explained Axiom) :=
  explainMinimal (fun sub => decidesAxiomEntails solve sub qAx)
    (extractBotModuleFast o (axiomSig qAx)).1 limit numWorkers

/-- The runtime consistency check of the explainers. A part of the input can use a datatype without
    its definition, which `freeSolve` decides. -/
def explainCheck (o : Ontology) : Option Bool := freeSolve Classification.fastConsistencyCheck [] o

/-- The runtime inconsistency explainer. -/
def explainInconsistencyRuntime (o : Ontology) (limit : Option Nat := some 5)
    (numWorkers : Nat := 8) : Option (Explained Axiom) :=
  explainInconsistencyWith explainCheck o limit numWorkers

/-- The runtime entailment explainer. -/
def explainEntailmentRuntime (o : Ontology) (qAx : Axiom) (limit : Option Nat := some 5)
    (numWorkers : Nat := 8) : Option (Explained Axiom) :=
  explainEntailmentWith explainCheck o qAx limit numWorkers

end Sabrina.OWL2.Justification
