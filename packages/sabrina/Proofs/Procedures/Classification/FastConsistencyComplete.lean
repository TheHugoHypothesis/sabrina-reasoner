import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Procedures.Validation.StrictOWL2DL
import Proofs.Calculi.Tableau.SROIQD.Termination.ModuleAcyclic

/-! Completeness (`isSome = true`) of `fastConsistencyCheck` whenever `decideRealOntology?`
    answers, and on ⊥-locality modules (with or without named subsumption witnesses) of any
    strict OWL 2 DL ontology. -/

namespace Sabrina.OWL2.Classification

open Sabrina.OWL2
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.StrictOWL2DL
open Sabrina.OWL2.RoleHierarchy.Unified
open Sabrina.OWL2.SROIQD.Termination.WiderData (decideRealOntology?)
open Sabrina.OWL2.SROIQD.Termination.ExactQuery (existsWitnessAxiom)

theorem fastConsistencyCheckPlain_isSome_of_decideReal {o : Ontology}
    (h : (decideRealOntology? o).isSome = true) :
    (fastConsistencyCheck.fastConsistencyCheckPlain o).isSome = true := by
  unfold fastConsistencyCheck.fastConsistencyCheckPlain
  dsimp only
  split
  · split
    · split
      · rfl
      · rfl
      · exact h
    · exact h
  · split
    · split
      · rfl
      · simpa only [Observability.timed_eq] using h
    · exact h

/-- `fastConsistencyCheck` answers (`isSome = true`) on every ontology where
    `decideRealOntology?` answers: every fast-path branch that gives up falls through to
    `decideRealOntology?`. -/
theorem fastConsistencyCheck_isSome_of_decideReal {o : Ontology}
    (h : (decideRealOntology? o).isSome = true) :
    (fastConsistencyCheck o).isSome = true := by
  unfold fastConsistencyCheck
  split
  · split
    · dsimp only
      split
      · rfl
      · exact h
    · exact fastConsistencyCheckPlain_isSome_of_decideReal h
  · exact fastConsistencyCheckPlain_isSome_of_decideReal h

/-- An ontology is admitted by SABRINA's exact SROIQD decision procedure when
    `normalizeWithDefs` succeeds with root `owl:Thing` and an `AcyclicOWL2DLInput` problem. -/
def Admitted (o : Ontology) : Prop :=
  ∃ defs p, Normalize.normalizeWithDefs o = some (defs, p) ∧
    p.root = .top ∧ AcyclicOWL2DLInput p

theorem Admitted.of_strict {o : Ontology} (h : StrictOWL2DLOntology o) : Admitted o := by
  obtain ⟨defs, p, hnorm, hroot, _, _, _, _, _, hacyc⟩ := h
  exact ⟨defs, p, hnorm, hroot, hacyc⟩

theorem fastConsistencyCheck_isSome_of_admitted {o : Ontology} (h : Admitted o) :
    (fastConsistencyCheck o).isSome = true := by
  obtain ⟨_, _, hnorm, hroot, hacyc⟩ := h
  exact fastConsistencyCheck_isSome_of_decideReal
    (decideRealOntology_isSome_of_acyclic hnorm hroot hacyc)

theorem fastConsistencyCheck_isSome_of_admitted_botModule {o : Ontology}
    (h : Admitted o) (idx : LocalityIndex) (seed : Sig) :
    (fastConsistencyCheck (extractBotModuleWithIndex idx o seed).1).isSome = true := by
  obtain ⟨_, _, hnorm, _, hacyc⟩ := h
  exact fastConsistencyCheck_isSome_of_decideReal
    (decideRealOntology_isSome_of_extractBotModuleWithIndex hnorm hacyc idx seed)

theorem fastConsistencyCheck_isSome_of_admitted_botModule_witness {o : Ontology}
    (h : Admitted o) (idx : LocalityIndex) (seed : Sig) (a b : IRI) :
    (fastConsistencyCheck
      (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) ::
        (extractBotModuleWithIndex idx o seed).1)).isSome = true := by
  obtain ⟨_, _, hnorm, _, hacyc⟩ := h
  exact fastConsistencyCheck_isSome_of_decideReal
    (decideRealOntology_isSome_of_extractBotModuleWithIndex_witness hnorm hacyc idx seed a b)

theorem fastConsistencyCheck_isSome_of_strict {o : Ontology} (h : StrictOWL2DLOntology o) :
    (fastConsistencyCheck o).isSome = true :=
  fastConsistencyCheck_isSome_of_admitted (Admitted.of_strict h)

theorem fastConsistencyCheck_isSome_of_strict_botModule {o : Ontology}
    (h : StrictOWL2DLOntology o) (idx : LocalityIndex) (seed : Sig) :
    (fastConsistencyCheck (extractBotModuleWithIndex idx o seed).1).isSome = true :=
  fastConsistencyCheck_isSome_of_admitted_botModule (Admitted.of_strict h) idx seed

theorem fastConsistencyCheck_isSome_of_strict_botModule_witness {o : Ontology}
    (h : StrictOWL2DLOntology o) (idx : LocalityIndex) (seed : Sig) (a b : IRI) :
    (fastConsistencyCheck
      (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) ::
        (extractBotModuleWithIndex idx o seed).1)).isSome = true :=
  fastConsistencyCheck_isSome_of_admitted_botModule_witness (Admitted.of_strict h) idx seed a b

end Sabrina.OWL2.Classification
