import Sabrina.Strategy.Pipeline.Runtime
import Proofs.Strategy.Pipeline.EL
import Proofs.Strategy.Pipeline.ELABox
import Proofs.Strategy.Pipeline.CompactEL
import Proofs.Strategy.Pipeline.ELCoreModular
import Proofs.Procedures.Classification.SaturationClassifier
import Proofs.Procedures.Classification.CoupledClassifier
import Proofs.Calculi.Saturation.Horn.Normalize
import Proofs.Calculi.Saturation.Horn.Saturate
import Proofs.Calculi.Saturation.Horn.Canonical.Model
import Proofs.Calculi.Saturation.Horn.Canonical.Checker
import Proofs.Calculi.Saturation.Horn.Canonical.UnravelModel
import Proofs.Calculi.Saturation.Horn.Canonical.Builder
import Proofs.Calculi.Saturation.Horn.Canonical.PartialModel
import Proofs.Calculi.Saturation.Horn.Canonical.DisjointPartial
import Proofs.Calculi.Saturation.Horn.Canonical.DisjointPartialAPI
import Proofs.Frontend.Preprocess.Locality
import Proofs.Strategy.Pipeline.ClosureCheck

/-! Proofs about `Sabrina.Strategy.Pipeline.Runtime`. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.EL
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

private theorem spawnChunks_get {α β : Type} (chunk : Nat) (f : α → β)
    (workers : Nat) (xs : List α) :
    (spawnChunks_Runtime chunk f workers xs).flatMap Task.get = xs.map f := by
  induction workers generalizing xs with
  | zero => simp [spawnChunks_Runtime]
  | succ workers ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [spawnChunks_Runtime, List.splitAt_eq, List.flatMap_cons, Task.spawn, ih]
      rw [← List.map_append, List.take_append_drop]

theorem mapIndependent_eq {α β : Type} (workers : Nat) (f : α → β) (xs : List α) :
    mapIndependent workers f xs = xs.map f := by
  unfold mapIndependent
  split
  · rfl
  · apply spawnChunks_get

theorem mapDynamic_eq {α β : Type} (f : α → β) (xs : List α) : mapDynamic f xs = xs.map f := by
  simp [mapDynamic, Task.spawn]

private theorem classifyTableauFallback_workers_eq (o : Ontology) (namedClasses : List IRI)
    (workers : Nat) (initModel? : Option SROIQDModel) (sat? : Option SatSeedResult) :
    classifyTableauFallback o namedClasses workers initModel? sat? =
      classifyTableauFallback o namedClasses 1 initModel? sat? := by
  simp only [classifyTableauFallback, mapIndependent_eq]

theorem classifyOntologyFastRuntime_nonEL_workers_eq (o : Ontology)
    (decls : List FunctionalSyntax.EntityDecl)
    (h : (profileOntology o).leastFragment ≠ .el)
    (hT : (profileOntology (ELABox.splitSimpleABox o).1).leastFragment ≠ .el) (workers : Nat)
    (auxiliaryClass? : Option IRI := none) (strategy : Strategy := {}) :
    classifyOntologyFastRuntime o decls workers auxiliaryClass? false strategy =
      classifyOntologyFastRuntime o decls 1 auxiliaryClass? false strategy := by
  simp only [classifyOntologyFastRuntime, classifyOntologyFastWithModelRuntime, pipelineFallback,
    Observability.timed_eq, classifyCoupledOrSeedTraced_eq,
    Bool.and_eq_true, beq_iff_eq, h, hT, false_and, and_false, ↓reduceIte,
    classifyCoupledOrSeed_workers_eq,
    HornCB.classifyHornCB_workers_eq,
    classifyTableauFallback_workers_eq]

theorem negativeModels_workers_eq (p : Problem) (w : Nat) (hints : List (IRI × Concept)) :
    negativeModels p w hints = negativeModels p 1 hints := by
  simp only [negativeModels, mapIndependent_eq]

theorem residualRounds_workers_eq (p : Problem) (w : Nat) (inds : List IRI) :
    ∀ (k : Nat) (r : Std.HashMap IRI (List IRI)),
      residualRounds p w inds k r = residualRounds p 1 inds k r := by
  intro k
  induction k with
  | zero => intro r; rfl
  | succ k ih => intro r; simp only [residualRounds, negativeModels_workers_eq p w, ih]

theorem residualsFor_workers_eq {m : SROIQDModel} (p : Problem) (w : Nat)
    (e : Std.HashMap IRI (Std.HashSet IRI)) (midx : ModelIndex m) (wa : Array (List IRI))
    (inds : List IRI) : residualsFor p w e midx wa inds = residualsFor p 1 e midx wa inds := by
  simp only [residualsFor, residualRounds_workers_eq p w]

theorem realizeIndFn_workers_eq (o : Ontology) (idx : LocalityIndex) (egoIdx? : Option ABoxEgoIndex)
    (namedClasses : List IRI) (nset : Std.HashSet IRI) (superMap : Std.HashMap IRI (List IRI))
    (subSet : Std.HashSet (IRI × IRI)) (entailedByInd : Std.HashMap IRI (Std.HashSet IRI))
    (m? : Option SROIQDModel) (p? : Option Problem) (w : Nat) (namedInds : List IRI) :
    realizeIndFn o idx egoIdx? namedClasses nset superMap subSet entailedByInd m? p? w namedInds =
      realizeIndFn o idx egoIdx? namedClasses nset superMap subSet entailedByInd m? p? 1 namedInds := by
  simp only [realizeIndFn, residualsFor_workers_eq _ w]

theorem realizeFromHierarchyRuntime_workers_eq (o : Ontology)
    (decls : List FunctionalSyntax.EntityDecl) (hier : ClassHierarchy) (workers : Nat) :
    realizeFromHierarchyRuntime o decls hier workers = realizeFromHierarchyRuntime o decls hier 1 := by
  simp only [realizeFromHierarchyRuntime, realizeFromHierarchyWithModelRuntime,
    mapIndependent_eq, List.mapM_map, Function.id_comp, ite_self, realizeIndFn_workers_eq _ _ _ _ _ _ _ _ _ _ workers]

end Sabrina.OWL2.Classifiers
