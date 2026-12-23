import Sabrina.Procedures.Classification.Hierarchy
import Proofs.Calculi.Tableau.SROIQD.Termination.ExtendedQueryDecision
import Proofs.Semantics.OWL2.StrictTyping
import Proofs.Semantics.OWL2.ClassHierarchy
import Proofs.Semantics.OWL2.Profile
import Proofs.Calculi.Saturation.EL

/-! Proofs about `Sabrina.Procedures.Classification.Hierarchy`. -/

namespace Sabrina.OWL2.Classification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.StrictTyping
open Sabrina.OWL2.Profile
open Sabrina.OWL2.EL
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

theorem classifyOntologyReal_sound_complete {o : Ontology} {namedClasses : List IRI}
    {h : ClassHierarchy} (hcls : classifyOntologyReal o namedClasses = some h) :
    (h.consistent = false → ¬ Satisfiable realDatatypeMap o) ∧
    (h.consistent = true →
      Satisfiable realDatatypeMap o ∧
      (∀ c, c ∈ h.unsatisfiable ↔ c ∈ namedClasses ∧ Entails realDatatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails realDatatypeMap o [.subClassOf (.named a) (.named b)])) :=
  classifyOntologyWith_sound_complete decideRealOntology_iff hcls

theorem realizeOntologyReal_sound_complete {o : Ontology} {namedClasses namedInds : List IRI}
    {r : RealizationResult} (hreal : realizeOntologyReal o namedClasses namedInds = some r) :
    (r.consistent = false → ¬ Satisfiable realDatatypeMap o) ∧
    (r.consistent = true →
      Satisfiable realDatatypeMap o ∧
      ∀ e ∈ r.entries,
        e.individual ∈ namedInds ∧
        (∀ c, c ∈ e.allTypes ↔ c ∈ namedClasses ∧ Entails realDatatypeMap o [.classAssertion (.named c) (.named e.individual)]) ∧
        (∀ c ∈ e.directTypes, c ∈ e.allTypes)) :=
  realizeOntologyWith_sound_complete decideRealOntology_iff hreal

#print axioms classifyOntologyWith_sound_complete

#print axioms classifyOntologyReal_sound_complete

#print axioms realizeOntologyWith_sound_complete

#print axioms realizeOntologyReal_sound_complete

end Sabrina.OWL2.Classification
