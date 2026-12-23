import Sabrina.Semantics.OWL2.ClassHierarchy
import Sabrina.Semantics.OWL2.RealTransfer
import Sabrina.Semantics.OWL2.RealTransferFull

/-! # Classification results under the official semantics

A classifier proved correct under `datatypeMap` is correct under `realDatatypeMap` on every
real-free ontology (`Ontology.realFree`), because named-class queries are real-free. -/

namespace Sabrina.OWL2.Classification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-- What the classifiers prove: the consistency verdict, the unsatisfiable named classes and
    the subsumptions among named classes are exact under `dm`. -/
def HierarchyCorrect (dm : DatatypeMap) (o : Ontology) (namedClasses : List IRI)
    (h : ClassHierarchy) : Prop :=
  (h.consistent = false → ¬ Satisfiable dm o) ∧
  (h.consistent = true →
    Satisfiable dm o ∧
    (∀ c, c ∈ h.unsatisfiable ↔
      c ∈ namedClasses ∧ Entails dm o [.subClassOf (.named c) (.named nothing)]) ∧
    (∀ a b, (a, b) ∈ h.subsumptions ↔
      a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails dm o [.subClassOf (.named a) (.named b)]))

/-- The two datatype maps agree on what the classification and realization pipeline asks:
    consistency, named subsumptions and named class assertions. Holds on real-free ontologies
    (`RealAgree.of_realFree`), after unfolding datatype definitions (`RealAgree.of_unfolded`), and
    when the wider data encoding succeeds (`RealAgree.of_wider`). -/
structure RealAgree (o : Ontology) : Prop where
  sat : Satisfiable datatypeMap o ↔ Satisfiable realDatatypeMap o
  sub : ∀ a b : IRI, Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
    Entails realDatatypeMap o [.subClassOf (.named a) (.named b)]
  inst : ∀ c a : IRI, Entails datatypeMap o [.classAssertion (.named c) (.named a)] ↔
    Entails realDatatypeMap o [.classAssertion (.named c) (.named a)]

end Sabrina.OWL2.Classification
