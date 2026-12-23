import Sabrina.Semantics.Rules.SWRL
import Sabrina.Semantics.OWL2.QueryEntailment

/-! Entailment under DL-safe SWRL rules reduces to consistency: a query axiom
    is entailed exactly when adding its negation leaves no model of the
    ontology and the rules. The named-individual set is a parameter, so the
    query's individuals must already be among the names. -/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.ExactQuery

/-- A witness of `∃ x, x ∈ e` attached to one named individual through an object property:
    `ClassAssertion(ObjectSomeValuesFrom(r e) a)`. Unlike `existsWitnessAxiom e`, it does not use
    `owl:topObjectProperty`, which the fast consistency checks handle far better. -/
def witnessAssertion (r a : IRI) (e : ClassExpr) : Axiom :=
  .classAssertion (.objectSome (.named r) e) (.named a)

end Sabrina.OWL2.SWRL
