import Sabrina.Frontend.Preprocess.Normalize
import Sabrina.Semantics.OWL2.RealHierarchy

/-! # The official semantics through datatype definitions

`Ontology.realFree` rejects datatype definitions. Unfolding them first
(`Normalize.unfoldOntology`, which preserves satisfiability and entailment under every datatype
map whose built-ins are those of `datatypeMap`) widens the condition:

* `Ontology.realFreeUnfolded o`: `o` is real-free, or its unfolding is;
* `Ontology.queryRealFree o q`: as above, with the query `q` unfolded by the same definitions.

Under these conditions `datatypeMap` answers are answers under `realDatatypeMap`
(`satisfiable_real_iff'`, `entails_real_iff'`, `HierarchyCorrect.toReal'`). -/

namespace Sabrina.OWL2

open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Normalize

/-- Real-free, possibly after unfolding the datatype definitions. -/
def Ontology.realFreeUnfolded (o : Ontology) : Bool :=
  o.realFree || match unfoldOntology o with
    | some (_, o') => o'.realFree
    | none => false

/-- The condition for an entailment query `q` against `o`. -/
def Ontology.queryRealFree (o q : Ontology) : Bool :=
  (o.realFree && q.realFree) || match unfoldOntology o with
    | some (defs, o') => o'.realFree && match unfoldQuery defs q with
      | some q' => q'.realFree
      | none => false
    | none => false

/-! ## Adding a data-free axiom -/

/-- An axiom that is not a datatype definition and unfolds to itself under any definitions. -/
def Axiom.unfoldFixed (ax : Axiom) : Prop :=
  (∀ defs, unfoldAxiom defs ax = some (some ax)) ∧ ∀ o, collectDefs (ax :: o) = collectDefs o

end Sabrina.OWL2
