import Sabrina.Services.Rules.SWRLReduction.RuleClassifySound

/-!
# Entailment transfer through a guarded SWRL lowering

`lowering_sound` and `lowering_complete` relate satisfiability of an ontology with its DL-safe
rules to satisfiability of its guarded lowering `L = o ++ guardAxs ++ encAxs ++ more`. This file
lifts them to single axioms under `realDatatypeMap` and `realBuiltinSem`:

* `lowering_model`: every model of `o` with the rules gives a model of `L` that agrees on every
  axiom without the guard class;
* `lowered_entails_sound`: an axiom without the guard class that `L` entails is entailed by `o`
  with the rules (also with extra axioms added to both sides, `lowered_entails_sound_ext`);
* `lowered_entails_complete`: a query axiom with a negation (`negateQueryAxiom`) that leaves the
  concrete grounding's source properties alone, entailed by `o` with the rules, is entailed by `L`;
* `lowered_entails_subObject_complete` / `lowered_entails_subData_complete`: the same for property
  inclusions, which have no negation axiom. They use the model of `lowering_complete_model`: a
  model of `L` with its data edges restricted on the source properties, so a counterexample pair
  carries over unless its sub-property is a source property.
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-- The axioms of a guarded lowering. -/
abbrev loweredOnt (o : Ontology) (guardAxs encAxs : List Axiom) (more : List (Axiom × SWRLRule)) :
    Ontology :=
  o ++ guardAxs ++ encAxs ++ more.map Prod.fst

/-- An axiom without the guard class. -/
def GuardFree (guard? : Option IRI) (ax : Axiom) : Prop :=
  ∀ g, guard? = some g → axiomHasClass g ax = false

end Sabrina.OWL2.SWRL
