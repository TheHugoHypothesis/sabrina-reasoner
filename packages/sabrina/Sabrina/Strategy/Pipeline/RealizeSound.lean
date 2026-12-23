import Sabrina.Strategy.Pipeline.FallbackSound
import Sabrina.Strategy.Pipeline.Reference
import Sabrina.Procedures.Classification.CoupledClassifier
import Sabrina.Procedures.Classification.ExactClassifier
import Sabrina.Procedures.Classification.SaturationClassifier
import Sabrina.Semantics.OWL2.RealHierarchy
import Sabrina.Frontend.Preprocess.RealUnfold
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Procedures.Classification.Taxonomy

/-! # Realization from a hierarchy is sound and complete

`realizeFromHierarchyWithModelRuntime` lists, for each named individual, its types among the
output classes. Types come from four places, each proved here:

* types known without a tableau call (`realizeEntailedTypes`): told types with their known
  superclasses, or the positive ABox closure, kept only where its derivation log checks
  (`checkClosureLog_sound`);
* candidates read off a verified model, pruned by checked countermodels: a class false at the
  individual's world in a model is not a type;
* the ⊥-module of the instance query, or a module of the individual's ABox neighborhood, decided by
  `fastConsistencyCheck`;
* superclasses of a found type, from the hierarchy. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Profile

/-! ## 1. Instance entailment -/

/-- `o ⊨ c(a)` for a named class and individual, under `datatypeMap`. -/
def Inst (o : Ontology) (c a : IRI) : Prop :=
  Entails datatypeMap o [.classAssertion (.named c) (.named a)]

/-- Every listed type is entailed. -/
def TypesSound (o : Ontology) (T : Std.HashMap IRI (Std.HashSet IRI)) : Prop :=
  ∀ a c, c ∈ T.getD a {} → Inst o c a

/-- What the hierarchy gives the realizer: its subsumptions are entailed. -/
def SupersSound (o : Ontology) (superMap : Std.HashMap IRI (List IRI)) : Prop :=
  ∀ a b, b ∈ superMap.getD a [] → Ent o a b

/-! ## 3. The ego neighborhood is part of the ontology -/

/-- The index keeps only axioms of `o`. -/
def EgoSound (o : Ontology) (eidx : ABoxEgoIndex) : Prop :=
  (∀ ax ∈ eidx.tboxAxioms, ax ∈ o) ∧ (∀ pr ∈ eidx.aboxAxioms, pr.1 ∈ o)

/-- Residual candidates miss no entailed output type outside the known ones. -/
def ResOK (o : Ontology) (inds : List IRI) (nset : Std.HashSet IRI)
    (ent : Std.HashMap IRI (Std.HashSet IRI)) (r : Std.HashMap IRI (List IRI)) : Prop :=
  (∀ a c, c ∈ r.getD a [] → c ∈ nset) ∧
  (∀ a ∈ inds, ∀ c, c ∈ nset → c ≠ thing → (ent.getD a {}).contains c = false → Inst o c a →
    c ∈ r.getD a [])

/-- The realizer's state for one individual: types and known entailments are correct, and every
    settled class that is a type has been listed. -/
def StInv (o : Ontology) (nset : Std.HashSet IRI) (ind : IRI)
    (st : Std.HashSet IRI × Array IRI × Std.HashSet IRI) : Prop :=
  (∀ x ∈ st.2.1, x ∈ nset ∧ Inst o x ind) ∧ (∀ x ∈ st.2.2, x ∈ nset ∧ Inst o x ind) ∧
  (∀ x ∈ st.1, Inst o x ind → x ∈ st.2.1)

def StGrow (st st' : Std.HashSet IRI × Array IRI × Std.HashSet IRI) : Prop :=
  (∀ x ∈ st.1, x ∈ st'.1) ∧ (∀ x ∈ st.2.1, x ∈ st'.2.1)

/-- The ego neighborhoods are taken from `o`. -/
def EgoOK (o : Ontology) : Option ABoxEgoIndex → Prop
  | some eidx => EgoSound o eidx
  | none => True

end Sabrina.OWL2.Classifiers
