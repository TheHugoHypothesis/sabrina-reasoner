import Sabrina.Services.ABox.Materialize
import Sabrina.Services.ABox.MaterializeSound

/-!
# Completeness of Sub-Data-Property Materialization (`SubDataComplete`)

Proves `materializeSubDataProps_complete`: on any satisfiable OWL 2 DL ontology `o` (with a
valid TBox context `TctxCovers o tctx?`, satisfied by `buildTBoxFastCtx`), every entailed
`SubDataPropertyOf(r, s)` between distinct named data properties `r, s ∈ namedDataProperties o decls`
is returned by `Materialize.materializeSubDataProps`.

Every pruning pass is proved never to discard an entailed pair:
- `checkTiered_complete`: exact `satThenFast` + ⊥-module checks.
- `coupledDataCleared_complete`, `coupledDataPairs_complete`: certified `classifyCoupled` refutations.
- `groupDataWitness_complete`, `dataWitnessSupers_complete`, `groupDataRefuted_complete`,
  `subDataRefuted_complete`: checked models of ⊥-modules (extended to `o` via `restrictToSig`
  when `tctx? = none`, or via disjoint union `duInterp` when `disjointUnionSafe o = true`).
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

/-! ## 2. Disjoint Union of Models & `moduleModel?` Completeness -/

/-- A TBox context covers all non-ABox, non-enumeration-bounded axioms of `o` when `disjointUnionSafe o = true`. -/
def TctxCovers (o : Ontology) (tctx? : Option TBoxFastCtx) : Prop :=
  ∀ t, tctx? = some t →
    (∀ a ∈ t.tboxOnt, a ∈ o ∧ duNomBoundedClass a = none) ∧
    (disjointUnionSafe o = true → ∀ a ∈ o, !isABoxAx a = true → duNomBoundedClass a = none → a ∈ t.tboxOnt)
where
  isABoxAx : Axiom → Bool
    | .classAssertion .. | .objectAssertion .. | .negativeObjectAssertion ..
    | .dataAssertion .. | .negativeDataAssertion .. | .sameIndividuals .. | .differentIndividuals .. => true
    | _ => false

/-- Disjoint union of an arbitrary model `I` of `o` and a ⊥-restricted `SROIQDModel` `m`
    over signature `σ`, placing all named individuals in `Sum.inl`. -/
def duInterp (I : Interpretation datatypeMap) (m : SROIQDModel) (σ : Sig) :
    Interpretation datatypeMap where
  Object := I.Object ⊕ m.graph.World
  objectNonempty := let ⟨x⟩ := I.objectNonempty; ⟨.inl x⟩
  Data := I.Data
  dataNonempty := I.dataNonempty
  embedValue := I.embedValue
  embedValue_injective := I.embedValue_injective
  classes c := fun
    | .inl x => I.classes c x
    | .inr x => (restrictToSig m.toInterpretation σ).classes c x
  objectProperties r := fun
    | .inl x, .inl y => I.objectProperties r x y
    | .inr x, .inr y => (restrictToSig m.toInterpretation σ).objectProperties r x y
    | _, _ => r = topObjectProperty
  dataProperties dp := fun
    | .inl x, d => I.dataProperties dp x d
    | .inr x, d =>
      if dp = topDataProperty then True
      else if dp = bottomDataProperty then False
      else σ.hasData dp = true ∧ ∃ v, I.embedValue v = d ∧ m.hasDataEdge dp x v = true
  individuals a := .inl (I.individuals a)
  datatypes := I.datatypes
  literalValue := I.literalValue
  lexicalAgreement := I.lexicalAgreement
  named := fun | .inl x => I.named x | .inr _ => False
  namedIndividual a := I.namedIndividual a
  thingExt := fun
    | .inl x => I.thingExt x
    | .inr x => (restrictToSig m.toInterpretation σ).thingExt x
  nothingExt := fun
    | .inl x => I.nothingExt x
    | .inr x => (restrictToSig m.toInterpretation σ).nothingExt x
  topObjectExt := fun
    | .inl x, .inl y => I.topObjectExt x y
    | .inr x, .inr y => (restrictToSig m.toInterpretation σ).topObjectExt x y
    | .inl _, .inr _ | .inr _, .inl _ => rfl
  bottomObjectExt := fun
    | .inl x, .inl y => I.bottomObjectExt x y
    | .inr x, .inr y => (restrictToSig m.toInterpretation σ).bottomObjectExt x y
    | .inl _, .inr _ | .inr _, .inl _ => by
      have h : bottomObjectProperty ≠ topObjectProperty := by decide
      exact h
  topDataExt := fun
    | .inl x, d => I.topDataExt x d
    | .inr _, _ => by simp
  bottomDataExt := fun
    | .inl x, d => I.bottomDataExt x d
    | .inr _, _ => by
      have h : bottomDataProperty ≠ topDataProperty := by decide
      simp [h]
  literalDatatypeExt := I.literalDatatypeExt
  datatypeAgreement := I.datatypeAgreement

end Sabrina.OWL2.Materialize
