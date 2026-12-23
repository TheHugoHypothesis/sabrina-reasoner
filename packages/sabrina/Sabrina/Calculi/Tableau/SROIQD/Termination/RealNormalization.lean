import Sabrina.Calculi.Tableau.SROIQD.Termination.RealObservations
import Sabrina.Semantics.Data.DataRanges

/-! Pointwise preservation of datatype range lowering for the real map.
The symbolic point need only preserve the rational endpoints of the two
ranges involved in a rewrite. -/

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Datatypes

def facetEndpoints : DataRange → List Rat
  | .complement a => facetEndpoints a
  | .intersection a b | .union a b => facetEndpoints a ++ facetEndpoints b
  | a => rationalEndpoints a

abbrev SymbolicData := Value ⊕ Bool

structure Point (i : Interpretation realDatatypeMap) (y : i.Data) (qs : List Rat) where
  point : SymbolicData
  literal : ∀ v, v.isIrrationalWitness = false → (Sum.inl v = point ↔ i.embedValue (.inl v) = y)
  type : ∀ t, datatypeMap.builtin t →
    ((∃ v, valueSpace t v ∧ Sum.inl v = point) ↔ i.datatypes t y)
  facet : ∀ t f b, decodeLiteral f.bound = some b →
    (∀ r, b = .number r → r ∈ qs) →
    ((∃ v, facetSpace t f.name b v ∧ Sum.inl v = point) ↔ facetHolds i t f y)

noncomputable def Point.view {i : Interpretation realDatatypeMap} {y : i.Data} {qs}
    (p : Point i y qs) : Interpretation datatypeMap := by
  classical
  exact {
    Object := Unit
    objectNonempty := ⟨()⟩
    Data := SymbolicData
    dataNonempty := ⟨p.point⟩
    embedValue := Sum.inl
    embedValue_injective := Sum.inl.inj
    classes := fun t _ => t = thing
    objectProperties := fun t _ _ => t = topObjectProperty
    dataProperties := fun t _ _ => t = topDataProperty
    individuals := fun _ => ()
    datatypes := fun t z => if datatypeMap.builtin t then
      ∃ v, valueSpace t v ∧ Sum.inl v = z
      else i.datatypes t y
    literalValue := fun l => match decodeLiteral l with
      | some v => .inl v
      | none => if i.literalValue l = y then p.point else
          if p.point = .inr false then .inr true else .inr false
    lexicalAgreement := fun l v h => by change decodeLiteral l = some v at h; rw [h]; rfl
    named := fun _ => True
    namedIndividual := fun _ => trivial
    thingExt := fun _ => rfl
    nothingExt := fun _ => by decide
    topObjectExt := fun _ _ => rfl
    bottomObjectExt := fun _ _ => by decide
    topDataExt := fun _ _ => rfl
    bottomDataExt := fun _ _ => by decide
    literalDatatypeExt := fun _ => by
      simp [datatypeMap.literal_not_builtin, i.literalDatatypeExt]
    datatypeAgreement := fun t ht _ => by rw [ite_eq_left ht]; exact Iff.rfl }

end Sabrina.OWL2.SROIQD.Termination.WiderData
