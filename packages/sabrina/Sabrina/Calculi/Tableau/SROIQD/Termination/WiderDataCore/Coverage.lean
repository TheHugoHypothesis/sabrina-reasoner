import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataCore.Fragment

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.DataRanges
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination

/-! Standalone per-sort atom evaluators (keeps `base_cover_of_evalWiderPartition` fast) -/

def observationInterpretation : Interpretation datatypeMap where
  Object := Unit
  objectNonempty := inferInstance
  Data := Option Value
  dataNonempty := ⟨none⟩
  embedValue := some
  embedValue_injective := Option.some.inj
  classes t _ := t = thing
  objectProperties t _ _ := t = topObjectProperty
  dataProperties t _ _ := t = topDataProperty
  individuals _ := ()
  datatypes t y := t = literalDatatype ∨ ∃ v, valueSpace t v ∧ some v = y
  literalValue := decodeLiteral
  lexicalAgreement _ _ h := h
  named _ := True
  namedIndividual _ := trivial
  thingExt _ := rfl
  nothingExt _ := by decide
  topObjectExt _ _ := rfl
  bottomObjectExt _ _ := by decide
  topDataExt _ _ := rfl
  bottomDataExt _ _ := by decide
  literalDatatypeExt _ := Or.inl rfl
  datatypeAgreement t ht _ := by
    have hn : t ≠ literalDatatype := fun h => datatypeMap.literal_not_builtin (h ▸ ht)
    simp [hn]; exact Iff.rfl

end Sabrina.OWL2.SROIQD.Termination.WiderData
