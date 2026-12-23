import Sabrina.Semantics.Data.Datatypes.RealDatatype
import Proofs.Semantics.Data.Datatypes
import Proofs.Semantics.Data.Datatypes.IrrationalCuts

/-! Proofs about `Sabrina.Semantics.Data.Datatypes.RealDatatype`. -/

namespace Sabrina.OWL2.Datatypes

theorem realDatatypeMap_lexical (l : Literal) (v : Value) (h : decodeLiteral l = some v) :
    realDatatypeMap.lexicalValue l = some (.inl v) := by
  change (decodeLiteral l).map Sum.inl = _
  rw [h]
  rfl

end Sabrina.OWL2.Datatypes
