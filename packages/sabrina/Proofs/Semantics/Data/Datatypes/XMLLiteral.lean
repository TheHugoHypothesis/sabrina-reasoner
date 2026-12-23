import Sabrina.Semantics.Data.Datatypes.XMLLiteral
import Proofs.Semantics.Data.Datatypes

/-! Proofs about `Sabrina.Semantics.Data.Datatypes.XMLLiteral`. -/

namespace Sabrina.OWL2.SROIQD.Termination.XMLLiteral

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

theorem canonicalXMLLiteral_implies_wellFormed {s : String}
    (h : checkCanonicalXMLLiteral s = true) : checkWellFormedXMLLiteral s = true :=
  Datatypes.canonicalXMLLiteral_implies_wellFormed h

/-- The namespace-oblivious XML 1.0 content scanner accepts `<p:e></p:e>`,
but the namespace-aware XML checker and typed map enforce declared prefixes. -/
theorem xmlContentNoNS_accepts_undeclared_prefix :
    checkCanonicalXMLContentNoNS "<p:e></p:e>" = true ∧
    checkWellFormedXMLLiteral "<p:e></p:e>" = false ∧
    checkCanonicalXMLLiteral "<p:e></p:e>" = false ∧
    decodeLiteral ⟨"<p:e></p:e>", rdf "XMLLiteral"⟩ = none := by
  decide

/-! ### 3. Correspondence with the executable XML checker -/

theorem datatypeMap_xmlLiteral_iff (raw s : String) :
    decodeLiteral ⟨raw, rdf "XMLLiteral"⟩ = some (.xmlLiteral s) ↔
      raw = s ∧ checkCanonicalXMLLiteral raw = true :=
  decodeXMLLiteral_iff raw s

theorem datatypeMap_valueSpace_xmlLiteral_iff (v : Value) :
    datatypeMap.valueSpace (rdf "XMLLiteral") v ↔
      ∃ s : String, checkCanonicalXMLLiteral s = true ∧ v = .xmlLiteral s :=
  valueSpace_xmlLiteral_iff v

theorem datatypeMap_validLiteral_xmlLiteral_iff (raw : String) :
    datatypeMap.validLiteral ⟨raw, rdf "XMLLiteral"⟩ ↔
      checkCanonicalXMLLiteral raw = true := by
  change (∃ v, decodeLiteral ⟨raw, rdf "XMLLiteral"⟩ = some v) ↔ _
  rw [decodeXMLLiteral_eq]
  cases h : checkCanonicalXMLLiteral raw <;> simp [h]

/-- `Datatypes.datatypeMap` rejects malformed XML 1.0 content such as `"<a></b>"`. -/
theorem datatypeMap_rejects_malformed_xml :
    decodeLiteral ⟨"<a></b>", rdf "XMLLiteral"⟩ = none := by
  rw [decodeXMLLiteral_eq]; decide

/-- `Datatypes.datatypeMap` rejects namespace-ill-formed XML content (undeclared
prefix, empty prefix declaration `xmlns:p=""`, and duplicate expanded attributes). -/
theorem datatypeMap_rejects_illFormed_namespaces :
    decodeLiteral ⟨"<p:e></p:e>", rdf "XMLLiteral"⟩ = none ∧
    decodeLiteral ⟨"<e xmlns:p=\"\"></e>", rdf "XMLLiteral"⟩ = none ∧
    decodeLiteral ⟨"<e xmlns:p=\"http://x.org\" xmlns:q=\"http://x.org\" p:a=\"1\" q:a=\"2\"></e>",
      rdf "XMLLiteral"⟩ = none := by
  repeat rw [decodeXMLLiteral_eq]
  refine ⟨by decide, by decide, by decide⟩

/-- Only the canonical spelling is in the lexical space of the typed map. -/
theorem datatypeMap_rejects_noncanonical_xml :
    decodeLiteral ⟨"<a b='2' a='1'/>", rdf "XMLLiteral"⟩ = none ∧
    decodeLiteral ⟨"<a a=\"1\" b=\"2\"></a>", rdf "XMLLiteral"⟩ =
      some (.xmlLiteral "<a a=\"1\" b=\"2\"></a>") := by
  repeat rw [decodeXMLLiteral_eq]
  exact ⟨by decide, by decide⟩

theorem ontologyXMLLiteralsValid_iff (strictCanon : Bool) (o : Ontology) :
    ontologyXMLLiteralsValid strictCanon o = true ↔
      ∀ l ∈ ontologyLiterals o, l.datatype = rdf "XMLLiteral" →
        (if strictCanon then checkCanonicalXMLLiteral l.lexical
         else checkWellFormedXMLLiteral l.lexical) = true := by
  simp only [ontologyXMLLiteralsValid, List.all_eq_true, literalXMLValid]
  constructor
  · intro h l hl hdt
    have := h l hl
    simpa [hdt] using this
  · intro h l hl
    by_cases hdt : l.datatype = rdf "XMLLiteral"
    · simpa [hdt] using h l hl hdt
    · simp [beq_false_of_ne hdt]

end Sabrina.OWL2.SROIQD.Termination.XMLLiteral
