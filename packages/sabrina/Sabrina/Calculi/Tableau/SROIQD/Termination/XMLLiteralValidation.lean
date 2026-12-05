import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction
import Sabrina.Semantics.Data.Datatypes.XMLLiteral

/-!
Connects the source-level `rdf:XMLLiteral` gate (`Semantics/Data/Datatypes/XMLLiteral`) to the
wider-datatype decision procedure, with regressions for XML 1.0, Namespaces and Exc-C14N.
-/

namespace Sabrina.OWL2.SROIQD.Termination.XMLLiteral

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.WiderData

/-- Wider-datatype decision adapter that requires each XML literal to already be
in strict Exc-C14N canonical lexical form (`checkCanonicalXMLLiteral`). -/
def decideWithStrictXMLLiterals? (o : Ontology) : Option Bool :=
  if ontologyXMLLiteralsValid true o then decideWithWiderDataRanges? o else none

theorem decideWithStrictXMLLiterals_iff {o : Ontology} {b : Bool}
    (h : decideWithStrictXMLLiterals? o = some b) :
    ontologyXMLLiteralsValid true o = true ∧ (b = true ↔ Satisfiable datatypeMap o) := by
  unfold decideWithStrictXMLLiterals? at h
  split at h
  · rename_i hxml
    exact ⟨hxml, decideWithWiderDataRanges_iff h⟩
  · cases h

/-! ### 5. Live `#guard` regressions for XML 1.0, Namespaces in XML 1.0, & Exc-C14N -/

-- Well-formed AND canonical Exc-C14N literals
#guard checkCanonicalXMLLiteral "" == true
#guard checkCanonicalXMLLiteral "plain text" == true
#guard checkCanonicalXMLLiteral "<a>hello &amp; world</a>" == true
#guard checkCanonicalXMLLiteral "<a xmlns=\"http://e.org\" a=\"1\" b=\"2\"><b></b></a>" == true
#guard checkCanonicalXMLLiteral "<e x=\"a&quot;b&lt;c&#xA;d\">1 &lt; 2 &amp; 3 &gt; 0</e>" == true
#guard checkCanonicalXMLLiteral "<a></a><b></b>" == true
#guard checkCanonicalXMLLiteral "<p:e xmlns:p=\"http://e.org\"></p:e>" == true
#guard checkCanonicalXMLLiteral "<xmlns></xmlns>" == true
#guard checkCanonicalXMLLiteral "<p:e xmlns:p=\"relative\"></p:e>" == false

-- Well-formed XML 1.0 + Namespaces, but NOT in Exc-C14N canonical form
#guard checkWellFormedXMLLiteral "<a/>" == true
#guard checkCanonicalXMLLiteral "<a/>" == false
#guard checkWellFormedXMLLiteral "<a b=\"1\" a=\"2\"></a>" == true
#guard checkCanonicalXMLLiteral "<a b=\"1\" a=\"2\"></a>" == false
#guard checkWellFormedXMLLiteral "<a x='1'></a>" == true
#guard checkCanonicalXMLLiteral "<a x='1'></a>" == false
#guard checkWellFormedXMLLiteral "<!-- comment --><a/>" == true
#guard checkCanonicalXMLLiteral "<!-- comment --><a></a>" == true
#guard checkWellFormedXMLLiteral "<![CDATA[x < y]]>" == true
#guard checkCanonicalXMLLiteral "<![CDATA[x < y]]>" == false
#guard checkWellFormedXMLLiteral "a > b" == true
#guard checkCanonicalXMLLiteral "a > b" == false
#guard checkWellFormedXMLLiteral "&apos;hi&#65;" == true
#guard checkCanonicalXMLLiteral "&apos;hi&#65;" == false
#guard checkWellFormedXMLLiteral "<a xmlns:p=\"http://e.org\" xmlns:u=\"http://u.org\"><p:b/></a>" == true
#guard checkCanonicalXMLLiteral "<a xmlns:p=\"http://e.org\" xmlns:u=\"http://u.org\"><p:b/></a>" == false

-- Namespace-ill-formed XML (rejected by normative `checkWellFormedXMLLiteral` and `decodeLiteral`)
#guard checkWellFormedXMLLiteral "<p:e></p:e>" == false
#guard checkCanonicalXMLLiteral "<p:e></p:e>" == false
#guard checkWellFormedXMLLiteral "<e p:a=\"1\"></e>" == false
#guard checkWellFormedXMLLiteral "<e xmlns:p=\"\"></e>" == false
#guard checkWellFormedXMLLiteral "<e xmlns:xmlns=\"http://e.org\"></e>" == false
#guard checkWellFormedXMLLiteral "<e xmlns:xml=\"http://wrong.org\"></e>" == false
#guard checkWellFormedXMLLiteral "<e xmlns:p=\"http://www.w3.org/XML/1998/namespace\"></e>" == false
#guard checkWellFormedXMLLiteral "<e xmlns:p=\"http://x.org\" xmlns:q=\"http://x.org\" p:a=\"1\" q:a=\"2\"></e>" == false
#guard checkWellFormedXMLLiteral "<a:b:c></a:b:c>" == false

-- Malformed XML 1.0 (rejected by all validators)
#guard checkWellFormedXMLLiteral "<a></b>" == false
#guard checkWellFormedXMLLiteral "<unclosed>" == false
#guard checkWellFormedXMLLiteral "</orphan>" == false
#guard checkWellFormedXMLLiteral "<a x=\"1\" x=\"2\"></a>" == false
#guard checkWellFormedXMLLiteral "a < b" == false
#guard checkWellFormedXMLLiteral "&bogus;" == false
#guard checkWellFormedXMLLiteral "a ]]> b" == false
#guard checkWellFormedXMLLiteral "<!-- bad -- comment -->" == false
#guard checkWellFormedXMLLiteral "<?xml version=\"1.0\"?>" == false
#guard checkWellFormedXMLLiteral "<1bad></1bad>" == false

-- End-to-end strict XML gate with solver
#guard decideWithStrictXMLLiterals?
  [.dataAssertion "http://example.org/doc" (.named "http://example.org/a") ⟨"<a>ok</a>", rdf "XMLLiteral"⟩] == some true
#guard decideWithStrictXMLLiterals?
  [.dataAssertion "http://example.org/doc" (.named "http://example.org/a") ⟨"<a></b>", rdf "XMLLiteral"⟩] == none
#guard decideWithStrictXMLLiterals?
  [.dataAssertion "http://example.org/doc" (.named "http://example.org/a") ⟨"<a/>", rdf "XMLLiteral"⟩] == none
#guard decideWithStrictXMLLiterals?
  [.dataAssertion "http://example.org/doc" (.named "http://example.org/a") ⟨"<p:e></p:e>", rdf "XMLLiteral"⟩] == none

-- The main solver also enforces canonical spelling. Comments distinguish values.
#guard decideWithWiderDataRanges?
  [.dataAssertion "http://example.org/doc" (.named "http://example.org/a") ⟨"<p:e></p:e>", rdf "XMLLiteral"⟩] == none
#guard decideWithWiderDataRanges?
  [.dataAssertion "http://example.org/doc" (.named "http://example.org/a") ⟨"<a/>", rdf "XMLLiteral"⟩] == none
#guard decideWithWiderDataRanges?
  [.functionalDataProperty "http://example.org/doc",
   .dataAssertion "http://example.org/doc" (.named "http://example.org/a") ⟨"<a><!--x--></a>", rdf "XMLLiteral"⟩,
   .dataAssertion "http://example.org/doc" (.named "http://example.org/a") ⟨"<a></a>", rdf "XMLLiteral"⟩] == some false

#print axioms canonicalXMLLiteral_implies_wellFormed
#print axioms xmlContentNoNS_accepts_undeclared_prefix
#print axioms datatypeMap_xmlLiteral_iff
#print axioms datatypeMap_valueSpace_xmlLiteral_iff
#print axioms datatypeMap_validLiteral_xmlLiteral_iff
#print axioms datatypeMap_rejects_malformed_xml
#print axioms datatypeMap_rejects_illFormed_namespaces
#print axioms datatypeMap_rejects_noncanonical_xml
#print axioms ontologyXMLLiteralsValid_iff
#print axioms decideWithStrictXMLLiterals_iff

end Sabrina.OWL2.SROIQD.Termination.XMLLiteral
