import Proofs.Calculi.Tableau.SROIQD.Termination.XMLLiteralValidation

/-! Checks of `Sabrina.Calculi.Tableau.SROIQD.Termination.XMLLiteralValidation` on concrete inputs. -/

namespace SabrinaTests.XMLLiteralValidation

open Sabrina
open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.XMLLiteral
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.WiderData

-- Well-formed AND canonical Exc-C14N literals
#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "plain text" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "<a>hello &amp; world</a>" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "<a xmlns=\"http://e.org\" a=\"1\" b=\"2\"><b></b></a>" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "<e x=\"a&quot;b&lt;c&#xA;d\">1 &lt; 2 &amp; 3 &gt; 0</e>" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "<a></a><b></b>" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "<p:e xmlns:p=\"http://e.org\"></p:e>" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "<xmlns></xmlns>" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "<p:e xmlns:p=\"relative\"></p:e>" == false

-- Well-formed XML 1.0 + Namespaces, but NOT in Exc-C14N canonical form
#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<a/>" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "<a/>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<a b=\"1\" a=\"2\"></a>" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "<a b=\"1\" a=\"2\"></a>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<a x='1'></a>" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "<a x='1'></a>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<!-- comment --><a/>" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "<!-- comment --><a></a>" == true

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<![CDATA[x < y]]>" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "<![CDATA[x < y]]>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "a > b" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "a > b" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "&apos;hi&#65;" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "&apos;hi&#65;" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<a xmlns:p=\"http://e.org\" xmlns:u=\"http://u.org\"><p:b/></a>" == true

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "<a xmlns:p=\"http://e.org\" xmlns:u=\"http://u.org\"><p:b/></a>" == false

-- Namespace-ill-formed XML (rejected by normative `Termination.XMLLiteral.checkWellFormedXMLLiteral` and `decodeLiteral`)
#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<p:e></p:e>" == false

#guard Termination.XMLLiteral.checkCanonicalXMLLiteral "<p:e></p:e>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<e p:a=\"1\"></e>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<e xmlns:p=\"\"></e>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<e xmlns:xmlns=\"http://e.org\"></e>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<e xmlns:xml=\"http://wrong.org\"></e>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<e xmlns:p=\"http://www.w3.org/XML/1998/namespace\"></e>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<e xmlns:p=\"http://x.org\" xmlns:q=\"http://x.org\" p:a=\"1\" q:a=\"2\"></e>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<a:b:c></a:b:c>" == false

-- Malformed XML 1.0 (rejected by all validators)
#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<a></b>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<unclosed>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "</orphan>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<a x=\"1\" x=\"2\"></a>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "a < b" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "&bogus;" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "a ]]> b" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<!-- bad -- comment -->" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<?xml version=\"1.0\"?>" == false

#guard Termination.XMLLiteral.checkWellFormedXMLLiteral "<1bad></1bad>" == false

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

end SabrinaTests.XMLLiteralValidation
