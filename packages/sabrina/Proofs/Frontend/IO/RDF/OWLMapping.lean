import Sabrina.Frontend.IO.RDF.OWLMapping
import Proofs.Frontend.IO.RDF.Graph
import Proofs.Semantics.Data.Datatypes.Extended
import Proofs.Semantics.OWL2.StrictTyping
import Proofs.Semantics.Rules.SWRL

/-! Proofs about `Sabrina.Frontend.IO.RDF.OWLMapping`. -/

namespace Sabrina.OWL2.RDF.OWLMapping

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.StrictTyping
open Sabrina.OWL2.RDF

/-- Kernel-checked normative round-trip correspondence for the W3C OWL 2 RDF mapping:
    forward-encoding declarations, headers, class expressions (`Restriction`, `AllDisjointClasses`),
    property chains, role characteristics, keys, data ranges (`DatatypeRestriction`), and
    positive/negative assertions into RDF graphs and mapping back via `mapRDFGraph` with
    `strictUnconsumed := true` succeeds with zero unconsumed triples and recovers the exact
    structural axioms. -/
theorem owl2_rdf_mapping_roundtrip_correspondence :
    checkRDFRoundtrip
      [⟨.cls, "ex:A"⟩, ⟨.cls, "ex:B"⟩, ⟨.cls, "ex:C"⟩, ⟨.objectProperty, "ex:r"⟩]
      [.subClassOf (.named "ex:A") (.objectSome (.named "ex:r") (.named "ex:B")),
       .disjointClasses [.named "ex:A", .named "ex:B", .named "ex:C"]]
      (some "ex:o") (some "ex:v1") = true ∧
    checkRDFRoundtrip
      [⟨.cls, "ex:A"⟩, ⟨.objectProperty, "ex:r"⟩, ⟨.objectProperty, "ex:s"⟩, ⟨.dataProperty, "ex:p"⟩]
      [.subObjectPropertyChain [.named "ex:r", .named "ex:s"] (.named "ex:s"),
       .transitiveObjectProperty (.named "ex:s"),
       .hasKey (.named "ex:A") [.named "ex:r"] ["ex:p"]] = true ∧
    checkRDFRoundtrip
      [⟨.cls, "ex:A"⟩, ⟨.objectProperty, "ex:r"⟩, ⟨.dataProperty, "ex:p"⟩,
       ⟨.namedIndividual, "ex:a"⟩, ⟨.namedIndividual, "ex:b"⟩]
      [.functionalDataProperty "ex:p",
       .dataPropertyRange "ex:p"
         (.restriction (xsdNS ++ "integer") [⟨xsdNS ++ "minInclusive", ⟨"0", xsdNS ++ "integer"⟩⟩]),
       .negativeObjectAssertion (.named "ex:r") (.named "ex:a") (.named "ex:b"),
       .classAssertion (.named "ex:A") (.named "ex:a"),
       .dataAssertion "ex:p" (.named "ex:a") ⟨"42", xsdNS ++ "integer"⟩] = true :=
  ⟨owl2_rdf_class_and_restriction_roundtrip,
   owl2_rdf_property_chain_and_key_roundtrip,
   owl2_rdf_data_and_assertions_roundtrip⟩

theorem owl2_rdf_swrl_roundtrip :
    checkRDFRoundtrip
      [⟨.cls, "ex:A"⟩, ⟨.cls, "ex:B"⟩, ⟨.objectProperty, "ex:r"⟩]
      []
      none none
      [{ body := [
           .classAtom (.named "ex:A") (.var "urn:swrl:var#x"),
           .objectPropertyAtom (.named "ex:r") (.var "urn:swrl:var#x") (.var "urn:swrl:var#y")
         ],
         head := [
           .classAtom (.named "ex:B") (.var "urn:swrl:var#y")
         ] }] = true ∧
    checkRDFRoundtrip
      [⟨.dataProperty, "ex:p"⟩]
      []
      none none
      [{ body := [
           .dataPropertyAtom "ex:p" (.var "urn:swrl:var#x") (.var "urn:swrl:var#v"),
           .dataRangeAtom (.datatype (xsdNS ++ "integer")) (.var "urn:swrl:var#v")
         ],
         head := [
           .sameIndividualAtom (.var "urn:swrl:var#x") (.ind (.named "ex:a"))
         ] }] = true ∧
    checkRDFRoundtrip
      []
      []
      none none
      [{ body := [
           .builtinAtom (swrlbNS ++ "greaterThan") [.var "urn:swrl:var#v", .lit ⟨"0", xsdNS ++ "integer"⟩]
         ],
         head := [
           .differentIndividualsAtom (.var "urn:swrl:var#x") (.ind (.named "ex:a"))
         ] }] = true :=
  ⟨owl2_rdf_swrl_obj_roundtrip, owl2_rdf_swrl_data_roundtrip, owl2_rdf_swrl_builtin_roundtrip⟩

#print axioms owl2_rdf_mapping_roundtrip_correspondence

#print axioms owl2_rdf_swrl_roundtrip

end Sabrina.OWL2.RDF.OWLMapping
