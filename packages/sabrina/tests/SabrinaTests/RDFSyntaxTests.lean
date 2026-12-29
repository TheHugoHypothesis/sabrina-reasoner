import Sabrina.Frontend.IO.RDF.OWLMapping
import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.CLI.OFNQuery
import Sabrina.Frontend.IO.RDF.Serialize
import Proofs.Frontend.IO.RDF.OWLMapping
import Proofs.Procedures.Classification.Hierarchy
import Proofs.CLI.Routes
import Proofs.Calculi.Tableau.SROIQD.Search.Transitions
import Proofs.Calculi.Tableau.SROIQD.Search.Propose
import Proofs.Kernel.Data.DataCertificates
import Proofs.Services.ABox.MaterializeComplete
import Proofs.Services.ABox.SWRLMaterialize
import Proofs.Services.Explain.RuleExplain
import Proofs.Strategy.Pipeline.CompactEL
import Proofs.Frontend.IO.FunctionalSyntax
import Proofs.Semantics.Rules.SWRLBuiltins
import Proofs.Semantics.OWL2.ClassHierarchy
import Proofs.Services.Rules.SWRLTabExpand
import Proofs.Services.Rules.SWRLReduction.DataAndCEGAR
import Proofs.Strategy.Pipeline.Runtime
import Proofs.Strategy.Pipeline.RealSemantics
import Proofs.Semantics.Rules.RealTransfer
import Proofs.Frontend.Preprocess.RealUnfold
import Proofs.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer
import Proofs.Frontend.IO.RDF.Graph
import Proofs.Semantics.OWL2.StrictTyping
import Proofs.Semantics.Rules.SWRL
import Proofs.Procedures.Validation.StrictTypedOWL2DL

/-! Regression tests for the RDF syntaxes:
    - Native W3C RDF/XML parser & OWL 2 RDF-to-Structural mapping
    - Native W3C Turtle 1.1 parser & OWL 2 RDF-to-Structural mapping
    - Extended exact query entailment (property axioms, chains, n-ary, anonymous individuals)
    - Certified TBox classification & ABox realization via API and CLI wire handlers. -/

namespace SabrinaTests.MilestoneD

open Lean
open Sabrina.OWL2
open Sabrina.OWL2.RDF
open Sabrina.OWL2.RDF.OWLMapping
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-! ### 1. Native RDF/XML Parser & OWL 2 Mapping -/

private def sampleRDFXML : String := "<?xml version=\"1.0\"?>
<!DOCTYPE rdf:RDF [
  <!ENTITY xsd \"http://www.w3.org/2001/XMLSchema#\">
  <!ENTITY ex \"http://example.org/bio#\">
]>
<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"
         xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"
         xmlns:owl=\"http://www.w3.org/2002/07/owl#\"
         xmlns:ex=\"http://example.org/bio#\"
         xml:base=\"http://example.org/bio\">
  <owl:Ontology rdf:about=\"http://example.org/bio\"/>
  <owl:Class rdf:about=\"&ex;Animal\"/>
  <owl:Class rdf:about=\"&ex;Mammal\">
    <rdfs:subClassOf rdf:resource=\"&ex;Animal\"/>
  </owl:Class>
  <owl:Class rdf:about=\"&ex;Dog\">
    <rdfs:subClassOf rdf:resource=\"&ex;Mammal\"/>
  </owl:Class>
  <owl:Class rdf:about=\"&ex;Cat\">
    <rdfs:subClassOf rdf:resource=\"&ex;Mammal\"/>
    <owl:disjointWith rdf:resource=\"&ex;Dog\"/>
  </owl:Class>
  <owl:ObjectProperty rdf:about=\"&ex;parentOf\"/>
  <owl:ObjectProperty rdf:about=\"&ex;ancestorOf\">
    <rdf:type rdf:resource=\"http://www.w3.org/2002/07/owl#TransitiveProperty\"/>
    <owl:propertyChainAxiom rdf:parseType=\"Collection\">
      <rdf:Description rdf:about=\"&ex;parentOf\"/>
      <rdf:Description rdf:about=\"&ex;ancestorOf\"/>
    </owl:propertyChainAxiom>
  </owl:ObjectProperty>
  <owl:NamedIndividual rdf:about=\"&ex;fido\">
    <rdf:type rdf:resource=\"&ex;Dog\"/>
  </owl:NamedIndividual>
</rdf:RDF>"

#guard
  match parseDocumentAuto sampleRDFXML true with
  | .ok doc =>
    doc.ontologyIRI == some "http://example.org/bio" &&
    doc.declarations.length == 7 &&
    doc.ontology.length == 7
  | .error _ => false

-- Live strict OWL 2 DL entailment directly on RDF/XML input
#guard
  let req := Json.arr #[
    toJson "sabrina-ofn-query-v1", toJson "rdfxml-sub",
    toJson sampleRDFXML,
    toJson "Prefix(ex:=<http://example.org/bio#>) SubClassOf(ex:Dog ex:Animal)"]
  let (code, res) := Sabrina.CLI.OFNQuery.run req true
  code == 0 && (res.getObjValAs? String "verdict").toOption == some "ENTAILED"

-- Live RDF/XML inconsistency rejection (Cat & Dog disjoint)
#guard
  let req := Json.arr #[
    toJson "sabrina-ofn-query-v1", toJson "rdfxml-disj",
    toJson sampleRDFXML,
    toJson "Prefix(ex:=<http://example.org/bio#>) ClassAssertion(ex:Cat ex:fido)"]
  let (code, res) := Sabrina.CLI.OFNQuery.run req true
  code == 0 && (res.getObjValAs? String "verdict").toOption == some "REFUTED"

/-! ### 2. Native Turtle 1.1 Parser & OWL 2 Mapping -/

private def sampleTurtle : String := "
@prefix : <http://example.org/org#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .

<http://example.org/org> a owl:Ontology .

:Person a owl:Class .
:Employee a owl:Class ; rdfs:subClassOf :Person .
:Manager a owl:Class ;
  owl:equivalentClass [
    a owl:Class ;
    owl:intersectionOf ( :Employee [ a owl:Restriction ; owl:onProperty :manages ; owl:someValuesFrom :Person ] )
  ] .
:Ghost a owl:Class ;
  rdfs:subClassOf :Employee , [ a owl:Class ; owl:complementOf :Person ] .

:manages a owl:ObjectProperty ;
  rdfs:domain :Employee ;
  rdfs:range :Person .

:alice a owl:NamedIndividual , :Employee ;
  :manages :bob .
:bob a owl:NamedIndividual , :Person .
"

#guard
  match parseDocumentAuto sampleTurtle true with
  | .ok doc => doc.ontologyIRI == some "http://example.org/org" && doc.ontology.length >= 7
  | .error _ => false

-- Manager entailment from Turtle existential restriction
#guard
  let req := Json.arr #[
    toJson "sabrina-ofn-query-v1", toJson "ttl-mgr",
    toJson sampleTurtle,
    toJson "Prefix(:=<http://example.org/org#>) ClassAssertion(:Manager :alice)"]
  let (code, res) := Sabrina.CLI.OFNQuery.run req true
  code == 0 && (res.getObjValAs? String "verdict").toOption == some "ENTAILED"

-- Strict RDF unconsumed-triple rejection (dangling malformed owl:Restriction)
private def malformedTurtle : String := "
@prefix : <http://example.org/bad#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
_:b1 rdf:first :X .
"

#guard
  match parseDocumentAuto malformedTurtle true with
  | .error _ => true
  | .ok _ => false

/-! ### 3. Extended Query Entailment (Property Axioms, N-ary, Anonymous Individuals) -/

private def propAxiomOFN : String := "
Prefix(:=<http://example.org/prop#>)
Ontology(<http://example.org/prop>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(ObjectProperty(:t))
  Declaration(NamedIndividual(:a))
  SubObjectPropertyOf(:r :s)
  SubObjectPropertyOf(:s :t)
  SymmetricObjectProperty(:r)
  ObjectPropertyDomain(:s :A)
  ClassAssertion(:A :a)
  ObjectPropertyAssertion(:r :a :a)
)"

-- Transitive sub-property entailment: SubObjectPropertyOf(:r :t)
#guard
  let req := Json.arr #[
    toJson "sabrina-ofn-query-v1", toJson "ext-subprop",
    toJson propAxiomOFN,
    toJson "SubObjectPropertyOf(:r :t)"]
  let (code, res) := Sabrina.CLI.OFNQuery.run req true
  code == 0 && (res.getObjValAs? String "verdict").toOption == some "ENTAILED"

-- Domain inheritance: ObjectPropertyDomain(:r :A)
#guard
  let req := Json.arr #[
    toJson "sabrina-ofn-query-v1", toJson "ext-dom",
    toJson propAxiomOFN,
    toJson "ObjectPropertyDomain(:r :A)"]
  let (code, res) := Sabrina.CLI.OFNQuery.run req true
  code == 0 && (res.getObjValAs? String "verdict").toOption == some "ENTAILED"

-- Existential anonymous-individual query: ClassAssertion(:A _:x)
#guard
  let req := Json.arr #[
    toJson "sabrina-ofn-query-v1", toJson "ext-anon",
    toJson propAxiomOFN,
    toJson "ClassAssertion(:A _:x)"]
  let (code, res) := Sabrina.CLI.OFNQuery.run req true
  code == 0 && (res.getObjValAs? String "verdict").toOption == some "ENTAILED"

-- Existential anonymous self-loop query: ObjectPropertyAssertion(:s _:x _:x)
#guard
  let req := Json.arr #[
    toJson "sabrina-ofn-query-v1", toJson "ext-anon-self",
    toJson propAxiomOFN,
    toJson "ObjectPropertyAssertion(:s _:x _:x)"]
  let (code, res) := Sabrina.CLI.OFNQuery.run req true
  code == 0 && (res.getObjValAs? String "verdict").toOption == some "ENTAILED"

/-! ### 4. Certified TBox Classification & ABox Realization -/

#guard
  let req := Json.arr #[toJson "sabrina-classify-v1", toJson "ttl-classify", toJson sampleTurtle]
  let (code, res) := Sabrina.CLI.OFNQuery.runClassify req true
  let okVerdict := (res.getObjValAs? String "verdict").toOption == some "CLASSIFIED"
  let unsatOk := match res.getObjVal? "classification" >>= fun c => c.getObjValAs? (List String) "unsatisfiable" with
    | .ok us => us == ["http://example.org/org#Ghost"]
    | .error _ => false
  code == 0 && okVerdict && unsatOk

#guard
  let req := Json.arr #[toJson "sabrina-realize-v1", toJson "ttl-realize", toJson sampleTurtle]
  let (code, res) := Sabrina.CLI.OFNQuery.runRealize req true
  code == 0 && (res.getObjValAs? String "verdict").toOption == some "REALIZED"

/-! ### 4. Relative IRI resolution (RFC 3986 §5.4, every normal and abnormal example) -/

private def rfc3986Examples : List (String × String) := [
  ("g:h", "g:h"),
  ("g", "http://a/b/c/g"),
  ("./g", "http://a/b/c/g"),
  ("g/", "http://a/b/c/g/"),
  ("/g", "http://a/g"),
  ("//g", "http://g"),
  ("?y", "http://a/b/c/d;p?y"),
  ("g?y", "http://a/b/c/g?y"),
  ("#s", "http://a/b/c/d;p?q#s"),
  ("g#s", "http://a/b/c/g#s"),
  ("g?y#s", "http://a/b/c/g?y#s"),
  (";x", "http://a/b/c/;x"),
  ("g;x", "http://a/b/c/g;x"),
  ("g;x?y#s", "http://a/b/c/g;x?y#s"),
  ("", "http://a/b/c/d;p?q"),
  (".", "http://a/b/c/"),
  ("./", "http://a/b/c/"),
  ("..", "http://a/b/"),
  ("../", "http://a/b/"),
  ("../g", "http://a/b/g"),
  ("../..", "http://a/"),
  ("../../", "http://a/"),
  ("../../g", "http://a/g"),
  ("../../../g", "http://a/g"),
  ("../../../../g", "http://a/g"),
  ("/./g", "http://a/g"),
  ("/../g", "http://a/g"),
  ("g.", "http://a/b/c/g."),
  (".g", "http://a/b/c/.g"),
  ("g..", "http://a/b/c/g.."),
  ("..g", "http://a/b/c/..g"),
  ("./../g", "http://a/b/g"),
  ("./g/.", "http://a/b/c/g/"),
  ("g/./h", "http://a/b/c/g/h"),
  ("g/../h", "http://a/b/c/h"),
  ("g;x=1/./y", "http://a/b/c/g;x=1/y"),
  ("g;x=1/../y", "http://a/b/c/y"),
  ("g?y/./x", "http://a/b/c/g?y/./x"),
  ("g?y/../x", "http://a/b/c/g?y/../x"),
  ("g#s/./x", "http://a/b/c/g#s/./x"),
  ("g#s/../x", "http://a/b/c/g#s/../x"),
  ("http:g", "http:g")]

#guard rfc3986Examples.all fun (r, e) => resolveIRI (some "http://a/b/c/d;p?q") r == e

-- The base path is empty: the reference is joined with `/` (RFC 3986 §5.2.3).
#guard resolveIRI (some "http://example.org") "relfile" == "http://example.org/relfile"

/-! ### 5. RDF/XML containers and reification; inverse axioms; format detection -/

private def rdfHead : String :=
  "<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" xmlns:e=\"http://e/\">"

private def triplesOf (doc : String) : List RDFTriple :=
  match XML.parseRDFXML doc with
  | .ok g => g.triples
  | .error _ => []

-- `rdf:li` is numbered per node element, restarting in a nested node (RDF/XML §7.2.11).
#guard
  let ts := triplesOf (rdfHead ++ "<rdf:Seq rdf:about=\"http://e/s\"><rdf:li rdf:resource=\"http://e/a\"/>" ++
    "<rdf:li><rdf:Bag rdf:about=\"http://e/b\"><rdf:li rdf:resource=\"http://e/c\"/></rdf:Bag></rdf:li>" ++
    "</rdf:Seq></rdf:RDF>")
  ts.any (fun t => t.subject == .iri "http://e/s" && t.predicate == rdfNS ++ "_1" && t.object == .iri "http://e/a") &&
  ts.any (fun t => t.subject == .iri "http://e/s" && t.predicate == rdfNS ++ "_2" && t.object == .iri "http://e/b") &&
  ts.any (fun t => t.subject == .iri "http://e/b" && t.predicate == rdfNS ++ "_1" && t.object == .iri "http://e/c")

-- `rdf:ID` on a property element reifies the statement (RDF/XML §7.2.21).
#guard
  let ts := triplesOf (rdfHead.replace ">" " xml:base=\"http://e/doc\">" ++
    "<rdf:Description rdf:about=\"http://e/x\"><e:p rdf:ID=\"st\" rdf:resource=\"http://e/y\"/></rdf:Description></rdf:RDF>")
  let r := RDFTerm.iri "http://e/doc#st"
  ts.length == 5 &&
  ts.any (fun t => t.subject == r && t.predicate == rdfType && t.object == .iri (rdfNS ++ "Statement")) &&
  ts.any (fun t => t.subject == r && t.predicate == rdfNS ++ "subject" && t.object == .iri "http://e/x") &&
  ts.any (fun t => t.subject == r && t.predicate == rdfNS ++ "predicate" && t.object == .iri "http://e/p") &&
  ts.any (fun t => t.subject == r && t.predicate == rdfNS ++ "object" && t.object == .iri "http://e/y")

-- `InverseObjectProperties(ObjectInverseOf(s) r)`: two `owl:inverseOf` triples on one blank node.
#guard
  let g : RDFGraph := { triples := [
    ⟨.bnode "x", owlInverseOf, .iri "http://e/s"⟩, ⟨.bnode "x", owlInverseOf, .iri "http://e/r"⟩] }
  match mapRDFGraph "doc:0" g false with
  | .ok d => d.ontology == [.inverseObjectProperties (.inverse "http://e/s") (.named "http://e/r")] &&
      d.unmappedTriples == 0
  | .error _ => false

-- Functional-Style Syntax may have whitespace before the parenthesis; Turtle's `PREFIX` is
-- case-insensitive.
#guard detectSyntax "Ontology (<http://e/o>)" == .fss
#guard detectSyntax "# comment\nPrefix\n  (:=<http://e/>)" == .fss
#guard detectSyntax "Prefix ex: <http://e/>\nex:a ex:p ex:b ." == .turtle

/-! ### 6. Writers: what they write denotes what they were given -/

-- OFN escapes `"` and `\` in literals, and the reader reads them back.
#guard
  let l : Literal := ⟨"say \"hi\" \\ bye", xsdString⟩
  let ax := Axiom.dataAssertion "http://e/p" (.named "http://e/a") l
  match FunctionalSyntax.parseDocument s!"Ontology({FunctionalSyntax.renderAxiom ax})" with
  | .ok d => d.ontology == [ax]
  | .error _ => false

-- Three-member equivalences are written as a chain of pairs (OWL 2 RDF mapping, Table 1).
#guard
  let g := encodeOntologyRDF [] [.equivalentClasses [.named "http://e/A", .named "http://e/B", .named "http://e/C"],
    .sameIndividuals [.named "http://e/a", .named "http://e/b", .named "http://e/c"]] none none [] []
  (g.triples.filter (·.predicate == owlEquivalentClass)).length == 2 &&
  (g.triples.filter (·.predicate == owlSameAs)).length == 2

-- Turtle: a local name ending in `.` is written as a full IRI; blank-node labels stay distinct.
#guard
  let g : RDFGraph := { prefixes := [("e", "http://e/")], triples := [
    ⟨.iri "http://e/C.", rdfType, .iri (owlNS ++ "Class")⟩,
    ⟨.bnode "a-b", rdfType, .iri "http://e/K"⟩, ⟨.bnode "a_b", rdfType, .iri "http://e/K"⟩] }
  let ttl := Serialize.renderTurtle g
  match Turtle.parseTurtle ttl with
  | .ok g' => g'.triples.length == 3 && g'.triples.any (·.subject == .iri "http://e/C.") &&
      ((g'.triples.map (·.subject)).eraseDups.length == 3)
  | .error _ => false

-- RDF/XML refuses a predicate with no XML name at its end, and a literal XML 1.0 cannot hold;
-- it writes a carriage return as a character reference.
#guard (Serialize.renderRDFXML { triples := [⟨.iri "http://e/a", "http://e/r/3", .iri "http://e/b"⟩] }).toOption.isNone
#guard (Serialize.renderRDFXML { triples := [⟨.iri "http://e/a", "http://e/p", .literal "x\u0001" xsdString none⟩] }).toOption.isNone
#guard
  match Serialize.renderRDFXML { triples := [⟨.iri "http://e/a", "http://e/p", .literal "x\ry" xsdString none⟩] } with
  | .ok xml => match XML.parseRDFXML xml with
    | .ok g => g.triples.any (·.object == .literal "x\ry" xsdString none)
    | .error _ => false
  | .error _ => false

/-! ### 7. Turtle: valid documents the reader used to reject -/

private def ttlTriples (doc : String) : Option (List RDFTriple) :=
  (Turtle.parseTurtle ("@prefix e: <http://e/> .\n" ++ doc)).toOption.map (·.triples)

-- Repeated `;` in a predicate-object list (Turtle 1.1 grammar rule 7).
#guard (ttlTriples "e:a e:p e:b ;; e:q e:c ;;; .").map (·.length) == some 2
-- PLX: `%hh` in a local name is kept as written.
#guard (ttlTriples "e:a%20b e:p e:c .").map (·.map (·.subject)) == some [.iri "http://e/a%20b"]
-- Non-ASCII characters in blank-node labels.
#guard (ttlTriples "_:é·x e:p e:c .").map (·.map (·.subject)) == some [.bnode "é·x"]
-- `123.E+1` is a DOUBLE; `123.` before a new statement is still an integer and a dot.
#guard (ttlTriples "e:a e:p 123.E+1 .").map (·.map (·.object)) == some [.literal "123.E+1" xsdDouble none]
#guard (ttlTriples "e:a e:p 123.\ne:b e:p 4 .").map (·.length) == some 2

/-! ### 8. Parser fuzzing (phase 4): inputs that grew faster than linearly, and an entity bomb -/

-- The linear-time renderers (`@[csimp]`) give the same text; 20 000 nested levels stay fast.
private def deepNot : Nat → ClassExpr
  | 0 => .named "http://e/C"
  | n + 1 => .complement (deepNot n)
#guard FunctionalSyntax.renderClassExprTo "x" (.union (.named "http://e/A") (.objectSome (.named "http://e/r") (.dataSome "http://e/d" (.complement (.datatype "http://e/D"))))) ==
  "x" ++ "ObjectUnionOf(<http://e/A> ObjectSomeValuesFrom(<http://e/r> DataSomeValuesFrom(<http://e/d> DataComplementOf(<http://e/D>))))"
#guard (FunctionalSyntax.renderClassExpr (deepNot 20000)).length == 20000 * 20 + 12

-- RDF lists of 10 000 members, read by both mappers.
private def wideUnionTtl : String :=
  "@prefix : <http://e/> .\n@prefix owl: <http://www.w3.org/2002/07/owl#> .\n:A owl:equivalentClass [ a owl:Class ; owl:unionOf ( " ++
  " ".intercalate ((List.range 10000).map (s!":C{·}")) ++ " ) ] .\n" ++
  "".intercalate ((List.range 10001).map fun i => s!":{if i == 10000 then "A" else s!"C{i}"} a owl:Class .\n")
#guard match parseDocumentAuto wideUnionTtl true with
  | .ok d => d.ontology.length == 1
  | .error _ => false
#guard match StreamingXML.parseDocumentAutoFast wideUnionTtl true with
  | .ok d => d.ontology.length == 1
  | .error _ => false

-- A cyclic rdf:List is still refused.
#guard (parseDocumentAuto "@prefix : <http://e/> .\n@prefix owl: <http://www.w3.org/2002/07/owl#> .\n@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n:A owl:unionOf _:l1 . _:l1 rdf:first :B ; rdf:rest _:l2 . _:l2 rdf:first :C ; rdf:rest _:l1 .\n" false).toOption.isNone

-- 5 000 prefixes, each used once.
#guard match FunctionalSyntax.parseDocument ("".intercalate ((List.range 5000).map fun i => s!"Prefix(p{i}:=<http://e/{i}/>)\n") ++
    "Ontology(" ++ "".intercalate ((List.range 5000).map fun i => s!"Declaration(Class(p{i}:A))\n") ++ ")") with
  | .ok d => d.declarations.length == 5000 && d.declarations.any (·.iri == "http://e/4999/A")
  | .error _ => false

-- 5 000 `xmlns:` declarations on the root, each used once (reference RDF/XML reader).
#guard match XML.parseRDFXML ("<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"" ++
    "".intercalate ((List.range 5000).map fun i => s!" xmlns:n{i}=\"http://e/{i}/\"") ++ ">" ++
    "".intercalate ((List.range 5000).map fun i => s!"<n{i}:C rdf:about=\"http://e/a\"/>") ++ "</rdf:RDF>") with
  | .ok g => g.triples.length == 5000 && g.triples.any (·.object == .iri "http://e/4999/C")
  | .error _ => false

-- Entity expansion ("billion laughs"): refused past `entityExpansionBudget` by both readers;
-- below it, entities still expand.
private def entityDoc (depth : Nat) : String :=
  let ents := "<!ENTITY e0 \"lolololololololololo\">" ++ "".intercalate ((List.range depth).map fun j =>
    s!"<!ENTITY e{j + 1} \"" ++ String.join (List.replicate 10 s!"&e{j};") ++ "\">")
  "<?xml version=\"1.0\"?>\n<!DOCTYPE rdf:RDF [" ++ ents ++ "]>\n<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" " ++
  s!"xmlns:ex=\"http://e/\"><rdf:Description rdf:about=\"http://e/a\"><ex:p>&e{depth};</ex:p></rdf:Description></rdf:RDF>\n"
#guard (XML.parseRDFXML (entityDoc 8)).toOption.isNone
#guard (StreamingXML.parseDocumentAutoFast (entityDoc 8) false).toOption.isNone
#guard match XML.parseRDFXML (entityDoc 3) with
  | .ok g => g.triples.any (·.object == .literal (String.join (List.replicate 1000 "lolololololololololo")) xsdString none)
  | .error _ => false
#guard (StreamingXML.parseDocumentAutoFast (entityDoc 3) false).toOption.isSome

/-! ### 9. Invalid documents both readers refuse (W3C RDF negative syntax tests) -/

private def ttlBad (doc : String) : Bool :=
  (Turtle.parseTurtle ("@prefix : <http://e/> .\n" ++ doc)).toOption.isNone
#guard ttlBad ":a :p \"\\ud800\" ."          -- a surrogate escape
#guard ttlBad "<http://e/a b> :p :o ."       -- a space in an IRI
#guard ttlBad "<http://e/\\u003C> :p :o ."   -- an escaped '<' in an IRI
#guard ttlBad "\"lit\" :p :o ."              -- a literal subject
#guard ttlBad ":a :p \"x\"@1 ."              -- a malformed language tag
#guard ttlBad ":a :p :-o ."                  -- a local name starting with '-'
#guard ttlBad "@prefix bad.: <http://e/x#> . bad.:a :p :o ."  -- a prefix ending in '.'
#guard ttlBad ":a :p 123e ."                 -- an exponent without digits
#guard !ttlBad ":a :p :\\-o , \"x\"@en-GB-1 , 1e5 , <http://e/%7B> ."  -- their valid neighbours

private def xmlDoc (body : String) : String :=
  "<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" xmlns:ex=\"http://e/\" xml:base=\"http://e/d\">" ++ body ++ "</rdf:RDF>"
private def xmlBad (body : String) : Bool :=
  (XML.parseRDFXML (xmlDoc body)).toOption.isNone &&
  (StreamingXML.parseDocumentAutoFast (xmlDoc body) false).toOption.isNone
#guard xmlBad "<rdf:li/>"                                            -- rdf:li as a node element
#guard xmlBad "<rdf:Description rdf:about=\"http://e/a\"><rdf:Description/></rdf:Description>"  -- as a property
#guard xmlBad "<rdf:Description rdf:aboutEach=\"#x\"/>"              -- a removed attribute
#guard xmlBad "<ex:C rdf:li=\"1\"/>"                                 -- rdf:li as an attribute
#guard xmlBad "<rdf:Description rdf:ID=\"333\"/>"                    -- rdf:ID not an NCName
#guard xmlBad "<rdf:Description rdf:nodeID=\"_:b\"/>"                -- rdf:nodeID not an NCName
#guard xmlBad "<rdf:Description rdf:ID=\"x\"/><rdf:Description rdf:ID=\"x\"/>"  -- one rdf:ID twice
#guard xmlBad "<rdf:Description rdf:about=\"http://e/a\"><ex:p rdf:parseType=\"Literal\" rdf:resource=\"http://e/b\"/></rdf:Description>"
#guard !xmlBad "<rdf:Description rdf:ID=\"x\"/><rdf:Description rdf:about=\"#x\"><ex:p rdf:ID=\"s\" rdf:resource=\"#x\"/></rdf:Description>"

/-! ### 10. `owl:Axiom` reifications with blank-node `rdf:List` targets -/

private def reifiedListTTL : String := "
@prefix : <http://e/> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
:A a owl:Class . :B a owl:Class . :D a owl:Class .
:r a owl:ObjectProperty . :s a owl:ObjectProperty . :t a owl:ObjectProperty .
:note a owl:AnnotationProperty .
:D owl:disjointUnionOf ( :A :B ) .
[ a owl:Axiom ; owl:annotatedSource :D ; owl:annotatedProperty owl:disjointUnionOf ;
  owl:annotatedTarget ( :A :B ) ; :note \"union\" ] .
:t owl:propertyChainAxiom ( :r :s ) .
[ a owl:Axiom ; owl:annotatedSource :t ; owl:annotatedProperty owl:propertyChainAxiom ;
  owl:annotatedTarget ( :r :s ) ; :note \"chain\" ] .
"
#guard match parseDocumentAuto reifiedListTTL false with
  | .ok d => d.unmappedTriples == 0
  | .error _ => false
#guard match parseDocumentAuto reifiedListTTL true with
  | .ok d => d.unmappedTriples == 0
  | .error _ => false
#guard match StreamingXML.parseDocumentAutoFast reifiedListTTL false with
  | .ok d => d.unmappedTriples == 0
  | .error _ => false

-- Non-OWL `rdf:List` triples (e.g. SHACL/manifest lists) still stay unmapped.
private def nonOwlListTTL : String := "
@prefix ex: <http://e/> .
ex:m ex:entries ( ex:a ) .
"
#guard match parseDocumentAuto nonOwlListTTL false with
  | .ok d => d.unmappedTriples == 2
  | .error _ => false

end SabrinaTests.MilestoneD
