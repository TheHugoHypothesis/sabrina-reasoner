import Sabrina.Frontend.IO.FunctionalSyntax
import Sabrina.Frontend.IO.FunctionalSyntaxFast

/-! Regression tests for Stage 2 Functional-Style Syntax conformance:
    - Extensions E1–E4 accepted identically by `FunctionalSyntax` and `FunctionalSyntaxFast`
    - Item C fixes (`#` comment outside `<...>`/`"..."`, `\r`-terminated comment)
    - Item D newly rejected inputs (invalid escapes, non-XML chars, `@ en` and non-BCP47
      language tags, missing Step-6 separators, minimum arities, relative `<IRI>`, empty `_:`,
      conflicting `Prefix` redeclarations). -/

namespace SabrinaTests.FunctionalSyntaxSpecTests

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax (ParsedDocument)

private def docEq (a b : ParsedDocument) : Bool :=
  a.prefixes == b.prefixes &&
  a.ontologyIRI == b.ontologyIRI &&
  a.versionIRI == b.versionIRI &&
  a.imports == b.imports &&
  a.declarations == b.declarations &&
  a.annotationAxioms == b.annotationAxioms &&
  a.ontology == b.ontology &&
  a.rules == b.rules

private def bothOkEq (src : String) : Bool :=
  match FunctionalSyntax.parseDocument src, FunctionalSyntaxFast.parseDocument src with
  | .ok d1, .ok d2 => docEq d1 d2
  | _, _ => false

private def bothErr (src : String) : Bool :=
  match FunctionalSyntax.parseDocument src, FunctionalSyntaxFast.parseDocument src with
  | .error _, .error _ => true
  | _, _ => false

private def bothOkCheck (src : String) (p : ParsedDocument → Bool) : Bool :=
  match FunctionalSyntax.parseDocument src, FunctionalSyntaxFast.parseDocument src with
  | .ok d1, .ok d2 => docEq d1 d2 && p d1
  | _, _ => false

private def bothErrContains (src needle : String) : Bool :=
  match FunctionalSyntax.parseDocument src, FunctionalSyntaxFast.parseDocument src with
  | .error e1, .error e2 => (e1.splitOn needle).length > 1 && (e2.splitOn needle).length > 1
  | _, _ => false

/-! ### Extensions E1–E4 -/

-- E1: redeclaring standard or user prefix with the same IRI succeeds
#guard bothOkEq
  "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
   Prefix(ex:=<http://ex.org/>)
   Prefix(ex:=<http://ex.org/>)
   Ontology(SubClassOf(ex:A owl:Thing))"

-- E1: redeclaring standard or user prefix with a different IRI is rejected, naming the prefix
#guard bothErrContains
  "Prefix(owl:=<http://wrong.org/>) Ontology()" "owl:"
#guard bothErrContains
  "Prefix(ex:=<http://ex.org/1#>) Prefix(ex:=<http://ex.org/2#>) Ontology()" "ex:"

-- E2: empty local names and extended local-name characters (trailing '.', ':', '%', '/')
#guard bothOkCheck
  "Prefix(ex:=<http://ex.org/>)
   Ontology(
     Declaration(Class(ex:))
     SubClassOf(ex:a. ex:b:c%20/d)
   )"
  (fun d =>
    d.declarations == [⟨.cls, "http://ex.org/"⟩] &&
    d.ontology == [.subClassOf (.named "http://ex.org/a.") (.named "http://ex.org/b:c%20/d")])

-- E3: balanced sequence of valid terminals inside Annotation(...) is discarded
#guard bothOkCheck
  "Prefix(ex:=<http://ex.org/>)
   Ontology(SubClassOf(Annotation(rdfs:label \"hi\" (123 @en)) ex:A ex:B))"
  (fun d => d.ontology == [.subClassOf (.named "http://ex.org/A") (.named "http://ex.org/B")])

-- E4: Import(...) and Annotation(...) interleaved between axioms
#guard bothOkCheck
  "Prefix(ex:=<http://ex.org/>)
   Ontology(
     SubClassOf(ex:A ex:B)
     Import(<http://ex.org/imp>)
     Annotation(rdfs:comment \"mid\")
     SubClassOf(ex:B ex:C)
   )"
  (fun d =>
    d.imports == ["http://ex.org/imp"] &&
    d.ontology == [
      .subClassOf (.named "http://ex.org/A") (.named "http://ex.org/B"),
      .subClassOf (.named "http://ex.org/B") (.named "http://ex.org/C")
    ])

-- E5: RFC 5646 Language-Tag including standalone privateuse (@x-all) and grandfathered tags
#guard bothOkCheck
  "Ontology(
     AnnotationAssertion(rdfs:label <http://ex.org/a> \"all\"@x-all)
     AnnotationAssertion(rdfs:label <http://ex.org/a> \"priv\"@X-foo-123)
     AnnotationAssertion(rdfs:label <http://ex.org/a> \"tlh\"@i-klingon)
     AnnotationAssertion(rdfs:label <http://ex.org/a> \"oed\"@en-GB-oed)
     AnnotationAssertion(rdfs:label <http://ex.org/a> \"sgn\"@sgn-BE-FR)
   )"
  (fun d => d.annotationAxioms.length == 5)

/-! ### Item C: `#` comments and `\r` comment termination -/

-- '#' immediately after a prefixed name starts a comment, not part of the local name
#guard bothOkCheck
  "Prefix(ex:=<http://ex.org/>)\nOntology(SubClassOf(ex:A#comment\n ex:B))"
  (fun d => d.ontology == [.subClassOf (.named "http://ex.org/A") (.named "http://ex.org/B")])

-- '\r' terminates a '#' comment
#guard bothOkCheck
  "Prefix(ex:=<http://ex.org/>)\rOntology(# comment\rSubClassOf(ex:A ex:B))"
  (fun d => d.ontology == [.subClassOf (.named "http://ex.org/A") (.named "http://ex.org/B")])

/-! ### Item D: Newly rejected inputs -/

-- D #4: invalid escape sequence in string literal
#guard bothErr
  "Ontology(AnnotationAssertion(rdfs:label <http://ex.org/a> \"bad\\nesc\"))"

-- D #4: non-XML control character in string literal
#guard bothErr
  "Ontology(AnnotationAssertion(rdfs:label <http://ex.org/a> \"\x01\"))"

-- D #5: whitespace after '@' and non-BCP 47 language tags
#guard bothErr
  "Ontology(AnnotationAssertion(rdfs:label <http://ex.org/a> \"hi\"@ en))"
#guard bothErr
  "Ontology(AnnotationAssertion(rdfs:label <http://ex.org/a> \"hi\"@123))"
#guard bothErr
  "Ontology(AnnotationAssertion(rdfs:label <http://ex.org/a> \"hi\"@en_US))"

-- D #6: missing whitespace or delimiter between tokens
#guard bothErr
  "Ontology(DataPropertyAssertion(<http://ex.org/p> <http://ex.org/a> \"a\"\"b\"))"
#guard bothErr
  "Prefix(ex:=<http://ex.org/>) Ontology(AnnotationAssertion(rdfs:label ex:a\"hi\"))"
#guard bothErr
  "Ontology(SubClassOf(<http://ex.org/A> ObjectMinCardinality(10abc <http://ex.org/r>)))"

-- D #10: minimum arity >= 2
#guard bothErr "Ontology(SubClassOf(<http://ex.org/A> ObjectIntersectionOf(<http://ex.org/B>)))"
#guard bothErr "Ontology(SubClassOf(<http://ex.org/A> ObjectUnionOf(<http://ex.org/B>)))"
#guard bothErr "Ontology(DataPropertyRange(<http://ex.org/p> DataIntersectionOf(xsd:integer)))"
#guard bothErr "Ontology(DataPropertyRange(<http://ex.org/p> DataUnionOf(xsd:integer)))"
#guard bothErr "Ontology(EquivalentClasses(<http://ex.org/A>))"
#guard bothErr "Ontology(DisjointClasses(<http://ex.org/A>))"
#guard bothErr "Ontology(DisjointUnion(<http://ex.org/A> <http://ex.org/B>))"
#guard bothErr "Ontology(SubObjectPropertyOf(ObjectPropertyChain(<http://ex.org/r>) <http://ex.org/s>))"
#guard bothErr "Ontology(EquivalentObjectProperties(<http://ex.org/r>))"
#guard bothErr "Ontology(DisjointObjectProperties(<http://ex.org/r>))"
#guard bothErr "Ontology(EquivalentDataProperties(<http://ex.org/p>))"
#guard bothErr "Ontology(DisjointDataProperties(<http://ex.org/p>))"
#guard bothErr "Ontology(SameIndividual(<http://ex.org/a>))"
#guard bothErr "Ontology(DifferentIndividuals(<http://ex.org/a>))"

-- D #10: minimum arity >= 1
#guard bothErr "Ontology(SubClassOf(<http://ex.org/A> ObjectOneOf()))"
#guard bothErr "Ontology(DataPropertyRange(<http://ex.org/p> DataOneOf()))"
#guard bothErr "Ontology(DataPropertyRange(<http://ex.org/p> DatatypeRestriction(xsd:string)))"

-- D #12: relative <IRI>
#guard bothErr "Ontology(Declaration(Class(<RelativeClass>)))"
#guard bothErr "Prefix(:=<relative/iri>) Ontology()"

-- Empty blank node _:
#guard bothErr "Ontology(ClassAssertion(<http://ex.org/A> _:))"

end SabrinaTests.FunctionalSyntaxSpecTests
