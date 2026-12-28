import SabrinaTests.SWRL.Base

/-! Parsing, round trips, safety checks, object rules, built-ins on one value. -/

namespace SabrinaTests.SWRL

open Lean Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF.OWLMapping Sabrina.OWL2.Materialize Sabrina.CLI

-- Fixed literals, duplicate values, and large gaps on either side of a successor pair.
#guard ([0, 1, 100000, 100001, 100001, 200000] : List Nat).map
    (ValueBounds.compact 1 [0, 1, 100000, 100001, 100001, 200000]) ==
  [0, 1, 3, 4, 4, 6]

-- Adjacency across the fixed prefix survives even when the successor is absent from the slots.
#guard ValueBounds.compact 5 [5, 500] 6 == 6 &&
  ValueBounds.compact 5 [5, 500] 500 == 7

-- The generated restriction scopes the range to the named subjects.
#guard decide (ValueBounds.namedRangeAxioms ["a", "b"] ["p", "q"] [] =
  [.subClassOf (.oneOf [.named "a", .named "b"]) (.dataAll "p" (.oneOf [])),
   .subClassOf (.oneOf [.named "a", .named "b"]) (.dataAll "q" (.oneOf []))])

private def slotOntology : Ontology :=
  [.equivalentDataProperties ["p", "alias"],
   .subDataProperty "child" "alias",
   .dataPropertyDomain "p" (.named "C"),
   .subClassOf (.named "C") (.dataExact 1 "p" (.datatype literalDatatype)),
   .dataPropertyRange "alias" (.datatype (Datatypes.xsd "nonNegativeInteger"))]

private def successorRule (increment : String) : SWRLRule :=
  ⟨[.dataPropertyAtom "child" (.var "s") (.var "input"),
    .builtinAtom (swrlb "add")
      [.var "output", .var "input", .lit ⟨increment, Datatypes.xsd "integer"⟩]],
   [.dataPropertyAtom "alias" (.var "s") (.var "output")]⟩

#guard ValueBounds.checkSlot slotOntology "child" &&
  !ValueBounds.checkSlot slotOntology topDataProperty &&
  !ValueBounds.checkSlot (slotOntology.take 4) "child"

#guard match ValueBounds.admitInput slotOntology [successorRule "1"] ["a", "b"] with
  | .ok plan => plan.anchor == 1 && plan.limit == 9 && plan.checkLiterals
  | .error _ => false

-- For a single named subject the limit is 5. A triggered successor with
-- input 5 must still require 6, which is excluded by the generated range.
#guard match ValueBounds.lowerBounded slotOntology [successorRule "1"] ["a"] with
  | some (plan, lowered) =>
    plan.limit == 5 && (lowered.flatMap axiomLiterals).contains
      ⟨"6", Datatypes.xsd "integer"⟩
  | none => false

#guard
  let body := [(SWRLAtom.dataPropertyAtom "child" (.var "s") (.var "input")),
    .dataPropertyAtom "alias" (.var "t") (.var "input")]
  let copy : SWRLRule := ⟨body, [.dataPropertyAtom "alias" (.var "s") (.var "input")]⟩
  let compare : SWRLRule := ⟨(successorRule "1").body ++
    [.dataPropertyAtom "alias" (.var "t") (.var "output")],
    [.objectPropertyAtom (.named "next") (.var "s") (.var "t")]⟩
  match ValueBounds.admitInput slotOntology [copy, compare] ["a", "b"] with
  | .ok plan => plan.limit == 9 && plan.checkLiterals
  | .error _ => false

#guard match ValueBounds.admitInput slotOntology [successorRule "2"] ["a", "b"] with
  | .error _ => true
  | .ok _ => false

private def intLit (n : String) : Literal := ⟨n, "http://www.w3.org/2001/XMLSchema#integer"⟩
private def strLit (s : String) : Literal := ⟨s, "http://www.w3.org/2001/XMLSchema#string"⟩

/-! ### 1. FSS Parsing & Round-Trip Rendering -/

private def fssAllAtomsDoc : String := "
Prefix(ex:=<http://example.org/swrl#>)
Prefix(var:=<urn:swrl:var#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
Ontology(<http://example.org/swrl/test>
  Declaration(Class(ex:Person))
  Declaration(Class(ex:Adult))
  Declaration(ObjectProperty(ex:hasFriend))
  Declaration(DataProperty(ex:hasAge))
  Declaration(NamedIndividual(ex:alice))
  DLSafeRule(
    Annotation(rdfs:label \"adult-rule\")
    Body(
      ClassAtom(ex:Person Variable(var:x))
      ObjectPropertyAtom(ex:hasFriend Variable(var:x) Variable(var:y))
      DataPropertyAtom(ex:hasAge Variable(var:x) Variable(var:a))
      DataRangeAtom(xsd:integer Variable(var:a))
      BuiltInAtom(swrlb:greaterThanOrEqual Variable(var:a) \"18\"^^xsd:integer)
      DifferentIndividualsAtom(Variable(var:x) Variable(var:y))
    )
    Head(
      ClassAtom(ex:Adult Variable(var:x))
      SameIndividualAtom(Variable(var:x) ex:alice)
    )
  )
)
"

#guard
  match parseDocument fssAllAtomsDoc with
  | .ok doc =>
    doc.rules.length == 1 &&
    let rendered := renderDocumentOFN doc.declarations doc.annotationAxioms doc.ontology
      doc.prefixes doc.ontologyIRI doc.versionIRI doc.imports doc.rules
    match parseDocument rendered with
    | .ok doc2 => doc2.rules == doc.rules
    | .error _ => false
  | .error _ => false

/-! ### 2. Turtle & RDF/XML `swrl:Imp` Parsing & Strict Round-Trip -/

#guard
  match parseDocumentAuto turtleSWRLDoc true with
  | .ok doc =>
    doc.rules.length == 1 &&
    let xmlText := (renderMaterialized .rdfxml doc.declarations doc.annotationAxioms
      doc.ontology doc.prefixes doc.ontologyIRI doc.versionIRI doc.rules).toOption.getD ""
    match parseDocumentAuto xmlText true with
    | .ok docXml => docXml.rules == doc.rules
    | .error _ => false
  | .error _ => false

/-! ### 3. DL-Safety & Built-in Validation Rejections -/

-- Head individual variable `?y` missing from body must be rejected
#guard
  let badRule : SWRLRule := {
    body := [.classAtom (.named (ex "A")) (.var (vIRI "x"))],
    head := [.objectPropertyAtom (.named (ex "r")) (.var (vIRI "x")) (.var (vIRI "y"))]
  }
  (diagnoseDLSafeRules [badRule]).isSome

-- Built-in atom in head must be rejected
#guard
  let badRule : SWRLRule := {
    body := [.dataPropertyAtom (ex "p") (.var (vIRI "x")) (.var (vIRI "v"))],
    head := [.builtinAtom (swrlb "greaterThan") [.var (vIRI "v"), .lit (intLit "0")]]
  }
  (diagnoseDLSafeRules [badRule]).isSome

-- Unknown built-in must be rejected during lowering
#guard
  let badRule : SWRLRule := {
    body := [
      .dataPropertyAtom (ex "p") (.var (vIRI "x")) (.var (vIRI "v")),
      .builtinAtom (swrlb "nonExistentOp") [.var (vIRI "v")]
    ],
    head := [.classAtom (.named (ex "B")) (.var (vIRI "x"))]
  }
  match lowerSWRLRules [.dataAssertion (ex "p") (.named (ex "a")) (intLit "5")] [ex "a"] [badRule] with
  | .error _ => true
  | .ok _ => false

/-! ### 4. Multi-Variable Object Rules (Uncle/Triangle, SameAs, DifferentFrom) -/

#guard
  let (code1, j1) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "uncle-pos", toJson uncleDoc,
    toJson "ObjectPropertyAssertion(ex:hasUncle ex:alice ex:charlie)"
  ])
  let (code2, j2) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "uncle-neg", toJson uncleDoc,
    toJson "ObjectPropertyAssertion(ex:hasUncle ex:alice ex:bob)"
  ])
  code1 == 0 && jsonFieldStr j1 "verdict" == "ENTAILED" &&
  code2 == 0 && jsonFieldStr j2 "verdict" == "SENTENCE_INDEPENDENT"

-- SameIndividualAtom head contradicting DifferentIndividuals
private def sameAsConflictDoc : String := "
Prefix(ex:=<http://example.org/swrl#>)
Prefix(var:=<urn:swrl:var#>)
Ontology(<http://example.org/swrl/sameas>
  Declaration(ObjectProperty(ex:sharesKey))
  Declaration(NamedIndividual(ex:a))
  Declaration(NamedIndividual(ex:b))
  ObjectPropertyAssertion(ex:sharesKey ex:a ex:b)
  DifferentIndividuals(ex:a ex:b)
  DLSafeRule(
    Body(ObjectPropertyAtom(ex:sharesKey Variable(var:x) Variable(var:y)))
    Head(SameIndividualAtom(Variable(var:x) Variable(var:y)))
  )
)
"

#guard
  let (code, j) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "sameas-clash", toJson sameAsConflictDoc
  ])
  code == 0 && jsonFieldStr j "verdict" == "INCONSISTENT_ONTOLOGY"

/-! ### 5. Local Data-Variable & Facet Built-in Roll-Up (Open-World + Regex) -/

-- Verify open-world entailment: even without a concrete literal, an existential restriction
-- `hasAge some integer[>= 20]` satisfies `hasAge(?x, ?a) ∧ swrlb:greaterThanOrEqual(?a, 18) → Adult(?x)`
private def openWorldFacetDoc : String := "
Prefix(ex:=<http://example.org/swrl#>)
Prefix(var:=<urn:swrl:var#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
Ontology(<http://example.org/swrl/facet>
  Declaration(Class(ex:Person))
  Declaration(Class(ex:Adult))
  Declaration(DataProperty(ex:hasAge))
  Declaration(NamedIndividual(ex:carol))
  Declaration(NamedIndividual(ex:dave))
  ClassAssertion(ex:Person ex:carol)
  ClassAssertion(
    DataSomeValuesFrom(ex:hasAge DatatypeRestriction(xsd:integer xsd:minInclusive \"20\"^^xsd:integer))
    ex:carol
  )
  ClassAssertion(ex:Person ex:dave)
  DataPropertyAssertion(ex:hasAge ex:dave \"12\"^^xsd:integer)
  DLSafeRule(
    Body(
      ClassAtom(ex:Person Variable(var:x))
      DataPropertyAtom(ex:hasAge Variable(var:x) Variable(var:a))
      BuiltInAtom(swrlb:greaterThanOrEqual Variable(var:a) \"18\"^^xsd:integer)
    )
    Head(
      ClassAtom(ex:Adult Variable(var:x))
    )
  )
)
"

#guard
  let (c1, j1) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "ow-adult-pos", toJson openWorldFacetDoc,
    toJson "ClassAssertion(ex:Adult ex:carol)"
  ])
  let (c2, j2) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "ow-adult-neg", toJson openWorldFacetDoc,
    toJson "ClassAssertion(ex:Adult ex:dave)"
  ])
  c1 == 0 && jsonFieldStr j1 "verdict" == "ENTAILED" &&
  c2 == 0 && jsonFieldStr j2 "verdict" == "SENTENCE_INDEPENDENT"

-- Regex facet roll-up via `swrlb:matches`
private def regexSWRLDoc : String := "
Prefix(ex:=<http://example.org/swrl#>)
Prefix(var:=<urn:swrl:var#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
Ontology(<http://example.org/swrl/regex>
  Declaration(Class(ex:Record))
  Declaration(Class(ex:ValidRecord))
  Declaration(DataProperty(ex:hasCode))
  Declaration(NamedIndividual(ex:r1))
  Declaration(NamedIndividual(ex:r2))
  ClassAssertion(ex:Record ex:r1)
  DataPropertyAssertion(ex:hasCode ex:r1 \"ABC\"^^xsd:string)
  ClassAssertion(ex:Record ex:r2)
  DataPropertyAssertion(ex:hasCode ex:r2 \"12a\"^^xsd:string)
  DLSafeRule(
    Body(
      ClassAtom(ex:Record Variable(var:x))
      DataPropertyAtom(ex:hasCode Variable(var:x) Variable(var:c))
      BuiltInAtom(swrlb:matches Variable(var:c) \"[A-Z]{3}\"^^xsd:string)
    )
    Head(
      ClassAtom(ex:ValidRecord Variable(var:x))
    )
  )
)
"

#guard
  let (c1, j1) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "regex-pos", toJson regexSWRLDoc,
    toJson "ClassAssertion(ex:ValidRecord ex:r1)"
  ])
  let (c2, j2) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "regex-neg", toJson regexSWRLDoc,
    toJson "ClassAssertion(ex:ValidRecord ex:r2)"
  ])
  c1 == 0 && jsonFieldStr j1 "verdict" == "ENTAILED" &&
  c2 == 0 && jsonFieldStr j2 "verdict" == "SENTENCE_INDEPENDENT"

/-! ### 6. Concrete-Value Functional `swrlb:*` Built-ins (`add`, `stringConcat`) -/

private def arithmeticSWRLDoc : String := "
Prefix(ex:=<http://example.org/swrl#>)
Prefix(var:=<urn:swrl:var#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
Ontology(<http://example.org/swrl/arith>
  Declaration(Class(ex:Item))
  Declaration(Class(ex:HighValue))
  Declaration(DataProperty(ex:basePrice))
  Declaration(DataProperty(ex:tax))
  Declaration(NamedIndividual(ex:i1))
  Declaration(NamedIndividual(ex:i2))
  ClassAssertion(ex:Item ex:i1)
  DataPropertyAssertion(ex:basePrice ex:i1 \"80\"^^xsd:integer)
  DataPropertyAssertion(ex:tax ex:i1 \"30\"^^xsd:integer)
  ClassAssertion(ex:Item ex:i2)
  DataPropertyAssertion(ex:basePrice ex:i2 \"40\"^^xsd:integer)
  DataPropertyAssertion(ex:tax ex:i2 \"10\"^^xsd:integer)
  DLSafeRule(
    Body(
      ClassAtom(ex:Item Variable(var:x))
      DataPropertyAtom(ex:basePrice Variable(var:x) Variable(var:p))
      DataPropertyAtom(ex:tax Variable(var:x) Variable(var:t))
      BuiltInAtom(swrlb:add Variable(var:tot) Variable(var:p) Variable(var:t))
      BuiltInAtom(swrlb:greaterThan Variable(var:tot) \"100\"^^xsd:integer)
    )
    Head(
      ClassAtom(ex:HighValue Variable(var:x))
    )
  )
)
"

#guard
  let (c1, j1) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "arith-pos", toJson arithmeticSWRLDoc,
    toJson "ClassAssertion(ex:HighValue ex:i1)"
  ])
  let (c2, j2) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "arith-neg", toJson arithmeticSWRLDoc,
    toJson "ClassAssertion(ex:HighValue ex:i2)"
  ])
  c1 == 0 && jsonFieldStr j1 "verdict" == "ENTAILED" &&
  c2 == 0 && jsonFieldStr j2 "verdict" == "SENTENCE_INDEPENDENT"

private def stringConcatSWRLDoc : String := "
Prefix(ex:=<http://example.org/swrl#>)
Prefix(var:=<urn:swrl:var#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
Ontology(<http://example.org/swrl/concat>
  Declaration(DataProperty(ex:firstName))
  Declaration(DataProperty(ex:lastName))
  Declaration(DataProperty(ex:fullName))
  Declaration(NamedIndividual(ex:p1))
  DataPropertyAssertion(ex:firstName ex:p1 \"Ada\"^^xsd:string)
  DataPropertyAssertion(ex:lastName ex:p1 \"Lovelace\"^^xsd:string)
  DLSafeRule(
    Body(
      DataPropertyAtom(ex:firstName Variable(var:x) Variable(var:f))
      DataPropertyAtom(ex:lastName Variable(var:x) Variable(var:l))
      BuiltInAtom(swrlb:stringConcat Variable(var:full) Variable(var:f) \" \"^^xsd:string Variable(var:l))
    )
    Head(
      DataPropertyAtom(ex:fullName Variable(var:x) Variable(var:full))
    )
  )
)
"

#guard
  let (c, j) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "concat-pos", toJson stringConcatSWRLDoc,
    toJson "DataPropertyAssertion(ex:fullName ex:p1 \"Ada Lovelace\"^^xsd:string)"
  ])
  c == 0 && jsonFieldStr j "verdict" == "ENTAILED"

end SabrinaTests.SWRL
