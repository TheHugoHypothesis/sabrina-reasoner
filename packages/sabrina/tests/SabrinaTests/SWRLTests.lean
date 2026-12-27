import Lean.Data.Json
import Sabrina.Semantics.Rules.SWRL
import Sabrina.Semantics.Rules.SWRLBuiltins
import Sabrina.Services.Rules.SWRLReduction
import Sabrina.Services.Rules.SWRLValueBounds
import Sabrina.Services.Rules.SWRLBoundedModel
import Sabrina.Services.Rules.SWRLBoundedAdmission
import Sabrina.Frontend.IO.FunctionalSyntax
import Sabrina.Frontend.IO.RDF.OWLMapping
import Sabrina.Services.ABox.Materialize
import Sabrina.Services.ABox.IncrementalRL
import Sabrina.CLI.OFNQuery
import Sabrina.CLI.SessionMain
import Sabrina.Procedures.Validation.StrictTypedOWL2DL
import Proofs.Semantics.Rules.SWRL
import Proofs.Semantics.Rules.SWRLBuiltins
import Proofs.Services.Rules.SWRLReduction.GroundAndRollup
import Proofs.Services.Rules.SWRLReduction.DLSafeEncode
import Proofs.Services.Rules.SWRLReduction.DataAndCEGAR
import Proofs.Services.Rules.SWRLValueBounds
import Proofs.Services.Rules.SWRLBoundedModel
import Proofs.Services.Rules.SWRLBoundedAdmission
import Proofs.Frontend.IO.FunctionalSyntax
import Proofs.Frontend.IO.RDF.OWLMapping
import Proofs.Services.ABox.Materialize
import Proofs.Services.ABox.IncrementalRL
import Proofs.CLI.Routes
import Proofs.Calculi.Tableau.SROIQD.Search.Transitions
import Proofs.Calculi.Tableau.SROIQD.Search.Propose
import Proofs.Kernel.Data.DataCertificates
import Proofs.Services.ABox.MaterializeComplete
import Proofs.Services.ABox.SWRLMaterialize
import Proofs.Services.Explain.RuleExplain
import Proofs.Strategy.Pipeline.CompactEL
import Proofs.Semantics.OWL2.ClassHierarchy
import Proofs.Services.Rules.SWRLTabExpand
import Proofs.Strategy.Pipeline.Runtime
import Proofs.Strategy.Pipeline.RealSemantics
import Proofs.Semantics.Rules.RealTransfer
import Proofs.Frontend.Preprocess.RealUnfold
import Proofs.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer
import Proofs.Frontend.IO.RDF.Graph
import Proofs.Semantics.OWL2.StrictTyping
import Proofs.Procedures.Validation.StrictTypedOWL2DL
import Proofs.Calculi.Saturation.ELNormalizeSound
import Proofs.Services.ABox.IncrementalABox

/-! Comprehensive generic regression tests for Kernel-Verified DL-Safe SWRL rules:
    1. FSS (`DLSafeRule`) parsing & round-trip rendering.
    2. Turtle & RDF/XML (`swrl:Imp`) parsing with `--strict-owl2dl` zero unconsumed triples.
    3. DL-safety & unsupported built-in rejection checks.
    4. Multi-variable object rules (triangle/uncle, `sameAs`, `differentFrom`).
    5. Unary nominal-guarded rule + open-world local data-variable & facet built-in roll-up.
    6. Concrete-value functional `swrlb:*` built-ins (`swrlb:add`, `swrlb:stringConcat`).
    7. Lazy CEGAR grounding loop over a larger ABox (16 individuals, 2-variable rule).
    8. End-to-end CLI (`OFNQuery`) consistency, entailment, classification, realization,
       materialization (`.ofn` / `.ttl` / `.owl`), and SWRL-aware justifications. -/

namespace SabrinaTests.SWRLTests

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

private def ex (s : String) : IRI := "http://example.org/swrl#" ++ s
private def vIRI (s : String) : IRI := "urn:swrl:var#" ++ s

private def intLit (n : String) : Literal := ⟨n, "http://www.w3.org/2001/XMLSchema#integer"⟩
private def strLit (s : String) : Literal := ⟨s, "http://www.w3.org/2001/XMLSchema#string"⟩

private def jsonFieldStr (j : Json) (k : String) : String :=
  match j.getObjValAs? String k with
  | .ok s => s
  | .error _ => ""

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

private def turtleSWRLDoc : String := "
@prefix ex: <http://example.org/swrl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix swrl: <http://www.w3.org/2003/11/swrl#> .
@prefix swrlb: <http://www.w3.org/2003/11/swrlb#> .
@prefix swrla: <http://swrl.stanford.edu/ontologies/3.3/swrla.owl#> .

<http://example.org/swrl/ttl> a owl:Ontology .
ex:Person a owl:Class .
ex:Senior a owl:Class .
ex:hasAge a owl:DatatypeProperty .
ex:alice a owl:NamedIndividual , ex:Person ;
         ex:hasAge 70 .
ex:bob a owl:NamedIndividual , ex:Person ;
       ex:hasAge 30 .

<urn:swrl:var#x> a swrl:Variable .
<urn:swrl:var#a> a swrl:Variable .

_:rule1 a swrl:Imp ;
  rdfs:label \"senior-rule\" ;
  swrla:isRuleEnabled true ;
  swrl:body [
    a swrl:AtomList ;
    rdf:first [
      a swrl:ClassAtom ;
      swrl:classPredicate ex:Person ;
      swrl:argument1 <urn:swrl:var#x>
    ] ;
    rdf:rest [
      a swrl:AtomList ;
      rdf:first [
        a swrl:DatavaluedPropertyAtom ;
        swrl:propertyPredicate ex:hasAge ;
        swrl:argument1 <urn:swrl:var#x> ;
        swrl:argument2 <urn:swrl:var#a>
      ] ;
      rdf:rest [
        a swrl:AtomList ;
        rdf:first [
          a swrl:BuiltinAtom ;
          swrl:builtin swrlb:greaterThanOrEqual ;
          swrl:arguments ( <urn:swrl:var#a> 65 )
        ] ;
        rdf:rest rdf:nil
      ]
    ]
  ] ;
  swrl:head [
    a swrl:AtomList ;
    rdf:first [
      a swrl:ClassAtom ;
      swrl:classPredicate ex:Senior ;
      swrl:argument1 <urn:swrl:var#x>
    ] ;
    rdf:rest rdf:nil
  ] .
"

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

private def uncleDoc : String := "
Prefix(ex:=<http://example.org/swrl#>)
Prefix(var:=<urn:swrl:var#>)
Ontology(<http://example.org/swrl/uncle>
  Declaration(ObjectProperty(ex:hasParent))
  Declaration(ObjectProperty(ex:hasBrother))
  Declaration(ObjectProperty(ex:hasUncle))
  Declaration(NamedIndividual(ex:alice))
  Declaration(NamedIndividual(ex:bob))
  Declaration(NamedIndividual(ex:charlie))
  ObjectPropertyAssertion(ex:hasParent ex:alice ex:bob)
  ObjectPropertyAssertion(ex:hasBrother ex:bob ex:charlie)
  DLSafeRule(
    Body(
      ObjectPropertyAtom(ex:hasParent Variable(var:x) Variable(var:y))
      ObjectPropertyAtom(ex:hasBrother Variable(var:y) Variable(var:z))
    )
    Head(
      ObjectPropertyAtom(ex:hasUncle Variable(var:x) Variable(var:z))
    )
  )
)
"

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

/-! ### 7. Lazy CEGAR Grounding Loop on Larger ABox (16 Named Individuals, 256 Groundings > 64) -/

private def cegarNamedInds : List IRI :=
  (List.range 16).map fun k => ex s!"n{k}"

private def cegarRule : SWRLRule := {
  body := [
    .classAtom (.named (ex "Source")) (.var (vIRI "x")),
    .objectPropertyAtom (.named (ex "link")) (.var (vIRI "x")) (.var (vIRI "y"))
  ],
  head := [
    .classAtom (.named (ex "Target")) (.var (vIRI "y"))
  ]
}

private def cegarBaseOnt : Ontology :=
  [.disjointClasses [.named (ex "Target"), .named (ex "Blocked")],
   .classAssertion (.named (ex "Source")) (.named (ex "n0")),
   .objectAssertion (.named (ex "link")) (.named (ex "n0")) (.named (ex "n1"))]

#guard
  match decideWithSWRLFast? cegarBaseOnt cegarNamedInds [cegarRule] with
  | .ok (some true) => true
  | _ => false

#guard
  let clashOnt := .classAssertion (.named (ex "Blocked")) (.named (ex "n1")) :: cegarBaseOnt
  match decideWithSWRLFast? clashOnt cegarNamedInds [cegarRule] with
  | .ok (some false) => true
  | _ => false

/-! ### 8. End-to-End Turtle Query, Realization, Materialization, and SWRL Justification -/

#guard
  let (c1, j1) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "ttl-senior-pos", toJson turtleSWRLDoc,
    toJson "ClassAssertion(ex:Senior ex:alice)"
  ])
  let (c2, j2) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "ttl-senior-neg", toJson turtleSWRLDoc,
    toJson "ClassAssertion(ex:Senior ex:bob)"
  ])
  c1 == 0 && jsonFieldStr j1 "verdict" == "ENTAILED" &&
  c2 == 0 && jsonFieldStr j2 "verdict" == "SENTENCE_INDEPENDENT"

-- Materialization to `.ofn` and `.ttl` includes inferred SWRL assertions, preserves SWRL rules,
-- and does not leak internal `owl:topObjectProperty` grounding axioms
#guard
  let (code, metaJson, rendered?) := OFNQuery.runMaterializeDocument "uncle-mat" uncleDoc [] false .ofn {}
  match rendered? with
  | some txt =>
    code == 0 && jsonFieldStr metaJson "verdict" == "MATERIALIZED" &&
    match parseDocument txt with
    | .ok matDoc =>
      matDoc.rules.length == 1 &&
      matDoc.ontology.contains (.objectAssertion (.named (ex "hasUncle")) (.named (ex "alice")) (.named (ex "charlie"))) &&
      !matDoc.ontology.any (fun
        | .subClassOf (.named c) _ => c == thing
        | _ => false)
    | .error _ => false
  | none => false

-- Justification for a SWRL-derived entailment surfaces the `DLSafeRule(...)` cleanly
#guard
  let (code, j) := OFNQuery.runExplainDocument "uncle-exp" uncleDoc
    (some "ObjectPropertyAssertion(ex:hasUncle ex:alice ex:charlie)") [] false (some 3)
  code == 0 && jsonFieldStr j "verdict" == "EXPLAINED" &&
  (j.compress.splitOn "DLSafeRule(").length ≥ 2

/-! ### 9. Extended Built-Ins, Multi-Rule Fixpoint Chaining, Data-Property Materialization, and Strict SWRL Typing -/

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#replace"
  [.string "foo-123 bar-456", .string "([a-z]+)-([0-9]+)", .string "$2:$1"] ==
  some (.string "123:foo 456:bar")

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#replace"
  [.string "cat dog bird", .string "cat|bird", .string "pet"] ==
  some (.string "pet dog pet")

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#pow"
  [.number 2, .number 10] == some (.number 1024)

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#roundHalfToEven"
  [.number (5 / 2)] == some (.number 2)

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#normalizeSpace"
  [.string "  alpha \t\n  beta  "] == some (.string "alpha beta")

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#translate"
  [.string "a-b-c", .string "abc-", .string "XYZ"] == some (.string "XYZ")

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#substringBefore"
  [.string "left:right", .string ":"] == some (.string "left")

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#substringAfter"
  [.string "left:right", .string ":"] == some (.string "right")

-- Reverse-ordered two-rule concrete chain with a data subproperty supplying the input value
private def chainedDataSWRLDoc : String := "
Prefix(ex:=<http://example.org/swrl#>)
Prefix(var:=<urn:swrl:var#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
Ontology(<http://example.org/swrl/chain>
  Declaration(DataProperty(ex:rawScore))
  Declaration(DataProperty(ex:score))
  Declaration(DataProperty(ex:scaled))
  Declaration(DataProperty(ex:finalScore))
  Declaration(NamedIndividual(ex:item1))
  SubDataPropertyOf(ex:rawScore ex:score)
  DataPropertyAssertion(ex:rawScore ex:item1 \"3\"^^xsd:integer)
  DLSafeRule(
    Body(
      DataPropertyAtom(ex:scaled Variable(var:x) Variable(var:m))
      BuiltInAtom(swrlb:add Variable(var:f) Variable(var:m) \"1\"^^xsd:integer)
    )
    Head(
      DataPropertyAtom(ex:finalScore Variable(var:x) Variable(var:f))
    )
  )
  DLSafeRule(
    Body(
      DataPropertyAtom(ex:score Variable(var:x) Variable(var:s))
      BuiltInAtom(swrlb:multiply Variable(var:m) Variable(var:s) \"2\"^^xsd:integer)
    )
    Head(
      DataPropertyAtom(ex:scaled Variable(var:x) Variable(var:m))
    )
  )
)
"

#guard
  let (c, j) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "chain-pos", toJson chainedDataSWRLDoc,
    toJson "DataPropertyAssertion(ex:finalScore ex:item1 \"7\"^^xsd:integer)"
  ])
  c == 0 && jsonFieldStr j "verdict" == "ENTAILED"

#guard
  let expectedFinal : Axiom :=
    .dataAssertion (ex "finalScore") (.named (ex "item1"))
      { lexical := "7", datatype := "http://www.w3.org/2001/XMLSchema#integer" }
  let (cOn, jOn, txtOn) := OFNQuery.runMaterializeDocument "chain-mat-on" chainedDataSWRLDoc [] false .ofn {}
  let (cOff, jOff, txtOff) := OFNQuery.runMaterializeDocument "chain-mat-off" chainedDataSWRLDoc [] false .ofn
    { includeDataPropertyAssertions := false }
  match txtOn, txtOff with
  | some sOn, some sOff =>
    cOn == 0 && jsonFieldStr jOn "verdict" == "MATERIALIZED" &&
    cOff == 0 && jsonFieldStr jOff "verdict" == "MATERIALIZED" &&
    match parseDocument sOn, parseDocument sOff with
    | .ok dOn, .ok dOff =>
      dOn.ontology.contains expectedFinal && !dOff.ontology.contains expectedFinal
    | _, _ => false
  | _, _ => false

-- The generated value feeds back through an OWL data subproperty axiom.
private def feedbackSWRLDoc (guard : String) : String := "
Prefix(ex:=<http://example.org/swrl#>)
Prefix(var:=<urn:swrl:var#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
Ontology(<http://example.org/swrl/feedback>
  Declaration(DataProperty(ex:value))
  Declaration(DataProperty(ex:next))
  Declaration(NamedIndividual(ex:item1))
  SubDataPropertyOf(ex:next ex:value)
  DataPropertyAssertion(ex:value ex:item1 \"1\"^^xsd:integer)
  DLSafeRule(
    Body(
      DataPropertyAtom(ex:value Variable(var:x) Variable(var:n))
      BuiltInAtom(swrlb:add Variable(var:m) Variable(var:n) \"1\"^^xsd:integer)
      " ++ guard ++ "
    )
    Head(DataPropertyAtom(ex:next Variable(var:x) Variable(var:m)))
  )
)
"

#guard
  let guard := "BuiltInAtom(swrlb:lessThan Variable(var:n) \"3\"^^xsd:integer)"
  let (code, result) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "finite-feedback", toJson (feedbackSWRLDoc guard),
    toJson "DataPropertyAssertion(ex:next ex:item1 \"3\"^^xsd:integer)"
  ])
  code == 0 && jsonFieldStr result "verdict" == "ENTAILED"

#guard
  let (code, result) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "growing-feedback", toJson (feedbackSWRLDoc ""),
    toJson "DataPropertyAssertion(ex:next ex:item1 \"3\"^^xsd:integer)"
  ])
  code == 2 && jsonFieldStr result "verdict" == "UNSUPPORTED" &&
    jsonFieldStr result "reason" ==
      "SWRL concrete-value grounding exceeded its candidate growth budget before reaching a fixpoint"

-- Strict OWL 2 DL typing rejects an undeclared entity appearing only inside a SWRL rule
private def undeclaredSWRLDoc : String := "
Prefix(ex:=<http://example.org/swrl#>)
Prefix(var:=<urn:swrl:var#>)
Ontology(<http://example.org/swrl/undecl>
  Declaration(Class(ex:A))
  Declaration(NamedIndividual(ex:i1))
  ClassAssertion(ex:A ex:i1)
  DLSafeRule(
    Body(ClassAtom(ex:A Variable(var:x)))
    Head(ClassAtom(ex:UndeclaredOnlyInRule Variable(var:x)))
  )
)
"

#guard
  match parseDocument undeclaredSWRLDoc with
  | .ok doc =>
    (StrictTyping.diagnoseStrictTypedOWL2DLWithRules doc.declarations doc.annotationAxioms doc.ontology doc.rules).isSome
  | .error _ => false

/-! ### 10. Nominal-Anchored Auxiliary-Guard Encoding on Larger ABoxes (O(|I|), Zero `topObjectProperty`) -/

private def binaryHeadRule : SWRLRule := {
  body := [
    .objectPropertyAtom (.named (ex "relA")) (.var (vIRI "e")) (.var (vIRI "d")),
    .classAtom (.named (ex "Marker")) (.var (vIRI "d"))
  ],
  head := [
    .objectPropertyAtom (.named (ex "relB")) (.var (vIRI "e")) (.var (vIRI "d"))
  ]
}

#guard
  let inds := (List.range 12).map fun k => ex s!"u{k}"
  let ont : Ontology := [
    .objectAssertion (.named (ex "relA")) (.named (ex "u0")) (.named (ex "u1")),
    .classAssertion (.named (ex "Marker")) (.named (ex "u1"))
  ]
  match lowerSWRLRulesGuardedWithProvenance ont inds [binaryHeadRule] with
  | .ok (some g, gAxs, prov) =>
    let ruleAxs := prov.map Prod.fst
    -- Linear in |I| (12 axioms, NOT 12² = 144), zero `owl:topObjectProperty`
    gAxs.length == 12 && ruleAxs.length == 12 &&
    !ruleAxs.any (fun ax => StrictTyping.axiomObjProps ax |>.contains topObjectProperty) &&
    -- Entails relB(u0, u1)
    let fullOnt := ont ++ gAxs ++ ruleAxs
    let negQuery := Axiom.negativeObjectAssertion (.named (ex "relB")) (.named (ex "u0")) (.named (ex "u1"))
    Classification.fastConsistencyCheck fullOnt == some true &&
    Classification.fastConsistencyCheck (negQuery :: fullOnt) == some false &&
    !SWRL.ontologyHasClass g ont
  | _ => false

/-! ### 11. Base-Inconsistency Fast-Path, Vacuous Pruning, Cycle-Breaking, & Grounding Budget -/

-- 11a. Base-inconsistent ontology with an expensive 6-variable SWRL rule over 20 individuals:
--      fast-path detects base inconsistency immediately without grounding 20^6 rules.
private def baseInconsistentMultiVarSWRLDoc : String := "
Prefix(ex:=<http://example.org/swrl#>)
Prefix(var:=<urn:swrl:var#>)
Ontology(<http://example.org/swrl/base-inconsistent>
  Declaration(Class(ex:A))
  Declaration(Class(ex:B))
  Declaration(ObjectProperty(ex:r))
  DisjointClasses(ex:A ex:B)
  ClassAssertion(ex:A ex:i0)
  ClassAssertion(ex:B ex:i0)
  ClassAssertion(ex:A ex:i1) ClassAssertion(ex:A ex:i2) ClassAssertion(ex:A ex:i3)
  ClassAssertion(ex:A ex:i4) ClassAssertion(ex:A ex:i5) ClassAssertion(ex:A ex:i6)
  ClassAssertion(ex:A ex:i7) ClassAssertion(ex:A ex:i8) ClassAssertion(ex:A ex:i9)
  ClassAssertion(ex:A ex:i10) ClassAssertion(ex:A ex:i11) ClassAssertion(ex:A ex:i12)
  ClassAssertion(ex:A ex:i13) ClassAssertion(ex:A ex:i14) ClassAssertion(ex:A ex:i15)
  ClassAssertion(ex:A ex:i16) ClassAssertion(ex:A ex:i17) ClassAssertion(ex:A ex:i18)
  ClassAssertion(ex:A ex:i19)
  DLSafeRule(
    Body(
      ObjectPropertyAtom(ex:r Variable(var:a) Variable(var:b))
      ObjectPropertyAtom(ex:r Variable(var:b) Variable(var:c))
      ObjectPropertyAtom(ex:r Variable(var:c) Variable(var:d))
      ObjectPropertyAtom(ex:r Variable(var:d) Variable(var:e))
      ObjectPropertyAtom(ex:r Variable(var:e) Variable(var:f))
      ObjectPropertyAtom(ex:r Variable(var:f) Variable(var:a))
    )
    Head(
      ObjectPropertyAtom(ex:r Variable(var:a) Variable(var:c))
      ObjectPropertyAtom(ex:r Variable(var:b) Variable(var:d))
      ObjectPropertyAtom(ex:r Variable(var:c) Variable(var:e))
    )
  )
)
"

#guard
  let (c1, j1) := OFNQuery.runClassifyDocument "swrl-base-inc" baseInconsistentMultiVarSWRLDoc [] false 2 true
  let (c2, j2) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "swrl-base-inc-q", toJson baseInconsistentMultiVarSWRLDoc,
    toJson "SubClassOf(ex:A ex:B)"
  ])
  c1 == 0 && jsonFieldStr j1 "verdict" == "INCONSISTENT_ONTOLOGY" &&
  c2 == 0 && jsonFieldStr j2 "verdict" == "INCONSISTENT_ONTOLOGY"

-- 11b. Vacuous-body pruning: `DifferentIndividuals(a, a)` prunes to `[]`, and
--      `DifferentIndividuals(?x, ?y)` over 3 individuals emits only 6 non-diagonal axioms.
#guard
  let vacRule : SWRLRule := {
    body := [
      .differentIndividualsAtom (.ind (.named (ex "a"))) (.ind (.named (ex "a"))),
      .objectPropertyAtom (.named (ex "r")) (.var (vIRI "x")) (.var (vIRI "y"))
    ],
    head := [.classAtom (.named (ex "C")) (.var (vIRI "x"))]
  }
  let inds := [ex "a", ex "b", ex "c"]
  let guardExpr := ClassExpr.named (ex "G")
  encodeDLSafeRuleWithGuard inds guardExpr vacRule == some []

#guard
  let diffRule : SWRLRule := {
    body := [
      .differentIndividualsAtom (.var (vIRI "x")) (.var (vIRI "y")),
      .objectPropertyAtom (.named (ex "r")) (.var (vIRI "x")) (.var (vIRI "y"))
    ],
    head := [.objectPropertyAtom (.named (ex "s")) (.var (vIRI "x")) (.var (vIRI "y"))]
  }
  let inds := [ex "a", ex "b", ex "c"]
  let guardExpr := ClassExpr.named (ex "G")
  match encodeDLSafeRuleWithGuard inds guardExpr diffRule with
  | some axs => axs.length == 3
  | none => false

-- 11c. Cycle-breaking variable selection picks the high-degree hub variable over trailing `z`.
#guard
  let hubRule : SWRLRule := {
    body := [
      .objectPropertyAtom (.named (ex "r")) (.var (vIRI "hub")) (.var (vIRI "y")),
      .objectPropertyAtom (.named (ex "r")) (.var (vIRI "hub")) (.var (vIRI "z")),
      .differentIndividualsAtom (.var (vIRI "hub")) (.var (vIRI "y")),
      .differentIndividualsAtom (.var (vIRI "hub")) (.var (vIRI "z"))
    ],
    head := [.objectPropertyAtom (.named (ex "s")) (.var (vIRI "hub")) (.var (vIRI "y"))]
  }
  pickGroundVar hubRule [vIRI "y", vIRI "hub", vIRI "z"] == some (vIRI "hub")

-- 11d. Grounding budget guard fails cleanly with `none` instead of hanging on blowup.
#guard
  let cliqueRule : SWRLRule := {
    body := [
      .objectPropertyAtom (.named (ex "r")) (.var (vIRI "x")) (.var (vIRI "y")),
      .objectPropertyAtom (.named (ex "r")) (.var (vIRI "y")) (.var (vIRI "z")),
      .objectPropertyAtom (.named (ex "r")) (.var (vIRI "z")) (.var (vIRI "x"))
    ],
    head := [
      .objectPropertyAtom (.named (ex "s")) (.var (vIRI "x")) (.var (vIRI "y")),
      .objectPropertyAtom (.named (ex "s")) (.var (vIRI "y")) (.var (vIRI "z"))
    ]
  }
  let inds := (List.range 20).map fun k => ex s!"u{k}"
  let guardExpr := ClassExpr.named (ex "G")
  (encodeDLSafeRuleWithGuard inds guardExpr cliqueRule (maxAxioms := 5)).isNone

/-! ### 12. Lazy CEGAR Classification for High-Arity Multi-Variable SWRL Rules -/

-- 12a. Consistent ontology with 30 individuals and a 4-variable cyclic SWRL rule
--      (30^4 = 810,000 groundings, exceeding the 20,000 eager budget):
--      `runClassifyDocument` automatically engages `classifyWithSWRLCEGAR` and certifies it.
private def cegarConsistentDoc : String :=
  let indDecls := String.intercalate "\n  " ((List.range 30).map fun k => s!"ClassAssertion(ex:Node ex:n{k})")
  s!"
Prefix(ex:=<http://example.org/cegar#>)
Prefix(var:=<urn:swrl:var#>)
Ontology(<http://example.org/cegar/consistent>
  Declaration(Class(ex:Node))
  Declaration(Class(ex:Special))
  Declaration(ObjectProperty(ex:r))
  Declaration(ObjectProperty(ex:s))
  SubClassOf(ex:Special ex:Node)
  {indDecls}
  ObjectPropertyAssertion(ex:r ex:n0 ex:n1)
  ObjectPropertyAssertion(ex:r ex:n1 ex:n2)
  ObjectPropertyAssertion(ex:r ex:n2 ex:n3)
  ObjectPropertyAssertion(ex:r ex:n3 ex:n0)
  DLSafeRule(
    Body(
      ObjectPropertyAtom(ex:r Variable(var:a) Variable(var:b))
      ObjectPropertyAtom(ex:r Variable(var:b) Variable(var:c))
      ObjectPropertyAtom(ex:r Variable(var:c) Variable(var:d))
      ObjectPropertyAtom(ex:r Variable(var:d) Variable(var:a))
    )
    Head(
      ObjectPropertyAtom(ex:s Variable(var:a) Variable(var:c))
      ObjectPropertyAtom(ex:s Variable(var:b) Variable(var:d))
    )
  )
)
"

#guard
  let (c, j) := OFNQuery.runClassifyDocument "cegar-consistent" cegarConsistentDoc [] false 2 true
  c == 0 && jsonFieldStr j "verdict" == "CLASSIFIED"

-- 12b. Base-consistent ontology made INCONSISTENT by a 4-variable cyclic SWRL rule
--      over 30 individuals (exceeding the 20,000 eager budget):
--      CEGAR lazily discovers the single violated 4-cycle and proves INCONSISTENT_ONTOLOGY.
private def cegarInconsistentDoc : String :=
  let indDecls := String.intercalate "\n  " ((List.range 30).map fun k => s!"ClassAssertion(ex:Node ex:n{k})")
  s!"
Prefix(ex:=<http://example.org/cegar#>)
Prefix(var:=<urn:swrl:var#>)
Ontology(<http://example.org/cegar/inconsistent>
  Declaration(Class(ex:Node))
  Declaration(Class(ex:Flagged))
  Declaration(Class(ex:Safe))
  Declaration(ObjectProperty(ex:r))
  Declaration(ObjectProperty(ex:s))
  DisjointClasses(ex:Flagged ex:Safe)
  {indDecls}
  ClassAssertion(ex:Safe ex:n0)
  ObjectPropertyAssertion(ex:r ex:n0 ex:n1)
  ObjectPropertyAssertion(ex:r ex:n1 ex:n2)
  ObjectPropertyAssertion(ex:r ex:n2 ex:n3)
  ObjectPropertyAssertion(ex:r ex:n3 ex:n0)
  DLSafeRule(
    Body(
      ObjectPropertyAtom(ex:r Variable(var:a) Variable(var:b))
      ObjectPropertyAtom(ex:r Variable(var:b) Variable(var:c))
      ObjectPropertyAtom(ex:r Variable(var:c) Variable(var:d))
      ObjectPropertyAtom(ex:r Variable(var:d) Variable(var:a))
    )
    Head(
      ClassAtom(ex:Flagged Variable(var:a))
      ObjectPropertyAtom(ex:s Variable(var:b) Variable(var:d))
    )
  )
)
"

#guard
  let (c, j) := OFNQuery.runClassifyDocument "cegar-inconsistent" cegarInconsistentDoc [] false 2 true
  c == 0 && jsonFieldStr j "verdict" == "INCONSISTENT_ONTOLOGY"

-- 12c. Lazy CEGAR discovers a new TBox subsumption (`Anchor ⊑ Target`) induced by a
--      4-variable cyclic SWRL rule over 30 individuals.
private def cegarSubsumptionDoc : String :=
  let indDecls := String.intercalate "\n  " ((List.range 30).map fun k => s!"ClassAssertion(ex:Node ex:n{k})")
  s!"
Prefix(ex:=<http://example.org/cegar#>)
Prefix(var:=<urn:swrl:var#>)
Ontology(<http://example.org/cegar/subsumption>
  Declaration(Class(ex:Node))
  Declaration(Class(ex:Anchor))
  Declaration(Class(ex:Target))
  Declaration(ObjectProperty(ex:r))
  Declaration(ObjectProperty(ex:s))
  EquivalentClasses(ex:Anchor ObjectOneOf(ex:n0))
  {indDecls}
  ObjectPropertyAssertion(ex:r ex:n0 ex:n1)
  ObjectPropertyAssertion(ex:r ex:n1 ex:n2)
  ObjectPropertyAssertion(ex:r ex:n2 ex:n3)
  ObjectPropertyAssertion(ex:r ex:n3 ex:n0)
  DLSafeRule(
    Body(
      ObjectPropertyAtom(ex:r Variable(var:a) Variable(var:b))
      ObjectPropertyAtom(ex:r Variable(var:b) Variable(var:c))
      ObjectPropertyAtom(ex:r Variable(var:c) Variable(var:d))
      ObjectPropertyAtom(ex:r Variable(var:d) Variable(var:a))
    )
    Head(
      ClassAtom(ex:Target Variable(var:a))
      ObjectPropertyAtom(ex:s Variable(var:b) Variable(var:d))
    )
  )
)
"

#guard
  match parseDocument cegarSubsumptionDoc with
  | .ok doc =>
    match Sabrina.OWL2.SWRL.classifyRulesCEGAR doc.ontology doc.declarations doc.rules 2 false with
    | some (h, _) =>
      h.consistent &&
      h.subsumptions.contains ("http://example.org/cegar#Anchor", "http://example.org/cegar#Target") &&
      !h.subsumptions.contains ("http://example.org/cegar#Target", "http://example.org/cegar#Anchor")
    | none => false
  | .error _ => false

/-! SQWRL queries (`sqwrl:select` and friends) are dropped before reasoning and counted
    in `ignored_sqwrl_queries`; ordinary rules in the same document are kept. -/
private def sqwrlDoc : String := "Prefix(:=<http://example.org/sqwrl#>)
Prefix(sqwrl:=<http://sqwrl.stanford.edu/ontologies/built-ins/3.4/sqwrl.owl#>)
Ontology(<http://example.org/sqwrl>
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(NamedIndividual(:a))
ClassAssertion(:A :a)
DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(BuiltInAtom(sqwrl:select Variable(:x)) ClassAtom(:B Variable(:x))))
DLSafeRule(Body(ClassAtom(:B Variable(:x))) Head(ClassAtom(:A Variable(:x))))
)
"

#guard
  match parseDocument sqwrlDoc with
  | .ok doc => (doc.rules.filter Sabrina.CLI.isSQWRLQuery).length == 1 &&
      (doc.rules.filter (!Sabrina.CLI.isSQWRLQuery ·)).length == 1
  | .error _ => false

#guard
  let (code, j) := OFNQuery.runClassifyDocument "sqwrl" sqwrlDoc [] false 2 true
  code == 0 &&
  (j.getObjValAs? String "verdict").toOption == some "CLASSIFIED" &&
  (j.getObjValAs? Nat "ignored_sqwrl_queries").toOption == some 1 &&
  (j.getObjValAs? Nat "swrl_rules").toOption == some 1

/-! SWRL profiles: SWRLTab meta built-ins are rejected by name under `dl-safe` and given
    the stratified semantics under `swrltab`; `bounded-successor` is classification-only. -/
#guard SWRLProfile.names.all fun n => (SWRLProfile.ofName? n).map (·.name) == some n
#guard DLProfile.names.all fun n => (DLProfile.ofName? n).map (·.name) == some n

private def swrltabDoc : String := "Prefix(:=<http://example.org/tab#>)
Prefix(abox:=<http://swrl.stanford.edu/ontologies/built-ins/3.3/abox.owl#>)
Prefix(tbox:=<http://swrl.stanford.edu/ontologies/built-ins/3.3/tbox.owl#>)
Ontology(<http://example.org/tab>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D)) Declaration(Class(:Q))
Declaration(ObjectProperty(:r))
Declaration(NamedIndividual(:x)) Declaration(NamedIndividual(:y)) Declaration(NamedIndividual(:z)) Declaration(NamedIndividual(:w))
SubClassOf(:B :A)
ClassAssertion(:B :x) ClassAssertion(:A :y) ObjectPropertyAssertion(:r :x :y)
ClassAssertion(:C :z) ClassAssertion(:D :w) ObjectPropertyAssertion(:r :z :w)
DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:e1) Variable(:e2)) BuiltInAtom(abox:hasClass Variable(:e1) Variable(:H1)) BuiltInAtom(abox:hasClass Variable(:e2) Variable(:H2)) BuiltInAtom(tbox:isSubClassOf Variable(:H1) Variable(:H2))) Head(ClassAtom(:Q Variable(:e1))))
)
"

private def jsonStrContains (j : Json) (key sub : String) : Bool :=
  match j.getObjValAs? String key with
  | .ok v => (v.splitOn sub).length > 1
  | .error _ => false

#guard
  let (code, j) := OFNQuery.runClassifyDocument "tab" swrltabDoc [] false 2 true (swrlProfile := .dlSafe)
  code == 2 && jsonStrContains j "reason" "needs the swrltab SWRL profile"

#guard
  let (code, _, out?) := OFNQuery.runMaterializeDocument "tab" swrltabDoc [] false .ofn {} 2 {} .swrltab
  code == 0 &&
  match out? with
  | some txt =>
    (txt.splitOn "ClassAssertion(<http://example.org/tab#Q> <http://example.org/tab#x>)").length > 1 &&
    (txt.splitOn "ClassAssertion(<http://example.org/tab#Q> <http://example.org/tab#z>)").length == 1
  | none => false

#guard
  let (code, j) := OFNQuery.runClassifyDocument "tab" swrltabDoc [] false 2 true (swrlProfile := .swrltab)
  code == 0 && (j.getObjValAs? Nat "swrltab_meta_rules").toOption == some 1

#guard
  let (code, j, _) := OFNQuery.runMaterializeDocument "tab" swrltabDoc [] false .ofn {} 2 {} .boundedSuccessor
  code == 2 && jsonStrContains j "reason" "needs the swrltab SWRL profile"

/-! ### `lean_verified` follows the hypotheses of the theorems -/

private def labelDoc (range rule : String) : String := s!"
Prefix(:=<http://ex.org/>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/o>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(DataProperty(:d))
  Declaration(NamedIndividual(:i)) Declaration(NamedIndividual(:j))
  SubClassOf(:A DataSomeValuesFrom(:d {range}))
  ClassAssertion(:A :i)
  {rule}
)"

private def labelRule : String :=
  "DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:B Variable(:x))))"

private def isVerified (j : Json) : Option Bool := (j.getObjValAs? Bool "lean_verified").toOption

private def classifyLabel (range rule : String) (summary : Bool := false) : Option Bool :=
  let (code, j) := OFNQuery.runClassifyDocument "label" (labelDoc range rule) [] false 2 summary
  if code == 0 then isVerified j else none

private def requestLabel (range rule : String) (query : List String) : Option Bool :=
  let (code, j) := OFNQuery.run (Json.arr (#[toJson OFNQuery.requestFormat, toJson "label",
    toJson (labelDoc range rule)] ++ (query.map toJson).toArray))
  if code == 0 then isVerified j else none

-- With `owl:real`, a datatype definition or `owl:topDataProperty` next to rules on an exact
-- grounding: proved (`satisfiableWithRules_real_iff_ground`).
#guard classifyLabel "owl:real" labelRule == some true
#guard requestLabel "owl:real" labelRule [] == some true
#guard requestLabel "owl:real" labelRule ["ClassAssertion(:B :i)"] == some true
private def teenDef : String :=
  "Declaration(Datatype(:Teen)) DatatypeDefinition(:Teen DatatypeRestriction(xsd:integer xsd:minInclusive \"13\"^^xsd:integer xsd:maxInclusive \"19\"^^xsd:integer)) "
#guard classifyLabel ":Teen" (teenDef ++ labelRule) == some true
#guard requestLabel ":Teen" (teenDef ++ labelRule) ["ClassAssertion(:B :i)"] == some true
#guard classifyLabel "xsd:integer" ("SubDataPropertyOf(owl:topDataProperty :d) " ++ labelRule) == some true
-- Rules on a real-free ontology, and `owl:real` without rules.
#guard classifyLabel "xsd:integer" labelRule == some true
#guard requestLabel "xsd:integer" labelRule [] == some true
#guard requestLabel "xsd:integer" labelRule ["ClassAssertion(:B :i)"] == some true
#guard classifyLabel "owl:real" "" == some true

private def elLabelDoc : String :=
  "Prefix(:=<http://ex.org/>) Ontology(<http://ex.org/o> SubClassOf(:A :B) SubClassOf(:B :C))"

-- Both the compact summary and the full classification are proved.
#guard isVerified (OFNQuery.runClassifyDocument "el" elLabelDoc [] false 2 true).2 == some true
#guard isVerified (OFNQuery.runClassifyDocument "el" elLabelDoc [] false 2 false).2 == some true

/-! ### C.1 Symbolic Data Variables in SWRL Rules (Data-Value CEGAR + Tier-2 Roll-Up) -/

private def c1CheckEntailed (id ofn q : String) : Bool :=
  let (code, j) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson id, toJson ofn, toJson q
  ])
  code == 0 &&
  jsonFieldStr j "verdict" == "ENTAILED" &&
  (j.getObjValAs? Bool "lean_verified").toOption == some true &&
  (j.getObjValAs? Bool "real_semantics_certified").toOption == some true &&
  (j.getObjValAs? Bool "swrl_grounding_exact").toOption == some true

private def c1Prefixes : String := "
Prefix(:=<http://ex.org/>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
"

-- Join on a forced data value
#guard c1CheckEntailed "c1-join" (c1Prefixes ++ "Ontology(<http://ex.org/o>
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive \"5\"^^xsd:integer xsd:maxInclusive \"5\"^^xsd:integer)))
  ClassAssertion(:A :a)
  DataPropertyAssertion(:q :a \"5\"^^xsd:integer)
  DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v)) DataPropertyAtom(:q Variable(:x) Variable(:v))) Head(ClassAtom(:Hit Variable(:x))))
)") "ClassAssertion(:Hit :a)"

-- Head copy of a forced data value
#guard c1CheckEntailed "c1-head-copy" (c1Prefixes ++ "Ontology(<http://ex.org/o>
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive \"5\"^^xsd:integer xsd:maxInclusive \"5\"^^xsd:integer)))
  ClassAssertion(:A :a)
  DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v))) Head(DataPropertyAtom(:copy Variable(:x) Variable(:v))))
)") "ClassAssertion(DataSomeValuesFrom(:copy DatatypeRestriction(xsd:integer xsd:minInclusive \"5\"^^xsd:integer)) :a)"

-- Arithmetic on a forced data value
#guard c1CheckEntailed "c1-arith" (c1Prefixes ++ "Ontology(<http://ex.org/o>
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive \"5\"^^xsd:integer xsd:maxInclusive \"5\"^^xsd:integer)))
  ClassAssertion(:A :a)
  DataPropertyAssertion(:q :a \"6\"^^xsd:integer)
  DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v)) DataPropertyAtom(:q Variable(:x) Variable(:w)) BuiltInAtom(swrlb:add Variable(:w) Variable(:v) \"1\"^^xsd:integer)) Head(ClassAtom(:Hit Variable(:x))))
)") "ClassAssertion(:Hit :a)"

-- Dense-range two-variable comparison (Tier 2 per-instance roll-up)
#guard c1CheckEntailed "c1-dense-two-var" (c1Prefixes ++ "Ontology(<http://ex.org/o>
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive \"5\"^^xsd:integer)))
  ClassAssertion(:A :a)
  DataPropertyAssertion(:q :a \"3\"^^xsd:integer)
  DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v)) DataPropertyAtom(:q Variable(:x) Variable(:w)) BuiltInAtom(swrlb:greaterThan Variable(:v) Variable(:w))) Head(ClassAtom(:Hit Variable(:x))))
)") "ClassAssertion(:Hit :a)"

/-! ### A.3 Certified Incremental OWL 2 RL + SWRL DRed Engine -/

#guard
  let tbox : Ontology := [
    .inverseObjectProperties (.named (ex "hasParent")) (.named (ex "hasChild")),
    .transitiveObjectProperty (.named (ex "ancestor")),
    .subObjectProperty (.named (ex "hasParent")) (.named (ex "ancestor")),
    .functionalObjectProperty (.named (ex "hasMother")),
    .subClassOf (.named (ex "Parent")) (.objectAll (.named (ex "hasChild")) (.named (ex "Child"))),
    .disjointClasses [.named (ex "Child"), .named (ex "Robot")]
  ]
  let rule : SWRLRule := {
    body := [
      .objectPropertyAtom (.named (ex "ancestor")) (.var (vIRI "x")) (.var (vIRI "y")),
      .classAtom (.named (ex "Child")) (.var (vIRI "x"))
    ],
    head := [.classAtom (.named (ex "Descendant")) (.var (vIRI "x"))]
  }
  let c := IncrementalRL.compileRL tbox [rule]
  let st0 := IncrementalRL.RLDRedState.init c
  let (st1, _) := st0.assertFact 1 (.obj (ex "hasParent") (ex "a") (ex "b"))
  let (st2, _) := st1.assertFact 2 (.obj (ex "hasParent") (ex "b") (ex "c"))
  let (st3, _) := st2.assertFact 3 (.cls (ex "Parent") (ex "b"))
  -- Inverse: hasChild(b, a); ObjectAllValuesFrom: Child(a); Transitive: ancestor(a, c); SWRL: Descendant(a)
  let ok1 := (st3.queryFact (.obj (ex "hasChild") (ex "b") (ex "a"))).isSome &&
             (st3.queryFact (.cls (ex "Child") (ex "a"))).isSome &&
             (st3.queryFact (.obj (ex "ancestor") (ex "a") (ex "c"))).isSome &&
             (st3.queryFact (.cls (ex "Descendant") (ex "a"))).isSome &&
             st3.checkClash.isNone
  -- Functional merge + SameAs congruence + DisjointClasses clash
  let (st4, _) := st3.assertFact 4 (.obj (ex "hasMother") (ex "x") (ex "a"))
  let (st5, _) := st4.assertFact 5 (.obj (ex "hasMother") (ex "x") (ex "a2"))
  let (st6, _) := st5.assertFact 6 (.cls (ex "Robot") (ex "a2"))
  let ok2 := (st6.queryFact (.sameAs (ex "a") (ex "a2"))).isSome &&
             (st6.queryFact (.cls (ex "Child") (ex "a2"))).isSome &&
             st6.checkClash.isSome
  -- DRed retracting fact 6 clears the clash while keeping Child(a2) and Descendant(a)
  let (st7, _, _) := st6.retractId 6
  let ok3 := st7.checkClash.isNone &&
             (st7.queryFact (.cls (ex "Child") (ex "a2"))).isSome &&
             (st7.queryFact (.cls (ex "Descendant") (ex "a"))).isSome
  ok1 && ok2 && ok3

/-! ### Conclusion ontologies: several axioms about shared anonymous individuals -/

private def conclusionQuery (premise conclusion : List String) : String × Bool :=
  let doc := fun (axs : List String) => "Prefix(:=<http://ex.org/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/o>
" ++ "\n".intercalate axs ++ ")"
  let (_, j) := OFNQuery.run (Json.arr #[toJson OFNQuery.requestFormat, toJson "concl",
    toJson (doc premise), toJson (doc conclusion)])
  (jsonFieldStr j "verdict", (j.getObjValAs? Bool "lean_verified").toOption.getD false)

private def treePremise : List String :=
  ["ObjectPropertyAssertion(:r :a :b)", "ClassAssertion(:B :b)", "ClassAssertion(:C :a)"]

-- A tree is rolled up into one class assertion, with a verified answer both ways
#guard conclusionQuery treePremise
  ["ObjectPropertyAssertion(:r _:x _:y)", "ClassAssertion(:B _:y)", "ClassAssertion(:C _:x)"] ==
  ("ENTAILED", true)
#guard conclusionQuery treePremise
  ["ObjectPropertyAssertion(:r _:x _:y)", "ClassAssertion(:B _:x)"] == ("SENTENCE_INDEPENDENT", true)
#guard conclusionQuery ["ObjectPropertyRange(:r :A)", "DisjointClasses(:A :B)", "ClassAssertion(:A :a)"]
  ["ObjectPropertyAssertion(:r _:x _:y)", "ClassAssertion(:B _:y)"] == ("REFUTED", true)

-- A cycle is not a tree
#guard (conclusionQuery treePremise ["ObjectPropertyAssertion(:r _:x _:y)",
  "ObjectPropertyAssertion(:r _:y _:z)", "ObjectPropertyAssertion(:r _:z _:x)"]).1 == "UNSUPPORTED"

-- Rules apply to the named individuals of the whole conclusion in every group: `:c` satisfies the
-- first axiom, although only the second one names it
#guard conclusionQuery
  ["DLSafeRule(Body(ClassAtom(owl:Thing Variable(:x))) Head(ClassAtom(:A Variable(:x))))"]
  ["ClassAssertion(:A _:x)", "ClassAssertion(owl:Thing :c)"] == ("ENTAILED", true)

-- Queries about anonymous individuals with rules, both ways
private def anonymousQuery (premise : List String) (q : String) : String × Bool :=
  let (_, j) := OFNQuery.run (Json.arr #[toJson OFNQuery.requestFormat, toJson "o",
    toJson ("Prefix(:=<http://ex.org/>)\nOntology(<http://ex.org/o>\n" ++
      "\n".intercalate (premise ++
        ["DLSafeRule(Body(ClassAtom(:B Variable(:x))) Head(ClassAtom(:A Variable(:x))))"]) ++ ")"),
    toJson q])
  (jsonFieldStr j "verdict", (j.getObjValAs? Bool "lean_verified").toOption.getD false)

#guard anonymousQuery ["ClassAssertion(:B :b)"] "ClassAssertion(:A _:x)" == ("ENTAILED", true)
#guard anonymousQuery ["ClassAssertion(:B _:b)", "ClassAssertion(:C :c)"] "ClassAssertion(:A _:x)" ==
  ("SENTENCE_INDEPENDENT", true)
#guard anonymousQuery ["ClassAssertion(:B :b)", "DisjointClasses(:A :C)", "SubClassOf(:C :B)",
  "ObjectPropertyDomain(:r :A)", "SubClassOf(:A ObjectAllValuesFrom(:r :C))",
  "SubClassOf(:D ObjectSomeValuesFrom(:r :A))"] "ClassAssertion(:D _:x)" == ("REFUTED", true)

/-! ### Rules that read data values nobody asserted -/

private def openDoc (axs : List String) : String := "Prefix(:=<http://ex.org/>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
Ontology(<http://ex.org/o>
Declaration(Class(:Adult))
SubClassOf(:Person DataSomeValuesFrom(:age DatatypeRestriction(xsd:integer xsd:minInclusive \"18\"^^xsd:integer)))
" ++ "\n".intercalate axs ++ ")"

private def adultRule : String :=
  "DLSafeRule(Body(DataPropertyAtom(:age Variable(:x) Variable(:v)) BuiltInAtom(swrlb:greaterThanOrEqual Variable(:v) \"18\"^^xsd:integer)) Head(ClassAtom(:Adult Variable(:x))))"
private def copyRule : String :=
  "DLSafeRule(Body(DataPropertyAtom(:age Variable(:x) Variable(:v))) Head(DataPropertyAtom(:size Variable(:x) Variable(:v))))"
private def sameAgeRule : String :=
  "DLSafeRule(Body(DataPropertyAtom(:age Variable(:x) Variable(:v)) DataPropertyAtom(:age Variable(:y) Variable(:v))) Head(ObjectPropertyAtom(:knows Variable(:x) Variable(:y))))"
private def olderRule : String :=
  "DLSafeRule(Body(DataPropertyAtom(:age Variable(:x) Variable(:v)) DataPropertyAtom(:age Variable(:y) Variable(:w)) BuiltInAtom(swrlb:greaterThan Variable(:v) Variable(:w))) Head(ObjectPropertyAtom(:older Variable(:x) Variable(:y))))"

/-- Verdict, `lean_verified`, and whether the materialized document contains `needle`. -/
private def openAnswers (axs : List String) (needle : String) :
    (String × Bool) × (String × Bool) × Bool :=
  let lv := fun (j : Json) => (jsonFieldStr j "verdict", (j.getObjValAs? Bool "lean_verified").toOption.getD false)
  let (_, c) := OFNQuery.runClassifyDocument "o" (openDoc axs) [] false
  let (_, m, out?) := OFNQuery.runMaterializeDocument "o" (openDoc axs) [] false .ofn
  (lv c, lv m, ((out?.getD "").splitOn needle).length > 1)

private def openTypes (axs : List String) : Option (Bool × List (List IRI)) :=
  match RDF.StreamingXML.resolveImportClosureAutoFast (openDoc axs) [] false with
  | .ok c => (OpenServices.openRealize c.ontology c.declarations c.rules).map fun r =>
      (r.consistent, r.entries.map (·.allTypes))
  | .error _ => none

-- `:a` has some age, at least 18, so it is an adult whatever the age is
#guard openAnswers ["ClassAssertion(:Person :a)", adultRule] "ClassAssertion(<http://ex.org/Adult>" ==
  (("CLASSIFIED", true), ("MATERIALIZED", true), true)
#guard (openTypes ["ClassAssertion(:Person :a)", adultRule]).map (·.2.map List.length) == some [2]
-- Rules are DL-safe: they say nothing of unnamed persons, so `Person ⊑ Adult` does not follow
#guard (OFNQuery.runClassifyDocument "o" (openDoc ["ClassAssertion(:Person :a)", adultRule]) [] false).2.compress
  |>.splitOn "[\"http://ex.org/Person\",\"http://ex.org/Adult\"]]" |>.length |> (· == 1)
-- A copied value keeps its range
#guard openAnswers ["ClassAssertion(:Person :a)", copyRule,
    "SubClassOf(DataSomeValuesFrom(:size xsd:integer) :Big)"] "ClassAssertion(<http://ex.org/Big>" ==
  (("CLASSIFIED", true), ("MATERIALIZED", true), true)
-- An unknown age equals itself
#guard openAnswers ["ClassAssertion(:Person :a)", "ClassAssertion(:Person :b)",
    "FunctionalDataProperty(:age)", olderRule, sameAgeRule]
    "ObjectPropertyAssertion(<http://ex.org/knows> <http://ex.org/b> <http://ex.org/b>)" ==
  (("CLASSIFIED", true), ("MATERIALIZED", true), true)
-- Refutations that no single value shows: the copied age is at least 18 and at most 10; `:a` is at
-- least 18, `:b` at most 10, and `:a` is not older
#guard (openAnswers ["ClassAssertion(:Person :a)", copyRule,
    "SubClassOf(owl:Thing DataAllValuesFrom(:size DatatypeRestriction(xsd:integer xsd:maxInclusive \"10\"^^xsd:integer)))"] "").1 ==
  ("INCONSISTENT_ONTOLOGY", true)
#guard (openAnswers ["ClassAssertion(:Person :a)", olderRule,
    "ClassAssertion(DataSomeValuesFrom(:age DatatypeRestriction(xsd:integer xsd:maxInclusive \"10\"^^xsd:integer)) :b)",
    "NegativeObjectPropertyAssertion(:older :a :b)"] "").1 == ("INCONSISTENT_ONTOLOGY", true)

/-! ### Property assertions completed from a model (`AssertionFill`)

The step starts from nothing written, so every entailed assertion must come from it. -/

private def filled (doc : String) : Option (List (String × String × String) × Bool) :=
  let short := fun (i : IRI) => i.replace "http://ex.org/" ""
  match RDF.StreamingXML.resolveImportClosureAutoFast doc [] false with
  | .ok c =>
    let d := AssertionFill.complete (Sabrina.CLI.ruleInds c) c.ontology c.declarations c.rules {} []
    some (d.1.filterMap fun
      | .objectAssertion (.named r) (.named a) (.named b) => some (short r, short a, short b)
      | .dataAssertion p (.named a) l => some (short p, short a, l.lexical)
      | _ => none, d.2)
  | .error _ => none

private def sameFacts (x : Option (List (String × String × String) × Bool))
    (y : List (String × String × String)) : Bool :=
  match x with
  | some (l, true) => l.length == y.length && y.all l.contains
  | _ => false

-- The only integer strictly between 4 and 6 is entailed though no literal names it; the string that
-- `:a` must have for `:q` is not determined
#guard sameFacts (filled (openDoc ["ClassAssertion(:A :a)", "SubClassOf(:A DataSomeValuesFrom(:q xsd:string))",
  "SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minExclusive \"4\"^^xsd:integer xsd:maxExclusive \"6\"^^xsd:integer)))"]))
  [("p", "a", "5")]
-- `:a` is related to `:b` or to `:c`, whichever a model picks; the entailed edges are told apart
#guard sameFacts (filled (openDoc ["ClassAssertion(ObjectSomeValuesFrom(:r ObjectOneOf(:b :c)) :a)",
  "SubObjectPropertyOf(:s :t)", "ObjectPropertyAssertion(:s :b :c)", "ClassAssertion(ObjectHasValue(:s :b) :c)"]))
  [("t", "b", "c"), ("s", "c", "b"), ("t", "c", "b")]
-- A rule copies the determined age, not the one that is only bounded
#guard sameFacts (filled (openDoc ["ClassAssertion(:Person :a)", copyRule,
  "ClassAssertion(DataHasValue(:age \"20\"^^xsd:integer) :b)"]))
  [("age", "b", "20"), ("size", "b", "20")]
-- The answer says that all are written, and is proved
#guard match OFNQuery.runMaterializeDocument "o" (openDoc ["ClassAssertion(:Person :a)",
    "ClassAssertion(:Person :b)", olderRule, sameAgeRule, copyRule]) [] false .ofn with
  | (_, j, _) => (j.getObjValAs? Bool "assertions_complete").toOption == some true &&
      (j.getObjValAs? Bool "lean_verified").toOption == some true

/-! ### Arithmetic and order on values nobody asserted (`symDecide`) -/

/-- The integers at least (`"min"`) or at most (`"max"`) `n`. -/
private def bound (side n : String) : String :=
  s!"DatatypeRestriction(xsd:integer xsd:{side}Inclusive \"{n}\"^^xsd:integer)"
private def hasSome (p range : String) (x : String := "a") : String :=
  s!"ClassAssertion(DataSomeValuesFrom(:{p} {range}) :{x})"
/-- `p(x, v) ∧ q(x, w) ∧ builtin → head`. -/
private def twoValueRule (builtin head : String) : String :=
  s!"DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v)) DataPropertyAtom(:q Variable(:x) Variable(:w)) BuiltInAtom(swrlb:{builtin})) Head({head}))"
private def sizeRule (op : String) : String :=
  twoValueRule (op ++ " Variable(:s) Variable(:v) Variable(:w)")
    "DataPropertyAtom(:size Variable(:x) Variable(:s))"
private def bigFrom (n : String) : String :=
  s!"SubClassOf(DataSomeValuesFrom(:size {bound "min" n}) :Big)"
private def ageRule (builtin : String) : String :=
  s!"DLSafeRule(Body(DataPropertyAtom(:age Variable(:x) Variable(:v)) BuiltInAtom(swrlb:{builtin})) Head(DataPropertyAtom(:size Variable(:x) Variable(:w))))"

/-! ### Datatype definitions and rules that read values nobody asserted (`unfoldRuled`) -/

section DefinedDatatypes

private def defs : List String := [teenDef,
  "Declaration(Datatype(:Old)) DatatypeDefinition(:Old DataComplementOf(:Teen))"]
private def teenRule (head : String) : String :=
  "DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v)) DataPropertyAtom(:q Variable(:x) Variable(:w)) DataRangeAtom(:Teen Variable(:v)) BuiltInAtom(swrlb:lessThan Variable(:v) Variable(:w))) Head(" ++ head ++ "))"
private def verdictOf (axs : List String) (query : List String) : Option (String × Bool) :=
  let (_, j) := OFNQuery.run (Json.arr (#[toJson OFNQuery.requestFormat, toJson "defs",
    toJson (openDoc (defs ++ axs))] ++ (query.map toJson).toArray))
  return ((← (j.getObjValAs? String "verdict").toOption), (← isVerified j))
private def teenAndOlder : List String := [hasSome "p" ":Teen", hasSome "q" (bound "min" "30")]

-- A defined range in the ontology and in a rule atom
#guard verdictOf (teenRule "ClassAtom(:T Variable(:x))" :: teenAndOlder) [] ==
  some ("SATISFIABLE", true)
#guard verdictOf (teenRule "ClassAtom(:T Variable(:x))" :: teenAndOlder) ["ClassAssertion(:T :a)"] ==
  some ("ENTAILED", true)
-- The query may name a defined datatype
#guard verdictOf (teenRule "ClassAtom(:T Variable(:x))" :: teenAndOlder)
  ["ClassAssertion(DataSomeValuesFrom(:q :Old) :a)"] == some ("ENTAILED", true)
#guard verdictOf (teenRule "ClassAtom(owl:Nothing Variable(:x))" :: teenAndOlder) [] ==
  some ("INCONSISTENT_ONTOLOGY", true)
-- Two teens need not be ordered
#guard verdictOf [hasSome "p" ":Teen", hasSome "q" ":Teen", teenRule "ClassAtom(:T Variable(:x))"]
  ["ClassAssertion(:T :a)"] == some ("SENTENCE_INDEPENDENT", true)
-- `owl:real` values nobody asserted, compared by a rule: undecided, and said so
#guard verdictOf [hasSome "p" "owl:real", hasSome "q" "owl:real",
  twoValueRule "lessThan Variable(:v) Variable(:w)" "ClassAtom(:T Variable(:x))"]
  ["ClassAssertion(:T :a)"] == some ("UNKNOWN", false)

end DefinedDatatypes

/-- The case search on `axs`: `some true` for a model, `some false` for a refutation. -/
private def openSat (axs : List String) : Option Bool :=
  match RDF.StreamingXML.resolveImportClosureAutoFast (openDoc axs) [] false with
  | .ok c => match SWRL.openDecide c.ontology (Sabrina.CLI.ruleInds c) c.rules with
    | .sat _ _ => some true
    | .unsat => some false
    | .unknown => none
  | .error _ => none

/-- Whether `:a` is `:Big` in every model: `some false` when a model denies it. -/
private def bigA (axs : List String) : Option Bool :=
  (openSat ("ClassAssertion(ObjectComplementOf(:Big) :a)" :: axs)).map (!·)

-- One more than an age of at least 18 is at least 19, and may be less than 20
private def nextAge : String := ageRule "add Variable(:w) Variable(:v) \"1\"^^xsd:integer"
#guard bigA ["ClassAssertion(:Person :a)", bigFrom "19", nextAge] == some true
#guard bigA ["ClassAssertion(:Person :a)", bigFrom "20", nextAge] == some false
#guard bigA ["ClassAssertion(:Person :a)", bigFrom "36",
  ageRule "multiply Variable(:w) Variable(:v) \"2\"^^xsd:integer"] == some true
-- Sums, differences and products of two unknown values
#guard bigA [hasSome "p" (bound "min" "3"), hasSome "q" (bound "min" "4"), sizeRule "add", bigFrom "7"] == some true
#guard bigA [hasSome "p" (bound "min" "3"), hasSome "q" (bound "min" "4"), sizeRule "add", bigFrom "8"] == some false
#guard bigA [hasSome "p" (bound "min" "10"), hasSome "q" (bound "max" "3"), sizeRule "subtract", bigFrom "7"] == some true
#guard bigA [hasSome "p" (bound "min" "3"), hasSome "q" (bound "min" "4"), sizeRule "multiply", bigFrom "12"] == some true
#guard bigA [hasSome "p" (bound "min" "3"), hasSome "q" (bound "min" "4"), sizeRule "multiply", bigFrom "13"] == some false
#guard bigA [hasSome "age" (bound "max" "-5"), ageRule "abs Variable(:w) Variable(:v)", bigFrom "5"] == some true
-- Of two values one is greater, or they are equal: numbers and strings
private def orderCases (range : String) (ops : List String) : List String :=
  [hasSome "p" range, hasSome "q" range] ++
    ops.map fun op => twoValueRule (op ++ " Variable(:v) Variable(:w)") "ClassAtom(:Big Variable(:x))"
#guard bigA (orderCases "xsd:integer" ["greaterThan", "lessThan", "equal"]) == some true
#guard bigA (orderCases "xsd:string" ["greaterThan", "lessThan", "equal"]) == some true
#guard bigA (orderCases "xsd:integer" ["greaterThan", "lessThan"]) == some false
#guard bigA (orderCases "xsd:string" ["greaterThan", "lessThan"]) == some false
-- A functional value cannot be its own successor
private def squareRule : String :=
  "DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v)) BuiltInAtom(swrlb:multiply Variable(:w) Variable(:v) Variable(:v))) Head(DataPropertyAtom(:size Variable(:x) Variable(:w))))"
#guard openSat [hasSome "p" "xsd:integer", "FunctionalDataProperty(:p)",
  "DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v)) BuiltInAtom(swrlb:add Variable(:w) Variable(:v) \"1\"^^xsd:integer)) Head(DataPropertyAtom(:p Variable(:x) Variable(:w))))"] == some false
-- A square is not negative
#guard openSat [hasSome "p" "xsd:integer", squareRule, s!"DataPropertyRange(:size {bound "max" "-1"})"] == some false
#guard openSat [hasSome "p" "xsd:integer", squareRule, "DataPropertyRange(:size DataOneOf(\"4\"^^xsd:integer))"] == some true

/-! Sub-data-properties under rules that compare or compute with two values -/

private def subData (axs : List String) : Option Bool :=
  match RDF.StreamingXML.resolveImportClosureAutoFast
      (openDoc ("DataPropertyDomain(:p ObjectOneOf(:a))" :: axs)) [] false with
  | .ok c => SWRL.subDataRuleCheck c.ontology c.rules (Sabrina.CLI.ruleInds c)
      "http://ex.org/p" "http://ex.org/r"
  | .error _ => none
private def greaterRule : String :=
  twoValueRule "greaterThan Variable(:v) Variable(:w)" "DataPropertyAtom(:r Variable(:x) Variable(:v))"
private def addRule : String :=
  twoValueRule "add Variable(:v) Variable(:v) Variable(:w)" "DataPropertyAtom(:r Variable(:x) Variable(:v))"

#guard subData [greaterRule, hasSome "q" (bound "max" "0"), s!"DataPropertyRange(:p {bound "min" "1"})"] == some true
#guard subData [greaterRule, hasSome "q" (bound "max" "0"), s!"DataPropertyRange(:p {bound "min" "0"})"] == some false
#guard subData [addRule, hasSome "q" (bound "max" "0"), "DataPropertyRange(:p xsd:integer)",
  s!"DataPropertyRange(:q {bound "min" "0"})"] == some true
#guard subData [addRule, hasSome "q" (bound "max" "1"), "DataPropertyRange(:p xsd:integer)",
  s!"DataPropertyRange(:q {bound "min" "0"})"] == some false

-- A list numbered by a rule: only the first number is certain, and each item has some number. The
-- search must follow the rule from there, not go through the numbers of the second item
private def numbered (last : String) : List String :=
  ["DataPropertyRange(:index xsd:positiveInteger)", "SubClassOf(:Item DataExactCardinality(1 :index))",
    "SubClassOf(:First DataHasValue(:index \"1\"^^xsd:integer))", "ClassAssertion(:First :i1)",
    "ClassAssertion(:Item :i1)", "ClassAssertion(:Item :i2)", "ClassAssertion(:Item :i3)",
    "ClassAssertion(:Item :i4)", "ObjectPropertyAssertion(:next :i1 :i2)",
    "ObjectPropertyAssertion(:next :i2 :i3)", "ObjectPropertyAssertion(:next :i3 :i4)",
    s!"ClassAssertion(DataHasValue(:index \"{last}\"^^xsd:integer) :i4)",
    "DLSafeRule(Body(ObjectPropertyAtom(:next Variable(:x) Variable(:y)) DataPropertyAtom(:index Variable(:x) Variable(:v)) BuiltInAtom(swrlb:add Variable(:w) Variable(:v) \"1\"^^xsd:integer)) Head(DataPropertyAtom(:index Variable(:y) Variable(:w))))"]
#guard openSat (numbered "4") == some true
#guard openSat (numbered "5") == some false

/-! Classification between the classifications with and without individuals, where a datatype is not
in OWL 2: one reading of it gives models, never an inconsistency or a subsumption -/

/-- Whether the route finds the document consistent, `:A` below `:B`, and `:B` below `:A`. -/
private def between (axs : List String) : Option (Bool × Bool × Bool) :=
  match RDF.StreamingXML.resolveImportClosureAutoFast (openDoc axs) [] false with
  | .ok c =>
    let (a, b) := ("http://ex.org/A", "http://ex.org/B")
    (SWRL.classifyBetweenRuntime c.ontology [] c.rules 2 true {} .dlSafe [a, b]).map fun h =>
      (h.consistent, h.subsumptions.contains (a, b), h.subsumptions.contains (b, a))
  | .error _ => none
private def bigRule : String := "DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:Big Variable(:x))))"

#guard between ["DataPropertyRange(:d xsd:date)", "ClassAssertion(:A :a)", "SubClassOf(:A :B)",
  "SubClassOf(:B DataSomeValuesFrom(:d xsd:date))", bigRule] == some (true, true, false)
#guard between ["DataPropertyRange(:d rdfs:Literal)", "ClassAssertion(:A :a)", "SubClassOf(:A :B)",
  "SubClassOf(:B DataSomeValuesFrom(:d rdfs:Literal))", bigRule] == some (true, true, false)
#guard between ["ClassAssertion(:A :a)", "SubClassOf(:A :B)", "SubClassOf(:B DataSomeValuesFrom(:d :Teen))",
  "DatatypeDefinition(:Teen DataOneOf(\"13\"^^xsd:integer))", bigRule] == some (true, true, false)
-- `:B` is below `:A` only if every literal is a date
#guard between ["EquivalentClasses(:A DataSomeValuesFrom(:d xsd:date))", "ClassAssertion(:A :a)",
  "EquivalentClasses(:B DataSomeValuesFrom(:d rdfs:Literal))", bigRule] == none
-- Inconsistent only if every literal is a date
#guard between ["ClassAssertion(DataSomeValuesFrom(:d DataComplementOf(xsd:date)) :a)", bigRule] == none

-- The pairs in question may exclude each other although each has a model: they are asked by halves
private def onlyAlone (_ : Bool) (extra : List Axiom) : Option Bool :=
  some ([("A", ["B"]), ("A", ["C"]), ("D", ["E"])].any fun g => extra == [SWRL.besideWitness "x" g])

#guard SWRL.refuteGaps onlyAlone "x" 5 true [("A", ["B", "C"]), ("D", ["E"])]
#guard !SWRL.refuteGaps onlyAlone "x" 6 true [("A", ["B", "C"]), ("D", ["E", "F"])]
#guard !SWRL.refuteGaps (fun _ _ => none) "x" 5 true [("A", ["B", "C"]), ("D", ["E"])]

-- Materialization writes what the search proves, with both completeness labels
#guard match OFNQuery.runMaterializeDocument "o" (openDoc ["Declaration(Class(:Big))",
    "ClassAssertion(:Person :a)", bigFrom "19", nextAge]) [] false .ofn with
  | (_, j, some out) => (out.splitOn "ClassAssertion(<http://ex.org/Big> <http://ex.org/a>)").length == 2 &&
      ["lean_verified", "core_complete", "assertions_complete"].all fun k =>
        (j.getObjValAs? Bool k).toOption == some true
  | _ => false

/-! ### Names that only rules use

None of the classes, properties and individuals asked for is declared or used in an axiom. -/

/-- Whether a proved and complete materialization of `axs` writes every line of `needles`. -/
private def writes (axs needles : List String) : Bool :=
  match OFNQuery.runMaterializeDocument "o" (openDoc axs) [] false .ofn with
  | (_, j, some out) => needles.all (fun n => (out.splitOn n).length > 1) &&
      ["lean_verified", "core_complete", "assertions_complete"].all fun k =>
        (j.getObjValAs? Bool k).toOption == some true
  | _ => false

#guard writes (orderCases "xsd:integer" ["greaterThan", "lessThan", "equal"])
  ["ClassAssertion(<http://ex.org/Big> <http://ex.org/a>)"]
#guard writes ["DataPropertyDomain(:p ObjectOneOf(:a))", greaterRule, hasSome "q" (bound "max" "0"),
    s!"DataPropertyRange(:p {bound "min" "1"})"]
  ["SubDataPropertyOf(<http://ex.org/p> <http://ex.org/r>)"]
private def ruleNames : List String := ["ClassAssertion(:C :c)",
  "DLSafeRule(Body(ClassAtom(:C Variable(:x))) Head(ClassAtom(:New :b) ObjectPropertyAtom(:rel Variable(:x) :b)))"]
#guard writes ruleNames ["ClassAssertion(<http://ex.org/New> <http://ex.org/b>)",
  "ObjectPropertyAssertion(<http://ex.org/rel> <http://ex.org/c> <http://ex.org/b>)"]
#guard match OFNQuery.runRealize (Json.arr #[toJson OFNQuery.realizeFormat, toJson "o",
    toJson (openDoc ruleNames)]) with
  | (_, j) => (j.getObjValAs? Bool "lean_verified").toOption == some true &&
      (j.compress.splitOn "http://ex.org/New").length > 1 && (j.compress.splitOn "http://ex.org/b").length > 1

/-! ### No negative answer from an inexact grounding

No integer has the square 2, but the search only knows linear consequences of a product: it must not
answer, and neither may the grounding, which knows no value of `:p`. -/

private def undecidedDoc : String := openDoc [hasSome "p" "xsd:integer", squareRule,
  "DataPropertyRange(:size DataOneOf(\"2\"^^xsd:integer))",
  "SubClassOf(DataSomeValuesFrom(:size xsd:integer) :Big)"]

private def label (j : Json) : String × Option Bool :=
  (jsonFieldStr j "verdict", (j.getObjValAs? Bool "lean_verified").toOption)

private def ask (query : List String) : String × Option Bool :=
  label (OFNQuery.run (Json.arr (#[toJson OFNQuery.requestFormat, toJson "o", toJson undecidedDoc] ++
    (query.map toJson).toArray))).2

#guard ask [] == ("UNKNOWN", some false)
#guard label (OFNQuery.runRealize (Json.arr #[toJson OFNQuery.realizeFormat, toJson "o",
  toJson undecidedDoc])).2 == ("UNKNOWN", some false)

-- The query `ClassAssertion(:Big :a)` itself searches for long; the rule that decides its answer:
-- what the grounding entails holds, what it does not entail is no answer
#guard match RDF.StreamingXML.resolveImportClosureAutoFast undecidedDoc [] false with
  | .ok c =>
    let answered := fun (consistent : Bool) (v : Sabrina.ALC.InclusionVerdict) =>
      match settleQuery .dlSafe consistent
          (⟨v, .no⟩ : QueryAnswer c (.classAssertion (.named (ex "Big")) (.named (ex "a")))) "" with
      | .answered _ _ => true
      | _ => false
    answered false .entailed && answered false .inconsistent && answered true .refuted &&
      !answered false .refuted && !answered true .independent
  | .error _ => false

/-! ### Sessions: answers are about the active document -/

/-- The verdicts and labels of a session that loads `axs` and then runs `cmds`. -/
private def session (doc : String) (cmds : List (List (String × String))) :
    List (String × Option Bool) :=
  let line := fun (fields : List (String × String)) =>
    (Json.mkObj (fields.map fun (k, v) => (k, toJson v))).compress
  ((SessionMain.replies (line [("cmd", "load_tbox"), ("ofn", doc)] :: cmds.map line)).drop 1).filterMap
    fun j => if (j.getObjVal? "verdict").toOption.isSome then some (label j) else none

private def nothingDoc : String := "Prefix(:=<http://ex.org/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/o>
DLSafeRule(Body(ClassAtom(owl:Thing Variable(:x))) Head(ClassAtom(owl:Nothing Variable(:x)))))"

-- The rule refutes every named individual; without one the document is consistent again
#guard session nothingDoc [[("cmd", "assert"), ("id", "f"), ("ofn", "ClassAssertion(:C :a)")],
    [("cmd", "check_consistency")], [("cmd", "retract"), ("id", "f")], [("cmd", "check_consistency")],
    [("cmd", "query"), ("ofn", "SubClassOf(:C :D)")]] ==
  [("INCONSISTENT_ONTOLOGY", some true), ("SATISFIABLE", some true), ("SENTENCE_INDEPENDENT", some true)]

private def elSessionDoc : String := "Prefix(:=<http://ex.org/>) Ontology(<http://ex.org/o>
SubClassOf(:A :B) SubClassOf(ObjectSomeValuesFrom(:r :B) :C) DisjointClasses(:B :D))"

-- The live EL engine follows assertions and retractions
#guard session elSessionDoc [[("cmd", "assert"), ("id", "f"), ("ofn", "ClassAssertion(:A :b)")],
    [("cmd", "assert"), ("id", "g"), ("ofn", "ObjectPropertyAssertion(:r :a :b)")],
    [("cmd", "query"), ("ofn", "ClassAssertion(:C :a)")], [("cmd", "query"), ("ofn", "ClassAssertion(:D :b)")],
    [("cmd", "query"), ("ofn", "ClassAssertion(:D :a)")], [("cmd", "retract"), ("id", "f")],
    [("cmd", "query"), ("ofn", "ClassAssertion(:C :a)")], [("cmd", "check_consistency")]] ==
  [("ENTAILED", some true), ("REFUTED", some true), ("SENTENCE_INDEPENDENT", some true),
    ("SENTENCE_INDEPENDENT", some true), ("SATISFIABLE", some true)]

-- The halves of an equivalence can hold one by one and not together
#guard label (OFNQuery.run (Json.arr #[toJson OFNQuery.requestFormat, toJson "o",
    toJson "Prefix(:=<http://ex.org/>) Ontology(<http://ex.org/o>
ClassAssertion(ObjectUnionOf(ObjectIntersectionOf(:A ObjectComplementOf(:B)) ObjectIntersectionOf(:B ObjectComplementOf(:A))) :a))",
    toJson "EquivalentClasses(:A :B)"])).2 == ("REFUTED", some true)

end SabrinaTests.SWRLTests
