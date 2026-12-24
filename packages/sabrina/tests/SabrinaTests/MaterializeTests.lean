import Sabrina.Services.ABox.Materialize
import Sabrina.Services.ABox.ABoxAbstraction
import Sabrina.Services.ABox.SWRLMaterialize
import Sabrina.Services.Rules.SWRLReduction.RuleClassify
import Sabrina.Calculi.Tableau.SROIQD.Termination.ExtendedQueryDecision
import Sabrina.Frontend.IO.RDF.TurtleParser
import Sabrina.Frontend.IO.RDF.XMLParser
import Proofs.Services.ABox.Materialize
import Proofs.Services.ABox.ABoxAbstraction
import Proofs.Services.ABox.SWRLMaterialize
import Proofs.Services.Rules.SWRLReduction.FastQuery
import Proofs.Services.Rules.SWRLBoundedAdmission
import Proofs.Strategy.Pipeline.Runtime
import Proofs.Calculi.Tableau.SROIQD.Termination.ExtendedQueryDecision
import Proofs.Frontend.IO.RDF.Graph
import Proofs.Semantics.Data.Datatypes.Extended

/-! End-to-end regression tests for `Sabrina.OWL2.Materialize` and
    `Sabrina.OWL2.RDF.Serialize`:
    - Class hierarchy (`SubClassOf`, `EquivalentClasses`, unsatisfiable classes)
    - Object property hierarchy (`SubObjectPropertyOf`)
    - Individual class & object-property realization (`ClassAssertion`, `ObjectPropertyAssertion`)
    - Individual equality inference (`SameIndividual` via `FunctionalObjectProperty`)
    - Full round-trip serialization & strict re-parsing in `.ofn`, `.ttl`, and `.owl` (RDF/XML). -/

namespace SabrinaTests.MaterializeTests

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF
open Sabrina.OWL2.RDF.OWLMapping
open Sabrina.OWL2.Materialize

private def ex : String := "http://example.org/ont#"

private def sampleDecls : List EntityDecl := [
  ⟨.cls, ex ++ "Dog"⟩,
  ⟨.cls, ex ++ "Canine"⟩,
  ⟨.cls, ex ++ "Mammal"⟩,
  ⟨.cls, ex ++ "Animal"⟩,
  ⟨.cls, ex ++ "Impossible"⟩,
  ⟨.objectProperty, ex ++ "hasBrother"⟩,
  ⟨.objectProperty, ex ++ "hasSibling"⟩,
  ⟨.objectProperty, ex ++ "ancestorOf"⟩,
  ⟨.objectProperty, ex ++ "hasMother"⟩,
  ⟨.namedIndividual, ex ++ "fido"⟩,
  ⟨.namedIndividual, ex ++ "alice"⟩,
  ⟨.namedIndividual, ex ++ "bob"⟩,
  ⟨.namedIndividual, ex ++ "carol"⟩,
  ⟨.namedIndividual, ex ++ "m1"⟩,
  ⟨.namedIndividual, ex ++ "m2"⟩
]

private def sampleAnnots : List AnnotationAxiom := [
  .assertion rdfsLabel (.iri (ex ++ "Dog")) (.literal ⟨"Domestic Dog@en", rdfPlainLiteral⟩)
]

private def sampleOnt : Ontology := [
  -- Class hierarchy + equivalence + unsatisfiable class
  .subClassOf (.named (ex ++ "Dog")) (.named (ex ++ "Mammal")),
  .subClassOf (.named (ex ++ "Mammal")) (.named (ex ++ "Animal")),
  .subClassOf (.named (ex ++ "Canine")) (.named (ex ++ "Dog")),
  .subClassOf (.named (ex ++ "Dog")) (.named (ex ++ "Canine")),
  .subClassOf (.named (ex ++ "Impossible"))
    (.intersection (.named (ex ++ "Dog")) (.complement (.named (ex ++ "Dog")))),
  -- Property hierarchy + transitivity + functionality
  .subObjectProperty (.named (ex ++ "hasBrother")) (.named (ex ++ "hasSibling")),
  .transitiveObjectProperty (.named (ex ++ "ancestorOf")),
  .functionalObjectProperty (.named (ex ++ "hasMother")),
  -- ABox facts
  .classAssertion (.named (ex ++ "Dog")) (.named (ex ++ "fido")),
  .objectAssertion (.named (ex ++ "hasBrother")) (.named (ex ++ "alice")) (.named (ex ++ "bob")),
  .objectAssertion (.named (ex ++ "ancestorOf")) (.named (ex ++ "alice")) (.named (ex ++ "bob")),
  .objectAssertion (.named (ex ++ "ancestorOf")) (.named (ex ++ "bob")) (.named (ex ++ "carol")),
  .objectAssertion (.named (ex ++ "hasMother")) (.named (ex ++ "alice")) (.named (ex ++ "m1")),
  .objectAssertion (.named (ex ++ "hasMother")) (.named (ex ++ "alice")) (.named (ex ++ "m2"))
]

private def allOpts : MaterializeOptions := {
  includeAllSubClass := true
  includeAllTypes := true
}

-- 1. Materialization computes class, property, assertion, unsatisfiable, and SameIndividual inferences
#guard
  match materializeOntologyRuntime sampleOnt sampleDecls allOpts with
  | some res =>
    res.consistent &&
    res.inferredAxioms.contains (.subClassOf (.named (ex ++ "Dog")) (.named (ex ++ "Animal"))) &&
    res.inferredAxioms.contains (.subClassOf (.named (ex ++ "Impossible")) (.named nothing)) &&
    res.inferredAxioms.contains (.classAssertion (.named (ex ++ "Animal")) (.named (ex ++ "fido"))) &&
    res.inferredAxioms.contains (.objectAssertion (.named (ex ++ "hasSibling")) (.named (ex ++ "alice")) (.named (ex ++ "bob"))) &&
    res.inferredAxioms.contains (.objectAssertion (.named (ex ++ "ancestorOf")) (.named (ex ++ "alice")) (.named (ex ++ "carol"))) &&
    (res.inferredAxioms.contains (.sameIndividuals [.named (ex ++ "m1"), .named (ex ++ "m2")]) ||
     res.inferredAxioms.contains (.sameIndividuals [.named (ex ++ "m2"), .named (ex ++ "m1")]))
  | none => false

-- 2. Round-trip materialized `.ofn` document preserves declarations, annotations, asserted & inferred axioms
#guard
  match materializeOntologyRuntime sampleOnt sampleDecls allOpts with
  | some res =>
    let txt := (renderMaterialized .ofn sampleDecls sampleAnnots res.materializedOntology
      [("ex", ex)] (some "http://example.org/ont") (some "http://example.org/ont/v1")).toOption.getD ""
    match parseDocument txt with
    | .ok doc =>
      doc.ontologyIRI == some "http://example.org/ont" &&
      doc.versionIRI == some "http://example.org/ont/v1" &&
      doc.declarations.length == sampleDecls.length &&
      doc.annotationAxioms.length == 1 &&
      doc.ontology.contains (.subClassOf (.named (ex ++ "Dog")) (.named (ex ++ "Animal"))) &&
      doc.ontology.contains (.classAssertion (.named (ex ++ "Animal")) (.named (ex ++ "fido"))) &&
      doc.ontology.contains (.objectAssertion (.named (ex ++ "ancestorOf")) (.named (ex ++ "alice")) (.named (ex ++ "carol")))
    | .error _ => false
  | none => false

-- 3. Round-trip materialized `.ttl` (Turtle 1.1) passes strict W3C RDF mapping with zero unconsumed triples
#guard
  match materializeOntologyRuntime sampleOnt sampleDecls allOpts with
  | some res =>
    let ttl := (renderMaterialized .ttl sampleDecls sampleAnnots res.materializedOntology
      [("ex", ex)] (some "http://example.org/ont") (some "http://example.org/ont/v1")).toOption.getD ""
    match Turtle.parseTurtle ttl with
    | .ok g =>
      match mapRDFGraph "d0" g true with
      | .ok doc =>
        doc.ontologyIRI == some "http://example.org/ont" &&
        doc.versionIRI == some "http://example.org/ont/v1" &&
        doc.ontology.contains (.subClassOf (.named (ex ++ "Dog")) (.named (ex ++ "Animal"))) &&
        doc.ontology.contains (.classAssertion (.named (ex ++ "Animal")) (.named (ex ++ "fido"))) &&
        doc.ontology.contains (.objectAssertion (.named (ex ++ "ancestorOf")) (.named (ex ++ "alice")) (.named (ex ++ "carol")))
      | .error _ => false
    | .error _ => false
  | none => false

-- 4. Round-trip materialized `.owl` (RDF/XML 1.1) passes strict W3C RDF mapping with zero unconsumed triples
#guard
  match materializeOntologyRuntime sampleOnt sampleDecls allOpts with
  | some res =>
    let xml := (renderMaterialized .rdfxml sampleDecls sampleAnnots res.materializedOntology
      [("ex", ex)] (some "http://example.org/ont") (some "http://example.org/ont/v1")).toOption.getD ""
    match XML.parseRDFXML xml with
    | .ok g =>
      match mapRDFGraph "d0" g true with
      | .ok doc =>
        doc.ontologyIRI == some "http://example.org/ont" &&
        doc.versionIRI == some "http://example.org/ont/v1" &&
        doc.ontology.contains (.subClassOf (.named (ex ++ "Dog")) (.named (ex ++ "Animal"))) &&
        doc.ontology.contains (.classAssertion (.named (ex ++ "Animal")) (.named (ex ++ "fido"))) &&
        doc.ontology.contains (.objectAssertion (.named (ex ++ "ancestorOf")) (.named (ex ++ "alice")) (.named (ex ++ "carol")))
      | .error _ => false
    | .error _ => false
  | none => false

-- 5. Inconsistent ontology is reported as inconsistent rather than producing spurious inferences
#guard
  let badOnt : Ontology := [
    .disjointClasses [.named (ex ++ "A"), .named (ex ++ "B")],
    .classAssertion (.named (ex ++ "A")) (.named (ex ++ "x")),
    .classAssertion (.named (ex ++ "B")) (.named (ex ++ "x"))
  ]
  match materializeOntologyRuntime badOnt with
  | some res => !res.consistent && res.inferredAxioms.isEmpty
  | none => false

/-! ### ABox Abstraction & Lazy Refinement Tests -/

-- 6. Equivalent individuals collapse to a single summary node with exact realization & materialization
#guard
  let absOnt : Ontology := [
    .subClassOf (.named (ex ++ "Dog")) (.named (ex ++ "Mammal")),
    .subClassOf (.named (ex ++ "Mammal")) (.named (ex ++ "Animal")),
    .objectPropertyDomain (.named (ex ++ "owns")) (.named (ex ++ "Owner")),
    .subObjectProperty (.named (ex ++ "owns")) (.named (ex ++ "has")),
    .classAssertion (.named (ex ++ "Dog")) (.named (ex ++ "d1")),
    .classAssertion (.named (ex ++ "Dog")) (.named (ex ++ "d2")),
    .classAssertion (.named (ex ++ "Dog")) (.named (ex ++ "d3")),
    .classAssertion (.named (ex ++ "Dog")) (.named (ex ++ "d4")),
    .objectAssertion (.named (ex ++ "owns")) (.named (ex ++ "p1")) (.named (ex ++ "d1")),
    .objectAssertion (.named (ex ++ "owns")) (.named (ex ++ "p2")) (.named (ex ++ "d2")),
    .objectAssertion (.named (ex ++ "owns")) (.named (ex ++ "p3")) (.named (ex ++ "d3")),
    .objectAssertion (.named (ex ++ "owns")) (.named (ex ++ "p4")) (.named (ex ++ "d4"))
  ]
  let part := ABoxAbstraction.buildInitialSummary absOnt [] []
  let compressed := part.namedInds.length == 8 && part.summaryInds.length == 2
  let realOK := match ABoxAbstraction.realizeWithAbstractionRuntime absOnt [] 1 none {} 0 6 with
    | some r =>
      r.consistent && r.entries.length == 8 &&
      (r.entries.all fun e =>
        if e.individual.endsWith "d1" || e.individual.endsWith "d2" ||
           e.individual.endsWith "d3" || e.individual.endsWith "d4" then
          e.allTypes.contains (ex ++ "Animal") && e.allTypes.contains (ex ++ "Mammal")
        else
          e.allTypes.contains (ex ++ "Owner"))
    | none => false
  let matOK := match ABoxAbstraction.materializeWithAbstractionRuntime absOnt [] allOpts 1 none {} 0 6 with
    | some m =>
      m.consistent && m.assertionsComplete &&
      m.inferredAxioms.contains (.classAssertion (.named (ex ++ "Animal")) (.named (ex ++ "d4"))) &&
      m.inferredAxioms.contains (.classAssertion (.named (ex ++ "Owner")) (.named (ex ++ "p3"))) &&
      m.inferredAxioms.contains (.objectAssertion (.named (ex ++ "has")) (.named (ex ++ "p2")) (.named (ex ++ "d2")))
    | none => false
  compressed && realOK && matOK

-- 7. Spurious clash on merged individuals (functional property + disjoint classes) triggers lazy refinement
#guard
  let clashOnt : Ontology := [
    .functionalObjectProperty (.named (ex ++ "f")),
    .disjointClasses [.named (ex ++ "Cat"), .named (ex ++ "Dog")],
    .subClassOf (.named (ex ++ "Dog")) (.named (ex ++ "Animal")),
    .subClassOf (.named (ex ++ "Cat")) (.named (ex ++ "Animal")),
    -- p1..p4 all have identical initial signature (asserted P, outgoing f),
    -- so they merge into 1 summary node, causing a spurious clash on f(p_rep, d1) + f(p_rep, c1)!
    .classAssertion (.named (ex ++ "P")) (.named (ex ++ "p1")),
    .classAssertion (.named (ex ++ "P")) (.named (ex ++ "p2")),
    .classAssertion (.named (ex ++ "P")) (.named (ex ++ "p3")),
    .classAssertion (.named (ex ++ "P")) (.named (ex ++ "p4")),
    .classAssertion (.named (ex ++ "Dog")) (.named (ex ++ "d1")),
    .classAssertion (.named (ex ++ "Dog")) (.named (ex ++ "d2")),
    .classAssertion (.named (ex ++ "Cat")) (.named (ex ++ "c1")),
    .classAssertion (.named (ex ++ "Cat")) (.named (ex ++ "c2")),
    .objectAssertion (.named (ex ++ "f")) (.named (ex ++ "p1")) (.named (ex ++ "d1")),
    .objectAssertion (.named (ex ++ "f")) (.named (ex ++ "p2")) (.named (ex ++ "d2")),
    .objectAssertion (.named (ex ++ "f")) (.named (ex ++ "p3")) (.named (ex ++ "c1")),
    .objectAssertion (.named (ex ++ "f")) (.named (ex ++ "p4")) (.named (ex ++ "c2"))
  ]
  match ABoxAbstraction.realizeWithAbstractionRuntime clashOnt [] 1 none {} 0 6 with
  | some r =>
    r.consistent && r.entries.length == 8 &&
    (r.entries.any fun e => e.individual == ex ++ "d1" && e.allTypes.contains (ex ++ "Animal")) &&
    (r.entries.any fun e => e.individual == ex ++ "c1" && e.allTypes.contains (ex ++ "Animal"))
  | none => false

-- 8. Genuine inconsistency is never masked as consistent (returns `none` for fallback)
#guard
  let genuineBad : Ontology := [
    .disjointClasses [.named (ex ++ "A"), .named (ex ++ "B")],
    .classAssertion (.named (ex ++ "A")) (.named (ex ++ "x1")),
    .classAssertion (.named (ex ++ "B")) (.named (ex ++ "x1")),
    .classAssertion (.named (ex ++ "A")) (.named (ex ++ "x2")),
    .classAssertion (.named (ex ++ "A")) (.named (ex ++ "x3")),
    .classAssertion (.named (ex ++ "A")) (.named (ex ++ "x4"))
  ]
  (ABoxAbstraction.realizeWithAbstractionRuntime genuineBad [] 1 none {} 0 6).isNone

-- 9. SWRL rule constants are pinned by `buildInitialSummary` and pass `checkSummaryValid`
#guard
  let swrlRule : SWRL.SWRLRule := {
    body := [.classAtom (.named (ex ++ "A")) (.var "x"),
             .objectPropertyAtom (.named (ex ++ "r")) (.var "x") (.ind (.named (ex ++ "constInd")))]
    head := [.classAtom (.named (ex ++ "B")) (.var "x")]
  }
  let ont : Ontology := [
    .classAssertion (.named (ex ++ "A")) (.named (ex ++ "i1")),
    .classAssertion (.named (ex ++ "A")) (.named (ex ++ "i2")),
    .classAssertion (.named (ex ++ "A")) (.named (ex ++ "i3")),
    .classAssertion (.named (ex ++ "A")) (.named (ex ++ "constInd"))
  ]
  let part := ABoxAbstraction.buildInitialSummary ont [] [swrlRule]
  ABoxAbstraction.checkSummaryValid part.apply ont [swrlRule] &&
  part.apply (ex ++ "constInd") == ex ++ "constInd" &&
  part.summaryInds.length == 2

private def ageRule : SWRL.SWRLRule := {
  body := [
    .dataPropertyAtom (ex ++ "age") (.var "x") (.var "a"),
    .builtinAtom (SWRL.swrlb "greaterThan") [.var "a", .lit ⟨"17", Datatypes.xsd "integer"⟩]]
  head := [.classAtom (.named (ex ++ "Adult")) (.var "x")]
}

private def ageOnt : Ontology := [
  .subClassOf (.named (ex ++ "Adult")) (.named (ex ++ "Person")),
  .subObjectProperty (.named (ex ++ "owns")) (.named (ex ++ "has"))] ++
  ([("p1", "5"), ("p2", "5"), ("p3", "20"), ("p4", "20"), ("p5", "20")].flatMap fun (p, n) => [
    .dataAssertion (ex ++ "age") (.named (ex ++ p)) ⟨n, Datatypes.xsd "integer"⟩,
    .objectAssertion (.named (ex ++ "owns")) (.named (ex ++ p)) (.named (ex ++ "d_" ++ p))])

-- 9b. Abstraction before lowering: the summary route answers with a data-variable rule, realization
--     gives exact types, direct types and signature, and materialization the rule's consequences
#guard
  match lowerForServices ageOnt [] [ageRule] with
  | .ok (L, _, g?, bounded) =>
    let types (n : String) (r : Classification.RealizationResult) :=
      (r.entries.find? (·.individual == ex ++ n)).map fun e =>
        (e.allTypes.contains (ex ++ "Adult"), e.allTypes.contains (ex ++ "Person"),
          e.directTypes == [ex ++ "Adult"])
    let realOK := match realizeLowered ageOnt [] [ageRule] L g? false bounded 1 {} 0 with
      | some r => r.consistent && r.entries.length == 10 &&
          types "p1" r == some (false, false, false) && types "p4" r == some (true, true, true)
      | none => false
    let matOK := match materializeRuleSummary ageOnt [] [ageRule] L g? false bounded allOpts 1 {} 0 with
      | some m => m.consistent &&
          m.inferredAxioms.contains (.classAssertion (.named (ex ++ "Adult")) (.named (ex ++ "p4"))) &&
          !m.inferredAxioms.contains (.classAssertion (.named (ex ++ "Adult")) (.named (ex ++ "p1"))) &&
          m.inferredAxioms.contains (.objectAssertion (.named (ex ++ "has")) (.named (ex ++ "p2"))
            (.named (ex ++ "d_p2")))
      | none => false
    !bounded && loweringExact ageOnt [ageRule] g? bounded && realOK && matOK
  | .error _ => false

-- 9c. `loweredTransfers` rejects axioms that mention the guard class
#guard
  let g := "urn:guard"
  let ax := Axiom.classAssertion (.named g) (.named (ex ++ "a"))
  !loweredTransfers (some g) false ax && loweredTransfers none false ax

/-! ### Real-Semantics Transfer & Unrestricted SWRL Classification Tests -/

-- 10. `Ontology.realWider` and `queryWiderCertified` cover `owl:real` + `owl:topDataProperty` + `owl:bottomDataProperty`
#guard
  let topRealOnt : Ontology := [
    .subClassOf (.named (ex ++ "A"))
      (.dataSome topDataProperty (.restriction Datatypes.owlReal
        [⟨Datatypes.xsd "minInclusive", ⟨"1", Datatypes.xsd "integer"⟩⟩])),
    .subClassOf (.dataSome topDataProperty (.datatype Datatypes.owlReal)) (.named (ex ++ "B")),
    .subClassOf (.dataSome bottomDataProperty (.datatype Datatypes.owlReal)) (.named (ex ++ "C")),
    .classAssertion (.named (ex ++ "A")) (.named (ex ++ "a"))
  ]
  let q := Axiom.subClassOf (.named (ex ++ "A"))
    (.union (.named (ex ++ "B")) (.objectSome (.named (ex ++ "r")) (.named (ex ++ "A"))))
  topRealOnt.realWider &&
  SROIQD.Termination.ExtendedQuery.queryWiderCertified topRealOnt q

-- 11. Unrestricted SWRL `--classify` (`classifyWithRulesV ... none`) returns `verified = true`
--     both for pure real-free rules and for `swrlb:greaterThan` rules whose lowering uses `owl:real`
#guard
  let ont : Ontology := [
    .subClassOf (.named (ex ++ "Person"))
      (.dataSome (ex ++ "age") (.restriction (Datatypes.xsd "integer")
        [⟨Datatypes.xsd "minInclusive", ⟨"30", Datatypes.xsd "integer"⟩⟩])),
    .classAssertion (.named (ex ++ "Person")) (.named (ex ++ "bob"))
  ]
  let decls : List EntityDecl := [
    ⟨.cls, ex ++ "Person"⟩, ⟨.cls, ex ++ "Adult"⟩,
    ⟨.dataProperty, ex ++ "age"⟩, ⟨.namedIndividual, ex ++ "bob"⟩
  ]
  let rule : SWRL.SWRLRule := {
    body := [
      .classAtom (.named (ex ++ "Person")) (.var "x"),
      .dataPropertyAtom (ex ++ "age") (.var "x") (.var "a"),
      .builtinAtom (SWRL.swrlb "greaterThan") [.var "a", .lit ⟨"18", Datatypes.xsd "integer"⟩]
    ]
    head := [.classAtom (.named (ex ++ "Adult")) (.var "x")]
  }
  match SWRL.classifyWithRulesV ont decls [rule] 1 false {} .dlSafe none with
  | .ok (h, _, true) =>
    h.consistent && h.classes.contains (ex ++ "Person") && h.classes.contains (ex ++ "Adult")
  | _ => false

-- 12. Unconditional `realDatatypeMap` transfer covers every rule-free ontology, even outside `realWider`
example (o q : Ontology) :
    (Satisfiable Datatypes.datatypeMap o ↔ Satisfiable Datatypes.realDatatypeMap o) ∧
    (Entails Datatypes.datatypeMap o q ↔ Entails Datatypes.realDatatypeMap o q) ∧
    Classification.RealAgree o :=
  ⟨satisfiable_real_iff_all o, entails_real_iff_all o q, Classification.RealAgree.universal o⟩

#guard
  let customRealOnt : Ontology := [
    .subClassOf (.named (ex ++ "A"))
      (.dataSome (ex ++ "v") (.restriction Datatypes.owlReal
        [⟨Datatypes.xsd "minInclusive", ⟨"1", Datatypes.xsd "integer"⟩⟩])),
    .subClassOf (.named (ex ++ "A")) (.named (ex ++ "B")),
    .dataAssertion (ex ++ "tag") (.named (ex ++ "a")) ⟨"raw", ex ++ "MyCustomType"⟩,
    .classAssertion (.named (ex ++ "A")) (.named (ex ++ "a"))
  ]
  -- `customRealOnt` is outside both `realFree` and `realWider`, yet `satisfiable_real_iff_all`,
  -- `entails_real_iff_all`, `RealAgree.universal`, and `materializeOntologyRuntime_sound_all` apply unconditionally.
  !customRealOnt.realFree && !customRealOnt.realWider

-- Issue #1: like `SubClassOf`, only direct `SubObjectPropertyOf` axioms are written unless the
-- full closure is asked for (`--all-inferred`). Equivalent properties keep their pairs.
private def subProp (r s : String) : Axiom := .subObjectProperty (.named (ex ++ r)) (.named (ex ++ s))

#guard
  let asserted := [subProp "p" "q", subProp "q" "r"]
  let inferred := [subProp "p" "r", .subClassOf (.named (ex ++ "A")) (.named (ex ++ "C"))]
  selectSubProperties {} asserted inferred == [.subClassOf (.named (ex ++ "A")) (.named (ex ++ "C"))] &&
  selectSubProperties { includeAllSubObjectProperties := true } asserted inferred == inferred

#guard
  -- a ⊑ b ≡ b2 ⊑ c ⊑ e and a ⊑ d ⊑ e: the direct pairs are a ⊑ b, a ⊑ b2, b ⊑ c, b2 ⊑ c, a ⊑ d,
  -- d ⊑ e, c ⊑ e and the equivalence pairs; a ⊑ c, a ⊑ e, b ⊑ e are indirect.
  let asserted := [subProp "a" "b", subProp "b" "b2", subProp "b2" "b", subProp "b2" "c",
    subProp "a" "d", subProp "d" "e", subProp "c" "e"]
  let inferred := [subProp "a" "b2", subProp "b" "c", subProp "a" "c", subProp "a" "e",
    subProp "b" "e", subProp "b2" "e"]
  selectSubProperties {} asserted inferred == [subProp "a" "b2", subProp "b" "c"]

private def subData (r s : String) : Axiom := .subDataProperty (ex ++ r) (ex ++ s)

#guard
  -- Data properties: a ⊑ b ⊑ c ≡ d; a ⊑ c and a ⊑ d are indirect, b ⊑ d stays (c ≡ d).
  let asserted := [subData "a" "b", subData "b" "c", .equivalentDataProperties [ex ++ "c", ex ++ "d"]]
  let inferred := [subData "a" "c", subData "a" "d", subData "b" "d", subData "c" "d", subData "d" "c"]
  selectSubProperties {} (asserted ++ [subData "c" "d", subData "d" "c"]) inferred ==
    [subData "b" "d", subData "c" "d", subData "d" "c"] &&
  selectSubProperties { includeAllSubDataProperties := true } asserted inferred == inferred

#guard
  -- Pairs that are not transitively closed (x ⊑ y ⊑ z without x ⊑ z): nothing is dropped.
  let asserted := [subProp "a" "b", subProp "b" "c", subProp "x" "y", subProp "y" "z"]
  selectSubProperties {} asserted [subProp "a" "c"] == [subProp "a" "c"]

/-- The default output with the asserted axioms entails the full one. -/
example (opts : MaterializeOptions) (asserted inferred : List Axiom) :
    Entails realDatatypeMap (asserted ++ selectSubProperties opts asserted inferred) inferred :=
  selectSubProperties_entails opts

-- 13. `coupledMaterializeWith` certifies completeness checks (`assertionsComplete = true`) when a
--     class requires `DataExactCardinality(1, dp)` and `dataCands` is empty (the `ore_ont_15030` pattern),
--     as well as when `DataMinCardinality(3, dp, xsd:integer)` clashes with non-empty `dataCands`.
#guard
  let ontEmpty : Ontology := [
    .subClassOf (.named (ex ++ "Step")) (.dataExact 1 (ex ++ "desc") (.datatype literalDatatype)),
    .subClassOf (.named (ex ++ "Item")) (.oneOf [.named (ex ++ "i1"), .named (ex ++ "i2")])
  ]
  let ontNonEmpty : Ontology := [
    .subClassOf (.named (ex ++ "Triple")) (.dataMin 3 (ex ++ "score") (.datatype (Datatypes.xsd "integer"))),
    .dataAssertion (ex ++ "score") (.named (ex ++ "a")) ⟨"1", Datatypes.xsd "integer"⟩,
    .dataAssertion (ex ++ "score") (.named (ex ++ "b")) ⟨"2", Datatypes.xsd "integer"⟩
  ]
  let ok1 := match CoupledMaterialize.coupledMaterializeWith ontEmpty [] allOpts 1 with
    | some (_, r) => r.consistent && r.assertionsComplete
    | none => false
  let ok2 := match CoupledMaterialize.coupledMaterializeWith ontNonEmpty [] allOpts 1 with
    | some (_, r) => r.consistent && r.assertionsComplete
    | none => false
  ok1 && ok2

-- 14. An unsatisfiable class gets one axiom, `SubClassOf(C owl:Nothing)`, on both routes and under both
--     class options. Without that axiom its superclasses are written.
#guard
  let cls (n : String) : ClassExpr := .named (ex ++ n)
  let o : Ontology := [.subClassOf (cls "A") (cls "B"), .subClassOf (cls "C") (cls "B"),
    .disjointClasses [cls "A", cls "C"], .subClassOf (cls "U") (.intersection (cls "A") (cls "C"))]
  let ofU (axs : List Axiom) := axs.filter fun | .subClassOf c _ => c == cls "U" | _ => false
  let one (opts : MaterializeOptions) (r : Option MaterializeResult) (n : Nat) := match r with
    | some r => (ofU r.inferredAxioms).length == n &&
        (ofU r.inferredAxioms).contains (.subClassOf (cls "U") (.named nothing)) == opts.includeUnsatisfiable
    | none => false
  let direct : MaterializeOptions := {}
  let all : MaterializeOptions := { includeAllSubClass := true }
  let bare : MaterializeOptions := { includeAllSubClass := true, includeUnsatisfiable := false }
  [(direct, 1), (all, 1), (bare, 3)].all fun (opts, n) =>
    one opts (materializeOntologyRuntime o [] opts 1) n &&
    one opts ((CoupledMaterialize.coupledMaterializeWith o [] opts 1).map (·.2)) n

end SabrinaTests.MaterializeTests
