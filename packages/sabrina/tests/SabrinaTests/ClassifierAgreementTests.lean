import Sabrina.Strategy.Pipeline
import Proofs.Strategy.Pipeline.EL
import Proofs.Strategy.Pipeline.Reference
import Proofs.Procedures.Classification.SaturationClassifier
import Proofs.Strategy.Pipeline.Runtime
import Proofs.Strategy.Pipeline.RealSemantics

/-! Regression tests for `Sabrina.OWL2.Classifiers`:
    verifies exact subsumption/unsatisfiability agreement between
    `classifyDirectEL`, `classifyEnhancedWith`, `classifyEnhancedStd`,
    `classifyOntologyFastRuntime`, and the baseline `Classification.classifyOntologyRuntime`
    across EL++ and expressive SROIQ(D) ontologies. -/

namespace SabrinaTests.ClassifierAgreementTests

open Sabrina.OWL2
open Sabrina.OWL2.Classification
open Sabrina.OWL2.Classifiers

private def samePairSet (xs ys : List (IRI × IRI)) : Bool :=
  xs.all (ys.contains ·) && ys.all (xs.contains ·)

private def sameIRISet (xs ys : List IRI) : Bool :=
  xs.all (ys.contains ·) && ys.all (xs.contains ·)

private def elSample : Ontology := [
  .subClassOf (.named "ex:Poodle") (.named "ex:Dog"),
  .subClassOf (.named "ex:Dog") (.named "ex:Mammal"),
  .subClassOf (.named "ex:Mammal") (.named "ex:Animal"),
  .equivalentClasses [.named "ex:Dog", .named "ex:Canine"],
  .subClassOf (.named "ex:Pet") (.objectSome (.named "ex:hasOwner") (.named "ex:Human")),
  .subClassOf (.objectSome (.named "ex:hasOwner") (.named "ex:Human")) (.named "ex:Domestic"),
  .disjointClasses [.named "ex:Dog", .named "ex:Cat"],
  .subClassOf (.named "ex:CatDog") (.named "ex:Dog"),
  .subClassOf (.named "ex:CatDog") (.named "ex:Cat")
]

private def sroiqdSample : Ontology := [
  .subClassOf (.named "ex:GradStudent") (.named "ex:Student"),
  .subClassOf (.named "ex:Student") (.named "ex:Person"),
  .subClassOf (.named "ex:Faculty") (.named "ex:Person"),
  .disjointClasses [.named "ex:Student", .named "ex:Faculty"],
  .subClassOf (.named "ex:Advisor")
    (.intersection (.named "ex:Person") (.objectMin 1 (.named "ex:advises") (.named "ex:Student"))),
  .subClassOf (.named "ex:Advisor") (.union (.named "ex:Faculty") (.named "ex:Staff")),
  .subClassOf (.named "ex:StudentAdvisor") (.intersection (.named "ex:Student") (.named "ex:Faculty")),
  .equivalentClasses [.named "ex:Scholar", .named "ex:Person"]
]

-- 1. Single-pass direct EL++ classifier matches baseline pairwise classifier exactly
#guard
  let cs := collectNamedClasses elSample
  match classifyDirectEL elSample cs, classifyOntologyRuntime elSample with
  | some hFast, some hBase =>
    hFast.consistent && hBase.consistent &&
    sameIRISet hFast.unsatisfiable hBase.unsatisfiable &&
    hFast.unsatisfiable.contains "ex:CatDog" &&
    samePairSet hFast.subsumptions hBase.subsumptions &&
    hFast.subsumptions.contains ("ex:Poodle", "ex:Animal") &&
    hFast.subsumptions.contains ("ex:Pet", "ex:Domestic")
  | _, _ => false

-- 2. Enhanced Traversal (without model harvester) matches baseline on SROIQ(D)
#guard
  let cs := collectNamedClasses sroiqdSample
  match classifyEnhancedWith fastConsistencyCheck sroiqdSample cs, classifyOntologyRuntime sroiqdSample with
  | some hFast, some hBase =>
    hFast.consistent && hBase.consistent &&
    sameIRISet hFast.unsatisfiable hBase.unsatisfiable &&
    hFast.unsatisfiable.contains "ex:StudentAdvisor" &&
    samePairSet hFast.subsumptions hBase.subsumptions &&
    hFast.subsumptions.contains ("ex:GradStudent", "ex:Scholar")
  | _, _ => false

-- 3. Fast hybrid runtime (with SROIQDModel countermodel seeding) matches baseline on SROIQ(D)
#guard
  match classifyOntologyFastRuntime sroiqdSample, classifyOntologyRuntime sroiqdSample with
  | some hFast, some hBase =>
    hFast.consistent && hBase.consistent &&
    sameIRISet hFast.unsatisfiable hBase.unsatisfiable &&
    samePairSet hFast.subsumptions hBase.subsumptions
  | _, _ => false

-- 4. Fast hybrid runtime handles EL++ via single-pass saturation and matches baseline
#guard
  match classifyOntologyFastRuntime elSample, classifyOntologyRuntime elSample with
  | some hFast, some hBase =>
    hFast.consistent && hBase.consistent &&
    sameIRISet hFast.unsatisfiable hBase.unsatisfiable &&
    samePairSet hFast.subsumptions hBase.subsumptions
  | _, _ => false

-- 5. Inconsistent ontology detected cleanly by both single-pass EL++ and Enhanced Traversal
#guard
  let unsatEL : Ontology := [
    .subClassOf (.named thing) (.named "ex:A"),
    .subClassOf (.named thing) (.named "ex:B"),
    .disjointClasses [.named "ex:A", .named "ex:B"]
  ]
  match classifyDirectEL unsatEL (collectNamedClasses unsatEL),
        classifyEnhancedWith fastConsistencyCheck unsatEL (collectNamedClasses unsatEL) with
  | some h1, some h2 => !h1.consistent && !h2.consistent
  | _, _ => false

-- 6. A disjoint union may be of `owl:Thing` (every individual is in one of the classes) or of
-- `owl:Nothing` (all the classes are empty)
#guard
  let covered : Ontology := [
    .disjointUnion thing [.named "ex:A", .named "ex:B"],
    .subClassOf (.named "ex:C") (.complement (.named "ex:A"))
  ]
  match classifyOntologyFastRuntime covered with
  | some h => h.consistent && h.unsatisfiable.isEmpty && h.subsumptions.contains ("ex:C", "ex:B") &&
      !h.subsumptions.contains ("ex:C", "ex:A")
  | none => false

#guard
  match classifyOntologyFastRuntime [.disjointUnion nothing [.named "ex:A", .named "ex:B"]] with
  | some h => h.consistent && sameIRISet h.unsatisfiable ["ex:A", "ex:B"]
  | none => false

-- 7. The same datatype definition twice counts once; two different ones are refused
private def xsdInteger : IRI := "http://www.w3.org/2001/XMLSchema#integer"
private def xsdString : IRI := "http://www.w3.org/2001/XMLSchema#string"

private def withDefinitions (bodies : List DataRange) : Ontology :=
  bodies.map (.datatypeDefinition "ex:Score") ++ [
    .subClassOf (.named "ex:A") (.dataSome "ex:p" (.datatype "ex:Score")),
    .subClassOf (.dataSome "ex:p" (.datatype xsdInteger)) (.named "ex:B")]

#guard
  let integer : DataRange := .datatype xsdInteger
  let string : DataRange := .datatype "http://www.w3.org/2001/XMLSchema#string"
  (match classifyOntologyFastRuntime (withDefinitions [integer, integer]) with
    | some h => h.consistent && h.subsumptions.contains ("ex:A", "ex:B")
    | none => false) &&
  (Normalize.normalizeWithDefs (withDefinitions [integer, string])).isNone

-- 8. A range outside the datatype map (`xsd:date`) allows every model without a value of the property,
-- and no other
private def hasCheckedModel (o : Ontology) : Bool :=
  match Normalize.normalizeWithDefs o with
  | some (_, p) => match SROIQD.propose p (SROIQD.Limits.forProblem p) with
    | some (.model m) => SROIQD.checkModel p m
    | _ => false
  | none => false

private def datedOntology : Ontology := [
  .dataPropertyRange "ex:created" (.datatype "http://www.w3.org/2001/XMLSchema#date"),
  .classAssertion (.named "ex:A") (.named "ex:a")]

#guard hasCheckedModel datedOntology
#guard !hasCheckedModel (.dataAssertion "ex:created" (.named "ex:a") ⟨"1", xsdInteger⟩ :: datedOntology)

-- 9. Two datatypes nobody defines are not the same datatype: classes that differ only in them are
-- unrelated, also when an individual has a value and when the classes are disjoint
private def unknownDatatypes (more : Ontology) : Ontology := [
  .equivalentClasses [.named "ex:A",
    .intersection (.named "ex:P") (.dataAll "ex:d" (.datatype "ex:E1"))],
  .equivalentClasses [.named "ex:B",
    .intersection (.named "ex:P") (.dataAll "ex:d" (.datatype "ex:E2"))]] ++ more

private def keepsApart (o : Ontology) : Bool :=
  match classifyOntologyFastRuntime o with
  | some h => h.consistent && h.unsatisfiable.isEmpty &&
      h.subsumptions.contains ("ex:A", "ex:P") && h.subsumptions.contains ("ex:B", "ex:P") &&
      !h.subsumptions.contains ("ex:A", "ex:B") && !h.subsumptions.contains ("ex:B", "ex:A")
  | none => false

#guard keepsApart (unknownDatatypes [])
#guard keepsApart (unknownDatatypes [
  .classAssertion (.named "ex:P") (.named "ex:p1"),
  .dataAssertion "ex:d" (.named "ex:p1") ⟨"15", xsdInteger⟩,
  .functionalDataProperty "ex:d"])

-- 10. More values than an upper bound on the property, or on one above it, allows: no search for them
private def manyValues : Ontology := [
  .functionalDataProperty "ex:d", .subDataProperty "ex:e" "ex:d",
  .subClassOf (.named "ex:A") (.dataMin 40 "ex:d" (.datatype xsdInteger)),
  .subClassOf (.named "ex:B") (.dataExact 40 "ex:e" (.datatype xsdInteger)),
  .subClassOf (.named "ex:C") (.dataMin 40 "ex:f" (.datatype xsdInteger))]

#guard match classifyOntologyFastRuntime manyValues with
  | some h => h.consistent && sameIRISet h.unsatisfiable ["ex:A", "ex:B"]
  | none => false

-- 11. The quick model finder merges nodes: individuals that are the same, and two that an at-most joins
private def finds (o : Ontology) : Bool :=
  match Normalize.normalize o with
  | some p => match SROIQD.initial p with
    | some b => (SROIQD.tryCanonicalModel p (SROIQD.buildStaticIndex p) b).isSome
    | none => false
  | none => false

private def sameByName : Ontology := [
  .sameIndividuals [.named "ex:c", .named "ex:b"], .sameIndividuals [.named "ex:b", .named "ex:a"],
  .classAssertion (.named "ex:A") (.named "ex:a"),
  .classAssertion (.objectAll (.named "ex:r") (.named "ex:B")) (.named "ex:c"),
  .objectAssertion (.named "ex:r") (.named "ex:b") (.named "ex:d")]

private def sameByFunctional : Ontology := [
  .functionalObjectProperty (.named "ex:createdBy"),
  .objectAssertion (.named "ex:createdBy") (.named "ex:diary") (.named "ex:tom"),
  .objectAssertion (.named "ex:createdBy") (.named "ex:diary") (.named "ex:lord"),
  .classAssertion (.named "ex:Wizard") (.named "ex:lord")]

#guard finds sameByName
#guard finds sameByFunctional
#guard !finds (.differentIndividuals [.named "ex:tom", .named "ex:lord"] :: sameByFunctional)
#guard !finds (.differentIndividuals [.named "ex:a", .named "ex:c"] :: sameByName)

-- 12. An at-most on data in a definition is settled once the class has its opposite: asked again and
-- again, it kept the hypertableau busy forever
private def zeroTags : Ontology := [
  .dataPropertyRange "ex:lang" (.oneOf [⟨"C", xsdString⟩, ⟨"C++", xsdString⟩, ⟨"Java", xsdString⟩]),
  .equivalentClasses [.named "ex:CFile",
    .intersection (.named "ex:File") (.dataValue "ex:lang" ⟨"C", xsdString⟩)],
  .subClassOf (.named "ex:File") (.dataExact 1 "ex:lang" (.datatype "http://www.w3.org/2000/01/rdf-schema#Literal")),
  .equivalentClasses [.named "ex:Untagged", .intersection (.named "ex:Record")
    (.dataExact 0 "ex:tag" (.datatype "http://www.w3.org/2000/01/rdf-schema#Literal"))]]

#guard match classifyOntologyFastRuntime zeroTags with
  | some h => h.consistent && h.unsatisfiable.isEmpty &&
      h.subsumptions.contains ("ex:CFile", "ex:File") && h.subsumptions.contains ("ex:Untagged", "ex:Record") &&
      !h.subsumptions.contains ("ex:File", "ex:CFile") && !h.subsumptions.contains ("ex:Record", "ex:Untagged")
  | none => false

-- 13. `owl:real` goes through the saturation and coupled classifiers like any other datatype
private def measured : Ontology := [
  .dataPropertyDomain "ex:value" (.named "ex:Datum"),
  .dataPropertyRange "ex:value" (.datatype Datatypes.owlReal),
  .subClassOf (.named "ex:Scalar") (.dataMin 1 "ex:value" (.datatype "http://www.w3.org/2000/01/rdf-schema#Literal")),
  .subClassOf (.named "ex:Named") (.dataSome "ex:value" (.datatype xsdString)),
  .equivalentClasses [.named "ex:Plan", .objectAll (.named "ex:partOf") (.named "ex:Act")],
  .equivalentClasses [.named "ex:Act", .intersection (.named "ex:Process") (.intersection
    (.objectSome (.named "ex:realizes") (.objectSome (.named "ex:concretizes") (.named "ex:Text")))
    (.objectSome (.named "ex:output") (.named "ex:Plan")))]]

#guard match classifyOntologyFastRuntime measured with
  | some h => h.consistent && sameIRISet h.unsatisfiable ["ex:Named"] &&
      h.subsumptions.contains ("ex:Scalar", "ex:Datum") && h.subsumptions.contains ("ex:Act", "ex:Process") &&
      !h.subsumptions.contains ("ex:Datum", "ex:Scalar") && !h.subsumptions.contains ("ex:Plan", "ex:Act")
  | none => false

-- 14. Definitions that hold everywhere, as in ontologies made from XML schemas: `≥0 r.C` is `⊤`
#guard Trivial.simplify (.intersection (.objectMin 0 (.named "r") (.named "A")) (.dataMin 0 "p" (.datatype xsdString)))
  matches .named "http://www.w3.org/2002/07/owl#Thing"
#guard Trivial.simplify (.union (.complement (.objectMin 0 (.named "r") (.named "A"))) (.objectMin 2 (.named "r") (.named "A")))
  matches .objectMin 2 (.named "r") (.named "A")
#guard Trivial.simplify (.objectAll (.named "r") (.complement (.objectSome (.named "s") (.named nothing))))
  matches .named "http://www.w3.org/2002/07/owl#Thing"

private def schema : Ontology := [
  .equivalentClasses [.named "ex:Element", .objectMin 0 (.named "ex:child") (.named "ex:Any")],
  .equivalentClasses [.named "ex:Signed", .intersection (.objectMin 0 (.named "ex:method") (.named "ex:Any"))
    (.dataAll "ex:id" (.datatype xsdString))],
  .subClassOf (.named "ex:Element") (.dataAll "ex:id" (.datatype xsdString)),
  .subClassOf (.named "ex:Key") (.dataMin 1 "ex:id" (.datatype xsdString))]

#guard match classifyOntologyFastRuntime schema with
  | some h => h.consistent && h.unsatisfiable.isEmpty &&
      h.subsumptions.contains ("ex:Any", "ex:Element") && h.subsumptions.contains ("ex:Any", "ex:Signed") &&
      h.subsumptions.contains ("ex:Key", "ex:Signed") && !h.subsumptions.contains ("ex:Any", "ex:Key")
  | none => false

-- 15. Axioms about the built-in properties that always hold do not keep an ontology from the coupled classifier
private def topRole : ObjectProperty := .named "http://www.w3.org/2002/07/owl#topObjectProperty"
private def bottomRole : ObjectProperty := .named "http://www.w3.org/2002/07/owl#bottomObjectProperty"

private def alwaysTrue : Ontology := [
  .transitiveObjectProperty topRole, .symmetricObjectProperty topRole, .inverseObjectProperties topRole topRole,
  .reflexiveObjectProperty topRole, .functionalObjectProperty bottomRole, .subObjectPropertyChain [.named "ex:r"] topRole]

#guard alwaysTrue.all Trivial.alwaysHolds
-- These say something: `⊤` functional means a single object, `r` below `⊥` that `r` is empty.
#guard [.functionalObjectProperty topRole, .subObjectProperty (.named "ex:r") bottomRole,
  .subObjectProperty topRole (.named "ex:r"), .reflexiveObjectProperty bottomRole, .inverseObjectProperties topRole (.named "ex:r"),
  .irreflexiveObjectProperty topRole].all fun ax => !Trivial.alwaysHolds ax

#guard match classifyCoupled (alwaysTrue ++ [.subClassOf (.named "ex:A") (.objectSome (.named "ex:r") (.named "ex:B")),
    .objectPropertyDomain (.named "ex:r") (.named "ex:C")]) ["ex:A", "ex:B", "ex:C"] 4 with
  | some h => h.consistent && h.unsatisfiable.isEmpty && (h.subsumptions.filter fun ab => ab.1 != ab.2) == [("ex:A", "ex:C")]
  | none => false

end SabrinaTests.ClassifierAgreementTests
