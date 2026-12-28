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

/-! What the tests of rules share. -/

namespace SabrinaTests.SWRL

open Lean Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF.OWLMapping Sabrina.OWL2.Materialize Sabrina.CLI

def ex (s : String) : IRI := "http://example.org/swrl#" ++ s

def vIRI (s : String) : IRI := "urn:swrl:var#" ++ s

def jsonFieldStr (j : Json) (k : String) : String :=
  match j.getObjValAs? String k with
  | .ok s => s
  | .error _ => ""

def turtleSWRLDoc : String := "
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

def uncleDoc : String := "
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

def isVerified (j : Json) : Option Bool := (j.getObjValAs? Bool "lean_verified").toOption

def teenDef : String :=
  "Declaration(Datatype(:Teen)) DatatypeDefinition(:Teen DatatypeRestriction(xsd:integer xsd:minInclusive \"13\"^^xsd:integer xsd:maxInclusive \"19\"^^xsd:integer)) "

def openDoc (axs : List String) : String := "Prefix(:=<http://ex.org/>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
Ontology(<http://ex.org/o>
Declaration(Class(:Adult))
SubClassOf(:Person DataSomeValuesFrom(:age DatatypeRestriction(xsd:integer xsd:minInclusive \"18\"^^xsd:integer)))
" ++ "\n".intercalate axs ++ ")"

/-- The integers at least (`"min"`) or at most (`"max"`) `n`. -/
def bound (side n : String) : String :=
  s!"DatatypeRestriction(xsd:integer xsd:{side}Inclusive \"{n}\"^^xsd:integer)"

def hasSome (p range : String) (x : String := "a") : String :=
  s!"ClassAssertion(DataSomeValuesFrom(:{p} {range}) :{x})"

/-- `p(x, v) ∧ q(x, w) ∧ builtin → head`. -/
def twoValueRule (builtin head : String) : String :=
  s!"DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v)) DataPropertyAtom(:q Variable(:x) Variable(:w)) BuiltInAtom(swrlb:{builtin})) Head({head}))"

def bigFrom (n : String) : String :=
  s!"SubClassOf(DataSomeValuesFrom(:size {bound "min" n}) :Big)"

def ageRule (builtin : String) : String :=
  s!"DLSafeRule(Body(DataPropertyAtom(:age Variable(:x) Variable(:v)) BuiltInAtom(swrlb:{builtin})) Head(DataPropertyAtom(:size Variable(:x) Variable(:w))))"

/-- The case search on `axs`: `some true` for a model, `some false` for a refutation. -/
def openSat (axs : List String) : Option Bool :=
  match RDF.StreamingXML.resolveImportClosureAutoFast (openDoc axs) [] false with
  | .ok c => match SWRL.openDecide c.ontology (Sabrina.CLI.ruleInds c) c.rules with
    | .sat _ _ => some true
    | .unsat => some false
    | .unknown => none
  | .error _ => none

def nextAge : String := ageRule "add Variable(:w) Variable(:v) \"1\"^^xsd:integer"

def orderCases (range : String) (ops : List String) : List String :=
  [hasSome "p" range, hasSome "q" range] ++
    ops.map fun op => twoValueRule (op ++ " Variable(:v) Variable(:w)") "ClassAtom(:Big Variable(:x))"

def squareRule : String :=
  "DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v)) BuiltInAtom(swrlb:multiply Variable(:w) Variable(:v) Variable(:v))) Head(DataPropertyAtom(:size Variable(:x) Variable(:w))))"

def greaterRule : String :=
  twoValueRule "greaterThan Variable(:v) Variable(:w)" "DataPropertyAtom(:r Variable(:x) Variable(:v))"

def undecidedDoc : String := openDoc [hasSome "p" "xsd:integer", squareRule,
  "DataPropertyRange(:size DataOneOf(\"2\"^^xsd:integer))",
  "SubClassOf(DataSomeValuesFrom(:size xsd:integer) :Big)"]

def label (j : Json) : String × Option Bool :=
  (jsonFieldStr j "verdict", (j.getObjValAs? Bool "lean_verified").toOption)

end SabrinaTests.SWRL
