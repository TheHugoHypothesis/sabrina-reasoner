import Std.Data.HashMap
import Sabrina.Frontend.IO.RDF.OWLMapping
import Sabrina.Frontend.IO.RDF.StreamingXML
import Sabrina.Frontend.IO.RDF.Serialize
import Sabrina.Frontend.IO.FunctionalSyntax
import Proofs.Frontend.IO.RDF.OWLMapping
import Proofs.Frontend.IO.RDF.Graph
import Proofs.Semantics.OWL2.StrictTyping
import Proofs.Semantics.Rules.SWRL
import Proofs.Frontend.IO.FunctionalSyntax

/-! Differential tests verifying exact semantic and structural parity between
    the streaming RDF/XML parser (`StreamingXML.resolveImportClosureAutoFast` /
    `parseDocumentAutoFast`) and the reference graph-based parser
    (`OWLMapping.resolveImportClosureAuto` / `parseDocumentAuto`). -/

namespace SabrinaTests.StreamingRDFXML

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF
open Sabrina.OWL2.RDF.OWLMapping
open Sabrina.OWL2.RDF.StreamingXML

private def entityKindStr : EntityKind → String
  | .cls => "C"
  | .datatype => "DT"
  | .objectProperty => "OP"
  | .dataProperty => "DP"
  | .annotationProperty => "AP"
  | .namedIndividual => "I"

private def declKey (d : EntityDecl) : String :=
  s!"{entityKindStr d.kind}:{d.iri}"

private def addBucketDelta {α : Type} [BEq α] (arr : Array (α × Int)) (x : α) (delta : Int) :
    Array (α × Int) := Id.run do
  let mut out := arr
  for i in [0:out.size] do
    if let some (y, c) := out[i]? then
      if y == x then
        return out.set! i (x, c + delta)
  return out.push (x, delta)

private def multisetDiffByKey {α : Type} [BEq α] (keyOf : α → String)
    (xs ys : List α) : Option String := Id.run do
  if xs.length != ys.length then
    return some s!"length mismatch: ref={xs.length} vs fast={ys.length}"
  let mut buckets : Std.HashMap String (Array (α × Int)) :=
    Std.HashMap.emptyWithCapacity (xs.length + 1)
  for x in xs do
    let k := keyOf x
    buckets := buckets.alter k fun
      | none => some #[(x, 1)]
      | some arr => some (addBucketDelta arr x 1)
  for y in ys do
    let k := keyOf y
    buckets := buckets.alter k fun
      | none => some #[(y, -1)]
      | some arr => some (addBucketDelta arr y (-1))
  for (k, arr) in buckets.toList do
    for (_, cnt) in arr do
      if cnt != 0 then
        return some s!"multiset delta {cnt} for key '{k}'"
  return none

private def normFreshBNode (id : String) : String :=
  if id.startsWith "rdfxml_b" then "<fresh>" else id

private def normAnnotSubj : AnnotationSubject → AnnotationSubject
  | .iri i => .iri i
  | .anonymous d b => .anonymous d (normFreshBNode b)

private def normAnnotVal : AnnotationValue → AnnotationValue
  | .iri i => .iri i
  | .anonymous d b => .anonymous d (normFreshBNode b)
  | .literal l => .literal l

private def normAnnot : AnnotationAxiom → AnnotationAxiom
  | .assertion p s v => .assertion p (normAnnotSubj s) (normAnnotVal v)
  | a => a

private def annotKey : AnnotationAxiom → String
  | .assertion p s v => s!"A:{p}:{reprStr s}:{reprStr v}"
  | .subProperty p q => s!"SP:{p}:{q}"
  | .domain p d => s!"D:{p}:{d}"
  | .range p r => s!"R:{p}:{r}"

/-- Compare two `ParsedDocument` results for exact multiset parity across
    header IRIs, imports, declarations, logical axioms, SWRL rules, and
    (optionally) annotation axioms (modulo fresh `rdfxml_b*` numbering). -/
def diffParsedDocs (ref fast : ParsedDocument) (checkAnnots : Bool := true) : Option String :=
  if ref.ontologyIRI != fast.ontologyIRI then
    some s!"ontologyIRI mismatch: ref={repr ref.ontologyIRI} vs fast={repr fast.ontologyIRI}"
  else if ref.versionIRI != fast.versionIRI then
    some s!"versionIRI mismatch: ref={repr ref.versionIRI} vs fast={repr fast.versionIRI}"
  else if let some e := multisetDiffByKey id ref.imports fast.imports then
    some s!"imports mismatch: {e}"
  else if let some e := multisetDiffByKey declKey ref.declarations fast.declarations then
    some s!"declarations mismatch: {e}"
  else if let some e := multisetDiffByKey renderAxiom ref.ontology fast.ontology then
    some s!"ontology axioms mismatch: {e}"
  else if let some e := multisetDiffByKey renderSWRLRule ref.rules fast.rules then
    some s!"rules mismatch: {e}"
  else if checkAnnots then
    match multisetDiffByKey annotKey (ref.annotationAxioms.map normAnnot) (fast.annotationAxioms.map normAnnot) with
    | some e => some s!"annotationAxioms mismatch: {e}"
    | none => none
  else none

/-- Compare two `ResolvedOFNClosure` results for exact multiset parity across
    header IRIs, declarations, logical axioms, SWRL rules, and (optionally)
    annotation axioms. -/
def diffClosures (ref fast : ResolvedOFNClosure) (checkAnnots : Bool := false) : Option String :=
  if ref.ontologyIRI != fast.ontologyIRI then
    some s!"ontologyIRI mismatch: ref={repr ref.ontologyIRI} vs fast={repr fast.ontologyIRI}"
  else if ref.versionIRI != fast.versionIRI then
    some s!"versionIRI mismatch: ref={repr ref.versionIRI} vs fast={repr fast.versionIRI}"
  else if let some e := multisetDiffByKey declKey ref.declarations fast.declarations then
    some s!"declarations mismatch: {e}"
  else if let some e := multisetDiffByKey renderAxiom ref.ontology fast.ontology then
    some s!"ontology axioms mismatch: {e}"
  else if let some e := multisetDiffByKey renderSWRLRule ref.rules fast.rules then
    some s!"rules mismatch: {e}"
  else if checkAnnots then
    match multisetDiffByKey annotKey (ref.annotationAxioms.map normAnnot) (fast.annotationAxioms.map normAnnot) with
    | some e => some s!"annotationAxioms mismatch: {e}"
    | none => none
  else none

private def checkDocParity (xml : String) (strict : Bool := true) : Bool :=
  match parseDocumentAuto xml strict,
        parseDocumentAutoFast xml strict true,
        parseDocumentAutoFast xml strict false with
  | .ok ref, .ok fastAnn, .ok fastNoAnn =>
    (diffParsedDocs ref fastAnn true).isNone &&
    (diffParsedDocs ref fastNoAnn false).isNone
  | .error _, .error _, .error _ => true
  | _, _, _ => false

private def checkClosureParity (root : String) (lib : List (IRI × String))
    (strict : Bool := true) : Bool :=
  match resolveImportClosureAuto root lib strict,
        resolveImportClosureAutoFast root lib strict true,
        resolveImportClosureAutoFast root lib strict false with
  | .ok ref, .ok fastAnn, .ok fastNoAnn =>
    (diffClosures ref fastAnn true).isNone &&
    (diffClosures ref fastNoAnn false).isNone
  | .error _, .error _, .error _ => true
  | _, _, _ => false

/-! ### 1. DOCTYPE entities, xml:base, Collections, Restrictions, Reification -/

private def bioFullXML : String := "<?xml version=\"1.0\"?>
<!DOCTYPE rdf:RDF [
  <!ENTITY xsd \"http://www.w3.org/2001/XMLSchema#\">
  <!ENTITY ex \"http://example.org/bio#\">
]>
<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"
         xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"
         xmlns:owl=\"http://www.w3.org/2002/07/owl#\"
         xmlns:oboInOwl=\"http://www.geneontology.org/formats/oboInOwl#\"
         xmlns:ex=\"http://example.org/bio#\"
         xml:base=\"http://example.org/bio\">
  <owl:Ontology rdf:about=\"http://example.org/bio\">
    <owl:versionIRI rdf:resource=\"http://example.org/bio/v1\"/>
    <rdfs:comment>Ontology header comment</rdfs:comment>
  </owl:Ontology>
  <owl:AnnotationProperty rdf:about=\"http://www.geneontology.org/formats/oboInOwl#hasDbXref\"/>
  <owl:ObjectProperty rdf:about=\"&ex;partOf\">
    <rdf:type rdf:resource=\"http://www.w3.org/2002/07/owl#TransitiveProperty\"/>
  </owl:ObjectProperty>
  <owl:ObjectProperty rdf:about=\"&ex;hasPart\">
    <owl:inverseOf rdf:resource=\"&ex;partOf\"/>
  </owl:ObjectProperty>
  <owl:DatatypeProperty rdf:about=\"&ex;age\"/>
  <owl:Class rdf:about=\"&ex;Animal\">
    <rdfs:label xml:lang=\"en\">Animal &amp; Creature</rdfs:label>
    <oboInOwl:hasDbXref>PMID:12345</oboInOwl:hasDbXref>
  </owl:Class>
  <owl:Class rdf:about=\"&ex;Cell\">
    <rdfs:subClassOf rdf:resource=\"&ex;Animal\"/>
    <rdfs:subClassOf>
      <owl:Restriction>
        <owl:onProperty rdf:resource=\"&ex;partOf\"/>
        <owl:someValuesFrom rdf:resource=\"&ex;Animal\"/>
      </owl:Restriction>
    </rdfs:subClassOf>
    <owl:equivalentClass>
      <owl:Class>
        <owl:intersectionOf rdf:parseType=\"Collection\">
          <rdf:Description rdf:about=\"&ex;Animal\"/>
          <owl:Restriction>
            <owl:onProperty rdf:resource=\"&ex;partOf\"/>
            <owl:someValuesFrom rdf:resource=\"&ex;Cell\"/>
          </owl:Restriction>
        </owl:intersectionOf>
      </owl:Class>
    </owl:equivalentClass>
  </owl:Class>
  <owl:Axiom>
    <owl:annotatedSource rdf:resource=\"&ex;Cell\"/>
    <owl:annotatedProperty rdf:resource=\"http://www.w3.org/2000/01/rdf-schema#subClassOf\"/>
    <owl:annotatedTarget rdf:resource=\"&ex;Animal\"/>
    <oboInOwl:hasDbXref>GOC:test</oboInOwl:hasDbXref>
  </owl:Axiom>
  <owl:NamedIndividual rdf:about=\"&ex;x1\">
    <rdf:type rdf:resource=\"&ex;Cell\"/>
    <ex:age rdf:datatype=\"&xsd;integer\">42</ex:age>
  </owl:NamedIndividual>
</rdf:RDF>"

#guard checkDocParity bioFullXML true
#guard checkDocParity bioFullXML false

/-! ### 2. Forward-Referenced `rdf:nodeID`, Top-Level Restrictions & AllDisjointClasses -/

private def forwardNodeIdXML : String := "<?xml version=\"1.0\"?>
<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"
         xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"
         xmlns:owl=\"http://www.w3.org/2002/07/owl#\"
         xmlns:ex=\"http://example.org/fwd#\">
  <owl:Ontology rdf:about=\"http://example.org/fwd\"/>
  <owl:ObjectProperty rdf:about=\"http://example.org/fwd#r\"/>
  <owl:Class rdf:about=\"http://example.org/fwd#A\">
    <rdfs:subClassOf rdf:nodeID=\"genid1\"/>
  </owl:Class>
  <owl:Class rdf:about=\"http://example.org/fwd#B\">
    <rdfs:subClassOf rdf:nodeID=\"genid1\"/>
  </owl:Class>
  <owl:Class rdf:about=\"http://example.org/fwd#C\"/>
  <owl:Restriction rdf:nodeID=\"genid1\">
    <owl:onProperty rdf:resource=\"http://example.org/fwd#r\"/>
    <owl:someValuesFrom rdf:resource=\"http://example.org/fwd#C\"/>
  </owl:Restriction>
  <owl:Axiom>
    <owl:annotatedSource rdf:resource=\"http://example.org/fwd#A\"/>
    <owl:annotatedProperty rdf:resource=\"http://www.w3.org/2000/01/rdf-schema#subClassOf\"/>
    <owl:annotatedTarget rdf:nodeID=\"genid1\"/>
    <rdfs:comment>annotated shared nodeID restriction</rdfs:comment>
  </owl:Axiom>
  <owl:Restriction>
    <owl:onProperty rdf:resource=\"http://example.org/fwd#r\"/>
    <owl:someValuesFrom rdf:resource=\"http://example.org/fwd#A\"/>
    <owl:disjointWith>
      <owl:Restriction>
        <owl:onProperty rdf:resource=\"http://example.org/fwd#r\"/>
        <owl:someValuesFrom rdf:resource=\"http://example.org/fwd#B\"/>
      </owl:Restriction>
    </owl:disjointWith>
  </owl:Restriction>
  <owl:AllDisjointClasses>
    <owl:members rdf:parseType=\"Collection\">
      <rdf:Description rdf:about=\"http://example.org/fwd#A\"/>
      <rdf:Description rdf:about=\"http://example.org/fwd#B\"/>
      <rdf:Description rdf:about=\"http://example.org/fwd#C\"/>
    </owl:members>
  </owl:AllDisjointClasses>
</rdf:RDF>"

#guard checkDocParity forwardNodeIdXML true
#guard checkDocParity forwardNodeIdXML false

/-! ### 3. Late Declarations, Out-of-Order Header, and `parseType="Resource"|"Literal"` -/

private def lateDeclAndExoticXML : String := "<?xml version=\"1.0\"?>
<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"
         xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"
         xmlns:owl=\"http://www.w3.org/2002/07/owl#\"
         xmlns:ex=\"http://example.org/late#\">
  <owl:Class rdf:about=\"http://example.org/late#A\">
    <ex:lateAnnot><![CDATA[raw <tag> & text &#65; &#x42;]]></ex:lateAnnot>
    <rdfs:subClassOf>
      <owl:Restriction>
        <owl:onProperty rdf:resource=\"http://example.org/late#lateDP\"/>
        <owl:someValuesFrom rdf:resource=\"http://www.w3.org/2001/XMLSchema#integer\"/>
      </owl:Restriction>
    </rdfs:subClassOf>
  </owl:Class>
  <owl:Ontology rdf:about=\"http://example.org/late\"/>
  <owl:AnnotationProperty rdf:about=\"http://example.org/late#lateAnnot\"/>
  <owl:DatatypeProperty rdf:about=\"http://example.org/late#lateDP\"/>
  <owl:NamedIndividual rdf:about=\"http://example.org/late#i1\">
    <ex:lateAnnot rdf:parseType=\"Literal\"><span class=\"x\">ok</span></ex:lateAnnot>
  </owl:NamedIndividual>
</rdf:RDF>"

#guard checkDocParity lateDeclAndExoticXML true
#guard checkDocParity lateDeclAndExoticXML false

/-! ### 4. Multi-Document Cross-Syntax Import Closure (`AllDecl(G)` Sharing) -/

private def importedVocabTTL : String :=
"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix ex: <http://example.org/imp#> .
<http://example.org/vocab> a owl:Ontology .
ex:importedAnnot a owl:AnnotationProperty .
ex:importedDP a owl:DatatypeProperty .
"

private def importingRootXML : String := "<?xml version=\"1.0\"?>
<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"
         xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"
         xmlns:owl=\"http://www.w3.org/2002/07/owl#\"
         xmlns:ex=\"http://example.org/imp#\">
  <owl:Ontology rdf:about=\"http://example.org/root\">
    <owl:imports rdf:resource=\"http://example.org/vocab\"/>
  </owl:Ontology>
  <owl:Class rdf:about=\"http://example.org/imp#C\">
    <ex:importedAnnot>metadata from imported decl</ex:importedAnnot>
    <rdfs:subClassOf>
      <owl:Restriction>
        <owl:onProperty rdf:resource=\"http://example.org/imp#importedDP\"/>
        <owl:someValuesFrom rdf:resource=\"http://www.w3.org/2001/XMLSchema#string\"/>
      </owl:Restriction>
    </rdfs:subClassOf>
  </owl:Class>
</rdf:RDF>"

#guard checkClosureParity importingRootXML [("http://example.org/vocab", importedVocabTTL)] true
#guard checkClosureParity importingRootXML [("http://example.org/vocab", importedVocabTTL)] false

/-! ### 5. Error & Strict Unconsumed Triple Parity -/

private def malformedUnconsumedXML : String := "<?xml version=\"1.0\"?>
<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"
         xmlns:owl=\"http://www.w3.org/2002/07/owl#\"
         xmlns:ex=\"http://example.org/bad#\">
  <rdf:Description rdf:nodeID=\"b1\">
    <rdf:first rdf:resource=\"http://example.org/bad#X\"/>
  </rdf:Description>
</rdf:RDF>"

#guard checkDocParity malformedUnconsumedXML true

private def duplicateHeaderXML : String := "<?xml version=\"1.0\"?>
<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"
         xmlns:owl=\"http://www.w3.org/2002/07/owl#\">
  <owl:Ontology rdf:about=\"http://example.org/o1\"/>
  <owl:Ontology rdf:about=\"http://example.org/o2\"/>
</rdf:RDF>"

#guard checkDocParity duplicateHeaderXML true
#guard checkDocParity duplicateHeaderXML false

/-! ### 6. SWRL Rules in RDF/XML Parity -/

private def swrlXML : String :=
  (Sabrina.OWL2.RDF.Serialize.renderRDFXML
    (encodeOntologyRDF
      [⟨.cls, "http://example.org/s#A"⟩, ⟨.cls, "http://example.org/s#B"⟩, ⟨.objectProperty, "http://example.org/s#r"⟩]
      [.subClassOf (.named "http://example.org/s#A") (.named "http://example.org/s#B")]
      (some "http://example.org/s") none []
      [{ body := [.classAtom (.named "http://example.org/s#A") (.var "urn:swrl:var#x")],
         head := [.classAtom (.named "http://example.org/s#B") (.var "urn:swrl:var#x")] }])).toOption.getD ""

#guard checkDocParity swrlXML true
#guard checkDocParity swrlXML false

end SabrinaTests.StreamingRDFXML
