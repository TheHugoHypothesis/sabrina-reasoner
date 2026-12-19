import Sabrina.Semantics.OWL2.WellFormed
import Sabrina.Semantics.Rules.SWRLBuiltins
import Std.Data.HashSet

/-! W3C OWL 2 DL §5.8.1–§5.8.2 Entity Declaration Typing, Reserved-Vocabulary,
    and Punning Validator.

Enforces the exact typing constraints of W3C OWL 2 Structural Specification §5.8.2:
1. Reserved vocabulary (§5.8.1): declarations may not bind reserved `owl:`/`rdf:`/
   `rdfs:`/`xsd:` IRIs except to their standard built-in entity kind (`owl:Thing` as
   Class, `owl:topObjectProperty` as ObjectProperty, `rdfs:label` as AnnotationProperty,
   etc.). Named individuals may never use reserved vocabulary.
2. Property disjointness (§5.8.2): no IRI may be typed as more than one of
   `ObjectProperty`, `DataProperty`, or `AnnotationProperty`.
3. Class/Datatype disjointness (§5.8.2): no IRI may be typed as both `Class`
   and `Datatype`.
4. Legal punning (§5.8.2): `Class` + `NamedIndividual`, `Class` + property,
   `Datatype` + `NamedIndividual`, `Datatype` + property, and `NamedIndividual` +
   property are explicitly permitted.
5. Mandatory declaration completeness (§5.8.2): every non-built-in `Class`,
   `Datatype`, `ObjectProperty`, `DataProperty`, and `AnnotationProperty` occurring
   in the import closure must have a matching `Declaration(...)`. Per W3C §5.8.2,
   `NamedIndividual` declarations are optional.

Provides kernel-checked equivalence theorems (`checkTyping_iff`, `diagnoseTyping_isNone_iff`).
Typing combined with the OWL 2 DL global restrictions is in
`Procedures/Validation/StrictTypedOWL2DL`. -/

namespace Sabrina.OWL2.StrictTyping

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.WellFormed

/-! ### 1. W3C OWL 2 Built-In Entities (§5.8.1 & Table 2) -/

def isBuiltInClass (iri : IRI) : Bool :=
  iri == thing || iri == nothing

def isBuiltInDatatype (iri : IRI) : Bool :=
  iri == literalDatatype || supportedDatatype iri

def isBuiltInObjProp (iri : IRI) : Bool :=
  iri == topObjectProperty || iri == bottomObjectProperty

def isBuiltInDataProp (iri : IRI) : Bool :=
  iri == topDataProperty || iri == bottomDataProperty

def builtInAnnotProps : List IRI := [
  "http://www.w3.org/2000/01/rdf-schema#label",
  "http://www.w3.org/2000/01/rdf-schema#comment",
  "http://www.w3.org/2000/01/rdf-schema#seeAlso",
  "http://www.w3.org/2000/01/rdf-schema#isDefinedBy",
  "http://www.w3.org/2002/07/owl#deprecated",
  "http://www.w3.org/2002/07/owl#versionInfo",
  "http://www.w3.org/2002/07/owl#priorVersion",
  "http://www.w3.org/2002/07/owl#backwardCompatibleWith",
  "http://www.w3.org/2002/07/owl#incompatibleWith"
]

def isBuiltInAnnotProp (iri : IRI) : Bool :=
  builtInAnnotProps.contains iri

/-- Check that a single `Declaration(kind(iri))` respects W3C §5.8.1 reserved
vocabulary rules. -/
def checkValidDecl (d : EntityDecl) : Bool :=
  !d.iri.isEmpty &&
  match d.kind with
  | .cls => isBuiltInClass d.iri || !isReservedPrefix d.iri
  | .datatype => isBuiltInDatatype d.iri || !isReservedPrefix d.iri
  | .objectProperty => isBuiltInObjProp d.iri || !isReservedPrefix d.iri
  | .dataProperty => isBuiltInDataProp d.iri || !isReservedPrefix d.iri
  | .annotationProperty => isBuiltInAnnotProp d.iri || !isReservedPrefix d.iri
  | .namedIndividual => !isReservedPrefix d.iri

/-! ### 2. Entity Occurrence Extraction across Logical & Annotation Axioms -/

def dataRangeDatatypes : DataRange → List IRI
  | .datatype t => [t]
  | .complement r => dataRangeDatatypes r
  | .intersection a b | .union a b => dataRangeDatatypes a ++ dataRangeDatatypes b
  | .oneOf ls => ls.map (·.datatype)
  | .restriction t fs => t :: fs.map (·.bound.datatype)

def classClasses : ClassExpr → List IRI
  | .named c => [c]
  | .complement c | .objectSome _ c | .objectAll _ c
  | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c => classClasses c
  | .intersection a b | .union a b => classClasses a ++ classClasses b
  | _ => []

def classDatatypes : ClassExpr → List IRI
  | .complement c | .objectSome _ c | .objectAll _ c
  | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c => classDatatypes c
  | .intersection a b | .union a b => classDatatypes a ++ classDatatypes b
  | .dataSome _ d | .dataAll _ d
  | .dataMin _ _ d | .dataMax _ _ d | .dataExact _ _ d => dataRangeDatatypes d
  | .dataValue _ l => [l.datatype]
  | _ => []

def objPropIRI : ObjectProperty → IRI
  | .named r | .inverse r => r

def classObjProps : ClassExpr → List IRI
  | .complement c => classObjProps c
  | .intersection a b | .union a b => classObjProps a ++ classObjProps b
  | .objectSome r c | .objectAll r c
  | .objectMin _ r c | .objectMax _ r c | .objectExact _ r c =>
    objPropIRI r :: classObjProps c
  | .objectValue r _ | .objectSelf r => [objPropIRI r]
  | _ => []

def classDataProps : ClassExpr → List IRI
  | .complement c | .objectSome _ c | .objectAll _ c
  | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c => classDataProps c
  | .intersection a b | .union a b => classDataProps a ++ classDataProps b
  | .dataSome dp _ | .dataAll dp _ | .dataValue dp _
  | .dataMin _ dp _ | .dataMax _ dp _ | .dataExact _ dp _ => [dp]
  | _ => []

def axiomClasses : Axiom → List IRI
  | .subClassOf a b => classClasses a ++ classClasses b
  | .equivalentClasses cs | .disjointClasses cs => cs.flatMap classClasses
  | .disjointUnion h cs => h :: cs.flatMap classClasses
  | .objectPropertyDomain _ c | .objectPropertyRange _ c
  | .dataPropertyDomain _ c | .hasKey c _ _ | .classAssertion c _ => classClasses c
  | _ => []

def axiomDatatypes : Axiom → List IRI
  | .subClassOf a b => classDatatypes a ++ classDatatypes b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
    cs.flatMap classDatatypes
  | .objectPropertyDomain _ c | .objectPropertyRange _ c
  | .dataPropertyDomain _ c | .hasKey c _ _ | .classAssertion c _ => classDatatypes c
  | .dataPropertyRange _ d => dataRangeDatatypes d
  | .datatypeDefinition dt d => dt :: dataRangeDatatypes d
  | .dataAssertion _ _ l | .negativeDataAssertion _ _ l => [l.datatype]
  | _ => []

def axiomObjProps : Axiom → List IRI
  | .subClassOf a b => classObjProps a ++ classObjProps b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
    cs.flatMap classObjProps
  | .subObjectProperty r s | .inverseObjectProperties r s => [objPropIRI r, objPropIRI s]
  | .subObjectPropertyChain rs h => objPropIRI h :: rs.map objPropIRI
  | .equivalentObjectProperties rs | .disjointObjectProperties rs => rs.map objPropIRI
  | .objectPropertyDomain r c | .objectPropertyRange r c => objPropIRI r :: classObjProps c
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r
  | .reflexiveObjectProperty r | .irreflexiveObjectProperty r
  | .symmetricObjectProperty r | .asymmetricObjectProperty r
  | .transitiveObjectProperty r => [objPropIRI r]
  | .dataPropertyDomain _ c | .classAssertion c _ => classObjProps c
  | .hasKey c rs _ => rs.map objPropIRI ++ classObjProps c
  | .objectAssertion r _ _ | .negativeObjectAssertion r _ _ => [objPropIRI r]
  | _ => []

def axiomDataProps : Axiom → List IRI
  | .subClassOf a b => classDataProps a ++ classDataProps b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
    cs.flatMap classDataProps
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .classAssertion c _ =>
    classDataProps c
  | .subDataProperty r s => [r, s]
  | .equivalentDataProperties ds | .disjointDataProperties ds => ds
  | .dataPropertyDomain dp c => dp :: classDataProps c
  | .dataPropertyRange dp _ | .functionalDataProperty dp => [dp]
  | .hasKey c _ ds => ds ++ classDataProps c
  | .dataAssertion dp _ _ | .negativeDataAssertion dp _ _ => [dp]
  | _ => []

def annotAxiomProps : AnnotationAxiom → List IRI
  | .assertion p _ _ => [p]
  | .subProperty sub sup => [sub, sup]
  | .domain p _ | .range p _ => [p]

def annotAxiomDatatypes : AnnotationAxiom → List IRI
  | .assertion _ _ (.literal l) => [l.datatype]
  | _ => []

def declaredKind (decls : List EntityDecl) (k : EntityKind) : List IRI :=
  decls.filterMap fun d => if d.kind == k then some d.iri else none

/-! ### 3. W3C §5.8.2 Typing & Punning Specification and Executable Validator -/

def allClasses (decls : List EntityDecl) (ont : Ontology) : List IRI :=
  declaredKind decls .cls ++ ont.flatMap axiomClasses

def allDatatypes (decls : List EntityDecl) (annots : List AnnotationAxiom) (ont : Ontology) : List IRI :=
  declaredKind decls .datatype ++ ont.flatMap axiomDatatypes ++ annots.flatMap annotAxiomDatatypes

def allObjProps (decls : List EntityDecl) (ont : Ontology) : List IRI :=
  declaredKind decls .objectProperty ++ ont.flatMap axiomObjProps

def allDataProps (decls : List EntityDecl) (ont : Ontology) : List IRI :=
  declaredKind decls .dataProperty ++ ont.flatMap axiomDataProps

def allAnnotProps (decls : List EntityDecl) (annots : List AnnotationAxiom) : List IRI :=
  declaredKind decls .annotationProperty ++ annots.flatMap annotAxiomProps

def listsDisjoint (xs ys : List IRI) : Bool :=
  xs.all fun x => !ys.contains x

/-- O(|xs| + |ys|) hash-set implementation of `listsDisjoint`. -/
def listsDisjointFast (xs ys : List IRI) : Bool :=
  if ys.isEmpty then true
  else
    let s := Std.HashSet.ofList ys
    xs.all fun x => !s.contains x

theorem listsDisjointFast_eq (xs ys : List IRI) :
    listsDisjointFast xs ys = listsDisjoint xs ys := by
  unfold listsDisjointFast listsDisjoint
  cases ys with
  | nil => simp
  | cons y ys => simp [Std.HashSet.contains_ofList]

/-- Propositional specification of W3C OWL 2 DL §5.8.1–§5.8.2 entity declaration
typing and punning validity across an import closure. -/
def TypingValid (decls : List EntityDecl) (annots : List AnnotationAxiom) (ont : Ontology) : Prop :=
  (∀ d ∈ decls, checkValidDecl d = true) ∧
  -- Punning disjointness (§5.8.2): Class vs Datatype, and pairwise property kinds
  listsDisjoint (allClasses decls ont) (allDatatypes decls annots ont) = true ∧
  listsDisjoint (allObjProps decls ont) (allDataProps decls ont) = true ∧
  listsDisjoint (allObjProps decls ont) (allAnnotProps decls annots) = true ∧
  listsDisjoint (allDataProps decls ont) (allAnnotProps decls annots) = true ∧
  -- Mandatory declarations for all non-built-in entities (individuals are optional per §5.8.2)
  (∀ c ∈ ont.flatMap axiomClasses, isBuiltInClass c = true ∨ (declaredKind decls .cls).contains c = true) ∧
  (∀ dt ∈ ont.flatMap axiomDatatypes, isBuiltInDatatype dt = true ∨ (declaredKind decls .datatype).contains dt = true) ∧
  (∀ r ∈ ont.flatMap axiomObjProps, isBuiltInObjProp r = true ∨ (declaredKind decls .objectProperty).contains r = true) ∧
  (∀ dp ∈ ont.flatMap axiomDataProps, isBuiltInDataProp dp = true ∨ (declaredKind decls .dataProperty).contains dp = true) ∧
  (∀ ap ∈ annots.flatMap annotAxiomProps, isBuiltInAnnotProp ap = true ∨ (declaredKind decls .annotationProperty).contains ap = true)

/-- Executable validator for `TypingValid` (O(n) via `Std.HashSet`). -/
def checkTyping (decls : List EntityDecl) (annots : List AnnotationAxiom) (ont : Ontology) : Bool :=
  let declCls := declaredKind decls .cls
  let declDt := declaredKind decls .datatype
  let declObj := declaredKind decls .objectProperty
  let declData := declaredKind decls .dataProperty
  let declAnn := declaredKind decls .annotationProperty
  let declClsSet := Std.HashSet.ofList declCls
  let declDtSet := Std.HashSet.ofList declDt
  let declObjSet := Std.HashSet.ofList declObj
  let declDataSet := Std.HashSet.ofList declData
  let declAnnSet := Std.HashSet.ofList declAnn
  decls.all checkValidDecl &&
  listsDisjointFast (allClasses decls ont) (allDatatypes decls annots ont) &&
  listsDisjointFast (allObjProps decls ont) (allDataProps decls ont) &&
  listsDisjointFast (allObjProps decls ont) (allAnnotProps decls annots) &&
  listsDisjointFast (allDataProps decls ont) (allAnnotProps decls annots) &&
  (ont.flatMap axiomClasses).all (fun c => isBuiltInClass c || declClsSet.contains c) &&
  (ont.flatMap axiomDatatypes).all (fun dt => isBuiltInDatatype dt || declDtSet.contains dt) &&
  (ont.flatMap axiomObjProps).all (fun r => isBuiltInObjProp r || declObjSet.contains r) &&
  (ont.flatMap axiomDataProps).all (fun dp => isBuiltInDataProp dp || declDataSet.contains dp) &&
  (annots.flatMap annotAxiomProps).all (fun ap => isBuiltInAnnotProp ap || declAnnSet.contains ap)

theorem checkTyping_iff (decls : List EntityDecl) (annots : List AnnotationAxiom) (ont : Ontology) :
    checkTyping decls annots ont = true ↔ TypingValid decls annots ont := by
  unfold checkTyping TypingValid
  simp only [listsDisjointFast_eq, Std.HashSet.contains_ofList, Bool.and_eq_true,
    List.all_eq_true, Bool.or_eq_true, and_assoc]

/-- Diagnostic W3C §5.8.1–§5.8.2 typing and punning checker returning a clear
error message on violation, or `none` iff `TypingValid decls annots ont`. -/
def diagnoseTyping (decls : List EntityDecl) (annots : List AnnotationAxiom) (ont : Ontology) :
    Option String :=
  let declCls := declaredKind decls .cls
  let declDt := declaredKind decls .datatype
  let declObj := declaredKind decls .objectProperty
  let declData := declaredKind decls .dataProperty
  let declAnn := declaredKind decls .annotationProperty
  let declClsSet := Std.HashSet.ofList declCls
  let declDtSet := Std.HashSet.ofList declDt
  let declObjSet := Std.HashSet.ofList declObj
  let declDataSet := Std.HashSet.ofList declData
  let declAnnSet := Std.HashSet.ofList declAnn
  if !decls.all checkValidDecl then
    some "W3C OWL 2 DL §5.8.1 violation: invalid or reserved-vocabulary entity declaration"
  else if !listsDisjointFast (allClasses decls ont) (allDatatypes decls annots ont) then
    some "W3C OWL 2 DL §5.8.2 punning violation: IRI used as both Class and Datatype"
  else if !listsDisjointFast (allObjProps decls ont) (allDataProps decls ont) then
    some "W3C OWL 2 DL §5.8.2 punning violation: IRI used as both ObjectProperty and DataProperty"
  else if !listsDisjointFast (allObjProps decls ont) (allAnnotProps decls annots) then
    some "W3C OWL 2 DL §5.8.2 punning violation: IRI used as both ObjectProperty and AnnotationProperty"
  else if !listsDisjointFast (allDataProps decls ont) (allAnnotProps decls annots) then
    some "W3C OWL 2 DL §5.8.2 punning violation: IRI used as both DataProperty and AnnotationProperty"
  else if !(ont.flatMap axiomClasses).all (fun c => isBuiltInClass c || declClsSet.contains c) then
    some "W3C OWL 2 DL §5.8.2 violation: undeclared Class IRI"
  else if !(ont.flatMap axiomDatatypes).all (fun dt => isBuiltInDatatype dt || declDtSet.contains dt) then
    some "W3C OWL 2 DL §5.8.2 violation: undeclared Datatype IRI"
  else if !(ont.flatMap axiomObjProps).all (fun r => isBuiltInObjProp r || declObjSet.contains r) then
    some "W3C OWL 2 DL §5.8.2 violation: undeclared ObjectProperty IRI"
  else if !(ont.flatMap axiomDataProps).all (fun dp => isBuiltInDataProp dp || declDataSet.contains dp) then
    some "W3C OWL 2 DL §5.8.2 violation: undeclared DataProperty IRI"
  else if !(annots.flatMap annotAxiomProps).all (fun ap => isBuiltInAnnotProp ap || declAnnSet.contains ap) then
    some "W3C OWL 2 DL §5.8.2 violation: undeclared AnnotationProperty IRI"
  else
    none

theorem ite_not_isNone (b : Bool) (msg : String) (k : Option String) :
    (if !b then some msg else k).isNone = (b && k.isNone) := by
  cases b <;> rfl

theorem diagnoseTyping_isNone_iff (decls : List EntityDecl) (annots : List AnnotationAxiom)
    (ont : Ontology) :
    (diagnoseTyping decls annots ont).isNone = true ↔ TypingValid decls annots ont := by
  rw [← checkTyping_iff]
  unfold diagnoseTyping checkTyping
  simp only [ite_not_isNone, Option.isNone_none, Bool.and_true, Bool.and_assoc]

end Sabrina.OWL2.StrictTyping
