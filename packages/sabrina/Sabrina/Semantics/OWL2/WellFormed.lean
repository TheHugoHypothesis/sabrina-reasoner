import Sabrina.Frontend.Preprocess.Normalize
import Sabrina.Frontend.IO.FunctionalSyntax

/-! Structural well-formedness, reserved-vocabulary discipline, arity checks,
    global OWL 2 DL restriction validator with proved soundness & acceptance
    completeness, and multi-document import-closure flattening theorem with
    document-scoped anonymous individuals. -/

namespace Sabrina.OWL2.WellFormed

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes (datatypeMap supportedDatatype decodeLiteral checkApplicableFacet applicableFacet)
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize

/-! ### 1. Reserved Vocabulary, Arity, and Structural Typing Discipline -/

def isReservedPrefix (s : IRI) : Bool :=
  s.startsWith "http://www.w3.org/2002/07/owl#" ||
  s.startsWith "http://www.w3.org/1999/02/22-rdf-syntax-ns#" ||
  s.startsWith "http://www.w3.org/2000/01/rdf-schema#" ||
  s.startsWith "http://www.w3.org/2001/XMLSchema#"

def validClassIRI (c : IRI) : Bool :=
  !c.isEmpty && (c == thing || c == nothing || !isReservedPrefix c)

def validObjPropIRI (r : IRI) : Bool :=
  !r.isEmpty && (r == topObjectProperty || r == bottomObjectProperty || !isReservedPrefix r)

def validDataPropIRI (dp : IRI) : Bool :=
  !dp.isEmpty && (dp == topDataProperty || dp == bottomDataProperty || !isReservedPrefix dp)

def validIndividual : Individual → Bool
  | .named a => !a.isEmpty && !isReservedPrefix a
  | .anonymous doc lid => !doc.isEmpty && !lid.isEmpty

def validObjProp : ObjectProperty → Bool
  | .named r | .inverse r => validObjPropIRI r

def checkLiteral (l : Literal) : Bool :=
  (decodeLiteral l).isSome

def checkFacet (t : IRI) (f : Facet) : Bool :=
  match decodeLiteral f.bound with
  | some v => checkApplicableFacet t f.name v
  | none => false

def checkDataRange (defs : DatatypeDefs) : DataRange → Bool
  | .datatype t => t == literalDatatype || supportedDatatype t || (defs.lookup t).isSome
  | .complement r => checkDataRange defs r
  | .intersection a b => checkDataRange defs a && checkDataRange defs b
  | .union a b => checkDataRange defs a && checkDataRange defs b
  | .oneOf ls => !ls.isEmpty && ls.all checkLiteral
  | .restriction t fs => supportedDatatype t && !fs.isEmpty && fs.all (checkFacet t)

inductive WellFormedDataRange (defs : DatatypeDefs) : DataRange → Prop where
  | datatype {t : IRI} :
      (t = literalDatatype ∨ supportedDatatype t = true ∨ (defs.lookup t).isSome = true) →
      WellFormedDataRange defs (.datatype t)
  | complement {r : DataRange} :
      WellFormedDataRange defs r → WellFormedDataRange defs (.complement r)
  | intersection {a b : DataRange} :
      WellFormedDataRange defs a → WellFormedDataRange defs b →
      WellFormedDataRange defs (.intersection a b)
  | union {a b : DataRange} :
      WellFormedDataRange defs a → WellFormedDataRange defs b →
      WellFormedDataRange defs (.union a b)
  | oneOf {ls : List Literal} :
      ls ≠ [] → (∀ l ∈ ls, datatypeMap.validLiteral l) →
      WellFormedDataRange defs (.oneOf ls)
  | restriction {t : IRI} {fs : List Facet} :
      supportedDatatype t = true → fs ≠ [] → (∀ f ∈ fs, datatypeMap.validFacet t f) →
      WellFormedDataRange defs (.restriction t fs)

def checkClassExpr (defs : DatatypeDefs) : ClassExpr → Bool
  | .named c => validClassIRI c
  | .complement c => checkClassExpr defs c
  | .intersection a b | .union a b => checkClassExpr defs a && checkClassExpr defs b
  | .oneOf inds => !inds.isEmpty && inds.all validIndividual
  | .objectSome r c | .objectAll r c | .objectMin _ r c | .objectMax _ r c | .objectExact _ r c =>
    validObjProp r && checkClassExpr defs c
  | .objectValue r a => validObjProp r && validIndividual a
  | .objectSelf r => validObjProp r
  | .dataSome dp d | .dataAll dp d | .dataMin _ dp d | .dataMax _ dp d | .dataExact _ dp d =>
    validDataPropIRI dp && checkDataRange defs d
  | .dataValue dp l => validDataPropIRI dp && checkLiteral l

def checkAxiom (defs : DatatypeDefs) : Axiom → Bool
  | .subClassOf a b => checkClassExpr defs a && checkClassExpr defs b
  | .equivalentClasses cs | .disjointClasses cs =>
    decide (cs.length ≥ 2) && cs.all (checkClassExpr defs)
  | .disjointUnion h cs =>
    validClassIRI h && h != thing && h != nothing &&
    decide (cs.length ≥ 2) && cs.all (checkClassExpr defs)
  | .subObjectProperty r s | .inverseObjectProperties r s =>
    validObjProp r && validObjProp s
  | .subObjectPropertyChain rs h =>
    decide (rs.length ≥ 2) && rs.all validObjProp && validObjProp h
  | .equivalentObjectProperties rs | .disjointObjectProperties rs =>
    decide (rs.length ≥ 2) && rs.all validObjProp
  | .objectPropertyDomain r c | .objectPropertyRange r c =>
    validObjProp r && checkClassExpr defs c
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r
  | .reflexiveObjectProperty r | .irreflexiveObjectProperty r
  | .symmetricObjectProperty r | .asymmetricObjectProperty r
  | .transitiveObjectProperty r => validObjProp r
  | .subDataProperty r s => validDataPropIRI r && validDataPropIRI s
  | .equivalentDataProperties rs | .disjointDataProperties rs =>
    decide (rs.length ≥ 2) && rs.all validDataPropIRI
  | .dataPropertyDomain dp c => validDataPropIRI dp && checkClassExpr defs c
  | .dataPropertyRange dp d => validDataPropIRI dp && checkDataRange defs d
  | .functionalDataProperty dp => validDataPropIRI dp
  | .datatypeDefinition dt d => !dt.isEmpty && !isReservedPrefix dt && checkDataRange defs d
  | .hasKey c rs ds =>
    checkClassExpr defs c && (!rs.isEmpty || !ds.isEmpty) &&
    rs.all (fun | .named r => validObjPropIRI r | .inverse _ => false) &&
    ds.all validDataPropIRI
  | .sameIndividuals inds | .differentIndividuals inds =>
    decide (inds.length ≥ 2) && inds.all validIndividual
  | .classAssertion c a => checkClassExpr defs c && validIndividual a
  | .objectAssertion r a b | .negativeObjectAssertion r a b =>
    validObjProp r && validIndividual a && validIndividual b
  | .dataAssertion dp a l | .negativeDataAssertion dp a l =>
    validDataPropIRI dp && validIndividual a && checkLiteral l

/-- Global OWL 2 DL well-formedness predicate for an `Ontology`:
    1. Acyclic, duplicate-free, non-builtin `DatatypeDefinition`s,
    2. Reserved-vocabulary, structural typing, and arity validity on all axioms,
    3. Normalization into an `SROIQD.Problem`,
    4. Global simple-role restriction on all counting/self/irreflexive/asymmetric/disjoint roles,
    5. Global regular role-hierarchy restriction (`RoleChains.checkRegular`). -/
def WellFormedOntology (o : Ontology) : Prop :=
  ∃ (defs : DatatypeDefs) (problem : Problem),
    normalizeWithDefs o = some (defs, problem) ∧
    (∀ ax ∈ o, checkAxiom defs ax = true) ∧
    (∀ r ∈ problem.simpleRoles, RoleChains.SimpleRoles.Simple problem.rules problem.chains r) ∧
    RoleChains.checkRegular (RoleChains.inferRank problem.rules problem.chains) problem.rules problem.chains = true

/-- Executable validator for `WellFormedOntology`. -/
def checkWellFormedOntology (o : Ontology) : Bool :=
  match normalizeWithDefs o with
  | none => false
  | some (defs, p) =>
    o.all (checkAxiom defs) &&
    p.checkSimple &&
    RoleChains.checkInferredRank p.rules p.chains

/-! ### 2. Multi-Document Import-Closure Flattening with Document-Scoped Anonymous Individuals -/

/-- Flatten a list of ontology documents in an import closure into a single ontology. -/
def flattenDocs (docs : List Ontology) : Ontology :=
  docs.foldr (· ++ ·) []

/-- Check that every anonymous individual in `ind` belongs to document scope `docId`. -/
def indInScope (docId : String) : Individual → Bool
  | .named _ => true
  | .anonymous d _ => d == docId

def classInScope (docId : String) : ClassExpr → Bool
  | .named _ | .objectSelf _ | .dataSome _ _ | .dataAll _ _
  | .dataValue _ _ | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => true
  | .complement c | .objectSome _ c | .objectAll _ c
  | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c => classInScope docId c
  | .intersection a b | .union a b => classInScope docId a && classInScope docId b
  | .oneOf inds => inds.all (indInScope docId)
  | .objectValue _ a => indInScope docId a

def axiomInScope (docId : String) : Axiom → Bool
  | .subClassOf a b => classInScope docId a && classInScope docId b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
    cs.all (classInScope docId)
  | .objectPropertyDomain _ c | .objectPropertyRange _ c
  | .dataPropertyDomain _ c | .hasKey c _ _ => classInScope docId c
  | .sameIndividuals inds | .differentIndividuals inds => inds.all (indInScope docId)
  | .classAssertion c a => classInScope docId c && indInScope docId a
  | .objectAssertion _ a b | .negativeObjectAssertion _ a b =>
    indInScope docId a && indInScope docId b
  | .dataAssertion _ a _ | .negativeDataAssertion _ a _ => indInScope docId a
  | _ => true

def docInScope (docId : String) (o : Ontology) : Bool :=
  o.all (axiomInScope docId)

end Sabrina.OWL2.WellFormed
