import Init.Data.List.Lemmas

/-! Typed logical syntax for OWL 2 Direct Semantics. Boolean lists have binary
forms and list constructors below. Data ranges have the arity of the standard
datatype map, namely one. An ontology is supplied as an axiom closure. -/

namespace Sabrina.OWL2

abbrev IRI := String

def thing : IRI := "http://www.w3.org/2002/07/owl#Thing"
def nothing : IRI := "http://www.w3.org/2002/07/owl#Nothing"
def topObjectProperty : IRI := "http://www.w3.org/2002/07/owl#topObjectProperty"
def bottomObjectProperty : IRI := "http://www.w3.org/2002/07/owl#bottomObjectProperty"
def topDataProperty : IRI := "http://www.w3.org/2002/07/owl#topDataProperty"
def bottomDataProperty : IRI := "http://www.w3.org/2002/07/owl#bottomDataProperty"
def literalDatatype : IRI := "http://www.w3.org/2000/01/rdf-schema#Literal"

inductive Individual where
  | named (iri : IRI)
  | anonymous (document localId : String)
  deriving DecidableEq, Hashable, Repr

inductive ObjectProperty where
  | named (iri : IRI)
  | inverse (iri : IRI)
  deriving DecidableEq, Repr

def ObjectProperty.converse : ObjectProperty → ObjectProperty
  | .named r => .inverse r
  | .inverse r => .named r

structure Literal where
  lexical : String
  datatype : IRI
  deriving DecidableEq, Repr

structure Facet where
  name : IRI
  bound : Literal
  deriving DecidableEq, Repr

inductive DataRange where
  | datatype (iri : IRI)
  | complement (body : DataRange)
  | intersection (a b : DataRange)
  | union (a b : DataRange)
  | oneOf (literals : List Literal)
  | restriction (datatype : IRI) (facets : List Facet)
  deriving DecidableEq, Repr

def DataRange.intersect (ranges : List DataRange) : DataRange :=
  ranges.foldr .intersection (.datatype literalDatatype)

def DataRange.unite (ranges : List DataRange) : DataRange :=
  ranges.foldr .union (.complement (.datatype literalDatatype))

/-! Structural hashes of the components of class expressions. `ClassExpr.hashCode` caches
    them per node (a computed field), so hashing an expression for a hash map is constant time
    instead of rehashing every IRI string it contains. -/

def Individual.shash : Individual → UInt64
  | .named s => mixHash 1 (hash s)
  | .anonymous d l => mixHash 2 (mixHash (hash d) (hash l))

def ObjectProperty.shash : ObjectProperty → UInt64
  | .named s => mixHash 3 (hash s)
  | .inverse s => mixHash 4 (hash s)

def Literal.shash (l : Literal) : UInt64 := mixHash (hash l.lexical) (hash l.datatype)

def DataRange.shash : DataRange → UInt64
  | .datatype s => mixHash 10 (hash s)
  | .complement r => mixHash 11 r.shash
  | .intersection a b => mixHash 12 (mixHash a.shash b.shash)
  | .union a b => mixHash 13 (mixHash a.shash b.shash)
  | .oneOf ls => mixHash 14 (ls.foldl (fun h l => mixHash h l.shash) 7)
  | .restriction s fs =>
    mixHash 15 (mixHash (hash s) (fs.foldl (fun h f => mixHash h (mixHash (hash f.name) f.bound.shash)) 7))

inductive ClassExpr where
  | named (iri : IRI)
  | complement (body : ClassExpr)
  | intersection (a b : ClassExpr)
  | union (a b : ClassExpr)
  | oneOf (individuals : List Individual)
  | objectSome (role : ObjectProperty) (filler : ClassExpr)
  | objectAll (role : ObjectProperty) (filler : ClassExpr)
  | objectValue (role : ObjectProperty) (value : Individual)
  | objectSelf (role : ObjectProperty)
  | objectMin (count : Nat) (role : ObjectProperty) (filler : ClassExpr)
  | objectMax (count : Nat) (role : ObjectProperty) (filler : ClassExpr)
  | objectExact (count : Nat) (role : ObjectProperty) (filler : ClassExpr)
  | dataSome (role : IRI) (range : DataRange)
  | dataAll (role : IRI) (range : DataRange)
  | dataValue (role : IRI) (value : Literal)
  | dataMin (count : Nat) (role : IRI) (range : DataRange)
  | dataMax (count : Nat) (role : IRI) (range : DataRange)
  | dataExact (count : Nat) (role : IRI) (range : DataRange)
with
  @[computed_field] hashCode : ClassExpr → UInt64
    | .named s => mixHash 20 (hash s)
    | .complement c => mixHash 21 c.hashCode
    | .intersection a b => mixHash 22 (mixHash a.hashCode b.hashCode)
    | .union a b => mixHash 23 (mixHash a.hashCode b.hashCode)
    | .oneOf is => mixHash 24 (is.foldl (fun h i => mixHash h i.shash) 7)
    | .objectSome r c => mixHash 25 (mixHash r.shash c.hashCode)
    | .objectAll r c => mixHash 26 (mixHash r.shash c.hashCode)
    | .objectValue r a => mixHash 27 (mixHash r.shash a.shash)
    | .objectSelf r => mixHash 28 r.shash
    | .objectMin n r c => mixHash 29 (mixHash (hash n) (mixHash r.shash c.hashCode))
    | .objectMax n r c => mixHash 30 (mixHash (hash n) (mixHash r.shash c.hashCode))
    | .objectExact n r c => mixHash 31 (mixHash (hash n) (mixHash r.shash c.hashCode))
    | .dataSome r d => mixHash 32 (mixHash (hash r) d.shash)
    | .dataAll r d => mixHash 33 (mixHash (hash r) d.shash)
    | .dataValue r l => mixHash 34 (mixHash (hash r) l.shash)
    | .dataMin n r d => mixHash 35 (mixHash (hash n) (mixHash (hash r) d.shash))
    | .dataMax n r d => mixHash 36 (mixHash (hash n) (mixHash (hash r) d.shash))
    | .dataExact n r d => mixHash 37 (mixHash (hash n) (mixHash (hash r) d.shash))
  deriving DecidableEq, Repr

def ClassExpr.intersect (classes : List ClassExpr) : ClassExpr :=
  classes.foldr .intersection (.named thing)

def ClassExpr.unite (classes : List ClassExpr) : ClassExpr :=
  classes.foldr .union (.named nothing)

inductive Axiom where
  | subClassOf (sub sup : ClassExpr)
  | equivalentClasses (classes : List ClassExpr)
  | disjointClasses (classes : List ClassExpr)
  | disjointUnion (head : IRI) (classes : List ClassExpr)
  | subObjectProperty (sub sup : ObjectProperty)
  | subObjectPropertyChain (body : List ObjectProperty) (sup : ObjectProperty)
  | equivalentObjectProperties (roles : List ObjectProperty)
  | disjointObjectProperties (roles : List ObjectProperty)
  | inverseObjectProperties (r s : ObjectProperty)
  | objectPropertyDomain (role : ObjectProperty) (domain : ClassExpr)
  | objectPropertyRange (role : ObjectProperty) (range : ClassExpr)
  | functionalObjectProperty (role : ObjectProperty)
  | inverseFunctionalObjectProperty (role : ObjectProperty)
  | reflexiveObjectProperty (role : ObjectProperty)
  | irreflexiveObjectProperty (role : ObjectProperty)
  | symmetricObjectProperty (role : ObjectProperty)
  | asymmetricObjectProperty (role : ObjectProperty)
  | transitiveObjectProperty (role : ObjectProperty)
  | subDataProperty (sub sup : IRI)
  | equivalentDataProperties (roles : List IRI)
  | disjointDataProperties (roles : List IRI)
  | dataPropertyDomain (role : IRI) (domain : ClassExpr)
  | dataPropertyRange (role : IRI) (range : DataRange)
  | functionalDataProperty (role : IRI)
  | datatypeDefinition (datatype : IRI) (range : DataRange)
  | hasKey (domain : ClassExpr) (objectRoles : List ObjectProperty) (dataRoles : List IRI)
  | sameIndividuals (individuals : List Individual)
  | differentIndividuals (individuals : List Individual)
  | classAssertion (c : ClassExpr) (i : Individual)
  | objectAssertion (role : ObjectProperty) (subject value : Individual)
  | negativeObjectAssertion (role : ObjectProperty) (subject value : Individual)
  | dataAssertion (role : IRI) (subject : Individual) (value : Literal)
  | negativeDataAssertion (role : IRI) (subject : Individual) (value : Literal)
  deriving DecidableEq, Repr

abbrev Ontology := List Axiom

end Sabrina.OWL2
