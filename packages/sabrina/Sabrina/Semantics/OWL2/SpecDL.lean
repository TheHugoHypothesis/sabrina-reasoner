import Sabrina.Semantics.OWL2.Syntax
import Sabrina.Semantics.OWL2.DirectSemantics

/-! Independent propositional specification of OWL 2 DL validity, formalized
directly from the W3C Recommendation:

  "OWL 2 Web Ontology Language Structural Specification and Functional-Style
  Syntax (Second Edition)", 11 December 2012,
  https://www.w3.org/TR/owl2-syntax/

This module imports only the typed syntax (`Syntax`) and Direct Semantics
(`DirectSemantics`). It does not import `Normalize`, `WellFormed`,
`StrictTyping`, `StrictOWL2DL`, `Calculi`, `Logics/RoleChains`, or any
implementation module under `Sabrina/Semantics/Data`.

Scope and delegations:
- All predicates are in `Prop` and inspect an ontology `o : Ontology` solely via
  axiom membership (`ax ∈ o`), so duplicating or reordering axioms has no effect.
- The 33 built-in datatypes of Section 4 are listed explicitly (`owl2DatatypeMapIRIs`).
  The lexical spaces and facet spaces of each built-in datatype are the one part
  not redefined here: they are delegated to the parameter `d : DatatypeMap`
  (`d.builtin`, `d.validLiteral`, `d.validFacet`). For `xsd:pattern`, see the
  independent W3C XSD 1.1 Appendix G BNF grammar in
  `Sabrina.Semantics.Data.Datatypes.RegexGrammarCorrespondence`. Note that
  `datatypeMap.validFacet` validates `xsd:pattern` via `parseCompleteRegex`, while
  still accepting `rdf:langRange` values that are not basic language ranges; for
  `rdf:langRange`, `OWL2DLRegular datatypeMap` is wider than the W3C text.
- Entity declarations and typing constraints (Section 5.8) are omitted here because
  they are already formalized independently of the normalizer in
  `Sabrina.OWL2.StrictTyping.TypingValid`.
- Document-level metadata outside the typed logical axiom closure (`Syntax.Axiom`)
  — ontology/version IRIs (§3.1), imports (§3.4), annotations and annotation
  properties (§3.5, §5.5, §10), and RFC 3987 absolute-IRI parsing (§2.4) — are out
  of scope; IRIs are checked for non-emptiness and reserved-vocabulary compliance.
- `Syntax.DataRange` and `Syntax.ClassExpr` enforce binary arity (≥ 2) structurally
  for `DataIntersectionOf`, `DataUnionOf`, `ObjectIntersectionOf`, and
  `ObjectUnionOf`, and unary arity (1) for data ranges and `DataSomeValuesFrom` /
  `DataAllValuesFrom` (matching the standard OWL 2 datatype map where all datatypes
  have arity 1). -/

namespace Sabrina.OWL2.SpecDL

open Sabrina.OWL2

/-! ### Section 2.4: IRIs and the Reserved Vocabulary -/

/-- W3C §2.4 Table 2: prefix IRI for `rdf:`. -/
def rdfPrefix : IRI := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"

/-- W3C §2.4 Table 2: prefix IRI for `rdfs:`. -/
def rdfsPrefix : IRI := "http://www.w3.org/2000/01/rdf-schema#"

/-- W3C §2.4 Table 2: prefix IRI for `xsd:`. -/
def xsdPrefix : IRI := "http://www.w3.org/2001/XMLSchema#"

/-- W3C §2.4 Table 2: prefix IRI for `owl:`. -/
def owlPrefix : IRI := "http://www.w3.org/2002/07/owl#"

/-- Propositional string-prefix relation on character lists. -/
def HasPrefix (p s : IRI) : Prop :=
  p.toList <+: s.toList

/-- W3C §2.4: "IRIs with prefixes `rdf:`, `rdfs:`, `xsd:`, and `owl:` constitute
the reserved vocabulary of OWL 2." -/
def InReservedVocabulary (iri : IRI) : Prop :=
  HasPrefix rdfPrefix iri ∨ HasPrefix rdfsPrefix iri ∨
  HasPrefix xsdPrefix iri ∨ HasPrefix owlPrefix iri

/-! ### Section 4: The OWL 2 Datatype Map -/

/-- W3C §4.1–§4.8: the 33 datatypes in the OWL 2 datatype map (16 numeric,
2 floating-point, 8 string, 1 Boolean, 2 binary, 1 IRI, 2 date/time, 1 XML).
`rdfs:Literal` is intentionally excluded (it is not in the datatype map). -/
def owl2DatatypeMapIRIs : List IRI :=
  [ -- §4.1 Real Numbers, Decimal Numbers, and Integers (16)
    owlPrefix ++ "real",
    owlPrefix ++ "rational",
    xsdPrefix ++ "decimal",
    xsdPrefix ++ "integer",
    xsdPrefix ++ "nonNegativeInteger",
    xsdPrefix ++ "nonPositiveInteger",
    xsdPrefix ++ "positiveInteger",
    xsdPrefix ++ "negativeInteger",
    xsdPrefix ++ "long",
    xsdPrefix ++ "int",
    xsdPrefix ++ "short",
    xsdPrefix ++ "byte",
    xsdPrefix ++ "unsignedLong",
    xsdPrefix ++ "unsignedInt",
    xsdPrefix ++ "unsignedShort",
    xsdPrefix ++ "unsignedByte",
    -- §4.2 Floating-Point Numbers (2)
    xsdPrefix ++ "double",
    xsdPrefix ++ "float",
    -- §4.3 Strings (8)
    rdfPrefix ++ "PlainLiteral",
    xsdPrefix ++ "string",
    xsdPrefix ++ "normalizedString",
    xsdPrefix ++ "token",
    xsdPrefix ++ "language",
    xsdPrefix ++ "Name",
    xsdPrefix ++ "NCName",
    xsdPrefix ++ "NMTOKEN",
    -- §4.4 Boolean Values (1)
    xsdPrefix ++ "boolean",
    -- §4.5 Binary Data (2)
    xsdPrefix ++ "hexBinary",
    xsdPrefix ++ "base64Binary",
    -- §4.6 IRIs (1)
    xsdPrefix ++ "anyURI",
    -- §4.7 Time Instants (2)
    xsdPrefix ++ "dateTime",
    xsdPrefix ++ "dateTimeStamp",
    -- §4.8 XML Literals (1)
    rdfPrefix ++ "XMLLiteral" ]

/-- Membership in the 33-datatype OWL 2 datatype map of W3C §4. -/
def InOWL2DatatypeMap (dt : IRI) : Prop :=
  dt ∈ owl2DatatypeMapIRIs

/-! ### Sections 5.1–5.7: Entities, Individuals, and Literals -/

/-- W3C §5.1: "IRIs from the reserved vocabulary other than `owl:Thing` and
`owl:Nothing` MUST NOT be used to identify classes in an OWL 2 DL ontology." -/
def ValidClassIRI (c : IRI) : Prop :=
  c ≠ "" ∧ (c = thing ∨ c = nothing ∨ ¬ InReservedVocabulary c)

/-- W3C §5.2: "An IRI used to identify a datatype in an OWL 2 DL ontology MUST
- be `rdfs:Literal`, or
- identify a datatype in the OWL 2 datatype map (see Section 4), or
- not be in the reserved vocabulary of OWL 2 (see Section 2.4)." -/
def ValidDatatypeIRI (dt : IRI) : Prop :=
  dt ≠ "" ∧ (dt = literalDatatype ∨ InOWL2DatatypeMap dt ∨ ¬ InReservedVocabulary dt)

/-- W3C §5.3: "IRIs from the reserved vocabulary other than `owl:topObjectProperty`
and `owl:bottomObjectProperty` MUST NOT be used to identify object properties in
an OWL 2 DL ontology." -/
def ValidObjectPropertyIRI (r : IRI) : Prop :=
  r ≠ "" ∧ (r = topObjectProperty ∨ r = bottomObjectProperty ∨ ¬ InReservedVocabulary r)

/-- W3C §6.1: `ObjectPropertyExpression := ObjectProperty | InverseObjectProperty`. -/
def ValidObjectProperty : ObjectProperty → Prop
  | .named r | .inverse r => ValidObjectPropertyIRI r

/-- W3C §5.4: "IRIs from the reserved vocabulary other than `owl:topDataProperty`
and `owl:bottomDataProperty` MUST NOT be used to identify data properties in an
OWL 2 DL ontology." (Also §6.2: `DataPropertyExpression := DataProperty`.) -/
def ValidDataPropertyIRI (dp : IRI) : Prop :=
  dp ≠ "" ∧ (dp = topDataProperty ∨ dp = bottomDataProperty ∨ ¬ InReservedVocabulary dp)

/-- W3C §5.6.1: "IRIs from the reserved vocabulary MUST NOT be used to identify
named individuals in an OWL 2 DL ontology."
W3C §5.6.2 & §13.1: `AnonymousIndividual := nodeID` (non-empty document/local ID). -/
def ValidIndividual : Individual → Prop
  | .named a => a ≠ "" ∧ ¬ InReservedVocabulary a
  | .anonymous doc lid => doc ≠ "" ∧ lid ≠ ""

/-- W3C §5.7: "The lexical form of each literal occurring in an OWL 2 DL ontology
MUST belong to the lexical space of the literal's datatype."
W3C §9.4: "Furthermore, such datatypes [defined by datatype definitions] have
empty lexical spaces and therefore they MUST NOT occur in literals." -/
def ValidLiteral (d : DatatypeMap) (l : Literal) : Prop :=
  InOWL2DatatypeMap l.datatype ∧ d.validLiteral l

/-! ### Sections 6–9 & 13.2: Structural and Arity Constraints -/

/-- W3C §7 & §13.2: structural and arity validity of a `DataRange`:
- §7.1–§7.2 `DataIntersectionOf` / `DataUnionOf`: arity ≥ 2 (enforced by binary AST).
- §7.4 `DataOneOf := 'DataOneOf' '(' Literal { Literal } ')'` (≥ 1 literal).
- §7.5 `DatatypeRestriction := 'DatatypeRestriction' '(' Datatype constrainingFacet
  restrictionValue { constrainingFacet restrictionValue } ')'` (≥ 1 facet pair);
  "In an OWL 2 DL ontology, each pair `(F_i, v_i)` MUST be contained in the facet
  space of `DT` (see Section 4)."
- §9.4: "The datatypes defined by datatype definition axioms support no facets so
  they MUST NOT occur in datatype restrictions." -/
def ValidDataRange (d : DatatypeMap) : DataRange → Prop
  | .datatype dt => ValidDatatypeIRI dt
  | .complement r => ValidDataRange d r
  | .intersection a b => ValidDataRange d a ∧ ValidDataRange d b
  | .union a b => ValidDataRange d a ∧ ValidDataRange d b
  | .oneOf ls => ls ≠ [] ∧ ∀ l ∈ ls, ValidLiteral d l
  | .restriction dt fs =>
      InOWL2DatatypeMap dt ∧ fs ≠ [] ∧
      ∀ f ∈ fs, ValidLiteral d f.bound ∧ d.validFacet dt f

/-- W3C §8 & §13.2: structural and arity validity of a `ClassExpression`:
- §8.1.1–§8.1.2 `ObjectIntersectionOf` / `ObjectUnionOf`: arity ≥ 2 (binary AST).
- §8.1.4 `ObjectOneOf := 'ObjectOneOf' '(' Individual { Individual } ')'` (≥ 1).
- §8.2–§8.5 property restrictions and cardinalities (`Nat` is non-negative). -/
def ValidClassExpr (d : DatatypeMap) : ClassExpr → Prop
  | .named c => ValidClassIRI c
  | .complement c => ValidClassExpr d c
  | .intersection a b | .union a b => ValidClassExpr d a ∧ ValidClassExpr d b
  | .oneOf inds => inds ≠ [] ∧ ∀ a ∈ inds, ValidIndividual a
  | .objectSome r c | .objectAll r c
  | .objectMin _ r c | .objectMax _ r c | .objectExact _ r c =>
      ValidObjectProperty r ∧ ValidClassExpr d c
  | .objectValue r a => ValidObjectProperty r ∧ ValidIndividual a
  | .objectSelf r => ValidObjectProperty r
  | .dataSome dp dr | .dataAll dp dr
  | .dataMin _ dp dr | .dataMax _ dp dr | .dataExact _ dp dr =>
      ValidDataPropertyIRI dp ∧ ValidDataRange d dr
  | .dataValue dp l => ValidDataPropertyIRI dp ∧ ValidLiteral d l

/-- W3C §9 & §13.2: structural and arity validity of an `Axiom`:
- §9.1.2 `EquivalentClasses`: ≥ 2 class expressions.
- §9.1.3 `DisjointClasses`: ≥ 2 class expressions.
- §9.1.4 `DisjointUnion`: any `Class` (including `owl:Thing`/`owl:Nothing`) and
  ≥ 2 disjoint class expressions.
- §9.2.1 `ObjectPropertyChain`: ≥ 2 object property expressions.
- §9.2.2–§9.2.3 `EquivalentObjectProperties` / `DisjointObjectProperties`: ≥ 2.
- §9.3.2–§9.3.3 `EquivalentDataProperties` / `DisjointDataProperties`: ≥ 2.
- §9.4 `DatatypeDefinition`: `Datatype` and unary `DataRange`.
- §9.5 `HasKey`: "In each such axiom in an OWL ontology, `m` or `n` (or both)
  MUST be larger than zero"; allows arbitrary `ObjectPropertyExpression`s.
- §9.6.1–§9.6.2 `SameIndividual` / `DifferentIndividuals`: ≥ 2 individuals. -/
def ValidAxiom (d : DatatypeMap) : Axiom → Prop
  | .subClassOf a b => ValidClassExpr d a ∧ ValidClassExpr d b
  | .equivalentClasses cs | .disjointClasses cs =>
      2 ≤ cs.length ∧ ∀ c ∈ cs, ValidClassExpr d c
  | .disjointUnion h cs =>
      ValidClassIRI h ∧ 2 ≤ cs.length ∧ ∀ c ∈ cs, ValidClassExpr d c
  | .subObjectProperty r s | .inverseObjectProperties r s =>
      ValidObjectProperty r ∧ ValidObjectProperty s
  | .subObjectPropertyChain rs s =>
      2 ≤ rs.length ∧ (∀ r ∈ rs, ValidObjectProperty r) ∧ ValidObjectProperty s
  | .equivalentObjectProperties rs | .disjointObjectProperties rs =>
      2 ≤ rs.length ∧ ∀ r ∈ rs, ValidObjectProperty r
  | .objectPropertyDomain r c | .objectPropertyRange r c =>
      ValidObjectProperty r ∧ ValidClassExpr d c
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r
  | .reflexiveObjectProperty r | .irreflexiveObjectProperty r
  | .symmetricObjectProperty r | .asymmetricObjectProperty r
  | .transitiveObjectProperty r => ValidObjectProperty r
  | .subDataProperty r s => ValidDataPropertyIRI r ∧ ValidDataPropertyIRI s
  | .equivalentDataProperties rs | .disjointDataProperties rs =>
      2 ≤ rs.length ∧ ∀ r ∈ rs, ValidDataPropertyIRI r
  | .dataPropertyDomain dp c => ValidDataPropertyIRI dp ∧ ValidClassExpr d c
  | .dataPropertyRange dp dr => ValidDataPropertyIRI dp ∧ ValidDataRange d dr
  | .functionalDataProperty dp => ValidDataPropertyIRI dp
  | .datatypeDefinition dt dr => ValidDatatypeIRI dt ∧ ValidDataRange d dr
  | .hasKey c rs ds =>
      ValidClassExpr d c ∧ (rs ≠ [] ∨ ds ≠ []) ∧
      (∀ r ∈ rs, ValidObjectProperty r) ∧ (∀ dp ∈ ds, ValidDataPropertyIRI dp)
  | .sameIndividuals inds | .differentIndividuals inds =>
      2 ≤ inds.length ∧ ∀ a ∈ inds, ValidIndividual a
  | .classAssertion c a => ValidClassExpr d c ∧ ValidIndividual a
  | .objectAssertion r a b | .negativeObjectAssertion r a b =>
      ValidObjectProperty r ∧ ValidIndividual a ∧ ValidIndividual b
  | .dataAssertion dp a l | .negativeDataAssertion dp a l =>
      ValidDataPropertyIRI dp ∧ ValidIndividual a ∧ ValidLiteral d l

/-- Every axiom in `o` satisfies the reserved-vocabulary, literal/facet, and
arity constraints of W3C §§2.4, 4, 5.1–5.7, and 6–9. -/
def StructurallyValid (d : DatatypeMap) (o : Ontology) : Prop :=
  ∀ ax ∈ o, ValidAxiom d ax

/-! ### Section 11.1: Property Hierarchy and Simple Object Property Expressions -/

/-- The underlying `ObjectProperty` IRI of an `ObjectPropertyExpression`. -/
def objPropIRI : ObjectProperty → IRI
  | .named r | .inverse r => r

/-- Occurrence of object property IRI `p` in a `ClassExpr`. -/
def ObjPropOccursInClassExpr (p : IRI) : ClassExpr → Prop
  | .named _ | .oneOf _ | .dataSome _ _ | .dataAll _ _ | .dataValue _ _
  | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => False
  | .complement c => ObjPropOccursInClassExpr p c
  | .intersection a b | .union a b =>
      ObjPropOccursInClassExpr p a ∨ ObjPropOccursInClassExpr p b
  | .objectSome r c | .objectAll r c
  | .objectMin _ r c | .objectMax _ r c | .objectExact _ r c =>
      objPropIRI r = p ∨ ObjPropOccursInClassExpr p c
  | .objectValue r _ | .objectSelf r => objPropIRI r = p

/-- Occurrence of object property IRI `p` in an `Axiom`. -/
def ObjPropOccursInAxiom (p : IRI) : Axiom → Prop
  | .subClassOf a b => ObjPropOccursInClassExpr p a ∨ ObjPropOccursInClassExpr p b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
      ∃ c ∈ cs, ObjPropOccursInClassExpr p c
  | .subObjectProperty r s | .inverseObjectProperties r s =>
      objPropIRI r = p ∨ objPropIRI s = p
  | .subObjectPropertyChain rs s =>
      (∃ r ∈ rs, objPropIRI r = p) ∨ objPropIRI s = p
  | .equivalentObjectProperties rs | .disjointObjectProperties rs =>
      ∃ r ∈ rs, objPropIRI r = p
  | .objectPropertyDomain r c | .objectPropertyRange r c =>
      objPropIRI r = p ∨ ObjPropOccursInClassExpr p c
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r
  | .reflexiveObjectProperty r | .irreflexiveObjectProperty r
  | .symmetricObjectProperty r | .asymmetricObjectProperty r
  | .transitiveObjectProperty r => objPropIRI r = p
  | .dataPropertyDomain _ c | .classAssertion c _ => ObjPropOccursInClassExpr p c
  | .hasKey c rs _ => ObjPropOccursInClassExpr p c ∨ ∃ r ∈ rs, objPropIRI r = p
  | .objectAssertion r _ _ | .negativeObjectAssertion r _ _ => objPropIRI r = p
  | .subDataProperty _ _ | .equivalentDataProperties _ | .disjointDataProperties _
  | .dataPropertyRange _ _ | .functionalDataProperty _ | .datatypeDefinition _ _
  | .sameIndividuals _ | .differentIndividuals _
  | .dataAssertion _ _ _ | .negativeDataAssertion _ _ _ => False

/-- W3C §11.1: "The set `AllOPE(Ax)` of all object property expressions w.r.t.
`Ax` is the smallest set containing `OP` and `INV(OP)` for each object property
`OP` occurring in `Ax`." -/
def InAllOPE (o : Ontology) (r : ObjectProperty) : Prop :=
  ∃ ax ∈ o, ObjPropOccursInAxiom (objPropIRI r) ax

/-- W3C §11.1: "An object property expression `OPE` is composite in the set of
axioms `Ax` if
- `OPE` is equal to `owl:topObjectProperty` or `owl:bottomObjectProperty`, or
- `Ax` contains an axiom of the form
  - `SubObjectPropertyOf( ObjectPropertyChain( OPE1 ... OPEn ) OPE )` with `n > 1`, or
  - `SubObjectPropertyOf( ObjectPropertyChain( OPE1 ... OPEn ) INV(OPE) )` with `n > 1`, or
  - `TransitiveObjectProperty( OPE )`, or
  - `TransitiveObjectProperty( INV(OPE) )`."

Note: `ObjectInverseOf(owl:topObjectProperty)` and
`ObjectInverseOf(owl:bottomObjectProperty)` are also included so that `Composite`
is closed under `INV`, matching the other four clauses and the symmetry of the
top/bottom object properties. -/
def Composite (o : Ontology) (r : ObjectProperty) : Prop :=
  (r = .named topObjectProperty ∨ r = .inverse topObjectProperty ∨
   r = .named bottomObjectProperty ∨ r = .inverse bottomObjectProperty) ∨
  (∃ rs, .subObjectPropertyChain rs r ∈ o ∧ 1 < rs.length) ∨
  (∃ rs, .subObjectPropertyChain rs r.converse ∈ o ∧ 1 < rs.length) ∨
  .transitiveObjectProperty r ∈ o ∨
  .transitiveObjectProperty r.converse ∈ o

/-- W3C §11.1: "The relation `→` is the smallest relation on `AllOPE(Ax)` for
which the following conditions hold (`A → B` means that `→` holds for `A` and `B`):
- if `Ax` contains an axiom `SubObjectPropertyOf( OPE1 OPE2 )`, then `OPE1 → OPE2` holds;
- if `Ax` contains an axiom `EquivalentObjectProperties( OPE1 OPE2 )`, then
  `OPE1 → OPE2` and `OPE2 → OPE1` hold;
- if `Ax` contains an axiom `InverseObjectProperties( OPE1 OPE2 )`, then
  `OPE1 → INV(OPE2)` and `INV(OPE2) → OPE1` hold;
- if `Ax` contains an axiom `SymmetricObjectProperty( OPE )`, then `OPE → INV(OPE)` holds;
- if `OPE1 → OPE2` holds, then `INV(OPE1) → INV(OPE2)` holds as well."

Note: clause 2 is generalized to n-ary `EquivalentObjectProperties( OPE1 ... OPEn )`
(§9.2.2) by generating `OPE_i → OPE_j` for all `OPE_i, OPE_j` in the axiom. -/
inductive RoleStep (o : Ontology) : ObjectProperty → ObjectProperty → Prop where
  | sub {r s} : .subObjectProperty r s ∈ o → RoleStep o r s
  | equiv {rs r s} : .equivalentObjectProperties rs ∈ o → r ∈ rs → s ∈ rs →
      RoleStep o r s
  | invLR {r s} : .inverseObjectProperties r s ∈ o → RoleStep o r s.converse
  | invRL {r s} : .inverseObjectProperties r s ∈ o → RoleStep o s.converse r
  | symm {r} : .symmetricObjectProperty r ∈ o → RoleStep o r r.converse
  | conv {r s} : RoleStep o r s → RoleStep o r.converse s.converse

/-- W3C §11.1: "The property hierarchy relation `→*` is the reflexive-transitive
closure of `→`." -/
inductive RolePath (o : Ontology) : ObjectProperty → ObjectProperty → Prop where
  | refl (r) : RolePath o r r
  | step {r s} : RoleStep o r s → RolePath o r s
  | trans {r s t} : RolePath o r s → RolePath o s t → RolePath o r t

/-- W3C §11.1: "An object property expression `OPE` is simple in `Ax` if, for each
object property expression `OPE'` such that `OPE' →* OPE` holds, `OPE'` is not
composite." -/
def SimpleRole (o : Ontology) (r : ObjectProperty) : Prop :=
  ∀ r', RolePath o r' r → ¬ Composite o r'

/-! ### Section 11.2: Global Restrictions on the Axiom Closure -/

/-! #### 11.2.1 Restriction on `owl:topDataProperty` -/

/-- `owl:topDataProperty` does not occur anywhere in a `ClassExpr`. -/
def NoTopDataPropertyClass : ClassExpr → Prop
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ => True
  | .complement c | .objectSome _ c | .objectAll _ c
  | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
      NoTopDataPropertyClass c
  | .intersection a b | .union a b =>
      NoTopDataPropertyClass a ∧ NoTopDataPropertyClass b
  | .dataSome dp _ | .dataAll dp _ | .dataValue dp _
  | .dataMin _ dp _ | .dataMax _ dp _ | .dataExact _ dp _ =>
      dp ≠ topDataProperty

/-- `owl:topDataProperty` occurs in an `Axiom` only in the `superDataPropertyExpression`
position of `SubDataPropertyOf`. -/
def NoTopDataPropertyAxiom : Axiom → Prop
  | .subClassOf a b => NoTopDataPropertyClass a ∧ NoTopDataPropertyClass b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
      ∀ c ∈ cs, NoTopDataPropertyClass c
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .classAssertion c _ =>
      NoTopDataPropertyClass c
  | .subDataProperty sub _ => sub ≠ topDataProperty
  | .equivalentDataProperties rs | .disjointDataProperties rs =>
      ∀ dp ∈ rs, dp ≠ topDataProperty
  | .dataPropertyDomain dp c => dp ≠ topDataProperty ∧ NoTopDataPropertyClass c
  | .dataPropertyRange dp _ | .functionalDataProperty dp
  | .dataAssertion dp _ _ | .negativeDataAssertion dp _ _ =>
      dp ≠ topDataProperty
  | .hasKey c _ ds =>
      NoTopDataPropertyClass c ∧ ∀ dp ∈ ds, dp ≠ topDataProperty
  | .subObjectProperty _ _ | .subObjectPropertyChain _ _
  | .equivalentObjectProperties _ | .disjointObjectProperties _
  | .inverseObjectProperties _ _ | .functionalObjectProperty _
  | .inverseFunctionalObjectProperty _ | .reflexiveObjectProperty _
  | .irreflexiveObjectProperty _ | .symmetricObjectProperty _
  | .asymmetricObjectProperty _ | .transitiveObjectProperty _
  | .datatypeDefinition _ _ | .sameIndividuals _ | .differentIndividuals _
  | .objectAssertion _ _ _ | .negativeObjectAssertion _ _ _ => True

/-- W3C §11.2 (Restriction on `owl:topDataProperty`): "The `owl:topDataProperty`
property occurs in `Ax` only in the `superDataPropertyExpression` part of
`SubDataPropertyOf` axioms." -/
def TopDataPropertyRestriction (o : Ontology) : Prop :=
  ∀ ax ∈ o, NoTopDataPropertyAxiom ax

/-! #### 11.2.2 Restrictions on Datatypes -/

/-- Occurrence of datatype IRI `dt` in a `DataRange` (including literal datatypes). -/
def DatatypeOccursInDataRange (dt : IRI) : DataRange → Prop
  | .datatype t => t = dt
  | .complement r => DatatypeOccursInDataRange dt r
  | .intersection a b | .union a b =>
      DatatypeOccursInDataRange dt a ∨ DatatypeOccursInDataRange dt b
  | .oneOf ls => ∃ l ∈ ls, l.datatype = dt
  | .restriction t fs => t = dt ∨ ∃ f ∈ fs, f.bound.datatype = dt

/-- Occurrence of datatype IRI `dt` in a `ClassExpr`. -/
def DatatypeOccursInClassExpr (dt : IRI) : ClassExpr → Prop
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ => False
  | .complement c | .objectSome _ c | .objectAll _ c
  | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
      DatatypeOccursInClassExpr dt c
  | .intersection a b | .union a b =>
      DatatypeOccursInClassExpr dt a ∨ DatatypeOccursInClassExpr dt b
  | .dataSome _ dr | .dataAll _ dr
  | .dataMin _ _ dr | .dataMax _ _ dr | .dataExact _ _ dr =>
      DatatypeOccursInDataRange dt dr
  | .dataValue _ l => l.datatype = dt

/-- Occurrence of datatype IRI `dt` in an `Axiom`. -/
def DatatypeOccursInAxiom (dt : IRI) : Axiom → Prop
  | .subClassOf a b => DatatypeOccursInClassExpr dt a ∨ DatatypeOccursInClassExpr dt b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
      ∃ c ∈ cs, DatatypeOccursInClassExpr dt c
  | .objectPropertyDomain _ c | .objectPropertyRange _ c
  | .dataPropertyDomain _ c | .hasKey c _ _ | .classAssertion c _ =>
      DatatypeOccursInClassExpr dt c
  | .dataPropertyRange _ dr => DatatypeOccursInDataRange dt dr
  | .datatypeDefinition t dr => t = dt ∨ DatatypeOccursInDataRange dt dr
  | .dataAssertion _ _ l | .negativeDataAssertion _ _ l => l.datatype = dt
  | .subObjectProperty _ _ | .subObjectPropertyChain _ _
  | .equivalentObjectProperties _ | .disjointObjectProperties _
  | .inverseObjectProperties _ _ | .functionalObjectProperty _
  | .inverseFunctionalObjectProperty _ | .reflexiveObjectProperty _
  | .irreflexiveObjectProperty _ | .symmetricObjectProperty _
  | .asymmetricObjectProperty _ | .transitiveObjectProperty _
  | .subDataProperty _ _ | .equivalentDataProperties _ | .disjointDataProperties _
  | .functionalDataProperty _ | .sameIndividuals _ | .differentIndividuals _
  | .objectAssertion _ _ _ | .negativeObjectAssertion _ _ _ => False

/-- Datatype IRI `dt` occurs in some axiom of `o`. -/
def DatatypeOccursIn (dt : IRI) (o : Ontology) : Prop :=
  ∃ ax ∈ o, DatatypeOccursInAxiom dt ax

/-- `dt` has at least one `DatatypeDefinition` axiom in `o`. -/
def DefinedIn (o : Ontology) (dt : IRI) : Prop :=
  ∃ dr, .datatypeDefinition dt dr ∈ o

/-- `dt` is defined by a single distinct `DatatypeDefinition` axiom in `o`
(repeating the identical axiom does not create a second definition). -/
def DefinedBySingle (o : Ontology) (dt : IRI) : Prop :=
  ∃ dr, .datatypeDefinition dt dr ∈ o ∧ ∀ dr', .datatypeDefinition dt dr' ∈ o → dr' = dr

/-- W3C §11.2 (Restrictions on Datatypes):
"- Each datatype occurring in `Ax` satisfies exactly one of the following
   conditions: it is `rdfs:Literal`, or it is contained in the OWL 2 datatype
   map, or it is defined by a single datatype definition axiom in `Ax`.
 - A strict partial order (i.e., an irreflexive and transitive relation) `<` on
   the set of all datatypes in `Ax` exists such that, for each axiom of the form
   `DatatypeDefinition( DT DR )` and each datatype `DT1` occurring in `DR`, we
   have `DT1 < DT`."

Note (choice 10): the first two disjuncts forbid `DefinedIn o dt` (any
`DatatypeDefinition` for `rdfs:Literal` or a built-in datatype), rather than
merely `¬ DefinedBySingle o dt`. Read literally, "exactly one of" would allow
two different definitions of `xsd:integer` because it is then not "defined by a
single axiom". We keep the stricter version because the W3C explanation states
that datatype definitions must not redefine built-in datatypes. -/
def DatatypeRestrictions (o : Ontology) : Prop :=
  (∀ dt, DatatypeOccursIn dt o →
    (dt = literalDatatype ∧ ¬ InOWL2DatatypeMap dt ∧ ¬ DefinedIn o dt) ∨
    (dt ≠ literalDatatype ∧ InOWL2DatatypeMap dt ∧ ¬ DefinedIn o dt) ∨
    (dt ≠ literalDatatype ∧ ¬ InOWL2DatatypeMap dt ∧ DefinedBySingle o dt)) ∧
  (∃ lt : IRI → IRI → Prop,
    (∀ dt, ¬ lt dt dt) ∧
    (∀ a b c, lt a b → lt b c → lt a c) ∧
    (∀ dt dr, .datatypeDefinition dt dr ∈ o →
      ∀ dt1, DatatypeOccursInDataRange dt1 dr → lt dt1 dt))

/-! #### 11.2.3 Restriction on Simple Roles -/

/-- Every `ObjectMinCardinality`, `ObjectMaxCardinality`, `ObjectExactCardinality`,
and `ObjectHasSelf` sub-expression uses a simple object property expression. -/
def SimpleRolesInClassExpr (o : Ontology) : ClassExpr → Prop
  | .named _ | .oneOf _ | .objectValue _ _
  | .dataSome _ _ | .dataAll _ _ | .dataValue _ _
  | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => True
  | .complement c | .objectSome _ c | .objectAll _ c => SimpleRolesInClassExpr o c
  | .intersection a b | .union a b =>
      SimpleRolesInClassExpr o a ∧ SimpleRolesInClassExpr o b
  | .objectSelf r => SimpleRole o r
  | .objectMin _ r c | .objectMax _ r c | .objectExact _ r c =>
      SimpleRole o r ∧ SimpleRolesInClassExpr o c

/-- Simple-role requirement on a single axiom and all its class expressions. -/
def SimpleRolesInAxiom (o : Ontology) : Axiom → Prop
  | .subClassOf a b => SimpleRolesInClassExpr o a ∧ SimpleRolesInClassExpr o b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
      ∀ c ∈ cs, SimpleRolesInClassExpr o c
  | .objectPropertyDomain _ c | .objectPropertyRange _ c
  | .dataPropertyDomain _ c | .hasKey c _ _ | .classAssertion c _ =>
      SimpleRolesInClassExpr o c
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r
  | .irreflexiveObjectProperty r | .asymmetricObjectProperty r =>
      SimpleRole o r
  | .disjointObjectProperties rs => ∀ r ∈ rs, SimpleRole o r
  | .subObjectProperty _ _ | .subObjectPropertyChain _ _
  | .equivalentObjectProperties _ | .inverseObjectProperties _ _
  | .reflexiveObjectProperty _ | .symmetricObjectProperty _
  | .transitiveObjectProperty _ | .subDataProperty _ _
  | .equivalentDataProperties _ | .disjointDataProperties _
  | .dataPropertyRange _ _ | .functionalDataProperty _
  | .datatypeDefinition _ _ | .sameIndividuals _ | .differentIndividuals _
  | .objectAssertion _ _ _ | .negativeObjectAssertion _ _ _
  | .dataAssertion _ _ _ | .negativeDataAssertion _ _ _ => True

/-- W3C §11.2 (Restriction on Simple Roles): "Each class expression and each
axiom in `Ax` of type from the following two lists contains only simple object
properties.
- `ObjectMinCardinality`, `ObjectMaxCardinality`, `ObjectExactCardinality`, and
  `ObjectHasSelf`.
- `FunctionalObjectProperty`, `InverseFunctionalObjectProperty`,
  `IrreflexiveObjectProperty`, `AsymmetricObjectProperty`, and
  `DisjointObjectProperties`." -/
def SimpleRoleRestrictions (o : Ontology) : Prop :=
  ∀ ax ∈ o, SimpleRolesInAxiom o ax

/-! #### 11.2.4 Restriction on the Property Hierarchy -/

/-- The five admissible forms for a property chain axiom
`SubObjectPropertyOf( ObjectPropertyChain( OPE1 ... OPEn ) OPE )` with `n ≥ 2`
in W3C §11.2:
- `OPE` is equal to `owl:topObjectProperty`, or
- `n = 2` and `OPE1 = OPE2 = OPE`, or
- `OPEi < OPE` for each `1 ≤ i ≤ n`, or
- `OPE1 = OPE` and `OPEi < OPE` for each `2 ≤ i ≤ n`, or
- `OPEn = OPE` and `OPEi < OPE` for each `1 ≤ i ≤ n - 1`. -/
def ChainOrderCondition (lt : ObjectProperty → ObjectProperty → Prop)
    (rs : List ObjectProperty) (s : ObjectProperty) : Prop :=
  s = .named topObjectProperty ∨
  rs = [s, s] ∨
  (∀ r ∈ rs, lt r s) ∨
  (∃ tail, rs = s :: tail ∧ ∀ r ∈ tail, lt r s) ∨
  (∃ init, rs = init ++ [s] ∧ ∀ r ∈ init, lt r s)

/-- W3C §11.2 (Restriction on the Property Hierarchy, literal text):
"A strict partial order (i.e., an irreflexive and transitive relation) `<` on
`AllOPE(Ax)` exists that fulfills the following conditions:
- `OP1 < OP2` if and only if `INV(OP1) < OP2` for all object properties `OP1`
  and `OP2` occurring in `AllOPE(Ax)`.
- If `OPE1 < OPE2` holds, then `OPE2 →* OPE1` does not hold;
- Each axiom in `Ax` of the form
  `SubObjectPropertyOf( ObjectPropertyChain( OPE1 ... OPEn ) OPE )` with `n ≥ 2`
  fulfills the following conditions [see `ChainOrderCondition`]."

Note: quantifying `lt` over all `ObjectProperty` is equivalent to quantifying
over `AllOPE(o)` because unused properties can be left isolated and `InAllOPE o`
is closed under `converse` and `RoleStep`. Note also that this literal W3C
condition admits undecidable mixed chain/inclusion cycles (see
`counterexamples/README.md`); decidability requires `HierarchyRegular`. -/
def HierarchyLiteral (o : Ontology) : Prop :=
  ∃ lt : ObjectProperty → ObjectProperty → Prop,
    (∀ r, ¬ lt r r) ∧
    (∀ r s t, lt r s → lt s t → lt r t) ∧
    (∀ r s, lt r s ↔ lt r.converse s) ∧
    (∀ r s, lt r s → ¬ RolePath o s r) ∧
    (∀ rs s, .subObjectPropertyChain rs s ∈ o → 2 ≤ rs.length →
      ChainOrderCondition lt rs s)

/-- Strengthened regular property-hierarchy condition required for decidability:
the same strict partial order `<` as in `HierarchyLiteral`, which additionally
respects the role hierarchy `→*` on both sides:
- `A →* B` and `B < C` imply `A < C`, and
- `A < B` and `B →* C` imply `A < C`. -/
def HierarchyRegular (o : Ontology) : Prop :=
  ∃ lt : ObjectProperty → ObjectProperty → Prop,
    (∀ r, ¬ lt r r) ∧
    (∀ r s t, lt r s → lt s t → lt r t) ∧
    (∀ r s, lt r s ↔ lt r.converse s) ∧
    (∀ r s, lt r s → ¬ RolePath o s r) ∧
    (∀ r s t, RolePath o r s → lt s t → lt r t) ∧
    (∀ r s t, lt r s → RolePath o s t → lt r t) ∧
    (∀ rs s, .subObjectPropertyChain rs s ∈ o → 2 ≤ rs.length →
      ChainOrderCondition lt rs s)

/-! #### 11.2.5 Restrictions on the Usage of Anonymous Individuals -/

/-- Identifier `(document, localId)` of an anonymous individual. -/
abbrev AnonId := String × String

/-- Predicate identifying anonymous individuals. -/
def IsAnon : Individual → Prop
  | .named _ => False
  | .anonymous _ _ => True

/-- W3C §11.2: "No anonymous individual occurs in `Ax` in a class expression of
type from the following list: `ObjectOneOf` or `ObjectHasValue`." -/
def NoAnonInForbiddenClassExpr : ClassExpr → Prop
  | .named _ | .objectSelf _ | .dataSome _ _ | .dataAll _ _ | .dataValue _ _
  | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => True
  | .complement c | .objectSome _ c | .objectAll _ c
  | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
      NoAnonInForbiddenClassExpr c
  | .intersection a b | .union a b =>
      NoAnonInForbiddenClassExpr a ∧ NoAnonInForbiddenClassExpr b
  | .oneOf inds => ∀ a ∈ inds, ¬ IsAnon a
  | .objectValue _ a => ¬ IsAnon a

/-- W3C §11.2: "No anonymous individual occurs in `Ax` in an axiom of type from
the following list: `SameIndividual`, `DifferentIndividuals`,
`NegativeObjectPropertyAssertion`, or `NegativeDataPropertyAssertion`." -/
def NoAnonInForbiddenAxiom : Axiom → Prop
  | .subClassOf a b => NoAnonInForbiddenClassExpr a ∧ NoAnonInForbiddenClassExpr b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
      ∀ c ∈ cs, NoAnonInForbiddenClassExpr c
  | .objectPropertyDomain _ c | .objectPropertyRange _ c
  | .dataPropertyDomain _ c | .hasKey c _ _ | .classAssertion c _ =>
      NoAnonInForbiddenClassExpr c
  | .sameIndividuals inds | .differentIndividuals inds => ∀ a ∈ inds, ¬ IsAnon a
  | .negativeObjectAssertion _ a b => ¬ IsAnon a ∧ ¬ IsAnon b
  | .negativeDataAssertion _ a _ => ¬ IsAnon a
  | .subObjectProperty _ _ | .subObjectPropertyChain _ _
  | .equivalentObjectProperties _ | .disjointObjectProperties _
  | .inverseObjectProperties _ _ | .functionalObjectProperty _
  | .inverseFunctionalObjectProperty _ | .reflexiveObjectProperty _
  | .irreflexiveObjectProperty _ | .symmetricObjectProperty _
  | .asymmetricObjectProperty _ | .transitiveObjectProperty _
  | .subDataProperty _ _ | .equivalentDataProperties _ | .disjointDataProperties _
  | .dataPropertyRange _ _ | .functionalDataProperty _ | .datatypeDefinition _ _
  | .objectAssertion _ _ _ | .dataAssertion _ _ _ => True

/-- Occurrence of anonymous individual `x` in a `ClassExpr`. -/
def AnonOccursInClassExpr (x : AnonId) : ClassExpr → Prop
  | .named _ | .objectSelf _ | .dataSome _ _ | .dataAll _ _ | .dataValue _ _
  | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => False
  | .complement c | .objectSome _ c | .objectAll _ c
  | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
      AnonOccursInClassExpr x c
  | .intersection a b | .union a b =>
      AnonOccursInClassExpr x a ∨ AnonOccursInClassExpr x b
  | .oneOf inds => .anonymous x.1 x.2 ∈ inds
  | .objectValue _ a => a = .anonymous x.1 x.2

/-- Occurrence of anonymous individual `x` in an `Axiom`. -/
def AnonOccursInAxiom (x : AnonId) : Axiom → Prop
  | .subClassOf a b => AnonOccursInClassExpr x a ∨ AnonOccursInClassExpr x b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
      ∃ c ∈ cs, AnonOccursInClassExpr x c
  | .objectPropertyDomain _ c | .objectPropertyRange _ c
  | .dataPropertyDomain _ c | .hasKey c _ _ => AnonOccursInClassExpr x c
  | .sameIndividuals inds | .differentIndividuals inds => .anonymous x.1 x.2 ∈ inds
  | .classAssertion c a => AnonOccursInClassExpr x c ∨ a = .anonymous x.1 x.2
  | .objectAssertion _ a b | .negativeObjectAssertion _ a b =>
      a = .anonymous x.1 x.2 ∨ b = .anonymous x.1 x.2
  | .dataAssertion _ a _ | .negativeDataAssertion _ a _ => a = .anonymous x.1 x.2
  | .subObjectProperty _ _ | .subObjectPropertyChain _ _
  | .equivalentObjectProperties _ | .disjointObjectProperties _
  | .inverseObjectProperties _ _ | .functionalObjectProperty _
  | .inverseFunctionalObjectProperty _ | .reflexiveObjectProperty _
  | .irreflexiveObjectProperty _ | .symmetricObjectProperty _
  | .asymmetricObjectProperty _ | .transitiveObjectProperty _
  | .subDataProperty _ _ | .equivalentDataProperties _ | .disjointDataProperties _
  | .dataPropertyRange _ _ | .functionalDataProperty _ | .datatypeDefinition _ _ => False

/-- Vertex set of the anonymous-individual graph `F`: anonymous individuals
occurring in `Ax`. -/
def AnonOccursIn (x : AnonId) (o : Ontology) : Prop :=
  ∃ ax ∈ o, AnonOccursInAxiom x ax

/-- Undirected edge relation of `F`: `x` and `y` are joined if `Ax` contains
`ObjectPropertyAssertion( OPE _:x _:y )` or `ObjectPropertyAssertion( OPE _:y _:x )`. -/
def AnonEdge (o : Ontology) (x y : AnonId) : Prop :=
  ∃ r, .objectAssertion r (.anonymous x.1 x.2) (.anonymous y.1 y.2) ∈ o ∨
       .objectAssertion r (.anonymous y.1 y.2) (.anonymous x.1 x.2) ∈ o

/-- Non-backtracking walk in `F` of length ≥ 1 from `start` to `cur`, whose
penultimate vertex is `prev`. An undirected graph is a forest (no self-loops and
no simple cycles) iff no non-backtracking walk returns to its start vertex. -/
inductive AnonWalk (o : Ontology) : AnonId → AnonId → AnonId → Prop where
  | single {x y} : AnonEdge o x y → AnonWalk o x x y
  | step {start prev cur next} :
      AnonWalk o start prev cur →
      AnonEdge o cur next →
      next ≠ prev →
      AnonWalk o start cur next

/-- W3C §11.2: "`F` is a forest — that is, it should be possible to partition `F`
into zero or more disjoint undirected trees." -/
def IsAnonForest (o : Ontology) : Prop :=
  ∀ x prev, ¬ AnonWalk o x prev x

/-- `ax` is an `ObjectPropertyAssertion` connecting anonymous individuals `x` and `y`
in either direction. -/
def IsAnonEdgeAxiom (x y : AnonId) (ax : Axiom) : Prop :=
  ∃ r, ax = .objectAssertion r (.anonymous x.1 x.2) (.anonymous y.1 y.2) ∨
       ax = .objectAssertion r (.anonymous y.1 y.2) (.anonymous x.1 x.2)

/-- W3C §11.2: "for each pair of anonymous individuals `_:x` and `_:y` connected
by an edge in `F`, the set `Ax` contains at most one assertion of the form
`ObjectPropertyAssertion( OPE _:x _:y )` or `ObjectPropertyAssertion( OPE _:y _:x )`."
Because `Ax` is a set of axioms, "at most one assertion" means at most one
distinct axiom. -/
def AnonAtMostOneEdgeAssertion (o : Ontology) : Prop :=
  ∀ x y ax1 ax2,
    ax1 ∈ o → ax2 ∈ o →
    IsAnonEdgeAxiom x y ax1 → IsAnonEdgeAxiom x y ax2 →
    ax1 = ax2

/-- Undirected reachability (same tree / connected component) in `F`. -/
inductive AnonConnected (o : Ontology) : AnonId → AnonId → Prop where
  | refl (x) : AnonConnected o x x
  | step {x y z} : AnonConnected o x y → AnonEdge o y z → AnonConnected o x z

/-- `ax` is an `ObjectPropertyAssertion` linking anonymous individual `y` with
some named individual `a` in either direction. -/
def IsNamedLinkAxiom (y : AnonId) (ax : Axiom) : Prop :=
  ∃ r a, ax = .objectAssertion r (.anonymous y.1 y.2) (.named a) ∨
         ax = .objectAssertion r (.named a) (.anonymous y.1 y.2)

/-- The set `Ax` contains at most one distinct `ObjectPropertyAssertion` linking
anonymous individual `y` to a named individual. -/
def AtMostOneNamedLink (o : Ontology) (y : AnonId) : Prop :=
  ∀ ax1 ax2,
    ax1 ∈ o → ax2 ∈ o →
    IsNamedLinkAxiom y ax1 → IsNamedLinkAxiom y ax2 →
    ax1 = ax2

/-- W3C §11.2: "each tree in `F` contains at least one anonymous individual `_:x`
such that the set `Ax` contains at most one assertion of the form
`ObjectPropertyAssertion( OPE _:x a )` or `ObjectPropertyAssertion( OPE a _:x )`
with `a` a named individual." -/
def AnonTreeHasAnchor (o : Ontology) : Prop :=
  ∀ x, AnonOccursIn x o → ∃ y, AnonConnected o x y ∧ AtMostOneNamedLink o y

/-- Combined W3C §11.2 restrictions on the usage of anonymous individuals. -/
def AnonymousIndividualRestrictions (o : Ontology) : Prop :=
  (∀ ax ∈ o, NoAnonInForbiddenAxiom ax) ∧
  IsAnonForest o ∧
  AnonAtMostOneEdgeAssertion o ∧
  AnonTreeHasAnchor o

/-! ### Top-Level OWL 2 DL Specifications -/

/-- Literal W3C OWL 2 DL specification (§§2.4, 4, 5.1–5.7, 6–9, 11.1–11.2), using
the literal property-hierarchy condition `HierarchyLiteral` of §11.2.

Where this definition is stricter than a purely literal reading of the printed
W3C text:
1. `ObjectInverseOf(owl:topObjectProperty)` and
   `ObjectInverseOf(owl:bottomObjectProperty)` count as composite in `Composite`.
2. In `DatatypeRestrictions` (choice 10), any `DatatypeDefinition` for
   `rdfs:Literal` or a built-in datatype is forbidden, even if two distinct
   definitions are given for the same built-in datatype. -/
def OWL2DL (d : DatatypeMap) (o : Ontology) : Prop :=
  StructurallyValid d o ∧
  TopDataPropertyRestriction o ∧
  DatatypeRestrictions o ∧
  SimpleRoleRestrictions o ∧
  HierarchyLiteral o ∧
  AnonymousIndividualRestrictions o

/-- Decidable regular OWL 2 DL specification: identical to `OWL2DL` except that
`HierarchyLiteral` is replaced by `HierarchyRegular` (ruling out the undecidable
mixed chain/inclusion cycles permitted by the literal §11.2 text). -/
def OWL2DLRegular (d : DatatypeMap) (o : Ontology) : Prop :=
  StructurallyValid d o ∧
  TopDataPropertyRestriction o ∧
  DatatypeRestrictions o ∧
  SimpleRoleRestrictions o ∧
  HierarchyRegular o ∧
  AnonymousIndividualRestrictions o

end Sabrina.OWL2.SpecDL
