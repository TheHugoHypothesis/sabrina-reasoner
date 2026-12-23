import Sabrina.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.Parser

namespace Sabrina.OWL2.SROIQD.Termination.SourceImport

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.WellFormed
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.XMLLiteral

/-! ### 4. Canonical Functional-Style Rendering & Exact Text-Level Round-Trip -/

def natDigitChar : Nat → Char
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

def natToChars (n : Nat) : List Char :=
  if n < 10 then [natDigitChar n]
  else natToChars (n / 10) ++ [natDigitChar (n % 10)]
termination_by n

def printSrcToken : SrcToken → String
  | .lparen => "("
  | .rparen => ")"
  | .eq => "="
  | .caret2 => "^^"
  | .atSign => "@"
  | .iri s => "<" ++ s ++ ">"
  | .str s => "\"" ++ s ++ "\""
  | .ident s => s

def printSrcTokens (ts : List SrcToken) : String :=
  ts.foldr (fun t acc => printSrcToken t ++ " " ++ acc) ""

def CleanIRI (s : IRI) : Prop := ∀ c ∈ s.toList, c ≠ '>'

def CleanLexical (s : String) : Prop := ∀ c ∈ s.toList, c ≠ '"' ∧ c ≠ '\\'

def CleanIdent (s : String) : Prop :=
  ∃ c rest, s.toList = c :: rest ∧
    !c.isWhitespace ∧ c ≠ '#' ∧ c ≠ '(' ∧ c ≠ ')' ∧ c ≠ '=' ∧ c ≠ '@' ∧
    c ≠ '^' ∧ c ≠ '<' ∧ c ≠ '"' ∧ isIdentChar c = true ∧
    ∀ ch ∈ rest, isIdentChar ch = true

def CleanToken : SrcToken → Prop
  | .lparen | .rparen | .eq | .caret2 | .atSign => True
  | .iri s => CleanIRI s
  | .str s => CleanLexical s
  | .ident s => CleanIdent s

/-! #### Token-level canonical encoder for the full OWL 2 DL AST -/

def renderIndividualTokens : Individual → List SrcToken
  | .named iri => [.iri iri]
  | .anonymous _ lid => [.ident ("_:" ++ lid)]

def renderObjectPropertyTokens : ObjectProperty → List SrcToken
  | .named iri => [.iri iri]
  | .inverse iri => [.ident "ObjectInverseOf", .lparen, .iri iri, .rparen]

def renderLiteralTokens (l : Literal) : List SrcToken :=
  [.str l.lexical, .caret2, .iri l.datatype]

def renderFacetTokens (f : Facet) : List SrcToken :=
  .iri f.name :: renderLiteralTokens f.bound

def renderDataRangeTokens : DataRange → List SrcToken
  | .datatype dt => [.iri dt]
  | .complement d => [.ident "DataComplementOf", .lparen] ++ renderDataRangeTokens d ++ [.rparen]
  | .intersection a b =>
    [.ident "DataIntersectionOf", .lparen] ++ renderDataRangeTokens a ++ renderDataRangeTokens b ++ [.rparen]
  | .union a b =>
    [.ident "DataUnionOf", .lparen] ++ renderDataRangeTokens a ++ renderDataRangeTokens b ++ [.rparen]
  | .oneOf ls =>
    [.ident "DataOneOf", .lparen] ++ ls.flatMap renderLiteralTokens ++ [.rparen]
  | .restriction dt fs =>
    [.ident "DatatypeRestriction", .lparen, .iri dt] ++ fs.flatMap renderFacetTokens ++ [.rparen]

def renderClassExprTokens : ClassExpr → List SrcToken
  | .named c => [.iri c]
  | .complement c => [.ident "ObjectComplementOf", .lparen] ++ renderClassExprTokens c ++ [.rparen]
  | .intersection a b =>
    [.ident "ObjectIntersectionOf", .lparen] ++ renderClassExprTokens a ++ renderClassExprTokens b ++ [.rparen]
  | .union a b =>
    [.ident "ObjectUnionOf", .lparen] ++ renderClassExprTokens a ++ renderClassExprTokens b ++ [.rparen]
  | .oneOf inds =>
    [.ident "ObjectOneOf", .lparen] ++ inds.flatMap renderIndividualTokens ++ [.rparen]
  | .objectSome r c =>
    [.ident "ObjectSomeValuesFrom", .lparen] ++ renderObjectPropertyTokens r ++ renderClassExprTokens c ++ [.rparen]
  | .objectAll r c =>
    [.ident "ObjectAllValuesFrom", .lparen] ++ renderObjectPropertyTokens r ++ renderClassExprTokens c ++ [.rparen]
  | .objectValue r a =>
    [.ident "ObjectHasValue", .lparen] ++ renderObjectPropertyTokens r ++ renderIndividualTokens a ++ [.rparen]
  | .objectSelf r =>
    [.ident "ObjectHasSelf", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .objectMin n r c =>
    [.ident "ObjectMinCardinality", .lparen, .ident (String.ofList (natToChars n))] ++
      renderObjectPropertyTokens r ++ renderClassExprTokens c ++ [.rparen]
  | .objectMax n r c =>
    [.ident "ObjectMaxCardinality", .lparen, .ident (String.ofList (natToChars n))] ++
      renderObjectPropertyTokens r ++ renderClassExprTokens c ++ [.rparen]
  | .objectExact n r c =>
    [.ident "ObjectExactCardinality", .lparen, .ident (String.ofList (natToChars n))] ++
      renderObjectPropertyTokens r ++ renderClassExprTokens c ++ [.rparen]
  | .dataSome dp d =>
    [.ident "DataSomeValuesFrom", .lparen, .iri dp] ++ renderDataRangeTokens d ++ [.rparen]
  | .dataAll dp d =>
    [.ident "DataAllValuesFrom", .lparen, .iri dp] ++ renderDataRangeTokens d ++ [.rparen]
  | .dataValue dp l =>
    [.ident "DataHasValue", .lparen, .iri dp] ++ renderLiteralTokens l ++ [.rparen]
  | .dataMin n dp d =>
    [.ident "DataMinCardinality", .lparen, .ident (String.ofList (natToChars n)), .iri dp] ++
      renderDataRangeTokens d ++ [.rparen]
  | .dataMax n dp d =>
    [.ident "DataMaxCardinality", .lparen, .ident (String.ofList (natToChars n)), .iri dp] ++
      renderDataRangeTokens d ++ [.rparen]
  | .dataExact n dp d =>
    [.ident "DataExactCardinality", .lparen, .ident (String.ofList (natToChars n)), .iri dp] ++
      renderDataRangeTokens d ++ [.rparen]

def renderAxiomTokens : Axiom → List SrcToken
  | .subClassOf a b =>
    [.ident "SubClassOf", .lparen] ++ renderClassExprTokens a ++ renderClassExprTokens b ++ [.rparen]
  | .equivalentClasses cs =>
    [.ident "EquivalentClasses", .lparen] ++ cs.flatMap renderClassExprTokens ++ [.rparen]
  | .disjointClasses cs =>
    [.ident "DisjointClasses", .lparen] ++ cs.flatMap renderClassExprTokens ++ [.rparen]
  | .disjointUnion h cs =>
    [.ident "DisjointUnion", .lparen, .iri h] ++ cs.flatMap renderClassExprTokens ++ [.rparen]
  | .subObjectProperty r s =>
    [.ident "SubObjectPropertyOf", .lparen] ++ renderObjectPropertyTokens r ++ renderObjectPropertyTokens s ++ [.rparen]
  | .subObjectPropertyChain rs s =>
    [.ident "SubObjectPropertyOf", .lparen, .ident "ObjectPropertyChain", .lparen] ++
      rs.flatMap renderObjectPropertyTokens ++ [.rparen] ++ renderObjectPropertyTokens s ++ [.rparen]
  | .equivalentObjectProperties rs =>
    [.ident "EquivalentObjectProperties", .lparen] ++ rs.flatMap renderObjectPropertyTokens ++ [.rparen]
  | .disjointObjectProperties rs =>
    [.ident "DisjointObjectProperties", .lparen] ++ rs.flatMap renderObjectPropertyTokens ++ [.rparen]
  | .inverseObjectProperties r s =>
    [.ident "InverseObjectProperties", .lparen] ++ renderObjectPropertyTokens r ++ renderObjectPropertyTokens s ++ [.rparen]
  | .objectPropertyDomain r c =>
    [.ident "ObjectPropertyDomain", .lparen] ++ renderObjectPropertyTokens r ++ renderClassExprTokens c ++ [.rparen]
  | .objectPropertyRange r c =>
    [.ident "ObjectPropertyRange", .lparen] ++ renderObjectPropertyTokens r ++ renderClassExprTokens c ++ [.rparen]
  | .functionalObjectProperty r =>
    [.ident "FunctionalObjectProperty", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .inverseFunctionalObjectProperty r =>
    [.ident "InverseFunctionalObjectProperty", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .reflexiveObjectProperty r =>
    [.ident "ReflexiveObjectProperty", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .irreflexiveObjectProperty r =>
    [.ident "IrreflexiveObjectProperty", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .symmetricObjectProperty r =>
    [.ident "SymmetricObjectProperty", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .asymmetricObjectProperty r =>
    [.ident "AsymmetricObjectProperty", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .transitiveObjectProperty r =>
    [.ident "TransitiveObjectProperty", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .subDataProperty r s =>
    [.ident "SubDataPropertyOf", .lparen, .iri r, .iri s, .rparen]
  | .equivalentDataProperties ds =>
    [.ident "EquivalentDataProperties", .lparen] ++ ds.map .iri ++ [.rparen]
  | .disjointDataProperties ds =>
    [.ident "DisjointDataProperties", .lparen] ++ ds.map .iri ++ [.rparen]
  | .dataPropertyDomain dp c =>
    [.ident "DataPropertyDomain", .lparen, .iri dp] ++ renderClassExprTokens c ++ [.rparen]
  | .dataPropertyRange dp d =>
    [.ident "DataPropertyRange", .lparen, .iri dp] ++ renderDataRangeTokens d ++ [.rparen]
  | .functionalDataProperty dp =>
    [.ident "FunctionalDataProperty", .lparen, .iri dp, .rparen]
  | .datatypeDefinition dt d =>
    [.ident "DatatypeDefinition", .lparen, .iri dt] ++ renderDataRangeTokens d ++ [.rparen]
  | .hasKey c os ds =>
    [.ident "HasKey", .lparen] ++ renderClassExprTokens c ++ [.lparen] ++
      os.flatMap renderObjectPropertyTokens ++ [.rparen, .lparen] ++ ds.map .iri ++ [.rparen, .rparen]
  | .sameIndividuals inds =>
    [.ident "SameIndividual", .lparen] ++ inds.flatMap renderIndividualTokens ++ [.rparen]
  | .differentIndividuals inds =>
    [.ident "DifferentIndividuals", .lparen] ++ inds.flatMap renderIndividualTokens ++ [.rparen]
  | .classAssertion c a =>
    [.ident "ClassAssertion", .lparen] ++ renderClassExprTokens c ++ renderIndividualTokens a ++ [.rparen]
  | .objectAssertion r a b =>
    [.ident "ObjectPropertyAssertion", .lparen] ++ renderObjectPropertyTokens r ++
      renderIndividualTokens a ++ renderIndividualTokens b ++ [.rparen]
  | .negativeObjectAssertion r a b =>
    [.ident "NegativeObjectPropertyAssertion", .lparen] ++ renderObjectPropertyTokens r ++
      renderIndividualTokens a ++ renderIndividualTokens b ++ [.rparen]
  | .dataAssertion dp a l =>
    [.ident "DataPropertyAssertion", .lparen, .iri dp] ++
      renderIndividualTokens a ++ renderLiteralTokens l ++ [.rparen]
  | .negativeDataAssertion dp a l =>
    [.ident "NegativeDataPropertyAssertion", .lparen, .iri dp] ++
      renderIndividualTokens a ++ renderLiteralTokens l ++ [.rparen]

def renderOntologyTokens (ont : Ontology) (ontIRI : Option IRI := none)
    (verIRI : Option IRI := none) (imports : List IRI := []) : List SrcToken :=
  let header : List SrcToken :=
    match ontIRI, verIRI with
    | some o, some v => [.iri o, .iri v]
    | some o, none => [.iri o]
    | none, _ => []
  let impToks : List SrcToken := imports.flatMap fun imp => [.ident "Import", .lparen, .iri imp, .rparen]
  [.ident "Ontology", .lparen] ++ header ++ impToks ++ ont.flatMap renderAxiomTokens ++ [.rparen]

/-- Canonical W3C OWL 2 Functional-Style Syntax serializer with a kernel-checked
exact round-trip theorem (`parseSourceDocument_renderCanonicalOFN`). -/
def renderCanonicalOFN (ont : Ontology) (ontIRI : Option IRI := none)
    (verIRI : Option IRI := none) (imports : List IRI := []) : String :=
  printSrcTokens (renderOntologyTokens ont ontIRI verIRI imports)

end Sabrina.OWL2.SROIQD.Termination.SourceImport
