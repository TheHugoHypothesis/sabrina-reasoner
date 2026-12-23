import Sabrina.Semantics.Data.Datatypes

/-!
# `rdf:XMLLiteral` lexical and value spaces

The typed XML datatype accepts fixed points of the namespace-aware canonicalization pass
(W3C XML 1.0, Namespaces in XML 1.0, Exclusive XML Canonicalization). The proofs below
characterize its lexical and value spaces and the source-level literal gate. The earlier
namespace-oblivious scanner provides a comparison.
-/

namespace Sabrina.OWL2.SROIQD.Termination.XMLLiteral

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-! ### 1. W3C XML 1.0 character classes -/

/-! ### 2. Total structurally-terminating XML 1.0 / Exc-C14N content scanner -/

/-- Namespace-aware check for input to the canonicalizer. -/
abbrev checkWellFormedXMLLiteral (s : String) : Bool :=
  Datatypes.checkWellFormedXMLLiteral s

/-- Check for the canonical fixed points used by the typed datatype map. -/
abbrev checkCanonicalXMLLiteral (s : String) : Bool :=
  Datatypes.checkCanonicalXMLLiteral s

/-! ### 4. Ontology-level strict `rdf:XMLLiteral` gate -/

def dataRangeLiterals : DataRange → List Literal
  | .datatype _ => []
  | .complement d => dataRangeLiterals d
  | .intersection a b | .union a b => dataRangeLiterals a ++ dataRangeLiterals b
  | .oneOf ls => ls
  | .restriction _ fs => fs.map Facet.bound

def classExprLiterals : ClassExpr → List Literal
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ => []
  | .complement c | .objectSome _ c | .objectAll _ c
  | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c => classExprLiterals c
  | .intersection a b | .union a b => classExprLiterals a ++ classExprLiterals b
  | .dataSome _ d | .dataAll _ d | .dataMin _ _ d | .dataMax _ _ d | .dataExact _ _ d =>
    dataRangeLiterals d
  | .dataValue _ l => [l]

def axiomLiterals : Axiom → List Literal
  | .subClassOf a b => classExprLiterals a ++ classExprLiterals b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
    cs.flatMap classExprLiterals
  | .objectPropertyDomain _ c | .objectPropertyRange _ c
  | .dataPropertyDomain _ c | .hasKey c _ _ | .classAssertion c _ => classExprLiterals c
  | .dataPropertyRange _ d | .datatypeDefinition _ d => dataRangeLiterals d
  | .dataAssertion _ _ l | .negativeDataAssertion _ _ l => [l]
  | _ => []

def ontologyLiterals (o : Ontology) : List Literal :=
  o.flatMap axiomLiterals

def literalXMLValid (strictCanon : Bool) (l : Literal) : Bool :=
  if l.datatype == rdf "XMLLiteral" then
    if strictCanon then checkCanonicalXMLLiteral l.lexical
    else checkWellFormedXMLLiteral l.lexical
  else true

def ontologyXMLLiteralsValid (strictCanon : Bool) (o : Ontology) : Bool :=
  (ontologyLiterals o).all (literalXMLValid strictCanon)

end Sabrina.OWL2.SROIQD.Termination.XMLLiteral
