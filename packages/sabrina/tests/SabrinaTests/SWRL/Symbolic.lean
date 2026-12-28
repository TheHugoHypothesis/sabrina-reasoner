import SabrinaTests.SWRL.Base

/-! Symbolic data variables. -/

namespace SabrinaTests.SWRL

open Lean Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF.OWLMapping Sabrina.OWL2.Materialize Sabrina.CLI

/-! ### C.1 Symbolic Data Variables in SWRL Rules (Data-Value CEGAR + Tier-2 Roll-Up) -/

private def c1CheckEntailed (id ofn q : String) : Bool :=
  let (code, j) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson id, toJson ofn, toJson q
  ])
  code == 0 &&
  jsonFieldStr j "verdict" == "ENTAILED" &&
  (j.getObjValAs? Bool "lean_verified").toOption == some true &&
  (j.getObjValAs? Bool "real_semantics_certified").toOption == some true &&
  (j.getObjValAs? Bool "swrl_grounding_exact").toOption == some true

private def c1Prefixes : String := "
Prefix(:=<http://ex.org/>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
"

-- Join on a forced data value
#guard c1CheckEntailed "c1-join" (c1Prefixes ++ "Ontology(<http://ex.org/o>
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive \"5\"^^xsd:integer xsd:maxInclusive \"5\"^^xsd:integer)))
  ClassAssertion(:A :a)
  DataPropertyAssertion(:q :a \"5\"^^xsd:integer)
  DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v)) DataPropertyAtom(:q Variable(:x) Variable(:v))) Head(ClassAtom(:Hit Variable(:x))))
)") "ClassAssertion(:Hit :a)"

-- Head copy of a forced data value
#guard c1CheckEntailed "c1-head-copy" (c1Prefixes ++ "Ontology(<http://ex.org/o>
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive \"5\"^^xsd:integer xsd:maxInclusive \"5\"^^xsd:integer)))
  ClassAssertion(:A :a)
  DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v))) Head(DataPropertyAtom(:copy Variable(:x) Variable(:v))))
)") "ClassAssertion(DataSomeValuesFrom(:copy DatatypeRestriction(xsd:integer xsd:minInclusive \"5\"^^xsd:integer)) :a)"

-- Arithmetic on a forced data value
#guard c1CheckEntailed "c1-arith" (c1Prefixes ++ "Ontology(<http://ex.org/o>
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive \"5\"^^xsd:integer xsd:maxInclusive \"5\"^^xsd:integer)))
  ClassAssertion(:A :a)
  DataPropertyAssertion(:q :a \"6\"^^xsd:integer)
  DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v)) DataPropertyAtom(:q Variable(:x) Variable(:w)) BuiltInAtom(swrlb:add Variable(:w) Variable(:v) \"1\"^^xsd:integer)) Head(ClassAtom(:Hit Variable(:x))))
)") "ClassAssertion(:Hit :a)"

-- Dense-range two-variable comparison (Tier 2 per-instance roll-up)
#guard c1CheckEntailed "c1-dense-two-var" (c1Prefixes ++ "Ontology(<http://ex.org/o>
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive \"5\"^^xsd:integer)))
  ClassAssertion(:A :a)
  DataPropertyAssertion(:q :a \"3\"^^xsd:integer)
  DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v)) DataPropertyAtom(:q Variable(:x) Variable(:w)) BuiltInAtom(swrlb:greaterThan Variable(:v) Variable(:w))) Head(ClassAtom(:Hit Variable(:x))))
)") "ClassAssertion(:Hit :a)"

end SabrinaTests.SWRL
