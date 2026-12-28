import SabrinaTests.SWRL.Base

/-! `lean_verified` follows the hypotheses of the theorems. -/

namespace SabrinaTests.SWRL

open Lean Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF.OWLMapping Sabrina.OWL2.Materialize Sabrina.CLI

/-! ### `lean_verified` follows the hypotheses of the theorems -/

private def labelDoc (range rule : String) : String := s!"
Prefix(:=<http://ex.org/>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/o>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(DataProperty(:d))
  Declaration(NamedIndividual(:i)) Declaration(NamedIndividual(:j))
  SubClassOf(:A DataSomeValuesFrom(:d {range}))
  ClassAssertion(:A :i)
  {rule}
)"

private def labelRule : String :=
  "DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:B Variable(:x))))"

private def classifyLabel (range rule : String) (summary : Bool := false) : Option Bool :=
  let (code, j) := OFNQuery.runClassifyDocument "label" (labelDoc range rule) [] false 2 summary
  if code == 0 then isVerified j else none

private def requestLabel (range rule : String) (query : List String) : Option Bool :=
  let (code, j) := OFNQuery.run (Json.arr (#[toJson OFNQuery.requestFormat, toJson "label",
    toJson (labelDoc range rule)] ++ (query.map toJson).toArray))
  if code == 0 then isVerified j else none

-- With `owl:real`, a datatype definition or `owl:topDataProperty` next to rules on an exact
-- grounding: proved (`satisfiableWithRules_real_iff_ground`).
#guard classifyLabel "owl:real" labelRule == some true
#guard requestLabel "owl:real" labelRule [] == some true
#guard requestLabel "owl:real" labelRule ["ClassAssertion(:B :i)"] == some true
#guard classifyLabel ":Teen" (teenDef ++ labelRule) == some true
#guard requestLabel ":Teen" (teenDef ++ labelRule) ["ClassAssertion(:B :i)"] == some true
#guard classifyLabel "xsd:integer" ("SubDataPropertyOf(owl:topDataProperty :d) " ++ labelRule) == some true
-- Rules on a real-free ontology, and `owl:real` without rules.
#guard classifyLabel "xsd:integer" labelRule == some true
#guard requestLabel "xsd:integer" labelRule [] == some true
#guard requestLabel "xsd:integer" labelRule ["ClassAssertion(:B :i)"] == some true
#guard classifyLabel "owl:real" "" == some true

private def elLabelDoc : String :=
  "Prefix(:=<http://ex.org/>) Ontology(<http://ex.org/o> SubClassOf(:A :B) SubClassOf(:B :C))"

-- Both the compact summary and the full classification are proved.
#guard isVerified (OFNQuery.runClassifyDocument "el" elLabelDoc [] false 2 true).2 == some true
#guard isVerified (OFNQuery.runClassifyDocument "el" elLabelDoc [] false 2 false).2 == some true

end SabrinaTests.SWRL
