import SabrinaTests.SWRL.Base

/-! Sub-properties of data, classification between two classifications. -/

namespace SabrinaTests.SWRL

open Lean Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF.OWLMapping Sabrina.OWL2.Materialize Sabrina.CLI

/-! Sub-data-properties under rules that compare or compute with two values -/

private def subData (axs : List String) : Option Bool :=
  match RDF.StreamingXML.resolveImportClosureAutoFast
      (openDoc ("DataPropertyDomain(:p ObjectOneOf(:a))" :: axs)) [] false with
  | .ok c => SWRL.subDataRuleCheck c.ontology c.rules (Sabrina.CLI.ruleInds c)
      "http://ex.org/p" "http://ex.org/r"
  | .error _ => none
private def addRule : String :=
  twoValueRule "add Variable(:v) Variable(:v) Variable(:w)" "DataPropertyAtom(:r Variable(:x) Variable(:v))"

#guard subData [greaterRule, hasSome "q" (bound "max" "0"), s!"DataPropertyRange(:p {bound "min" "1"})"] == some true
#guard subData [greaterRule, hasSome "q" (bound "max" "0"), s!"DataPropertyRange(:p {bound "min" "0"})"] == some false
#guard subData [addRule, hasSome "q" (bound "max" "0"), "DataPropertyRange(:p xsd:integer)",
  s!"DataPropertyRange(:q {bound "min" "0"})"] == some true
#guard subData [addRule, hasSome "q" (bound "max" "1"), "DataPropertyRange(:p xsd:integer)",
  s!"DataPropertyRange(:q {bound "min" "0"})"] == some false

-- A list numbered by a rule: only the first number is certain, and each item has some number. The
-- search must follow the rule from there, not go through the numbers of the second item
private def numbered (last : String) : List String :=
  ["DataPropertyRange(:index xsd:positiveInteger)", "SubClassOf(:Item DataExactCardinality(1 :index))",
    "SubClassOf(:First DataHasValue(:index \"1\"^^xsd:integer))", "ClassAssertion(:First :i1)",
    "ClassAssertion(:Item :i1)", "ClassAssertion(:Item :i2)", "ClassAssertion(:Item :i3)",
    "ClassAssertion(:Item :i4)", "ObjectPropertyAssertion(:next :i1 :i2)",
    "ObjectPropertyAssertion(:next :i2 :i3)", "ObjectPropertyAssertion(:next :i3 :i4)",
    s!"ClassAssertion(DataHasValue(:index \"{last}\"^^xsd:integer) :i4)",
    "DLSafeRule(Body(ObjectPropertyAtom(:next Variable(:x) Variable(:y)) DataPropertyAtom(:index Variable(:x) Variable(:v)) BuiltInAtom(swrlb:add Variable(:w) Variable(:v) \"1\"^^xsd:integer)) Head(DataPropertyAtom(:index Variable(:y) Variable(:w))))"]
#guard openSat (numbered "4") == some true
#guard openSat (numbered "5") == some false

/-! Classification between the classifications with and without individuals, where a datatype is not
in OWL 2: one reading of it gives models, never an inconsistency or a subsumption -/

/-- Whether the route finds the document consistent, `:A` below `:B`, and `:B` below `:A`. -/
private def between (axs : List String) : Option (Bool × Bool × Bool) :=
  match RDF.StreamingXML.resolveImportClosureAutoFast (openDoc axs) [] false with
  | .ok c =>
    let (a, b) := ("http://ex.org/A", "http://ex.org/B")
    (SWRL.classifyBetweenRuntime c.ontology [] c.rules 2 true {} .dlSafe [a, b]).map fun h =>
      (h.consistent, h.subsumptions.contains (a, b), h.subsumptions.contains (b, a))
  | .error _ => none
private def bigRule : String := "DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:Big Variable(:x))))"

#guard between ["DataPropertyRange(:d xsd:date)", "ClassAssertion(:A :a)", "SubClassOf(:A :B)",
  "SubClassOf(:B DataSomeValuesFrom(:d xsd:date))", bigRule] == some (true, true, false)
#guard between ["DataPropertyRange(:d rdfs:Literal)", "ClassAssertion(:A :a)", "SubClassOf(:A :B)",
  "SubClassOf(:B DataSomeValuesFrom(:d rdfs:Literal))", bigRule] == some (true, true, false)
#guard between ["ClassAssertion(:A :a)", "SubClassOf(:A :B)", "SubClassOf(:B DataSomeValuesFrom(:d :Teen))",
  "DatatypeDefinition(:Teen DataOneOf(\"13\"^^xsd:integer))", bigRule] == some (true, true, false)
-- `:B` is below `:A` only if every literal is a date
#guard between ["EquivalentClasses(:A DataSomeValuesFrom(:d xsd:date))", "ClassAssertion(:A :a)",
  "EquivalentClasses(:B DataSomeValuesFrom(:d rdfs:Literal))", bigRule] == none
-- Inconsistent only if every literal is a date
#guard between ["ClassAssertion(DataSomeValuesFrom(:d DataComplementOf(xsd:date)) :a)", bigRule] == none

-- Clearable `oneOf`-defined classes skip classifying `beside o` while remaining exact
#guard between ["EquivalentClasses(:Status ObjectOneOf(:s1 :s2))", "SubClassOf(:Status :B)",
  "SubClassOf(:A :B)", "ClassAssertion(:A :a)", bigRule] == some (true, true, false)
#guard match RDF.StreamingXML.resolveImportClosureAutoFast
    (openDoc ["EquivalentClasses(:Status ObjectOneOf(:s1 :s2))", "SubClassOf(:Status :B)",
      "SubClassOf(:A :B)", "ClassAssertion(:A :a)", bigRule]) [] false with
  | .ok c => SWRL.besideClearable? c.ontology == some ["http://ex.org/Status"]
  | .error _ => false
-- A `oneOf`-defined class appearing on the RHS of an axiom is not clearable
#guard match RDF.StreamingXML.resolveImportClosureAutoFast
    (openDoc ["EquivalentClasses(:Status ObjectOneOf(:s1 :s2))", "SubClassOf(:A :Status)",
      "ClassAssertion(:A :a)", bigRule]) [] false with
  | .ok c => SWRL.besideClearable? c.ontology == none
  | .error _ => false

-- The pairs in question may exclude each other although each has a model: they are asked by halves
private def onlyAlone (_ : Bool) (extra : List Axiom) : Option Bool :=
  some ([("A", ["B"]), ("A", ["C"]), ("D", ["E"])].any fun g => extra == [SWRL.besideWitness "x" g])

#guard SWRL.refuteGaps onlyAlone "x" 5 true [("A", ["B", "C"]), ("D", ["E"])]
#guard !SWRL.refuteGaps onlyAlone "x" 6 true [("A", ["B", "C"]), ("D", ["E", "F"])]
#guard !SWRL.refuteGaps (fun _ _ => none) "x" 5 true [("A", ["B", "C"]), ("D", ["E"])]

-- Materialization writes what the search proves, with both completeness labels
#guard match OFNQuery.runMaterializeDocument "o" (openDoc ["Declaration(Class(:Big))",
    "ClassAssertion(:Person :a)", bigFrom "19", nextAge]) [] false .ofn with
  | (_, j, some out) => (out.splitOn "ClassAssertion(<http://ex.org/Big> <http://ex.org/a>)").length == 2 &&
      ["lean_verified", "core_complete", "assertions_complete"].all fun k =>
        (j.getObjValAs? Bool k).toOption == some true
  | _ => false

end SabrinaTests.SWRL
