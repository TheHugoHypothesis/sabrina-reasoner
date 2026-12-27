import SabrinaTests.SWRL.Base

/-! Arithmetic, order and defined datatypes on values nobody asserted. -/

namespace SabrinaTests.SWRL

open Lean Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF.OWLMapping Sabrina.OWL2.Materialize Sabrina.CLI

/-! ### Arithmetic and order on values nobody asserted (`symDecide`) -/

private def sizeRule (op : String) : String :=
  twoValueRule (op ++ " Variable(:s) Variable(:v) Variable(:w)")
    "DataPropertyAtom(:size Variable(:x) Variable(:s))"
/-! ### Datatype definitions and rules that read values nobody asserted (`unfoldRuled`) -/

section DefinedDatatypes

private def defs : List String := [teenDef,
  "Declaration(Datatype(:Old)) DatatypeDefinition(:Old DataComplementOf(:Teen))"]
private def teenRule (head : String) : String :=
  "DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v)) DataPropertyAtom(:q Variable(:x) Variable(:w)) DataRangeAtom(:Teen Variable(:v)) BuiltInAtom(swrlb:lessThan Variable(:v) Variable(:w))) Head(" ++ head ++ "))"
private def verdictOf (axs : List String) (query : List String) : Option (String × Bool) :=
  let (_, j) := OFNQuery.run (Json.arr (#[toJson OFNQuery.requestFormat, toJson "defs",
    toJson (openDoc (defs ++ axs))] ++ (query.map toJson).toArray))
  return ((← (j.getObjValAs? String "verdict").toOption), (← isVerified j))
private def teenAndOlder : List String := [hasSome "p" ":Teen", hasSome "q" (bound "min" "30")]

-- A defined range in the ontology and in a rule atom
#guard verdictOf (teenRule "ClassAtom(:T Variable(:x))" :: teenAndOlder) [] ==
  some ("SATISFIABLE", true)
#guard verdictOf (teenRule "ClassAtom(:T Variable(:x))" :: teenAndOlder) ["ClassAssertion(:T :a)"] ==
  some ("ENTAILED", true)
-- The query may name a defined datatype
#guard verdictOf (teenRule "ClassAtom(:T Variable(:x))" :: teenAndOlder)
  ["ClassAssertion(DataSomeValuesFrom(:q :Old) :a)"] == some ("ENTAILED", true)
#guard verdictOf (teenRule "ClassAtom(owl:Nothing Variable(:x))" :: teenAndOlder) [] ==
  some ("INCONSISTENT_ONTOLOGY", true)
-- Two teens need not be ordered
#guard verdictOf [hasSome "p" ":Teen", hasSome "q" ":Teen", teenRule "ClassAtom(:T Variable(:x))"]
  ["ClassAssertion(:T :a)"] == some ("SENTENCE_INDEPENDENT", true)
-- `owl:real` values nobody asserted, compared by a rule: undecided, and said so
#guard verdictOf [hasSome "p" "owl:real", hasSome "q" "owl:real",
  twoValueRule "lessThan Variable(:v) Variable(:w)" "ClassAtom(:T Variable(:x))"]
  ["ClassAssertion(:T :a)"] == some ("UNKNOWN", false)

end DefinedDatatypes

/-- Whether `:a` is `:Big` in every model: `some false` when a model denies it. -/
private def bigA (axs : List String) : Option Bool :=
  (openSat ("ClassAssertion(ObjectComplementOf(:Big) :a)" :: axs)).map (!·)

-- One more than an age of at least 18 is at least 19, and may be less than 20
#guard bigA ["ClassAssertion(:Person :a)", bigFrom "19", nextAge] == some true
#guard bigA ["ClassAssertion(:Person :a)", bigFrom "20", nextAge] == some false
#guard bigA ["ClassAssertion(:Person :a)", bigFrom "36",
  ageRule "multiply Variable(:w) Variable(:v) \"2\"^^xsd:integer"] == some true
-- Sums, differences and products of two unknown values
#guard bigA [hasSome "p" (bound "min" "3"), hasSome "q" (bound "min" "4"), sizeRule "add", bigFrom "7"] == some true
#guard bigA [hasSome "p" (bound "min" "3"), hasSome "q" (bound "min" "4"), sizeRule "add", bigFrom "8"] == some false
#guard bigA [hasSome "p" (bound "min" "10"), hasSome "q" (bound "max" "3"), sizeRule "subtract", bigFrom "7"] == some true
#guard bigA [hasSome "p" (bound "min" "3"), hasSome "q" (bound "min" "4"), sizeRule "multiply", bigFrom "12"] == some true
#guard bigA [hasSome "p" (bound "min" "3"), hasSome "q" (bound "min" "4"), sizeRule "multiply", bigFrom "13"] == some false
#guard bigA [hasSome "age" (bound "max" "-5"), ageRule "abs Variable(:w) Variable(:v)", bigFrom "5"] == some true
-- Of two values one is greater, or they are equal: numbers and strings
#guard bigA (orderCases "xsd:integer" ["greaterThan", "lessThan", "equal"]) == some true
#guard bigA (orderCases "xsd:string" ["greaterThan", "lessThan", "equal"]) == some true
#guard bigA (orderCases "xsd:integer" ["greaterThan", "lessThan"]) == some false
#guard bigA (orderCases "xsd:string" ["greaterThan", "lessThan"]) == some false
-- A functional value cannot be its own successor
#guard openSat [hasSome "p" "xsd:integer", "FunctionalDataProperty(:p)",
  "DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v)) BuiltInAtom(swrlb:add Variable(:w) Variable(:v) \"1\"^^xsd:integer)) Head(DataPropertyAtom(:p Variable(:x) Variable(:w))))"] == some false
-- A square is not negative
#guard openSat [hasSome "p" "xsd:integer", squareRule, s!"DataPropertyRange(:size {bound "max" "-1"})"] == some false
#guard openSat [hasSome "p" "xsd:integer", squareRule, "DataPropertyRange(:size DataOneOf(\"4\"^^xsd:integer))"] == some true

end SabrinaTests.SWRL
