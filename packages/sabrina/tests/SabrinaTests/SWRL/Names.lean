import SabrinaTests.SWRL.Base

/-! Names only rules use. -/

namespace SabrinaTests.SWRL

open Lean Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF.OWLMapping Sabrina.OWL2.Materialize Sabrina.CLI

/-! ### Names that only rules use

None of the classes, properties and individuals asked for is declared or used in an axiom. -/

/-- Whether a proved and complete materialization of `axs` writes every line of `needles`. -/
private def writes (axs needles : List String) : Bool :=
  match OFNQuery.runMaterializeDocument "o" (openDoc axs) [] false .ofn with
  | (_, j, some out) => needles.all (fun n => (out.splitOn n).length > 1) &&
      ["lean_verified", "core_complete", "assertions_complete"].all fun k =>
        (j.getObjValAs? Bool k).toOption == some true
  | _ => false

#guard writes (orderCases "xsd:integer" ["greaterThan", "lessThan", "equal"])
  ["ClassAssertion(<http://ex.org/Big> <http://ex.org/a>)"]
#guard writes ["DataPropertyDomain(:p ObjectOneOf(:a))", greaterRule, hasSome "q" (bound "max" "0"),
    s!"DataPropertyRange(:p {bound "min" "1"})"]
  ["SubDataPropertyOf(<http://ex.org/p> <http://ex.org/r>)"]
private def ruleNames : List String := ["ClassAssertion(:C :c)",
  "DLSafeRule(Body(ClassAtom(:C Variable(:x))) Head(ClassAtom(:New :b) ObjectPropertyAtom(:rel Variable(:x) :b)))"]
#guard writes ruleNames ["ClassAssertion(<http://ex.org/New> <http://ex.org/b>)",
  "ObjectPropertyAssertion(<http://ex.org/rel> <http://ex.org/c> <http://ex.org/b>)"]
#guard match OFNQuery.runRealize (Json.arr #[toJson OFNQuery.realizeFormat, toJson "o",
    toJson (openDoc ruleNames)]) with
  | (_, j) => (j.getObjValAs? Bool "lean_verified").toOption == some true &&
      (j.compress.splitOn "http://ex.org/New").length > 1 && (j.compress.splitOn "http://ex.org/b").length > 1

end SabrinaTests.SWRL
