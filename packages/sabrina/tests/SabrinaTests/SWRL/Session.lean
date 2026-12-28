import SabrinaTests.SWRL.Base

/-! Sessions. -/

namespace SabrinaTests.SWRL

open Lean Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF.OWLMapping Sabrina.OWL2.Materialize Sabrina.CLI

/-! ### Sessions: answers are about the active document -/

/-- The verdicts and labels of a session that loads `axs` and then runs `cmds`. -/
private def session (doc : String) (cmds : List (List (String × String))) :
    List (String × Option Bool) :=
  let line := fun (fields : List (String × String)) =>
    (Json.mkObj (fields.map fun (k, v) => (k, toJson v))).compress
  ((SessionMain.replies (line [("cmd", "load_tbox"), ("ofn", doc)] :: cmds.map line)).drop 1).filterMap
    fun j => if (j.getObjVal? "verdict").toOption.isSome then some (label j) else none

private def nothingDoc : String := "Prefix(:=<http://ex.org/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/o>
DLSafeRule(Body(ClassAtom(owl:Thing Variable(:x))) Head(ClassAtom(owl:Nothing Variable(:x)))))"

-- The rule refutes every named individual; without one the document is consistent again
#guard session nothingDoc [[("cmd", "assert"), ("id", "f"), ("ofn", "ClassAssertion(:C :a)")],
    [("cmd", "check_consistency")], [("cmd", "retract"), ("id", "f")], [("cmd", "check_consistency")],
    [("cmd", "query"), ("ofn", "SubClassOf(:C :D)")]] ==
  [("INCONSISTENT_ONTOLOGY", some true), ("SATISFIABLE", some true), ("SENTENCE_INDEPENDENT", some true)]

private def elSessionDoc : String := "Prefix(:=<http://ex.org/>) Ontology(<http://ex.org/o>
SubClassOf(:A :B) SubClassOf(ObjectSomeValuesFrom(:r :B) :C) DisjointClasses(:B :D))"

-- The live EL engine follows assertions and retractions
#guard session elSessionDoc [[("cmd", "assert"), ("id", "f"), ("ofn", "ClassAssertion(:A :b)")],
    [("cmd", "assert"), ("id", "g"), ("ofn", "ObjectPropertyAssertion(:r :a :b)")],
    [("cmd", "query"), ("ofn", "ClassAssertion(:C :a)")], [("cmd", "query"), ("ofn", "ClassAssertion(:D :b)")],
    [("cmd", "query"), ("ofn", "ClassAssertion(:D :a)")], [("cmd", "retract"), ("id", "f")],
    [("cmd", "query"), ("ofn", "ClassAssertion(:C :a)")], [("cmd", "check_consistency")]] ==
  [("ENTAILED", some true), ("REFUTED", some true), ("SENTENCE_INDEPENDENT", some true),
    ("SENTENCE_INDEPENDENT", some true), ("SATISFIABLE", some true)]

-- The halves of an equivalence can hold one by one and not together
#guard label (OFNQuery.run (Json.arr #[toJson OFNQuery.requestFormat, toJson "o",
    toJson "Prefix(:=<http://ex.org/>) Ontology(<http://ex.org/o>
ClassAssertion(ObjectUnionOf(ObjectIntersectionOf(:A ObjectComplementOf(:B)) ObjectIntersectionOf(:B ObjectComplementOf(:A))) :a))",
    toJson "EquivalentClasses(:A :B)"])).2 == ("REFUTED", some true)

end SabrinaTests.SWRL
