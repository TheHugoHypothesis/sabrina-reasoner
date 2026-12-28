import SabrinaTests.SWRL.Base

/-! The incremental OWL 2 RL engine, conclusions with anonymous individuals. -/

namespace SabrinaTests.SWRL

open Lean Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF.OWLMapping Sabrina.OWL2.Materialize Sabrina.CLI

/-! ### A.3 Certified Incremental OWL 2 RL + SWRL DRed Engine -/

#guard
  let tbox : Ontology := [
    .inverseObjectProperties (.named (ex "hasParent")) (.named (ex "hasChild")),
    .transitiveObjectProperty (.named (ex "ancestor")),
    .subObjectProperty (.named (ex "hasParent")) (.named (ex "ancestor")),
    .functionalObjectProperty (.named (ex "hasMother")),
    .subClassOf (.named (ex "Parent")) (.objectAll (.named (ex "hasChild")) (.named (ex "Child"))),
    .disjointClasses [.named (ex "Child"), .named (ex "Robot")]
  ]
  let rule : SWRLRule := {
    body := [
      .objectPropertyAtom (.named (ex "ancestor")) (.var (vIRI "x")) (.var (vIRI "y")),
      .classAtom (.named (ex "Child")) (.var (vIRI "x"))
    ],
    head := [.classAtom (.named (ex "Descendant")) (.var (vIRI "x"))]
  }
  let c := IncrementalRL.compileRL tbox [rule]
  let st0 := IncrementalRL.RLDRedState.init c
  let (st1, _) := st0.assertFact 1 (.obj (ex "hasParent") (ex "a") (ex "b"))
  let (st2, _) := st1.assertFact 2 (.obj (ex "hasParent") (ex "b") (ex "c"))
  let (st3, _) := st2.assertFact 3 (.cls (ex "Parent") (ex "b"))
  -- Inverse: hasChild(b, a); ObjectAllValuesFrom: Child(a); Transitive: ancestor(a, c); SWRL: Descendant(a)
  let ok1 := (st3.queryFact (.obj (ex "hasChild") (ex "b") (ex "a"))).isSome &&
             (st3.queryFact (.cls (ex "Child") (ex "a"))).isSome &&
             (st3.queryFact (.obj (ex "ancestor") (ex "a") (ex "c"))).isSome &&
             (st3.queryFact (.cls (ex "Descendant") (ex "a"))).isSome &&
             st3.checkClash.isNone
  -- Functional merge + SameAs congruence + DisjointClasses clash
  let (st4, _) := st3.assertFact 4 (.obj (ex "hasMother") (ex "x") (ex "a"))
  let (st5, _) := st4.assertFact 5 (.obj (ex "hasMother") (ex "x") (ex "a2"))
  let (st6, _) := st5.assertFact 6 (.cls (ex "Robot") (ex "a2"))
  let ok2 := (st6.queryFact (.sameAs (ex "a") (ex "a2"))).isSome &&
             (st6.queryFact (.cls (ex "Child") (ex "a2"))).isSome &&
             st6.checkClash.isSome
  -- DRed retracting fact 6 clears the clash while keeping Child(a2) and Descendant(a)
  let (st7, _, _) := st6.retractId 6
  let ok3 := st7.checkClash.isNone &&
             (st7.queryFact (.cls (ex "Child") (ex "a2"))).isSome &&
             (st7.queryFact (.cls (ex "Descendant") (ex "a"))).isSome
  ok1 && ok2 && ok3

/-! ### Conclusion ontologies: several axioms about shared anonymous individuals -/

private def conclusionQuery (premise conclusion : List String) : String × Bool :=
  let doc := fun (axs : List String) => "Prefix(:=<http://ex.org/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/o>
" ++ "\n".intercalate axs ++ ")"
  let (_, j) := OFNQuery.run (Json.arr #[toJson OFNQuery.requestFormat, toJson "concl",
    toJson (doc premise), toJson (doc conclusion)])
  (jsonFieldStr j "verdict", (j.getObjValAs? Bool "lean_verified").toOption.getD false)

private def treePremise : List String :=
  ["ObjectPropertyAssertion(:r :a :b)", "ClassAssertion(:B :b)", "ClassAssertion(:C :a)"]

-- A tree is rolled up into one class assertion, with a verified answer both ways
#guard conclusionQuery treePremise
  ["ObjectPropertyAssertion(:r _:x _:y)", "ClassAssertion(:B _:y)", "ClassAssertion(:C _:x)"] ==
  ("ENTAILED", true)
#guard conclusionQuery treePremise
  ["ObjectPropertyAssertion(:r _:x _:y)", "ClassAssertion(:B _:x)"] == ("SENTENCE_INDEPENDENT", true)
#guard conclusionQuery ["ObjectPropertyRange(:r :A)", "DisjointClasses(:A :B)", "ClassAssertion(:A :a)"]
  ["ObjectPropertyAssertion(:r _:x _:y)", "ClassAssertion(:B _:y)"] == ("REFUTED", true)

-- A cycle is not a tree
#guard (conclusionQuery treePremise ["ObjectPropertyAssertion(:r _:x _:y)",
  "ObjectPropertyAssertion(:r _:y _:z)", "ObjectPropertyAssertion(:r _:z _:x)"]).1 == "UNSUPPORTED"

-- Rules apply to the named individuals of the whole conclusion in every group: `:c` satisfies the
-- first axiom, although only the second one names it
#guard conclusionQuery
  ["DLSafeRule(Body(ClassAtom(owl:Thing Variable(:x))) Head(ClassAtom(:A Variable(:x))))"]
  ["ClassAssertion(:A _:x)", "ClassAssertion(owl:Thing :c)"] == ("ENTAILED", true)

-- Queries about anonymous individuals with rules, both ways
private def anonymousQuery (premise : List String) (q : String) : String × Bool :=
  let (_, j) := OFNQuery.run (Json.arr #[toJson OFNQuery.requestFormat, toJson "o",
    toJson ("Prefix(:=<http://ex.org/>)\nOntology(<http://ex.org/o>\n" ++
      "\n".intercalate (premise ++
        ["DLSafeRule(Body(ClassAtom(:B Variable(:x))) Head(ClassAtom(:A Variable(:x))))"]) ++ ")"),
    toJson q])
  (jsonFieldStr j "verdict", (j.getObjValAs? Bool "lean_verified").toOption.getD false)

#guard anonymousQuery ["ClassAssertion(:B :b)"] "ClassAssertion(:A _:x)" == ("ENTAILED", true)
#guard anonymousQuery ["ClassAssertion(:B _:b)", "ClassAssertion(:C :c)"] "ClassAssertion(:A _:x)" ==
  ("SENTENCE_INDEPENDENT", true)
#guard anonymousQuery ["ClassAssertion(:B :b)", "DisjointClasses(:A :C)", "SubClassOf(:C :B)",
  "ObjectPropertyDomain(:r :A)", "SubClassOf(:A ObjectAllValuesFrom(:r :C))",
  "SubClassOf(:D ObjectSomeValuesFrom(:r :A))"] "ClassAssertion(:D _:x)" == ("REFUTED", true)

end SabrinaTests.SWRL
