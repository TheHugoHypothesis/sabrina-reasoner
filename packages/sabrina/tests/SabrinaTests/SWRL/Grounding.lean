import SabrinaTests.SWRL.Base

/-! Grounding on demand, all services on one document, extended built-ins, auxiliary guards. -/

namespace SabrinaTests.SWRL

open Lean Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF.OWLMapping Sabrina.OWL2.Materialize Sabrina.CLI

/-! ### 7. Lazy CEGAR Grounding Loop on Larger ABox (16 Named Individuals, 256 Groundings > 64) -/

private def cegarNamedInds : List IRI :=
  (List.range 16).map fun k => ex s!"n{k}"

private def cegarRule : SWRLRule := {
  body := [
    .classAtom (.named (ex "Source")) (.var (vIRI "x")),
    .objectPropertyAtom (.named (ex "link")) (.var (vIRI "x")) (.var (vIRI "y"))
  ],
  head := [
    .classAtom (.named (ex "Target")) (.var (vIRI "y"))
  ]
}

private def cegarBaseOnt : Ontology :=
  [.disjointClasses [.named (ex "Target"), .named (ex "Blocked")],
   .classAssertion (.named (ex "Source")) (.named (ex "n0")),
   .objectAssertion (.named (ex "link")) (.named (ex "n0")) (.named (ex "n1"))]

#guard
  match decideWithSWRLFast? cegarBaseOnt cegarNamedInds [cegarRule] with
  | .ok (some true) => true
  | _ => false

#guard
  let clashOnt := .classAssertion (.named (ex "Blocked")) (.named (ex "n1")) :: cegarBaseOnt
  match decideWithSWRLFast? clashOnt cegarNamedInds [cegarRule] with
  | .ok (some false) => true
  | _ => false

/-! ### 8. End-to-End Turtle Query, Realization, Materialization, and SWRL Justification -/

#guard
  let (c1, j1) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "ttl-senior-pos", toJson turtleSWRLDoc,
    toJson "ClassAssertion(ex:Senior ex:alice)"
  ])
  let (c2, j2) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "ttl-senior-neg", toJson turtleSWRLDoc,
    toJson "ClassAssertion(ex:Senior ex:bob)"
  ])
  c1 == 0 && jsonFieldStr j1 "verdict" == "ENTAILED" &&
  c2 == 0 && jsonFieldStr j2 "verdict" == "SENTENCE_INDEPENDENT"

-- Materialization to `.ofn` and `.ttl` includes inferred SWRL assertions, preserves SWRL rules,
-- and does not leak internal `owl:topObjectProperty` grounding axioms
#guard
  let (code, metaJson, rendered?) := OFNQuery.runMaterializeDocument "uncle-mat" uncleDoc [] false .ofn {}
  match rendered? with
  | some txt =>
    code == 0 && jsonFieldStr metaJson "verdict" == "MATERIALIZED" &&
    match parseDocument txt with
    | .ok matDoc =>
      matDoc.rules.length == 1 &&
      matDoc.ontology.contains (.objectAssertion (.named (ex "hasUncle")) (.named (ex "alice")) (.named (ex "charlie"))) &&
      !matDoc.ontology.any (fun
        | .subClassOf (.named c) _ => c == thing
        | _ => false)
    | .error _ => false
  | none => false

-- Justification for a SWRL-derived entailment surfaces the `DLSafeRule(...)` cleanly
#guard
  let (code, j) := OFNQuery.runExplainDocument "uncle-exp" uncleDoc
    (some "ObjectPropertyAssertion(ex:hasUncle ex:alice ex:charlie)") [] false (some 3)
  code == 0 && jsonFieldStr j "verdict" == "EXPLAINED" &&
  (j.compress.splitOn "DLSafeRule(").length ≥ 2

/-! ### 9. Extended Built-Ins, Multi-Rule Fixpoint Chaining, Data-Property Materialization, and Strict SWRL Typing -/

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#replace"
  [.string "foo-123 bar-456", .string "([a-z]+)-([0-9]+)", .string "$2:$1"] ==
  some (.string "123:foo 456:bar")

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#replace"
  [.string "cat dog bird", .string "cat|bird", .string "pet"] ==
  some (.string "pet dog pet")

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#pow"
  [.number 2, .number 10] == some (.number 1024)

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#roundHalfToEven"
  [.number (5 / 2)] == some (.number 2)

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#normalizeSpace"
  [.string "  alpha \t\n  beta  "] == some (.string "alpha beta")

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#translate"
  [.string "a-b-c", .string "abc-", .string "XYZ"] == some (.string "XYZ")

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#substringBefore"
  [.string "left:right", .string ":"] == some (.string "left")

#guard evalBuiltinOutput? "http://www.w3.org/2003/11/swrlb#substringAfter"
  [.string "left:right", .string ":"] == some (.string "right")

-- Reverse-ordered two-rule concrete chain with a data subproperty supplying the input value
private def chainedDataSWRLDoc : String := "
Prefix(ex:=<http://example.org/swrl#>)
Prefix(var:=<urn:swrl:var#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
Ontology(<http://example.org/swrl/chain>
  Declaration(DataProperty(ex:rawScore))
  Declaration(DataProperty(ex:score))
  Declaration(DataProperty(ex:scaled))
  Declaration(DataProperty(ex:finalScore))
  Declaration(NamedIndividual(ex:item1))
  SubDataPropertyOf(ex:rawScore ex:score)
  DataPropertyAssertion(ex:rawScore ex:item1 \"3\"^^xsd:integer)
  DLSafeRule(
    Body(
      DataPropertyAtom(ex:scaled Variable(var:x) Variable(var:m))
      BuiltInAtom(swrlb:add Variable(var:f) Variable(var:m) \"1\"^^xsd:integer)
    )
    Head(
      DataPropertyAtom(ex:finalScore Variable(var:x) Variable(var:f))
    )
  )
  DLSafeRule(
    Body(
      DataPropertyAtom(ex:score Variable(var:x) Variable(var:s))
      BuiltInAtom(swrlb:multiply Variable(var:m) Variable(var:s) \"2\"^^xsd:integer)
    )
    Head(
      DataPropertyAtom(ex:scaled Variable(var:x) Variable(var:m))
    )
  )
)
"

#guard
  let (c, j) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "chain-pos", toJson chainedDataSWRLDoc,
    toJson "DataPropertyAssertion(ex:finalScore ex:item1 \"7\"^^xsd:integer)"
  ])
  c == 0 && jsonFieldStr j "verdict" == "ENTAILED"

#guard
  let expectedFinal : Axiom :=
    .dataAssertion (ex "finalScore") (.named (ex "item1"))
      { lexical := "7", datatype := "http://www.w3.org/2001/XMLSchema#integer" }
  let (cOn, jOn, txtOn) := OFNQuery.runMaterializeDocument "chain-mat-on" chainedDataSWRLDoc [] false .ofn {}
  let (cOff, jOff, txtOff) := OFNQuery.runMaterializeDocument "chain-mat-off" chainedDataSWRLDoc [] false .ofn
    { includeDataPropertyAssertions := false }
  match txtOn, txtOff with
  | some sOn, some sOff =>
    cOn == 0 && jsonFieldStr jOn "verdict" == "MATERIALIZED" &&
    cOff == 0 && jsonFieldStr jOff "verdict" == "MATERIALIZED" &&
    match parseDocument sOn, parseDocument sOff with
    | .ok dOn, .ok dOff =>
      dOn.ontology.contains expectedFinal && !dOff.ontology.contains expectedFinal
    | _, _ => false
  | _, _ => false

-- The generated value feeds back through an OWL data subproperty axiom.
private def feedbackSWRLDoc (guard : String) : String := "
Prefix(ex:=<http://example.org/swrl#>)
Prefix(var:=<urn:swrl:var#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
Ontology(<http://example.org/swrl/feedback>
  Declaration(DataProperty(ex:value))
  Declaration(DataProperty(ex:next))
  Declaration(NamedIndividual(ex:item1))
  SubDataPropertyOf(ex:next ex:value)
  DataPropertyAssertion(ex:value ex:item1 \"1\"^^xsd:integer)
  DLSafeRule(
    Body(
      DataPropertyAtom(ex:value Variable(var:x) Variable(var:n))
      BuiltInAtom(swrlb:add Variable(var:m) Variable(var:n) \"1\"^^xsd:integer)
      " ++ guard ++ "
    )
    Head(DataPropertyAtom(ex:next Variable(var:x) Variable(var:m)))
  )
)
"

#guard
  let guard := "BuiltInAtom(swrlb:lessThan Variable(var:n) \"3\"^^xsd:integer)"
  let (code, result) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "finite-feedback", toJson (feedbackSWRLDoc guard),
    toJson "DataPropertyAssertion(ex:next ex:item1 \"3\"^^xsd:integer)"
  ])
  code == 0 && jsonFieldStr result "verdict" == "ENTAILED"

#guard
  let (code, result) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "growing-feedback", toJson (feedbackSWRLDoc ""),
    toJson "DataPropertyAssertion(ex:next ex:item1 \"3\"^^xsd:integer)"
  ])
  code == 2 && jsonFieldStr result "verdict" == "UNSUPPORTED" &&
    jsonFieldStr result "reason" ==
      "SWRL concrete-value grounding exceeded its candidate growth budget before reaching a fixpoint"

-- Strict OWL 2 DL typing rejects an undeclared entity appearing only inside a SWRL rule
private def undeclaredSWRLDoc : String := "
Prefix(ex:=<http://example.org/swrl#>)
Prefix(var:=<urn:swrl:var#>)
Ontology(<http://example.org/swrl/undecl>
  Declaration(Class(ex:A))
  Declaration(NamedIndividual(ex:i1))
  ClassAssertion(ex:A ex:i1)
  DLSafeRule(
    Body(ClassAtom(ex:A Variable(var:x)))
    Head(ClassAtom(ex:UndeclaredOnlyInRule Variable(var:x)))
  )
)
"

#guard
  match parseDocument undeclaredSWRLDoc with
  | .ok doc =>
    (StrictTyping.diagnoseStrictTypedOWL2DLWithRules doc.declarations doc.annotationAxioms doc.ontology doc.rules).isSome
  | .error _ => false

/-! ### 10. Nominal-Anchored Auxiliary-Guard Encoding on Larger ABoxes (O(|I|), Zero `topObjectProperty`) -/

private def binaryHeadRule : SWRLRule := {
  body := [
    .objectPropertyAtom (.named (ex "relA")) (.var (vIRI "e")) (.var (vIRI "d")),
    .classAtom (.named (ex "Marker")) (.var (vIRI "d"))
  ],
  head := [
    .objectPropertyAtom (.named (ex "relB")) (.var (vIRI "e")) (.var (vIRI "d"))
  ]
}

#guard
  let inds := (List.range 12).map fun k => ex s!"u{k}"
  let ont : Ontology := [
    .objectAssertion (.named (ex "relA")) (.named (ex "u0")) (.named (ex "u1")),
    .classAssertion (.named (ex "Marker")) (.named (ex "u1"))
  ]
  match lowerSWRLRulesGuardedWithProvenance ont inds [binaryHeadRule] with
  | .ok (some g, gAxs, prov) =>
    let ruleAxs := prov.map Prod.fst
    -- Linear in |I| (12 axioms, NOT 12² = 144), zero `owl:topObjectProperty`
    gAxs.length == 12 && ruleAxs.length == 12 &&
    !ruleAxs.any (fun ax => StrictTyping.axiomObjProps ax |>.contains topObjectProperty) &&
    -- Entails relB(u0, u1)
    let fullOnt := ont ++ gAxs ++ ruleAxs
    let negQuery := Axiom.negativeObjectAssertion (.named (ex "relB")) (.named (ex "u0")) (.named (ex "u1"))
    Classification.fastConsistencyCheck fullOnt == some true &&
    Classification.fastConsistencyCheck (negQuery :: fullOnt) == some false &&
    !SWRL.ontologyHasClass g ont
  | _ => false

end SabrinaTests.SWRL
