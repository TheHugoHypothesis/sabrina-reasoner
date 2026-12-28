import SabrinaTests.SWRL.Base

/-! Rules that read data values nobody asserted. -/

namespace SabrinaTests.SWRL

open Lean Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF.OWLMapping Sabrina.OWL2.Materialize Sabrina.CLI

/-! ### Rules that read data values nobody asserted -/

private def adultRule : String :=
  "DLSafeRule(Body(DataPropertyAtom(:age Variable(:x) Variable(:v)) BuiltInAtom(swrlb:greaterThanOrEqual Variable(:v) \"18\"^^xsd:integer)) Head(ClassAtom(:Adult Variable(:x))))"
private def copyRule : String :=
  "DLSafeRule(Body(DataPropertyAtom(:age Variable(:x) Variable(:v))) Head(DataPropertyAtom(:size Variable(:x) Variable(:v))))"
private def sameAgeRule : String :=
  "DLSafeRule(Body(DataPropertyAtom(:age Variable(:x) Variable(:v)) DataPropertyAtom(:age Variable(:y) Variable(:v))) Head(ObjectPropertyAtom(:knows Variable(:x) Variable(:y))))"
private def olderRule : String :=
  "DLSafeRule(Body(DataPropertyAtom(:age Variable(:x) Variable(:v)) DataPropertyAtom(:age Variable(:y) Variable(:w)) BuiltInAtom(swrlb:greaterThan Variable(:v) Variable(:w))) Head(ObjectPropertyAtom(:older Variable(:x) Variable(:y))))"

/-- Verdict, `lean_verified`, and whether the materialized document contains `needle`. -/
private def openAnswers (axs : List String) (needle : String) :
    (String × Bool) × (String × Bool) × Bool :=
  let lv := fun (j : Json) => (jsonFieldStr j "verdict", (j.getObjValAs? Bool "lean_verified").toOption.getD false)
  let (_, c) := OFNQuery.runClassifyDocument "o" (openDoc axs) [] false
  let (_, m, out?) := OFNQuery.runMaterializeDocument "o" (openDoc axs) [] false .ofn
  (lv c, lv m, ((out?.getD "").splitOn needle).length > 1)

private def openTypes (axs : List String) : Option (Bool × List (List IRI)) :=
  match RDF.StreamingXML.resolveImportClosureAutoFast (openDoc axs) [] false with
  | .ok c => (OpenServices.openRealize c.ontology c.declarations c.rules).map fun r =>
      (r.consistent, r.entries.map (·.allTypes))
  | .error _ => none

-- `:a` has some age, at least 18, so it is an adult whatever the age is
#guard openAnswers ["ClassAssertion(:Person :a)", adultRule] "ClassAssertion(<http://ex.org/Adult>" ==
  (("CLASSIFIED", true), ("MATERIALIZED", true), true)
#guard (openTypes ["ClassAssertion(:Person :a)", adultRule]).map (·.2.map List.length) == some [2]
-- Rules are DL-safe: they say nothing of unnamed persons, so `Person ⊑ Adult` does not follow
#guard (OFNQuery.runClassifyDocument "o" (openDoc ["ClassAssertion(:Person :a)", adultRule]) [] false).2.compress
  |>.splitOn "[\"http://ex.org/Person\",\"http://ex.org/Adult\"]]" |>.length |> (· == 1)
-- A copied value keeps its range
#guard openAnswers ["ClassAssertion(:Person :a)", copyRule,
    "SubClassOf(DataSomeValuesFrom(:size xsd:integer) :Big)"] "ClassAssertion(<http://ex.org/Big>" ==
  (("CLASSIFIED", true), ("MATERIALIZED", true), true)
-- An unknown age equals itself
#guard openAnswers ["ClassAssertion(:Person :a)", "ClassAssertion(:Person :b)",
    "FunctionalDataProperty(:age)", olderRule, sameAgeRule]
    "ObjectPropertyAssertion(<http://ex.org/knows> <http://ex.org/b> <http://ex.org/b>)" ==
  (("CLASSIFIED", true), ("MATERIALIZED", true), true)
-- Refutations that no single value shows: the copied age is at least 18 and at most 10; `:a` is at
-- least 18, `:b` at most 10, and `:a` is not older
#guard (openAnswers ["ClassAssertion(:Person :a)", copyRule,
    "SubClassOf(owl:Thing DataAllValuesFrom(:size DatatypeRestriction(xsd:integer xsd:maxInclusive \"10\"^^xsd:integer)))"] "").1 ==
  ("INCONSISTENT_ONTOLOGY", true)
#guard (openAnswers ["ClassAssertion(:Person :a)", olderRule,
    "ClassAssertion(DataSomeValuesFrom(:age DatatypeRestriction(xsd:integer xsd:maxInclusive \"10\"^^xsd:integer)) :b)",
    "NegativeObjectPropertyAssertion(:older :a :b)"] "").1 == ("INCONSISTENT_ONTOLOGY", true)

/-! ### Property assertions completed from a model (`AssertionFill`)

The step starts from nothing written, so every entailed assertion must come from it. -/

private def filled (doc : String) : Option (List (String × String × String) × Bool) :=
  let short := fun (i : IRI) => i.replace "http://ex.org/" ""
  match RDF.StreamingXML.resolveImportClosureAutoFast doc [] false with
  | .ok c =>
    let d := AssertionFill.complete (Sabrina.CLI.ruleInds c) c.ontology c.declarations c.rules {} []
    some (d.1.filterMap fun
      | .objectAssertion (.named r) (.named a) (.named b) => some (short r, short a, short b)
      | .dataAssertion p (.named a) l => some (short p, short a, l.lexical)
      | _ => none, d.2)
  | .error _ => none

private def sameFacts (x : Option (List (String × String × String) × Bool))
    (y : List (String × String × String)) : Bool :=
  match x with
  | some (l, true) => l.length == y.length && y.all l.contains
  | _ => false

-- The only integer strictly between 4 and 6 is entailed though no literal names it; the string that
-- `:a` must have for `:q` is not determined
#guard sameFacts (filled (openDoc ["ClassAssertion(:A :a)", "SubClassOf(:A DataSomeValuesFrom(:q xsd:string))",
  "SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minExclusive \"4\"^^xsd:integer xsd:maxExclusive \"6\"^^xsd:integer)))"]))
  [("p", "a", "5")]
-- `:a` is related to `:b` or to `:c`, whichever a model picks; the entailed edges are told apart
#guard sameFacts (filled (openDoc ["ClassAssertion(ObjectSomeValuesFrom(:r ObjectOneOf(:b :c)) :a)",
  "SubObjectPropertyOf(:s :t)", "ObjectPropertyAssertion(:s :b :c)", "ClassAssertion(ObjectHasValue(:s :b) :c)"]))
  [("t", "b", "c"), ("s", "c", "b"), ("t", "c", "b")]
-- A rule copies the determined age, not the one that is only bounded
#guard sameFacts (filled (openDoc ["ClassAssertion(:Person :a)", copyRule,
  "ClassAssertion(DataHasValue(:age \"20\"^^xsd:integer) :b)"]))
  [("age", "b", "20"), ("size", "b", "20")]
-- The answer says that all are written, and is proved
#guard match OFNQuery.runMaterializeDocument "o" (openDoc ["ClassAssertion(:Person :a)",
    "ClassAssertion(:Person :b)", olderRule, sameAgeRule, copyRule]) [] false .ofn with
  | (_, j, _) => (j.getObjValAs? Bool "assertions_complete").toOption == some true &&
      (j.getObjValAs? Bool "lean_verified").toOption == some true

end SabrinaTests.SWRL
