import Sabrina.Services.Explain.Justification
import Sabrina.Services.Explain.RuleExplain
import Proofs.Services.Explain.Justification
import Proofs.Services.Explain.RuleExplain

/-! Regression tests for `Sabrina.OWL2.Justification`:
    - Single & multiple (diamond) minimal justifications for entailment
    - Single & multiple minimal justifications for inconsistency
    - Stripping noisy irrelevant axioms via `ModuleExtraction` + QuickXplain
    - Non-entailed queries / satisfiable ontologies cleanly return empty justification lists
    - Verifies strict minimality (removing any single axiom breaks entailment/inconsistency). -/

namespace SabrinaTests.JustificationTests

open Sabrina.OWL2
open Sabrina.OWL2.Classification
open Sabrina.OWL2.Materialize
open Sabrina.OWL2.Justification

-- Diamond entailment: A ⊑ C has TWO distinct minimal justifications:
--   J1 = {A ⊑ B1, B1 ⊑ C}  and  J2 = {A ⊑ B2, B2 ⊑ C}, plus irrelevant noise axioms.
private def diamondOnt : Ontology := [
  .subClassOf (.named "ex:Noise1") (.named "ex:Noise2"),
  .subClassOf (.named "ex:A") (.named "ex:B1"),
  .subClassOf (.named "ex:B1") (.named "ex:C"),
  .subClassOf (.named "ex:Noise3") (.named "ex:Noise4"),
  .subClassOf (.named "ex:A") (.named "ex:B2"),
  .subClassOf (.named "ex:B2") (.named "ex:C"),
  .subClassOf (.named "ex:C") (.named "ex:D")
]

private def checkStrictMinimalEntails (J : Ontology) (qAx : Axiom) : Bool :=
  decidesAxiomEntails fastConsistencyCheck J qAx == some true &&
  J.all fun a => decidesAxiomEntails fastConsistencyCheck (J.filter (· != a)) qAx == some false

private def checkStrictMinimalUnsat (J : Ontology) : Bool :=
  fastConsistencyCheck J == some false &&
  J.all fun a => fastConsistencyCheck (J.filter (· != a)) == some true

-- 1. Single minimal justification for A ⊑ C has exact size 2 and is strictly minimal
#guard
  let q := Axiom.subClassOf (.named "ex:A") (.named "ex:C")
  match explainEntailmentRuntime diamondOnt q (some 1) with
  | some res =>
    res.holds && res.minimal.length == 1 &&
    match res.minimal with
    | [J] => J.length == 2 && checkStrictMinimalEntails J q
    | _ => false
  | none => false

-- 2. Reiter HST finds BOTH distinct minimal justifications for diamond A ⊑ C
#guard
  let q := Axiom.subClassOf (.named "ex:A") (.named "ex:C")
  match explainEntailmentRuntime diamondOnt q (some 5) with
  | some res =>
    res.holds && res.minimal.length == 2 &&
    res.minimal.all fun J => J.length == 2 && checkStrictMinimalEntails J q
  | none => false

-- 3. Non-entailed query D ⊑ A returns entailed = false and empty justifications
#guard
  let q := Axiom.subClassOf (.named "ex:D") (.named "ex:A")
  match explainEntailmentRuntime diamondOnt q (some 5) with
  | some res => !res.holds && res.minimal.isEmpty
  | none => false

-- 4. Multiple independent inconsistency causes: two separate clashes + noise
private def twoClashOnt : Ontology := [
  .subClassOf (.named "ex:NoiseA") (.named "ex:NoiseB"),
  .disjointClasses [.named "ex:Cat", .named "ex:Dog"],
  .classAssertion (.named "ex:Cat") (.named "ex:fido"),
  .classAssertion (.named "ex:Dog") (.named "ex:fido"),
  .functionalObjectProperty (.named "ex:hasMother"),
  .objectAssertion (.named "ex:hasMother") (.named "ex:alice") (.named "ex:m1"),
  .objectAssertion (.named "ex:hasMother") (.named "ex:alice") (.named "ex:m2"),
  .differentIndividuals [.named "ex:m1", .named "ex:m2"]
]

#guard
  match explainInconsistencyRuntime twoClashOnt (some 5) with
  | some res =>
    res.holds && res.minimal.length == 2 &&
    res.minimal.all checkStrictMinimalUnsat &&
    res.minimal.any (fun J => J.length == 3) &&
    res.minimal.any (fun J => J.length == 4)
  | none => false

-- 5. Satisfiable ontology returns inconsistent = false and empty justifications
#guard
  match explainInconsistencyRuntime diamondOnt (some 5) with
  | some res => !res.holds && res.minimal.isEmpty
  | none => false

-- 6. Parallel HST (4 workers vs 1 worker) finds all 4 distinct minimal justifications on a 4-way diamond
private def quadDiamondOnt : Ontology := [
  .subClassOf (.named "ex:Noise1") (.named "ex:Noise2"),
  .subClassOf (.named "ex:A") (.named "ex:M1"), .subClassOf (.named "ex:M1") (.named "ex:C"),
  .subClassOf (.named "ex:A") (.named "ex:M2"), .subClassOf (.named "ex:M2") (.named "ex:C"),
  .subClassOf (.named "ex:A") (.named "ex:M3"), .subClassOf (.named "ex:M3") (.named "ex:C"),
  .subClassOf (.named "ex:A") (.named "ex:M4"), .subClassOf (.named "ex:M4") (.named "ex:C")
]

#guard
  let q := Axiom.subClassOf (.named "ex:A") (.named "ex:C")
  match explainEntailmentRuntime quadDiamondOnt q (some 5) 1,
        explainEntailmentRuntime quadDiamondOnt q (some 5) 4 with
  | some r1, some r4 =>
    r1.holds && r4.holds &&
    r1.minimal.length == 4 &&
    r1.minimal == r4.minimal &&
    r4.minimal.all fun J => J.length == 2 && checkStrictMinimalEntails J q
  | _, _ => false

-- 7. Parallel HST inconsistency enumeration matches 1-worker output on 3 independent clashes
private def threeClashOnt : Ontology :=
  twoClashOnt ++ [
    .disjointClasses [.named "ex:Hot", .named "ex:Cold"],
    .classAssertion (.named "ex:Hot") (.named "ex:water"),
    .classAssertion (.named "ex:Cold") (.named "ex:water")
  ]

#guard
  match explainInconsistencyRuntime threeClashOnt (some 5) 1,
        explainInconsistencyRuntime threeClashOnt (some 5) 4 with
  | some r1, some r4 =>
    r1.holds && r4.holds &&
    r1.minimal.length == 3 &&
    r1.minimal == r4.minimal &&
    r4.minimal.all checkStrictMinimalUnsat
  | _, _ => false

-- 8. `complete`: a finished search lists everything; one stopped by its limit says so; `none` has
--    no limit
#guard
  let q := Axiom.subClassOf (.named "ex:A") (.named "ex:C")
  match explainEntailmentRuntime quadDiamondOnt q (some 5), explainEntailmentRuntime quadDiamondOnt q (some 2),
        explainEntailmentRuntime quadDiamondOnt q none with
  | some r5, some r2, some rAll =>
    r5.complete && !r2.complete && r2.minimal.length == 2 &&
    rAll.complete && rAll.minimal.length == 4
  | _, _, _ => false

-- 9. With rules, justifications are minimal in source axioms and rules: the instance of the rule at
--    `b` gives a second clash whose sources contain those of the first, so it is not listed
private def pq : SWRL.SWRLRule := {
  body := [.classAtom (.named "ex:P") (.var "x")]
  head := [.classAtom (.named "ex:Q") (.var "x")] }

private def nestedClashOnt : Ontology := [
  .classAssertion (.intersection (.named "ex:P") (.intersection (.complement (.named "ex:Q"))
    (.objectAll (.named "ex:r") (.complement (.named "ex:Q"))))) (.named "ex:a"),
  .objectAssertion (.named "ex:r") (.named "ex:a") (.named "ex:b"),
  .classAssertion (.named "ex:P") (.named "ex:b")]

#guard
  match explainRuleInconsistency nestedClashOnt [] [pq] none with
  | some r => r.holds && r.complete && r.minimal.length == 1 &&
      r.minimal.all fun J => J.length == 2 && J.contains (.rule pq)
  | none => false

-- 10. Entailment with rules: one justification through the rule, one through a subclass axiom
#guard
  let o : Ontology := [
    .classAssertion (.named "ex:P") (.named "ex:a"),
    .subClassOf (.named "ex:P") (.named "ex:Q"),
    .subClassOf (.named "ex:N") (.named "ex:M")]
  match explainRuleEntailment o [] [pq] (.classAssertion (.named "ex:Q") (.named "ex:a")) none,
        explainRuleEntailment o [] [pq] (.classAssertion (.named "ex:M") (.named "ex:a")) none with
  | some r, some r' => r.holds && r.complete && r.minimal.length == 2 &&
      r.minimal.all (·.length == 2) && !r'.holds && r'.complete && r'.minimal.isEmpty
  | _, _ => false

-- 11. Object property queries with rules go through the lowering
#guard
  let o : Ontology := [.subObjectProperty (.named "ex:r") (.named "ex:s"),
    .classAssertion (.named "ex:P") (.named "ex:a")]
  match explainRuleEntailment o [] [pq] (.subObjectProperty (.named "ex:r") (.named "ex:s")) none with
  | some r => r.holds && r.complete && r.minimal == [[.ax (.subObjectProperty (.named "ex:r") (.named "ex:s"))]]
  | none => false

-- 12. Datatype definitions: the sets list a definition exactly when they need it. The search also
--     decides the axioms without it, where the datatype is any set of values
private def intLit (n : Int) : Literal := ⟨toString n, Datatypes.xsd "integer"⟩
private def teenDef : Axiom := .datatypeDefinition "ex:Teen"
  (.restriction (Datatypes.xsd "integer") [⟨Datatypes.xsd "minInclusive", intLit 13⟩,
    ⟨Datatypes.xsd "maxInclusive", intLit 19⟩])
private def teenSub : Axiom :=
  .subClassOf (.dataSome "ex:age" (.datatype "ex:Teen")) (.named "ex:Minor")
private def minorA : Axiom := .classAssertion (.named "ex:Minor") (.named "ex:a")
private def ageA (n : Int) : Axiom := .dataAssertion "ex:age" (.named "ex:a") (intLit n)
private def someTeenA : Axiom :=
  .classAssertion (.dataSome "ex:age" (.datatype "ex:Teen")) (.named "ex:a")

#guard
  match explainEntailmentRuntime [teenDef, teenSub, ageA 15, someTeenA] minorA none,
        explainEntailmentRuntime [teenDef, teenSub, ageA 25] minorA none with
  | some r, some r' => r.holds && r.complete && r.minimal.length == 2 &&
      r.minimal.any (fun J => J.length == 3 && J.contains teenDef) &&
      r.minimal.any (fun J => J.length == 2 && !J.contains teenDef) && !r'.holds
  | _, _ => false

-- 13. A clash of a datatype with its complement needs no definition of it: with one value given
--     (cases on the literals), and on a functional property
#guard
  let o : Ontology := [teenDef, .dataPropertyRange "ex:p" (.datatype "ex:Teen"),
    .dataPropertyRange "ex:q" (.complement (.datatype "ex:Teen")),
    .dataAssertion "ex:p" (.named "ex:a") (intLit 15),
    .dataAssertion "ex:q" (.named "ex:a") (intLit 15)]
  match explainInconsistencyRuntime o none with
  | some r => r.holds && r.complete && r.minimal.length == 2 &&
      r.minimal.any (!·.contains teenDef)
  | none => false

#guard
  let o : Ontology := [teenDef, .functionalDataProperty "ex:age", someTeenA,
    .classAssertion (.dataSome "ex:age" (.complement (.datatype "ex:Teen"))) (.named "ex:a")]
  match explainInconsistencyRuntime o none with
  | some r => r.holds && r.complete && r.minimal.length == 1 && r.minimal.all (!·.contains teenDef)
  | none => false

-- 14. The same with rules: a definition used by an axiom, and one used by a rule atom
private def minorRule : SWRL.SWRLRule := {
  body := [.classAtom (.named "ex:Minor") (.var "x")]
  head := [.classAtom (.named "ex:Q") (.var "x")] }

#guard
  match explainRuleEntailment [teenDef, teenSub, ageA 15] [] [minorRule]
      (.classAssertion (.named "ex:Q") (.named "ex:a")) none with
  | some r => r.holds && r.complete && r.minimal.length == 1 && r.minimal.all (·.length == 4)
  | none => false

-- 15. Counting over undefined datatypes (both finite-cell interactions and pure cardinality clashes)
#guard
  let o : Ontology := [
    .classAssertion (.dataMin 2 "ex:p" (.datatype "ex:T")) (.named "ex:a"),
    .classAssertion (.dataMax 1 "ex:p" (.datatype "ex:T")) (.named "ex:a")]
  match explainInconsistencyRuntime o none with
  | some r => r.holds && r.complete && r.minimal.length == 1 && r.minimal.all (·.length == 2)
  | none => false

#guard
  let o : Ontology := [
    .classAssertion (.dataExact 2 "ex:p" (.datatype "ex:T")) (.named "ex:a"),
    .classAssertion (.dataExact 2 "ex:p" (.complement (.datatype "ex:T"))) (.named "ex:a"),
    .classAssertion (.dataMax 3 "ex:p" (.datatype literalDatatype)) (.named "ex:a")]
  match explainInconsistencyRuntime o none with
  | some r => r.holds && r.complete && r.minimal.length == 1 && r.minimal.all (·.length == 3)
  | none => false

#guard
  let o : Ontology := [
    .functionalDataProperty "ex:p",
    .classAssertion (.dataMin 2 "ex:p" (.datatype "ex:T")) (.named "ex:a")]
  match explainInconsistencyRuntime o none with
  | some r => r.holds && r.complete && r.minimal.length == 1 && r.minimal.all (·.length == 2)
  | none => false

#guard
  let boolT : DataRange := .intersection (.datatype "ex:T") (.datatype (Datatypes.xsd "boolean"))
  let boolNotT : DataRange := .intersection (.complement (.datatype "ex:T")) (.datatype (Datatypes.xsd "boolean"))
  let intNotT : DataRange := .intersection (.complement (.datatype "ex:T")) (.datatype (Datatypes.xsd "integer"))
  let oUnsat1 : Ontology := [.classAssertion (.dataMin 3 "ex:p" boolT) (.named "ex:a")]
  let oUnsat2 : Ontology := [
    .classAssertion (.dataMin 2 "ex:p" boolT) (.named "ex:a"),
    .classAssertion (.dataSome "ex:p" boolNotT) (.named "ex:a")]
  let oSat : Ontology := [
    .classAssertion (.dataMin 2 "ex:p" boolT) (.named "ex:a"),
    .classAssertion (.dataSome "ex:p" intNotT) (.named "ex:a")]
  match explainInconsistencyRuntime oUnsat1 none,
        explainInconsistencyRuntime oUnsat2 none,
        explainInconsistencyRuntime oSat none with
  | some r1, some r2, some r3 =>
    r1.holds && r1.complete && r1.minimal == [oUnsat1] &&
    r2.holds && r2.complete && r2.minimal.length == 1 && r2.minimal.all (·.length == 2) &&
    !r3.holds && r3.complete && r3.minimal.isEmpty
  | _, _, _ => false

-- 16. More than 6 undefined datatypes: chain of 8 undefined datatypes `T1 ⊑ T2 ⊑ ... ⊑ T8`
--     with `DataMin 2 :p T1` and `DataMax 1 :p T8` requires all 9 axioms; dropping any one is SAT
#guard
  let chain : Ontology := (List.range 7).map fun k =>
    .classAssertion (.dataAll "ex:p" (.union (.complement (.datatype s!"ex:T{k + 1}"))
      (.datatype s!"ex:T{k + 2}"))) (.named "ex:a")
  let lo : Axiom := .classAssertion (.dataMin 2 "ex:p" (.datatype "ex:T1")) (.named "ex:a")
  let hi : Axiom := .classAssertion (.dataMax 1 "ex:p" (.datatype "ex:T8")) (.named "ex:a")
  let oUnsat : Ontology := lo :: hi :: chain
  let oSat : Ontology := lo :: chain
  match explainInconsistencyRuntime oUnsat none, explainInconsistencyRuntime oSat none with
  | some rU, some rS =>
    rU.holds && rU.complete && rU.minimal.length == 1 && rU.minimal.all (·.length == 9) &&
    !rS.holds && rS.complete && rS.minimal.isEmpty
  | _, _ => false

end SabrinaTests.JustificationTests
