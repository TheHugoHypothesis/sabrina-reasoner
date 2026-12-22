import Sabrina.Services.Explain.Justification
import Sabrina.Services.Explain.RuleExplain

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

end SabrinaTests.JustificationTests
