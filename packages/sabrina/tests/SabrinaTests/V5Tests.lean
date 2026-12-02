import Sabrina.OWL2.Classification.V5Classifier

/-! # V5 certified tableau classifier tests

    Every ontology below contains an open union, so the touched classes are critical in the
    global saturation and must be settled by V5 local models (`checkLocalModel`) or
    refutations (`checkIntRefute`). `classifyV5` returns `none` unless every class is certified. -/

namespace SabrinaTests.V5Tests

open Sabrina.OWL2
open Sabrina.OWL2.Classification
open Sabrina.OWL2.FastClassification

private def n (s : String) : ClassExpr := .named ("urn:v5:" ++ s)
private def iri (s : String) : IRI := "urn:v5:" ++ s
private def r : ObjectProperty := .named "urn:v5:r"

private def subs (h : ClassHierarchy) (a b : String) : Bool :=
  h.subsumptions.contains (iri a, iri b)

private def unsat (h : ClassHierarchy) (a : String) : Bool :=
  h.unsatisfiable.contains (iri a)

private def sameHierarchy (h₁ h₂ : ClassHierarchy) : Bool :=
  h₁.consistent == h₂.consistent &&
  h₁.unsatisfiable.all h₂.unsatisfiable.contains && h₂.unsatisfiable.all h₁.unsatisfiable.contains &&
  h₁.subsumptions.all h₂.subsumptions.contains && h₂.subsumptions.all h₁.subsumptions.contains

-- 1. Satisfiable critical class: every disjunct entails `D`.
private def satOnt : Ontology := [
  .subClassOf (n "A") (.union (n "B") (n "C")),
  .subClassOf (n "B") (n "D"),
  .subClassOf (n "C") (n "D")]
private def satNames : List IRI := ["A", "B", "C", "D"].map iri

#guard match classifyV5 satOnt satNames 4 with
  | some h => h.consistent && !unsat h "A" && subs h "A" "D" && !subs h "A" "B" && !subs h "D" "A"
  | none => false

-- 2. Unsatisfiable critical class: both disjuncts contradict `¬X`.
private def unsatOnt : Ontology := [
  .subClassOf (n "U") (.union (n "B") (n "C")),
  .subClassOf (n "B") (n "X"),
  .subClassOf (n "C") (n "X"),
  .subClassOf (n "U") (.complement (n "X")),
  .subClassOf (n "S") (.union (n "B") (n "C"))]
private def unsatNames : List IRI := ["U", "B", "C", "X", "S"].map iri

#guard match classifyV5 unsatOnt unsatNames 4 with
  | some h => unsat h "U" && !unsat h "S" && subs h "S" "X" && !unsat h "B"
  | none => false

-- 3. Nominal override: `C ≡ {a}` with `D ⊑ C`, next to an open union.
private def nomOnt : Ontology := [
  .equivalentClasses [n "C", .oneOf [.named "urn:v5:a"]],
  .subClassOf (n "D") (n "C"),
  .subClassOf (n "A") (.union (n "B") (n "E")),
  .subClassOf (n "B") (n "C"),
  .subClassOf (n "E") (n "C")]
private def nomNames : List IRI := ["A", "B", "C", "D", "E"].map iri

#guard match classifyV5 nomOnt nomNames 4 with
  | some h => h.consistent && subs h "D" "C" && subs h "A" "C" && !subs h "C" "D" && !unsat h "D"
  | none => false

-- 4. Cardinality / unsupported TBox antecedent: `T ≡ N ⊓ =2 r.B` (its `≤2` conjunct is an
--    unsupported antecedent), `≥3 r.B ⊓ ≤2 r.B` is contradictory, and `Z` has an open union.
private def cardOnt : Ontology := [
  .equivalentClasses [n "T", .intersection (n "N") (.objectExact 2 r (n "B"))],
  .subClassOf (n "U") (.intersection (n "N") (.intersection (.objectMin 2 r (n "B")) (.objectMax 2 r (n "B")))),
  .subClassOf (n "V") (.intersection (n "N") (.objectMin 3 r (n "B"))),
  .subClassOf (n "Bad") (.objectMin 3 r (n "B")),
  .subClassOf (n "Bad") (.objectMax 2 r (n "B")),
  .subClassOf (n "Z") (.union (n "T") (n "Q")),
  .subClassOf (n "Q") (n "N")]
private def cardNames : List IRI := ["T", "U", "V", "Bad", "Z", "Q", "N", "B"].map iri

#guard match classifyV5 cardOnt cardNames 4 with
  | some h => unsat h "Bad" && !unsat h "U" && subs h "U" "T" && !subs h "V" "T" && subs h "Z" "N"
  | none => false

-- 4b. Unabsorbed unsupported TBox antecedents (`(≤1 r.B ⊓ N) ⊑ G`, `≤1 r.B ⊑ G`, `(∀r.B ⊓ N) ⊑ G`):
--     `statusWithPaths` must mark unrefuted nodes critical so `certLocalCertCtx` succeeds and V5
--     certifies both positive entailments (including via `∀r.¬B ⊑ ≤1 r.B`) and countermodels.
private def unsupMaxOnt : Ontology := [
  .subClassOf (.intersection (.objectMax 1 r (n "B")) (n "N")) (n "G"),
  .subClassOf (n "P") (.union (n "N") (n "Q")),
  .subClassOf (n "P") (.objectMax 1 r (n "B")),
  .subClassOf (n "Q") (n "N"),
  .subClassOf (n "W") (n "N"),
  .subClassOf (n "W") (.objectAll r (.complement (n "B")))]
private def unsupMaxNames : List IRI := ["B", "N", "G", "P", "Q", "W"].map iri

#guard match classifyV5 unsupMaxOnt unsupMaxNames 4 with
  | some h =>
    h.consistent && !unsat h "N" && !unsat h "P" && !unsat h "W" &&
    subs h "P" "G" && subs h "W" "G" && !subs h "N" "G" && !subs h "G" "N"
  | none => false

private def unsupPureOnt : Ontology := [
  .subClassOf (.objectMax 1 r (n "B")) (n "G"),
  .subClassOf (n "P") (.objectMax 1 r (n "B"))]
private def unsupPureNames : List IRI := ["B", "G", "P"].map iri

#guard match classifyV5 unsupPureOnt unsupPureNames 4 with
  | some h => h.consistent && subs h "P" "G" && !subs h "B" "G" && !unsat h "B"
  | none => false

private def unsupAllOnt : Ontology := [
  .subClassOf (.intersection (.objectAll r (n "B")) (n "N")) (n "G"),
  .subClassOf (n "P") (n "N"),
  .subClassOf (n "P") (.objectAll r (n "B"))]
private def unsupAllNames : List IRI := ["B", "N", "G", "P"].map iri

#guard match classifyV5 unsupAllOnt unsupAllNames 4 with
  | some h => h.consistent && subs h "P" "G" && !subs h "N" "G" && !unsat h "N"
  | none => false

-- 5. Worker-count invariance across all fixtures.
#guard [(satOnt, satNames), (unsatOnt, unsatNames), (nomOnt, nomNames), (cardOnt, cardNames),
    (unsupMaxOnt, unsupMaxNames), (unsupPureOnt, unsupPureNames), (unsupAllOnt, unsupAllNames)].all
  fun (o, ns) =>
    match classifyV5 o ns 1, classifyV5 o ns 4 with
    | some h₁, some h₂ => sameHierarchy h₁ h₂
    | none, none => true
    | _, _ => false

end SabrinaTests.V5Tests
