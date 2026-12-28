import Sabrina.Procedures.Classification.CoupledClassifier
import Proofs.Procedures.Classification.CoupledClassifier

/-! # Saturation-coupled certified classifier tests

    Every ontology below contains an open union, so the touched classes are critical in the
    global saturation and must be settled by certified local models (`checkLocalModel`) or
    refutations (`checkIntRefute`). `classifyCoupled` returns `none` unless every class is certified. -/

namespace SabrinaTests.CoupledTableauTests

open Sabrina.OWL2
open Sabrina.OWL2.Classification
open Sabrina.OWL2.Classifiers

private def n (s : String) : ClassExpr := .named ("urn:coupled:" ++ s)
private def iri (s : String) : IRI := "urn:coupled:" ++ s
private def r : ObjectProperty := .named "urn:coupled:r"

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

#guard match classifyCoupled satOnt satNames 4 with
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

#guard match classifyCoupled unsatOnt unsatNames 4 with
  | some h => unsat h "U" && !unsat h "S" && subs h "S" "X" && !unsat h "B"
  | none => false

-- 3. Nominal override: `C ≡ {a}` with `D ⊑ C`, next to an open union.
private def nomOnt : Ontology := [
  .equivalentClasses [n "C", .oneOf [.named "urn:coupled:a"]],
  .subClassOf (n "D") (n "C"),
  .subClassOf (n "A") (.union (n "B") (n "E")),
  .subClassOf (n "B") (n "C"),
  .subClassOf (n "E") (n "C")]
private def nomNames : List IRI := ["A", "B", "C", "D", "E"].map iri

#guard match classifyCoupled nomOnt nomNames 4 with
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

#guard match classifyCoupled cardOnt cardNames 4 with
  | some h => unsat h "Bad" && !unsat h "U" && subs h "U" "T" && !subs h "V" "T" && subs h "Z" "N"
  | none => false

-- 4b. Unabsorbed unsupported TBox antecedents (`(≤1 r.B ⊓ N) ⊑ G`, `≤1 r.B ⊑ G`, `(∀r.B ⊓ N) ⊑ G`):
--     `statusWithPaths` must mark unrefuted nodes critical so `certLocalCertCtx` succeeds and the coupled search
--     certifies both positive entailments (including via `∀r.¬B ⊑ ≤1 r.B`) and countermodels.
private def unsupMaxOnt : Ontology := [
  .subClassOf (.intersection (.objectMax 1 r (n "B")) (n "N")) (n "G"),
  .subClassOf (n "P") (.union (n "N") (n "Q")),
  .subClassOf (n "P") (.objectMax 1 r (n "B")),
  .subClassOf (n "Q") (n "N"),
  .subClassOf (n "W") (n "N"),
  .subClassOf (n "W") (.objectAll r (.complement (n "B")))]
private def unsupMaxNames : List IRI := ["B", "N", "G", "P", "Q", "W"].map iri

#guard match classifyCoupled unsupMaxOnt unsupMaxNames 4 with
  | some h =>
    h.consistent && !unsat h "N" && !unsat h "P" && !unsat h "W" &&
    subs h "P" "G" && subs h "W" "G" && !subs h "N" "G" && !subs h "G" "N"
  | none => false

private def unsupPureOnt : Ontology := [
  .subClassOf (.objectMax 1 r (n "B")) (n "G"),
  .subClassOf (n "P") (.objectMax 1 r (n "B"))]
private def unsupPureNames : List IRI := ["B", "G", "P"].map iri

#guard match classifyCoupled unsupPureOnt unsupPureNames 4 with
  | some h => h.consistent && subs h "P" "G" && !subs h "B" "G" && !unsat h "B"
  | none => false

private def unsupAllOnt : Ontology := [
  .subClassOf (.intersection (.objectAll r (n "B")) (n "N")) (n "G"),
  .subClassOf (n "P") (n "N"),
  .subClassOf (n "P") (.objectAll r (n "B"))]
private def unsupAllNames : List IRI := ["B", "N", "G", "P"].map iri

#guard match classifyCoupled unsupAllOnt unsupAllNames 4 with
  | some h => h.consistent && subs h "P" "G" && !subs h "N" "G" && !unsat h "N"
  | none => false

-- 5. Nominal `min ≥ 2` over `ObjectOneOf` (Wine `Meritage` pattern: SAT with ≥2 distinct nominals, UNSAT with 1).
private def ind (s : String) : Individual := .named ("urn:coupled:ind:" ++ s)
private def sProp : ObjectProperty := .named "urn:coupled:s"

private def nomMinOnt : Ontology := [
  .differentIndividuals [ind "g1", ind "g2", ind "g3"],
  .subClassOf (n "M") (.objectMin 2 r (.named thing)),
  .subClassOf (n "M") (.objectAll r (.oneOf [ind "g1", ind "g2", ind "g3"])),
  .subClassOf (n "BadM") (.objectMin 2 r (.named thing)),
  .subClassOf (n "BadM") (.objectAll r (.oneOf [ind "g1"]))]
private def nomMinNames : List IRI := ["M", "BadM"].map iri

#guard match classifyCoupled nomMinOnt nomMinNames 4 with
  | some h => h.consistent && !unsat h "M" && unsat h "BadM"
  | none => false

-- 6. Tightened `nomEdgeNoChar`: irreflexive & asymmetric edges between distinct individuals certify
--    cleanly, while a reverse asymmetric pair is detected as inconsistent.
private def nomCharSatOnt : Ontology := [
  .irreflexiveObjectProperty r,
  .asymmetricObjectProperty sProp,
  .differentIndividuals [ind "a", ind "b"],
  .objectAssertion r (ind "a") (ind "b"),
  .objectAssertion sProp (ind "a") (ind "b"),
  .classAssertion (n "A") (ind "a"),
  .subClassOf (n "A") (n "B")]
private def nomCharSatNames : List IRI := ["A", "B"].map iri

#guard match classifyCoupled nomCharSatOnt nomCharSatNames 4 with
  | some h => h.consistent && !unsat h "A" && subs h "A" "B"
  | none => false

private def nomCharSelfUnsatOnt : Ontology := [
  .asymmetricObjectProperty sProp,
  .objectAssertion sProp (ind "a") (ind "a"),
  .classAssertion (n "A") (ind "a")]
private def nomCharSelfUnsatNames : List IRI := ["A"].map iri

-- Self-edge and reverse-edge asymmetric clashes on individuals must never be certified consistent.
#guard match classifyCoupled nomCharSelfUnsatOnt nomCharSelfUnsatNames 4 with
  | some h => !h.consistent
  | none => true

private def nomCharUnsatOnt : Ontology := [
  .asymmetricObjectProperty sProp,
  .objectAssertion sProp (ind "a") (ind "b"),
  .objectAssertion sProp (ind "b") (ind "a"),
  .classAssertion (n "A") (ind "a")]
private def nomCharUnsatNames : List IRI := ["A"].map iri

-- Reverse asymmetric pair must never be certified consistent by `classifyCoupled`.
#guard match classifyCoupled nomCharUnsatOnt nomCharUnsatNames 4 with
  | some h => !h.consistent
  | none => true

-- 7. Critical-individual ABox: consistent open-union individual (`coupledResolveCritABox`) and
--    inconsistent open-union individual (`coupledTryABoxRefute`).
private def critAboxSatOnt : Ontology := [
  .classAssertion (.union (n "B") (n "C")) (ind "a"),
  .subClassOf (n "B") (n "D"),
  .subClassOf (n "C") (n "D"),
  .subClassOf (n "A") (n "B")]
private def critAboxSatNames : List IRI := ["A", "B", "C", "D"].map iri

#guard match classifyCoupled critAboxSatOnt critAboxSatNames 4 with
  | some h => h.consistent && !unsat h "A" && subs h "A" "D" && !subs h "D" "A"
  | none => false

private def critAboxUnsatOnt : Ontology := [
  .classAssertion (.union (n "B") (n "C")) (ind "a"),
  .subClassOf (n "B") (n "X"),
  .subClassOf (n "C") (n "X"),
  .classAssertion (.complement (n "X")) (ind "a"),
  .subClassOf (n "A") (n "B")]
private def critAboxUnsatNames : List IRI := ["A", "B", "C", "X"].map iri

#guard match classifyCoupled critAboxUnsatOnt critAboxUnsatNames 4 with
  | some h => !h.consistent
  | none => false

-- 8. `SameIndividual` + `ObjectHasValue` + incoming nominal predecessor cloning (SWEET pattern).
private def sweetPatternOnt : Ontology := [
  .sameIndividuals [ind "i1", ind "i2"],
  .classAssertion (n "Ion") (ind "x"),
  .subClassOf (n "Ion") (.objectValue r (ind "i1")),
  .subClassOf (n "C") (.objectValue sProp (ind "i2")),
  .subClassOf (n "C") (.objectAll sProp (n "Extra")),
  .classAssertion (n "State") (ind "i1")]
private def sweetPatternNames : List IRI := ["Ion", "C", "Extra", "State"].map iri

#guard match classifyCoupled sweetPatternOnt sweetPatternNames 4 with
  | some h => h.consistent && !unsat h "C" && !unsat h "Ion" && !subs h "C" "Ion"
  | none => false

-- 9. Worker-count invariance across all fixtures.
#guard [(satOnt, satNames), (unsatOnt, unsatNames), (nomOnt, nomNames), (cardOnt, cardNames),
    (unsupMaxOnt, unsupMaxNames), (unsupPureOnt, unsupPureNames), (unsupAllOnt, unsupAllNames),
    (nomMinOnt, nomMinNames), (nomCharSatOnt, nomCharSatNames), (nomCharUnsatOnt, nomCharUnsatNames),
    (critAboxSatOnt, critAboxSatNames), (critAboxUnsatOnt, critAboxUnsatNames),
    (sweetPatternOnt, sweetPatternNames)].all
  fun (o, ns) =>
    match classifyCoupled o ns 1, classifyCoupled o ns 4 with
    | some h₁, some h₂ => sameHierarchy h₁ h₂
    | none, none => true
    | _, _ => false

-- The hypertableau alone: a parent counts towards an at-least bound of its child. `P` is one of the two `Correlate`s
-- that its description needs, and the one `Cause` that it may have.
open Sabrina.OWL2.SROIQD Sabrina.OWL2.Interned Sabrina.OWL2.SatGraph Sabrina.OWL2.SatGraph.Coupled in
open Sabrina.OWL2.Hypertableau in
private def hypSat (o : Ontology) (a : IRI) : Option Bool := do
  let (_, p) ← Normalize.normalizeWithDefs o
  let core := CoreTBox.build p (coupledCoreSeeds p [a] (aboxSeeds p))
  let (_, res, _, _) := runWithABoxLogged core [a] (aboxSeeds p) none
  let ix := core.index
  let ctx := buildLocalCertCtx core ix res.state res.critical
  let j ← core.table.lookup (.lit a true)
  match (HypFallback.init core ix).trySatOrRefuteDetailed core ix res.state res.critical ctx res.state #[j] 100000 with
  | .sat _ => some true
  | .unsat _ => some false
  | _ => none

private def described (causes : Nat) : Ontology :=
  let defines : ObjectProperty := .named (iri "defines")
  let definedIn : ObjectProperty := .named (iri "definedIn")
  [.inverseObjectProperties defines definedIn,
   .subClassOf (n "P") (.intersection (n "Cause") (n "Correlate")),
   .subClassOf (n "P") (.objectSome definedIn (n "Description")),
   .subClassOf (n "Description") (.objectMin 2 defines (n "Correlate")),
   .subClassOf (n "Correlate") (.union (n "Cause") (n "Other")),
   .subClassOf (n "Description") (.objectMax causes defines (n "Cause"))]

#guard hypSat (described 1) (iri "P") == some true
#guard hypSat (described 0) (iri "P") == some false

-- Data properties in groups: only those that an axiom connects are solved together.
private def xsdString : IRI := "http://www.w3.org/2001/XMLSchema#string"

private def dataProblem : SROIQD.Problem :=
  { root := .top, funcData := ["code"], subData := [("isbn", "code"), ("size", "extent")]
    dataRanges := [("size", .datatype xsdString)] }

/-- Every group asked twice (the second answer is the kept one), without and with asserted values. -/
private def groupHolds (concepts : List SROIQD.Concept) (asserted : List Nat := []) : Bool :=
  let g := SatGraph.DataGroups.build dataProblem concepts.toArray (.ofList asserted)
  let labels := (List.range concepts.length).filterMap fun j => (g.ofConcept.getD j none).map (·, j)
  let ask := (labels.map (·.1)).eraseDups.map fun i => g.holds i ((labels.filter (·.1 == i)).map (·.2)).reverse
  let again := (labels.map (·.1)).eraseDups.map fun i => g.holds i ((labels.filter (·.1 == i)).map (·.2))
  ask == again && ask.all id

private def value (dp : IRI) (s : String) : SROIQD.Concept := .dataValue dp ⟨s, xsdString⟩ true

#guard groupHolds [value "code" "a", value "size" "b", value "other" "c", value "other" "d"]
#guard !groupHolds [value "code" "a", value "isbn" "b", value "size" "b"]
#guard !groupHolds [value "code" "a", .dataSome "size" (.complement (.datatype xsdString))]
#guard !groupHolds [value "code" "a", value "isbn" "b", value "size" "b"] [0]

-- Every set of labels gets the answer that the solver gives, in whatever order the sets are asked.
#guard
  let concepts := [value "code" "a", value "isbn" "a", value "isbn" "b", value "size" "b", .dataMax 0 "extent" (.datatype xsdString),
    .dataSome "extent" (.datatype xsdString)]
  let kept := SatGraph.DataGroups.build dataProblem concepts.toArray {}
  let direct := SatGraph.DataGroups.build dataProblem concepts.toArray (.ofList (List.range concepts.length))
  (List.range 64).all fun set => [0, 1].all fun i =>
    let js := (List.range 6).filter fun j => set.testBit j && kept.ofConcept.getD j none == some i
    js.isEmpty || kept.holds i js == direct.holds i js

-- Datatypes outside OWL 2 may be anything, but each is equal to itself: `Floating` and `Pattern` are the same class.
-- No single reading of the two datatypes shows all that does not hold.
private def xsdDuration : IRI := "http://www.w3.org/2001/XMLSchema#duration"
private def xsdDate : IRI := "http://www.w3.org/2001/XMLSchema#date"

private def intervals : Ontology := [
  .equivalentClasses [.named "ex:Floating", .dataAll "ex:length" (.datatype xsdDuration)],
  .equivalentClasses [.named "ex:Pattern", .dataAll "ex:length" (.datatype xsdDuration)],
  .equivalentClasses [.named "ex:Dated", .dataAll "ex:length" (.datatype xsdDate)],
  .subClassOf (.named "ex:Lease") (.dataAll "ex:length" (.datatype xsdDuration)),
  .subClassOf (.named "ex:Text") (.dataSome "ex:length" (.datatype xsdString))]

#guard match classifyCoupled intervals ["ex:Floating", "ex:Pattern", "ex:Dated", "ex:Lease", "ex:Text"] 4 with
  | some h => h.consistent && h.unsatisfiable.isEmpty &&
      (h.subsumptions.filter fun ab => ab.1 != ab.2).length == 4 &&
      [("ex:Floating", "ex:Pattern"), ("ex:Pattern", "ex:Floating"), ("ex:Lease", "ex:Floating"),
        ("ex:Lease", "ex:Pattern")].all h.subsumptions.contains
  | none => false

end SabrinaTests.CoupledTableauTests
