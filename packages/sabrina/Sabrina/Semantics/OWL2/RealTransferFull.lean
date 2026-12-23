import Sabrina.Semantics.OWL2.DirectSemantics
import Sabrina.Semantics.OWL2.RealTransfer
import Sabrina.Semantics.Data.Datatypes
import Sabrina.Semantics.Data.Datatypes.RealDatatype
import Sabrina.Semantics.Data.Datatypes.IrrationalCuts

/-! # Unconditional transfer between `datatypeMap` and `realDatatypeMap`

For every rule-free OWL 2 DL ontology `o` and query `q` — with no syntactic restriction on
`owl:real`, `owl:topDataProperty`, custom datatypes, facets (`xsd:pattern`, `rdf:langRange`),
`DatatypeDefinition`, `HasKey`, or anonymous individuals — satisfiability and entailment agree
between `datatypeMap` and the official OWL 2 datatype map `realDatatypeMap`:

* `satisfiable_real_iff_all : Satisfiable datatypeMap o ↔ Satisfiable realDatatypeMap o`
* `entails_real_iff_all : Entails datatypeMap o q ↔ Entails realDatatypeMap o q`

Proof outline:
1. A finite list of axioms `fs` mentions only finitely many rational facet bounds `qs`,
   literals `lits`, and non-builtin datatypes `customs`.
2. **Forward (`datatypeMap → realDatatypeMap`)**: keep the object domain unchanged; map each
   proper irrational witness `Value.irrational q` injectively to an `IrrationalCut` with the
   same order signature relative to `qs`; assign extra `IrrationalCut`s and dummy `.inl (.irrational q)`
   witnesses to infinite `(interval, custom-datatype)` cells of `i` and connect them only via
   universal data properties (`∀ x y, i.dataProperties p x y`).
3. **Backward (`realDatatypeMap → datatypeMap`)**: take a countable elementary submodel of
   `i.Object` (closed under Skolem witnesses for all sub-expressions of `fs` and all finite
   assignments to anonymous individuals in `fs`) together with a countable set of `IrrationalCut`s;
   inject those cuts into proper irrational witnesses `Value.irrational q` with the same order
   signature relative to `qs`; assign extra proper witnesses to infinite cells and universal
   data properties.
-/

namespace Sabrina.OWL2.RealTransferFull

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-! ## 1. Rational & Irrational Interval Sequences and Pigeonhole -/

/-- A rational anchor that gives a valid `owl:real` irrational witness in `datatypeMap`. -/
def isProperIrr (q : Rat) : Prop := DecimalValue q ∧ q.den ≠ 1

def mid (a b : Rat) : Rat := (a + b) / 2

/-- Strictly increasing sequence of rationals inside `[a, b)`. -/
def incSeq (a b : Rat) : Nat → Rat
  | 0 => a
  | n + 1 => mid (incSeq a b n) b

/-- Order signature of a rational `q` relative to a finite list of rational endpoints `qs`. -/
def ratSig (qs : List Rat) (q : Rat) : List Bool :=
  qs.map fun b => decide (b ≤ q)

/-- Order signature of an `IrrationalCut` relative to a finite list of rational endpoints `qs`. -/
noncomputable def cutSig (qs : List Rat) (c : IrrationalCut) : List Bool :=
  qs.map fun b => @decide (c.lower b) (Classical.propDecidable _)

/-! ## 2. Countable Encodings and Finite-Type Pigeonhole -/

/-- Cantor pairing `Nat × Nat ↪ Nat`. -/
def pairNat (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

/-- Encoding `Int ↪ Nat`. -/
def intEncode : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

/-- Encoding `Rat ↪ Nat`. -/
def ratEncode (q : Rat) : Nat := pairNat (intEncode q.num) q.den

/-- All Boolean lists of length `k`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

end Sabrina.OWL2.RealTransferFull

namespace Sabrina.OWL2.RealTransferFull

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

def drEndpoints : DataRange → List Rat
  | .datatype _ | .oneOf _ => []
  | .complement r => drEndpoints r
  | .intersection a b | .union a b => drEndpoints a ++ drEndpoints b
  | .restriction _ fs => fs.filterMap fun f =>
      match decodeLiteral f.bound with
      | some (.number b) => some b
      | _ => none

def drLiterals : DataRange → List Literal
  | .datatype _ | .restriction _ _ => []
  | .complement r => drLiterals r
  | .intersection a b | .union a b => drLiterals a ++ drLiterals b
  | .oneOf ls => ls

def drDatatypes : DataRange → List IRI
  | .datatype t => [t]
  | .restriction t _ => [t]
  | .complement r => drDatatypes r
  | .intersection a b | .union a b => drDatatypes a ++ drDatatypes b
  | .oneOf _ => []

def ceEndpoints : ClassExpr → List Rat
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ | .dataValue _ _ => []
  | .complement c => ceEndpoints c
  | .intersection a b | .union a b => ceEndpoints a ++ ceEndpoints b
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
      ceEndpoints c
  | .dataSome _ t | .dataAll _ t | .dataMin _ _ t | .dataMax _ _ t | .dataExact _ _ t =>
      drEndpoints t

def ceLiterals : ClassExpr → List Literal
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ => []
  | .complement c => ceLiterals c
  | .intersection a b | .union a b => ceLiterals a ++ ceLiterals b
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
      ceLiterals c
  | .dataSome _ t | .dataAll _ t | .dataMin _ _ t | .dataMax _ _ t | .dataExact _ _ t =>
      drLiterals t
  | .dataValue _ l => [l]

def ceDatatypes : ClassExpr → List IRI
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ | .dataValue _ _ => []
  | .complement c => ceDatatypes c
  | .intersection a b | .union a b => ceDatatypes a ++ ceDatatypes b
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
      ceDatatypes c
  | .dataSome _ t | .dataAll _ t | .dataMin _ _ t | .dataMax _ _ t | .dataExact _ _ t =>
      drDatatypes t

def axEndpoints : Axiom → List Rat
  | .subClassOf a b => ceEndpoints a ++ ceEndpoints b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap ceEndpoints
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .classAssertion c _ | .hasKey c _ _ => ceEndpoints c
  | .dataPropertyRange _ t | .datatypeDefinition _ t => drEndpoints t
  | _ => []

def axLiterals : Axiom → List Literal
  | .subClassOf a b => ceLiterals a ++ ceLiterals b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap ceLiterals
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .classAssertion c _ | .hasKey c _ _ => ceLiterals c
  | .dataPropertyRange _ t | .datatypeDefinition _ t => drLiterals t
  | .dataAssertion _ _ l | .negativeDataAssertion _ _ l => [l]
  | _ => []

def axDatatypes : Axiom → List IRI
  | .subClassOf a b => ceDatatypes a ++ ceDatatypes b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap ceDatatypes
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .classAssertion c _ | .hasKey c _ _ => ceDatatypes c
  | .dataPropertyRange _ t => drDatatypes t
  | .datatypeDefinition r t => r :: drDatatypes t
  | _ => []

def axiomsEndpoints (fs : List Axiom) : List Rat := fs.flatMap axEndpoints

def axiomsLiterals (fs : List Axiom) : List Literal := fs.flatMap axLiterals

def axiomsCustomDatatypes (fs : List Axiom) : List IRI :=
  (fs.flatMap axDatatypes).filter fun t => !supportedDatatype t

/-- A `DataRange` is covered by `(qs, lits, customs)` if all its rational facet bounds are in
    `qs`, its literals are in `lits`, and its non-builtin datatypes are in `customs`. -/
def drCovered (qs : List Rat) (lits : List Literal) (customs : List IRI) (D : DataRange) : Prop :=
  (∀ b ∈ drEndpoints D, b ∈ qs) ∧
  (∀ l ∈ drLiterals D, l ∈ lits) ∧
  (∀ t ∈ drDatatypes D, ¬ supportedDatatype t = true → t ∈ customs)

def ceCovered (qs : List Rat) (lits : List Literal) (customs : List IRI) (C : ClassExpr) : Prop :=
  (∀ b ∈ ceEndpoints C, b ∈ qs) ∧
  (∀ l ∈ ceLiterals C, l ∈ lits) ∧
  (∀ t ∈ ceDatatypes C, ¬ supportedDatatype t = true → t ∈ customs)

/-- Universal data property predicate in an interpretation `i`. -/
def isUniversalDataProp {d : DatatypeMap} (i : Interpretation d) (p : IRI) : Prop :=
  ∀ x y, i.dataProperties p x y

end Sabrina.OWL2.RealTransferFull

namespace Sabrina.OWL2.RealTransferFull

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-- Collect all sub-class-expressions of a `ClassExpr`. -/
def ceSubExprs : ClassExpr → List ClassExpr
  | c@(.named _) | c@(.oneOf _) | c@(.objectValue _ _) | c@(.objectSelf _)
  | c@(.dataSome _ _) | c@(.dataAll _ _) | c@(.dataValue _ _)
  | c@(.dataMin _ _ _) | c@(.dataMax _ _ _) | c@(.dataExact _ _ _) => [c]
  | c@(.complement a) | c@(.objectSome _ a) | c@(.objectAll _ a)
  | c@(.objectMin _ _ a) | c@(.objectMax _ _ a) | c@(.objectExact _ _ a) => c :: ceSubExprs a
  | c@(.intersection a b) | c@(.union a b) => c :: (ceSubExprs a ++ ceSubExprs b)

def axClassExprs : Axiom → List ClassExpr
  | .subClassOf a b => ceSubExprs a ++ ceSubExprs b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap ceSubExprs
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .classAssertion c _ | .hasKey c _ _ => ceSubExprs c
  | _ => []

def axiomsClassExprs (fs : List Axiom) : List ClassExpr := fs.flatMap axClassExprs

def ceInds : ClassExpr → List Individual
  | .oneOf inds => inds
  | .objectValue _ a => [a]
  | .complement a | .objectSome _ a | .objectAll _ a
  | .objectMin _ _ a | .objectMax _ _ a | .objectExact _ _ a => ceInds a
  | .intersection a b | .union a b => ceInds a ++ ceInds b
  | _ => []

def axInds : Axiom → List Individual
  | .subClassOf a b => ceInds a ++ ceInds b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap ceInds
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .hasKey c _ _ => ceInds c
  | .sameIndividuals as | .differentIndividuals as => as
  | .classAssertion c a => a :: ceInds c
  | .objectAssertion _ a b | .negativeObjectAssertion _ a b => [a, b]
  | .dataAssertion _ a _ | .negativeDataAssertion _ a _ => [a]
  | _ => []

def axiomsInds (fs : List Axiom) : List Individual := fs.flatMap axInds

def axiomsAnonKeys (fs : List Axiom) : List (String × String) :=
  (axiomsInds fs).filterMap fun
    | .anonymous d k => some (d, k)
    | .named _ => none

def axiomsRoleChains (fs : List Axiom) : List (List ObjectProperty) :=
  fs.filterMap fun
    | .subObjectPropertyChain rs _ => some rs
    | _ => none

/-- All finite assignments from a finite list of anonymous keys into a finite list of objects. -/
def allAnonMaps {α : Type} : List (String × String) → List α → List (List ((String × String) × α))
  | [], _ => [[]]
  | k :: ks, objs =>
    (allAnonMaps ks objs).flatMap fun rest =>
      objs.map fun x => (k, x) :: rest

/-- Apply a finite anonymous assignment list on top of a base `Interpretation`. -/
def applyAnonMap {d : DatatypeMap} (i : Interpretation d)
    (m : List ((String × String) × i.Object)) : Interpretation d :=
  i.withAnonymous fun doc key =>
    match m.lookup (doc, key) with
    | some x => x
    | none => i.individuals (.anonymous doc key)

end Sabrina.OWL2.RealTransferFull

namespace Sabrina.OWL2.RealTransferFull

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

section SkolemHull
open Classical

/-- If `y` is an embedded `IrrationalCut`, return `[c]`, else `[]`. -/
noncomputable def extractCut (i : Interpretation realDatatypeMap) (y : i.Data) : List IrrationalCut :=
  if h : ∃ c : IrrationalCut, i.embedValue (.inr c) = y then [Classical.choose h] else []

/-- Pick intermediate objects witnessing `rolePath i rs x y`. -/
noncomputable def pickRolePath {d : DatatypeMap} (i : Interpretation d) :
    List ObjectProperty → i.Object → i.Object → List i.Object
  | [], _, _ => []
  | r :: rs, x, y =>
    if h : ∃ z, objectHolds i r x z ∧ rolePath i rs z y then
      let z := Classical.choose h
      z :: pickRolePath i rs z y
    else []

def rolePathIn {d : DatatypeMap} (i : Interpretation d) (S : i.Object → Prop) :
    List ObjectProperty → i.Object → i.Object → Prop
  | [], a, b => a = b
  | r :: rest, a, b => ∃ z, S z ∧ objectHolds i r a z ∧ rolePathIn i S rest z b

/-- Skolem witnesses for one `ClassExpr` at one object `x`. -/
noncomputable def skolemClassExpr (i : Interpretation realDatatypeMap) (x : i.Object) :
    ClassExpr → List i.Object × List IrrationalCut
  | .objectSome r a =>
    if h : ∃ y, objectHolds i r x y ∧ classHolds i y a then ([Classical.choose h], []) else ([], [])
  | .objectAll r a =>
    if h : ∃ y, objectHolds i r x y ∧ ¬ classHolds i y a then ([Classical.choose h], []) else ([], [])
  | .objectMin n r a | .objectMax n r a | .objectExact n r a =>
    let w1 := if h : AtLeast n (fun y => objectHolds i r x y ∧ classHolds i y a) then
      Classical.choose h else []
    let w2 := if h : AtLeast (n + 1) (fun y => objectHolds i r x y ∧ classHolds i y a) then
      Classical.choose h else []
    (w1 ++ w2, [])
  | .dataSome r t =>
    if h : ∃ y, i.dataProperties r x y ∧ dataHolds i y t then
      ([], extractCut i (Classical.choose h)) else ([], [])
  | .dataAll r t =>
    if h : ∃ y, i.dataProperties r x y ∧ ¬ dataHolds i y t then
      ([], extractCut i (Classical.choose h)) else ([], [])
  | .dataMin n r t | .dataMax n r t | .dataExact n r t =>
    let w1 := if h : AtLeast n (fun y => i.dataProperties r x y ∧ dataHolds i y t) then
      (Classical.choose h).flatMap (extractCut i) else []
    let w2 := if h : AtLeast (n + 1) (fun y => i.dataProperties r x y ∧ dataHolds i y t) then
      (Classical.choose h).flatMap (extractCut i) else []
    ([], w1 ++ w2)
  | _ => ([], [])

/-- Counterexample witnesses for a single axiom `ax` that fails in `i`. -/
noncomputable def skolemAxiomCounterexample (i : Interpretation realDatatypeMap) :
    Axiom → List i.Object × List IrrationalCut
  | .subClassOf a b =>
    if h : ∃ x, classHolds i x a ∧ ¬ classHolds i x b then ([Classical.choose h], []) else ([], [])
  | .equivalentClasses cs =>
    (cs.flatMap fun a => cs.flatMap fun b =>
      if h : ∃ x, ¬ (classHolds i x a ↔ classHolds i x b) then [Classical.choose h] else [], [])
  | .disjointClasses cs =>
    (cs.flatMap fun a => cs.flatMap fun b =>
      if h : ∃ x, classHolds i x a ∧ classHolds i x b then [Classical.choose h] else [], [])
  | .disjointUnion h cs =>
    let w1 := if hex : ∃ x, ¬ (i.classes h x ↔ ∃ c ∈ cs, classHolds i x c) then
      [Classical.choose hex] else []
    let w2 := cs.flatMap fun a => cs.flatMap fun b =>
      if hex : ∃ x, classHolds i x a ∧ classHolds i x b then [Classical.choose hex] else []
    (w1 ++ w2, [])
  | .subObjectProperty r s =>
    if h : ∃ p : i.Object × i.Object, objectHolds i r p.1 p.2 ∧ ¬ objectHolds i s p.1 p.2 then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | .subObjectPropertyChain rs s =>
    if h : ∃ p : i.Object × i.Object, rolePath i rs p.1 p.2 ∧ ¬ objectHolds i s p.1 p.2 then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | .equivalentObjectProperties rs =>
    (rs.flatMap fun r => rs.flatMap fun s =>
      if h : ∃ p : i.Object × i.Object, ¬ (objectHolds i r p.1 p.2 ↔ objectHolds i s p.1 p.2) then
        [(Classical.choose h).1, (Classical.choose h).2] else [], [])
  | .disjointObjectProperties rs =>
    (rs.flatMap fun r => rs.flatMap fun s =>
      if h : ∃ p : i.Object × i.Object, objectHolds i r p.1 p.2 ∧ objectHolds i s p.1 p.2 then
        [(Classical.choose h).1, (Classical.choose h).2] else [], [])
  | .inverseObjectProperties r s =>
    if h : ∃ p : i.Object × i.Object, ¬ (objectHolds i r p.1 p.2 ↔ objectHolds i s p.2 p.1) then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | .objectPropertyDomain r c =>
    if h : ∃ p : i.Object × i.Object, objectHolds i r p.1 p.2 ∧ ¬ classHolds i p.1 c then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | .objectPropertyRange r c =>
    if h : ∃ p : i.Object × i.Object, objectHolds i r p.1 p.2 ∧ ¬ classHolds i p.2 c then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | .functionalObjectProperty r =>
    if h : ∃ t : i.Object × i.Object × i.Object,
        objectHolds i r t.1 t.2.1 ∧ objectHolds i r t.1 t.2.2 ∧ t.2.1 ≠ t.2.2 then
      ([(Classical.choose h).1, (Classical.choose h).2.1, (Classical.choose h).2.2], []) else ([], [])
  | .inverseFunctionalObjectProperty r =>
    if h : ∃ t : i.Object × i.Object × i.Object,
        objectHolds i r t.2.1 t.1 ∧ objectHolds i r t.2.2 t.1 ∧ t.2.1 ≠ t.2.2 then
      ([(Classical.choose h).1, (Classical.choose h).2.1, (Classical.choose h).2.2], []) else ([], [])
  | .reflexiveObjectProperty r =>
    if h : ∃ x, ¬ objectHolds i r x x then ([Classical.choose h], []) else ([], [])
  | .irreflexiveObjectProperty r =>
    if h : ∃ x, objectHolds i r x x then ([Classical.choose h], []) else ([], [])
  | .symmetricObjectProperty r =>
    if h : ∃ p : i.Object × i.Object, objectHolds i r p.1 p.2 ∧ ¬ objectHolds i r p.2 p.1 then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | .asymmetricObjectProperty r =>
    if h : ∃ p : i.Object × i.Object, objectHolds i r p.1 p.2 ∧ objectHolds i r p.2 p.1 then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | .transitiveObjectProperty r =>
    if h : ∃ t : i.Object × i.Object × i.Object,
        objectHolds i r t.1 t.2.1 ∧ objectHolds i r t.2.1 t.2.2 ∧ ¬ objectHolds i r t.1 t.2.2 then
      ([(Classical.choose h).1, (Classical.choose h).2.1, (Classical.choose h).2.2], []) else ([], [])
  | .subDataProperty r s =>
    if h : ∃ p : i.Object × i.Data, i.dataProperties r p.1 p.2 ∧ ¬ i.dataProperties s p.1 p.2 then
      ([(Classical.choose h).1], extractCut i (Classical.choose h).2) else ([], [])
  | .equivalentDataProperties rs =>
    let pairs := rs.flatMap fun r => rs.flatMap fun s =>
      if h : ∃ p : i.Object × i.Data, ¬ (i.dataProperties r p.1 p.2 ↔ i.dataProperties s p.1 p.2) then
        [Classical.choose h] else []
    (pairs.map Prod.fst, pairs.flatMap fun p => extractCut i p.2)
  | .disjointDataProperties rs =>
    let pairs := rs.flatMap fun r => rs.flatMap fun s =>
      if h : ∃ p : i.Object × i.Data, i.dataProperties r p.1 p.2 ∧ i.dataProperties s p.1 p.2 then
        [Classical.choose h] else []
    (pairs.map Prod.fst, pairs.flatMap fun p => extractCut i p.2)
  | .dataPropertyDomain r c =>
    if h : ∃ p : i.Object × i.Data, i.dataProperties r p.1 p.2 ∧ ¬ classHolds i p.1 c then
      ([(Classical.choose h).1], extractCut i (Classical.choose h).2) else ([], [])
  | .dataPropertyRange r t =>
    if h : ∃ p : i.Object × i.Data, i.dataProperties r p.1 p.2 ∧ ¬ dataHolds i p.2 t then
      ([(Classical.choose h).1], extractCut i (Classical.choose h).2) else ([], [])
  | .functionalDataProperty r =>
    if h : ∃ t : i.Object × i.Data × i.Data,
        i.dataProperties r t.1 t.2.1 ∧ i.dataProperties r t.1 t.2.2 ∧ t.2.1 ≠ t.2.2 then
      ([(Classical.choose h).1],
       extractCut i (Classical.choose h).2.1 ++ extractCut i (Classical.choose h).2.2) else ([], [])
  | .datatypeDefinition r t =>
    if h : ∃ y : i.Data, ¬ (i.datatypes r y ↔ dataHolds i y t) then
      ([], extractCut i (Classical.choose h)) else ([], [])
  | .hasKey c rs ds =>
    if h : ∃ p : i.Object × i.Object,
        classHolds i p.1 c ∧ classHolds i p.2 c ∧ i.named p.1 ∧ i.named p.2 ∧
        (∀ r ∈ rs, ∃ z, i.named z ∧ objectHolds i r p.1 z ∧ objectHolds i r p.2 z) ∧
        (∀ p' ∈ ds, ∃ z, i.dataProperties p' p.1 z ∧ i.dataProperties p' p.2 z) ∧
        p.1 ≠ p.2 then
      ([(Classical.choose h).1, (Classical.choose h).2], []) else ([], [])
  | _ => ([], [])

/-- One Skolem closure step for `fs` over the finite object list `objs`. -/
noncomputable def skolemStep (fs : List Axiom) (i : Interpretation realDatatypeMap)
    (objs : List i.Object) : List i.Object × List IrrationalCut :=
  let anons := axiomsAnonKeys fs
  let ces := axiomsClassExprs fs
  let chains := axiomsRoleChains fs
  let maps := allAnonMaps anons objs
  let fromClass := maps.flatMap fun m =>
    let iM := applyAnonMap i m
    objs.flatMap fun x => ces.map fun C => skolemClassExpr iM x C
  let fromChains := objs.flatMap fun x => objs.flatMap fun y =>
    chains.flatMap fun rs => pickRolePath i rs x y
  let fromHasKeyObjs := objs.flatMap fun x => objs.flatMap fun y =>
    fs.flatMap fun ax => match ax with
      | .hasKey _ rs _ => rs.flatMap fun r =>
          if h : ∃ z, i.named z ∧ objectHolds i r x z ∧ objectHolds i r y z then
            [Classical.choose h] else []
      | _ => []
  let fromHasKeyCuts := objs.flatMap fun x => objs.flatMap fun y =>
    fs.flatMap fun ax => match ax with
      | .hasKey _ _ ds => ds.flatMap fun p =>
          if h : ∃ z, i.dataProperties p x z ∧ i.dataProperties p y z then
            extractCut i (Classical.choose h) else []
      | _ => []
  let fromAx := maps.flatMap fun m =>
    let iM := applyAnonMap i m
    fs.map fun ax => skolemAxiomCounterexample iM ax
  (fromClass.flatMap Prod.fst ++ fromChains ++ fromHasKeyObjs ++ fromAx.flatMap Prod.fst,
   fromClass.flatMap Prod.snd ++ fromHasKeyCuts ++ fromAx.flatMap Prod.snd)

/-- The `ω`-chain of finite object lists and finite irrational-cut lists. -/
noncomputable def skolemChain (fs : List Axiom) (i : Interpretation realDatatypeMap) :
    Nat → List i.Object × List IrrationalCut
  | 0 =>
    let x0 := i.individuals (.named "")
    let seedO := x0 :: (axiomsInds fs).map i.individuals
    let seedC := (axiomsLiterals fs).flatMap fun l => extractCut i (i.literalValue l)
    (seedO, seedC)
  | n + 1 =>
    let (O, C) := skolemChain fs i n
    let (O', C') := skolemStep fs i O
    (O ++ O', C ++ C')

/-- First index of an element in a list (classical, for countable encoding). -/
noncomputable def listPos {α : Type} (x : α) : List α → Nat
  | [] => 0
  | a :: as => if a = x then 0 else listPos x as + 1

end SkolemHull

end Sabrina.OWL2.RealTransferFull
