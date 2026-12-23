import Sabrina.Calculi.Tableau.SROIQD.Termination.ExactQueryDecision
import Sabrina.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer
import Sabrina.Semantics.OWL2.RealTransfer

/-! Extended exact four-way query entailment (`ENTAILED`, `REFUTED`,
    `SENTENCE_INDEPENDENT`, `INCONSISTENT_ONTOLOGY`) covering the full OWL 2 DL
    axiom language:
    - All class axioms (`SubClassOf`, n-ary `EquivalentClasses`, n-ary `DisjointClasses`,
      `DisjointUnion`)
    - All object property axioms (`SubObjectPropertyOf`, `SubObjectPropertyChain`,
      n-ary `EquivalentObjectProperties`, n-ary `DisjointObjectProperties`,
      `InverseObjectProperties`, `ObjectPropertyDomain`, `ObjectPropertyRange`,
      `Functional`, `InverseFunctional`, `Reflexive`, `Irreflexive`, `Symmetric`,
      `Asymmetric`, `Transitive`)
    - Data property domain, range, and functionality (`DataPropertyDomain`,
      `DataPropertyRange`, `FunctionalDataProperty`)
    - All ABox assertions (`ClassAssertion`, `(Negative)ObjectPropertyAssertion`,
      `(Negative)DataPropertyAssertion`, n-ary `SameIndividual`, n-ary `DifferentIndividuals`)
    - Existential anonymous-individual queries (`ClassAssertion(C, _:x)`,
      `ObjectPropertyAssertion(r, _:x, b)`, `ObjectPropertyAssertion(r, a, _:y)`,
      `ObjectPropertyAssertion(r, _:x, _:y)`, `DataPropertyAssertion(dp, _:x, l)`).

    All soundness and completeness theorems are kernel-verified over arbitrary
    `DatatypeMap` (and instantiated for `realDatatypeMap` and `datatypeMap`). -/

namespace Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.WellFormed
open Sabrina.ALC (InclusionVerdict)
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.XMLLiteral
open Sabrina.OWL2.SROIQD.Termination.ExactQuery

/-! ### 1. Fresh Anonymous Document Allocator & Assignment Agreement -/

def indAnonDocs : Individual → List String
  | .named _ => []
  | .anonymous d _ => [d]

def classAnonDocs : ClassExpr → List String
  | .named _ => []
  | .complement c => classAnonDocs c
  | .intersection a b | .union a b => classAnonDocs a ++ classAnonDocs b
  | .oneOf inds => inds.flatMap indAnonDocs
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
    classAnonDocs c
  | .objectValue _ a => indAnonDocs a
  | .objectSelf _ => []
  | .dataSome _ _ | .dataAll _ _ | .dataValue _ _
  | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => []

def axiomAnonDocs : Axiom → List String
  | .subClassOf a b => classAnonDocs a ++ classAnonDocs b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap classAnonDocs
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c => classAnonDocs c
  | .hasKey c _ _ => classAnonDocs c
  | .sameIndividuals inds | .differentIndividuals inds => inds.flatMap indAnonDocs
  | .classAssertion c a => classAnonDocs c ++ indAnonDocs a
  | .objectAssertion _ a b | .negativeObjectAssertion _ a b => indAnonDocs a ++ indAnonDocs b
  | .dataAssertion _ a _ | .negativeDataAssertion _ a _ => indAnonDocs a
  | _ => []

def ontAnonDocs (o : Ontology) : List String :=
  o.flatMap axiomAnonDocs

def maxStrLen : List String → Nat
  | [] => 0
  | s :: rest => max s.length (maxStrLen rest)

/-- A document identifier guaranteed not to appear in any anonymous individual of `o`. -/
def freshAnonDoc (o : Ontology) : String :=
  String.ofList (List.replicate (maxStrLen (ontAnonDocs o) + 1) 'q')

/-! ### 2. Pairwise & Chain Helper Combinators -/

def unorderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ unorderedPairs xs

def natTag (n : Nat) : String :=
  String.ofList (List.replicate (n + 1) 'n')

def chainAssertions (d : String) : Nat → List ObjectProperty → List Axiom
  | _, [] => []
  | k, r :: rs =>
    .objectAssertion r (.anonymous d (natTag k)) (.anonymous d (natTag (k + 1))) ::
      chainAssertions d (k + 1) rs

/-! ### Fresh data properties (counterexamples to `SubDataPropertyOf`)

A data value cannot be named, so `o ⊭ SubDataPropertyOf(r s)` is witnessed with a data property
`dF` that `o` does not mention: `dF ⊑ r`, `DisjointDataProperties(dF s)` and `u0 : ∃dF.rdfs:Literal`
hold together with `o` exactly when some pair `(x, v)` is in `r` and not in `s`. Reinterpreting
`dF` as `{(x, v)}` (`withDataProp`) changes no axiom of `o` (`axiomHolds_withDataProp_of_fresh`). -/

/-- Data-property IRIs occurring in a class expression. -/
def exprDataPropIRIs : ClassExpr → List IRI
  | .complement a => exprDataPropIRIs a
  | .intersection a b | .union a b => exprDataPropIRIs a ++ exprDataPropIRIs b
  | .objectSome _ a | .objectAll _ a | .objectMin _ _ a | .objectMax _ _ a | .objectExact _ _ a =>
    exprDataPropIRIs a
  | .dataSome r _ | .dataAll r _ | .dataValue r _ | .dataMin _ r _ | .dataMax _ r _
  | .dataExact _ r _ => [r]
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ => []

/-- Data-property IRIs occurring in an axiom. -/
def axiomDataPropIRIs : Axiom → List IRI
  | .subClassOf a b => exprDataPropIRIs a ++ exprDataPropIRIs b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap exprDataPropIRIs
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .classAssertion c _ => exprDataPropIRIs c
  | .subDataProperty r s => [r, s]
  | .equivalentDataProperties rs | .disjointDataProperties rs => rs
  | .dataPropertyDomain r c => r :: exprDataPropIRIs c
  | .dataPropertyRange r _ | .functionalDataProperty r => [r]
  | .hasKey c _ ds => exprDataPropIRIs c ++ ds
  | .dataAssertion r _ _ | .negativeDataAssertion r _ _ => [r]
  | _ => []

/-- The names a fresh data property must avoid for the query `SubDataPropertyOf(r s)` on `o`. -/
def dataPropAvoid (o : Ontology) (r s : IRI) : List IRI :=
  topDataProperty :: bottomDataProperty :: r :: s :: o.flatMap axiomDataPropIRIs

/-- A data-property IRI longer than every name in `dataPropAvoid o r s`. -/
def freshDataPropIRI (o : Ontology) (r s : IRI) : IRI :=
  String.ofList (List.replicate (maxStrLen (dataPropAvoid o r s) + 1) 'q')

/-- The counterexample branch for `SubDataPropertyOf(r s)` with witness property `dF`. -/
def subDataBranchWith (o : Ontology) (dF r s : IRI) : Ontology :=
  [.subDataProperty dF r, .disjointDataProperties [dF, s],
   .classAssertion (.dataSome dF (.datatype literalDatatype))
     (.anonymous (freshAnonDoc o) (natTag 0))]

/-- The counterexample branch for `SubDataPropertyOf(r s)`. -/
def subDataBranch (o : Ontology) (r s : IRI) : Ontology :=
  subDataBranchWith o (freshDataPropIRI o r s) r s

/-- Reinterpret one non-reserved data property `X` as `R`, keeping everything else. -/
abbrev withDataProp {D : DatatypeMap} (i : Interpretation D) (X : IRI)
    (htop : (topDataProperty == X) = false) (hbot : (bottomDataProperty == X) = false)
    (R : i.Object → i.Data → Prop) : Interpretation D :=
  { i with
    dataProperties := fun r x y => if r == X then R x y else i.dataProperties r x y
    topDataExt := fun x y => by simp [htop, i.topDataExt x y]
    bottomDataExt := fun x y => by simp [hbot, i.bottomDataExt x y] }

/-! ### 3. Full-Language Exact Query Negation Branches -/

/-- Construct a finite list of OWL 2 DL counterexample branches for `qAx` against `o`:
    `o ⊭ qAx` iff at least one `branch ∈ branches` makes `branch ++ o` satisfiable. -/
def negateQueryBranches (o : Ontology) (qAx : Axiom) : Option (List Ontology) :=
  let d := freshAnonDoc o
  let u0 := Individual.anonymous d (natTag 0)
  let u1 := Individual.anonymous d (natTag 1)
  let u2 := Individual.anonymous d (natTag 2)
  match qAx with
  -- Class axioms (any arity, anonymous-free expressions)
  | .subClassOf a b =>
    if hasNoAnonIndsClassExpr a && hasNoAnonIndsClassExpr b then
      some [[existsWitnessAxiom (.intersection a (.complement b))]]
    else none
  | .equivalentClasses cs =>
    if cs.all hasNoAnonIndsClassExpr then
      some ((orderedPairs cs).map fun (a, b) =>
        [existsWitnessAxiom (.intersection a (.complement b))])
    else none
  | .disjointClasses cs =>
    if cs.all hasNoAnonIndsClassExpr then
      some ((unorderedPairs cs).map fun (a, b) =>
        [existsWitnessAxiom (.intersection a b)])
    else none
  | .disjointUnion h cs =>
    if cs.all hasNoAnonIndsClassExpr then
      let u := ClassExpr.unite cs
      some ([existsWitnessAxiom (.intersection (.named h) (.complement u))] ::
            [existsWitnessAxiom (.intersection u (.complement (.named h)))] ::
            (unorderedPairs cs).map fun (a, b) => [existsWitnessAxiom (.intersection a b)])
    else none
  -- Object property axioms (all 13 constructors!)
  | .subObjectProperty r s =>
    some [[.objectAssertion r u0 u1, .negativeObjectAssertion s u0 u1]]
  | .subDataProperty r s => if s == topDataProperty then some [] else some [subDataBranch o r s]
  | .subObjectPropertyChain rs s =>
    let uk := Individual.anonymous d (natTag rs.length)
    some [chainAssertions d 0 rs ++ [.negativeObjectAssertion s u0 uk]]
  | .equivalentObjectProperties rs =>
    some ((orderedPairs rs).map fun (r, s) =>
      [.objectAssertion r u0 u1, .negativeObjectAssertion s u0 u1])
  | .disjointObjectProperties rs =>
    some ((unorderedPairs rs).map fun (r, s) =>
      [.objectAssertion r u0 u1, .objectAssertion s u0 u1])
  | .inverseObjectProperties r s =>
    some [[.objectAssertion r u0 u1, .negativeObjectAssertion s u1 u0],
          [.objectAssertion s u1 u0, .negativeObjectAssertion r u0 u1]]
  | .objectPropertyDomain r c =>
    if hasNoAnonIndsClassExpr c then
      some [[existsWitnessAxiom (.intersection (.objectSome r (.named thing)) (.complement c))]]
    else none
  | .objectPropertyRange r c =>
    if hasNoAnonIndsClassExpr c then
      some [[existsWitnessAxiom (.objectSome r (.complement c))]]
    else none
  | .functionalObjectProperty r =>
    some [[existsWitnessAxiom (.objectMin 2 r (.named thing))]]
  | .inverseFunctionalObjectProperty r =>
    some [[existsWitnessAxiom (.objectMin 2 r.converse (.named thing))]]
  | .reflexiveObjectProperty r =>
    some [[existsWitnessAxiom (.complement (.objectSelf r))]]
  | .irreflexiveObjectProperty r =>
    some [[existsWitnessAxiom (.objectSelf r)]]
  | .symmetricObjectProperty r =>
    some [[.objectAssertion r u0 u1, .negativeObjectAssertion r u1 u0]]
  | .asymmetricObjectProperty r =>
    some [[.objectAssertion r u0 u1, .objectAssertion r u1 u0]]
  | .transitiveObjectProperty r =>
    some [[.objectAssertion r u0 u1, .objectAssertion r u1 u2, .negativeObjectAssertion r u0 u2]]
  -- Data property domain, range, functionality
  | .dataPropertyDomain dp c =>
    if hasNoAnonIndsClassExpr c then
      some [[existsWitnessAxiom (.intersection (.dataSome dp (.datatype literalDatatype)) (.complement c))]]
    else none
  | .dataPropertyRange dp dr =>
    some [[existsWitnessAxiom (.dataSome dp (.complement dr))]]
  | .functionalDataProperty dp =>
    some [[existsWitnessAxiom (.dataMin 2 dp (.datatype literalDatatype))]]
  -- Ground & existential anonymous-individual ABox assertions
  | .classAssertion c (.named a) =>
    if hasNoAnonIndsClassExpr c then
      some [[.classAssertion (.complement c) (.named a)]]
    else none
  | .classAssertion c (.anonymous _ _) =>
    if hasNoAnonIndsClassExpr c then
      some [[.subClassOf c (.named nothing)]]
    else none
  | .objectAssertion r (.named a) (.named b) =>
    some [[.negativeObjectAssertion r (.named a) (.named b)]]
  | .objectAssertion r (.anonymous _ _) (.named b) =>
    some [[.classAssertion (.objectAll r.converse (.named nothing)) (.named b)]]
  | .objectAssertion r (.named a) (.anonymous _ _) =>
    some [[.classAssertion (.objectAll r (.named nothing)) (.named a)]]
  | .objectAssertion r (.anonymous d1 l1) (.anonymous d2 l2) =>
    if d1 == d2 && l1 == l2 then
      some [[.subClassOf (.objectSelf r) (.named nothing)]]
    else
      some [[.subClassOf (.objectSome r (.named thing)) (.named nothing)]]
  | .negativeObjectAssertion r (.named a) (.named b) =>
    some [[.objectAssertion r (.named a) (.named b)]]
  | .dataAssertion dp (.named a) l =>
    some [[.negativeDataAssertion dp (.named a) l]]
  | .dataAssertion dp (.anonymous _ _) l =>
    some [[.subClassOf (.dataValue dp l) (.named nothing)]]
  | .negativeDataAssertion dp (.named a) l =>
    some [[.dataAssertion dp (.named a) l]]
  | .sameIndividuals inds =>
    if inds.all isNamedIndividual then
      some ((unorderedPairs inds).map fun (a, b) => [.differentIndividuals [a, b]])
    else none
  | .differentIndividuals inds =>
    if inds.all isNamedIndividual then
      some ((unorderedPairs inds).map fun (a, b) => [.sameIndividuals [a, b]])
    else none
  | _ => none

/-! ### 4. Generic Branching Four-Way Query Classifier -/

def anyBranchSat (solve : Ontology → Option Bool) (o : Ontology) :
    List Ontology → Option Bool
  | [] => some false
  | b :: bs =>
    match solve (b ++ o) with
    | some true => some true
    | some false => anyBranchSat solve o bs
    | none =>
      match anyBranchSat solve o bs with
      | some true => some true
      | _ => none

/-- Four-way query classifier over all 29 supported OWL 2 DL query axiom forms. -/
def classifyExtendedQueryWith (solve : Ontology → Option Bool) (o : Ontology) (qAx : Axiom) :
    Option InclusionVerdict :=
  (negateQueryBranches o qAx).bind fun branches =>
    (solve o).bind fun base =>
      if !base then some .inconsistent
      else
        match anyBranchSat solve o branches with
        | some false => some .entailed
        | some true =>
          match solve (qAx :: o) with
          | some false => some .refuted
          | some true => some .independent
          | none => none
        | none =>
          match solve (qAx :: o) with
          | some false => some .refuted
          | _ => none

/-- Decide any of the 29 supported OWL 2 DL query axiom forms over `realDatatypeMap`. -/
def decideRealExtendedQuery? (o : Ontology) (qAx : Axiom) : Option InclusionVerdict :=
  classifyExtendedQueryWith decideRealOntology? o qAx

/-- Decide any of the 29 supported OWL 2 DL query axiom forms over standard `datatypeMap`. -/
def decideWiderExtendedQuery? (o : Ontology) (qAx : Axiom) : Option InclusionVerdict :=
  classifyExtendedQueryWith decideWithWiderDataRanges? o qAx

/-- Runtime check certifying that all four-way query verdicts (`ENTAILED`, `REFUTED`,
    `SENTENCE_INDEPENDENT`, `INCONSISTENT_ONTOLOGY`) agree between `datatypeMap` and
    `realDatatypeMap` via the wider data encoding. -/
def queryWiderCertified (o : Ontology) (q : Axiom) : Bool :=
  Ontology.realWider o && Ontology.realWider (q :: o) &&
  match negateQueryBranches o q with
  | some bs => bs.all fun br => Ontology.realWider (br ++ o)
  | none => false

end Sabrina.OWL2.SROIQD.Termination.ExtendedQuery
