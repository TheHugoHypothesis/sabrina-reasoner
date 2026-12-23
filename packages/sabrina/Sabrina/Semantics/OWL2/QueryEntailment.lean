import Sabrina.Semantics.OWL2.WellFormed

/-! # Query entailment by exact semantic negation

    The four-way verdict of an OWL 2 DL query axiom (`ENTAILED`, `REFUTED`,
    `SENTENCE_INDEPENDENT`, `INCONSISTENT_ONTOLOGY`), the exact negation of every supported query
    axiom form through `owl:topObjectProperty` existential witnesses, and the reduction of the
    four-way verdict to consistency checks with any exact consistency solver
    (`classifyQueryWith_sound`). Decision procedures plug in their solver. -/

namespace Sabrina.OWL2.SROIQD.Termination.ExactQuery

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.WellFormed
open Sabrina.ALC (InclusionVerdict)

/-! ### 1. Parametric four-way verdict specification -/

/-- Semantic meaning of an `InclusionVerdict` for query `qAx` against ontology
`o` over an arbitrary datatype map `dm`. Coincides definitionally with
`Normalize.queryVerdictClaim` when `dm = datatypeMap`. -/
def queryVerdictClaimWith (dm : DatatypeMap) (o : Ontology) (qAx : Axiom) :
    InclusionVerdict → Prop
  | .entailed => Satisfiable dm o ∧ Entails dm o [qAx]
  | .refuted => Satisfiable dm o ∧ ¬ Satisfiable dm (qAx :: o)
  | .independent => ¬ Entails dm o [qAx] ∧ Satisfiable dm (qAx :: o)
  | .inconsistent => ¬ Satisfiable dm o

/-! ### 2. Anonymous-individual freedom for query axioms -/

def isNamedIndividual : Individual → Bool
  | .named _ => true
  | .anonymous _ _ => false

def hasNoAnonIndsClassExpr : ClassExpr → Bool
  | .named _ => true
  | .complement c => hasNoAnonIndsClassExpr c
  | .intersection a b | .union a b => hasNoAnonIndsClassExpr a && hasNoAnonIndsClassExpr b
  | .oneOf inds => inds.all isNamedIndividual
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
    hasNoAnonIndsClassExpr c
  | .objectValue _ a => isNamedIndividual a
  | .objectSelf _ => true
  | .dataSome _ _ | .dataAll _ _ | .dataValue _ _
  | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => true

/-! ### 3. Exact semantic negation for all 10 OWL 2 DL query axiom forms -/

/-- Expresses `∃ x, classHolds i x e` as a standard OWL 2 DL GCI using
`owl:topObjectProperty` (introducing no fresh individual names). -/
def existsWitnessAxiom (e : ClassExpr) : Axiom :=
  .subClassOf (.named thing) (.objectSome (.named topObjectProperty) e)

/-- Construct an exact semantic negation axiom for every supported query axiom
form (requiring no anonymous individuals in the query). -/
def negateQueryAxiom : Axiom → Option Axiom
  | .subClassOf a b =>
    if hasNoAnonIndsClassExpr a && hasNoAnonIndsClassExpr b then
      some (existsWitnessAxiom (.intersection a (.complement b)))
    else none
  | .equivalentClasses [a, b] =>
    if hasNoAnonIndsClassExpr a && hasNoAnonIndsClassExpr b then
      some (existsWitnessAxiom
        (.union (.intersection a (.complement b)) (.intersection b (.complement a))))
    else none
  | .disjointClasses [a, b] =>
    if hasNoAnonIndsClassExpr a && hasNoAnonIndsClassExpr b then
      some (existsWitnessAxiom (.intersection a b))
    else none
  | .classAssertion c (.named a) =>
    if hasNoAnonIndsClassExpr c then
      some (.classAssertion (.complement c) (.named a))
    else none
  | .objectAssertion r (.named a) (.named b) =>
    some (.negativeObjectAssertion r (.named a) (.named b))
  | .negativeObjectAssertion r (.named a) (.named b) =>
    some (.objectAssertion r (.named a) (.named b))
  | .dataAssertion dp (.named a) l =>
    some (.negativeDataAssertion dp (.named a) l)
  | .negativeDataAssertion dp (.named a) l =>
    some (.dataAssertion dp (.named a) l)
  | .sameIndividuals [.named a, .named b] =>
    some (.differentIndividuals [.named a, .named b])
  | .differentIndividuals [.named a, .named b] =>
    some (.sameIndividuals [.named a, .named b])
  | _ => none

/-! ### 4. Generic four-way verdict classification from any exact consistency solver -/

def classifyQueryWith (solve : Ontology → Option Bool) (o : Ontology) (qAx : Axiom) :
    Option InclusionVerdict :=
  (negateQueryAxiom qAx).bind fun negAx =>
    (solve o).bind fun base =>
      if !base then some .inconsistent
      else
        match solve (negAx :: o) with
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

end Sabrina.OWL2.SROIQD.Termination.ExactQuery

namespace Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

def orderedPairs {α : Type} (xs : List α) : List (α × α) :=
  xs.flatMap fun a => xs.map fun b => (a, b)

end Sabrina.OWL2.SROIQD.Termination.ExtendedQuery
