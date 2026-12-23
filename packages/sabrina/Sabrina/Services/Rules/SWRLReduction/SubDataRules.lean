import Sabrina.Calculi.Tableau.SROIQD.Termination.ExtendedQueryDecision
import Sabrina.Services.Rules.SWRLReduction.OpenDecide
import Sabrina.Semantics.Rules.DataRelabel

/-!
# Sub-data-property entailment with DL-safe rules

A data value cannot be named, so `o` with the rules does not entail `SubDataPropertyOf(r s)`
exactly when, for a data property `dF` that neither `o` nor the rules mention, the branch
`dF ⊑ r`, `DisjointDataProperties(dF s)`, `_:u : ∃dF.rdfs:Literal` has a model with `o` and the
rules (`subDataRuleBranch_sat_iff`), for an anonymous `_:u` of a document that neither `o` nor the
rules use (`freshRuleAnonDoc`); a rule depends only on the anonymous individuals it names
(`satisfiesDLSafeRule_withAnonymous_agree`). An anonymous individual is not named, so the
individuals the rules range over do not change. `subDataRuleCheck` decides the branch with the data-value CEGAR check
(`decideOpenRules_sound`), which is exact without concrete grounding.
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-- Data-property IRIs occurring in an atom. -/
def atomDataPropIRIs : SWRLAtom → List IRI
  | .classAtom c _ => exprDataPropIRIs c
  | .dataPropertyAtom p _ _ => [p]
  | _ => []

/-- Data-property IRIs occurring in a rule. -/
def ruleDataPropIRIs (rl : SWRLRule) : List IRI :=
  rl.body.flatMap atomDataPropIRIs ++ rl.head.flatMap atomDataPropIRIs

/-- An individual argument that is not an anonymous individual. -/
def iargNoAnon : IArg → Bool
  | .ind (.anonymous _ _) => false
  | _ => true

/-- An atom without anonymous individuals. -/
def atomNoAnon : SWRLAtom → Bool
  | .classAtom c a => hasNoAnonIndsClassExpr c && iargNoAnon a
  | .objectPropertyAtom _ a b | .sameIndividualAtom a b | .differentIndividualsAtom a b =>
    iargNoAnon a && iargNoAnon b
  | .dataPropertyAtom _ a _ => iargNoAnon a
  | _ => true

/-- A rule without anonymous individuals. -/
def ruleNoAnon (rl : SWRLRule) : Bool := rl.body.all atomNoAnon && rl.head.all atomNoAnon

/-! ### Rules naming anonymous individuals -/

def iargAnonDocs : IArg → List String
  | .ind a => indAnonDocs a
  | .var _ => []

/-- The documents of the anonymous individuals an atom names. -/
def atomAnonDocs : SWRLAtom → List String
  | .classAtom c a => classAnonDocs c ++ iargAnonDocs a
  | .objectPropertyAtom _ a b | .sameIndividualAtom a b | .differentIndividualsAtom a b =>
    iargAnonDocs a ++ iargAnonDocs b
  | .dataPropertyAtom _ a _ => iargAnonDocs a
  | _ => []

def ruleAnonDocs (rl : SWRLRule) : List String := (rl.body ++ rl.head).flatMap atomAnonDocs

/-- An anonymous document that neither `o` nor the rules use. -/
def freshRuleAnonDoc (o : Ontology) (rules : List SWRLRule) : String :=
  freshAnonDoc (o ++ (rules.flatMap ruleAnonDocs).map fun d =>
    .classAssertion (.named thing) (.anonymous d ""))

/-- The counterexample branch for `SubDataPropertyOf(r s)` with witness property `dF` and an
    anonymous witness of document `d`. -/
def subDataRuleBranch (d dF r s : IRI) : List Axiom :=
  [.subDataProperty dF r, .disjointDataProperties [dF, s],
   .classAssertion (.dataSome dF (.datatype literalDatatype)) (.anonymous d "0")]

/-- A data property that `o`, the rules, `r`, `s` and the reserved properties do not use. -/
def freshSubDataRuleProp (o : Ontology) (rules : List SWRLRule) (r s : IRI) : IRI :=
  freshDataPropIRI (o ++ (rules.flatMap ruleDataPropIRIs).map Axiom.functionalDataProperty) r s

/-- Decide `SubDataPropertyOf(r s)` for `o` with the rules on the open-value branch: `some true`
    when entailed, `some false` when not, `none` when the data-value CEGAR check does not
    decide. -/
def subDataRuleCegarCheck (o : Ontology) (rules : List SWRLRule) (N : List IRI) (r s : IRI) :
    Option Bool :=
  let o' := subDataRuleBranch (freshRuleAnonDoc o rules) (freshSubDataRuleProp o rules r s) r s ++ o
  if !openForm o' rules then none else
  match decideOpenRules? o' N rules with
  | .ok (some b, _) => some !b
  | _ => none

/-! ## Representative values

When a rule copies the value into its head, the CEGAR check on the open-value branch need not
converge: each counter-model offers a new value. Every data element of a model agrees, on the
data ranges that `o`, the branch and the rules test (`relabelAtoms`), with one of finitely many
literals; swapping the two moves the witness value onto the literal and keeps the model
(`modelsWithRules_swap`). So the open branch is satisfiable iff the branch with the witness
fixed to one representative literal is (`subDataRuleBranch_sat_iff_reps`), and with the value
fixed CEGAR grounds the rules once.

The representatives are untrusted candidates. Each one's cell over the atoms, and the claim that
the cells cover every data element, are proved by `decideRealOntology?` (`repCover_sound`). -/

/-- `R` is empty in every interpretation, by the real-semantics decision. -/
def dataRangeEmpty (R : DataRange) : Bool :=
  SROIQD.Termination.WiderData.decideRealOntology? [.classAssertion (.dataSome topDataProperty R) (.named "urn:sabrina:probe")]
    == some false

/-- The cell of a membership vector: each atom or its complement. -/
def cellRange (ps : List (DataRange × Bool)) : DataRange :=
  DataRange.intersect (ps.map fun p => if p.2 then p.1 else .complement p.1)

/-- The membership vector of the literal `c` over `U`, as far as it is provable. -/
def litBits (U : List DataRange) (c : Literal) : List (DataRange × Bool) :=
  U.map fun u => (u, dataRangeEmpty (.intersection (.oneOf [c]) (.complement u)))

/-- One literal per membership vector. -/
def repDedup (U : List DataRange) (cands : List Literal) : List Literal :=
  (cands.foldl (fun acc c =>
    let bs := (litBits U c).map Prod.snd
    if acc.any (fun p => p.2 == bs) then acc else acc ++ [(c, bs)]) []).map Prod.fst

/-- Each representative lies in its cell, and the cells cover every data element. -/
def repCheck (U : List DataRange) (reps : List Literal) : Bool :=
  reps.all (fun c => dataRangeEmpty (.intersection (.oneOf [c]) (.complement (cellRange (litBits U c)))))
    && dataRangeEmpty (DataRange.intersect (reps.map fun c => .complement (cellRange (litBits U c))))

/-- The representatives of `cands` over `U`, when `repCheck` proves them. -/
def repCover? (U : List DataRange) (cands : List Literal) : Option (List Literal) :=
  if repCheck U (repDedup U cands) then some (repDedup U cands) else none

/-- Candidate representatives: the literals of the atoms, neighbours of their numeric literals,
    and one literal of each common datatype. Untrusted: `repCover?` checks them. -/
def repCandidates (U : List DataRange) : List Literal :=
  let rec lits : DataRange → List Literal
    | .oneOf ls => ls
    | .restriction _ fs => fs.map Facet.bound
    | .complement r => lits r
    | .intersection a b | .union a b => lits a ++ lits b
    | .datatype _ => []
  let base := U.flatMap lits
  let near := base.flatMap fun l => match decodeLiteral l with
    | some (.number q) =>
      [q - 1, q + 1, q - 1/2, q + 1/2, q - 1/1000, q + 1/1000].filterMap fun q' =>
        valueToLiteral? (.number q')
    | _ => []
  let generic : List Literal :=
    [⟨"a", xsd "string"⟩, ⟨"true", xsd "boolean"⟩, ⟨"false", xsd "boolean"⟩,
     ⟨"0", xsd "integer"⟩, ⟨"1/2", owlRational⟩, ⟨"urn:sabrina:a", xsd "anyURI"⟩,
     ⟨"00", xsd "hexBinary"⟩, ⟨"0.5", xsd "double"⟩, ⟨"0.5", xsd "float"⟩,
     ⟨"2000-01-01T00:00:00Z", xsd "dateTime"⟩]
  (base ++ near ++ generic).eraseDups

/-- The branch with the witness value fixed to the literal `c`. -/
def subDataRuleBranchAt (d dF r s : IRI) (c : Literal) : List Axiom :=
  [.subDataProperty dF r, .disjointDataProperties [dF, s],
   .classAssertion (.dataSome dF (.oneOf [c])) (.anonymous d "0")]

/-- Decide the branch with witness value `c` by the data-value CEGAR check. -/
def branchAtDecide (o : Ontology) (rules : List SWRLRule) (N : List IRI) (d dF r s : IRI)
    (c : Literal) : Option Bool :=
  let oc := subDataRuleBranchAt d dF r s c ++ o
  if openForm oc rules then
    match decideOpenRules? oc N rules with
    | .ok (some b, _) => some b
    | _ => none
  else none

/-- The rule base admits the representative check. -/
def repRulesOk (rules : List SWRLRule) : Bool := rules.all SWRLRule.relabelSafe

/-- Decide the pair on the representative branches: `some false` when one is satisfiable,
    `some true` when all are unsatisfiable, `none` otherwise. -/
def subDataRuleRepCheck (o : Ontology) (rules : List SWRLRule) (N : List IRI) (r s : IRI) :
    Option Bool :=
  if !repRulesOk rules then none else
  let d := freshRuleAnonDoc o rules
  let dF := freshSubDataRuleProp o rules r s
  match repCover? (relabelAtoms (subDataRuleBranch d dF r s ++ o) rules)
      (repCandidates (relabelAtoms (subDataRuleBranch d dF r s ++ o) rules)) with
  | none => none
  | some reps =>
    let res := reps.map (branchAtDecide o rules N d dF r s)
    if res.any (· == some true) then some false
    else if res.all (· == some false) then some true
    else none

/-- The open-value branch first, then the representative branches. -/
def subDataRuleCheckCore (o : Ontology) (rules : List SWRLRule) (N : List IRI) (r s : IRI) :
    Option Bool :=
  match subDataRuleCegarCheck o rules N r s with
  | some b => some b
  | none => subDataRuleRepCheck o rules N r s

/-- Decide `SubDataPropertyOf(r s)` for `o` with the rules, on their form without datatype
    definitions (`ruledForm`): the representatives of the values are computed over the ranges of
    that form. -/
def subDataRuleCheck (o : Ontology) (rules : List SWRLRule) (N : List IRI) (r s : IRI) :
    Option Bool :=
  (ruledForm o rules).bind fun (o', rules') => subDataRuleCheckCore o' rules' N r s

end Sabrina.OWL2.SWRL
