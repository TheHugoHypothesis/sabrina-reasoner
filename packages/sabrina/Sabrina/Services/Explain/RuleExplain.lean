import Sabrina.Services.Explain.Justification
import Sabrina.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer
import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Semantics.OWL2.RealTransfer
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Frontend.Preprocess.RealUnfold
import Sabrina.Services.Rules.SWRLReduction.FastQuery
import Sabrina.Services.ABox.SWRLAbstraction
import Proofs.Services.Explain.Justification

/-!
# Minimal justifications with SWRL rules

With rules, a justification is a minimal set of axioms **and source rules**. Searching the lowered
ontology instead gives sets that are minimal in rule *instances*: the rules behind them can form a
set that contains another justification. `explainRuleInconsistency` and `explainRuleEntailment`
search the axioms and rules themselves, over the named individuals of the whole input, and decide
each subset with the exact rule-aware checks (`ruleUnsat?_exact`, `ruleEntails?_exact`).

`explainRuleInconsistency_correct` and `explainRuleEntailment_correct` give the guarantees of the
rule-free explainers under `EntailsWithRules` and `SatisfiableWithRules`. The answer is `none` when
some check is undecided or outside the certified rule fragment.
-/

namespace Sabrina.OWL2.Justification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Classification
open Sabrina.OWL2.Materialize
open Sabrina.OWL2.SWRL
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery
open Sabrina.OWL2.SROIQD.Termination.ExactQuery

/-! ## 1. Axioms and rules as one input -/

/-- An axiom or a rule of the input. -/
inductive Source where
  | ax (a : Axiom)
  | rule (r : SWRLRule)
  deriving DecidableEq

def axiomsOf (S : List Source) : Ontology :=
  S.filterMap fun | .ax a => some a | .rule _ => none

def rulesOf (S : List Source) : List SWRLRule :=
  S.filterMap fun | .rule r => some r | .ax _ => none

def sourcesOf (o : Ontology) (rules : List SWRLRule) : List Source :=
  o.map .ax ++ rules.map .rule

/-- The axioms and rules of `S` have no model, over the named individuals `N`. -/
def InconsistentR (N : List IRI) (S : List Source) : Prop :=
  ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N (axiomsOf S) (rulesOf S)

/-- The axioms and rules of `S` entail `q`, over the named individuals `N`. -/
def EntailsR (N : List IRI) (q : Axiom) (S : List Source) : Prop :=
  EntailsWithRules realDatatypeMap realBuiltinSem N (axiomsOf S) (rulesOf S) [q]

/-! ## 2. The checks -/

/-- The lowering of `o` with `rules` over `N`, when it is exact (`concreteGroundingExact`) and its
    guard class is fresh. -/
def lowerExact? (N : List IRI) (o : Ontology) (rules : List SWRLRule) :
    Option (Ontology × Option IRI) :=
  if concreteGroundingExact o rules then
    match lowerSWRLRulesGuardedWithProvenance o N rules with
    | .ok (guard?, guardAxs, prov) =>
      if guard?.all fun g => guardFresh g o rules [] then
        some (o ++ guardAxs ++ prov.map Prod.fst, guard?)
      else none
    | .error _ => none
  else none

/-- Axioms about object properties only. -/
def isObjectPropertyAxiom : Axiom → Bool
  | .subObjectProperty .. | .subObjectPropertyChain .. | .equivalentObjectProperties ..
  | .disjointObjectProperties .. | .inverseObjectProperties .. | .functionalObjectProperty ..
  | .inverseFunctionalObjectProperty .. | .reflexiveObjectProperty .. | .irreflexiveObjectProperty ..
  | .symmetricObjectProperty .. | .asymmetricObjectProperty .. | .transitiveObjectProperty .. => true
  | _ => false

def dataQuietB (P : List IRI) (a : Axiom) : Bool :=
  !axiomDataOpen P a && (axiomDataValues a).all (fun q => !P.contains q.1) &&
    (axiomDataEdges a).all fun e => !P.contains e.2

/-- The lowering answers `q` exactly: `q` names neither the guard class nor an anonymous individual,
    and it does not depend on the data properties `P` the concrete grounding reads. -/
def transfersQuery (P : List IRI) (guard? : Option IRI) (q : Axiom) : Bool :=
  guard?.all (fun g => !axiomHasClass g q) && (axiomAnonDocs q).isEmpty &&
    (P.isEmpty || isObjectPropertyAxiom q || (negateQueryAxiom q).any (dataQuietB P))

/-- Exact consistency of `o` with `rules` by the model search over the rules
    (`decideWithSWRLFastWitness?`, `decideOpenRules?`), or `none`. -/
def rulesSat? (N : List IRI) (rules : List SWRLRule) (o : Ontology) : Option Bool :=
  let exact := concreteGroundingExact o rules
  if exact || openForm o rules then
    match (if exact then decideWithSWRLFastWitness? o N rules else decideOpenRules? o N rules) with
    | .ok (b?, _) => b?
    | .error _ => none
  else none

/-- Exact consistency of `extra` with the axioms and rules of `S` by the model search over the
    rules, with datatypes that lost their definition decided by `freeSolve`; or `none`. -/
def ruleSearchSat? (N : List IRI) (extra : Ontology) (S : List Source) : Option Bool :=
  freeSolve (rulesSat? N (rulesOf S)) (rulesOf S) (extra ++ axiomsOf S)

/-- Exact inconsistency of the axioms and rules of `S`, or `none`: over the lowering where it is
    exact, else by the search over the rules. -/
def ruleUnsat? (N : List IRI) (S : List Source) : Option Bool :=
  let o := axiomsOf S
  let rules := rulesOf S
  if rules.isEmpty then (explainCheck o).map (!·)
  else match lowerExact? N o rules with
    | some (L, _) => (explainCheck L).map (!·)
    | none => (ruleSearchSat? N [] S).map (!·)

/-- Exact entailment of `q` by the axioms and rules of `S`, or `none`: over the query's module of
    the lowering where that is exact, else by the search over the rules. -/
def ruleEntails? (N : List IRI) (q : Axiom) (S : List Source) : Option Bool :=
  let o := axiomsOf S
  let rules := rulesOf S
  if rules.isEmpty then decidesAxiomEntails explainCheck o q
  else match (lowerExact? N o rules).filter fun (_, g?) =>
      transfersQuery (concreteSourceProps o rules) g? q with
    | some (L, _) =>
      decidesAxiomEntails explainCheck (extractBotModuleFast L (axiomSig q)).1 q
    | none => (negateQueryAxiom q).bind fun neg => (ruleSearchSat? N [neg] S).map (!·)

/-! ## 3. The module of the axioms, with every rule kept -/

def atomSig : SWRLAtom → Sig
  | .classAtom c _ => exprSig c
  | .objectPropertyAtom r _ _ => Sig.empty.addObj (objPropIRI r)
  | .dataPropertyAtom p _ _ => Sig.empty.addData p
  | _ => Sig.empty

/-- `seed` with the names of the rules added. -/
def rulesSig (seed : Sig) (rules : List SWRLRule) : Sig :=
  (rules.flatMap fun r => r.body ++ r.head).foldr (fun a σ => (atomSig a).union σ) seed

/-- The sources a search needs: the ⊥-locality module of the query's and the rules' names, and every
    rule. -/
def ruleCore (o : Ontology) (rules : List SWRLRule) (seed : Sig) : List Source :=
  sourcesOf (extractBotModuleFast o (rulesSig seed rules)).1 rules

/-! ## 4. The explainers -/

/-- Decide whether `o` with its rules is inconsistent and list the justifications: at most `limit`,
    or all of them without a limit. -/
def explainRuleInconsistency (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (limit : Option Nat := some 5) (numWorkers : Nat := 8) :
    Option (Explained Source) :=
  let N := collectNamedIndividuals o rules (declaredInds decls)
  explainMinimal (ruleUnsat? N) (ruleCore o rules Sig.empty) limit numWorkers

/-- Decide whether `o` with its rules entails `q` and list the justifications: at most `limit`, or
    all of them without a limit. -/
def explainRuleEntailment (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (q : Axiom) (limit : Option Nat := some 5) (numWorkers : Nat := 8) :
    Option (Explained Source) :=
  let N := collectNamedIndividuals o rules (declaredInds decls ++ axiomNamedInds q)
  explainMinimal (ruleEntails? N q) (ruleCore o rules (axiomSig q)) limit numWorkers

end Sabrina.OWL2.Justification
