import Sabrina.Frontend.Preprocess.Normalize
import Sabrina.Semantics.OWL2.QueryEntailment
import Std.Data.String.ToNat

/-!
Role absorption for definitions `X ≡ D ⊓ ∃R.F` (also `X ≡ D ⊓ (∃R.F ⊓ T)`).

The tableau handles the reverse direction `D ⊓ ∃R.F ⊑ X` badly: every node holding `D`
must split on it. Konclude-style role absorption rewrites the definition into

* `X ⊑ D ⊓ ∃R.F` (the forward direction, unchanged),
* `F ⊑ ∀R⁻.Y`, and
* `D ⊓ Y ⊑ X`,

with a fresh class `Y`. Now the reverse direction only fires at nodes that hold `F`, and
reaches `X` through the backward propagation of `Y`. The rewrite preserves satisfiability.
A model of the rewritten ontology satisfies the definition, and a model of the original
extends by interpreting `Y` as `∃R.F` (`absorbOntology_sat_iff`). All fresh names share
the prefix `absorbPrefix`. The rewrite applies only when no class in the ontology uses it.
-/

namespace Sabrina.OWL2.RoleAbsorption

open Sabrina.OWL2
open Sabrina.OWL2.Normalize

def absorbPrefix : String := "urn:sabrina:absorb:"

def absorbName (k : Nat) : IRI := absorbPrefix ++ Nat.repr k

/-! ### Prefix-free ontologies -/

def exprUsesPrefix (pre : String) : ClassExpr → Bool
  | .named c => c.startsWith pre
  | .complement a => exprUsesPrefix pre a
  | .intersection a b | .union a b => exprUsesPrefix pre a || exprUsesPrefix pre b
  | .oneOf _ | .objectValue _ _ | .objectSelf _ | .dataSome _ _
  | .dataAll _ _ | .dataValue _ _ | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => false
  | .objectSome _ a | .objectAll _ a | .objectMin _ _ a | .objectMax _ _ a | .objectExact _ _ a =>
    exprUsesPrefix pre a

def axiomUsesPrefix (pre : String) : Axiom → Bool
  | .subClassOf a b => exprUsesPrefix pre a || exprUsesPrefix pre b
  | .equivalentClasses cs | .disjointClasses cs => cs.any (exprUsesPrefix pre)
  | .disjointUnion h cs => h.startsWith pre || cs.any (exprUsesPrefix pre)
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .hasKey c _ _ | .classAssertion c _ => exprUsesPrefix pre c
  | _ => false

/-! ### The rewrite -/

/-- Split a definition body into the remaining conjuncts and one existential. -/
def existsShape? : ClassExpr → Option (ClassExpr × ObjectProperty × ClassExpr)
  | .intersection d (.objectSome r f) => some (d, r, f)
  | .intersection d (.intersection (.objectSome r f) t) => some (.intersection d t, r, f)
  | .intersection (.objectSome r f) d => some (d, r, f)
  | _ => none

/-- A qualified at-least or exact restriction with a positive count, as `(r, f)`: it implies
    `∃r.f`. -/
def countConjunct? : ClassExpr → Option (ObjectProperty × ClassExpr)
  | .objectMin (_ + 1) r f | .objectExact (_ + 1) r f => some (r, f)
  | _ => none

/-- The conjuncts of a class expression, flattening nested intersections. -/
def conjunctsOf : ClassExpr → List ClassExpr
  | .intersection a b => conjunctsOf a ++ conjunctsOf b
  | e => [e]

/-- Cardinality absorption: a definition body with a counted conjunct `≥n r.f` or `=n r.f`
    (`n ≥ 1`) implies `∃r.f`, so it equals itself conjoined with `∃r.f`. The whole body stays
    as the remaining part, and the reverse direction is guarded by the backward marker of
    `f`: it fires only at nodes with an `r`-successor in `f`, instead of splitting at every
    node holding the body's named part (Uberon's `=2 connects` joint definitions). -/
def countShape? (e : ClassExpr) : Option (ClassExpr × ObjectProperty × ClassExpr) :=
  ((conjunctsOf e).findSome? countConjunct?).map fun (r, f) => (e, r, f)

/-- The shape used for definitions: an existential conjunct (`existsShape?`), else a counted
    one (`countShape?`). -/
def absorbShape? (e : ClassExpr) : Option (ClassExpr × ObjectProperty × ClassExpr) :=
  match existsShape? e with
  | some t => some t
  | none => countShape? e

def absorbedAxioms (X : IRI) (e rest : ClassExpr) (r : ObjectProperty) (f : ClassExpr) (Y : IRI) :
    List Axiom :=
  [.subClassOf (.named X) e,
   .subClassOf f (.objectAll r.converse (.named Y)),
   .subClassOf (.intersection rest (.named Y)) (.named X)]

def absorbAxiom? (k : Nat) : Axiom → Option (List Axiom)
  | .equivalentClasses [.named X, e] =>
    if (thing == absorbName k) = false ∧ (nothing == absorbName k) = false then
      match absorbShape? e with
      | some (rest, r, f) => some (absorbedAxioms X e rest r f (absorbName k))
      | none => none
    else none
  | _ => none

def absorbList : Nat → List Axiom → List Axiom
  | _, [] => []
  | k, ax :: rest => ((absorbAxiom? k ax).getD [ax]) ++ absorbList (k + 1) rest

/-- Absorb every eligible definition when no class of `o` uses the reserved prefix. -/
def absorbDefinitions (o : Ontology) : Ontology :=
  if o.all (fun ax => !axiomUsesPrefix absorbPrefix ax) then absorbList 0 o else o

/-! ### Absorbing existentials in inclusion antecedents

Each pass rewrites `lhs ⊑ X`, where the conjunction `lhs` contains an existential `∃r.f`,
into `f ⊑ ∀r⁻.Y` and `rest ⊓ Y ⊑ X` with a fresh `Y` under the pass's own prefix. Repeated
passes peel off one existential each, so definitions with several existentials become
deterministic triggers. -/

/-- One existential inside a conjunction tree, with the remaining conjunction. -/
def pullExists : ClassExpr → Option (ClassExpr × ObjectProperty × ClassExpr)
  | .intersection a b =>
    match b with
    | .objectSome r f => some (a, r, f)
    | _ =>
      match a with
      | .objectSome r f => some (b, r, f)
      | _ =>
        match pullExists a with
        | some (ra, r, f) => some (.intersection ra b, r, f)
        | none =>
          match pullExists b with
          | some (rb, r, f) => some (.intersection a rb, r, f)
          | none => none
  | _ => none

def prefixedName (pre : String) (k : Nat) : IRI := pre ++ Nat.repr k

def subAbsorbedAxioms (sup : ClassExpr) (rest : ClassExpr) (r : ObjectProperty) (f : ClassExpr) (Y : IRI) :
    List Axiom :=
  [.subClassOf f (.objectAll r.converse (.named Y)),
   .subClassOf (.intersection rest (.named Y)) sup]

def subAbsorbAxiom? (pre : String) (k : Nat) : Axiom → Option (List Axiom)
  | .subClassOf lhs sup =>
    if (thing == prefixedName pre k) = false ∧ (nothing == prefixedName pre k) = false then
      match pullExists lhs with
      | some (rest, r, f) => some (subAbsorbedAxioms sup rest r f (prefixedName pre k))
      | none => none
    else none
  | _ => none

def subAbsorbList (pre : String) : Nat → List Axiom → List Axiom
  | _, [] => []
  | k, ax :: rest => ((subAbsorbAxiom? pre k ax).getD [ax]) ++ subAbsorbList pre (k + 1) rest

/-- One inclusion-absorption pass; it applies only when no class of `o` uses `pre`. -/
def subAbsorbPass (pre : String) (o : Ontology) : Ontology :=
  if o.all (fun ax => !axiomUsesPrefix pre ax) then subAbsorbList pre 0 o else o

/-- An existential antecedent `∃r.f ⊑ e` holds exactly when `f ⊑ ∀r⁻.e` does. -/
def absorbBareExistential : ClassExpr → ClassExpr → Axiom
  | .objectSome r f, sup => .subClassOf f (.objectAll r.converse sup)
  | sub, sup => .subClassOf sub sup

/-- Move an existential conjunct to its filler, with the consequence propagated backwards. -/
def absorbConjunctiveInclusion (sub sup : ClassExpr) : Axiom :=
  match existsShape? sub with
  | some (rest, r, f) => .subClassOf f (.objectAll r.converse (.union (.complement rest) sup))
  | none => absorbBareExistential sub sup

/-- Distribute union antecedents and discard inclusions out of the empty class. -/
def splitUnionInclusion (sub sup : ClassExpr) : List Axiom :=
  match sub with
  | .union a b => splitUnionInclusion a sup ++ splitUnionInclusion b sup
  | .named c => if c = nothing then [] else [.subClassOf (.named c) sup]
  | _ => [absorbConjunctiveInclusion sub sup]

def isPositiveExpr : ClassExpr → Bool
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _
  | .dataSome _ _ | .dataValue _ _ | .dataMin (_ + 1) _ _ => true
  | .intersection a b | .union a b => isPositiveExpr a && isPositiveExpr b
  | .objectSome _ f | .objectMin 1 _ f => isPositiveExpr f
  | _ => false

def rewriteDisjointPair (a b : ClassExpr) : Axiom :=
  match a, b with
  | .objectSome r f, .objectSome s g =>
    if !isPositiveExpr g && isPositiveExpr f then
      .subClassOf f (.objectAll r.converse (.complement (.objectSome s g)))
    else
      .subClassOf g (.objectAll s.converse (.complement (.objectSome r f)))
  | a, .objectSome s g =>
    if isPositiveExpr g then
      .subClassOf g (.objectAll s.converse (.complement a))
    else
      .disjointClasses [a, .objectSome s g]
  | .objectSome r f, b =>
    if isPositiveExpr f then
      .subClassOf f (.objectAll r.converse (.complement b))
    else
      .disjointClasses [.objectSome r f, b]
  | _, _ => .disjointClasses [a, b]

def rewriteDisjoint : List ClassExpr → List Axiom
  | [] => []
  | a :: cs => cs.map (rewriteDisjointPair a) ++ rewriteDisjoint cs

def isNamedExpr : ClassExpr → Bool
  | .named _ => true
  | _ => false

def rewriteExactInclusions : Axiom → List Axiom
  | .subClassOf a b => splitUnionInclusion a b
  | .equivalentClasses [.union a b, c] =>
    splitUnionInclusion (.union a b) c ++ splitUnionInclusion c (.union a b)
  | .equivalentClasses [a, .union b c] =>
    splitUnionInclusion a (.union b c) ++ splitUnionInclusion (.union b c) a
  | .equivalentClasses [a, b] =>
    if isNamedExpr a || isNamedExpr b then [.equivalentClasses [a, b]]
    else splitUnionInclusion a b ++ splitUnionInclusion b a
  | .disjointClasses cs =>
    if (cs.countP fun | .objectSome _ _ => true | _ => false) ≥ 2 then
      rewriteDisjoint cs
    else [.disjointClasses cs]
  | .objectPropertyDomain r c => [.objectPropertyRange r.converse c]
  | ax => [ax]

def subAbsorbBasePrefix : String := "urn:sabrina:absorbs:"

def subAbsorbRoundPrefix (r : Nat) : String :=
  subAbsorbBasePrefix ++ Nat.repr r ++ ":"

/-- Run up to `n` rounds of inclusion absorption with distinct prefixes under
    `subAbsorbBasePrefix`, stopping early once no `subClassOf` antecedent contains
    an absorbable existential conjunct. -/
def subAbsorbIter : Nat → Ontology → Ontology
  | 0, o => o
  | r + 1, o =>
    if o.any (fun | .subClassOf lhs _ => (pullExists lhs).isSome | _ => false) then
      subAbsorbIter r (subAbsorbPass (subAbsorbRoundPrefix r) o)
    else o

/-- Definition absorption, iterative existential absorption (up to 32 rounds with early exit),
    and final exact-inclusion rewrites. -/
def absorbOntology (o : Ontology) : Ontology :=
  (subAbsorbIter 32 (absorbDefinitions o)).flatMap rewriteExactInclusions

section
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.Datatypes (datatypeMap)

/-- Whether an IRI uses any of the reserved fresh prefixes introduced by
    `RoleAbsorption.absorbOntology`. -/
def usesAbsorbPrefix (s : IRI) : Bool :=
  s.startsWith absorbPrefix ||
  s.startsWith subAbsorbBasePrefix

end

end Sabrina.OWL2.RoleAbsorption
