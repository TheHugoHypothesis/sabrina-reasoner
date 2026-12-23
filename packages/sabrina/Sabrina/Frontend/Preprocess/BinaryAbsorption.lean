import Sabrina.Frontend.Preprocess.RoleAbsorption

/-!
# P-ABS2: Binary absorption

Following Steigmiller, Glimm, and Liebig ("Reasoning with Nominal Schemas through Absorption",
JAR 2014, §3), binary absorption rewrites conjunctive GCIs into left-folded binary trigger
axioms `A ⊓ B ⊑ C` so that two premise labels jointly fire the consequence without branching
on inactive general axioms.

Rewritten shapes (in `Axiom`, without extending the trusted syntax):

* `SubClassOf(lhs, rhs)` where `lhs` flattens nested intersections into conjuncts partitioned
  into positive trigger premises (`named`, `oneOf`, `objectValue`, `objectSelf`, `dataValue`)
  and remaining conjuncts `neg`: whenever `pos.length ≥ 2` and `(pos.length ≥ 3 ∨ !neg.isEmpty)`,
  each `d ∈ neg` is shifted to the RHS as a negated disjunct (`¬d`, or `e` when `d = ¬e`), and
  `pos = [p₀, p₁, …, pₘ₋₁]` is left-folded into binary triggers using fresh helper classes
  `urn:sabrina:binabs:<k>` for `m ≥ 3`.
* `EquivalentClasses([X, e])` and `EquivalentClasses([e, X])` with named `X` and `e` eligible
  above: split into `SubClassOf(X, e)` and the binarized reverse triggers for `SubClassOf(e, X)`.

If any axiom in the input already mentions `binAbsorbPrefix`, the ontology is returned unchanged.
-/

namespace Sabrina.OWL2.BinaryAbsorption

open Sabrina.OWL2
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.RoleAbsorption

def binAbsorbPrefix : String := "urn:sabrina:binabs:"

def binAbsorbName (k : Nat) : IRI := binAbsorbPrefix ++ Nat.repr k

def usesBinAbsorbPrefix (s : IRI) : Bool :=
  s.startsWith binAbsorbPrefix

/-! ### Trigger classification and RHS shifting -/

/-- Positive atomic, nominal, self, and data-value premises that can trigger a binary rule
    directly from node labels without branching. -/
def isTriggerPremise : ClassExpr → Bool
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ | .dataValue _ _ => true
  | _ => false

/-- Negated conjuncts that can safely shift to the RHS without introducing new quantifiers,
    cardinalities, or negated disjunctions. -/
def isShiftedNeg : ClassExpr → Bool
  | .complement _ => true
  | _ => false

/-- Conjoin a non-empty list of kept conjuncts back into one `ClassExpr`. -/
def foldConj : List ClassExpr → ClassExpr
  | [] => .named thing
  | [c] => c
  | c :: cs => .intersection c (foldConj cs)

/-- Split a class expression's flattened conjuncts into `(pos, neg, keep)`:
    positive trigger premises, shifted complements, and all other conjuncts kept on the LHS. -/
def splitConjuncts (e : ClassExpr) : List ClassExpr × List ClassExpr × List ClassExpr :=
  let cs := conjunctsOf e
  let pos := cs.filter isTriggerPremise
  let rest := cs.filter (fun c => !isTriggerPremise c)
  let neg := rest.filter isShiftedNeg
  let keep := rest.filter (fun c => !isShiftedNeg c)
  (pos, neg, keep)

/-- Trigger premise list handed to `binarizeChain`: `pos`, followed by `foldConj keep` when
    non-empty. -/
def triggerPremises (e : ClassExpr) : List ClassExpr :=
  let (pos, _, keep) := splitConjuncts e
  if keep.isEmpty then pos else pos ++ [foldConj keep]

/-- Negate a non-trigger conjunct moved to the RHS, eliminating a leading complement. -/
def negateDisj : ClassExpr → ClassExpr
  | .complement e => e
  | e => .complement e

/-- Append negated conjuncts as disjuncts on the RHS. -/
def addNegatedConjuncts (rhs : ClassExpr) : List ClassExpr → ClassExpr
  | [] => rhs
  | d :: ds => addNegatedConjuncts (.union rhs (negateDisj d)) ds

/-! ### Left-folded binary trigger chain -/

/-- Left-fold a list of at least two premise expressions into binary trigger axioms
    `p₀ ⊓ p₁ ⊑ Y₀`, `Y₀ ⊓ p₂ ⊑ Y₁`, …, `Yₘ₋₃ ⊓ pₘ₋₁ ⊑ rhs`, returning the emitted
    axioms and the next unused fresh index. -/
def binarizeChain (k : Nat) : List ClassExpr → ClassExpr → List Axiom × Nat
  | [a, b], rhs => ([.subClassOf (.intersection a b) rhs], k)
  | a :: b :: c :: rest, rhs =>
    let y := binAbsorbName k
    let (tail, k') := binarizeChain (k + 1) (.named y :: c :: rest) rhs
    (.subClassOf (.intersection a b) (.named y) :: tail, k')
  | _, _ => ([], k)
termination_by ps _ => ps.length

/-- True if a class expression already mentions a fresh class introduced by `RoleAbsorption`. -/
def exprUsesRoleAbsorb (e : ClassExpr) : Bool :=
  exprUsesPrefix absorbPrefix e || exprUsesPrefix subAbsorbBasePrefix e

/-- Eligible condition for P-ABS2 rewriting: at least two positive trigger premises, and either
    a negated conjunct to shift to the RHS or three or more positive trigger premises none of
    which already comes from `RoleAbsorption` (avoiding fresh intermediate bloat on role-absorbed
    definitions such as `uberon-base` and `mondo-base`). -/
def shouldBinaryAbsorb (pos neg : List ClassExpr) : Bool :=
  2 ≤ pos.length && (!neg.isEmpty || (3 ≤ pos.length && !pos.any exprUsesRoleAbsorb))

/-- Rewrite one conjunctive inclusion or named equivalence into binary trigger axioms. -/
def binaryAbsorbAxiom? (k : Nat) : Axiom → Option (List Axiom × Nat)
  | .subClassOf lhs rhs =>
    let (pos, neg, _) := splitConjuncts lhs
    if shouldBinaryAbsorb pos neg then
      some (binarizeChain k (triggerPremises lhs) (addNegatedConjuncts rhs neg))
    else none
  | .equivalentClasses [.named x, e] =>
    let (pos, neg, _) := splitConjuncts e
    if shouldBinaryAbsorb pos neg then
      let (trig, k') := binarizeChain k (triggerPremises e) (addNegatedConjuncts (.named x) neg)
      some (.subClassOf (.named x) e :: trig, k')
    else none
  | .equivalentClasses [e, .named x] =>
    let (pos, neg, _) := splitConjuncts e
    if shouldBinaryAbsorb pos neg then
      let (trig, k') := binarizeChain k (triggerPremises e) (addNegatedConjuncts (.named x) neg)
      some (.subClassOf (.named x) e :: trig, k')
    else none
  | _ => none

def binaryAbsorbList : Nat → List Axiom → List Axiom
  | _, [] => []
  | k, ax :: rest =>
    match binaryAbsorbAxiom? k ax with
    | some (axs, k') => axs ++ binaryAbsorbList k' rest
    | none => ax :: binaryAbsorbList k rest

/-- P-ABS2 binary absorption pass. Skips the ontology unchanged if any axiom mentions
    `binAbsorbPrefix`. -/
def binaryAbsorb (o : Ontology) : Ontology :=
  if o.all (fun ax => !axiomUsesPrefix binAbsorbPrefix ax) then binaryAbsorbList 0 o else o

end Sabrina.OWL2.BinaryAbsorption
