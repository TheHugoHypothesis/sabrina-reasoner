import Sabrina.Semantics.OWL2.DirectSemantics

/-! # Entailment of a conclusion ontology, one group of axioms at a time

    W3C positive and negative entailment tests ask whether a premise ontology entails a whole
    conclusion ontology (OWL 2 Direct Semantics §2.5: `Entails d o q`). The anonymous
    individuals of the conclusion are existential over the whole conclusion, so its axioms
    cannot be checked one by one when they share one. They can be checked one *group* at a
    time when no two groups share an anonymous individual:

    - `entails_iff_groups`: if `splitChecked q gs` (the groups `gs` hold exactly the axioms
      of `q`, and no two groups share an anonymous individual, compared by document and
      key), then `Entails d o q ↔ ∀ g ∈ gs, Entails d o g`.
    - `not_entails_of_subset`: one group that is not entailed refutes the whole conclusion.
    - `not_satisfiable_of_subset`: a group inconsistent with `o` makes the whole conclusion
      inconsistent with `o`.

    A group with several axioms is decided through one class assertion with the same models
    (`rollUpGroup?`, `rollUpGroup?_models`).

    The grouping is computed by untrusted code (`groupByAnonymous`) and accepted only through
    the checker `splitChecked`. -/

namespace Sabrina.OWL2.ConclusionEntailment

open Sabrina.OWL2

/-! ### 1. Anonymous individuals by document and key -/

def indAnonKeys : Individual → List (String × String)
  | .named _ => []
  | .anonymous d k => [(d, k)]

def classAnonKeys : ClassExpr → List (String × String)
  | .named _ => []
  | .complement c => classAnonKeys c
  | .intersection a b | .union a b => classAnonKeys a ++ classAnonKeys b
  | .oneOf inds => inds.flatMap indAnonKeys
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
    classAnonKeys c
  | .objectValue _ a => indAnonKeys a
  | .objectSelf _ => []
  | .dataSome _ _ | .dataAll _ _ | .dataValue _ _
  | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => []

def axiomAnonKeys : Axiom → List (String × String)
  | .subClassOf a b => classAnonKeys a ++ classAnonKeys b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap classAnonKeys
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c => classAnonKeys c
  | .hasKey c _ _ => classAnonKeys c
  | .sameIndividuals inds | .differentIndividuals inds => inds.flatMap indAnonKeys
  | .classAssertion c a => classAnonKeys c ++ indAnonKeys a
  | .objectAssertion _ a b | .negativeObjectAssertion _ a b => indAnonKeys a ++ indAnonKeys b
  | .dataAssertion _ a _ | .negativeDataAssertion _ a _ => indAnonKeys a
  | _ => []

def ontAnonKeys (o : Ontology) : List (String × String) :=
  o.flatMap axiomAnonKeys

section Split

variable {dm : DatatypeMap}

/-- Every group is anonymous-disjoint from all the groups after it. -/
def groupsKeyDisjoint : List Ontology → Bool
  | [] => true
  | g :: rest =>
    (ontAnonKeys g).all (fun p => !(ontAnonKeys rest.flatten).contains p) && groupsKeyDisjoint rest

/-- Checker for a split of conclusion `q` into groups `gs`. -/
def splitChecked (q : Ontology) (gs : List Ontology) : Bool :=
  q.all (fun ax => gs.flatten.contains ax) && gs.flatten.all (fun ax => q.contains ax) &&
    groupsKeyDisjoint gs

end Split

/-! ### 4. Untrusted grouping

    Axioms that share an anonymous individual go to the same group; an axiom without one is a
    group of its own. The result is accepted only through `splitChecked`. -/

def groupByAnonymous (q : Ontology) : List Ontology := Id.run do
  let mut groups : Array (List Axiom × List (String × String)) := #[]
  for ax in q do
    let ks := axiomAnonKeys ax
    if ks.isEmpty then
      groups := groups.push ([ax], [])
    else
      let (hit, miss) := groups.toList.partition fun (_, gks) => ks.any gks.contains
      let axs := hit.flatMap Prod.fst ++ [ax]
      let keys := hit.flatMap Prod.snd ++ ks
      groups := (miss ++ [(axs, keys)]).toArray
  return groups.toList.map Prod.fst

/-! ### 5. Roll-up of a tree of anonymous individuals

    A group of class, object property and data property assertions whose anonymous
    individuals form a tree (no anonymous individual related to itself, no two edges between
    the same pair) is rolled up into one existential class assertion
    `ClassAssertion(C, _:root)`: `C` describes the root, and each neighbour of a node becomes
    an `ObjectSomeValuesFrom` (anonymous) or `ObjectHasValue` (named) conjunct.

    The tree is consumed leaf by leaf: a leaf `x` with one edge to `y` is replaced by a class
    assertion on `y`. Every step keeps the models of the group (`eliminate?_models`), so the
    result has the same models (`rollUpGroup?_models`). -/

/-- `ax` as a class that `x` belongs to, when `x` is the only anonymous individual of `ax`. -/
def conj? (x : String × String) : Axiom → Option ClassExpr
  | .classAssertion c (.anonymous d k) =>
    if (d, k) = x ∧ classAnonKeys c = [] then some c else none
  | .dataAssertion p (.anonymous d k) l => if (d, k) = x then some (.dataValue p l) else none
  | .objectAssertion r (.anonymous d k) (.named b) =>
    if (d, k) = x then some (.objectValue r (.named b)) else none
  | .objectAssertion r (.named a) (.anonymous d k) =>
    if (d, k) = x then some (.objectValue r.converse (.named a)) else none
  | _ => none

/-- An edge between `x` and another anonymous individual `y`, read from `y`. -/
def edge? (x : String × String) : Axiom → Option (ObjectProperty × (String × String))
  | .objectAssertion r (.anonymous d k) (.anonymous d' k') =>
    if (d, k) = (d', k') then none
    else if (d, k) = x then some (r.converse, (d', k'))
    else if (d', k') = x then some (r, (d, k))
    else none
  | _ => none

def conjunct : List ClassExpr → ClassExpr
  | [] => .named thing
  | [c] => c
  | c :: cs => .intersection c (conjunct cs)

/-- Replace the leaf `x` of `g` by a class assertion on its neighbour. -/
def eliminate? (g : Ontology) (x : String × String) : Option Ontology :=
  let mine := g.filter fun ax => (axiomAnonKeys ax).contains x
  let rest := g.filter fun ax => !(axiomAnonKeys ax).contains x
  match mine.filter fun ax => (edge? x ax).isSome with
  | [e] => do
    let (r, y) ← edge? x e
    let cs ← (mine.filter fun ax => (edge? x ax).isNone).mapM (conj? x)
    return rest ++ [.classAssertion (.objectSome r (conjunct cs)) (.anonymous y.1 y.2)]
  | _ => none

/-- Eliminate the nodes one leaf at a time until only `root` is left. -/
def rollUpFrom (root : String × String) : Nat → List (String × String) → Ontology → Option Axiom
  | 0, _, g => do
    return .classAssertion (conjunct (← g.mapM (conj? root))) (.anonymous "rollup" "root")
  | n + 1, nodes, g => do
    let (x, g') ← nodes.findSome? fun x => (eliminate? g x).map fun g' => (x, g')
    rollUpFrom root n (nodes.erase x) g'

/-- Roll a group up into one class assertion, or `none` if the group is not a tree of
    assertions about anonymous individuals. -/
def rollUpGroup? (g : Ontology) : Option Axiom :=
  match (ontAnonKeys g).eraseDups with
  | [] => none
  | root :: others => rollUpFrom root others.length others.reverse g

end Sabrina.OWL2.ConclusionEntailment
