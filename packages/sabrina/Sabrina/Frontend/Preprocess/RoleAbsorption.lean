import Sabrina.Frontend.Preprocess.Trivial
import Sabrina.Frontend.Preprocess.Normalize
import Sabrina.Semantics.OWL2.QueryEntailment
import Std.Data.String.ToNat

/-!
Role absorption for inclusions `D ⊓ ∃R.F ⊑ X` and definitions `X ≡ D ⊓ ∃R.F`, also with several existentials.

The tableau handles such an antecedent badly: every node holding `D` must split on it. Absorption, as in Konclude,
rewrites the inclusion into

* `F ⊑ ∀R⁻.Y`, and
* `D ⊓ Y ⊑ X`,

with a fresh class `Y` for `∃R.F`. Now the inclusion only fires at nodes that hold `F`, and reaches `X` through the
backward propagation of `Y`. The rewrite preserves satisfiability. In a model of the rewritten ontology `∃R.F`
implies `Y`, so the inclusion holds, and a model of the original extends by interpreting `Y` as `∃R.F`
(`absorbOntology_sat_iff`). All fresh names share the prefix `absorbPrefix`. The rewrite applies only when no class
in the ontology uses it.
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

/-- A definition whose body has an existential conjunct, as two inclusions. -/
def splitDefinition : Axiom → List Axiom
  | .equivalentClasses [.named X, e] =>
    match absorbShape? e with
    | some (rest, r, f) =>
      [.subClassOf (.named X) e, .subClassOf (.intersection rest (.objectSome r f)) (.named X)]
    | none => [.equivalentClasses [.named X, e]]
  | ax => [ax]

/-! ### Naming the existentials in inclusion antecedents

`lhs ⊑ X` with an existential conjunct `∃r.f` in `lhs` becomes `rest ⊓ Y ⊑ X`, with a fresh class `Y` and
the axiom `f ⊑ ∀r⁻.Y`, so that it is a deterministic trigger. Each distinct existential has one name: thousands of
definitions may share one, and a node with it would carry a name for every one of them (`ore_ont_1508`: 2,871
definitions with the same existential, 2,000 names on each node). -/

local instance : Hashable ObjectProperty where
  hash
    | .named s => mixHash 3 (hash s)
    | .inverse s => mixHash 4 (hash s)

-- The cached hash of the expression.
local instance : Hashable ClassExpr := ⟨ClassExpr.hashCode⟩

/-- The named existentials, in order, and the position of each one. -/
structure Existentials where
  all : Array (ObjectProperty × ClassExpr) := #[]
  index : Std.HashMap (ObjectProperty × ClassExpr) Nat := {}

/-- The name of `∃r.f`. The entry is compared with the existential, so nothing has to be known about `index`. -/
def Existentials.name? (es : Existentials) (r : ObjectProperty) (f : ClassExpr) : Option IRI :=
  match es.index[(r, f)]? with
  | some k => if es.all[k]? = some (r, f) then some (absorbName k) else none
  | none => none

/-- Replace the named existentials among the conjuncts of `e`. -/
def Existentials.replace (es : Existentials) : ClassExpr → ClassExpr
  | .intersection a b => .intersection (es.replace a) (es.replace b)
  | .objectSome r f => match es.name? r f with
    | some Y => .named Y
    | none => .objectSome r f
  | e => e

/-- `replace` for an antecedent. One that is only an existential needs no name: `absorbBareExistential`. -/
def Existentials.antecedent (es : Existentials) : ClassExpr → ClassExpr
  | .intersection a b => es.replace (.intersection a b)
  | e => e

def Existentials.inclusion (es : Existentials) : Axiom → Axiom
  | .subClassOf lhs sup => .subClassOf (es.antecedent lhs) sup
  | ax => ax

/-- The axioms that make each name true where its existential holds. The filler is an antecedent there. -/
def Existentials.axioms (es : Existentials) : List Axiom :=
  es.all.toList.zipIdx.map fun ((r, f), k) =>
    .subClassOf (es.antecedent f) (.objectAll r.converse (.named (absorbName k)))

/-- Object property names that may acquire edges through a role chain or transitivity axiom,
    closed upward along sub-property inclusions, equivalences, and inverses. -/
def chainedPropNames (o : Ontology) : Std.HashSet IRI := Id.run do
  let mut s : Std.HashSet IRI := {}
  let mut edges : Array (IRI × IRI) := #[]
  for ax in o do
    match ax with
    | .transitiveObjectProperty r => s := s.insert (objPropName r)
    | .subObjectPropertyChain rs h =>
      if rs.length ≥ 2 then s := s.insert (objPropName h)
    | .subObjectProperty r sup => edges := edges.push (objPropName r, objPropName sup)
    | .inverseObjectProperties r inv =>
      let nr := objPropName r; let ni := objPropName inv
      edges := edges.push (nr, ni)
      edges := edges.push (ni, nr)
    | .equivalentObjectProperties rs =>
      match rs with
      | [] | [_] => pure ()
      | r0 :: rest =>
        let n0 := objPropName r0
        for r in rest do
          let nr := objPropName r
          edges := edges.push (n0, nr)
          edges := edges.push (nr, n0)
    | _ => pure ()
  if s.isEmpty || edges.isEmpty then return s
  let mut adj : Std.HashMap IRI (Array IRI) := {}
  for (u, v) in edges do
    adj := adj.alter u fun o => some ((o.getD #[]).push v)
  let mut q : Array IRI := s.toArray
  let mut hd := 0
  while hd < q.size do
    let u := q[hd]!; hd := hd + 1
    for v in adj.getD u #[] do
      if !s.contains v then
        s := s.insert v
        q := q.push v
  return s

def isPositiveExpr : ClassExpr → Bool
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _
  | .dataSome _ _ | .dataValue _ _ | .dataMin (_ + 1) _ _ => true
  | .intersection a b | .union a b => isPositiveExpr a && isPositiveExpr b
  | .objectSome _ f | .objectMin 1 _ f => isPositiveExpr f
  | _ => false

/-- Add the existential conjuncts of `e`, and those of their fillers. `conj`: `e` is a conjunct.
    Skips positive existentials over roles in `skip` (e.g. chained roles for saturation). -/
def Existentials.collect (skip : Std.HashSet IRI := {}) (conj : Bool) : ClassExpr → Existentials → Existentials
  | .intersection a b, es => collect skip true b (collect skip true a es)
  | .objectSome r f, es =>
    if conj && !(skip.contains (objPropName r) && isPositiveExpr f) && !es.index.contains (r, f) then
      let es := collect skip false f es
      { all := es.all.push (r, f), index := es.index.insert (r, f) es.all.size }
    else es
  | _, es => es

def collectAxiom (skip : Std.HashSet IRI := {}) (es : Existentials) : Axiom → Existentials
  | .subClassOf lhs _ => .collect skip false lhs es
  | _ => es

/-- Name the existentials in the antecedents of `o`, when none of its classes uses the reserved prefix. -/
def nameExistentials (o : Ontology) (skip : Std.HashSet IRI := {}) : Ontology :=
  if o.all (fun ax => !axiomUsesPrefix absorbPrefix ax) then
    let es := o.foldl (collectAxiom skip) {}
    o.map es.inclusion ++ es.axioms
  else o

/-- An existential antecedent `∃r.f ⊑ e` holds exactly when `f ⊑ ∀r⁻.e` does (unless `r ∈ skip` with positive `f`). -/
def absorbBareExistential (skip : Std.HashSet IRI := {}) : ClassExpr → ClassExpr → Axiom
  | .objectSome r f, sup =>
    if !(skip.contains (objPropName r) && isPositiveExpr f) then .subClassOf f (.objectAll r.converse sup)
    else .subClassOf (.objectSome r f) sup
  | sub, sup => .subClassOf sub sup

/-- Move an existential conjunct to its filler, with the consequence propagated backwards. -/
def absorbConjunctiveInclusion (skip : Std.HashSet IRI := {}) (sub sup : ClassExpr) : Axiom :=
  match existsShape? sub with
  | some (rest, r, f) =>
    if !(skip.contains (objPropName r) && isPositiveExpr sub) then
      .subClassOf f (.objectAll r.converse (.union (.complement rest) sup))
    else absorbBareExistential skip sub sup
  | none => absorbBareExistential skip sub sup

/-- Distribute union antecedents and discard inclusions out of the empty class. -/
def splitUnionInclusion (skip : Std.HashSet IRI := {}) (sub sup : ClassExpr) : List Axiom :=
  match sub with
  | .union a b => splitUnionInclusion skip a sup ++ splitUnionInclusion skip b sup
  | .named c => if c = nothing then [] else [.subClassOf (.named c) sup]
  | _ => [absorbConjunctiveInclusion skip sub sup]

def rewriteDisjointPair (skip : Std.HashSet IRI := {}) (a b : ClassExpr) : Axiom :=
  match a, b with
  | .objectSome r f, .objectSome s g =>
    let rOk := !(skip.contains (objPropName r) && isPositiveExpr f && isPositiveExpr g)
    let sOk := !(skip.contains (objPropName s) && isPositiveExpr f && isPositiveExpr g)
    if rOk && (!sOk || (!isPositiveExpr g && isPositiveExpr f)) then
      .subClassOf f (.objectAll r.converse (.complement (.objectSome s g)))
    else if sOk then
      .subClassOf g (.objectAll s.converse (.complement (.objectSome r f)))
    else .disjointClasses [.objectSome r f, .objectSome s g]
  | a, .objectSome s g =>
    if !(skip.contains (objPropName s) && isPositiveExpr a) && isPositiveExpr g then
      .subClassOf g (.objectAll s.converse (.complement a))
    else
      .disjointClasses [a, .objectSome s g]
  | .objectSome r f, b =>
    if !(skip.contains (objPropName r) && isPositiveExpr b) && isPositiveExpr f then
      .subClassOf f (.objectAll r.converse (.complement b))
    else
      .disjointClasses [.objectSome r f, b]
  | _, _ => .disjointClasses [a, b]

def rewriteDisjoint (skip : Std.HashSet IRI := {}) : List ClassExpr → List Axiom
  | [] => []
  | a :: cs => cs.map (rewriteDisjointPair skip a) ++ rewriteDisjoint skip cs

def isNamedExpr : ClassExpr → Bool
  | .named _ => true
  | _ => false

def rewriteExactInclusions (skip : Std.HashSet IRI := {}) : Axiom → List Axiom
  | .subClassOf a b => splitUnionInclusion skip a b
  | .equivalentClasses [.union a b, c] =>
    splitUnionInclusion skip (.union a b) c ++ splitUnionInclusion skip c (.union a b)
  | .equivalentClasses [a, .union b c] =>
    splitUnionInclusion skip a (.union b c) ++ splitUnionInclusion skip (.union b c) a
  | .equivalentClasses [a, b] =>
    if isNamedExpr a || isNamedExpr b then [.equivalentClasses [a, b]]
    else splitUnionInclusion skip a b ++ splitUnionInclusion skip b a
  | .disjointClasses cs =>
    if (cs.countP fun | .objectSome _ _ => true | _ => false) ≥ 2 then
      rewriteDisjoint skip cs
    else [.disjointClasses cs]
  | .objectPropertyDomain r c =>
    if !skip.contains (objPropName r) then [.objectPropertyRange r.converse c]
    else [.objectPropertyDomain r c]
  | ax => [ax]

/-- Simplify the axioms, split definitions, name existentials (outside `skip`), and rewrite inclusions. -/
def absorbOntologyWithSkip (skip : Std.HashSet IRI) (o : Ontology) : Ontology :=
  (nameExistentials ((o.flatMap Trivial.simplified).flatMap splitDefinition) skip).flatMap
    (rewriteExactInclusions skip)

/-- Full role absorption (for tableau-first procedures). -/
def absorbOntology (o : Ontology) : Ontology :=
  absorbOntologyWithSkip {} o

/-- Saturation-friendly role absorption: keeps existentials/domains/disjoints over chained roles
    in native forward existential form so saturation handles them via `PathConsequences` without
    introducing `∀R⁻.(absorb:k)` universals over inverse chained roles. -/
def absorbOntologySat (o : Ontology) : Ontology :=
  absorbOntologyWithSkip {} o

/-- Whether an IRI uses the reserved prefix of the names that `absorbOntology` introduces. -/
def usesAbsorbPrefix (s : IRI) : Bool :=
  s.startsWith absorbPrefix

end Sabrina.OWL2.RoleAbsorption
