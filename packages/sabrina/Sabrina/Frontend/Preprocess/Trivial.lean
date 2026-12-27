import Sabrina.Semantics.OWL2.Syntax

/-! # Class expressions that are the same in every interpretation

`≥0 r.C` holds everywhere, and so does `∀r.⊤`. Schemas that were translated to OWL are full of them: `X ≡ ≥0 r.C` says
that `X` is `⊤`, but as it stands a search has to ask on every node whether `≥0 r.C` holds (`relontor`: 60 such
axioms). -/

namespace Sabrina.OWL2.Trivial

open Sabrina.OWL2

def isThing : ClassExpr → Bool
  | .named c => c == thing
  | _ => false

def isNothing : ClassExpr → Bool
  | .named c => c == nothing
  | _ => false

/-- `c` without the parts whose meaning does not depend on the interpretation. -/
def simplify : ClassExpr → ClassExpr
  | .complement c =>
    let c := simplify c
    if isThing c then .named nothing else if isNothing c then .named thing else .complement c
  | .intersection a b =>
    let a := simplify a
    let b := simplify b
    if isThing a || isNothing b then b else if isThing b || isNothing a then a else .intersection a b
  | .union a b =>
    let a := simplify a
    let b := simplify b
    if isNothing a || isThing b then b else if isNothing b || isThing a then a else .union a b
  | .objectSome r c =>
    let c := simplify c
    if isNothing c then .named nothing else .objectSome r c
  | .objectAll r c =>
    let c := simplify c
    if isThing c then .named thing else .objectAll r c
  | .objectMin n r c => if n == 0 then .named thing else .objectMin n r (simplify c)
  | .objectMax n r c => .objectMax n r (simplify c)
  | .objectExact n r c => .objectExact n r (simplify c)
  | .dataMin n r d => if n == 0 then .named thing else .dataMin n r d
  | c => c

/-- `ax` with simplified classes. -/
def simplifyAxiom : Axiom → Axiom
  | .subClassOf a b => .subClassOf (simplify a) (simplify b)
  | .equivalentClasses cs => .equivalentClasses (cs.map simplify)
  | .disjointClasses cs => .disjointClasses (cs.map simplify)
  | .disjointUnion h cs => .disjointUnion h (cs.map simplify)
  | .objectPropertyDomain r c => .objectPropertyDomain r (simplify c)
  | .objectPropertyRange r c => .objectPropertyRange r (simplify c)
  | .dataPropertyDomain r c => .dataPropertyDomain r (simplify c)
  | .classAssertion c a => .classAssertion (simplify c) a
  | ax => ax

def isTopRole : ObjectProperty → Bool
  | .named r | .inverse r => r == topObjectProperty

def isBottomRole : ObjectProperty → Bool
  | .named r | .inverse r => r == bottomObjectProperty

/-- Whether `ax`, about properties, holds in every interpretation, such as `TransitiveObjectProperty(owl:topObjectProperty)`
(`efo`, `nmobr`). The saturation has no rule for axioms about the built-in properties, and would be of no use. -/
def alwaysHolds : Axiom → Bool
  | .subObjectProperty r s => isTopRole s || isBottomRole r
  | .subObjectPropertyChain _ s => isTopRole s
  | .inverseObjectProperties r s => isTopRole r && isTopRole s || isBottomRole r && isBottomRole s
  | .transitiveObjectProperty r | .symmetricObjectProperty r => isTopRole r || isBottomRole r
  | .reflexiveObjectProperty r => isTopRole r
  | .irreflexiveObjectProperty r | .asymmetricObjectProperty r | .functionalObjectProperty r
  | .inverseFunctionalObjectProperty r | .objectPropertyDomain r _ | .objectPropertyRange r _ => isBottomRole r
  | .subDataProperty r s => s == topDataProperty || r == bottomDataProperty
  | .functionalDataProperty r | .dataPropertyDomain r _ | .dataPropertyRange r _ => r == bottomDataProperty
  | _ => false

/-- `ax` with simplified classes, or nothing if it says nothing. -/
def simplified (ax : Axiom) : List Axiom :=
  if alwaysHolds ax then [] else [simplifyAxiom ax]

end Sabrina.OWL2.Trivial
