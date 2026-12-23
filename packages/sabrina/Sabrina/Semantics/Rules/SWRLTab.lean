import Sabrina.Semantics.Rules.SWRL

/-!
# SWRLTab meta built-ins (stratified semantics)

Protégé's SWRLTab ships built-in libraries that talk about the ontology itself rather than
about data values. Three of them are given a semantics here, for the `swrltab` SWRL profile
(`Sabrina.OWL2.SWRLProfile.swrltab`):

* `abox:hasClass(?e, ?H)`        — `?e` is an instance of the named class `?H`;
* `tbox:isSubClassOf(?H1, ?H2)` — the OWL ontology entails `SubClassOf(?H1 ?H2)`;
* `tbox:isOWLClass(?H)`          — `?H` is a named class of the signature.

Variables in those class positions (*class variables*) range over a fixed list of named
classes. The semantics is **stratified**: `tbox:isSubClassOf` is evaluated against the base
OWL ontology `base`, without the rules. `abox:hasClass` is an ordinary class atom once its
class variable is fixed, so it is evaluated in the model like any other body atom.

A rule then holds when, for every assignment `θ` of named classes to its class variables
that satisfies its `isSubClassOf` / `isOWLClass` filters, the DL-safe rule obtained by
replacing `hasClass(?e, ?H)` with `ClassAtom(θ ?H, ?e)` and dropping the filters holds under
the Motik–Sattler–Studer semantics (`satisfiesDLSafeRule`).

This is not a W3C semantics. SWRLTab evaluates these built-ins procedurally against a
reasoner; the stratified reading above is the declarative semantics SABRINA commits to.
-/

namespace Sabrina.OWL2.SWRL.SWRLTab

open Sabrina.OWL2

/-- Root of the SWRLTab built-in libraries (`.../built-ins/<version>/<lib>.owl#<name>`). -/
def builtInsBase : String := "http://swrl.stanford.edu/ontologies/built-ins/"

private def isLibBuiltin (lib name : String) (b : IRI) : Bool :=
  b.startsWith builtInsBase && b.endsWith s!"/{lib}.owl#{name}"

def isHasClass (b : IRI) : Bool := isLibBuiltin "abox" "hasClass" b

def isIsSubClassOf (b : IRI) : Bool := isLibBuiltin "tbox" "isSubClassOf" b

def isIsOWLClass (b : IRI) : Bool := isLibBuiltin "tbox" "isOWLClass" b

/-- The meta built-ins with a semantics in this module. -/
def isMetaBuiltin (b : IRI) : Bool := isHasClass b || isIsSubClassOf b || isIsOWLClass b

/-- Any SWRLTab library built-in, supported or not. -/
def isSWRLTabBuiltin (b : IRI) : Bool := b.startsWith builtInsBase

/-- Variables in the class positions of a meta built-in. -/
def atomClassVars : SWRLAtom → List IRI
  | .builtinAtom b args =>
    if isIsSubClassOf b || isIsOWLClass b then args.flatMap DArg.vars
    else if isHasClass b then
      match args with
      | [_, .var h] => [h]
      | _ => []
    else []
  | _ => []

def classVars (r : SWRLRule) : List IRI := (r.body.flatMap atomClassVars).eraseDups

def hasMetaBuiltin (r : SWRLRule) : Bool :=
  (r.body ++ r.head).any fun | .builtinAtom b _ => isMetaBuiltin b | _ => false

/-- Fix the class variables: `hasClass(?e, ?H)` becomes `ClassAtom(θ ?H, ?e)`, the filters
    `isSubClassOf` / `isOWLClass` are dropped (`none`), every other atom is kept. -/
def instAtom (θ : IRI → IRI) (a : SWRLAtom) : Option SWRLAtom :=
  match a with
  | .builtinAtom b args =>
    if isHasClass b then
      match args with
      | [.var e, .var h] => some (.classAtom (.named (θ h)) (.var e))
      | _ => some a
    else if isIsSubClassOf b || isIsOWLClass b then none
    else some a
  | _ => some a

def instantiate (θ : IRI → IRI) (r : SWRLRule) : SWRLRule :=
  { body := r.body.filterMap (instAtom θ), head := r.head }

/-- Meaning of a filter atom under `θ`. Non-filter atoms impose nothing here; malformed
    filters (wrong arity, literal arguments) never hold. -/
def filterHolds (dm : DatatypeMap) (base : Ontology) (classes : List IRI) (θ : IRI → IRI) :
    SWRLAtom → Prop
  | .builtinAtom b args =>
    if isIsSubClassOf b then
      match args with
      | [.var x, .var y] => Entails dm base [.subClassOf (.named (θ x)) (.named (θ y))]
      | _ => False
    else if isIsOWLClass b then
      match args with
      | [.var x] => θ x ∈ classes
      | _ => False
    else True
  | _ => True

/-- Stratified SWRLTab rule satisfaction (see the module docstring). -/
def satisfiesRule {dm : DatatypeMap} (bSem : BuiltinSemantics dm) (namedInds : List IRI)
    (base : Ontology) (classes : List IRI) (i : Interpretation dm) (r : SWRLRule) : Prop :=
  ∀ θ : IRI → IRI,
    (∀ v ∈ classVars r, θ v ∈ classes) →
    (∀ a ∈ r.body, filterHolds dm base classes θ a) →
    satisfiesDLSafeRule bSem namedInds i (instantiate θ r)

end Sabrina.OWL2.SWRL.SWRLTab
