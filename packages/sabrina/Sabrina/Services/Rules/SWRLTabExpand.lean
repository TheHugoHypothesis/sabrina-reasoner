import Sabrina.Semantics.Rules.SWRLTab

/-!
# Reduction of SWRLTab meta built-ins to DL-safe rules

`expandRule ctx r` enumerates the assignments of `ctx.classes` to the class variables of
`r`, keeps those that pass the `isSubClassOf` / `isOWLClass` filters (decided with the
subsumption table `ctx.subsumes`), and instantiates `r` with each. The result is a list of
plain DL-safe rules: `abox:hasClass` has become a class atom and the filters are gone.

`expandRule_iff` proves the expansion means exactly the stratified SWRLTab semantics
(`SWRLTab.satisfiesRule`), provided `ctx.subsumes` is the entailed subsumption relation of
the base ontology on `ctx.classes` (`Context.Correct`). The classifier's own theorem
(`classifyOntologyWith_sound_complete`) states exactly that relation for its
`subsumptions`, so a context built from a classification of the base ontology satisfies it;
the expanded rules then go through the ordinary certified DL-safe pipeline.
-/

namespace Sabrina.OWL2.SWRL.SWRLTab

open Sabrina.OWL2

/-- Named classes that class variables range over, and the subsumption table used for
    `tbox:isSubClassOf`. -/
structure Context where
  classes : List IRI
  subsumes : IRI → IRI → Bool

/-- `ctx.subsumes` decides entailed subsumption in `base` between the classes of `ctx`. -/
def Context.Correct (dm : DatatypeMap) (base : Ontology) (ctx : Context) : Prop :=
  ∀ a ∈ ctx.classes, ∀ b ∈ ctx.classes,
    ctx.subsumes a b = true ↔ Entails dm base [.subClassOf (.named a) (.named b)]

/-- Executable counterpart of `filterHolds`. -/
def filterOK (ctx : Context) (θ : IRI → IRI) : SWRLAtom → Bool
  | .builtinAtom b args =>
    if isIsSubClassOf b then
      match args with
      | [.var x, .var y] => ctx.subsumes (θ x) (θ y)
      | _ => false
    else if isIsOWLClass b then
      match args with
      | [.var x] => ctx.classes.contains (θ x)
      | _ => false
    else true
  | _ => true

/-- All assignments of `cs` to the variables `vs`, as association lists. -/
def assignments : List IRI → List IRI → List (List (IRI × IRI))
  | [], _ => [[]]
  | v :: vs, cs => (assignments vs cs).flatMap fun θ => cs.map fun c => (v, c) :: θ

def toFun (θl : List (IRI × IRI)) (v : IRI) : IRI := (θl.lookup v).getD v

def expandRule (ctx : Context) (r : SWRLRule) : List SWRLRule :=
  (assignments (classVars r) ctx.classes).filterMap fun θl =>
    if r.body.all (filterOK ctx (toFun θl)) then some (instantiate (toFun θl) r) else none

/-! ### Admission and whole-list expansion -/

private def atomIsMeta : SWRLAtom → Bool
  | .builtinAtom b _ => isMetaBuiltin b
  | _ => false

private def atomVars (a : SWRLAtom) : List IRI := a.iVars ++ a.dVars

/-- Variables used outside class positions: everything except the class arguments of meta
    built-ins (for `hasClass(?e, ?H)` this keeps `?e`). -/
private def atomOtherVars : SWRLAtom → List IRI
  | a@(.builtinAtom b args) =>
    if isIsSubClassOf b || isIsOWLClass b then []
    else if isHasClass b then
      match args with
      | [.var e, _] => [e]
      | _ => []
    else atomVars a
  | a => atomVars a

/-- Reject meta built-ins the semantics does not cover: in rule heads, with the wrong
    arity, with literal arguments, or with a class variable that also appears in an
    individual or data position. Returns `none` when `r` is admitted. -/
def diagnoseRule (r : SWRLRule) : Option String := Id.run do
  if r.head.any atomIsMeta then
    return some "SWRLTab meta built-ins are not permitted in rule heads"
  for a in r.body do
    match a with
    | .builtinAtom b args =>
      if isHasClass b then
        match args with
        | [.var _, .var _] => pure ()
        | _ => return some s!"'{b}' expects two variables: hasClass(?individual, ?class)"
      else if isIsSubClassOf b then
        match args with
        | [.var _, .var _] => pure ()
        | _ => return some s!"'{b}' expects two class variables: isSubClassOf(?sub, ?super)"
      else if isIsOWLClass b then
        match args with
        | [.var _] => pure ()
        | _ => return some s!"'{b}' expects one class variable: isOWLClass(?class)"
    | _ => pure ()
  let cvs := classVars r
  let others := r.body.flatMap atomOtherVars ++ r.head.flatMap atomVars
  match cvs.find? others.contains with
  | some v => return some s!"SWRLTab class variable '{v}' is also used as an individual or data variable"
  | none => return none

def diagnoseRules (rules : List SWRLRule) : Option String :=
  rules.findSome? fun r => if hasMetaBuiltin r then diagnoseRule r else none

/-- Expand every rule with meta built-ins; other rules are kept as they are
    (`instantiate_of_no_meta`: their SWRLTab and DL-safe meanings coincide). -/
def expandRules (ctx : Context) (rules : List SWRLRule) : List SWRLRule :=
  rules.flatMap fun r => if hasMetaBuiltin r then expandRule ctx r else [r]

end Sabrina.OWL2.SWRL.SWRLTab
