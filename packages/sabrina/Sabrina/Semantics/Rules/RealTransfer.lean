import Sabrina.Semantics.Rules.SWRLBuiltins
import Sabrina.Semantics.OWL2.RealTransfer

/-! # DL-safe rules under the official semantics

The official semantics of a rule base is `realDatatypeMap` with the built-ins `realBuiltinSem`.
A rule is *real-safe* (`SWRLRule.realSafeWith`) when its class and data range atoms are
real-free (`Sabrina.OWL2.Axiom.realFree`), no data property atom uses `owl:topDataProperty`,
built-ins occur only in the body, and every data variable is bound: by a body data property
atom `p(x, ?v)`, or as the first argument of a functional built-in or of `swrlb:equal` whose
other arguments are bound (`SWRLRule.boundData`).

In a model built by the simulations of `Sabrina.OWL2.RealTransfer`, every data property value
comes from the other model, and so does every output of a functional built-in on such values
(`realBuiltinSem_output`, `stdBuiltinSem_output`); built-ins agree on them
(`realBuiltinSem_pull`, `stdBuiltinSem_pull`). Hence:

* with built-ins, `datatypeMap` with `stdBuiltinSem` and `realDatatypeMap` with
  `realBuiltinSem` have the same satisfiable rule bases and entailments
  (`satisfiableWithRules_real_iff_builtins`, `entailsWithRules_real_iff_builtins`);
* without built-ins, this holds for any built-in semantics on either side
  (`satisfiableWithRules_real_iff`, `entailsWithRules_real_iff`). -/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

def DArg.isLit : DArg → Bool
  | .lit _ => true
  | .var _ => false

def SWRLAtom.realFree : SWRLAtom → Bool
  | .classAtom c _ => c.realFree
  | .dataRangeAtom d a => d.realFree && a.isLit
  | .objectPropertyAtom .. | .sameIndividualAtom .. | .differentIndividualsAtom .. => true
  | .dataPropertyAtom p _ b => p != topDataProperty && b.isLit
  | .builtinAtom _ _ => false

def SWRLRule.realFree (r : SWRLRule) : Bool :=
  r.body.all SWRLAtom.realFree && r.head.all SWRLAtom.realFree

def rulesRealFree (rules : List SWRLRule) : Bool := rules.all SWRLRule.realFree

/-- Built-ins whose first argument is a function of the others. -/
def bindsOutput (b : IRI) : Bool := isFunctionalBuiltin b || b == swrlb "equal"

/-- An atom the simulations preserve once its data variables are matched; built-ins only when
    `builtins` is set. -/
def SWRLAtom.realSafeWith (builtins : Bool) : SWRLAtom → Bool
  | .classAtom c _ => c.realFree
  | .dataRangeAtom d _ => d.realFree
  | .objectPropertyAtom .. | .sameIndividualAtom .. | .differentIndividualsAtom .. => true
  | .dataPropertyAtom p _ _ => p != topDataProperty
  | .builtinAtom _ _ => builtins

abbrev SWRLAtom.realSafe (a : SWRLAtom) : Bool := a.realSafeWith false

def DArg.boundIn (B : List IRI) : DArg → Bool
  | .var v => B.contains v
  | .lit _ => true

/-- The data variables one body atom binds once the variables `B` are bound. -/
def SWRLAtom.bindsWith (builtins : Bool) (B : List IRI) : SWRLAtom → List IRI
  | .dataPropertyAtom p _ (.var w) => if p != topDataProperty then [w] else []
  | .builtinAtom b (.var w :: args) =>
    if builtins && bindsOutput b && args.all (DArg.boundIn B) then [w] else []
  | _ => []

def SWRLRule.boundStep (builtins : Bool) (r : SWRLRule) (B : List IRI) : List IRI :=
  B ++ r.body.flatMap (SWRLAtom.bindsWith builtins B)

/-- The bound data variables of `r`, in at most one round per body atom. -/
def SWRLRule.boundData (builtins : Bool) (r : SWRLRule) : List IRI :=
  Nat.repeat (r.boundStep builtins) (r.body.length + 1) []

/-- A *real-safe* rule. Every real-free rule is real-safe (`SWRLRule.realSafe_of_realFree`). -/
def SWRLRule.realSafeWith (builtins : Bool) (r : SWRLRule) : Bool :=
  (r.body.all (SWRLAtom.realSafeWith builtins) && r.head.all SWRLAtom.realSafe) &&
    (r.body ++ r.head).all fun a => a.dVars.all (r.boundData builtins).contains

/-- Real-safe without built-ins. -/
def SWRLRule.realSafe (r : SWRLRule) : Bool := r.realSafeWith false

def rulesRealSafe (rules : List SWRLRule) : Bool := rules.all SWRLRule.realSafe

/-- The runtime condition on a rule base: real-safe, built-ins allowed. -/
def rulesRealSafeBuiltins (rules : List SWRLRule) : Bool := rules.all (SWRLRule.realSafeWith true)

section Sim

variable {d₁ d₂ : DatatypeMap} {i : Interpretation d₁} {j : Interpretation d₂}

/-- The built-in side conditions for carrying rules from `i` to `j`: a built-in holding in `j`
    on data of `i` holds in `i`, and a binding built-in outputs data of `i`. -/
def BuiltinTransfer (S : DataSim i j) (bJ : BuiltinSemantics d₂) (bI : BuiltinSemantics d₁) :
    Prop :=
  (∀ b (xs : List i.Data), bJ j b (xs.map S.fd) → bI i b xs) ∧
  (∀ b, bindsOutput b = true → ∀ z (xs : List i.Data), bJ j b (z :: xs.map S.fd) →
    ∃ y, S.fd y = z)

end Sim

end Sabrina.OWL2.SWRL
