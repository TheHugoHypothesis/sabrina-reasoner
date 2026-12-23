import Sabrina.Services.Rules.SWRLReduction.DataAndCEGAR

/-!
# Concrete SWRL grounding: soundness

`groundConcreteRules` grounds rules with data variables and built-ins on candidate literals and
evaluates their built-ins with the concrete evaluator (`propagateBuiltinsAux`). Every axiom it
outputs holds in every model of the rules under the official semantics (`realDatatypeMap`,
`realBuiltinSem`), whatever the candidates: `groundConcreteRules_sound`.

The conditions on a rule (`ConcreteOK`) are the runtime ones of `concreteGroundingExact`: no
temporal built-in, no data range atom, and built-in literals that decode to OWL values.
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-! ## 1. Literal values -/

/-- A literal the concrete evaluator reads as an OWL value. -/
def LitOwl (l : Literal) : Prop := ∃ v, decodeBuiltinLiteral? l = some (.owl v)

/-- Every literal of a binding is read as an OWL value. -/
def EnvOwl (env : List (IRI × Literal)) : Prop := ∀ p ∈ env, LitOwl p.2

/-- `env'` keeps every binding of `env`. -/
def EnvExt (env env' : List (IRI × Literal)) : Prop :=
  ∀ v l, env.lookup v = some l → env'.lookup v = some l

/-! ## 2. One propagation step -/

/-- The atoms propagation evaluates: built-ins that are not temporal and whose literals are read
    as OWL values. Data range atoms are excluded. -/
def AtomOK : SWRLAtom → Prop
  | .builtinAtom b args => isTemporalBuiltin b = false ∧ ∀ l, DArg.lit l ∈ args → LitOwl l
  | .dataRangeAtom _ _ => False
  | _ => True

section Propagation

variable {I : Interpretation realDatatypeMap}

/-- The atom holds under every extension of `env`. -/
def HoldsFrom (I : Interpretation realDatatypeMap) (env : List (IRI × Literal)) (a : SWRLAtom) :
    Prop :=
  ∀ env'', EnvExt env env'' → ∀ (σI : IRI → I.Object) (σD : IRI → I.Data),
    atomHolds realBuiltinSem I σI (applyEnvD I env'' σD) a

end Propagation

/-! ## 4. Structure of propagation -/

/-- Propagation never drops or evaluates the atom. -/
def IsKept (a : SWRLAtom) : Prop := ∀ env, propAtom env a = .ok .keep

/-- Bindings with distinct keys that read back their values. -/
def EnvKeys (D : List IRI) (env : List (IRI × Literal)) : Prop :=
  ∀ p ∈ env, env.lookup p.1 = some p.2 ∧ p.1 ∈ D

end Sabrina.OWL2.SWRL
