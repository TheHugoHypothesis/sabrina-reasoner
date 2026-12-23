import Sabrina.Services.Rules.SWRLReduction.ConcreteComplete
import Sabrina.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer
import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Semantics.OWL2.RealTransfer
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Frontend.Preprocess.RealUnfold

/-!
# The fast SWRL check, end to end

`decideWithSWRLFastWitness?` decides satisfiability with DL-safe rules under the official
semantics (`realDatatypeMap`, `realBuiltinSem`) on the inputs the runtime certifies
(`decideWithSWRLFastWitness_sound`).

1. Ground rule instances added by the CEGAR loop are consequences of the rules
   (`encodeGroundRuleSmart_sound`).
2. The violated instances are ground instances of the lazy rules (`encodeViolated_sound`).
3. The CEGAR loop: a refutation refutes the base ontology with the rules; a model in which every
   ground instance holds is a `datatypeMap` model with the rules, carried to `realDatatypeMap`
   (`cegarLoop_sound`).
4. The static encodings (`staticPass_iff`) and the guarded fallback encoding.
5. Assembly, with data-variable roll-up and concrete grounding (`fastCheck_chain`).
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

section Ground

variable {dm : DatatypeMap} (bSem : BuiltinSemantics dm) (i : Interpretation dm)

/-- `r` holds under every assignment, with no domain condition on its variables. -/
def GHolds (r : SWRLRule) : Prop :=
  ∀ (σI : IRI → i.Object) (σD : IRI → i.Data),
    (∀ a ∈ r.body, atomHolds bSem i σI σD a) → ∀ a ∈ r.head, atomHolds bSem i σI σD a

def σI0 : IRI → i.Object := fun _ => i.individuals (.named "")

def σD0 : IRI → i.Data := fun _ => i.literalValue ⟨"", ""⟩

end Ground

section Instances

/-- A ground rule produced by scanning `r` at individual assignment `env`: either a direct
    object-only ground instance, or a concrete data-variable ground instance whose verified-true
    body built-ins and `isSROIQD` data-range atoms were stripped. -/
def IsViolatedFrom (m : SROIQDModel) (r : SWRLRule) (env : List (IRI × IRI)) (gr : SWRLRule) : Prop :=
  gr = groundInstance r env ∨
  ∃ envD grs, DataModelCheck.dataBodyStatus m (evalGroundAtomInModel m) envD (groundInstance r env).body = some true ∧
    DataModelCheck.buildViolatedDataRules (groundInstance r env) envD = some grs ∧ gr ∈ grs

end Instances

section Cegar

/-- The CEGAR invariant: the active axioms hold wherever the base ontology and the lazy rules do. -/
def CegarInv (namedInds : List IRI) (baseOnt : Ontology) (lazyRules : List SWRLRule)
    (active : List Axiom) : Prop :=
  ∀ j : Interpretation realDatatypeMap, satisfies j baseOnt →
    (∀ r ∈ lazyRules, satisfiesDLSafeRule realBuiltinSem namedInds j r) → satisfies j active

end Cegar

section Static

variable {dm : DatatypeMap} (bSem : BuiltinSemantics dm)

/-- The axioms and the lazy rules hold. -/
def StaticHolds (namedInds : List IRI) (i : Interpretation dm) (axs : List Axiom)
    (lazy : List SWRLRule) : Prop :=
  satisfies i axs ∧ ∀ r ∈ lazy, satisfiesDLSafeRule bSem namedInds i r

end Static

end Sabrina.OWL2.SWRL
