import Sabrina.Semantics.Rules.RealTransferGround
import Sabrina.Frontend.Preprocess.Normalize

/-!
# Datatype definitions in documents with rules

The case searches over data values that nobody asserted need a real-free ontology and real-safe
rules. `unfoldRuled` replaces the defined datatypes by their definitions in the ontology and in the
class and data range atoms of the rules together. A model of the document is a model of the
unfolded one, and a model of the unfolded one becomes a model of the document by reading the
defined datatypes as defined (`Normalize.withExpandedDefs`), which changes nothing else
(`unfoldRuled_sat_iff`, `ent_unfoldRuled`).
-/

set_option autoImplicit false

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Normalize

/-! ## Unfolding rules -/

def unfoldAtom (defs : DatatypeDefs) : SWRLAtom → Option SWRLAtom
  | .classAtom c x => (unfoldClassExpr defs c).map (.classAtom · x)
  | .dataRangeAtom d x => (unfoldDataRange defs d).map (.dataRangeAtom · x)
  | a => some a

def unfoldRule (defs : DatatypeDefs) (r : SWRLRule) : Option SWRLRule :=
  (r.body.mapM (unfoldAtom defs)).bind fun b => (r.head.mapM (unfoldAtom defs)).map fun h => ⟨b, h⟩

def isDefinition : Axiom → Bool
  | .datatypeDefinition _ _ => true
  | _ => false

/-- The ontology and the rules without datatype definitions; `none` when these are cyclic or
    ambiguous. -/
def unfoldRuled (o : Ontology) (rules : List SWRLRule) : Option (Ontology × List SWRLRule) :=
  if o.any isDefinition then
    (unfoldOntology o).bind fun (defs, o') => (rules.mapM (unfoldRule defs)).map (o', ·)
  else some (o, rules)

section Document

variable {N : List IRI} {o o' : Ontology} {rules rules' : List SWRLRule}

/-- `φ` does not read datatypes: its truth does not depend on their extensions. -/
def _root_.Sabrina.OWL2.Axiom.readsNoDatatype (φ : Axiom) : Prop :=
  ∀ (i : Interpretation realDatatypeMap) (ts : IRI → i.Data → Prop)
    (hL : ∀ y, ts literalDatatype y)
    (hA : ∀ t, realDatatypeMap.builtin t →
      ∀ y, ts t y ↔ ∃ v, realDatatypeMap.valueSpace t v ∧ i.embedValue v = y),
    axiomHolds { i with datatypes := ts, literalDatatypeExt := hL, datatypeAgreement := hA } φ ↔
      axiomHolds i φ

end Document

/-! ## The form the case searches decide -/

/-- The unfolding of a document with rules, when it is real-free with real-safe rules. -/
def ruledForm (o : Ontology) (rules : List SWRLRule) : Option (Ontology × List SWRLRule) :=
  (unfoldRuled o rules).filter fun p => p.1.realFree && rulesRealSafeBuiltins p.2

/-- The case searches apply: datatype definitions unfold, and what is left is real-free with
    real-safe rules. -/
def openForm (o : Ontology) (rules : List SWRLRule) : Bool := (ruledForm o rules).isSome

end Sabrina.OWL2.SWRL
