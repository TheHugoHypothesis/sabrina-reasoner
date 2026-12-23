import Sabrina.Services.Rules.SWRLDataTransport
import Sabrina.Services.Rules.SWRLValueBounds

/-! Extend the finite SWRL number compression to an injective data map. The
map fixes non-natural values and the prefix through the anchor. Since the
map is defined on the whole datatype domain, unobserved edges cannot collide
with compressed slot values during the OWL interpretation transport. -/

namespace Sabrina.OWL2.SWRL.ValueBounds

open Sabrina.OWL2.Datatypes

def swap {α : Type} [DecidableEq α] (x y a : α) : α :=
  if a = x then y else if a = y then x else a

/-- Natural numbers as data elements of an OWL interpretation. -/
def naturalValue (i : Interpretation realDatatypeMap) (n : Nat) : i.Data :=
  i.embedValue (.inl (.number (Rat.ofInt n)))

/-- The compaction is applied only at objects denoted by the supplied names.
    The membership test uses object denotations so aliases share one map. -/
structure NamedCompaction (i : Interpretation realDatatypeMap)
    (names : List IRI) (anchor : Nat) (slots : List Nat) where
  transport : DataTransport.Transport i
  injective : ∀ x a b, transport.value x a = transport.value x b → a = b
  mapNamed : ∀ {a}, a ∈ names → ∀ n ∈ slots,
    transport.value (i.individuals (.named a)) (naturalValue i n) =
      naturalValue i (compact anchor slots n)
  fixOther : ∀ x, (¬ ∃ a ∈ names, i.individuals (.named a) = x) →
    ∀ y, transport.value x y = y
  fixValue : ∀ x y, (¬ ∃ n > anchor, naturalValue i n = y) → transport.value x y = y

variable {i : Interpretation realDatatypeMap} {names : List IRI} {anchor : Nat} {slots : List Nat}
  (c : NamedCompaction i names anchor slots)

/-- Restrict the indicated properties only at objects denoted by rule names.
    Existential witnesses elsewhere in the OWL model retain their data values. -/
def namedRangeAxioms (names props : List IRI) (values : List Literal) : Ontology :=
  props.map fun p =>
    .subClassOf (.oneOf (names.map Individual.named)) (.dataAll p (.oneOf values))

end Sabrina.OWL2.SWRL.ValueBounds
