import Sabrina.Frontend.Preprocess.Normalize
import Sabrina.Calculi.Tableau.SROIQD.Termination.HierarchyRank
import Sabrina.Calculi.Tableau.SROIQD.CoreCompleteness

namespace Sabrina.OWL2.RoleHierarchy

open Sabrina.ALC (OrientedRole RoleTheory converse)
open Sabrina.RoleChains (ChainShape Ranked)
open Sabrina.RoleChains.SimpleRoles (Reachable)
open Sabrina.RoleChains.TransitivePaths (flipWord)

/-- A chain as written in the OWL syntax. Its head can be an inverse expression. -/
structure PropertyChain where
  body : List OrientedRole
  head : OrientedRole
  deriving DecidableEq, Repr

def PropertyChain.orient (c : PropertyChain) : RoleChains.Chain :=
  ⟨if c.head.2 then flipWord c.body else c.body, c.head.1⟩

/-- Unary hierarchy edges of §11.1. `Reachable` also inserts the mirrors and
takes reflexive transitive closure. The self-pairs from equivalence are harmless. -/
def unaryEdges (o : Ontology) : RoleTheory :=
  o.flatMap fun
    | .subObjectProperty r s => [(Normalize.toOriented r, Normalize.toOriented s)]
    | .equivalentObjectProperties rs =>
      rs.flatMap fun r => rs.map fun s => (Normalize.toOriented r, Normalize.toOriented s)
    | .inverseObjectProperties r s =>
      [(Normalize.toOriented r, Normalize.toOriented s.converse),
       (Normalize.toOriented s.converse, Normalize.toOriented r)]
    | .symmetricObjectProperty r => [(Normalize.toOriented r, Normalize.toOriented r.converse)]
    | _ => []

def propertyChains (o : Ontology) : List PropertyChain :=
  o.filterMap fun
    | .subObjectPropertyChain rs s => some ⟨rs.map Normalize.toOriented, Normalize.toOriented s⟩
    | _ => none

/-- The property-hierarchy condition written in W3C OWL 2 Syntax §11.2.
The domain of the order includes unused property expressions, which can be
left isolated. Converse invariance is imposed on the first argument, as
specified. The condition concerns the hierarchy alone. -/
def WrittenRegular (rules : RoleTheory) (chains : List PropertyChain) : Prop :=
  ∃ lt : OrientedRole → OrientedRole → Prop,
    (∀ r, ¬ lt r r) ∧
    (∀ r s t, lt r s → lt s t → lt r t) ∧
    (∀ r s, lt r s ↔ lt (converse r) s) ∧
    (∀ r s, lt r s → ¬ Reachable rules s r) ∧
    ∀ c ∈ chains, 2 ≤ c.body.length ∧
      (c.head = (topObjectProperty, false) ∨
        ∃ lower, ChainShape c.head c.body lower ∧ ∀ r ∈ lower, lt r c.head)

def WrittenOntologyRegular (o : Ontology) : Prop :=
  WrittenRegular (unaryEdges o) (propertyChains o)

end Sabrina.OWL2.RoleHierarchy
