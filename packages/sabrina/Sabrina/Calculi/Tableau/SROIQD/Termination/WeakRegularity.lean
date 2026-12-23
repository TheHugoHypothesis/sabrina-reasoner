import Sabrina.Calculi.Tableau.SROIQD.Termination.OWLHierarchy

namespace Sabrina.OWL2.RoleHierarchy.Stefanoni

open Sabrina.ALC (OrientedRole RoleTheory)
open Sabrina.RoleChains (Chain ChainShape DependencyPath Ranked)

abbrev topRole : OrientedRole := (topObjectProperty, false)

def inverse (r : OrientedRole) : OrientedRole :=
  (r.1, if r.1 = topObjectProperty ∨ r.1 = bottomObjectProperty then r.2 else !r.2)

@[simp] theorem inverse_name (r : OrientedRole) : (inverse r).1 = r.1 := by
  rfl

/-- Section 12.1 excludes the transitivity form from its definition of
composite roles. This differs from the W3C simplicity predicate. -/
def Composite (box : List PropertyChain) (r : OrientedRole) : Prop :=
  ∃ a ∈ box, 2 ≤ a.body.length ∧ a.body ≠ [a.head, a.head] ∧
    (a.head = r ∨ a.head = inverse r)

/-- Definition 12.3 adds the two orientations of each nonrecursive source,
with the original orientation of the head as target. -/
def graphEdges (box : List PropertyChain) : RoleTheory :=
  box.flatMap fun a =>
    if a.head = topRole then [] else
      a.body.flatMap fun r =>
        if r = a.head ∨ inverse r = a.head then []
        else [(r, a.head), (inverse r, a.head)]

inductive NonemptyPath (edges : RoleTheory) : OrientedRole → OrientedRole → Prop where
  | edge {r s} : (r, s) ∈ edges → NonemptyPath edges r s
  | trans {r s t} : NonemptyPath edges r s → NonemptyPath edges s t →
      NonemptyPath edges r t

/-- The printed side condition compares a body letter with its own inverse.
The second reading compares with the inverse of the head, as the graph does. -/
inductive InverseExclusion where
  | printed
  | head

def allowedLower (reading : InverseExclusion) (head r : OrientedRole) : Prop :=
  r ≠ head ∧
    match reading with
    | .printed => r ≠ inverse r
    | .head => r ≠ inverse head

def NormalForm (reading : InverseExclusion) (a : PropertyChain) : Prop :=
  a.head = topRole ∨ a.body = [inverse a.head] ∨
    ∃ lower, ChainShape a.head a.body lower ∧ ∀ r ∈ lower, allowedLower reading a.head r

def WeaklyRegular (reading : InverseExclusion) (box : List PropertyChain) : Prop :=
  (∀ r, Composite box r → ¬ NonemptyPath (graphEdges box) r r) ∧
  ∀ a ∈ box, NormalForm reading a

def compiledBox (rules : RoleTheory) (chains : List Chain) : List PropertyChain :=
  (rules.map fun (r, s) => ⟨[r], s⟩) ++
    (chains.map fun c => ⟨c.body, (c.head, false)⟩)

/-- The graph comparison below covers the ordinary object-role signature.
Standalone top-headed OWL chains are handled by the separate lowering pass. -/
def Ordinary (box : List PropertyChain) : Prop :=
  ∀ a ∈ box, (a.head.1 ≠ topObjectProperty ∧ a.head.1 ≠ bottomObjectProperty) ∧
    ∀ r ∈ a.body, r.1 ≠ topObjectProperty ∧ r.1 ≠ bottomObjectProperty

end Sabrina.OWL2.RoleHierarchy.Stefanoni
