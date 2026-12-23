import Sabrina.Calculi.Tableau.SROIQD.Termination.HierarchyRank
import Sabrina.Calculi.Tableau.SROIQD.Termination.TextbookSRIQ

namespace Sabrina.OWL2.SROIQD.TextbookSRIQ

open Sabrina.ALC (OrientedRole RoleTheory)
open Sabrina.RoleChains (Chain ChainShape DependencyPath Ranked)

def Role.orient : Role → OrientedRole
  | .named name => (name, false)
  | .inverse name => (name, true)

@[simp] theorem Role.orient_name (r : Role) : r.orient.1 = r.name := by
  cases r <;> rfl

def hierarchyRules (hierarchy : List Inclusion) : RoleTheory :=
  hierarchy.filterMap fun a =>
    if a.rest.isEmpty then some (a.first.orient, (a.head, false)) else none

def hierarchyChains (hierarchy : List Inclusion) : List Chain :=
  hierarchy.filterMap fun a =>
    if a.rest.isEmpty then none else some ⟨a.body.map Role.orient, a.head⟩

/-- Definition 2 with an order that ignores orientation. This is a separate
condition from `Regular`, whose order ranges over oriented roles. -/
def ConverseRegular (hierarchy : List Inclusion) : Prop :=
  ∃ lt : String → String → Prop,
    (∀ r, ¬ lt r r) ∧
    (∀ r s t, lt r s → lt s t → lt r t) ∧
    ∀ a ∈ hierarchy, a.regularFor (fun r s => lt r.name s.name)

end Sabrina.OWL2.SROIQD.TextbookSRIQ
