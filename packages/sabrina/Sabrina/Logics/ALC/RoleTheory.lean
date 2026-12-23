import Sabrina.Logics.ALC.Types
import Sabrina.Logics.ALCH.Hierarchy
import Proofs.Logics.ALCH.Hierarchy

namespace Sabrina.ALC

/-- The Boolean selects the converse of the named relation. -/
abbrev OrientedRole := String × Bool

abbrev RoleTheory := ALCH.HierarchyOf OrientedRole

def converse (r : OrientedRole) : OrientedRole := (r.1, !r.2)

def holdsRole (i : Interpretation) (r : OrientedRole) (x y : i.Domain) : Prop :=
  if r.2 then i.role r.1 y x else i.role r.1 x y

def modelsRoles (i : Interpretation) (rules : RoleTheory) : Prop :=
  ∀ r s, (r, s) ∈ rules → ∀ x y, holdsRole i r x y → holdsRole i s x y

def mirrored (rules : RoleTheory) : RoleTheory :=
  rules ++ rules.map (fun (r, s) => (converse r, converse s))

def roleClosure (rules : RoleTheory) : RoleTheory := ALCH.close (mirrored rules)

private def roleClosureIndexed (rules : RoleTheory) : RoleTheory := ALCH.closeIndexed (mirrored rules)

@[csimp] private theorem roleClosure_eq_indexed : roleClosure = roleClosureIndexed := by
  funext rules
  exact (ALCH.closeIndexed_eq (mirrored rules)).symm

def superroles (closed : RoleTheory) (r : OrientedRole) : List OrientedRole :=
  r :: ((closed.filter fun e => e.1 == r).map Prod.snd)

def permits (cs : List Concept) (r : OrientedRole) (src dst : Row) : Bool :=
  if r.2 then admitsEdge cs r.1 dst src else admitsEdge cs r.1 src dst

def allowsRole (cs : List Concept) (closed : RoleTheory)
    (r : OrientedRole) (src dst : Row) : Bool :=
  (superroles closed r).all (fun s => permits cs s src dst) &&
  (superroles closed (converse r)).all (fun s => permits cs s dst src)

def admitsUnder (cs : List Concept) (rules : RoleTheory) : String → Row → Row → Bool :=
  let closed := roleClosure rules
  fun r => allowsRole cs closed (r,false)

def ConceptSatUnder (rules : RoleTheory) (tbox : TBox) (c : Concept) : Prop :=
  ∃ i : Interpretation, modelsRoles i rules ∧ models i tbox ∧ ∃ x, holds i x c

def FiniteConceptSatUnder (rules : RoleTheory) (tbox : TBox) (c : Concept) : Prop :=
  ∃ i : Interpretation, modelsRoles i rules ∧ models i tbox ∧
    (∃ carrier : List i.Domain, ∀ x, x ∈ carrier) ∧ ∃ x, holds i x c

end Sabrina.ALC
