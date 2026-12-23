import Sabrina.Logics.ALCHI.Query

namespace Sabrina.RoleChains

open Sabrina.ALC

/-- The composition of the oriented relations in `body` is contained in
the forward relation named by `head`. -/
structure Chain where
  body : List OrientedRole
  head : String
  deriving DecidableEq, Repr

def Chain.named (body : List String) (head : String) : Chain :=
  ⟨body.map (·, false), head⟩

def Chain.bodyNames (c : Chain) : List String := c.body.map Prod.fst

namespace TransitivePaths

def WordPath (i : Interpretation) : List OrientedRole → i.Domain → i.Domain → Prop
  | [], x, y => x = y
  | r :: tail, x, y => ∃ z, holdsRole i r x z ∧ WordPath i tail z y

end TransitivePaths

def Path (i : Interpretation) : List String → i.Domain → i.Domain → Prop
  | [], x, y => x = y
  | r :: tail, x, y => ∃ z, i.role r x z ∧ Path i tail z y

def modelsChains (i : Interpretation) (chains : List Chain) : Prop :=
  ∀ c ∈ chains, ∀ x y, TransitivePaths.WordPath i c.body x y → i.role c.head x y

def ConceptSat (rules : RoleTheory) (chains : List Chain) (tbox : TBox) (root : Concept) : Prop :=
  ∃ i : Interpretation, modelsRoles i rules ∧ modelsChains i chains ∧ models i tbox ∧
    ∃ x, holds i x root

def diamond (word : List String) (c : Concept) : Concept :=
  word.foldr Concept.some c

def chainHint (a : Chain) (c : Concept) : Inclusion :=
  if a.body.all (fun r => !r.2) then ⟨diamond a.bodyNames c, .some a.head c⟩
  else ⟨.top, .top⟩

/-- Modal consequences used to search for a refutation. These are entailed by the
    role axioms. The independent finite-model checker checks the role axioms themselves. -/
def augment (rules : RoleTheory) (chains : List Chain) (tbox : TBox) (root : Concept) : TBox :=
  let concepts := closure tbox root
  let closed := roleClosure rules
  let below := fun r s => r == s || closed.contains ((r,false), (s,false))
  tbox ++ chains.flatMap fun chain =>
    let fillers := concepts.filterMap fun
      | .some r c =>
        if below chain.head r || chain.bodyNames.getLast?.any (below r) then some c else none
      | _ => none
    fillers.eraseDups.map (chainHint chain)

end Sabrina.RoleChains
