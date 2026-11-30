import Sabrina.OWL2.Preprocess.Interned

/-! Unit tests for the interned core representation (architecture v2, V1). -/

namespace SabrinaTests.InternedTests

open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned

private def A : Concept := .lit "urn:t:A" true
private def B : Concept := .lit "urn:t:B" true
private def C : Concept := .lit "urn:t:C" true
private def r : Sabrina.ALC.OrientedRole := ("urn:t:r", false)
private def s : Sabrina.ALC.OrientedRole := ("urn:t:s", false)

/-- `A ⊑ ∃r.B`, `A ⊓ B ⊑ C`, `C ⊑ ∃r.B` (shares `∃r.B`), and `r ⊑ s`. -/
private def p : Problem :=
  { tbox := [⟨A, .some r B⟩, ⟨.conj A B, C⟩, ⟨C, .some r B⟩]
    rules := [(r, s)] }

private def core := CoreTBox.build p
private def ix := core.index

private def idOf (c : Concept) : Nat := (core.table.concepts.findIdx? (· == c)).getD 0
private def roleOf (ρ : Sabrina.ALC.OrientedRole) : Nat := (core.table.roles.findIdx? (· == ρ)).getD 0

-- Hash-consing: A, B, ∃r.B, A ⊓ B, C — `∃r.B` and `A`, `B` are interned once.
#guard core.table.concepts.size == 5
#guard core.tbox.size == 3
-- Told consequences: A ⊑ ∃r.B and C ⊑ ∃r.B; the conjunction goes to the trigger index.
#guard ix.told[idOf A]! == #[idOf (.some r B)]
#guard ix.told[idOf C]! == #[idOf (.some r B)]
#guard ix.conjTriggers[idOf A]! == #[(#[idOf B], idOf C)]
#guard ix.conjTriggers[idOf B]! == #[(#[idOf A], idOf C)]
-- Roles: r, s and their converses; r's super-roles include s; r⁻'s include s⁻.
#guard core.table.roles.size == 4
#guard ix.inverse[roleOf r]! == roleOf ("urn:t:r", true)
#guard ix.superRoles[roleOf r]!.contains (roleOf s)
#guard ix.superRoles[roleOf ("urn:t:r", true)]!.contains (roleOf ("urn:t:s", true))
#guard !(ix.superRoles[roleOf s]!.contains (roleOf r))

end SabrinaTests.InternedTests
