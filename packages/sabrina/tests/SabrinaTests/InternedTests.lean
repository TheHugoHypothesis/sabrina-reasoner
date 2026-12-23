import Sabrina.Frontend.Preprocess.Interned
import Proofs.Frontend.Preprocess.Interned

/-! Unit tests for the interned core representation. -/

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

/-! ### Chains, role characteristics, and ABox interning -/

private def indA : Sabrina.OWL2.Individual := .named "urn:t:a"
private def indB : Sabrina.OWL2.Individual := .named "urn:t:b"
private def tRole : Sabrina.ALC.OrientedRole := ("urn:t:t", false)
private def lit1 : Sabrina.OWL2.Literal := ⟨"1", "http://www.w3.org/2001/XMLSchema#integer"⟩

private def pRich : Problem :=
  { tbox := [⟨A, B⟩]
    rules := [(r, s)]
    chains := [⟨[r, s], "urn:t:t"⟩]
    chars := { reflexive := ["urn:t:r"], irreflexive := ["urn:t:s"],
               asymmetric := ["urn:t:t"], disjoint := [(r, tRole)] }
    classAssertions := [(indA, A)]
    objAssertions := [("urn:t:r", indA, indB)]
    negObjAssertions := [("urn:t:t", indB, indA)]
    sameInds := [(indA, indB)]
    diffInds := [(indB, indA)]
    dataAssertions := [("urn:t:dp", indA, lit1)]
    negDataAssertions := [("urn:t:dp", indB, lit1)] }

private def coreRich := CoreTBox.build pRich

#guard coreRich.chains.size == 1
#guard coreRich.chains[0]!.body.size == 2
#guard coreRich.reflexive.size == 1
#guard coreRich.irreflexive.size == 1
#guard coreRich.asymmetric.size == 1
#guard coreRich.disjoint.size == 1
#guard coreRich.classAssertions.size == 1
#guard coreRich.objAssertions.size == 1
#guard coreRich.negObjAssertions.size == 1
#guard coreRich.sameInds.size == 1
#guard coreRich.diffInds.size == 1
#guard coreRich.dataAssertions.size == 1
#guard coreRich.negDataAssertions.size == 1
#guard coreRich.table.roles[coreRich.chains[0]!.head]? == some tRole
#guard coreRich.table.roles[coreRich.reflexive[0]!]? == some r
#guard coreRich.table.concepts[coreRich.classAssertions[0]!.1]? == some (.nom indA true)
#guard coreRich.table.concepts[coreRich.classAssertions[0]!.2]? == some A
#guard coreRich.table.concepts[coreRich.dataAssertions[0]!.2]? == some (.dataValue "urn:t:dp" lit1 true)
#guard coreRich.table.concepts[coreRich.negDataAssertions[0]!.2]? == some (.dataValue "urn:t:dp" lit1 false)

end SabrinaTests.InternedTests
