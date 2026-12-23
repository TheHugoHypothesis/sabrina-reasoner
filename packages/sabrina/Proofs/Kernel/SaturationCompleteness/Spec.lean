import Sabrina.Kernel.SaturationCompleteness.Spec
import Proofs.Kernel.SatHelpers
import Proofs.Kernel.SatCheck

/-! Proofs about `Sabrina.Kernel.SaturationCompleteness.Spec`. -/

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

theorem flipRole_flip (r : Sabrina.ALC.OrientedRole) : flipRole (flipRole r) = r := by
  rcases r with ⟨_, _ | _⟩ <;> rfl

theorem RoleSubStar.trans {p : Problem} {r₁ r₂ r₃ : Sabrina.ALC.OrientedRole}
    (h12 : RoleSubStar p r₁ r₂) (h23 : RoleSubStar p r₂ r₃) : RoleSubStar p r₁ r₃ := by
  induction h23 with
  | refl => exact h12
  | step _ hmem ih => exact .step ih hmem
  | stepConv _ hmem ih => exact .stepConv ih hmem

theorem RoleSubStar.flip {p : Problem} {r₁ r₂ : Sabrina.ALC.OrientedRole}
    (h : RoleSubStar p r₁ r₂) : RoleSubStar p (flipRole r₁) (flipRole r₂) := by
  induction h with
  | refl => exact .refl _
  | step _ hmem ih => exact .stepConv ih (by simpa [flipRole_flip] using hmem)
  | stepConv _ hmem ih => exact .step ih hmem

theorem AffectedRole.flip {p : Problem} {r : Sabrina.ALC.OrientedRole}
    (h : AffectedRole p r) : AffectedRole p (flipRole r) := by
  obtain ⟨ch, hch, hsub | hsub⟩ := h
  · exact ⟨ch, hch, .inr hsub.flip⟩
  · exact ⟨ch, hch, .inl hsub.flip⟩

theorem AffectedRole.of_sub {p : Problem} {r₁ r₂ : Sabrina.ALC.OrientedRole}
    (h : AffectedRole p r₁) (hsub : RoleSubStar p r₁ r₂) : AffectedRole p r₂ := by
  obtain ⟨ch, hch, h1 | h1⟩ := h
  · exact ⟨ch, hch, .inl (h1.trans hsub)⟩
  · exact ⟨ch, hch, .inr (h1.trans hsub)⟩

theorem TableCanon.concept_inj {t : Table} (hc : TableCanon t) {a b : Nat}
    (ha : a < t.concepts.size) (hb : b < t.concepts.size)
    (heq : t.concepts.getD a .top = t.concepts.getD b .top) : a = b := by
  have ha' : t.concepts.getD a .top = t.concepts[a]'ha := by
    simp [Array.getD_eq_getD_getElem?, ha]
  have hb' : t.concepts.getD b .top = t.concepts[b]'hb := by
    simp [Array.getD_eq_getD_getElem?, hb]
  rw [ha', hb'] at heq
  have h1 := hc.lookupComplete a ha
  have h2 := hc.lookupComplete b hb
  rw [heq] at h1
  exact Option.some.inj (h1.symm.trans h2)

theorem TableCanon.role_inj {t : Table} (hc : TableCanon t) {a b : Nat}
    (ha : a < t.roles.size) (hb : b < t.roles.size)
    (heq : t.roles.getD a ("", false) = t.roles.getD b ("", false)) : a = b := by
  have ha' : t.roles.getD a ("", false) = t.roles[a]'ha := by
    simp [Array.getD_eq_getD_getElem?, ha]
  have hb' : t.roles.getD b ("", false) = t.roles[b]'hb := by
    simp [Array.getD_eq_getD_getElem?, hb]
  rw [ha', hb'] at heq
  have h1 := hc.lookupRoleComplete a ha
  have h2 := hc.lookupRoleComplete b hb
  rw [heq] at h1
  exact Option.some.inj (h1.symm.trans h2)

theorem superRoles_of_roleSubStar (c : CoreTBox p) (hcan : TableCanon c.table)
    {a b : Nat} (ha : a < c.table.roles.size) (hb : b < c.table.roles.size)
    (hsub : RoleSubStar p (c.role a) (c.role b)) :
    b ∈ (c.index.superRoles.getD a #[]).toList := by
  suffices h : ∀ r₁ r₂, RoleSubStar p r₁ r₂ →
      ∀ a b, a < c.table.roles.size → b < c.table.roles.size →
        c.role a = r₁ → c.role b = r₂ →
        b ∈ (c.index.superRoles.getD a #[]).toList by
    exact h _ _ hsub a b ha hb rfl rfl
  intro r₁ r₂ hsub
  induction hsub with
  | refl =>
    intro a b ha hb hra hrb
    have heq : a = b := hcan.role_inj ha hb (hra.trans hrb.symm)
    subst heq
    exact c.index_superRoles_refl ha
  | @step r₂' r₃' _ hmem ih =>
    intro a b ha hb hra hrb
    obtain ⟨e, heMem, he1, he2⟩ := c.rulesComplete _ hmem
    have h1lt : e.1 < c.table.roles.size := Table.lt_of_getElem? he1
    have h2lt : e.2 < c.table.roles.size := Table.lt_of_getElem? he2
    have h1eq : c.role e.1 = r₂' := c.role_eq_of_getElem? he1
    have h2eq : c.role e.2 = r₃' := c.role_eq_of_getElem? he2
    have hbe : e.2 = b := hcan.role_inj h2lt hb (h2eq.trans hrb.symm)
    subst hbe
    exact c.index_superRoles_trans ha (ih a e.1 ha h1lt hra h1eq) (c.index_superRoles_rule heMem).1
  | @stepConv r₂' r₃' _ hmem ih =>
    intro a b ha hb hra hrb
    obtain ⟨e, heMem, he1, he2⟩ := c.rulesComplete _ hmem
    have h1lt : e.1 < c.table.roles.size := Table.lt_of_getElem? he1
    have h2lt : e.2 < c.table.roles.size := Table.lt_of_getElem? he2
    have hinv1 := c.index_inverse_sound h1lt
    have hinv2 := c.index_inverse_sound h2lt
    have h1eq : c.role e.1 = flipRole r₂' := c.role_eq_of_getElem? he1
    have h2eq : c.role e.2 = flipRole r₃' := c.role_eq_of_getElem? he2
    have h1role : c.role (c.index.inverse.getD e.1 e.1) = r₂' := by
      have := hinv1.2
      change c.role (c.index.inverse.getD e.1 e.1) = flipRole (c.role e.1) at this
      rw [this, h1eq, flipRole_flip]
    have h2role : c.role (c.index.inverse.getD e.2 e.2) = r₃' := by
      have := hinv2.2
      change c.role (c.index.inverse.getD e.2 e.2) = flipRole (c.role e.2) at this
      rw [this, h2eq, flipRole_flip]
    have hbe : c.index.inverse.getD e.2 e.2 = b := hcan.role_inj hinv2.1 hb (h2role.trans hrb.symm)
    rw [← hbe]
    exact c.index_superRoles_trans ha (ih a _ ha hinv1.1 hra h1role) (c.index_superRoles_rule heMem).2

/-- A node without active predecessors satisfies the root condition (`PredSome` / `PredMin` need an
    active parent). -/
theorem rootSomeOk_of_noActiveInn {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀)
    (hno : ∀ ρ' u, (ρ', u) ∈ (st.inn.getD v₀ #[]).toList → ¬ ActiveNode st crit u) :
    RootSomeOk c st crit v₀ := by
  refine ⟨fun j hj ρ f hnd => ?_, fun j hj n ρ f hnd hn => ?_⟩
  · rcases hcl.someClosed v₀ hv₀ j hj ρ f hnd with hA | hB | ⟨_, ⟨ρ', u, hin, hu⟩, _⟩
    · exact .inl hA
    · exact .inr hB
    · exact absurd hu (hno ρ' u hin)
  · rcases hcl.minClosed v₀ hv₀ j hj n ρ f hnd hn with hold | ⟨⟨_, ⟨ρ', u, hin, hu⟩, _⟩, _⟩
    · exact hold
    · exact absurd hu (hno ρ' u hin)

end Sabrina.OWL2.SatGraph.Verification
