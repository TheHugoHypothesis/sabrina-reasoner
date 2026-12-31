import Sabrina.Kernel.SaturationCompleteness.ClosedRel
import Proofs.Kernel.SaturationCompleteness.UnravelDomain

/-! Proofs about `Sabrina.Kernel.SaturationCompleteness.ClosedRel`. -/

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

private theorem flipWord_length (w : List Sabrina.ALC.OrientedRole) :
    (RoleChains.TransitivePaths.flipWord w).length = w.length := by
  simp [RoleChains.TransitivePaths.flipWord]

private theorem flipWord_flipWord (w : List Sabrina.ALC.OrientedRole) :
    RoleChains.TransitivePaths.flipWord (RoleChains.TransitivePaths.flipWord w) = w := by
  unfold RoleChains.TransitivePaths.flipWord
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have hcomp : Sabrina.ALC.converse ∘ Sabrina.ALC.converse = id := by
    funext r; rcases r with ⟨_, _ | _⟩ <;> rfl
  simp [hcomp]

private theorem mem_flipWord {w : List Sabrina.ALC.OrientedRole} {r : Sabrina.ALC.OrientedRole} :
    r ∈ RoleChains.TransitivePaths.flipWord w ↔ flipRole r ∈ w := by
  simp only [RoleChains.TransitivePaths.flipWord, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have : flipRole (Sabrina.ALC.converse a) = a := flipRole_flip a
    rwa [this]
  · intro h
    exact ⟨flipRole r, h, flipRole_flip r⟩

private theorem flipWord_cons (r : Sabrina.ALC.OrientedRole) (rs : List Sabrina.ALC.OrientedRole) :
    RoleChains.TransitivePaths.flipWord (r :: rs) =
      RoleChains.TransitivePaths.flipWord rs ++ [flipRole r] := by
  simp [RoleChains.TransitivePaths.flipWord, Sabrina.ALC.converse]

private theorem relPath_mono {α : Type} {R₁ R₂ : Sabrina.ALC.OrientedRole → α → α → Prop}
    (hmono : ∀ r x y, R₁ r x y → R₂ r x y) :
    ∀ {w x y}, relPath R₁ w x y → relPath R₂ w x y
  | [], _, _, h => h
  | _ :: _, _, _, ⟨z, hz, hrest⟩ => ⟨z, hmono _ _ _ hz, relPath_mono hmono hrest⟩

private theorem relPath_append {α : Type} {R : Sabrina.ALC.OrientedRole → α → α → Prop} :
    ∀ {w₁ w₂ x y z}, relPath R w₁ x y → relPath R w₂ y z → relPath R (w₁ ++ w₂) x z
  | [], _, _, _, _, rfl, h2 => h2
  | _ :: _, _, _, _, _, ⟨u, hu, hrest⟩, h2 => ⟨u, hu, relPath_append hrest h2⟩

private theorem relPath_flip {α : Type} {R : Sabrina.ALC.OrientedRole → α → α → Prop}
    (hsym : ∀ r x y, R r x y → R (flipRole r) y x) :
    ∀ {w x y}, relPath R w x y → relPath R (RoleChains.TransitivePaths.flipWord w) y x
  | [], _, _, rfl => rfl
  | r :: rs, _, _, ⟨z, hz, hrest⟩ => by
    rw [flipWord_cons]
    exact relPath_append (relPath_flip hsym hrest) ⟨_, hsym r _ _ hz, rfl⟩

private theorem relPath_exists_step_bound {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} :
    ∀ {w x y}, relPath (ClosedRel c st crit v₀ hcl) w x y →
      ∃ N, relPath (ClosedRelStep c st crit v₀ hcl N) w x y := by
  have hstepMono : ∀ {m n r x y}, m ≤ n →
      ClosedRelStep c st crit v₀ hcl m r x y → ClosedRelStep c st crit v₀ hcl n r x y := by
    intro m n r x y hle h
    induction hle with
    | refl => exact h
    | step _ ih => exact .inl ih
  intro w
  induction w with
  | nil => intro x y h; exact ⟨0, h⟩
  | cons r rs ih =>
    intro x y ⟨z, ⟨n₁, h1⟩, hrest⟩
    obtain ⟨n₂, h2⟩ := ih hrest
    refine ⟨max n₁ n₂, z, hstepMono (Nat.le_max_left ..) h1, ?_⟩
    exact relPath_mono (fun _ _ _ h => hstepMono (Nat.le_max_right ..) h) h2

theorem ClosedRel.base {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {r x y}
    (h : rawRel c st crit v₀ hcl r x y) : ClosedRel c st crit v₀ hcl r x y :=
  ⟨0, h⟩

theorem ClosedRel.symm {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {r x y}
    (h : ClosedRel c st crit v₀ hcl r x y) : ClosedRel c st crit v₀ hcl (flipRole r) y x := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, .inr (.inl (by simpa [flipRole_flip] using hn))⟩

theorem ClosedRel.symm_iff {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {r x y} :
    ClosedRel c st crit v₀ hcl r x y ↔ ClosedRel c st crit v₀ hcl (flipRole r) y x :=
  ⟨ClosedRel.symm, fun h => by simpa [flipRole_flip] using h.symm⟩

theorem ClosedRel.rule {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {r₁ r₂ x y}
    (hmem : (r₁, r₂) ∈ p.rules) (h : ClosedRel c st crit v₀ hcl r₁ x y) :
    ClosedRel c st crit v₀ hcl r₂ x y := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, .inr (.inr (.inl ⟨r₁, hmem, hn⟩))⟩

theorem ClosedRel.chain {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {ch x y}
    (hmem : ch ∈ p.chains) (hp : relPath (ClosedRel c st crit v₀ hcl) ch.body x y) :
    ClosedRel c st crit v₀ hcl (ch.head, false) x y := by
  obtain ⟨N, hN⟩ := relPath_exists_step_bound hp
  exact ⟨N + 1, .inr (.inr (.inr ⟨ch, hmem, rfl, hN⟩))⟩

theorem ClosedRel.of_roleSubStar {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {r₁ r₂ x y}
    (hsub : RoleSubStar p r₁ r₂) (h : ClosedRel c st crit v₀ hcl r₁ x y) :
    ClosedRel c st crit v₀ hcl r₂ x y := by
  induction hsub with
  | refl => exact h
  | step _ hmem ih => exact .rule hmem ih
  | stepConv _ hmem ih =>
    have h1 := ClosedRel.rule hmem ih.symm
    simpa [flipRole_flip] using h1.symm

theorem rawRel_symm {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {r : Sabrina.ALC.OrientedRole}
    {x y : UnravelObj c st crit v₀ hcl}
    (h : rawRel c st crit v₀ hcl r x y) :
    rawRel c st crit v₀ hcl (flipRole r) y x := by
  rcases h with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g, k, w, hy, e, he, hg, hk, hcr⟩ |
    ⟨g, k, u, hx, e, he, hg, hk, hcr⟩ | ⟨rnom, hy, e, he, hnom, hcr⟩ |
    ⟨rnom, hx, e, he, hnom, hcr⟩
  · left
    refine ⟨rfl, c.index.inverse.getD ρ ρ, hcl.loopsInvClosed _ x.2.active ρ hρ, ?_⟩
    have hinv := (c.index_inverse_sound (hcl.loopsWf _ x.2.active ρ hρ)).2
    change c.role (c.index.inverse.getD ρ ρ) = flipRole (c.role ρ) at hinv
    rw [hinv, hcr]
  · right; right; left
    exact ⟨g, k, w, hy, e, he, hg, hk, by rw [flipRole_flip, hcr]⟩
  · right; left
    exact ⟨g, k, u, hx, e, he, hg, hk, hcr⟩
  · right; right; right; right
    exact ⟨rnom, hy, e, he, hnom, by rw [flipRole_flip, hcr]⟩
  · right; right; right; left
    exact ⟨rnom, hx, e, he, hnom, hcr⟩

theorem holdsOriented_unravel_iff {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀)
    {r : Sabrina.ALC.OrientedRole} (hcore : isCoreObjPropIRI r.1 = true)
    (x y : UnravelObj c st crit v₀ hcl) :
    holdsOriented (unravelInterp c st crit v₀ hcl hv₀) r x y ↔
      ClosedRel c st crit v₀ hcl r x y := by
  have ⟨hnt, hnb⟩ : r.1 ≠ topObjectProperty ∧ r.1 ≠ bottomObjectProperty := by
    unfold isCoreObjPropIRI at hcore
    simp only [Bool.and_eq_true, bne_iff_ne] at hcore
    exact hcore
  rcases r with ⟨name, _ | _⟩
  · simp [holdsOriented, unravelInterp, hnt, hnb]
  · simp only [holdsOriented, unravelInterp, hnt, hnb, ↓reduceIte]
    exact ClosedRel.symm_iff

theorem closedRel_of_not_affected {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {r : Sabrina.ALC.OrientedRole}
    (hna : ¬ AffectedRole p r) {x y : UnravelObj c st crit v₀ hcl}
    (h : ClosedRel c st crit v₀ hcl r x y) :
    ∃ r₀, rawRel c st crit v₀ hcl r₀ x y ∧ RoleSubStar p r₀ r := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing r x y with
  | zero => exact ⟨r, hn, .refl r⟩
  | succ n ih =>
    rcases hn with h1 | h2 | ⟨r₁, hmem, h3⟩ | ⟨ch, hch, rfl, _⟩
    · exact ih hna h1
    · have hna' : ¬ AffectedRole p (flipRole r) := fun ha => hna (by simpa [flipRole_flip] using ha.flip)
      obtain ⟨r₀, hraw, hsub⟩ := ih hna' h2
      exact ⟨flipRole r₀, rawRel_symm hraw, by simpa [flipRole_flip] using hsub.flip⟩
    · have hna₁ : ¬ AffectedRole p r₁ := fun ha => hna (ha.of_sub (.step (.refl _) hmem))
      obtain ⟨r₀, hraw, hsub⟩ := ih hna₁ h3
      exact ⟨r₀, hraw, .step hsub hmem⟩
    · exact absurd ⟨ch, hch, .inl (.refl _)⟩ hna

theorem closedRel_has_raw_step {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {r : Sabrina.ALC.OrientedRole} {x y : UnravelObj c st crit v₀ hcl}
    (h : ClosedRel c st crit v₀ hcl r x y) :
    ∃ r' z, rawRel c st crit v₀ hcl r' x z := by
  suffices hall : ∀ n r x y, ClosedRelStep c st crit v₀ hcl n r x y →
      (∃ r' z, rawRel c st crit v₀ hcl r' x z) ∧ (∃ r' z, rawRel c st crit v₀ hcl r' y z) by
    obtain ⟨n, hn⟩ := h
    exact (hall n r x y hn).1
  intro n
  induction n with
  | zero =>
    intro r x y hraw
    exact ⟨⟨r, y, hraw⟩, ⟨flipRole r, x, rawRel_symm hraw⟩⟩
  | succ n ih =>
    intro r x y hstep
    rcases hstep with h1 | h2 | ⟨r₁, _, h3⟩ | ⟨ch, hch, _, hpath⟩
    · exact ih _ _ _ h1
    · exact ⟨(ih _ _ _ h2).2, (ih _ _ _ h2).1⟩
    · exact ih _ _ _ h3
    · have hlen := hcore.chainsGe2 ch hch
      cases hbody : ch.body with
      | nil => rw [hbody] at hlen; simp at hlen
      | cons a rest =>
        rw [hbody] at hpath
        obtain ⟨z, hz, hrest⟩ := hpath
        refine ⟨(ih a x z hz).1, ?_⟩
        -- Also get raw step from `y` by walking to the last step of `rest`
        have hlast : ∀ (w : List Sabrina.ALC.OrientedRole) (u v : UnravelObj c st crit v₀ hcl),
            w ≠ [] → relPath (ClosedRelStep c st crit v₀ hcl n) w u v →
            ∃ r' z', rawRel c st crit v₀ hcl r' v z' := by
          intro w
          induction w with
          | nil => intro _ _ hne; exact absurd rfl hne
          | cons b bs ihbs =>
            intro u v _ ⟨w₁, hw₁, hbs⟩
            cases bs with
            | nil =>
              cases hbs
              exact (ih b u v hw₁).2
            | cons b' bs' => exact ihbs w₁ v (by simp) hbs
        exact hlast (a :: rest) x y (by simp) ⟨z, hz, hrest⟩

theorem rawRel_child_target_eq {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x y : UnravelObj c st crit v₀ hcl} {g k w : Nat}
    (hy : y.val = .child x.val g k w)
    {e : WitnessEdge} (he : e ∈ (st.out.getD (objProj x) #[]).toList) (hg : e.group = g) :
    e.target = objProj y := by
  have hyVal := y.2
  rw [hy] at hyVal
  cases hyVal with
  | child _ _ hedge =>
    obtain ⟨e₀, he₀, hg₀, ht₀, _⟩ := hedge
    have heq := hcl.groupTargetEq _ x.2.active e he e₀ he₀ (hg.trans hg₀.symm)
    simp only [objProj, hy, rawProj]
    exact heq.trans ht₀

theorem rawRel_no_incident_false {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x y : UnravelObj c st crit v₀ hcl} {r : Sabrina.ALC.OrientedRole}
    (hempty : ∀ w, ActiveNode st crit w →
      (∀ k, k ∈ st.labels.getD w {} ↔ k ∈ st.labels.getD (objProj x) {}) →
      st.out.getD w #[] = #[] ∧ st.inn.getD w #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD w {})
    (hraw : rawRel c st crit v₀ hcl r x y) : False := by
  have hx0 := hempty (objProj x) x.2.active (fun _ => Iff.rfl)
  rcases hraw with ⟨rfl, ρ, hρ, _⟩ | ⟨g, k, w, _, e, he, _, _, _⟩ |
    ⟨g, k, u, hx, e, he, hg, _, _⟩ | ⟨rnom, _, e, he, _, _⟩ |
    ⟨rnom, hx, e, he, ⟨hnom, hcanon⟩, _⟩
  · exact hx0.2.2 ρ hρ
  · rw [hx0.1] at he; simp at he
  · have ht := rawRel_child_target_eq (x := y) (y := x) hx he hg
    have hinn := (hcl.outWf _ y.2.active e he).2.2.2.1
    rw [ht, hx0.2.1] at hinn; simp at hinn
  · rw [hx0.1] at he; simp at he
  · have hwAct := hcl.activeOut _ y.2.active e he
    have hsp := nomCanon_spec c hcl hwAct hnom
    have hlabEq : ∀ k, k ∈ st.labels.getD e.target {} ↔ k ∈ st.labels.getD (objProj x) {} := by
      intro k
      have h1 := hsp.2.2 k
      simp only [objProj, hx, rawProj, ← hcanon]
      exact h1
    have hwEmpty := hempty e.target hwAct hlabEq
    have hinn := (hcl.outWf _ y.2.active e he).2.2.2.1
    rw [hwEmpty.2.1] at hinn; simp at hinn

private theorem rawRel_to_graphStep {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x y : UnravelObj c st crit v₀ hcl} {r : Sabrina.ALC.OrientedRole}
    (hnoX : ¬ hasPosNom c st (objProj x))
    (hraw : rawRel c st crit v₀ hcl r x y) :
    (∃ fwd ρ, GraphStep c st (objProj x) fwd ρ (objProj y) ∧ c.role ρ = r) ∨
    (∃ ρ w, GraphStep c st (objProj x) true ρ w ∧ hasPosNom c st w ∧ c.role ρ = r) := by
  rcases hraw with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g, k, w, hy, e, he, hg, _, hcr⟩ |
    ⟨g, k, u, hx, e, he, hg, _, hcr⟩ | ⟨rnom, hy, e, he, ⟨hnom, _⟩, hcr⟩ |
    ⟨rnom, hx, _, _, _, _⟩
  · exact .inl ⟨false, ρ, .inr (.inr ⟨rfl, rfl, hρ⟩), hcr⟩
  · have ht := rawRel_child_target_eq hy he hg
    exact .inl ⟨true, e.role, .inl ⟨rfl, e, he, rfl, ht⟩, hcr⟩
  · have ht := rawRel_child_target_eq (x := y) (y := x) hx he hg
    have hwf := hcl.outWf _ y.2.active e he
    have hinn := hwf.2.2.2.1
    rw [ht] at hinn
    have hinv := (c.index_inverse_sound hwf.2.1).2
    refine .inl ⟨false, c.index.inverse.getD e.role e.role, .inr (.inl ⟨rfl, e.role, hinn, rfl⟩), ?_⟩
    change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at hinv
    rw [hinv, hcr, flipRole_flip]
  · exact .inr ⟨e.role, e.target, .inl ⟨rfl, e, he, rfl, rfl⟩, hnom, hcr⟩
  · exact absurd ((x.2.hasPosNom_iff).mpr ⟨rnom, hx⟩) hnoX

private theorem labeledAlternative_of_mem {t : Table} {lab : Std.HashSet Nat} {fuel k : Nat}
    (hk : k ∈ lab) : labeledAlternative t lab fuel k = true := by
  cases fuel with
  | zero => exact Std.HashSet.contains_iff_mem.mpr hk
  | succ f =>
    unfold labeledAlternative
    rw [Std.HashSet.contains_iff_mem.mpr hk]; rfl

private theorem labeledAlternative_eq_of_mem_iff {t : Table} {s₁ s₂ : Std.HashSet Nat}
    (hiff : ∀ k, k ∈ s₁ ↔ k ∈ s₂) :
    ∀ fuel k, labeledAlternative t s₁ fuel k = labeledAlternative t s₂ fuel k := by
  intro fuel
  induction fuel with
  | zero =>
    intro k; unfold labeledAlternative
    exact Bool.eq_iff_iff.mpr (by rw [Std.HashSet.contains_iff_mem, Std.HashSet.contains_iff_mem]; exact hiff k)
  | succ f ih =>
    intro k; unfold labeledAlternative
    have hc : s₁.contains k = s₂.contains k :=
      Bool.eq_iff_iff.mpr (by rw [Std.HashSet.contains_iff_mem, Std.HashSet.contains_iff_mem]; exact hiff k)
    rw [hc]
    cases t.nodes[k]? with
    | some nd =>
      cases nd with
      | disj l r => simp only [ih l, ih r]
      | _ => rfl
    | none => rfl

private theorem all_of_rawRel_roleSubStar {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {x y : UnravelObj c st crit v₀ hcl} {j ρ' g : Nat}
    (hj : j ∈ st.labels.getD (objProj x) {})
    (hnd : c.table.nodes.getD j .top = .all ρ' g)
    {r₀ : Sabrina.ALC.OrientedRole}
    (hraw : rawRel c st crit v₀ hcl r₀ x y)
    (hsub : RoleSubStar p r₀ (c.role ρ')) :
    labeledAlternative c.table (st.labels.getD (objProj y) {}) c.table.nodes.size g = true := by
  have hρ'lt : ρ' < c.table.roles.size := by
    have hjlt := hcl.labelInBounds _ x.2.active j hj
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
    have hget : c.table.nodes[j] = .all ρ' g := by
      simpa [Array.getD_eq_getD_getElem?, hjN] using hnd
    rw [hget] at hok
    obtain ⟨_, rr, _, hrr, _, _⟩ := hok
    exact Table.lt_of_getElem? hrr
  rcases hraw with ⟨rfl, ρ, hρ, hcr⟩ | ⟨grp, k, w, hy, e, he, hg, _, hcr⟩ |
    ⟨grp, k, u, hx, e, he, hg, _, hcr⟩ | ⟨rnom, hy, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
    ⟨rnom, hx, e, he, ⟨hnom, hcanon⟩, hcr⟩
  · have hρlt := hcl.loopsWf _ x.2.active ρ hρ
    have hsup := superRoles_of_roleSubStar c hcore.canon hρlt hρ'lt (hcr.symm ▸ hsub)
    exact labeledAlternative_of_mem
      (hcl.allClosedLoop _ x.2.active j hj ρ' g hnd (hcl.loopsUpClosed _ x.2.active ρ hρ ρ' hsup))
  · have ht := rawRel_child_target_eq hy he hg
    have hwf := hcl.outWf _ x.2.active e he
    have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρ'lt (hcr.symm ▸ hsub)
    have hmem := hcl.allClosedOut _ x.2.active j hj ρ' g hnd e he hsup
    rwa [ht] at hmem
  · have ht := rawRel_child_target_eq (x := y) (y := x) hx he hg
    have hwf := hcl.outWf _ y.2.active e he
    have hinn := hwf.2.2.2.1
    rw [ht] at hinn
    have hinv := c.index_inverse_sound hwf.2.1
    have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
      have h2 := hinv.2
      change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
      rw [h2, hcr, flipRole_flip]
    have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρ'lt (hinvRole.symm ▸ hsub)
    exact labeledAlternative_of_mem (hcl.allClosedInn _ x.2.active j hj ρ' g hnd e.role (objProj y) hinn hsup)
  · have hwf := hcl.outWf _ x.2.active e he
    have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρ'lt (hcr.symm ▸ hsub)
    have hmem := hcl.allClosedOut _ x.2.active j hj ρ' g hnd e he hsup
    have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnom
    simp only [objProj, hy, rawProj, ← hcanon]
    rw [← labeledAlternative_eq_of_mem_iff hsp.2.2]
    exact hmem
  · have hwAct := hcl.activeOut _ y.2.active e he
    have hwf := hcl.outWf _ y.2.active e he
    have hsp := nomCanon_spec c hcl hwAct hnom
    have hjW : j ∈ st.labels.getD e.target {} := by
      simp only [objProj, hx, rawProj, ← hcanon] at hj
      exact (hsp.2.2 j).mpr hj
    have hinv := c.index_inverse_sound hwf.2.1
    have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
      have h2 := hinv.2
      change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
      rw [h2, hcr, flipRole_flip]
    have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρ'lt (hinvRole.symm ▸ hsub)
    exact labeledAlternative_of_mem (hcl.allClosedInn _ hwAct j hjW ρ' g hnd e.role (objProj y) hwf.2.2.2.1 hsup)

private theorem closedRel_of_trans_only {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {ch : RoleChains.Chain}
    (hbody : ch.body = [(ch.head, false), (ch.head, false)])
    (huniq : ∀ ch' ∈ p.chains, ch' ≠ ch →
      ¬ RoleSubStar p (ch'.head, false) (ch.head, false) ∧
      ¬ RoleSubStar p (ch'.head, true) (ch.head, false)) :
    ∀ n (b : Bool) r x y,
      RoleSubStar p r (ch.head, b) →
      ClosedRelStep c st crit v₀ hcl n r x y →
      (∃ r₀, rawRel c st crit v₀ hcl r₀ x y ∧ RoleSubStar p r₀ r) ∨
      (∃ w : List Sabrina.ALC.OrientedRole, w.length ≥ 2 ∧
        (∀ r' ∈ w, RoleSubStar p r' (ch.head, b)) ∧
        relPath (rawRel c st crit v₀ hcl) w x y) := by
  intro n
  induction n with
  | zero =>
    intro b r x y _ hraw
    exact .inl ⟨r, hraw, .refl r⟩
  | succ n ih =>
    intro b r x y hsub hstep
    rcases hstep with h1 | h2 | ⟨r₁, hmem, h3⟩ | ⟨ch', hch', rfl, hpath⟩
    · exact ih b r x y hsub h1
    · have hsub' : RoleSubStar p (flipRole r) (ch.head, !b) := hsub.flip
      rcases ih (!b) (flipRole r) y x hsub' h2 with ⟨r₀, hraw, hs⟩ | ⟨w, hlen, hw, hp⟩
      · exact .inl ⟨flipRole r₀, rawRel_symm hraw, by simpa [flipRole_flip] using hs.flip⟩
      · refine .inr ⟨RoleChains.TransitivePaths.flipWord w, by rw [flipWord_length]; exact hlen, ?_,
          relPath_flip (fun _ _ _ => rawRel_symm) hp⟩
        intro r' hr'
        have hf := hw (flipRole r') (mem_flipWord.mp hr')
        have := hf.flip
        simpa [flipRole, flipRole_flip] using this
    · have hsub₁ : RoleSubStar p r₁ (ch.head, b) :=
        (RoleSubStar.step (.refl r₁) hmem).trans hsub
      rcases ih b r₁ x y hsub₁ h3 with ⟨r₀, hraw, hs⟩ | ⟨w, hlen, hw, hp⟩
      · exact .inl ⟨r₀, hraw, .step hs hmem⟩
      · exact .inr ⟨w, hlen, hw, hp⟩
    · have heq : ch' = ch := Classical.byContradiction fun hne => by
        have hu := huniq ch' hch' hne
        cases b with
        | false => exact hu.1 hsub
        | true =>
          have hf := hsub.flip
          exact hu.2 (by simpa [flipRole] using hf)
      subst heq
      rw [hbody] at hpath
      obtain ⟨z, hxz, z₂, hzy, rfl⟩ := hpath
      have h1 := ih b (ch'.head, false) x z hsub hxz
      have h2 := ih b (ch'.head, false) z z₂ hsub hzy
      have toPath : ∀ {u v : UnravelObj c st crit v₀ hcl},
          ((∃ r₀, rawRel c st crit v₀ hcl r₀ u v ∧ RoleSubStar p r₀ (ch'.head, false)) ∨
           (∃ w : List Sabrina.ALC.OrientedRole, w.length ≥ 2 ∧
             (∀ r' ∈ w, RoleSubStar p r' (ch'.head, b)) ∧
             relPath (rawRel c st crit v₀ hcl) w u v)) →
          ∃ w : List Sabrina.ALC.OrientedRole, w.length ≥ 1 ∧
            (∀ r' ∈ w, RoleSubStar p r' (ch'.head, b)) ∧
            relPath (rawRel c st crit v₀ hcl) w u v := by
        intro u v h
        rcases h with ⟨r₀, hraw, hs⟩ | ⟨w, hlen, hw, hp⟩
        · exact ⟨[r₀], by simp, fun r' hr' => by cases List.mem_singleton.mp hr'; exact hs.trans hsub,
            ⟨v, hraw, rfl⟩⟩
        · exact ⟨w, by omega, hw, hp⟩
      obtain ⟨w₁, hl₁, hw₁, hp₁⟩ := toPath h1
      obtain ⟨w₂, hl₂, hw₂, hp₂⟩ := toPath h2
      refine .inr ⟨w₁ ++ w₂, by simp; omega, ?_, relPath_append hp₁ hp₂⟩
      intro r' hr'
      rcases List.mem_append.mp hr' with hm | hm
      · exact hw₁ r' hm
      · exact hw₂ r' hm

private theorem closedRel_decomp {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hnc : NonComposedChains p) :
    ∀ n r x y, ClosedRelStep c st crit v₀ hcl n r x y →
      (∃ r₀, rawRel c st crit v₀ hcl r₀ x y ∧ RoleSubStar p r₀ r) ∨
      (∃ ch ∈ p.chains, ∃ b : Bool, RoleSubStar p (ch.head, b) r ∧
        ((ch.body = [(ch.head, false), (ch.head, false)] ∧
          ∃ w : List Sabrina.ALC.OrientedRole, w.length ≥ 2 ∧
            (∀ r' ∈ w, RoleSubStar p r' (ch.head, b)) ∧
            relPath (rawRel c st crit v₀ hcl) w x y) ∨
         ((∀ a ∈ ch.body, ¬ AffectedRole p a) ∧
          relPath (fun a u v => ∃ r₀, rawRel c st crit v₀ hcl r₀ u v ∧ RoleSubStar p r₀ a)
            (if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body) x y))) := by
  intro n
  induction n with
  | zero => intro r x y hraw; exact .inl ⟨r, hraw, .refl r⟩
  | succ n ih =>
    intro r x y hstep
    rcases hstep with h1 | h2 | ⟨r₁, hmem, h3⟩ | ⟨ch, hch, rfl, hpath⟩
    · exact ih r x y h1
    · rcases ih (flipRole r) y x h2 with ⟨r₀, hraw, hs⟩ | ⟨ch, hch, b, hsub, hcase⟩
      · exact .inl ⟨flipRole r₀, rawRel_symm hraw, by simpa [flipRole_flip] using hs.flip⟩
      · refine .inr ⟨ch, hch, !b, by simpa [flipRole, flipRole_flip] using hsub.flip, ?_⟩
        rcases hcase with ⟨hbody, w, hlen, hw, hp⟩ | ⟨hna, hp⟩
        · refine .inl ⟨hbody, RoleChains.TransitivePaths.flipWord w,
            by rw [flipWord_length]; exact hlen, ?_, relPath_flip (fun _ _ _ => rawRel_symm) hp⟩
          intro r' hr'
          have hf := hw (flipRole r') (mem_flipWord.mp hr')
          simpa [flipRole, flipRole_flip] using hf.flip
        · refine .inr ⟨hna, ?_⟩
          have hsym : ∀ a u v,
              (∃ r₀, rawRel c st crit v₀ hcl r₀ u v ∧ RoleSubStar p r₀ a) →
              (∃ r₀, rawRel c st crit v₀ hcl r₀ v u ∧ RoleSubStar p r₀ (flipRole a)) := by
            rintro a u v ⟨r₀, hraw, hs⟩
            exact ⟨flipRole r₀, rawRel_symm hraw, hs.flip⟩
          have hfp := relPath_flip hsym hp
          cases b <;> simpa [flipWord_flipWord] using hfp
    · rcases ih r₁ x y h3 with ⟨r₀, hraw, hs⟩ | ⟨ch, hch, b, hsub, hcase⟩
      · exact .inl ⟨r₀, hraw, .step hs hmem⟩
      · exact .inr ⟨ch, hch, b, .step hsub hmem, hcase⟩
    · refine .inr ⟨ch, hch, false, .refl _, ?_⟩
      rcases hnc ch hch with ⟨hbody, huniq⟩ | hna
      · rw [hbody] at hpath
        obtain ⟨z, hxz, z₂, hzy, rfl⟩ := hpath
        have h1 := closedRel_of_trans_only hbody huniq n false (ch.head, false) x z (.refl _) hxz
        have h2 := closedRel_of_trans_only hbody huniq n false (ch.head, false) z z₂ (.refl _) hzy
        have toPath : ∀ {u v : UnravelObj c st crit v₀ hcl},
            ((∃ r₀, rawRel c st crit v₀ hcl r₀ u v ∧ RoleSubStar p r₀ (ch.head, false)) ∨
             (∃ w : List Sabrina.ALC.OrientedRole, w.length ≥ 2 ∧
               (∀ r' ∈ w, RoleSubStar p r' (ch.head, false)) ∧
               relPath (rawRel c st crit v₀ hcl) w u v)) →
            ∃ w : List Sabrina.ALC.OrientedRole, w.length ≥ 1 ∧
              (∀ r' ∈ w, RoleSubStar p r' (ch.head, false)) ∧
              relPath (rawRel c st crit v₀ hcl) w u v := by
          intro u v h
          rcases h with ⟨r₀, hraw, hs⟩ | ⟨w, hlen, hw, hp⟩
          · exact ⟨[r₀], by simp, fun r' hr' => by cases List.mem_singleton.mp hr'; exact hs,
              ⟨v, hraw, rfl⟩⟩
          · exact ⟨w, by omega, hw, hp⟩
        obtain ⟨w₁, hl₁, hw₁, hp₁⟩ := toPath h1
        obtain ⟨w₂, hl₂, hw₂, hp₂⟩ := toPath h2
        refine .inl ⟨hbody, w₁ ++ w₂, by simp; omega, ?_, relPath_append hp₁ hp₂⟩
        intro r' hr'
        rcases List.mem_append.mp hr' with hm | hm
        · exact hw₁ r' hm
        · exact hw₂ r' hm
      · refine .inr ⟨hna, ?_⟩
        have hlift : ∀ (w : List Sabrina.ALC.OrientedRole) (u v : UnravelObj c st crit v₀ hcl),
            (∀ a ∈ w, ¬ AffectedRole p a) →
            relPath (ClosedRelStep c st crit v₀ hcl n) w u v →
            relPath (fun a u v => ∃ r₀, rawRel c st crit v₀ hcl r₀ u v ∧ RoleSubStar p r₀ a) w u v := by
          intro w
          induction w with
          | nil => intro _ _ _ h; exact h
          | cons a rest ihw =>
            intro u v hnaW ⟨z, hz, hrest⟩
            exact ⟨z, closedRel_of_not_affected (hnaW a (List.mem_cons_self ..)) ⟨n, hz⟩,
              ihw z v (fun a' ha' => hnaW a' (List.mem_cons_of_mem _ ha')) hrest⟩
        exact hlift ch.body x y hna hpath

private theorem rawIdPath_append {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {u v : List Nat} {x y z : UnravelObj c st crit v₀ hcl}
    (hu : rawIdPath c st crit v₀ hcl u x y) (hv : rawIdPath c st crit v₀ hcl v y z) :
    rawIdPath c st crit v₀ hcl (u ++ v) x z := by
  induction u generalizing x with
  | nil => cases hu; exact hv
  | cons a rest ih =>
    obtain ⟨w, halt, hraw, hrest⟩ := hu
    exact ⟨w, halt, hraw, ih hrest⟩

/-- Fundamental automaton completeness lemma for `ClosedRel`: under a certified `RoleAuto`,
    every `ClosedRel (c.role ρ) x y` is witnessed by a nonempty raw-edge path accepted from
    `auto.init[ρ]`. -/
private theorem closedRel_to_autoWord {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c) {auto : RoleAuto}
    (hcert : RoleAutoCert c auto) {ρ : Nat} (hρ : ρ < c.table.roles.size)
    {x y : UnravelObj c st crit v₀ hcl} (hrel : ClosedRel c st crit v₀ hcl (c.role ρ) x y) :
    ∃ w : List Nat, w ≠ [] ∧ AutoWord auto (auto.init.getD ρ 0) w ∧
      rawIdPath c st crit v₀ hcl w x y := by
  have hmain : ∀ n r x y, ClosedRelStep c st crit v₀ hcl n r x y →
      (∀ ir, ir < c.table.roles.size → c.role ir = r →
        ∃ w, w ≠ [] ∧ AutoWord auto (auto.init.getD ir 0) w ∧ rawIdPath c st crit v₀ hcl w x y) ∧
      (∀ ir', ir' < c.table.roles.size → c.role ir' = flipRole r →
        ∃ w, w ≠ [] ∧ AutoWord auto (auto.init.getD ir' 0) w ∧ rawIdPath c st crit v₀ hcl w y x) := by
    intro n
    induction n with
    | zero =>
      intro r x y hraw
      refine ⟨fun ir hir hcr => ?_, fun ir' hir' hcr' => ?_⟩
      · exact ⟨[ir], by simp, hcert.single ir hir, ⟨y, hir, hcr.symm ▸ hraw, rfl⟩⟩
      · exact ⟨[ir'], by simp, hcert.single ir' hir', ⟨x, hir', hcr'.symm ▸ rawRel_symm hraw, rfl⟩⟩
    | succ n ih =>
      intro r x y hstep
      rcases hstep with h1 | h2 | ⟨r₁, hmem, h3⟩ | ⟨ch, hch, rfl, hpath⟩
      · exact ih r x y h1
      · have ⟨hf, hb⟩ := ih (flipRole r) y x h2
        refine ⟨fun ir hir hcr => hb ir hir (by rw [flipRole_flip]; exact hcr),
                fun ir' hir' hcr' => hf ir' hir' hcr'⟩
      · obtain ⟨e, _, he1, he2⟩ := c.rulesComplete (r₁, r) hmem
        have hlt1 : e.1 < c.table.roles.size := Table.lt_of_getElem? he1
        have hlt2 : e.2 < c.table.roles.size := Table.lt_of_getElem? he2
        have hlk1 : c.table.lookupRole r₁ = some e.1 := by
          have := hcore.canon.lookupRoleComplete e.1 hlt1
          rw [Array.getElem?_eq_getElem hlt1] at he1; cases he1; exact this
        have hlk2 : c.table.lookupRole r = some e.2 := by
          have := hcore.canon.lookupRoleComplete e.2 hlt2
          rw [Array.getElem?_eq_getElem hlt2] at he2; cases he2; exact this
        have ⟨hsubF, hsubB⟩ := hcert.sub (r₁, r) hmem e.1 e.2 hlk1 hlk2
        have ⟨hf, hb⟩ := ih r₁ x y h3
        refine ⟨fun ir hir hcr => ?_, fun ir' hir' hcr' => ?_⟩
        · have heq : ir = e.2 := hcore.canon.role_inj hir hlt2 (hcr.trans (c.role_eq_of_getElem? he2).symm)
          subst heq
          obtain ⟨w, hne, haw, hp⟩ := hf e.1 hlt1 (c.role_eq_of_getElem? he1)
          exact ⟨w, hne, hsubF w haw, hp⟩
        · have hinv1 := c.index_inverse_sound hlt1
          have hinv2 := c.index_inverse_sound hlt2
          have hcr1 : c.role (c.index.inverse.getD e.1 e.1) = flipRole r₁ := by
            have h2' := hinv1.2
            change c.role (c.index.inverse.getD e.1 e.1) = flipRole (c.role e.1) at h2'
            rw [h2', c.role_eq_of_getElem? he1]
          have hcr2 : c.role (c.index.inverse.getD e.2 e.2) = flipRole r := by
            have h2' := hinv2.2
            change c.role (c.index.inverse.getD e.2 e.2) = flipRole (c.role e.2) at h2'
            rw [h2', c.role_eq_of_getElem? he2]
          have heq : ir' = c.index.inverse.getD e.2 e.2 :=
            hcore.canon.role_inj hir' hinv2.1 (hcr'.trans hcr2.symm)
          subst heq
          obtain ⟨w, hne, haw, hp⟩ := hb _ hinv1.1 hcr1
          exact ⟨w, hne, hsubB w haw, hp⟩
      · obtain ⟨hihSome, hwsSome⟩ := hcore.chainsInterned ch hch
        cases hih : c.table.lookupRole (ch.head, false) with
        | none => rw [hih] at hihSome; cases hihSome
        | some ihId =>
          cases hws : ch.body.mapM (c.table.lookupRole ·) with
          | none => rw [hws] at hwsSome; cases hwsSome
          | some ws =>
            have hihSpec := Table.lookupRole_spec hih
            have hihLt : ihId < c.table.roles.size := Table.lt_of_getElem? hihSpec
            have hihEq : c.role ihId = (ch.head, false) := c.role_eq_of_getElem? hihSpec
            obtain ⟨hwsLt, hwsMap⟩ := mapM_lookupRole_spec_ra hws
            -- Generic list-lifting helper for both forward and converse chains.
            let natPath : (Nat → UnravelObj c st crit v₀ hcl → UnravelObj c st crit v₀ hcl → Prop) →
                List Nat → UnravelObj c st crit v₀ hcl → UnravelObj c st crit v₀ hcl → Prop :=
              fun R => List.rec (fun u v => u = v) (fun a _ ih u v => ∃ z, R a u z ∧ ih z v)
            have hlift : ∀ (ids : List Nat) (u v : UnravelObj c st crit v₀ hcl),
                (∀ a ∈ ids, a < c.table.roles.size) →
                natPath (fun r0 p q => ∃ w, w ≠ [] ∧ AutoWord auto (auto.init.getD r0 0) w ∧
                  rawIdPath c st crit v₀ hcl w p q) ids u v →
                ∃ us : List (List Nat), us.length = ids.length ∧
                  (ids ≠ [] → us.flatten ≠ []) ∧
                  (∀ k (hk : k < us.length),
                    AutoWord auto (auto.init.getD (ids.toArray.getD k 0) 0) us[k]) ∧
                  rawIdPath c st crit v₀ hcl us.flatten u v := by
              intro ids
              induction ids with
              | nil =>
                intro u v _ hp
                cases hp
                exact ⟨[], rfl, fun h => absurd rfl h, fun k hk => by simp at hk, rfl⟩
              | cons a rest ihL =>
                intro u v hlt ⟨z, ⟨w0, hw0Ne, hw0A, hw0P⟩, hrest⟩
                obtain ⟨utail, hlen, _, hutA, hutP⟩ := ihL z v
                  (fun b hb => hlt b (List.mem_cons_of_mem _ hb)) hrest
                refine ⟨w0 :: utail, by simp [hlen], fun _ => by
                  cases w0 with | nil => exact absurd rfl hw0Ne | cons _ _ => simp, ?_,
                  rawIdPath_append hw0P hutP⟩
                intro k hk
                cases k with
                | zero => simpa [Array.getD_eq_getD_getElem?] using hw0A
                | succ k' =>
                  have hk' : k' < utail.length := by simp at hk; omega
                  have h1 := hutA k' hk'
                  have hgd : (a :: rest).toArray.getD (k' + 1) 0 = rest.toArray.getD k' 0 := by
                    simp [Array.getD_eq_getD_getElem?]
                  simpa [hgd] using h1
            have hlenGe2 := hcore.chainsGe2 ch hch
            refine ⟨fun ir hir hcr => ?_, fun ir' hir' hcr' => ?_⟩
            · have heq : ir = ihId := hcore.canon.role_inj hir hihLt (hcr.trans hihEq.symm)
              rw [heq]
              have hrelW : ∀ (ids : List Nat) (u v : UnravelObj c st crit v₀ hcl),
                  (∀ a ∈ ids, a < c.table.roles.size) →
                  relPath (ClosedRelStep c st crit v₀ hcl n) (ids.map c.role) u v →
                  natPath (fun r0 p q => ∃ w, w ≠ [] ∧ AutoWord auto (auto.init.getD r0 0) w ∧
                    rawIdPath c st crit v₀ hcl w p q) ids u v := by
                intro ids
                induction ids with
                | nil => intro u v _ hp; exact hp
                | cons a rest ihR =>
                  intro u v hlt ⟨z, hz, hrest⟩
                  exact ⟨z, (ih _ u z hz).1 a (hlt a (List.mem_cons_self ..)) rfl,
                    ihR z v (fun b hb => hlt b (List.mem_cons_of_mem _ hb)) hrest⟩
              have hp1 : relPath (ClosedRelStep c st crit v₀ hcl n) (ws.map c.role) x y := by
                have hmeq : ws.map c.role = ch.body := hwsMap
                rwa [hmeq]
              obtain ⟨us, hlen, hneF, husA, husP⟩ := hlift ws x y hwsLt (hrelW ws x y hwsLt hp1)
              have hwsNe : ws ≠ [] := by
                intro hnil; rw [hnil] at hwsMap; rw [← hwsMap] at hlenGe2; simp at hlenGe2
              exact ⟨us.flatten, hneF hwsNe, hcert.chainFwd ch hch ihId ws hih hws us hlen husA, husP⟩
            · have hinvIh := c.index_inverse_sound hihLt
              have hinvEq : c.role (c.index.inverse.getD ihId ihId) = flipRole (ch.head, false) := by
                have h2' := hinvIh.2
                change c.role (c.index.inverse.getD ihId ihId) = flipRole (c.role ihId) at h2'
                rw [h2', hihEq]
              have heq : ir' = c.index.inverse.getD ihId ihId :=
                hcore.canon.role_inj hir' hinvIh.1 (hcr'.trans hinvEq.symm)
              rw [heq]
              let conv := ws.reverse.map fun r0 => c.index.inverse.getD r0 r0
              have hconvLt : ∀ a ∈ conv, a < c.table.roles.size := by
                intro a ha
                obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp ha
                exact (c.index_inverse_sound (hwsLt r0 (List.mem_reverse.mp hr0))).1
              have hflipAux : ∀ {w u v}, relPath (ClosedRelStep c st crit v₀ hcl n) w u v →
                  relPath (fun r0 a b => ClosedRelStep c st crit v₀ hcl n (flipRole r0) b a)
                    (RoleChains.TransitivePaths.flipWord w) v u := by
                intro w
                induction w with
                | nil => intro u v hp; exact hp.symm
                | cons r0 rs ihF =>
                  intro u v ⟨z, hz, hrest⟩
                  have hfw : RoleChains.TransitivePaths.flipWord (r0 :: rs) =
                      RoleChains.TransitivePaths.flipWord rs ++ [flipRole r0] := by
                    simp [RoleChains.TransitivePaths.flipWord, ALC.converse, flipRole]
                  rw [hfw]
                  exact relPath_append (ihF hrest) ⟨u, by simpa [flipRole_flip] using hz, rfl⟩
              have hflipPath := hflipAux hpath
              have hconvMap : conv.map c.role = RoleChains.TransitivePaths.flipWord ch.body := by
                have hmeq : ws.map c.role = ch.body := hwsMap
                rw [← hmeq]
                unfold RoleChains.TransitivePaths.flipWord conv
                rw [List.map_reverse, List.map_reverse, List.map_map, List.map_map]
                congr 1; apply List.map_congr_left
                intro r0 hr0; exact (c.index_inverse_sound (hwsLt r0 hr0)).2
              have hrelC : ∀ (ids : List Nat) (u v : UnravelObj c st crit v₀ hcl),
                  (∀ a ∈ ids, a < c.table.roles.size) →
                  relPath (fun r0 u v => ClosedRelStep c st crit v₀ hcl n (flipRole r0) v u) (ids.map c.role) u v →
                  natPath (fun r0 p q => ∃ w, w ≠ [] ∧ AutoWord auto (auto.init.getD r0 0) w ∧
                    rawIdPath c st crit v₀ hcl w p q) ids u v := by
                intro ids
                induction ids with
                | nil => intro u v _ hp; exact hp
                | cons a rest ihR =>
                  intro u v hlt ⟨z, hz, hrest⟩
                  exact ⟨z, (ih _ z u hz).2 a (hlt a (List.mem_cons_self ..)) (by simp [flipRole_flip]),
                    ihR z v (fun b hb => hlt b (List.mem_cons_of_mem _ hb)) hrest⟩
              have hp1 : relPath (fun r0 u v => ClosedRelStep c st crit v₀ hcl n (flipRole r0) v u)
                  (conv.map c.role) y x := by
                rwa [hconvMap]
              obtain ⟨us, hlen, hneF, husA, husP⟩ := hlift conv y x hconvLt (hrelC conv y x hconvLt hp1)
              have hconvNe : conv ≠ [] := by
                intro hnil
                have hsz : conv.length = 0 := by rw [hnil]; rfl
                have : ws.length = 0 := by simpa [conv] using hsz
                have hmeq : ws.map c.role = ch.body := hwsMap
                have : ch.body.length = 0 := by rw [← hmeq, List.length_map]; exact this
                omega
              exact ⟨us.flatten, hneF hconvNe, hcert.chainRev ch hch ihId ws hih hws us hlen husA, husP⟩
  obtain ⟨n, hn⟩ := hrel
  exact (hmain n (c.role ρ) x y hn).1 ρ hρ rfl

private theorem rawRel_to_canonGraphStep {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x y : UnravelObj c st crit v₀ hcl} {r : Sabrina.ALC.OrientedRole}
    (hraw : rawRel c st crit v₀ hcl r x y) :
    ∃ ρ, ρ < c.table.roles.size ∧
      CanonGraphStep c st crit (objProj x) ρ (objProj y) ∧ c.role ρ = r := by
  rcases hraw with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g, k, w, hy, e, he, hg, _, hcr⟩ |
    ⟨g, k, u, hx, e, he, hg, _, hcr⟩ | ⟨rnom, hy, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
    ⟨rnom, hx, e, he, ⟨hnom, hcanon⟩, hcr⟩
  · exact ⟨ρ, hcl.loopsWf _ x.2.active ρ hρ, .inl ⟨rfl, hρ⟩, hcr⟩
  · have ht := rawRel_child_target_eq hy he hg
    have hwf := hcl.outWf _ x.2.active e he
    have htAct := hcl.activeOut _ x.2.active e he
    have htCan : canonNom c st crit e.target = objProj y := by
      rw [ht]; exact y.2.canonNom_eq
    exact ⟨e.role, hwf.2.1, .inr (.inl ⟨e, he, htAct, rfl, htCan⟩), hcr⟩
  · have ht := rawRel_child_target_eq (x := y) (y := x) hx he hg
    have hwf := hcl.outWf _ y.2.active e he
    have hinn := hwf.2.2.2.1; rw [ht] at hinn
    have hinv := c.index_inverse_sound hwf.2.1
    refine ⟨c.index.inverse.getD e.role e.role, hinv.1,
      .inr (.inr ⟨objProj x, e.role, x.2.active, x.2.canonNom_eq, hinn, rfl⟩), ?_⟩
    have h2 := hinv.2
    change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
    rw [h2, hcr, flipRole_flip]
  · have hwAct := hcl.activeOut _ x.2.active e he
    have hwf := hcl.outWf _ x.2.active e he
    have htCan : canonNom c st crit e.target = objProj y := by
      simp only [objProj, hy, rawProj]
      exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
    exact ⟨e.role, hwf.2.1, .inr (.inl ⟨e, he, hwAct, rfl, htCan⟩), hcr⟩
  · have hwAct := hcl.activeOut _ y.2.active e he
    have hwf := hcl.outWf _ y.2.active e he
    have hinv := c.index_inverse_sound hwf.2.1
    have hwCan : canonNom c st crit e.target = objProj x := by
      simp only [objProj, hx, rawProj]
      exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
    refine ⟨c.index.inverse.getD e.role e.role, hinv.1,
      .inr (.inr ⟨e.target, e.role, hwAct, hwCan, hwf.2.2.2.1, rfl⟩), ?_⟩
    have h2 := hinv.2
    change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
    rw [h2, hcr, flipRole_flip]

private theorem rawRel_to_canonRevGraphStep {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x y : UnravelObj c st crit v₀ hcl} {r : Sabrina.ALC.OrientedRole}
    (hraw : rawRel c st crit v₀ hcl r x y) :
    ∃ ρ, ρ < c.table.roles.size ∧
      CanonRevGraphStep c st crit (objProj y) ρ (objProj x) ∧ c.role ρ = r := by
  rcases hraw with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g, k, w, hy, e, he, hg, _, hcr⟩ |
    ⟨g, k, u, hx, e, he, hg, _, hcr⟩ | ⟨rnom, hy, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
    ⟨rnom, hx, e, he, ⟨hnom, hcanon⟩, hcr⟩
  · exact ⟨ρ, hcl.loopsWf _ x.2.active ρ hρ, .inl ⟨rfl, hρ⟩, hcr⟩
  · have ht := rawRel_child_target_eq hy he hg
    have hwf := hcl.outWf _ x.2.active e he
    have hinn := hwf.2.2.2.1; rw [ht] at hinn
    exact ⟨e.role, hwf.2.1, .inr (.inl ⟨objProj y, y.2.active, y.2.canonNom_eq, hinn⟩), hcr⟩
  · have ht := rawRel_child_target_eq (x := y) (y := x) hx he hg
    have hwf := hcl.outWf _ y.2.active e he
    have htAct := hcl.activeOut _ y.2.active e he
    have htCan : canonNom c st crit e.target = objProj x := by
      rw [ht]; exact x.2.canonNom_eq
    have hinv := c.index_inverse_sound hwf.2.1
    refine ⟨c.index.inverse.getD e.role e.role, hinv.1,
      .inr (.inr ⟨e, he, htAct, htCan, rfl⟩), ?_⟩
    have h2 := hinv.2
    change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
    rw [h2, hcr, flipRole_flip]
  · have hwAct := hcl.activeOut _ x.2.active e he
    have hwf := hcl.outWf _ x.2.active e he
    have hwCan : canonNom c st crit e.target = objProj y := by
      simp only [objProj, hy, rawProj]
      exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
    exact ⟨e.role, hwf.2.1, .inr (.inl ⟨e.target, hwAct, hwCan, hwf.2.2.2.1⟩), hcr⟩
  · have hwAct := hcl.activeOut _ y.2.active e he
    have hwf := hcl.outWf _ y.2.active e he
    have hwCan : canonNom c st crit e.target = objProj x := by
      simp only [objProj, hx, rawProj]
      exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
    have hinv := c.index_inverse_sound hwf.2.1
    refine ⟨c.index.inverse.getD e.role e.role, hinv.1,
      .inr (.inr ⟨e, he, hwAct, hwCan, rfl⟩), ?_⟩
    have h2 := hinv.2
    change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
    rw [h2, hcr, flipRole_flip]

private theorem autoAllClosed_sound {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c) {auto : RoleAuto}
    (hcert : RoleAutoCert c auto) {ρ' g : Nat} (hρ' : ρ' < c.table.roles.size)
    {x y : UnravelObj c st crit v₀ hcl}
    (hclosed : AutoAllClosed c st crit auto (objProj x) ρ' g)
    (hrel : ClosedRel c st crit v₀ hcl (c.role ρ') x y) :
    g ∈ st.labels.getD (objProj y) {} := by
  obtain ⟨R, hstart, hacc, hstep⟩ := hclosed
  rw [objProj_canonNom x] at hstart
  obtain ⟨w, _, haw0, hpath0⟩ := closedRel_to_autoWord hcore hcert hρ' hrel
  have hind : ∀ (w : List Nat) (q : Nat) (z : UnravelObj c st crit v₀ hcl),
      R (objProj z) q →
      AutoWord auto q w →
      rawIdPath c st crit v₀ hcl w z y →
      g ∈ st.labels.getD (objProj y) {} := by
    intro w
    induction w with
    | nil =>
      intro q z hR haw hp
      cases hp
      cases haw with
      | nil hnull => exact hacc (objProj y) q hR hnull
    | cons a rest ih =>
      intro q z hR haw hp
      cases haw with
      | @cons _ _ q' _ hstA haw' =>
        obtain ⟨z₁, haLt, hraw, hp'⟩ := hp
        obtain ⟨ρ₁, hρ₁Lt, hcgs, hcr⟩ := rawRel_to_canonGraphStep hraw
        have hρEq : ρ₁ = a := hcore.canon.role_inj hρ₁Lt haLt hcr
        subst hρEq
        exact ih q' z₁
          (hstep (objProj z) q hR ρ₁ (objProj z₁) z₁.2.active z₁.2.canonNom_eq hcgs q' hstA)
          haw' hp'
  exact hind w (auto.init.getD ρ' 0) x hstart haw0 hpath0

theorem autoExistClosed_contradiction {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c) {auto : RoleAuto}
    (hcert : RoleAutoCert c auto) {ρ f : Nat} (hρ : ρ < c.table.roles.size)
    {x y : UnravelObj c st crit v₀ hcl}
    (hclosed : AutoExistClosed c st crit auto (objProj x) ρ f)
    (hrel : ClosedRel c st crit v₀ hcl (c.role ρ) x y)
    (hf : f ∈ st.labels.getD (objProj y) {}) : False := by
  obtain ⟨B, hnotB, haccB, hstepB⟩ := hclosed
  rw [objProj_canonNom x] at hnotB
  obtain ⟨w, _, haw0, hpath0⟩ := closedRel_to_autoWord hcore hcert hρ hrel
  have hind : ∀ (w : List Nat) (q : Nat) (z : UnravelObj c st crit v₀ hcl),
      AutoReach auto (auto.init.getD ρ 0) q →
      AutoWord auto q w →
      rawIdPath c st crit v₀ hcl w z y →
      B (objProj z) q := by
    intro w
    induction w with
    | nil =>
      intro q z hreach haw hp
      cases hp
      cases haw with
      | nil hnull => exact haccB (objProj y) q y.2.active y.2.canonNom_eq hreach hnull hf
    | cons a rest ih =>
      intro q z hreach haw hp
      cases haw with
      | @cons _ _ q' _ hstA haw' =>
        obtain ⟨z₁, haLt, hraw, hp'⟩ := hp
        obtain ⟨ρ₁, hρ₁Lt, hcrgs, hcr⟩ := rawRel_to_canonRevGraphStep hraw
        have hρEq : ρ₁ = a := hcore.canon.role_inj hρ₁Lt haLt hcr
        subst hρEq
        exact hstepB (objProj z) (objProj z₁) ρ₁ q q'
          z.2.active z.2.canonNom_eq z₁.2.active z₁.2.canonNom_eq hreach hcrgs hstA
          (ih q' z₁ (.step hreach hstA) haw' hp')
  exact hnotB (hind w (auto.init.getD ρ 0) x (.refl _) haw0 hpath0)

/-! #### Tree-exact 2-way chain closure (`TreeAutoAllClosed`, `TreeAutoExistClosed`) -/

private def rawDepth : RawObj → Nat
  | .root => 0
  | .nom _ => 0
  | .child p _ _ _ => rawDepth p + 1

private inductive RawAnc : RawObj → RawObj → Prop
  | refl (x : RawObj) : RawAnc x x
  | child {a p : RawObj} {g k w : Nat} : RawAnc a p → RawAnc a (.child p g k w)

private theorem RawAnc.depth_le {a b : RawObj} (h : RawAnc a b) : rawDepth a ≤ rawDepth b := by
  induction h with
  | refl => exact Nat.le_refl _
  | child _ ih => exact Nat.le_succ_of_le ih

private theorem RawAnc.not_nom_of_child {p : RawObj} {g k w r : Nat}
    (h : RawAnc (.child p g k w) (.nom r)) : False := by
  cases h

private theorem RawAnc.not_parent {p : RawObj} {g k w : Nat}
    (h : RawAnc (.child p g k w) p) : False := by
  have hd := h.depth_le
  simp [rawDepth] at hd
  omega

private theorem RawAnc.of_child_ne {a p : RawObj} {g k w : Nat}
    (h : RawAnc a (.child p g k w)) (hne : RawObj.child p g k w ≠ a) : RawAnc a p := by
  cases h with
  | refl => exact absurd rfl hne
  | child hp => exact hp

private def AutoPath (auto : RoleAuto) : Nat → List Nat → Nat → Prop
  | q, [], qEnd => q = qEnd
  | q, a :: rest, qEnd => ∃ q', (auto.step.getD q {})[a]? = some q' ∧ AutoPath auto q' rest qEnd

private theorem AutoPath.reach {auto : RoleAuto} {q0 q1 q2 : Nat} {w : List Nat}
    (hr : AutoReach auto q0 q1) (hp : AutoPath auto q1 w q2) : AutoReach auto q0 q2 := by
  induction w generalizing q1 with
  | nil => subst hp; exact hr
  | cons a rest ih =>
    obtain ⟨q', hst, hp'⟩ := hp
    exact ih (.step hr hst) hp'

private def SubtreePath {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (a : RawObj) :
    List Nat → UnravelObj c st crit v₀ hcl → UnravelObj c st crit v₀ hcl → Prop
  | [], x, y => x = y ∧ RawAnc a x.val
  | r :: rest, x, y =>
      RawAnc a x.val ∧
      ∃ z, r < c.table.roles.size ∧ rawRel c st crit v₀ hcl (c.role r) x z ∧
        SubtreePath a rest z y

private def NoReturnToParent {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (a : RawObj) :
    List Nat → UnravelObj c st crit v₀ hcl → UnravelObj c st crit v₀ hcl → Prop
  | [], x, y => x = y ∧ RawAnc a x.val
  | r :: rest, x, y =>
      RawAnc a x.val ∧
      ∃ z, r < c.table.roles.size ∧ rawRel c st crit v₀ hcl (c.role r) x z ∧
        (((∃ rnom, z.val = .nom rnom) ∧
          CanonDownStep c st crit (objProj x) r (objProj z) ∧
          CanonRevDownStep c st crit (objProj z) r (objProj x) ∧
          rawIdPath c st crit v₀ hcl rest z y) ∨
         (RawAnc a z.val ∧ NoReturnToParent a rest z y))

private theorem rawIdPath_of_noReturn {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {a : RawObj} {w : List Nat}
    {x y : UnravelObj c st crit v₀ hcl} (h : NoReturnToParent a w x y) :
    rawIdPath c st crit v₀ hcl w x y := by
  induction w generalizing x with
  | nil => exact h.1
  | cons r rest ih =>
    obtain ⟨_, z, hrlt, hraw, hdisj⟩ := h
    refine ⟨z, hrlt, hraw, ?_⟩
    rcases hdisj with ⟨_, _, _, hp⟩ | ⟨_, hnr⟩
    · exact hp
    · exact ih hnr

private theorem split_subtree_exit {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c) {auto : RoleAuto}
    {x y : UnravelObj c st crit v₀ hcl} {g k w' : Nat}
    {z₀ : UnravelObj c st crit v₀ hcl} (hz₀ : z₀.val = .child x.val g k w') :
    ∀ (rest : List Nat) (z : UnravelObj c st crit v₀ hcl) (q : Nat),
      RawAnc z₀.val z.val →
      AutoWord auto q rest →
      rawIdPath c st crit v₀ hcl rest z y →
      NoReturnToParent z₀.val rest z y ∨
      ∃ w₁ b w₂ qMid qAfter,
        rest = w₁ ++ b :: w₂ ∧
        SubtreePath z₀.val w₁ z z₀ ∧
        AutoPath auto q w₁ qMid ∧
        (auto.step.getD qMid {})[b]? = some qAfter ∧
        b < c.table.roles.size ∧
        (∃ e2 ∈ (st.out.getD (objProj x) #[]).toList,
          e2.group = g ∧ c.index.inverse.getD e2.role e2.role = b) ∧
        AutoWord auto qAfter w₂ ∧
        rawIdPath c st crit v₀ hcl w₂ x y := by
  intro rest
  induction rest with
  | nil =>
    intro z q hanc _ hp
    exact .inl ⟨hp, hanc⟩
  | cons r rest' ih =>
    intro z q hanc haw hp
    cases haw with
    | @cons _ _ q' _ hstA haw' =>
      obtain ⟨z', hrlt, hraw0, hp'⟩ := hp
      rcases hraw0 with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g1, k1, w1, hz', e, he, hg1, hk1, hcr⟩ |
        ⟨g1, k1, u1, hzChild, e, he, hg1, hk1, hcr⟩ | ⟨rnom, hzNom, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
        ⟨rnom, hzNom, _, _, _, _⟩
      · -- Loop
        have hraw : rawRel c st crit v₀ hcl (c.role r) z z := Or.inl ⟨rfl, ρ, hρ, hcr⟩
        rcases ih z q' hanc haw' hp' with hnr | ⟨w₁, b, w₂, qMid, qAfter, heq, hsp, hap, hstb, hblt, he2, haw2, hp2⟩
        · exact .inl ⟨hanc, z, hrlt, hraw, .inr ⟨hanc, hnr⟩⟩
        · exact .inr ⟨r :: w₁, b, w₂, qMid, qAfter, by simp [heq],
            ⟨hanc, z, hrlt, hraw, hsp⟩, ⟨q', hstA, hap⟩, hstb, hblt, he2, haw2, hp2⟩
      · -- Down tree edge
        have hraw : rawRel c st crit v₀ hcl (c.role r) z z' := Or.inr (.inl ⟨g1, k1, w1, hz', e, he, hg1, hk1, hcr⟩)
        have hanc' : RawAnc z₀.val z'.val := by rw [hz']; exact .child hanc
        rcases ih z' q' hanc' haw' hp' with hnr | ⟨w₁, b, w₂, qMid, qAfter, heq, hsp, hap, hstb, hblt, he2, haw2, hp2⟩
        · exact .inl ⟨hanc, z', hrlt, hraw, .inr ⟨hanc', hnr⟩⟩
        · exact .inr ⟨r :: w₁, b, w₂, qMid, qAfter, by simp [heq],
            ⟨hanc, z', hrlt, hraw, hsp⟩, ⟨q', hstA, hap⟩, hstb, hblt, he2, haw2, hp2⟩
      · -- Up tree edge
        have hraw : rawRel c st crit v₀ hcl (c.role r) z z' := Or.inr (.inr (.inl ⟨g1, k1, u1, hzChild, e, he, hg1, hk1, hcr⟩))
        by_cases hzeq : z.val = z₀.val
        · have hzEq : z = z₀ := Subtype.ext hzeq
          have hchEq : RawObj.child z'.val g1 k1 u1 = RawObj.child x.val g k w' := by
            rw [← hzChild, hzeq, hz₀]
          injection hchEq with hpx hgEq _ _
          have hz'Eq : z' = x := Subtype.ext hpx
          subst hzEq; rw [hz'Eq] at he hp'
          have hwf := hcl.outWf _ x.2.active e he
          have hinv := c.index_inverse_sound hwf.2.1
          have hinvRole : c.role (c.index.inverse.getD e.role e.role) = c.role r := by
            have h2 := hinv.2
            change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
            rw [h2, hcr, flipRole_flip]
          have hbEq : c.index.inverse.getD e.role e.role = r :=
            hcore.canon.role_inj hinv.1 hrlt hinvRole
          exact .inr ⟨[], r, rest', q, q', rfl, ⟨rfl, .refl _⟩, rfl, hstA, hrlt,
            ⟨e, he, hg1.trans hgEq, hbEq⟩, haw', hp'⟩
        · have hanc' : RawAnc z₀.val z'.val :=
            RawAnc.of_child_ne (hzChild ▸ hanc) (hzChild ▸ hzeq)
          rcases ih z' q' hanc' haw' hp' with hnr | ⟨w₁, b, w₂, qMid, qAfter, heq, hsp, hap, hstb, hblt, he2, haw2, hp2⟩
          · exact .inl ⟨hanc, z', hrlt, hraw, .inr ⟨hanc', hnr⟩⟩
          · exact .inr ⟨r :: w₁, b, w₂, qMid, qAfter, by simp [heq],
              ⟨hanc, z', hrlt, hraw, hsp⟩, ⟨q', hstA, hap⟩, hstb, hblt, he2, haw2, hp2⟩
      · -- Forward nominal edge
        have hraw : rawRel c st crit v₀ hcl (c.role r) z z' := Or.inr (.inr (.inr (.inl ⟨rnom, hzNom, e, he, ⟨hnom, hcanon⟩, hcr⟩)))
        have hwAct := hcl.activeOut _ z.2.active e he
        have hwf := hcl.outWf _ z.2.active e he
        have hreEq : e.role = r := hcore.canon.role_inj hwf.2.1 hrlt hcr
        have hwCan : canonNom c st crit e.target = objProj z' := by
          simp only [objProj, hzNom, rawProj]
          exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
        have hdown : CanonDownStep c st crit (objProj z) r (objProj z') :=
          ⟨e, he, hwAct, hreEq, hwCan⟩
        have hrevDown : CanonRevDownStep c st crit (objProj z') r (objProj z) :=
          ⟨e.target, hwAct, hwCan, hreEq ▸ hwf.2.2.2.1⟩
        exact .inl ⟨hanc, z', hrlt, hraw, .inl ⟨⟨rnom, hzNom⟩, hdown, hrevDown, hp'⟩⟩
      · -- Backward nominal edge: impossible since `z₀.val = .child ...` and `RawAnc z₀.val z.val`
        rw [hz₀, hzNom] at hanc
        exact False.elim hanc.not_nom_of_child

private theorem split_subtree_of_noReturn {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c) {auto : RoleAuto}
    {rootA : RawObj} {x y : UnravelObj c st crit v₀ hcl} {g k w' : Nat}
    {z₀ : UnravelObj c st crit v₀ hcl} (hz₀ : z₀.val = .child x.val g k w')
    (_hnoNomX : ∀ r, x.val ≠ .nom r) :
    ∀ (rest : List Nat) (z : UnravelObj c st crit v₀ hcl) (q : Nat),
      RawAnc z₀.val z.val →
      AutoWord auto q rest →
      NoReturnToParent rootA rest z y →
      NoReturnToParent z₀.val rest z y ∨
      ∃ w₁ b w₂ qMid qAfter,
        rest = w₁ ++ b :: w₂ ∧
        SubtreePath z₀.val w₁ z z₀ ∧
        AutoPath auto q w₁ qMid ∧
        (auto.step.getD qMid {})[b]? = some qAfter ∧
        b < c.table.roles.size ∧
        (∃ e2 ∈ (st.out.getD (objProj x) #[]).toList,
          e2.group = g ∧ c.index.inverse.getD e2.role e2.role = b) ∧
        AutoWord auto qAfter w₂ ∧
        NoReturnToParent rootA w₂ x y := by
  intro rest
  induction rest with
  | nil =>
    intro z q hanc _ hnr
    exact .inl ⟨hnr.1, hanc⟩
  | cons r rest' ih =>
    intro z q hanc haw hnr
    cases haw with
    | @cons _ _ q' _ hstA haw' =>
      obtain ⟨_, z', hrlt, hraw0, hdisj⟩ := hnr
      rcases hdisj with ⟨⟨rnom, hzNom⟩, hdown, hrevDown, hp'⟩ | ⟨_, hnr'⟩
      · exact .inl ⟨hanc, z', hrlt, hraw0, .inl ⟨⟨rnom, hzNom⟩, hdown, hrevDown, hp'⟩⟩
      · rcases hraw0 with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g1, k1, w1, hz', e, he, hg1, hk1, hcr⟩ |
          ⟨g1, k1, u1, hzChild, e, he, hg1, hk1, hcr⟩ | ⟨rnom, hzNom, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
          ⟨rnom, hzNom, _, _, _, _⟩
        · have hraw : rawRel c st crit v₀ hcl (c.role r) z z := Or.inl ⟨rfl, ρ, hρ, hcr⟩
          rcases ih z q' hanc haw' hnr' with h1 | ⟨w₁, b, w₂, qMid, qAfter, heq, hsp, hap, hstb, hblt, he2, haw2, hnr2⟩
          · exact .inl ⟨hanc, z, hrlt, hraw, .inr ⟨hanc, h1⟩⟩
          · exact .inr ⟨r :: w₁, b, w₂, qMid, qAfter, by simp [heq],
              ⟨hanc, z, hrlt, hraw, hsp⟩, ⟨q', hstA, hap⟩, hstb, hblt, he2, haw2, hnr2⟩
        · have hraw : rawRel c st crit v₀ hcl (c.role r) z z' := Or.inr (.inl ⟨g1, k1, w1, hz', e, he, hg1, hk1, hcr⟩)
          have hanc' : RawAnc z₀.val z'.val := by rw [hz']; exact .child hanc
          rcases ih z' q' hanc' haw' hnr' with h1 | ⟨w₁, b, w₂, qMid, qAfter, heq, hsp, hap, hstb, hblt, he2, haw2, hnr2⟩
          · exact .inl ⟨hanc, z', hrlt, hraw, .inr ⟨hanc', h1⟩⟩
          · exact .inr ⟨r :: w₁, b, w₂, qMid, qAfter, by simp [heq],
              ⟨hanc, z', hrlt, hraw, hsp⟩, ⟨q', hstA, hap⟩, hstb, hblt, he2, haw2, hnr2⟩
        · have hraw : rawRel c st crit v₀ hcl (c.role r) z z' := Or.inr (.inr (.inl ⟨g1, k1, u1, hzChild, e, he, hg1, hk1, hcr⟩))
          by_cases hzeq : z.val = z₀.val
          · have hzEq : z = z₀ := Subtype.ext hzeq
            have hchEq : RawObj.child z'.val g1 k1 u1 = RawObj.child x.val g k w' := by
              rw [← hzChild, hzeq, hz₀]
            injection hchEq with hpx hgEq _ _
            have hz'Eq : z' = x := Subtype.ext hpx
            subst hzEq; rw [hz'Eq] at he hnr'
            have hwf := hcl.outWf _ x.2.active e he
            have hinv := c.index_inverse_sound hwf.2.1
            have hinvRole : c.role (c.index.inverse.getD e.role e.role) = c.role r := by
              have h2 := hinv.2
              change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
              rw [h2, hcr, flipRole_flip]
            have hbEq : c.index.inverse.getD e.role e.role = r :=
              hcore.canon.role_inj hinv.1 hrlt hinvRole
            exact .inr ⟨[], r, rest', q, q', rfl, ⟨rfl, .refl _⟩, rfl, hstA, hrlt,
              ⟨e, he, hg1.trans hgEq, hbEq⟩, haw', hnr'⟩
          · have hanc' : RawAnc z₀.val z'.val :=
              RawAnc.of_child_ne (hzChild ▸ hanc) (hzChild ▸ hzeq)
            rcases ih z' q' hanc' haw' hnr' with h1 | ⟨w₁, b, w₂, qMid, qAfter, heq, hsp, hap, hstb, hblt, he2, haw2, hnr2⟩
            · exact .inl ⟨hanc, z', hrlt, hraw, .inr ⟨hanc', h1⟩⟩
            · exact .inr ⟨r :: w₁, b, w₂, qMid, qAfter, by simp [heq],
                ⟨hanc, z', hrlt, hraw, hsp⟩, ⟨q', hstA, hap⟩, hstb, hblt, he2, haw2, hnr2⟩
        · have hraw : rawRel c st crit v₀ hcl (c.role r) z z' := Or.inr (.inr (.inr (.inl ⟨rnom, hzNom, e, he, ⟨hnom, hcanon⟩, hcr⟩)))
          have hwAct := hcl.activeOut _ z.2.active e he
          have hwf := hcl.outWf _ z.2.active e he
          have hreEq : e.role = r := hcore.canon.role_inj hwf.2.1 hrlt hcr
          have hwCan : canonNom c st crit e.target = objProj z' := by
            simp only [objProj, hzNom, rawProj]
            exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
          exact .inl ⟨hanc, z', hrlt, hraw, .inl ⟨⟨rnom, hzNom⟩,
            ⟨e, he, hwAct, hreEq, hwCan⟩, ⟨e.target, hwAct, hwCan, hreEq ▸ hwf.2.2.2.1⟩,
            rawIdPath_of_noReturn hnr'⟩⟩
        · rw [hz₀, hzNom] at hanc
          exact False.elim hanc.not_nom_of_child

private theorem split_subtree_of_subtree {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c) {auto : RoleAuto}
    {u : UnravelObj c st crit v₀ hcl} {g k w' : Nat}
    {z₀ : UnravelObj c st crit v₀ hcl} (hz₀ : z₀.val = .child u.val g k w')
    (huCh : ∃ p' g' k' w'', u.val = .child p' g' k' w'')
    {qEnd : Nat} :
    ∀ (rest : List Nat) (z : UnravelObj c st crit v₀ hcl) (q : Nat),
      RawAnc z₀.val z.val →
      AutoPath auto q rest qEnd →
      SubtreePath u.val rest z u →
      ∃ w₁ b w₂ qMid qAfter,
        rest = w₁ ++ b :: w₂ ∧
        SubtreePath z₀.val w₁ z z₀ ∧
        AutoPath auto q w₁ qMid ∧
        (auto.step.getD qMid {})[b]? = some qAfter ∧
        b < c.table.roles.size ∧
        (∃ e2 ∈ (st.out.getD (objProj u) #[]).toList,
          e2.group = g ∧ c.index.inverse.getD e2.role e2.role = b) ∧
        AutoPath auto qAfter w₂ qEnd ∧
        SubtreePath u.val w₂ u u := by
  intro rest
  induction rest with
  | nil =>
    intro z q hanc _ hsp
    have hzu : z = u := hsp.1
    rw [hzu, hz₀] at hanc
    exact False.elim hanc.not_parent
  | cons r rest' ih =>
    intro z q hanc hap hsp
    obtain ⟨q', hstA, hap'⟩ := hap
    obtain ⟨hancU, z', hrlt, hraw0, hsp'⟩ := hsp
    rcases hraw0 with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g1, k1, w1, hz', e, he, hg1, hk1, hcr⟩ |
      ⟨g1, k1, u1, hzChild, e, he, hg1, hk1, hcr⟩ | ⟨rnom, hzNom, _, _, _, _⟩ |
      ⟨rnom, hzNom, _, _, _, _⟩
    · have hraw : rawRel c st crit v₀ hcl (c.role r) z z := Or.inl ⟨rfl, ρ, hρ, hcr⟩
      obtain ⟨w₁, b, w₂, qMid, qAfter, heq, h1, h2, h3, h4, h5, h6, h7⟩ := ih z q' hanc hap' hsp'
      exact ⟨r :: w₁, b, w₂, qMid, qAfter, by simp [heq],
        ⟨hanc, z, hrlt, hraw, h1⟩, ⟨q', hstA, h2⟩, h3, h4, h5, h6, h7⟩
    · have hraw : rawRel c st crit v₀ hcl (c.role r) z z' := Or.inr (.inl ⟨g1, k1, w1, hz', e, he, hg1, hk1, hcr⟩)
      have hanc' : RawAnc z₀.val z'.val := by rw [hz']; exact .child hanc
      obtain ⟨w₁, b, w₂, qMid, qAfter, heq, h1, h2, h3, h4, h5, h6, h7⟩ := ih z' q' hanc' hap' hsp'
      exact ⟨r :: w₁, b, w₂, qMid, qAfter, by simp [heq],
        ⟨hanc, z', hrlt, hraw, h1⟩, ⟨q', hstA, h2⟩, h3, h4, h5, h6, h7⟩
    · have hraw : rawRel c st crit v₀ hcl (c.role r) z z' := Or.inr (.inr (.inl ⟨g1, k1, u1, hzChild, e, he, hg1, hk1, hcr⟩))
      by_cases hzeq : z.val = z₀.val
      · have hzEq : z = z₀ := Subtype.ext hzeq
        have hchEq : RawObj.child z'.val g1 k1 u1 = RawObj.child u.val g k w' := by
          rw [← hzChild, hzeq, hz₀]
        injection hchEq with hpx hgEq _ _
        have hz'Eq : z' = u := Subtype.ext hpx
        subst hzEq; rw [hz'Eq] at he hsp'
        have hwf := hcl.outWf _ u.2.active e he
        have hinv := c.index_inverse_sound hwf.2.1
        have hinvRole : c.role (c.index.inverse.getD e.role e.role) = c.role r := by
          have h2 := hinv.2
          change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
          rw [h2, hcr, flipRole_flip]
        have hbEq : c.index.inverse.getD e.role e.role = r :=
          hcore.canon.role_inj hinv.1 hrlt hinvRole
        exact ⟨[], r, rest', q, q', rfl, ⟨rfl, .refl _⟩, rfl, hstA, hrlt,
          ⟨e, he, hg1.trans hgEq, hbEq⟩, hap', hsp'⟩
      · have hanc' : RawAnc z₀.val z'.val :=
          RawAnc.of_child_ne (hzChild ▸ hanc) (hzChild ▸ hzeq)
        obtain ⟨w₁, b, w₂, qMid, qAfter, heq, h1, h2, h3, h4, h5, h6, h7⟩ := ih z' q' hanc' hap' hsp'
        exact ⟨r :: w₁, b, w₂, qMid, qAfter, by simp [heq],
          ⟨hanc, z', hrlt, hraw, h1⟩, ⟨q', hstA, h2⟩, h3, h4, h5, h6, h7⟩
    · -- Forward nominal: impossible because `SubtreePath u.val rest' z' u` needs `RawAnc u.val z'.val`
      have hancZ' : RawAnc u.val z'.val := by
        cases rest' with
        | nil => exact hsp'.2
        | cons _ _ => exact hsp'.1
      obtain ⟨p', g', k', w'', huC⟩ := huCh
      rw [huC, hzNom] at hancZ'
      exact False.elim hancZ'.not_nom_of_child
    · rw [hz₀, hzNom] at hanc
      exact False.elim hanc.not_nom_of_child

private theorem subtree_roundtrip {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c) {auto : RoleAuto} :
    ∀ (n : Nat) (w : List Nat), w.length ≤ n →
    ∀ (u : UnravelObj c st crit v₀ hcl) (q1 q2 : Nat),
      (∃ p' g' k' w'', u.val = .child p' g' k' w'') →
      SubtreePath u.val w u u →
      AutoPath auto q1 w q2 →
      RoundTrip c st crit auto (objProj u) q1 q2 := by
  intro n
  induction n with
  | zero =>
    intro w hlen u q1 q2 _ _ hap
    cases w with
    | nil => subst hap; exact .refl _ _
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro w hlen u q1 q2 huCh hsp hap
    cases w with
    | nil => subst hap; exact .refl _ _
    | cons a rest =>
      obtain ⟨q', hstA, hap'⟩ := hap
      obtain ⟨_, z₁, halt, hraw, hsp'⟩ := hsp
      have hancZ₁ : RawAnc u.val z₁.val := by
        cases rest with
        | nil => exact hsp'.2
        | cons _ _ => exact hsp'.1
      rcases hraw with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g, k, w', hz₁, e1, he1, hg, _, hcr⟩ |
        ⟨g, k, u1, huChild, _, _, _, _, _⟩ | ⟨rnom, hzNom, _, _, _, _⟩ |
        ⟨rnom, huNom, _, _, _, _⟩
      · have hρEq : ρ = a := hcore.canon.role_inj (hcl.loopsWf _ u.2.active ρ hρ) halt hcr
        subst hρEq
        exact .trans (.loop hρ hstA)
          (ih rest (by simp at hlen; omega) u q' q2 huCh hsp' hap')
      · have ht := rawRel_child_target_eq hz₁ he1 hg
        have hwf1 := hcl.outWf _ u.2.active e1 he1
        have hre1 : e1.role = a := hcore.canon.role_inj hwf1.2.1 halt hcr
        subst hre1
        have hnoNomZ₁ : ¬ hasPosNom c st e1.target := by
          rw [ht]
          have := z₁.2; rw [hz₁] at this
          cases this with | child _ hno _ => simpa [objProj, hz₁, rawProj] using hno
        obtain ⟨w₁, b, w₂, qMid, qAfter, heq, hsp1, hap1, hstb, _, ⟨e2, he2, hg2, hbEq⟩, hap2, hsp2⟩ :=
          split_subtree_of_subtree hcore hz₁ huCh rest z₁ q' (.refl _) hap' hsp'
        have hlen1 : w₁.length ≤ n := by
          have : rest.length = w₁.length + (w₂.length + 1) := by rw [heq]; simp
          simp at hlen; omega
        have hlen2 : w₂.length ≤ n := by
          have : rest.length = w₁.length + (w₂.length + 1) := by rw [heq]; simp
          simp at hlen; omega
        have hrt1 : RoundTrip c st crit auto e1.target q' qMid := by
          rw [ht]
          exact ih w₁ hlen1 z₁ q' qMid ⟨u.val, g, k, w', hz₁⟩ hsp1 hap1
        have hexc : RoundTrip c st crit auto (objProj u) q1 qAfter :=
          .excursion he1 he2 (hg.trans hg2.symm) (hcl.activeOut _ u.2.active e1 he1)
            hnoNomZ₁ hstA hrt1 (hbEq.symm ▸ hstb)
        exact .trans hexc (ih w₂ hlen2 u qAfter q2 huCh hsp2 hap2)
      · rw [huChild] at hancZ₁
        exact False.elim hancZ₁.not_parent
      · obtain ⟨p', g', k', w'', huC⟩ := huCh
        rw [huC, hzNom] at hancZ₁
        exact False.elim hancZ₁.not_nom_of_child
      · obtain ⟨p', g', k', w'', huC⟩ := huCh
        rw [huC] at huNom; cases huNom

private theorem treeAutoAllClosed_sound {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c) {auto : RoleAuto}
    (hcert : RoleAutoCert c auto) {ρ' g : Nat} (hρ' : ρ' < c.table.roles.size)
    {x y : UnravelObj c st crit v₀ hcl}
    (hclosed : TreeAutoAllClosed c st crit auto (objProj x) ρ' g)
    (hrel : ClosedRel c st crit v₀ hcl (c.role ρ') x y) :
    g ∈ st.labels.getD (objProj y) {} := by
  obtain ⟨R, hstart, hacc, hRT, hUp, hDown⟩ := hclosed
  rw [objProj_canonNom x] at hstart
  obtain ⟨w, _, haw0, hpath0⟩ := closedRel_to_autoWord hcore hcert hρ' hrel
  have hind : ∀ (n : Nat) (w : List Nat), w.length ≤ n →
      ∀ (q : Nat) (d : Bool) (z : UnravelObj c st crit v₀ hcl),
        R (objProj z) q d →
        (d = true → NoReturnToParent z.val w z y ∧ ∀ r, z.val ≠ .nom r) →
        AutoWord auto q w →
        rawIdPath c st crit v₀ hcl w z y →
        g ∈ st.labels.getD (objProj y) {} := by
    intro n
    induction n with
    | zero =>
      intro w hlen q d z hR _ haw hp
      cases w with
      | nil =>
        cases hp; cases haw with | nil hnull => exact hacc (objProj y) q d hR hnull
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro w hlen q d z hR hdt haw hp
      cases w with
      | nil =>
        cases hp; cases haw with | nil hnull => exact hacc (objProj y) q d hR hnull
      | cons a rest =>
        cases haw with
        | @cons _ _ q' _ hstA haw' =>
          cases d with
          | false =>
            obtain ⟨z₁, halt, hraw, hp'⟩ := hp
            rcases hraw with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g1, k1, w1, hz₁, e1, he1, hg1, _, hcr⟩ |
              ⟨g1, k1, u1, hzChild, e, he, hg1, _, hcr⟩ | ⟨rnom, hzNom, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
              ⟨rnom, hzNom, e, he, ⟨hnom, hcanon⟩, hcr⟩
            · -- Loop
              have hρEq : ρ = a := hcore.canon.role_inj (hcl.loopsWf _ z.2.active ρ hρ) halt hcr
              subst hρEq
              exact ih rest (by simp at hlen; omega) q' false z (hRT _ _ _ false hR (.loop hρ hstA))
                (by simp) haw' hp'
            · -- Down tree edge
              have ht := rawRel_child_target_eq hz₁ he1 hg1
              have hwf1 := hcl.outWf _ z.2.active e1 he1
              have hre1 : e1.role = a := hcore.canon.role_inj hwf1.2.1 halt hcr
              subst hre1
              have hnoNomZ₁ : ¬ hasPosNom c st (objProj z₁) := fun h => by
                obtain ⟨r, hr⟩ := z₁.2.hasPosNom_iff.mp h; rw [hz₁] at hr; cases hr
              rcases split_subtree_exit hcore hz₁ rest z₁ q' (.refl _) haw' hp' with
                hnr | ⟨w₁, b, w₂, qMid, qAfter, heq, hsp1, hap1, hstb, _, ⟨e2, he2, hg2, hbEq⟩, haw2, hp2⟩
              · have hdown : CanonDownStep c st crit (objProj z) e1.role (objProj z₁) :=
                  ⟨e1, he1, hcl.activeOut _ z.2.active e1 he1, rfl, by rw [ht]; exact z₁.2.canonNom_eq⟩
                have hRz₁ : R (objProj z₁) q' true :=
                  (hDown _ _ false hR _ _ z₁.2.active z₁.2.canonNom_eq hdown q' hstA).2 hnoNomZ₁
                exact ih rest (by simp at hlen; omega) q' true z₁ hRz₁
                  (fun _ => ⟨hnr, fun r hr => by rw [hz₁] at hr; cases hr⟩) haw' hp'
              · have hrt1 : RoundTrip c st crit auto e1.target q' qMid := by
                  rw [ht]
                  exact subtree_roundtrip hcore w₁.length w₁ (Nat.le_refl _) z₁ q' qMid
                    ⟨z.val, g1, k1, w1, hz₁⟩ hsp1 hap1
                have hexc : RoundTrip c st crit auto (objProj z) q qAfter :=
                  .excursion he1 he2 (hg1.trans hg2.symm) (hcl.activeOut _ z.2.active e1 he1)
                    (ht.symm ▸ hnoNomZ₁) hstA hrt1 (hbEq.symm ▸ hstb)
                have hlen2 : w₂.length ≤ n := by
                  have : rest.length = w₁.length + (w₂.length + 1) := by rw [heq]; simp
                  simp at hlen; omega
                exact ih w₂ hlen2 qAfter false z (hRT _ _ _ false hR hexc) (by simp) haw2 hp2
            · -- Up tree edge
              have ht := rawRel_child_target_eq (x := z₁) (y := z) hzChild he hg1
              have hwf := hcl.outWf _ z₁.2.active e he
              have hinn := hwf.2.2.2.1; rw [ht] at hinn
              have hinv := c.index_inverse_sound hwf.2.1
              have hinvRole : c.role (c.index.inverse.getD e.role e.role) = c.role a := by
                have h2 := hinv.2
                change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
                rw [h2, hcr, flipRole_flip]
              have haEq : c.index.inverse.getD e.role e.role = a :=
                hcore.canon.role_inj hinv.1 halt hinvRole
              have hup : CanonUpStep c st crit (objProj z) a (objProj z₁) :=
                ⟨objProj z, e.role, z.2.active, z.2.canonNom_eq, hinn, haEq⟩
              exact ih rest (by simp at hlen; omega) q' false z₁
                (hUp _ _ hR _ _ z₁.2.active z₁.2.canonNom_eq hup q' hstA) (by simp) haw' hp'
            · -- Forward nominal edge
              have hwAct := hcl.activeOut _ z.2.active e he
              have hwf := hcl.outWf _ z.2.active e he
              have hre : e.role = a := hcore.canon.role_inj hwf.2.1 halt hcr
              have hwCan : canonNom c st crit e.target = objProj z₁ := by
                simp only [objProj, hzNom, rawProj]
                exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
              have hdown : CanonDownStep c st crit (objProj z) a (objProj z₁) :=
                ⟨e, he, hwAct, hre, hwCan⟩
              have hnomZ₁ : hasPosNom c st (objProj z₁) := z₁.2.hasPosNom_iff.mpr ⟨rnom, hzNom⟩
              exact ih rest (by simp at hlen; omega) q' false z₁
                ((hDown _ _ false hR _ _ z₁.2.active z₁.2.canonNom_eq hdown q' hstA).1 hnomZ₁)
                (by simp) haw' hp'
            · -- Backward nominal edge
              have hwAct := hcl.activeOut _ z₁.2.active e he
              have hwf := hcl.outWf _ z₁.2.active e he
              have hwCan : canonNom c st crit e.target = objProj z := by
                simp only [objProj, hzNom, rawProj]
                exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
              have hinv := c.index_inverse_sound hwf.2.1
              have hinvRole : c.role (c.index.inverse.getD e.role e.role) = c.role a := by
                have h2 := hinv.2
                change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
                rw [h2, hcr, flipRole_flip]
              have haEq : c.index.inverse.getD e.role e.role = a :=
                hcore.canon.role_inj hinv.1 halt hinvRole
              have hup : CanonUpStep c st crit (objProj z) a (objProj z₁) :=
                ⟨e.target, e.role, hwAct, hwCan, hwf.2.2.2.1, haEq⟩
              exact ih rest (by simp at hlen; omega) q' false z₁
                (hUp _ _ hR _ _ z₁.2.active z₁.2.canonNom_eq hup q' hstA) (by simp) haw' hp'
          | true =>
            obtain ⟨hnr0, hnoNomZ⟩ := hdt rfl
            obtain ⟨_, z₁, halt, hraw, hdisj⟩ := hnr0
            rcases hdisj with ⟨⟨rnom, hzNom⟩, hdown, _, hp'⟩ | ⟨hancZ₁, hnr'⟩
            · -- Forward nominal edge exits `NoReturnToParent` and resets `d = false`
              have hnomZ₁ : hasPosNom c st (objProj z₁) := z₁.2.hasPosNom_iff.mpr ⟨rnom, hzNom⟩
              exact ih rest (by simp at hlen; omega) q' false z₁
                ((hDown _ _ true hR _ _ z₁.2.active z₁.2.canonNom_eq hdown q' hstA).1 hnomZ₁)
                (by simp) haw' hp'
            · rcases hraw with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g1, k1, w1, hz₁, e1, he1, hg1, _, hcr⟩ |
                ⟨_, _, _, hzChild, _, _, _, _, _⟩ | ⟨rnom, hzNom, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
                ⟨rnom, hzNom, _, _, _, _⟩
              · -- Loop
                have hρEq : ρ = a := hcore.canon.role_inj (hcl.loopsWf _ z.2.active ρ hρ) halt hcr
                subst hρEq
                exact ih rest (by simp at hlen; omega) q' true z (hRT _ _ _ true hR (.loop hρ hstA))
                  (fun _ => ⟨hnr', hnoNomZ⟩) haw' (rawIdPath_of_noReturn hnr')
              · -- Down tree edge
                have ht := rawRel_child_target_eq hz₁ he1 hg1
                have hwf1 := hcl.outWf _ z.2.active e1 he1
                have hre1 : e1.role = a := hcore.canon.role_inj hwf1.2.1 halt hcr
                subst hre1
                have hnoNomZ₁ : ¬ hasPosNom c st (objProj z₁) := fun h => by
                  obtain ⟨r, hr⟩ := z₁.2.hasPosNom_iff.mp h; rw [hz₁] at hr; cases hr
                rcases split_subtree_of_noReturn hcore hz₁ hnoNomZ rest z₁ q' (.refl _) haw' hnr' with
                  hnr1 | ⟨w₁, b, w₂, qMid, qAfter, heq, hsp1, hap1, hstb, _, ⟨e2, he2, hg2, hbEq⟩, haw2, hnr2⟩
                · have hdown : CanonDownStep c st crit (objProj z) e1.role (objProj z₁) :=
                    ⟨e1, he1, hcl.activeOut _ z.2.active e1 he1, rfl, by rw [ht]; exact z₁.2.canonNom_eq⟩
                  have hRz₁ : R (objProj z₁) q' true :=
                    (hDown _ _ true hR _ _ z₁.2.active z₁.2.canonNom_eq hdown q' hstA).2 hnoNomZ₁
                  exact ih rest (by simp at hlen; omega) q' true z₁ hRz₁
                    (fun _ => ⟨hnr1, fun r hr => by rw [hz₁] at hr; cases hr⟩) haw' (rawIdPath_of_noReturn hnr1)
                · have hrt1 : RoundTrip c st crit auto e1.target q' qMid := by
                    rw [ht]
                    exact subtree_roundtrip hcore w₁.length w₁ (Nat.le_refl _) z₁ q' qMid
                      ⟨z.val, g1, k1, w1, hz₁⟩ hsp1 hap1
                  have hexc : RoundTrip c st crit auto (objProj z) q qAfter :=
                    .excursion he1 he2 (hg1.trans hg2.symm) (hcl.activeOut _ z.2.active e1 he1)
                      (ht.symm ▸ hnoNomZ₁) hstA hrt1 (hbEq.symm ▸ hstb)
                  have hlen2 : w₂.length ≤ n := by
                    have : rest.length = w₁.length + (w₂.length + 1) := by rw [heq]; simp
                    simp at hlen; omega
                  exact ih w₂ hlen2 qAfter true z (hRT _ _ _ true hR hexc)
                    (fun _ => ⟨hnr2, hnoNomZ⟩) haw2 (rawIdPath_of_noReturn hnr2)
              · -- Up tree edge: impossible because `RawAnc z.val z₁.val` and `z.val = .child z₁.val ...`
                rw [hzChild] at hancZ₁
                exact False.elim hancZ₁.not_parent
              · -- Forward nominal edge
                have hwAct := hcl.activeOut _ z.2.active e he
                have hwf := hcl.outWf _ z.2.active e he
                have hre : e.role = a := hcore.canon.role_inj hwf.2.1 halt hcr
                have hwCan : canonNom c st crit e.target = objProj z₁ := by
                  simp only [objProj, hzNom, rawProj]
                  exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
                have hdown : CanonDownStep c st crit (objProj z) a (objProj z₁) :=
                  ⟨e, he, hwAct, hre, hwCan⟩
                have hnomZ₁ : hasPosNom c st (objProj z₁) := z₁.2.hasPosNom_iff.mpr ⟨rnom, hzNom⟩
                exact ih rest (by simp at hlen; omega) q' false z₁
                  ((hDown _ _ true hR _ _ z₁.2.active z₁.2.canonNom_eq hdown q' hstA).1 hnomZ₁)
                  (by simp) haw' (rawIdPath_of_noReturn hnr')
              · -- Backward nominal: impossible since `z.val ≠ .nom rnom`
                exact False.elim (hnoNomZ rnom hzNom)
  exact hind w.length w (Nat.le_refl _) (auto.init.getD ρ' 0) false x hstart (by simp) haw0 hpath0

theorem treeAutoExistClosed_contradiction {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c) {auto : RoleAuto}
    (hcert : RoleAutoCert c auto) {ρ f : Nat} (hρ : ρ < c.table.roles.size)
    {x y : UnravelObj c st crit v₀ hcl}
    (hclosed : TreeAutoExistClosed c st crit auto (objProj x) ρ f)
    (hrel : ClosedRel c st crit v₀ hcl (c.role ρ) x y)
    (hf : f ∈ st.labels.getD (objProj y) {}) : False := by
  obtain ⟨B, hnotB, haccB, hRTB, hUpB, hDownB⟩ := hclosed
  rw [objProj_canonNom x] at hnotB
  obtain ⟨w, _, haw0, hpath0⟩ := closedRel_to_autoWord hcore hcert hρ hrel
  have hind : ∀ (n : Nat) (w : List Nat), w.length ≤ n →
      ∀ (q : Nat) (d : Bool) (z : UnravelObj c st crit v₀ hcl),
        AutoReach auto (auto.init.getD ρ 0) q →
        (d = true → NoReturnToParent z.val w z y ∧ ∀ r, z.val ≠ .nom r) →
        AutoWord auto q w →
        rawIdPath c st crit v₀ hcl w z y →
        B (objProj z) q d := by
    intro n
    induction n with
    | zero =>
      intro w hlen q d z hreach _ haw hp
      cases w with
      | nil =>
        cases hp; cases haw with
        | nil hnull => exact haccB (objProj y) q d y.2.active y.2.canonNom_eq hreach hnull hf
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro w hlen q d z hreach hdt haw hp
      cases w with
      | nil =>
        cases hp; cases haw with
        | nil hnull => exact haccB (objProj y) q d y.2.active y.2.canonNom_eq hreach hnull hf
      | cons a rest =>
        cases haw with
        | @cons _ _ q' _ hstA haw' =>
          cases d with
          | false =>
            obtain ⟨z₁, halt, hraw, hp'⟩ := hp
            rcases hraw with ⟨rfl, ρ₀, hρ₀, hcr⟩ | ⟨g1, k1, w1, hz₁, e1, he1, hg1, _, hcr⟩ |
              ⟨g1, k1, u1, hzChild, e, he, hg1, _, hcr⟩ | ⟨rnom, hzNom, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
              ⟨rnom, hzNom, e, he, ⟨hnom, hcanon⟩, hcr⟩
            · have hρEq : ρ₀ = a := hcore.canon.role_inj (hcl.loopsWf _ z.2.active ρ₀ hρ₀) halt hcr
              subst hρEq
              exact hRTB _ _ _ false z.2.active z.2.canonNom_eq hreach (.loop hρ₀ hstA)
                (ih rest (by simp at hlen; omega) q' false z (.step hreach hstA) (by simp) haw' hp')
            · have ht := rawRel_child_target_eq hz₁ he1 hg1
              have hwf1 := hcl.outWf _ z.2.active e1 he1
              have hre1 : e1.role = a := hcore.canon.role_inj hwf1.2.1 halt hcr
              subst hre1
              have hnoNomZ₁ : ¬ hasPosNom c st (objProj z₁) := fun h => by
                obtain ⟨r, hr⟩ := z₁.2.hasPosNom_iff.mp h; rw [hz₁] at hr; cases hr
              rcases split_subtree_exit hcore hz₁ rest z₁ q' (.refl _) haw' hp' with
                hnr | ⟨w₁, b, w₂, qMid, qAfter, heq, hsp1, hap1, hstb, _, ⟨e2, he2, hg2, hbEq⟩, haw2, hp2⟩
              · have hrevDown : CanonRevDownStep c st crit (objProj z₁) e1.role (objProj z) :=
                  ⟨objProj z₁, z₁.2.active, z₁.2.canonNom_eq, ht ▸ hwf1.2.2.2.1⟩
                exact hDownB _ _ _ _ _ false z.2.active z.2.canonNom_eq z₁.2.active z₁.2.canonNom_eq
                  hreach hrevDown hstA (.inr ⟨hnoNomZ₁,
                    ih rest (by simp at hlen; omega) q' true z₁ (.step hreach hstA)
                      (fun _ => ⟨hnr, fun r hr => by rw [hz₁] at hr; cases hr⟩) haw' hp'⟩)
              · have hrt1 : RoundTrip c st crit auto e1.target q' qMid := by
                  rw [ht]
                  exact subtree_roundtrip hcore w₁.length w₁ (Nat.le_refl _) z₁ q' qMid
                    ⟨z.val, g1, k1, w1, hz₁⟩ hsp1 hap1
                have hexc : RoundTrip c st crit auto (objProj z) q qAfter :=
                  .excursion he1 he2 (hg1.trans hg2.symm) (hcl.activeOut _ z.2.active e1 he1)
                    (ht.symm ▸ hnoNomZ₁) hstA hrt1 (hbEq.symm ▸ hstb)
                have hreachAfter : AutoReach auto (auto.init.getD ρ 0) qAfter :=
                  .step (hap1.reach (.step hreach hstA)) hstb
                have hlen2 : w₂.length ≤ n := by
                  have : rest.length = w₁.length + (w₂.length + 1) := by rw [heq]; simp
                  simp at hlen; omega
                exact hRTB _ _ _ false z.2.active z.2.canonNom_eq hreach hexc
                  (ih w₂ hlen2 qAfter false z hreachAfter (by simp) haw2 hp2)
            · have ht := rawRel_child_target_eq (x := z₁) (y := z) hzChild he hg1
              have hwf := hcl.outWf _ z₁.2.active e he
              have htAct := hcl.activeOut _ z₁.2.active e he
              have htCan : canonNom c st crit e.target = objProj z := by rw [ht]; exact z.2.canonNom_eq
              have hinv := c.index_inverse_sound hwf.2.1
              have hinvRole : c.role (c.index.inverse.getD e.role e.role) = c.role a := by
                have h2 := hinv.2
                change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
                rw [h2, hcr, flipRole_flip]
              have haEq : c.index.inverse.getD e.role e.role = a :=
                hcore.canon.role_inj hinv.1 halt hinvRole
              have hrevUp : CanonRevUpStep c st crit (objProj z₁) a (objProj z) :=
                ⟨e, he, htAct, htCan, haEq⟩
              exact hUpB _ _ _ _ _ z.2.active z.2.canonNom_eq z₁.2.active z₁.2.canonNom_eq
                hreach hrevUp hstA (ih rest (by simp at hlen; omega) q' false z₁ (.step hreach hstA) (by simp) haw' hp')
            · have hwAct := hcl.activeOut _ z.2.active e he
              have hwf := hcl.outWf _ z.2.active e he
              have hre : e.role = a := hcore.canon.role_inj hwf.2.1 halt hcr
              have hwCan : canonNom c st crit e.target = objProj z₁ := by
                simp only [objProj, hzNom, rawProj]
                exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
              have hrevDown : CanonRevDownStep c st crit (objProj z₁) a (objProj z) :=
                ⟨e.target, hwAct, hwCan, hre ▸ hwf.2.2.2.1⟩
              have hnomZ₁ : hasPosNom c st (objProj z₁) := z₁.2.hasPosNom_iff.mpr ⟨rnom, hzNom⟩
              exact hDownB _ _ _ _ _ false z.2.active z.2.canonNom_eq z₁.2.active z₁.2.canonNom_eq
                hreach hrevDown hstA (.inl ⟨hnomZ₁,
                  ih rest (by simp at hlen; omega) q' false z₁ (.step hreach hstA) (by simp) haw' hp'⟩)
            · have hwAct := hcl.activeOut _ z₁.2.active e he
              have hwf := hcl.outWf _ z₁.2.active e he
              have hwCan : canonNom c st crit e.target = objProj z := by
                simp only [objProj, hzNom, rawProj]
                exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
              have hinv := c.index_inverse_sound hwf.2.1
              have hinvRole : c.role (c.index.inverse.getD e.role e.role) = c.role a := by
                have h2 := hinv.2
                change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
                rw [h2, hcr, flipRole_flip]
              have haEq : c.index.inverse.getD e.role e.role = a :=
                hcore.canon.role_inj hinv.1 halt hinvRole
              have hrevUp : CanonRevUpStep c st crit (objProj z₁) a (objProj z) :=
                ⟨e, he, hwAct, hwCan, haEq⟩
              exact hUpB _ _ _ _ _ z.2.active z.2.canonNom_eq z₁.2.active z₁.2.canonNom_eq
                hreach hrevUp hstA (ih rest (by simp at hlen; omega) q' false z₁ (.step hreach hstA) (by simp) haw' hp')
          | true =>
            obtain ⟨hnr0, hnoNomZ⟩ := hdt rfl
            obtain ⟨_, z₁, halt, hraw, hdisj⟩ := hnr0
            rcases hdisj with ⟨⟨rnom, hzNom⟩, _, hrevDown, hp'⟩ | ⟨hancZ₁, hnr'⟩
            · have hnomZ₁ : hasPosNom c st (objProj z₁) := z₁.2.hasPosNom_iff.mpr ⟨rnom, hzNom⟩
              exact hDownB _ _ _ _ _ true z.2.active z.2.canonNom_eq z₁.2.active z₁.2.canonNom_eq
                hreach hrevDown hstA (.inl ⟨hnomZ₁,
                  ih rest (by simp at hlen; omega) q' false z₁ (.step hreach hstA) (by simp) haw' hp'⟩)
            · rcases hraw with ⟨rfl, ρ₀, hρ₀, hcr⟩ | ⟨g1, k1, w1, hz₁, e1, he1, hg1, _, hcr⟩ |
                ⟨_, _, _, hzChild, _, _, _, _, _⟩ | ⟨rnom, hzNom, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
                ⟨rnom, hzNom, _, _, _, _⟩
              · have hρEq : ρ₀ = a := hcore.canon.role_inj (hcl.loopsWf _ z.2.active ρ₀ hρ₀) halt hcr
                subst hρEq
                exact hRTB _ _ _ true z.2.active z.2.canonNom_eq hreach (.loop hρ₀ hstA)
                  (ih rest (by simp at hlen; omega) q' true z (.step hreach hstA)
                    (fun _ => ⟨hnr', hnoNomZ⟩) haw' (rawIdPath_of_noReturn hnr'))
              · have ht := rawRel_child_target_eq hz₁ he1 hg1
                have hwf1 := hcl.outWf _ z.2.active e1 he1
                have hre1 : e1.role = a := hcore.canon.role_inj hwf1.2.1 halt hcr
                subst hre1
                have hnoNomZ₁ : ¬ hasPosNom c st (objProj z₁) := fun h => by
                  obtain ⟨r, hr⟩ := z₁.2.hasPosNom_iff.mp h; rw [hz₁] at hr; cases hr
                rcases split_subtree_of_noReturn hcore hz₁ hnoNomZ rest z₁ q' (.refl _) haw' hnr' with
                  hnr1 | ⟨w₁, b, w₂, qMid, qAfter, heq, hsp1, hap1, hstb, _, ⟨e2, he2, hg2, hbEq⟩, haw2, hnr2⟩
                · have hrevDown : CanonRevDownStep c st crit (objProj z₁) e1.role (objProj z) :=
                    ⟨objProj z₁, z₁.2.active, z₁.2.canonNom_eq, ht ▸ hwf1.2.2.2.1⟩
                  exact hDownB _ _ _ _ _ true z.2.active z.2.canonNom_eq z₁.2.active z₁.2.canonNom_eq
                    hreach hrevDown hstA (.inr ⟨hnoNomZ₁,
                      ih rest (by simp at hlen; omega) q' true z₁ (.step hreach hstA)
                        (fun _ => ⟨hnr1, fun r hr => by rw [hz₁] at hr; cases hr⟩) haw' (rawIdPath_of_noReturn hnr1)⟩)
                · have hrt1 : RoundTrip c st crit auto e1.target q' qMid := by
                    rw [ht]
                    exact subtree_roundtrip hcore w₁.length w₁ (Nat.le_refl _) z₁ q' qMid
                      ⟨z.val, g1, k1, w1, hz₁⟩ hsp1 hap1
                  have hexc : RoundTrip c st crit auto (objProj z) q qAfter :=
                    .excursion he1 he2 (hg1.trans hg2.symm) (hcl.activeOut _ z.2.active e1 he1)
                      (ht.symm ▸ hnoNomZ₁) hstA hrt1 (hbEq.symm ▸ hstb)
                  have hreachAfter : AutoReach auto (auto.init.getD ρ 0) qAfter :=
                    .step (hap1.reach (.step hreach hstA)) hstb
                  have hlen2 : w₂.length ≤ n := by
                    have : rest.length = w₁.length + (w₂.length + 1) := by rw [heq]; simp
                    simp at hlen; omega
                  exact hRTB _ _ _ true z.2.active z.2.canonNom_eq hreach hexc
                    (ih w₂ hlen2 qAfter true z hreachAfter
                      (fun _ => ⟨hnr2, hnoNomZ⟩) haw2 (rawIdPath_of_noReturn hnr2))
              · rw [hzChild] at hancZ₁
                exact False.elim hancZ₁.not_parent
              · have hwAct := hcl.activeOut _ z.2.active e he
                have hwf := hcl.outWf _ z.2.active e he
                have hre : e.role = a := hcore.canon.role_inj hwf.2.1 halt hcr
                have hwCan : canonNom c st crit e.target = objProj z₁ := by
                  simp only [objProj, hzNom, rawProj]
                  exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
                have hrevDown : CanonRevDownStep c st crit (objProj z₁) a (objProj z) :=
                  ⟨e.target, hwAct, hwCan, hre ▸ hwf.2.2.2.1⟩
                have hnomZ₁ : hasPosNom c st (objProj z₁) := z₁.2.hasPosNom_iff.mpr ⟨rnom, hzNom⟩
                exact hDownB _ _ _ _ _ true z.2.active z.2.canonNom_eq z₁.2.active z₁.2.canonNom_eq
                  hreach hrevDown hstA (.inl ⟨hnomZ₁,
                    ih rest (by simp at hlen; omega) q' false z₁ (.step hreach hstA) (by simp) haw' (rawIdPath_of_noReturn hnr')⟩)
              · exact False.elim (hnoNomZ rnom hzNom)
  exact hnotB (hind w.length w (Nat.le_refl _) (auto.init.getD ρ 0) false x (.refl _) (by simp) haw0 hpath0)

private theorem anyAutoAllClosed_sound {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c) {auto : RoleAuto}
    (hcert : RoleAutoCert c auto) {ρ' g : Nat} (hρ' : ρ' < c.table.roles.size)
    {x y : UnravelObj c st crit v₀ hcl}
    (hclosed : AnyAutoAllClosed c st crit auto (objProj x) ρ' g)
    (hrel : ClosedRel c st crit v₀ hcl (c.role ρ') x y) :
    g ∈ st.labels.getD (objProj y) {} :=
  hclosed.elim (fun h => autoAllClosed_sound hcore hcert hρ' h hrel)
    (fun h => treeAutoAllClosed_sound hcore hcert hρ' h hrel)

theorem anyAutoExistClosed_contradiction {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c) {auto : RoleAuto}
    (hcert : RoleAutoCert c auto) {ρ f : Nat} (hρ : ρ < c.table.roles.size)
    {x y : UnravelObj c st crit v₀ hcl}
    (hclosed : AnyAutoExistClosed c st crit auto (objProj x) ρ f)
    (hrel : ClosedRel c st crit v₀ hcl (c.role ρ) x y)
    (hf : f ∈ st.labels.getD (objProj y) {}) : False :=
  hclosed.elim (fun h => autoExistClosed_contradiction hcore hcert hρ h hrel hf)
    (fun h => treeAutoExistClosed_contradiction hcore hcert hρ h hrel hf)

theorem unravel_all_closed {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {x y : UnravelObj c st crit v₀ hcl} {j ρ' g : Nat}
    (hj : j ∈ st.labels.getD (objProj x) {})
    (hnd : c.table.nodes.getD j .top = .all ρ' g)
    (hrel : ClosedRel c st crit v₀ hcl (c.role ρ') x y) :
    labeledAlternative c.table (st.labels.getD (objProj y) {}) c.table.nodes.size g = true := by
  have hρ'lt : ρ' < c.table.roles.size := by
    have hjlt := hcl.labelInBounds _ x.2.active j hj
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
    have hget : c.table.nodes[j] = .all ρ' g := by
      simpa [Array.getD_eq_getD_getElem?, hjN] using hnd
    rw [hget] at hok
    obtain ⟨_, rr, _, hrr, _, _⟩ := hok
    exact Table.lt_of_getElem? hrr
  by_cases haff : AffectedRole p (c.role ρ')
  · rcases hcl.allChainClosed _ x.2.active j hj ρ' g hnd haff with
      hempty | ⟨auto, hcert, hautoCl⟩ | ⟨hnoNomX, hnc, hchCl⟩
    · -- No incident edges on `objProj x`; only a backward nominal edge via another node `w` can exist
      have hempty' : st.out.getD (objProj x) #[] = #[] ∧
          st.inn.getD (objProj x) #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD (objProj x) {} := hempty
      obtain ⟨r', z, hraw⟩ := closedRel_has_raw_step hcore hrel
      rcases hraw with ⟨rfl, ρ, hρ, _⟩ | ⟨_, _, _, _, e, he, _, _, _⟩ |
        ⟨_, _, _, hx, e, he, hg, _, _⟩ | ⟨_, _, e, he, _, _⟩ |
        ⟨rnom, hx, e, he, ⟨hnom, hcanon⟩, _⟩
      · exact False.elim (hempty'.2.2 ρ hρ)
      · exact False.elim (by rw [hempty'.1] at he; simp at he)
      · exfalso
        have ht := rawRel_child_target_eq (x := z) (y := x) hx he hg
        have hinn := (hcl.outWf _ z.2.active e he).2.2.2.1
        rw [ht, hempty'.2.1] at hinn; simp at hinn
      · exact False.elim (by rw [hempty'.1] at he; simp at he)
      · have hwAct := hcl.activeOut _ z.2.active e he
        have hsp := nomCanon_spec c hcl hwAct hnom
        have hjW : j ∈ st.labels.getD e.target {} := by
          have : j ∈ st.labels.getD (nomCanon c st crit e.target hcl hwAct hnom) {} := by
            simpa only [objProj, hx, rawProj, ← hcanon] using hj
          exact (hsp.2.2 j).mpr this
        rcases hcl.allChainClosed e.target hwAct j hjW ρ' g hnd haff with
          hemptyW | ⟨auto, hcert, hautoW⟩ | ⟨hnoW, _, _⟩
        · exfalso
          have hinn := (hcl.outWf _ z.2.active e he).2.2.2.1
          rw [hemptyW.2.1] at hinn; simp at hinn
        · have hcanEq : canonNom c st crit e.target = canonNom c st crit (objProj x) := by
            rw [objProj_canonNom x, canonNom_eq_nomCanon c hcl hwAct hnom, hcanon]
            simp only [objProj, hx, rawProj]
          have hautoX : AnyAutoAllClosed c st crit auto (objProj x) ρ' g := by
            rcases hautoW with h1 | h2
            · exact .inl (by unfold AutoAllClosed at h1 ⊢; rwa [← hcanEq])
            · exact .inr (by unfold TreeAutoAllClosed at h2 ⊢; rwa [← hcanEq])
          exact labeledAlternative_of_mem (anyAutoAllClosed_sound hcore hcert hρ'lt hautoX hrel)
        · exact False.elim (hnoW hnom)
    · exact labeledAlternative_of_mem (anyAutoAllClosed_sound hcore hcert hρ'lt hautoCl hrel)
    · obtain ⟨n, hn⟩ := hrel
      rcases closedRel_decomp hnc n _ x y hn with
        ⟨r₀, hraw, hsub⟩ | ⟨ch, hch, b, hsub, hcase⟩
      · exact all_of_rawRel_roleSubStar hcore hj hnd hraw hsub
      · rcases hcase with ⟨hbody, w, hlen, hw, hp⟩ | ⟨_, hp⟩
        · -- Transitive chain `ch.body = [h, h]`: `w` has length ≥ 2, all `≤ (ch.head, b)`
          cases w with
          | nil => simp at hlen
          | cons r₁ ws =>
            cases ws with
            | nil => simp at hlen
            | cons r₂ rest =>
              obtain ⟨z₁, hraw₁, z₂, hraw₂, _⟩ := hp
              have hsub₁ := hw r₁ (List.mem_cons_self ..)
              have hsub₂ := hw r₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hword : (if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body) =
                  [(ch.head, b), (ch.head, b)] := by
                rw [hbody]; cases b <;> simp [RoleChains.TransitivePaths.flipWord, Sabrina.ALC.converse]
              have ⟨hnoNom1, htwo⟩ := hchCl ch hch b hsub (ch.head, b) (ch.head, b) [] hword
              rcases rawRel_to_graphStep hnoNomX hraw₁ with
                ⟨fwd₁, ρ₁, hgs₁, hcr₁⟩ | ⟨ρ₁, w₁, hgs₁, hnom₁, hcr₁⟩
              · have hnoNomZ₁ : ¬ hasPosNom c st (objProj z₁) :=
                  hnoNom1 fwd₁ ρ₁ (objProj z₁) hgs₁ (hcr₁.symm ▸ hsub₁)
                rcases rawRel_to_graphStep hnoNomZ₁ hraw₂ with
                  ⟨fwd₂, ρ₂, hgs₂, hcr₂⟩ | ⟨ρ₂, w₂, hgs₂, _, hcr₂⟩
                · exact absurd hbody (htwo fwd₁ ρ₁ (objProj z₁) hgs₁ (hcr₁.symm ▸ hsub₁)
                    fwd₂ ρ₂ (objProj z₂) hgs₂ (hcr₂.symm ▸ hsub₂)).1
                · exact absurd hbody (htwo fwd₁ ρ₁ (objProj z₁) hgs₁ (hcr₁.symm ▸ hsub₁)
                    true ρ₂ w₂ hgs₂ (hcr₂.symm ▸ hsub₂)).1
              · exact absurd hnom₁ (hnoNom1 true ρ₁ w₁ hgs₁ (hcr₁.symm ▸ hsub₁))
        · -- Simple-body chain
          have hlen : (if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body).length ≥ 2 := by
            have := hcore.chainsGe2 ch hch
            cases b <;> simpa [flipWord_length] using this
          generalize hwordDef : (if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body) = word at hp hlen
          cases hweq : word with
          | nil => rw [hweq] at hlen; simp at hlen
          | cons r₁ ws =>
            cases ws with
            | nil => rw [hweq] at hlen; simp at hlen
            | cons r₂ rest =>
              rw [hweq] at hp
              obtain ⟨z₁, ⟨r₁', hraw₁, hsub₁⟩, z₂, ⟨r₂', hraw₂, hsub₂⟩, hrest⟩ := hp
              have ⟨hnoNom1, htwo⟩ := hchCl ch hch b hsub r₁ r₂ rest (hwordDef.trans hweq)
              rcases rawRel_to_graphStep hnoNomX hraw₁ with
                ⟨fwd₁, ρ₁, hgs₁, hcr₁⟩ | ⟨ρ₁, w₁, hgs₁, hnom₁, hcr₁⟩
              · have hnoNomZ₁ : ¬ hasPosNom c st (objProj z₁) :=
                  hnoNom1 fwd₁ ρ₁ (objProj z₁) hgs₁ (hcr₁.symm ▸ hsub₁)
                rcases rawRel_to_graphStep hnoNomZ₁ hraw₂ with
                  ⟨fwd₂, ρ₂, hgs₂, hcr₂⟩ | ⟨ρ₂, w₂, hgs₂, _, hcr₂⟩
                · obtain ⟨_, hrestNil, _, _, hgMem⟩ :=
                    htwo fwd₁ ρ₁ (objProj z₁) hgs₁ (hcr₁.symm ▸ hsub₁)
                      fwd₂ ρ₂ (objProj z₂) hgs₂ (hcr₂.symm ▸ hsub₂)
                  subst hrestNil
                  cases hrest
                  exact labeledAlternative_of_mem hgMem
                · obtain ⟨_, _, _, hfwd2, _⟩ :=
                    htwo fwd₁ ρ₁ (objProj z₁) hgs₁ (hcr₁.symm ▸ hsub₁)
                      true ρ₂ w₂ hgs₂ (hcr₂.symm ▸ hsub₂)
                  cases hfwd2
              · exact absurd hnom₁ (hnoNom1 true ρ₁ w₁ hgs₁ (hcr₁.symm ▸ hsub₁))
  · obtain ⟨r₀, hraw, hsub⟩ := closedRel_of_not_affected haff hrel
    exact all_of_rawRel_roleSubStar hcore hj hnd hraw hsub

/-! #### Role characteristics on `ClosedRel` -/

private theorem RawObj.sizeOf_child_gt (parent : RawObj) (g k w : Nat) :
    sizeOf parent < sizeOf (RawObj.child parent g k w) := by
  simp [RawObj.child.sizeOf_spec]; omega

theorem RawObj.child_ne_self (x : RawObj) (g k w : Nat) :
    x ≠ RawObj.child x g k w := by
  intro h
  have hlt := RawObj.sizeOf_child_gt x g k w
  rw [← h] at hlt
  omega

theorem RawObj.child_not_mutual {x y : RawObj} {g₁ k₁ w₁ g₂ k₂ w₂ : Nat}
    (h1 : y = .child x g₁ k₁ w₁) (h2 : x = .child y g₂ k₂ w₂) : False := by
  have hlt1 := RawObj.sizeOf_child_gt x g₁ k₁ w₁
  have hlt2 := RawObj.sizeOf_child_gt y g₂ k₂ w₂
  rw [← h1] at hlt1
  rw [← h2] at hlt2
  omega

theorem unravel_reflexive {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {r : IRI} (hr : r ∈ p.chars.reflexive) (x : UnravelObj c st crit v₀ hcl) :
    ClosedRel c st crit v₀ hcl (r, false) x x := by
  obtain ⟨_, hsome⟩ := hcore.charsCore.1 r hr
  cases hlk : c.table.lookupRole (r, false) with
  | none => rw [hlk] at hsome; simp at hsome
  | some ρ =>
    have hloop := hcl.loopsReflexive _ x.2.active r hr ρ hlk
    exact .base (.inl ⟨rfl, ρ, hloop, c.role_eq_of_getElem? (Table.lookupRole_spec hlk)⟩)

theorem nom_validObj_canon {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x : UnravelObj c st crit v₀ hcl} {rnom : Nat}
    (hx : x.val = .nom rnom) :
    objProj x = rnom ∧ hasPosNom c st (objProj x) ∧ canonNom c st crit (objProj x) = rnom := by
  have hval := x.2
  rw [hx] at hval
  cases hval with
  | nom _ hact hnom hcan =>
    have hp : objProj x = rnom := by simp [objProj, hx, rawProj]
    exact ⟨hp, hp ▸ hnom, hp ▸ (canonNom_eq_nomCanon c hcl hact hnom).trans hcan⟩

private theorem child_edge_target {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x y : UnravelObj c st crit v₀ hcl} {g k w : Nat}
    (hy : y.val = .child x.val g k w) {e : WitnessEdge}
    (he : e ∈ (st.out.getD (objProj x) #[]).toList) (hg : e.group = g) :
    e.target = objProj y := by
  have hval := y.2
  rw [hy] at hval
  cases hval with
  | child hp _ hedge =>
    obtain ⟨e₀, he₀, hg₀, hw₀, _⟩ := hedge
    have hp_eq : objProj y = w := by simp [objProj, hy, rawProj]
    rw [hp_eq, ← hw₀]
    exact hcl.groupTargetEq _ hp.active e he e₀ he₀ (hg.trans hg₀.symm)

theorem unravel_irreflexive {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {r : IRI} (hr : r ∈ p.chars.irreflexive) (x : UnravelObj c st crit v₀ hcl) :
    ¬ ClosedRel c st crit v₀ hcl (r, false) x x := by
  intro hrel
  by_cases haff : AffectedRole p (r, false)
  · obtain ⟨r', z, hraw⟩ := closedRel_has_raw_step hcore hrel
    exact rawRel_no_incident_false
      (fun w hw _ => hcl.nonSimpleChar w hw (.inl ⟨r, hr, haff⟩)) hraw
  · obtain ⟨r₀, hraw, hsub⟩ := closedRel_of_not_affected haff hrel
    obtain ⟨_, hsome⟩ := hcore.charsCore.2.1 r hr
    cases hlk : c.table.lookupRole (r, false) with
    | none => rw [hlk] at hsome; simp at hsome
    | some ρ =>
      have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hlk)
      have hρeq : c.role ρ = (r, false) := c.role_eq_of_getElem? (Table.lookupRole_spec hlk)
      rcases hraw with ⟨_, ρ₀, hρ₀, hcr⟩ | ⟨g, k, w, hx, _⟩ | ⟨g, k, u, hx, _⟩ |
        ⟨rnom, hx, e, he, ⟨hnom, hnc⟩, hcr⟩ | ⟨rnom, hx, e, he, ⟨hnom, hnc⟩, hcr⟩
      · have hsup := superRoles_of_roleSubStar c hcore.canon
          (hcl.loopsWf _ x.2.active ρ₀ hρ₀) hρlt (hcr.symm ▸ hρeq.symm ▸ hsub)
        exact hcl.loopsIrref _ x.2.active r hr ρ hlk (hcl.loopsUpClosed _ x.2.active ρ₀ hρ₀ ρ hsup)
      · exact RawObj.child_ne_self x.val g k w hx
      · exact RawObj.child_ne_self x.val g k u hx
      · have hwf := hcl.outWf _ x.2.active e he
        have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt
          (hcr.symm ▸ hρeq.symm ▸ hsub)
        obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx
        have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e.target :=
          hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e he) hnom).trans hnc).symm
        exact ((hcl.nomEdgeNoChar.1 _ x.2.active e he hnomX hnom hcanEq).2.2.1 r hr ρ hlk).1 hsup
      · have hwf := hcl.outWf _ x.2.active e he
        have hinv := c.index_inverse_sound hρlt
        have hinvEq : c.role (c.index.inverse.getD ρ ρ) = flipRole (r, false) := by
          have h2 := hinv.2
          change c.role (c.index.inverse.getD ρ ρ) = flipRole (c.role ρ) at h2
          rw [h2, hρeq]
        have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hinv.1
          (by rw [hcr, hinvEq]; exact hsub.flip)
        obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx
        have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e.target :=
          hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e he) hnom).trans hnc).symm
        exact ((hcl.nomEdgeNoChar.1 _ x.2.active e he hnomX hnom hcanEq).2.2.1 r hr ρ hlk).2 hsup

theorem unravel_self_neg {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {x : UnravelObj c st crit v₀ hcl} {j : Nat} {r : Sabrina.ALC.OrientedRole}
    (hj : j ∈ st.labels.getD (objProj x) {})
    (hnd : c.table.nodes.getD j .top = .atom (.self r false)) :
    ¬ ClosedRel c st crit v₀ hcl r x x := by
  intro hrel
  have ⟨hna, hnoLoop⟩ := hcl.selfNegClosed _ x.2.active j hj r hnd
  obtain ⟨r₀, hraw, hsub⟩ := closedRel_of_not_affected hna hrel
  have hjlt := hcl.labelInBounds _ x.2.active j hj
  have hcj : c.concept j = .self r false := by
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
    have hget : c.table.nodes[j] = .atom (.self r false) := by
      simpa [Array.getD_eq_getD_getElem?, hjN] using hnd
    rw [hget] at hok
    simpa [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt] using hok
  have hcc := hcore.conceptsCore j hjlt
  rw [hcj] at hcc
  dsimp only at hcc
  cases hlk : c.table.lookupRole r with
  | none => rw [hlk] at hcc; simp at hcc
  | some ρ =>
    have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hlk)
    have hρeq : c.role ρ = r := c.role_eq_of_getElem? (Table.lookupRole_spec hlk)
    rcases hraw with ⟨_, ρ₀, hρ₀, hcr⟩ | ⟨g, k, w, hx, _⟩ | ⟨g, k, u, hx, _⟩ |
      ⟨rnom, hx, e, he, ⟨hnom, hnc⟩, hcr⟩ | ⟨rnom, hx, e, he, ⟨hnom, hnc⟩, hcr⟩
    · have hsup := superRoles_of_roleSubStar c hcore.canon
        (hcl.loopsWf _ x.2.active ρ₀ hρ₀) hρlt (hcr.symm ▸ hρeq.symm ▸ hsub)
      exact hnoLoop ρ hlk (hcl.loopsUpClosed _ x.2.active ρ₀ hρ₀ ρ hsup)
    · exact RawObj.child_ne_self x.val g k w hx
    · exact RawObj.child_ne_self x.val g k u hx
    · have hwf := hcl.outWf _ x.2.active e he
      have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt
        (hcr.symm ▸ hρeq.symm ▸ hsub)
      obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx
      have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e.target :=
        hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e he) hnom).trans hnc).symm
      exact ((hcl.nomEdgeNoChar.1 _ x.2.active e he hnomX hnom hcanEq).2.2.2 r false ⟨j, hjlt, hcj⟩ ρ hlk).1 hsup
    · have hwf := hcl.outWf _ x.2.active e he
      have hinv := c.index_inverse_sound hρlt
      have hinvEq : c.role (c.index.inverse.getD ρ ρ) = flipRole r := by
        have h2 := hinv.2
        change c.role (c.index.inverse.getD ρ ρ) = flipRole (c.role ρ) at h2
        rw [h2, hρeq]
      have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hinv.1
        (by rw [hcr, hinvEq]; exact hsub.flip)
      obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx
      have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e.target :=
        hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e he) hnom).trans hnc).symm
      exact ((hcl.nomEdgeNoChar.1 _ x.2.active e he hnomX hnom hcanEq).2.2.2 r false ⟨j, hjlt, hcj⟩ ρ hlk).2 hsup

theorem unravel_asymmetric {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {r : IRI} (hr : r ∈ p.chars.asymmetric) (x y : UnravelObj c st crit v₀ hcl) :
    ¬ (ClosedRel c st crit v₀ hcl (r, false) x y ∧ ClosedRel c st crit v₀ hcl (r, false) y x) := by
  rintro ⟨hxy, hyx⟩
  by_cases haff : AffectedRole p (r, false)
  · obtain ⟨r', z, hraw⟩ := closedRel_has_raw_step hcore hxy
    exact rawRel_no_incident_false
      (fun w hw _ => hcl.nonSimpleChar w hw (.inr (.inl ⟨r, hr, haff⟩))) hraw
  · obtain ⟨r₁, hraw₁, hsub₁⟩ := closedRel_of_not_affected haff hxy
    obtain ⟨r₂, hraw₂, hsub₂⟩ := closedRel_of_not_affected haff hyx
    -- Flip `hraw₂` so both are from `x` to `y`: `r₁ ≤ (r, false)` and `flipRole r₂ ≤ (r, true)`.
    have hraw₂' := rawRel_symm hraw₂
    obtain ⟨_, hsome⟩ := hcore.charsCore.2.2.1 r hr
    cases hlk : c.table.lookupRole (r, false) with
    | none => rw [hlk] at hsome; simp at hsome
    | some ρ =>
      have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hlk)
      have hρeq : c.role ρ = (r, false) := c.role_eq_of_getElem? (Table.lookupRole_spec hlk)
      have hinv := c.index_inverse_sound hρlt
      have hinvEq : c.role (c.index.inverse.getD ρ ρ) = (r, true) := by
        have h2 := hinv.2
        change c.role (c.index.inverse.getD ρ ρ) = flipRole (c.role ρ) at h2
        rw [h2, hρeq]; rfl
      have hsub₂' : RoleSubStar p (flipRole r₂) (r, true) := hsub₂.flip
      rcases hraw₁ with ⟨rfl, ρ₁, hρ₁, hcr₁⟩ | ⟨g₁, k₁, w₁, hy₁, e₁, he₁, hg₁, _, hcr₁⟩ |
        ⟨g₁, k₁, u₁, hx₁, e₁, he₁, hg₁, _, hcr₁⟩ | ⟨rnom₁, hy₁, e₁, he₁, ⟨hnom₁, hnc₁⟩, hcr₁⟩ |
        ⟨rnom₁, hx₁, e₁, he₁, ⟨hnom₁, hnc₁⟩, hcr₁⟩
      · -- `x = y` and `ρ₁ ∈ st.loops[objProj x]` with `c.role ρ₁ ≤ (r, false)`
        have hsup := superRoles_of_roleSubStar c hcore.canon
          (hcl.loopsWf _ x.2.active ρ₁ hρ₁) hρlt (hcr₁.symm ▸ hρeq.symm ▸ hsub₁)
        exact hcl.loopsAsym _ x.2.active r hr ρ hlk (hcl.loopsUpClosed _ x.2.active ρ₁ hρ₁ ρ hsup)
      · -- Forward tree edge `y.val = .child x.val g₁ k₁ w₁`
        rcases hraw₂' with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, e₂, he₂, hg₂, _, hcr₂⟩ |
          ⟨g₂, k₂, u₂, hx₂, _⟩ | ⟨rnom₂, hy₂, _⟩ | ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩
        · exact RawObj.child_ne_self x.val g₁ k₁ w₁ (hxyEq ▸ hy₁)
        · rw [hy₁] at hy₂; injection hy₂ with _ hgeq _ _
          have hwf₁ := hcl.outWf _ x.2.active e₁ he₁
          have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
          have hsup₁ := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hρlt
            (hcr₁.symm ▸ hρeq.symm ▸ hsub₁)
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinv.1
            (hcr₂.symm ▸ hinvEq.symm ▸ hsub₂')
          by_cases heq : e₁ = e₂
          · subst heq; exact hcl.edgeAsym _ x.2.active e₁ he₁ r hr ρ hlk ⟨hsup₁, hsup₂⟩
          · exact (hcl.groupCharNoConflict _ x.2.active e₁ he₁ e₂ he₂ (hg₁.trans (hgeq.trans hg₂.symm)) heq).1
              r hr ρ hlk ⟨hsup₁, hsup₂⟩
        · exact RawObj.child_not_mutual hy₁ hx₂
        · rw [hy₁] at hy₂; cases hy₂
        · have hwf₁ := hcl.outWf _ x.2.active e₁ he₁
          have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
          have hsup₁ := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hρlt
            (hcr₁.symm ▸ hρeq.symm ▸ hsub₁)
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hρlt
            (by rw [hcr₂, flipRole_flip, hρeq]; exact hsub₂)
          obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₂
          have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₂.target :=
            hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₂ he₂) hnom₂).trans hnc₂).symm
          have htgt := child_edge_target hy₁ he₁ hg₁
          exact ((hcl.nomEdgeNoChar.2.2.1 _ y.2.active e₂ he₂ hnom₂ _ x.2.active hnomX hcanEq e₁ he₁ htgt).1
            r hr ρ hlk).1 ⟨hsup₁, hsup₂⟩
      · -- Backward tree edge `x.val = .child y.val g₁ k₁ u₁`
        rcases hraw₂' with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, _⟩ |
          ⟨g₂, k₂, u₂, hx₂, e₂, he₂, hg₂, _, hcr₂⟩ | ⟨rnom₂, hy₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩ |
          ⟨rnom₂, hx₂, _⟩
        · exact RawObj.child_ne_self y.val g₁ k₁ u₁ (hxyEq.symm ▸ hx₁)
        · exact RawObj.child_not_mutual hy₂ hx₁
        · rw [hx₁] at hx₂; injection hx₂ with _ hgeq _ _
          have hwf₁ := hcl.outWf _ y.2.active e₁ he₁
          have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
          have hsup₁ := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hinv.1
            (by rw [hcr₁, hinvEq]; exact hsub₁.flip)
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hρlt
            (by rw [hcr₂, flipRole_flip, hρeq]; exact hsub₂)
          by_cases heq : e₁ = e₂
          · subst heq; exact hcl.edgeAsym _ y.2.active e₁ he₁ r hr ρ hlk ⟨hsup₂, hsup₁⟩
          · exact (hcl.groupCharNoConflict _ y.2.active e₂ he₂ e₁ he₁
              (hg₂.trans (hgeq.symm.trans hg₁.symm)) (Ne.symm heq)).1 r hr ρ hlk ⟨hsup₂, hsup₁⟩
        · have hwf₁ := hcl.outWf _ y.2.active e₁ he₁
          have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
          have hsup₁ := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hinv.1
            (by rw [hcr₁, hinvEq]; exact hsub₁.flip)
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinv.1
            (hcr₂.symm ▸ hinvEq.symm ▸ hsub₂')
          obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₂
          have hcanEq : canonNom c st crit (objProj y) = canonNom c st crit e₂.target :=
            hcanY.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
          have htgt := child_edge_target hx₁ he₁ hg₁
          exact ((hcl.nomEdgeNoChar.2.2.1 _ x.2.active e₂ he₂ hnom₂ _ y.2.active hnomY hcanEq e₁ he₁ htgt).1
            r hr ρ hlk).2 ⟨hsup₁, hsup₂⟩
        · rw [hx₁] at hx₂; cases hx₂
      · -- Forward nominal edge from `x` to `y = .nom rnom₁`
        have hwf₁ := hcl.outWf _ x.2.active e₁ he₁
        have hsup₁ := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hρlt
          (hcr₁.symm ▸ hρeq.symm ▸ hsub₁)
        rcases hraw₂' with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, _⟩ |
          ⟨g₂, k₂, u₂, hx₂, e₂, he₂, hg₂, _, hcr₂⟩ | ⟨rnom₂, hy₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩ |
          ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩
        · subst hxyEq
          obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hy₁
          have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₁.target :=
            hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).symm
          exact ((hcl.nomEdgeNoChar.1 _ x.2.active e₁ he₁ hnomX hnom₁ hcanEq).1 r hr ρ hlk).1 hsup₁
        · rw [hy₁] at hy₂; cases hy₂
        · have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hρlt
            (by rw [hcr₂, flipRole_flip, hρeq]; exact hsub₂)
          obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₁
          have hcanEq : canonNom c st crit (objProj y) = canonNom c st crit e₁.target :=
            hcanY.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).symm
          have htgt := child_edge_target hx₂ he₂ hg₂
          exact ((hcl.nomEdgeNoChar.2.2.1 _ x.2.active e₁ he₁ hnom₁ _ y.2.active hnomY hcanEq e₂ he₂ htgt).1
            r hr ρ hlk).1 ⟨hsup₂, hsup₁⟩
        · rw [hy₁] at hy₂; injection hy₂ with hrnomEq; subst hrnomEq
          have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinv.1
            (hcr₂.symm ▸ hinvEq.symm ▸ hsub₂')
          have hcanEq : canonNom c st crit e₁.target = canonNom c st crit e₂.target :=
            ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).trans
            ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
          exact (hcl.nomEdgeNoChar.2.1 _ x.2.active e₁ he₁ e₂ he₂ hnom₁ hnom₂ hcanEq).1
            r hr ρ hlk ⟨hsup₁, hsup₂⟩
        · have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hρlt
            (by rw [hcr₂, flipRole_flip, hρeq]; exact hsub₂)
          obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₂
          obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₁
          have hcan1 : canonNom c st crit (objProj x) = canonNom c st crit e₂.target :=
            hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₂ he₂) hnom₂).trans hnc₂).symm
          have hcan2 : canonNom c st crit e₁.target = canonNom c st crit (objProj y) :=
            ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).trans hcanY.symm
          exact ((hcl.nomEdgeNoChar.2.2.2 _ x.2.active hnomX e₁ he₁ hnom₁ _ y.2.active hnomY e₂ he₂ hnom₂ hcan1 hcan2).1
            r hr ρ hlk).1 ⟨hsup₁, hsup₂⟩
      · -- Backward nominal edge from `y` to `x = .nom rnom₁`
        have hwf₁ := hcl.outWf _ y.2.active e₁ he₁
        have hsup₁ := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hinv.1
          (by rw [hcr₁, hinvEq]; exact hsub₁.flip)
        rcases hraw₂' with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, e₂, he₂, hg₂, _, hcr₂⟩ |
          ⟨g₂, k₂, u₂, hx₂, _⟩ | ⟨rnom₂, hy₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩ |
          ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩
        · subst hxyEq
          obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₁
          have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₁.target :=
            hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).symm
          exact ((hcl.nomEdgeNoChar.1 _ x.2.active e₁ he₁ hnomX hnom₁ hcanEq).1 r hr ρ hlk).2 hsup₁
        · have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinv.1
            (hcr₂.symm ▸ hinvEq.symm ▸ hsub₂')
          obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₁
          have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₁.target :=
            hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₁ he₁) hnom₁).trans hnc₁).symm
          have htgt := child_edge_target hy₂ he₂ hg₂
          exact ((hcl.nomEdgeNoChar.2.2.1 _ y.2.active e₁ he₁ hnom₁ _ x.2.active hnomX hcanEq e₂ he₂ htgt).1
            r hr ρ hlk).2 ⟨hsup₂, hsup₁⟩
        · rw [hx₁] at hx₂; cases hx₂
        · have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinv.1
            (hcr₂.symm ▸ hinvEq.symm ▸ hsub₂')
          obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₁
          obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₂
          have hcan1 : canonNom c st crit (objProj y) = canonNom c st crit e₂.target :=
            hcanY.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
          have hcan2 : canonNom c st crit e₁.target = canonNom c st crit (objProj x) :=
            ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₁ he₁) hnom₁).trans hnc₁).trans hcanX.symm
          exact ((hcl.nomEdgeNoChar.2.2.2 _ y.2.active hnomY e₁ he₁ hnom₁ _ x.2.active hnomX e₂ he₂ hnom₂ hcan1 hcan2).1
            r hr ρ hlk).2 ⟨hsup₁, hsup₂⟩
        · rw [hx₁] at hx₂; injection hx₂ with hrnomEq; subst hrnomEq
          have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hρlt
            (by rw [hcr₂, flipRole_flip, hρeq]; exact hsub₂)
          have hcanEq : canonNom c st crit e₂.target = canonNom c st crit e₁.target :=
            ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₂ he₂) hnom₂).trans hnc₂).trans
            ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₁ he₁) hnom₁).trans hnc₁).symm
          exact (hcl.nomEdgeNoChar.2.1 _ y.2.active e₂ he₂ e₁ he₁ hnom₂ hnom₁ hcanEq).1
            r hr ρ hlk ⟨hsup₂, hsup₁⟩

theorem unravel_disjoint {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {rs : Sabrina.ALC.OrientedRole × Sabrina.ALC.OrientedRole} (hrs : rs ∈ p.chars.disjoint)
    (x y : UnravelObj c st crit v₀ hcl) :
    ¬ (ClosedRel c st crit v₀ hcl rs.1 x y ∧ ClosedRel c st crit v₀ hcl rs.2 x y) := by
  rintro ⟨h1, h2⟩
  by_cases haff : AffectedRole p rs.1 ∨ AffectedRole p rs.2
  · obtain ⟨r', z, hraw⟩ := closedRel_has_raw_step hcore h1
    exact rawRel_no_incident_false
      (fun w hw _ => hcl.nonSimpleChar w hw (.inr (.inr (.inl ⟨rs, hrs, haff⟩)))) hraw
  · have hna₁ : ¬ AffectedRole p rs.1 := fun h => haff (.inl h)
    have hna₂ : ¬ AffectedRole p rs.2 := fun h => haff (.inr h)
    obtain ⟨r₁, hraw₁, hsub₁⟩ := closedRel_of_not_affected hna₁ h1
    obtain ⟨r₂, hraw₂, hsub₂⟩ := closedRel_of_not_affected hna₂ h2
    obtain ⟨_, _, hsomeA, hsomeB⟩ := hcore.charsCore.2.2.2 rs hrs
    cases hlkA : c.table.lookupRole rs.1 with
    | none => rw [hlkA] at hsomeA; simp at hsomeA
    | some a =>
      cases hlkB : c.table.lookupRole rs.2 with
      | none => rw [hlkB] at hsomeB; simp at hsomeB
      | some b =>
        have halt : a < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hlkA)
        have hblt : b < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hlkB)
        have haeq : c.role a = rs.1 := c.role_eq_of_getElem? (Table.lookupRole_spec hlkA)
        have hbeq : c.role b = rs.2 := c.role_eq_of_getElem? (Table.lookupRole_spec hlkB)
        have hinvA := c.index_inverse_sound halt
        have hinvB := c.index_inverse_sound hblt
        have hinvAeq : c.role (c.index.inverse.getD a a) = flipRole rs.1 := by
          have h2 := hinvA.2
          change c.role (c.index.inverse.getD a a) = flipRole (c.role a) at h2
          rw [h2, haeq]
        have hinvBeq : c.role (c.index.inverse.getD b b) = flipRole rs.2 := by
          have h2 := hinvB.2
          change c.role (c.index.inverse.getD b b) = flipRole (c.role b) at h2
          rw [h2, hbeq]
        rcases hraw₁ with ⟨rfl, ρ₁, hρ₁, hcr₁⟩ | ⟨g₁, k₁, w₁, hy₁, e₁, he₁, hg₁, _, hcr₁⟩ |
          ⟨g₁, k₁, u₁, hx₁, e₁, he₁, hg₁, _, hcr₁⟩ | ⟨rnom₁, hy₁, e₁, he₁, ⟨hnom₁, hnc₁⟩, hcr₁⟩ |
          ⟨rnom₁, hx₁, e₁, he₁, ⟨hnom₁, hnc₁⟩, hcr₁⟩
        · -- Self-loop on `x = y`
          have hsupA := superRoles_of_roleSubStar c hcore.canon
            (hcl.loopsWf _ x.2.active ρ₁ hρ₁) halt (hcr₁.symm ▸ haeq.symm ▸ hsub₁)
          have haLoop := hcl.loopsUpClosed _ x.2.active ρ₁ hρ₁ a hsupA
          rcases hraw₂ with ⟨_, ρ₂, hρ₂, hcr₂⟩ | ⟨g₂, k₂, w₂, hx₂, _⟩ | ⟨g₂, k₂, u₂, hx₂, _⟩ |
            ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩ | ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩
          · have hsupB := superRoles_of_roleSubStar c hcore.canon
              (hcl.loopsWf _ x.2.active ρ₂ hρ₂) hblt (hcr₂.symm ▸ hbeq.symm ▸ hsub₂)
            exact hcl.loopsDisj _ x.2.active rs hrs a b hlkA hlkB
              ⟨haLoop, hcl.loopsUpClosed _ x.2.active ρ₂ hρ₂ b hsupB⟩
          · exact RawObj.child_ne_self x.val g₂ k₂ w₂ hx₂
          · exact RawObj.child_ne_self x.val g₂ k₂ u₂ hx₂
          · have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hblt
              (hcr₂.symm ▸ hbeq.symm ▸ hsub₂)
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₂
            have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₂.target :=
              hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            exact ((hcl.nomEdgeNoChar.1 _ x.2.active e₂ he₂ hnomX hnom₂ hcanEq).2.1 rs hrs a b hlkA hlkB).2.1 hsupB
          · have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinvB.1
              (by rw [hcr₂, hinvBeq]; exact hsub₂.flip)
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₂
            have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₂.target :=
              hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            exact ((hcl.nomEdgeNoChar.1 _ x.2.active e₂ he₂ hnomX hnom₂ hcanEq).2.1 rs hrs a b hlkA hlkB).2.2.2 hsupB
        · -- Forward tree edge `y.val = .child x.val g₁ k₁ w₁`
          rcases hraw₂ with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, e₂, he₂, hg₂, _, hcr₂⟩ |
            ⟨g₂, k₂, u₂, hx₂, _⟩ | ⟨rnom₂, hy₂, _⟩ | ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩
          · exact RawObj.child_ne_self x.val g₁ k₁ w₁ (hxyEq ▸ hy₁)
          · rw [hy₁] at hy₂; injection hy₂ with _ hgeq _ _
            have hwf₁ := hcl.outWf _ x.2.active e₁ he₁
            have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
            have hsupA := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 halt
              (hcr₁.symm ▸ haeq.symm ▸ hsub₁)
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hblt
              (hcr₂.symm ▸ hbeq.symm ▸ hsub₂)
            by_cases heq : e₁ = e₂
            · subst heq; exact (hcl.edgeDisj _ x.2.active e₁ he₁ rs hrs a b hlkA hlkB).1 ⟨hsupA, hsupB⟩
            · exact ((hcl.groupCharNoConflict _ x.2.active e₁ he₁ e₂ he₂
                (hg₁.trans (hgeq.trans hg₂.symm)) heq).2 rs hrs a b hlkA hlkB).1 ⟨hsupA, hsupB⟩
          · exact RawObj.child_not_mutual hy₁ hx₂
          · rw [hy₁] at hy₂; cases hy₂
          · have hwf₁ := hcl.outWf _ x.2.active e₁ he₁
            have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
            have hsupA := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 halt
              (hcr₁.symm ▸ haeq.symm ▸ hsub₁)
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinvB.1
              (by rw [hcr₂, hinvBeq]; exact hsub₂.flip)
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₂
            have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₂.target :=
              hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            have htgt := child_edge_target hy₁ he₁ hg₁
            exact ((hcl.nomEdgeNoChar.2.2.1 _ y.2.active e₂ he₂ hnom₂ _ x.2.active hnomX hcanEq e₁ he₁ htgt).2
              rs hrs a b hlkA hlkB).1 ⟨hsupA, hsupB⟩
        · -- Backward tree edge `x.val = .child y.val g₁ k₁ u₁`
          rcases hraw₂ with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, _⟩ |
            ⟨g₂, k₂, u₂, hx₂, e₂, he₂, hg₂, _, hcr₂⟩ | ⟨rnom₂, hy₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩ |
            ⟨rnom₂, hx₂, _⟩
          · exact RawObj.child_ne_self y.val g₁ k₁ u₁ (hxyEq.symm ▸ hx₁)
          · exact RawObj.child_not_mutual hy₂ hx₁
          · rw [hx₁] at hx₂; injection hx₂ with _ hgeq _ _
            have hwf₁ := hcl.outWf _ y.2.active e₁ he₁
            have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
            have hsupA := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hinvA.1
              (by rw [hcr₁, hinvAeq]; exact hsub₁.flip)
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinvB.1
              (by rw [hcr₂, hinvBeq]; exact hsub₂.flip)
            by_cases heq : e₁ = e₂
            · subst heq; exact (hcl.edgeDisj _ y.2.active e₁ he₁ rs hrs a b hlkA hlkB).2 ⟨hsupA, hsupB⟩
            · exact ((hcl.groupCharNoConflict _ y.2.active e₁ he₁ e₂ he₂
                (hg₁.trans (hgeq.trans hg₂.symm)) heq).2 rs hrs a b hlkA hlkB).2 ⟨hsupA, hsupB⟩
          · have hwf₁ := hcl.outWf _ y.2.active e₁ he₁
            have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
            have hsupA := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hinvA.1
              (by rw [hcr₁, hinvAeq]; exact hsub₁.flip)
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hblt
              (hcr₂.symm ▸ hbeq.symm ▸ hsub₂)
            obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₂
            have hcanEq : canonNom c st crit (objProj y) = canonNom c st crit e₂.target :=
              hcanY.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            have htgt := child_edge_target hx₁ he₁ hg₁
            exact ((hcl.nomEdgeNoChar.2.2.1 _ x.2.active e₂ he₂ hnom₂ _ y.2.active hnomY hcanEq e₁ he₁ htgt).2
              rs hrs a b hlkA hlkB).2.1 ⟨hsupA, hsupB⟩
          · rw [hx₁] at hx₂; cases hx₂
        · -- Forward nominal edge
          have hwf₁ := hcl.outWf _ x.2.active e₁ he₁
          have hsupA := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 halt
            (hcr₁.symm ▸ haeq.symm ▸ hsub₁)
          rcases hraw₂ with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, _⟩ |
            ⟨g₂, k₂, u₂, hx₂, e₂, he₂, hg₂, _, hcr₂⟩ | ⟨rnom₂, hy₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩ |
            ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩
          · subst hxyEq
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hy₁
            have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₁.target :=
              hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).symm
            exact ((hcl.nomEdgeNoChar.1 _ x.2.active e₁ he₁ hnomX hnom₁ hcanEq).2.1 rs hrs a b hlkA hlkB).1 hsupA
          · rw [hy₁] at hy₂; cases hy₂
          · have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinvB.1
              (by rw [hcr₂, hinvBeq]; exact hsub₂.flip)
            obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₁
            have hcanEq : canonNom c st crit (objProj y) = canonNom c st crit e₁.target :=
              hcanY.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).symm
            have htgt := child_edge_target hx₂ he₂ hg₂
            exact ((hcl.nomEdgeNoChar.2.2.1 _ x.2.active e₁ he₁ hnom₁ _ y.2.active hnomY hcanEq e₂ he₂ htgt).2
              rs hrs a b hlkA hlkB).2.2.2 ⟨hsupB, hsupA⟩
          · rw [hy₁] at hy₂; injection hy₂ with hrnomEq; subst hrnomEq
            have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hblt
              (hcr₂.symm ▸ hbeq.symm ▸ hsub₂)
            have hcanEq : canonNom c st crit e₁.target = canonNom c st crit e₂.target :=
              ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).trans
              ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            exact ((hcl.nomEdgeNoChar.2.1 _ x.2.active e₁ he₁ e₂ he₂ hnom₁ hnom₂ hcanEq).2
              rs hrs a b hlkA hlkB).1 ⟨hsupA, hsupB⟩
          · have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinvB.1
              (by rw [hcr₂, hinvBeq]; exact hsub₂.flip)
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₂
            obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₁
            have hcan1 : canonNom c st crit (objProj x) = canonNom c st crit e₂.target :=
              hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            have hcan2 : canonNom c st crit e₁.target = canonNom c st crit (objProj y) :=
              ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).trans hcanY.symm
            exact ((hcl.nomEdgeNoChar.2.2.2 _ x.2.active hnomX e₁ he₁ hnom₁ _ y.2.active hnomY e₂ he₂ hnom₂ hcan1 hcan2).2
              rs hrs a b hlkA hlkB).1 ⟨hsupA, hsupB⟩
        · -- Backward nominal edge
          have hwf₁ := hcl.outWf _ y.2.active e₁ he₁
          have hsupA := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hinvA.1
            (by rw [hcr₁, hinvAeq]; exact hsub₁.flip)
          rcases hraw₂ with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, e₂, he₂, hg₂, _, hcr₂⟩ |
            ⟨g₂, k₂, u₂, hx₂, _⟩ | ⟨rnom₂, hy₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩ |
            ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩
          · subst hxyEq
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₁
            have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₁.target :=
              hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).symm
            exact ((hcl.nomEdgeNoChar.1 _ x.2.active e₁ he₁ hnomX hnom₁ hcanEq).2.1 rs hrs a b hlkA hlkB).2.2.1 hsupA
          · have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hblt
              (hcr₂.symm ▸ hbeq.symm ▸ hsub₂)
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₁
            have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₁.target :=
              hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₁ he₁) hnom₁).trans hnc₁).symm
            have htgt := child_edge_target hy₂ he₂ hg₂
            exact ((hcl.nomEdgeNoChar.2.2.1 _ y.2.active e₁ he₁ hnom₁ _ x.2.active hnomX hcanEq e₂ he₂ htgt).2
              rs hrs a b hlkA hlkB).2.2.1 ⟨hsupB, hsupA⟩
          · rw [hx₁] at hx₂; cases hx₂
          · have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hblt
              (hcr₂.symm ▸ hbeq.symm ▸ hsub₂)
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₁
            obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₂
            have hcan1 : canonNom c st crit (objProj y) = canonNom c st crit e₂.target :=
              hcanY.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            have hcan2 : canonNom c st crit e₁.target = canonNom c st crit (objProj x) :=
              ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₁ he₁) hnom₁).trans hnc₁).trans hcanX.symm
            exact ((hcl.nomEdgeNoChar.2.2.2 _ y.2.active hnomY e₁ he₁ hnom₁ _ x.2.active hnomX e₂ he₂ hnom₂ hcan1 hcan2).2
              rs hrs a b hlkA hlkB).2 ⟨hsupA, hsupB⟩
          · rw [hx₁] at hx₂; injection hx₂ with hrnomEq; subst hrnomEq
            have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinvB.1
              (by rw [hcr₂, hinvBeq]; exact hsub₂.flip)
            have hcanEq : canonNom c st crit e₁.target = canonNom c st crit e₂.target :=
              ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₁ he₁) hnom₁).trans hnc₁).trans
              ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            exact ((hcl.nomEdgeNoChar.2.1 _ y.2.active e₁ he₁ e₂ he₂ hnom₁ hnom₂ hcanEq).2
              rs hrs a b hlkA hlkB).2 ⟨hsupA, hsupB⟩

end Sabrina.OWL2.SatGraph.Verification
