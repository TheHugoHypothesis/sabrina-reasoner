import Sabrina.Calculi.Tableau.SROIQD.Termination.BlockedBranch
import Proofs.Calculi.Tableau.SROIQD.Termination.Automata
import Proofs.Calculi.Tableau.SROIQD.CoreCompleteness

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.BlockedBranch`. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.RoleChains (Rank checkRegular)

theorem Concept.sriq_no_individuals {c : Concept} (hc : c.isSRIQ = true) :
    c.individuals = [] := by
  induction c <;> simp_all [Concept.isSRIQ, Concept.individuals]

theorem Problem.sriqInput {p : Problem} {rank : Rank} (h : p.isSRIQ rank = true) :
    p.SRIQInput rank := by
  simp only [Problem.isSRIQ, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
  grind [Problem.SRIQInput.mk]

theorem Problem.SRIQInput.no_individuals {p : Problem} {rank : Rank} (h : p.SRIQInput rank) :
    p.nominals = [] ∧ p.anons = [] := by
  have ht : p.tbox.flatMap (fun q => q.sub.individuals ++ q.sup.individuals) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro q hq
    have hs := h.tbox q hq
    simp [Concept.sriq_no_individuals hs.1, Concept.sriq_no_individuals hs.2]
  simp [Problem.nominals, Problem.anons, Problem.allIndividuals, ht,
    Concept.sriq_no_individuals h.root, h.keys, h.classAssertions, h.objAssertions,
    h.negObjAssertions, h.sameInds, h.diffInds, h.dataAssertions, h.negDataAssertions]

namespace Termination
open Sabrina.ALC (OrientedRole converse)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedBranch

theorem child_lt {b : BlockedBranch} {x y : b.Node} (h : b.Child x y) : x.val < y.val :=
  h.2 ▸ b.parent_lt y h.1

theorem Anc.lt {b : BlockedBranch} {x y : b.Node} (h : b.Anc x y) : x.val < y.val := by
  induction h with
  | parent h => exact child_lt h
  | step _ h ih => exact Nat.lt_trans ih (child_lt h)

theorem Anc.child_iff {b : BlockedBranch} {a x y : b.Node} (h : b.Child x y) :
    b.Anc a y ↔ a = x ∨ b.Anc a x := by
  constructor
  · intro ha
    cases ha with
    | parent hv => exact .inl (hv.2.symm.trans h.2)
    | step hu hv => exact .inr (hv.2.symm.trans h.2 ▸ hu)
  · rintro (rfl | ha)
    · exact .parent h
    · exact .step ha h

theorem Anc.trans {b : BlockedBranch} {x y z : b.Node} (h : b.Anc x y)
    (h' : b.Anc y z) : b.Anc x z := by
  induction h' with
  | parent hc => exact .step h hc
  | step _ hc ih => exact .step ih hc

theorem root_ancestor {b : BlockedBranch} (x : b.Node) (hx : x ≠ 0) :
    b.Anc 0 x := by
  have h : b.Child (b.parent x) x := ⟨hx,rfl⟩
  by_cases hp : b.parent x = 0
  · exact hp ▸ Anc.parent h
  · exact .step (root_ancestor (b.parent x) hp) h
termination_by x.val
decreasing_by exact b.parent_lt x hx

theorem edge_converse (b : BlockedBranch) (r : OrientedRole) (x y : b.Node) :
    b.Edge (converse r) y x ↔ b.Edge r x y := by
  simp only [Edge, converse_converse]
  constructor <;> rintro (⟨rfl,h⟩ | h | h)
  · exact .inl ⟨rfl,h⟩
  · exact .inr (.inr h)
  · exact .inr (.inl h)
  · exact .inl ⟨rfl,h⟩
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem edge_child_iff {b : BlockedBranch} {r : OrientedRole} {x y : b.Node}
    (h : b.Child x y) : b.Edge r x y ↔ b.Down r y := by
  have hlt := child_lt h
  constructor
  · rintro (⟨rfl,_⟩ | ⟨_,he⟩ | ⟨hrev,_⟩)
    · exact (Nat.lt_irrefl _ hlt).elim
    · exact he
    · exact (Nat.lt_asymm hlt (child_lt hrev)).elim
  · exact fun he => .inr (.inl ⟨h,he⟩)

theorem edge_loop_iff (b : BlockedBranch) (r : OrientedRole) (x : b.Node) :
    b.Edge r x x ↔ r.1 ∈ b.loops x := by
  constructor
  · rintro (⟨_,h⟩ | ⟨h,_⟩ | ⟨h,_⟩)
    · exact h
    · exact (Nat.lt_irrefl _ (child_lt h)).elim
    · exact (Nat.lt_irrefl _ (child_lt h)).elim
  · exact fun h => .inl ⟨rfl,h⟩

theorem direct_blocker {b : BlockedBranch} (hw : b.BlockingValid) {x : b.Node}
    (h : b.DirectlyBlocked x) :
    b.Anc (b.target x) x ∧ b.target x ≠ 0 ∧ b.Unblocked (b.target x) ∧
      ¬ b.IndirectlyBlocked x ∧ b.PairMatch x (b.target x) := by
  cases e : b.blockedBy x with
  | none => simp [DirectlyBlocked,e] at h
  | some y => simpa [target,e] using hw.blocker x y e

theorem target_of_unblocked {b : BlockedBranch} {x : b.Node} (h : b.Unblocked x) :
    b.target x = x := by simp [target,h.1]

theorem target_match {b : BlockedBranch} {x : b.Node} (hw : b.BlockingValid) :
    b.PairMatch x (b.target x) := by
  cases e : b.blockedBy x with
  | none => simp only [target,e,Option.getD_none]; exact ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,
      fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  | some y => simpa [target,e] using (hw.blocker x y e).2.2.2.2

theorem root_unblocked {b : BlockedBranch} (hw : b.BlockingValid) :
    b.Unblocked 0 := by
  constructor
  · cases e : b.blockedBy 0 with
    | none => rfl
    | some y =>
      have hlt := (hw.blocker 0 y e).1.lt
      exact (Nat.not_lt_zero _ hlt).elim
  · rintro ⟨a,ha,_⟩
    exact Nat.not_lt_zero _ ha.lt

theorem target_nonroot {b : BlockedBranch} (hw : b.BlockingValid) {x : b.Node}
    (hx : x ≠ 0) : b.target x ≠ 0 := by
  cases e : b.blockedBy x with
  | none => simpa [target,e] using hx
  | some y => simpa [target,e] using (hw.blocker x y e).2.1

theorem child_target_unblocked {b : BlockedBranch} (hw : b.BlockingValid) {x y : b.Node}
    (hx : b.Unblocked x) (hy : b.Child x y) : b.Unblocked (b.target y) := by
  cases e : b.blockedBy y with
  | some z => simpa [target,e] using (hw.blocker y z e).2.2.1
  | none =>
    rw [show b.target y = y by simp [target,e]]
    refine ⟨e,?_⟩
    rintro ⟨a,ha,hb⟩
    rcases (Anc.child_iff hy).mp ha with rfl | h
    · simp [DirectlyBlocked,hx.1] at hb
    · exact hx.2 ⟨a,h,hb⟩

/-- The usual local universal rule follows from one guard transition.
Longer words are handled by the walk proof in `Unraveling`. -/
theorem BlockedSaturated.all_local {b : BlockedBranch} {rank : Rank} {p : Problem}
    (h : b.BlockedSaturated rank p) (hr : checkRegular rank p.rules p.chains = true)
    {x y : b.Node} (hx : b.Unblocked x) {r : OrientedRole} {c : Concept}
    (hl : .all r c ∈ b.labels x) (he : b.Edge r x y) : c ∈ b.labels y := by
  let g : Guard := ⟨roleLanguage rank p r,c⟩
  have hw := (roleLanguage_accepts hr r [r]).mpr
    ((Sabrina.RoleChains.RankedPaths.generated_closed _ _).letter r)
  have hm := (g.state.accepts_iff [r]).mp hw
  obtain ⟨state,hres,ha⟩ := (Sabrina.RoleChains.PathRegex.matches_derivative _ _ _).mp hm
  let next : Guard := ⟨state,c⟩
  have hnext : next ∈ g.advance r := List.mem_map.mpr ⟨state,hres,rfl⟩
  exact h.guardAccept y next (h.guardStep x y r he g (h.guardStart x hx r c hl) next hnext)
    (state.nullable_iff.mpr ha)

#print axioms direct_blocker

end BlockedBranch
end Termination
end Sabrina.OWL2.SROIQD
