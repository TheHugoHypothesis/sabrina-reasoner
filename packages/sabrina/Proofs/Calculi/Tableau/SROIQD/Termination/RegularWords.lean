import Sabrina.Calculi.Tableau.SROIQD.Termination.RegularWords
import Proofs.Calculi.Tableau.SROIQD.Termination.StringLengthCells

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.RegularWords`. -/

namespace Sabrina.OWL2.SROIQD.Termination.RegularWords

variable {State Symbol : Type} [DecidableEq State] [DecidableEq Symbol]

private theorem Machine.stable_extensions (m : Machine State Symbol) {K : Nat}
    {t : Table State Symbol} (ht : m.stable K t) {s : State} (hs : s ∈ m.states)
    (hshort : (t.atState s).length < K) {v : List Symbol}
    (h : v ∈ m.extensions t s) : v ∈ t.atState s := by
  have htake : t.atState s = (t.atState s ++ m.extensions t s).eraseDups := by
    have he := ht s hs
    rw [m.grow_at K t hs, Machine.expand] at he
    have hlen := congrArg List.length he
    rw [List.length_take] at hlen
    exact he.symm.trans (List.take_of_length_le (by omega))
  rw [htake]
  exact List.mem_eraseDups.mpr (List.mem_append_right _ h)

private theorem Machine.stable_complete (m : Machine State Symbol) {K : Nat}
    {t : Table State Symbol} (hv : m.Valid K t) (ht : m.stable K t)
    {w : List Symbol} {s : State} (hs : s ∈ m.states)
    (hshort : (t.atState s).length < K)
    (haccept : m.accepts s w = true) (hword : ∀ a ∈ w, a ∈ m.alphabet) :
    w ∈ t.atState s := by
  induction w generalizing s with
  | nil =>
    exact m.stable_extensions ht hs hshort (List.mem_append_left _ (by simpa [Machine.accepts] using haccept))
  | cons a w ih =>
    have ha := hword a (List.mem_cons_self ..)
    have hs' := m.closed s hs a ha
    have hfiber (u) (hu : u ∈ t.atState (m.transition s a)) :
        a :: u ∈ t.atState s :=
      m.stable_extensions ht hs hshort (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, List.mem_map_of_mem hu⟩))
    have hnd : ((t.atState (m.transition s a)).map (a :: ·)).Nodup :=
      (hv _ hs').1.map (a :: ·) (fun _ _ hn he => hn (List.cons.inj he).2)
    have hlen := hnd.length_le_of_subset (fun _ hw =>
      let ⟨u, hu, he⟩ := List.mem_map.mp hw
      he ▸ hfiber u hu)
    rw [List.length_map] at hlen
    exact hfiber _ (ih hs' (Nat.lt_of_le_of_lt hlen hshort) haccept
      (fun b hb => hword b (List.mem_cons_of_mem _ hb)))

theorem Machine.sample_sound (m : Machine State Symbol) (K : Nat) {s : State}
    (hs : s ∈ m.states) :
    (m.sample K s).Nodup ∧ (m.sample K s).length ≤ K ∧
      ∀ w ∈ m.sample K s, m.accepts s w = true ∧ ∀ a ∈ w, a ∈ m.alphabet :=
  (m.saturate K [] (m.empty_valid K)).property.1 s hs

theorem Machine.sample_complete_of_lt (m : Machine State Symbol) (K : Nat) {s : State}
    (hs : s ∈ m.states) {w : List Symbol}
    (hshort : (m.sample K s).length < K) (haccept : m.accepts s w = true)
    (hword : ∀ a ∈ w, a ∈ m.alphabet) : w ∈ m.sample K s :=
  let result := m.saturate K [] (m.empty_valid K)
  m.stable_complete result.property.1 result.property.2 hs hshort haccept hword

private theorem Machine.accepts_of_same_graph (m r : Machine State Symbol)
    (hte : r.transition = m.transition) (hfin : r.final = m.final) (s : State) (w : List Symbol) :
    r.accepts s w = m.accepts s w := by
  induction w generalizing s with
  | nil => exact congrFun hfin s
  | cons a w ih => simp [Machine.accepts, hte, ih]

theorem Machine.sampleReachable_sound (m : Machine State Symbol) (K : Nat) {s : State}
    (hs : s ∈ m.states) :
    (m.sampleReachable K s hs).Nodup ∧ (m.sampleReachable K s hs).length ≤ K ∧
      ∀ w ∈ m.sampleReachable K s hs, m.accepts s w = true ∧ ∀ a ∈ w, a ∈ m.alphabet := by
  let r := m.reachable s hs
  obtain ⟨hnd, hlen, hgood⟩ := r.val.sample_sound K r.property.1
  refine ⟨hnd, hlen, fun w hw => ?_⟩
  obtain ⟨ha, hmem⟩ := hgood w hw
  rw [m.accepts_of_same_graph r.val r.property.2.2.1 r.property.2.2.2] at ha
  exact ⟨ha, fun a ha => r.property.2.1 ▸ hmem a ha⟩

theorem Machine.sampleReachable_complete (m : Machine State Symbol) (K : Nat) {s : State}
    (hs : s ∈ m.states) {w : List Symbol} (hlt : (m.sampleReachable K s hs).length < K)
    (h : m.accepts s w = true) (ha : ∀ a ∈ w, a ∈ m.alphabet) :
    w ∈ m.sampleReachable K s hs := by
  let r := m.reachable s hs
  refine r.val.sample_complete_of_lt K r.property.1 hlt ?_ ?_
  · rw [m.accepts_of_same_graph r.val r.property.2.2.1 r.property.2.2.2]
    exact h
  · intro a hm
    exact r.property.2.1.symm ▸ ha a hm

#print axioms Machine.sample_sound

#print axioms Machine.sample_complete_of_lt

end Sabrina.OWL2.SROIQD.Termination.RegularWords
