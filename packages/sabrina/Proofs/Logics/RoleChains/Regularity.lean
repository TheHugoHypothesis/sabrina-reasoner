import Sabrina.Logics.RoleChains.Regularity
import Proofs.Logics.RoleChains.Semantics

/-! Proofs about `Sabrina.Logics.RoleChains.Regularity`. -/

namespace Sabrina.RoleChains

open Sabrina.ALC

private theorem beginsWithHead_sound {rank head word}
    (h : beginsWithHead rank head word = true) :
    ∃ rest, word = (head, false) :: rest ∧ ∀ r ∈ rest, rank r.1 < rank head := by
  cases word with
  | nil => simp [beginsWithHead] at h
  | cons r rest =>
    simp only [beginsWithHead, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, lower,
      decide_eq_true_eq] at h
    exact ⟨rest, by rw [h.1], h.2⟩

theorem checkRegular_sound {rank rules chains} (h : checkRegular rank rules chains = true) :
    Ranked rank rules chains := by
  simp only [checkRegular, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun r s hrs => h.1 (r,s) hrs, ?_⟩
  intro c hc
  obtain ⟨hlen, hshape⟩ := h.2 c hc
  refine ⟨hlen, ?_⟩
  simp only [shapeOK, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, lower, decide_eq_true_eq] at hshape
  rcases hshape with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (beginsWithHead_sound h)))
  · obtain ⟨tail, he, htail⟩ := beginsWithHead_sound h
    have hp := congrArg List.reverse he
    simp only [List.reverse_reverse, List.reverse_cons] at hp
    exact Or.inr (Or.inr (Or.inr
      ⟨tail.reverse, hp, fun r hr => htail r (List.mem_reverse.mp hr)⟩))

private theorem beginsWithHead_complete {rank head rest}
    (h : ∀ r ∈ rest, rank r.1 < rank head) :
    beginsWithHead rank head ((head, false) :: rest) = true := by
  simpa [beginsWithHead, lower, List.all_eq_true] using h

/-- The checker recognizes precisely the rank witnesses used by the
role-language construction. -/
theorem checkRegular_iff {rank rules chains} :
    checkRegular rank rules chains = true ↔ Ranked rank rules chains := by
  refine ⟨checkRegular_sound, fun ⟨hrules, hchains⟩ => ?_⟩
  simp only [checkRegular, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun rs h => hrules rs.1 rs.2 h, fun c hc => ?_⟩
  obtain ⟨hlen, hshape⟩ := hchains c hc
  refine ⟨hlen, ?_⟩
  simp only [shapeOK, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, lower, decide_eq_true_eq]
  rcases hshape with h | h | ⟨rs, he, h⟩ | ⟨rs, he, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (he.symm ▸ beginsWithHead_complete h)))
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [he, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact beginsWithHead_complete fun r hr => h r (List.mem_reverse.mp hr)

/-- Rank order is invariant under inverse and cannot conflict with any
    hierarchy consequence obtained by mirroring and closure. -/
theorem Ranked.respectsClosure {rank rules chains} (h : Ranked rank rules chains)
    {r s : OrientedRole} (hrs : (r,s) ∈ roleClosure rules) : rank r.1 ≤ rank s.1 := by
  apply ALCH.close_sound (R := fun a b : OrientedRole => rank a.1 ≤ rank b.1) _ Nat.le_trans hrs
  intro a b hab
  rcases List.mem_append.mp hab with hab | hab
  · exact h.1 a b hab
  · obtain ⟨⟨a',b'⟩, hm, he⟩ := List.mem_map.mp hab
    cases he
    exact h.1 a' b' hm

/-- The strict order induced by a checked rank has no reverse path in the
simple inclusion hierarchy, including inclusions obtained by inversion. -/
theorem Ranked.noReverseInclusion {rank rules chains} (h : Ranked rank rules chains)
    {r s : OrientedRole} (hlt : rank r.1 < rank s.1) : (s, r) ∉ roleClosure rules :=
  fun hr => Nat.not_le_of_lt hlt (h.respectsClosure hr)

private theorem compressRank_mono {names : List String} {rank : Rank} {r s : String}
    (h : rank r ≤ rank s) : compressRank names rank r ≤ compressRank names rank s :=
  List.countP_mono_left (fun _ _ hx => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hx) h))

private theorem compressRank_strict {names : List String} {rank : Rank} {r s : String}
    (hr : r ∈ names) (h : rank r < rank s) :
    compressRank names rank r < compressRank names rank s := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hr
  have hbefore := compressRank_mono (names := before) (Nat.le_of_lt h)
  have hafter := compressRank_mono (names := after) (Nat.le_of_lt h)
  simp [compressRank, List.countP_append, h] at hbefore hafter ⊢
  omega

private theorem compressRank_ranked {rank rules chains} (h : Ranked rank rules chains) :
    Ranked (compressRank (roleNames rules chains) rank) rules chains := by
  have strict {c : Chain} (hc : c ∈ chains) {r : OrientedRole} (hr : r ∈ c.body)
      (hlt : rank r.1 < rank c.head) :
      compressRank (roleNames rules chains) rank r.1 <
        compressRank (roleNames rules chains) rank c.head := by
    apply compressRank_strict _ hlt
    simp only [roleNames, List.mem_eraseDups, List.mem_append]
    exact Or.inr (List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_of_mem _ (List.mem_map_of_mem hr)⟩)
  refine ⟨fun r s hr => compressRank_mono (h.1 r s hr), fun c hc => ?_⟩
  obtain ⟨hlen, hshape⟩ := h.2 c hc
  refine ⟨hlen, ?_⟩
  rcases hshape with eq | lowerAll | ⟨rs, eq, lowerRest⟩ | ⟨rs, eq, lowerRest⟩
  · exact Or.inl eq
  · exact Or.inr (Or.inl fun r hr => strict hc hr (lowerAll r hr))
  · exact Or.inr (Or.inr (Or.inl ⟨rs, eq, fun r hr =>
      strict hc (eq.symm ▸ List.mem_cons_of_mem _ hr) (lowerRest r hr)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rs, eq, fun r hr =>
      strict hc (eq.symm ▸ List.mem_append_left _ hr) (lowerRest r hr)⟩))

private theorem map_mem_rankTables (bound : Nat) (rank : Rank) (names : List String)
    (h : ∀ n ∈ names, rank n ≤ bound) :
    names.map (fun n => (n, rank n)) ∈ rankTables bound names := by
  induction names with
  | nil => simp [rankTables]
  | cons r rs ih =>
    refine List.mem_flatMap.mpr ⟨rank r, List.mem_range.mpr (Nat.lt_succ_of_le
      (h r (List.mem_cons_self ..))), ?_⟩
    exact List.mem_map_of_mem (ih fun n hn => h n (List.mem_cons_of_mem _ hn))

private theorem tableRank_map {names : List String} {rank : Rank} {r : String}
    (h : r ∈ names) : tableRank (names.map fun n => (n, rank n)) r = rank r := by
  induction names with
  | nil => simp at h
  | cons n ns ih =>
    by_cases he : r = n
    · subst n; simp [tableRank]
    · have hb : (r == n) = false := by simpa using he
      simpa only [tableRank, List.map_cons, List.lookup_cons, hb] using
        ih ((List.mem_cons.mp h).resolve_left he)

private theorem rankTable_ranked {rules chains rank} (h : Ranked rank rules chains) :
    Ranked (tableRank ((roleNames rules chains).map fun n => (n, rank n))) rules chains := by
  have ruleMem {r s : OrientedRole} (hrs : (r,s) ∈ rules) :
      r.1 ∈ roleNames rules chains ∧ s.1 ∈ roleNames rules chains := by
    simp only [roleNames, List.mem_eraseDups, List.mem_append]
    exact ⟨Or.inl (List.mem_flatMap.mpr ⟨(r,s), hrs, by simp⟩),
      Or.inl (List.mem_flatMap.mpr ⟨(r,s), hrs, by simp⟩)⟩
  have chainMem {c : Chain} (hc : c ∈ chains) {r : String} (hr : r ∈ c.head :: c.bodyNames) :
      r ∈ roleNames rules chains := by
    simp only [roleNames, List.mem_eraseDups, List.mem_append]
    exact Or.inr (List.mem_flatMap.mpr ⟨c, hc, hr⟩)
  refine ⟨fun r s hr => ?_, fun c hc => ?_⟩
  · rw [tableRank_map (ruleMem hr).1, tableRank_map (ruleMem hr).2]
    exact h.1 r s hr
  · obtain ⟨hlen, hshape⟩ := h.2 c hc
    have lower {r : OrientedRole} (hr : r ∈ c.body) (hlt : rank r.1 < rank c.head) :
        tableRank ((roleNames rules chains).map fun n => (n, rank n)) r.1 <
          tableRank ((roleNames rules chains).map fun n => (n, rank n)) c.head := by
      rw [tableRank_map (chainMem hc (List.mem_cons_of_mem _ (List.mem_map_of_mem hr))),
        tableRank_map (chainMem hc (List.mem_cons_self ..))]
      exact hlt
    refine ⟨hlen, ?_⟩
    rcases hshape with eq | lowerAll | ⟨rs, eq, lowerRest⟩ | ⟨rs, eq, lowerRest⟩
    · exact Or.inl eq
    · exact Or.inr (Or.inl fun r hr => lower hr (lowerAll r hr))
    · exact Or.inr (Or.inr (Or.inl ⟨rs, eq, fun r hr =>
        lower (eq.symm ▸ List.mem_cons_of_mem _ hr) (lowerRest r hr)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rs, eq, fun r hr =>
        lower (eq.symm ▸ List.mem_append_left _ hr) (lowerRest r hr)⟩))

/-! ### Strict cycles: a fast, sound refutation

Each chain's rank constraints are fixed by its shape (`lowerRoles`), so the constraints form a
graph with `≤` edges (simple inclusions) and `<` edges (chain bodies). A cycle through a `<`
edge rules out every rank. The check below finds such cycles in polynomial time, so
non-regular hierarchies are rejected without the exhaustive search. -/

/-- `rank r.1 < rank c.head` for every role `lowerRoles c` lists, whenever a rank exists. -/
private theorem Ranked.lowerRoles_lt {rank rules chains} (h : Ranked rank rules chains)
    {c : Chain} (hc : c ∈ chains) {r : OrientedRole} (hr : r ∈ lowerRoles c) :
    rank r.1 < rank c.head := by
  obtain ⟨hlen, hshape⟩ := h.2 c hc
  unfold lowerRoles at hr
  split at hr
  · simp at hr
  · rename_i hne
    have hne : c.body ≠ [(c.head, false), (c.head, false)] := fun he => hne (by simp [he])
    split at hr
    · rename_i hhd
      have hhd : c.body.head? = some (c.head, false) := by simpa using hhd
      have hmem : r ∈ c.body := List.mem_of_mem_drop hr
      rcases hshape with heq | hall | ⟨rest, heq, hlow⟩ | ⟨rest, heq, hlow⟩
      · exact absurd heq hne
      · exact hall r hmem
      · rw [heq] at hr; exact hlow r (by simpa using hr)
      · -- `c.body = rest ++ [head]` and it starts with `head`, so `head ∈ rest`: no rank.
        cases rest with
        | nil => rw [heq] at hlen; simp at hlen
        | cons x xs =>
          rw [heq] at hhd
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
          exact absurd (hlow x List.mem_cons_self) (by rw [hhd]; exact Nat.lt_irrefl _)
    · rename_i hhd
      split at hr
      · rename_i hlast
        have hlast : c.body.getLast? = some (c.head, false) := by simpa using hlast
        have hmem : r ∈ c.body := List.dropLast_subset _ hr
        rcases hshape with heq | hall | ⟨rest, heq, hlow⟩ | ⟨rest, heq, hlow⟩
        · exact absurd heq hne
        · exact hall r hmem
        · exact absurd (by simp [heq]) hhd
        · rw [heq] at hr; exact hlow r (by simpa using hr)
      · rename_i hlast
        rcases hshape with heq | hall | ⟨rest, heq, hlow⟩ | ⟨rest, heq, hlow⟩
        · exact absurd heq hne
        · exact hall r hr
        · exact absurd (by simp [heq]) hhd
        · exact absurd (by simp [heq]) hlast

private theorem reach_le {rank : Rank} {E : List (String × String)} {b : String}
    (hE : ∀ e ∈ E, rank e.1 ≤ rank e.2) :
    ∀ (n : Nat) (S : List String), (∀ x ∈ S, rank b ≤ rank x) →
      ∀ x ∈ reach E n S, rank b ≤ rank x := by
  intro n
  induction n with
  | zero => intro S hS x hx; exact hS x hx
  | succ n ih =>
    intro S hS
    have hstep : ∀ x ∈ reachStep E S, rank b ≤ rank x := by
      intro x hx
      simp only [reachStep, List.mem_eraseDups, List.mem_append, List.mem_map,
        List.mem_filter] at hx
      rcases hx with hx | ⟨e, ⟨he, hsrc⟩, rfl⟩
      · exact hS x hx
      · exact Nat.le_trans (hS e.1 (List.contains_iff_mem.mp hsrc)) (hE e he)
    simp only [reach]
    split
    · exact hS
    · exact ih _ hstep

theorem Ranked.not_strictCycle {rank rules chains} (h : Ranked rank rules chains) :
    strictCycle rules chains = false := by
  have hstrict : ∀ e ∈ strictEdges chains, rank e.1 < rank e.2 := by
    intro e he
    simp only [strictEdges, List.mem_flatMap, List.mem_map] at he
    obtain ⟨c, hc, r, hr, rfl⟩ := he
    exact h.lowerRoles_lt hc hr
  have hE : ∀ e ∈ rankEdges rules chains, rank e.1 ≤ rank e.2 := by
    intro e he
    simp only [rankEdges, List.mem_append, List.mem_map] at he
    rcases he with ⟨⟨r, s⟩, hrs, rfl⟩ | he
    · exact h.1 r s hrs
    · exact Nat.le_of_lt (hstrict e he)
  simp only [strictCycle, List.any_eq_false]
  intro e he hreach
  have hle := reach_le (b := e.2) hE _ [e.2] (by simp) e.1 (List.contains_iff_mem.mp hreach)
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle (hstrict e he))

theorem findRank_sound {rules chains rank} (h : findRank rules chains = some rank) :
    Ranked rank rules chains := by
  simp only [findRank] at h
  split at h
  · next he =>
    cases h
    exact checkRegular_sound he
  · split at h
    · cases h
    · obtain ⟨table, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have hc : checkRegular (tableRank table) rules chains = true :=
        List.find?_some (p := fun t => checkRegular (tableRank t) rules chains) ht
      exact checkRegular_sound hc

theorem findRank_complete {rules chains rank} (h : Ranked rank rules chains) :
    (findRank rules chains).isSome = true := by
  simp only [findRank]
  split
  · rfl
  · split
    · rename_i hcyc; rw [h.not_strictCycle] at hcyc; cases hcyc
    · simp only [Option.isSome_map]
      apply List.find?_isSome.mpr
      let names := roleNames rules chains
      let small := compressRank names rank
      refine ⟨names.map (fun n => (n, small n)), ?_, ?_⟩
      · exact map_mem_rankTables names.length small names (fun _ _ => List.countP_le_length)
      · exact checkRegular_iff.mpr (rankTable_ranked (compressRank_ranked h))

theorem findRank_iff {rules chains} :
    (findRank rules chains).isSome = true ↔ ∃ rank, Ranked rank rules chains := by
  constructor
  · intro h
    obtain ⟨rank, hr⟩ := Option.isSome_iff_exists.mp h
    exact ⟨rank, findRank_sound hr⟩
  · rintro ⟨_, h⟩
    exact findRank_complete h

end Sabrina.RoleChains
