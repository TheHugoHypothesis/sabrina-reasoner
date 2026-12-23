import Sabrina.Services.Explain.MinimalSets

/-! Proofs about `Sabrina.Services.Explain.MinimalSets`. -/

namespace Sabrina.OWL2.Justification

variable {α : Type} [BEq α] [LawfulBEq α]

theorem dedupList_mem_iff {o : List α} {a : α} :
    a ∈ dedupList o ↔ a ∈ o := by
  induction o generalizing a with
  | nil => simp [dedupList]
  | cons x tl ih =>
    simp only [dedupList]
    cases hc : (dedupList tl).contains x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
    · simp only [↓reduceIte, List.mem_cons, ih]
      have hx : x ∈ tl := ih.mp (List.contains_iff_mem.mp hc)
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun e => e ▸ hx) id⟩

theorem dedupList_nodup (o : List α) : (dedupList o).Nodup := by
  induction o with
  | nil => simp [dedupList]
  | cons x tl ih =>
    simp only [dedupList]
    cases hc : (dedupList tl).contains x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      exact ⟨(fun h => by rw [List.contains_iff_mem.mpr h] at hc; cases hc), ih⟩
    · simp only [↓reduceIte]; exact ih

theorem mem_take_or_drop {α : Type _} {xs : List α} {n : Nat} {a : α}
    (h : a ∈ xs) : a ∈ xs.take n ∨ a ∈ xs.drop n := by
  have heq : xs.take n ++ xs.drop n = xs := List.take_append_drop n xs
  rw [← heq] at h
  exact List.mem_append.mp h

theorem binaryShrink_sound {P : List α → Prop}
    (hmono : ∀ {o1 o2}, (∀ a ∈ o1, a ∈ o2) → P o1 → P o2)
    {pred : List α → Option Bool}
    {U : List α} (hpred : ∀ {o b}, (∀ a ∈ o, a ∈ U) → pred o = some b → (b = true ↔ P o))
    (bg cand res : List α)
    (hU : ∀ a ∈ bg ++ cand, a ∈ U)
    (hhold : P (bg ++ cand))
    (h : binaryShrink pred bg cand = some res) :
    (∀ a ∈ res, a ∈ cand) ∧ P (bg ++ res) := by
  have inU : ∀ {a}, a ∈ bg ∨ a ∈ cand → a ∈ U := fun h => hU _ (List.mem_append.mpr h)
  have hTake : ∀ {a}, a ∈ cand.take (cand.length / 2) → a ∈ cand := List.mem_of_mem_take
  have hDrop : ∀ {a}, a ∈ cand.drop (cand.length / 2) → a ∈ cand := List.mem_of_mem_drop
  unfold binaryShrink at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    exact ⟨fun _ ha => ha, hhold⟩
  · rename_i hgt
    obtain ⟨kr, hkr, hrest⟩ := Option.bind_eq_some_iff.mp h
    have hUr : ∀ a ∈ bg ++ cand.drop (cand.length / 2), a ∈ U := fun a ha =>
      (List.mem_append.mp ha).elim (fun h => inU (Or.inl h)) (fun h => inU (Or.inr (hDrop h)))
    have hUl : ∀ a ∈ bg ++ cand.take (cand.length / 2), a ∈ U := fun a ha =>
      (List.mem_append.mp ha).elim (fun h => inU (Or.inl h)) (fun h => inU (Or.inr (hTake h)))
    cases kr with
    | true =>
      simp only [↓reduceIte] at hrest
      have hPr : P (bg ++ cand.drop (cand.length / 2)) := (hpred hUr hkr).mp rfl
      have ⟨hsub, hP⟩ := binaryShrink_sound hmono hpred bg (cand.drop (cand.length / 2)) res hUr hPr hrest
      exact ⟨fun a ha => List.mem_of_mem_drop (hsub a ha), hP⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hrest
      obtain ⟨kl, hkl, hrest2⟩ := hrest
      cases kl with
      | true =>
        simp only [↓reduceIte] at hrest2
        have hPl : P (bg ++ cand.take (cand.length / 2)) := (hpred hUl hkl).mp rfl
        have ⟨hsub, hP⟩ := binaryShrink_sound hmono hpred bg (cand.take (cand.length / 2)) res hUl hPl hrest2
        exact ⟨fun a ha => List.mem_of_mem_take (hsub a ha), hP⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest2
        obtain ⟨left', hleft, right', hright, rfl⟩ := hrest2
        have hP1 : P ((bg ++ cand.drop (cand.length / 2)) ++ cand.take (cand.length / 2)) := by
          refine hmono (fun a ha => ?_) hhold
          rcases List.mem_append.mp ha with hb | hc
          · exact List.mem_append_left _ (List.mem_append_left _ hb)
          · rcases mem_take_or_drop (n := cand.length / 2) hc with ht | hd
            · exact List.mem_append_right _ ht
            · exact List.mem_append_left _ (List.mem_append_right _ hd)
        have hU1 : ∀ a ∈ (bg ++ cand.drop (cand.length / 2)) ++ cand.take (cand.length / 2), a ∈ U :=
          fun a ha => (List.mem_append.mp ha).elim (hUr a) (fun h => inU (Or.inr (hTake h)))
        have ⟨hsubL, hPL⟩ := binaryShrink_sound hmono hpred
          (bg ++ cand.drop (cand.length / 2)) (cand.take (cand.length / 2)) left' hU1 hP1 hleft
        have hP2 : P ((bg ++ left') ++ cand.drop (cand.length / 2)) := by
          refine hmono (fun a ha => ?_) hPL
          rcases List.mem_append.mp ha with hbr | hl
          · rcases List.mem_append.mp hbr with hb | hd
            · exact List.mem_append_left _ (List.mem_append_left _ hb)
            · exact List.mem_append_right _ hd
          · exact List.mem_append_left _ (List.mem_append_right _ hl)
        have hU2 : ∀ a ∈ (bg ++ left') ++ cand.drop (cand.length / 2), a ∈ U := fun a ha => by
          rcases List.mem_append.mp ha with hbl | hd
          · rcases List.mem_append.mp hbl with hb | hl
            · exact inU (Or.inl hb)
            · exact inU (Or.inr (hTake (hsubL a hl)))
          · exact inU (Or.inr (hDrop hd))
        have ⟨hsubR, hPR⟩ := binaryShrink_sound hmono hpred
          (bg ++ left') (cand.drop (cand.length / 2)) right' hU2 hP2 hright
        refine ⟨fun a ha => ?_, ?_⟩
        · rcases List.mem_append.mp ha with hl | hr
          · exact List.mem_of_mem_take (hsubL a hl)
          · exact List.mem_of_mem_drop (hsubR a hr)
        · refine hmono (fun a ha => ?_) hPR
          rcases List.mem_append.mp ha with hbl | hr
          · rcases List.mem_append.mp hbl with hb | hl
            · exact List.mem_append_left _ hb
            · exact List.mem_append_right _ (List.mem_append_left _ hl)
          · exact List.mem_append_right _ (List.mem_append_right _ hr)
termination_by cand.length
decreasing_by
  all_goals simp only [List.length_drop, List.length_take]; omega

theorem minimizeLinear_sound {P : List α → Prop}
    (hmono : ∀ {o1 o2}, (∀ a ∈ o1, a ∈ o2) → P o1 → P o2)
    {pred : List α → Option Bool}
    {U : List α} (hpred : ∀ {o b}, (∀ a ∈ o, a ∈ U) → pred o = some b → (b = true ↔ P o)) :
    ∀ (rem kept res : List α),
      (kept ++ rem).Nodup →
      (∀ a ∈ kept ++ rem, a ∈ U) →
      P (kept ++ rem) →
      (∀ k ∈ kept, ¬ P ((kept ++ rem).filter (· != k))) →
      minimizeLinear pred kept rem = some res →
      (∀ a ∈ res, a ∈ kept ++ rem) ∧ P res ∧ (∀ a ∈ res, ¬ P (res.filter (· != a))) := by
  intro rem
  induction rem with
  | nil =>
    intro kept res _ _ hP hmin h
    simp only [minimizeLinear, Option.some.injEq] at h; subst h
    simp only [List.append_nil] at hP hmin ⊢
    refine ⟨fun a ha => List.mem_reverse.mp ha,
      hmono (fun a ha => List.mem_reverse.mpr ha) hP,
      fun a ha hPa => ?_⟩
    have haK : a ∈ kept := List.mem_reverse.mp ha
    exact hmin a haK (hmono (fun x hx => by
      simp only [List.mem_filter, List.mem_reverse] at hx ⊢
      exact hx) hPa)
  | cons a rest ih =>
    intro kept res hnd hU hP hmin h
    have hUkr : ∀ x ∈ kept ++ rest, x ∈ U := fun x hx =>
      hU x ((List.mem_append.mp hx).elim (fun hk => List.mem_append_left _ hk)
        (fun hr => List.mem_append_right _ (List.mem_cons_of_mem _ hr)))
    have hUakr : ∀ x ∈ (a :: kept) ++ rest, x ∈ U := fun x hx => by
      simp only [List.cons_append, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hU _ (List.mem_append_right _ (List.mem_cons_self ..))
      · exact hUkr x hx
    simp only [minimizeLinear, Option.bind_eq_some_iff] at h
    obtain ⟨stillHolds, hcheck, hrec⟩ := h
    have hndDisj : a ∉ kept ∧ a ∉ rest ∧ (kept ++ rest).Nodup := by
      have h1 := List.nodup_append.mp hnd
      have h2 := List.nodup_cons.mp h1.2.1
      refine ⟨fun hk => h1.2.2 a hk a (List.mem_cons_self ..) rfl, h2.1,
        List.nodup_append.mpr ⟨h1.1, h2.2, fun x hx y hy => h1.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩⟩
    cases stillHolds with
    | true =>
      simp only [↓reduceIte] at hrec
      have hP' : P (kept ++ rest) := (hpred hUkr hcheck).mp rfl
      have hmin' : ∀ k ∈ kept, ¬ P ((kept ++ rest).filter (· != k)) := fun k hk hPk =>
        hmin k hk (hmono (fun x hx => by
          simp only [List.mem_filter, List.mem_append, List.mem_cons] at hx ⊢
          exact ⟨hx.1.elim Or.inl (fun hr => Or.inr (Or.inr hr)), hx.2⟩) hPk)
      obtain ⟨hsub, hPres, hMres⟩ := ih kept res hndDisj.2.2 hUkr hP' hmin' hrec
      refine ⟨fun x hx => ?_, hPres, hMres⟩
      rcases List.mem_append.mp (hsub x hx) with hk | hr
      · exact List.mem_append_left _ hk
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrec
      have hNotP : ¬ P (kept ++ rest) := fun hp => Bool.noConfusion ((hpred hUkr hcheck).mpr hp)
      have hnd' : ((a :: kept) ++ rest).Nodup := by
        simp only [List.cons_append, List.nodup_cons]
        exact ⟨fun h => (List.mem_append.mp h).elim hndDisj.1 hndDisj.2.1, hndDisj.2.2⟩
      have hP' : P ((a :: kept) ++ rest) :=
        hmono (fun x hx => by
          simp only [List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with hk | rfl | hr
          · exact Or.inl (Or.inr hk)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hr) hP
      have hmin' : ∀ k ∈ a :: kept, ¬ P (((a :: kept) ++ rest).filter (· != k)) := by
        intro k hk hPk
        rcases List.mem_cons.mp hk with rfl | hk'
        · apply hNotP
          refine hmono (fun x hx => ?_) hPk
          simp only [List.mem_filter, List.mem_append, List.mem_cons, bne_iff_ne] at hx ⊢
          rcases hx with ⟨(rfl | hxk) | hxr, hne⟩
          · exact absurd rfl hne
          · exact Or.inl hxk
          · exact Or.inr hxr
        · apply hmin k hk'
          refine hmono (fun x hx => ?_) hPk
          simp only [List.mem_filter, List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with ⟨(rfl | hxk) | hxr, hne⟩
          · exact ⟨Or.inr (Or.inl rfl), hne⟩
          · exact ⟨Or.inl hxk, hne⟩
          · exact ⟨Or.inr (Or.inr hxr), hne⟩
      obtain ⟨hsub, hPres, hMres⟩ := ih (a :: kept) res hnd' hUakr hP' hmin' hrec
      refine ⟨fun x hx => ?_, hPres, hMres⟩
      simp only [List.mem_append, List.mem_cons] at hsub ⊢
      rcases hsub x hx with (rfl | hxk) | hxr
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hxk
      · exact Or.inr (Or.inr hxr)

theorem findOneMinimal_sound {P : List α → Prop}
    (hmono : ∀ {o1 o2}, (∀ a ∈ o1, a ∈ o2) → P o1 → P o2)
    {pred : List α → Option Bool}
    {U : List α} (hpred : ∀ {o b}, (∀ a ∈ o, a ∈ U) → pred o = some b → (b = true ↔ P o))
    {cand res : List α} (hUc : ∀ a ∈ cand, a ∈ U) (hP : P cand)
    (h : findOneMinimal pred cand = some res) :
    (∀ a ∈ res, a ∈ cand) ∧ P res ∧ (∀ a ∈ res, ¬ P (res.filter (· != a))) := by
  unfold findOneMinimal at h
  obtain ⟨shrunk, hshr, hmin⟩ := Option.bind_eq_some_iff.mp h
  have hPclean : P ([] ++ dedupList cand) :=
    hmono (fun a ha => dedupList_mem_iff.mpr ha) hP
  obtain ⟨hsub1, hP1⟩ := binaryShrink_sound hmono hpred [] (dedupList cand) shrunk
    (fun a ha => hUc a (dedupList_mem_iff.mp (by simpa using ha))) hPclean hshr
  have hP2 : P ([] ++ dedupList shrunk) :=
    hmono (fun a ha => dedupList_mem_iff.mpr ha) hP1
  have hnd2 : ([] ++ dedupList shrunk).Nodup := dedupList_nodup shrunk
  obtain ⟨hsub2, hPres, hMres⟩ := minimizeLinear_sound hmono hpred (dedupList shrunk) [] res
    hnd2 (fun a ha => hUc a (dedupList_mem_iff.mp (hsub1 a (dedupList_mem_iff.mp (by simpa using ha))))) hP2 (fun _ hk => by cases hk) hmin
  refine ⟨fun a ha => ?_, hPres, hMres⟩
  have h1 : a ∈ dedupList shrunk := by simpa using hsub2 a ha
  exact dedupList_mem_iff.mp (hsub1 a (dedupList_mem_iff.mp h1))

theorem minimizeLinear_nodup {pred : List α → Option Bool} :
    ∀ (rem kept res : List α), (kept ++ rem).Nodup → minimizeLinear pred kept rem = some res →
      res.Nodup := by
  intro rem
  induction rem with
  | nil =>
    intro kept res hnd h
    simp only [minimizeLinear, Option.some.injEq] at h; subst h
    exact (List.reverse_perm kept).nodup_iff.mpr (by simpa using hnd)
  | cons a rest ih =>
    intro kept res hnd h
    simp only [minimizeLinear, Option.bind_eq_some_iff] at h
    obtain ⟨b, -, h⟩ := h
    cases b with
    | true =>
      exact ih kept res (hnd.sublist (List.Sublist.append_left (List.sublist_cons_self a rest) kept))
        (by simpa using h)
    | false => exact ih (a :: kept) res (List.perm_middle.nodup_iff.mp hnd) (by simpa using h)

theorem findOneMinimal_nodup {pred : List α → Option Bool} {cand res : List α}
    (h : findOneMinimal pred cand = some res) : res.Nodup := by
  unfold findOneMinimal at h
  obtain ⟨shrunk, -, hmin⟩ := Option.bind_eq_some_iff.mp h
  exact minimizeLinear_nodup _ [] _ (dedupList_nodup shrunk) hmin

theorem spawnChunks_get {α β : Type} (chunk : Nat) (f : α → β)
    (workers : Nat) (xs : List α) :
    (spawnChunks chunk f workers xs).flatMap Task.get = xs.map f := by
  induction workers generalizing xs with
  | zero => simp [spawnChunks]
  | succ workers ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [spawnChunks, List.splitAt_eq, List.flatMap_cons, Task.spawn, ih]
      rw [← List.map_append, List.take_append_drop]

theorem mapIndependent_eq {α β : Type} (workers : Nat) (f : α → β) (xs : List α) :
    mapIndependent workers f xs = xs.map f := by
  unfold mapIndependent
  split
  · rfl
  · apply spawnChunks_get

theorem sameSet_iff {xs ys : List α} : sameSet xs ys = true ↔ ∀ a, a ∈ xs ↔ a ∈ ys := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun h a => ⟨h.1 a, h.2 a⟩, fun h => ⟨fun a => (h a).mp, fun a => (h a).mpr⟩⟩

theorem isSupersetHit_iff {h1 h2 : List α} : isSupersetHit h1 h2 = true ↔ ∀ a ∈ h1, a ∈ h2 := by
  simp [isSupersetHit, List.all_eq_true]

theorem hstLoop_workers_eq (pred : List α → Option Bool) (base : List α) (dfs : Bool)
    (limit : Option Nat) (workers batchWidth : Nat) :
    ∀ (fuel : Nat) (queue closedHits found : List (List α)),
      hstLoop pred base dfs limit workers batchWidth fuel queue closedHits found =
      hstLoop pred base dfs limit 1 batchWidth fuel queue closedHits found := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ n ih =>
    intro queue closedHits found
    simp only [hstLoop, mapIndependent_eq, ih]

theorem enumerateMinimal_workers_eq (pred : List α → Option Bool) (base : List α)
    (limit : Option Nat) (workers : Nat) :
    enumerateMinimal pred base limit workers = enumerateMinimal pred base limit 1 :=
  hstLoop_workers_eq ..

/-! ## 5. Correctness of the search -/

theorem length_le_of_nodup_subset {xs ys : List α} (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx, hnd⟩ := List.nodup_cons.mp hnd
    have hxy : x ∈ ys := hsub x (List.mem_cons_self ..)
    have := ih (ys := ys.erase x) hnd fun a ha =>
      (List.mem_erase_of_ne (by rintro rfl; exact hx ha)).mpr (hsub a (List.mem_cons_of_mem _ ha))
    rw [List.length_erase_of_mem hxy] at this
    have hpos := List.length_pos_of_mem hxy
    simp only [List.length_cons]
    omega

theorem children_weight {base j hit : List α} (hhit : NodeOK base hit) (hnd : j.Nodup)
    (hjb : ∀ a ∈ j, a ∈ base) :
    queueWeight base.length (children j hit) < nodeWeight base.length hit := by
  have hj := length_le_of_nodup_subset hnd hjb
  have hh := length_le_of_nodup_subset hhit.1 hhit.2
  have hsum : queueWeight base.length (children j hit) =
      j.length * (base.length + 2) ^ (base.length - hit.length) := by
    clear hj hnd hjb
    induction j with
    | nil => simp [queueWeight, children]
    | cons a j ih =>
      have e : children (a :: j) hit = (a :: hit) :: children j hit := rfl
      rw [e, queueWeight_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
      simp [nodeWeight]
  have hw : nodeWeight base.length hit =
      (base.length + 2) * (base.length + 2) ^ (base.length - hit.length) := by
    unfold nodeWeight
    rw [show base.length + 1 - hit.length = (base.length - hit.length) + 1 by omega,
      Nat.pow_succ, Nat.mul_comm]
  rw [hsum, hw]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))

section Search

variable {pred : List α → Option Bool} {P : List α → Prop} {base : List α}

/-- Two different minimal subsets: the first has an element outside the second. -/
theorem MinimalSet.exists_not_mem (hP : Decides pred P base) {F J : List α}
    (hF : MinimalSet P base F) (hJ : MinimalSet P base J) (hne : ¬ ∀ a, a ∈ F ↔ a ∈ J) :
    ∃ a ∈ F, a ∉ J := by
  apply Classical.byContradiction
  intro hno
  have hsub : ∀ a ∈ F, a ∈ J := fun a ha =>
    Classical.byContradiction fun h => hno ⟨a, ha, h⟩
  refine hne fun b => ⟨hsub b, fun hb => Classical.byContradiction fun hbF => ?_⟩
  refine hJ.2.2 b hb (hP.mono (fun a ha => ?_) hF.2.1)
  exact List.mem_filter.mpr ⟨hsub a ha, bne_iff_ne.mpr fun h => hbF (h ▸ ha)⟩

/-- A node disjoint from `J` has a child disjoint from `J`, unless its label is `J`. -/
theorem child_disj (hP : Decides pred P base) {F J hit : List α} (hF : MinimalSet P base F)
    (hJ : MinimalSet P base J) (hne : ¬ ∀ a, a ∈ F ↔ a ∈ J) (hd : Disj hit J) :
    ∃ c ∈ children F hit, Disj c J := by
  obtain ⟨a, haF, haJ⟩ := hF.exists_not_mem hP hJ hne
  refine ⟨a :: hit, List.mem_map.mpr ⟨a, haF, rfl⟩, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact haJ
  · exact hd x hx

/-- No minimal subset avoids a closed node. -/
theorem closed_not_disj (hP : Decides pred P base) {C J : List α}
    (hC : ¬ P (base.filter fun a => !C.contains a)) (hJ : MinimalSet P base J) (hd : Disj C J) :
    False :=
  hC (hP.mono (fun a ha => List.mem_filter.mpr ⟨hJ.1 a ha, by
    have : a ∉ C := fun h => hd a h ha
    simpa using this⟩) hJ.2.1)

theorem evalHSTNode_none (hP : Decides pred P base) {hit : List α}
    (h : evalHSTNode pred base hit = some none) :
    ¬ P (base.filter fun a => !hit.contains a) := by
  unfold evalHSTNode at h
  obtain ⟨holds, hchk, h⟩ := Option.bind_eq_some_iff.mp h
  cases holds with
  | true => simp at h
  | false =>
    exact fun hp => absurd ((hP.exact (fun a ha => (List.mem_filter.mp ha).1) hchk).mpr hp) (by simp)

theorem evalHSTNode_some (hP : Decides pred P base) {hit j : List α}
    (h : evalHSTNode pred base hit = some (some j)) :
    MinimalSet P base j ∧ j.Nodup ∧ Disj j hit := by
  unfold evalHSTNode at h
  obtain ⟨holds, hchk, h⟩ := Option.bind_eq_some_iff.mp h
  cases holds with
  | false => simp at h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
      Option.some.injEq, exists_eq_right] at h
    have hsub : ∀ a ∈ base.filter (fun a => !hit.contains a), a ∈ base :=
      fun a ha => (List.mem_filter.mp ha).1
    obtain ⟨hs, hp, hm⟩ := findOneMinimal_sound hP.mono hP.exact hsub
      ((hP.exact hsub hchk).mp rfl) h
    refine ⟨⟨fun a ha => hsub a (hs a ha), hp, hm⟩, findOneMinimal_nodup h, fun a ha => ?_⟩
    simpa using (List.mem_filter.mp (hs a ha)).2

theorem popOpenBatch_spec (hP : Decides pred P base) {dfs : Bool} {closedHits found : List (List α)}
    (hcl : ∀ C ∈ closedHits, ¬ P (base.filter fun a => !C.contains a)) (hfo : FoundOK P base found) :
    ∀ (scan rem : Nat) (queue acc b r : List (List α)),
      popOpenBatch dfs closedHits found scan rem queue acc = (b, r) →
      (∀ h ∈ queue, NodeOK base h) → (∀ h ∈ acc, NodeOK base h) →
      (∀ h ∈ b, NodeOK base h) ∧ (∀ h ∈ r, NodeOK base h) ∧
      queueWeight base.length b + queueWeight base.length r ≤
        queueWeight base.length acc + queueWeight base.length queue ∧
      (acc ≠ [] → b ≠ []) ∧
      (0 < scan → 0 < rem → queue ≠ [] → b = [] →
        queueWeight base.length r < queueWeight base.length queue) ∧
      ∀ J, MinimalSet P base J → ¬ Listed found J → (∃ H, (H ∈ acc ∨ H ∈ queue) ∧ Disj H J) →
        ∃ H, (H ∈ b ∨ H ∈ r) ∧ Disj H J := by
  intro scan
  induction scan with
  | zero =>
    intro rem queue acc b r h hq ha
    simp only [popOpenBatch, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun h hh => ha h (List.mem_reverse.mp hh), hq, by rw [queueWeight_reverse]; exact Nat.le_refl _,
      by simp, fun h => absurd h (by simp), fun J _ _ ⟨H, hH, hd⟩ => ⟨H, by simpa using hH, hd⟩⟩
  | succ scan ih =>
    intro rem queue acc b r h hq ha
    cases rem with
    | zero =>
      simp only [popOpenBatch, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun h hh => ha h (List.mem_reverse.mp hh), hq, by rw [queueWeight_reverse]; exact Nat.le_refl _,
        by simp, fun _ h => absurd h (by simp), fun J _ _ ⟨H, hH, hd⟩ => ⟨H, by simpa using hH, hd⟩⟩
    | succ rem =>
    cases queue with
    | nil =>
      simp only [popOpenBatch, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun h hh => ha h (List.mem_reverse.mp hh), hq, by rw [queueWeight_reverse]; exact Nat.le_refl _,
        by simp, fun _ _ h => absurd rfl h, fun J _ _ ⟨H, hH, hd⟩ => ⟨H, by simpa using hH, hd⟩⟩
    | cons hit rest =>
      have hrest : ∀ h ∈ rest, NodeOK base h := fun h hh => hq h (List.mem_cons_of_mem _ hh)
      have hhit := hq hit (List.mem_cons_self ..)
      have hpos := nodeWeight_pos base.length hit
      simp only [popOpenBatch] at h
      split at h
      · rename_i hskip
        obtain ⟨h1, h2, h3, h4, -, h6⟩ := ih _ _ _ _ _ h hrest ha
        rw [queueWeight_cons]
        refine ⟨h1, h2, by omega, h4, fun _ _ _ hb => ?_, fun J hJ hn ⟨H, hH, hd⟩ => ?_⟩
        · subst hb
          have : acc = [] := Classical.byContradiction fun hne => h4 hne rfl
          subst this
          simp only [queueWeight, List.map_nil, List.sum_nil] at h3 ⊢
          omega
        · rcases hH with hH | hH
          · exact h6 J hJ hn ⟨H, .inl hH, hd⟩
          rcases List.mem_cons.mp hH with rfl | hH
          · simp only [Bool.or_eq_true, List.any_eq_true, isSupersetHit_iff] at hskip
            rcases hskip with ⟨C, hC, hsub⟩ | ⟨C, hC, hsub⟩
            · exact (closed_not_disj hP (hcl C hC) hJ fun a haC => hd a (hsub a haC)).elim
            · exact h6 J hJ hn ⟨C, .inl hC, fun a haC => hd a (hsub a haC)⟩
          · exact h6 J hJ hn ⟨H, .inr hH, hd⟩
      · split at h
        · rename_i F hfind
          have hF := hfo F (List.mem_of_find?_eq_some hfind)
          have hdis : Disj F hit := fun a haF => by
            have := List.find?_some hfind
            simp only [Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem] at this
            exact this a haF
          have hw := children_weight hhit hF.2 hF.1.1
          have hnext : ∀ h ∈ pushNodes dfs (children F hit) rest, NodeOK base h := fun h hh =>
            (mem_pushNodes.mp hh).elim (children_ok hhit hF.1.1 hdis h) (hrest h)
          obtain ⟨h1, h2, h3, h4, -, h6⟩ := ih _ _ _ _ _ h hnext ha
          rw [queueWeight_push] at h3
          rw [queueWeight_cons]
          refine ⟨h1, h2, by omega, h4, fun _ _ _ hb => ?_, fun J hJ hn ⟨H, hH, hd⟩ => ?_⟩
          · subst hb
            have : acc = [] := Classical.byContradiction fun hne => h4 hne rfl
            subst this
            simp only [queueWeight, List.map_nil, List.sum_nil] at h3 hw ⊢
            omega
          · rcases hH with hH | hH
            · exact h6 J hJ hn ⟨H, .inl hH, hd⟩
            rcases List.mem_cons.mp hH with rfl | hH
            · obtain ⟨c, hc, hcd⟩ := child_disj hP hF.1 hJ
                (fun he => hn ⟨F, List.mem_of_find?_eq_some hfind, he⟩) hd
              exact h6 J hJ hn ⟨c, .inr (mem_pushNodes.mpr (.inl hc)), hcd⟩
            · exact h6 J hJ hn ⟨H, .inr (mem_pushNodes.mpr (.inr hH)), hd⟩
        · obtain ⟨h1, h2, h3, h4, -, h6⟩ := ih _ _ _ _ _ h hrest fun h hh =>
            (List.mem_cons.mp hh).elim (fun e => e ▸ hhit) (ha h)
          rw [queueWeight_cons] at h3 ⊢
          refine ⟨h1, h2, by omega, fun _ => h4 (by simp), fun _ _ _ hb => absurd hb (h4 (by simp)),
            fun J hJ hn ⟨H, hH, hd⟩ => h6 J hJ hn ⟨H, ?_, hd⟩⟩
          rcases hH with hH | hH
          · exact .inl (List.mem_cons_of_mem _ hH)
          · rcases List.mem_cons.mp hH with rfl | hH
            · exact .inl (List.mem_cons_self ..)
            · exact .inr hH

theorem applyHSTBatch_spec (hP : Decides pred P base) {dfs : Bool} {limit : Option Nat} :
    ∀ (batch queue closedHits found q cl f : List (List α)),
      applyHSTBatch dfs limit (batch.zip (batch.map (evalHSTNode pred base))) queue closedHits
        found = some (q, cl, f) →
      (∀ h ∈ batch, NodeOK base h) → (∀ h ∈ queue, NodeOK base h) →
      (∀ C ∈ closedHits, ¬ P (base.filter fun a => !C.contains a)) → FoundOK P base found →
      found.Pairwise (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G) →
      (∀ h ∈ q, NodeOK base h) ∧ (∀ C ∈ cl, ¬ P (base.filter fun a => !C.contains a)) ∧
      FoundOK P base f ∧ f.Pairwise (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G) ∧
      (limit = none → queueWeight base.length q + batch.length ≤
        queueWeight base.length queue + queueWeight base.length batch) ∧
      ∀ J, MinimalSet P base J →
        (Listed found J ∨ ∃ H, (H ∈ batch ∨ H ∈ queue) ∧ Disj H J) →
        Listed f J ∨ ∃ H ∈ q, Disj H J := by
  intro batch
  induction batch with
  | nil =>
    intro queue closedHits found q cl f h _ hq hcl hfo hpw
    simp only [List.map_nil, List.zip_nil_right, applyHSTBatch, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hq, hcl, hfo, hpw, fun _ => by simp [queueWeight],
      fun J _ h => h.imp id fun ⟨H, hH, hd⟩ => ⟨H, by simpa using hH, hd⟩⟩
  | cons hit rest ih =>
    intro queue closedHits found q cl f h hb hq hcl hfo hpw
    have hhit := hb hit (List.mem_cons_self ..)
    have hrest : ∀ h ∈ rest, NodeOK base h := fun h hh => hb h (List.mem_cons_of_mem _ hh)
    have hpos := nodeWeight_pos base.length hit
    simp only [List.map_cons, List.zip_cons_cons, applyHSTBatch] at h
    cases he : evalHSTNode pred base hit with
    | none => rw [he] at h; cases h
    | some res =>
    rw [he] at h
    cases res with
    | none =>
      have hc := evalHSTNode_none hP he
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih _ _ _ _ _ _ h hrest hq
        (fun C hC => (List.mem_cons.mp hC).elim (fun e => e ▸ hc) (hcl C)) hfo hpw
      refine ⟨h1, h2, h3, h4, fun hl => ?_, fun J hJ h => h6 J hJ (h.imp id ?_)⟩
      · have := h5 hl
        rw [queueWeight_cons, List.length_cons]; omega
      · rintro ⟨H, hH, hd⟩
        refine ⟨H, hH.imp (fun hH => ?_) id, hd⟩
        rcases List.mem_cons.mp hH with rfl | hH
        · exact (closed_not_disj hP hc hJ hd).elim
        · exact hH
    | some j =>
      obtain ⟨hj, hjn, hjd⟩ := evalHSTNode_some hP he
      dsimp only at h
      split at h
      · rename_i hlim
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hfst : (rest.zip (rest.map (evalHSTNode pred base))).map Prod.fst = rest :=
          List.map_fst_zip (by simp)
        rw [hfst]
        refine ⟨fun h hh => ?_, hcl, hfo, hpw, fun hl => ?_, fun J _ h => h.imp id ?_⟩
        · rcases List.mem_append.mp hh with hh | hh
          · exact hb h hh
          · exact hq h hh
        · subst hl; simp [limitReached] at hlim
        · exact fun ⟨H, hH, hd⟩ => ⟨H, List.mem_append.mpr hH, hd⟩
      · have hw := children_weight hhit hjn hj.1
        have hfo' : FoundOK P base (if found.any (sameSet j) then found else j :: found) := by
          split
          · exact hfo
          · intro F hF
            rcases List.mem_cons.mp hF with rfl | hF
            · exact ⟨hj, hjn⟩
            · exact hfo F hF
        have hpw' : (if found.any (sameSet j) then found else j :: found).Pairwise
            (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G) := by
          split
          · exact hpw
          · rename_i hnew
            refine List.pairwise_cons.mpr ⟨fun G hG hs => hnew ?_, hpw⟩
            exact List.any_eq_true.mpr ⟨G, hG, sameSet_iff.mpr hs⟩
        have hjl : Listed (if found.any (sameSet j) then found else j :: found) j := by
          split
          · rename_i hold
            obtain ⟨G, hG, hs⟩ := List.any_eq_true.mp hold
            exact ⟨G, hG, fun a => (sameSet_iff.mp hs a).symm⟩
          · exact ⟨j, List.mem_cons_self .., fun _ => Iff.rfl⟩
        have hmono : ∀ {J}, Listed found J →
            Listed (if found.any (sameSet j) then found else j :: found) J := by
          rintro J ⟨F, hF, hs⟩
          split
          · exact ⟨F, hF, hs⟩
          · exact ⟨F, List.mem_cons_of_mem _ hF, hs⟩
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih _ _ _ _ _ _ h hrest
          (fun h hh => (mem_pushNodes.mp hh).elim (children_ok hhit hj.1 hjd h) (hq h))
          hcl hfo' hpw'
        refine ⟨h1, h2, h3, h4, fun hl => ?_, fun J hJ h => h6 J hJ ?_⟩
        · have := h5 hl
          rw [queueWeight_push] at this
          rw [queueWeight_cons, List.length_cons]; omega
        · rcases h with h | ⟨H, hH, hd⟩
          · exact .inl (hmono h)
          rcases hH with hH | hH
          · rcases List.mem_cons.mp hH with rfl | hH
            · by_cases hs : ∀ a, a ∈ j ↔ a ∈ J
              · obtain ⟨F, hF, hFj⟩ := hjl
                exact .inl ⟨F, hF, fun a => (hFj a).trans (hs a)⟩
              · obtain ⟨c, hc, hcd⟩ := child_disj hP hj hJ hs hd
                exact .inr ⟨c, .inr (mem_pushNodes.mpr (.inl hc)), hcd⟩
            · exact .inr ⟨H, .inl hH, hd⟩
          · exact .inr ⟨H, .inr (mem_pushNodes.mpr (.inr hH)), hd⟩

theorem hstLoop_spec (hP : Decides pred P base) {dfs : Bool} {limit : Option Nat}
    {workers batchWidth : Nat} :
    ∀ (fuel : Nat) (queue closedHits found res : List (List α)) (complete : Bool),
      hstLoop pred base dfs limit workers batchWidth fuel queue closedHits found =
        some (res, complete) →
      (∀ h ∈ queue, NodeOK base h) →
      (∀ C ∈ closedHits, ¬ P (base.filter fun a => !C.contains a)) → FoundOK P base found →
      found.Pairwise (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G) →
      (∀ J, MinimalSet P base J → Listed found J ∨ ∃ H ∈ queue, Disj H J) →
      FoundOK P base res ∧ res.Pairwise (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G) ∧
      (complete = true → ∀ J, MinimalSet P base J → Listed res J) ∧
      (limit = none → queueWeight base.length queue ≤ fuel → complete = true) := by
  have done : ∀ {queue found : List (List α)} {complete : Bool}, FoundOK P base found →
      found.Pairwise (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G) →
      (∀ J, MinimalSet P base J → Listed found J ∨ ∃ H ∈ queue, Disj H J) →
      (complete = true → queue = []) →
      FoundOK P base found.reverse ∧
      found.reverse.Pairwise (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G) ∧
      (complete = true → ∀ J, MinimalSet P base J → Listed found.reverse J) := by
    intro queue found complete hfo hpw hJ hc
    refine ⟨fun F hF => hfo F (List.mem_reverse.mp hF),
      List.pairwise_reverse.mpr (hpw.imp fun h h' => h fun a => (h' a).symm), fun h J hm => ?_⟩
    rcases hJ J hm with ⟨F, hF, hs⟩ | ⟨H, hH, -⟩
    · exact ⟨F, List.mem_reverse.mpr hF, hs⟩
    · rw [hc h] at hH; cases hH
  intro fuel
  induction fuel with
  | zero =>
    intro queue closedHits found res complete h hq hcl hfo hpw hJ
    simp only [hstLoop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := done (complete := queue.isEmpty) hfo hpw hJ List.isEmpty_iff.mp
    refine ⟨h1, h2, h3, fun _ hw => ?_⟩
    cases queue with
    | nil => rfl
    | cons a q =>
      rw [queueWeight_cons] at hw
      have := nodeWeight_pos base.length a
      omega
  | succ fuel ih =>
    intro queue closedHits found res complete h hq hcl hfo hpw hJ
    simp only [hstLoop] at h
    split at h
    · rename_i hemp
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := done (complete := true) hfo hpw hJ fun _ => List.isEmpty_iff.mp hemp
      exact ⟨h1, h2, h3, fun _ _ => rfl⟩
    rename_i hne
    split at h
    · rename_i hlim
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := done (complete := false) hfo hpw hJ fun h => nomatch h
      exact ⟨h1, h2, h3, fun hl => by subst hl; simp [limitReached] at hlim⟩
    · rcases hpop : popOpenBatch dfs closedHits found (queue.length + batchWidth * 8 + 16)
        (batchWidth + 1) queue [] with ⟨batch, remQueue⟩
      rw [hpop] at h
      obtain ⟨⟨q, cl, f⟩, hap, h⟩ := Option.bind_eq_some_iff.mp h
      rw [mapIndependent_eq] at hap
      obtain ⟨p1, p2, p3, -, p5, p6⟩ := popOpenBatch_spec hP hcl hfo _ _ _ _ _ _ hpop hq
        (fun _ h => nomatch h)
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := applyHSTBatch_spec hP _ _ _ _ _ _ _ hap p1 p2 hcl hfo hpw
      obtain ⟨r1, r2, r3, r4⟩ := ih _ _ _ _ _ h a1 a2 a3 a4 fun J hm => a6 J hm <| by
        rcases hJ J hm with hl | ⟨H, hH, hd⟩
        · exact .inl hl
        · by_cases hl : Listed found J
          · exact .inl hl
          · exact .inr (p6 J hm hl ⟨H, .inr hH, hd⟩)
      refine ⟨r1, r2, r3, fun hl hw => r4 hl ?_⟩
      show queueWeight base.length q ≤ fuel
      have hstep := a5 hl
      have hnil : queueWeight base.length ([] : List (List α)) = 0 := rfl
      rw [hnil] at p3
      cases batch with
      | nil =>
        have := p5 (by omega) (by omega) (fun h => hne (by simp [h])) rfl
        rw [hnil] at hstep
        simp only [List.length_nil] at hstep
        omega
      | cons b bs =>
        simp only [List.length_cons] at hstep
        omega

end Search

/-- **The search is sound and complete**: every listed set is a minimal subset of `base` with the
    property, no set is listed twice, a search reported complete lists every minimal subset (up to
    the order of its elements), and a search without a limit is always complete. -/
theorem enumerateMinimal_spec {pred : List α → Option Bool} {P : List α → Prop} {base : List α}
    (hP : Decides pred P base) {limit : Option Nat} {workers : Nat} {res : List (List α)}
    {complete : Bool} (h : enumerateMinimal pred base limit workers = some (res, complete)) :
    FoundOK P base res ∧ res.Pairwise (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G) ∧
    (complete = true → ∀ J, MinimalSet P base J → Listed res J) ∧
    (limit = none → complete = true) := by
  have hmem : ∀ a, a ∈ dedupList base ↔ a ∈ base := fun _ => dedupList_mem_iff
  have hP' : Decides pred P (dedupList base) :=
    ⟨hP.mono, fun ho => hP.exact fun a ha => (hmem a).mp (ho a ha)⟩
  unfold enumerateMinimal at h
  obtain ⟨h1, h2, h3, h4⟩ := hstLoop_spec hP' _ _ _ _ _ _ h
    (fun h hh => by
      rw [List.mem_singleton.mp hh]
      exact ⟨List.nodup_nil, fun _ h => nomatch h⟩)
    (fun _ h => nomatch h) (fun _ h => nomatch h) List.Pairwise.nil
    (fun J _ => .inr ⟨[], List.mem_singleton.mpr rfl, fun _ h => nomatch h⟩)
  refine ⟨fun F hF => ⟨(MinimalSet.congr_base hmem).mp (h1 F hF).1, (h1 F hF).2⟩, h2,
    fun hc J hJ => h3 hc J ((MinimalSet.congr_base hmem).mpr hJ), fun hl => h4 hl ?_⟩
  subst hl
  simp [queueWeight, nodeWeight, searchBound]

theorem explainMinimal_spec {pred : List α → Option Bool} {P : List α → Prop} {base : List α}
    (hP : Decides pred P base) {limit : Option Nat} {workers : Nat} {r : Explained α}
    (h : explainMinimal pred base limit workers = some r) : ExplainSpec P base limit r := by
  unfold explainMinimal at h
  obtain ⟨holds, hb, h⟩ := Option.bind_eq_some_iff.mp h
  have hx := hP.exact (fun _ h => h) hb
  cases holds with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨hx, fun _ h => (nomatch h), .nil, fun _ J hJ =>
      absurd (hx.mpr (hP.mono hJ.1 hJ.2.1)) (by simp), fun _ => rfl⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hl
      obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨hx, fun J' hJ' => ?_, List.pairwise_singleton .., fun h => (nomatch h), fun hn => ?_⟩
      · rw [List.mem_singleton.mp hJ']
        exact findOneMinimal_sound hP.mono hP.exact (fun _ h => h) (hx.mp rfl) hJ
      · subst hn; simp at hl
    · obtain ⟨⟨js, c⟩, he, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2, h3, h4⟩ := enumerateMinimal_spec hP he
      exact ⟨hx, fun J hJ => (h1 J hJ).1, h2, h3, h4⟩

/-- Searching a core of `base` loses nothing: `core` keeps the property of every subset. -/
theorem ExplainSpec.of_core {P : List α → Prop} {base core : List α} {limit : Option Nat}
    {r : Explained α} (hr : ExplainSpec P core limit r) (hsub : ∀ a ∈ core, a ∈ base)
    (hmono : ∀ {o1 o2 : List α}, (∀ a ∈ o1, a ∈ o2) → P o1 → P o2)
    (hcore : ∀ J : List α, (∀ a ∈ J, a ∈ base) → P J → P (J.filter (core.contains ·))) :
    ExplainSpec P base limit r := by
  refine ⟨hr.holds.trans ⟨hmono hsub, fun h => hmono (fun a ha => ?_) (hcore base (fun _ h => h) h)⟩,
    fun J hJ => ?_, hr.distinct, fun hc J hJ => hr.complete hc J ⟨fun a ha => ?_, hJ.2⟩,
    hr.unlimited⟩
  · exact List.contains_iff_mem.mp (List.mem_filter.mp ha).2
  · have := hr.sound J hJ
    exact ⟨fun a ha => hsub a (this.1 a ha), this.2⟩
  · apply Classical.byContradiction
    intro hn
    refine hJ.2.2 a ha (hmono (fun b hb => ?_) (hcore J hJ.1 hJ.2.1))
    obtain ⟨hb, hbc⟩ := List.mem_filter.mp hb
    exact List.mem_filter.mpr ⟨hb, bne_iff_ne.mpr fun h => hn (h ▸ List.contains_iff_mem.mp hbc)⟩

end Sabrina.OWL2.Justification
