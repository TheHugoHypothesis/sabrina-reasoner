/-! Counting lemmas and the lexicographic order on vectors behind the termination measures of the
    `SRIQ` and `SROIQ(D)` searches. -/

namespace Sabrina.OWL2.SROIQD.Termination.LexMeasure

noncomputable def missingCount {α : Type} (U : List α) (P : α → Prop) : Nat :=
  letI := Classical.propDecidable
  (U.filter (fun a => !decide (P a))).length

theorem missingCount_le {α : Type} (U : List α) {P Q : α → Prop}
    (h : ∀ a ∈ U, P a → Q a) :
    missingCount U Q ≤ missingCount U P := by
  induction U with
  | nil => simp [missingCount]
  | cons a rest ih =>
    have hrest : missingCount rest Q ≤ missingCount rest P :=
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold missingCount at hrest ⊢
    letI := Classical.propDecidable
    simp only [List.filter_cons]
    by_cases hp : P a
    · have hq : Q a := h a (List.mem_cons_self ..) hp
      simp [hp, hq, hrest]
    · by_cases hq : Q a
      · simp only [hp, hq, decide_false, decide_true, Bool.not_false, Bool.not_true,
          ↓reduceIte, Bool.false_eq_true, List.length_cons]
        exact Nat.le_succ_of_le hrest
      · simp only [hp, hq, decide_false, Bool.not_false, ↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ hrest

theorem missingCount_lt {α : Type} (U : List α) {P Q : α → Prop}
    (h : ∀ a ∈ U, P a → Q a)
    {a₀ : α} (ha : a₀ ∈ U) (hp : ¬ P a₀) (hq : Q a₀) :
    missingCount U Q < missingCount U P := by
  induction U with
  | nil => cases ha
  | cons a rest ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hrest : missingCount rest Q ≤ missingCount rest P :=
        missingCount_le rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
      unfold missingCount at hrest ⊢
      letI := Classical.propDecidable
      simp only [List.filter_cons, hp, hq, decide_false, decide_true, Bool.not_false, Bool.not_true,
        ↓reduceIte, Bool.false_eq_true, List.length_cons]
      exact Nat.lt_succ_of_le hrest
    · have hrest : missingCount rest Q < missingCount rest P :=
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hmem
      unfold missingCount at hrest ⊢
      letI := Classical.propDecidable
      simp only [List.filter_cons]
      by_cases hpa : P a
      · have hqa : Q a := h a (List.mem_cons_self ..) hpa
        simp [hpa, hqa, hrest]
      · by_cases hqa : Q a
        · simp only [hpa, hqa, decide_false, decide_true, Bool.not_false, Bool.not_true,
            ↓reduceIte, Bool.false_eq_true, List.length_cons]
          exact Nat.lt_succ_of_lt hrest
        · simp only [hpa, hqa, decide_false, Bool.not_false, ↓reduceIte, List.length_cons]
          exact Nat.succ_lt_succ hrest

theorem missingCount_sub {α : Type} (U : List α) {l₁ l₂ : List α} (h : l₁ ⊆ l₂) :
    missingCount U (fun a => a ∈ l₂) ≤ missingCount U (fun a => a ∈ l₁) :=
  missingCount_le U (P := (· ∈ l₁)) (Q := (· ∈ l₂)) (fun _ _ ha => h ha)

theorem missingCount_sub_lt {α : Type} (U : List α) {l₁ l₂ : List α} (h : l₁ ⊆ l₂)
    {a₀ : α} (ha : a₀ ∈ U) (hnot : a₀ ∉ l₁) (hhas : a₀ ∈ l₂) :
    missingCount U (fun a => a ∈ l₂) < missingCount U (fun a => a ∈ l₁) :=
  missingCount_lt U (P := (· ∈ l₁)) (Q := (· ∈ l₂)) (fun _ _ hx => h hx) ha hnot hhas

theorem sum_map_le_of_inj {α β : Type} (l₁ : List α) (l₂ : List β)
    (hnd : l₁.Nodup) (f : α → β) (g₁ : α → Nat) (g₂ : β → Nat)
    (hinj : ∀ a ∈ l₁, ∀ a' ∈ l₁, f a = f a' → a = a')
    (hmem : ∀ a ∈ l₁, f a ∈ l₂)
    (hle : ∀ a ∈ l₁, g₁ a ≤ g₂ (f a)) :
    (l₁.map g₁).sum ≤ (l₂.map g₂).sum := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a rest ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (hmem a (List.mem_cons_self ..))
    have hrestMem : ∀ x ∈ rest, f x ∈ pre ++ post := by
      intro x hx
      have hfx : f x ∈ pre ++ f a :: post := hmem x (List.mem_cons_of_mem _ hx)
      rcases List.mem_append.mp hfx with hp | hp
      · exact List.mem_append_left _ hp
      · rcases List.mem_cons.mp hp with heq | hpost
        · exfalso
          exact hna (hinj x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) heq ▸ hx)
        · exact List.mem_append_right _ hpost
    have hrestSum := ih (pre ++ post) hnd'
      (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)
      hrestMem (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    have hhead : g₁ a ≤ g₂ (f a) := hle a (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hrestSum ⊢
    omega

theorem sum_map_lt_of_inj {α β : Type} (l₁ : List α) (l₂ : List β)
    (hnd : l₁.Nodup) (f : α → β) (g₁ : α → Nat) (g₂ : β → Nat)
    (hinj : ∀ a ∈ l₁, ∀ a' ∈ l₁, f a = f a' → a = a')
    (hmem : ∀ a ∈ l₁, f a ∈ l₂)
    (hle : ∀ a ∈ l₁, g₁ a ≤ g₂ (f a))
    {a₀ : α} (ha₀ : a₀ ∈ l₁) (hlt : g₁ a₀ < g₂ (f a₀)) :
    (l₁.map g₁).sum < (l₂.map g₂).sum := by
  induction l₁ generalizing l₂ with
  | nil => cases ha₀
  | cons a rest ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (hmem a (List.mem_cons_self ..))
    have hrestMem : ∀ x ∈ rest, f x ∈ pre ++ post := by
      intro x hx
      have hfx : f x ∈ pre ++ f a :: post := hmem x (List.mem_cons_of_mem _ hx)
      rcases List.mem_append.mp hfx with hp | hp
      · exact List.mem_append_left _ hp
      · rcases List.mem_cons.mp hp with heq | hpost
        · exfalso
          exact hna (hinj x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) heq ▸ hx)
        · exact List.mem_append_right _ hpost
    rcases List.mem_cons.mp ha₀ with rfl | hmem₀
    · have hrestSum := sum_map_le_of_inj rest (pre ++ post) hnd' f g₁ g₂
        (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)
        hrestMem (fun x hx => hle x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hrestSum ⊢
      omega
    · have hrestSum := ih (pre ++ post) hnd'
        (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)
        hrestMem (fun x hx => hle x (List.mem_cons_of_mem _ hx)) hmem₀
      have hhead : g₁ a ≤ g₂ (f a) := hle a (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hrestSum ⊢
      omega

theorem length_le_of_inj {α β : Type} (l₁ : List α) (l₂ : List β)
    (hnd : l₁.Nodup) (f : α → β)
    (hinj : ∀ a ∈ l₁, ∀ a' ∈ l₁, f a = f a' → a = a')
    (hmem : ∀ a ∈ l₁, f a ∈ l₂) :
    l₁.length ≤ l₂.length := by
  have hm : (l₁.map f).Nodup :=
    List.pairwise_map.mpr (hnd.imp_of_mem fun ha ha' hne heq => hne (hinj _ ha _ ha' heq))
  have hle := hm.length_le_of_subset fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact hmem a ha
  simpa only [List.length_map] using hle

theorem length_eq_of_bij {α β : Type} (l₁ : List α) (l₂ : List β)
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (f : α → β)
    (hinj : ∀ a ∈ l₁, ∀ a' ∈ l₁, f a = f a' → a = a')
    (hmem : ∀ a ∈ l₁, f a ∈ l₂)
    (hsurj : ∀ b ∈ l₂, ∃ a ∈ l₁, f a = b) :
    l₁.length = l₂.length := by
  have hle₁ : l₁.length ≤ l₂.length := length_le_of_inj l₁ l₂ hnd₁ f hinj hmem
  have hle₂ : l₂.length ≤ l₁.length := by
    have hsub : l₂ ⊆ l₁.map f := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := hsurj b hb
      exact List.mem_map_of_mem ha
    have h := hnd₂.length_le_of_subset hsub
    simpa only [List.length_map] using h
  omega

theorem length_lt_of_inj_missing {α β : Type} (l₁ : List α) (l₂ : List β)
    (hnd : l₁.Nodup) (f : α → β)
    (hinj : ∀ a ∈ l₁, ∀ a' ∈ l₁, f a = f a' → a = a')
    (hmem : ∀ a ∈ l₁, f a ∈ l₂)
    {b₀ : β} (hb₀ : b₀ ∈ l₂) (hmiss : ∀ a ∈ l₁, f a ≠ b₀) :
    l₁.length < l₂.length := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hb₀
  have hmem' : ∀ a ∈ l₁, f a ∈ pre ++ post := by
    intro a ha
    rcases List.mem_append.mp (hmem a ha) with hp | hp
    · exact List.mem_append_left _ hp
    · rcases List.mem_cons.mp hp with heq | hpost
      · exact (hmiss a ha heq).elim
      · exact List.mem_append_right _ hpost
  have hle := length_le_of_inj l₁ (pre ++ post) hnd f hinj hmem'
  simp only [List.length_append, List.length_cons] at hle ⊢
  omega

def PairLex (a b : Nat × Nat) : Prop :=
  Prod.Lex (· < ·) (· < ·) a b

theorem wellFounded_pairLex : WellFounded PairLex :=
  (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

def VecLex {N : Nat} {α : Type} (R : α → α → Prop) (v w : Fin N → α) : Prop :=
  ∃ k : Fin N, (∀ j : Fin N, j.val < k.val → v j = w j) ∧ R (v k) (w k)

theorem wellFounded_vecLex {N : Nat} {α : Type} {R : α → α → Prop}
    (hR : WellFounded R) : WellFounded (VecLex (N := N) R) := by
  induction N with
  | zero =>
    refine ⟨fun v => ⟨v, fun w h => ?_⟩⟩
    obtain ⟨k, _, _⟩ := h
    exact Fin.elim0 k
  | succ m ih =>
    let split : (Fin (m + 1) → α) → α × (Fin m → α) := fun v => (v 0, fun i => v i.succ)
    have hprodWf : WellFounded (Prod.Lex R (VecLex (N := m) R)) :=
      (Prod.lex ⟨R, hR⟩ ⟨VecLex R, ih⟩).wf
    have himgWf : WellFounded (InvImage (Prod.Lex R (VecLex (N := m) R)) split) :=
      InvImage.wf split hprodWf
    refine Subrelation.wf (r := InvImage (Prod.Lex R (VecLex (N := m) R)) split) ?_ himgWf
    intro v w h
    obtain ⟨k, heq, hlt⟩ := h
    cases k using Fin.cases with
    | zero =>
      exact Prod.Lex.left _ _ hlt
    | succ i =>
      have h0 : v 0 = w 0 := heq 0 (Nat.zero_lt_succ i.val)
      have htail : VecLex R (fun j : Fin m => v j.succ) (fun j : Fin m => w j.succ) :=
        ⟨i, fun j hj => heq j.succ (Nat.succ_lt_succ hj), hlt⟩
      change Prod.Lex R (VecLex R) (v 0, fun j => v j.succ) (w 0, fun j => w j.succ)
      rw [h0]
      exact Prod.Lex.right _ htail

theorem vecLex_of_prefix_le_lt {N : Nat} {α : Type} {R : α → α → Prop}
    {v w : Fin N → α} (k : Fin N)
    (hle : ∀ j : Fin N, j.val < k.val → v j = w j ∨ R (v j) (w j))
    (hlt : R (v k) (w k)) :
    VecLex R v w := by
  have aux : ∀ (m : Nat) (hm : m < N),
      (∀ j : Fin N, j.val < m → v j = w j ∨ R (v j) (w j)) →
      R (v ⟨m, hm⟩) (w ⟨m, hm⟩) →
      VecLex R v w := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm hpre hnow
      by_cases hex : ∃ j : Fin N, j.val < m ∧ R (v j) (w j)
      · obtain ⟨j, hjlt, hRj⟩ := hex
        exact ih j.val hjlt j.isLt (fun i hi => hpre i (Nat.lt_trans hi hjlt)) hRj
      · refine ⟨⟨m, hm⟩, fun j hj => ?_, hnow⟩
        rcases hpre j hj with heq | hlt'
        · exact heq
        · exact (hex ⟨j, hj, hlt'⟩).elim
  exact aux k.val k.isLt hle hlt

theorem pairLex_or_eq_of_eq_le {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ ≤ b₂) :
    (a₁, b₁) = (a₂, b₂) ∨ PairLex (a₁, b₁) (a₂, b₂) := by
  rcases Nat.lt_or_eq_of_le hb with hlt | heq
  · exact .inr (ha ▸ Prod.Lex.right a₁ hlt)
  · exact .inl (Prod.ext ha heq)

end Sabrina.OWL2.SROIQD.Termination.LexMeasure
