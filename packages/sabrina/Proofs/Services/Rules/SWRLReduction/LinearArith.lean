import Sabrina.Services.Rules.SWRLReduction.LinearArith

/-! Proofs about `Sabrina.Services.Rules.SWRLReduction.LinearArith`. -/

namespace Sabrina.OWL2.SWRL.Linear

theorem evalCoef_addTerm (val : IRI → Rat) (x : IRI) (c : Rat) :
    ∀ cs, evalCoef val (addTerm x c cs) = c * val x + evalCoef val cs
  | [] => by
    unfold addTerm; split
    · rename_i h; subst h; simp [evalCoef, Rat.add_zero]
    · rfl
  | (y, d) :: cs => by
    unfold addTerm; split
    · rename_i h; subst h
      split
      · rename_i h0
        simp only [evalCoef]
        have : c * val x + d * val x = 0 := by rw [← Rat.add_mul, h0, Rat.zero_mul]
        grind
      · simp only [evalCoef]; grind
    · simp only [evalCoef, evalCoef_addTerm val x c cs]; grind

theorem evalCoef_scale (val : IRI → Rat) (a : Rat) :
    ∀ cs, evalCoef val (cs.map fun p => (p.1, a * p.2)) = a * evalCoef val cs
  | [] => by simp [evalCoef]
  | (x, c) :: cs => by simp only [List.map_cons, evalCoef, evalCoef_scale val a cs]; grind

theorem Lin.eval_scale (val : IRI → Rat) (a : Rat) (l : Lin) :
    (l.scale a).eval val = a * l.eval val := by
  unfold scale eval
  split
  · rename_i h; subst h; simp [evalCoef, Rat.add_zero]
  · simp only [evalCoef_scale]; grind

theorem evalCoef_merge (val : IRI → Rat) (b : List (IRI × Rat)) :
    ∀ a, evalCoef val (a.foldr (fun p acc => addTerm p.1 p.2 acc) b) =
      evalCoef val a + evalCoef val b
  | [] => by simp [evalCoef, Rat.zero_add]
  | (x, c) :: cs => by
    simp only [List.foldr_cons, evalCoef_addTerm, evalCoef, evalCoef_merge val b cs]; grind

theorem Lin.eval_add (val : IRI → Rat) (a b : Lin) :
    (a.add b).eval val = a.eval val + b.eval val := by
  simp only [add, eval, evalCoef_merge]; grind

theorem Lin.eval_sub (val : IRI → Rat) (a b : Lin) :
    (a.sub b).eval val = a.eval val - b.eval val := by
  simp only [sub, eval_add, eval_scale]; grind

theorem Con.Holds.le {val : IRI → Rat} {c : Con} (h : c.Holds val) : c.lin.eval val ≤ 0 := by
  unfold Holds at h; split at h
  · exact Rat.le_of_lt h
  · exact h

theorem evalCoef_int {val : IRI → Rat} : ∀ {cs : List (IRI × Rat)},
    (∀ p ∈ cs, p.2.den = 1 ∧ (val p.1).den = 1) → ∃ n : Int, evalCoef val cs = n
  | [], _ => ⟨0, rfl⟩
  | (x, c) :: cs, h => by
    obtain ⟨n, hn⟩ := evalCoef_int fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨h1, h2⟩ := h _ (List.mem_cons_self ..)
    have e1 : c = (c.num : Rat) := Rat.ext rfl (by simpa using h1)
    have e2 : val x = ((val x).num : Rat) := Rat.ext rfl (by simpa using h2)
    refine ⟨c.num * (val x).num + n, ?_⟩
    simp only [evalCoef, hn]
    rw [Rat.intCast_add, Rat.intCast_mul, ← e1, ← e2]

theorem tighten_holds {val : IRI → Rat} {ints : List IRI} (hi : ∀ x ∈ ints, (val x).den = 1)
    {c : Con} (h : c.Holds val) : (tighten ints c).Holds val := by
  unfold tighten
  dsimp only
  split
  case isFalse => exact h
  rename_i hc
  obtain ⟨hd, hg, hall⟩ := hc
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hall
  obtain ⟨n, hn⟩ := evalCoef_int (val := val) fun p hp => ⟨(hall p hp).1, hi _ (hall p hp).2⟩
  generalize hl2 : (c.lin.scale (denLcm c.lin.coef : Rat)).scale
    (1 / (numGcd (c.lin.scale (denLcm c.lin.coef : Rat)).coef : Rat)) = l2 at hn ⊢
  have hd' : (0 : Rat) < (denLcm c.lin.coef : Rat) := by exact_mod_cast hd
  have hg' : (0 : Rat) < (numGcd (c.lin.scale (denLcm c.lin.coef : Rat)).coef : Rat) := by
    exact_mod_cast hg
  have hpos : (0 : Rat) < 1 / (numGcd (c.lin.scale (denLcm c.lin.coef : Rat)).coef : Rat) *
      (denLcm c.lin.coef : Rat) := Rat.mul_pos (by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr hg') hd'
  have he : l2.eval val = 1 / (numGcd (c.lin.scale (denLcm c.lin.coef : Rat)).coef : Rat) *
      (denLcm c.lin.coef : Rat) * c.lin.eval val := by
    rw [← hl2, Lin.eval_scale, Lin.eval_scale, Rat.mul_assoc]
  generalize 1 / (numGcd (c.lin.scale (denLcm c.lin.coef : Rat)).coef : Rat) *
      (denLcm c.lin.coef : Rat) = a at hpos he
  unfold Lin.eval at he
  rw [hn] at he
  show evalCoef val l2.coef + -_ ≤ 0
  rw [hn]
  unfold Con.Holds Lin.eval at h
  split
  · rename_i hs
    simp only [hs, ↓reduceIte] at h
    have h1 : (n : Rat) < -l2.k := by
      have := Rat.mul_lt_mul_of_pos_left h hpos
      grind
    have h2 : n < (-l2.k).ceil := Rat.lt_ceil_iff.mpr h1
    have h3 : (n : Rat) ≤ (((-l2.k).ceil - 1 : Int) : Rat) := Rat.intCast_le_intCast.mpr (by omega)
    grind
  · rename_i hs
    simp only [hs] at h
    have h1 : (n : Rat) ≤ -l2.k := by
      have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hpos)
      grind
    have h2 : n ≤ (-l2.k).floor := Rat.le_floor_iff.mpr h1
    have h3 : (n : Rat) ≤ (((-l2.k).floor : Int) : Rat) := Rat.intCast_le_intCast.mpr h2
    grind

theorem combine_holds {val : IRI → Rat} {α β : Rat} (hα : 0 < α) (hβ : 0 < β) {a b : Con}
    (ha : a.Holds val) (hb : b.Holds val) : (combine α β a b).Holds val := by
  have ha' := ha.le
  have hb' := hb.le
  unfold Con.Holds combine at *
  simp only [Lin.eval_add, Lin.eval_scale]
  have h1 := Rat.mul_le_mul_of_nonneg_left ha' (Rat.le_of_lt hα)
  have h2 := Rat.mul_le_mul_of_nonneg_left hb' (Rat.le_of_lt hβ)
  rw [Rat.mul_zero] at h1 h2
  split
  · rename_i hs
    rcases Bool.or_eq_true_iff.mp hs with hs | hs
    · simp only [hs, ↓reduceIte] at ha
      have h3 := Rat.mul_lt_mul_of_pos_left ha hα
      rw [Rat.mul_zero] at h3
      grind
    · simp only [hs, ↓reduceIte] at hb
      have h3 := Rat.mul_lt_mul_of_pos_left hb hβ
      rw [Rat.mul_zero] at h3
      grind
  · grind

theorem eliminate_holds {val : IRI → Rat} {ints : List IRI} (hi : ∀ x ∈ ints, (val x).den = 1)
    {x : IRI} {cs : List Con} (h : ∀ c ∈ cs, c.Holds val) :
    ∀ c ∈ eliminate ints x cs, c.Holds val := by
  intro c hc
  unfold eliminate at hc
  rw [List.mem_eraseDups] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h c (List.mem_filter.mp hc).1
  · obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    obtain ⟨ha, hap⟩ := List.mem_filter.mp ha
    obtain ⟨hb, hbp⟩ := List.mem_filter.mp hb
    have hap := of_decide_eq_true hap
    have hbp := of_decide_eq_true hbp
    exact tighten_holds hi (combine_holds (by grind) hap (h a ha) (h b hb))

theorem Con.not_absurd {val : IRI → Rat} {c : Con} (h : c.Holds val) : c.absurd = false := by
  cases ha : c.absurd
  · rfl
  simp only [absurd, Bool.and_eq_true, List.isEmpty_iff] at ha
  obtain ⟨h0, h1⟩ := ha
  unfold Holds Lin.eval at h
  rw [h0] at h
  simp only [evalCoef] at h
  split at h <;> simp_all <;> grind

theorem run_sound {val : IRI → Rat} {ints : List IRI} (hi : ∀ x ∈ ints, (val x).den = 1) :
    ∀ (n : Nat) (cs : List Con) (tr), (∀ c ∈ cs, c.Holds val) → (run ints n cs tr).1 = false
  | 0, cs, tr, h => by
    simp only [run, List.any_eq_false]
    exact fun c hc => by simp [Con.not_absurd (h c hc)]
  | n + 1, cs, tr, h => by
    have ha : cs.any Con.absurd = false :=
      List.any_eq_false.mpr fun c hc => by simp [Con.not_absurd (h c hc)]
    unfold run
    simp only [ha, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · exact run_sound hi n _ _ (eliminate_holds hi h)

/-- **A refuted system has no solution.** -/
theorem refute_sound {val : IRI → Rat} {ints : List IRI} {cs : List Con}
    (h : refute ints cs = true) (hi : ∀ x ∈ ints, (val x).den = 1) : ¬ ∀ c ∈ cs, c.Holds val := by
  intro hc
  have := run_sound hi (conVars cs).length (cs.map (tighten ints)) [] fun c hm => by
    obtain ⟨c0, h0, rfl⟩ := List.mem_map.mp hm
    exact tighten_holds hi (hc c0 h0)
  unfold refute at h
  rw [this] at h
  cases h

end Sabrina.OWL2.SWRL.Linear
