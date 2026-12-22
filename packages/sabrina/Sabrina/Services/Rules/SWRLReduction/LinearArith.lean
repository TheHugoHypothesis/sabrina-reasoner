import Sabrina.Semantics.OWL2.Syntax

/-!
# Linear constraints over rationals and integers

`refute ints cs` runs Fourier-Motzkin elimination on linear constraints over rational variables,
of which `ints` are integers. Constraints over integers only are rounded (`tighten`), so
`v < z`, `z < v + 1` is refuted for integers.

Every derived constraint follows from the given ones, so `refute_sound` needs no completeness of
the elimination: if `refute` answers `true`, no assignment satisfies the constraints. `solve` is
an untrusted search for one.
-/

namespace Sabrina.OWL2.SWRL.Linear

/-- `Σ cᵢ·xᵢ + k`. -/
structure Lin where
  coef : List (IRI × Rat)
  k : Rat
  deriving DecidableEq, Repr, Inhabited

def evalCoef (val : IRI → Rat) : List (IRI × Rat) → Rat
  | [] => 0
  | (x, c) :: cs => c * val x + evalCoef val cs

def Lin.eval (val : IRI → Rat) (l : Lin) : Rat := evalCoef val l.coef + l.k

/-- Add `c·x`, merging with a term for `x` and dropping a zero. -/
def addTerm (x : IRI) (c : Rat) : List (IRI × Rat) → List (IRI × Rat)
  | [] => if c = 0 then [] else [(x, c)]
  | (y, d) :: cs =>
    if x = y then (if c + d = 0 then cs else (y, c + d) :: cs) else (y, d) :: addTerm x c cs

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

def Lin.scale (a : Rat) (l : Lin) : Lin :=
  ⟨if a = 0 then [] else l.coef.map fun p => (p.1, a * p.2), a * l.k⟩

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

def Lin.add (a b : Lin) : Lin :=
  ⟨a.coef.foldr (fun p acc => addTerm p.1 p.2 acc) b.coef, a.k + b.k⟩

theorem evalCoef_merge (val : IRI → Rat) (b : List (IRI × Rat)) :
    ∀ a, evalCoef val (a.foldr (fun p acc => addTerm p.1 p.2 acc) b) =
      evalCoef val a + evalCoef val b
  | [] => by simp [evalCoef, Rat.zero_add]
  | (x, c) :: cs => by
    simp only [List.foldr_cons, evalCoef_addTerm, evalCoef, evalCoef_merge val b cs]; grind

theorem Lin.eval_add (val : IRI → Rat) (a b : Lin) :
    (a.add b).eval val = a.eval val + b.eval val := by
  simp only [add, eval, evalCoef_merge]; grind

def Lin.const (q : Rat) : Lin := ⟨[], q⟩
def Lin.var (x : IRI) : Lin := ⟨[(x, 1)], 0⟩
def Lin.sub (a b : Lin) : Lin := a.add (b.scale (-1))

@[simp] theorem Lin.eval_const (val : IRI → Rat) (q : Rat) : (const q).eval val = q := by
  simp [const, eval, evalCoef, Rat.zero_add]

@[simp] theorem Lin.eval_var (val : IRI → Rat) (x : IRI) : (var x).eval val = val x := by
  simp [var, eval, evalCoef, Rat.add_zero]

theorem Lin.eval_sub (val : IRI → Rat) (a b : Lin) :
    (a.sub b).eval val = a.eval val - b.eval val := by
  simp only [sub, eval_add, eval_scale]; grind

/-- `lin ≤ 0`, or `lin < 0` when `strict`. -/
structure Con where
  lin : Lin
  strict : Bool
  deriving DecidableEq, Repr, Inhabited

def Con.Holds (val : IRI → Rat) (c : Con) : Prop :=
  if c.strict then c.lin.eval val < 0 else c.lin.eval val ≤ 0

theorem Con.Holds.le {val : IRI → Rat} {c : Con} (h : c.Holds val) : c.lin.eval val ≤ 0 := by
  unfold Holds at h; split at h
  · exact Rat.le_of_lt h
  · exact h

/-! ## Rounding -/

/-- The least common multiple of the denominators. -/
def denLcm (cs : List (IRI × Rat)) : Nat := cs.foldr (fun p n => Nat.lcm p.2.den n) 1

def numGcd (cs : List (IRI × Rat)) : Nat := cs.foldr (fun p n => Nat.gcd p.2.num.natAbs n) 0

/-- A constraint over integers with integer coefficients is one on an integer sum. -/
def tighten (ints : List IRI) (c : Con) : Con :=
  let l1 := c.lin.scale (denLcm c.lin.coef)
  let g := numGcd l1.coef
  let l2 := l1.scale (1 / (g : Rat))
  if 0 < denLcm c.lin.coef ∧ 0 < g ∧ l2.coef.all (fun p => p.2.den == 1 && ints.contains p.1) then
    let bound : Int := if c.strict then (-l2.k).ceil - 1 else (-l2.k).floor
    ⟨⟨l2.coef, -(bound : Rat)⟩, false⟩
  else c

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

/-! ## Elimination -/

def coefOf (x : IRI) (c : Con) : Rat := (c.lin.coef.lookup x).getD 0

/-- `a` and `b` scaled by positive factors and added. -/
def combine (α β : Rat) (a b : Con) : Con :=
  ⟨(a.lin.scale α).add (b.lin.scale β), a.strict || b.strict⟩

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

/-- The constraints without `x`: those that do not mention it and all resolvents. -/
def eliminate (ints : List IRI) (x : IRI) (cs : List Con) : List Con :=
  let ups := cs.filter fun c => decide (0 < coefOf x c)
  let lows := cs.filter fun c => decide (coefOf x c < 0)
  let rest := cs.filter fun c => decide (coefOf x c = 0)
  (rest ++ ups.flatMap fun a => lows.map fun b =>
    tighten ints (combine (-coefOf x b) (coefOf x a) a b)).eraseDups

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

/-- A constraint without variables that is false. -/
def Con.absurd (c : Con) : Bool :=
  c.lin.coef.isEmpty && (if c.strict then decide (0 ≤ c.lin.k) else decide (0 < c.lin.k))

theorem Con.not_absurd {val : IRI → Rat} {c : Con} (h : c.Holds val) : c.absurd = false := by
  cases ha : c.absurd
  · rfl
  simp only [absurd, Bool.and_eq_true, List.isEmpty_iff] at ha
  obtain ⟨h0, h1⟩ := ha
  unfold Holds Lin.eval at h
  rw [h0] at h
  simp only [evalCoef] at h
  split at h <;> simp_all <;> grind

def conVars (cs : List Con) : List IRI := (cs.flatMap fun c => c.lin.coef.map Prod.fst).eraseDups

/-- The variable with the fewest resolvents. -/
def cheapest (cs : List Con) (xs : List IRI) : Option IRI :=
  (xs.map fun x => (x, cs.countP (fun c => decide (0 < coefOf x c)) *
    cs.countP fun c => decide (coefOf x c < 0))).foldl
      (fun best p => match best with
        | none => some p
        | some b => if p.2 < b.2 then some p else some b) none |>.map Prod.fst

/-- Eliminate at most `n` variables; `true` when a false constraint turns up. The constraints
    before each step are kept for `solve`. -/
def run (ints : List IRI) : Nat → List Con → List (IRI × List Con) → Bool × List (IRI × List Con)
  | 0, cs, tr => (cs.any Con.absurd, tr)
  | n + 1, cs, tr =>
    if cs.any Con.absurd then (true, tr) else
    match cheapest cs (conVars cs) with
    | none => (false, tr)
    | some x => run ints n (eliminate ints x cs) ((x, cs) :: tr)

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

def refute (ints : List IRI) (cs : List Con) : Bool :=
  (run ints (conVars cs).length (cs.map (tighten ints)) []).1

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

/-! ## Solutions -/

/-- A value between the bounds the constraints leave for a variable: the hint if it fits, a value
    `good` accepts if one turns up. A bound `(a, b, strict)` says `a·x + b ≤ 0`. Untrusted. -/
def pick (isInt : Bool) (hint : Option Rat) (good : Rat → Bool) (bounds : List (Rat × Rat × Bool)) :
    Option Rat :=
  let ok := fun (q : Rat) => (!isInt || q.den == 1) && bounds.all fun (a, b, s) =>
    if s then decide (a * q + b < 0) else decide (a * q + b ≤ 0)
  let ends := bounds.filterMap fun (a, b, _) => if a = 0 then none else some (-b / a)
  let near := fun (q : Rat) =>
    let f : Rat := q.floor
    [q, f, f + 1, f - 1, f + 2, f - 2, f + 3, f - 3]
  let sorted := (ends.mergeSort fun a b => decide (a ≤ b)).eraseDups
  let mids := (sorted.zip sorted.tail).flatMap fun (a, b) =>
    [a + (b - a) / 2, a + (b - a) / 4, a + (b - a) * 3 / 4, a + (b - a) / 8]
  let cands := (hint.toList ++ (ends ++ [0]).flatMap near ++ mids).filter ok
  (cands.find? good).orElse fun _ => cands.head?

/-- A solution found by going back through the elimination. Untrusted. -/
def solve (hint : IRI → Option Rat) (good : IRI → Rat → Bool) (ints : List IRI) (cs : List Con) :
    Option (List (IRI × Rat)) :=
  let tr := (run ints (conVars cs).length (cs.map (tighten ints)) []).2
  tr.foldlM (fun asg (x, cs) =>
    -- variables that went away together with `x` are free: they take their hints
    let free := (conVars cs).filter fun y => y != x && (asg.lookup y).isNone
    let asg := free.foldl (fun asg y =>
      (y, (pick (ints.contains y) (hint y) (good y) []).getD 0) :: asg) asg
    let val := fun y => (asg.lookup y).getD 0
    let bounds := cs.filterMap fun c =>
      let a := coefOf x c
      if a = 0 then none
      else some (a, evalCoef val (c.lin.coef.filter fun p => p.1 != x) + c.lin.k, c.strict)
    (pick (ints.contains x) (hint x) (good x) bounds).map fun q => (x, q) :: asg) []

end Sabrina.OWL2.SWRL.Linear
