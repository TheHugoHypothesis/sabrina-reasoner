import Sabrina.Services.Rules.SWRLReduction.DataTheory
import Proofs.Services.Rules.SWRLReduction.LinearArith
import Proofs.Services.Rules.SWRLReduction.OpenSearch

/-! Proofs about `Sabrina.Services.Rules.SWRLReduction.DataTheory`. -/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Linear

variable (i : Interpretation datatypeMap) (θ : IRI → i.Data)

theorem numOf_number (q : Rat) : numOf i (i.embedValue (.number q)) = q := by
  have h : IsNum i (i.embedValue (.number q)) := ⟨q, rfl⟩
  unfold numOf
  rw [dite_eq_left h]
  have := i.embedValue_injective h.choose_spec
  injection this with this
  exact this.symm

theorem eq_numOf {y : i.Data} (h : IsNum i y) : y = i.embedValue (.number (numOf i y)) := by
  obtain ⟨q, rfl⟩ := h
  rw [numOf_number]

variable {i θ}

theorem linOf_spec {nums : List IRI} (hn : NumsOk i θ nums) {t : DArg} {L : Lin}
    (h : linOf nums t = some L) : evalDArg i θ t = i.embedValue (.number (L.eval (valOf i θ))) := by
  cases t with
  | var v =>
    simp only [linOf, Option.ite_none_right_eq_some, List.contains_iff_mem, Option.some.injEq] at h
    obtain ⟨hv, rfl⟩ := h
    rw [Lin.eval_var]
    exact eq_numOf i (hn v hv)
  | lit l =>
    simp only [linOf] at h
    split at h
    · rename_i q hq
      cases h
      rw [Lin.eval_const]
      exact i.lexicalAgreement l _ hq
    · cases h

theorem linsOf_spec {nums : List IRI} (hn : NumsOk i θ nums) :
    ∀ {ts : List DArg} {Ls : List Lin}, ts.mapM (linOf nums) = some Ls →
      ts.map (evalDArg i θ) =
        ((Ls.map fun L => L.eval (valOf i θ)).map Value.number).map i.embedValue
  | [], Ls, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | t :: ts, Ls, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨L, hL, Ls', hLs, rfl⟩ := h
    rw [List.map_cons, linOf_spec hn hL, linsOf_spec hn hLs]
    rfl

theorem ltF_iff {val : IRI → Rat} {a b : Lin} : (ltF a b).Holds val ↔ a.eval val < b.eval val := by
  simp only [ltF, Fm.Holds, Con.Holds, ↓reduceIte, Lin.eval_sub]
  constructor <;> intro h <;> grind

theorem leF_iff {val : IRI → Rat} {a b : Lin} : (leF a b).Holds val ↔ a.eval val ≤ b.eval val := by
  simp only [leF, Fm.Holds, Con.Holds, Bool.false_eq_true, ↓reduceIte, Lin.eval_sub]
  constructor <;> intro h <;> grind

theorem eqF_iff {val : IRI → Rat} {a b : Lin} : (eqF a b).Holds val ↔ a.eval val = b.eval val := by
  show (leF a b).Holds val ∧ (leF b a).Holds val ↔ _
  rw [leF_iff, leF_iff]
  constructor <;> intro h <;> grind

theorem neF_iff {val : IRI → Rat} {a b : Lin} : (neF a b).Holds val ↔ a.eval val ≠ b.eval val := by
  show (ltF a b).Holds val ∨ (ltF b a).Holds val ↔ _
  rw [ltF_iff, ltF_iff]
  constructor <;> intro h <;> grind

theorem orAll_of_mem {val : IRI → Rat} {f : Fm} (h : f.Holds val) :
    ∀ {fs : List Fm}, f ∈ fs → (orAll fs).Holds val
  | [_], hm => List.mem_singleton.mp hm ▸ h
  | g :: g' :: fs, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .inl h
    · exact .inr (orAll_of_mem h hm)

theorem andAll_of {val : IRI → Rat} : ∀ {fs : List Fm}, (∀ f ∈ fs, f.Holds val) →
    (andAll fs).Holds val
  | [], _ => trivial
  | f :: _, h => ⟨h f (List.mem_cons_self ..), andAll_of fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

theorem eval_of_isEmpty {val : IRI → Rat} {L : Lin} (h : L.coef.isEmpty = true) :
    L.eval val = L.k := by
  rw [List.isEmpty_iff] at h
  simp [Lin.eval, h, evalCoef, Rat.zero_add]

theorem arithOut_spec {val : IRI → Rat} {b : IRI} {Ls : List Lin} {L : Lin}
    (h : arithOut b Ls = some L) :
    evalBuiltinOutput? b ((Ls.map fun L => L.eval val).map .number) =
      some (.number (L.eval val)) := by
  unfold arithOut at h
  split at h
  · rename_i hb; subst hb
    cases Ls with
    | nil => cases h
    | cons L0 Ls =>
      cases h
      rw [List.map_cons, evalBuiltinOutput_add]
      congr 2
      induction Ls generalizing L0 with
      | nil => rfl
      | cons M Ls ih => simp only [List.map_cons, List.foldl_cons, ← ih, Lin.eval_add]
  split at h
  · rename_i hb; subst hb
    split at h <;> cases h
    rw [Lin.eval_sub]; rfl
  split at h
  · rename_i hb; subst hb
    cases Ls with
    | nil => cases h
    | cons L0 Ls =>
      rw [List.map_cons, evalBuiltinOutput_multiply]
      congr 2
      simp only at h
      induction Ls generalizing L0 with
      | nil => cases h; rfl
      | cons M Ls ih =>
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
        obtain ⟨N, hN, h⟩ := h
        rw [List.map_cons, List.foldl_cons, ← ih _ h]
        congr 1
        split at hN
        · rename_i he
          cases hN
          rw [Lin.eval_scale, eval_of_isEmpty he]
        · split at hN
          · rename_i he
            cases hN
            rw [Lin.eval_scale, eval_of_isEmpty he, Rat.mul_comm]
          · cases hN
  split at h
  · rename_i hb; subst hb
    split at h
    · rename_i x y
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨⟨he, h0⟩, rfl⟩ := h
      have : evalBuiltinOutput? (swrlb "divide") [.number (x.eval val), .number (y.eval val)] =
          if y.eval val == 0 then none else some (.number (x.eval val / y.eval val)) := rfl
      simp only [List.map_cons, List.map_nil]
      rw [this, eval_of_isEmpty he, Lin.eval_scale]
      simp only [beq_iff_eq, h0, ↓reduceIte, Option.some.injEq, Value.number.injEq]
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
    · cases h
  split at h
  · rename_i hb; subst hb
    split at h <;> cases h
    rfl
  split at h
  · rename_i hb; subst hb
    split at h <;> cases h
    rw [Lin.eval_scale]
    have : ∀ x : Rat, -1 * x = -x := by intro x; grind
    rw [this]; rfl
  · cases h

/-! ## 5. Which variables are numbers, which integers -/

/-- The values a standard built-in reads, when it is not an equality. -/
theorem builtin_values {b : IRI} (h1 : b ≠ swrlb "equal") (h2 : b ≠ swrlb "notEqual")
    {xs : List i.Data} (h : stdBuiltinSem i b xs) :
    ∃ vs : List Value, xs = vs.map i.embedValue ∧ evalBuiltinRel b vs = true := by
  unfold stdBuiltinSem at h
  simpa [beq_false_of_ne h1, beq_false_of_ne h2] using h

theorem arith_ne {b : IRI} (hb : b ∈ arithBuiltins) :
    b ≠ swrlb "equal" ∧ b ≠ swrlb "notEqual" ∧ isPredicateBuiltin b = false := by
  simp only [arithBuiltins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- An arithmetic built-in atom relates numbers and computes its output. -/
theorem arith_holds {b : IRI} (hb : b ∈ arithBuiltins) {xs : List i.Data}
    (h : stdBuiltinSem i b xs) :
    ∃ out ins, xs = (out :: ins).map i.embedValue ∧ evalBuiltinOutput? b ins = some out ∧
      ∀ v ∈ out :: ins, ∃ q, v = .number q := by
  obtain ⟨h1, h2, h3⟩ := arith_ne hb
  obtain ⟨vs, rfl, hr⟩ := builtin_values h1 h2 h
  cases vs with
  | nil =>
    simp only [arithBuiltins, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd hr (by decide)
  | cons out ins =>
    have ho := (evalBuiltinRel_output_iff h3).mp hr
    obtain ⟨hn, hns⟩ := arithBuiltin_numbers hb ho
    exact ⟨out, ins, rfl, ho, List.forall_mem_cons.mpr ⟨hn, hns⟩⟩

theorem valueLt_number {a b : Value} (h : valueLt a b = true) :
    (∃ q, a = .number q) ↔ ∃ q, b = .number q := by
  cases a <;> cases b <;> simp_all [valueLt]

theorem valueLe_number {a b : Value} (h : valueLe a b = true) :
    (∃ q, a = .number q) ↔ ∃ q, b = .number q := by
  cases a <;> cases b <;> simp_all [valueLe]

theorem order_holds {b : IRI} (hb : b ∈ orderBuiltins) {x y : i.Data}
    (h : stdBuiltinSem i b [x, y]) : IsNum i x ↔ IsNum i y := by
  have h12 : b ≠ swrlb "equal" ∧ b ≠ swrlb "notEqual" := by
    simp only [orderBuiltins, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨vs, hxs, hr⟩ := builtin_values h12.1 h12.2 h
  obtain ⟨vx, vs, rfl⟩ : ∃ v vs', vs = v :: vs' := by cases vs with
    | nil => cases hxs
    | cons v vs => exact ⟨v, vs, rfl⟩
  obtain ⟨vy, vs, rfl⟩ : ∃ v vs', vs = v :: vs' := by cases vs with
    | nil => cases hxs
    | cons v vs => exact ⟨v, vs, rfl⟩
  cases vs with
  | cons _ _ => cases hxs
  | nil =>
  injection hxs with hx hxs
  injection hxs with hy _
  subst hx hy
  have hv : (∃ q, vx = Value.number q) ↔ ∃ q, vy = Value.number q := by
    simp only [orderBuiltins, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact valueLt_number hr
    · exact valueLe_number hr
    · exact (valueLt_number (a := vy) (b := vx) hr).symm
    · exact (valueLe_number (a := vy) (b := vx) hr).symm
  have he : ∀ v : Value, IsNum i (i.embedValue v) ↔ ∃ q, v = .number q := fun v =>
    ⟨fun ⟨q, hq⟩ => ⟨q, i.embedValue_injective hq⟩, fun ⟨q, hq⟩ => ⟨q, by rw [hq]⟩⟩
  exact (he vx).trans (hv.trans (he vy).symm)

theorem isNum_of_linOf {nums : List IRI} (hn : NumsOk i θ nums) {t : DArg}
    (h : (linOf nums t).isSome = true) : IsNum i (evalDArg i θ t) := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp h
  exact ⟨_, linOf_spec hn hL⟩

theorem numStep_ok {nums : List IRI} (hn : NumsOk i θ nums) {f : Fact} (hf : f.Holds i θ) :
    NumsOk i θ (numStep nums f) := by
  intro v hv
  unfold numStep at hv
  split at hv
  · rw [List.mem_singleton.mp hv]
    exact hf.mpr rfl
  · split at hv
    · rename_i h
      rw [List.mem_singleton.mp hv]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨z, -, hz⟩ := (extractIntAtomBounds_iff hb i _).mp hf
      exact ⟨_, hz.symm⟩
    · cases hv
  · split at hv
    · rename_i b args hb
      obtain ⟨out, ins, he, -, hnum⟩ := arith_holds (List.contains_iff_mem.mp hb) hf
      obtain ⟨a, ha, hva⟩ := List.mem_flatMap.mp hv
      cases a with
      | lit _ => cases hva
      | var w =>
        rw [List.mem_singleton.mp hva]
        have : θ w ∈ (out :: ins).map i.embedValue := he ▸ List.mem_map.mpr ⟨_, ha, rfl⟩
        obtain ⟨u, hu, hue⟩ := List.mem_map.mp this
        obtain ⟨q, rfl⟩ := hnum u hu
        exact ⟨q, hue.symm⟩
    · split at hv
      · rename_i hb
        split at hv
        · rename_i x y
          have ho := order_holds (List.contains_iff_mem.mp hb) hf
          split at hv
          · rename_i hx
            cases y with
            | lit _ => cases hv
            | var w =>
              rw [List.mem_singleton.mp hv]
              exact ho.mp (isNum_of_linOf hn hx)
          · split at hv
            · rename_i hy
              cases x with
              | lit _ => cases hv
              | var w =>
                rw [List.mem_singleton.mp hv]
                exact ho.mpr (isNum_of_linOf hn hy)
            · cases hv
        · cases hv
      · cases hv
  · cases hv

theorem collect_ok {P : IRI → Prop} {step : List IRI → Fact → List IRI} {fs : List Fact}
    (hstep : ∀ f ∈ fs, ∀ acc, (∀ v ∈ acc, P v) → ∀ v ∈ step acc f, P v) :
    ∀ (n : Nat) (acc : List IRI), (∀ v ∈ acc, P v) → ∀ v ∈ collect step fs n acc, P v
  | 0, _, h => h
  | n + 1, acc, h => by
    have key : ∀ (gs : List Fact), (∀ f ∈ gs, f ∈ fs) → ∀ acc, (∀ v ∈ acc, P v) →
        ∀ v ∈ gs.foldl (fun acc f => (step acc f).filter (fun v => !acc.contains v) ++ acc) acc,
          P v := by
      intro gs
      induction gs with
      | nil => exact fun _ _ h => h
      | cons f gs ih =>
        intro hg acc h
        refine ih (fun f hf => hg f (List.mem_cons_of_mem _ hf)) _ fun v hv => ?_
        rcases List.mem_append.mp hv with hv | hv
        · exact hstep f (hg f (List.mem_cons_self ..)) acc h v (List.mem_filter.mp hv).1
        · exact h v hv
    unfold collect
    dsimp only
    split
    · exact h
    · exact collect_ok hstep n _ (key fs (fun _ h => h) acc h)

theorem numsOf_ok {fs : List Fact} (h : ∀ f ∈ fs, f.Holds i θ) : NumsOk i θ (numsOf fs) :=
  collect_ok (P := fun v => IsNum i (θ v)) (fun f hf _ ha => numStep_ok ha (h f hf)) _ _
    fun _ h => nomatch h

theorem arithOut_mem {b : IRI} {Ls : List Lin} {L : Lin} (h : arithOut b Ls = some L) :
    b ∈ arithBuiltins := by
  unfold arithOut at h
  repeat (split at h; · rename_i hb; subst hb; decide)
  cases h

/-- An atom of a linear built-in, on terms known to be numbers, states one linear equation. -/
theorem arith_linear {nums : List IRI} (hn : NumsOk i θ nums) {b : IRI} {o : DArg} {ins : List DArg}
    {O : Lin} {Ls : List Lin} {L : Lin} (hO : linOf nums o = some O)
    (hLs : ins.mapM (linOf nums) = some Ls) (hL : arithOut b Ls = some L) :
    stdBuiltinSem i b ((o :: ins).map (evalDArg i θ)) ↔
      O.eval (valOf i θ) = L.eval (valOf i θ) := by
  have he : (o :: ins).map (evalDArg i θ) = (Value.number (O.eval (valOf i θ)) ::
      (Ls.map fun L => L.eval (valOf i θ)).map Value.number).map i.embedValue := by
    rw [List.map_cons, linOf_spec hn hO, linsOf_spec hn hLs]; rfl
  rw [he, stdBuiltinSem_values_iff, evalBuiltinRel_output_iff (arith_ne (arithOut_mem hL)).2.2,
    arithOut_spec hL]
  constructor
  · intro h; injection h with h; injection h with h; exact h.symm
  · intro h; rw [h]

theorem linEq_holds {nums : List IRI} (hn : NumsOk i θ nums) {f : Fact} (hf : f.Holds i θ) {E : Lin}
    (h : linEq nums f = some E) : E.eval (valOf i θ) = 0 := by
  unfold linEq at h
  split at h
  · rename_i b o ins
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨O, hO, Ls, hLs, L, hL, rfl⟩ := h
    have := (arith_linear hn hO hLs hL).mp hf
    rw [Lin.eval_sub, this]; grind
  · cases h

theorem intOut_int {b : IRI} (hb : b ∈ intOutBuiltins) {ins : List Value} {out : Value}
    (h : evalBuiltinOutput? b ins = some out) : ∃ z : Int, out = .integer z := by
  simp only [intOutBuiltins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  iterate 3
    · simp [evalBuiltinOutput?, swrlb] at h
      split at h <;> first | cases h | skip
      exact ⟨_, rfl⟩
  iterate 2
    · simp [evalBuiltinOutput?, swrlb] at h
      split at h <;> first | cases h | skip
      split at h <;> first | cases h | skip
      simp only [Option.ite_none_left_eq_some, Option.some.injEq] at h
      exact ⟨_, h.2.symm⟩

theorem intStep_ok {nums ints : List IRI} (hn : NumsOk i θ nums) (hi : IntsOk i θ ints) {f : Fact}
    (hf : f.Holds i θ) : IntsOk i θ (intStep nums ints f) := by
  intro v hv
  unfold intStep at hv
  rcases List.mem_append.mp hv with hv | hv
  · split at hv
    · split at hv
      · rename_i h
        rw [List.mem_singleton.mp hv]
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨z, -, hz⟩ := (extractIntAtomBounds_iff hb i _).mp hf
        show (numOf i (evalDArg i θ (.var _))).den = 1
        rw [← hz, numOf_number]; rfl
      · cases hv
    · split at hv
      · rename_i b w ins _ hb
        rw [List.mem_singleton.mp hv]
        have hval : ∀ {z : Int}, evalDArg i θ (.var w) = i.embedValue (.integer z) →
            (valOf i θ w).den = 1 := fun {z} he => by
          show (numOf i (evalDArg i θ (.var _))).den = 1
          rw [he]
          exact (congrArg Rat.den (numOf_number i (Rat.ofInt z))).trans rfl
        rcases Bool.or_eq_true_iff.mp hb with hb | hb
        · have hb := List.contains_iff_mem.mp hb
          have hb' : b ∈ arithBuiltins := by
            simp only [intOutBuiltins, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
          obtain ⟨out, ins', he, ho, -⟩ := arith_holds hb' hf
          obtain ⟨z, rfl⟩ := intOut_int hb ho
          injection he with he _
          exact hval he
        · obtain ⟨hb, harg⟩ := Bool.and_eq_true_iff.mp hb
          rw [beq_iff_eq] at hb; subst hb
          obtain ⟨out, ins', he, ho, -⟩ := arith_holds (b := swrlb "abs") (by decide) hf
          unfold isIntArg at harg
          split at harg
          · rename_i u _
            simp only [Bool.and_eq_true, List.contains_iff_mem] at harg
            have hu : θ u = i.embedValue (.number (valOf i θ u)) := eq_numOf i (hn u harg.1)
            have hd := hi u harg.2
            injection he with he1 he2
            have hins : ins' = [.number (valOf i θ u)] := by
              cases ins' with
              | nil => cases he2
              | cons a as =>
                injection he2 with h1 h2
                cases as with
                | nil => rw [i.embedValue_injective (h1.symm.trans hu)]
                | cons _ _ => cases h2
            subst hins
            have ho : some (Value.number (if valOf i θ u < 0 then -valOf i θ u else valOf i θ u)) =
              some out := ho
            injection ho with ho
            subst ho
            have hz : valOf i θ u = ((valOf i θ u).num : Rat) := Rat.ext rfl (by simpa using hd)
            split at he1
            · refine hval (z := -(valOf i θ u).num) (he1.trans (congrArg i.embedValue ?_))
              refine congrArg Value.number ?_
              show -valOf i θ u = ((-(valOf i θ u).num : Int) : Rat)
              rw [Rat.intCast_neg, ← hz]
            · exact hval (z := (valOf i θ u).num) (he1.trans (congrArg i.embedValue
                (congrArg Value.number hz)))
          · cases harg
      · cases hv
    · cases hv
  · split at hv
    · cases hv
    · rename_i E hE
      obtain ⟨⟨x, c⟩, -, hx⟩ := List.mem_filterMap.mp hv
      dsimp only at hx
      split at hx
      · rename_i hc
        obtain ⟨hc, hk, hall⟩ := hc
        cases hx
        simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hall
        obtain ⟨n, hn'⟩ := evalCoef_int (val := valOf i θ) fun p hp =>
          ⟨(hall p hp).1, hi _ (hall p hp).2⟩
        have h0 := linEq_holds hn hf hE
        have hR : (E.add ((Lin.var v).scale (-c))).eval (valOf i θ) = -c * valOf i θ v := by
          rw [Lin.eval_add, h0, Lin.eval_scale, Lin.eval_var, Rat.zero_add]
        unfold Lin.eval at hR
        rw [hn'] at hR
        generalize (E.add ((Lin.var v).scale (-c))).k = k at hk hR
        have hk' : k = (k.num : Rat) := Rat.ext rfl (by simpa using hk)
        rw [hk', ← Rat.intCast_add] at hR
        rcases hc with rfl | rfl
        · have : valOf i θ v = ((-(n + k.num) : Int) : Rat) := by
            rw [Rat.intCast_neg, hR]; grind
          rw [this]; rfl
        · have : valOf i θ v = ((n + k.num : Int) : Rat) := by
            rw [hR]; grind
          rw [this]; rfl
      · cases hx

theorem product_holds {f : Fact} {o x y : DArg} (h : product? f = some (o, x, y))
    (hf : f.Holds i θ) : numOf i (evalDArg i θ o) =
      numOf i (evalDArg i θ x) * numOf i (evalDArg i θ y) := by
  unfold product? at h
  split at h
  · split at h
    · rename_i hb; subst hb; cases h
      obtain ⟨out, ins, he, ho, hn⟩ := arith_holds (b := swrlb "multiply") (by decide) hf
      match ins, he with
      | [vx, vy], he =>
        injection he with h1 h2
        injection h2 with h2 h3
        injection h3 with h3 _
        obtain ⟨p, rfl⟩ := hn vx (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        obtain ⟨q, rfl⟩ := hn vy (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have ho := (evalBuiltinOutput_multiply p [q]).symm.trans ho
        injection ho with ho
        subst ho
        rw [h1, h2, h3]
        exact (numOf_number i _).trans
          (by rw [numOf_number i p, numOf_number i q]; rfl)
      | [], he => injection he with _ he; cases he
      | [_], he => injection he with _ he; injection he with _ he; cases he
      | _ :: _ :: _ :: _, he =>
        injection he with _ he; injection he with _ he; injection he with _ he; cases he
    split at h
    · rename_i hb; subst hb; cases h
      obtain ⟨out, ins, he, ho, hn⟩ := arith_holds (b := swrlb "divide") (by decide) hf
      match ins, he with
      | [vx, vy], he =>
        injection he with h1 h2
        injection h2 with h2 h3
        injection h3 with h3 _
        obtain ⟨p, rfl⟩ := hn vx (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        obtain ⟨q, rfl⟩ := hn vy (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have ho : (if q == 0 then none else some (Value.number (p / q))) = some out := ho
        by_cases hq : q = 0
        · simp [hq] at ho
        have ho : some (Value.number (p / q)) = some out := by simpa [hq] using ho
        injection ho with ho
        subst ho
        rw [h1, h2, h3]
        exact (numOf_number i p).trans ((Rat.div_mul_cancel hq).symm.trans
          (by rw [numOf_number i q]; exact congrArg (· * q) (numOf_number i (p / q)).symm))
      | [], he => injection he with _ he; cases he
      | [_], he => injection he with _ he; injection he with _ he; cases he
      | _ :: _ :: _ :: _, he =>
        injection he with _ he; injection he with _ he; injection he with _ he; cases he
    · cases h
  · cases h

theorem intMul_ok {ints : List IRI} (hi : IntsOk i θ ints) {f : Fact} (hf : f.Holds i θ) :
    IntsOk i θ (intMul ints f) := by
  intro w hw
  unfold intMul at hw
  split at hw
  · rename_i v x y hp
    split at hw
    · rename_i hc
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
      rw [List.mem_singleton.mp hw]
      have hx : valOf i θ x = ((valOf i θ x).num : Rat) := Rat.ext rfl (by simpa using hi x hc.1)
      have hy : valOf i θ y = ((valOf i θ y).num : Rat) := Rat.ext rfl (by simpa using hi y hc.2)
      have h : valOf i θ v = valOf i θ x * valOf i θ y := product_holds hp hf
      rw [h, hx, hy, ← Rat.intCast_mul]; rfl
    · cases hw
  · cases hw

theorem intsOf_ok {nums : List IRI} (hn : NumsOk i θ nums) {fs : List Fact}
    (h : ∀ f ∈ fs, f.Holds i θ) : IntsOk i θ (intsOf nums fs) :=
  collect_ok (P := fun v => (valOf i θ v).den = 1) (fun f hf _ ha v hv =>
      (List.mem_append.mp hv).elim (intStep_ok hn ha (h f hf) v) (intMul_ok ha (h f hf) v)) _ _
    fun _ h => nomatch h

theorem number_eq_integer {q : Rat} (h : q.den = 1) : Value.number q = .integer q.num := by
  have : q = Rat.ofInt q.num := Rat.ext rfl (by simpa using h)
  exact congrArg Value.number this

theorem nonNumeric_number {t : IRI} (h : t ∈ nonNumeric) (q : Rat) : ¬ valueSpace t (.number q) := by
  rw [← checkValue_iff]
  simp only [nonNumeric, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Bool.false_ne_true

theorem rangePos_holds {a : DataRange} {v : IRI} (hv : IsNum i (θ v)) (h : dataHolds i (θ v) a) :
    (rangePos a v).Holds (valOf i θ) := by
  have hq := eq_numOf i hv
  unfold rangePos
  split
  · rename_i b hb
    obtain ⟨z, hz, he⟩ := (extractIntAtomBounds_iff hb i _).mp h
    have hvz : valOf i θ v = (z : Rat) := by
      show numOf i (θ v) = _
      rw [← he, numOf_number]; rfl
    refine ⟨by show (valOf i θ v).den = 1; rw [hvz]; rfl, ?_, ?_⟩
    · split
      · rename_i l hl
        rw [leF_iff, Lin.eval_const, Lin.eval_var, hvz]
        have := hz.1; rw [hl] at this
        exact Rat.intCast_le_intCast.mpr this
      · trivial
    · split
      · rename_i u hu
        rw [leF_iff, Lin.eval_const, Lin.eval_var, hvz]
        have := hz.2; rw [hu] at this
        exact Rat.intCast_le_intCast.mpr this
      · trivial
  · split
    · split
      · rename_i vs hvs
        obtain ⟨w, hw, he⟩ := (decodeLiteralsList_iff hvs i _).mp h
        rw [hq] at he
        have he := i.embedValue_injective he
        refine orAll_of_mem (f := eqF (Lin.var v) (Lin.const (numOf i (θ v)))) ?_
          (List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨w, hw, by rw [he]; rfl⟩, rfl⟩)
        rw [eqF_iff, Lin.eval_const, Lin.eval_var]; rfl
      · trivial
    · split
      · rename_i t _ ht
        have ht := List.contains_iff_mem.mp ht
        exfalso
        have hb : datatypeMap.builtin t := by
          show supportedDatatype t = true
          simp only [nonNumeric, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        obtain ⟨w, hw, he⟩ := (i.datatypeAgreement t hb _).mp h
        rw [hq] at he
        rw [i.embedValue_injective he] at hw
        exact nonNumeric_number ht _ hw
      · trivial
    · trivial

theorem rangeNeg_holds {ints : List IRI} (hi : IntsOk i θ ints) {a : DataRange} {v : IRI}
    (hv : IsNum i (θ v)) (h : ¬ dataHolds i (θ v) a) : (rangeNeg ints a v).Holds (valOf i θ) := by
  have hq := eq_numOf i hv
  unfold rangeNeg
  split
  · rename_i b hb
    split
    · rename_i hc
      have hd := hi v (List.contains_iff_mem.mp hc)
      have hvz : valOf i θ v = ((valOf i θ v).num : Rat) := Rat.ext rfl (by simpa using hd)
      have hn : ¬ b.contains (valOf i θ v).num := fun hc => h ((extractIntAtomBounds_iff hb i _).mpr
        ⟨_, hc, by rw [hq]; exact congrArg i.embedValue (number_eq_integer hd).symm⟩)
      generalize (valOf i θ v).num = z at hn hvz
      show Fm.Holds _ _ ∨ Fm.Holds _ _
      unfold IntegerBounds.contains at hn
      rcases b with ⟨l, u⟩
      cases l <;> cases u <;>
        simp only [Option.elim, true_and, and_true, not_true_eq_false, Classical.not_and_iff_not_or_not,
          Int.not_le] at hn
      · exact .inr (by
          rw [ltF_iff, Lin.eval_const, Lin.eval_var, hvz]; exact Rat.intCast_lt_intCast.mpr hn)
      · exact .inl (by
          rw [ltF_iff, Lin.eval_const, Lin.eval_var, hvz]; exact Rat.intCast_lt_intCast.mpr hn)
      · rcases hn with hn | hn
        · exact .inl (by
            rw [ltF_iff, Lin.eval_const, Lin.eval_var, hvz]; exact Rat.intCast_lt_intCast.mpr hn)
        · exact .inr (by
            rw [ltF_iff, Lin.eval_const, Lin.eval_var, hvz]; exact Rat.intCast_lt_intCast.mpr hn)
    · trivial
  · split
    · split
      · rename_i vs hvs
        refine andAll_of fun f hf => ?_
        obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hf
        obtain ⟨w, hw, hwq⟩ := List.mem_filterMap.mp hqm
        rw [neF_iff, Lin.eval_const, Lin.eval_var]
        intro he
        refine h ((decodeLiteralsList_iff hvs i _).mpr ⟨w, hw, ?_⟩)
        cases w <;> simp only [valueNumber?, reduceCtorEq, Option.some.injEq] at hwq
        subst hwq
        rw [hq]; exact congrArg (fun q => i.embedValue (.number q)) he.symm
      · trivial
    · trivial

theorem cmpF_iff {val : IRI → Rat} {b : IRI} {x y : Lin} {f : Fm} (h : cmpF b x y = some f) :
    f.Holds val ↔ evalBuiltinRel b [.number (x.eval val), .number (y.eval val)] = true := by
  unfold cmpF at h
  split at h
  · rename_i hb; subst hb; cases h; rw [ltF_iff]; exact (decide_eq_true_iff).symm
  split at h
  · rename_i hb; subst hb; cases h; rw [leF_iff]; exact (decide_eq_true_iff).symm
  split at h
  · rename_i hb; subst hb; cases h; rw [ltF_iff]; exact (decide_eq_true_iff).symm
  split at h
  · rename_i hb; subst hb; cases h; rw [leF_iff]; exact (decide_eq_true_iff).symm
  split at h
  · rename_i hb; subst hb; cases h
    rw [eqF_iff, show evalBuiltinRel (swrlb "equal") [Value.number (x.eval val), .number (y.eval val)] =
      (Value.number (x.eval val) == .number (y.eval val)) from rfl, beq_iff_eq, Value.number.injEq]
  split at h
  · rename_i hb; subst hb; cases h
    rw [neF_iff, show evalBuiltinRel (swrlb "notEqual") [Value.number (x.eval val), .number (y.eval val)] =
      (Value.number (x.eval val) != .number (y.eval val)) from rfl, bne_iff_ne, ne_eq, ne_eq,
      Value.number.injEq]
  · cases h

theorem notCmpF_iff {val : IRI → Rat} {b : IRI} {x y : Lin} {f : Fm} (h : notCmpF b x y = some f) :
    f.Holds val ↔ ¬ evalBuiltinRel b [.number (x.eval val), .number (y.eval val)] = true := by
  have hc : ∃ g, cmpF b x y = some g ∧ (f.Holds val ↔ ¬ g.Holds val) := by
    unfold notCmpF at h
    split at h
    · rename_i hb; subst hb; cases h
      exact ⟨_, rfl, by rw [leF_iff, ltF_iff, Rat.not_lt]⟩
    split at h
    · rename_i hb; subst hb; cases h
      exact ⟨_, rfl, by rw [leF_iff, ltF_iff, Rat.not_le]⟩
    split at h
    · rename_i hb; subst hb; cases h
      exact ⟨_, rfl, by rw [leF_iff, ltF_iff, Rat.not_lt]⟩
    split at h
    · rename_i hb; subst hb; cases h
      exact ⟨_, rfl, by rw [leF_iff, ltF_iff, Rat.not_le]⟩
    split at h
    · rename_i hb; subst hb; cases h
      exact ⟨_, rfl, by rw [eqF_iff, neF_iff]⟩
    split at h
    · rename_i hb; subst hb; cases h
      exact ⟨_, rfl, by rw [eqF_iff, neF_iff, ne_eq, Classical.not_not]⟩
    cases h
  obtain ⟨g, hg, he⟩ := hc
  rw [he, cmpF_iff hg]

theorem specialF_mem {b : IRI} {o x : Lin} {f : Fm} (h : specialF b o x = some f) :
    b ∈ arithBuiltins := by
  unfold specialF at h
  repeat (split at h; · rename_i hb; subst hb; decide)
  cases h

theorem specialF_holds {val : IRI → Rat} {b : IRI} {o x : Lin} {f : Fm} (h : specialF b o x = some f)
    (he : evalBuiltinOutput? b [.number (x.eval val)] = some (.number (o.eval val))) :
    f.Holds val := by
  unfold specialF at h
  split at h
  · rename_i hb; subst hb; cases h
    have he : some (Value.integer (x.eval val).floor) = some (.number (o.eval val)) := he
    injection he with he; injection he with he
    show (leF o x).Holds val ∧ (ltF x _).Holds val
    rw [leF_iff, ltF_iff, Lin.eval_add, Lin.eval_const, ← he]
    refine ⟨Rat.floor_le _, ?_⟩
    have := Rat.lt_floor_add_one (x.eval val)
    rw [Rat.intCast_add] at this
    exact this
  split at h
  · rename_i hb; subst hb; cases h
    have he : some (Value.integer (x.eval val).ceil) = some (.number (o.eval val)) := he
    injection he with he; injection he with he
    show (leF x o).Holds val ∧ (ltF o _).Holds val
    rw [leF_iff, ltF_iff, Lin.eval_add, Lin.eval_const, ← he]
    exact ⟨Rat.le_ceil, Rat.ceil_lt⟩
  split at h
  · rename_i hb; subst hb; cases h
    have he : some (Value.number (if x.eval val < 0 then -x.eval val else x.eval val)) =
      some (.number (o.eval val)) := he
    injection he with he; injection he with he
    show ((leF _ x).Holds val ∧ (eqF o x).Holds val) ∨ ((ltF x _).Holds val ∧ (eqF o _).Holds val)
    rw [leF_iff, ltF_iff, eqF_iff, eqF_iff, Lin.eval_const, Lin.eval_scale, ← he]
    split
    · exact .inr ⟨by assumption, by grind⟩
    · exact .inl ⟨by grind, rfl⟩
  · cases h

theorem builtinPos_holds {nums : List IRI} (hn : NumsOk i θ nums) {b : IRI} {args : List DArg}
    (h : stdBuiltinSem i b (args.map (evalDArg i θ))) :
    (builtinPos nums b args).Holds (valOf i θ) := by
  unfold builtinPos
  split
  · trivial
  rename_i o ins
  split
  case h_2 => trivial
  rename_i O Ls hO hLs
  split
  · rename_i L hL
    exact eqF_iff.mpr ((arith_linear hn hO hLs hL).mp h)
  split
  case h_2 => trivial
  rename_i L _
  have he : (o :: ins).map (evalDArg i θ) =
      ([Value.number (O.eval (valOf i θ)), .number (L.eval (valOf i θ))]).map i.embedValue := by
    rw [List.map_cons, linOf_spec hn hO, linsOf_spec hn hLs]; rfl
  rw [he, stdBuiltinSem_values_iff] at h
  cases hc : cmpF b O L with
  | some f => exact (cmpF_iff hc).mpr h
  | none =>
    cases hs : specialF b O L with
    | none => simp only [Option.orElse]; trivial
    | some f =>
      simp only [Option.orElse]
      exact specialF_holds hs
        ((evalBuiltinRel_output_iff (arith_ne (specialF_mem hs)).2.2).mp h)

theorem builtinNeg_holds {nums : List IRI} (hn : NumsOk i θ nums) {b : IRI} {args : List DArg}
    (h : ¬ stdBuiltinSem i b (args.map (evalDArg i θ))) :
    (builtinNeg nums b args).Holds (valOf i θ) := by
  unfold builtinNeg
  split
  · trivial
  rename_i o ins
  split
  case h_2 => trivial
  rename_i O Ls hO hLs
  split
  · rename_i L hL
    exact neF_iff.mpr fun he => h ((arith_linear hn hO hLs hL).mpr he)
  split
  case h_2 => trivial
  rename_i L _
  have he : (o :: ins).map (evalDArg i θ) =
      ([Value.number (O.eval (valOf i θ)), .number (L.eval (valOf i θ))]).map i.embedValue := by
    rw [List.map_cons, linOf_spec hn hO, linsOf_spec hn hLs]; rfl
  rw [he, stdBuiltinSem_values_iff] at h
  cases hc : notCmpF b O L with
  | some f => exact (notCmpF_iff hc).mpr h
  | none => trivial

theorem undefF_holds {nums : List IRI} (hn : NumsOk i θ nums) {b : IRI} {args : List DArg}
    (h : ∀ y, ¬ stdBuiltinSem i b (y :: args.map (evalDArg i θ))) :
    (undefF nums b args).Holds (valOf i θ) := by
  unfold undefF
  split
  · trivial
  rename_i Ls hLs
  have key : ∀ out, isPredicateBuiltin b = false →
      evalBuiltinOutput? b ((Ls.map fun L => L.eval (valOf i θ)).map Value.number) = some out →
      False := by
    intro out hp ho
    refine h (i.embedValue out) ?_
    rw [linsOf_spec hn hLs]
    exact (stdBuiltinSem_values_iff i b (out :: _)).mpr ((evalBuiltinRel_output_iff hp).mpr ho)
  split
  · rename_i hs
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hs
    exact key _ (arith_ne (arithOut_mem hL)).2.2 (arithOut_spec hL)
  split
  · rename_i x y _
    split
    · rename_i hb; subst hb
      rw [eqF_iff, Lin.eval_const]
      apply Classical.byContradiction
      intro h0
      refine key (.number (x.eval (valOf i θ) / y.eval (valOf i θ))) (by decide) ?_
      show (if y.eval (valOf i θ) == 0 then none else some (Value.number (x.eval (valOf i θ) / y.eval (valOf i θ)))) = _
      simp [h0]
    split
    · rename_i hb; subst hb
      exact key _ (by decide) (evalBuiltinOutput_multiply _ _)
    · trivial
  · split
    · rename_i hb
      rcases hb with rfl | rfl | rfl | rfl <;> exact key _ (by decide) rfl
    · trivial
  · split
    · rename_i hb; subst hb
      exact key _ (by decide) (evalBuiltinOutput_multiply _ _)
    · trivial
  · trivial

theorem factFm_holds {nums ints : List IRI} (hn : NumsOk i θ nums) (hi : IntsOk i θ ints) {f : Fact}
    (hf : f.Holds i θ) : (factFm nums ints f).Holds (valOf i θ) := by
  unfold factFm
  split
  · split
    · rename_i hv; exact rangePos_holds (hn _ (List.contains_iff_mem.mp hv)) hf
    · trivial
  · split
    · rename_i hv; exact rangeNeg_holds hi (hn _ (List.contains_iff_mem.mp hv)) hf
    · trivial
  · exact builtinPos_holds hn hf
  · exact builtinNeg_holds hn hf
  · exact undefF_holds hn hf
  · split
    · rename_i h; exact absurd (hf.mp (isNum_of_linOf hn h)) (by simp)
    · trivial
  · trivial

theorem flat_holds {val : IRI → Rat} : ∀ {f : Fm}, f.Holds val → FlatHolds val (flat f)
  | .tt, _ => ⟨by simp [flat], by simp [flat], by simp [flat]⟩
  | .ff, h => h.elim
  | .con c, h => ⟨by simp [flat], fun _ hc => List.mem_singleton.mp hc ▸ h, by simp [flat]⟩
  | .int x, h => ⟨fun _ hc => List.mem_singleton.mp hc ▸ h, by simp [flat], by simp [flat]⟩
  | .and a b, h => by
    have h1 := flat_holds h.1
    have h2 := flat_holds h.2
    exact ⟨fun x hx => (List.mem_append.mp hx).elim (h1.ints x) (h2.ints x),
      fun x hx => (List.mem_append.mp hx).elim (h1.cons x) (h2.cons x),
      fun x hx => (List.mem_append.mp hx).elim (h1.ors x) (h2.ors x)⟩
  | .or a b, h => ⟨by simp [flat], by simp [flat], fun _ hc => List.mem_singleton.mp hc ▸ h⟩

theorem dpll_refuted {find : List IRI → List Con → Option (List (IRI × Rat))} {val : IRI → Rat} :
    ∀ (n : Nat) {ints : List IRI} {cs : List Con} {ors : List (Fm × Fm)},
      dpll find n ints cs ors = .refuted → ¬ FlatHolds val (ints, cs, ors) := by
  intro n
  induction n with
  | zero =>
    intro ints cs ors h hf
    unfold dpll at h
    split at h
    · rename_i hr; exact refute_sound hr hf.ints hf.cons
    dsimp only at h
    split at h
    · split at h <;> cases h
    · cases h
    · rename_i h0 _; cases h0
  | succ n ih =>
    intro ints cs ors h hf
    unfold dpll at h
    split at h
    · rename_i hr; exact refute_sound hr hf.ints hf.cons
    dsimp only at h
    split at h
    · split at h <;> cases h
    · rename_i h0 _; cases h0
    rename_i m a b hm hfind
    cases hm
    have hmem := List.mem_of_find?_eq_some hfind
    have side : ∀ {f : Fm} {p : Fm × Fm → Bool}, f.Holds val →
        dpll find n ((flat f).1 ++ ints) ((flat f).2.1 ++ cs) ((flat f).2.2 ++ ors.eraseP p) ≠
          .refuted := by
      intro f p hfm he
      have h1 := flat_holds hfm
      exact ih he ⟨fun x hx => (List.mem_append.mp hx).elim (h1.ints x) (hf.ints x),
        fun x hx => (List.mem_append.mp hx).elim (h1.cons x) (hf.cons x),
        fun x hx => (List.mem_append.mp hx).elim (h1.ors x)
          fun hx => hf.ors x (List.mem_of_mem_eraseP hx)⟩
    split at h
    · rename_i ha
      rcases hf.ors _ hmem with h' | h'
      · exact side h' ha
      · exact side h' h
    · cases h
    · split at h
      · cases h
      · cases h

theorem litVal_spec {t : DArg} {v : Value} (h : litVal t = some v) :
    evalDArg i θ t = i.embedValue v := by
  cases t with
  | lit l => exact i.lexicalAgreement l v h
  | var _ => cases h

theorem litVals_spec : ∀ {ts : List DArg} {vs : List Value}, ts.mapM litVal = some vs →
    ts.map (evalDArg i θ) = vs.map i.embedValue
  | [], vs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | t :: ts, vs, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v, hv, vs', hvs, rfl⟩ := h
    rw [List.map_cons, litVal_spec hv, litVals_spec hvs]
    rfl

theorem sameArgs_eq {args : List DArg} (h : sameArgs args = true) : ∃ x, args = [x, x] := by
  unfold sameArgs at h
  split at h
  · exact ⟨_, by rw [beq_iff_eq.mp h]⟩
  · cases h

theorem isNum_embed (v : Value) : IsNum i (i.embedValue v) ↔ (valueNumber? v).isSome = true := by
  constructor
  · rintro ⟨q, hq⟩
    rw [i.embedValue_injective hq]; rfl
  · intro h
    cases v with
    | number q => exact ⟨q, rfl⟩
    | _ => cases h

theorem groundFalse_sound {f : Fact} (h : groundFalse f = true) : ¬ f.Holds i θ := by
  unfold groundFalse at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, Option.map_eq_some_iff] at h
    obtain ⟨ha, v, hv, he⟩ := h
    intro hf
    have hf : dataHolds i (evalDArg i θ _) _ := hf
    rw [litVal_spec hv] at hf
    exact absurd ((evalDataRange_iff ha i v).mpr hf) (by simp [he])
  · simp only [Bool.and_eq_true, beq_iff_eq, Option.map_eq_some_iff] at h
    obtain ⟨ha, v, hv, he⟩ := h
    intro hf
    have hf : ¬ dataHolds i (evalDArg i θ _) _ := hf
    rw [litVal_spec hv] at hf
    exact hf ((evalDataRange_iff ha i v).mp he)
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.map_eq_some_iff] at h
    intro hf
    rcases h with ⟨rfl, hs⟩ | ⟨vs, hvs, he⟩
    · obtain ⟨x, rfl⟩ := sameArgs_eq hs
      have hf : evalDArg i θ x ≠ evalDArg i θ x := hf
      exact hf rfl
    · have hf : stdBuiltinSem i _ (List.map (evalDArg i θ) _) := hf
      rw [litVals_spec hvs, stdBuiltinSem_values_iff] at hf
      simp [he] at hf
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.map_eq_some_iff] at h
    intro hf
    rcases h with ⟨rfl, hs⟩ | ⟨vs, hvs, he⟩
    · obtain ⟨x, rfl⟩ := sameArgs_eq hs
      exact hf rfl
    · have hf : ¬ stdBuiltinSem i _ (List.map (evalDArg i θ) _) := hf
      rw [litVals_spec hvs, stdBuiltinSem_values_iff] at hf
      exact hf he
  · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.map_eq_some_iff] at h
    obtain ⟨hp, vs, hvs, he⟩ := h
    obtain ⟨out, ho⟩ := Option.isSome_iff_exists.mp he
    intro hf
    refine hf (i.embedValue out) ?_
    rw [litVals_spec hvs]
    exact (stdBuiltinSem_values_iff i _ (out :: vs)).mpr ((evalBuiltinRel_output_iff hp).mpr ho)
  · simp only [beq_iff_eq, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, he⟩ := h
    intro hf
    have hf : IsNum i (evalDArg i θ _) ↔ _ := hf
    rw [litVal_spec hv, isNum_embed, he] at hf
    revert hf
    rename_i b
    cases b <;> simp
  · cases h

theorem rangesEmpty_sound {fs : List Fact} {v : IRI} (h : rangesEmpty fs v = true) :
    ¬ ∀ f ∈ fs, f.Holds i θ := by
  intro hf
  simp only [rangesEmpty, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨hp, hn⟩, he⟩ := h
  have hy : dataHolds i (θ v) (partitionRange (posRanges fs v) (negRanges fs v)) := by
    refine (dataHolds_partitionRange_iff i (θ v) _ _).mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
    all_goals
      obtain ⟨f, hfm, hfa⟩ := List.mem_filterMap.mp ha
      split at hfa
      · split at hfa
        · rename_i hw; cases hfa; subst hw; exact hf _ hfm
        · cases hfa
      · cases hfa
  obtain ⟨w, hw, -⟩ := samplePartition_complete_of_lt hp hn
    (by rw [he]; exact Nat.zero_lt_one) i (θ v) hy
  rw [he] at hw
  exact nomatch hw

theorem varBound_holds {val : IRI → Rat} {v : IRI} {c : Con} {p : Rat × Bool}
    (h : varBound v c = some p) (hc : c.Holds val) :
    if p.2 then val v - p.1 ≤ 0 else 0 ≤ val v - p.1 := by
  unfold varBound at h
  split at h
  · rename_i w k he
    split at h
    · rename_i hw
      obtain ⟨rfl, hk⟩ := hw
      cases h
      have hle := hc.le
      simp only [Lin.eval, he, evalCoef] at hle
      have hfac : k * val w + 0 + c.lin.k = k * (val w - -c.lin.k / k) := by
        have : k * (-c.lin.k / k) = -c.lin.k := by
          rw [Rat.mul_comm]; exact Rat.div_mul_cancel hk
        grind
      rw [hfac] at hle
      by_cases hpos : 0 < k
      · simp only [hpos, decide_true, ↓reduceIte]
        apply Classical.byContradiction
        intro hn
        have := Rat.mul_pos hpos (Rat.not_le.mp hn)
        grind
      · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply Classical.byContradiction
        intro hn
        have hneg : 0 < -k := by grind
        have hn := Rat.not_le.mp hn
        have := Rat.mul_pos hneg (show 0 < -(val w - -c.lin.k / k) by grind)
        grind
    · cases h
  · cases h

theorem boundProduct_holds {val : IRI → Rat} {O X Y : Lin} {p q : Rat × Bool}
    (ho : O.eval val = X.eval val * Y.eval val)
    (hp : if p.2 then X.eval val - p.1 ≤ 0 else 0 ≤ X.eval val - p.1)
    (hq : if q.2 then Y.eval val - q.1 ≤ 0 else 0 ≤ Y.eval val - q.1) :
    (boundProduct O X Y p q).Holds val := by
  obtain ⟨a, u⟩ := p
  obtain ⟨b, u'⟩ := q
  have hl : (((O.sub (Y.scale a)).sub (X.scale b)).add (Lin.const (a * b))).eval val =
      (X.eval val - a) * (Y.eval val - b) := by
    simp only [Lin.eval_add, Lin.eval_sub, Lin.eval_scale, Lin.eval_const, ho]
    grind
  unfold boundProduct Con.Holds
  dsimp only at hp hq ⊢
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize X.eval val - a = x at hp hl
  generalize Y.eval val - b = y at hq hl
  cases u <;> cases u' <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hp hq ⊢
  · rw [Lin.eval_scale, hl]
    have := Rat.mul_nonneg hp hq
    grind
  · rw [hl]
    have := Rat.mul_nonneg hp (show 0 ≤ -y by grind)
    grind
  · rw [hl]
    have := Rat.mul_nonneg (show 0 ≤ -x by grind) hq
    grind
  · rw [Lin.eval_scale, hl]
    have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind)
    grind

theorem productCons_holds {nums ints : List IRI} (hn : NumsOk i θ nums) (hi : IntsOk i θ ints)
    {cs : List Con} (hcs : ∀ c ∈ cs, c.Holds (valOf i θ)) {fs : List Fact}
    (hfs : ∀ f ∈ fs, f.Holds i θ) : ∀ c ∈ productCons nums ints cs fs, c.Holds (valOf i θ) := by
  intro c hc
  obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · rename_i o x y hp
    split at hc
    · rename_i O hO
      split at hc
      · rcases List.mem_append.mp hc with hs | hc
        · split at hs
          · rename_i hxy
            subst hxy
            rw [List.mem_singleton.mp hs]
            have h := product_holds hp (hfs f hf)
            rw [linOf_spec hn hO, numOf_number] at h
            unfold Con.Holds
            simp only [Bool.false_eq_true, ↓reduceIte, Lin.eval_scale, h]
            generalize numOf i (evalDArg i θ (.var x)) = q
            rcases Rat.le_total (a := 0) (b := q) with h0 | h0
            · have := Rat.mul_nonneg h0 h0
              grind
            · have := Rat.mul_nonneg (show 0 ≤ -q by grind) (show 0 ≤ -q by grind)
              grind
          · cases hs
        obtain ⟨p, hp', hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hc
        obtain ⟨c1, h1, hb1⟩ := List.mem_filterMap.mp hp'
        obtain ⟨c2, h2, hb2⟩ := List.mem_filterMap.mp hq'
        obtain ⟨c1', h1', rfl⟩ := List.mem_map.mp h1
        obtain ⟨c2', h2', rfl⟩ := List.mem_map.mp h2
        refine boundProduct_holds ?_ ?_ ?_
        · have := product_holds hp (hfs f hf)
          rw [linOf_spec hn hO, numOf_number] at this
          rw [Lin.eval_var, Lin.eval_var]
          exact this
        · rw [Lin.eval_var]; exact varBound_holds hb1 (tighten_holds hi (hcs _ h1'))
        · rw [Lin.eval_var]; exact varBound_holds hb2 (tighten_holds hi (hcs _ h2'))
      · cases hc
    · cases hc
  · cases hc

theorem countP_lt {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ {l : List α} {a : α}, a ∈ l → p a = false → q a = true → l.countP p < l.countP q
  | b :: l, a, ha, hp, hq => by
    have hle : l.countP p ≤ l.countP q := List.countP_mono_left fun x _ => h x
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [List.countP_cons, hp, hq, Bool.false_eq_true, ↓reduceIte]; omega
    · have ih := countP_lt h ha hp hq
      simp only [List.countP_cons]
      cases hpb : p b
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [h b hpb, ↓reduceIte]; omega

theorem str_trans {a b c : String} (h1 : a < b) (h2 : b < c) : a < c := Std.lt_trans h1 h2

theorem rank_lt {S : List String} {a b : String} (ha : a ∈ S) (h : a < b) : rank S a < rank S b := by
  refine Rat.natCast_lt_natCast.mpr (countP_lt (fun x hx => ?_) ha ?_ ?_)
  · exact decide_eq_true (str_trans (of_decide_eq_true hx) h)
  · exact decide_eq_false Std.lt_irrefl
  · exact decide_eq_true h

theorem rank_lt_iff {S : List String} {a b : String} (ha : a ∈ S) (hb : b ∈ S) :
    rank S a < rank S b ↔ a < b := by
  refine ⟨fun h => ?_, rank_lt ha⟩
  apply Classical.byContradiction
  intro hn
  have hle : b ≤ a := Std.not_lt.mp hn
  by_cases he : b = a
  · subst he; exact Rat.lt_irrefl h
  · have := rank_lt hb (Std.lt_of_le_of_ne hle he)
    grind

theorem rank_eq_iff {S : List String} {a b : String} (ha : a ∈ S) (hb : b ∈ S) :
    rank S a = rank S b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h1 : ¬ a < b := fun hl => by have := rank_lt ha hl; rw [h] at this; exact Rat.lt_irrefl this
  have h2 : ¬ b < a := fun hl => by have := rank_lt hb hl; rw [h] at this; exact Rat.lt_irrefl this
  exact Std.le_antisymm (Std.not_lt.mp h2) (Std.not_lt.mp h1)

/-- Comparing two strings of `S` is comparing their ranks. -/
theorem string_rel {S : List String} {a b : String} (ha : a ∈ S) (hb : b ∈ S) {c : IRI} {x y : Lin}
    {f : Fm} (h : cmpF c x y = some f) :
    evalBuiltinRel c [.string a, .string b] =
      evalBuiltinRel c [.number (rank S a), .number (rank S b)] := by
  have lt : ∀ {a b : String}, a ∈ S → b ∈ S →
      valueLt (.string a) (.string b) = valueLt (.number (rank S a)) (.number (rank S b)) := by
    intro a b ha hb
    show ((("" : String) == "") && decide (a < b)) = decide (rank S a < rank S b)
    simp only [BEq.rfl, Bool.true_and, decide_eq_decide]
    exact (rank_lt_iff ha hb).symm
  have le : ∀ {a b : String}, a ∈ S → b ∈ S →
      valueLe (.string a) (.string b) = valueLe (.number (rank S a)) (.number (rank S b)) := by
    intro a b ha hb
    show ((("" : String) == "") && decide (a ≤ b)) = decide (rank S a ≤ rank S b)
    simp only [BEq.rfl, Bool.true_and, decide_eq_decide]
    rw [← Std.not_lt, ← Rat.not_lt]
    exact not_congr (rank_lt_iff hb ha).symm
  have eq : (Value.string a == .string b) = (Value.number (rank S a) == .number (rank S b)) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Value.number.injEq, rank_eq_iff ha hb]
    simp
  unfold cmpF at h
  split at h
  · rename_i hb'; subst hb'; exact lt ha hb
  split at h
  · rename_i hb'; subst hb'; exact le ha hb
  split at h
  · rename_i hb'; subst hb'; exact lt hb ha
  split at h
  · rename_i hb'; subst hb'; exact le hb ha
  split at h
  · rename_i hb'; subst hb'; exact eq
  split at h
  · rename_i hb'; subst hb'; exact congrArg (!·) eq
  · cases h

theorem strOf_string (s : String) : strOf (i.embedValue (.string s)) = s := by
  have h : ∃ s', i.embedValue (.string s) = i.embedValue (.string s') := ⟨s, rfl⟩
  unfold strOf
  rw [dite_eq_left h]
  have := i.embedValue_injective h.choose_spec
  injection this with this
  exact this.symm

theorem strKey_spec {fs : List Fact} (hfs : ∀ f ∈ fs, f.Holds i θ) {t : DArg} {k : IRI}
    (h : strKey fs t = some k) : evalDArg i θ t = i.embedValue (.string (keyStr θ k)) := by
  cases t with
  | var v =>
    simp only [strKey, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨hm, hq⟩, rfl⟩ := h
    have hno : ¬ ∃ s, v = "\"" ++ s := by
      rintro ⟨s, rfl⟩
      exact hq (by simp [String.toList_append])
    have hr : i.datatypes (xsd "string") (θ v) := hfs _ (List.contains_iff_mem.mp hm)
    obtain ⟨w, hw, he⟩ := (i.datatypeAgreement (xsd "string") (by rfl) _).mp hr
    obtain ⟨s, rfl⟩ := (valueSpace_string_iff w).mp hw
    show θ v = _
    unfold keyStr
    rw [dite_eq_right hno, ← he, strOf_string]
  | lit l =>
    simp only [strKey] at h
    split at h
    · rename_i s hs
      cases h
      have hex : ∃ s', "\"" ++ s = "\"" ++ s' := ⟨s, rfl⟩
      have : keyStr θ ("\"" ++ s) = s := by
        unfold keyStr
        rw [dite_eq_left hex]
        exact ((String.append_right_inj "\"").mp hex.choose_spec).symm
      rw [this]
      exact i.lexicalAgreement l _ hs
    · cases h

theorem litOrder_holds {fs : List Fact} : ∀ f ∈ litOrder fs, f.Holds i θ := by
  intro f hf
  obtain ⟨p, -, hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨q, -, hf⟩ := List.mem_filterMap.mp hf
  split at hf
  · rename_i h; cases hf
    exact Classical.not_not.mp (groundFalse_sound h)
  · cases hf

theorem strFm_holds {fs : List Fact} (hfs : ∀ f ∈ fs, f.Holds i θ) {f : Fact} (hf : f.Holds i θ)
    {S : List String} (hS : ∀ t ∈ f.args, ∀ k, strKey fs t = some k → keyStr θ k ∈ S) :
    (strFm fs f).Holds fun k => rank S (keyStr θ k) := by
  have key : ∀ {b x y j k} {g : Fm}, strKey fs x = some j → strKey fs y = some k →
      (∀ t ∈ [x, y], ∀ k, strKey fs t = some k → keyStr θ k ∈ S) →
      cmpF b (Lin.var j) (Lin.var k) = some g →
      (stdBuiltinSem i b ([x, y].map (evalDArg i θ)) ↔
        evalBuiltinRel b [.number (rank S (keyStr θ j)), .number (rank S (keyStr θ k))] = true) := by
    intro b x y j k g hj hk hS hg
    have : [x, y].map (evalDArg i θ) =
        [Value.string (keyStr θ j), .string (keyStr θ k)].map i.embedValue := by
      rw [List.map_cons, List.map_cons, strKey_spec hfs hj, strKey_spec hfs hk]
      rfl
    rw [this, stdBuiltinSem_values_iff, string_rel (hS x (by simp) j hj) (hS y (by simp) k hk) hg]
  unfold strFm
  split
  · split
    · rename_i hj hk
      cases hg : cmpF _ _ _ with
      | none => trivial
      | some g =>
        refine (cmpF_iff hg).mpr ?_
        rw [Lin.eval_var, Lin.eval_var]
        exact (key hj hk hS hg).mp hf
    · trivial
  · split
    · rename_i b x y _ _ j k hj hk
      cases hg : notCmpF b (Lin.var j) (Lin.var k) with
      | none => trivial
      | some g =>
        refine (notCmpF_iff hg).mpr ?_
        rw [Lin.eval_var, Lin.eval_var]
        have hc : ∃ g', cmpF b (Lin.var j) (Lin.var k) = some g' := by
          cases hc : cmpF b (Lin.var j) (Lin.var k) with
          | some g' => exact ⟨g', rfl⟩
          | none =>
            exfalso
            unfold notCmpF at hg
            unfold cmpF at hc
            split at hc
            · cases hc
            rename_i h1
            split at hc
            · cases hc
            rename_i h2
            split at hc
            · cases hc
            rename_i h3
            split at hc
            · cases hc
            rename_i h4
            split at hc
            · cases hc
            rename_i h5
            split at hc
            · cases hc
            rename_i h6
            simp [h1, h2, h3, h4, h5, h6] at hg
        obtain ⟨g', hg'⟩ := hc
        exact fun h => hf ((key hj hk hS hg').mpr h)
    · trivial
  · trivial

theorem stringsClash_sound {fs : List Fact} (h : stringsClash fs = true) :
    ¬ ∀ f ∈ fs, f.Holds i θ := by
  intro hfs
  unfold stringsClash at h
  split at h
  case isFalse => cases h
  dsimp only at h
  split at h
  case h_2 => cases h
  rename_i hr
  let S := ((litOrder fs ++ fs).flatMap Fact.args).filterMap fun t => (strKey fs t).map (keyStr θ)
  have h1 : FlatHolds (fun k => rank S (keyStr θ k)) _ := flat_holds
    (andAll_of (fs := (litOrder fs ++ fs).map (strFm fs)) fun g hg => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      refine strFm_holds hfs ((List.mem_append.mp hf).elim (litOrder_holds f) (hfs f)) ?_
      intro t ht k hk
      exact List.mem_filterMap.mpr ⟨t, List.mem_flatMap.mpr ⟨f, hf, ht⟩, by rw [hk]; rfl⟩)
  exact dpll_refuted (val := fun k => rank S (keyStr θ k)) _ hr
    ⟨h1.ints, fun c hc => h1.cons c (List.mem_eraseDups.mp hc), h1.ors⟩

/-- **Facts refuted by their data values hold for no values in any interpretation.** -/
theorem theory_sound {hint : IRI → Option Rat} {good : IRI → Rat → Bool} {fs : List Fact}
    (h : theory hint good fs = .refuted) : ¬ ∀ f ∈ fs, f.Holds i θ := by
  intro hf
  unfold theory at h
  split at h
  · rename_i hc
    simp only [Bool.or_eq_true, List.any_eq_true] at hc
    rcases hc with ((⟨f, hm, hg⟩ | ⟨f, hm, hg⟩) | ⟨v, -, hg⟩) | hg
    · exact groundFalse_sound hg (hf f hm)
    · split at hg
      · exact hf _ (List.contains_iff_mem.mp hg) (hf _ hm)
      · cases hg
    · exact rangesEmpty_sound hg hf
    · exact stringsClash_sound hg hf
  · dsimp only at h
    have hn := numsOf_ok hf
    have hi := intsOf_ok hn hf
    have h1 : FlatHolds (valOf i θ) _ := flat_holds
      (andAll_of (fs := fs.map (factFm (numsOf fs) (intsOf (numsOf fs) fs))) fun g hg => by
        obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hg
        exact factFm_holds hn hi (hf f hfm))
    have hints : IntsOk i θ _ := fun x hx => (List.mem_append.mp hx).elim (h1.ints x) (hi x)
    exact dpll_refuted (val := valOf i θ) _ h
      ⟨fun x hx => hints x (List.mem_eraseDups.mp hx),
        fun c hc => (List.mem_append.mp (List.mem_eraseDups.mp hc)).elim
          (productCons_holds hn hints h1.cons hf c) (h1.cons c), h1.ors⟩

end Sabrina.OWL2.SWRL
