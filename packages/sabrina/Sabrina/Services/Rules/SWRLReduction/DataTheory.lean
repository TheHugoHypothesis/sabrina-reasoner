import Sabrina.Services.Rules.SWRLReduction.LinearArith
import Sabrina.Services.Rules.SWRLReduction.OpenSearch

/-!
# Constraints on data values that have no literal

The case search of `SymSearch` names a data value that is only known to exist by a data variable.
What it knows about such a value is a list of `Fact`s: ground SWRL literals over literals and data
variables. This file decides which lists of facts contradict each other.

* Arithmetic: comparisons, equalities, linear built-ins and integer ranges become linear
  constraints (`factFm`), refuted by `Linear.refute` with a split on each disjunction (`dpll`).
* Ranges: the ranges a value is in and out of are refuted together by `samplePartition`, which is
  complete for the exact ranges.
* Facts without variables are evaluated.

`theoryClosed_sound`: a closed list of facts holds in no interpretation, for no values. `solveVals`
looks for values that satisfy the facts and is not trusted.
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Linear

/-! ## 1. Facts -/

/-- What a case knows, over literals and data variables. -/
inductive Fact where
  | pos (a : SWRLAtom)
  | neg (a : SWRLAtom)
  /-- Every `p`-value of `x` that is in all the ranges `rs` is one of `ts`. -/
  | only (p : IRI) (x : Individual) (rs : List DataRange) (ts : List DArg)
  /-- The built-in has no output on `args`. -/
  | undef (b : IRI) (args : List DArg)
  /-- Whether `t` is a rational number. -/
  | num (t : DArg) (b : Bool)
  deriving DecidableEq, Repr

variable (i : Interpretation datatypeMap) (θ : IRI → i.Data)

/-- Facts have no individual variables; this reads any that occur. -/
def baseI : IRI → i.Object := fun v => i.individuals (.named v)

def IsNum (y : i.Data) : Prop := ∃ q, y = i.embedValue (.number q)

def Fact.Holds : Fact → Prop
  | .pos a => atomHolds stdBuiltinSem i (baseI i) θ a
  | .neg a => ¬ atomHolds stdBuiltinSem i (baseI i) θ a
  | .only p x rs ts => ∀ y, i.dataProperties p (i.individuals x) y → (∀ r ∈ rs, dataHolds i y r) →
    ∃ t ∈ ts, y = evalDArg i θ t
  | .undef b args => ∀ y, ¬ stdBuiltinSem i b (y :: args.map (evalDArg i θ))
  | .num t b => IsNum i (evalDArg i θ t) ↔ b = true

/-! ## 2. Numbers -/

open Classical in
/-- The number a data element is, `0` when it is none. -/
noncomputable def numOf (y : i.Data) : Rat :=
  if h : IsNum i y then h.choose else 0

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

noncomputable def valOf : IRI → Rat := fun v => numOf i (θ v)

/-- The variables `nums` denote numbers. -/
def NumsOk (nums : List IRI) : Prop := ∀ v ∈ nums, IsNum i (θ v)

/-- The variables `ints` denote integers. -/
def IntsOk (ints : List IRI) : Prop := ∀ v ∈ ints, (valOf i θ v).den = 1

/-- A term as a linear form, when it is known to be a number. -/
def linOf (nums : List IRI) : DArg → Option Lin
  | .var v => if nums.contains v then some (Lin.var v) else none
  | .lit l => match decodeLiteral l with
    | some (.number q) => some (Lin.const q)
    | _ => none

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

/-! ## 3. Formulas over linear constraints -/

inductive Fm where
  | tt
  | ff
  | con (c : Con)
  | int (x : IRI)
  | and (a b : Fm)
  | or (a b : Fm)
  deriving Repr

def Fm.Holds (val : IRI → Rat) : Fm → Prop
  | .tt => True
  | .ff => False
  | .con c => c.Holds val
  | .int x => (val x).den = 1
  | .and a b => a.Holds val ∧ b.Holds val
  | .or a b => a.Holds val ∨ b.Holds val

def ltF (a b : Lin) : Fm := .con ⟨a.sub b, true⟩
def leF (a b : Lin) : Fm := .con ⟨a.sub b, false⟩
def eqF (a b : Lin) : Fm := .and (leF a b) (leF b a)
def neF (a b : Lin) : Fm := .or (ltF a b) (ltF b a)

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

def orAll : List Fm → Fm
  | [] => .ff
  | [f] => f
  | f :: fs => .or f (orAll fs)

theorem orAll_of_mem {val : IRI → Rat} {f : Fm} (h : f.Holds val) :
    ∀ {fs : List Fm}, f ∈ fs → (orAll fs).Holds val
  | [_], hm => List.mem_singleton.mp hm ▸ h
  | g :: g' :: fs, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .inl h
    · exact .inr (orAll_of_mem h hm)

def andAll : List Fm → Fm
  | [] => .tt
  | f :: fs => .and f (andAll fs)

theorem andAll_of {val : IRI → Rat} : ∀ {fs : List Fm}, (∀ f ∈ fs, f.Holds val) →
    (andAll fs).Holds val
  | [], _ => trivial
  | f :: _, h => ⟨h f (List.mem_cons_self ..), andAll_of fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

/-! ## 4. The linear content of a fact -/

/-- The value of an arithmetic built-in on linear inputs, when it is linear. -/
def arithOut (b : IRI) (Ls : List Lin) : Option Lin :=
  if b = swrlb "add" then
    match Ls with
    | [] => none
    | L :: Ls => some (Ls.foldl Lin.add L)
  else if b = swrlb "subtract" then
    match Ls with
    | [x, y] => some (x.sub y)
    | _ => none
  else if b = swrlb "multiply" then
    match Ls with
    | [] => none
    | L :: Ls => Ls.foldlM (fun acc y =>
        if acc.coef.isEmpty then some (y.scale acc.k)
        else if y.coef.isEmpty then some (acc.scale y.k) else none) L
  else if b = swrlb "divide" then
    match Ls with
    | [x, y] => if y.coef.isEmpty ∧ y.k ≠ 0 then some (x.scale (1 / y.k)) else none
    | _ => none
  else if b = swrlb "unaryPlus" then
    match Ls with
    | [x] => some x
    | _ => none
  else if b = swrlb "unaryMinus" then
    match Ls with
    | [x] => some (x.scale (-1))
    | _ => none
  else none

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

def orderBuiltins : List IRI :=
  [swrlb "lessThan", swrlb "lessThanOrEqual", swrlb "greaterThan", swrlb "greaterThanOrEqual"]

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

/-- The variables a fact shows to be numbers, given the numbers `nums`. -/
def numStep (nums : List IRI) : Fact → List IRI
  | .num (.var v) true => [v]
  | .pos (.dataRangeAtom a (.var v)) => if (extractIntAtomBounds a).isSome then [v] else []
  | .pos (.builtinAtom b args) =>
    if arithBuiltins.contains b then args.flatMap DArg.vars
    else if orderBuiltins.contains b then
      match args with
      | [x, y] =>
        if (linOf nums x).isSome then y.vars else if (linOf nums y).isSome then x.vars else []
      | _ => []
    else []
  | _ => []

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

/-- Collect with `step` over the facts, `n` times. -/
def collect (step : List IRI → Fact → List IRI) (fs : List Fact) : Nat → List IRI → List IRI
  | 0, acc => acc
  | n + 1, acc =>
    let acc' := fs.foldl (fun acc f => (step acc f).filter (fun v => !acc.contains v) ++ acc) acc
    if acc'.length == acc.length then acc else collect step fs n acc'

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

def numsOf (fs : List Fact) : List IRI := collect numStep fs (fs.length + 1) []

theorem numsOf_ok {fs : List Fact} (h : ∀ f ∈ fs, f.Holds i θ) : NumsOk i θ (numsOf fs) :=
  collect_ok (P := fun v => IsNum i (θ v)) (fun f hf _ ha => numStep_ok ha (h f hf)) _ _
    fun _ h => nomatch h

/-- The linear form an arithmetic fact makes `0`. -/
def linEq (nums : List IRI) : Fact → Option Lin
  | .pos (.builtinAtom b (o :: ins)) => do
    let o ← linOf nums o
    let Ls ← ins.mapM (linOf nums)
    let L ← arithOut b Ls
    pure (o.sub L)
  | _ => none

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

/-- Built-ins with an integer output. -/
def intOutBuiltins : List IRI :=
  [swrlb "ceiling", swrlb "floor", swrlb "round", swrlb "integerDivide", swrlb "mod"]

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

/-- One argument, an integer. -/
def isIntArg (nums ints : List IRI) : List DArg → Bool
  | [.var v] => nums.contains v && ints.contains v
  | _ => false

/-- The variables a fact shows to be integers, given the integers `ints`. -/
def intStep (nums ints : List IRI) (f : Fact) : List IRI :=
  (match f with
    | .pos (.dataRangeAtom a (.var v)) => if (extractIntAtomBounds a).isSome then [v] else []
    | .pos (.builtinAtom b (.var v :: ins)) =>
      if intOutBuiltins.contains b || b == swrlb "abs" && isIntArg nums ints ins then [v] else []
    | _ => []) ++
  match linEq nums f with
  | none => []
  | some E => E.coef.filterMap fun (x, c) =>
    let R := E.add ((Lin.var x).scale (-c))
    if (c = 1 ∨ c = -1) ∧ R.k.den = 1 ∧
      R.coef.all (fun p => p.2.den == 1 && ints.contains p.1) then some x else none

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

/-- The facts that state a product `o = x · y`. -/
def product? : Fact → Option (DArg × DArg × DArg)
  | .pos (.builtinAtom b [o, x, y]) =>
    if b = swrlb "multiply" then some (o, x, y)
    else if b = swrlb "divide" then some (x, o, y) else none
  | _ => none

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

/-- The product of two integers is an integer. -/
def intMul (ints : List IRI) (f : Fact) : List IRI :=
  match product? f with
  | some (.var v, .var x, .var y) => if ints.contains x && ints.contains y then [v] else []
  | _ => []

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

def intsOf (nums : List IRI) (fs : List Fact) : List IRI :=
  collect (fun ints f => intStep nums ints f ++ intMul ints f) fs (fs.length + 1) []

theorem intsOf_ok {nums : List IRI} (hn : NumsOk i θ nums) {fs : List Fact}
    (h : ∀ f ∈ fs, f.Holds i θ) : IntsOk i θ (intsOf nums fs) :=
  collect_ok (P := fun v => (valOf i θ v).den = 1) (fun f hf _ ha v hv =>
      (List.mem_append.mp hv).elim (intStep_ok hn ha (h f hf) v) (intMul_ok ha (h f hf) v)) _ _
    fun _ h => nomatch h

/-! ## 6. The constraint a fact gives -/

/-- `L` lies within the bounds. -/
def boundsF (L : Lin) (b : IntegerBounds) : Fm :=
  .and (match b.lower with | some z => leF (Lin.const z) L | none => .tt)
    (match b.upper with | some z => leF L (Lin.const z) | none => .tt)

/-- The integer `L` lies outside the bounds. -/
def outsideF (L : Lin) (b : IntegerBounds) : Fm :=
  .or (match b.lower with | some z => ltF L (Lin.const z) | none => .ff)
    (match b.upper with | some z => ltF (Lin.const z) L | none => .ff)

def valueNumber? : Value → Option Rat
  | .number q => some q
  | _ => none

/-- Exact datatypes without numbers. -/
def nonNumeric : List IRI :=
  [xsd "boolean", xsd "string", xsd "anyURI", rdf "XMLLiteral", xsd "hexBinary",
   xsd "base64Binary", xsd "double", xsd "float"]

/-- The constraint on a number `v` in the range `a`. -/
def rangePos (a : DataRange) (v : IRI) : Fm :=
  match extractIntAtomBounds a with
  | some b => .and (.int v) (boundsF (Lin.var v) b)
  | none =>
    match a with
    | .oneOf ls => match decodeLiteralsList ls with
      | some vs => orAll ((vs.filterMap valueNumber?).map fun q => eqF (Lin.var v) (Lin.const q))
      | none => .tt
    | .datatype t => if nonNumeric.contains t then .ff else .tt
    | _ => .tt

/-- The constraint on a number `v` outside the range `a`. -/
def rangeNeg (ints : List IRI) (a : DataRange) (v : IRI) : Fm :=
  match extractIntAtomBounds a with
  | some b => if ints.contains v then outsideF (Lin.var v) b else .tt
  | none =>
    match a with
    | .oneOf ls => match decodeLiteralsList ls with
      | some vs => andAll ((vs.filterMap valueNumber?).map fun q => neF (Lin.var v) (Lin.const q))
      | none => .tt
    | _ => .tt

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

/-- A comparison of two linear terms. -/
def cmpF (b : IRI) (x y : Lin) : Option Fm :=
  if b = swrlb "lessThan" then some (ltF x y)
  else if b = swrlb "lessThanOrEqual" then some (leF x y)
  else if b = swrlb "greaterThan" then some (ltF y x)
  else if b = swrlb "greaterThanOrEqual" then some (leF y x)
  else if b = swrlb "equal" then some (eqF x y)
  else if b = swrlb "notEqual" then some (neF x y)
  else none

/-- The negation of a comparison. -/
def notCmpF (b : IRI) (x y : Lin) : Option Fm :=
  if b = swrlb "lessThan" then some (leF y x)
  else if b = swrlb "lessThanOrEqual" then some (ltF y x)
  else if b = swrlb "greaterThan" then some (leF x y)
  else if b = swrlb "greaterThanOrEqual" then some (ltF x y)
  else if b = swrlb "equal" then some (neF x y)
  else if b = swrlb "notEqual" then some (eqF x y)
  else none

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

/-- Rounding and absolute value, which are not linear. -/
def specialF (b : IRI) (o x : Lin) : Option Fm :=
  if b = swrlb "floor" then some (.and (leF o x) (ltF x (o.add (Lin.const 1))))
  else if b = swrlb "ceiling" then some (.and (leF x o) (ltF o (x.add (Lin.const 1))))
  else if b = swrlb "abs" then
    some (.or (.and (leF (Lin.const 0) x) (eqF o x)) (.and (ltF x (Lin.const 0)) (eqF o (x.scale (-1)))))
  else none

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

/-- The constraint a positive built-in atom gives. -/
def builtinPos (nums : List IRI) (b : IRI) (args : List DArg) : Fm :=
  match args with
  | [] => .tt
  | o :: ins =>
    match linOf nums o, ins.mapM (linOf nums) with
    | some O, some Ls =>
      match arithOut b Ls with
      | some L => eqF O L
      | none => match Ls with
        | [L] => ((cmpF b O L).orElse fun _ => specialF b O L).getD .tt
        | _ => .tt
    | _, _ => .tt

/-- The constraint a negated built-in atom gives. -/
def builtinNeg (nums : List IRI) (b : IRI) (args : List DArg) : Fm :=
  match args with
  | [] => .tt
  | o :: ins =>
    match linOf nums o, ins.mapM (linOf nums) with
    | some O, some Ls =>
      match arithOut b Ls with
      | some L => neF O L
      | none => match Ls with
        | [L] => (notCmpF b O L).getD .tt
        | _ => .tt
    | _, _ => .tt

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

/-- The constraint of a built-in without an output on numbers. -/
def undefF (nums : List IRI) (b : IRI) (args : List DArg) : Fm :=
  match args.mapM (linOf nums) with
  | none => .tt
  | some Ls =>
    if (arithOut b Ls).isSome then .ff
    else match Ls with
      | [x, y] => if b = swrlb "divide" then eqF y (Lin.const 0)
          else if b = swrlb "multiply" then .ff else .tt
      | [_] => if b = swrlb "floor" ∨ b = swrlb "ceiling" ∨ b = swrlb "abs" ∨ b = swrlb "round" then .ff
          else .tt
      | _ :: _ :: _ :: _ => if b = swrlb "multiply" then .ff else .tt
      | [] => .tt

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

/-- The constraint a fact gives. -/
def factFm (nums ints : List IRI) : Fact → Fm
  | .pos (.dataRangeAtom a (.var v)) => if nums.contains v then rangePos a v else .tt
  | .neg (.dataRangeAtom a (.var v)) => if nums.contains v then rangeNeg ints a v else .tt
  | .pos (.builtinAtom b args) => builtinPos nums b args
  | .neg (.builtinAtom b args) => builtinNeg nums b args
  | .undef b args => undefF nums b args
  | .num t false => if (linOf nums t).isSome then .ff else .tt
  | _ => .tt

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

/-! ## 7. Refuting formulas -/

/-- The parts of a formula outside its disjunctions. -/
def flat : Fm → List IRI × List Con × List (Fm × Fm)
  | .tt => ([], [], [])
  | .ff => ([], [⟨Lin.const 1, false⟩], [])
  | .con c => ([], [c], [])
  | .int x => ([x], [], [])
  | .and a b =>
    let (i1, c1, o1) := flat a
    let (i2, c2, o2) := flat b
    (i1 ++ i2, c1 ++ c2, o1 ++ o2)
  | .or a b => ([], [], [(a, b)])

structure FlatHolds (val : IRI → Rat) (p : List IRI × List Con × List (Fm × Fm)) : Prop where
  ints : ∀ x ∈ p.1, (val x).den = 1
  cons : ∀ c ∈ p.2.1, c.Holds val
  ors : ∀ o ∈ p.2.2, o.1.Holds val ∨ o.2.Holds val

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

/-- Whether an assignment satisfies a formula. -/
def Fm.check (val : IRI → Rat) : Fm → Bool
  | .tt => true
  | .ff => false
  | .con c => if c.strict then decide (c.lin.eval val < 0) else decide (c.lin.eval val ≤ 0)
  | .int x => (val x).den == 1
  | .and a b => a.check val && b.check val
  | .or a b => a.check val || b.check val

def Fm.ors : Fm → Nat
  | .and a b => a.ors + b.ors
  | .or a b => a.ors + b.ors + 1
  | _ => 0

inductive TheoryResult where
  | refuted
  | solved (asg : List (IRI × Rat))
  | unknown
  deriving Repr

/-- Refute the constraints with a case split on the disjunctions, or find a solution. The
    disjunction split on is one the solution of the other constraints violates. -/
def dpll (find : List IRI → List Con → Option (List (IRI × Rat))) :
    Nat → List IRI → List Con → List (Fm × Fm) → TheoryResult
  | n, ints, cs, ors =>
    if refute ints cs then .refuted else
    let sol := find ints cs
    let bad := fun (o : Fm × Fm) => match sol with
      | some asg => !(Fm.or o.1 o.2).check fun x => (asg.lookup x).getD 0
      | none => true
    match n, ors.find? bad with
    | _, none => match sol with
      | some asg => .solved asg
      | none => .unknown
    | 0, some _ => .unknown
    | n + 1, some (a, b) =>
      let rest := ors.eraseP bad
      let side := fun (f : Fm) =>
        let (i1, c1, o1) := flat f
        dpll find n (i1 ++ ints) (c1 ++ cs) (o1 ++ rest)
      match side a with
      | .refuted => side b
      | .solved asg => .solved asg
      | .unknown => match side b with
        | .solved asg => .solved asg
        | _ => .unknown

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

/-! ## 8. Contradictory facts -/

/-- The value of a literal; a variable has none. -/
def litVal : DArg → Option Value
  | .lit l => decodeLiteral l
  | .var _ => none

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

def sameArgs : List DArg → Bool
  | [x, y] => x == y
  | _ => false

/-- Whether a fact is false whatever its variables are. -/
def groundFalse : Fact → Bool
  | .pos (.dataRangeAtom a t) => a.isSROIQD && ((litVal t).map (evalDataRange a)) == some false
  | .neg (.dataRangeAtom a t) => a.isSROIQD && ((litVal t).map (evalDataRange a)) == some true
  | .pos (.builtinAtom b args) =>
    (b == swrlb "notEqual" && sameArgs args) ||
      ((args.mapM litVal).map (evalBuiltinRel b)) == some false
  | .neg (.builtinAtom b args) =>
    (b == swrlb "equal" && sameArgs args) ||
      ((args.mapM litVal).map (evalBuiltinRel b)) == some true
  | .undef b args => !isPredicateBuiltin b &&
      ((args.mapM litVal).map fun vs => (evalBuiltinOutput? b vs).isSome) == some true
  | .num t b => ((litVal t).map fun v => (valueNumber? v).isSome) == some !b
  | _ => false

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

/-- The ranges `v` is in, and those it is out of. -/
def posRanges (fs : List Fact) (v : IRI) : List DataRange := fs.filterMap fun
  | .pos (.dataRangeAtom a (.var w)) => if w = v then some a else none
  | _ => none

def negRanges (fs : List Fact) (v : IRI) : List DataRange := fs.filterMap fun
  | .neg (.dataRangeAtom a (.var w)) => if w = v then some a else none
  | _ => none

/-- No value is in and out of the ranges `v` is in and out of. -/
def rangesEmpty (fs : List Fact) (v : IRI) : Bool :=
  let pos := posRanges fs v
  let neg := negRanges fs v
  pos.all isExactAtomicDataRange && neg.all isExactAtomicDataRange &&
    (samplePartition 1 pos neg).isEmpty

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

def Fact.args : Fact → List DArg
  | .pos (.dataRangeAtom _ t) | .neg (.dataRangeAtom _ t)
  | .pos (.dataPropertyAtom _ _ t) | .neg (.dataPropertyAtom _ _ t) | .num t _ => [t]
  | .pos (.builtinAtom _ ts) | .neg (.builtinAtom _ ts) | .only _ _ _ ts | .undef _ ts => ts
  | _ => []

def Fact.vars (f : Fact) : List IRI := f.args.flatMap DArg.vars

def factVars (fs : List Fact) : List IRI := (fs.flatMap Fact.vars).eraseDups

/-! ### Products -/

/-- A bound on the variable `v`: `v - a ≥ 0`, or `v - a ≤ 0` when `up`. -/
def varBound (v : IRI) (c : Con) : Option (Rat × Bool) :=
  match c.lin.coef with
  | [(w, k)] => if w = v ∧ k ≠ 0 then some (-c.lin.k / k, decide (0 < k)) else none
  | _ => none

/-- What the bounds `(a, u)` of `x` and `(b, u')` of `y` say about `o = x · y`: the product of
    `x - a` and `y - b` has a known sign. -/
def boundProduct (O X Y : Lin) (p q : Rat × Bool) : Con :=
  let l := ((O.sub (Y.scale p.1)).sub (X.scale q.1)).add (Lin.const (p.1 * q.1))
  ⟨if p.2 = q.2 then l.scale (-1) else l, false⟩

/-- Linear consequences of the products among the facts, for bounds in `cs`. A square is not
    negative. -/
def productCons (nums ints : List IRI) (cs : List Con) (fs : List Fact) : List Con :=
  let cs := cs.map (tighten ints)
  fs.flatMap fun f => match product? f with
    | some (o, .var x, .var y) =>
      match linOf nums o with
      | some O => if nums.contains x && nums.contains y then
          (if x = y then [⟨O.scale (-1), false⟩] else []) ++ (cs.filterMap (varBound x)).flatMap fun p => (cs.filterMap (varBound y)).map fun q =>
            boundProduct O (Lin.var x) (Lin.var y) p q
        else []
      | none => []
    | _ => []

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

/-! ### The order of strings

Finitely many strings are ordered like numbers: count the strings below each. -/

/-- The number of strings of `S` below `s`. -/
def rank (S : List String) (s : String) : Rat := (S.countP (fun t => decide (t < s)) : Nat)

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

open Classical in
/-- The string a data element is, `""` when it is none. -/
noncomputable def strOf (y : i.Data) : String :=
  if h : ∃ s, y = i.embedValue (.string s) then h.choose else ""

theorem strOf_string (s : String) : strOf (i.embedValue (.string s)) = s := by
  have h : ∃ s', i.embedValue (.string s) = i.embedValue (.string s') := ⟨s, rfl⟩
  unfold strOf
  rw [dite_eq_left h]
  have := i.embedValue_injective h.choose_spec
  injection this with this
  exact this.symm

/-- A term known to be a string, with the variable that stands for its rank. -/
def strKey (fs : List Fact) : DArg → Option IRI
  | .var v => if fs.contains (.pos (.dataRangeAtom (.datatype (xsd "string")) (.var v))) ∧
      v.toList.head? ≠ some '"' then some v else none
  | .lit l => match decodeLiteral l with
    | some (.plainLiteral s "") => some ("\"" ++ s)
    | _ => none

open Classical in
/-- The string a rank variable stands for. -/
noncomputable def keyStr (θ : IRI → i.Data) (k : IRI) : String :=
  if h : ∃ s, k = "\"" ++ s then h.choose else strOf (θ k)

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

/-- A comparison of two strings, as one of their ranks. -/
def strFm (fs : List Fact) : Fact → Fm
  | .pos (.builtinAtom b [x, y]) =>
    match strKey fs x, strKey fs y with
    | some j, some k => (cmpF b (Lin.var j) (Lin.var k)).getD .tt
    | _, _ => .tt
  | .neg (.builtinAtom b [x, y]) =>
    match strKey fs x, strKey fs y with
    | some j, some k => (notCmpF b (Lin.var j) (Lin.var k)).getD .tt
    | _, _ => .tt
  | _ => .tt

/-- The strings the literals of the facts denote. -/
def strLits (fs : List Fact) : List (DArg × String) := ((fs.flatMap Fact.args).filterMap fun t =>
  match t with
  | .lit l => match decodeLiteral l with
    | some (.plainLiteral s "") => some (t, s)
    | _ => none
  | .var _ => none).eraseDups

/-- The order of the string literals among themselves, as facts. -/
def litOrder (fs : List Fact) : List Fact :=
  (strLits fs).flatMap fun p => (strLits fs).filterMap fun q =>
    if groundFalse (.neg (.builtinAtom (swrlb "lessThan") [p.1, q.1])) then
      some (.pos (.builtinAtom (swrlb "lessThan") [p.1, q.1])) else none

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

/-- Whether the order of the strings refutes the facts. -/
def stringsClash (fs : List Fact) : Bool :=
  if fs.any (fun f => match strFm fs f with | .tt => false | _ => true) then
    let fm := andAll ((litOrder fs ++ fs).map (strFm fs))
    let (i1, c1, o1) := flat fm
    match dpll (solve (fun _ => none) fun _ _ => true) fm.ors i1 c1.eraseDups o1 with
    | .refuted => true
    | _ => false
  else false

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

/-- Refute the facts by their data values alone, or find numbers for the numeric variables. -/
def theory (hint : IRI → Option Rat) (good : IRI → Rat → Bool) (fs : List Fact) : TheoryResult :=
  if fs.any groundFalse ||
      fs.any (fun | .pos a => fs.contains (.neg a) | _ => false) ||
      (factVars fs).any (rangesEmpty fs) || stringsClash fs then .refuted
  else
    let nums := numsOf fs
    let ints := intsOf nums fs
    let fm := andAll (fs.map (factFm nums ints))
    let (i1, c1, o1) := flat fm
    let products := productCons nums (i1 ++ ints) c1 fs
    dpll (solve hint good) fm.ors (i1 ++ ints).eraseDups (products ++ c1).eraseDups o1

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

/-! ## 9. Values for the variables (not trusted) -/

/-- Whether a fact on data values holds under `env`; `none` for other facts and open terms. -/
def factCheck (env : List (IRI × Value)) : Fact → Option Bool
  | .pos (.dataRangeAtom a t) => (DataModelCheck.resolveDArg env t).map (evalDataRange a)
  | .neg (.dataRangeAtom a t) => (DataModelCheck.resolveDArg env t).map fun v => !evalDataRange a v
  | .pos (.builtinAtom b ts) => (ts.mapM (DataModelCheck.resolveDArg env)).map (evalBuiltinRel b)
  | .neg (.builtinAtom b ts) =>
    (ts.mapM (DataModelCheck.resolveDArg env)).map fun vs => !evalBuiltinRel b vs
  | .undef b ts =>
    (ts.mapM (DataModelCheck.resolveDArg env)).map fun vs => (evalBuiltinOutput? b vs).isNone
  | .num t b => (DataModelCheck.resolveDArg env t).map fun v => (valueNumber? v).isSome == b
  | _ => none

/-- Assign the variables one by one, keeping the facts that become closed; `n` bounds the
    values tried. -/
def assign (fs : List Fact) (cands : List (IRI × Value) → IRI → List Value) :
    List IRI → List (IRI × Value) → Nat → Option (List (IRI × Value)) × Nat
  | [], env, n => (some env, n)
  | v :: vs, env, n =>
    let own := fs.filter fun f => f.vars.contains v
    (cands env v).foldl (fun acc c =>
      match acc with
      | (some e, n) => (some e, n)
      | (none, 0) => (none, 0)
      | (none, n + 1) =>
        let env' := (v, c) :: env
        if (DataModelCheck.valueToLiteralChecked? c).isSome &&
            own.all (fun f => factCheck env' f != some false) then assign fs cands vs env' n
        else (none, n)) (none, n)

/-- Values for the variables `vs` that satisfy the facts, near the `hints`. `pool`: values worth
    trying. -/
def solveVals (fs : List Fact) (vs : List IRI) (hints : List (IRI × Value)) (pool : List Value) :
    TheoryResult × Option (List (IRI × Value)) :=
  let hint := fun v => (hints.lookup v).bind valueNumber?
  let good := fun v (q : Rat) => fs.all fun f => match f with
    | .pos (.dataRangeAtom _ (.var w)) | .neg (.dataRangeAtom _ (.var w)) =>
      w != v || factCheck [(v, .number q)] f != some false
    | _ => true
  let res := theory hint good fs
  match res with
  | .refuted => (res, none)
  | _ =>
    let asg := match res with | .solved a => a | _ => []
    let outs := fs.filterMap fun f => match f with
      | .pos (.builtinAtom b (.var v :: ins)) => if isFunctionalBuiltin b then some (v, b, ins) else none
      | _ => none
    let k := vs.length + 2
    let cands := fun (env : List (IRI × Value)) (v : IRI) =>
      let computed := outs.filterMap fun (w, b, ins) =>
        if w = v then (ins.mapM (DataModelCheck.resolveDArg env)).bind (evalBuiltinOutput? b) else none
      (computed ++ (asg.lookup v).toList.map Value.number ++ (hints.lookup v).toList ++
        samplePartition k ((posRanges fs v).filter isExactAtomicDataRange)
          ((negRanges fs v).filter isExactAtomicDataRange) ++ pool ++
          ["m", "f", "t", "c", "w"].map Value.string).eraseDups
    let isOut := fun v => outs.any fun o => o.1 == v
    let numeric := fun v => (asg.lookup v).isSome
    let order := vs.filter numeric ++ vs.filter (fun v => !numeric v && !isOut v) ++
      vs.filter fun v => !numeric v && isOut v
    (res, (assign fs cands order [] 4096).1)

end Sabrina.OWL2.SWRL
