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

def Lin.scale (a : Rat) (l : Lin) : Lin :=
  ⟨if a = 0 then [] else l.coef.map fun p => (p.1, a * p.2), a * l.k⟩

def Lin.add (a b : Lin) : Lin :=
  ⟨a.coef.foldr (fun p acc => addTerm p.1 p.2 acc) b.coef, a.k + b.k⟩

def Lin.const (q : Rat) : Lin := ⟨[], q⟩

def Lin.var (x : IRI) : Lin := ⟨[(x, 1)], 0⟩

def Lin.sub (a b : Lin) : Lin := a.add (b.scale (-1))

@[simp] theorem Lin.eval_const (val : IRI → Rat) (q : Rat) : (const q).eval val = q := by
  simp [const, eval, evalCoef, Rat.zero_add]

@[simp] theorem Lin.eval_var (val : IRI → Rat) (x : IRI) : (var x).eval val = val x := by
  simp [var, eval, evalCoef, Rat.add_zero]

/-- `lin ≤ 0`, or `lin < 0` when `strict`. -/
structure Con where
  lin : Lin
  strict : Bool
  deriving DecidableEq, Repr, Inhabited

def Con.Holds (val : IRI → Rat) (c : Con) : Prop :=
  if c.strict then c.lin.eval val < 0 else c.lin.eval val ≤ 0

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

/-! ## Elimination -/

def coefOf (x : IRI) (c : Con) : Rat := (c.lin.coef.lookup x).getD 0

/-- `a` and `b` scaled by positive factors and added. -/
def combine (α β : Rat) (a b : Con) : Con :=
  ⟨(a.lin.scale α).add (b.lin.scale β), a.strict || b.strict⟩

/-- The constraints without `x`: those that do not mention it and all resolvents. -/
def eliminate (ints : List IRI) (x : IRI) (cs : List Con) : List Con :=
  let ups := cs.filter fun c => decide (0 < coefOf x c)
  let lows := cs.filter fun c => decide (coefOf x c < 0)
  let rest := cs.filter fun c => decide (coefOf x c = 0)
  (rest ++ ups.flatMap fun a => lows.map fun b =>
    tighten ints (combine (-coefOf x b) (coefOf x a) a b)).eraseDups

/-- A constraint without variables that is false. -/
def Con.absurd (c : Con) : Bool :=
  c.lin.coef.isEmpty && (if c.strict then decide (0 ≤ c.lin.k) else decide (0 < c.lin.k))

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

def refute (ints : List IRI) (cs : List Con) : Bool :=
  (run ints (conVars cs).length (cs.map (tighten ints)) []).1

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
