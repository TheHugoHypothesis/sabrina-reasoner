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

def orAll : List Fm → Fm
  | [] => .ff
  | [f] => f
  | f :: fs => .or f (orAll fs)

def andAll : List Fm → Fm
  | [] => .tt
  | f :: fs => .and f (andAll fs)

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

def orderBuiltins : List IRI :=
  [swrlb "lessThan", swrlb "lessThanOrEqual", swrlb "greaterThan", swrlb "greaterThanOrEqual"]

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

/-- Collect with `step` over the facts, `n` times. -/
def collect (step : List IRI → Fact → List IRI) (fs : List Fact) : Nat → List IRI → List IRI
  | 0, acc => acc
  | n + 1, acc =>
    let acc' := fs.foldl (fun acc f => (step acc f).filter (fun v => !acc.contains v) ++ acc) acc
    if acc'.length == acc.length then acc else collect step fs n acc'

def numsOf (fs : List Fact) : List IRI := collect numStep fs (fs.length + 1) []

/-- The linear form an arithmetic fact makes `0`. -/
def linEq (nums : List IRI) : Fact → Option Lin
  | .pos (.builtinAtom b (o :: ins)) => do
    let o ← linOf nums o
    let Ls ← ins.mapM (linOf nums)
    let L ← arithOut b Ls
    pure (o.sub L)
  | _ => none

/-- Built-ins with an integer output. -/
def intOutBuiltins : List IRI :=
  [swrlb "ceiling", swrlb "floor", swrlb "round", swrlb "integerDivide", swrlb "mod"]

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

/-- The facts that state a product `o = x · y`. -/
def product? : Fact → Option (DArg × DArg × DArg)
  | .pos (.builtinAtom b [o, x, y]) =>
    if b = swrlb "multiply" then some (o, x, y)
    else if b = swrlb "divide" then some (x, o, y) else none
  | _ => none

/-- The product of two integers is an integer. -/
def intMul (ints : List IRI) (f : Fact) : List IRI :=
  match product? f with
  | some (.var v, .var x, .var y) => if ints.contains x && ints.contains y then [v] else []
  | _ => []

def intsOf (nums : List IRI) (fs : List Fact) : List IRI :=
  collect (fun ints f => intStep nums ints f ++ intMul ints f) fs (fs.length + 1) []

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

/-- Rounding and absolute value, which are not linear. -/
def specialF (b : IRI) (o x : Lin) : Option Fm :=
  if b = swrlb "floor" then some (.and (leF o x) (ltF x (o.add (Lin.const 1))))
  else if b = swrlb "ceiling" then some (.and (leF x o) (ltF o (x.add (Lin.const 1))))
  else if b = swrlb "abs" then
    some (.or (.and (leF (Lin.const 0) x) (eqF o x)) (.and (ltF x (Lin.const 0)) (eqF o (x.scale (-1)))))
  else none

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

/-- The constraint a fact gives. -/
def factFm (nums ints : List IRI) : Fact → Fm
  | .pos (.dataRangeAtom a (.var v)) => if nums.contains v then rangePos a v else .tt
  | .neg (.dataRangeAtom a (.var v)) => if nums.contains v then rangeNeg ints a v else .tt
  | .pos (.builtinAtom b args) => builtinPos nums b args
  | .neg (.builtinAtom b args) => builtinNeg nums b args
  | .undef b args => undefF nums b args
  | .num t false => if (linOf nums t).isSome then .ff else .tt
  | _ => .tt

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

/-! ## 8. Contradictory facts -/

/-- The value of a literal; a variable has none. -/
def litVal : DArg → Option Value
  | .lit l => decodeLiteral l
  | .var _ => none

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

/-! ### The order of strings

Finitely many strings are ordered like numbers: count the strings below each. -/

/-- The number of strings of `S` below `s`. -/
def rank (S : List String) (s : String) : Rat := (S.countP (fun t => decide (t < s)) : Nat)

open Classical in
/-- The string a data element is, `""` when it is none. -/
noncomputable def strOf (y : i.Data) : String :=
  if h : ∃ s, y = i.embedValue (.string s) then h.choose else ""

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

/-- Whether the order of the strings refutes the facts. -/
def stringsClash (fs : List Fact) : Bool :=
  if fs.any (fun f => match strFm fs f with | .tt => false | _ => true) then
    let fm := andAll ((litOrder fs ++ fs).map (strFm fs))
    let (i1, c1, o1) := flat fm
    match dpll (solve (fun _ => none) fun _ _ => true) fm.ors i1 c1.eraseDups o1 with
    | .refuted => true
    | _ => false
  else false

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
