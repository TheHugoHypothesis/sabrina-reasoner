import Sabrina.Semantics.Rules.SWRL

/-!
W3C SWRL built-ins (`swrlb:*`):
1. Exact value-level relational evaluator (`evalBuiltinRel`) and deterministic functional
   evaluator (`evalBuiltinOutput?`) over `Datatypes.Value`.
2. Direct-semantics built-in interpretations for both `datatypeMap` (`stdBuiltinSem`)
   and Dedekind-cut `realDatatypeMap` (`realBuiltinSem`), agreeing with OWL 2 order
   and regex facets across all values (including irrational cuts).
3. Kernel-verified open-world facet lowering (`builtinToDataRange?`) for comparison,
   equality, `swrlb:matches`, and `swrlb:stringLength` atoms against constant literals.
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-! ### 1. Exact Value-Level Comparisons and Arithmetic -/

def valueLt : Value → Value → Bool
  | .number a, .number b => decide (a < b)
  | .float a, .float b => FloatVal.lt a b
  | .double a, .double b => FloatVal.lt a b
  | .dateTime a, .dateTime b => DateTimeVal.lt a b
  | .plainLiteral a la, .plainLiteral b lb => la == lb && decide (a < b)
  | .anyURI a, .anyURI b => decide (a < b)
  | _, _ => false

def valueLe : Value → Value → Bool
  | .number a, .number b => decide (a ≤ b)
  | .float a, .float b => FloatVal.le a b
  | .double a, .double b => FloatVal.le a b
  | .dateTime a, .dateTime b => DateTimeVal.le a b
  | .plainLiteral a la, .plainLiteral b lb => la == lb && decide (a ≤ b)
  | .anyURI a, .anyURI b => decide (a ≤ b)
  | _, _ => false

private def extractRats : List Value → Option (List Rat)
  | [] => some []
  | .number q :: rest => (extractRats rest).map (q :: ·)
  | _ => none

private def extractInt? : Value → Option Int
  | .number q => if q.den == 1 then some q.num else none
  | _ => none

private def extractString? : Value → Option String
  | .plainLiteral s "" => some s
  | _ => none

private def extractStrings : List Value → Option (List String)
  | [] => some []
  | .plainLiteral s "" :: rest => (extractStrings rest).map (s :: ·)
  | _ => none

private def substringOneBased (s : String) (startPos : Int) (len? : Option Int) : String :=
  let cs := s.toList
  let startIdx : Nat := if startPos ≤ 1 then 0 else (startPos - 1).toNat
  let dropped := cs.drop startIdx
  match len? with
  | none => String.ofList dropped
  | some l =>
    if l ≤ 0 then ""
    else String.ofList (dropped.take l.toNat)

private def containsSubstring (haystack needle : String) : Bool :=
  if needle.isEmpty then true
  else
    let hs := haystack.toList
    let ns := needle.toList
    let nLen := ns.length
    let rec go : List Char → Bool
      | [] => false
      | c :: rest =>
        if (c :: rest).take nLen == ns then true
        else go rest
    go hs

private def roundHalfUp (q : Rat) : Int :=
  (q + mkRat 1 2).floor

private def nearestEven (q : Rat) : Int :=
  let lo := q.floor
  if q - Rat.ofInt lo == mkRat 1 2 && lo % 2 == 0 then lo else roundHalfUp q

private def signedPower (base : Rat) (exponent : Int) : Rat :=
  let power := base ^ exponent.natAbs
  if exponent < 0 then 1 / power else power

private def exactNthRoot (n k : Nat) : Option Nat := Id.run do
  if n ≤ 1 || k == 1 then return some n
  if k == 0 || k > n.log2 then return none
  let mut lo := 1
  let mut hi := n
  for _ in [:n.log2 + 2] do
    if lo > hi then return none
    let mid := (lo + hi) / 2
    let p := mid ^ k
    if p == n then return some mid
    if p < n then lo := mid + 1 else hi := mid - 1
  return none

private def exactPower (base exponent : Rat) : Option Rat := do
  if base == 0 && exponent.num < 0 then none
  else if exponent.den == 1 then some (signedPower base exponent.num)
  else if base.num < 0 && exponent.den % 2 == 0 then none
  else
    let n ← exactNthRoot base.num.natAbs exponent.den
    let d ← exactNthRoot base.den exponent.den
    let signed : Int := if base.num < 0 then -(Int.ofNat n) else Int.ofNat n
    return signedPower (mkRat signed d) exponent.num

private def roundHalfToEven (q : Rat) (precision : Int) : Rat :=
  let scale := signedPower 10 precision
  Rat.ofInt (nearestEven (q * scale)) / scale

private def normalizeSpace (s : String) : String :=
  let spaced := String.ofList (s.toList.map fun c =>
    if c == '\t' || c == '\n' || c == '\r' then ' ' else c)
  String.intercalate " " ((spaced.splitOn " ").filter fun w => !w.isEmpty)

private def translateChars (s sourceChars targetChars : String) : String :=
  let source := sourceChars.toList
  let replacement := targetChars.toList
  String.ofList (s.toList.filterMap fun c =>
    let idx := source.idxOf c
    if idx == source.length then some c else replacement[idx]?)

private def splitAtSubstring (needle : List Char) : List Char → List Char →
    Option (List Char × List Char)
  | [], acc => if needle.isEmpty then some (acc.reverse, []) else none
  | c :: rest, acc =>
    if (c :: rest).take needle.length == needle then
      some (acc.reverse, (c :: rest).drop needle.length)
    else splitAtSubstring needle rest (c :: acc)

/-- Ordered regex structure for replacement. The datatype matcher erases
    capture boundaries and is independent of alternation priority. -/
private inductive ReplacementPattern where
  | character (r : Regex)
  | sequence (parts : List ReplacementPattern)
  | choice (branches : List ReplacementPattern)
  | capture (index : Nat) (term : ReplacementPattern)
  | repeat (term : ReplacementPattern) (min : Nat) (max : Option Nat) (greedy : Bool)
  | start
  | finish
  | reference (index : Nat)

private structure ReplacementFrame where
  parts : List ReplacementPattern := []
  branches : List ReplacementPattern := []

private def ReplacementFrame.close (f : ReplacementFrame) : ReplacementPattern :=
  .choice ((.sequence f.parts.reverse :: f.branches).reverse)

private def regexDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def bracketToken : List Char → Nat → List Char → Option (List Char × List Char)
  | [], _, _ => none
  | '\\' :: c :: cs, depth, acc => bracketToken cs depth (c :: '\\' :: acc)
  | '[' :: cs, depth, acc => bracketToken cs (depth + 1) ('[' :: acc)
  | ']' :: cs, depth, acc =>
    if depth == 1 then some ((']' :: acc).reverse, cs) else bracketToken cs (depth - 1) (']' :: acc)
  | c :: cs, depth, acc => bracketToken cs depth (c :: acc)

private def replacementAtom : List Char → Option (ReplacementPattern × List Char)
  | '^' :: rest => some (.start, rest)
  | '$' :: rest => some (.finish, rest)
  | '[' :: rest => do
    let (tok, tail) ← bracketToken rest 1 ['[']
    return (.character (← parseCompleteRegex (String.ofList tok)), tail)
  | '\\' :: c :: rest =>
    if regexDigit c && c != '0' then
      let (digits, tail) := rest.span regexDigit
      (parseNatDigits (c :: digits)).map fun n => (.reference n, tail)
    else if (c == 'p' || c == 'P') && rest.head? == some '{' then do
      let (prop, tail) := (rest.drop 1).span (· != '}')
      let '}' :: tail := tail | none
      let tok := ['\\', c, '{'] ++ prop ++ ['}']
      return (.character (← parseCompleteRegex (String.ofList tok)), tail)
    else if c == '$' then some (.character (.pred (.interval '$' '$')), rest)
    else (parseCompleteRegex (String.ofList ['\\', c])).map fun r => (.character r, rest)
  | c :: rest => (parseCompleteRegex (String.singleton c)).map fun r => (.character r, rest)
  | [] => none

private def quantifyReplacement (p : ReplacementPattern) (rest : List Char) :
    Option (ReplacementPattern × List Char) := do
  let greedy (n : Nat) (m : Option Nat) : List Char → ReplacementPattern × List Char
    | '?' :: cs => (.repeat p n m false, cs)
    | cs => (.repeat p n m true, cs)
  match rest with
  | '*' :: cs => return greedy 0 none cs
  | '+' :: cs => return greedy 1 none cs
  | '?' :: cs => return greedy 0 (some 1) cs
  | '{' :: cs =>
    let (digits, delim) := cs.span regexDigit
    let lo ← parseNatDigits digits
    match delim with
    | '}' :: tail => return greedy lo (some lo) tail
    | ',' :: '}' :: tail => return greedy lo none tail
    | ',' :: bound =>
      let (digits, endToken) := bound.span regexDigit
      let hi ← parseNatDigits digits
      let '}' :: tail := endToken | none
      if lo ≤ hi then some (greedy lo (some hi) tail) else none
    | _ => none
  | _ => return (p, rest)

private def parseReplacementPattern : Nat → List Char → ReplacementFrame →
    List (Option Nat × ReplacementFrame) → Nat → Option (ReplacementPattern × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, chars, frame, parents, groups => do
    match chars with
    | [] => if parents.isEmpty then some (frame.close, groups) else none
    | '|' :: tail =>
      parseReplacementPattern fuel tail ⟨[], .sequence frame.parts.reverse :: frame.branches⟩ parents groups
    | '(' :: '?' :: ':' :: tail =>
      parseReplacementPattern fuel tail {} ((none, frame) :: parents) groups
    | '(' :: tail =>
      parseReplacementPattern fuel tail {} ((some (groups + 1), frame) :: parents) (groups + 1)
    | ')' :: tail =>
      let (group, outer) :: outers := parents | none
      let term := group.elim frame.close (fun i => .capture i frame.close)
      let (term, rest) ← quantifyReplacement term tail
      parseReplacementPattern fuel rest { outer with parts := term :: outer.parts } outers groups
    | _ =>
      let (term, tail) ← replacementAtom chars
      let (term, rest) ← quantifyReplacement term tail
      parseReplacementPattern fuel rest { frame with parts := term :: frame.parts } parents groups

private structure MatchPosition where
  rest : List Char
  offset : Nat
  captures : List (Nat × List Char) := []

private inductive ReplacementTask where
  | test (p : ReplacementPattern)
  | record (index : Nat) (start : MatchPosition)
  | continueRepeat (p : ReplacementPattern) (min : Nat) (max : Option Nat)
      (greedy : Bool) (offset : Nat)

private def matchReplacement : Nat → List ReplacementTask → MatchPosition →
    Except Unit (Option MatchPosition)
  | _, [], pos => .ok (some pos)
  | 0, _ :: _, _ => .error ()
  | fuel + 1, task :: todo, pos => do
    let run := matchReplacement fuel
    match task with
    | .record i start =>
      let matched := start.rest.take (pos.offset - start.offset)
      run todo { pos with captures := (i, matched) :: pos.captures }
    | .continueRepeat p lo hi greedy atOffset =>
      if atOffset == pos.offset && lo == 0 then run todo pos
      else run (.test (.repeat p lo hi greedy) :: todo) pos
    | .test (.character r) =>
      match pos.rest with
      | c :: rest =>
        if (r.deriv c).nullable then run todo { pos with rest, offset := pos.offset + 1 }
        else return none
      | [] => return none
    | .test (.start) => if pos.offset == 0 then run todo pos else return none
    | .test (.finish) => if pos.rest.isEmpty then run todo pos else return none
    | .test (.reference n) =>
      let some chars := pos.captures.lookup n | return none
      if pos.rest.take chars.length == chars then
        run todo { pos with rest := pos.rest.drop chars.length, offset := pos.offset + chars.length }
      else return none
    | .test (.sequence parts) => run (parts.map .test ++ todo) pos
    | .test (.choice branches) =>
      for part in branches do
        if let some matched ← run (.test part :: todo) pos then return some matched
      return none
    | .test (.capture n p) => run (.test p :: .record n pos :: todo) pos
    | .test (.repeat p lo hi greedy) =>
      if hi == some 0 then
        if lo == 0 then run todo pos else return none
      else
        let again := .test p :: .continueRepeat p (lo - 1) (hi.map (· - 1)) greedy pos.offset :: todo
        if lo > 0 then run again pos
        else if greedy then
          if let some found ← run again pos then return some found
          run todo pos
        else
          if let some found ← run todo pos then return some found
          run again pos

private def replacementText (captures : List (Nat × List Char)) :
    List Char → Option (List Char)
  | [] => some []
  | '\\' :: c :: cs =>
    if c == '\\' || c == '$' then (replacementText captures cs).map (c :: ·) else none
  | '$' :: digit :: cs =>
    if regexDigit digit then
      let n := digit.toNat - '0'.toNat
      (replacementText captures cs).map ((captures.lookup n).getD [] ++ ·)
    else none
  | ['$'] | ['\\'] => none
  | c :: cs => (replacementText captures cs).map (c :: ·)

private def replaceRegex (s pattern replacement : String) : Option String := do
  let (compiled, _) ← parseReplacementPattern (pattern.length + 1) pattern.toList {} [] 0
  let steps := 32 * (pattern.length + 1) * (s.length + 1) + 1024
  let isEmptyMatch ← (matchReplacement steps [.test compiled] ⟨[], 0, []⟩).toOption
  if isEmptyMatch.isSome || (replacementText [] replacement.toList).isNone then none
  else
    let rec go : Nat → MatchPosition → List Char → Option String
      | 0, pos, acc => some (String.ofList (acc.reverse ++ pos.rest))
      | fuel + 1, pos, acc => do
        let outcome ← (matchReplacement steps [.test compiled] pos).toOption
        match outcome with
        | some next =>
          if next.offset == pos.offset then none
          else
            let matched := pos.rest.take (next.offset - pos.offset)
            let text ← replacementText ((0, matched) :: next.captures) replacement.toList
            go fuel { next with captures := [] } (text.reverse ++ acc)
        | none =>
          match pos.rest with
          | [] => some (String.ofList acc.reverse)
          | c :: rest => go fuel { pos with rest, offset := pos.offset + 1 } (c :: acc)
    go (s.length + 1) ⟨s.toList, 0, []⟩ []

/-! ### 2. Deterministic Functional Built-in Evaluation (`arg0 = f(arg1, ...)`) -/

/-- Compute the deterministic output `arg0` of a functional `swrlb:*` built-in
    given its input arguments `inputs = args.tail`. -/
def evalBuiltinOutput? (b : IRI) (inputs : List Value) : Option Value :=
  if b == swrlb "add" then
    match extractRats inputs with
    | some (q :: qs) => some (.number (qs.foldl (· + ·) q))
    | _ => none
  else if b == swrlb "subtract" then
    match inputs with
    | [.number x, .number y] => some (.number (x - y))
    | _ => none
  else if b == swrlb "multiply" then
    match extractRats inputs with
    | some (q :: qs) => some (.number (qs.foldl (· * ·) q))
    | _ => none
  else if b == swrlb "divide" then
    match inputs with
    | [.number x, .number y] => if y == 0 then none else some (.number (x / y))
    | _ => none
  else if b == swrlb "integerDivide" then
    match inputs with
    | [vx, vy] =>
      match extractInt? vx, extractInt? vy with
      | some x, some y => if y == 0 then none else some (.integer (Int.tdiv x y))
      | _, _ => none
    | _ => none
  else if b == swrlb "mod" then
    match inputs with
    | [vx, vy] =>
      match extractInt? vx, extractInt? vy with
      | some x, some y => if y == 0 then none else some (.integer (Int.tmod x y))
      | _, _ => none
    | _ => none
  else if b == swrlb "unaryPlus" then
    match inputs with
    | [.number x] => some (.number x)
    | _ => none
  else if b == swrlb "unaryMinus" then
    match inputs with
    | [.number x] => some (.number (-x))
    | _ => none
  else if b == swrlb "abs" then
    match inputs with
    | [.number x] => some (.number (if x < 0 then -x else x))
    | _ => none
  else if b == swrlb "ceiling" then
    match inputs with
    | [.number x] => some (.integer x.ceil)
    | _ => none
  else if b == swrlb "floor" then
    match inputs with
    | [.number x] => some (.integer x.floor)
    | _ => none
  else if b == swrlb "round" then
    match inputs with
    | [.number x] => some (.integer (roundHalfUp x))
    | _ => none
  else if b == swrlb "pow" then
    match inputs with
    | [.number base, .number exponent] => (exactPower base exponent).map Value.number
    | _ => none
  else if b == swrlb "roundHalfToEven" then
    match inputs with
    | [.number q] => some (.number (roundHalfToEven q 0))
    | [.number q, precision] => (extractInt? precision).map fun n => .number (roundHalfToEven q n)
    | _ => none
  else if b == swrlb "booleanNot" then
    match inputs with
    | [.boolean x] => some (.boolean (!x))
    | _ => none
  else if b == swrlb "stringConcat" then
    match extractStrings inputs with
    | some ss => some (Value.string (String.join ss))
    | none => none
  else if b == swrlb "substring" then
    match inputs with
    | [vs, vStart] =>
      match extractString? vs, extractInt? vStart with
      | some s, some st => some (Value.string (substringOneBased s st none))
      | _, _ => none
    | [vs, vStart, vLen] =>
      match extractString? vs, extractInt? vStart, extractInt? vLen with
      | some s, some st, some ln => some (Value.string (substringOneBased s st (some ln)))
      | _, _, _ => none
    | _ => none
  else if b == swrlb "stringLength" then
    match inputs with
    | [vs] => (extractString? vs).map fun s => .integer (Int.ofNat s.length)
    | _ => none
  else if b == swrlb "normalizeSpace" then
    match inputs with
    | [v] => (extractString? v).map fun s => Value.string (normalizeSpace s)
    | _ => none
  else if b == swrlb "translate" then
    match extractStrings inputs with
    | some [s, sourceChars, targetChars] => some (Value.string (translateChars s sourceChars targetChars))
    | _ => none
  else if b == swrlb "substringBefore" || b == swrlb "substringAfter" then
    match extractStrings inputs with
    | some [s, needle] =>
      let result := splitAtSubstring needle.toList s.toList []
      let chars := result.map (if b == swrlb "substringBefore" then Prod.fst else Prod.snd)
      some (Value.string (String.ofList (chars.getD [])))
    | _ => none
  else if b == swrlb "replace" then
    match extractStrings inputs with
    | some [s, pat, replacement] => (replaceRegex s pat replacement).map Value.string
    | _ => none
  else if b == swrlb "upperCase" then
    match inputs with
    | [vs] => (extractString? vs).map fun s => Value.string s.toUpper
    | _ => none
  else if b == swrlb "lowerCase" then
    match inputs with
    | [vs] => (extractString? vs).map fun s => Value.string s.toLower
    | _ => none
  else none

def isFunctionalBuiltin (b : IRI) : Bool :=
  b == swrlb "add" || b == swrlb "subtract" || b == swrlb "multiply" ||
  b == swrlb "divide" || b == swrlb "integerDivide" || b == swrlb "mod" ||
  b == swrlb "unaryPlus" || b == swrlb "unaryMinus" || b == swrlb "abs" ||
  b == swrlb "ceiling" || b == swrlb "floor" || b == swrlb "round" ||
  b == swrlb "pow" || b == swrlb "roundHalfToEven" ||
  b == swrlb "booleanNot" || b == swrlb "stringConcat" || b == swrlb "substring" ||
  b == swrlb "stringLength" || b == swrlb "upperCase" || b == swrlb "lowerCase" ||
  b == swrlb "normalizeSpace" || b == swrlb "translate" || b == swrlb "substringBefore" ||
  b == swrlb "substringAfter" || b == swrlb "replace"

def isPredicateBuiltin (b : IRI) : Bool :=
  b == swrlb "equal" || b == swrlb "notEqual" ||
  b == swrlb "lessThan" || b == swrlb "lessThanOrEqual" ||
  b == swrlb "greaterThan" || b == swrlb "greaterThanOrEqual" ||
  b == swrlb "stringEqualIgnoreCase" ||
  b == swrlb "contains" || b == swrlb "containsIgnoreCase" ||
  b == swrlb "startsWith" || b == swrlb "endsWith" ||
  b == swrlb "matches"

def isSupportedBuiltin (b : IRI) : Bool :=
  isPredicateBuiltin b || isFunctionalBuiltin b

/-- Exact relational built-in evaluation on concrete `Datatypes.Value` arguments. -/
def evalBuiltinRel (b : IRI) (args : List Value) : Bool :=
  if b == swrlb "equal" then
    match args with | [x, y] => x == y | _ => false
  else if b == swrlb "notEqual" then
    match args with | [x, y] => x != y | _ => false
  else if b == swrlb "lessThan" then
    match args with | [x, y] => valueLt x y | _ => false
  else if b == swrlb "lessThanOrEqual" then
    match args with | [x, y] => valueLe x y | _ => false
  else if b == swrlb "greaterThan" then
    match args with | [x, y] => valueLt y x | _ => false
  else if b == swrlb "greaterThanOrEqual" then
    match args with | [x, y] => valueLe y x | _ => false
  else if b == swrlb "stringEqualIgnoreCase" then
    match args with
    | [vx, vy] =>
      match extractString? vx, extractString? vy with
      | some sx, some sy => sx.toLower == sy.toLower
      | _, _ => false
    | _ => false
  else if b == swrlb "contains" then
    match args with
    | [vx, vy] =>
      match extractString? vx, extractString? vy with
      | some sx, some sy => containsSubstring sx sy
      | _, _ => false
    | _ => false
  else if b == swrlb "containsIgnoreCase" then
    match args with
    | [vx, vy] =>
      match extractString? vx, extractString? vy with
      | some sx, some sy => containsSubstring sx.toLower sy.toLower
      | _, _ => false
    | _ => false
  else if b == swrlb "startsWith" then
    match args with
    | [vx, vy] =>
      match extractString? vx, extractString? vy with
      | some sx, some sy => sx.startsWith sy
      | _, _ => false
    | _ => false
  else if b == swrlb "endsWith" then
    match args with
    | [vx, vy] =>
      match extractString? vx, extractString? vy with
      | some sx, some sy => sx.endsWith sy
      | _, _ => false
    | _ => false
  else if b == swrlb "matches" then
    match args with
    | [vx, vpat] =>
      match extractString? vx, extractString? vpat with
      | some sx, some pat => matchesPattern pat sx
      | _, _ => false
    | _ => false
  else
    match args with
    | out :: inputs => evalBuiltinOutput? b inputs == some out
    | [] => false

theorem evalBuiltinRel_of_output {b : IRI} {inputs : List Value} {out : Value}
    (hfunc : isPredicateBuiltin b = false)
    (hout : evalBuiltinOutput? b inputs = some out) :
    evalBuiltinRel b (out :: inputs) = true := by
  simp only [isPredicateBuiltin, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfunc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hfunc
  unfold evalBuiltinRel
  simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4,
    beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7, beq_false_of_ne h8,
    beq_false_of_ne h9, beq_false_of_ne h10, beq_false_of_ne h11, beq_false_of_ne h12, hout]

/-- Render a concrete `Datatypes.Value` back to a canonical OWL 2 `Literal`
    (verified by `decodeLiteral l == some v` at call sites). -/
def valueToLiteral? : Value → Option Literal
  | .boolean true => some ⟨"true", xsd "boolean"⟩
  | .boolean false => some ⟨"false", xsd "boolean"⟩
  | .number q =>
    if q.den == 1 then some ⟨toString q.num, xsd "integer"⟩
    else some ⟨s!"{q.num}/{q.den}", owlRational⟩
  | .plainLiteral s "" => some ⟨s, xsd "string"⟩
  | .plainLiteral s lang => some ⟨s!"{s}@{lang}", rdf "PlainLiteral"⟩
  | .anyURI s => some ⟨s, xsd "anyURI"⟩
  | .xmlLiteral s => some ⟨s, rdf "XMLLiteral"⟩
  | _ => none

/-! ### Concrete temporal values for SWRL built-in chains -/

inductive BuiltinValue where
  | owl (v : Value)
  | date (v : DateTimeVal)
  | time (v : DateTimeVal)
  | months (v : Int)
  | seconds (v : Rat)
  deriving DecidableEq, Repr

def isBuiltinTemporalDatatype (t : IRI) : Bool :=
  [xsd "date", xsd "time", xsd "duration", xsd "yearMonthDuration", xsd "dayTimeDuration"].contains t

private def decimalDigits (den : Nat) : Nat → Nat → Option (List Char)
  | 0, r => if r == 0 then some [] else none
  | fuel + 1, r =>
    if r == 0 then some []
    else
      let next := r * 10
      (decimalDigits den fuel (next % den)).map (Char.ofNat ('0'.toNat + next / den) :: ·)

private def decimalText (q : Rat) : Option String := do
  let whole := q.num.natAbs / q.den
  let digits ← decimalDigits q.den (q.den.log2 + 1) (q.num.natAbs % q.den)
  let sign := if q.num < 0 then "-" else ""
  return sign ++ toString whole ++ (if digits.isEmpty then "" else "." ++ String.ofList digits)

private def padNumber (width n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (width - s.length) '0') ++ s

private def yearText (year : Int) : String :=
  (if year < 0 then "-" else "") ++ padNumber 4 year.natAbs

private def secondsText (seconds : Rat) : Option String :=
  (decimalText seconds).map fun s => if seconds < 10 then "0" ++ s else s

private def timezoneText : Option Int → String
  | none => ""
  | some 0 => "Z"
  | some offset =>
    let minutes := offset.natAbs / 60
    (if offset < 0 then "-" else "+") ++ padNumber 2 (minutes / 60) ++ ":" ++ padNumber 2 (minutes % 60)

private def civilFromDays (days : Int) : Int × Nat × Nat :=
  let z := days + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let year := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let month := if mp < 10 then mp + 3 else mp - 9
  (if month ≤ 2 then year + 1 else year, month.toNat, (doy - (153 * mp + 2) / 5 + 1).toNat)

private def localDay (v : DateTimeVal) : Int :=
  (v.epochSeconds + Rat.ofInt (v.timezoneOffset.getD 0)).floor / 86400

private def localClock (v : DateTimeVal) : Rat :=
  v.epochSeconds + Rat.ofInt (v.timezoneOffset.getD 0 - localDay v * 86400)

private def civilText (year : Int) (month day : Nat) : String :=
  yearText year ++ "-" ++ padNumber 2 month ++ "-" ++ padNumber 2 day

private def clockText (clock : Rat) : Option String := do
  let whole := clock.floor.toNat
  let seconds ← secondsText (clock - Rat.ofInt (Int.ofNat (whole / 60 * 60)))
  return padNumber 2 (whole / 3600) ++ ":" ++ padNumber 2 (whole / 60 % 60) ++ ":" ++ seconds

private def dateTimeLiteral (v : DateTimeVal) : Option Literal := do
  let (y, m, d) := civilFromDays (localDay v)
  let clock ← clockText (localClock v)
  return ⟨civilText y m d ++ "T" ++ clock ++ timezoneText v.timezoneOffset, xsd "dateTime"⟩

private def parseDate (s : String) : Option DateTimeVal := do
  let chars := s.toList
  let suffix := if chars.head? == some '-' then chars.drop 1 else chars
  let yearWidth := (suffix.takeWhile (· != '-')).length + if chars.head? == some '-' then 1 else 0
  let split := yearWidth + 6
  parseDateTime false (String.ofList (chars.take split) ++ "T00:00:00" ++ String.ofList (chars.drop split))

private def parseTime (s : String) : Option DateTimeVal := do
  let v ← parseDateTime false ("1970-01-01T" ++ s)
  return { v with epochSeconds := localClock v - Rat.ofInt (v.timezoneOffset.getD 0) }

private def durationComponent (tag : Char) (fractional : Bool) (chars : List Char) :
    Option (Rat × Bool × List Char) := do
  let (digits, rest) := chars.span (fun c => ('0' ≤ c && c ≤ '9') || (fractional && c == '.'))
  match rest with
  | t :: tail =>
    if t == tag then
      let n ← parseDecimal (String.ofList digits)
      return (n, true, tail)
    else return (0, false, chars)
  | [] => return (0, false, chars)

private def parseDuration (s : String) : Option BuiltinValue := do
  let (negative, chars) := match s.toList with
    | '-' :: cs => (true, cs)
    | cs => (false, cs)
  let 'P' :: body := chars | none
  let sign := fun (q : Rat) => if negative then -q else q
  let (years, hasY, afterY) ← durationComponent 'Y' false body
  let (months, hasM, afterM) ← durationComponent 'M' false afterY
  if hasY || hasM then
    if afterM.isEmpty then return .months (sign (years * 12 + months)).floor
    else none
  else
    let (days, hasD, afterD) ← durationComponent 'D' false body
    match afterD with
    | [] => if hasD then some (.seconds (sign (days * 86400))) else none
    | 'T' :: clock =>
      let (hours, hasH, afterH) ← durationComponent 'H' false clock
      let (minutes, hasMin, afterMin) ← durationComponent 'M' false afterH
      let (seconds, hasS, afterS) ← durationComponent 'S' true afterMin
      if afterS.isEmpty && (hasH || hasMin || hasS) then
        some (.seconds (sign (days * 86400 + hours * 3600 + minutes * 60 + seconds)))
      else none
    | _ => none

def decodeBuiltinLiteral? (l : Literal) : Option BuiltinValue :=
  if l.datatype == xsd "date" then (parseDate l.lexical).map .date
  else if l.datatype == xsd "time" then (parseTime l.lexical).map .time
  else if l.datatype == xsd "yearMonthDuration" then
    match parseDuration l.lexical with | some (.months m) => some (.months m) | _ => none
  else if l.datatype == xsd "dayTimeDuration" then
    match parseDuration l.lexical with | some (.seconds s) => some (.seconds s) | _ => none
  else if l.datatype == xsd "duration" then parseDuration l.lexical
  else (decodeLiteral l).map .owl

def builtinValueToLiteral? : BuiltinValue → Option Literal
  | .owl (.dateTime v) => dateTimeLiteral v
  | .owl v => valueToLiteral? v
  | .date v =>
    let (y, m, d) := civilFromDays (localDay v)
    some ⟨civilText y m d ++ timezoneText v.timezoneOffset, xsd "date"⟩
  | .time v =>
    (clockText (localClock v)).map fun s => ⟨s ++ timezoneText v.timezoneOffset, xsd "time"⟩
  | .months m =>
    some ⟨(if m < 0 then "-" else "") ++ "P" ++ toString m.natAbs ++ "M", xsd "yearMonthDuration"⟩
  | .seconds s =>
    (decimalText (if s < 0 then -s else s)).map fun text =>
      ⟨(if s < 0 then "-" else "") ++ "PT" ++ text ++ "S", xsd "dayTimeDuration"⟩

private def numericArg : BuiltinValue → Option Rat
  | .owl (.number q) => some q
  | _ => none

private def integerArg (v : BuiltinValue) : Option Int :=
  (numericArg v).bind fun q => if q.den == 1 then some q.num else none

private def secondsArg : BuiltinValue → Option Rat
  | .seconds q => some q
  | _ => none

private def monthsArg : BuiltinValue → Option Int
  | .months m => some m
  | _ => none

private def stringArg : BuiltinValue → Option String
  | .owl (.plainLiteral s "") => some s
  | _ => none

private def tzArg (v : BuiltinValue) : Option (Option Int) := do
  let s ← stringArg v
  parseTzSuffix s.toList

private def constructorDate (y m d tz : BuiltinValue) : Option String := do
  let year ← integerArg y
  let month ← integerArg m
  let day ← integerArg d
  let offset ← tzArg tz
  if month < 1 || month > 12 || day < 1 || day > 31 then none
  else return civilText year month.toNat day.toNat ++ timezoneText offset

private def constructorClock (h m s : BuiltinValue) : Option String := do
  let hour ← integerArg h
  let minute ← integerArg m
  let seconds ← numericArg s
  if hour < 0 || hour > 24 || minute < 0 || minute ≥ 60 || seconds < 0 || seconds ≥ 60 then none
  else
    let secondText ← secondsText seconds
    return padNumber 2 hour.toNat ++ ":" ++ padNumber 2 minute.toNat ++ ":" ++ secondText

def isTemporalBuiltin (b : IRI) : Bool :=
  (["dateTime", "date", "time", "yearMonthDuration", "dayTimeDuration",
    "addYearMonthDurations", "subtractYearMonthDurations", "multiplyYearMonthDurations",
    "divideYearMonthDurations", "addDayTimeDurations", "subtractDayTimeDurations",
    "multiplyDayTimeDurations", "divideDayTimeDuration", "subtractDates", "subtractTimes",
    "addYearMonthDurationToDateTime", "addDayTimeDurationToDateTime",
    "subtractYearMonthDurationFromDateTime", "subtractDayTimeDurationFromDateTime",
    "addYearMonthDurationToDate", "addDayTimeDurationToDate", "subtractYearMonthDurationFromDate",
    "subtractDayTimeDurationFromDate", "addDayTimeDurationToTime", "subtractDayTimeDurationFromTime",
    "subtractDateTimesYieldingYearMonthDuration", "subtractDateTimesYieldingDayTimeDuration"].map swrlb).contains b

private def daysInCivilMonth (year : Int) (month : Nat) : Nat :=
  match month with
  | 2 => if (year % 4 == 0 && year % 100 != 0) || year % 400 == 0 then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

private def shiftMonths (v : DateTimeVal) (n : Int) : Option DateTimeVal := do
  let (y, m, d) := civilFromDays (localDay v)
  let total := 12 * y + Int.ofNat m - 1 + n
  let year := total / 12
  let month := (total % 12).toNat + 1
  let start ← parseDateTime false (civilText year month (min d (daysInCivilMonth year month)) ++
    "T00:00:00" ++ timezoneText v.timezoneOffset)
  return { start with epochSeconds := start.epochSeconds + localClock v }

private def shiftSeconds (v : DateTimeVal) (n : Rat) : DateTimeVal :=
  { v with epochSeconds := v.epochSeconds + n }

private def midnight (v : DateTimeVal) : DateTimeVal :=
  { v with epochSeconds := Rat.ofInt (localDay v * 86400 - v.timezoneOffset.getD 0) }

private def clockOnly (v : DateTimeVal) : DateTimeVal :=
  { v with epochSeconds := localClock v - Rat.ofInt (v.timezoneOffset.getD 0) }

private def subtractInstants (x y : DateTimeVal) : Option Rat :=
  if x.hasTimezone == y.hasTimezone then some (x.epochSeconds - y.epochSeconds) else none

private def subtractMonths (x y : DateTimeVal) : Option Int := do
  let seconds ← subtractInstants x y
  let x := { x with timezoneOffset := y.timezoneOffset }
  let (xYear, xMonth, _) := civilFromDays (localDay x)
  let (yYear, yMonth, _) := civilFromDays (localDay y)
  let months := (xYear - yYear) * 12 + Int.ofNat xMonth - Int.ofNat yMonth
  let shifted ← shiftMonths y months
  if seconds ≥ 0 && shifted.epochSeconds > x.epochSeconds then return months - 1
  else if seconds < 0 && shifted.epochSeconds < x.epochSeconds then return months + 1
  else return months

private def evalTemporalOutput? (b : IRI) (inputs : List BuiltinValue) : Option BuiltinValue := do
  match (b.splitOn "#").getLast?, inputs with
  | some "dateTime", [y, m, d, h, min, s, tz] =>
    let date ← constructorDate y m d (.owl (.string ""))
    let clock ← constructorClock h min s
    return .owl (.dateTime (← parseDateTime false (date ++ "T" ++ clock ++ timezoneText (← tzArg tz))))
  | some "date", [y, m, d, tz] => return .date (← parseDate (← constructorDate y m d tz))
  | some "time", [h, m, s, tz] =>
    return .time (← parseTime ((← constructorClock h m s) ++ timezoneText (← tzArg tz)))
  | some "yearMonthDuration", [y, m] => return .months ((← integerArg y) * 12 + (← integerArg m))
  | some "dayTimeDuration", [d, h, m, s] =>
    return .seconds ((← numericArg d) * 86400 + (← numericArg h) * 3600 + (← numericArg m) * 60 + (← numericArg s))
  | some "addYearMonthDurations", .months m :: rest =>
    return .months ((← rest.mapM monthsArg).foldl (· + ·) m)
  | some "addDayTimeDurations", .seconds s :: rest =>
    return .seconds ((← rest.mapM secondsArg).foldl (· + ·) s)
  | some "subtractYearMonthDurations", [.months x, .months y] => return .months (x - y)
  | some "subtractDayTimeDurations", [.seconds x, .seconds y] => return .seconds (x - y)
  | some "multiplyYearMonthDurations", [.months x, .owl (.number y)] =>
    return .months (roundHalfUp (Rat.ofInt x * y))
  | some "multiplyDayTimeDurations", [.seconds x, .owl (.number y)] => return .seconds (x * y)
  | some "divideYearMonthDurations", [.months x, .owl (.number y)] =>
    if y == 0 then none else some (.months (roundHalfUp (Rat.ofInt x / y)))
  | some "divideDayTimeDuration", [.seconds x, .owl (.number y)] =>
    if y == 0 then none else some (.seconds (x / y))
  | some "divideYearMonthDurations", [.months x, .months y] =>
    if y == 0 then none else some (.owl (.number (Rat.ofInt x / Rat.ofInt y)))
  | some "divideDayTimeDuration", [.seconds x, .seconds y] =>
    if y == 0 then none else some (.owl (.number (x / y)))
  | some "subtractDates", [.date x, .date y]
  | some "subtractTimes", [.time x, .time y]
  | some "subtractDateTimesYieldingDayTimeDuration", [.owl (.dateTime x), .owl (.dateTime y)] =>
    (subtractInstants x y).map .seconds
  | some "subtractDateTimesYieldingYearMonthDuration", [.owl (.dateTime x), .owl (.dateTime y)] =>
    (subtractMonths x y).map .months
  | some "addYearMonthDurationToDateTime", [.owl (.dateTime v), .months m] =>
    (shiftMonths v m).map fun w => .owl (.dateTime w)
  | some "subtractYearMonthDurationFromDateTime", [.owl (.dateTime v), .months m] =>
    (shiftMonths v (-m)).map fun w => .owl (.dateTime w)
  | some "addDayTimeDurationToDateTime", [.owl (.dateTime v), .seconds s] =>
    return .owl (.dateTime (shiftSeconds v s))
  | some "subtractDayTimeDurationFromDateTime", [.owl (.dateTime v), .seconds s] =>
    return .owl (.dateTime (shiftSeconds v (-s)))
  | some "addYearMonthDurationToDate", [.date v, .months m] => (shiftMonths v m).map .date
  | some "subtractYearMonthDurationFromDate", [.date v, .months m] => (shiftMonths v (-m)).map .date
  | some "addDayTimeDurationToDate", [.date v, .seconds s] => return .date (midnight (shiftSeconds v s))
  | some "subtractDayTimeDurationFromDate", [.date v, .seconds s] => return .date (midnight (shiftSeconds v (-s)))
  | some "addDayTimeDurationToTime", [.time v, .seconds s] => return .time (clockOnly (shiftSeconds v s))
  | some "subtractDayTimeDurationFromTime", [.time v, .seconds s] => return .time (clockOnly (shiftSeconds v (-s)))
  | _, _ => none

def isConcreteFunctionalBuiltin (b : IRI) : Bool := isFunctionalBuiltin b || isTemporalBuiltin b

def isSupportedConcreteBuiltin (b : IRI) : Bool := isSupportedBuiltin b || isTemporalBuiltin b

def evalConcreteBuiltinOutput? (b : IRI) (inputs : List BuiltinValue) : Option BuiltinValue :=
  if isTemporalBuiltin b then evalTemporalOutput? b inputs
  else (inputs.mapM fun | BuiltinValue.owl v => some v | _ => none).bind fun values =>
    (evalBuiltinOutput? b values).map BuiltinValue.owl

def evalConcreteBuiltinRel (b : IRI) (args : List BuiltinValue) : Bool :=
  if b == swrlb "equal" then
    match args with | [x, y] => x == y | _ => false
  else if b == swrlb "notEqual" then
    match args with | [x, y] => x != y | _ => false
  else if isTemporalBuiltin b then
    match args with
    | out :: inputs => evalTemporalOutput? b inputs == some out
    | _ => false
  else
    match args.mapM (fun | .owl v => some v | _ => none) with
    | some values => evalBuiltinRel b values
    | none => false

/-- Distinguish undefined operations from inputs outside the implemented exact
    numeric or regex fragment, which must be reported to the grounding caller. -/
def requireConcreteBuiltinOutput (b : IRI) : Bool :=
  isTemporalBuiltin b || b == swrlb "pow" || b == swrlb "replace"

/-! ### 3. Direct Semantics for Built-ins over `datatypeMap` and `realDatatypeMap` -/

private def orderName : OrderFacet → IRI
  | .minInclusive => xsd "minInclusive"
  | .maxInclusive => xsd "maxInclusive"
  | .minExclusive => xsd "minExclusive"
  | .maxExclusive => xsd "maxExclusive"

private def flipOrder : OrderFacet → OrderFacet
  | .minInclusive => .maxInclusive
  | .maxInclusive => .minInclusive
  | .minExclusive => .maxExclusive
  | .maxExclusive => .minExclusive

@[simp] private theorem orderFacet_orderName (f : OrderFacet) :
    orderFacet (orderName f) = some f := by cases f <;> rfl

@[simp] private theorem lengthFacet_orderName (f : OrderFacet) :
    lengthFacet (orderName f) = none := by cases f <;> rfl

private def builtinOrder? (b : IRI) : Option OrderFacet :=
  if b == swrlb "greaterThan" then some .minExclusive
  else if b == swrlb "greaterThanOrEqual" then some .minInclusive
  else if b == swrlb "lessThan" then some .maxExclusive
  else if b == swrlb "lessThanOrEqual" then some .maxInclusive
  else none

private def orderBase? : Value → Option IRI
  | .number _ => some owlReal
  | .float _ => some (xsd "float")
  | .double _ => some (xsd "double")
  | .dateTime _ => some (xsd "dateTime")
  | _ => none

private def orderedText : OrderFacet → String → String → Prop
  | .minInclusive, b, v => b ≤ v
  | .maxInclusive, b, v => v ≤ b
  | .minExclusive, b, v => b < v
  | .maxExclusive, b, v => v < b

private def realOrdered (ord : OrderFacet) : RealValue → RealValue → Prop
  | .inl (.number b), .inl (.number v) => ord.holds b v
  | .inl (.float b), .inl (.float v) =>
    FloatFormat.binary32.contains b ∧ FloatFormat.binary32.contains v ∧ ord.holdsFloat b v = true
  | .inl (.double b), .inl (.double v) =>
    FloatFormat.binary64.contains b ∧ FloatFormat.binary64.contains v ∧ ord.holdsFloat b v = true
  | .inl (.dateTime b), .inl (.dateTime v) => b.valid ∧ v.valid ∧ ord.holdsDateTime b v = true
  | .inl (.plainLiteral b lb), .inl (.plainLiteral v lv) => lb = lv ∧ orderedText ord b v
  | .inl (.anyURI b), .inl (.anyURI v) => orderedText ord b v
  | .inl (.number b), .inr v => v.atFacet b ord
  | .inr b, .inl (.number v) => b.atRational v ord
  | .inr b, .inr v => v.atCut b ord
  | _, _ => False

private theorem realOrdered_flip (ord : OrderFacet) (b v : RealValue) :
    realOrdered ord b v ↔ realOrdered (flipOrder ord) v b := by
  cases b <;> cases v
  case inl.inl b v =>
    cases b <;> cases v <;> try rfl
    all_goals cases ord <;>
      simp only [realOrdered, flipOrder, OrderFacet.holds, OrderFacet.holdsFloat,
        OrderFacet.holdsDateTime, orderedText, and_left_comm, eq_comm (a := (_ : String))]
  case inl.inr b v => cases b <;> cases ord <;> rfl
  case inr.inl b v => cases v <;> cases ord <;> rfl
  case inr.inr b v => cases ord <;> rfl

private theorem decodedOrderBase_typed {l : Literal} {b : Value} {dt : IRI}
    (hl : decodeLiteral l = some b) (h : orderBase? b = some dt) : valueSpace dt b := by
  have hb := (datatypeMap.lexical_typed l b hl).2
  change valueSpace l.datatype b at hb
  cases b <;> simp [orderBase?] at h
  all_goals subst dt
  · simp [valueSpace_real_iff]
  · exact (valueSpace_float_iff _ _).mpr ⟨rfl, ((valueSpace_float_iff _ _).mp hb).2⟩
  · exact (valueSpace_double_iff _ _).mpr ⟨rfl, ((valueSpace_double_iff _ _).mp hb).2⟩
  · exact (valueSpace_dateTime_iff _ _).mpr ⟨((valueSpace_dateTime_iff _ _).mp hb).1, .inl rfl⟩

private theorem realOrdered_facet {dt : IRI} {bound : Value}
    (h : orderBase? bound = some dt) (typed : valueSpace dt bound)
    (ord : OrderFacet) (v : RealValue) :
    realOrdered ord (.inl bound) v ↔ realFacetSpace dt (orderName ord) (.inl bound) v := by
  cases bound <;> simp [orderBase?] at h
  all_goals subst dt
  all_goals cases v with
    | inl v =>
      cases v <;>
        simp_all [realOrdered, realFacetSpace, facetSpace, Value.isIrrationalWitness,
          valueSpace_real_iff, valueSpace_float_iff, valueSpace_double_iff, valueSpace_dateTime_iff]
    | inr v => simp [realOrdered, realFacetSpace]

/-- Standard built-in semantics for `datatypeMap`. -/
def stdBuiltinSem : BuiltinSemantics datatypeMap :=
  fun i b xs =>
    if b == swrlb "equal" then
      match xs with | [x, y] => x = y | _ => False
    else if b == swrlb "notEqual" then
      match xs with | [x, y] => x ≠ y | _ => False
    else
      ∃ vs : List Value, xs = vs.map i.embedValue ∧ evalBuiltinRel b vs = true

private def stringFacetRelation (i : Interpretation realDatatypeMap) (facet : IRI)
    (x b : i.Data) : Prop :=
  ∃ bound v, i.embedValue bound = b ∧ i.embedValue v = x ∧
    realFacetSpace (xsd "string") facet bound v

/-- Built-ins over exact real values. Ordering and string tests share the OWL
    facet semantics used by local data-variable roll-up. -/
def realBuiltinSem : BuiltinSemantics realDatatypeMap :=
  fun i b xs =>
    if b == swrlb "equal" then
      match xs with | [x, y] => x = y | _ => False
    else if b == swrlb "notEqual" then
      match xs with | [x, y] => x ≠ y | _ => False
    else if let some ord := builtinOrder? b then
      match xs with
      | [x, y] => ∃ v bound, i.embedValue v = x ∧ i.embedValue bound = y ∧ realOrdered ord bound v
      | _ => False
    else if b == swrlb "matches" then
      match xs with | [x, pat] => stringFacetRelation i (xsd "pattern") x pat | _ => False
    else if b == swrlb "stringLength" then
      match xs with | [n, x] => stringFacetRelation i (xsd "length") x n | _ => False
    else
      ∃ vs : List Value, xs = vs.map (fun v => i.embedValue (.inl v)) ∧ evalBuiltinRel b vs = true

/-- On natural number inputs, the real-map semantics of `add(out, x, 1)`
    determines the output, even if `out` initially ranges over all data values. -/
theorem realBuiltinSem_add_nat_succ_iff (i : Interpretation realDatatypeMap)
    (out : i.Data) (x : Nat) :
    realBuiltinSem i (swrlb "add")
      [out, i.embedValue (.inl (.number (Rat.ofInt x))), i.embedValue (.inl (.number 1))] ↔
    out = i.embedValue (.inl (.number (Rat.ofInt (x + 1 : Nat)))) := by
  let input := Value.number (Rat.ofInt x)
  let one := Value.number 1
  let result := Value.number (Rat.ofInt (x + 1 : Nat))
  have hsum : Rat.ofInt x + 1 = Rat.ofInt (x + 1 : Nat) := by
    apply Rat.ext <;> simp [Rat.ofInt, Rat.add_def]
  have eval (v : Value) : evalBuiltinRel (swrlb "add") [v, input, one] = true ↔
      result = v := by
    change (some (.number (Rat.ofInt x + 1)) == some v) = true ↔ result = v
    rw [hsum]
    simp [result]
  change (∃ vs : List Value, [out, i.embedValue (.inl input), i.embedValue (.inl one)] =
      vs.map (fun v => i.embedValue (.inl v)) ∧ evalBuiltinRel (swrlb "add") vs = true) ↔ _
  constructor
  · rintro ⟨_ | ⟨v, vs⟩, he, hr⟩
    · cases he
    have ⟨hv, htail⟩ := List.cons.inj he
    let embed := fun v : Value => i.embedValue (.inl v)
    change [input, one].map embed = vs.map embed at htail
    have hinj : ∀ a b, embed a = embed b → a = b := fun _ _ h =>
      Sum.inl.inj (i.embedValue_injective h)
    have hs := (List.map_inj_right hinj).mp htail
    subst vs
    simpa only [← (eval v).mp hr] using hv
  · intro h
    exact ⟨[result, input, one], by simp [h, result], (eval result).mpr rfl⟩

theorem realBuiltinSem_classes_irrel (i : Interpretation realDatatypeMap)
    (cls : IRI → i.Object → Prop) (hT : ∀ x, cls thing x) (hN : ∀ x, ¬ cls nothing x)
    (b : IRI) (vs : List i.Data) :
    realBuiltinSem { i with classes := cls, thingExt := hT, nothingExt := hN } b vs ↔
      realBuiltinSem i b vs := by
  unfold realBuiltinSem stringFacetRelation
  rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp

/-- Built-ins do not read object properties either. -/
theorem realBuiltinSem_objects_irrel (i : Interpretation realDatatypeMap)
    (props : IRI → i.Object → i.Object → Prop) (hT : ∀ x y, props topObjectProperty x y)
    (hB : ∀ x y, ¬ props bottomObjectProperty x y) (b : IRI) (vs : List i.Data) :
    realBuiltinSem { i with objectProperties := props, topObjectExt := hT, bottomObjectExt := hB }
      b vs ↔ realBuiltinSem i b vs := by
  unfold realBuiltinSem stringFacetRelation
  rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp

/-- Built-ins do not read the extensions of datatypes. -/
theorem realBuiltinSem_datatypes_irrel (i : Interpretation realDatatypeMap)
    (ts : IRI → i.Data → Prop) (hL : ∀ y, ts literalDatatype y)
    (hA : ∀ t, realDatatypeMap.builtin t →
      ∀ y, ts t y ↔ ∃ v, realDatatypeMap.valueSpace t v ∧ i.embedValue v = y)
    (b : IRI) (vs : List i.Data) :
    realBuiltinSem { i with datatypes := ts, literalDatatypeExt := hL, datatypeAgreement := hA }
      b vs ↔ realBuiltinSem i b vs := by
  unfold realBuiltinSem stringFacetRelation
  rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp

/-- Built-ins read only data values: interpreting anonymous individuals changes none. -/
theorem realBuiltinSem_withAnonymous_irrel (i : Interpretation realDatatypeMap)
    (a : String → String → i.Object) (b : IRI) (vs : List i.Data) :
    realBuiltinSem (i.withAnonymous a) b vs ↔ realBuiltinSem i b vs := by
  unfold realBuiltinSem stringFacetRelation
  rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [Interpretation.withAnonymous]

/-- Built-ins read only data values: changing the data properties changes none. -/
theorem realBuiltinSem_dataProps_irrel (i : Interpretation realDatatypeMap)
    (props : IRI → i.Object → i.Data → Prop) (hT : ∀ x y, props topDataProperty x y)
    (hB : ∀ x y, ¬ props bottomDataProperty x y) (b : IRI) (vs : List i.Data) :
    realBuiltinSem { i with dataProperties := props, topDataExt := hT, bottomDataExt := hB }
      b vs ↔ realBuiltinSem i b vs := by
  unfold realBuiltinSem stringFacetRelation
  rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp

private def comparisonArgs : List DArg → Option (IRI × Literal × Bool)
  | [.var v, .lit l] => some (v, l, false)
  | [.lit l, .var v] => some (v, l, true)
  | _ => none

private theorem comparisonArgs_cases {args : List DArg} {v : IRI} {l : Literal} {swap : Bool}
    (h : comparisonArgs args = some (v, l, swap)) :
    (args = [.var v, .lit l] ∧ swap = false) ∨ (args = [.lit l, .var v] ∧ swap = true) := by
  cases args with
  | nil => cases h
  | cons a tail =>
    cases tail with
    | nil => cases a <;> cases h
    | cons b tail =>
      cases tail with
      | nil => cases a <;> cases b <;> simp_all [comparisonArgs]
      | cons c rest => cases a <;> cases b <;> cases h

private def orderLowering (ord : OrderFacet) (args : List DArg) : Option (IRI × DataRange) :=
  (comparisonArgs args).bind fun (v, l, swap) =>
    (decodeLiteral l).bind fun value =>
      (orderBase? value).map fun dt =>
        (v, .restriction dt [⟨orderName (if swap then flipOrder ord else ord), l⟩])

/-- Lower a single-variable comparison, equality, regex or string-length
    built-in against a constant literal into an OWL 2 data range. -/
def builtinToDataRange? (b : IRI) (args : List DArg) : Option (IRI × DataRange) :=
  if b == swrlb "equal" then
    (comparisonArgs args).bind fun (v, l, _) =>
      if (decodeLiteral l).isSome then some (v, .oneOf [l]) else none
  else if b == swrlb "notEqual" then
    (comparisonArgs args).bind fun (v, l, _) =>
      if (decodeLiteral l).isSome then some (v, .complement (.oneOf [l])) else none
  else if let some ord := builtinOrder? b then orderLowering ord args
  else if b == swrlb "matches" then
    match args with
    | [.var v, .lit patLit] =>
      match decodeLiteral patLit with
      | some (.plainLiteral _ "") => some (v, .restriction (xsd "string") [⟨xsd "pattern", patLit⟩])
      | _ => none
    | _ => none
  else if b == swrlb "stringLength" then
    match args with
    | [.lit lenLit, .var v] =>
      match decodeLiteral lenLit with
      | some (.number q) =>
        if q.den == 1 && q.num ≥ 0 then
          some (v, .restriction (xsd "string") [⟨xsd "length", lenLit⟩])
        else none
      | _ => none
    | _ => none
  else none

/-- Soundness of `builtinToDataRange?` for `swrlb:equal` and `swrlb:notEqual`
    over any `DatatypeMap` whose built-in semantics matches equality. -/
theorem builtinToDataRange_equal_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (hEq : ∀ (i : Interpretation dm) x y, bSem i (swrlb "equal") [x, y] ↔ x = y)
    (i : Interpretation dm) (σD : IRI → i.Data) (v : IRI) (l : Literal) :
    atomHolds bSem i (fun _ => i.individuals (.named "")) σD (.builtinAtom (swrlb "equal") [.var v, .lit l]) ↔
      dataHolds i (σD v) (.oneOf [l]) := by
  simp [atomHolds, evalDArg, dataHolds, hEq, eq_comm]

theorem builtinToDataRange_notEqual_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (hNeq : ∀ (i : Interpretation dm) x y, bSem i (swrlb "notEqual") [x, y] ↔ x ≠ y)
    (i : Interpretation dm) (σD : IRI → i.Data) (v : IRI) (l : Literal) :
    atomHolds bSem i (fun _ => i.individuals (.named "")) σD (.builtinAtom (swrlb "notEqual") [.var v, .lit l]) ↔
      dataHolds i (σD v) (.complement (.oneOf [l])) := by
  simp [atomHolds, evalDArg, dataHolds, hNeq, eq_comm]

theorem realLexical_of_decode {l : Literal} {b : Value}
    (h : decodeLiteral l = some b) :
    realDatatypeMap.lexicalValue l = some (.inl b) := by
  simp [realDatatypeMap, h]

private theorem realSingleFacet_iff (i : Interpretation realDatatypeMap) (x : i.Data)
    {l : Literal} {t f : IRI} {b : Value} (hd : decodeLiteral l = some b)
    (ht : realDatatypeMap.builtin t) (ha : applicableFacet t f b) :
    dataHolds i x (.restriction t [⟨f, l⟩]) ↔
      ∃ v, i.embedValue v = x ∧ realFacetSpace t f (.inl b) v := by
  let facet : Facet := ⟨f, l⟩
  have hl := realLexical_of_decode hd
  have valid : realDatatypeMap.validFacet t facet := ⟨ht, .inl b, hl, ha⟩
  constructor
  · intro h
    obtain ⟨bound, v, hl', hf, he⟩ := h.2 facet (List.mem_singleton_self _)
    have eq : bound = .inl b := Option.some.inj (hl'.symm.trans hl)
    subst bound
    exact ⟨v, he, hf⟩
  · rintro ⟨v, he, hv⟩
    have hf : facetHolds i t facet x := ⟨.inl b, v, hl, hv, he⟩
    exact ⟨facet_value_typed i valid hf, fun g hg => (List.mem_singleton.mp hg).symm ▸ hf⟩

private theorem stringFacetRelation_iff (i : Interpretation realDatatypeMap) (x : i.Data)
    {l : Literal} {f : IRI} {b : Value} (hd : decodeLiteral l = some b)
    (ha : applicableFacet (xsd "string") f b) :
    stringFacetRelation i f x (i.literalValue l) ↔
      dataHolds i x (.restriction (xsd "string") [⟨f, l⟩]) := by
  have hl := i.lexicalAgreement l (.inl b) (realLexical_of_decode hd)
  rw [realSingleFacet_iff i x hd (by rfl) ha]
  constructor
  · rintro ⟨bound, v, h, hv, hf⟩
    have eq := i.embedValue_injective (h.trans hl)
    subst bound
    exact ⟨v, hv, hf⟩
  · rintro ⟨v, hv, hf⟩
    exact ⟨.inl b, v, hl.symm, hv, hf⟩

private theorem orderFacet_applicable {b : Value} {dt : IRI} (ord : OrderFacet)
    (h : orderBase? b = some dt) : applicableFacet dt (orderName ord) b := by
  apply (checkApplicableFacet_iff _ _ _).mp
  cases b <;> simp [orderBase?] at h
  all_goals subst dt
  all_goals cases ord <;> rfl

private theorem orderedRange_iff (i : Interpretation realDatatypeMap) (x : i.Data)
    {l : Literal} {b : Value} {dt : IRI} (ord : OrderFacet)
    (hd : decodeLiteral l = some b) (hb : orderBase? b = some dt) :
    (∃ v bound, i.embedValue v = x ∧ i.embedValue bound = i.literalValue l ∧ realOrdered ord bound v) ↔
      dataHolds i x (.restriction dt [⟨orderName ord, l⟩]) := by
  have hl := i.lexicalAgreement l (.inl b) (realLexical_of_decode hd)
  have typed := decodedOrderBase_typed hd hb
  have ht : realDatatypeMap.builtin dt := by
    cases b <;> simp [orderBase?] at hb
    all_goals subst dt; rfl
  rw [realSingleFacet_iff i x hd ht (orderFacet_applicable ord hb)]
  constructor
  · rintro ⟨v, bound, hv, hbound, hr⟩
    have eq := i.embedValue_injective (hbound.trans hl)
    subst bound
    exact ⟨v, hv, (realOrdered_facet hb typed ord v).mp hr⟩
  · rintro ⟨v, hv, hr⟩
    exact ⟨v, .inl b, hv, hl.symm, (realOrdered_facet hb typed ord v).mpr hr⟩

/-- Every successful facet lowering is an equivalence in every interpretation
    of the exact real datatype map. No caller-supplied built-in assumption is needed. -/
theorem builtinToDataRange_real_iff (i : Interpretation realDatatypeMap)
    (σI : IRI → i.Object) (σD : IRI → i.Data) {b : IRI} {args : List DArg}
    {v : IRI} {d : DataRange} (h : builtinToDataRange? b args = some (v, d)) :
    atomHolds realBuiltinSem i σI σD (.builtinAtom b args) ↔ dataHolds i (σD v) d := by
  unfold builtinToDataRange? at h
  split at h
  · rename_i he
    obtain ⟨⟨x, l, swap⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h <;> try contradiction
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rcases comparisonArgs_cases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      simp [atomHolds, evalDArg, realBuiltinSem, dataHolds, he, eq_comm]
  · rename_i he
    split at h
    · rename_i hn
      obtain ⟨⟨x, l, swap⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h <;> try contradiction
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases comparisonArgs_cases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        simp [atomHolds, evalDArg, realBuiltinSem, dataHolds, he, hn, eq_comm]
    · rename_i hn
      split at h
      · rename_i ord hord
        obtain ⟨⟨x, l, swap⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨bound, hd, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨dt, ht, h⟩ := Option.map_eq_some_iff.mp h
        change (x, .restriction dt [⟨orderName (if swap then flipOrder ord else ord), l⟩]) =
          (v, d) at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rcases comparisonArgs_cases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [atomHolds, evalDArg, realBuiltinSem, he, hn, hord] using
            orderedRange_iff i (σD x) ord hd ht
        · simp only [atomHolds, realBuiltinSem, he, hn, hord, ↓reduceIte]
          rw [← orderedRange_iff i (σD x) (flipOrder ord) hd ht]
          constructor
          · rintro ⟨b, a, hb, ha, h⟩
            exact ⟨a, b, ha, hb, (realOrdered_flip ord a b).mp h⟩
          · rintro ⟨a, b, ha, hb, h⟩
            exact ⟨b, a, hb, ha, (realOrdered_flip ord a b).mpr h⟩
      · rename_i hord
        split at h
        · rename_i hm
          split at h <;> try contradiction
          split at h <;> try contradiction
          rename_i pat hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          have ha : applicableFacet (xsd "string") (xsd "pattern") (.plainLiteral pat "") :=
            (checkApplicableFacet_iff _ _ _).mp rfl
          simpa [atomHolds, evalDArg, realBuiltinSem, he, hn, hord, hm] using
            stringFacetRelation_iff i (σD _) hp ha
        · rename_i hm
          split at h <;> try contradiction
          rename_i hs
          split at h <;> try contradiction
          split at h <;> try contradiction
          rename_i q hq
          split at h <;> try contradiction
          rename_i hLength
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          have ha : applicableFacet (xsd "string") (xsd "length") (.number q) := by
            apply (checkApplicableFacet_iff _ _ _).mp
            change (decide (q.den = 1 ∧ 0 ≤ q.num) && true) = true
            simpa using hLength
          simpa [atomHolds, evalDArg, realBuiltinSem, he, hn, hord, hm, hs] using
            stringFacetRelation_iff i (σD _) hq ha

/-! ### `stdBuiltinSem` and `realBuiltinSem` on shared values

On values of some datatype the two built-in semantics agree; `realBuiltinSem` only adds the
irrational cuts and drops values outside every value space. The lemmas below state this
through an injective map of data, for the model constructions of `Sabrina.OWL2.RealTransfer`. -/

/-- The `evalBuiltinRel` form of an order facet. -/
def stdOrdered : OrderFacet → Value → Value → Bool
  | .minExclusive, b, v => valueLt b v
  | .minInclusive, b, v => valueLe b v
  | .maxExclusive, b, v => valueLt v b
  | .maxInclusive, b, v => valueLe v b

private theorem builtinOrder?_cases {b : IRI} {ord : OrderFacet} (h : builtinOrder? b = some ord) :
    (b = swrlb "greaterThan" ∧ ord = .minExclusive) ∨
    (b = swrlb "greaterThanOrEqual" ∧ ord = .minInclusive) ∨
    (b = swrlb "lessThan" ∧ ord = .maxExclusive) ∨
    (b = swrlb "lessThanOrEqual" ∧ ord = .maxInclusive) := by
  unfold builtinOrder? at h
  split at h
  · cases h; exact .inl ⟨beq_iff_eq.mp ‹_›, rfl⟩
  split at h
  · cases h; exact .inr (.inl ⟨beq_iff_eq.mp ‹_›, rfl⟩)
  split at h
  · cases h; exact .inr (.inr (.inl ⟨beq_iff_eq.mp ‹_›, rfl⟩))
  split at h
  · cases h; exact .inr (.inr (.inr ⟨beq_iff_eq.mp ‹_›, rfl⟩))
  cases h

private theorem evalBuiltinRel_order {b : IRI} {ord : OrderFacet} (h : builtinOrder? b = some ord)
    (x y : Value) : evalBuiltinRel b [x, y] = stdOrdered ord y x := by
  rcases builtinOrder?_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem stdOrdered_of_realOrdered {ord : OrderFacet} {b v : Value}
    (h : realOrdered ord (.inl b) (.inl v)) : stdOrdered ord b v = true := by
  cases b <;> cases v <;> simp only [realOrdered] at h
  all_goals cases ord <;>
    simp_all [stdOrdered, valueLt, valueLe, OrderFacet.holds, OrderFacet.holdsFloat,
      OrderFacet.holdsDateTime, orderedText]

private theorem realOrdered_of_stdOrdered {ord : OrderFacet} {b v : Value}
    (hb : ∃ t, valueSpace t b) (hv : ∃ t, valueSpace t v) (h : stdOrdered ord b v = true) :
    realOrdered ord (.inl b) (.inl v) := by
  obtain ⟨tb, hb⟩ := hb
  obtain ⟨tv, hv⟩ := hv
  cases b <;> cases v <;> cases ord <;> simp [stdOrdered, valueLt, valueLe] at h
  all_goals first
    | (simp only [valueSpace_float_iff] at hb hv
       simp_all [realOrdered, OrderFacet.holdsFloat])
    | (simp only [valueSpace_double_iff] at hb hv
       simp_all [realOrdered, OrderFacet.holdsFloat])
    | (simp only [valueSpace_dateTime_iff] at hb hv
       simp_all [realOrdered, OrderFacet.holdsDateTime])
    | simp_all [realOrdered, OrderFacet.holds, orderedText]

private theorem ofNat_eq_iff (b : Rat) (k : Nat) :
    Rat.ofInt (k : Int) = b ↔ b.den = 1 ∧ 0 ≤ b.num ∧ k = b.num.toNat := by
  constructor
  · rintro rfl; simp
  · rintro ⟨hd, hn, rfl⟩
    apply Rat.ext <;> simp [hd, Int.toNat_of_nonneg hn]

private theorem evalBuiltinRel_matches (x pat : Value) :
    evalBuiltinRel (swrlb "matches") [x, pat] =
      match extractString? x, extractString? pat with
      | some sx, some p => matchesPattern p sx
      | _, _ => false := rfl

private theorem evalBuiltinRel_stringLength (n x : Value) :
    evalBuiltinRel (swrlb "stringLength") [n, x] =
      ((extractString? x).map (fun s => Value.integer (Int.ofNat s.length)) == some n) := rfl

private theorem extractString?_eq_some {v : Value} {s : String} :
    extractString? v = some s ↔ v = .string s := by
  cases v <;> simp [extractString?]
  case plainLiteral t lang =>
    by_cases h : lang = "" <;> simp [h]

private theorem evalBuiltinRel_matches_iff (x pat : Value) :
    evalBuiltinRel (swrlb "matches") [x, pat] = true ↔
      ∃ sx p, x = .string sx ∧ pat = .string p ∧ matchesPattern p sx = true := by
  rw [evalBuiltinRel_matches]
  constructor
  · intro h
    split at h
    · rename_i sx p hx hp
      exact ⟨sx, p, extractString?_eq_some.mp hx, extractString?_eq_some.mp hp, h⟩
    · cases h
  · rintro ⟨sx, p, rfl, rfl, h⟩
    exact h

private theorem evalBuiltinRel_stringLength_iff (n x : Value) :
    evalBuiltinRel (swrlb "stringLength") [n, x] = true ↔
      ∃ s, x = .string s ∧ n = .number (Rat.ofInt (Int.ofNat s.length)) := by
  rw [evalBuiltinRel_stringLength]
  cases hx : extractString? x with
  | none =>
    simp only [Option.map_none, beq_iff_eq, reduceCtorEq, false_iff, not_exists, not_and]
    intro s hs
    rw [← extractString?_eq_some] at hs
    rw [hs] at hx; cases hx
  | some s =>
    have hs := extractString?_eq_some.mp hx
    simp only [Option.map_some, beq_iff_eq, Option.some.injEq]
    constructor
    · intro h; exact ⟨s, hs, h.symm⟩
    · rintro ⟨s', hs', rfl⟩
      rw [hs] at hs'
      cases hs'
      rfl

private theorem realFacet_pattern_iff (x pat : Value) :
    realFacetSpace (xsd "string") (xsd "pattern") (.inl pat) (.inl x) ↔
      evalBuiltinRel (swrlb "matches") [x, pat] = true := by
  have h1 : lengthFacet (xsd "pattern") = none := rfl
  have h2 : xsd "pattern" ≠ rdf "langRange" := by decide
  rw [evalBuiltinRel_matches_iff]
  cases pat <;> cases x <;>
    simp [realFacetSpace, facetSpace, Value.isIrrationalWitness, valueSpace_string_iff, h1, h2]
  constructor
  · rintro ⟨rfl, rfl, h⟩; exact ⟨_, ⟨rfl, rfl⟩, _, ⟨rfl, rfl⟩, h⟩
  · rintro ⟨_, ⟨rfl, rfl⟩, _, ⟨rfl, rfl⟩, h⟩; exact ⟨rfl, rfl, h⟩

private theorem realFacet_length_iff (n x : Value) :
    realFacetSpace (xsd "string") (xsd "length") (.inl n) (.inl x) ↔
      evalBuiltinRel (swrlb "stringLength") [n, x] = true := by
  have h1 : lengthFacet (xsd "length") = some .length := rfl
  have h2 : orderFacet (xsd "length") = none := rfl
  rw [evalBuiltinRel_stringLength_iff]
  cases n <;> cases x <;>
    simp [realFacetSpace, facetSpace, Value.isIrrationalWitness, valueSpace_string_iff, h1, h2,
      LengthFacet.holds]
  · constructor
    · rintro ⟨hd, hn, rfl, hl⟩
      exact ⟨_, ⟨rfl, rfl⟩, ((ofNat_eq_iff _ _).mpr ⟨hd, Rat.num_nonneg.mpr hn, hl⟩).symm⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, h⟩
      obtain ⟨hd, hn, hl⟩ := (ofNat_eq_iff _ _).mp h.symm
      exact ⟨hd, Rat.num_nonneg.mp hn, rfl, hl⟩
  · intro _ _
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

private theorem evalBuiltinOutput_shape {b : IRI} {ins : List Value} {v : Value}
    (h : evalBuiltinOutput? b ins = some v) :
    (∃ q, v = .number q) ∨ (∃ x, v = .boolean x) ∨ (∃ s, v = .string s) := by
  by_cases h0 : b = swrlb "add"
  · subst h0
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h1 : b = swrlb "subtract"
  · subst h1
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h2 : b = swrlb "multiply"
  · subst h2
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h3 : b = swrlb "divide"
  · subst h3
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h4 : b = swrlb "integerDivide"
  · subst h4
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h5 : b = swrlb "mod"
  · subst h5
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h6 : b = swrlb "unaryPlus"
  · subst h6
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h7 : b = swrlb "unaryMinus"
  · subst h7
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h8 : b = swrlb "abs"
  · subst h8
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h9 : b = swrlb "ceiling"
  · subst h9
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h10 : b = swrlb "floor"
  · subst h10
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h11 : b = swrlb "round"
  · subst h11
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h12 : b = swrlb "pow"
  · subst h12
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h13 : b = swrlb "roundHalfToEven"
  · subst h13
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h14 : b = swrlb "booleanNot"
  · subst h14
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h15 : b = swrlb "stringConcat"
  · subst h15
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h16 : b = swrlb "substring"
  · subst h16
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h17 : b = swrlb "stringLength"
  · subst h17
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h18 : b = swrlb "normalizeSpace"
  · subst h18
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h19 : b = swrlb "translate"
  · subst h19
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h20 : b = swrlb "substringBefore"
  · subst h20
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h21 : b = swrlb "substringAfter"
  · subst h21
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h22 : b = swrlb "replace"
  · subst h22
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h23 : b = swrlb "upperCase"
  · subst h23
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  by_cases h24 : b = swrlb "lowerCase"
  · subst h24
    simp [evalBuiltinOutput?, swrlb] at h
    repeat' split at h
    all_goals first
      | (cases h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
         first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, rfl⟩ := h; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr ⟨_, rfl⟩))
      | cases h
  simp [evalBuiltinOutput?, beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7, beq_false_of_ne h8, beq_false_of_ne h9, beq_false_of_ne h10, beq_false_of_ne h11, beq_false_of_ne h12, beq_false_of_ne h13, beq_false_of_ne h14, beq_false_of_ne h15, beq_false_of_ne h16, beq_false_of_ne h17, beq_false_of_ne h18, beq_false_of_ne h19, beq_false_of_ne h20, beq_false_of_ne h21, beq_false_of_ne h22, beq_false_of_ne h23, beq_false_of_ne h24] at h

/-- Every built-in output is a value of some datatype. -/
theorem evalBuiltinOutput_typed {b : IRI} {ins : List Value} {v : Value}
    (h : evalBuiltinOutput? b ins = some v) :
    v.isIrrationalWitness = false ∧ ∃ t, valueSpace t v := by
  rcases evalBuiltinOutput_shape h with ⟨q, rfl⟩ | ⟨x, rfl⟩ | ⟨s, rfl⟩
  · exact ⟨rfl, owlReal, (valueSpace_real_iff _).mpr (.inl ⟨q, rfl⟩)⟩
  · exact ⟨rfl, xsd "boolean", (valueSpace_boolean_iff _).mpr ⟨x, rfl⟩⟩
  · exact ⟨rfl, xsd "string", (valueSpace_string_iff _).mpr ⟨s, rfl⟩⟩

theorem evalBuiltinRel_output_iff {b : IRI} {ins : List Value} {out : Value}
    (hp : isPredicateBuiltin b = false) :
    evalBuiltinRel b (out :: ins) = true ↔ evalBuiltinOutput? b ins = some out := by
  simp only [isPredicateBuiltin, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hp
  unfold evalBuiltinRel
  simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4,
    beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7, beq_false_of_ne h8,
    beq_false_of_ne h9, beq_false_of_ne h10, beq_false_of_ne h11, beq_false_of_ne h12]

theorem isPredicateBuiltin_of_functional {b : IRI} (h : isFunctionalBuiltin b = true) :
    isPredicateBuiltin b = false := by
  cases hp : isPredicateBuiltin b
  · rfl
  · exfalso
    simp only [isPredicateBuiltin, Bool.or_eq_true, beq_iff_eq, or_assoc] at hp
    rcases hp with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> subst h' <;>
      simp [isFunctionalBuiltin, swrlb] at h

private theorem builtinOrder?_of_functional {b : IRI} (h : isFunctionalBuiltin b = true) :
    builtinOrder? b = none := by
  cases hord : builtinOrder? b with
  | none => rfl
  | some ord =>
    exfalso
    rcases builtinOrder?_cases hord with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [isFunctionalBuiltin, swrlb] at h

section Transfer

private theorem map_comp' {α β γ : Type} (g : α → β) (h : β → γ) (l : List α) :
    l.map (fun v => h (g v)) = (l.map g).map h := by
  induction l <;> simp_all

variable {i : Interpretation datatypeMap} {j : Interpretation realDatatypeMap}

private theorem toReal_pre (f : i.Data → j.Data) (hinj : ∀ x y, f x = f y → x = y)
    (hemb : ∀ v, j.embedValue (.inl v) = f (i.embedValue v))
    (hcut : ∀ c y, j.embedValue (.inr c) ≠ f y) {rv : RealValue} {x : i.Data}
    (h : j.embedValue rv = f x) : ∃ v, rv = .inl v ∧ i.embedValue v = x := by
  cases rv with
  | inl v => exact ⟨v, rfl, hinj _ _ ((hemb v).symm.trans h)⟩
  | inr c => exact absurd h (hcut c x)

/-- **From the real map back to `datatypeMap`.** If `j` holds the data of `i` through an
    injection `f` that sends each value to its value and misses the irrational cuts, then a
    built-in that holds in `j` on data of `i` holds in `i`. -/
theorem realBuiltinSem_pull (f : i.Data → j.Data) (hinj : ∀ x y, f x = f y → x = y)
    (hemb : ∀ v, j.embedValue (.inl v) = f (i.embedValue v))
    (hcut : ∀ c y, j.embedValue (.inr c) ≠ f y) (b : IRI) (xs : List i.Data)
    (h : realBuiltinSem j b (xs.map f)) : stdBuiltinSem i b xs := by
  have pre := @toReal_pre _ _ f hinj hemb hcut
  unfold realBuiltinSem at h
  unfold stdBuiltinSem
  by_cases he : (b == swrlb "equal") = true
  · rw [ite_eq_left he] at h ⊢
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp only [List.map] at h ⊢
    exact hinj _ _ h
  rw [ite_eq_right he] at h ⊢
  by_cases hn : (b == swrlb "notEqual") = true
  · rw [ite_eq_left hn] at h ⊢
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp only [List.map] at h ⊢
    exact fun hxy => h (hxy ▸ rfl)
  rw [ite_eq_right hn] at h ⊢
  split at h
  · rename_i ord hord
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp only [List.map] at h
    obtain ⟨v, bnd, hv, hb, hr⟩ := h
    obtain ⟨v', rfl, rfl⟩ := pre hv
    obtain ⟨b', rfl, rfl⟩ := pre hb
    exact ⟨[v', b'], rfl, by rw [evalBuiltinRel_order hord]; exact stdOrdered_of_realOrdered hr⟩
  by_cases hm : (b == swrlb "matches") = true
  · rw [ite_eq_left hm] at h
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp only [List.map] at h
    obtain ⟨bnd, v, hb, hv, hr⟩ := h
    obtain ⟨v', rfl, rfl⟩ := pre hv
    obtain ⟨b', rfl, rfl⟩ := pre hb
    rw [beq_iff_eq.mp hm]
    exact ⟨[v', b'], rfl, (realFacet_pattern_iff v' b').mp hr⟩
  rw [ite_eq_right hm] at h
  by_cases hl : (b == swrlb "stringLength") = true
  · rw [ite_eq_left hl] at h
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp only [List.map] at h
    obtain ⟨bnd, v, hb, hv, hr⟩ := h
    obtain ⟨v', rfl, rfl⟩ := pre hv
    obtain ⟨b', rfl, rfl⟩ := pre hb
    rw [beq_iff_eq.mp hl]
    exact ⟨[b', v'], rfl, (realFacet_length_iff b' v').mp hr⟩
  rw [ite_eq_right hl] at h
  obtain ⟨vs, hvs, hev⟩ := h
  refine ⟨vs, ?_, hev⟩
  have : vs.map (fun v => j.embedValue (.inl v)) = (vs.map i.embedValue).map f := by
    simp only [hemb]
    exact map_comp' i.embedValue f vs
  rw [this] at hvs
  exact (List.map_inj_right hinj).mp hvs

/-- A functional built-in whose output holds in `j` on data of `i` outputs data of `i`. -/
theorem realBuiltinSem_output (f : i.Data → j.Data) (hinj : ∀ x y, f x = f y → x = y)
    (hemb : ∀ v, j.embedValue (.inl v) = f (i.embedValue v))
    (hcut : ∀ c y, j.embedValue (.inr c) ≠ f y) {b : IRI}
    (hb : isFunctionalBuiltin b = true ∨ b = swrlb "equal") (z : j.Data) (xs : List i.Data)
    (h : realBuiltinSem j b (z :: xs.map f)) : ∃ y, f y = z := by
  have pre := @toReal_pre _ _ f hinj hemb hcut
  unfold realBuiltinSem at h
  rcases hb with hf | rfl
  · have hp := isPredicateBuiltin_of_functional hf
    simp only [isPredicateBuiltin, Bool.or_eq_false_iff] at hp
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, h12⟩ := hp
    rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2])] at h
    rw [builtinOrder?_of_functional hf] at h
    simp only at h
    rw [ite_eq_right (by simp [h12])] at h
    by_cases hl : (b == swrlb "stringLength") = true
    · rw [ite_eq_left hl] at h
      rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp only [List.map] at h
      obtain ⟨bnd, v, hbnd, -, hr⟩ := h
      cases bnd with
      | inl b' => exact ⟨i.embedValue b', by rw [← hbnd, hemb]⟩
      | inr c =>
        exfalso
        have : xsd "string" ≠ owlReal := by decide
        cases v with
        | inl v => cases v <;> simp_all [realFacetSpace]
        | inr _ => simp_all [realFacetSpace]
    · rw [ite_eq_right hl] at h
      obtain ⟨vs, hvs, -⟩ := h
      cases vs with
      | nil => cases hvs
      | cons v0 vs =>
        obtain ⟨rfl, -⟩ := List.cons.inj hvs
        exact ⟨i.embedValue v0, (hemb v0).symm⟩
  · rw [ite_eq_left (by simp)] at h
    rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp only [List.map] at h
    exact ⟨x, h.symm⟩

end Transfer

section TransferBack

variable {j : Interpretation realDatatypeMap} {k : Interpretation datatypeMap}

private theorem ofReal_pre (f : j.Data → k.Data) (hinj : ∀ x y, f x = f y → x = y)
    (P : Value → Prop) (hemb : ∀ v, P v → k.embedValue v = f (j.embedValue (.inl v)))
    (hbad : ∀ v y, ¬ P v → k.embedValue v ≠ f y) {v : Value} {x : j.Data}
    (h : k.embedValue v = f x) : P v ∧ j.embedValue (.inl v) = x := by
  by_cases hp : P v
  · exact ⟨hp, hinj _ _ ((hemb v hp).symm.trans h)⟩
  · exact absurd h (hbad v x hp)

private theorem ofReal_pre_list (f : j.Data → k.Data) (hinj : ∀ x y, f x = f y → x = y)
    (P : Value → Prop) (hemb : ∀ v, P v → k.embedValue v = f (j.embedValue (.inl v)))
    (hbad : ∀ v y, ¬ P v → k.embedValue v ≠ f y) :
    ∀ {vs : List Value} {xs : List j.Data}, xs.map f = vs.map k.embedValue →
      (∀ v ∈ vs, P v) ∧ xs = vs.map (fun v => j.embedValue (.inl v))
  | [], [], _ => ⟨by simp, rfl⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | v :: vs, x :: xs, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    obtain ⟨hp, hx⟩ := ofReal_pre f hinj P hemb hbad h1.symm
    obtain ⟨hps, hxs⟩ := ofReal_pre_list f hinj P hemb hbad h2
    refine ⟨fun w hw => ?_, by rw [hxs, ← hx]; rfl⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hp
    · exact hps w hw

/-- **From `datatypeMap` to the real map.** If `k` holds the data of `j` through an injection
    `f`, sends each value of some datatype (`P`) to its value and the other values outside
    the image, then a built-in that holds in `k` on data of `j` holds in `j`. -/
theorem stdBuiltinSem_pull (f : j.Data → k.Data) (hinj : ∀ x y, f x = f y → x = y)
    (P : Value → Prop) (hP : ∀ v, P v → v.isIrrationalWitness = false ∧ ∃ t, valueSpace t v)
    (hemb : ∀ v, P v → k.embedValue v = f (j.embedValue (.inl v)))
    (hbad : ∀ v y, ¬ P v → k.embedValue v ≠ f y) (b : IRI) (xs : List j.Data)
    (h : stdBuiltinSem k b (xs.map f)) : realBuiltinSem j b xs := by
  unfold stdBuiltinSem at h
  unfold realBuiltinSem
  by_cases he : (b == swrlb "equal") = true
  · rw [ite_eq_left he] at h ⊢
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp only [List.map] at h ⊢
    exact hinj _ _ h
  rw [ite_eq_right he] at h ⊢
  by_cases hn : (b == swrlb "notEqual") = true
  · rw [ite_eq_left hn] at h ⊢
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp only [List.map] at h ⊢
    exact fun hxy => h (hxy ▸ rfl)
  rw [ite_eq_right hn] at h ⊢
  obtain ⟨vs, hvs, hev⟩ := h
  obtain ⟨hps, rfl⟩ := ofReal_pre_list f hinj P hemb hbad hvs
  split
  · rename_i ord hord
    rcases builtinOrder?_cases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vs⟩⟩⟩ <;>
      first
        | (simp [evalBuiltinRel, swrlb] at hev; done)
        | (simp only [List.map]
           refine ⟨.inl v1, .inl v2, rfl, rfl, realOrdered_of_stdOrdered
             (hP v2 (hps v2 (by simp))).2 (hP v1 (hps v1 (by simp))).2 ?_⟩
           rw [← evalBuiltinRel_order hord]
           exact hev)
  by_cases hm : (b == swrlb "matches") = true
  · rw [ite_eq_left hm]
    rw [beq_iff_eq.mp hm] at hev
    rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vs⟩⟩⟩ <;>
      first
        | (simp [evalBuiltinRel, swrlb] at hev; done)
        | exact ⟨.inl v2, .inl v1, rfl, rfl, (realFacet_pattern_iff v1 v2).mpr hev⟩
  rw [ite_eq_right hm]
  by_cases hl : (b == swrlb "stringLength") = true
  · rw [ite_eq_left hl]
    rw [beq_iff_eq.mp hl] at hev
    rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vs⟩⟩⟩ <;>
      first
        | (simp [evalBuiltinRel, evalBuiltinOutput?, swrlb] at hev; done)
        | exact ⟨.inl v1, .inl v2, rfl, rfl, (realFacet_length_iff v1 v2).mpr hev⟩
  rw [ite_eq_right hl]
  exact ⟨vs, rfl, hev⟩

/-- A functional built-in whose output holds in `k` on data of `j` outputs data of `j`. -/
theorem stdBuiltinSem_output (f : j.Data → k.Data) (hinj : ∀ x y, f x = f y → x = y)
    (P : Value → Prop) (hP : ∀ v, (v.isIrrationalWitness = false ∧ ∃ t, valueSpace t v) → P v)
    (hemb : ∀ v, P v → k.embedValue v = f (j.embedValue (.inl v))) {b : IRI}
    (hb : isFunctionalBuiltin b = true ∨ b = swrlb "equal") (z : k.Data) (xs : List j.Data)
    (h : stdBuiltinSem k b (z :: xs.map f)) : ∃ y, f y = z := by
  unfold stdBuiltinSem at h
  rcases hb with hf | rfl
  · have hp := isPredicateBuiltin_of_functional hf
    have hp' := hp
    simp only [isPredicateBuiltin, Bool.or_eq_false_iff] at hp'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hp'
    rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2])] at h
    obtain ⟨vs, hvs, hev⟩ := h
    cases vs with
    | nil => cases hvs
    | cons v0 vs =>
      obtain ⟨rfl, -⟩ := List.cons.inj hvs
      have hout := (evalBuiltinRel_output_iff hp).mp hev
      exact ⟨j.embedValue (.inl v0), (hemb v0 (hP v0 (evalBuiltinOutput_typed hout))).symm⟩
  · rw [ite_eq_left (by simp)] at h
    rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp only [List.map] at h
    exact ⟨x, h.symm⟩

end TransferBack

section Engine

/-! ### The concrete evaluator against the official semantics

`propagateBuiltinsAux` evaluates built-ins on decoded literal values. On non-temporal built-ins
and values of some datatype these lemmas tie it to `realBuiltinSem`. -/

/-- On embedded values, `stdBuiltinSem` is `evalBuiltinRel`. -/
theorem stdBuiltinSem_values_iff (i : Interpretation datatypeMap) (b : IRI) (vs : List Value) :
    stdBuiltinSem i b (vs.map i.embedValue) ↔ evalBuiltinRel b vs = true := by
  have inj : ∀ {a c : Value}, i.embedValue a = i.embedValue c ↔ a = c :=
    fun {a c} => ⟨fun h => i.embedValue_injective h, fun h => h ▸ rfl⟩
  unfold stdBuiltinSem
  by_cases he : (b == swrlb "equal") = true
  · rw [ite_eq_left he, beq_iff_eq.mp he]
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp [List.map, evalBuiltinRel, inj]
  rw [ite_eq_right he]
  by_cases hn : (b == swrlb "notEqual") = true
  · rw [ite_eq_left hn, beq_iff_eq.mp hn]
    have hne : swrlb "notEqual" ≠ swrlb "equal" := by decide
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp [List.map, evalBuiltinRel, inj, hne]
  rw [ite_eq_right hn]
  constructor
  · rintro ⟨ws, hmap, hrel⟩
    have hEq : vs = ws := by
      clear hrel
      induction vs generalizing ws with
      | nil => cases ws <;> simp [List.map] at hmap ⊢
      | cons v vs ih =>
        cases ws with
        | nil => simp [List.map] at hmap
        | cons w ws =>
          simp only [List.map, List.cons.injEq] at hmap
          rw [i.embedValue_injective hmap.1, ih ws hmap.2]
    rw [hEq]; exact hrel
  · intro hrel
    exact ⟨vs, rfl, hrel⟩

/-! ### Arithmetic built-ins on numbers -/

private theorem extractRats_map : ∀ qs : List Rat, extractRats (qs.map Value.number) = some qs
  | [] => rfl
  | q :: qs => by simp [extractRats, extractRats_map qs]

private theorem extractRats_some : ∀ {vs : List Value} {qs : List Rat},
    extractRats vs = some qs → vs = qs.map Value.number
  | [], qs, h => by cases h; rfl
  | v :: vs, qs, h => by
    cases v with
    | number q =>
      obtain ⟨qs', h', rfl⟩ := Option.map_eq_some_iff.mp h
      rw [extractRats_some h']; rfl
    | _ => cases h

theorem evalBuiltinOutput_add (q : Rat) (qs : List Rat) :
    evalBuiltinOutput? (swrlb "add") ((q :: qs).map .number) =
      some (.number (qs.foldl (· + ·) q)) := by
  show (match extractRats ((q :: qs).map Value.number) with
    | some (q :: qs) => some (Value.number (qs.foldl (· + ·) q))
    | _ => none) = _
  rw [extractRats_map]

theorem evalBuiltinOutput_multiply (q : Rat) (qs : List Rat) :
    evalBuiltinOutput? (swrlb "multiply") ((q :: qs).map .number) =
      some (.number (qs.foldl (· * ·) q)) := by
  show (match extractRats ((q :: qs).map Value.number) with
    | some (q :: qs) => some (Value.number (qs.foldl (· * ·) q))
    | _ => none) = _
  rw [extractRats_map]

/-- Built-ins that compute a number from numbers. -/
def arithBuiltins : List IRI :=
  [swrlb "add", swrlb "subtract", swrlb "multiply", swrlb "divide", swrlb "unaryPlus",
   swrlb "unaryMinus", swrlb "abs", swrlb "ceiling", swrlb "floor", swrlb "round",
   swrlb "integerDivide", swrlb "mod"]

private theorem extractInt?_some {v : Value} {n : Int} (h : extractInt? v = some n) :
    ∃ q, v = .number q := by
  cases v with
  | number q => exact ⟨q, rfl⟩
  | _ => cases h

theorem arithBuiltin_numbers {b : IRI} (hb : b ∈ arithBuiltins) {ins : List Value} {out : Value}
    (h : evalBuiltinOutput? b ins = some out) :
    (∃ q, out = .number q) ∧ ∀ v ∈ ins, ∃ q, v = .number q := by
  have hr : ∀ {op : Rat → List Rat → Rat}, (match extractRats ins with
      | some (q :: qs) => some (Value.number (op q qs))
      | _ => none) = some out → (∃ q, out = .number q) ∧ ∀ v ∈ ins, ∃ q, v = .number q := by
    intro op h
    split at h
    · rename_i q qs he
      cases h
      refine ⟨⟨_, rfl⟩, fun v hv => ?_⟩
      rw [extractRats_some he] at hv
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
      exact ⟨x, rfl⟩
    · cases h
  simp only [arithBuiltins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr (op := fun q qs => qs.foldl (· + ·) q) h
  · simp [evalBuiltinOutput?, swrlb] at h
    split at h <;> first | cases h | skip
    exact ⟨⟨_, rfl⟩, by simp⟩
  · exact hr (op := fun q qs => qs.foldl (· * ·) q) h
  · simp [evalBuiltinOutput?, swrlb] at h
    split at h <;> first | cases h | skip
    simp only [Option.ite_none_left_eq_some, Option.some.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨⟨_, rfl⟩, by simp⟩
  iterate 6
    · simp [evalBuiltinOutput?, swrlb] at h
      split at h <;> first | cases h | skip
      exact ⟨⟨_, rfl⟩, by simp⟩
  iterate 2
    · simp [evalBuiltinOutput?, swrlb] at h
      split at h <;> first | cases h | skip
      split at h <;> first | cases h | skip
      rename_i h1 h2
      obtain ⟨x, rfl⟩ := extractInt?_some h1
      obtain ⟨y, rfl⟩ := extractInt?_some h2
      simp only [Option.ite_none_left_eq_some, Option.some.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨⟨_, rfl⟩, by simp⟩

variable (j : Interpretation realDatatypeMap)

/-- On values of some datatype, `realBuiltinSem` is `evalBuiltinRel`. -/
theorem realBuiltinSem_values_iff (b : IRI) (vs : List Value)
    (ht : ∀ v ∈ vs, ∃ t, valueSpace t v) :
    realBuiltinSem j b (vs.map fun v => j.embedValue (.inl v)) ↔ evalBuiltinRel b vs = true := by
  have inj : ∀ {a c : Value}, j.embedValue (.inl a) = j.embedValue (.inl c) ↔ a = c :=
    fun {a c} => ⟨fun h => Sum.inl.inj (j.embedValue_injective h), fun h => h ▸ rfl⟩
  unfold realBuiltinSem
  by_cases he : (b == swrlb "equal") = true
  · rw [ite_eq_left he, beq_iff_eq.mp he]
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp [evalBuiltinRel, inj]
  rw [ite_eq_right he]
  by_cases hn : (b == swrlb "notEqual") = true
  · rw [ite_eq_left hn, beq_iff_eq.mp hn]
    have hne : swrlb "notEqual" ≠ swrlb "equal" := by decide
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp [evalBuiltinRel, inj, hne]
  rw [ite_eq_right hn]
  split
  · rename_i ord hord
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
    · rcases builtinOrder?_cases hord with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        simp [evalBuiltinRel]
    · rcases builtinOrder?_cases hord with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        simp [evalBuiltinRel]
    · simp only [List.map, evalBuiltinRel_order hord]
      constructor
      · rintro ⟨v, bnd, hv, hb, hr⟩
        cases v with
        | inr _ => exact absurd hv (fun h => by cases j.embedValue_injective h)
        | inl v =>
          cases bnd with
          | inr _ => exact absurd hb (fun h => by cases j.embedValue_injective h)
          | inl bnd =>
            cases Sum.inl.inj (j.embedValue_injective hv)
            cases Sum.inl.inj (j.embedValue_injective hb)
            exact stdOrdered_of_realOrdered hr
      · intro h
        exact ⟨.inl x, .inl y, rfl, rfl, realOrdered_of_stdOrdered (ht y (by simp))
          (ht x (by simp)) h⟩
    · rcases builtinOrder?_cases hord with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        simp [evalBuiltinRel]
  by_cases hm : (b == swrlb "matches") = true
  · rw [ite_eq_left hm, beq_iff_eq.mp hm]
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
    · simp [evalBuiltinRel]
    · simp [evalBuiltinRel]
    · simp only [List.map, stringFacetRelation]
      constructor
      · rintro ⟨bnd, v, hb, hv, hr⟩
        cases v with
        | inr _ => exact absurd hv (fun h => by cases j.embedValue_injective h)
        | inl v =>
          cases bnd with
          | inr _ => exact absurd hb (fun h => by cases j.embedValue_injective h)
          | inl bnd =>
            cases Sum.inl.inj (j.embedValue_injective hv)
            cases Sum.inl.inj (j.embedValue_injective hb)
            exact (realFacet_pattern_iff _ _).mp hr
      · intro h; exact ⟨.inl y, .inl x, rfl, rfl, (realFacet_pattern_iff _ _).mpr h⟩
    · simp [evalBuiltinRel]
  rw [ite_eq_right hm]
  by_cases hl : (b == swrlb "stringLength") = true
  · rw [ite_eq_left hl, beq_iff_eq.mp hl]
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
    · simp [evalBuiltinRel]
    · simp [evalBuiltinRel, evalBuiltinOutput?, swrlb]
    · simp only [List.map, stringFacetRelation]
      constructor
      · rintro ⟨bnd, v, hb, hv, hr⟩
        cases v with
        | inr _ => exact absurd hv (fun h => by cases j.embedValue_injective h)
        | inl v =>
          cases bnd with
          | inr _ => exact absurd hb (fun h => by cases j.embedValue_injective h)
          | inl bnd =>
            cases Sum.inl.inj (j.embedValue_injective hv)
            cases Sum.inl.inj (j.embedValue_injective hb)
            exact (realFacet_length_iff _ _).mp hr
      · intro h; exact ⟨.inl x, .inl y, rfl, rfl, (realFacet_length_iff _ _).mpr h⟩
    · simp [evalBuiltinRel, evalBuiltinOutput?, swrlb]
  rw [ite_eq_right hl]
  constructor
  · rintro ⟨ws, hws, hev⟩
    have : ws = vs := (List.map_inj_right fun a c h => Sum.inl.inj (j.embedValue_injective h)).mp
      (by simpa using hws.symm)
    exact this ▸ hev
  · intro h; exact ⟨vs, rfl, h⟩

/-- A functional built-in that holds in `j` on values of some datatype outputs a value, the one
    `evalBuiltinOutput?` computes. -/
theorem realBuiltinSem_functional_output {b : IRI} (hb : isFunctionalBuiltin b = true)
    (z : j.Data) (ins : List Value) (ht : ∀ v ∈ ins, ∃ t, valueSpace t v)
    (h : realBuiltinSem j b (z :: ins.map fun v => j.embedValue (.inl v))) :
    ∃ out, evalBuiltinOutput? b ins = some out ∧ z = j.embedValue (.inl out) := by
  have hp := isPredicateBuiltin_of_functional hb
  have hp' := hp
  simp only [isPredicateBuiltin, Bool.or_eq_false_iff] at hp'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, h12⟩ := hp'
  have hrel : ∃ w, z = j.embedValue (.inl w) ∧ evalBuiltinRel b (w :: ins) = true := by
    unfold realBuiltinSem at h
    rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2]), builtinOrder?_of_functional hb] at h
    simp only at h
    rw [ite_eq_right (by simp [h12])] at h
    by_cases hl : (b == swrlb "stringLength") = true
    · rw [ite_eq_left hl] at h
      rw [beq_iff_eq.mp hl]
      rcases ins with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp only [List.map] at h
      obtain ⟨bnd, v, hbnd, hv, hr⟩ := h
      cases bnd with
      | inr c =>
        exfalso
        have : xsd "string" ≠ owlReal := by decide
        cases v with
        | inl v => cases v <;> simp_all [realFacetSpace]
        | inr _ => simp_all [realFacetSpace]
      | inl b' =>
        cases v with
        | inr _ => exact absurd hv (fun h => by cases j.embedValue_injective h)
        | inl v =>
          cases Sum.inl.inj (j.embedValue_injective hv)
          exact ⟨b', hbnd.symm, (realFacet_length_iff _ _).mp hr⟩
    · rw [ite_eq_right hl] at h
      obtain ⟨vs, hvs, hev⟩ := h
      cases vs with
      | nil => cases hvs
      | cons v0 vs =>
        obtain ⟨rfl, hrest⟩ := List.cons.inj hvs
        have : vs = ins := (List.map_inj_right fun a c h => Sum.inl.inj (j.embedValue_injective h)).mp
          (by simpa using hrest.symm)
        subst this
        exact ⟨v0, rfl, hev⟩
  obtain ⟨w, rfl, hrel⟩ := hrel
  exact ⟨w, (evalBuiltinRel_output_iff hp).mp hrel, rfl⟩

end Engine

private theorem owl_beq (x y : Value) : (BuiltinValue.owl x == BuiltinValue.owl y) = (x == y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have h1 : (BuiltinValue.owl x == BuiltinValue.owl y) = false := by simp [hxy]
    rw [h1]; symm
    cases hb : (x == y)
    · rfl
    · exact absurd (LawfulBEq.eq_of_beq hb) hxy

/-- The concrete evaluator agrees with `evalBuiltinRel` on non-temporal built-ins over values. -/
theorem evalConcreteBuiltinRel_owl {b : IRI} (hb : isTemporalBuiltin b = false) (vs : List Value) :
    evalConcreteBuiltinRel b (vs.map .owl) = evalBuiltinRel b vs := by
  have hm : (vs.map BuiltinValue.owl).mapM (fun | .owl v => some v | _ => none) = some vs := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [List.mapM_cons, ih]
  unfold evalConcreteBuiltinRel
  by_cases he : (b == swrlb "equal") = true
  · rw [ite_eq_left he, beq_iff_eq.mp he]
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp [evalBuiltinRel]
    exact owl_beq x y
  rw [ite_eq_right he]
  by_cases hn : (b == swrlb "notEqual") = true
  · rw [ite_eq_left hn, beq_iff_eq.mp hn]
    have hne : swrlb "notEqual" ≠ swrlb "equal" := by decide
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp [evalBuiltinRel, hne]
    simp only [bne, owl_beq x y]
  rw [ite_eq_right hn, hb]
  simp only [Bool.false_eq_true, ↓reduceIte, hm]

/-- The same for outputs. -/
theorem evalConcreteBuiltinOutput_owl {b : IRI} (hb : isTemporalBuiltin b = false) (vs : List Value) :
    evalConcreteBuiltinOutput? b (vs.map .owl) = (evalBuiltinOutput? b vs).map .owl := by
  have hm : (vs.map BuiltinValue.owl).mapM (fun | .owl v => some v | _ => none) = some vs := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [List.mapM_cons, ih]
  simp [evalConcreteBuiltinOutput?, hb, hm]

private theorem parseDuration_ne_owl (str : String) (v : Value) :
    parseDuration str ≠ some (.owl v) := by
  intro h
  unfold parseDuration at h
  repeat' (first
    | (obtain ⟨_, h⟩ := h)
    | (simp only [bind, Option.bind_eq_some_iff, Prod.exists] at h)
    | split at h)
  all_goals simp_all

/-- A literal the concrete evaluator decodes to an OWL value has that value. -/
theorem decodeBuiltinLiteral_owl {l : Literal} {v : Value}
    (h : decodeBuiltinLiteral? l = some (.owl v)) : decodeLiteral l = some v := by
  unfold decodeBuiltinLiteral? at h
  split at h
  · cases hp : parseDate l.lexical <;> simp [hp] at h
  split at h
  · cases hp : parseTime l.lexical <;> simp [hp] at h
  split at h
  · split at h <;> cases h
  split at h
  · split at h <;> cases h
  split at h
  · exact absurd h (parseDuration_ne_owl _ _)
  · cases hd : decodeLiteral l <;> simp_all


#print axioms builtinToDataRange_real_iff
#print axioms evalBuiltinRel_of_output
#print axioms realBuiltinSem_add_nat_succ_iff
#print axioms builtinToDataRange_equal_iff
#print axioms builtinToDataRange_notEqual_iff

/-! ### Cutting a comparison at a constant

`x > y` follows from `x ≥ c` and `c > y`, and from `x > c` and `c ≥ y`; likewise for the other
three comparisons. A rule whose body compares two data variables so gives rules that compare each
of them with a constant. -/

/-- The non-strict form of an ordering built-in. -/
def weakOrderBuiltin? (b : IRI) : Option IRI :=
  if b == swrlb "greaterThan" || b == swrlb "greaterThanOrEqual" then
    some (swrlb "greaterThanOrEqual")
  else if b == swrlb "lessThan" || b == swrlb "lessThanOrEqual" then some (swrlb "lessThanOrEqual")
  else none

private def weakOrd : OrderFacet → OrderFacet
  | .minInclusive | .minExclusive => .minInclusive
  | .maxInclusive | .maxExclusive => .maxInclusive

private theorem cutLower (k : IrrationalCut) {p q : Rat} (h : p ≤ q)
    (hq : k.lower q) : k.lower p := by
  by_cases he : p = q
  · exact he ▸ hq
  · exact k.downward (Rat.lt_of_le_of_ne h he) hq

private theorem realOrdered_num_shape {ord : OrderFacet} {c : Rat} {v : RealValue}
    (h : realOrdered ord (.inl (.number c)) v) : (∃ q, v = .inl (.number q)) ∨ ∃ k, v = .inr k := by
  cases v with
  | inr k => exact .inr ⟨k, rfl⟩
  | inl v => cases v <;> simp [realOrdered] at h; exact .inl ⟨_, rfl⟩

private theorem realOrdered_num_shape' {ord : OrderFacet} {c : Rat} {w : RealValue}
    (h : realOrdered ord w (.inl (.number c))) : (∃ q, w = .inl (.number q)) ∨ ∃ k, w = .inr k := by
  cases w with
  | inr k => exact .inr ⟨k, rfl⟩
  | inl v => cases v <;> simp [realOrdered] at h; exact .inl ⟨_, rfl⟩

private theorem realOrdered_cut (ord : OrderFacet) (c : Rat) (w v : RealValue)
    (h : (realOrdered ord (.inl (.number c)) v ∧ realOrdered (weakOrd ord) w (.inl (.number c))) ∨
      (realOrdered (weakOrd ord) (.inl (.number c)) v ∧ realOrdered ord w (.inl (.number c)))) :
    realOrdered ord w v := by
  have hv : (∃ q, v = .inl (.number q)) ∨ ∃ k, v = .inr k := by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact realOrdered_num_shape h
  have hw : (∃ q, w = .inl (.number q)) ∨ ∃ k, w = .inr k := by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact realOrdered_num_shape' h
  rcases hv with ⟨q, rfl⟩ | ⟨k, rfl⟩ <;> rcases hw with ⟨p, rfl⟩ | ⟨j, rfl⟩ <;>
    cases ord <;>
    simp only [realOrdered, weakOrd, OrderFacet.holds, IrrationalCut.atFacet,
      IrrationalCut.atRational, IrrationalCut.atCut] at h ⊢
  -- rational, rational
  · grind
  · grind
  · grind
  · grind
  -- `v` rational, `w` a cut
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact fun hq => h2 (cutLower j h1 hq)
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact cutLower j h1 h2
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact fun hq => h2 (j.downward h1 hq)
    · exact fun hq => h2 (cutLower j h1 hq)
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact j.downward h1 h2
    · exact cutLower j h1 h2
  -- `v` a cut, `w` rational
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact cutLower k h2 h1
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact fun hq => h1 (cutLower k h2 hq)
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact cutLower k h2 h1
    · exact k.downward h2 h1
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact fun hq => h1 (cutLower k h2 hq)
    · exact fun hq => h1 (k.downward h2 hq)
  -- two cuts
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact fun q hq => k.downward (j.separated hq h2) h1
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact fun q hq => j.downward (k.separated hq h1) h2
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨c, h1, h2⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨c, h2, h1⟩

/-- **A comparison holds when it holds across a rational constant.** -/
theorem realBuiltinSem_cut (i : Interpretation realDatatypeMap) {b wk : IRI} {l : Literal}
    {c : Rat} (hwk : weakOrderBuiltin? b = some wk) (hl : decodeLiteral l = some (.number c))
    {x y : i.Data}
    (h : (realBuiltinSem i b [x, i.literalValue l] ∧ realBuiltinSem i wk [i.literalValue l, y]) ∨
      (realBuiltinSem i wk [x, i.literalValue l] ∧ realBuiltinSem i b [i.literalValue l, y])) :
    realBuiltinSem i b [x, y] := by
  obtain ⟨ord, hb, hw⟩ : ∃ ord, builtinOrder? b = some ord ∧
      builtinOrder? wk = some (weakOrd ord) := by
    unfold weakOrderBuiltin? at hwk
    split at hwk
    · rename_i he
      simp only [Option.some.injEq] at hwk
      subst hwk
      rcases Bool.or_eq_true_iff.mp he with he | he <;> rw [beq_iff_eq.mp he]
      · exact ⟨.minExclusive, rfl, rfl⟩
      · exact ⟨.minInclusive, rfl, rfl⟩
    split at hwk
    · rename_i he
      simp only [Option.some.injEq] at hwk
      subst hwk
      rcases Bool.or_eq_true_iff.mp he with he | he <;> rw [beq_iff_eq.mp he]
      · exact ⟨.maxExclusive, rfl, rfl⟩
      · exact ⟨.maxInclusive, rfl, rfl⟩
    · cases hwk
  have key : ∀ {b' : IRI} {o : OrderFacet}, builtinOrder? b' = some o → ∀ s t : i.Data,
      (realBuiltinSem i b' [s, t] ↔
        ∃ v bound, i.embedValue v = s ∧ i.embedValue bound = t ∧ realOrdered o bound v) := by
    intro b' o ho s t
    rcases builtinOrder?_cases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Iff.rfl
  have hc := i.lexicalAgreement l (.inl (.number c)) (realLexical_of_decode hl)
  rw [key hb] at h ⊢
  rw [key hw, key hw, key hb] at h
  rcases h with ⟨⟨v, d, hv, hd, h1⟩, ⟨d', w, hd', hw', h2⟩⟩ | ⟨⟨v, d, hv, hd, h1⟩, ⟨d', w, hd', hw', h2⟩⟩ <;>
    (have e1 := i.embedValue_injective (hd.trans hc)
     have e2 := i.embedValue_injective (hd'.trans hc)
     subst e1 e2)
  · exact ⟨v, w, hv, hw', realOrdered_cut ord c w v (.inl ⟨h1, h2⟩)⟩
  · exact ⟨v, w, hv, hw', realOrdered_cut ord c w v (.inr ⟨h1, h2⟩)⟩

end Sabrina.OWL2.SWRL
