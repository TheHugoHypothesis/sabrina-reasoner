import Sabrina.Semantics.Data.Datatypes.Lexical
import Sabrina.Semantics.Data.Datatypes.DecimalSpace
import Sabrina.Semantics.Data.Datatypes.XMLNames
import Sabrina.Semantics.Data.Datatypes.UnicodeCategories

/-! Value representations, lexical decoders, and facet relations for the
remaining standard OWL 2 DL datatype families: floating-point (`xsd:float`,
`xsd:double`), string subtypes & `rdf:PlainLiteral`, binary (`xsd:hexBinary`,
`xsd:base64Binary`), date/time (`xsd:dateTime`, `xsd:dateTimeStamp`),
`xsd:anyURI`, and `rdf:XMLLiteral`. -/

namespace Sabrina.OWL2.Datatypes

/-- Exact algebraic value space for IEEE-754 floating-point datatypes
(`xsd:float` and `xsd:double` have disjoint copies in `Value`).
`-0.0` and `+0.0` are distinct values per W3C OWL 2 Direct Semantics §4.2,
while `NaN` is incomparable under all order facets. -/
inductive FloatVal where
  | negInf
  | finite (value : Rat) -- nonzero finite value
  | negZero
  | posZero
  | posInf
  | nan
  deriving DecidableEq, Repr

private def pow10Nat (n : Nat) : Nat := 10 ^ n

private def scalePow10 (q : Rat) (exp : Int) : Rat :=
  if exp ≥ 0 then
    mkRat (q.num * (pow10Nat exp.toNat : Int)) q.den
  else
    mkRat q.num (q.den * pow10Nat (-exp).toNat)

/-- The IEEE binary formats used by the OWL 2 datatype map. -/
inductive FloatFormat where
  | binary32
  | binary64

def FloatFormat.precision : FloatFormat → Nat
  | .binary32 => 24
  | .binary64 => 53

def FloatFormat.minExponent : FloatFormat → Int
  | .binary32 => -126
  | .binary64 => -1022

private def FloatFormat.maxExponent : FloatFormat → Int
  | .binary32 => 127
  | .binary64 => 1023

private def scalePow2 (q : Rat) (exp : Int) : Rat :=
  if exp ≥ 0 then
    mkRat (q.num * (2 ^ exp.toNat : Nat)) q.den
  else
    mkRat q.num (q.den * 2 ^ (-exp).toNat)

def roundTiesEven (numerator denominator : Nat) : Nat :=
  let whole := numerator / denominator
  let twiceRemainder := 2 * (numerator % denominator)
  if denominator < twiceRemainder || (denominator == twiceRemainder && whole % 2 == 1)
  then whole + 1
  else whole

/-- Round exact rationals to the format's significand grid, including
subnormals and overflow. Lexical zeros preserve the sign independently. -/
def FloatFormat.round (format : FloatFormat) (value : Rat) : FloatVal :=
  let negative := value.num < 0
  if value.num == 0 then .posZero
  else
    let absValue := mkRat (Int.ofNat value.num.natAbs) value.den
    let estimate := (Int.ofNat value.num.natAbs.log2) - Int.ofNat value.den.log2
    let exponent := if scalePow2 absValue (-estimate) < 1 then estimate - 1 else estimate
    if format.maxExponent < exponent then
      if negative then .negInf else .posInf
    else
      let unitExponent := max exponent format.minExponent - Int.ofNat (format.precision - 1)
      let scaled := scalePow2 absValue (-unitExponent)
      let significand := roundTiesEven scaled.num.natAbs scaled.den
      if significand == 0 then
        if negative then .negZero else .posZero
      else if exponent == format.maxExponent && 2 ^ format.precision ≤ significand then
        if negative then .negInf else .posInf
      else
        let signed := if negative then -Int.ofNat significand else Int.ofNat significand
        .finite (scalePow2 (Rat.ofInt signed) unitExponent)

private def decodeScaledFloat (format : FloatFormat) (negative : Bool) (base : Rat)
    (decimalExponent : Int) : FloatVal :=
  if base.num == 0 then
    if negative then .negZero else .posZero
  else
    -- Opposite extreme exponents can cancel a long mantissa. Estimate the
    -- magnitude from both parts before constructing the power of ten.
    let magnitude := decimalExponent + Int.ofNat (toString base.num.natAbs).length -
      Int.ofNat (toString base.den).length
    if magnitude > 310 then
      if negative then .negInf else .posInf
    else if magnitude < -330 then
      if negative then .negZero else .posZero
    else format.round (scalePow10 base decimalExponent)

/-- Parse XSD float/double lexical space: `INF`, `+INF`, `-INF`, `NaN`, or
decimal/scientific notation rounded to the requested IEEE format. -/
def parseFloatVal (raw : String) (format : FloatFormat := .binary32) : Option FloatVal :=
  if raw == "INF" || raw == "+INF" then some .posInf
  else if raw == "-INF" then some .negInf
  else if raw == "NaN" then some .nan
  else
    let chars := raw.toList
    let (mantissaChars, expChars?) :=
      match chars.span (fun c => c != 'e' && c != 'E') with
      | (m, []) => (m, none)
      | (m, _ :: e) => (m, some e)
    let mantissaStr := String.ofList mantissaChars
    let negativeSign := mantissaChars.head? == some '-'
    match parseDecimal mantissaStr with
    | none => none
    | some base =>
      match expChars? with
      | none => some (decodeScaledFloat format negativeSign base 0)
      | some eChars => (parseInteger (String.ofList eChars)).map
          (decodeScaledFloat format negativeSign base)

/-- One signed IEEE significand interval at a fixed binary scale. -/
structure FloatBand where
  exponent : Int
  lo : Int
  hi : Int

def FloatBand.unit (b : FloatBand) : Rat := (2 : Rat) ^ b.exponent

def FloatBand.value (b : FloatBand) (z : Int) : Rat := (z : Rat) * b.unit

/-- The first exponent band includes the subnormal grid. All other bands
use the normalized significand interval. Negative values use its reflection. -/
def FloatFormat.bandCount (f : FloatFormat) : Nat :=
  (f.maxExponent - f.minExponent + 1).toNat

def FloatFormat.bandAt (f : FloatFormat) (i : Nat) (negative : Bool) : FloatBand :=
  let e := f.minExponent + (i : Int) - ((f.precision - 1 : Nat) : Int)
  let lo : Int := if i == 0 then 1 else Int.ofNat (2 ^ (f.precision - 1))
  let hi : Int := Int.ofNat (2 ^ f.precision - 1)
  if negative then ⟨e, -hi, -lo⟩ else ⟨e, lo, hi⟩

def FloatFormat.bands (format : FloatFormat) : List FloatBand :=
  (List.range format.bandCount).flatMap fun i => [format.bandAt i false, format.bandAt i true]

def FloatFormat.guessBandIndex (f : FloatFormat) (q : Rat) : Nat :=
  let magnitude := mkRat (Int.ofNat q.num.natAbs) q.den
  let estimate := (Int.ofNat q.num.natAbs.log2) - Int.ofNat q.den.log2
  let exponent := if scalePow2 magnitude (-estimate) < 1 then estimate - 1 else estimate
  (max exponent f.minExponent - f.minExponent).toNat

def FloatFormat.guessBand (f : FloatFormat) (q : Rat) : Option FloatBand :=
  let i := f.guessBandIndex q
  if i < f.bandCount then some (f.bandAt i (q.num < 0)) else none

def FloatBand.contains (b : FloatBand) (q : Rat) : Prop :=
  let coord := q / b.unit
  coord.den = 1 ∧ b.lo ≤ coord.num ∧ coord.num ≤ b.hi

instance (b : FloatBand) (q : Rat) : Decidable (b.contains q) :=
  inferInstanceAs (Decidable ((_ : Rat).den = 1 ∧ _ ≤ _ ∧ _ ≤ _))

def FloatFormat.contains (format : FloatFormat) : FloatVal → Prop
  | .finite value =>
    ((format.guessBand value).any (fun b => decide (b.contains value)) ||
      format.bands.any (fun b => decide (b.contains value))) = true
  | _ => True

instance (format : FloatFormat) (value : FloatVal) : Decidable (format.contains value) := by
  cases value <;> unfold FloatFormat.contains <;> infer_instance

/-- Every finite value of the format, band by band. A logical enumeration only:
    callers take it when a witness count exceeds the unit-band family. -/
def FloatFormat.allFinite (f : FloatFormat) : List FloatVal :=
  f.bands.flatMap fun b =>
    (List.range (b.hi - b.lo + 1).toNat).map fun j => .finite (b.value (b.lo + j))

/-- XSD numeric value for order comparisons on non-NaN floats (`-0.0 = +0.0` in order). -/
def FloatVal.le (a b : FloatVal) : Bool :=
  match a, b with
  | .nan, _ | _, .nan => false
  | .negInf, _ => true
  | _, .negInf => false
  | _, .posInf => true
  | .posInf, _ => false
  | .negZero, .negZero | .negZero, .posZero | .posZero, .negZero | .posZero, .posZero => true
  | .negZero, .finite q | .posZero, .finite q => decide ((0 : Rat) ≤ q)
  | .finite q, .negZero | .finite q, .posZero => decide (q ≤ (0 : Rat))
  | .finite p, .finite q => decide (p ≤ q)

def FloatVal.lt (a b : FloatVal) : Bool :=
  match a, b with
  | .nan, _ | _, .nan => false
  | .negInf, .negInf => false
  | .negInf, _ => true
  | _, .negInf => false
  | .posInf, _ => false
  | _, .posInf => true
  | .negZero, .negZero | .negZero, .posZero | .posZero, .negZero | .posZero, .posZero => false
  | .negZero, .finite q | .posZero, .finite q => decide ((0 : Rat) < q)
  | .finite q, .negZero | .finite q, .posZero => decide (q < (0 : Rat))
  | .finite p, .finite q => decide (p < q)

/-! String subtypes and `rdf:PlainLiteral`. -/

def isNormalizedString (s : String) : Bool :=
  s.toList.all fun c => c != '\r' && c != '\n' && c != '\t'

def isToken (s : String) : Bool :=
  isNormalizedString s &&
  match s.toList with
  | [] => true
  | c :: rest =>
    c != ' ' && (rest.getLastD c) != ' ' &&
    !(hasDoubleSpace (c :: rest))
where
  hasDoubleSpace : List Char → Bool
    | ' ' :: ' ' :: _ => true
    | _ :: tail => hasDoubleSpace tail
    | [] => false

def isAsciiAlpha (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def isAsciiAlnum (c : Char) : Bool :=
  isAsciiAlpha c || ('0' ≤ c && c ≤ '9')

def splitOnChar (sep : Char) (cs : List Char) : List (List Char) :=
  let rec go : List Char → List Char → List (List Char)
    | [], cur => [cur.reverse]
    | c :: rest, cur =>
      if c == sep then cur.reverse :: go rest []
      else go rest (c :: cur)
  go cs []

def isLanguageTag (s : String) : Bool :=
  let parts := splitOnChar '-' s.toList
  match parts with
  | [] => false
  | first :: rest =>
    1 ≤ first.length && first.length ≤ 8 && first.all isAsciiAlpha &&
    rest.all fun p => 1 ≤ p.length && p.length ≤ 8 && p.all isAsciiAlnum

def isNameStartChar (c : Char) : Bool :=
  isAsciiAlpha c || c == '_' || c == ':' || XMLNames.inRanges XMLNames.highStarts c.toNat

def isNameChar (c : Char) : Bool :=
  isNameStartChar c || ('0' ≤ c && c ≤ '9') || c == '-' || c == '.' ||
    XMLNames.inRanges XMLNames.highExtras c.toNat

def isNMTOKEN (s : String) : Bool :=
  !s.isEmpty && s.toList.all isNameChar

def isName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => isNameStartChar c && rest.all isNameChar

def isNCName (s : String) : Bool :=
  isName s && !(s.toList.contains ':')

def isAsciiAlphaChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def isAsciiAlnumChar (c : Char) : Bool :=
  isAsciiAlphaChar c || ('0' ≤ c && c ≤ '9')

def languageWitnessChars : Nat → List Char
  | 0 => ['a']
  | n + 1 => 'a' :: '-' :: languageWitnessChars n

def languageWitness (n : Nat) : String := String.ofList (languageWitnessChars n)

/-! ### Character profiles for string datatype counting -/

def isStringControl (c : Char) : Bool := c == '\r' || c == '\n' || c == '\t'

/-- Characters with the same representative have the same contribution to
the string subtype tests. The whitespace controls form one class. -/
def stringCharacterProfile (c : Char) : Char :=
  if isAsciiAlpha c then 'a'
  else if '0' ≤ c ∧ c ≤ '9' then '0'
  else if c = '_' then '_'
  else if c = ':' then ':'
  else if c = '-' then '-'
  else if c = '.' then '.'
  else if c = ' ' then ' '
  else if isStringControl c then '\t'
  else if XMLNames.inRanges XMLNames.highStarts c.toNat then 'À'
  else if XMLNames.inRanges XMLNames.highExtras c.toNat then '·'
  else '!'

def stringCharacterProfiles : List Char := ['a', '0', '_', ':', '-', '.', ' ', '\t', 'À', '·', '!']

structure StringSubtypeFlags where
  normalized : Bool
  token : Bool
  nameToken : Bool
  name : Bool
  ncname : Bool
  language : Bool

def stringSubtypeFlags (s : String) : StringSubtypeFlags :=
  ⟨isNormalizedString s, isToken s, isNMTOKEN s, isName s, isNCName s, isLanguageTag s⟩

/-- Parse `rdf:PlainLiteral` lexical form `text@langTag`. Per W3C rdf:PlainLiteral,
the language tag is lowercased; an empty tag denotes the same value as `xsd:string`. -/
def parsePlainLiteral (raw : String) : Option (String × String) :=
  let rev := raw.toList.reverse
  match rev.span (· != '@') with
  | (_, []) => none
  | (revLang, _ :: revText) =>
    let text := String.ofList revText.reverse
    let lang := String.ofList (revLang.reverse.map Char.toLower)
    if lang.isEmpty || isLanguageTag lang then some (text, lang) else none

/-! Binary datatypes: `xsd:hexBinary` and `xsd:base64Binary`. -/

private def hexNibble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

def parseHexBinary (raw : String) : Option (List UInt8) :=
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | [_] => none
    | hi :: lo :: rest => do
      let h ← hexNibble hi
      let l ← hexNibble lo
      let tail ← go rest
      return UInt8.ofNat (h * 16 + l) :: tail
  go raw.toList

private def base64Val (c : Char) : Option Nat :=
  if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' ≤ c && c ≤ 'z' then some (26 + c.toNat - 'a'.toNat)
  else if '0' ≤ c && c ≤ '9' then some (52 + c.toNat - '0'.toNat)
  else if c == '+' then some 62
  else if c == '/' then some 63
  else none

def parseBase64Binary (raw : String) : Option (List UInt8) :=
  let chars := raw.toList.filter fun c => c != ' ' && c != '\n' && c != '\r' && c != '\t'
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | [c1, c2, '=', '='] => do
      let v1 ← base64Val c1
      let v2 ← base64Val c2
      if v2 % 16 != 0 then none
      else some [UInt8.ofNat (v1 * 4 + v2 / 16)]
    | [c1, c2, c3, '='] => do
      let v1 ← base64Val c1
      let v2 ← base64Val c2
      let v3 ← base64Val c3
      if v3 % 4 != 0 then none
      else some [
        UInt8.ofNat (v1 * 4 + v2 / 16),
        UInt8.ofNat ((v2 % 16) * 16 + v3 / 4)
      ]
    | c1 :: c2 :: c3 :: c4 :: rest => do
      let v1 ← base64Val c1
      let v2 ← base64Val c2
      let v3 ← base64Val c3
      let v4 ← base64Val c4
      let tail ← go rest
      return UInt8.ofNat (v1 * 4 + v2 / 16) ::
        UInt8.ofNat ((v2 % 16) * 16 + v3 / 4) ::
        UInt8.ofNat ((v3 % 4) * 64 + v4) :: tail
    | _ => none
  go chars

/-! Date/time datatypes: `xsd:dateTime` and `xsd:dateTimeStamp`. -/

/-- UTC seconds for a zoned value, local seconds otherwise. The signed offset
is retained in seconds because XSD value identity includes the timezone. -/
structure DateTimeVal where
  epochSeconds : Rat
  timezoneOffset : Option Int
  deriving DecidableEq, Repr

def DateTimeVal.hasTimezone (dt : DateTimeVal) : Bool := dt.timezoneOffset.isSome

/-- Offsets are whole minutes in the inclusive ±14 hour interval. -/
def validTimezoneOffset (offset : Option Int) : Prop :=
  match offset with
  | none => True
  | some o => -50400 ≤ o ∧ o ≤ 50400 ∧ o % 60 = 0

instance (offset : Option Int) : Decidable (validTimezoneOffset offset) := by
  cases offset <;> unfold validTimezoneOffset <;> infer_instance

def DateTimeVal.valid (dt : DateTimeVal) : Prop :=
  DecimalValue dt.epochSeconds ∧ validTimezoneOffset dt.timezoneOffset

instance (dt : DateTimeVal) : Decidable dt.valid := by
  unfold DateTimeVal.valid
  infer_instance

def dateTimeOffsets : List (Option Int) :=
  none :: (List.range 1681).map fun n : Nat => some (((n : Int) - 840) * 60)

private def isLeapYear (y : Int) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)

private def daysInMonth (y : Int) (m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear y then 29 else 28
  | _ => 0

/-- Howard Hinnant's exact civil-from-days formula (days since 1970-01-01). -/
private def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y' : Int := if m ≤ 2 then y - 1 else y
  let era : Int := Int.ediv y' 400
  let yoe : Int := y' - era * 400
  let m' : Int := if m > 2 then (m : Int) - 3 else (m : Int) + 9
  let doy : Int := (153 * m' + 2) / 5 + (d : Int) - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

def parseNatDigits (cs : List Char) : Option Nat :=
  if cs.isEmpty || !cs.all (fun c => '0' ≤ c && c ≤ '9') then none
  else some (cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)

private def digitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat) else none

private def parseTwoChars (a b : Char) : Option Nat := do
  let d1 ← digitVal a
  let d2 ← digitVal b
  some (d1 * 10 + d2)

def parseTzSuffix : List Char → Option (Option Int)
  | [] => some none
  | ['Z'] => some (some 0)
  | [sign, h1, h2, ':', m1, m2] => do
    if sign != '+' && sign != '-' then none
    let h ← parseTwoChars h1 h2
    let m ← parseTwoChars m1 m2
    if h > 14 || m ≥ 60 || (h == 14 && m > 0) then none
    else
      let seconds : Int := Int.ofNat (h * 3600 + m * 60)
      some (some (if sign == '-' then -seconds else seconds))
  | _ => none

/-- Fast kernel-friendly ASCII decoding: a UTF-8 string is pure ASCII iff every
byte is `< 128`, in which case its characters are `Char.ofNat b.toNat`. -/
private def asciiChars? (raw : String) : Option (List Char) :=
  let bytes := raw.toByteArray.data.toList
  if bytes.all (·.toNat < 128) then some (bytes.map fun b => Char.ofNat b.toNat)
  else none

/-- Parse ISO-8601 `xsd:dateTime` / `xsd:dateTimeStamp` lexical forms:
`(-)?YYYY-MM-DDThh:mm:ss(.fff)?(Z|(+|-)hh:mm)?`. -/
def parseDateTime (requireTz : Bool) (raw : String) : Option DateTimeVal :=
  match asciiChars? raw with
  | none => none
  | some chars =>
    let (negYear, rest) := match chars with
      | '-' :: r => (true, r)
      | _ => (false, chars)
    match rest.span (· != '-') with
    | (yearChars, '-' :: afterYear) =>
      if yearChars.length < 4 || (yearChars.length > 4 && yearChars.head? == some '0') then none
      else match parseNatDigits yearChars with
      | none => none
      | some yNat =>
        -- Per W3C XSD 1.1 Part 2 §3.3.7 (yearFrag), year 0000 is valid (1 BCE),
        -- whereas negative zero year (-0000) is forbidden.
        if negYear && yNat == 0 then none
        else
          let year : Int := if negYear then -(yNat : Int) else (yNat : Int)
          match afterYear with
          | mo1 :: mo2 :: '-' :: d1 :: d2 :: 'T' :: h1 :: h2 :: ':' :: m1 :: m2 :: ':' :: s1 :: s2 :: fracAndTz =>
            match parseTwoChars mo1 mo2, parseTwoChars d1 d2, parseTwoChars h1 h2,
                  parseTwoChars m1 m2, parseTwoChars s1 s2 with
            | some month, some day, some hour, some minute, some sec =>
              if month < 1 || month > 12 || day < 1 || day > daysInMonth year month ||
                 hour > 24 || minute ≥ 60 || sec ≥ 60 then none
              else
                let fracParsed : Option (Int × Nat × List Char) := match fracAndTz with
                  | '.' :: r =>
                    let (fDigits, tz) := r.span (fun c => '0' ≤ c && c ≤ '9')
                    match parseNatDigits fDigits with
                    | none => none
                    | some fVal => some ((fVal : Int), 10 ^ fDigits.length, tz)
                  | tz => some ((0 : Int), 1, tz)
                match fracParsed with
                | none => none
                | some (fracNum, fracDen, tzChars) =>
                  if hour == 24 && (minute != 0 || sec != 0 || fracNum != 0) then none
                  else match parseTzSuffix tzChars with
                  | none => none
                  | some offset =>
                    if requireTz && offset.isNone then none
                    else
                      let days := daysFromCivil year month day
                      let daySec : Nat := hour * 3600 + minute * 60 + sec
                      let totalSec : Int := days * 86400 + Int.ofNat daySec - offset.getD 0
                      let epoch : Rat := if fracDen == 1 then Rat.ofInt totalSec
                        else mkRat (totalSec * (fracDen : Int) + fracNum) fracDen
                      some ⟨epoch, offset⟩
            | _, _, _, _, _ => none
          | _ => none
    | _ => none

/-- For mixed zoned and local values, strict order must hold under every
permitted offset for the local value. The extreme offsets are ±14 hours. -/
def DateTimeVal.lt (a b : DateTimeVal) : Bool :=
  match a.timezoneOffset, b.timezoneOffset with
  | some _, none => decide (a.epochSeconds < b.epochSeconds - 50400)
  | none, some _ => decide (a.epochSeconds + 50400 < b.epochSeconds)
  | _, _ => decide (a.epochSeconds < b.epochSeconds)

def DateTimeVal.le (a b : DateTimeVal) : Bool :=
  if a.hasTimezone == b.hasTimezone then decide (a.epochSeconds ≤ b.epochSeconds)
  else a.lt b

/-! ## `rdf:langRange` (RFC 4647 Basic Filtering) and `xsd:pattern` (Brzozowski Regex) -/

def toLowerAscii (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def listStartsWith {α : Type} [BEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, s :: ss => p == s && listStartsWith ps ss

/-- RFC 4647 basic language-range matching for `rdf:langRange` on `rdf:PlainLiteral`. -/
def matchesLangRange (pat lang : String) : Bool :=
  let pl := pat.toList.map toLowerAscii
  let ll := lang.toList.map toLowerAscii
  if pl == ['*'] then !ll.isEmpty
  else if pl.isEmpty then false
  else ll == pl || listStartsWith (pl ++ ['-']) ll

/-- Character tests are data so automata can identify residual states by
structural equality. -/
inductive PatternClass where
  | empty
  | interval (lo hi : Char)
  | ranges (rs : List (Nat × Nat))
  | nameStart | nameChar | space | word
  | union (a b : PatternClass)
  | diff (a b : PatternClass)
  | neg (a : PatternClass)
  | lowerASCII (a : PatternClass)
  deriving DecidableEq

def PatternClass.accepts (p : PatternClass) (c : Char) : Bool :=
  match p with
  | .empty => false
  | .interval lo hi => lo ≤ c && c ≤ hi
  | .ranges rs => XMLNames.inRanges rs c.toNat
  | .nameStart => isNameStartChar c
  | .nameChar => isNameChar c
  | .space => c == ' ' || c == '\t' || c == '\n' || c == '\r'
  | .word => c.isAlphanum || c == '_'
  | .union a b => a.accepts c || b.accepts c
  | .diff a b => a.accepts c && !b.accepts c
  | .neg a => !a.accepts c
  | .lowerASCII a => a.accepts (toLowerAscii c)

inductive Regex where
  | empty
  | eps
  | any
  | pred (p : PatternClass)
  | seq (a b : Regex)
  | alt (a b : Regex)
  | star (r : Regex)
  deriving DecidableEq

def Regex.nullable : Regex → Bool
  | .empty => false
  | .eps => true
  | .any => false
  | .pred _ => false
  | .seq a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | .star _ => true

def Regex.mkSeq : Regex → Regex → Regex
  | .empty, _ | _, .empty => .empty
  | .eps, b => b
  | a, .eps => a
  | a, b => .seq a b

def Regex.mkAlt : Regex → Regex → Regex
  | .empty, b => b
  | a, .empty => a
  | a, b => .alt a b

def Regex.deriv (c : Char) : Regex → Regex
  | .empty | .eps => .empty
  | .any => if c == '\n' || c == '\r' then .empty else .eps
  | .pred p => if p.accepts c then .eps else .empty
  | .seq a b =>
    let d1 := Regex.mkSeq (a.deriv c) b
    if a.nullable then Regex.mkAlt d1 (b.deriv c) else d1
  | .alt a b => Regex.mkAlt (a.deriv c) (b.deriv c)
  | .star r => Regex.mkSeq (r.deriv c) (.star r)

/-- W3C XSD 1.1 Part 2 Appendix G `SingleCharEsc`. -/
private def parseSingleCharEsc : Char → Option Char
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | '\\' => some '\\'
  | '|' => some '|'
  | '.' => some '.'
  | '-' => some '-'
  | '^' => some '^'
  | '?' => some '?'
  | '*' => some '*'
  | '+' => some '+'
  | '{' => some '{'
  | '}' => some '}'
  | '(' => some '('
  | ')' => some ')'
  | '[' => some '['
  | ']' => some ']'
  | _ => none

/-- Parse `{Name}` after `\p` or `\P` for W3C XSD 1.1 Unicode General Categories and `Is...` blocks. -/
private def parseCategoryEscape (neg : Bool) : List Char → Option (PatternClass × List Char)
  | '{' :: rest =>
    let (nameCs, tail) := rest.span (· != '}')
    match tail with
    | '}' :: rem =>
      match UnicodeCategories.lookupCategoryOrBlock (String.ofList nameCs) with
      | some rs => some (if neg then .neg (.ranges rs) else .ranges rs, rem)
      | none => none
    | _ => none
  | _ => none

/-- Parse a W3C XSD 1.1 escape sequence after `\` (single-char, multi-char, or category/block).
    Per XSD 1.1 Appendix G:
    - `\d` / `\D` is Unicode category `Nd` (all decimal digits, not just ASCII `0-9`)
    - `\w` / `\W` is `[#x0000-#x10FFFF]-[\p{P}\p{Z}\p{C}]`
    - `\s` / `\S` is `[#x20\t\n\r]`
    - `\i` / `\I` and `\c` / `\C` are XML 1.0 `NameStartChar` and `NameChar`
    - `\p{...}` / `\P{...}` select Unicode General Categories and `Is...` blocks. -/
private def parseEscapeSeq : List Char → Option (PatternClass × List Char)
  | 'i' :: t => some (.nameStart, t)
  | 'I' :: t => some (.neg .nameStart, t)
  | 'c' :: t => some (.nameChar, t)
  | 'C' :: t => some (.neg .nameChar, t)
  | 'd' :: t => some (.ranges UnicodeCategories.catNd, t)
  | 'D' :: t => some (.neg (.ranges UnicodeCategories.catNd), t)
  | 'w' :: t => some (.ranges UnicodeCategories.xsdWordRanges, t)
  | 'W' :: t => some (.neg (.ranges UnicodeCategories.xsdWordRanges), t)
  | 's' :: t => some (.space, t)
  | 'S' :: t => some (.neg .space, t)
  | 'p' :: t => parseCategoryEscape false t
  | 'P' :: t => parseCategoryEscape true t
  | ch :: t => (parseSingleCharEsc ch).map fun c => (.interval c c, t)
  | [] => none

/-- Parse one single character (literal or `SingleCharEsc`) valid as a range endpoint inside `[...]`. -/
private def parseCharClassSingle : List Char → Option (Char × List Char)
  | '\\' :: ch :: t => (parseSingleCharEsc ch).map fun c => (c, t)
  | '[' :: _ | ']' :: _ | '\\' :: [] | [] => none
  | c :: t => some (c, t)

/-- Parse a W3C XSD 1.1 character class expression after `[`, supporting:
    - Positive `[...]` and negative `[^...]` groups
    - Ranges `c1-c2` (including escaped endpoints, requiring `c1 ≤ c2`)
    - Multi-char and Unicode category/block escapes (`\d`, `\w`, `\p{...}`, `\P{...}`, ...)
    - Character class subtraction `[base-[sub]]` (arbitrarily nested). -/
private def parseCharClassFuel : Nat → List Char → Option (PatternClass × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
    let (neg, rest) := match cs with | '^' :: t => (true, t) | t => (false, t)
    let rec go (acc : PatternClass) (hasItem : Bool) :
        Nat → List Char → Option (PatternClass × List Char)
      | 0, _ => none
      | _, [] => none
      | _, ']' :: t =>
        if !hasItem then none
        else some (if neg then .neg acc else acc, t)
      | _, '-' :: '[' :: t =>
        if !hasItem then none
        else
          let base := if neg then .neg acc else acc
          match parseCharClassFuel fuel t with
          | some (sub, ']' :: t2) => some (.diff base sub, t2)
          | _ => none
      | _, '[' :: _ => none
      | f + 1, '\\' :: ch :: t =>
        match parseSingleCharEsc ch with
        | some c1 =>
          match t with
          | '-' :: '[' :: _ => go (.union acc (.interval c1 c1)) true f t
          | '-' :: ']' :: t2 =>
            let acc' := .union (.union acc (.interval c1 c1)) (.interval '-' '-')
            some (if neg then .neg acc' else acc', t2)
          | '-' :: t2 =>
            match parseCharClassSingle t2 with
            | some (c2, t3) =>
              if c1 ≤ c2 then go (.union acc (.interval c1 c2)) true f t3
              else none
            | none => none
          | _ => go (.union acc (.interval c1 c1)) true f t
        | none =>
          match parseEscapeSeq (ch :: t) with
          | some (pc, t2) => go (.union acc pc) true f t2
          | none => none
      | f + 1, c1 :: '-' :: '[' :: t =>
        go (.union acc (.interval c1 c1)) true f ('-' :: '[' :: t)
      | _, c1 :: '-' :: ']' :: t =>
        let acc' := .union (.union acc (.interval c1 c1)) (.interval '-' '-')
        some (if neg then .neg acc' else acc', t)
      | f + 1, c1 :: '-' :: t2 =>
        match parseCharClassSingle t2 with
        | some (c2, t3) =>
          if c1 ≤ c2 then go (.union acc (.interval c1 c2)) true f t3
          else none
        | none => none
      | f + 1, c :: t => go (.union acc (.interval c c)) true f t
    go .empty false (rest.length + 2) rest

private def isRegexMetaChar (c : Char) : Bool :=
  c == '.' || c == '\\' || c == '?' || c == '*' || c == '+' ||
  c == '{' || c == '}' || c == '(' || c == ')' || c == '|' ||
  c == '[' || c == ']'

private def repeatRegex (r : Regex) : Nat → Regex
  | 0 => .eps
  | n + 1 => Regex.mkSeq r (repeatRegex r n)

private def repeatUpTo (r : Regex) : Nat → Regex
  | 0 => .eps
  | n + 1 => Regex.mkAlt .eps (Regex.mkSeq r (repeatUpTo r n))

private def parseQuantDigits (cs : List Char) : Option (Nat × List Char) :=
  let (ds, rest) := cs.span (fun c => '0' ≤ c && c ≤ '9')
  match parseNatDigits ds with
  | some n => some (n, rest)
  | none => none

private def parseRegexFuel : Nat → List Char → Option (Regex × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
    let rec parseSeq : Nat → List Char → Option (Regex × List Char)
      | 0, _ => none
      | sf + 1, s =>
        match s with
        | [] | ')' :: _ | '|' :: _ => some (.eps, s)
        | _ =>
          let step0 : Option (Regex × List Char) := match s with
            | '(' :: t =>
              match parseRegexFuel fuel t with
              | some (inner, ')' :: t2) => some (inner, t2)
              | _ => none
            | '[' :: t =>
              match parseCharClassFuel (fuel + 1) t with
              | some (p, rem) => some (.pred p, rem)
              | none => none
            | '\\' :: t =>
              match parseEscapeSeq t with
              | some (p, rem) => some (.pred p, rem)
              | none => none
            | '.' :: t => some (.any, t)
            | c :: t =>
              if isRegexMetaChar c then none
              else some (.pred (.interval c c), t)
            | [] => none
          match step0 with
          | none => none
          | some (base, rest0) =>
            let step1 : Option (Regex × List Char) := match rest0 with
              | '*' :: t => some (.star base, t)
              | '+' :: t => some (Regex.mkSeq base (.star base), t)
              | '?' :: t => some (Regex.mkAlt .eps base, t)
              | '{' :: t =>
                match parseQuantDigits t with
                | some (n, '}' :: t2) => some (repeatRegex base n, t2)
                | some (n, ',' :: '}' :: t2) => some (Regex.mkSeq (repeatRegex base n) (.star base), t2)
                | some (n, ',' :: t2) =>
                  match parseQuantDigits t2 with
                  | some (m, '}' :: t3) =>
                    if n ≤ m then some (Regex.mkSeq (repeatRegex base n) (repeatUpTo base (m - n)), t3)
                    else none
                  | _ => none
                | _ => none
              | _ => some (base, rest0)
            match step1 with
            | none => none
            | some (atom, rest) =>
              match parseSeq sf rest with
              | some (tail, rem) => some (Regex.mkSeq atom tail, rem)
              | none => none
    match parseSeq (fuel + 1) cs with
    | none => none
    | some (first, rest) =>
      match rest with
      | '|' :: t =>
        match parseRegexFuel fuel t with
        | some (rhs, rem) => some (Regex.mkAlt first rhs, rem)
        | none => none
      | _ => some (first, rest)

/-- The XSD name expressions that lower directly to datatype ranges. -/
inductive NamePattern where
  | startChar
  | nameChar
  | name
  | nmtoken

def NamePattern.source : NamePattern → String
  | .startChar => "\\i"
  | .nameChar => "\\c"
  | .name => "\\i\\c*"
  | .nmtoken => "\\c+"

def parseNamePattern (s : String) : Option { p : NamePattern // s = p.source } :=
  if h : s = NamePattern.startChar.source then some ⟨.startChar, h⟩
  else if h : s = NamePattern.nameChar.source then some ⟨.nameChar, h⟩
  else if h : s = NamePattern.name.source then some ⟨.name, h⟩
  else if h : s = NamePattern.nmtoken.source then some ⟨.nmtoken, h⟩
  else none

def NamePattern.regex : NamePattern → Regex
  | .startChar => .pred .nameStart
  | .nameChar => .pred .nameChar
  | .name => .seq (.pred .nameStart) (.star (.pred .nameChar))
  | .nmtoken => .seq (.pred .nameChar) (.star (.pred .nameChar))

def parseCompleteRegex (pat : String) : Option Regex :=
  match parseNamePattern pat with
  | some p => some p.1.regex
  | none =>
    let cs := pat.toList
    match parseRegexFuel (cs.length * 4 + 16) cs with
    | some (re, []) => some re
    | _ => none

/-- Anchored matching for the implemented regex syntax, via Brzozowski derivatives. -/
def matchesPattern (pat s : String) : Bool :=
  match parseCompleteRegex pat with
  | some re => (s.toList.foldl (fun r c => r.deriv c) re).nullable
  | none => false

def NamePattern.holds : NamePattern → String → Prop
  | .startChar, s => s.length = 1 ∧ XMLNames.Name s.toList
  | .nameChar, s => s.length = 1 ∧ XMLNames.Nmtoken s.toList
  | .name, s => XMLNames.Name s.toList
  | .nmtoken, s => XMLNames.Nmtoken s.toList

private def sampleRegex : Regex → Option (List Char)
  | .empty => none
  | .eps | .star _ => some []
  | .any => some ['a']
  | .pred p =>
    (List.range 128).findSome? fun n =>
      let c := Char.ofNat n
      if p.accepts c then some [c] else none
  | .seq a b =>
    match sampleRegex a, sampleRegex b with
    | some sa, some sb => some (sa ++ sb)
    | _, _ => none
  | .alt a b =>
    match sampleRegex a with
    | some sa => some sa
    | none => sampleRegex b

/-- Synthesize a sample ASCII string matching `pat` when one exists. -/
def samplePattern (pat : String) : Option String :=
  match parseCompleteRegex pat with
  | some re => (sampleRegex re).map String.ofList
  | _ => none

private def samplePredChars (limit : Nat) (p : Char → Bool) : List (List Char) :=
  ((List.range 128).filterMap fun n =>
    let c := Char.ofNat n
    if p c then some [c] else none).take limit

private def combineSeqSamples (limit : Nat) (xs ys : List (List Char)) : List (List Char) :=
  (xs.flatMap fun x => ys.map fun y => x ++ y).take limit

private def sampleRegexMany (limit : Nat) : Regex → List (List Char)
  | .empty => []
  | .eps => [[]]
  | .any =>
    (['a', 'b', 'c', '0', '1', '_'].map fun c => [c]).take (max 1 limit)
  | .pred p => samplePredChars (max 1 limit) p.accepts
  | .seq a b =>
    combineSeqSamples (max 1 limit) (sampleRegexMany limit a) (sampleRegexMany limit b)
  | .alt a b =>
    ((sampleRegexMany limit a) ++ (sampleRegexMany limit b)).take (max 1 limit)
  | .star r =>
    let unit := (sampleRegexMany 4 r).filter (· != [])
    match unit with
    | [] => [[]]
    | u :: rest =>
      let rep1 := (List.range (max 1 limit)).map fun k => (List.replicate k u).flatten
      let rep2 := match rest with
        | u2 :: _ => (List.range (max 1 limit)).map fun k => (List.replicate (k + 1) u2).flatten
        | [] => []
      (rep1 ++ rep2).take (max 1 limit)

/-! ## Normative `rdf:XMLLiteral`: XML 1.0 + Namespaces in XML 1.0 + Exclusive XML Canonicalization (Exc-C14N) -/

/-- W3C XML 1.0 Fifth Edition Production [2] `Char`. -/
def isXML10Char (c : Char) : Bool :=
  let n := c.toNat
  n == 0x9 || n == 0xA || n == 0xD ||
  (0x20 ≤ n && n ≤ 0xD7FF) ||
  (0xE000 ≤ n && n ≤ 0xFFFD) ||
  (0x10000 ≤ n && n ≤ 0x10FFFF)

/-- W3C XML 1.0 Production [3] `S` (whitespace). -/
def isXMLSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- W3C XML 1.0 Fifth Edition Production [4] `NameStartChar`. -/
def isXMLNameStartChar (c : Char) : Bool := isNameStartChar c

/-- W3C XML 1.0 Fifth Edition Production [4a] `NameChar`. -/
def isXMLNameChar (c : Char) : Bool := isNameChar c

def isXMLNCNameStartChar (c : Char) : Bool :=
  isXMLNameStartChar c && c != ':'

def isXMLNCNameChar (c : Char) : Bool :=
  isXMLNameChar c && c != ':'

def isXMLNCName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => isXMLNCNameStartChar c && rest.all isXMLNCNameChar

/-- Namespaces in XML 1.0 Production [7] `QName := PrefixedName | UnprefixedName`. -/
def splitXMLQName (s : String) : Option (Option String × String) :=
  let cs := s.toList
  if !cs.contains ':' then
    if isXMLNCName s then some (none, s) else none
  else
    let (pfxCs, rest) := cs.span (· != ':')
    match rest with
    | ':' :: locCs =>
      let pfx := String.ofList pfxCs
      let loc := String.ofList locCs
      if isXMLNCName pfx && isXMLNCName loc then some (some pfx, loc) else none
    | _ => none

def isXML10Codepoint (n : Nat) : Bool :=
  n == 0x9 || n == 0xA || n == 0xD ||
  (0x20 ≤ n && n ≤ 0xD7FF) ||
  (0xE000 ≤ n && n ≤ 0xFFFD) ||
  (0x10000 ≤ n && n ≤ 0x10FFFF)

private def skipXMLSpaces : List Char → List Char
  | c :: rest => if isXMLSpace c then skipXMLSpaces rest else c :: rest
  | [] => []

private def takeXMLNameChars : List Char → List Char × List Char
  | c :: rest =>
    if isXMLNameChar c then
      let (ns, rem) := takeXMLNameChars rest
      (c :: ns, rem)
    else ([], c :: rest)
  | [] => ([], [])

private def readXMLName : List Char → Option (String × List Char)
  | c :: rest =>
    if isXMLNameStartChar c then
      let (more, rem) := takeXMLNameChars rest
      some (String.ofList (c :: more), rem)
    else none
  | [] => none

private def parseXMLDecNat (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: rest =>
    if '0'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat then
      parseXMLDecNat (acc * 10 + (c.toNat - '0'.toNat)) rest
    else none

private def xmlHexDigitVal (c : Char) : Option Nat :=
  if '0'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat then some (c.toNat - '0'.toNat)
  else if 'a'.toNat ≤ c.toNat && c.toNat ≤ 'f'.toNat then some (10 + c.toNat - 'a'.toNat)
  else if 'A'.toNat ≤ c.toNat && c.toNat ≤ 'F'.toNat then some (10 + c.toNat - 'A'.toNat)
  else none

private def parseXMLHexNat (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: rest =>
    match xmlHexDigitVal c with
    | some d => parseXMLHexNat (acc * 16 + d) rest
    | none => none

private def takeUntilSemi : List Char → Option (List Char × List Char)
  | [] => none
  | ';' :: rest => some ([], rest)
  | c :: rest =>
    (takeUntilSemi rest).map fun (body, rem) => (c :: body, rem)

private def decodeXMLRef (cs : List Char) : Option (Char × List Char) :=
  match takeUntilSemi cs with
  | none => none
  | some (body, rem) =>
    match body with
    | '#' :: 'x' :: hex =>
      if hex.isEmpty then none
      else match parseXMLHexNat 0 hex with
      | some cp =>
        if isXML10Codepoint cp && cp.isValidChar then some (Char.ofNat cp, rem) else none
      | none => none
    | '#' :: dec =>
      if dec.isEmpty then none
      else match parseXMLDecNat 0 dec with
      | some cp =>
        if isXML10Codepoint cp && cp.isValidChar then some (Char.ofNat cp, rem) else none
      | none => none
    | _ =>
      let s := String.ofList body
      if s == "amp" then some ('&', rem)
      else if s == "lt" then some ('<', rem)
      else if s == "gt" then some ('>', rem)
      else if s == "quot" then some ('"', rem)
      else if s == "apos" then some ('\'', rem)
      else none

private def parseXMLAttrValLoop (q : Char) :
    Nat → List Char → List Char → Option (String × List Char)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, acc, c :: rest =>
    if c == q then some (String.ofList acc.reverse, rest)
    else if c == '<' || !isXML10Char c then none
    else if c == '&' then
      match decodeXMLRef rest with
      | some (ch, rem) => parseXMLAttrValLoop q fuel (ch :: acc) rem
      | none => none
    else if c == '\r' then
      let rest' := match rest with | '\n' :: r => r | r => r
      parseXMLAttrValLoop q fuel (' ' :: acc) rest'
    else if c == '\n' || c == '\t' then
      parseXMLAttrValLoop q fuel (' ' :: acc) rest
    else parseXMLAttrValLoop q fuel (c :: acc) rest

private def parseXMLRawAttrsLoop :
    Nat → List (String × String) → List Char → Option (List (String × String) × Bool × List Char)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | _ + 1, acc, '>' :: rest => some (acc.reverse, false, rest)
  | _ + 1, acc, '/' :: '>' :: rest => some (acc.reverse, true, rest)
  | fuel + 1, acc, c :: rest =>
    if !isXMLSpace c then none
    else
      let rem0 := skipXMLSpaces rest
      match rem0 with
      | '>' :: rem1 => some (acc.reverse, false, rem1)
      | '/' :: '>' :: rem1 => some (acc.reverse, true, rem1)
      | _ =>
        match readXMLName rem0 with
        | none => none
        | some (aname, rem1) =>
          if acc.any (fun (k, _) => k == aname) then none
          else
            let rem2 := skipXMLSpaces rem1
            match rem2 with
            | '=' :: rem3 =>
              let rem4 := skipXMLSpaces rem3
              match rem4 with
              | q :: rem5 =>
                if q == '"' || q == '\'' then
                  -- This loop's fuel bounds the value too (each attribute read so far took more
                  -- than one character); `rem5.length` here made every tag cost the rest of the input.
                  match parseXMLAttrValLoop q (fuel + 1) [] rem5 with
                  | none => none
                  | some (aval, rem6) =>
                    parseXMLRawAttrsLoop fuel ((aname, aval) :: acc) rem6
                else none
              | [] => none
            | _ => none

private def escapeCanonTextChar : Char → List Char
  | '&' => ['&', 'a', 'm', 'p', ';']
  | '<' => ['&', 'l', 't', ';']
  | '>' => ['&', 'g', 't', ';']
  | '\r' => ['&', '#', 'x', 'D', ';']
  | c => [c]

private def escapeCanonAttrChar : Char → List Char
  | '&' => ['&', 'a', 'm', 'p', ';']
  | '<' => ['&', 'l', 't', ';']
  | '"' => ['&', 'q', 'u', 'o', 't', ';']
  | '\t' => ['&', '#', 'x', '9', ';']
  | '\n' => ['&', '#', 'x', 'A', ';']
  | '\r' => ['&', '#', 'x', 'D', ';']
  | c => [c]

private def escapeCanonAttrChars (s : String) : List Char :=
  s.toList.flatMap escapeCanonAttrChar

private def xmlNamespaceURI : String := "http://www.w3.org/XML/1998/namespace"

private def xmlnsNamespaceURI : String := "http://www.w3.org/2000/xmlns/"

-- Canonical XML rejects relative namespace references.
private def hasNamespaceScheme (s : String) : Bool :=
  match s.toList with
  | c :: rest =>
    c.isAlpha && c.toNat < 128 &&
      ((rest.dropWhile fun x =>
        x.toNat < 128 && (x.isAlphanum || x == '+' || x == '-' || x == '.')).head? == some ':')
  | [] => false

private structure ResolvedXMLAttr where
  qname : String
  pfx? : Option String
  uri : String
  localName : String
  val : String

private def partitionXMLAttrs (rawAttrs : List (String × String)) :
    Option (List (String × String) × List (String × Option String × String × String)) :=
  let rec go : List (String × String) →
      Option (List (String × String) × List (String × Option String × String × String))
    | [] => some ([], [])
    | (aname, aval) :: rest => do
      let (nsTail, regTail) ← go rest
      if aname == "xmlns" then
        if aval == xmlNamespaceURI || aval == xmlnsNamespaceURI ||
          (!aval.isEmpty && !hasNamespaceScheme aval) then none
        else some (("", aval) :: nsTail, regTail)
      else
        match splitXMLQName aname with
        | none => none
        | some (some "xmlns", pfx) =>
          if !hasNamespaceScheme aval || pfx == "xmlns" || aval == xmlnsNamespaceURI then none
          else if (pfx == "xml") != (aval == xmlNamespaceURI) then none
          else some ((pfx, aval) :: nsTail, regTail)
        | some (apfx?, aloc) =>
          some (nsTail, (aname, apfx?, aloc, aval) :: regTail)
  go rawAttrs

def resolveXMLRegAttrs (nsEnv : List (String × String)) :
    List (String × Option String × String × String) → Option (List ResolvedXMLAttr)
  | [] => some []
  | (aname, apfx?, aloc, aval) :: rest => do
    let uri ← match apfx? with
      | none => some ""
      | some p =>
        match nsEnv.lookup p with
        | some u => if u.isEmpty then none else some u
        | none => none
    let tail ← resolveXMLRegAttrs nsEnv rest
    if uri != "" && tail.any (fun a => a.uri == uri && a.localName == aloc) then none
    else some (⟨aname, apfx?, uri, aloc, aval⟩ :: tail)

private def charListLe : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | c₁ :: r₁, c₂ :: r₂ =>
    if c₁.toNat < c₂.toNat then true
    else if c₂.toNat < c₁.toNat then false
    else charListLe r₁ r₂

private def strLe (a b : String) : Bool :=
  charListLe a.toList b.toList

private def dedupStrings (acc : List String) : List String → List String
  | [] => acc.reverse
  | x :: xs =>
    if acc.contains x then dedupStrings acc xs else dedupStrings (x :: acc) xs

private def insertSortedNsDecl (x : String × String) : List (String × String) → List (String × String)
  | [] => [x]
  | y :: ys =>
    let xKey : List Char := if x.1.isEmpty then [] else ':' :: x.1.toList
    let yKey : List Char := if y.1.isEmpty then [] else ':' :: y.1.toList
    if charListLe xKey yKey then x :: y :: ys else y :: insertSortedNsDecl x ys

private def sortNsDecls : List (String × String) → List (String × String)
  | [] => []
  | x :: xs => insertSortedNsDecl x (sortNsDecls xs)

private def attrLessEq (a b : ResolvedXMLAttr) : Bool :=
  match a.uri.isEmpty, b.uri.isEmpty with
  | true, false => true
  | false, true => false
  | true, true => strLe a.localName b.localName
  | false, false =>
    if a.uri == b.uri then strLe a.localName b.localName
    else strLe a.uri b.uri

private def insertSortedAttr (x : ResolvedXMLAttr) : List ResolvedXMLAttr → List ResolvedXMLAttr
  | [] => [x]
  | y :: ys => if attrLessEq x y then x :: y :: ys else y :: insertSortedAttr x ys

private def sortResolvedAttrs : List ResolvedXMLAttr → List ResolvedXMLAttr
  | [] => []
  | x :: xs => insertSortedAttr x (sortResolvedAttrs xs)

structure XMLFrame where
  qname : String
  nsEnv : List (String × String)
  renderedEnv : List (String × String)

private def processStartTag (curNsEnv curRenderedEnv : List (String × String))
    (qname : String) (rawAttrs : List (String × String)) :
    Option (List Char × List (String × String) × List (String × String)) := do
  let (elemPfx?, _) ← splitXMLQName qname
  if elemPfx? == some "xmlns" then none
  let (nsDecls, regRaw) ← partitionXMLAttrs rawAttrs
  let nsEnv' := nsDecls ++ curNsEnv
  let elemPfx := elemPfx?.getD ""
  let elemURI ← nsEnv'.lookup elemPfx
  if !elemPfx.isEmpty && elemURI.isEmpty then none
  let resolvedAttrs ← resolveXMLRegAttrs nsEnv' regRaw
  let visPrefixes := (dedupStrings [] (elemPfx :: resolvedAttrs.filterMap (·.pfx?))).filter (· != "xml")
  let toRender := visPrefixes.filterMap fun p =>
    let uri := (nsEnv'.lookup p).getD ""
    let prev := (curRenderedEnv.lookup p).getD ""
    if p.isEmpty then
      if uri != prev then some ("", uri) else none
    else
      if curRenderedEnv.lookup p != some uri then some (p, uri) else none
  let sortedNs := sortNsDecls toRender
  let renderedEnv' := sortedNs ++ curRenderedEnv
  let sortedAttrs := sortResolvedAttrs resolvedAttrs
  let nsChars : List Char := sortedNs.flatMap fun (p, u) =>
    let attrNameChars : List Char :=
      if p.isEmpty then ['x', 'm', 'l', 'n', 's']
      else 'x' :: 'm' :: 'l' :: 'n' :: 's' :: ':' :: p.toList
    (' ' :: attrNameChars) ++ ('=' :: '"' :: escapeCanonAttrChars u) ++ ['"']
  let attrChars : List Char := sortedAttrs.flatMap fun a =>
    (' ' :: a.qname.toList) ++ ('=' :: '"' :: escapeCanonAttrChars a.val) ++ ['"']
  let openTagChars : List Char := ('<' :: qname.toList) ++ nsChars ++ attrChars ++ ['>']
  some (openTagChars, nsEnv', renderedEnv')

private def readXMLCommentBody (acc : List Char) : List Char → Option (List Char × List Char)
  | '-' :: '-' :: '>' :: rest => some (acc.reverse, rest)
  | '-' :: '-' :: _ => none
  | '\r' :: '\n' :: rest => readXMLCommentBody ('\n' :: acc) rest
  | '\r' :: rest => readXMLCommentBody ('\n' :: acc) rest
  | c :: rest => if isXML10Char c then readXMLCommentBody (c :: acc) rest else none
  | [] => none

private def readXMLCDATABody (acc : List Char) : List Char → Option (List Char × List Char)
  | ']' :: ']' :: '>' :: rest => some (acc.reverse, rest)
  | '\r' :: '\n' :: rest => readXMLCDATABody ('\n' :: acc) rest
  | '\r' :: rest => readXMLCDATABody ('\n' :: acc) rest
  | c :: rest => if isXML10Char c then readXMLCDATABody (c :: acc) rest else none
  | [] => none

private def readXMLPIBody (acc : List Char) : List Char → Option (String × List Char)
  | '?' :: '>' :: rest => some (String.ofList acc.reverse, rest)
  | '\r' :: '\n' :: rest => readXMLPIBody ('\n' :: acc) rest
  | '\r' :: rest => readXMLPIBody ('\n' :: acc) rest
  | c :: rest => if isXML10Char c then readXMLPIBody (c :: acc) rest else none
  | [] => none

def canonXMLLoop :
    Nat → List XMLFrame → List (String × String) → List (String × String) →
    List Char → List Char → Option String
  | 0, _, _, _, _, _ => none
  | _ + 1, stack, _, _, outRev, [] =>
    if stack.isEmpty then some (String.ofList outRev.reverse) else none
  | fuel + 1, stack, _curNs, _curRend, outRev, '<' :: '/' :: rest =>
    match readXMLName rest with
    | none => none
    | some (ename, rem1) =>
      match stack with
      | top :: tail =>
        if top.qname != ename then none
        else
          match skipXMLSpaces rem1 with
          | '>' :: rem2 =>
            let closeChars := ('<' :: '/' :: ename.toList) ++ ['>']
            canonXMLLoop fuel tail top.nsEnv top.renderedEnv (closeChars.reverse ++ outRev) rem2
          | _ => none
      | [] => none
  | fuel + 1, stack, curNs, curRend, outRev, '<' :: '!' :: '-' :: '-' :: rest =>
    match readXMLCommentBody [] rest with
    | none => none
    | some (body, rem) =>
      let chars := ['<', '!', '-', '-'] ++ body ++ ['-', '-', '>']
      canonXMLLoop fuel stack curNs curRend (chars.reverse ++ outRev) rem
  | fuel + 1, stack, curNs, curRend, outRev, '<' :: '!' :: '[' :: 'C' :: 'D' :: 'A' :: 'T' :: 'A' :: '[' :: rest =>
    match readXMLCDATABody [] rest with
    | none => none
    | some (cdataChars, rem) =>
      let esc := cdataChars.flatMap escapeCanonTextChar
      canonXMLLoop fuel stack curNs curRend (esc.reverse ++ outRev) rem
  | fuel + 1, stack, curNs, curRend, outRev, '<' :: '?' :: rest =>
    match readXMLName rest with
    | none => none
    | some (target, rem1) =>
      if String.ofList (target.toList.map toLowerAscii) == "xml" || !isXMLNCName target then none
      else
        match rem1 with
        | '?' :: '>' :: rem2 =>
          let piChars := ('<' :: '?' :: target.toList) ++ ['?', '>']
          canonXMLLoop fuel stack curNs curRend (piChars.reverse ++ outRev) rem2
        | c :: rem2 =>
          if isXMLSpace c then
            match readXMLPIBody [] (skipXMLSpaces rem2) with
            | none => none
            | some (body, rem3) =>
              let piChars :=
                if body.isEmpty then ('<' :: '?' :: target.toList) ++ ['?', '>']
                else ('<' :: '?' :: target.toList) ++ (' ' :: body.toList) ++ ['?', '>']
              canonXMLLoop fuel stack curNs curRend (piChars.reverse ++ outRev) rem3
          else none
        | [] => none
  | fuel + 1, stack, curNs, curRend, outRev, '<' :: rest =>
    match readXMLName rest with
    | none => none
    | some (tname, rem1) =>
      -- Each step of this loop consumes a character, so its fuel bounds what is left; computing
      -- `rem1.length` instead made every start tag cost the rest of the literal.
      match parseXMLRawAttrsLoop (fuel + 1) [] rem1 with
      | none => none
      | some (rawAttrs, selfClose, rem2) =>
        match processStartTag curNs curRend tname rawAttrs with
        | none => none
        | some (openTagChars, nsEnv', renderedEnv') =>
          if selfClose then
            let fullChars := openTagChars ++ ('<' :: '/' :: tname.toList) ++ ['>']
            canonXMLLoop fuel stack curNs curRend (fullChars.reverse ++ outRev) rem2
          else
            let frame : XMLFrame := ⟨tname, curNs, curRend⟩
            canonXMLLoop fuel (frame :: stack) nsEnv' renderedEnv' (openTagChars.reverse ++ outRev) rem2
  | fuel + 1, stack, curNs, curRend, outRev, '&' :: rest =>
    match decodeXMLRef rest with
    | none => none
    | some (ch, rem) =>
      let esc := escapeCanonTextChar ch
      canonXMLLoop fuel stack curNs curRend (esc.reverse ++ outRev) rem
  | _ + 1, _, _, _, _, ']' :: ']' :: '>' :: _ => none
  | fuel + 1, stack, curNs, curRend, outRev, '\r' :: '\n' :: rest =>
    canonXMLLoop fuel stack curNs curRend ('\n' :: outRev) rest
  | fuel + 1, stack, curNs, curRend, outRev, '\r' :: rest =>
    canonXMLLoop fuel stack curNs curRend ('\n' :: outRev) rest
  | fuel + 1, stack, curNs, curRend, outRev, c :: rest =>
    if !isXML10Char c then none
    else
      let esc := escapeCanonTextChar c
      canonXMLLoop fuel stack curNs curRend (esc.reverse ++ outRev) rest

def isSimpleCanonTextChar (c : Char) : Bool :=
  isXML10Char c && c != '<' && c != '>' && c != '&' && c != '\r' && c != ']'

def initXMLNsEnv : List (String × String) :=
  [("", ""), ("xml", xmlNamespaceURI)]

def canonicalizeXMLPass (raw : String) : Option String :=
  let cs := raw.toList
  if cs.all isSimpleCanonTextChar then some raw
  else canonXMLLoop (cs.length + 1) [] initXMLNsEnv initXMLNsEnv [] cs

/-- Canonicalize supported balanced XML content with namespace resolution and
comments retained. The second pass checks that the result is a fixed point. -/
def canonicalizeXMLLiteral (raw : String) : Option String :=
  match canonicalizeXMLPass raw with
  | some canon =>
    if canonicalizeXMLPass canon == some canon then some canon else none
  | none => none

/-- The lexical form of an RDF/XML `rdf:parseType="Literal"` value: the exclusive
canonicalization of the property element's content (RDF 1.1 XML Syntax §7.2.17).
`inScope` holds the namespace bindings in scope at that element (`""` for the default
namespace); none of them is rendered yet, so the outermost elements of the content declare
the namespaces they use. The result is checked to be a canonical fixed point. -/
def canonicalizeXMLLiteralIn (inScope : List (String × String)) (raw : String) : Option String :=
  let cs := raw.toList
  let pass :=
    if cs.all isSimpleCanonTextChar then some raw
    else canonXMLLoop (cs.length + 1) [] (inScope ++ initXMLNsEnv) initXMLNsEnv [] cs
  match pass with
  | some canon => if canonicalizeXMLPass canon == some canon then some canon else none
  | none => none

/-- Test whether the canonicalizer accepts balanced XML content. -/
def checkWellFormedXMLLiteral (s : String) : Bool :=
  (canonicalizeXMLLiteral s).isSome

/-- Test whether the input is a fixed point of the canonicalization pass. -/
def checkCanonicalXMLLiteral (s : String) : Bool :=
  canonicalizeXMLPass s == some s

end Sabrina.OWL2.Datatypes
