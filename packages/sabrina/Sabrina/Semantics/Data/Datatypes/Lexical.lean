import Init.Data.Int.Lemmas
import Init.Data.Rat.Lemmas
import Init.Data.List.Lemmas
import Init.Data.String.Lemmas

/-! Lexical forms from XSD 1.1 sections 3.3.2 and 3.4.13. These decoders
take the lexical form of an OWL literal, as in OWL 2 section 5.7. -/

namespace Sabrina.OWL2.Datatypes

def BooleanLexical (s : String) (b : Bool) : Prop :=
  if b then s = "true" ∨ s = "1" else s = "false" ∨ s = "0"

def parseBoolean (s : String) : Option Bool :=
  if s = "true" ∨ s = "1" then some true
  else if s = "false" ∨ s = "0" then some false
  else none

def AsciiDigit (c : Char) : Prop :=
  '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat

instance (c : Char) : Decidable (AsciiDigit c) :=
  inferInstanceAs (Decidable ('0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat))

def digitValue (c : Char) : Nat := c.toNat - '0'.toNat

/-- Decimal place value, given independently of the accumulator parser. -/
def decimalValue : List Char → Nat
  | [] => 0
  | c :: tail => digitValue c * 10 ^ tail.length + decimalValue tail

def MagnitudeLexical (digits : List Char) (n : Nat) : Prop :=
  digits ≠ [] ∧ (∀ c ∈ digits, AsciiDigit c) ∧ n = decimalValue digits

inductive SignedIntegerLexical : List Char → Int → Prop
  | unsigned {digits n} : MagnitudeLexical digits n → SignedIntegerLexical digits n
  | plus {digits n} : MagnitudeLexical digits n → SignedIntegerLexical ('+' :: digits) n
  | minus {digits n} : MagnitudeLexical digits n → SignedIntegerLexical ('-' :: digits) (-(n : Int))

def IntegerLexical (s : String) (n : Int) : Prop := SignedIntegerLexical s.toList n

def readDigits (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: tail =>
    if AsciiDigit c then readDigits (acc * 10 + digitValue c) tail else none

def parseMagnitude (digits : List Char) : Option Nat :=
  if digits = [] then none else readDigits 0 digits

def parseSigned : List Char → Option Int
  | '+' :: digits => (parseMagnitude digits).map Int.ofNat
  | '-' :: digits => (parseMagnitude digits).map fun n : Nat => -(n : Int)
  | digits => (parseMagnitude digits).map Int.ofNat

def parseInteger (s : String) : Option Int := parseSigned s.toList

def splitFirst (mark : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: tail =>
    if c = mark then some ([],tail)
    else (splitFirst mark tail).map fun (before,after) => (c :: before,after)

/-- The integer before scaling is obtained by removing the decimal point.
    Requiring digits after the point to be unsigned keeps the sign at the
    start of the complete spelling. Either side of the point may be empty. -/
def DecimalLexical (s : String) (q : Rat) : Prop :=
  (∃ z, IntegerLexical s z ∧ q = Rat.ofInt z) ∨
  (∃ whole fraction z, s.toList = whole ++ '.' :: fraction ∧
    (∀ c ∈ fraction, AsciiDigit c) ∧ SignedIntegerLexical (whole ++ fraction) z ∧
    q = mkRat z (10 ^ fraction.length))

def parseDecimal (s : String) : Option Rat :=
  match splitFirst '.' s.toList with
  | none => (parseInteger s).map Rat.ofInt
  | some (whole,fraction) =>
    if fraction.all (fun c => decide (AsciiDigit c)) then
      (parseSigned (whole ++ fraction)).map fun z => mkRat z (10 ^ fraction.length)
    else none

def RationalLexical (s : String) (q : Rat) : Prop :=
  ∃ numerator denominator z n, s.toList = numerator ++ '/' :: denominator ∧
    SignedIntegerLexical numerator z ∧ MagnitudeLexical denominator n ∧ 0 < n ∧ q = mkRat z n

def parseRational (s : String) : Option Rat := do
  let (numerator,denominator) ← splitFirst '/' s.toList
  let z ← parseSigned numerator
  let n ← parseMagnitude denominator
  if n = 0 then none else some (mkRat z n)

end Sabrina.OWL2.Datatypes
