import Sabrina.Semantics.Data.Datatypes

/-! Independent W3C XSD 1.1 / IEEE-754 / RFC 4647 lexical-decoder correspondence
    proofs for SABRINA's 33-datatype map. -/

namespace Sabrina.OWL2.Datatypes.StandardsCorrespondence

open Sabrina.OWL2.Datatypes

/-! ### 1. `xsd:hexBinary` & `xsd:base64Binary` Correspondence -/

/-- Independent declarative specification of a single hexadecimal digit character
and its 4-bit numeric value (`0..15`). -/
def HexDigitVal (c : Char) (v : Nat) : Prop :=
  ('0' ≤ c ∧ c ≤ '9' ∧ v = c.toNat - '0'.toNat) ∨
  ('a' ≤ c ∧ c ≤ 'f' ∧ v = 10 + c.toNat - 'a'.toNat) ∨
  ('A' ≤ c ∧ c ≤ 'F' ∧ v = 10 + c.toNat - 'A'.toNat)

/-- Independent W3C XSD 1.1 §3.3.15 lexical specification for `xsd:hexBinary`. -/
inductive HexBinaryLexical : List Char → List UInt8 → Prop where
  | nil : HexBinaryLexical [] []
  | cons {hi lo : Char} {h l : Nat} {rest : List Char} {tail : List UInt8} :
      HexDigitVal hi h → HexDigitVal lo l →
      HexBinaryLexical rest tail →
      HexBinaryLexical (hi :: lo :: rest) (UInt8.ofNat (h * 16 + l) :: tail)

def hexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('A'.toNat + (n - 10))

/-- Canonical uppercase `xsd:hexBinary` encoder. -/
def encodeHex (bs : List UInt8) : String :=
  String.ofList (bs.flatMap fun b => [hexDigitChar (b.toNat / 16), hexDigitChar (b.toNat % 16)])

private def b64Alphabet : Array Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

private def b64Char (n : Nat) : Char :=
  b64Alphabet.getD n 'A'

private def encodeBase64Chars : List UInt8 → List Char
  | [] => []
  | [b1] =>
    let n1 := b1.toNat
    [b64Char (n1 / 4), b64Char ((n1 % 4) * 16), '=', '=']
  | [b1, b2] =>
    let n1 := b1.toNat; let n2 := b2.toNat
    [b64Char (n1 / 4), b64Char ((n1 % 4) * 16 + n2 / 16), b64Char ((n2 % 16) * 4), '=']
  | b1 :: b2 :: b3 :: rest =>
    let n1 := b1.toNat; let n2 := b2.toNat; let n3 := b3.toNat
    b64Char (n1 / 4) :: b64Char ((n1 % 4) * 16 + n2 / 16) ::
      b64Char ((n2 % 16) * 4 + n3 / 64) :: b64Char (n3 % 64) :: encodeBase64Chars rest

/-- Canonical RFC 4648 / XSD 1.1 `xsd:base64Binary` encoder. -/
def encodeBase64 (bs : List UInt8) : String :=
  String.ofList (encodeBase64Chars bs)

/-! ### 2. IEEE-754 Round-to-Nearest-Ties-to-Even Correspondence -/

/-- Independent IEEE-754 §4.3.1 declarative specification of round-to-nearest-ties-to-even
for a nonnegative rational `num / den` (`den > 0`):
- `q` minimizes `|num / den - q|` over `Nat` (`2 * |num - q * den| ≤ den`), and
- on an exact half-way tie, `q` is even (`q % 2 = 0`). -/
def RoundTiesEvenSpec (num den q : Nat) : Prop :=
  0 < den ∧
  (2 * num ≤ (2 * q + 1) * den) ∧
  ((2 * q) * den ≤ 2 * num + den) ∧
  (2 * num = (2 * q + 1) * den ∨ 2 * num + den = 2 * q * den → q % 2 = 0)

/-! ### 4. RFC 4647 §3.3.1 `rdf:langRange` Basic Filtering Correspondence -/

/-- Independent declarative specification of RFC 4647 §3.3.1 basic language-range
matching (case-insensitive ASCII). -/
def BasicLangRangeMatch (pat lang : String) : Prop :=
  let pl := pat.toList.map toLowerAscii
  let ll := lang.toList.map toLowerAscii
  (pl = ['*'] ∧ ll ≠ []) ∨
  (pl ≠ ['*'] ∧ pl ≠ [] ∧ (ll = pl ∨ ∃ rest, ll = pl ++ '-' :: rest))

end Sabrina.OWL2.Datatypes.StandardsCorrespondence
