import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataCore.Numeric

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.DataRanges
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination

/-! ### 4. Natural length intervals (`NatBounds`) for string / URI / binary length facets -/

structure NatBounds where
  lower : Nat := 0
  upper : Option Nat := none
  deriving DecidableEq, Repr

def NatBounds.contains (b : NatBounds) (n : Nat) : Prop :=
  b.lower ≤ n ∧ b.upper.elim True (n ≤ ·)

instance (b : NatBounds) (n : Nat) : Decidable (b.contains n) := by
  rcases b with ⟨lo, hi⟩
  cases hi <;> unfold NatBounds.contains <;> dsimp <;> infer_instance

def NatBounds.intersect (a b : NatBounds) : NatBounds :=
  { lower := max a.lower b.lower,
    upper := match a.upper, b.upper with
      | none, y => y
      | x, none => x
      | some x, some y => some (min x y) }

def isNonEmptyNatBounds (b : NatBounds) : Bool :=
  match b.upper with
  | none => true
  | some hi => decide (b.lower ≤ hi)

def subtractNatBoundsOne (cur neg : NatBounds) : List NatBounds :=
  let left : List NatBounds :=
    if neg.lower = 0 then []
    else
      let cap := neg.lower - 1
      [{ lower := cur.lower,
         upper := match cur.upper with
           | none => some cap
           | some chi => some (min chi cap) }]
  let right : List NatBounds :=
    match neg.upper with
    | none => []
    | some nhi => [{ lower := max cur.lower (nhi + 1), upper := cur.upper }]
  (left ++ right).filter isNonEmptyNatBounds

def foldSubtractNatBounds : List NatBounds → List NatBounds → List NatBounds
  | bs, [] => bs
  | bs, neg :: rest => foldSubtractNatBounds (bs.flatMap (subtractNatBoundsOne · neg)) rest

def lenFacetBounds (f : Facet) : Option NatBounds :=
  match lengthFacet f.name, decodeLiteral f.bound with
  | some .length, some (.number q) =>
    if q.den = 1 ∧ 0 ≤ q.num then some ⟨q.num.toNat, some q.num.toNat⟩ else none
  | some .minLength, some (.number q) =>
    if q.den = 1 ∧ 0 ≤ q.num then some ⟨q.num.toNat, none⟩ else none
  | some .maxLength, some (.number q) =>
    if q.den = 1 ∧ 0 ≤ q.num then some ⟨0, some q.num.toNat⟩ else none
  | _, _ => none

def foldLenFacetBounds (acc : NatBounds) : List Facet → Option NatBounds
  | [] => some acc
  | f :: fs => do
    let fb ← lenFacetBounds f
    foldLenFacetBounds (acc.intersect fb) fs

/-! Length-bounded witness generators for `String` and `List UInt8` -/

def charOfNatSafe (k : Nat) : Char :=
  Char.ofNat (if k < 0xD800 then k else 0)

/-- Fixed-length `m ≥ 1` distinct strings (`k < 55296`), or `""` for `m = 0`. -/
def fixedLenStr (m k : Nat) : String :=
  match m with
  | 0 => ""
  | m' + 1 => String.ofList (charOfNatSafe k :: List.replicate m' 'a')

/-- Fixed-length byte lists: for `m = 0` singleton `[]`, for `m = 1` all 256 bytes,
for `m ≥ 2` up to 65536 distinct byte lists. -/
def fixedLenBytes (m k : Nat) : List UInt8 :=
  match m with
  | 0 => []
  | 1 => [UInt8.ofNat k]
  | m' + 2 => UInt8.ofNat (k / 256) :: UInt8.ofNat (k % 256) :: List.replicate m' 0

/-! ### 5. String subtype hierarchy and its witnesses -/

inductive StrTier where
  | language
  | ncname
  | name
  | nmtoken
  | token
  | normalizedString
  | string
  | plainLiteral
  deriving DecidableEq, Repr

def strTierOfIRI (t : IRI) : Option StrTier :=
  if t == xsd "language" then some .language
  else if t == xsd "NCName" then some .ncname
  else if t == xsd "Name" then some .name
  else if t == xsd "NMTOKEN" then some .nmtoken
  else if t == xsd "token" then some .token
  else if t == xsd "normalizedString" then some .normalizedString
  else if t == xsd "string" then some .string
  else if t == rdf "PlainLiteral" then some .plainLiteral
  else none

def StrTier.holds : StrTier → String → String → Bool
  | .language, s, l => l.isEmpty && isLanguageTag s
  | .ncname, s, l => l.isEmpty && isNCName s
  | .name, s, l => l.isEmpty && isName s
  | .nmtoken, s, l => l.isEmpty && isNMTOKEN s
  | .token, s, l => l.isEmpty && isToken s
  | .normalizedString, s, l => l.isEmpty && isNormalizedString s
  | .string, _, l => l.isEmpty
  | .plainLiteral, _, _ => true

/-- Witness string for exact string stratum `r ∈ 1..6` of length `k + 1`:
- `1`: `NCName` (`"_a...a"`)
- `2`: `Name \ NCName` (`":a...a"`)
- `3`: `NMTOKEN \ Name` (`"0a...a"`)
- `4`: `token \ NMTOKEN` (`"!a...a"`)
- `5`: `normalizedString \ token` (`" a...a"`)
- `6`: `string \ normalizedString` (`"\ta...a"`) -/
def stratumStr (c : Char) (k : Nat) : String :=
  String.ofList (c :: List.replicate k 'a')

def stratumWitness (c : Char) (k : Nat) : String :=
  if c = 'a' then languageWitness k else stratumStr c k

end Sabrina.OWL2.SROIQD.Termination.WiderData
