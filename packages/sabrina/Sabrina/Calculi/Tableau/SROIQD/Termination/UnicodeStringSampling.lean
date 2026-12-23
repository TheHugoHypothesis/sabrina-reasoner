import Sabrina.Calculi.Tableau.SROIQD.Termination.StringLanguage
import Sabrina.Calculi.Tableau.SROIQD.Termination.BoundedWords

/-! A finite quotient of Unicode characters by the tests used in a
constraint. Each equivalence class retains up to the word witness cap.
Below that cap, the sampled language is exact over all Unicode scalars.

The quotient is constructed directly from the finite code-point boundaries of
the `PatternClass` predicates rather than scanning all 1,112,064 Unicode
scalars, yielding an exact alphabet in microseconds. -/

namespace Sabrina.OWL2.SROIQD.Termination.UnicodeStringSampling

open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.StringLanguage

def dotClass : PatternClass :=
  .neg (.union (.interval '\n' '\n') (.interval '\r' '\r'))

def regexTests : Regex → List PatternClass
  | .empty | .eps => []
  | .any => [dotClass]
  | .pred p => [p]
  | .seq a b | .alt a b => regexTests a ++ regexTests b
  | .star a => regexTests a

def constraintTests : Constraint → List PatternClass
  | .atom r => regexTests r
  | .and a b | .or a b => constraintTests a ++ constraintTests b
  | .not a => constraintTests a

def signature (ps : List PatternClass) (c : Char) : List Bool :=
  ps.map (·.accepts c)

/-! ### Exact code-point boundary partition for `PatternClass` -/

def rangeCuts (rs : List (Nat × Nat)) : List Nat :=
  rs.flatMap fun (lo, hi) => [lo, hi]

def classCuts : PatternClass → List Nat
  | .empty => []
  | .interval lo hi => [lo.toNat, hi.toNat + 1]
  | .ranges rs => rangeCuts rs
  | .space => [9, 11, 13, 14, 32, 33]
  | .word => [48, 58, 65, 91, 95, 96, 97, 123]
  | .nameStart => [58, 59, 65, 91, 95, 96, 97, 123] ++ rangeCuts XMLNames.highStarts
  | .nameChar => [45, 47, 48, 59, 65, 91, 95, 96, 97, 123] ++
      rangeCuts XMLNames.highStarts ++ rangeCuts XMLNames.highExtras
  | .union a b => classCuts a ++ classCuts b
  | .diff a b => classCuts a ++ classCuts b
  | .neg a => classCuts a
  | .lowerASCII a =>
    [65, 91] ++ classCuts a ++
      (classCuts a).filterMap fun x => if 97 ≤ x && x ≤ 123 then some (x - 32) else none

def insertNatSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertNatSorted x ys

def sortNatDedup : List Nat → List Nat
  | [] => []
  | x :: xs => insertNatSorted x (sortNatDedup xs)

def isStrictSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ isStrictSorted (b :: rest)

def adjacentPairs : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: adjacentPairs (b :: rest)
  | _ => []

def sortedCuts (ps : List PatternClass) : List Nat :=
  sortNatDedup (([0, 0xD800, 0xE000, 0x110000] ++ ps.flatMap classCuts).filter (· ≤ 0x110000))

def validIntervals (ps : List PatternClass) : List (Nat × Nat) :=
  (adjacentPairs (sortedCuts ps)).filter fun (lo, _) => lo < 0xD800 || 0xE000 ≤ lo

def intervalChars (K : Nat) (lo hi : Nat) : List Char :=
  (List.range (min K (hi - lo))).map fun j => Char.ofNat (lo + j)

def rawCandidates (K : Nat) (ps : List PatternClass) : List Char :=
  ((validIntervals ps).flatMap fun (lo, hi) => intervalChars K lo hi).eraseDups

abbrev Buckets := List (List Bool × List Char)

def prependBucket (K : Nat) (key : List Bool) (c : Char) : Buckets → Buckets
  | [] => [(key, [c].take K)]
  | (k, xs) :: rest =>
    if k == key then (k, (c :: xs).take K) :: rest
    else (k, xs) :: prependBucket K key c rest

def table (K : Nat) (ps : List PatternClass) (xs : List Char) : Buckets :=
  xs.foldr (fun c => prependBucket K (signature ps c) c) []

def bucket (K : Nat) (ps : List PatternClass) (key : List Bool) : List Char :=
  ((rawCandidates K ps).filter fun c => signature ps c == key).take K

def alphabet (K : Nat) (ps : List PatternClass) : List Char :=
  (table K ps (rawCandidates K ps)).flatMap Prod.snd

def representative (K : Nat) (ps : List PatternClass) (c : Char) : Char :=
  (bucket K ps (signature ps c)).headD c

def sample (f : Constraint) (K : Nat) : List (List Char) :=
  f.sample (alphabet K (constraintTests f)) K

end Sabrina.OWL2.SROIQD.Termination.UnicodeStringSampling
