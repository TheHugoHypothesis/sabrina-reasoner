import Sabrina.Calculi.Tableau.SROIQD.Termination.BoundedWords
import Sabrina.Calculi.Tableau.SROIQD.Model

/-! Exact finite enumeration of a string cell at a fixed length. Character
profiles preserve every supported string subtype predicate. Enumeration
caps each profile's concrete substitutions while retaining exact counts
below the requested cap. -/

namespace Sabrina.OWL2.SROIQD.Termination.StringLengthCells

open Datatypes
open Datatypes.XMLNames (highStarts highExtras inRanges)
-- The parts of Unicode above ASCII that are outside both XML name tables.
def highOthers : List (Nat × Nat) :=
  [(0x80, 0xB7), (0xB8, 0xC0), (0xD7, 0xD8), (0xF7, 0xF8), (0x37E, 0x37F),
   (0x2000, 0x200C), (0x200E, 0x203F), (0x2041, 0x2070), (0x2190, 0x2C00),
   (0x2FF0, 0x3001), (0xE000, 0xF900), (0xFDD0, 0xFDF0), (0xFFFE, 0x10000),
   (0xF0000, 0x110000)]

def profileRanges (p : Char) : List (Nat × Nat) :=
  if p = 'À' then highStarts else if p = '·' then highExtras else if p = '!' then highOthers else []

def rangeChars (count : Nat) (r : Nat × Nat) : List Char :=
  (List.range' r.1 (min count (r.2 - r.1))).map Char.ofNat

def options (count : Nat) (p : Char) : List Char :=
  ((List.range 128).map Char.ofNat).filter (fun c => stringCharacterProfile c == p) ++
    (profileRanges p).flatMap (rangeChars count)

def skeletons : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 =>
    let tails := skeletons n
    stringCharacterProfiles.flatMap fun c => tails.map (c :: ·)

def takeDistinctChars (count : Nat) (xs : List Char) : List Char :=
  go count xs []
where
  go : Nat → List Char → List Char → List Char
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | rem + 1, x :: rest, acc =>
    if acc.contains x then go (rem + 1) rest acc
    else go rem rest (x :: acc)

def substitutions (count : Nat) : List Char → List (List Char)
  | [] => [[]].take count
  | c :: cs =>
    let tails := substitutions count cs
    let cs' := takeDistinctChars count (options count c)
    (cs'.flatMap fun d => tails.map (d :: ·)).take count

private def expandProfiles (count : Nat) (profiles : List (List Char))
    (accept : String → Bool) : List String :=
  profiles.flatMap fun p =>
    if accept (String.ofList p) then (substitutions count p).map String.ofList else []

def sample (count length : Nat) (accept : String → Bool) : List String :=
  expandProfiles count (skeletons length) accept

/-- Try a few character profile sequences before enumerating all of them.
The caller checks the resulting strings before using their count. -/
def sampleShortlist (count length : Nat) (accept : String → Bool) : List String :=
  match length with
  | 0 => expandProfiles count [[]] accept
  | n + 1 =>
    let letters := stringCharacterProfiles.map (fun c => c :: List.replicate n 'a')
    let subtagFirst := if n % 2 = 0 then ['a'] else ['a', 'a']
    let subtags := subtagFirst ++ (List.replicate (n / 2) ['-', 'a']).flatten
    expandProfiles count (subtags :: letters) accept

end Sabrina.OWL2.SROIQD.Termination.StringLengthCells
