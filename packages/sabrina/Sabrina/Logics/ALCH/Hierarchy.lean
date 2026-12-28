import Init.Data.List.Erase
import Std.Data.HashSet.Lemmas

namespace Sabrina.ALCH

/-- Each pair `(r, s)` asserts that every `r` edge is an `s` edge. -/
abbrev HierarchyOf (α : Type) := List (α × α)

abbrev Hierarchy := HierarchyOf String

variable {α : Type} [BEq α] [LawfulBEq α]

def extend (edges : HierarchyOf α) (pivot : α) : HierarchyOf α :=
  let outgoing := edges.filter fun e => e.1 == pivot
  (edges ++ (edges.filter fun e => e.2 == pivot).flatMap fun e =>
    outgoing.map fun f => (e.1, f.2)).eraseDups

def closeThrough (edges : HierarchyOf α) : List α → HierarchyOf α
  | [] => edges
  | p :: rest => extend (closeThrough edges rest) p

/-- Floyd–Warshall's pivot recurrence over the explicit role pairs.
    The endpoints of asserted inclusions are the pivots. -/
def close (edges : HierarchyOf α) : HierarchyOf α :=
  closeThrough edges (edges.flatMap fun (a, b) => [a, b]).eraseDups

section Indexed

variable [Hashable α] [LawfulHashable α]

def dedupLoop : List α → Std.HashSet α → List α → List α
  | [], _, kept => kept.reverse
  | x :: xs, seen, kept =>
    if seen.contains x then dedupLoop xs seen kept
    else dedupLoop xs (seen.insert x) (x :: kept)

def dedupIndexed (xs : List α) : List α :=
  dedupLoop xs (∅ : Std.HashSet α) []

/-- `closeThrough`. A pivot that joins no edges changes nothing: after the first one, the list has
    no duplicates to remove. `sources` and `targets` of the edges stay the same throughout. -/
def closeThroughIndexed (sources targets : Std.HashSet α) (edges : HierarchyOf α) :
    List α → HierarchyOf α
  | [] => edges
  | p :: rest =>
    let cur := closeThroughIndexed sources targets edges rest
    if !(sources.contains p && targets.contains p) && !rest.isEmpty then cur else
    let outgoing := cur.filter (fun e => e.1 == p)
    dedupIndexed (cur ++ (cur.filter (fun e => e.2 == p)).flatMap fun e =>
      outgoing.map fun f => (e.1, f.2))

/-- Compute the same ordered closure using indexed duplicate checks at each pivot. -/
def closeIndexed (edges : HierarchyOf α) : HierarchyOf α :=
  closeThroughIndexed (.ofList (edges.map Prod.fst)) (.ofList (edges.map Prod.snd)) edges (dedupIndexed (edges.flatMap fun (a, b) => [a, b]))

end Indexed

def properSubroles (closed : HierarchyOf α) (r : α) : List α :=
  (((closed.filter fun e => e.2 == r).map Prod.fst).eraseDups).filter (· != r)

def subroles (closed : HierarchyOf α) (r : α) : List α :=
  r :: properSubroles closed r

end Sabrina.ALCH
