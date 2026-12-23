import Sabrina.Calculi.Tableau.SROIQD.Termination.BlockedBranch
import Sabrina.Calculi.Tableau.SROIQD.Termination.FiniteLeaves

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse holdsRole)
open Sabrina.OWL2.Datatypes (Value datatypeMap decodeLiteral)
open Sabrina.RoleChains (Rank PathRegex)
open Sabrina.RoleChains.SimpleRoles (Simple)
open Sabrina.RoleChains.TransitivePaths (WordPath converse_converse)
open Sabrina.RoleChains.RankedPaths (Generated Edge complete normalize)

namespace BlockedBranch

variable {b : BlockedBranch}

/-- Each entry records the actual child; its target is determined by the
blocking map. Entries are stored with the newest child first. -/
def walkTail (b : BlockedBranch) : List b.Node → b.Node
  | [] => 0
  | c :: _ => b.target c

inductive Walk (b : BlockedBranch) : List b.Node → Prop where
  | root : Walk b []
  | step {xs c} : Walk b xs → b.Child (b.walkTail xs) c → Walk b (c :: xs)

abbrev Path (b : BlockedBranch) := {xs : List b.Node // b.Walk xs}

namespace Path

def root (b : BlockedBranch) : b.Path := ⟨[],.root⟩

def tailNode (x : b.Path) : b.Node := b.walkTail x.val

def extend (x : b.Path) (c : b.Node) (hc : b.Child x.tailNode c) : b.Path :=
  ⟨c :: x.val,.step x.property hc⟩

end Path

/-- The third argument is the corresponding neighbor in the template at
`x.tailNode`. The incoming path corresponds to the tail's template parent. -/
def Neighbor (x y : b.Path) (n : b.Node) : Prop :=
  (y = x ∧ n = x.tailNode) ∨ y.val = n :: x.val ∨
    (∃ c, x.val = c :: y.val ∧ n = b.parent x.tailNode)

def Base (b : BlockedBranch) (r : OrientedRole) (x y : b.Path) : Prop :=
  ∃ n, Neighbor x y n ∧ b.Edge r x.tailNode n

def baseInterpretation (b : BlockedBranch) : Sabrina.ALC.Interpretation where
  Domain := b.Path
  nonempty := ⟨Path.root b⟩
  atom := fun c x => .lit c true ∈ b.labels x.tailNode
  role := fun r => b.Base (r,false)

/-- Objects are walks of arbitrary finite length. The data component provides
the fixed OWL datatype map, with no ordinary data edges. -/
def toUnraveledInterpretation (b : BlockedBranch) (p : Problem) : Interpretation datatypeMap where
  Object := b.Path
  objectNonempty := ⟨Path.root b⟩
  Data := Option Value
  dataNonempty := ⟨none⟩
  embedValue := some
  embedValue_injective := Option.some.inj
  classes c x := if c = thing then True else if c = nothing then False
    else .lit c true ∈ b.labels x.tailNode
  objectProperties r x y := if r = topObjectProperty then True else if r = bottomObjectProperty then False
    else (complete b.baseInterpretation p.rules p.chains).role r x y
  dataProperties r _ _ := r = topDataProperty
  individuals := fun _ => Path.root b
  named := fun x => x = Path.root b
  namedIndividual := fun _ => rfl
  datatypes t y := t = literalDatatype ∨ ∃ v, datatypeMap.valueSpace t v ∧ some v = y
  literalValue := decodeLiteral
  lexicalAgreement := fun _ _ h => h
  thingExt := by simp
  nothingExt := by
    have h : nothing ≠ thing := by decide
    simp [h]
  topObjectExt := by simp
  bottomObjectExt := by
    have h : bottomObjectProperty ≠ topObjectProperty := by decide
    simp [h]
  topDataExt := by simp
  bottomDataExt := by intro _ _; decide
  literalDatatypeExt := by simp
  datatypeAgreement := by
    intro t ht y
    have hn : t ≠ literalDatatype := fun e => datatypeMap.literal_not_builtin (e ▸ ht)
    simp [hn]
    exact Iff.rfl

end BlockedBranch

section InfiniteChain

open BlockedBranch

def successorName : IRI := "urn:sabrina:termination:successor"

def fwd : OrientedRole := (successorName,false)

def bwd : OrientedRole := (successorName,true)

def nextLabel : Concept := .some fwd .top

def onePrev : Concept := .max 1 bwd .top

def noPrev : Concept := .max 0 bwd .top

/-- Move the single named assertion of the litmus test into the designated
root. This leaves the TBox unchanged and uses the empty-ABox fragment. -/
def infiniteChainRooted : Problem :=
  { infiniteChain with root := noPrev, classAssertions := [] }

def infiniteChainBlocked : BlockedBranch where
  size := 3
  parent x := ⟨x.val - 1, by have := x.isLt; omega⟩
  parent_lt := by
    intro x h
    have hpos : x.val ≠ 0 := fun e => h (Fin.ext e)
    change x.val - 1 < x.val
    omega
  labels x := [.top,nextLabel,onePrev] ++ if x = 0 then [noPrev] else []
  guardLabels _ := []
  down _ := [successorName]
  up _ := []
  loops _ := []
  unequal := []
  unequal_siblings := by simp
  blockedBy x := if x = 3 then some 2 else none

abbrev ChainNode := infiniteChainBlocked.Node

def chainEntries : Nat → List ChainNode
  | 0 => [2,1]
  | n+1 => 3 :: chainEntries n

private theorem chain_tail (n : Nat) : infiniteChainBlocked.walkTail (chainEntries n) = 2 := by
  cases n <;> rfl

private theorem chain_walk (n : Nat) : infiniteChainBlocked.Walk (chainEntries n) := by
  induction n with
  | zero =>
    exact .step (.step .root ⟨by decide,rfl⟩) ⟨by decide,rfl⟩
  | succ n ih =>
    apply Walk.step ih
    exact ⟨by decide,(chain_tail n).symm⟩

/-- Iterating the recorded entry `3` yields arbitrarily long paths while the
tail always continues at node `2`. -/
def infiniteChainPath (n : Nat) : infiniteChainBlocked.Path := ⟨chainEntries n,chain_walk n⟩

end InfiniteChain

end Sabrina.OWL2.SROIQD.Termination
