import Sabrina.Logics.RoleChains.Regularity
import Sabrina.Logics.RoleChains.RegularBlock

namespace Sabrina.RoleChains.RankedPaths

open Sabrina.ALC
open TransitivePaths (Below flipWord)

inductive Pattern where
  | base (word : Word)
  | pre (word : Word)
  | post (word : Word)
  | transitive
  deriving DecidableEq, Repr

def Pattern.body (r : OrientedRole) : Pattern → Word
  | .base w => w
  | .pre w => w ++ [r]
  | .post w => r :: w
  | .transitive => [r,r]

def Pattern.lower : Pattern → Word
  | .base w | .pre w | .post w => w
  | .transitive => []

def Pattern.flip : Pattern → Pattern
  | .base w => .base (flipWord w)
  | .pre w => .post (flipWord w)
  | .post w => .pre (flipWord w)
  | .transitive => .transitive

@[simp] theorem flipWord_involution (w : Word) : flipWord (flipWord w) = w := by
  simp [flipWord, List.map_reverse, List.map_map, Function.comp_def]

@[simp] theorem Pattern.flip_flip (p : Pattern) : p.flip.flip = p := by
  cases p <;> simp [Pattern.flip]

structure Rule where
  head : OrientedRole
  pattern : Pattern
  deriving DecidableEq, Repr

def Rule.flip (r : Rule) : Rule := ⟨converse r.head, r.pattern.flip⟩

@[simp] theorem Rule.flip_flip (r : Rule) : r.flip.flip = r := by
  cases r
  simp [Rule.flip]

def shape (c : Chain) : Pattern :=
  if c.body = [(c.head,false),(c.head,false)] then .transitive
  else if c.body.head? = some (c.head,false) then .post ((c.body.drop 1))
  else if c.body.getLast? = some (c.head,false) then .pre (c.body.dropLast)
  else .base (c.body)

def normalize (chains : List Chain) : List Rule :=
  let rs := chains.map fun c => (⟨(c.head,false), shape c⟩ : Rule)
  rs ++ rs.map Rule.flip

end Sabrina.RoleChains.RankedPaths
