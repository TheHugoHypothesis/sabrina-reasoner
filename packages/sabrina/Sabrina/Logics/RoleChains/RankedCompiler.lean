import Sabrina.Logics.RoleChains.RankedPaths
import Proofs.Logics.RoleChains.TransitivePaths

namespace Sabrina.RoleChains.RankedPaths

open Sabrina.ALC
open TransitivePaths (Below)
open PathRegex (Matches Segments)

instance (rules : RoleTheory) (r s : OrientedRole) : Decidable (Below rules r s) :=
  inferInstanceAs (Decidable (r = s ∨ (r,s) ∈ roleClosure rules))

def Same (rules : RoleTheory) (r s : OrientedRole) : Prop :=
  Below rules r s ∧ Below rules s r

instance (rules : RoleTheory) (r s : OrientedRole) : Decidable (Same rules r s) :=
  inferInstanceAs (Decidable (Below rules r s ∧ Below rules s r))

def distinct : List OrientedRole → List OrientedRole
  | [] => []
  | a :: as => (distinct as).insert a

def down (rules : RoleTheory) (r : OrientedRole) : List OrientedRole :=
  distinct (ALCH.subroles (roleClosure rules) r)

def level (rank : Rank) (rules : RoleTheory) (r : OrientedRole) : Nat × Nat :=
  (rank r.1, (down rules r).length)

def Smaller (rank : Rank) (rules : RoleTheory) (s r : OrientedRole) : Prop :=
  rank s.1 < rank r.1 ∨
    (rank s.1 = rank r.1 ∧ (down rules s).length < (down rules r).length)

instance (rank : Rank) (rules : RoleTheory) (s r : OrientedRole) :
    Decidable (Smaller rank rules s r) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

theorem smaller_level {rank rules s r} (h : Smaller rank rules s r) :
    Prod.Lex (· < ·) (· < ·) (level rank rules s) (level rank rules r) := by
  rcases h with h | ⟨h, hk⟩
  · exact Prod.Lex.left _ _ h
  · unfold level
    rw [h]
    exact Prod.Lex.right _ hk

def proper (rules : RoleTheory) (r : OrientedRole) : List OrientedRole :=
  (down rules r).filter fun s => decide (¬ Below rules r s)

def component (rules : RoleTheory) (rs : List Rule) (r : OrientedRole) : List Pattern :=
  (rs.filter fun c => decide (Same rules c.head r)).map Rule.pattern

def words (tag : Pattern → Option Word) (ps : List Pattern) : List Word :=
  ps.filterMap tag

def seeds : Pattern → Option Word | .base w => some w | _ => none

def prefixes : Pattern → Option Word | .pre w => some w | _ => none

def suffixes : Pattern → Option Word | .post w => some w | _ => none

def pathChoices (lookup : OrientedRole → PathRegex) (ws : List Word) : PathRegex :=
  PathRegex.choice (ws.map fun w => PathRegex.sequence (w.map lookup))

def assemble (rules : RoleTheory) (rs : List Rule) (r : OrientedRole)
    (lookup : OrientedRole → PathRegex) : PathRegex :=
  let ps := component rules rs r
  PathRegex.block
    (.alt (PathRegex.choice ((down rules r).map .symbol))
      (.alt (PathRegex.choice ((proper rules r).map lookup)) (pathChoices lookup (words seeds ps))))
    (pathChoices lookup (words prefixes ps))
    (pathChoices lookup (words suffixes ps))
    (ps.contains .transitive)

/-- Compile one role's path language. Strictly smaller components are expanded recursively.
    Unary equivalences are handled together, so a cycle in the hierarchy needs no unfolding. -/
def compile (rank : Rank) (rules : RoleTheory) (rs : List Rule) (r : OrientedRole) : PathRegex :=
  assemble rules rs r fun s =>
    if _h : Smaller rank rules s r then compile rank rules rs s else .zero
termination_by level rank rules r
decreasing_by exact smaller_level _h

def lower (rank : Rank) (rules : RoleTheory) (rs : List Rule) (r s : OrientedRole) :
    PathRegex :=
  if Smaller rank rules s r then compile rank rules rs s else .zero

/-- A family admitting each inference on oriented words. -/
structure Closed (rules : RoleTheory) (rs : List Rule) (L : OrientedRole → Language) : Prop where
  letter (r : OrientedRole) : L r [r]
  lift {r s : OrientedRole} {w : Word} : Below rules r s → L r w → L s w
  rule {r : Rule} {w : Word} : r ∈ rs → Segments ((r.pattern.body r.head).map L) w → L r.head w

/-- The least language of words forced by the oriented rules. -/
def Generated (rules : RoleTheory) (rs : List Rule) (r : OrientedRole) (w : Word) : Prop :=
  ∀ L, Closed rules rs L → L r w

end Sabrina.RoleChains.RankedPaths
