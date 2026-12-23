import Sabrina.Logics.ALC.RoleTheory

namespace Sabrina.RoleChains.TransitivePaths

open Sabrina.ALC

/-- Reflexive use of the mirrored role hierarchy. -/
def Below (rules : RoleTheory) (r s : OrientedRole) : Prop :=
  r = s ∨ (r,s) ∈ roleClosure rules

@[simp] theorem converse_converse (r : OrientedRole) : converse (converse r) = r := by
  rcases r with ⟨r, _ | _⟩ <;> rfl

/-- The role-word rules for transitivity, inclusions and inverse declarations.
    The Boolean orientation in the alphabet means that one base edge can be
    read in either direction. Transitivity also applies to a converse. -/
inductive Derives (rules : RoleTheory) (transitive : List String) :
    List OrientedRole → OrientedRole → Prop where
  | letter (r) : Derives rules transitive [r] r
  | promote {w r s} : (r,s) ∈ mirrored rules →
      Derives rules transitive w r → Derives rules transitive w s
  | join {w v r} : r.1 ∈ transitive →
      Derives rules transitive w r → Derives rules transitive v r →
      Derives rules transitive (w ++ v) r

/-- A compact finite NFA. The initial state accepts no letters. A singleton
    transition takes it to a final state with no outgoing edges. Each repeat
    alphabet gives another final state, entered on one letter of that alphabet
    and looping on the same alphabet. -/
structure Automaton where
  singletons : List OrientedRole
  repeats : List (List OrientedRole)

def Automaton.accepts (a : Automaton) : List OrientedRole → Bool
  | [] => false
  | r :: tail => (tail.isEmpty && a.singletons.contains r) ||
      a.repeats.any (fun letters => (r :: tail).all letters.contains)

def compile (rules : RoleTheory) (ts : List String) (target : OrientedRole) : Automaton :=
  let closed := roleClosure rules
  let letters := ALCH.subroles closed target
  let loops := letters.filter (fun r => ts.contains r.1)
  ⟨letters, loops.map (ALCH.subroles closed)⟩

def Normal (rules : RoleTheory) (ts : List String)
    (word : List OrientedRole) (target : OrientedRole) : Prop :=
  (∃ r, word = [r] ∧ Below rules r target) ∨
  (∃ r, r.1 ∈ ts ∧ Below rules r target ∧ word ≠ [] ∧
    ∀ s ∈ word, Below rules s r)

end Sabrina.RoleChains.TransitivePaths
