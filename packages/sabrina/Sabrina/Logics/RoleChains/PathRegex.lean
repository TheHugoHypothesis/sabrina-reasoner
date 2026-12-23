import Sabrina.Logics.RoleChains.TransitiveCompletion

namespace Sabrina.RoleChains

open Sabrina.ALC

abbrev Word := List OrientedRole

abbrev Language := Word → Prop

inductive Repeats (L : Language) : Language where
  | nil : Repeats L []
  | cons {u v} : L u → Repeats L v → Repeats L (u ++ v)

/-- `hashCode` is a computed field: it is stored in each constructor object and
    computed once at construction, while logically it is the structural function below.
    Guard hashing and equality use it instead of walking regex trees. -/
inductive PathRegex where
  | zero | epsilon
  | symbol (r : OrientedRole)
  | alt (a b : PathRegex)
  | seq (a b : PathRegex)
  | star (a : PathRegex)
with
  @[computed_field] hashCode : PathRegex → UInt64
    | .zero => 11
    | .epsilon => 13
    | .symbol r => mixHash 17 (mixHash (hash r.1) (hash r.2))
    | .alt a b => mixHash 19 (mixHash a.hashCode b.hashCode)
    | .seq a b => mixHash 23 (mixHash a.hashCode b.hashCode)
    | .star a => mixHash 29 a.hashCode
  deriving DecidableEq, Repr

namespace PathRegex

theorem ne_of_hashCode_ne {a b : PathRegex} (h : a.hashCode ≠ b.hashCode) : a ≠ b :=
  fun e => h (e ▸ rfl)

/-- Pointer equality first, then cached hashes, then the structural comparison; swapped
    in for compiled code only (`@[csimp]`), as for `Concept.decEqFast`. -/
def decEqFast : DecidableEq PathRegex := fun a b =>
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    if h : a.hashCode = b.hashCode then instDecidableEqPathRegex a b
    else isFalse (ne_of_hashCode_ne h)

@[csimp] theorem decEq_eq_fast : @instDecidableEqPathRegex = @decEqFast := by
  funext a b; exact Subsingleton.elim _ _

instance : Hashable PathRegex := ⟨PathRegex.hashCode⟩

def Matches : PathRegex → Language
  | .zero => fun _ => False
  | .epsilon => (· = [])
  | .symbol r => (· = [r])
  | .alt a b => fun w => Matches a w ∨ Matches b w
  | .seq a b => fun w => ∃ u v, Matches a u ∧ Matches b v ∧ w = u ++ v
  | .star a => Repeats (Matches a)

def choice (es : List PathRegex) : PathRegex := es.foldr .alt .zero

def sequence (es : List PathRegex) : PathRegex := es.foldr .seq .epsilon

/-- A word divided into successive segments accepted by a list of languages. -/
inductive Segments : List Language → Language where
  | nil : Segments [] []
  | cons {L ls u v} : L u → Segments ls v → Segments (L :: ls) (u ++ v)

def nullable : PathRegex → Bool
  | .zero | .symbol _ => false
  | .epsilon | .star _ => true
  | .alt a b => a.nullable || b.nullable
  | .seq a b => a.nullable && b.nullable

/-- Partial derivatives give the transitions of a finite automaton. -/
def derivative (r : OrientedRole) : PathRegex → List PathRegex
  | .zero | .epsilon => []
  | .symbol s => if r == s then [.epsilon] else []
  | .alt a b => a.derivative r ++ b.derivative r
  | .seq a b =>
    (a.derivative r).map (fun p => .seq p b) ++ if a.nullable then b.derivative r else []
  | .star a => (a.derivative r).map (fun p => .seq p (.star a))

def accepts (e : PathRegex) : Word → Bool
  | [] => e.nullable
  | r :: w => (e.derivative r).any fun p => p.accepts w

/-- All noninitial states that can be reached by taking derivatives. -/
def residuals : PathRegex → List PathRegex
  | .zero | .epsilon => []
  | .symbol _ => [.epsilon]
  | .alt a b => a.residuals ++ b.residuals
  | .seq a b => a.residuals.map (fun p => .seq p b) ++ b.residuals
  | .star a => a.residuals.map (fun p => .seq p (.star a))

def alt' : PathRegex → PathRegex → PathRegex
  | .zero, b => b
  | a, .zero => a
  | a, b => .alt a b

def seq' : PathRegex → PathRegex → PathRegex
  | .zero, _ | _, .zero => .zero
  | .epsilon, b => b
  | a, .epsilon => a
  | a, b => .seq a b

def star' : PathRegex → PathRegex
  | .zero | .epsilon => .epsilon
  | a => .star a

def simplify : PathRegex → PathRegex
  | .alt a b => alt' a.simplify b.simplify
  | .seq a b => seq' a.simplify b.simplify
  | .star a => star' a.simplify
  | e => e

def letters : PathRegex → List OrientedRole
  | .zero | .epsilon => []
  | .symbol r => [r]
  | .alt a b | .seq a b => a.letters ++ b.letters
  | .star a => a.letters

end PathRegex

end Sabrina.RoleChains
