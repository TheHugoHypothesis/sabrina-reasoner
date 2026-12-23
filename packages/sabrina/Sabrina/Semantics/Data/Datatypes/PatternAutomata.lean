import Sabrina.Semantics.Data.Datatypes.Extended

/-! Partial derivatives and finite residuals for the existing datatype pattern
syntax. The matcher and the partial derivative machine recognize the same
regular language. -/

namespace Sabrina.OWL2.Datatypes

abbrev Word := List Char

inductive Repeats (L : Word → Prop) : Word → Prop where
  | nil : Repeats L []
  | cons {u v} : L u → Repeats L v → Repeats L (u ++ v)

namespace Regex

def Matches : Regex → Word → Prop
  | .empty => fun _ => False
  | .eps => (· = [])
  | .any => fun w => ∃ c, w = [c] ∧ (c == '\n' || c == '\r') = false
  | .pred p => fun w => ∃ c, w = [c] ∧ p.accepts c = true
  | .alt a b => fun w => Matches a w ∨ Matches b w
  | .seq a b => fun w => ∃ u v, Matches a u ∧ Matches b v ∧ w = u ++ v
  | .star a => Repeats (Matches a)

/-- Partial derivatives give the transitions of a finite automaton. -/
def derivative (r : Char) : Regex → List Regex
  | .empty | .eps => []
  | .any => if r == '\n' || r == '\r' then [] else [.eps]
  | .pred p => if p.accepts r then [.eps] else []
  | .alt a b => a.derivative r ++ b.derivative r
  | .seq a b =>
    (a.derivative r).map (fun p => .seq p b) ++ if a.nullable then b.derivative r else []
  | .star a => (a.derivative r).map (fun p => .seq p (.star a))

def accepts (e : Regex) : Word → Bool
  | [] => e.nullable
  | r :: w => (e.derivative r).any fun p => p.accepts w

/-- All noninitial states that can be reached by taking derivatives. -/
def residuals : Regex → List Regex
  | .empty | .eps => []
  | .any | .pred _ => [.eps]
  | .alt a b => a.residuals ++ b.residuals
  | .seq a b => a.residuals.map (fun p => .seq p b) ++ b.residuals
  | .star a => a.residuals.map (fun p => .seq p (.star a))

end Regex

end Sabrina.OWL2.Datatypes
