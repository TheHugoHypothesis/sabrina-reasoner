import Sabrina.Calculi.Tableau.SROIQD.Termination.TextbookSRIQABox
import Sabrina.Calculi.Tableau.SROIQD.Termination.OWLHierarchy

/-! A reduction from intersection emptiness for two start symbols of a binary
context-free grammar in Chomsky normal form. The role box passes both
the reference oriented-role test and the written OWL hierarchy condition. -/

namespace Sabrina.OWL2.RoleHierarchy.GrammarBoundary

open SROIQD.TextbookSRIQ
open Sabrina.ALC (OrientedRole)

inductive Production where
  | terminal (head : String) (bit : Bool)
  | binary (head left right : String)
  deriving DecidableEq, Repr

inductive Generates (g : List Production) : String → List Bool → Prop where
  | terminal {a bit} : .terminal a bit ∈ g → Generates g a [bit]
  | binary {a b c u v} : .binary a b c ∈ g → Generates g b u → Generates g c v →
      Generates g a (u ++ v)

def DisjointStarts (g : List Production) (a b : String) : Prop :=
  ∀ w, Generates g a w → ¬ Generates g b w

def tag (k : Char) (s : String) : String := String.ofList (k :: s.toList)

def letter (bit : Bool) : String := if bit then "1" else "0"

/-- For a binary production, the first chain reads the two edges backwards.
The first unary inclusion turns its result forwards. The second chain uses
the compulsory loop to copy the result backwards, and the final unary
inclusion transfers it to the grammar role. Distinct tag pairs separate the
strict chain comparisons from the directed unary inclusions. -/
def clauses : Production → List Inclusion
  | .terminal a bit => [⟨.inverse (letter bit), [], tag 'n' a⟩]
  | .binary a b c =>
    [⟨.inverse (tag 'n' c), [.inverse (tag 'n' b)], tag 'h' a⟩,
     ⟨.inverse (tag 'h' a), [], tag 'm' a⟩,
     ⟨.inverse (tag 'm' a), [.inverse "i"], tag 'l' a⟩,
     ⟨.inverse (tag 'l' a), [], tag 'n' a⟩]

def serial (bit : Bool) : Concept × Concept :=
  (.top, .some (.inverse (letter bit)) .top)

def grammarKB (g : List Production) (a b : String) : KnowledgeBase where
  tboxRBox := { hierarchy := g.flatMap clauses
                tbox := [serial false, serial true, (.top, .self (.named "i"))] }
  abox := [.concept (.all (.named (tag 'n' a)) (.atom "mark")) "root",
           .concept (.all (.named (tag 'n' b)) (.neg (.atom "mark"))) "root"]

def walk (m : Model) : List Bool → m.Object → m.Object → Prop
  | [], x, y => x = y
  | t :: w, x, y => ∃ z, m.relations (letter t) z x ∧ walk m w z y

def lang (g : List Production) (s : String) (x y : List Bool) : Prop :=
  ∃ w, Generates g s w ∧ y = x ++ w

def wordRelation (g : List Production) (r : String) (x y : List Bool) : Prop :=
  match r.toList with
  | ['0'] => x = y ++ [false]
  | ['1'] => x = y ++ [true]
  | ['i'] => x = y
  | 'n' :: s | 'm' :: s => lang g (String.ofList s) x y
  | 'l' :: s | 'h' :: s => lang g (String.ofList s) y x
  | _ => False

def wordModel (g : List Production) (start : String) : ABoxModel :=
  ⟨⟨List Bool, ⟨[]⟩, fun _ w => Generates g start w, wordRelation g⟩, fun _ => []⟩

def orientedLess : Role → Role → Prop
  | .inverse _, .named _ => True
  | _, _ => False

def roleTag (r : OrientedRole) : Option Char :=
  (r.1.toList.drop (encodeName "").toList.length).head?

def Less (x y : Option Char) : Prop :=
  (x = some 'n' ∧ y = some 'h') ∨ ((x = some 'm' ∨ x = some 'i') ∧ y = some 'l')

def Unary (x y : Option Char) : Prop :=
  (x = some 'h' ∧ y = some 'm') ∨ (x = some 'l' ∧ y = some 'n') ∨
  ((x = some '0' ∨ x = some '1') ∧ y = some 'n')

def grammarSubclass (a b : String) : Axiom :=
  .subClassOf (Concept.all (.named (tag 'n' a)) (.atom "mark")).toOWL
    (Concept.neg (.all (.named (tag 'n' b)) (.neg (.atom "mark")))).toOWL

/-- Separate starts and production lists. Nonterminal names can overlap. -/
structure Grammar where
  start : String
  rules : List Production
  deriving DecidableEq, Repr

def listFor (left right : Grammar) (side : Bool) : List Production :=
  if side then right.rules else left.rules

def scopeName (side : Bool) := tag (if side then 'R' else 'L')

def rename (side : Bool) : Production → Production
  | .terminal a t => .terminal (scopeName side a) t
  | .binary a b c => .binary (scopeName side a) (scopeName side b) (scopeName side c)

def merge (l r : Grammar) : List Production :=
  (l.rules.map (rename false)) ++ (r.rules.map (rename true))

def encodePair (l r : Grammar) : KnowledgeBase :=
  grammarKB (merge l r) (scopeName false l.start) (scopeName true r.start)

end Sabrina.OWL2.RoleHierarchy.GrammarBoundary
