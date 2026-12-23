import Sabrina.Calculi.Tableau.SROIQD.Termination.UnicodeStringSampling

/-! A tagged string has two separately testable coordinates. Boolean
combinations of text patterns and language ranges are finite unions of
products of regular languages. -/

namespace Sabrina.OWL2.SROIQD.Termination.TaggedStringSampling

open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.StringLanguage

abbrev Rectangle := Constraint × Constraint

abbrev TaggedWord := List Char × List Char

def Rectangle.Holds (r : Rectangle) (w : TaggedWord) : Prop :=
  r.1.Holds w.1 ∧ r.2.Holds w.2

def universal : Constraint := .not (.atom .empty)

def intersect (a b : List Rectangle) : List Rectangle :=
  a.flatMap fun x => b.map fun y => (.and x.1 y.1, .and x.2 y.2)

def complement : List Rectangle → List Rectangle
  | [] => [(universal, universal)]
  | r :: rest =>
    intersect [(.not r.1, universal), (universal, .not r.2)] (complement rest)

inductive Formula where
  | text (f : Constraint)
  | tag (f : Constraint)
  | and (x y : Formula)
  | or (x y : Formula)
  | not (x : Formula)

def Formula.Holds : Formula → TaggedWord → Prop
  | .text f, w => f.Holds w.1
  | .tag f, w => f.Holds w.2
  | .and a b, w => a.Holds w ∧ b.Holds w
  | .or a b, w => a.Holds w ∨ b.Holds w
  | .not a, w => ¬ a.Holds w

def Formula.rectangles : Formula → List Rectangle
  | .text f => [(f, universal)]
  | .tag f => [(universal, f)]
  | .and a b => intersect a.rectangles b.rectangles
  | .or a b => a.rectangles ++ b.rectangles
  | .not a => complement a.rectangles

def Rectangle.samples (r : Rectangle) (K : Nat) : List TaggedWord :=
  let tags := UnicodeStringSampling.sample r.2 K
  (UnicodeStringSampling.sample r.1 K).flatMap fun x =>
    tags.map (x, ·)

def Formula.sample (f : Formula) (K : Nat) : List TaggedWord :=
  ((f.rectangles.flatMap fun r => r.samples K).eraseDups).take K

end Sabrina.OWL2.SROIQD.Termination.TaggedStringSampling
