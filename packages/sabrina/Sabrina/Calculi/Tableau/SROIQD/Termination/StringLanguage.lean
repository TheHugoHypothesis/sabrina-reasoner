import Sabrina.Calculi.Tableau.SROIQD.Termination.StringPatternMachine
import Sabrina.Semantics.Data.Datatypes.LanguageRangePattern

/-! Regular string constraints compose by product and complement. This
module supplies the exact Boolean-language decision step over a supplied
alphabet of concrete characters. -/

namespace Sabrina.OWL2.SROIQD.Termination.StringLanguage

open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.RegularWords
open Sabrina.OWL2.SROIQD.Termination.StringPatternMachine

structure Automaton where
  State : Type
  stateDecidable : DecidableEq State
  graph : Machine State Char
  start : State
  start_mem : start ∈ graph.states

attribute [instance] Automaton.stateDecidable

def Automaton.accepts (a : Automaton) (w : List Char) : Bool :=
  a.graph.accepts a.start w

def Automaton.sample (a : Automaton) (K : Nat) : List (List Char) :=
  a.graph.sampleReachable K a.start a.start_mem

def pattern (r : Regex) (alphabet : List Char) : Automaton where
  State := List Regex
  stateDecidable := inferInstance
  graph := StringPatternMachine.machine r alphabet
  start := [r]
  start_mem := StringPatternMachine.start_mem r alphabet

def negate (a : Automaton) : Automaton where
  State := a.State
  stateDecidable := a.stateDecidable
  graph := { a.graph with final := fun s => !a.graph.final s }
  start := a.start
  start_mem := a.start_mem

def combine (op : Bool → Bool → Bool) (a b : Automaton)
    (h : a.graph.alphabet = b.graph.alphabet) : Automaton where
  State := a.State × b.State
  stateDecidable := inferInstance
  graph := {
    statePool := fun _ => a.graph.states.flatMap fun x => b.graph.states.map (x, ·)
    alphabet := a.graph.alphabet
    transition := fun (x, y) c => (a.graph.transition x c, b.graph.transition y c)
    final := fun (x, y) => op (a.graph.final x) (b.graph.final y)
    closed := by
      rintro ⟨x, y⟩ hs c hc
      obtain ⟨sx, hx, xy⟩ := List.mem_flatMap.mp hs
      obtain ⟨sy, hy, he⟩ := List.mem_map.mp xy
      cases he
      exact List.mem_flatMap.mpr ⟨_, a.graph.closed _ hx c hc,
        List.mem_map_of_mem (b.graph.closed _ hy c (h ▸ hc))⟩ }
  start := (a.start, b.start)
  start_mem := List.mem_flatMap.mpr ⟨_, a.start_mem, List.mem_map_of_mem b.start_mem⟩

inductive Constraint where
  | atom (r : Regex)
  | and (a b : Constraint)
  | or (a b : Constraint)
  | not (a : Constraint)

def Constraint.Holds : Constraint → List Char → Prop
  | .atom r, w => r.Matches w
  | .and a b, w => a.Holds w ∧ b.Holds w
  | .or a b, w => a.Holds w ∨ b.Holds w
  | .not a, w => ¬ a.Holds w

def Constraint.compile (alphabet : List Char) : (f : Constraint) →
    { a : Automaton // a.graph.alphabet = alphabet }
  | .atom r => ⟨pattern r alphabet, rfl⟩
  | .and a b =>
    let x := a.compile alphabet
    let y := b.compile alphabet
    ⟨combine (· && ·) x.val y.val (x.property.trans y.property.symm), x.property⟩
  | .or a b =>
    let x := a.compile alphabet
    let y := b.compile alphabet
    ⟨combine (· || ·) x.val y.val (x.property.trans y.property.symm), x.property⟩
  | .not a =>
    let x := a.compile alphabet
    ⟨negate x.val, x.property⟩

def Constraint.sample (f : Constraint) (alphabet : List Char) (K : Nat) : List (List Char) :=
  (f.compile alphabet).val.sample K

end Sabrina.OWL2.SROIQD.Termination.StringLanguage
