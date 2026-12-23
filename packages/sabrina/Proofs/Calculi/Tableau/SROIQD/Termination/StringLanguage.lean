import Sabrina.Calculi.Tableau.SROIQD.Termination.StringLanguage
import Proofs.Calculi.Tableau.SROIQD.Termination.StringPatternMachine
import Proofs.Semantics.Data.Datatypes.LanguageRangePattern

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.StringLanguage`. -/

namespace Sabrina.OWL2.SROIQD.Termination.StringLanguage

open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.RegularWords
open Sabrina.OWL2.SROIQD.Termination.StringPatternMachine

attribute [instance] Automaton.stateDecidable

theorem Automaton.sample_sound (a : Automaton) (K : Nat) :
    (a.sample K).Nodup ∧ (a.sample K).length ≤ K ∧
      ∀ w ∈ a.sample K, a.accepts w = true ∧ ∀ c ∈ w, c ∈ a.graph.alphabet :=
  a.graph.sampleReachable_sound K a.start_mem

theorem Automaton.sample_complete_of_lt (a : Automaton) (K : Nat)
    (hshort : (a.sample K).length < K) {w : List Char}
    (hw : a.accepts w = true) (hchar : ∀ c ∈ w, c ∈ a.graph.alphabet) :
    w ∈ a.sample K :=
  a.graph.sampleReachable_complete K a.start_mem hshort hw hchar

theorem pattern_iff (r : Regex) (alphabet w : List Char) :
    (pattern r alphabet).accepts w = true ↔ r.Matches w :=
  StringPatternMachine.accepts_iff r alphabet w

private theorem negate_at (a : Automaton) (s : a.State) (w : List Char) :
    (negate a).graph.accepts s w = !a.graph.accepts s w := by
  induction w generalizing s with
  | nil => rfl
  | cons c w ih => exact ih (a.graph.transition s c)

theorem negate_accepts (a : Automaton) (w : List Char) :
    (negate a).accepts w = !a.accepts w :=
  negate_at a a.start w

private theorem combine_at (op : Bool → Bool → Bool) (a b : Automaton)
    (h : a.graph.alphabet = b.graph.alphabet) (x : a.State) (y : b.State) (w : List Char) :
    (combine op a b h).graph.accepts (x, y) w = op (a.graph.accepts x w) (b.graph.accepts y w) := by
  induction w generalizing x y with
  | nil => rfl
  | cons c w ih => exact ih (a.graph.transition x c) (b.graph.transition y c)

theorem combine_accepts (op : Bool → Bool → Bool) (a b : Automaton)
    (h : a.graph.alphabet = b.graph.alphabet) (w : List Char) :
    (combine op a b h).accepts w = op (a.accepts w) (b.accepts w) :=
  combine_at op a b h a.start b.start w

theorem Constraint.compile_iff (f : Constraint) (alphabet w : List Char) :
    (f.compile alphabet).val.accepts w = true ↔ f.Holds w := by
  induction f with
  | atom r => exact pattern_iff r alphabet w
  | and a b ia ib =>
    simp only [Constraint.compile, Constraint.Holds, combine_accepts, Bool.and_eq_true]
    exact and_congr ia ib
  | or a b ia ib =>
    simp only [Constraint.compile, Constraint.Holds, combine_accepts, Bool.or_eq_true]
    exact or_congr ia ib
  | not a ih =>
    simp only [Constraint.compile, Constraint.Holds, negate_accepts, Bool.not_eq_true', Bool.eq_false_iff]
    exact not_congr ih

theorem Constraint.sample_exact (f : Constraint) (alphabet : List Char) (K : Nat) :
    (f.sample alphabet K).Nodup ∧ (f.sample alphabet K).length ≤ K ∧
    (∀ w ∈ f.sample alphabet K, f.Holds w ∧ ∀ c ∈ w, c ∈ alphabet) ∧
    ((f.sample alphabet K).length < K → ∀ w,
      f.Holds w → (∀ c ∈ w, c ∈ alphabet) → w ∈ f.sample alphabet K) := by
  let a := f.compile alphabet
  obtain ⟨hnd, hcap, hsound⟩ := a.val.sample_sound K
  refine ⟨hnd, hcap, fun w hw => ?_, fun hshort w hw ha => ?_⟩
  · obtain ⟨hv, hall⟩ := hsound w hw
    exact ⟨(f.compile_iff alphabet w).mp hv, fun c hc => a.property ▸ hall c hc⟩
  · exact a.val.sample_complete_of_lt K hshort ((f.compile_iff alphabet w).mpr hw)
      fun c hc => a.property.symm ▸ ha c hc

#print axioms Constraint.sample_exact

end Sabrina.OWL2.SROIQD.Termination.StringLanguage
