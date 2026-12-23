import Sabrina.Semantics.Data.Datatypes.PatternAutomata
import Sabrina.Calculi.Tableau.SROIQD.Termination.RegularWords

/-! Determinization of the partial-derivative automaton for datatype
patterns. All states fit in the powerset of the finite residual list. -/

namespace Sabrina.OWL2.SROIQD.Termination.StringPatternMachine

open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.RegularWords

private def subsets : List α → List (List α)
  | [] => [[]]
  | a :: as => subsets as ++ (subsets as).map (a :: ·)

private theorem mem_subsets_iff {α : Type} {s u : List α} :
    s ∈ subsets u ↔ s.Sublist u := by
  induction u generalizing s with
  | nil => simp [subsets]
  | cons a as ih =>
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact .cons _ (ih.mp h)
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        exact .cons_cons _ (ih.mp ht)
    · intro h
      cases h with
      | cons _ h => exact List.mem_append_left _ (ih.mpr h)
      | cons_cons _ h => exact List.mem_append_right _ (List.mem_map_of_mem (ih.mpr h))

def residualPool (r : Regex) : List Regex := r :: r.residuals

def advance (r : Regex) (s : List Regex) (c : Char) : List Regex :=
  let edges := s.flatMap (Regex.derivative c)
  (residualPool r).filter edges.contains

def machine (r : Regex) (alphabet : List Char) : Machine (List Regex) Char where
  statePool := fun _ => subsets (residualPool r)
  alphabet
  transition := advance r
  final := fun s => s.any Regex.nullable
  closed := by
    intro s hs c hc
    exact mem_subsets_iff.mpr List.filter_sublist

theorem start_mem (r : Regex) (alphabet : List Char) : [r] ∈ (machine r alphabet).states :=
  mem_subsets_iff.mpr (List.Sublist.cons_cons _ (List.nil_sublist _))

def sample (r : Regex) (alphabet : List Char) (K : Nat) : List (List Char) :=
  (machine r alphabet).sampleReachable K [r] (start_mem r alphabet)

end Sabrina.OWL2.SROIQD.Termination.StringPatternMachine
