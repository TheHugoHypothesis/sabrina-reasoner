import Sabrina.Procedures.Classification.KnownPossible
import Proofs.Procedures.Classification.HierarchyBuild
import Proofs.Kernel.LocalModelCheck.Graph
import Proofs.Kernel.LocalModelCheck.CertCtx
import Proofs.Kernel.LocalModelCheck.Checker
import Proofs.Kernel.LocalModelCheck.SoundnessHelpers
import Proofs.Kernel.LocalModelCheck.Soundness
import Proofs.Kernel.RefutationCheck
import Proofs.Kernel.SaturationGraft

/-! Proofs about `Sabrina.Procedures.Classification.KnownPossible`. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification
open Sabrina.OWL2.SatGraph.Coupled

theorem runCKPWaves_workers_eq {S Out Pay : Type} (numWorkers tpw : Nat)
    (solveVerify : S → IRI → Option Out × Pay)
    (absorbWave : S → List (IRI × (Option Out × Pay)) → S)
    (waves : List (List IRI)) (state : S) (acc : Std.HashMap IRI Out) :
    runCKPWaves numWorkers tpw solveVerify absorbWave waves state acc =
      runCKPWaves 1 tpw solveVerify absorbWave waves state acc := by
  induction waves generalizing state acc with
  | nil => rfl
  | cons w rest ih =>
    unfold runCKPWaves
    simp only [mapParallel_eq]
    exact ih _ _

private theorem foldl_insert_sound {Out Pay : Type} {P : IRI → Out → Prop}
    (results : List (IRI × (Option Out × Pay))) (init : Std.HashMap IRI Out)
    (hinit : ∀ a out, init[a]? = some out → P a out)
    (hres : ∀ r ∈ results, ∀ out, r.2.1 = some out → P r.1 out) :
    ∀ a out,
      (results.foldl (init := init) fun m ap =>
        match ap.2.1 with | some o => m.insert ap.1 o | none => m)[a]? = some out →
      P a out := by
  induction results generalizing init with
  | nil => exact hinit
  | cons r rest ih =>
    intro a out hget
    simp only [List.foldl_cons] at hget
    apply ih _ _ (fun x hx => hres x (List.mem_cons_of_mem r hx)) a out hget
    intro x o hx
    cases hr : r.2.1 with
    | none =>
      rw [hr] at hx
      exact hinit x o hx
    | some o0 =>
      rw [hr] at hx
      rw [Std.HashMap.getElem?_insert] at hx
      by_cases hrx : (r.1 == x) = true
      · rw [hrx] at hx; simp only [↓reduceIte, Option.some.injEq] at hx
        subst hx
        rw [← beq_iff_eq.mp hrx]
        exact hres r List.mem_cons_self o0 hr
      · rw [Bool.eq_false_iff.mpr hrx] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
        exact hinit x o hx

theorem runCKPWaves_sound {S Out Pay : Type} {P : IRI → Out → Prop}
    (numWorkers tpw : Nat)
    (solveVerify : S → IRI → Option Out × Pay)
    (absorbWave : S → List (IRI × (Option Out × Pay)) → S)
    (hsolve : ∀ st a out, (solveVerify st a).1 = some out → P a out)
    (waves : List (List IRI)) (state : S) (acc : Std.HashMap IRI Out)
    (hacc : ∀ a out, acc[a]? = some out → P a out) :
    ∀ a out, (runCKPWaves numWorkers tpw solveVerify absorbWave waves state acc)[a]? = some out →
      P a out := by
  induction waves generalizing state acc with
  | nil => exact hacc
  | cons w rest ih =>
    unfold runCKPWaves
    rw [mapParallel_eq]
    apply ih
    apply foldl_insert_sound _ _ hacc
    intro r hr out hout
    rw [List.mem_map] at hr
    obtain ⟨a, _, rfl⟩ := hr
    exact hsolve state a out hout

end Sabrina.OWL2.Classifiers
