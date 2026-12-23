import Sabrina.Procedures.Validation.StrictOWL2DL
import Proofs.Semantics.OWL2.WellFormed
import Proofs.Calculi.Tableau.SROIQD.Termination.RegularOWL2DLDecision

/-! Proofs about `Sabrina.Procedures.Validation.StrictOWL2DL`. -/

namespace Sabrina.OWL2.StrictOWL2DL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.WellFormed
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.RoleHierarchy.Unified
open Sabrina.OWL2.SROIQD.Termination.WiderData

/-- Soundness and completeness of `checkStrictOWL2DL` with respect to `StrictOWL2DLOntology`. -/
theorem checkStrictOWL2DL_iff (o : Ontology) :
    checkStrictOWL2DL o = true ↔ StrictOWL2DLOntology o := by
  unfold checkStrictOWL2DL StrictOWL2DLOntology
  cases h : normalizeWithDefs o with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, _, hnorm, _⟩
    cases hnorm
  | some pair =>
    rcases pair with ⟨defs, p⟩
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, checkAcyclicOWL2DLInput_iff]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨hroot, hax⟩, htop⟩, hanon⟩, hfor⟩, hpat⟩, hacyc⟩
      exact ⟨defs, p, rfl, hroot, hax, htop, hanon, hfor, hpat, hacyc⟩
    · rintro ⟨defs', p', hnorm, hroot, hax, htop, hanon, hfor, hpat, hacyc⟩
      cases hnorm
      exact ⟨⟨⟨⟨⟨⟨hroot, hax⟩, htop⟩, hanon⟩, hfor⟩, hpat⟩, hacyc⟩

private theorem ite_not_isNone (b : Bool) (msg : String) (k : Option String) :
    (if !b then some msg else k).isNone = (b && k.isNone) := by
  cases b <;> rfl

theorem diagnoseStrictOWL2DL_isNone_iff (o : Ontology) :
    (diagnoseStrictOWL2DL o).isNone = true ↔ StrictOWL2DLOntology o := by
  rw [← checkStrictOWL2DL_iff]
  unfold diagnoseStrictOWL2DL checkStrictOWL2DL
  cases h : normalizeWithDefs o with
  | none => simp
  | some pair =>
    rcases pair with ⟨defs, p⟩
    simp only [ite_not_isNone, Option.isNone_none, Bool.and_true]
    have htail :
        (p.checkSimpleWithTop &&
          (p.chains.all (fun c => decide (2 ≤ c.body.length)) &&
            ((Sabrina.RoleChains.findRank (ordinaryRules p.rules) (ordinaryChains p.chains)).isSome &&
              checkAcyclicOWL2DLInput p))) = checkAcyclicOWL2DLInput p := by
      unfold checkAcyclicOWL2DLInput
      cases p.allConcepts.all Concept.coreClasses <;>
      cases p.allDataLiterals.all (fun l => (decodeLiteral l).isSome) <;>
      cases p.allDataRanges.all isWiderDataRange <;>
      cases p.checkSimpleWithTop <;>
      cases p.chains.all (fun c => decide (2 ≤ c.body.length)) <;>
      cases (Sabrina.RoleChains.findRank (ordinaryRules p.rules) (ordinaryChains p.chains)).isSome <;>
      rfl
    rw [htail]
    simp only [Bool.and_assoc]

theorem decideStrictOWL2DLReal_iff {o : Ontology} (h : StrictOWL2DLOntology o) :
    decideStrictOWL2DLReal o h = true ↔ Satisfiable realDatatypeMap o :=
  decideRealOntology_iff (Option.some_get (decideRealOntology_isSome_of_strict h)).symm

#print axioms checkStrictOWL2DL_iff

#print axioms diagnoseStrictOWL2DL_isNone_iff

#print axioms decideStrictOWL2DLReal_iff

end Sabrina.OWL2.StrictOWL2DL
