import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Semantics.OWL2.RealTransfer
import Sabrina.Calculi.Saturation.ELNormalizeSound

/-! # Soundness of `fastConsistencyCheck`

`fastConsistencyCheck o = some b` means `b = true ↔ Satisfiable realDatatypeMap o` whenever `o`
is real-free (`fastConsistencyCheck_sound_real`), and `b = true ↔ Satisfiable datatypeMap o`
under the same condition (`fastConsistencyCheck_sound`). Each branch is proved on its own:

1. the SROIQ(D) tableau on the normalized problem (`tableauBranch_sound`);
2. the EL++ engine on `normalizeEL o` (`elBranch_sound`);
3. the counter-problem tableau for `existsWitnessAxiom e :: base` (`counterBranch_sound`);
4. the exact decision `decideRealOntology?` under `realDatatypeMap` (`decideRealOntology_iff`).

The engines of branches 1–3 are proved under `datatypeMap`, branch 4 under `realDatatypeMap`;
`satisfiable_real_iff` joins them on real-free inputs. -/

namespace Sabrina.OWL2.Classification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

/-! ## 1. The tableau branch -/

theorem tryTableauSat_sound {p : Problem} {b : Bool} (h : tryTableauSat p = some b) :
    b = true ↔ p.Sat := by
  unfold tryTableauSat at h
  split at h
  · dsimp only at h
    split at h
    · rename_i ev _
      split at h
      · rename_i hchk
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true] at hchk
        have hc := SROIQD.checkEvidence_sound hchk.2
        unfold SROIQD.evidenceClaim at hc
        cases hm : ev.isModel <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        · exact ⟨fun h => h.elim, fun h => hc h⟩
        · exact ⟨fun _ => hc, fun _ => trivial⟩
      · simp at h
    · simp at h
  · simp at h

theorem sat_iff_models_of_root_top {p : Problem} (h : p.root = .top) :
    p.Sat ↔ ∃ i : Interpretation datatypeMap, p.Models i :=
  ⟨fun ⟨i, hi, _⟩ => ⟨i, hi⟩,
   fun ⟨i, hi⟩ => ⟨i, hi, i.objectNonempty.elim fun x => ⟨x, by rw [h]; trivial⟩⟩⟩

/-- The tableau on the normalized problem decides `datatypeMap` satisfiability of the input. -/
theorem tableauBranch_sound {o : Ontology} {defs : Normalize.DatatypeDefs} {p : Problem} {b : Bool}
    (hn : Normalize.normalizeWithDefs o = some (defs, p)) (h : tryTableauSat p = some b) :
    b = true ↔ Satisfiable datatypeMap o :=
  (tryTableauSat_sound h).trans ((sat_iff_models_of_root_top (Normalize.normalizeWithDefs_root hn)).trans
    (Normalize.normalizeWithDefs_satisfiable_iff_models (fun _ h => h)
      (fun d => (DataRanges.lowerSmallRanges d).2) hn).symm)

/-! ## 2. The EL++ branch -/

/-- The EL++ engine on `normalizeEL o` decides satisfiability of `o` under any datatype map. -/
theorem elBranch_sound (dm : DatatypeMap) {o : Ontology} {axs : List EL.ELAxiom}
    {r : EL.ELModel ⊕ EL.ELProof}
    (hn : EL.normalizeEL o = some axs) (h : EL.decideELConsistency axs = some r) :
    (r.isLeft = true ↔ Satisfiable dm o) := by
  rw [← EL.normalizeEL_sat_iff hn]
  obtain ⟨hsat, hunsat⟩ := EL.decideELConsistency_sound_with dm (axs := axs)
  cases r with
  | inl m => exact ⟨fun _ => hsat m h, fun _ => rfl⟩
  | inr pf => exact ⟨fun h' => (by cases h'), fun hs => absurd hs (hunsat pf h)⟩

/-! ## 3. The counter-problem branch -/

/-- `Problem.Models` does not read the root concept. -/
theorem models_withRoot {dm : DatatypeMap} (i : Interpretation dm) (p : Problem) (r : Concept) :
    Problem.Models i { p with root := r } ↔ Problem.Models i p :=
  ⟨fun h => by cases h; constructor <;> assumption,
   fun h => by cases h; constructor <;> assumption⟩

theorem counterProblem_sat_iff (p : Problem) (q : Inclusion) :
    (counterProblem p q).Sat ↔
      ∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, holds i x q.sub ∧ ¬ holds i x q.sup := by
  unfold Problem.Sat counterProblem
  simp only [holds, holds_dual, models_withRoot]

/-- The tableau on `counterProblem p q`, where `p` normalizes `base` and `q` is the single
    inclusion of `e ⊑ ⊥`, decides `datatypeMap` satisfiability of `existsWitnessAxiom e :: base`. -/
theorem counterBranch_sound {base : Ontology} {defs : Normalize.DatatypeDefs} {p : Problem}
    {e : ClassExpr} {q : Inclusion} {b : Bool}
    (hn : Normalize.normalizeWithDefs base = some (defs, p))
    (hq : Normalize.queryToInclusions defs (.subClassOf e (.named nothing)) = some [q])
    (h : tryTableauSat (counterProblem p q) = some b) :
    b = true ↔ Satisfiable datatypeMap
      (.subClassOf (.named thing) (.objectSome (.named topObjectProperty) e) :: base) := by
  rw [tryTableauSat_sound h, counterProblem_sat_iff, Normalize.normalizeWithDefs_witness_sat_iff hn hq]
  simp only [List.mem_singleton, exists_eq_left]

end Sabrina.OWL2.Classification
