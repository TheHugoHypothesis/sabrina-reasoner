import Sabrina.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer
import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Semantics.OWL2.RealTransfer
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Frontend.Preprocess.RealUnfold

/-! # Soundness of `fastConsistencyCheck`

`fastConsistencyCheck o = some b` means `b = true ↔ Satisfiable realDatatypeMap o` whenever `o`
is real-free after unfolding its datatype definitions (`fastConsistencyCheck_sound`), and
`b = true ↔ Satisfiable datatypeMap o` under the same condition
(`fastConsistencyCheck_sound_datatypeMap`). Each branch is proved on its own:

1. the SROIQ(D) tableau on the normalized problem (`tableauBranch_sound`);
2. the EL++ engine on `normalizeEL o` (`elBranch_sound`);
3. the counter-problem tableau for `existsWitnessAxiom e :: base` (`counterBranch_sound`);
4. the exact decision `decideRealOntology?` under `realDatatypeMap` (`decideRealOntology_iff`).

The engines of branches 1–3 are proved under `datatypeMap`, branch 4 under `realDatatypeMap`;
`satisfiable_real_iff'` joins them on inputs that are real-free once their datatype
definitions are unfolded (`Ontology.realFreeUnfolded`). -/

namespace Sabrina.OWL2.Classification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination.WiderData (decideRealOntology? decideRealOntology_iff)
open Sabrina.OWL2.SROIQD.Termination.ExactQuery (existsWitnessAxiom)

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

/-! ## 4. Assembly -/

/-- Every answer of `fastConsistencyCheckPlain` decides satisfiability under the official
    semantics, given that `datatypeMap` and `realDatatypeMap` agree on `o`. The tableau decides
    `datatypeMap`; the EL branch and `decideRealOntology?` need no hypothesis. -/
theorem fastConsistencyCheckPlain_sound_of {o : Ontology}
    (hx : Satisfiable datatypeMap o ↔ Satisfiable realDatatypeMap o) {b : Bool}
    (h : fastConsistencyCheck.fastConsistencyCheckPlain o = some b) :
    b = true ↔ Satisfiable realDatatypeMap o := by
  unfold fastConsistencyCheck.fastConsistencyCheckPlain at h
  dsimp only at h
  split at h
  · split at h
    · rename_i elAxs hn
      split at h
      · rename_i m hd
        cases h
        exact elBranch_sound realDatatypeMap hn hd
      · rename_i pf hd
        cases h
        exact elBranch_sound realDatatypeMap hn hd
      · exact decideRealOntology_iff h
    · exact decideRealOntology_iff h
  · split at h
    · rename_i defs p hn
      split at h
      · rename_i b' hb
        cases h
        exact (tableauBranch_sound hn hb).trans hx
      · exact decideRealOntology_iff h
    · exact decideRealOntology_iff h

/-- **`fastConsistencyCheck` is sound and complete for the OWL 2 semantics** whenever
    `datatypeMap` and `realDatatypeMap` agree on the satisfiability of `o`. The hypothesis is
    discharged by `realFreeUnfolded` (`fastConsistencyCheck_sound`) or by a successful wider-data
    encoding (`fastConsistencyCheck_sound_wider`). It is a hypothesis, not a runtime check:
    checking it per call costs too much (the wider encoding on `ore_ont_9240` took its
    classification from 6 s to over 120 s). -/
theorem fastConsistencyCheck_sound_of {o : Ontology}
    (hx : Satisfiable datatypeMap o ↔ Satisfiable realDatatypeMap o) {b : Bool}
    (h : fastConsistencyCheck o = some b) : b = true ↔ Satisfiable realDatatypeMap o := by
  unfold fastConsistencyCheck at h
  split at h
  · rename_i t top e base
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, rfl⟩ := hcond
      dsimp only at h
      split at h
      · rename_i b' hfast
        cases h
        split at hfast
        · rename_i defs p hn
          split at hfast
          · rename_i q hq
            exact (counterBranch_sound hn hq hfast).trans hx
          · cases hfast
        · cases hfast
      · exact decideRealOntology_iff h
    · exact fastConsistencyCheckPlain_sound_of hx h
  · exact fastConsistencyCheckPlain_sound_of hx h

theorem fastConsistencyCheckPlain_sound {o : Ontology} (ho : o.realFreeUnfolded = true) {b : Bool}
    (h : fastConsistencyCheck.fastConsistencyCheckPlain o = some b) :
    b = true ↔ Satisfiable realDatatypeMap o :=
  fastConsistencyCheckPlain_sound_of (satisfiable_real_iff' ho) h

/-- **`fastConsistencyCheck` is sound and complete for the OWL 2 semantics** on inputs that are
    real-free after unfolding their datatype definitions. -/
theorem fastConsistencyCheck_sound {o : Ontology} (ho : o.realFreeUnfolded = true) {b : Bool}
    (h : fastConsistencyCheck o = some b) : b = true ↔ Satisfiable realDatatypeMap o :=
  fastConsistencyCheck_sound_of (satisfiable_real_iff' ho) h

/-- The same on inputs with `owl:real` atoms whose normalized problem has a wider data encoding
    (`Ontology.realWider`). -/
theorem fastConsistencyCheck_sound_wider {o : Ontology} (ho : o.realWider = true) {b : Bool}
    (h : fastConsistencyCheck o = some b) : b = true ↔ Satisfiable realDatatypeMap o :=
  fastConsistencyCheck_sound_of (SROIQD.Termination.WiderData.satisfiable_real_iff_wider ho) h

/-- The same answers decide satisfiability under `datatypeMap`. -/
theorem fastConsistencyCheck_sound_datatypeMap {o : Ontology} (ho : o.realFreeUnfolded = true) {b : Bool}
    (h : fastConsistencyCheck o = some b) : b = true ↔ Satisfiable datatypeMap o :=
  (fastConsistencyCheck_sound ho h).trans (satisfiable_real_iff' ho).symm

/-- On such an ontology, `fastConsistencyCheck` is exact on every ontology the classifier and
    the realizer query: the added witness and counter-assertion axioms are data-free. -/
theorem fastConsistencyCheck_solvesQueriesOf {o : Ontology} (ho : o.realFreeUnfolded = true) :
    SolvesQueriesOf realDatatypeMap fastConsistencyCheck o := by
  exact ⟨fastConsistencyCheck_sound ho,
    fun a b _ h => fastConsistencyCheck_sound
      (realFreeUnfolded_cons_fixed ⟨fun _ => rfl, fun _ => rfl⟩ rfl ho
        (ax := existsWitnessAxiom (.intersection (.named a) (.complement (.named b))))) h,
    fun c ind _ h => fastConsistencyCheck_sound
      (realFreeUnfolded_cons_fixed ⟨fun _ => rfl, fun _ => rfl⟩ rfl ho
        (ax := .classAssertion (.complement (.named c)) (.named ind))) h⟩

/-- **The runtime classifier is sound and complete for the OWL 2 semantics** on inputs that are
    real-free after unfolding their datatype definitions. -/
theorem classifyOntologyRuntime_sound_complete {o : Ontology} (ho : o.realFreeUnfolded = true)
    {decls : List FunctionalSyntax.EntityDecl} {h : ClassHierarchy}
    (hcls : classifyOntologyRuntime o decls = some h) :
    (h.consistent = false → ¬ Satisfiable realDatatypeMap o) ∧
    (h.consistent = true →
      Satisfiable realDatatypeMap o ∧
      (∀ c, c ∈ h.unsatisfiable ↔ c ∈ collectNamedClasses o decls ∧
        Entails realDatatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔ a ∈ collectNamedClasses o decls ∧
        b ∈ collectNamedClasses o decls ∧
        Entails realDatatypeMap o [.subClassOf (.named a) (.named b)])) :=
  classifyOntologyWith_sound_complete_on (fastConsistencyCheck_solvesQueriesOf ho) hcls

/-- **The runtime realizer is sound and complete for the OWL 2 semantics** on inputs that are
    real-free after unfolding their datatype definitions. -/
theorem realizeOntologyRuntime_sound_complete {o : Ontology} (ho : o.realFreeUnfolded = true)
    {decls : List FunctionalSyntax.EntityDecl} {r : RealizationResult}
    (hreal : realizeOntologyRuntime o decls = some r) :
    (r.consistent = false → ¬ Satisfiable realDatatypeMap o) ∧
    (r.consistent = true →
      Satisfiable realDatatypeMap o ∧
      ∀ e ∈ r.entries,
        e.individual ∈ collectNamedIndividuals o decls ∧
        (∀ c, c ∈ e.allTypes ↔ c ∈ collectNamedClasses o decls ∧
          Entails realDatatypeMap o [.classAssertion (.named c) (.named e.individual)]) ∧
        (∀ c ∈ e.directTypes, c ∈ e.allTypes)) :=
  realizeOntologyWith_sound_complete_on (fastConsistencyCheck_solvesQueriesOf ho) hreal

end Sabrina.OWL2.Classification
