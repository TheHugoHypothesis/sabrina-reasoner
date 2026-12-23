import Sabrina.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer
import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Semantics.OWL2.RealTransfer
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Frontend.Preprocess.RealUnfold
import Proofs.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer
import Proofs.Procedures.Classification.Hierarchy
import Proofs.Semantics.OWL2.RealTransfer
import Proofs.Calculi.Saturation.ELNormalizeSound
import Proofs.Frontend.Preprocess.RealUnfold

/-! # Soundness of `fastConsistencyCheck`

`fastConsistencyCheck o = some b` means `b = true ↔ Satisfiable realDatatypeMap o` on every
input (`fastConsistencyCheck_exact`), and `b = true ↔ Satisfiable datatypeMap o` when `o` is
real-free after unfolding its datatype definitions (`fastConsistencyCheck_sound_datatypeMap`). Each branch is proved on its own:

1. the SROIQ(D) tableau on the normalized problem (`tableauBranch_sound`);
2. the EL++ engine on `normalizeEL o` (`elBranch_sound`);
3. the counter-problem tableau for `existsWitnessAxiom e :: base` (`counterBranch_sound`);
4. the exact decision `decideRealOntology?` under `realDatatypeMap` (`decideRealOntology_iff`).

The tableau of branches 1 and 3 is proved under `datatypeMap`, the EL++ engine under any map,
and branch 4 under `realDatatypeMap`. The tableau runs only when `needsExactDataSolverFirst` is
false: then the problem has no built-in data property and either no `owl:real` atom or a wider
data encoding, and both give the same satisfiability under the two maps
(`sat_real_iff_of_guard`). -/

namespace Sabrina.OWL2.Classification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination.WiderData (decideRealOntology? decideRealOntology_iff)
open Sabrina.OWL2.SROIQD.Termination.ExactQuery (existsWitnessAxiom)

section Agree

open Sabrina.OWL2.SROIQD.Termination (atomsOfDataRange)

theorem realFree_of_atoms : ∀ (d : DataRange),
    (∀ a ∈ atomsOfDataRange d, isRealAtom a = false) → d.realFree = true
  | .datatype t, h => by
    have := h (.datatype t) (by simp [atomsOfDataRange])
    simpa [isRealAtom, DataRange.realFree] using this
  | .restriction t fs, h => by
    have := h (.restriction t fs) (by simp [atomsOfDataRange])
    simpa [isRealAtom, DataRange.realFree] using this
  | .oneOf _, _ => rfl
  | .complement r, h => by
    simp only [DataRange.realFree]
    exact realFree_of_atoms r (fun a ha => h a (by simpa [atomsOfDataRange] using ha))
  | .intersection a b, h | .union a b, h => by
    simp only [DataRange.realFree, Bool.and_eq_true]
    exact ⟨realFree_of_atoms a (fun x hx => h x (by
        simp only [atomsOfDataRange]; exact List.mem_eraseDups.mpr (List.mem_append_left _ hx))),
      realFree_of_atoms b (fun x hx => h x (by
        simp only [atomsOfDataRange]; exact List.mem_eraseDups.mpr (List.mem_append_right _ hx)))⟩

theorem toClassExpr_realFree : ∀ (c : Concept),
    (∀ dp ∈ c.dataPropsOf, dp ≠ topDataProperty) → (∀ d ∈ c.dataRangesOf, d.realFree = true) →
    c.toClassExpr.realFree = true
  | .top, _, _ | .bottom, _, _ => rfl
  | .lit _ b, _, _ | .nom _ b, _, _ | .self _ b, _, _ => by cases b <;> rfl
  | .conj a b, hp, hr | .disj a b, hp, hr => by
    simp only [Concept.dataPropsOf, Concept.dataRangesOf, List.mem_append] at hp hr
    simp only [Concept.toClassExpr, ClassExpr.realFree, Bool.and_eq_true]
    exact ⟨toClassExpr_realFree a (fun x hx => hp x (.inl hx)) (fun x hx => hr x (.inl hx)),
      toClassExpr_realFree b (fun x hx => hp x (.inr hx)) (fun x hx => hr x (.inr hx))⟩
  | .some _ c, hp, hr | .all _ c, hp, hr | .min _ _ c, hp, hr | .max _ _ c, hp, hr => by
    simp only [Concept.dataPropsOf, Concept.dataRangesOf] at hp hr
    simp only [Concept.toClassExpr, ClassExpr.realFree]
    exact toClassExpr_realFree c hp hr
  | .dataSome r d, hp, hr | .dataAll r d, hp, hr | .dataMin _ r d, hp, hr
  | .dataMax _ r d, hp, hr => by
    simp only [Concept.dataPropsOf, Concept.dataRangesOf, List.mem_singleton, forall_eq] at hp hr
    simp [Concept.toClassExpr, ClassExpr.realFree, hp, hr]
  | .dataValue r _ b, hp, _ => by
    simp only [Concept.dataPropsOf, List.mem_singleton, forall_eq] at hp
    cases b <;> simp [Concept.toClassExpr, ClassExpr.realFree, hp]

/-- A normalized problem without `owl:real` atoms and without `owl:topDataProperty` is
    real-free as an ontology, and so is its root. -/
theorem toOntology_realFree {p : Problem}
    (hp : ∀ dp ∈ p.allDataProps, dp ≠ topDataProperty)
    (hr : ∀ a ∈ p.allDataAtoms, isRealAtom a = false) :
    p.toOntology.realFree = true ∧ p.root.toClassExpr.realFree = true := by
  have hrange : ∀ d ∈ p.allDataRanges, d.realFree = true := fun d hd =>
    realFree_of_atoms d (fun a ha => hr a (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨d, hd, ha⟩)))
  have hprop : ∀ dp, dp ∈ (p.allConcepts.flatMap Concept.dataPropsOf) ++
      (p.dataRanges.map Prod.fst) ++ (p.subData.flatMap fun ab => [ab.1, ab.2]) ++
      (p.disjointData.flatMap fun ab => [ab.1, ab.2]) ++ p.funcData ++
      (p.keys.flatMap KeyAxiom.dataProps) ++ (p.dataAssertions.map Prod.fst) ++
      (p.negDataAssertions.map Prod.fst) → dp ≠ topDataProperty :=
    fun dp hd => hp dp (List.mem_eraseDups.mpr hd)
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hprop
  have hcon : ∀ c ∈ p.allConcepts, c.toClassExpr.realFree = true := fun c hc =>
    toClassExpr_realFree c (fun dp hd => hprop dp (.inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨c, hc, hd⟩))))))))
      (fun d hd => hrange d (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)))
  have hmemC : ∀ c, (c = p.root ∨ (∃ q ∈ p.tbox, c = q.sub ∨ c = q.sup) ∨ (∃ k ∈ p.keys, c = k.cls) ∨
      ∃ a ∈ p.classAssertions, c = a.2) → c ∈ p.allConcepts := by
    intro c hc
    simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map]
    rcases hc with h | ⟨q, hq, h | h⟩ | ⟨k, hk, h⟩ | ⟨a, ha, h⟩
    · exact .inl h
    · exact .inr (.inl (.inl ⟨q, hq, by simp [h]⟩))
    · exact .inr (.inl (.inl ⟨q, hq, by simp [h]⟩))
    · exact .inr (.inl (.inr ⟨k, hk, h.symm⟩))
    · exact .inr (.inr ⟨a, ha, h.symm⟩)
  refine ⟨?_, hcon _ (hmemC _ (.inl rfl))⟩
  simp only [Ontology.realFree, Problem.toOntology, List.all_append, List.all_map,
    Bool.and_eq_true, List.all_eq_true, Function.comp_apply]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    ?_⟩, ?_⟩, ?_⟩, ?_⟩
  all_goals intro x hx
  all_goals simp only [Axiom.realFree, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_cons,
    List.all_nil, Bool.and_true, List.all_eq_true]
  all_goals first
    | trivial
    | exact ⟨hcon _ (hmemC _ (.inr (.inl ⟨x, hx, .inl rfl⟩))),
        hcon _ (hmemC _ (.inr (.inl ⟨x, hx, .inr rfl⟩)))⟩
    | exact hprop _ (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, rfl⟩)))))))
    | exact hprop _ (.inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, .inl rfl⟩))))))
    | exact ⟨hprop _ (.inl (.inl (.inl (.inl (.inr ⟨x, hx, .inl rfl⟩))))),
        hprop _ (.inl (.inl (.inl (.inl (.inr ⟨x, hx, .inr rfl⟩)))))⟩
    | exact hprop _ (.inl (.inl (.inl (.inr hx))))
    | exact ⟨hprop _ (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, rfl⟩))))))),
        hrange _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))⟩
    | exact ⟨hcon _ (hmemC _ (.inr (.inr (.inl ⟨x, hx, rfl⟩)))),
        fun dp hdp => hprop dp (.inl (.inl (.inr ⟨x, hx, hdp⟩)))⟩
    | exact hcon _ (hmemC _ (.inr (.inr (.inr ⟨x, hx, rfl⟩))))
    | exact hprop _ (.inl (.inr ⟨x, hx, rfl⟩))
    | exact hprop _ (.inr ⟨x, hx, rfl⟩)

/-- **A problem without `owl:real` atoms or `owl:topDataProperty`** has a model under
    `datatypeMap` exactly when it has one under the official map. -/
theorem sat_real_iff_of_noReal {p : Problem}
    (hp : ∀ dp ∈ p.allDataProps, dp ≠ topDataProperty)
    (hr : ∀ a ∈ p.allDataAtoms, isRealAtom a = false) :
    p.Sat ↔ p.SatWith realDatatypeMap := by
  obtain ⟨ho, hroot⟩ := toOntology_realFree hp hr
  constructor
  · rintro ⟨i, hm, x, hx⟩
    let S := i.toRealSim
    refine ⟨i.toReal, (satisfies_toOntology_iff _ p).mp ((S.satisfies_iff ho).mpr
      ((satisfies_toOntology_iff i p).mpr hm)), S.fo x, ?_⟩
    rw [← toClassExpr_iff] at hx ⊢
    exact (S.classHolds_iff _ hroot x).mpr hx
  · rintro ⟨j, hm, y, hy⟩
    let S := j.ofRealSim
    refine ⟨j.ofReal, (satisfies_toOntology_iff _ p).mp ((S.satisfies_iff ho).mpr
      ((satisfies_toOntology_iff j p).mpr hm)), S.fo y, ?_⟩
    rw [← toClassExpr_iff] at hy ⊢
    exact (S.classHolds_iff _ hroot y).mpr hy

/-- **The guard that lets the tableau answer implies agreement.** When
    `needsExactDataSolverFirst p` is false, `p` has no built-in data property and either no
    `owl:real` atom (`sat_real_iff_of_noReal`) or a wider data encoding (`sat_real_iff_of_isSome`). -/
theorem sat_real_iff_of_guard {p : Problem} (h : needsExactDataSolverFirst p = false) :
    p.Sat ↔ p.SatWith realDatatypeMap := by
  unfold needsExactDataSolverFirst at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
  obtain ⟨htop, hreal⟩ := h
  have htop' : ∀ dp ∈ p.allDataProps, dp ≠ topDataProperty ∧ dp ≠ bottomDataProperty := by
    intro dp hdp
    have := List.any_eq_false.mp htop dp hdp
    simpa [Bool.or_eq_true, beq_iff_eq, not_or] using this
  rcases hreal with hno | hwide
  · exact sat_real_iff_of_noReal (fun dp hdp => (htop' dp hdp).1)
      (fun a ha => by simpa using List.any_eq_false.mp hno a ha)
  · apply SROIQD.Termination.WiderData.sat_real_iff_of_isSome
    rw [SROIQD.Termination.WiderData.encodeWiderData_eq_spec, Option.isSome_map]
    unfold SROIQD.Termination.WiderData.buildWiderEncoding
    simp only [Bool.and_eq_true] at hwide
    have hd : (p.allDataProps.all fun dp => dp != topDataProperty && dp != bottomDataProperty) = true :=
      List.all_eq_true.mpr fun dp hdp => by simp [htop' dp hdp]
    simp [hd, hwide.1, hwide.2]

end Agree

/-- With a wider data encoding, the two maps agree on what the pipeline asks. -/
theorem RealAgree.of_wider {o : Ontology} (h : o.realWider = true) : RealAgree o :=
  ⟨SROIQD.Termination.WiderData.satisfiable_real_iff_wider h,
    SROIQD.Termination.WiderData.entails_subClass_real_iff_wider h,
    SROIQD.Termination.WiderData.entails_classAssertion_real_iff_wider h⟩

/-! ## 1. The tableau branch -/

private theorem evidenceClaim_iff {p : Problem} {ev : SROIQD.Evidence}
    (hc : SROIQD.evidenceClaim p ev) : ev.isModel = true ↔ p.Sat := by
  unfold SROIQD.evidenceClaim at hc
  cases hm : ev.isModel <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hc ⊢
  · exact ⟨fun h => h.elim, fun h => hc h⟩
  · exact ⟨fun _ => hc, fun _ => trivial⟩

theorem tryTableauSatWithLimits_sound {p : Problem} {limits : SROIQD.Limits} {b : Bool}
    (h : tryTableauSatWithLimits p limits = some b) :
    b = true ↔ p.Sat := by
  unfold tryTableauSatWithLimits at h
  split at h
  · split at h
    · rename_i ev hc _
      simp only [Option.some.injEq] at h; subst h
      exact evidenceClaim_iff hc
    · simp at h
  · simp at h

theorem tryTableauSat_sound {p : Problem} {b : Bool} (h : tryTableauSat p = some b) :
    b = true ↔ p.Sat :=
  tryTableauSatWithLimits_sound h

theorem tryTableauSatRounds_sound {p : Problem} {base : SROIQD.Limits} {rounds : List Nat}
    {b : Bool} (h : tryTableauSatRounds p base rounds = some b) :
    b = true ↔ p.Sat := by
  induction rounds with
  | nil => simp [tryTableauSatRounds] at h
  | cons mult rest ih =>
    unfold tryTableauSatRounds at h
    dsimp only at h
    split at h
    · rename_i ev hc _ _
      simp only [Option.some.injEq] at h; subst h
      exact evidenceClaim_iff hc
    · simp at h
    · exact ih h

theorem tryTableauSatDeepening_sound {p : Problem} {b : Bool}
    (h : tryTableauSatDeepening p = some b) : b = true ↔ p.Sat := by
  unfold tryTableauSatDeepening at h
  split at h
  · exact tryTableauSatRounds_sound h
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

theorem tableauDeepeningBranch_sound {o : Ontology} {defs : Normalize.DatatypeDefs} {p : Problem}
    {b : Bool} (hn : Normalize.normalizeWithDefs o = some (defs, p))
    (h : tryTableauSatDeepening p = some b) :
    b = true ↔ Satisfiable datatypeMap o :=
  (tryTableauSatDeepening_sound h).trans
    ((sat_iff_models_of_root_top (Normalize.normalizeWithDefs_root hn)).trans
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
        exact (tableauDeepeningBranch_sound hn hb).trans hx
      · exact decideRealOntology_iff h
    · exact decideRealOntology_iff h

/-! ## 5. Exact on every input -/

/-- The tableau answers satisfiability of a problem under the official map: it runs only when
    `needsExactDataSolverFirst` is false, which gives the agreement (`sat_real_iff_of_guard`). -/
theorem tryTableauSatWithLimits_sound_real {p : Problem} {limits : SROIQD.Limits} {b : Bool}
    (h : tryTableauSatWithLimits p limits = some b) :
    b = true ↔ p.SatWith realDatatypeMap := by
  have hg : needsExactDataSolverFirst p = false := by
    unfold tryTableauSatWithLimits at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact hc.1.1
    · cases h
  exact (tryTableauSatWithLimits_sound h).trans (sat_real_iff_of_guard hg)

theorem tryTableauSat_sound_real {p : Problem} {b : Bool} (h : tryTableauSat p = some b) :
    b = true ↔ p.SatWith realDatatypeMap :=
  tryTableauSatWithLimits_sound_real h

theorem tableauBranchWithLimits_sound_real {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} {limits : SROIQD.Limits} {b : Bool}
    (hn : Normalize.normalizeWithDefs o = some (defs, p))
    (h : tryTableauSatWithLimits p limits = some b) :
    b = true ↔ Satisfiable realDatatypeMap o :=
  (tryTableauSatWithLimits_sound_real h).trans
    ((SROIQD.Termination.WiderData.satisfiable_real_iff_satWith p
        (Normalize.normalizeWithDefs_root hn)).symm.trans
      (Normalize.normalizeWithDefs_sat_iff_with (dm := realDatatypeMap) (fun _ ht => ht)
        SROIQD.Termination.WiderData.lowerSmallRanges_real_iff hn).symm)

theorem tryTableauSatDeepening_sound_real {p : Problem} {b : Bool}
    (h : tryTableauSatDeepening p = some b) :
    b = true ↔ p.SatWith realDatatypeMap := by
  have hg : needsExactDataSolverFirst p = false := by
    unfold tryTableauSatDeepening at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact hc.1.1
    · cases h
  exact (tryTableauSatDeepening_sound h).trans (sat_real_iff_of_guard hg)

theorem tableauBranch_sound_real {o : Ontology} {defs : Normalize.DatatypeDefs} {p : Problem}
    {b : Bool} (hn : Normalize.normalizeWithDefs o = some (defs, p)) (h : tryTableauSat p = some b) :
    b = true ↔ Satisfiable realDatatypeMap o :=
  (tryTableauSat_sound_real h).trans
    ((SROIQD.Termination.WiderData.satisfiable_real_iff_satWith p
        (Normalize.normalizeWithDefs_root hn)).symm.trans
      (Normalize.normalizeWithDefs_sat_iff_with (dm := realDatatypeMap) (fun _ ht => ht)
        SROIQD.Termination.WiderData.lowerSmallRanges_real_iff hn).symm)

theorem tableauDeepeningBranch_sound_real {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} {b : Bool} (hn : Normalize.normalizeWithDefs o = some (defs, p))
    (h : tryTableauSatDeepening p = some b) :
    b = true ↔ Satisfiable realDatatypeMap o :=
  (tryTableauSatDeepening_sound_real h).trans
    ((SROIQD.Termination.WiderData.satisfiable_real_iff_satWith p
        (Normalize.normalizeWithDefs_root hn)).symm.trans
      (Normalize.normalizeWithDefs_sat_iff_with (dm := realDatatypeMap) (fun _ ht => ht)
        SROIQD.Termination.WiderData.lowerSmallRanges_real_iff hn).symm)

theorem counterProblem_satWith_iff {dm : DatatypeMap} (p : Problem) (q : Inclusion) :
    (counterProblem p q).SatWith dm ↔
      ∃ i : Interpretation dm, p.Models i ∧ ∃ x, holds i x q.sub ∧ ¬ holds i x q.sup := by
  unfold Problem.SatWith counterProblem
  simp only [holds, holds_dual, models_withRoot]

theorem counterBranch_sound_real {base : Ontology} {defs : Normalize.DatatypeDefs} {p : Problem}
    {e : ClassExpr} {q : Inclusion} {b : Bool}
    (hn : Normalize.normalizeWithDefs base = some (defs, p))
    (hq : Normalize.queryToInclusions defs (.subClassOf e (.named nothing)) = some [q])
    (h : tryTableauSat (counterProblem p q) = some b) :
    b = true ↔ Satisfiable realDatatypeMap
      (.subClassOf (.named thing) (.objectSome (.named topObjectProperty) e) :: base) := by
  rw [tryTableauSat_sound_real h, counterProblem_satWith_iff (dm := realDatatypeMap),
    Normalize.normalizeWithDefs_witness_sat_iff_with (dm := realDatatypeMap) (fun _ ht => ht)
      SROIQD.Termination.WiderData.lowerSmallRanges_real_iff hn hq]
  simp only [List.mem_singleton, exists_eq_left]

theorem fastConsistencyCheckPlain_exact {o : Ontology} {b : Bool}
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
        exact tableauDeepeningBranch_sound_real hn hb
      · exact decideRealOntology_iff h
    · exact decideRealOntology_iff h

/-- **`fastConsistencyCheck` is exact under the official semantics on every input.** No
    real-free or encoding condition: the tableau answers only where its own guard gives the
    agreement of `datatypeMap` and `realDatatypeMap`, and the other branches are exact under
    `realDatatypeMap` already. -/
theorem fastConsistencyCheck_exact {o : Ontology} {b : Bool}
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
            exact counterBranch_sound_real hn hq hfast
          · cases hfast
        · cases hfast
      · exact decideRealOntology_iff h
    · exact fastConsistencyCheckPlain_exact h
  · exact fastConsistencyCheckPlain_exact h

/-- `fastConsistencyCheck` is exact on every ontology, so on every query of the classifier and
    the realizer. -/
theorem fastConsistencyCheck_solves (o : Ontology) :
    SolvesQueriesOf realDatatypeMap fastConsistencyCheck o :=
  SolvesQueriesOf.of_all fastConsistencyCheck_exact o

/-- **Extended queries through `fastConsistencyCheck` are exact under the official semantics**
    on every input: each verdict states what holds under `realDatatypeMap`. -/
theorem classifyExtendedQuery_fast_exact {o : Ontology} {qAx : Axiom} {v : ALC.InclusionVerdict}
    (h : SROIQD.Termination.ExtendedQuery.classifyExtendedQueryWith fastConsistencyCheck o qAx = some v) :
    SROIQD.Termination.ExactQuery.queryVerdictClaimWith realDatatypeMap o qAx v :=
  SROIQD.Termination.ExtendedQuery.classifyExtendedQueryWith_sound fastConsistencyCheck_exact h

/-- `fastConsistencyCheck_exact` with an agreement hypothesis, which it no longer needs. -/
theorem fastConsistencyCheck_sound_of {o : Ontology}
    (_hx : Satisfiable datatypeMap o ↔ Satisfiable realDatatypeMap o) {b : Bool}
    (h : fastConsistencyCheck o = some b) : b = true ↔ Satisfiable realDatatypeMap o :=
  fastConsistencyCheck_exact h

theorem fastConsistencyCheckPlain_sound {o : Ontology} (_ho : o.realFreeUnfolded = true) {b : Bool}
    (h : fastConsistencyCheck.fastConsistencyCheckPlain o = some b) :
    b = true ↔ Satisfiable realDatatypeMap o :=
  fastConsistencyCheckPlain_exact h

/-- **`fastConsistencyCheck` is sound and complete for the OWL 2 semantics** on inputs that are
    real-free after unfolding their datatype definitions. -/
theorem fastConsistencyCheck_sound {o : Ontology} (_ho : o.realFreeUnfolded = true) {b : Bool}
    (h : fastConsistencyCheck o = some b) : b = true ↔ Satisfiable realDatatypeMap o :=
  fastConsistencyCheck_exact h

/-- The same on inputs with `owl:real` atoms whose normalized problem has a wider data encoding
    (`Ontology.realWider`). -/
theorem fastConsistencyCheck_sound_wider {o : Ontology} (_ho : o.realWider = true) {b : Bool}
    (h : fastConsistencyCheck o = some b) : b = true ↔ Satisfiable realDatatypeMap o :=
  fastConsistencyCheck_exact h

/-- The same answers decide satisfiability under `datatypeMap`. -/
theorem fastConsistencyCheck_sound_datatypeMap {o : Ontology} (ho : o.realFreeUnfolded = true) {b : Bool}
    (h : fastConsistencyCheck o = some b) : b = true ↔ Satisfiable datatypeMap o :=
  (fastConsistencyCheck_sound ho h).trans (satisfiable_real_iff' ho).symm

/-- On such an ontology, `fastConsistencyCheck` is exact on every ontology the classifier and
    the realizer query: the added witness and counter-assertion axioms are data-free. -/
theorem fastConsistencyCheck_solvesQueriesOf {o : Ontology} (_ho : o.realFreeUnfolded = true) :
    SolvesQueriesOf realDatatypeMap fastConsistencyCheck o :=
  fastConsistencyCheck_solves o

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
