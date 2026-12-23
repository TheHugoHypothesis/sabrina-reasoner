import Sabrina.Calculi.Saturation.EL
import Proofs.Semantics.OWL2.DirectSemantics
import Proofs.Semantics.OWL2.Profile
import Proofs.Semantics.Data.Datatypes

/-! Proofs about `Sabrina.Calculi.Saturation.EL`. -/

namespace Sabrina.OWL2.EL

open Sabrina.OWL2 Sabrina.OWL2.Profile

theorem checkELProof_sound {d : DatatypeMap} {axs : List ELAxiom} {pf : ELProof} {g : ELGoal}
    (hcheck : checkELProof axs pf g = true) {i : Interpretation d}
    (hsat : satisfies i (elOntology axs)) :
    elGoalHolds i g := by
  induction pf generalizing g with
  | refl x =>
    simp only [checkELProof, decide_eq_true_eq] at hcheck; subst hcheck
    exact fun _ h => h
  | top x =>
    simp only [checkELProof, decide_eq_true_eq] at hcheck; subst hcheck
    exact fun u _ => i.thingExt u
  | bot x b pBot ih =>
    simp only [checkELProof, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨rfl, h1⟩ := hcheck
    intro u hu
    exact absurd (ih h1 u hu) (i.nothingExt u)
  | cr1 x a b pA ih =>
    simp only [checkELProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcheck
    obtain ⟨⟨rfl, hmem⟩, h1⟩ := hcheck
    have hax := hsat (ELAxiom.sub1 a b).toAxiom (List.mem_map_of_mem hmem)
    exact fun u hu => hax u (ih h1 u hu)
  | cr2 x a1 a2 b p1 p2 ih1 ih2 =>
    simp only [checkELProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcheck
    obtain ⟨⟨⟨rfl, hmem⟩, h1⟩, h2⟩ := hcheck
    have hax := hsat (ELAxiom.sub2 a1 a2 b).toAxiom (List.mem_map_of_mem hmem)
    exact fun u hu => hax u ⟨ih1 h1 u hu, ih2 h2 u hu⟩
  | cr3 x a r b pA ih =>
    simp only [checkELProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcheck
    obtain ⟨⟨rfl, hmem⟩, h1⟩ := hcheck
    have hax := hsat (ELAxiom.existR a r b).toAxiom (List.mem_map_of_mem hmem)
    exact fun u hu => hax u (ih h1 u hu)
  | cr4 x r y a b pRel pA ihRel ihA =>
    simp only [checkELProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcheck
    obtain ⟨⟨⟨rfl, hmem⟩, h1⟩, h2⟩ := hcheck
    have hax := hsat (ELAxiom.existL r a b).toAxiom (List.mem_map_of_mem hmem)
    intro u hu
    obtain ⟨v, hruv, hyv⟩ := ihRel h1 u hu
    exact hax u ⟨v, hruv, ihA h2 v hyv⟩
  | cr5 x r y pRel pBot ihRel ihBot =>
    simp only [checkELProof, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨rfl, h1⟩, h2⟩ := hcheck
    intro u hu
    obtain ⟨v, _, hyv⟩ := ihRel h1 u hu
    exact absurd (ihBot h2 v hyv) (i.nothingExt v)
  | cr10 r s x y pRel ih =>
    simp only [checkELProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcheck
    obtain ⟨⟨rfl, hmem⟩, h1⟩ := hcheck
    have hax := hsat (ELAxiom.roleSub r s).toAxiom (List.mem_map_of_mem hmem)
    intro u hu
    obtain ⟨v, hruv, hyv⟩ := ih h1 u hu
    exact ⟨v, hax u v hruv, hyv⟩
  | cr11 r1 r2 s x y z p1 p2 ih1 ih2 =>
    simp only [checkELProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcheck
    obtain ⟨⟨⟨rfl, hmem⟩, h1⟩, h2⟩ := hcheck
    have hax := hsat (ELAxiom.roleChain r1 r2 s).toAxiom (List.mem_map_of_mem hmem)
    intro u hu
    obtain ⟨v, hr1, hyv⟩ := ih1 h1 u hu
    obtain ⟨w, hr2, hzw⟩ := ih2 h2 v hyv
    exact ⟨w, hax u w ⟨v, hr1, w, hr2, rfl⟩, hzw⟩
  | crRefl r x =>
    simp only [checkELProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcheck
    obtain ⟨rfl, hmem⟩ := hcheck
    have hax := hsat (ELAxiom.roleRefl r).toAxiom (List.mem_map_of_mem hmem)
    exact fun u hu => ⟨u, hax u, hu⟩

theorem checkELProof_entails_sub {d : DatatypeMap} {axs : List ELAxiom} {pf : ELProof} {a b : IRI}
    (hcheck : checkELProof axs pf (.sub a b) = true) :
    Entails d (elOntology axs) [.subClassOf (.named a) (.named b)] := by
  intro i ⟨assign, hsat⟩
  refine ⟨assign, fun q hq => ?_⟩
  rcases List.mem_singleton.mp hq with rfl
  exact checkELProof_sound hcheck hsat

theorem checkELProof_inconsistent {d : DatatypeMap} {axs : List ELAxiom} {pf : ELProof}
    (hcheck : checkELProof axs pf (.sub thing nothing) = true) :
    ¬ Satisfiable d (elOntology axs) := by
  rintro ⟨i, assign, hsat⟩
  have h := checkELProof_sound hcheck hsat
  obtain ⟨u⟩ := (i.withAnonymous assign).objectNonempty
  exact (i.withAnonymous assign).nothingExt u (h u ((i.withAnonymous assign).thingExt u))

theorem checkELModel_sound {axs : List ELAxiom} {m : ELModel}
    (hcheck : checkELModel axs m = true) :
    ∃ hne : m.nodes ≠ [], satisfies (m.toInterpretation hne) (elOntology axs) := by
  simp only [checkELModel, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at hcheck
  obtain ⟨hne, hall⟩ := hcheck
  refine ⟨hne, fun ax hax => ?_⟩
  obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp hax
  have hchk := hall ea hea
  cases ea with
  | sub1 a b =>
    simp only [ELModel.checkAxiom, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
    intro x hx
    exact (hchk x.val x.property).elim (fun h => absurd hx (by simp [ELModel.toInterpretation, classHolds, h])) id
  | sub2 a1 a2 b =>
    simp only [ELModel.checkAxiom, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff] at hchk
    intro x ⟨h1, h2⟩
    rcases hchk x.val x.property with (h | h) | h
    · exact absurd h1 (by simp [ELModel.toInterpretation, classHolds, h])
    · exact absurd h2 (by simp [ELModel.toInterpretation, classHolds, h])
    · exact h
  | existR a r b =>
    simp only [ELModel.checkAxiom, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true, Bool.and_eq_true] at hchk
    intro x hx
    rcases hchk x.val x.property with h | ⟨v, hv, hrv, hbv⟩
    · exact absurd hx (by simp [ELModel.toInterpretation, classHolds, h])
    · exact ⟨⟨v, hv⟩, hrv, hbv⟩
  | existL r a b =>
    intro x ⟨y, hxy, hay⟩
    simp only [ELModel.checkAxiom] at hchk
    by_cases ht : r = topObjectProperty
    · subst ht
      simp only [beq_self_eq_true, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
      exact (hchk x.val x.property y.val y.property).elim
        (fun h => absurd hay (by simp [ELModel.toInterpretation, classHolds, h])) id
    · by_cases hb : r = bottomObjectProperty
      · subst hb; simp [ELModel.toInterpretation, objectHolds, ELModel.hasEdge, topObjectProperty, bottomObjectProperty] at hxy
      · have hcond1 : (r == topObjectProperty) = false := beq_false_of_ne ht
        have hcond2 : (r == bottomObjectProperty) = false := beq_false_of_ne hb
        simp only [hcond1, hcond2, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', Bool.eq_false_iff] at hchk
        have hmem : (r, x.val, y.val) ∈ m.edges := by
          simp only [ELModel.toInterpretation, objectHolds, ELModel.hasEdge, hcond1, hcond2,
            Bool.false_eq_true, ↓reduceIte, List.contains_iff_mem] at hxy
          exact hxy
        have hay' : m.hasCls a y.val = true := hay
        exact (hchk (r, x.val, y.val) hmem).elim
          (fun hnot => absurd (by simp [x.property, y.property, hay']) hnot) id
  | roleSub r s =>
    intro x y hxy
    simp only [ELModel.checkAxiom] at hchk
    by_cases ht : r = topObjectProperty
    · subst ht
      simp only [beq_self_eq_true, ↓reduceIte, List.all_eq_true] at hchk
      exact hchk x.val x.property y.val y.property
    · by_cases hb : r = bottomObjectProperty
      · subst hb; simp [ELModel.toInterpretation, objectHolds, ELModel.hasEdge, topObjectProperty, bottomObjectProperty] at hxy
      · have hcond1 : (r == topObjectProperty) = false := beq_false_of_ne ht
        have hcond2 : (r == bottomObjectProperty) = false := beq_false_of_ne hb
        simp only [hcond1, hcond2, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', Bool.eq_false_iff] at hchk
        have hmem : (r, x.val, y.val) ∈ m.edges := by
          simp only [ELModel.toInterpretation, objectHolds, ELModel.hasEdge, hcond1, hcond2,
            Bool.false_eq_true, ↓reduceIte, List.contains_iff_mem] at hxy
          exact hxy
        exact (hchk (r, x.val, y.val) hmem).elim
          (fun hnot => absurd (by simp [x.property, y.property]) hnot) id
  | roleChain r1 r2 s =>
    intro x z ⟨y, hxy, w, hyw, hzw⟩
    subst hzw
    simp only [ELModel.checkAxiom] at hchk
    by_cases ht : r1 = topObjectProperty ∨ r2 = topObjectProperty
    · have hcond : (r1 == topObjectProperty || r2 == topObjectProperty) = true := by
        rcases ht with rfl | rfl <;> simp
      simp only [hcond, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk x.val x.property y.val y.property with h | hall2
      · exact absurd hxy (by simp [ELModel.toInterpretation, objectHolds, h])
      · exact (hall2 w.val w.property).elim (fun h => absurd hyw (by simp [ELModel.toInterpretation, objectHolds, h])) id
    · have hnt1 : r1 ≠ topObjectProperty := fun h => ht (Or.inl h)
      have hnt2 : r2 ≠ topObjectProperty := fun h => ht (Or.inr h)
      by_cases hb : r1 = bottomObjectProperty ∨ r2 = bottomObjectProperty
      · rcases hb with rfl | rfl
        · simp [ELModel.toInterpretation, objectHolds, ELModel.hasEdge, topObjectProperty, bottomObjectProperty] at hxy
        · simp [ELModel.toInterpretation, objectHolds, ELModel.hasEdge, topObjectProperty, bottomObjectProperty] at hyw
      · have hnb1 : r1 ≠ bottomObjectProperty := fun h => hb (Or.inl h)
        have hnb2 : r2 ≠ bottomObjectProperty := fun h => hb (Or.inr h)
        have hc1 : (r1 == topObjectProperty || r2 == topObjectProperty) = false := by
          simp [beq_false_of_ne hnt1, beq_false_of_ne hnt2]
        have hc2 : (r1 == bottomObjectProperty || r2 == bottomObjectProperty) = false := by
          simp [beq_false_of_ne hnb1, beq_false_of_ne hnb2]
        simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', Bool.eq_false_iff] at hchk
        have hmem1 : (r1, x.val, y.val) ∈ m.edges := by
          simp only [ELModel.toInterpretation, objectHolds, ELModel.hasEdge, beq_false_of_ne hnt1,
            beq_false_of_ne hnb1, Bool.false_eq_true, ↓reduceIte, List.contains_iff_mem] at hxy
          exact hxy
        have hmem2 : (r2, y.val, w.val) ∈ m.edges := by
          simp only [ELModel.toInterpretation, objectHolds, ELModel.hasEdge, beq_false_of_ne hnt2,
            beq_false_of_ne hnb2, Bool.false_eq_true, ↓reduceIte, List.contains_iff_mem] at hyw
          exact hyw
        rcases hchk (r1, x.val, y.val) hmem1 with hnot1 | hall2
        · exact absurd (by simp [x.property, y.property]) hnot1
        · exact (hall2 (r2, y.val, w.val) hmem2).elim
            (fun hnot2 => absurd (by simp [w.property]) hnot2) id
  | roleRefl r =>
    simp only [ELModel.checkAxiom, List.all_eq_true] at hchk
    intro x; exact hchk x.val x.property

theorem ELModel.toInterpretationWith_axiomHolds (d : DatatypeMap) (m : ELModel) (hne : m.nodes ≠ [])
    (ea : ELAxiom) :
    axiomHolds (m.toInterpretationWith d hne) ea.toAxiom = axiomHolds (m.toInterpretation hne) ea.toAxiom := by
  cases ea <;> rfl

theorem checkELModel_sound_with (d : DatatypeMap) {axs : List ELAxiom} {m : ELModel}
    (hcheck : checkELModel axs m = true) :
    ∃ hne : m.nodes ≠ [], satisfies (m.toInterpretationWith d hne) (elOntology axs) := by
  obtain ⟨hne, hsat⟩ := checkELModel_sound hcheck
  refine ⟨hne, fun ax hax => ?_⟩
  obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp hax
  rw [ELModel.toInterpretationWith_axiomHolds]
  exact hsat _ (List.mem_map_of_mem hea)

theorem checkELModel_counter_sub {axs : List ELAxiom} {m : ELModel} {a b u : IRI}
    (hcheck : checkELModel axs m = true)
    (hu : u ∈ m.nodes) (ha : m.hasCls a u = true) (hb : m.hasCls b u = false) :
    ¬ Entails Datatypes.datatypeMap (elOntology axs) [.subClassOf (.named a) (.named b)] := by
  obtain ⟨hne, hsat⟩ := checkELModel_sound hcheck
  intro hent
  obtain ⟨assign, hq⟩ := hent (m.toInterpretation hne) (satisfies_models hsat)
  have hsub := hq (.subClassOf (.named a) (.named b)) (List.mem_singleton_self _)
  have hb' : m.hasCls b u = true := hsub ⟨u, hu⟩ ha
  rw [hb] at hb'; exact Bool.false_ne_true hb'

theorem decideELConsistency_sound {axs : List ELAxiom} :
    (∀ m, decideELConsistency axs = some (.inl m) → Satisfiable Datatypes.datatypeMap (elOntology axs)) ∧
    (∀ pf, decideELConsistency axs = some (.inr pf) → ¬ Satisfiable Datatypes.datatypeMap (elOntology axs)) := by
  constructor
  · intro m hm
    unfold decideELConsistency at hm; dsimp only at hm
    split at hm
    · split at hm <;> simp at hm
    · split at hm
      · rename_i hchk
        simp only [Option.some.injEq, Sum.inl.injEq] at hm; subst hm
        obtain ⟨hne, hsat⟩ := checkELModel_sound hchk
        exact ⟨ELModel.toInterpretation _ hne, satisfies_models hsat⟩
      · simp at hm
  · intro pf hpf
    unfold decideELConsistency at hpf; dsimp only at hpf
    split at hpf
    · split at hpf
      · rename_i hchk
        simp only [Option.some.injEq, Sum.inr.injEq] at hpf; subst hpf
        exact checkELProof_inconsistent hchk
      · simp at hpf
    · split at hpf <;> simp at hpf

/-- `decideELConsistency` under any datatype map: EL axioms carry no data. -/
theorem decideELConsistency_sound_with (d : DatatypeMap) {axs : List ELAxiom} :
    (∀ m, decideELConsistency axs = some (.inl m) → Satisfiable d (elOntology axs)) ∧
    (∀ pf, decideELConsistency axs = some (.inr pf) → ¬ Satisfiable d (elOntology axs)) := by
  constructor
  · intro m hm
    unfold decideELConsistency at hm; dsimp only at hm
    split at hm
    · split at hm <;> simp at hm
    · split at hm
      · rename_i hchk
        simp only [Option.some.injEq, Sum.inl.injEq] at hm; subst hm
        obtain ⟨hne, hsat⟩ := checkELModel_sound_with d hchk
        exact ⟨_, satisfies_models hsat⟩
      · simp at hm
  · intro pf hpf
    unfold decideELConsistency at hpf; dsimp only at hpf
    split at hpf
    · split at hpf
      · rename_i hchk
        simp only [Option.some.injEq, Sum.inr.injEq] at hpf; subst hpf
        exact checkELProof_inconsistent hchk
      · simp at hpf
    · split at hpf <;> simp at hpf

theorem decideELSub_sound {axs : List ELAxiom} {a b : IRI} :
    (∀ pf, decideELSub axs a b = some (.inconsistent pf) →
      ¬ Satisfiable Datatypes.datatypeMap (elOntology axs)) ∧
    (∀ pf, decideELSub axs a b = some (.entailed pf) →
      Entails Datatypes.datatypeMap (elOntology axs) [.subClassOf (.named a) (.named b)]) ∧
    (∀ m pf, decideELSub axs a b = some (.refuted m pf) →
      ¬ Entails Datatypes.datatypeMap (elOntology axs) [.subClassOf (.named a) (.named b)] ∧
      ¬ Satisfiable Datatypes.datatypeMap (.subClassOf (.named a) (.named b) :: elOntology axs)) ∧
    (∀ m1 m2, decideELSub axs a b = some (.independent m1 m2) →
      ¬ Entails Datatypes.datatypeMap (elOntology axs) [.subClassOf (.named a) (.named b)] ∧
      Satisfiable Datatypes.datatypeMap (.subClassOf (.named a) (.named b) :: elOntology axs)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pf h
    unfold decideELSub at h; dsimp only at h
    split at h
    · split at h
      · rename_i hchk; simp at h; subst h; exact checkELProof_inconsistent hchk
      · simp at h
    · split at h
      · split at h <;> simp at h
      · split at h
        · split at h <;> simp at h
        · split at h
          · split at h
            · split at h <;> simp at h
            · split at h <;> simp at h
          · simp at h
  · intro pf h
    unfold decideELSub at h; dsimp only at h
    split at h
    · split at h <;> simp at h
    · split at h
      · split at h
        · rename_i hchk; simp at h; subst h; exact checkELProof_entails_sub hchk
        · simp at h
      · split at h
        · split at h
          · rename_i hchk; simp at h; subst h; exact checkELProof_entails_sub hchk
          · simp at h
        · split at h
          · split at h
            · split at h <;> simp at h
            · split at h <;> simp at h
          · simp at h
  · intro m pf h
    unfold decideELSub at h; dsimp only at h
    split at h
    · split at h <;> simp at h
    · split at h
      · split at h <;> simp at h
      · split at h
        · split at h <;> simp at h
        · split at h
          · rename_i hcm
            simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hcm
            split at h
            · split at h
              · rename_i hpf
                simp only [Option.some.injEq, ELVerdict.refuted.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨checkELModel_counter_sub hcm.1.1.1 hcm.1.1.2 hcm.1.2 hcm.2,
                       checkELProof_inconsistent hpf⟩
              · simp at h
            · split at h <;> simp at h
          · simp at h
  · intro m1 m2 h
    unfold decideELSub at h; dsimp only at h
    split at h
    · split at h <;> simp at h
    · split at h
      · split at h <;> simp at h
      · split at h
        · split at h <;> simp at h
        · split at h
          · rename_i hcm
            simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hcm
            split at h
            · split at h <;> simp at h
            · split at h
              · rename_i hinc
                simp only [Option.some.injEq, ELVerdict.independent.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨hne, hsat⟩ := checkELModel_sound hinc
                exact ⟨checkELModel_counter_sub hcm.1.1.1 hcm.1.1.2 hcm.1.2 hcm.2,
                       ⟨ELModel.toInterpretation _ hne, satisfies_models hsat⟩⟩
              · simp at h
          · simp at h

end Sabrina.OWL2.EL
