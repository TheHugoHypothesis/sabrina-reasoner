import Sabrina.Services.ABox.IncrementalABox
import Proofs.Semantics.OWL2.DirectSemantics
import Proofs.Calculi.Saturation.EL
import Proofs.Semantics.Data.Datatypes

/-! Proofs about `Sabrina.Services.ABox.IncrementalABox`. -/

namespace Sabrina.OWL2.IncrementalABox

open Sabrina.OWL2 Sabrina.OWL2.EL

/-! ### Kernel Soundness & Incremental Monotonicity / Retraction Theorems -/

theorem checkABoxProof_sound {d : DatatypeMap} {tbox : List ELAxiom} {abox : List TaggedFact}
    {pf : ABoxProof} {g : ABoxGoal}
    (hchk : checkABoxProof tbox abox pf g = true)
    {i : Interpretation d}
    (htbox : satisfies i (elOntology tbox))
    (habox : satisfies i (aboxOntology abox)) :
    aboxGoalHolds i g := by
  induction pf generalizing g with
  | givenCls id c a =>
    simp only [checkABoxProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hchk
    obtain ⟨rfl, hmem⟩ := hchk
    exact habox (ABoxFact.cls c a).toAxiom (List.mem_map_of_mem (f := fun tf : TaggedFact => tf.2.toAxiom) hmem)
  | givenObj id r a b =>
    simp only [checkABoxProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hchk
    obtain ⟨rfl, hmem⟩ := hchk
    exact habox (ABoxFact.obj r a b).toAxiom (List.mem_map_of_mem (f := fun tf : TaggedFact => tf.2.toAxiom) hmem)
  | topInst a =>
    simp only [checkABoxProof, decide_eq_true_eq] at hchk; subst hchk
    exact i.thingExt _
  | botClash a pBot ih =>
    simp only [checkABoxProof, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨rfl, h1⟩ := hchk
    exact i.nothingExt _ (ih h1)
  | negObjClash id r a b pEdge ih =>
    simp only [checkABoxProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hchk
    obtain ⟨⟨rfl, hmem⟩, h1⟩ := hchk
    have hneg := habox (ABoxFact.negObj r a b).toAxiom (List.mem_map_of_mem (f := fun tf : TaggedFact => tf.2.toAxiom) hmem)
    exact hneg (ih h1)
  | tboxSub c1 c2 a pTBox pInst ih =>
    simp only [checkABoxProof, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨rfl, htb⟩, h1⟩ := hchk
    exact checkELProof_sound htb htbox _ (ih h1)
  | sub1Step c1 c2 a p ih =>
    simp only [checkABoxProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hchk
    obtain ⟨⟨rfl, hmem⟩, h1⟩ := hchk
    exact htbox (ELAxiom.sub1 c1 c2).toAxiom (List.mem_map_of_mem hmem) _ (ih h1)
  | sub2Step c1 c2 c3 a p1 p2 ih1 ih2 =>
    simp only [checkABoxProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hchk
    obtain ⟨⟨⟨rfl, hmem⟩, h1⟩, h2⟩ := hchk
    exact htbox (ELAxiom.sub2 c1 c2 c3).toAxiom (List.mem_map_of_mem hmem) _ ⟨ih1 h1, ih2 h2⟩
  | existLStep r c1 c2 a b pEdge pCls ih1 ih2 =>
    simp only [checkABoxProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hchk
    obtain ⟨⟨⟨rfl, hmem⟩, h1⟩, h2⟩ := hchk
    exact htbox (ELAxiom.existL r c1 c2).toAxiom (List.mem_map_of_mem hmem) _ ⟨_, ih1 h1, ih2 h2⟩
  | roleSubStep r s a b p ih =>
    simp only [checkABoxProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hchk
    obtain ⟨⟨rfl, hmem⟩, h1⟩ := hchk
    exact htbox (ELAxiom.roleSub r s).toAxiom (List.mem_map_of_mem hmem) _ _ (ih h1)
  | roleChainStep r1 r2 s a b c p1 p2 ih1 ih2 =>
    simp only [checkABoxProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hchk
    obtain ⟨⟨⟨rfl, hmem⟩, h1⟩, h2⟩ := hchk
    exact htbox (ELAxiom.roleChain r1 r2 s).toAxiom (List.mem_map_of_mem hmem) _ _ ⟨_, ih1 h1, _, ih2 h2, rfl⟩
  | roleReflStep r a =>
    simp only [checkABoxProof, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hchk
    obtain ⟨rfl, hmem⟩ := hchk
    exact htbox (ELAxiom.roleRefl r).toAxiom (List.mem_map_of_mem hmem) _

theorem checkABoxProof_entails_cls {d : DatatypeMap} {tbox : List ELAxiom} {abox : List TaggedFact}
    {pf : ABoxProof} {c a : IRI}
    (hchk : checkABoxProof tbox abox pf (.inst c a) = true) :
    Entails d (elOntology tbox ++ aboxOntology abox) [.classAssertion (.named c) (.named a)] := by
  intro i ⟨assign, hsat⟩
  refine ⟨assign, fun q hq => ?_⟩
  rcases List.mem_singleton.mp hq with rfl
  exact checkABoxProof_sound hchk
    (fun ax hax => hsat ax (List.mem_append_left _ hax))
    (fun ax hax => hsat ax (List.mem_append_right _ hax))

theorem checkABoxProof_entails_obj {d : DatatypeMap} {tbox : List ELAxiom} {abox : List TaggedFact}
    {pf : ABoxProof} {r a b : IRI}
    (hchk : checkABoxProof tbox abox pf (.edge r a b) = true) :
    Entails d (elOntology tbox ++ aboxOntology abox) [.objectAssertion (.named r) (.named a) (.named b)] := by
  intro i ⟨assign, hsat⟩
  refine ⟨assign, fun q hq => ?_⟩
  rcases List.mem_singleton.mp hq with rfl
  exact checkABoxProof_sound hchk
    (fun ax hax => hsat ax (List.mem_append_left _ hax))
    (fun ax hax => hsat ax (List.mem_append_right _ hax))

theorem checkABoxProof_inconsistent {d : DatatypeMap} {tbox : List ELAxiom} {abox : List TaggedFact}
    {pf : ABoxProof}
    (hchk : checkABoxProof tbox abox pf .clash = true) :
    ¬ Satisfiable d (elOntology tbox ++ aboxOntology abox) := by
  rintro ⟨i, assign, hsat⟩
  exact checkABoxProof_sound hchk
    (fun ax hax => hsat ax (List.mem_append_left _ hax))
    (fun ax hax => hsat ax (List.mem_append_right _ hax))

/-- **Incremental Addition Monotonicity**: adding a new ABox assertion never
    invalidates any previously checked `ABoxProof`. -/
theorem checkABoxProof_mono_add {tbox : List ELAxiom} {abox : List TaggedFact}
    {tf : TaggedFact} {pf : ABoxProof} {g : ABoxGoal}
    (hchk : checkABoxProof tbox abox pf g = true) :
    checkABoxProof tbox (tf :: abox) pf g = true := by
  induction pf generalizing g with
  | givenCls id c a =>
    simp only [checkABoxProof, Bool.and_eq_true, List.contains_iff_mem] at hchk ⊢
    exact ⟨hchk.1, List.mem_cons_of_mem _ hchk.2⟩
  | givenObj id r a b =>
    simp only [checkABoxProof, Bool.and_eq_true, List.contains_iff_mem] at hchk ⊢
    exact ⟨hchk.1, List.mem_cons_of_mem _ hchk.2⟩
  | topInst a | roleReflStep r a => exact hchk
  | botClash a p ih =>
    simp only [checkABoxProof, Bool.and_eq_true] at hchk ⊢
    exact ⟨hchk.1, ih hchk.2⟩
  | negObjClash id r a b p ih =>
    simp only [checkABoxProof, Bool.and_eq_true, List.contains_iff_mem] at hchk ⊢
    exact ⟨⟨hchk.1.1, List.mem_cons_of_mem _ hchk.1.2⟩, ih hchk.2⟩
  | tboxSub c1 c2 a pT pI ih | sub1Step c1 c2 a pI ih | roleSubStep r s a b pI ih =>
    simp only [checkABoxProof, Bool.and_eq_true] at hchk ⊢
    exact ⟨hchk.1, ih hchk.2⟩
  | sub2Step _ _ _ _ p1 p2 ih1 ih2 | existLStep _ _ _ _ _ p1 p2 ih1 ih2
  | roleChainStep _ _ _ _ _ _ p1 p2 ih1 ih2 =>
    simp only [checkABoxProof, Bool.and_eq_true] at hchk ⊢
    exact ⟨⟨hchk.1.1, ih1 hchk.1.2⟩, ih2 hchk.2⟩

/-- **Incremental DRed Retraction Preservation**: retracting assertion `targetId`
    from `abox` preserves EVERY previously checked `ABoxProof` that does not
    depend on `targetId` (`pf.usesId targetId = false`). -/
theorem checkABoxProof_retract_preserve {tbox : List ELAxiom} {abox : List TaggedFact}
    {targetId : Nat} {pf : ABoxProof} {g : ABoxGoal}
    (hchk : checkABoxProof tbox abox pf g = true)
    (hunused : pf.usesId targetId = false) :
    checkABoxProof tbox (abox.filter fun tf => tf.1 != targetId) pf g = true := by
  induction pf generalizing g with
  | givenCls id c a =>
    simp only [ABoxProof.usesId, beq_eq_false_iff_ne] at hunused
    simp only [checkABoxProof, Bool.and_eq_true, List.contains_iff_mem, List.mem_filter, bne_iff_ne] at hchk ⊢
    exact ⟨hchk.1, hchk.2, hunused⟩
  | givenObj id r a b =>
    simp only [ABoxProof.usesId, beq_eq_false_iff_ne] at hunused
    simp only [checkABoxProof, Bool.and_eq_true, List.contains_iff_mem, List.mem_filter, bne_iff_ne] at hchk ⊢
    exact ⟨hchk.1, hchk.2, hunused⟩
  | topInst a | roleReflStep r a => exact hchk
  | botClash a p ih =>
    simp only [ABoxProof.usesId] at hunused
    simp only [checkABoxProof, Bool.and_eq_true] at hchk ⊢
    exact ⟨hchk.1, ih hchk.2 hunused⟩
  | negObjClash id r a b p ih =>
    simp only [ABoxProof.usesId, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hunused
    simp only [checkABoxProof, Bool.and_eq_true, List.contains_iff_mem, List.mem_filter, bne_iff_ne] at hchk ⊢
    exact ⟨⟨hchk.1.1, hchk.1.2, hunused.1⟩, ih hchk.2 hunused.2⟩
  | tboxSub c1 c2 a pT pI ih | sub1Step c1 c2 a pI ih | roleSubStep r s a b pI ih =>
    simp only [ABoxProof.usesId] at hunused
    simp only [checkABoxProof, Bool.and_eq_true] at hchk ⊢
    exact ⟨hchk.1, ih hchk.2 hunused⟩
  | sub2Step _ _ _ _ p1 p2 ih1 ih2 | existLStep _ _ _ _ _ p1 p2 ih1 ih2
  | roleChainStep _ _ _ _ _ _ p1 p2 ih1 ih2 =>
    simp only [ABoxProof.usesId, Bool.or_eq_false_iff] at hunused
    simp only [checkABoxProof, Bool.and_eq_true] at hchk ⊢
    exact ⟨⟨hchk.1.1, ih1 hchk.1.2 hunused.1⟩, ih2 hchk.2 hunused.2⟩

private theorem aboxModel_ind_val (m : ABoxModel) (hne : m.base.nodes ≠ []) {a u : IRI}
    (hres : m.resolveInd a = some u) (hmem : u ∈ m.base.nodes) :
    ((m.toInterpretation hne).individuals (.named a)).val = u := by
  change (match m.resolveInd a with
    | some u => if hmem : u ∈ m.base.nodes then (⟨u, hmem⟩ : { w : IRI // w ∈ m.base.nodes }) else _
    | none => _).val = u
  simp [hres, hmem]

private theorem aboxModel_elAxiom_eq (m : ABoxModel) (hne : m.base.nodes ≠ []) (ea : ELAxiom) :
    axiomHolds (m.toInterpretation hne) ea.toAxiom =
    axiomHolds (m.base.toInterpretation hne) ea.toAxiom := by
  cases ea <;> rfl

theorem checkABoxModel_sound {tbox : List ELAxiom} {abox : List TaggedFact} {m : ABoxModel}
    (hchk : checkABoxModel tbox abox m = true) :
    ∃ hne : m.base.nodes ≠ [],
      satisfies (m.toInterpretation hne) (elOntology tbox ++ aboxOntology abox) := by
  simp only [checkABoxModel, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨hne, htb⟩ := checkELModel_sound hchk.1
  refine ⟨hne, fun ax hax => ?_⟩
  rcases List.mem_append.mp hax with h1 | h2
  · obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp h1
    rw [aboxModel_elAxiom_eq]
    exact htb ea.toAxiom (List.mem_map_of_mem hea)
  · obtain ⟨tf, htf, rfl⟩ := List.mem_map.mp h2
    have hfact := hchk.2 tf htf
    cases h : tf.2 with
    | cls c a =>
      rw [h] at hfact
      simp only [ABoxModel.checkFact] at hfact
      cases hres : m.resolveInd a with
      | none => simp [hres] at hfact
      | some u =>
        simp only [hres, Bool.and_eq_true, List.contains_iff_mem] at hfact
        change m.base.hasCls c ((m.toInterpretation hne).individuals (.named a)).val = true
        rw [aboxModel_ind_val m hne hres hfact.1]
        exact hfact.2
    | obj r a b =>
      rw [h] at hfact
      simp only [ABoxModel.checkFact] at hfact
      cases hres1 : m.resolveInd a with
      | none => simp [hres1] at hfact
      | some u =>
        cases hres2 : m.resolveInd b with
        | none => simp [hres1, hres2] at hfact
        | some v =>
          simp only [hres1, hres2, Bool.and_eq_true, List.contains_iff_mem] at hfact
          change m.base.hasEdge r ((m.toInterpretation hne).individuals (.named a)).val
            ((m.toInterpretation hne).individuals (.named b)).val = true
          rw [aboxModel_ind_val m hne hres1 hfact.1.1, aboxModel_ind_val m hne hres2 hfact.1.2]
          exact hfact.2
    | negObj r a b =>
      rw [h] at hfact
      simp only [ABoxModel.checkFact] at hfact
      cases hres1 : m.resolveInd a with
      | none => simp [hres1] at hfact
      | some u =>
        cases hres2 : m.resolveInd b with
        | none => simp [hres1, hres2] at hfact
        | some v =>
          simp only [hres1, hres2, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hfact
          change ¬ (m.base.hasEdge r ((m.toInterpretation hne).individuals (.named a)).val
            ((m.toInterpretation hne).individuals (.named b)).val = true)
          rw [aboxModel_ind_val m hne hres1 hfact.1.1, aboxModel_ind_val m hne hres2 hfact.1.2]
          simp [hfact.2]

theorem checkABoxModel_counter_cls {tbox : List ELAxiom} {abox : List TaggedFact} {m : ABoxModel}
    {c a u : IRI}
    (hchk : checkABoxModel tbox abox m = true)
    (hres : m.resolveInd a = some u) (hu : u ∈ m.base.nodes) (hc : m.base.hasCls c u = false) :
    ¬ Entails Datatypes.datatypeMap (elOntology tbox ++ aboxOntology abox)
        [.classAssertion (.named c) (.named a)] := by
  obtain ⟨hne, hsat⟩ := checkABoxModel_sound hchk
  intro hent
  obtain ⟨assign, hq⟩ := hent (m.toInterpretation hne) (satisfies_models hsat)
  have hmem := hq (.classAssertion (.named c) (.named a)) (List.mem_singleton_self _)
  change m.base.hasCls c ((m.toInterpretation hne).individuals (.named a)).val = true at hmem
  rw [aboxModel_ind_val m hne hres hu, hc] at hmem
  exact Bool.false_ne_true hmem

end Sabrina.OWL2.IncrementalABox
