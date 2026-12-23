import Sabrina.Services.ABox.IncrementalRL
import Proofs.Semantics.OWL2.DirectSemantics
import Proofs.Semantics.Rules.SWRL

/-! Proofs about `Sabrina.Services.ABox.IncrementalRL`. -/

namespace Sabrina.OWL2.IncrementalRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SWRL

attribute [local instance] instHashableLiteral

/-! ## 3. Kernel Soundness & DRed Maintenance Proofs -/

theorem toSWRLAtom_holds_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (i : Interpretation dm) (σI : IRI → i.Object) (σD : IRI → i.Data)
    {f : RLFact} {atom : SWRLAtom} (h : f.toSWRLAtom? = some atom) :
    atomHolds bSem i σI σD atom ↔ axiomHolds i f.toAxiom := by
  cases f with
  | cls c a =>
    simp only [RLFact.toSWRLAtom?, Option.some.injEq] at h; subst h
    simp [atomHolds, evalIArg, RLFact.toAxiom, axiomHolds]
  | obj r a b =>
    simp only [RLFact.toSWRLAtom?, Option.some.injEq] at h; subst h
    simp [atomHolds, evalIArg, RLFact.toAxiom, axiomHolds]
  | negObj r a b => simp [RLFact.toSWRLAtom?] at h
  | sameAs a b =>
    simp only [RLFact.toSWRLAtom?, Option.some.injEq] at h; subst h
    simp only [atomHolds, evalIArg, RLFact.toAxiom, axiomHolds]
    constructor
    · intro heq x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact heq
      · exact heq.symm
      · rfl
    · intro hall
      exact hall (.named a) (List.mem_cons_self ..) (.named b)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  | diffFrom a b =>
    simp only [RLFact.toSWRLAtom?, Option.some.injEq] at h; subst h
    simp only [atomHolds, evalIArg, RLFact.toAxiom, axiomHolds]
    constructor
    · intro hne
      refine List.pairwise_cons.mpr ⟨fun b' hb' => ?_, List.pairwise_singleton ..⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      subst hb'; exact hne
    · intro hall
      exact (List.pairwise_cons.mp hall).1 (.named b) (List.mem_cons_self ..)
  | data dp a lit =>
    simp only [RLFact.toSWRLAtom?, Option.some.injEq] at h; subst h
    simp [atomHolds, evalIArg, evalDArg, RLFact.toAxiom, axiomHolds]

private theorem sameAs_holds_iff {dm : DatatypeMap} (i : Interpretation dm) (a b : IRI) :
    axiomHolds i (RLFact.sameAs a b).toAxiom ↔
      i.individuals (.named a) = i.individuals (.named b) := by
  simp only [RLFact.toAxiom, axiomHolds]
  constructor
  · intro hall
    exact hall (.named a) (List.mem_cons_self ..) (.named b)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · intro heq x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact heq
    · exact heq.symm
    · rfl

private theorem diffFrom_holds_iff {dm : DatatypeMap} (i : Interpretation dm) (a b : IRI) :
    axiomHolds i (RLFact.diffFrom a b).toAxiom ↔
      i.individuals (.named a) ≠ i.individuals (.named b) := by
  simp only [RLFact.toAxiom, axiomHolds]
  constructor
  · intro h; exact (List.pairwise_cons.mp h).1 (.named b) (List.mem_cons_self ..)
  · intro hne
    refine List.pairwise_cons.mpr ⟨fun b' hb' => ?_, List.pairwise_singleton ..⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    subst hb'; exact hne

private theorem sizeOf_lt_swrlStep {rule : SWRLRule} {envI : List (IRI × IRI)}
    {envD : List (IRI × Literal)} {premises : List (RLFact × RLProof)} {headFact : RLFact}
    {f : RLFact} {p : RLProof} (hm : (f, p) ∈ premises) :
    sizeOf p < sizeOf (RLProof.swrlStep rule envI envD premises headFact) := by
  have h1 : sizeOf (f, p) < sizeOf premises := List.sizeOf_lt_of_mem hm
  have h2 : sizeOf p < sizeOf (f, p) := by simp; omega
  have h3 : sizeOf premises < sizeOf (RLProof.swrlStep rule envI envD premises headFact) := by
    simp [RLProof.swrlStep.sizeOf_spec]; omega
  omega

/-- Auxiliary lemma: `checkRLProof` soundness by well-founded recursion on `sizeOf pf`. -/
private theorem checkRLProof_sound_aux {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {tbox : Ontology} {rules : List SWRLRule} {namedInds : List IRI} {facts : List TaggedRLFact}
    {i : Interpretation dm}
    (hT : satisfies i tbox)
    (hR : ∀ r ∈ rules, satisfiesDLSafeRule bSem namedInds i r)
    (hF : ∀ tf ∈ facts, axiomHolds i tf.2.toAxiom)
    (pf : RLProof) (goal : RLGoal)
    (h : checkRLProof tbox rules namedInds facts pf goal = true) :
    goal.holds i := by
  have ih := fun (p : RLProof) (g : RLGoal) (hp : sizeOf p < sizeOf pf)
      (hchk : checkRLProof tbox rules namedInds facts p g = true) =>
    checkRLProof_sound_aux bSem hT hR hF p g hchk
  match pf with
  | .given id f =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
      obtain ⟨rfl, hmem⟩ := h
      exact hF (id, f) hmem
  | .topInst a =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls c a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact i.thingExt _
      | _ => simp [checkRLProof] at h
  | .sub1 a c1 c2 p =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls c2' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨rfl, rfl⟩, hax⟩, hp⟩ := h
        exact hT _ hax _ (ih p _ (by simp; omega) hp)
      | _ => simp [checkRLProof] at h
  | .equivCls a c1 c2 cs p =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls c2' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hax⟩, hc1⟩, hc2⟩, hp⟩ := h
        exact (hT _ hax (.named c1) hc1 (.named c2) hc2 _).mp (ih p _ (by simp; omega) hp)
      | _ => simp [checkRLProof] at h
  | .sub2 a c1 c2 d p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls d' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, hax⟩, hp1⟩, hp2⟩ := h
        exact hT _ hax _ ⟨ih p1 _ (by simp; omega) hp1, ih p2 _ (by simp; omega) hp2⟩
      | _ => simp [checkRLProof] at h
  | .allValues r a b c d pEdge pC =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls d' b' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, hax⟩, hpE⟩, hpC⟩ := h
        exact hT _ hax _ (ih pC _ (by simp; omega) hpC) _ (ih pEdge _ (by simp; omega) hpE)
      | _ => simp [checkRLProof] at h
  | .existL r a b c d pEdge pC =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls d' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, hax⟩, hpE⟩, hpC⟩ := h
        exact hT _ hax _ ⟨_, ih pEdge _ (by simp; omega) hpE, ih pC _ (by simp; omega) hpC⟩
      | _ => simp [checkRLProof] at h
  | .domain r a b c pEdge =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls c' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨rfl, rfl⟩, hax⟩, hpE⟩ := h
        exact hT _ hax _ _ (ih pEdge _ (by simp; omega) hpE)
      | _ => simp [checkRLProof] at h
  | .range r a b c pEdge =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls c' b' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨rfl, rfl⟩, hax⟩, hpE⟩ := h
        exact hT _ hax _ _ (ih pEdge _ (by simp; omega) hpE)
      | _ => simp [checkRLProof] at h
  | .subRole r s a b pEdge =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj s' a' b' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hax⟩, hpE⟩ := h
        exact hT _ hax _ _ (ih pEdge _ (by simp; omega) hpE)
      | _ => simp [checkRLProof] at h
  | .invRole r s a b pEdge =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj s' b' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hax⟩, hpE⟩ := h
        exact (hT _ hax _ _).mp (ih pEdge _ (by simp; omega) hpE)
      | _ => simp [checkRLProof] at h
  | .invRoleRev r s a b pEdge =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj r' b' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hax⟩, hpE⟩ := h
        exact (hT _ hax _ _).mpr (ih pEdge _ (by simp; omega) hpE)
      | _ => simp [checkRLProof] at h
  | .symRole r a b pEdge =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj r' b' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hax⟩, hpE⟩ := h
        exact hT _ hax _ _ (ih pEdge _ (by simp; omega) hpE)
      | _ => simp [checkRLProof] at h
  | .transRole r a b c p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj r' a' c' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hax⟩, hp1⟩, hp2⟩ := h
        exact hT _ hax _ _ _ (ih p1 _ (by simp; omega) hp1) (ih p2 _ (by simp; omega) hp2)
      | _ => simp [checkRLProof] at h
  | .roleChain r1 r2 s a b c p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj s' a' c' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hax⟩, hp1⟩, hp2⟩ := h
        exact hT _ hax _ _ ⟨_, ih p1 _ (by simp; omega) hp1, _, ih p2 _ (by simp; omega) hp2, rfl⟩
      | _ => simp [checkRLProof] at h
  | .funcMerge r a b1 b2 p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | sameAs b1' b2' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, hax⟩, hp1⟩, hp2⟩ := h
        exact (sameAs_holds_iff i b1 b2).mpr
          (hT _ hax _ _ _ (ih p1 _ (by simp; omega) hp1) (ih p2 _ (by simp; omega) hp2))
      | _ => simp [checkRLProof] at h
  | .invFuncMerge r a1 a2 b p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | sameAs a1' a2' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, hax⟩, hp1⟩, hp2⟩ := h
        exact (sameAs_holds_iff i a1 a2).mpr
          (hT _ hax _ _ _ (ih p1 _ (by simp; omega) hp1) (ih p2 _ (by simp; omega) hp2))
      | _ => simp [checkRLProof] at h
  | .sameSym a b p =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | sameAs b' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, hp⟩ := h
        exact (sameAs_holds_iff i b a).mpr ((sameAs_holds_iff i a b).mp (ih p _ (by simp; omega) hp)).symm
      | _ => simp [checkRLProof] at h
  | .sameTrans a b c p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | sameAs a' c' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, hp1⟩, hp2⟩ := h
        exact (sameAs_holds_iff i a c).mpr
          (((sameAs_holds_iff i a b).mp (ih p1 _ (by simp; omega) hp1)).trans
            ((sameAs_holds_iff i b c).mp (ih p2 _ (by simp; omega) hp2)))
      | _ => simp [checkRLProof] at h
  | .sameCls a b c pEq pC =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls c' b' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, hpEq⟩, hpC⟩ := h
        have heq := (sameAs_holds_iff i a b).mp (ih pEq _ (by simp; omega) hpEq)
        have hc := ih pC _ (by simp; omega) hpC
        simp only [RLGoal.holds, RLFact.toAxiom, axiomHolds] at hc ⊢
        rw [← heq]; exact hc
      | _ => simp [checkRLProof] at h
  | .sameObjL r a1 a2 b pEq pE =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj r' a2' b' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hpEq⟩, hpE⟩ := h
        have heq := (sameAs_holds_iff i a1 a2).mp (ih pEq _ (by simp; omega) hpEq)
        have he := ih pE _ (by simp; omega) hpE
        simp only [RLGoal.holds, RLFact.toAxiom, axiomHolds] at he ⊢
        rw [← heq]; exact he
      | _ => simp [checkRLProof] at h
  | .sameObjR r a b1 b2 pEq pE =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj r' a' b2' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hpEq⟩, hpE⟩ := h
        have heq := (sameAs_holds_iff i b1 b2).mp (ih pEq _ (by simp; omega) hpEq)
        have he := ih pE _ (by simp; omega) hpE
        simp only [RLGoal.holds, RLFact.toAxiom, axiomHolds] at he ⊢
        rw [← heq]; exact he
      | _ => simp [checkRLProof] at h
  | .sameData dp a1 a2 lit pEq pD =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | data dp' a2' lit' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hpEq⟩, hpD⟩ := h
        have heq := (sameAs_holds_iff i a1 a2).mp (ih pEq _ (by simp; omega) hpEq)
        have hd := ih pD _ (by simp; omega) hpD
        simp only [RLGoal.holds, RLFact.toAxiom, axiomHolds] at hd ⊢
        rw [← heq]; exact hd
      | _ => simp [checkRLProof] at h
  | .botClash a p =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      have hbot := ih p _ (by simp; omega) h
      exact i.nothingExt _ hbot
  | .disjClsClash a c1 c2 cs p1 p2 =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at h
      obtain ⟨⟨⟨⟨⟨hne, hax⟩, hc1⟩, hc2⟩, hp1⟩, hp2⟩ := h
      have hdisj := hT _ hax
      have h1 := ih p1 _ (by simp; omega) hp1
      have h2 := ih p2 _ (by simp; omega) hp2
      have hpw : ∀ {l : List ClassExpr}, l.Pairwise (fun x y => ∀ z, ¬ (classHolds i z x ∧ classHolds i z y)) →
          ∀ x y, x ∈ l → y ∈ l → x ≠ y → ∀ z, ¬ (classHolds i z x ∧ classHolds i z y) := by
        intro l hp
        induction hp with
        | nil => intro _ _ hx; cases hx
        | cons hhd _ ihp =>
          intro x y hx hy hxy z
          rcases List.mem_cons.mp hx with rfl | hx'
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact absurd rfl hxy
            · exact hhd y hy' z
          · rcases List.mem_cons.mp hy with rfl | hy'
            · intro ⟨hcx, hcy⟩; exact hhd x hx' z ⟨hcy, hcx⟩
            · exact ihp x y hx' hy' hxy z
      exact hpw hdisj (.named c1) (.named c2) hc1 hc2 (fun he => hne (ClassExpr.named.inj he)) _ ⟨h1, h2⟩
  | .negObjClash r a b pEdge pNeg =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true] at h
      exact (ih pNeg _ (by simp; omega) h.2) (ih pEdge _ (by simp; omega) h.1)
  | .irreflClash r a pEdge =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true, List.contains_iff_mem] at h
      exact hT _ h.1 _ (ih pEdge _ (by simp; omega) h.2)
  | .asymClash r a b p1 p2 =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true, List.contains_iff_mem] at h
      exact hT _ h.1.1 _ _ (ih p1 _ (by simp; omega) h.1.2) (ih p2 _ (by simp; omega) h.2)
  | .disjRoleClash r1 r2 a b ps p1 p2 =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at h
      obtain ⟨⟨⟨⟨⟨hne, hax⟩, hr1⟩, hr2⟩, hp1⟩, hp2⟩ := h
      have hdisj := hT _ hax
      have h1 := ih p1 _ (by simp; omega) hp1
      have h2 := ih p2 _ (by simp; omega) hp2
      have hpw : ∀ {l : List ObjectProperty},
          l.Pairwise (fun x y => ∀ u v, ¬ (objectHolds i x u v ∧ objectHolds i y u v)) →
          ∀ x y, x ∈ l → y ∈ l → x ≠ y → ∀ u v, ¬ (objectHolds i x u v ∧ objectHolds i y u v) := by
        intro l hp
        induction hp with
        | nil => intro _ _ hx; cases hx
        | cons hhd _ ihp =>
          intro x y hx hy hxy u v
          rcases List.mem_cons.mp hx with rfl | hx'
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact absurd rfl hxy
            · exact hhd y hy' u v
          · rcases List.mem_cons.mp hy with rfl | hy'
            · intro ⟨hcx, hcy⟩; exact hhd x hx' u v ⟨hcy, hcx⟩
            · exact ihp x y hx' hy' hxy u v
      exact hpw hdisj (.named r1) (.named r2) hr1 hr2
        (fun he => hne (ObjectProperty.named.inj he)) _ _ ⟨h1, h2⟩
  | .sameDiffClash a b pSame pDiff =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true] at h
      exact (diffFrom_holds_iff i a b).mp (ih pDiff _ (by simp; omega) h.2)
        ((sameAs_holds_iff i a b).mp (ih pSame _ (by simp; omega) h.1))
  | .swrlStep rule envI envD premises headFact =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      unfold checkRLProof at h
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.all_eq_true] at h
      cases hAtomEq : headFact.toSWRLAtom? with
      | none => rw [hAtomEq] at h; simp at h
      | some hAtom =>
        rw [hAtomEq] at h
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, List.any_eq_true,
          beq_iff_eq] at h
        obtain ⟨⟨⟨rfl, hruleMem⟩, hBoundB⟩, ⟨⟨hHeadMem, hPremOk⟩, hBodyCov⟩⟩ := h
        have hBound : ∀ v ∈ rule.iVars, ∃ a ∈ namedInds, envI.lookup v = some a := by
          intro v hv
          have hv' := hBoundB v hv
          cases hlk : envI.lookup v with
          | none => rw [hlk] at hv'; cases hv'
          | some a =>
            rw [hlk] at hv'
            exact ⟨a, List.contains_iff_mem.mp hv', rfl⟩
        have hPremHolds : ∀ fp ∈ premises, axiomHolds i fp.1.toAxiom := by
          have hsub : ∀ l : List (RLFact × RLProof),
              (∀ fp ∈ l, fp ∈ premises) →
              checkRLProof.checkPremises tbox rules namedInds facts l = true →
              ∀ fp ∈ l, axiomHolds i fp.1.toAxiom := by
            intro l
            induction l with
            | nil => intro _ _ _ hm; cases hm
            | cons fp rest ihR =>
              intro hmem hok
              cases fp with
              | mk f p =>
                simp only [checkRLProof.checkPremises, Bool.and_eq_true] at hok
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact ih p (.fact f) (sizeOf_lt_swrlStep (hmem (f, p) (List.mem_cons_self ..))) hok.1
                · exact ihR (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hok.2 x hx'
          exact hsub premises (fun _ h => h) hPremOk
        obtain ⟨x₀⟩ := i.objectNonempty
        obtain ⟨d₀⟩ := i.dataNonempty
        have hBody : ∀ a ∈ (rule.subst (envI.map fun (v, x) => (v, .named x)) envD).body,
            atomHolds bSem i (fun _ => x₀) (fun _ => d₀) a := by
          intro bAtom hbMem
          obtain ⟨⟨f, p⟩, hfpMem, hAtomF⟩ := hBodyCov bAtom hbMem
          exact (toSWRLAtom_holds_iff bSem i (fun _ => x₀) (fun _ => d₀) hAtomF).mpr
            (hPremHolds (f, p) hfpMem)
        have hHead := satisfiesDLSafeRule_ground_instance bSem (hR rule hruleMem)
          envI envD hBound (fun _ => x₀) (fun _ => d₀) hBody hAtom hHeadMem
        exact (toSWRLAtom_holds_iff bSem i (fun _ => x₀) (fun _ => d₀) hAtomEq).mp hHead
termination_by sizeOf pf

/-- **Kernel Soundness**: any accepted `RLProof` is a semantic consequence of `(tbox, rules, facts)`
    under **any** `DatatypeMap` and `BuiltinSemantics` (including `realDatatypeMap` and
    `realBuiltinSem`). -/
theorem checkRLProof_sound {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {tbox : Ontology} {rules : List SWRLRule} {namedInds : List IRI} {facts : List TaggedRLFact}
    {i : Interpretation dm} {pf : RLProof} {goal : RLGoal}
    (hT : satisfies i tbox)
    (hR : ∀ r ∈ rules, satisfiesDLSafeRule bSem namedInds i r)
    (hF : ∀ tf ∈ facts, axiomHolds i tf.2.toAxiom)
    (h : checkRLProof tbox rules namedInds facts pf goal = true) :
    goal.holds i :=
  checkRLProof_sound_aux bSem hT hR hF pf goal h

/-- Entailment theorem: a verified fact proof implies `EntailsWithRules` under any `dm`/`bSem`. -/
theorem checkRLProof_entails {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {o tbox : Ontology} {rules : List SWRLRule} {namedInds : List IRI}
    {facts : List TaggedRLFact} {pf : RLProof} {f : RLFact}
    (hTsub : ∀ ax ∈ tbox, ax ∈ o)
    (hFsub : ∀ tf ∈ facts, tf.2.toAxiom ∈ o)
    (h : checkRLProof tbox rules namedInds facts pf (.fact f) = true) :
    EntailsWithRules dm bSem namedInds o rules [f.toAxiom] := by
  intro i ⟨assign, hsatO, hsatR⟩
  refine ⟨assign, fun ax hax => ?_⟩
  rw [List.mem_singleton.mp hax]
  exact checkRLProof_sound bSem
    (fun ax hax' => hsatO ax (hTsub ax hax'))
    hsatR
    (fun tf htf => hsatO tf.2.toAxiom (hFsub tf htf))
    h

/-- Inconsistency theorem: a verified clash proof implies `¬ SatisfiableWithRules`. -/
theorem checkRLProof_inconsistent {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {o tbox : Ontology} {rules : List SWRLRule} {namedInds : List IRI}
    {facts : List TaggedRLFact} {pf : RLProof}
    (hTsub : ∀ ax ∈ tbox, ax ∈ o)
    (hFsub : ∀ tf ∈ facts, tf.2.toAxiom ∈ o)
    (h : checkRLProof tbox rules namedInds facts pf .clash = true) :
    ¬ SatisfiableWithRules dm bSem namedInds o rules := by
  rintro ⟨i, assign, hsatO, hsatR⟩
  exact checkRLProof_sound bSem
    (fun ax hax' => hsatO ax (hTsub ax hax'))
    hsatR
    (fun tf htf => hsatO tf.2.toAxiom (hFsub tf htf))
    h

/-- Monotonicity under fact-set / named-individual expansion (for incremental `assert`). -/
theorem checkRLProof_mono {tbox : Ontology} {rules : List SWRLRule}
    {n1 n2 : List IRI} {f1 f2 : List TaggedRLFact} (pf : RLProof) (goal : RLGoal)
    (hn : ∀ a ∈ n1, a ∈ n2) (hf : ∀ tf ∈ f1, tf ∈ f2)
    (h : checkRLProof tbox rules n1 f1 pf goal = true) :
    checkRLProof tbox rules n2 f2 pf goal = true := by
  have ih := fun (p : RLProof) (g : RLGoal) (hp : sizeOf p < sizeOf pf)
      (hchk : checkRLProof tbox rules n1 f1 p g = true) =>
    checkRLProof_mono p g hn hf hchk
  match pf with
  | .given id f =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h ⊢
      exact ⟨h.1, hf _ h.2⟩
  | .topInst a =>
    cases goal with
    | clash => exact h
    | fact g => cases g <;> exact h
  | .sub1 a c1 c2 p | .equivCls a c1 c2 _ p | .domain _ a _ c1 p | .range _ a _ c1 p
  | .subRole _ _ a _ p | .invRole _ _ a _ p | .invRoleRev _ _ a _ p | .symRole _ a _ p
  | .sameSym a _ p =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g <;> simp only [checkRLProof, Bool.and_eq_true] at h ⊢ <;>
        first | exact h | exact ⟨h.1, ih p _ (by simp; omega) h.2⟩
  | .sub2 _ _ _ _ p1 p2 | .allValues _ _ _ _ _ p1 p2 | .existL _ _ _ _ _ p1 p2
  | .transRole _ _ _ _ p1 p2 | .roleChain _ _ _ _ _ _ p1 p2 | .funcMerge _ _ _ _ p1 p2
  | .invFuncMerge _ _ _ _ p1 p2 | .sameTrans _ _ _ p1 p2 | .sameCls _ _ _ p1 p2
  | .sameObjL _ _ _ _ p1 p2 | .sameObjR _ _ _ _ p1 p2 | .sameData _ _ _ _ p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g <;> simp only [checkRLProof, Bool.and_eq_true] at h ⊢ <;>
        first | exact h | exact ⟨⟨h.1.1, ih p1 _ (by simp; omega) h.1.2⟩, ih p2 _ (by simp; omega) h.2⟩
  | .botClash a p =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash => exact ih p _ (by simp; omega) h
  | .irreflClash r a p =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih p _ (by simp; omega) h.2⟩
  | .negObjClash _ _ _ p1 p2 | .sameDiffClash _ _ p1 p2 =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true] at h ⊢
      exact ⟨ih p1 _ (by simp; omega) h.1, ih p2 _ (by simp; omega) h.2⟩
  | .disjClsClash _ _ _ _ p1 p2 | .asymClash _ _ _ p1 p2 | .disjRoleClash _ _ _ _ _ p1 p2 =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, ih p1 _ (by simp; omega) h.1.2⟩, ih p2 _ (by simp; omega) h.2⟩
  | .swrlStep rule envI envD premises headFact =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      unfold checkRLProof at h ⊢
      cases hAtomEq : headFact.toSWRLAtom? with
      | none => simp [hAtomEq] at h
      | some hAtom =>
        simp only [hAtomEq, Bool.and_eq_true, List.all_eq_true] at h ⊢
        refine ⟨⟨h.1.1, fun v hv => ?_⟩, ⟨h.2.1.1, ?_⟩, h.2.2⟩
        · have hv' := h.1.2 v hv
          cases hlk : envI.lookup v with
          | none => rw [hlk] at hv'; cases hv'
          | some a =>
            rw [hlk] at hv'
            dsimp only at hv' ⊢
            exact List.contains_iff_mem.mpr (hn a (List.contains_iff_mem.mp hv'))
        · have hsub : ∀ l : List (RLFact × RLProof),
              (∀ fp ∈ l, fp ∈ premises) →
              checkRLProof.checkPremises tbox rules n1 f1 l = true →
              checkRLProof.checkPremises tbox rules n2 f2 l = true := by
            intro l
            induction l with
            | nil => intro _ _; rfl
            | cons fp rest ihR =>
              intro hmem hok
              cases fp with
              | mk f p =>
                simp only [checkRLProof.checkPremises, Bool.and_eq_true] at hok ⊢
                exact ⟨ih p (.fact f) (sizeOf_lt_swrlStep (hmem (f, p) (List.mem_cons_self ..))) hok.1,
                  ihR (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hok.2⟩
          exact hsub premises (fun _ hm => hm) h.2.1.2
termination_by sizeOf pf

/-- **DRed Retraction Preservation**: any proof that does not use `targetId` remains valid
    after retracting `targetId` from `facts`. -/
theorem checkRLProof_retract_preserve {tbox : Ontology} {rules : List SWRLRule}
    {namedInds : List IRI} {facts : List TaggedRLFact} {targetId : Nat}
    (pf : RLProof) (goal : RLGoal)
    (h : checkRLProof tbox rules namedInds facts pf goal = true)
    (hno : pf.usesId targetId = false) :
    checkRLProof tbox rules namedInds (facts.filter fun tf => tf.1 != targetId) pf goal = true := by
  have ih := fun (p : RLProof) (g : RLGoal) (hp : sizeOf p < sizeOf pf)
      (hchk : checkRLProof tbox rules namedInds facts p g = true)
      (hnp : p.usesId targetId = false) =>
    checkRLProof_retract_preserve p g hchk hnp
  match pf with
  | .given id f =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      simp only [RLProof.usesId, beq_eq_false_iff_ne] at hno
      simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
        List.mem_filter, bne_iff_ne] at h ⊢
      exact ⟨h.1, h.2, hno⟩
  | .topInst a =>
    cases goal with
    | clash => exact h
    | fact g => cases g <;> exact h
  | .sub1 a c1 c2 p | .equivCls a c1 c2 _ p | .domain _ a _ c1 p | .range _ a _ c1 p
  | .subRole _ _ a _ p | .invRole _ _ a _ p | .invRoleRev _ _ a _ p | .symRole _ a _ p
  | .sameSym a _ p =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g <;> simp only [checkRLProof, Bool.and_eq_true] at h ⊢ <;>
        first | exact h | exact ⟨h.1, ih p _ (by simp; omega) h.2 hno⟩
  | .sub2 _ _ _ _ p1 p2 | .allValues _ _ _ _ _ p1 p2 | .existL _ _ _ _ _ p1 p2
  | .transRole _ _ _ _ p1 p2 | .roleChain _ _ _ _ _ _ p1 p2 | .funcMerge _ _ _ _ p1 p2
  | .invFuncMerge _ _ _ _ p1 p2 | .sameTrans _ _ _ p1 p2 | .sameCls _ _ _ p1 p2
  | .sameObjL _ _ _ _ p1 p2 | .sameObjR _ _ _ _ p1 p2 | .sameData _ _ _ _ p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      simp only [RLProof.usesId, Bool.or_eq_false_iff] at hno
      cases g <;> simp only [checkRLProof, Bool.and_eq_true] at h ⊢ <;>
        first | exact h | exact ⟨⟨h.1.1, ih p1 _ (by simp; omega) h.1.2 hno.1⟩, ih p2 _ (by simp; omega) h.2 hno.2⟩
  | .botClash a p =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash => exact ih p _ (by simp; omega) h hno
  | .irreflClash r a p =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih p _ (by simp; omega) h.2 hno⟩
  | .negObjClash _ _ _ p1 p2 | .sameDiffClash _ _ p1 p2 =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [RLProof.usesId, Bool.or_eq_false_iff] at hno
      simp only [checkRLProof, Bool.and_eq_true] at h ⊢
      exact ⟨ih p1 _ (by simp; omega) h.1 hno.1, ih p2 _ (by simp; omega) h.2 hno.2⟩
  | .disjClsClash _ _ _ _ p1 p2 | .asymClash _ _ _ p1 p2 | .disjRoleClash _ _ _ _ _ p1 p2 =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [RLProof.usesId, Bool.or_eq_false_iff] at hno
      simp only [checkRLProof, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, ih p1 _ (by simp; omega) h.1.2 hno.1⟩, ih p2 _ (by simp; omega) h.2 hno.2⟩
  | .swrlStep rule envI envD premises headFact =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      unfold checkRLProof at h ⊢
      cases hAtomEq : headFact.toSWRLAtom? with
      | none => simp [hAtomEq] at h
      | some hAtom =>
        simp only [hAtomEq, Bool.and_eq_true] at h ⊢
        refine ⟨h.1, ⟨h.2.1.1, ?_⟩, h.2.2⟩
        have hsub : ∀ l : List (RLFact × RLProof),
            (∀ fp ∈ l, fp ∈ premises) →
            checkRLProof.checkPremises tbox rules namedInds facts l = true →
            RLProof.usesId.usesIdList targetId l = false →
            checkRLProof.checkPremises tbox rules namedInds
              (facts.filter fun tf => tf.1 != targetId) l = true := by
          intro l
          induction l with
          | nil => intro _ _ _; rfl
          | cons fp rest ihR =>
            intro hmem hok hnl
            cases fp with
            | mk f p =>
              simp only [RLProof.usesId.usesIdList, Bool.or_eq_false_iff] at hnl
              simp only [checkRLProof.checkPremises, Bool.and_eq_true] at hok ⊢
              exact ⟨ih p (.fact f) (sizeOf_lt_swrlStep (hmem (f, p) (List.mem_cons_self ..))) hok.1 hnl.1,
                ihR (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hok.2 hnl.2⟩
        exact hsub premises (fun _ hm => hm) h.2.1.2 hno
termination_by sizeOf pf

end Sabrina.OWL2.IncrementalRL
