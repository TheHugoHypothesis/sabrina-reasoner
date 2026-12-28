import Sabrina.Services.Rules.SWRLReduction.OpenSearch
import Proofs.Services.Rules.SWRLReduction.OpenLemmas

/-! Proofs about `Sabrina.Services.Rules.SWRLReduction.OpenSearch`. -/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

theorem atomFact_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm) (i : Interpretation dm)
    (σI : IRI → i.Object) (σD : IRI → i.Data) {a : SWRLAtom} {f : Axiom}
    (h : atomFact a = some f) : axiomHolds i f ↔ atomHolds bSem i σI σD a := by
  unfold atomFact at h
  split at h <;> first | cases h | skip
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · rename_i x y
    simp only [axiomHolds, atomHolds, evalIArg, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, true_and, and_true]
    exact ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
  · simp [axiomHolds, atomHolds, evalIArg]

theorem atomDenial_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm) (i : Interpretation dm)
    (σI : IRI → i.Object) (σD : IRI → i.Data) {a : SWRLAtom} {f : Axiom}
    (h : atomDenial a = some f) : axiomHolds i f ↔ ¬ atomHolds bSem i σI σD a := by
  unfold atomDenial at h
  split at h <;> first | cases h | skip
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · simp [axiomHolds, atomHolds, evalIArg]
  · rename_i x y
    simp only [axiomHolds, atomHolds, evalIArg, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, true_and, and_true, ne_eq, Classical.not_not]
    exact ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩

theorem forcedFirst_subset {known : Axiom → Bool} {acc : List Axiom} {alone : Bool}
    {grs : List SWRLRule} : ∀ gr ∈ forcedFirst known acc alone grs, gr ∈ grs := by
  intro gr h
  unfold forcedFirst at h
  simp only [List.partition_eq_filter_filter] at h
  split at h
  · exact (List.mem_filter.mp h).1
  · exact (List.mem_append.mp h).elim (fun h => (List.mem_filter.mp h).1)
      fun h => (List.mem_filter.mp h).1

theorem splitBody_covers {dm : DatatypeMap} (bSem : BuiltinSemantics dm) (i : Interpretation dm)
    {known : Axiom → Bool} (hk : ∀ f, known f = true → axiomHolds i f)
    (σI : IRI → i.Object) (σD : IRI → i.Data) :
    ∀ (bs : List SWRLAtom) (acc : List Axiom) {cs : List (List Axiom)} {full : List Axiom},
      splitBody known acc bs = some (cs, full) → satisfies i acc →
      (∃ c ∈ cs, satisfies i c) ∨
        (satisfies i full ∧ ∀ b ∈ bs, atomHolds bSem i σI σD b)
  | [], acc, cs, full, h, hs => by
    simp only [splitBody, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨hs, fun _ h => nomatch h⟩
  | b :: bs, acc, cs, full, h, hs => by
    unfold splitBody at h
    split at h
    · rename_i f d hf hd
      split at h
      · rename_i hc
        have hb := (atomFact_iff bSem i σI σD hf).mp
          ((Bool.or_eq_true _ _ ▸ hc : _ ∨ _).elim (hk f) fun h => hs f (List.contains_iff_mem.mp h))
        rcases splitBody_covers bSem i hk σI σD bs acc h hs with h' | ⟨h1, h2⟩
        · exact .inl h'
        · exact .inr ⟨h1, List.forall_mem_cons.mpr ⟨hb, h2⟩⟩
      · obtain ⟨⟨cs', full'⟩, hsp, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        by_cases hb : atomHolds bSem i σI σD b
        · have hs' : satisfies i (f :: acc) :=
            List.forall_mem_cons.mpr ⟨(atomFact_iff bSem i σI σD hf).mpr hb, hs⟩
          rcases splitBody_covers bSem i hk σI σD bs _ hsp hs' with ⟨c, hc, hsat⟩ | ⟨h1, h2⟩
          · exact .inl ⟨c, List.mem_cons_of_mem _ hc, hsat⟩
          · exact .inr ⟨h1, List.forall_mem_cons.mpr ⟨hb, h2⟩⟩
        · exact .inl ⟨_, List.mem_cons_self .., List.forall_mem_cons.mpr
            ⟨(atomDenial_iff bSem i σI σD hd).mpr hb, hs⟩⟩
    · cases h

theorem mapM_atomFact_holds {dm : DatatypeMap} (bSem : BuiltinSemantics dm) (i : Interpretation dm)
    (σI : IRI → i.Object) (σD : IRI → i.Data) :
    ∀ {as : List SWRLAtom} {fs : List Axiom}, as.mapM atomFact = some fs →
      (∀ a ∈ as, atomHolds bSem i σI σD a) → satisfies i fs
  | [], fs, h, _ => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact fun _ h => nomatch h
  | a :: as, fs, h, ha => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨f, hf, fs', hfs, rfl⟩ := h
    exact List.forall_mem_cons.mpr ⟨(atomFact_iff bSem i σI σD hf).mpr (ha a (List.mem_cons_self ..)),
      mapM_atomFact_holds bSem i σI σD hfs fun a' h' => ha a' (List.mem_cons_of_mem _ h')⟩

/-- An interpretation of `acc` in which the ground instances hold meets one of their cases. -/
theorem splitInstances_covers {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (i : Interpretation dm) {known : Axiom → Bool} (hk : ∀ f, known f = true → axiomHolds i f) :
    ∀ (grs : List SWRLRule) (acc : List Axiom) {all : List Axiom} {cs : List (List Axiom)},
      splitInstances known acc grs = some (all, cs) → (∀ gr ∈ grs, GHolds bSem i gr) →
      satisfies i acc → satisfies i all ∨ ∃ c ∈ cs, satisfies i c
  | [], acc, all, cs, h, _, hs => by
    simp only [splitInstances, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl hs
  | gr :: grs, acc, all, cs, h, hg, hs => by
    unfold splitInstances at h
    split at h
    · rename_i cs1 full fs hb hh
      obtain ⟨⟨all', cs'⟩, hsp, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      let σI : IRI → i.Object := fun a => i.individuals (.named a)
      let σD : IRI → i.Data := fun _ => i.literalValue ⟨"", ""⟩
      rcases splitBody_covers bSem i hk σI σD _ _ hb hs with ⟨c, hc, hsat⟩ | ⟨h1, h2⟩
      · exact .inr ⟨c, List.mem_append_left _ hc, hsat⟩
      · have hh' := mapM_atomFact_holds bSem i σI σD hh (hg gr (List.mem_cons_self ..) σI σD h2)
        have hs' : satisfies i (fs.filter (fun h => !full.contains h) ++ full) := fun ax hax =>
          (List.mem_append.mp hax).elim (fun h => hh' ax (List.mem_filter.mp h).1) (h1 ax)
        rcases splitInstances_covers bSem i hk grs _ hsp
          (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) hs' with h | ⟨c, hc, hsat⟩
        · exact .inl h
        · exact .inr ⟨c, List.mem_append_right _ hc, hsat⟩
    · cases h

theorem modelProbe_refuted {cur : Ontology} (h : modelProbe cur = .refuted) :
    ¬ Satisfiable realDatatypeMap cur := by
  unfold modelProbe at h
  split at h
  · cases h
  rename_i hrf
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hrf
  have hslow : (if Classification.fastConsistencyCheck cur == some false then ModelProbe.refuted
      else .unknown) = .refuted → ¬ Satisfiable realDatatypeMap cur := by
    intro h
    split at h
    · rename_i hf
      have := Classification.fastConsistencyCheck_sound
        (by simp [Ontology.realFreeUnfolded, hrf]) (beq_iff_eq.mp hf)
      simpa using this
    · cases h
  dsimp only at h
  split at h
  · cases h
  rename_i defs p hn
  split at h
  · exact hslow h
  split at h
  · exact hslow h
  split at h
  · exact hslow h
  rename_i hchk
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hchk
  have hc := SROIQD.checkEvidence_sound hchk.2
  split at h
  · simp only [SROIQD.evidenceClaim, SROIQD.Evidence.isModel, Bool.false_eq_true,
      ↓reduceIte] at hc
    exact fun hs => hc ((problemSat_iff hn).mpr ((satisfiable_real_iff hrf).mpr hs))
  · cases h

theorem modelProbe_realFree {cur : Ontology} (h : modelProbe cur ≠ .unknown) :
    cur.realFree = true := by
  unfold modelProbe at h
  split at h
  · exact absurd rfl h
  · rename_i hrf; simpa using hrf

/-- A model found for `cur` satisfies it, and the rules when none is violated. -/
theorem modelProbe_model {cur : Ontology} {N : List IRI} {rules : List SWRLRule} {b : Nat}
    {m : SROIQDModel} (h : modelProbe cur = .model m)
    (hv : findViolatedGroundRules m N rules b = some []) :
    cur.realFree = true ∧ ModelWitness cur N rules m := by
  have hrf : cur.realFree = true := modelProbe_realFree (by rw [h]; simp)
  unfold modelProbe at h
  have hslow : ∀ m, (if Classification.fastConsistencyCheck cur == some false
      then ModelProbe.refuted else .unknown) ≠ .model m := by intro m; split <;> simp
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  rename_i defs p hn
  split at h
  · exact absurd h (hslow m)
  split at h
  · exact absurd h (hslow m)
  split at h
  · exact absurd h (hslow m)
  rename_i hchk
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hchk
  split at h
  · cases h
  cases h
  obtain ⟨hlit, hbi, hsat⟩ := Normalize.normalizeWithDefs_satisfies_bwd hn _
    (checkModel_models hchk.2)
  exact ⟨hrf, defs, hlit, hbi, hsat, findViolatedGroundRules_sound hv defs hlit hbi⟩

theorem openProbe_refuted {cur : Ontology} {N : List IRI} {rules : List SWRLRule} {b : Nat}
    {rs : List DataRange} (h : openProbe rs cur N rules b = .refuted) :
    ¬ Satisfiable realDatatypeMap cur := by
  unfold openProbe at h
  split at h
  · cases h
  · rename_i hp; exact modelProbe_refuted hp
  · split at h <;> cases h

theorem openProbe_model {cur : Ontology} {N : List IRI} {rules : List SWRLRule} {b : Nat}
    {m : SROIQDModel} {rs : List DataRange} (h : openProbe rs cur N rules b = .model m) :
    cur.realFree = true ∧ ModelWitness cur N rules m := by
  unfold openProbe at h
  split at h
  · cases h
  · cases h
  rename_i hp
  split at h
  · rename_i hv; cases h; exact modelProbe_model hp hv
  · cases h
  · cases h

/-- Violated instances hold wherever the rules do. -/
theorem openProbe_violated {cur : Ontology} {N : List IRI} {rules grs : List SWRLRule} {b : Nat}
    {rs : List DataRange} (h : openProbe rs cur N rules b = .violated grs) {i : Interpretation realDatatypeMap}
    (hr : ∀ r ∈ rules, satisfiesDLSafeRule realBuiltinSem N i r) :
    ∀ gr ∈ grs, GHolds realBuiltinSem i gr := by
  unfold openProbe at h
  split at h
  · cases h
  · cases h
  split at h
  · cases h
  · rename_i hv
    simp only [OpenProbe.violated.injEq] at h
    subst h
    intro gr hgr
    rcases List.mem_append.mp hgr with hgr | hgr
    · split at hgr
      · exact mem_openLemmas_holds hgr hr
      · cases hgr
    obtain ⟨r, hrm, env, henv, hvi⟩ := mem_findViolatedGroundRules hv hgr
    have hg1 : GHolds realBuiltinSem i (groundInstance r env) :=
      groundInstance_gHolds realBuiltinSem (hr r hrm) (filteredVarAssignments_bound henv)
    rcases hvi with rfl | ⟨envD, grs0, hbody, hbuild, hmem⟩
    · exact hg1
    · exact DataModelCheck.buildViolatedDataRules_sound hbody hbuild hmem i hg1
  · cases h

theorem openSearch_sat {known : Axiom → Bool} {alone : Bool} {rs : List DataRange} {o : Ontology} {N : List IRI} {rules : List SWRLRule} {b : Nat} :
    ∀ (n : Nat) (closed : Bool) (cs : List (List Axiom)) {c : List Axiom} {m : SROIQDModel},
      openSearch known alone rs o N rules b n closed cs = .sat c m →
      Ontology.realFree (c ++ o) = true ∧ ModelWitness (c ++ o) N rules m
  | n, closed, [], c, m, h => by
    unfold openSearch at h; split at h <;> cases h
  | 0, _, _ :: _, c, m, h => by simp [openSearch] at h
  | n + 1, closed, c0 :: cs, c, m, h => by
    unfold openSearch at h
    split at h
    · rename_i hp
      simp only [OpenResult.sat.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact openProbe_model hp
    · exact openSearch_sat n _ _ h
    · split at h
      · exact openSearch_sat n _ _ h
      · exact openSearch_sat n _ _ h
    · exact openSearch_sat n _ _ h

theorem openSearch_unsat {known : Axiom → Bool} {alone : Bool} {rs : List DataRange} {o : Ontology}
    {N : List IRI} {rules : List SWRLRule} {b : Nat} (hk : ∀ f, known f = true → f ∈ o) :
    ∀ (n : Nat) (closed : Bool) (cs : List (List Axiom)),
      openSearch known alone rs o N rules b n closed cs = .unsat →
      closed = true ∧ ∀ i : Interpretation realDatatypeMap, satisfies i o →
        (∀ r ∈ rules, satisfiesDLSafeRule realBuiltinSem N i r) → ∀ c ∈ cs, ¬ satisfies i c
  | n, closed, [], h => by
    unfold openSearch at h
    split at h
    · rename_i hc; exact ⟨hc, fun _ _ _ _ h => nomatch h⟩
    · cases h
  | 0, _, _ :: _, h => by simp [openSearch] at h
  | n + 1, closed, c0 :: cs, h => by
    unfold openSearch at h
    split at h
    · cases h
    · rename_i hp
      obtain ⟨h1, h2⟩ := openSearch_unsat hk n _ _ h
      refine ⟨h1, fun i ho hr => List.forall_mem_cons.mpr ⟨fun hc => ?_, h2 i ho hr⟩⟩
      refine openProbe_refuted hp ⟨i, fun d l => i.individuals (.anonymous d l), ?_⟩
      rw [Interpretation.withAnonymous_self']
      exact fun ax hax => (List.mem_append.mp hax).elim (hc ax) (ho ax)
    · rename_i grs hp
      split at h
      · rename_i all cs' hsp
        obtain ⟨h1, h2⟩ := openSearch_unsat hk n _ _ h
        refine ⟨h1, fun i ho hr => List.forall_mem_cons.mpr ⟨fun hc => ?_, fun c hcm =>
          h2 i ho hr c (List.mem_append_right _ hcm)⟩⟩
        rcases splitInstances_covers realBuiltinSem i (fun f hf => ho f (hk f hf)) _ c0 hsp
          (fun gr hg => openProbe_violated hp hr gr (forcedFirst_subset gr hg)) hc
          with h' | ⟨c, hcm, h'⟩
        · exact h2 i ho hr _ (by simp) h'
        · exact h2 i ho hr c (by simp [hcm]) h'
      · exact absurd (openSearch_unsat hk n _ _ h).1 (by simp)
    · exact absurd (openSearch_unsat hk n _ _ h).1 (by simp)

end Sabrina.OWL2.SWRL
