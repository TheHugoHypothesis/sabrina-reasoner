import Sabrina.Services.Rules.SWRLReduction.OpenLemmas

/-!
# Exact case search for DL-safe rules over data values nobody asserted

`decideWithSWRLDataCegar?` adds the encoding of a violated rule instance to the ontology. An
instance over unconnected individuals (two ages compared, say) has no encoding without
`owl:topObjectProperty`, on which the model finder gives up. `openSearch` splits on the instance
instead. In every model of the rules an instance `b₁ ∧ … ∧ bₖ → h` meets one of the cases

* `b₁, …, bₖ, h`, or
* `b₁, …, bᵢ₋₁, ¬bᵢ` for some `i`,

and each literal over named individuals is one assertion axiom (`atomFact`, `atomDenial`). So the
search only ever adds assertions. The first case is tried first: it pins the data values the model
chose and fires the rule, so it behaves as a chase.

A model that satisfies every rule instance answers `sat`; when every case is refuted, the answer is
`unsat`. `openSearch_sat` and `openSearch_unsat` prove both for the official semantics, without
`concreteGroundingExact`.
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

/-! ## 1. Ground literals as assertions -/

/-- The axiom that states a ground atom. -/
def atomFact : SWRLAtom → Option Axiom
  | .classAtom c (.ind x) => some (.classAssertion c x)
  | .objectPropertyAtom r (.ind x) (.ind y) => some (.objectAssertion r x y)
  | .dataPropertyAtom p (.ind x) (.lit l) => some (.dataAssertion p x l)
  | .sameIndividualAtom (.ind x) (.ind y) => some (.sameIndividuals [x, y])
  | .differentIndividualsAtom (.ind x) (.ind y) => some (.differentIndividuals [x, y])
  | _ => none

/-- The axiom that denies a ground atom. -/
def atomDenial : SWRLAtom → Option Axiom
  | .classAtom c (.ind x) => some (.classAssertion (.complement c) x)
  | .objectPropertyAtom r (.ind x) (.ind y) => some (.negativeObjectAssertion r x y)
  | .dataPropertyAtom p (.ind x) (.lit l) => some (.negativeDataAssertion p x l)
  | .sameIndividualAtom (.ind x) (.ind y) => some (.differentIndividuals [x, y])
  | .differentIndividualsAtom (.ind x) (.ind y) => some (.sameIndividuals [x, y])
  | _ => none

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

/-! ## 2. The cases of a list of ground instances -/

/-- Split on the body `bs`: the cases that deny a literal, and `acc` with every literal added.
    Literals already in `acc` are skipped. -/
def splitBody (acc : List Axiom) : List SWRLAtom → Option (List (List Axiom) × List Axiom)
  | [] => some ([], acc)
  | b :: bs =>
    match atomFact b, atomDenial b with
    | some f, some d =>
      if acc.contains f then splitBody acc bs
      else (splitBody (f :: acc) bs).map fun (cs, full) => ((d :: acc) :: cs, full)
    | _, _ => none

/-- The cases of the ground instances `grs`, the one in which all fire first. -/
def splitInstances (acc : List Axiom) : List SWRLRule → Option (List Axiom × List (List Axiom))
  | [] => some (acc, [])
  | gr :: grs =>
    match splitBody acc gr.body, gr.head.mapM atomFact with
    | some (cs, full), some hs =>
      (splitInstances (hs.filter (fun h => !full.contains h) ++ full) grs).map fun (all, cs') =>
        (all, cs ++ cs')
    | _, _ => none

theorem splitBody_covers {dm : DatatypeMap} (bSem : BuiltinSemantics dm) (i : Interpretation dm)
    (σI : IRI → i.Object) (σD : IRI → i.Data) :
    ∀ (bs : List SWRLAtom) (acc : List Axiom) {cs : List (List Axiom)} {full : List Axiom},
      splitBody acc bs = some (cs, full) → satisfies i acc →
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
        have hb := (atomFact_iff bSem i σI σD hf).mp (hs f (List.contains_iff_mem.mp hc))
        rcases splitBody_covers bSem i σI σD bs acc h hs with h' | ⟨h1, h2⟩
        · exact .inl h'
        · exact .inr ⟨h1, List.forall_mem_cons.mpr ⟨hb, h2⟩⟩
      · obtain ⟨⟨cs', full'⟩, hsp, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        by_cases hb : atomHolds bSem i σI σD b
        · have hs' : satisfies i (f :: acc) :=
            List.forall_mem_cons.mpr ⟨(atomFact_iff bSem i σI σD hf).mpr hb, hs⟩
          rcases splitBody_covers bSem i σI σD bs _ hsp hs' with ⟨c, hc, hsat⟩ | ⟨h1, h2⟩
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
    (i : Interpretation dm) :
    ∀ (grs : List SWRLRule) (acc : List Axiom) {all : List Axiom} {cs : List (List Axiom)},
      splitInstances acc grs = some (all, cs) → (∀ gr ∈ grs, GHolds bSem i gr) →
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
      rcases splitBody_covers bSem i σI σD _ _ hb hs with ⟨c, hc, hsat⟩ | ⟨h1, h2⟩
      · exact .inr ⟨c, List.mem_append_left _ hc, hsat⟩
      · have hh' := mapM_atomFact_holds bSem i σI σD hh (hg gr (List.mem_cons_self ..) σI σD h2)
        have hs' : satisfies i (fs.filter (fun h => !full.contains h) ++ full) := fun ax hax =>
          (List.mem_append.mp hax).elim (fun h => hh' ax (List.mem_filter.mp h).1) (h1 ax)
        rcases splitInstances_covers bSem i grs _ hsp
          (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) hs' with h | ⟨c, hc, hsat⟩
        · exact .inl h
        · exact .inr ⟨c, List.mem_append_right _ hc, hsat⟩
    · cases h

/-! ## 3. One step: a verified model, a refutation, or violated instances -/

inductive OpenProbe where
  | model (m : SROIQDModel)
  | refuted
  | violated (grs : List SWRLRule)
  | unknown

/-- Above this many violated instances only the instances are returned, without range lemmas. -/
def lemmaCap : Nat := 64

/-- Look for a finite model of `cur` and check every instance of `rules` in it. Violated instances
    come after their range lemmas over `rs`, so that a case is refuted for a whole range first. -/
def openProbe (rs : List DataRange) (cur : Ontology) (N : List IRI) (rules : List SWRLRule)
    (maxBatch : Nat) : OpenProbe :=
  if !cur.realFree then .unknown else
  let slow := fun (_ : Unit) =>
    if Classification.fastConsistencyCheck cur == some false then OpenProbe.refuted else .unknown
  match Normalize.normalizeWithDefs cur with
  | none => .unknown
  | some (_, p) =>
    if problemHasRealOrBuiltIn p then slow () else
    let limits := SROIQD.Limits.forProblem p
    match SROIQD.propose p limits with
    | none => slow ()
    | some ev =>
      if !(p.checkSimple && SROIQD.checkEvidence p limits.worlds ev) then slow () else
      match ev with
      | .refutation _ _ => .refuted
      | .model m =>
        match findViolatedGroundRules m N rules maxBatch with
        | some [] => .model m
        | some grs =>
          .violated ((if grs.length ≤ lemmaCap then openLemmas m rs N rules else []) ++ grs)
        | none => .unknown

/-- What a verified model shows: `cur` and the rules hold in it, for some reading of the defined
    datatypes. -/
def ModelWitness (cur : Ontology) (N : List IRI) (rules : List SWRLRule) (m : SROIQDModel) : Prop :=
  ∃ (defs : Normalize.DatatypeDefs) (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none),
    satisfies (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) cur ∧
    ∀ r ∈ rules, satisfiesDLSafeRule stdBuiltinSem N
      (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) r

theorem slow_refuted {cur : Ontology} (hrf : cur.realFree = true)
    (h : (if Classification.fastConsistencyCheck cur == some false then OpenProbe.refuted
      else .unknown) = .refuted) : ¬ Satisfiable realDatatypeMap cur := by
  split at h
  · rename_i hf
    have := Classification.fastConsistencyCheck_sound
      (by simp [Ontology.realFreeUnfolded, hrf]) (beq_iff_eq.mp hf)
    simpa using this
  · cases h

theorem openProbe_refuted {cur : Ontology} {N : List IRI} {rules : List SWRLRule} {b : Nat}
    {rs : List DataRange} (h : openProbe rs cur N rules b = .refuted) : ¬ Satisfiable realDatatypeMap cur := by
  unfold openProbe at h
  split at h
  · cases h
  rename_i hrf
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hrf
  dsimp only at h
  split at h
  · cases h
  rename_i defs p hn
  split at h
  · exact slow_refuted hrf h
  split at h
  · exact slow_refuted hrf h
  split at h
  · exact slow_refuted hrf h
  rename_i hchk
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hchk
  have hc := SROIQD.checkEvidence_sound hchk.2
  split at h
  · simp only [SROIQD.evidenceClaim, SROIQD.Evidence.isModel, Bool.false_eq_true,
      ↓reduceIte] at hc
    exact fun hs => hc ((problemSat_iff hn).mpr ((satisfiable_real_iff hrf).mpr hs))
  · split at h <;> cases h

theorem openProbe_model {cur : Ontology} {N : List IRI} {rules : List SWRLRule} {b : Nat}
    {m : SROIQDModel} {rs : List DataRange} (h : openProbe rs cur N rules b = .model m) :
    cur.realFree = true ∧ ModelWitness cur N rules m := by
  unfold openProbe at h
  split at h
  · cases h
  rename_i hrf
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hrf
  dsimp only at h
  have hslow : ∀ m, (if Classification.fastConsistencyCheck cur == some false
      then OpenProbe.refuted else .unknown) ≠ .model m := by intro m; split <;> simp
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
  split at h
  · rename_i hv
    simp only [OpenProbe.model.injEq] at h
    subst h
    obtain ⟨hlit, hbi, hsat⟩ := Normalize.normalizeWithDefs_satisfies_bwd hn _
      (checkModel_models hchk.2)
    exact ⟨hrf, defs, hlit, hbi, hsat, findViolatedGroundRules_sound hv defs hlit hbi⟩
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
  dsimp only at h
  have hslow : ∀ m, (if Classification.fastConsistencyCheck cur == some false
      then OpenProbe.refuted else .unknown) ≠ .violated m := by intro m; split <;> simp
  split at h
  · cases h
  split at h
  · exact absurd h (hslow _)
  split at h
  · exact absurd h (hslow _)
  split at h
  · exact absurd h (hslow _)
  split at h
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

/-! ## 4. The search -/

inductive OpenResult where
  /-- A model of the ontology, the case it was found in, and the rules. -/
  | sat (case : List Axiom) (m : SROIQDModel)
  | unsat
  | unknown

/-- Search the open cases depth first, for at most `n` steps. `closed`: every case left behind was
    refuted. -/
def openSearch (rs : List DataRange) (o : Ontology) (N : List IRI) (rules : List SWRLRule) (maxBatch : Nat) :
    Nat → Bool → List (List Axiom) → OpenResult
  | _, closed, [] => if closed then .unsat else .unknown
  | 0, _, _ :: _ => .unknown
  | n + 1, closed, c :: cs =>
    match openProbe rs (c ++ o) N rules maxBatch with
    | .model m => .sat c m
    | .refuted => openSearch rs o N rules maxBatch n closed cs
    | .violated grs =>
      match splitInstances c grs with
      | some (all, cs') => openSearch rs o N rules maxBatch n closed (all :: cs' ++ cs)
      | none => openSearch rs o N rules maxBatch n false cs
    | .unknown => openSearch rs o N rules maxBatch n false cs

theorem openSearch_sat {rs : List DataRange} {o : Ontology} {N : List IRI} {rules : List SWRLRule} {b : Nat} :
    ∀ (n : Nat) (closed : Bool) (cs : List (List Axiom)) {c : List Axiom} {m : SROIQDModel},
      openSearch rs o N rules b n closed cs = .sat c m →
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

theorem openSearch_unsat {rs : List DataRange} {o : Ontology} {N : List IRI} {rules : List SWRLRule} {b : Nat} :
    ∀ (n : Nat) (closed : Bool) (cs : List (List Axiom)),
      openSearch rs o N rules b n closed cs = .unsat →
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
      obtain ⟨h1, h2⟩ := openSearch_unsat n _ _ h
      refine ⟨h1, fun i ho hr => List.forall_mem_cons.mpr ⟨fun hc => ?_, h2 i ho hr⟩⟩
      refine openProbe_refuted hp ⟨i, fun d l => i.individuals (.anonymous d l), ?_⟩
      rw [Interpretation.withAnonymous_self']
      exact fun ax hax => (List.mem_append.mp hax).elim (hc ax) (ho ax)
    · rename_i grs hp
      split at h
      · rename_i all cs' hsp
        obtain ⟨h1, h2⟩ := openSearch_unsat n _ _ h
        refine ⟨h1, fun i ho hr => List.forall_mem_cons.mpr ⟨fun hc => ?_, fun c hcm =>
          h2 i ho hr c (List.mem_append_right _ hcm)⟩⟩
        rcases splitInstances_covers realBuiltinSem i grs c0 hsp (openProbe_violated hp hr) hc
          with h' | ⟨c, hcm, h'⟩
        · exact h2 i ho hr _ (by simp) h'
        · exact h2 i ho hr c (by simp [hcm]) h'
      · exact absurd (openSearch_unsat n _ _ h).1 (by simp)
    · exact absurd (openSearch_unsat n _ _ h).1 (by simp)

/-! ## 5. The decision -/

/-- Decide `o` with DL-safe `rules` by the case search. -/
def openDecide (o : Ontology) (N : List IRI) (rules : List SWRLRule) (steps : Nat := 4096)
    (maxBatch : Nat := 4096) : OpenResult :=
  if !(o.realFree && rulesRealSafeBuiltins rules) then .unknown
  else openSearch (ontologyRanges o) o N rules maxBatch steps true [[]]

theorem openDecide_sat {o : Ontology} {N : List IRI} {rules : List SWRLRule} {n b : Nat}
    {c : List Axiom} {m : SROIQDModel} (h : openDecide o N rules n b = .sat c m) :
    o.realFree = true ∧ rulesRealSafeBuiltins rules = true ∧ ModelWitness o N rules m := by
  unfold openDecide at h
  split at h
  · cases h
  rename_i hg
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hg
  obtain ⟨-, defs, hlit, hbi, hs, hr⟩ := openSearch_sat _ _ _ h
  exact ⟨hg.1, hg.2, defs, hlit, hbi, fun ax hax => hs ax (List.mem_append_right _ hax), hr⟩

/-- **The case search is exact under the official semantics**: `sat`. -/
theorem openDecide_sat_sound {o : Ontology} {N : List IRI} {rules : List SWRLRule} {n b : Nat}
    {c : List Axiom} {m : SROIQDModel} (h : openDecide o N rules n b = .sat c m) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  obtain ⟨hrf, hsafe, defs, hlit, hbi, hs, hr⟩ := openDecide_sat h
  exact (satisfiableWithRules_real_iff_builtins N hrf hsafe).mp
    ⟨_, fun d l => Interpretation.individuals _ (.anonymous d l),
      by rw [Interpretation.withAnonymous_self']; exact hs,
      by rw [Interpretation.withAnonymous_self']; exact hr⟩

/-- **The case search is exact under the official semantics**: `unsat`. -/
theorem openDecide_unsat_sound {o : Ontology} {N : List IRI} {rules : List SWRLRule} {n b : Nat}
    (h : openDecide o N rules n b = .unsat) :
    ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  unfold openDecide at h
  split at h
  · cases h
  rintro ⟨i, assign, hs, hr⟩
  exact (openSearch_unsat _ _ _ h).2 (i.withAnonymous assign) hs hr []
    (List.mem_singleton_self _) (fun _ h => nomatch h)

/-- Decide `o` with DL-safe `rules` where rules may read data values that are not asserted: the
    case search, then the CEGAR check that encodes violated instances. -/
def decideOpenRules? (o : Ontology) (N : List IRI) (rules : List SWRLRule) :
    Except String (Option Bool × Option FastWitness) :=
  match (if rules.isEmpty then .unknown else openDecide o N rules) with
  | .sat _ _ => .ok (some true, none)
  | .unsat => .ok (some false, none)
  | .unknown => decideWithSWRLDataCegar? o N rules

theorem decideOpenRules_sound {o : Ontology} {N : List IRI} {rules : List SWRLRule} {b : Bool}
    {w : Option FastWitness} (ho : o.realFree = true) (hr : rulesRealSafeBuiltins rules = true)
    (h : decideOpenRules? o N rules = .ok (some b, w)) :
    b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  unfold decideOpenRules? at h
  split at h
  · rename_i hd
    split at hd
    · cases hd
    cases h
    simpa using openDecide_sat_sound hd
  · rename_i hd
    split at hd
    · cases hd
    cases h
    simpa using openDecide_unsat_sound hd
  · exact decideWithSWRLDataCegar_sound ho hr h

end Sabrina.OWL2.SWRL
