import Sabrina.Services.Rules.SWRLReduction.SymSearch
import Proofs.Services.Rules.SWRLReduction.DataTheory
import Proofs.Semantics.Rules.DataRelabel

/-! Proofs about `Sabrina.Services.Rules.SWRLReduction.SymSearch`. -/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination

variable {i : Interpretation datatypeMap} {θ : IRI → i.Data}

theorem atomHolds_mapArgs {dm : DatatypeMap} (bSem : BuiltinSemantics dm) {j : Interpretation dm}
    {σI : IRI → j.Object} {σ σ' : IRI → j.Data} {f : DArg → DArg}
    (h : ∀ t, evalDArg j σ (f t) = evalDArg j σ' t) (a : SWRLAtom) :
    atomHolds bSem j σI σ (mapArgs f a) ↔ atomHolds bSem j σI σ' a := by
  have hm : ∀ ts : List DArg, (ts.map f).map (evalDArg j σ) = ts.map (evalDArg j σ') := fun ts => by
    rw [List.map_map]; exact List.map_congr_left fun t _ => h t
  cases a <;> simp only [mapArgs, atomHolds, h, hm]

theorem Fact.map_holds {θ' : IRI → i.Data} {f : DArg → DArg}
    (h : ∀ t, evalDArg i θ (f t) = evalDArg i θ' t) (g : Fact) :
    (g.map f).Holds i θ ↔ g.Holds i θ' := by
  have hm : ∀ ts : List DArg, (ts.map f).map (evalDArg i θ) = ts.map (evalDArg i θ') := fun ts => by
    rw [List.map_map]; exact List.map_congr_left fun t _ => h t
  cases g with
  | pos a => exact atomHolds_mapArgs _ h a
  | neg a => exact not_congr (atomHolds_mapArgs _ h a)
  | only p x rs ts =>
    refine forall_congr' fun y => imp_congr Iff.rfl (imp_congr Iff.rfl ⟨?_, ?_⟩)
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      exact ⟨t', ht', h t'⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨f t, List.mem_map.mpr ⟨t, ht, rfl⟩, (h t).symm⟩
  | undef b ts => simp only [Fact.map, Fact.Holds, hm]
  | num t b => simp only [Fact.map, Fact.Holds, h]

/-- Facts depend on their own variables only. -/
theorem Fact.holds_congr {θ' : IRI → i.Data} {g : Fact} (h : ∀ v ∈ g.vars, θ v = θ' v) :
    g.Holds i θ ↔ g.Holds i θ' := by
  have ht : ∀ t ∈ g.args, evalDArg i θ t = evalDArg i θ' t := fun t ht => by
    cases t with
    | lit _ => rfl
    | var v => exact h v (List.mem_flatMap.mpr ⟨_, ht, List.mem_singleton_self v⟩)
  have hm : ∀ ts : List DArg, (∀ t ∈ ts, evalDArg i θ t = evalDArg i θ' t) →
      ts.map (evalDArg i θ) = ts.map (evalDArg i θ') := fun ts h => List.map_congr_left h
  have hatom : ∀ a : SWRLAtom, (∀ t ∈ (Fact.pos a).args, evalDArg i θ t = evalDArg i θ' t) →
      (atomHolds stdBuiltinSem i (baseI i) θ a ↔ atomHolds stdBuiltinSem i (baseI i) θ' a) := by
    intro a h
    cases a with
    | dataRangeAtom r t => simp only [atomHolds, h t (List.mem_singleton_self t)]
    | dataPropertyAtom p x t => simp only [atomHolds, h t (List.mem_singleton_self t)]
    | builtinAtom b ts => simp only [atomHolds, hm ts h]
    | _ => exact Iff.rfl
  cases g with
  | pos a => exact hatom a ht
  | neg a => exact not_congr (hatom a fun t h' => ht t (by cases a <;> exact h'))
  | only p x rs ts =>
    refine forall_congr' fun y => imp_congr Iff.rfl (imp_congr Iff.rfl (exists_congr fun t => ?_))
    exact and_congr_right fun hm => by rw [ht t hm]
  | undef b ts => simp only [Fact.Holds, hm ts ht]
  | num t b => simp only [Fact.Holds, ht t (List.mem_singleton_self t)]

theorem eqAtom_holds {dm : DatatypeMap} {j : Interpretation datatypeMap} {σI : IRI → j.Object}
    {σ : IRI → j.Data} {x y : DArg} (_ : dm = datatypeMap := by rfl) :
    atomHolds stdBuiltinSem j σI σ (eqAtom x y) ↔ evalDArg j σ x = evalDArg j σ y := Iff.rfl

theorem solvedVar_spec {f : Fact} {v : IRI} {t : DArg} (h : solvedVar f = some (v, t))
    (hf : f.Holds i θ) : θ v = evalDArg i θ t := by
  unfold solvedVar at h
  split at h
  · split at h
    · rename_i hb; subst hb
      split at h
      · split at h
        · cases h
        · cases h; exact hf
      · cases h; exact hf.symm
      · cases h
    · split at h
      · split at h
        · cases h
        rename_i hb _ v' ins hp
        simp only [Bool.not_eq_true] at hp
        obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨vs, hvs, hl⟩ := Option.bind_eq_some_iff.mp hl
        obtain ⟨out, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
        cases he
        obtain ⟨ws, hws, hr⟩ := builtin_values hb (fun he => by
          subst he; exact absurd hp (by decide)) hf
        cases ws with
        | nil => cases hws
        | cons w ws =>
          have ho' := (evalBuiltinRel_output_iff hp).mp hr
          injection hws with h1 h2
          have hvs' : ws = vs := by
            have h2 := h2.symm.trans (litVals_spec (i := i) (θ := θ) hvs)
            exact (List.map_inj_right fun _ _ h => i.embedValue_injective h).mp h2
          rw [hvs', ho] at ho'
          cases ho'
          show evalDArg i θ (.var _) = _
          rw [h1]
          exact (i.lexicalAgreement l _ (DataModelCheck.decodeLiteral_of_valueToLiteralChecked? hl)).symm
      · cases h
  · cases h
    obtain ⟨l', hl, he⟩ := hf
    rw [List.mem_singleton.mp hl] at he
    exact he.symm
  · cases h

theorem substArg_eval {v : IRI} {t : DArg} (h : θ v = evalDArg i θ t) (a : DArg) :
    evalDArg i θ (substArg v t a) = evalDArg i θ a := by
  cases a with
  | lit _ => rfl
  | var w =>
    show evalDArg i θ (if w = v then t else .var w) = _
    split
    · rename_i hw; subst hw; exact h.symm
    · rfl

theorem factCases_covers {fs : List Fact} (hfs : ∀ f ∈ fs, f.Holds i θ) {f : Fact}
    {css : List (List Fact)} (h : factCases fs f = some css) (hf : f.Holds i θ) :
    ∃ c ∈ css, ∀ g ∈ c, g.Holds i θ := by
  unfold factCases at h
  split at h
  · cases h
    exact ⟨_, List.mem_singleton_self _, fun g hg => by rw [List.mem_singleton.mp hg]; exact hf⟩
  · cases h
    exact ⟨_, List.mem_singleton_self _, fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hf.1
      · rw [List.mem_singleton.mp hg]; exact hf.2⟩
  · cases h
    rcases hf with hf | hf
    · exact ⟨_, List.mem_cons_self .., fun g hg => by rw [List.mem_singleton.mp hg]; exact hf⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        fun g hg => by rw [List.mem_singleton.mp hg]; exact hf⟩
  · cases h
    exact ⟨_, List.mem_singleton_self _, fun g hg => by
      rw [List.mem_singleton.mp hg]; exact Classical.not_not.mp hf⟩
  · cases h
    rcases Classical.not_and_iff_not_or_not.mp hf with hf | hf
    · exact ⟨_, List.mem_cons_self .., fun g hg => by rw [List.mem_singleton.mp hg]; exact hf⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        fun g hg => by rw [List.mem_singleton.mp hg]; exact hf⟩
  · cases h
    exact ⟨_, List.mem_singleton_self _, fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hg
      · exact fun h => hf (.inl h)
      · rw [List.mem_singleton.mp hg]; exact fun h => hf (.inr h)⟩
  · obtain ⟨g, hg, hgs⟩ := List.exists_of_findSome?_eq_some h
    split at hgs
    · split at hgs
      · rename_i hc
        obtain ⟨rfl, rfl, -, hrs, -⟩ := hc
        cases hgs
        obtain ⟨s, hs, he⟩ := hfs _ hg _ hf fun r hr =>
          hfs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hrs r hr))
        exact ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hg
          · exact hf
          · rw [List.mem_singleton.mp hg]; exact he⟩
      · cases hgs
    · cases hgs
  · cases h

theorem exceptRange_holds {ls : List Literal} {y : i.Data} : ∀ (rs : List DataRange),
    ((∀ r ∈ rs, dataHolds i y r) → ∃ l ∈ ls, i.literalValue l = y) →
      dataHolds i y (exceptRange ls rs)
  | [], h => by
    obtain ⟨l, hl, he⟩ := h fun _ h => nomatch h
    unfold exceptRange
    split
    · rename_i h0; rw [List.isEmpty_iff.mp h0] at hl; cases hl
    · exact ⟨l, hl, he⟩
  | r :: rs, h => by
    by_cases hr : dataHolds i y r
    · exact .inr (exceptRange_holds rs fun hrs => h (List.forall_mem_cons.mpr ⟨hr, hrs⟩))
    · exact .inl hr

theorem conc_eval {μ : List (IRI × Literal)} (h : Reads i θ μ) (t : DArg) :
    evalDArg i θ (conc μ t) = evalDArg i θ t := by
  cases t with
  | lit _ => rfl
  | var v =>
    unfold conc
    dsimp only
    split
    · rename_i l hl; exact (h v l hl).symm
    · rfl

theorem litOf_eval {μ : List (IRI × Literal)} (h : Reads i θ μ) {t : DArg} {l : Literal}
    (hl : litOf μ t = some l) : evalDArg i θ t = i.literalValue l := by
  unfold litOf at hl
  split at hl
  · rename_i l' hc; cases hl
    rw [← conc_eval h t, hc]; rfl
  · cases hl

theorem litsOf_mem {μ : List (IRI × Literal)} : ∀ {ts : List DArg} {ls : List Literal},
    ts.mapM (litOf μ) = some ls → ∀ t ∈ ts, ∃ l ∈ ls, litOf μ t = some l
  | [], _, _, _, ht => nomatch ht
  | t :: ts, ls, h, s, hs => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨l, hl, ls', hls, rfl⟩ := h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨l, List.mem_cons_self .., hl⟩
    · obtain ⟨l', hl', he⟩ := litsOf_mem hls s hs
      exact ⟨l', List.mem_cons_of_mem _ hl', he⟩

theorem factAxiom_holds {μ : List (IRI × Literal)} (h : Reads i θ μ) {f : Fact} {ax : Axiom}
    (hax : factAxiom μ f = some ax) (hf : f.Holds i θ) : axiomHolds i ax := by
  cases f with
  | pos a =>
    exact (atomFact_iff stdBuiltinSem i (baseI i) θ hax).mpr
      ((atomHolds_mapArgs _ (conc_eval h) a).mpr hf)
  | neg a =>
    exact (atomDenial_iff stdBuiltinSem i (baseI i) θ hax).mpr
      (fun h' => hf ((atomHolds_mapArgs _ (conc_eval h) a).mp h'))
  | only p x rs ts =>
    obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp hax
    intro y hy
    refine exceptRange_holds rs fun hrs => ?_
    obtain ⟨t, ht, rfl⟩ := hf y hy hrs
    obtain ⟨l, hl, he⟩ := litsOf_mem hls t ht
    exact ⟨l, hl, (litOf_eval h he).symm⟩
  | undef _ _ => cases hax
  | num _ _ => cases hax

theorem stdBuiltinSem_relabel (i : Interpretation datatypeMap) (π : i.Data → i.Data) (b : IRI)
    (xs : List i.Data) : stdBuiltinSem (i.relabelData π) b xs ↔ stdBuiltinSem i b xs := by
  unfold stdBuiltinSem
  rcases xs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> split <;> try exact Iff.rfl
  all_goals split <;> exact Iff.rfl

/-- Swap the value of one more variable for its literal. -/
theorem swap_one {o : Ontology} {F : List Fact} {A : List DataRange} {T : List DArg} {V : List IRI}
    {m : IRI → Literal} (hc : Covers o F A T V) {done : List IRI} (hd : ∀ w ∈ done, w ∈ V)
    {v : IRI} (hv : v ∈ V) {i : Interpretation datatypeMap} {θ : IRI → i.Data}
    (h : SwapState o F A T V m done i θ) :
    ∃ (j : Interpretation datatypeMap) (θ' : IRI → j.Data), SwapState o F A T V m (v :: done) j θ' := by
  let e := i.literalValue (m v)
  let π := swapData (θ v) e
  have hπ : ∀ z, π (π z) = z := swapData_invol _ _
  have hinv : ∀ t ∈ A, DataInvariant i π t := fun t ht => dataInvariant_swap i (h.type.rng v hv t ht)
  have hlit : ∀ l, .lit l ∈ T → DataInvariant i π (.oneOf [l]) := fun l hl => by
    refine dataInvariant_swap i ?_
    have := h.type.eqs v hv _ hl
    have one : ∀ y, dataHolds i y (.oneOf [l]) ↔ y = i.literalValue l := fun y =>
      ⟨fun ⟨l', hl', he⟩ => by rw [← he, List.mem_singleton.mp hl'],
       fun he => ⟨l, List.mem_singleton_self l, he.symm⟩⟩
    rw [one, one]
    exact this
  -- terms move with `π`
  have hterm : ∀ s ∈ T, evalDArg i (fun w => π (θ w)) s = π (evalDArg i θ s) := fun s hs =>
    evalDArg_relabel i π s fun t ht => by
      cases s with
      | var _ => cases ht
      | lit l => rw [List.mem_singleton.mp ht]; exact hlit l hs
  have hback : (fun w => π (π (θ w))) = θ := funext fun w => hπ (θ w)
  have hatom : ∀ (a : SWRLAtom) (f : Fact), f ∈ F → (∀ t ∈ a.dataAtoms, DataInvariant i π t) →
      (∀ b args, a ≠ .builtinAtom b args) →
      (atomHolds stdBuiltinSem (i.relabelData π) (baseI (i.relabelData π)) (fun w => π (θ w)) a ↔
        atomHolds stdBuiltinSem i (baseI i) θ a) := by
    intro a f _ hat hb
    have := atomHolds_relabel stdBuiltinSem i π hπ (stdBuiltinSem_relabel i π) (baseI i)
      (fun w => π (θ w)) a hat (fun b args he => absurd he (hb b args))
    rw [hback] at this
    exact this
  -- the data atoms of a fact about individuals
  have hdat : ∀ (a : SWRLAtom), (Fact.pos a ∈ F ∨ Fact.neg a ∈ F) →
      (∀ t ∈ a.dataAtoms, DataInvariant i π t) ∧ ∀ b args, a ≠ .builtinAtom b args := by
    intro a ha
    cases a with
    | classAtom c x =>
      refine ⟨fun t ht => hinv t ?_, by simp⟩
      rcases ha with ha | ha <;> exact hc.ranges _ ha t ht
    | dataPropertyAtom p x s =>
      refine ⟨fun t ht => ?_, by simp⟩
      have hs : s ∈ T := by
        rcases ha with ha | ha <;> exact hc.args _ ha s (List.mem_singleton_self s)
      cases s with
      | var _ => cases ht
      | lit l => rw [List.mem_singleton.mp ht]; exact hlit l hs
    | dataRangeAtom r s => rcases ha with ha | ha <;> exact absurd (hc.owl _ ha) (by simp [Fact.isOwl])
    | builtinAtom b ts => rcases ha with ha | ha <;> exact absurd (hc.owl _ ha) (by simp [Fact.isOwl])
    | _ => exact ⟨fun _ ht => (nomatch ht), by simp⟩
  refine ⟨i.relabelData π, fun w => π (θ w), ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact (satisfies_relabel i π hπ fun t ht => hinv t (hc.ont t ht)).mpr h.ont
  · intro f hf
    have hfh := h.facts f hf
    cases f with
    | pos a => exact (hatom a _ hf (hdat a (.inl hf)).1 (hdat a (.inl hf)).2).mpr hfh
    | neg a => exact fun h' => hfh ((hatom a _ hf (hdat a (.inr hf)).1 (hdat a (.inr hf)).2).mp h')
    | only p x rs ts =>
      intro y hy hrs
      obtain ⟨t, ht, he⟩ := hfh (π y) hy fun r hr =>
        (hinv r (hc.ranges _ hf r hr) y).mpr ((dataHolds_relabel i π y r).mp (hrs r hr))
      refine ⟨t, ht, ?_⟩
      show y = evalDArg i (fun w => π (θ w)) t
      rw [hterm t (hc.args _ hf t ht), ← he, hπ]
    | undef _ _ => exact absurd (hc.owl _ hf) (by simp [Fact.isOwl])
    | num _ _ => exact absurd (hc.owl _ hf) (by simp [Fact.isOwl])
  · intro w hw t ht
    exact (dataHolds_relabel i π _ t).trans ((hinv t ht _).trans
      ((h.type.rng w hw t ht).trans (dataHolds_relabel i π _ t).symm))
  · intro w hw s hs
    refine Iff.trans ?_ (h.type.eqs w hw s hs)
    show π (θ w) = evalDArg i (fun w => π (θ w)) s ↔ _
    rw [hterm s hs]
    exact ⟨fun he => by rw [← hπ (θ w), he, hπ], fun he => by rw [he]⟩
  · intro w hw
    show π (θ w) = i.literalValue (m w)
    rcases List.mem_cons.mp hw with rfl | hw
    · exact swapData_left _ _
    have hdw := h.done w hw
    have hwv := h.type.eqs w (hd w hw) _ (hc.vars v hv)
    rw [← hdw]
    show swapData (θ v) e (θ w) = θ w
    classical
    unfold swapData
    by_cases h1 : θ w = θ v
    · have : i.literalValue (m w) = e := hwv.mp h1
      rw [ite_eq_left h1, ← this, hdw]
    · have h2 : θ w ≠ e := fun he => h1 (hwv.mpr (by rw [← hdw]; exact he))
      rw [ite_eq_right h1, ite_eq_right h2]

/-- **Values of the same type are interchangeable**: when the values of the variables have the
    types of the literals `m`, some model of `o` and `F` reads the variables as these literals. -/
theorem exists_swapped {o : Ontology} {F : List Fact} {A : List DataRange} {T : List DArg}
    {V : List IRI} {m : IRI → Literal} (hc : Covers o F A T V) :
    ∀ (todo done : List IRI), (∀ w ∈ done, w ∈ V) → (∀ w ∈ todo, w ∈ V) →
      (∃ (i : Interpretation datatypeMap) (θ : IRI → i.Data), SwapState o F A T V m done i θ) →
      ∃ (i : Interpretation datatypeMap) (θ : IRI → i.Data),
        SwapState o F A T V m (todo.reverse ++ done) i θ
  | [], _, _, _, h => h
  | v :: todo, done, hd, ht, ⟨i, θ, h⟩ => by
    have hv := ht v (List.mem_cons_self ..)
    have := exists_swapped hc todo (v :: done) (List.forall_mem_cons.mpr ⟨hv, hd⟩)
      (fun w hw => ht w (List.mem_cons_of_mem _ hw)) (swap_one hc hd hv h)
    simpa using this

theorem eqSorted_holds {v : IRI} {s : DArg} :
    atomHolds stdBuiltinSem i (baseI i) θ (eqSorted v s) ↔ θ v = evalDArg i θ s := by
  unfold eqSorted
  split
  · split
    · exact ⟨fun h => Eq.symm h, fun h => Eq.symm h⟩
    · exact Iff.rfl
  · exact Iff.rfl

/-- Ranges are Boolean combinations of their atoms. -/
theorem dataHolds_of_atoms {x y : i.Data} : ∀ (t : DataRange),
    (∀ a ∈ atomsOfDataRange t, dataHolds i x a ↔ dataHolds i y a) →
      (dataHolds i x t ↔ dataHolds i y t)
  | .complement r, h => not_congr (dataHolds_of_atoms r h)
  | .intersection a b, h => and_congr
      (dataHolds_of_atoms a fun c hc => h c (List.mem_eraseDups.mpr (List.mem_append_left _ hc)))
      (dataHolds_of_atoms b fun c hc => h c (List.mem_eraseDups.mpr (List.mem_append_right _ hc)))
  | .union a b, h => or_congr
      (dataHolds_of_atoms a fun c hc => h c (List.mem_eraseDups.mpr (List.mem_append_left _ hc)))
      (dataHolds_of_atoms b fun c hc => h c (List.mem_eraseDups.mpr (List.mem_append_right _ hc)))
  | .datatype _, h => h _ (List.mem_singleton_self _)
  | .restriction _ _, h => h _ (List.mem_singleton_self _)
  | .oneOf _, h => h _ (List.mem_singleton_self _)

theorem isSROIQD_atoms : ∀ {t : DataRange}, t.isSROIQD = true →
    ∀ a ∈ atomsOfDataRange t, a.isSROIQD = true
  | .complement r, h => isSROIQD_atoms (t := r) h
  | .intersection a b, h => fun c hc => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact (List.mem_append.mp (List.mem_eraseDups.mp hc)).elim (isSROIQD_atoms h1 c)
      (isSROIQD_atoms h2 c)
  | .union a b, h => fun c hc => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact (List.mem_append.mp (List.mem_eraseDups.mp hc)).elim (isSROIQD_atoms h1 c)
      (isSROIQD_atoms h2 c)
  | .datatype _, h => fun c hc => by rw [List.mem_singleton.mp hc]; exact h
  | .restriction _ _, h => fun c hc => by rw [List.mem_singleton.mp hc]; exact h
  | .oneOf _, h => fun c hc => by rw [List.mem_singleton.mp hc]; exact h

theorem valOfTerm_eval {μ : List (IRI × Literal)} {t : DArg} {x : Value}
    (h : valOfTerm μ t = some x) :
    evalDArg i (fun w => i.literalValue (litFor μ w)) t = i.embedValue x := by
  obtain ⟨l, hl, hx⟩ := Option.bind_eq_some_iff.mp h
  cases t with
  | lit l' => cases hl; exact i.lexicalAgreement _ _ hx
  | var v =>
    have : μ.lookup v = some l := by
      unfold litOf conc at hl
      cases hv : μ.lookup v with
      | none => simp [hv] at hl
      | some l' => simpa [hv] using hl
    show i.literalValue (litFor μ v) = _
    rw [litFor, this]
    exact i.lexicalAgreement _ _ hx

theorem sameType_of_typeFacts {μ : List (IRI × Literal)} {A : List DataRange} {T : List DArg}
    {V : List IRI} (hok : typeOk μ A T V = true)
    (h : ∀ p ∈ typeFacts μ A T V, atomHolds stdBuiltinSem i (baseI i) θ p.1 ↔ p.2 = true) :
    SameType i θ A T V (litFor μ) := by
  simp only [typeOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨hA, hT⟩, hV⟩ := hok
  constructor
  · intro v hv t ht
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hV v hv)
    have hxe : i.literalValue (litFor μ v) = _ := valOfTerm_eval (i := i) hx
    refine dataHolds_of_atoms t fun a ha => ?_
    have := h (.dataRangeAtom a (.var v), ((valOfTerm μ (.var v)).map (evalDataRange a)).getD false)
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr
        ⟨a, List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨t, ht, ha⟩), rfl⟩⟩))
    rw [hx] at this
    rw [hxe]
    exact this.trans (evalDataRange_iff (isSROIQD_atoms (hA t ht) a ha) i x)
  · intro v hv s hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hV v hv)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hT s hs)
    by_cases hsv : s = .var v
    · subst hsv; exact ⟨fun _ => rfl, fun _ => rfl⟩
    have := h (eqSorted v s, valOfTerm μ (.var v) == valOfTerm μ s)
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr
        ⟨s, List.mem_filter.mpr ⟨hs, by simpa using hsv⟩, rfl⟩⟩))
    have hxe : i.literalValue (litFor μ v) = _ := valOfTerm_eval (i := i) hx
    rw [hxe, valOfTerm_eval (i := i) hy]
    refine eqSorted_holds.symm.trans (this.trans ?_)
    rw [hx, hy, beq_iff_eq, Option.some.injEq]
    exact ⟨fun h => by rw [h], fun h => i.embedValue_injective h⟩

theorem flipCases_covers : ∀ (ts : List (SWRLAtom × Bool)) {fs : List Fact},
    (∀ f ∈ fs, f.Holds i θ) →
    (∀ p ∈ ts, atomHolds stdBuiltinSem i (baseI i) θ p.1 ↔ p.2 = true) ∨
      ∃ c ∈ flipCases fs ts, ∀ f ∈ c, f.Holds i θ
  | [], _, _ => .inl fun _ h => nomatch h
  | (a, b) :: ts, fs, hfs => by
    unfold flipCases
    dsimp only
    have hs : (signed b a).Holds i θ ↔
        (atomHolds stdBuiltinSem i (baseI i) θ a ↔ b = true) := by
      cases b
      · simp only [Bool.false_eq_true, iff_false]; exact Iff.rfl
      · simp only [iff_true]; exact Iff.rfl
    have hfl : ¬ (signed (!b) a).Holds i θ → (signed b a).Holds i θ := by
      cases b
      · exact id
      · exact Classical.not_not.mp
    split
    · rename_i hc
      have hsame : (signed b a).Holds i θ := by
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · exact hfs _ (List.contains_iff_mem.mp hc)
        · exact hfl (groundFalse_sound hc)
      rcases flipCases_covers ts hfs with h | h
      · exact .inl (List.forall_mem_cons.mpr ⟨hs.mp hsame, h⟩)
      · exact .inr h
    · by_cases hf : (signed (!b) a).Holds i θ
      · exact .inr ⟨_, List.mem_cons_self .., List.forall_mem_cons.mpr ⟨hf, hfs⟩⟩
      · have hsame := hfl hf
        rcases flipCases_covers ts (List.forall_mem_cons.mpr ⟨hsame, hfs⟩) with h | ⟨c, hc, h⟩
        · exact .inl (List.forall_mem_cons.mpr ⟨hs.mp hsame, h⟩)
        · exact .inr ⟨c, List.mem_cons_of_mem _ hc, h⟩

theorem dropVars_spec {o : Ontology} {μ : List (IRI × Literal)} : ∀ (vs : List IRI) {F : List Fact},
    refutes o μ F = true → refutes o μ (dropVars o μ vs F) = true ∧
      ∀ f ∈ dropVars o μ vs F, f ∈ F
  | [], _, h => ⟨h, fun _ h => h⟩
  | v :: vs, F, h => by
    unfold dropVars
    dsimp only
    split
    · rename_i h'
      obtain ⟨h1, h2⟩ := dropVars_spec vs h'
      exact ⟨h1, fun f hf => (List.mem_filter.mp (h2 f hf)).1⟩
    · exact dropVars_spec vs h

theorem mem_factVars {fs : List Fact} {v : IRI} :
    v ∈ factVars fs ↔ .var v ∈ fs.flatMap Fact.args := by
  simp only [factVars, List.mem_eraseDups, List.mem_flatMap, Fact.vars]
  constructor
  · rintro ⟨f, hf, t, ht, hv⟩
    cases t with
    | lit _ => cases hv
    | var w => rw [List.mem_singleton.mp hv]; exact ⟨f, hf, ht⟩
  · rintro ⟨f, hf, ht⟩
    exact ⟨f, hf, _, ht, List.mem_singleton_self v⟩

theorem refutes_sound {o : Ontology} {μ : List (IRI × Literal)} {F : List Fact}
    (h : refutes o μ F = true) (ho : satisfies i o) (hF : ∀ f ∈ F, f.Holds i θ) :
    ¬ ∀ v ∈ factVars F, θ v = i.literalValue (litFor μ v) := by
  intro hr
  unfold refutes at h
  split at h
  case h_2 => cases h
  rename_i hp
  have hrf := modelProbe_realFree (cur := F.filterMap (factAxiom μ) ++ o) (by rw [hp]; simp)
  refine modelProbe_refuted hp ((satisfiable_real_iff hrf).mp
    ⟨i, fun d l => i.individuals (.anonymous d l), ?_⟩)
  rw [Interpretation.withAnonymous_self']
  -- outside the facts the variables may be read as `μ` does
  let θ' : IRI → i.Data := fun v => if (μ.lookup v).isSome then i.literalValue (litFor μ v) else θ v
  have hreads : Reads i θ' μ := fun v l hl => by
    show (if (μ.lookup v).isSome then i.literalValue (litFor μ v) else θ v) = _
    simp [hl, litFor]
  intro ax hax
  rcases List.mem_append.mp hax with hax | hax
  · obtain ⟨f, hf, hfa⟩ := List.mem_filterMap.mp hax
    refine factAxiom_holds hreads hfa ((Fact.holds_congr fun v hv => ?_).mp (hF f hf))
    show θ v = if (μ.lookup v).isSome then i.literalValue (litFor μ v) else θ v
    split
    · exact hr v (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨f, hf, hv⟩))
    · rfl
  · exact ho ax hax

/-- **A refuted case splits into the cases in which some value has another type.** -/
theorem refuteCases_covers {o : Ontology} {OA : List DataRange} (hOA : ∀ t ∈ o.dataAtoms, t ∈ OA)
    {μ : List (IRI × Literal)} {fs : List Fact} {cs : List (List Fact)}
    (href : refutes o μ (fs.filter Fact.isOwl) = true)
    (h : refuteCases o OA μ fs = some cs) (ho : satisfies i o) (hfs : ∀ f ∈ fs, f.Holds i θ) :
    ∃ c ∈ cs, ∀ f ∈ c, f.Holds i θ := by
  unfold refuteCases at h
  dsimp only at h
  obtain ⟨hcr, hsub⟩ := dropVars_spec (o := o) (μ := μ) (factVars (fs.filter Fact.isOwl)) href
  generalize dropVars o μ (factVars (fs.filter Fact.isOwl)) (fs.filter Fact.isOwl) = core at h hcr hsub
  have hcore : ∀ f ∈ core, f.Holds i θ := fun f hf => hfs f (List.mem_filter.mp (hsub f hf)).1
  split at h
  · rename_i he
    exact absurd (fun v hv => by rw [List.isEmpty_iff.mp he] at hv; exact nomatch hv)
      (refutes_sound hcr ho hcore)
  split at h
  case isFalse => cases h
  rename_i hok
  cases h
  rcases flipCases_covers (i := i) (θ := θ) _ hfs with hall | hcase
  case inr => exact hcase
  exfalso
  have htype := sameType_of_typeFacts hok fun p hp => hall p (List.mem_eraseDups.mpr hp)
  have hcov : Covers o core (OA ++ core.flatMap Fact.ranges).eraseDups
      (core.flatMap Fact.args).eraseDups (factVars core) :=
    { ont := fun t ht => List.mem_eraseDups.mpr (List.mem_append_left _ (hOA t ht))
      owl := fun f hf => (List.mem_filter.mp (hsub f hf)).2
      ranges := fun f hf t ht => List.mem_eraseDups.mpr
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, ht⟩))
      args := fun f hf t ht => List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨f, hf, ht⟩)
      vars := fun v hv => List.mem_eraseDups.mpr (mem_factVars.mp hv)
      back := fun v hv => mem_factVars.mpr (List.mem_eraseDups.mp hv) }
  obtain ⟨j, θ', hs⟩ := exists_swapped hcov (factVars core) [] (fun _ h => nomatch h) (fun _ h => h)
    ⟨i, θ, ho, hcore, htype, fun _ h => nomatch h⟩
  exact refutes_sound hcr hs.ont hs.facts fun v hv => hs.done v (by simpa using hv)

theorem symBody_covers : ∀ (bs : List SWRLAtom) {fs : List Fact}, (∀ f ∈ fs, f.Holds i θ) →
    (∃ c ∈ (symBody fs bs).1, ∀ f ∈ c, f.Holds i θ) ∨
      ((∀ f ∈ (symBody fs bs).2, f.Holds i θ) ∧ ∀ b ∈ bs, (Fact.pos b).Holds i θ)
  | [], _, h => .inr ⟨h, fun _ h => nomatch h⟩
  | b :: bs, fs, h => by
    unfold symBody
    split
    · rename_i hc
      have hb : (Fact.pos b).Holds i θ := by
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · exact h _ (List.contains_iff_mem.mp hc)
        · exact Classical.not_not.mp (groundFalse_sound hc)
      rcases symBody_covers bs h with h' | ⟨h1, h2⟩
      · exact .inl h'
      · exact .inr ⟨h1, List.forall_mem_cons.mpr ⟨hb, h2⟩⟩
    · by_cases hb : (Fact.pos b).Holds i θ
      · rcases symBody_covers bs (List.forall_mem_cons.mpr ⟨hb, h⟩) with ⟨c, hc, h'⟩ | ⟨h1, h2⟩
        · exact .inl ⟨c, List.mem_cons_of_mem _ hc, h'⟩
        · exact .inr ⟨h1, List.forall_mem_cons.mpr ⟨hb, h2⟩⟩
      · exact .inl ⟨_, List.mem_cons_self .., List.forall_mem_cons.mpr ⟨hb, h⟩⟩

theorem setVar_self (v : IRI) (y : i.Data) : setVar θ v y v = y := by simp [setVar]

theorem setVar_eval {v : IRI} {y : i.Data} {t : DArg} (h : v ∉ t.vars) :
    evalDArg i (setVar θ v y) t = evalDArg i θ t := by
  cases t with
  | lit _ => rfl
  | var w =>
    have : w ≠ v := fun he => h (he ▸ List.mem_singleton_self w)
    simp [evalDArg, setVar, this]

theorem setVar_holds {v : IRI} {y : i.Data} {fs : List Fact} (hv : v ∉ factVars fs)
    (h : ∀ f ∈ fs, f.Holds i θ) : ∀ f ∈ fs, f.Holds i (setVar θ v y) := fun f hf =>
  (Fact.holds_congr fun w hw => by
    have : w ≠ v := fun he => hv (he ▸ List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨f, hf, hw⟩))
    simp [setVar, this]).mpr (h f hf)

theorem runJob_covers {N : List IRI} {rules : List SWRLRule} {st main : SymState} {job : Job}
    {cs : List SymState} (h : runJob N rules st job = some (cs, main))
    (hr : ∀ r ∈ rules, satisfiesDLSafeRule stdBuiltinSem N i r) (hst : st.Sat i) :
    (∃ c ∈ cs, c.Sat i) ∨ main.Sat i := by
  obtain ⟨θ, hθ⟩ := hst
  unfold runJob at h
  split at h
  · rename_i r envI envD
    split at h
    case isFalse => cases h
    rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    obtain ⟨hrm, hv⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hg : GHolds stdBuiltinSem i (groundInstance r envI) :=
      groundInstance_gHolds stdBuiltinSem (hr r (List.contains_iff_mem.mp hrm)) fun v hvm => by
        have := hv v hvm
        cases hl : envI.lookup v with
        | none => simp [hl] at this
        | some a => exact ⟨a, by simpa [hl] using this, rfl⟩
    have hread : ∀ t, evalDArg i θ (readArg envD t) =
        evalDArg i (fun v => evalDArg i θ (readArg envD (.var v))) t := fun t => by
      cases t <;> rfl
    rcases symBody_covers (i := i) ((groundInstance r envI).body.map (mapArgs (readArg envD))) hθ with
      ⟨c, hc, hsat⟩ | ⟨h1, h2⟩
    · exact .inl ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, θ, hsat⟩
    · refine .inr ⟨θ, fun f hf => ?_⟩
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hf).1
        refine (atomHolds_mapArgs stdBuiltinSem hread a).mpr (hg _ _ (fun b hb => ?_) a ha)
        exact (atomHolds_mapArgs stdBuiltinSem hread b).mp (h2 _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
      · exact h1 f hf
  · rename_i p x rs ts hint
    dsimp only at h
    split at h
    · cases h
    rename_i hc
    simp only [Bool.or_eq_true, not_or, List.contains_iff_mem] at hc
    obtain ⟨hv1, hv2⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    generalize s!"?{st.next}" = v at hv1 hv2 ⊢
    by_cases hall : (Fact.only p x rs ts).Holds i θ
    · exact .inl ⟨_, List.mem_singleton_self _, θ, List.forall_mem_cons.mpr ⟨hall, hθ⟩⟩
    · right
      simp only [Fact.Holds, Classical.not_forall] at hall
      obtain ⟨y, hy, hrs, hne⟩ := hall
      refine ⟨setVar θ v y, fun f hf => ?_⟩
      rcases List.mem_append.mp hf with hf | hf
      · rcases List.mem_cons.mp hf with rfl | hf
        · show i.dataProperties p (i.individuals x) (setVar θ v y v)
          rw [setVar_self]; exact hy
        rcases List.mem_append.mp hf with hf | hf
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
          show dataHolds i (setVar θ v y v) r
          rw [setVar_self]; exact hrs r hr
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
          show ¬ setVar θ v y v = evalDArg i (setVar θ v y) t
          rw [setVar_self, setVar_eval fun hm => hv2 (List.mem_flatMap.mpr ⟨t, ht, hm⟩)]
          exact fun he => hne ⟨t, ht, he⟩
      · exact setVar_holds hv1 hθ f hf
  · rename_i b args hint
    dsimp only at h
    split at h
    · cases h
    rename_i hc
    simp only [Bool.or_eq_true, not_or, List.contains_iff_mem] at hc
    obtain ⟨hv1, hv2⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    generalize s!"?{st.next}" = v at hv1 hv2 ⊢
    by_cases hall : (Fact.undef b args).Holds i θ
    · exact .inl ⟨_, List.mem_singleton_self _, θ, List.forall_mem_cons.mpr ⟨hall, hθ⟩⟩
    · right
      simp only [Fact.Holds, Classical.not_forall, Classical.not_not] at hall
      obtain ⟨y, hy⟩ := hall
      refine ⟨setVar θ v y, List.forall_mem_cons.mpr ⟨?_, setVar_holds hv1 hθ⟩⟩
      show stdBuiltinSem i b (setVar θ v y v :: args.map (evalDArg i (setVar θ v y)))
      rw [setVar_self, List.map_congr_left fun t ht => setVar_eval fun hm =>
        hv2 (List.mem_flatMap.mpr ⟨t, ht, hm⟩)]
      exact hy

theorem runJobs_covers {N : List IRI} {rules : List SWRLRule}
    (hr : ∀ r ∈ rules, satisfiesDLSafeRule stdBuiltinSem N i r) :
    ∀ (jobs : List Job) {st main : SymState} {cs : List SymState},
      runJobs N rules st jobs = some (cs, main) → st.Sat i → (∃ c ∈ cs, c.Sat i) ∨ main.Sat i
  | [], st, main, cs, h, hs => by
    simp only [runJobs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .inr hs
  | job :: jobs, st, main, cs, h, hs => by
    unfold runJobs at h
    split at h
    · cases h
    · rename_i cs1 m1 h1
      obtain ⟨⟨cs2, m2⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases runJob_covers h1 hr hs with ⟨c, hc, hsat⟩ | hsat
      · exact .inl ⟨c, List.mem_append_left _ hc, hsat⟩
      · rcases runJobs_covers hr jobs h2 hsat with ⟨c, hc, hsat⟩ | hsat
        · exact .inl ⟨c, List.mem_append_right _ hc, hsat⟩
        · exact .inr hsat

theorem symStep_sat {E : SymEnv} {st : SymState} {c : List Axiom} {m : SROIQDModel}
    (h : symStep E st = .sat c m) :
    Ontology.realFree (c ++ E.o) = true ∧ ModelWitness (c ++ E.o) E.N E.rules m := by
  unfold symStep at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · split at h
    · split at h <;> cases h
    · cases h
  rename_i hp
  split at h
  · cases h
  · rename_i hv; cases h; exact modelProbe_model hp hv
  · split at h
    · cases h
    split at h
    · cases h
    · split at h <;> cases h

/-- **A step loses no model**: a case true in a model of the ontology and the rules leaves one that
    is. -/
theorem symStep_covers {E : SymEnv} (hE : E.Ok) {st : SymState} {cs : List SymState}
    (h : symStep E st = .cases cs) (ho : satisfies i E.o)
    (hr : ∀ r ∈ E.rules, satisfiesDLSafeRule stdBuiltinSem E.N i r) (hst : st.Sat i) :
    ∃ c ∈ cs, c.Sat i := by
  have hst' := hst
  obtain ⟨θ, hθ⟩ := hst
  unfold symStep at h
  dsimp only at h
  split at h
  · rename_i v t hv
    cases h
    obtain ⟨f, hf, hfv⟩ := List.exists_of_findSome?_eq_some hv
    have he := solvedVar_spec hfv (hθ f hf)
    refine ⟨_, List.mem_singleton_self _, θ, fun g hg => ?_⟩
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_eraseDups.mp hg)).1
    exact (Fact.map_holds (substArg_eval he) g').mpr (hθ g' hg')
  split at h
  · rename_i f css hf
    cases h
    obtain ⟨g, hg, hgs⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨css', hcss, he⟩ := Option.map_eq_some_iff.mp hgs
    cases he
    obtain ⟨c, hc, hsat⟩ := factCases_covers (i := i) (θ := θ)
      (fun f hf => hθ f (List.mem_filter.mp hf).1) hcss (hθ _ hg)
    refine ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, θ, fun g' hg' => ?_⟩
    rcases List.mem_append.mp (List.mem_eraseDups.mp hg') with h' | h'
    · exact hsat g' h'
    · exact hθ g' (List.mem_filter.mp h').1
  split at h
  · rename_i hs
    exfalso
    unfold solveVals at hs
    dsimp only at hs
    split at hs
    · rename_i ht; exact theory_sound (i := i) ht hθ
    · rename_i ht
      simp only [Prod.mk.injEq] at hs
      exact ht hs.1
  split at h
  · rename_i v _
    cases h
    by_cases hn : IsNum i (θ v)
    · exact ⟨_, List.mem_cons_self .., θ, List.forall_mem_cons.mpr
        ⟨⟨fun _ => rfl, fun _ => hn⟩, hθ⟩⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), θ, List.forall_mem_cons.mpr
        ⟨⟨fun h => absurd h hn, fun h => (by cases h)⟩, hθ⟩⟩
  split at h
  · cases h
  · rename_i hp
    split at h
    · rename_i css hcss
      split at h
      · cases h
      cases h
      obtain ⟨c, hc, hsat⟩ := refuteCases_covers hE (by unfold refutes; rw [hp]) hcss ho hθ
      exact ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, θ, hsat⟩
    · cases h
  split at h
  · cases h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i cs' main hj
  cases h
  rcases runJobs_covers hr _ hj ⟨θ, hθ⟩ with ⟨c, hc, hsat⟩ | hsat
  · exact ⟨c, List.mem_cons_of_mem _ hc, hsat⟩
  · exact ⟨main, List.mem_cons_self .., hsat⟩

theorem mem_insertCase {c x : SymState} : ∀ {ds : List SymState},
    x ∈ insertCase c ds ↔ x = c ∨ x ∈ ds
  | [] => by simp [insertCase]
  | d :: ds => by
    unfold insertCase
    split
    · rw [List.mem_cons, mem_insertCase, List.mem_cons]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]
    · exact List.mem_cons

theorem mem_insertCases {x : SymState} : ∀ {cs ds : List SymState},
    x ∈ cs.foldr insertCase ds ↔ x ∈ cs ∨ x ∈ ds
  | [], _ => by simp
  | c :: cs, ds => by
    rw [List.foldr_cons, mem_insertCase, mem_insertCases, List.mem_cons, or_assoc]

theorem symSearch_sat {E : SymEnv} : ∀ (n : Nat) (closed : Bool) (q : List SymState)
    {c : List Axiom} {m : SROIQDModel}, symSearch E n closed q = .sat c m →
      Ontology.realFree (c ++ E.o) = true ∧ ModelWitness (c ++ E.o) E.N E.rules m
  | n, closed, [], c, m, h => by unfold symSearch at h; split at h <;> cases h
  | 0, _, _ :: _, c, m, h => by simp [symSearch] at h
  | n + 1, closed, st :: q, c, m, h => by
    unfold symSearch at h
    split at h
    · rename_i hs; cases h; exact symStep_sat hs
    · exact symSearch_sat n _ _ h
    · exact symSearch_sat n _ _ h

theorem symSearch_unsat {E : SymEnv} (hE : E.Ok) : ∀ (n : Nat) (closed : Bool) (q : List SymState),
    symSearch E n closed q = .unsat → closed = true ∧
      ∀ i : Interpretation datatypeMap, satisfies i E.o →
        (∀ r ∈ E.rules, satisfiesDLSafeRule stdBuiltinSem E.N i r) → ∀ st ∈ q, ¬ st.Sat i
  | n, closed, [], h => by
    unfold symSearch at h
    split at h
    · rename_i hc; exact ⟨hc, fun _ _ _ _ h => nomatch h⟩
    · cases h
  | 0, _, _ :: _, h => by simp [symSearch] at h
  | n + 1, closed, st :: q, h => by
    unfold symSearch at h
    split at h
    · cases h
    · rename_i cs hs
      obtain ⟨h1, h2⟩ := symSearch_unsat hE n _ _ h
      refine ⟨h1, fun i ho hr => List.forall_mem_cons.mpr ⟨fun hst => ?_, fun st' hm =>
        h2 i ho hr st' (mem_insertCases.mpr (.inr hm))⟩⟩
      obtain ⟨c, hc, hsat⟩ := symStep_covers hE hs ho hr hst
      exact h2 i ho hr c (mem_insertCases.mpr (.inl hc)) hsat
    · exact absurd (symSearch_unsat hE n _ _ h).1 (by simp)

theorem symDecide_sat {o : Ontology} {N : List IRI} {rules : List SWRLRule} {n b : Nat}
    {c : List Axiom} {m : SROIQDModel} (h : symDecide o N rules n b = .sat c m) :
    o.realFree = true ∧ rulesRealSafeBuiltins rules = true ∧ ModelWitness o N rules m := by
  unfold symDecide at h
  split at h
  · cases h
  rename_i hg
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hg
  obtain ⟨-, defs, hlit, hbi, hs, hr⟩ := symSearch_sat _ _ _ h
  exact ⟨hg.1, hg.2, defs, hlit, hbi, fun ax hax => hs ax (List.mem_append_right _ hax), hr⟩

/-- **The search over named values is exact under the official semantics**: `unsat`. -/
theorem symDecide_unsat_sound {o : Ontology} {N : List IRI} {rules : List SWRLRule} {n b : Nat}
    (h : symDecide o N rules n b = .unsat) :
    ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  unfold symDecide at h
  split at h
  · cases h
  rename_i hg
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hg
  rw [← satisfiableWithRules_real_iff_builtins N hg.1 hg.2]
  rintro ⟨i, assign, hs, hr⟩
  exact (symSearch_unsat (E := SymEnv.of o N rules b) (fun t ht => List.mem_eraseDups.mpr ht) _ _ _
    h).2 (i.withAnonymous assign) hs hr {} (List.mem_singleton_self _)
    ⟨fun _ => i.literalValue ⟨"", ""⟩, fun _ h => nomatch h⟩

end Sabrina.OWL2.SWRL
