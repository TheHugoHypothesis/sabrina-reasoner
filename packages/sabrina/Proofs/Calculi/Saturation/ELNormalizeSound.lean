import Sabrina.Calculi.Saturation.ELNormalizeSound
import Proofs.Calculi.Saturation.EL

/-! Proofs about `Sabrina.Calculi.Saturation.ELNormalizeSound`. -/

namespace Sabrina.OWL2.EL

open Sabrina.OWL2

variable {d : DatatypeMap}

theorem elHolds_roleSub (i : Interpretation d) (r s : IRI) :
    ELHolds i (.roleSub r s) ↔ ∀ x y, i.objectProperties r x y → i.objectProperties s x y := Iff.rfl

theorem elHolds_roleRefl (i : Interpretation d) (r : IRI) :
    ELHolds i (.roleRefl r) ↔ ∀ x, i.objectProperties r x x := Iff.rfl

/-- What `normalizeEL o = some axs` says about the fold that produced `axs`. -/
theorem normalizeEL_spec {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    (h : normalizeEL o extra = some axs) :
    ∃ st, o.foldlM (fun acc a => normAxiom a acc) {} = some st ∧ auxNamesFresh o st extra = true ∧
      axs = st.axs.reverse := by
  unfold normalizeEL at h
  split at h
  · cases h
  · obtain ⟨st, hst, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hf
      simp only [Option.some.injEq] at h
      exact ⟨st, hst, hf, h.symm⟩
    · cases h

/-- A model of the normalized axioms is a model of the input. -/
theorem normalizeEL_sat_bwd {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    (h : normalizeEL o extra = some axs) :
    Satisfiable d (elOntology axs) → Satisfiable d o := by
  obtain ⟨st, hfold, _, rfl⟩ := normalizeEL_spec h
  obtain ⟨_, _, hs⟩ := foldlM_bwd (fun acc a => normAxiom a acc)
    (fun a st => ∀ i : Interpretation d, AllHold i st.axs → axiomHolds i a)
    (fun _ _ _ hg h i hi => h i (hi.mono hg.axs))
    (fun a st st' h hc => normAxiom_bwd a st st' h hc) o {} st hfold cacheAx_empty
  rintro ⟨i, assign, hsat⟩
  exact ⟨i, assign, fun a ha => hs a ha _ (allHold_of_satisfies hsat)⟩

/-- A model of the input gives a model of the normalized axioms. -/
theorem normalizeEL_sat_fwd {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    (h : normalizeEL o extra = some axs) :
    Satisfiable d o → Satisfiable d (elOntology axs) := by
  obtain ⟨st, hfold, hfresh, rfl⟩ := normalizeEL_spec h
  obtain ⟨hF, hcls, hrole, -⟩ := fresh_of_auxNamesFresh hfresh
  rintro ⟨i, assign, hsat⟩
  have hall := foldlM_fwd (fun acc a => normAxiom a acc) (fun a => a ∈ o)
    (fun s => AllHold (auxInterp (i.withAnonymous assign) hF) s.axs)
    (fun s => s.clsDefs ⊆ st.clsDefs ∧ s.roleDefs ⊆ st.roleDefs)
    (fun _ _ hg h => ⟨hg.clsSub h.1, hg.roleSub h.2⟩)
    (fun a s s' h hc => let ⟨c, g, _⟩ := normAxiom_bwd (d := d) a s s' h hc; ⟨c, g⟩)
    (fun a s s' h hc hp ha hall => normAxiom_fwd (i.withAnonymous assign) hF a s s' h hc hp.1 hp.2
      (hcls a ha) (hrole a ha) (hsat a ha) hall)
    o {} st hfold cacheAx_empty ⟨fun _ h => h, fun _ h => h⟩ (fun _ ha => ha)
    (fun _ h => by cases h)
  refine ⟨auxInterp (i.withAnonymous assign) hF, satisfies_models fun ax hax => ?_⟩
  obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp hax
  exact hall ea (List.mem_reverse.mp hea)

/-- `normalizeEL` preserves satisfiability under every datatype map. -/
theorem normalizeEL_sat_iff {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    (h : normalizeEL o extra = some axs) :
    Satisfiable d (elOntology axs) ↔ Satisfiable d o :=
  ⟨normalizeEL_sat_bwd h, normalizeEL_sat_fwd h⟩

/-- Subsumptions between classes the caller listed carry over through `normalizeEL`, under every
    datatype map: no auxiliary class is one of them. -/
theorem normalizeEL_entails_sub_iff {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    (h : normalizeEL o extra = some axs) {a b : IRI} (ha : a ∈ extra) (hb : b ∈ extra ∨ b = nothing) :
    Entails d (elOntology axs) [.subClassOf (.named a) (.named b)] ↔
      Entails d o [.subClassOf (.named a) (.named b)] := by
  obtain ⟨st, hfold, hfresh, rfl⟩ := normalizeEL_spec h
  obtain ⟨hF, hcls, hrole, hextra⟩ := fresh_of_auxNamesFresh hfresh
  have hbK : b ∉ st.clsDefs.map Prod.fst := by
    rcases hb with hb | rfl
    · exact hextra b hb
    · exact hF.nothing
  constructor
  · rintro he i ⟨assign, hsat⟩
    let J := i.withAnonymous assign
    have hall := foldlM_fwd (fun acc a => normAxiom a acc) (fun a => a ∈ o)
      (fun s => AllHold (auxInterp J hF) s.axs)
      (fun s => s.clsDefs ⊆ st.clsDefs ∧ s.roleDefs ⊆ st.roleDefs)
      (fun _ _ hg h => ⟨hg.clsSub h.1, hg.roleSub h.2⟩)
      (fun a s s' h hc => let ⟨c, g, _⟩ := normAxiom_bwd (d := d) a s s' h hc; ⟨c, g⟩)
      (fun a s s' h hc hp ha hall => normAxiom_fwd J hF a s s' h hc hp.1 hp.2
        (hcls a ha) (hrole a ha) (hsat a ha) hall)
      o {} st hfold cacheAx_empty ⟨fun _ h => h, fun _ h => h⟩ (fun _ ha => ha)
      (fun _ h => by cases h)
    have hm : models (auxInterp J hF) (elOntology st.axs.reverse) :=
      satisfies_models fun ax hax => by
        obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp hax
        exact hall ea (List.mem_reverse.mp hea)
    obtain ⟨assign2, hq⟩ := he _ hm
    refine ⟨assign, fun q hq' => ?_⟩
    rw [List.mem_singleton.mp hq']
    intro x hx
    have h1 := (aux_classes_input J hF (hextra a ha) x).mpr hx
    have h2 := hq _ (List.mem_singleton_self _) x h1
    exact (aux_classes_input J hF hbK x).mp h2
  · rintro he j ⟨assign, hsat⟩
    obtain ⟨_, _, hs⟩ := foldlM_bwd (fun acc a => normAxiom a acc)
      (fun a st => ∀ i : Interpretation d, AllHold i st.axs → axiomHolds i a)
      (fun _ _ _ hg h i hi => h i (hi.mono hg.axs))
      (fun a st st' h hc => normAxiom_bwd a st st' h hc) o {} st hfold cacheAx_empty
    have hso : satisfies (j.withAnonymous assign) o :=
      fun a ha => hs a ha _ (allHold_of_satisfies hsat)
    obtain ⟨assign2, hq⟩ := he _ (satisfies_models hso)
    refine ⟨assign, fun q hq' => ?_⟩
    rw [List.mem_singleton.mp hq']
    intro x hx
    exact hq _ (List.mem_singleton_self _) x hx

theorem ELNormalForm.of_aux {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    {D : List (IRI × ClassExpr)} {R : List (IRI × List IRI)} (hF : Fresh D R)
    (hbwd : ∀ i : Interpretation d, satisfies i (elOntology axs) → satisfies i o)
    (hfwd : ∀ J : Interpretation d, satisfies J o → satisfies (auxInterp J hF) (elOntology axs))
    (hextra : ∀ m ∈ extra, m ∉ D.map Prod.fst) : ELNormalForm d o extra axs := by
  refine ⟨hbwd, ⟨?_, ?_⟩, fun {a b} ha hb => ⟨?_, ?_⟩⟩
  · rintro ⟨i, assign, h⟩
    exact ⟨i, assign, hbwd _ h⟩
  · rintro ⟨i, assign, h⟩
    exact ⟨_, satisfies_models (hfwd _ h)⟩
  · rintro he i ⟨assign, hsat⟩
    obtain ⟨assign2, hq⟩ := he _ (satisfies_models (hfwd _ hsat))
    have hbK : b ∉ D.map Prod.fst := by
      rcases hb with hb | rfl
      · exact hextra b hb
      · exact hF.nothing
    refine ⟨assign, fun q hq' => ?_⟩
    rw [List.mem_singleton.mp hq']
    intro x hx
    have h1 := (aux_classes_input (i.withAnonymous assign) hF (hextra a ha) x).mpr hx
    have h2 := hq _ (List.mem_singleton_self _) x h1
    exact (aux_classes_input (i.withAnonymous assign) hF hbK x).mp h2
  · rintro he j ⟨assign, hsat⟩
    obtain ⟨assign2, hq⟩ := he _ (satisfies_models (hbwd _ hsat))
    refine ⟨assign, fun q hq' => ?_⟩
    rw [List.mem_singleton.mp hq']
    intro x hx
    exact hq _ (List.mem_singleton_self _) x hx

theorem normalizeEL_bwd {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    (h : normalizeEL o extra = some axs) {i : Interpretation d}
    (hi : satisfies i (elOntology axs)) : satisfies i o := by
  obtain ⟨st, hfold, _, rfl⟩ := normalizeEL_spec h
  obtain ⟨_, _, hs⟩ := foldlM_bwd (fun acc a => normAxiom a acc)
    (fun a st => ∀ i : Interpretation d, AllHold i st.axs → axiomHolds i a)
    (fun _ _ _ hg h i hi => h i (hi.mono hg.axs))
    (fun a st st' h hc => normAxiom_bwd a st st' h hc) o {} st hfold cacheAx_empty
  exact fun a ha => hs a ha _ (allHold_of_satisfies hi)

theorem normalizeEL_normalForm {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    (h : normalizeEL o extra = some axs) : ELNormalForm d o extra axs :=
  ⟨fun _ hi => normalizeEL_bwd h hi, normalizeEL_sat_iff h, normalizeEL_entails_sub_iff h⟩

theorem chunksFresh_spec {chunks : List (List Axiom)} {states : List NormState} {extra : List IRI}
    (h : chunksFresh chunks states extra = true) :
    ∃ _ : Fresh (states.flatMap (·.clsDefs)) (states.flatMap (·.roleDefs)),
      (∀ c ∈ chunks, ∀ a ∈ c, ∀ m ∈ axiomELClassNames a,
        m ∉ (states.flatMap (·.clsDefs)).map Prod.fst) ∧
      (∀ c ∈ chunks, ∀ a ∈ c, ∀ r ∈ axiomELRoleNames a,
        r ∉ (states.flatMap (·.roleDefs)).map Prod.fst) ∧
      (∀ m ∈ extra, m ∉ (states.flatMap (·.clsDefs)).map Prod.fst) := by
  simp only [chunksFresh, Task.spawn, List.all_map, Bool.and_eq_true, List.all_eq_true,
    Function.comp_apply, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
  obtain ⟨⟨⟨hex, hc⟩, hr⟩, hn⟩ := h
  rw [← List.map_flatMap] at hex hc hr hn
  rw [← List.map_flatMap] at hn
  generalize hDe : (states.flatMap fun st => st.clsDefs).map Prod.fst = D at hex hc hn
  generalize hRe : (states.flatMap fun st => st.roleDefs).map Prod.fst = R at hr hn
  have hD : ∀ m, (D = [] ∨ (insertAll {} D).contains m = false) → m ∉ D := by
    rintro m (h | h) hm
    · rw [h] at hm; cases hm
    · rw [insertAll_contains _ _ _ (.inl hm)] at h; cases h
  have hR : ∀ m, (R = [] ∨ (insertAll {} R).contains m = false) → m ∉ R := by
    rintro m (h | h) hm
    · rw [h] at hm; cases hm
    · rw [insertAll_contains _ _ _ (.inl hm)] at h; cases h
  obtain ⟨hcnd, hcf⟩ := freshKeys_spec _ _ hc
  obtain ⟨hrnd, hrf⟩ := freshKeys_spec _ _ hr
  have notc : ∀ m, m ∈ [thing, nothing] → m ∉ D := fun m hm hk => by
    have := hcf m hk
    rw [insertAll_contains _ _ m (.inl hm)] at this; cases this
  have notr : ∀ m, m ∈ [topObjectProperty, bottomObjectProperty] → m ∉ R := fun m hm hk => by
    have := hrf m hk
    rw [insertAll_contains _ _ m (.inl hm)] at this; cases this
  subst hDe hRe
  exact ⟨⟨hcnd, hrnd, notc _ (.head _), notc _ (.tail _ (.head _)), notr _ (.head _),
      notr _ (.tail _ (.head _))⟩,
    fun c hc a ha m hm => hD m ((hn c hc a ha).1.imp id fun h => h m hm),
    fun c hc a ha r hr => hR r ((hn c hc a ha).2.imp id fun h => h r hr),
    fun m hm => hD m (hex.imp id fun h => h m hm)⟩

private theorem mapM_some_mem {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys →
      (∀ x ∈ xs, ∃ y ∈ ys, f x = some y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, f x = some y)
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; simp
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [pure, Option.some.injEq] at h; subst h
    obtain ⟨h1, h2⟩ := mapM_some_mem hz
    constructor
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨y, .head _, hy⟩
      · obtain ⟨v, hv, h⟩ := h1 u hu; exact ⟨v, .tail _ hv, h⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨x, .head _, hy⟩
      · obtain ⟨u, hu, h⟩ := h2 v hv; exact ⟨u, .tail _ hu, h⟩

private theorem mem_foldr_axs {ea : ELAxiom} : ∀ {states : List NormState},
    ea ∈ states.foldr (fun st out => st.axs.reverseAux out) [] ↔ ∃ st ∈ states, ea ∈ st.axs
  | [] => by simp
  | st :: states => by
    rw [List.foldr_cons, List.reverseAux_eq, List.mem_append, List.mem_reverse, mem_foldr_axs]
    simp

/-- **Chunked normalization is exact**: `normalizeELChunks` gives a normal form of all chunks
    together. -/
theorem normalizeELChunks_normalForm {chunks : List (List Axiom)} {extra : List IRI}
    {axs : List ELAxiom} (h : normalizeELChunks chunks extra = some axs) :
    ELNormalForm d chunks.flatten extra axs := by
  unfold normalizeELChunks at h
  dsimp only at h
  split at h; · cases h
  rename_i states hst
  split at h
  case isFalse => cases h
  rename_i hfresh
  simp only [Option.some.injEq] at h
  obtain ⟨hF, hcls, hrole, hextra⟩ := chunksFresh_spec hfresh
  obtain ⟨h1, h2⟩ := mapM_some_mem hst
  have hc0 : ∀ b : Nat, CacheAx { nextId := b } := fun b =>
    ⟨fun a b v hv => by simp at hv, fun r f v hv => by simp at hv⟩
  have hfold : ∀ {b : Nat} {c : List Axiom} {st : NormState}, normChunk b c = some st →
      c.foldlM (fun acc a => normAxiom a acc) { nextId := b } = some st := by
    intro b c st h
    unfold normChunk at h
    split at h
    · cases h
    · exact h
  have hof : ∀ c ∈ chunks, ∃ st ∈ states, ∃ b, normChunk b c = some st := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨st, hs, h⟩ := h1 (Task.spawn fun () => normChunk (k * 1000000000) chunks[k])
      (List.mem_map.mpr ⟨(chunks[k], k), List.mem_zipIdx_iff_getElem?.mpr (by simp [hk]), rfl⟩)
    exact ⟨st, hs, _, h⟩
  have hfrom : ∀ st ∈ states, ∃ c ∈ chunks, ∃ b, normChunk b c = some st := by
    intro st hs
    obtain ⟨t, ht, h⟩ := h2 st hs
    obtain ⟨⟨c, k⟩, hck, rfl⟩ := List.mem_map.mp ht
    exact ⟨c, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hck), _, h⟩
  refine .of_aux hF (fun i hi a ha => ?_) (fun J hJ ax hax => ?_) hextra
  · obtain ⟨c, hc, ha⟩ := List.mem_flatten.mp ha
    obtain ⟨st, hs, b, hb⟩ := hof c hc
    obtain ⟨_, _, hall⟩ := foldlM_bwd (fun acc a => normAxiom a acc)
      (fun a st => ∀ i : Interpretation d, AllHold i st.axs → axiomHolds i a)
      (fun _ _ _ hg h i hi => h i (hi.mono hg.axs))
      (fun a st st' h hc => normAxiom_bwd a st st' h hc) c _ st (hfold hb) (hc0 b)
    refine hall a ha i fun ea hea => hi _ (List.mem_map_of_mem ?_)
    rw [← h]
    exact mem_foldr_axs.mpr ⟨st, hs, hea⟩
  · obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp hax
    rw [← h] at hea
    obtain ⟨st, hs, hea⟩ := mem_foldr_axs.mp hea
    obtain ⟨c, hc, b, hb⟩ := hfrom st hs
    exact foldlM_fwd (fun acc a => normAxiom a acc) (fun a => a ∈ c)
      (fun s => AllHold (auxInterp J hF) s.axs)
      (fun s => (s.clsDefs ⊆ states.flatMap fun st : NormState => st.clsDefs) ∧
        s.roleDefs ⊆ states.flatMap fun st : NormState => st.roleDefs)
      (fun _ _ hg h => ⟨hg.clsSub h.1, hg.roleSub h.2⟩)
      (fun a s s' h hc => let ⟨c, g, _⟩ := normAxiom_bwd (d := d) a s s' h hc; ⟨c, g⟩)
      (fun a s s' h hca hp ha hall => normAxiom_fwd J hF a s s' h hca hp.1 hp.2
        (hcls c hc a ha) (hrole c hc a ha) (hJ a (List.mem_flatten.mpr ⟨c, hc, ha⟩)) hall)
      c _ st (hfold hb) (hc0 b)
      ⟨fun _ h => List.mem_flatMap.mpr ⟨st, hs, h⟩, fun _ h => List.mem_flatMap.mpr ⟨st, hs, h⟩⟩
      (fun _ h => h) (fun _ h => by cases h) ea hea

end Sabrina.OWL2.EL
