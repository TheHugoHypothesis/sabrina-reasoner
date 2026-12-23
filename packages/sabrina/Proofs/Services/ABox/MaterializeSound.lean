import Sabrina.Services.ABox.MaterializeSound
import Proofs.Services.ABox.Materialize
import Proofs.Services.Explain.RuntimeSound
import Proofs.Strategy.Pipeline.RealizeSound

/-! Proofs about `Sabrina.Services.ABox.MaterializeSound`. -/

namespace Sabrina.OWL2.Materialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.Classifiers
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Profile
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery
open Sabrina.Parallel (mapIndependent_eq)

theorem entails_mono {d : DatatypeMap} {x o q : Ontology} (hx : ∀ a ∈ x, a ∈ o)
    (h : Entails d x q) : Entails d o q :=
  fun i ⟨assign, hs⟩ => h i ⟨assign, fun a ha => hs a (hx a ha)⟩

/-- An axiom true in every `realDatatypeMap` model of the normalized problem is entailed. -/
theorem entails_of_pmodels_real {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    (hn : normalizeWithDefs o = some (defs, p)) {ax : Axiom}
    (hall : ∀ I : Interpretation realDatatypeMap, p.Models I → axiomHolds I ax) :
    Entails realDatatypeMap o [ax] := by
  intro i ⟨assign, hs⟩
  refine ⟨assign, fun a ha => ?_⟩
  rw [List.mem_singleton.mp ha]
  exact hall _ (normalizeWithDefs_satisfies_fwd_with
    (fun d => SROIQD.Termination.WiderData.lowerSmallRanges_real_iff d) hn _ hs)

/-! ## 2. The entailment checks -/

theorem checkAxGeneral_eq {o : Ontology} {idx : LocalityIndex} {egoIdx? : Option ABoxEgoIndex}
    {ax ax' : Axiom} (h : checkAxGeneral o idx egoIdx? ax = some (some ax')) : ax' = ax := by
  unfold checkAxGeneral at h
  dsimp only at h
  cases hb : egoProves egoIdx? ax
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨e, -, he⟩ := Option.map_eq_some_iff.mp h
    cases e
    · cases he
    · cases he; rfl
  · simp only [hb, ↓reduceIte] at h
    cases h; rfl

theorem checkAxRuntime_eq {o : Ontology} {idx : LocalityIndex} {tctx? : Option TBoxFastCtx}
    {egoIdx? : Option ABoxEgoIndex} {ax ax' : Axiom}
    (h : checkAxRuntime o idx tctx? egoIdx? ax = some (some ax')) : ax' = ax := by
  unfold checkAxRuntime at h
  split at h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h; rfl
      · exact checkAxGeneral_eq h
    · exact checkAxGeneral_eq h
  · exact checkAxGeneral_eq h

theorem egoProves_sound {o : Ontology} {egoIdx? : Option ABoxEgoIndex}
    (he : EgoOK o egoIdx?) {ax : Axiom} (h : egoProves egoIdx? ax = true) :
    Entails realDatatypeMap o [ax] := by
  unfold egoProves at h
  cases egoIdx? with
  | none => simp at h
  | some eidx =>
    revert h
    cases hs : axSeedInds ax with
    | nil => intro h; simp at h
    | cons s0 ss =>
      intro h
      simp only [beq_iff_eq] at h
      have hego : ∀ a ∈ eidx.egoOntology (s0 :: ss), a ∈ o := egoOntology_sub he _
      have hsub := (extractBotModuleFast_valid (eidx.egoOntology (s0 :: ss)) (axiomSig ax)).subset
      have hx : ∀ a ∈ (extractBotModuleFast (eidx.egoOntology (s0 :: ss)) (axiomSig ax)).1, a ∈ o :=
        fun a ha => hego a (hsub a ha)
      exact entails_mono hx ((Justification.decidesAxiomEntails_fast h).mp rfl)

theorem checkAxGeneral_sound {o : Ontology} {idx : LocalityIndex}
    {egoIdx? : Option ABoxEgoIndex} (he : EgoOK o egoIdx?) {ax ax' : Axiom}
    (h : checkAxGeneral o idx egoIdx? ax = some (some ax')) :
    Entails realDatatypeMap o [ax] := by
  unfold checkAxGeneral at h
  dsimp only at h
  cases hb : egoProves egoIdx? ax
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨e, he', hee⟩ := Option.map_eq_some_iff.mp h
    cases e
    · cases hee
    · have hv := extractBotModuleWithIndex_valid idx o (axiomSig ax)
      have := (Justification.decidesAxiomEntails_fast he').mp rfl
      exact (hv.entails_iff (fun q hq' => by
        rw [List.mem_singleton.mp hq']; exact Sig.Subset.refl _)).mpr this
  · exact egoProves_sound he hb

theorem tctxOK_build {o : Ontology} {p : Problem} : TctxOK o (buildTBoxFastCtx o p) := by
  intro t ht a ha
  unfold buildTBoxFastCtx at ht
  simp only [bind, Option.bind] at ht
  split at ht
  · cases ht
  · split at ht
    · cases ht
    · rename_i checks _
      split at ht
      · cases ht
      · simp only [pure, Option.some.injEq] at ht
        subst ht
        exact (List.mem_filter.mp ha).1

theorem checkAxRuntime_sound {o : Ontology} {idx : LocalityIndex}
    {tctx? : Option TBoxFastCtx} (ht : TctxOK o tctx?) {egoIdx? : Option ABoxEgoIndex}
    (he : EgoOK o egoIdx?) {ax ax' : Axiom}
    (h : checkAxRuntime o idx tctx? egoIdx? ax = some (some ax')) :
    Entails realDatatypeMap o [ax] := by
  unfold checkAxRuntime at h
  split at h
  · rename_i r s tctx
    split at h
    · cases h
    · dsimp only at h
      split at h
      · rename_i hT
        simp only [beq_iff_eq] at hT
        have hv := extractBotModuleWithIndex_valid tctx.tboxIdx tctx.tboxOnt
          (axiomSig (.subObjectProperty (.named r) (.named s)))
        have hx : ∀ a ∈ (extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt
            (axiomSig (.subObjectProperty (.named r) (.named s)))).1, a ∈ o :=
          fun a ha => ht tctx rfl a (hv.subset a ha)
        exact entails_mono hx ((Justification.decidesAxiomEntails_fast hT).mp rfl)
      · exact checkAxGeneral_sound he h
    · exact checkAxGeneral_sound he h
  · exact checkAxGeneral_sound he h

theorem checkBatchRuntime_sound {o : Ontology} {idx : LocalityIndex}
    {tctx? : Option TBoxFastCtx} (ht : TctxOK o tctx?) {egoIdx? : Option ABoxEgoIndex}
    (he : EgoOK o egoIdx?) {w : Nat} {cands L : List Axiom} (hc : ∀ c ∈ cands, CandOK c)
    (h : checkBatchRuntime o idx tctx? egoIdx? w cands = some L) : ∀ ax ∈ L, Inferred o ax := by
  unfold checkBatchRuntime at h
  rw [mapIndependent_eq] at h
  obtain ⟨rows, hrows, rfl⟩ := Option.map_eq_some_iff.mp h
  intro ax hax
  obtain ⟨r, hr, hra⟩ := List.mem_filterMap.mp hax
  obtain ⟨x, hx, hxr⟩ := (mapM_some_spec _ _ hrows).1 r hr
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hx
  have hra' : r = some ax := hra
  rw [hra'] at hxr
  have hceq := checkAxRuntime_eq hxr
  subst hceq
  exact ⟨checkAxRuntime_sound ht he hxr, hc _ hcm⟩

theorem checkAxGeneral_complete {o : Ontology} {idx : LocalityIndex}
    {egoIdx? : Option ABoxEgoIndex} {ax : Axiom} {r : Option Axiom}
    (h : checkAxGeneral o idx egoIdx? ax = some r)
    (hent : Entails realDatatypeMap o [ax]) : r = some ax := by
  unfold checkAxGeneral at h
  dsimp only at h
  cases hb : egoProves egoIdx? ax
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨e, he', hr⟩ := Option.map_eq_some_iff.mp h
    cases e with
    | true => simpa using hr.symm
    | false =>
      have hv := extractBotModuleWithIndex_valid idx o (axiomSig ax)
      have hmod := (hv.entails_iff (fun q hq' => by
        rw [List.mem_singleton.mp hq']; exact Sig.Subset.refl _)).mp hent
      have htrue := (Justification.decidesAxiomEntails_fast he').mpr hmod
      cases htrue
  · simp only [hb, ↓reduceIte, Option.some.injEq] at h
    exact h.symm

theorem checkBatchRuntime_complete {o : Ontology} {idx : LocalityIndex}
    {egoIdx? : Option ABoxEgoIndex} {w : Nat} {cands L : List Axiom}
    (h : checkBatchRuntime o idx none egoIdx? w cands = some L)
    {ax : Axiom} (hmem : ax ∈ cands) (hent : Entails realDatatypeMap o [ax]) :
    ax ∈ L := by
  unfold checkBatchRuntime at h
  rw [mapIndependent_eq] at h
  obtain ⟨rows, hrows, rfl⟩ := Option.map_eq_some_iff.mp h
  have hcheck : checkAxRuntime o idx none egoIdx? ax = checkAxGeneral o idx egoIdx? ax := by
    cases ax with
    | subObjectProperty r s => cases r <;> cases s <;> rfl
    | _ => rfl
  obtain ⟨r, hrm, hr⟩ := (mapM_some_spec _ _ hrows).2 (checkAxRuntime o idx none egoIdx? ax)
    (List.mem_map.mpr ⟨ax, hmem, rfl⟩)
  change checkAxRuntime o idx none egoIdx? ax = some r at hr
  rw [hcheck] at hr
  have hreq := checkAxGeneral_complete hr hent
  subst hreq
  exact List.mem_filterMap.mpr ⟨some ax, hrm, rfl⟩

theorem modelRefutes_not_entails {o : Ontology} {m : SROIQD.SROIQDModel} (hm : Classifiers.ModelOf o m)
    {ax : Axiom} (h : modelRefutes (SROIQD.ModelIndex.build m) ax = true) :
    ¬ Entails realDatatypeMap o [ax] := by
  intro hentR
  have hent := (entails_real_iff_all o _).mpr hentR
  obtain ⟨defs, p, hn, hmod⟩ := hm
  obtain ⟨hlit, hbi, hsatO⟩ := Normalize.normalizeWithDefs_satisfies_bwd hn m.toInterpretation hmod
  obtain ⟨assign, hq⟩ := hent _ (satisfies_models hsatO)
  have hs := hq _ (List.mem_singleton_self _)
  unfold modelRefutes at h
  split at h
  · rename_i r a b
    simp only [SROIQD.ModelIndex.edgeSet_eq, SROIQD.ModelIndex.indVal_eq, Bool.and_eq_true, bne_iff_ne,
      Bool.not_eq_true'] at h
    change m.toInterpretation.objectProperties r (m.indVal (.named a)) (m.indVal (.named b)) at hs
    simp only [h.1, ↓reduceIte] at hs
    by_cases hb : r = bottomObjectProperty
    · simp [hb] at hs
    · simp only [hb, ↓reduceIte] at hs
      rw [h.2] at hs; cases hs
  · rename_i a b
    simp only [SROIQD.ModelIndex.indVal_eq, bne_iff_ne] at h
    simp [axiomHolds, Interpretation.withAnonymous] at hs
    exact h hs.1
  · cases h

theorem pruneByModel_sub {o : Ontology} {cands : List Axiom} {ax : Axiom} (h : ax ∈ pruneByModel o cands) :
    ax ∈ cands := by
  unfold pruneByModel at h
  split at h
  · exact (List.mem_filter.mp h).1
  · exact h

theorem mem_pruneByModel {o : Ontology} {cands : List Axiom} {ax : Axiom} (h : ax ∈ cands)
    (hent : Entails realDatatypeMap o [ax]) : ax ∈ pruneByModel o cands := by
  unfold pruneByModel
  split
  · rename_i m p hv
    refine List.mem_filter.mpr ⟨h, ?_⟩
    cases hr : modelRefutes (SROIQD.ModelIndex.build m) ax with
    | false => rfl
    | true => exact absurd hent (modelRefutes_not_entails (Classifiers.proposeVerifiedModel_modelOf hv) hr)
  · exact h

theorem pruneIfMany_sub {n : Nat} {o : Ontology} {cands : List Axiom} {ax : Axiom}
    (h : ax ∈ pruneIfMany n o cands) : ax ∈ cands := by
  unfold pruneIfMany at h
  split at h
  · exact pruneByModel_sub h
  · exact h

theorem mem_pruneIfMany {n : Nat} {o : Ontology} {cands : List Axiom} {ax : Axiom} (h : ax ∈ cands)
    (hent : Entails realDatatypeMap o [ax]) : ax ∈ pruneIfMany n o cands := by
  unfold pruneIfMany
  split
  · exact mem_pruneByModel h hent
  · exact h

theorem checkUpTo_eq {n : Nat} {o : Ontology} {idx : LocalityIndex} {w : Nat} {cands L : List Axiom}
    (h : checkUpTo n o idx w cands = some L) : checkBatchRuntime o idx none none w cands = some L := by
  unfold checkUpTo at h
  split at h
  · cases h
  · exact h

theorem checkBatchPruned_sound {o : Ontology} {idx : LocalityIndex} {egoIdx? : Option ABoxEgoIndex}
    (he : EgoOK o egoIdx?) {w : Nat} {cands L : List Axiom} (hc : ∀ c ∈ cands, CandOK c)
    (h : checkBatchPruned o idx egoIdx? w cands = some L) : ∀ ax ∈ L, Inferred o ax := by
  unfold checkBatchPruned at h
  simp only [mapIndependent_eq] at h
  obtain ⟨rows, hrows, rfl⟩ := Option.map_eq_some_iff.mp h
  intro ax hax
  rcases List.mem_append.mp hax with hp | hr
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hy, hb⟩ := List.mem_filter.mp hy
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hy
    have hg : checkAxGeneral o idx egoIdx? c = some (some c) := by
      unfold checkAxGeneral
      simp only [show egoProves egoIdx? c = true from hb, ↓reduceIte]
    exact ⟨checkAxGeneral_sound he hg, hc _ (pruneIfMany_sub hcm)⟩
  · refine checkBatchRuntime_sound (tctx? := none) (egoIdx? := none) (fun _ h => by cases h) trivial
      (fun c hcm => ?_) (checkUpTo_eq hrows) ax hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (pruneIfMany_sub hcm)
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
    exact hc _ (pruneIfMany_sub hd)

theorem checkBatchPruned_complete {o : Ontology} {idx : LocalityIndex}
    {egoIdx? : Option ABoxEgoIndex} {w : Nat} {cands L : List Axiom}
    (h : checkBatchPruned o idx egoIdx? w cands = some L)
    {ax : Axiom} (hmem : ax ∈ cands) (hent : Entails realDatatypeMap o [ax]) : ax ∈ L := by
  unfold checkBatchPruned at h
  simp only [mapIndependent_eq] at h
  obtain ⟨rows, hrows, rfl⟩ := Option.map_eq_some_iff.mp h
  have hT : (ax, egoProves egoIdx? ax) ∈
      (pruneIfMany 32 o cands).map fun ax => (ax, egoProves egoIdx? ax) :=
    List.mem_map.mpr ⟨ax, mem_pruneIfMany hmem hent, rfl⟩
  cases hb : egoProves egoIdx? ax with
  | true => exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hT, hb⟩, rfl⟩)
  | false =>
    refine List.mem_append_right _ (checkBatchRuntime_complete (checkUpTo_eq hrows)
      (mem_pruneIfMany (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hT, ?_⟩, rfl⟩) hent) hent)
    simp [hb]

/-- `freshAxioms` loses nothing: every axiom in `raw` is either already asserted in `o` or written. -/
theorem mem_freshAxioms_complete {o : Ontology} {raw : List Axiom} {ax : Axiom}
    (h : ax ∈ raw) : ax ∈ o ∨ ax ∈ Materialize.freshAxioms o raw := by
  unfold Materialize.freshAxioms
  have hA : ∀ k a, a ∈ (o.foldl (fun (m : Std.HashMap String (List Axiom)) x =>
      let k := FunctionalSyntax.renderAxiom x; m.insert k (x :: m.getD k [])) {}).getD k [] →
      a ∈ o := by
    have aux : ∀ (L : List Axiom) (m : Std.HashMap String (List Axiom)),
        (∀ k a, a ∈ m.getD k [] → a ∈ o) → (∀ x ∈ L, x ∈ o) →
        ∀ k a, a ∈ (L.foldl (fun (m : Std.HashMap String (List Axiom)) x =>
          let k := FunctionalSyntax.renderAxiom x; m.insert k (x :: m.getD k [])) m).getD k [] →
        a ∈ o := by
      intro L
      induction L with
      | nil => intro m hm _ k a ha; exact hm k a ha
      | cons x xs ih =>
        intro m hm hL
        apply ih _ _ (fun y hy => hL y (List.mem_cons_of_mem _ hy))
        intro k a ha
        simp only [Std.HashMap.getD_insert] at ha
        split at ha
        · rcases List.mem_cons.mp ha with rfl | ha'
          · exact hL a List.mem_cons_self
          · exact hm _ a ha'
        · exact hm k a ha
    exact aux o {} (fun _ _ h => by simp at h) (fun _ h => h)
  let A := o.foldl (fun (m : Std.HashMap String (List Axiom)) a =>
    let k := FunctionalSyntax.renderAxiom a; m.insert k (a :: m.getD k [])) {}
  have hfold : ∀ (L : List Axiom) (acc : Std.HashMap String (List Axiom) × Array Axiom),
      (∀ k a, a ∈ acc.1.getD k [] → a ∈ acc.2.toList) →
      ∀ a, (a ∈ acc.2.toList ∨ a ∈ L) →
        a ∈ o ∨ a ∈ (L.foldl (fun (acc : Std.HashMap String (List Axiom) × Array Axiom) ax =>
          let k := FunctionalSyntax.renderAxiom ax
          if !(A.getD k []).contains ax && !(acc.1.getD k []).contains ax then
            (acc.1.insert k (ax :: acc.1.getD k []), acc.2.push ax)
          else acc) acc).2.toList := by
    intro L
    induction L with
    | nil =>
      intro acc _ a ha
      rcases ha with h1 | h2
      · exact Or.inr h1
      · cases h2
    | cons x xs ih =>
      intro acc hinv a ha
      let step :=
        let k := FunctionalSyntax.renderAxiom x
        if !(A.getD k []).contains x && !(acc.1.getD k []).contains x then
          (acc.1.insert k (x :: acc.1.getD k []), acc.2.push x)
        else acc
      have hinv' : ∀ k b, b ∈ step.1.getD k [] → b ∈ step.2.toList := by
        intro k b hb
        dsimp only [step] at hb ⊢
        split at hb
        · rename_i hc; simp only [hc, ↓reduceIte, Std.HashMap.getD_insert] at hb ⊢
          simp only [Array.toList_push, List.mem_append, List.mem_singleton]
          split at hb
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact Or.inr rfl
            · exact Or.inl (hinv _ b hb')
          · exact Or.inl (hinv k b hb)
        · rename_i hc; simp only [hc] at hb ⊢; exact hinv k b hb
      have hsub : ∀ b, b ∈ acc.2.toList → b ∈ step.2.toList := by
        intro b hb; dsimp only [step]; split
        · simp [hb]
        · exact hb
      rcases ha with hacc | hxs
      · exact ih step hinv' a (Or.inl (hsub a hacc))
      · rcases List.mem_cons.mp hxs with rfl | htail
        · by_cases hInA : (A.getD (FunctionalSyntax.renderAxiom a) []).contains a = true
          · exact Or.inl (hA _ _ (List.contains_iff_mem.mp hInA))
          · by_cases hInAcc : (acc.1.getD (FunctionalSyntax.renderAxiom a) []).contains a = true
            · exact ih step hinv' a (Or.inl (hsub a (hinv _ a (List.contains_iff_mem.mp hInAcc))))
            · have haStep : a ∈ step.2.toList := by
                dsimp only [step]
                have h1 : a ∉ A.getD (FunctionalSyntax.renderAxiom a) [] := fun hm => hInA (List.contains_iff_mem.mpr hm)
                have h2 : a ∉ acc.1.getD (FunctionalSyntax.renderAxiom a) [] := fun hm => hInAcc (List.contains_iff_mem.mpr hm)
                simp [h1, h2]
              exact ih step hinv' a (Or.inl haStep)
        · exact ih step hinv' a (Or.inr htail)
  exact hfold raw ({}, #[]) (fun _ _ h => by simp at h) ax (Or.inr h)

theorem holdsOriented_converse {dm : DatatypeMap} {I : Interpretation dm} (r : Sabrina.ALC.OrientedRole)
    (x y : I.Object) : holdsOriented I (Sabrina.ALC.converse r) x y ↔ holdsOriented I r y x := by
  obtain ⟨r1, r2⟩ := r
  cases r2 <;> simp [Sabrina.ALC.converse, holdsOriented]

theorem roleClosure_pmodel {dm : DatatypeMap} {p : Problem} {I : Interpretation dm} (hm : p.Models I)
    {r s : Sabrina.ALC.OrientedRole} (h : (r, s) ∈ Sabrina.ALC.roleClosure p.rules) :
    ∀ x y, holdsOriented I r x y → holdsOriented I s x y := by
  refine Sabrina.ALCH.close_sound (R := fun a b => ∀ x y, holdsOriented I a x y → holdsOriented I b x y)
    (fun {a b} hab => ?_) (fun h1 h2 x y hx => h2 x y (h1 x y hx)) h
  rcases List.mem_append.mp hab with hab | hab
  · exact fun x y hx => hm.rules (a, b) hab x y hx
  · obtain ⟨⟨a', b'⟩, hab', he⟩ := List.mem_map.mp hab
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    intro x y hx
    rw [holdsOriented_converse] at hx ⊢
    exact hm.rules (a', b') hab' y x hx

theorem mem_toldSub {rules : Sabrina.ALC.RoleTheory} {r1 s1 : IRI}
    (h : (r1, s1) ∈ rules.foldl (fun (acc : Std.HashSet (IRI × IRI)) (rs : Sabrina.ALC.OrientedRole ×
      Sabrina.ALC.OrientedRole) => if !rs.1.2 && !rs.2.2 && rs.1.1 != rs.2.1 then acc.insert (rs.1.1, rs.2.1)
      else acc) {}) :
    ((r1, false), (s1, false)) ∈ rules := by
  have key : ∀ (L : Sabrina.ALC.RoleTheory) (acc : Std.HashSet (IRI × IRI)),
      (r1, s1) ∈ L.foldl (fun (acc : Std.HashSet (IRI × IRI)) (rs : Sabrina.ALC.OrientedRole ×
        Sabrina.ALC.OrientedRole) => if !rs.1.2 && !rs.2.2 && rs.1.1 != rs.2.1 then
          acc.insert (rs.1.1, rs.2.1) else acc) acc →
      (r1, s1) ∈ acc ∨ ((r1, false), (s1, false)) ∈ L := by
    intro L
    induction L with
    | nil => intro acc h; exact .inl h
    | cons rs rest ih =>
      intro acc h
      rcases ih _ h with h | h
      · dsimp only at h
        split at h
        · rename_i hc
          rcases Std.HashSet.mem_insert.mp h with he | h
          · simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hc
            simp only [beq_iff_eq, Prod.mk.injEq] at he
            obtain ⟨⟨r, rb⟩, ⟨s, sb⟩⟩ := rs
            simp only at hc he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨⟨rfl, rfl⟩, -⟩ := hc
            exact .inr (List.mem_cons_self ..)
          · exact .inl h
        · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
  rcases key rules {} h with h | h
  · simp at h
  · exact h

theorem materializeSubProps_sound {o : Ontology} {props : List IRI}
    {idx : LocalityIndex} {tctx? : Option TBoxFastCtx} (_ht : TctxOK o tctx?)
    {egoIdx? : Option ABoxEgoIndex} (he : EgoOK o egoIdx?)
    {midx? : Option (Sigma fun m => Problem × ModelIndex m)} (hmi : MidxOK o midx?) {w : Nat}
    {L : List Axiom} (h : materializeSubProps o props idx tctx? egoIdx? midx? w = some L) :
    ∀ ax ∈ L, Inferred o ax := by
  unfold materializeSubProps at h
  dsimp only at h
  obtain ⟨checked, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  intro ax hax
  rcases List.mem_append.mp hax with hax | hax
  · obtain ⟨⟨r1, s1⟩, hrs, rfl⟩ := List.mem_map.mp hax
    have htold := (List.mem_filter.mp hrs).2
    refine ⟨?_, rfl⟩
    revert htold
    cases hmid : midx? with
    | none => intro htold; simp [toldSubOf] at htold
    | some x =>
      intro htold
      obtain ⟨m, p, mi⟩ := x
      simp only [toldSubOf] at htold
      obtain ⟨defs, hn⟩ := hmi _ hmid
      have hmem := mem_toldSub (Std.HashSet.contains_iff_mem.mp htold)
      apply entails_of_pmodels_real hn
      intro I hm x y hxy
      have := roleClosure_pmodel hm hmem x y (by simpa [holdsOriented, objectHolds] using hxy)
      simpa [holdsOriented, objectHolds] using this
  · exact checkBatchRuntime_sound (tctx? := none) (fun _ h => by cases h) he (fun c hcm => by
      obtain ⟨rs, -, rfl⟩ := List.mem_map.mp hcm
      exact rfl) hc ax hax

theorem materializeObjAssertions_sound {o : Ontology}
    {props inds : List IRI} {idx : LocalityIndex} {tctx? : Option TBoxFastCtx} (ht : TctxOK o tctx?)
    {egoIdx? : Option ABoxEgoIndex} (he : EgoOK o egoIdx?)
    {midx? : Option (Sigma fun m => Problem × ModelIndex m)} {closure? : Option CState}
    (hcl : CloOK o closure?) {w : Nat} {L : List Axiom}
    (h : materializeObjAssertions o props inds idx tctx? egoIdx? midx? closure? w = some L) :
    ∀ ax ∈ L, Inferred o ax := by
  unfold materializeObjAssertions at h
  have hcand : ∀ (cands : List Axiom), (∀ c ∈ cands, ∃ e : IRI × IRI × IRI,
      c = .objectAssertion (.named e.1) (.named e.2.1) (.named e.2.2)) → ∀ c ∈ cands, CandOK c := by
    intro cands hall c hc
    obtain ⟨e, rfl⟩ := hall c hc
    exact rfl
  split at h
  · obtain ⟨checked, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    intro ax hax
    rcases List.mem_append.mp hax with hax | hax
    · obtain ⟨⟨r, a, b⟩, he', rfl⟩ := List.mem_map.mp hax
      have htold := (List.mem_filter.mp he').2
      refine ⟨?_, rfl⟩
      revert htold
      cases hclo : closure? with
      | none => intro htold; simp at htold
      | some cl =>
        intro htold
        obtain ⟨defs, p, hn, hcs⟩ := hcl cl hclo
        apply entails_of_pmodels_real hn
        intro I hm
        exact (hcs I hm).2.1 r a b (Std.HashSet.contains_iff_mem.mp htold)
    · exact checkBatchRuntime_sound ht he (hcand _ (fun c hcm => by
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp hcm
        exact ⟨e, rfl⟩)) hc ax hax
  · exact checkBatchRuntime_sound ht he (hcand _ (fun c hcm => by
      obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hcm
      obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hr
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      exact ⟨(r, a, b), rfl⟩)) h

theorem materializeSameInds_sound {o : Ontology} {inds : List IRI}
    {idx : LocalityIndex} {tctx? : Option TBoxFastCtx} (_ht : TctxOK o tctx?)
    {egoIdx? : Option ABoxEgoIndex} (he : EgoOK o egoIdx?)
    {midx? : Option (Sigma fun m => Problem × ModelIndex m)} {w : Nat} {L : List Axiom}
    (h : materializeSameInds o inds idx tctx? egoIdx? midx? w = some L) :
    ∀ ax ∈ L, Inferred o ax := by
  unfold materializeSameInds at h
  exact checkBatchRuntime_sound (tctx? := none) (fun _ h => by cases h) he (fun c hcm => by
    obtain ⟨ab, -, rfl⟩ := List.mem_map.mp hcm
    exact rfl) h

theorem satThenFast_exact {o : Ontology} {b : Bool} (h : satThenFast o = some b) :
    b = true ↔ Satisfiable realDatatypeMap o := by
  unfold satThenFast at h
  split at h
  · rename_i hinc
    cases h
    simp only [Bool.false_eq_true, false_iff]
    exact fun hs => isOntologyInconsistentBySat_unsat hinc ((satisfiable_real_iff_all o).mpr hs)
  · exact fastConsistencyCheck_exact h

theorem checkOnModule_sound {part : Ontology} {idx : LocalityIndex} {ax : Axiom}
    (h : checkOnModule part idx ax = some true) : Entails realDatatypeMap part [ax] := by
  unfold checkOnModule at h
  have hv := extractBotModuleWithIndex_valid idx part (axiomSig ax)
  exact entails_mono (fun a ha => hv.subset a ha)
    ((decidesAxiomEntails_iff (fun hs => satThenFast_exact hs) h).mp rfl)

theorem checkTiered_sound {o : Ontology} {idx : LocalityIndex} :
    ∀ {parts : List (Ontology × LocalityIndex)}, (∀ q ∈ parts, ∀ a ∈ q.1, a ∈ o) →
    ∀ {w : Nat} {cands L : List Axiom}, (∀ c ∈ cands, CandOK c) →
    checkTiered o idx parts w cands = some L → ∀ ax ∈ L, Inferred o ax
  | [], _, _, cands, L, hc, h => by
    unfold checkTiered at h
    rw [mapIndependent_eq] at h
    obtain ⟨rows, hrows, rfl⟩ := Option.map_eq_some_iff.mp h
    intro ax hax
    obtain ⟨⟨ax', b⟩, hr, hra⟩ := List.mem_filterMap.mp hax
    obtain ⟨x, hx, hxr⟩ := (mapM_some_spec _ _ hrows).1 _ hr
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b', hb', hpair⟩ := Option.map_eq_some_iff.mp hxr
    cases hpair
    cases b
    · cases hra
    · cases hra
      exact ⟨checkOnModule_sound hb', hc _ hcm⟩
  | (part, partIdx) :: more, hparts, w, cands, L, hc, h => by
    unfold checkTiered at h
    obtain ⟨viaMore, hM, rfl⟩ := Option.map_eq_some_iff.mp h
    intro ax hax
    rcases List.mem_append.mp hax with hax | hax
    · rw [mapIndependent_eq] at hax
      obtain ⟨r, hr, hra⟩ := List.mem_filterMap.mp hax
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hr
      split at hra
      · rename_i ax' hxr
        cases hra
        simp only [Prod.mk.injEq] at hxr
        obtain ⟨rfl, hb⟩ := hxr
        exact ⟨entails_mono (hparts _ (List.mem_cons_self ..)) (checkOnModule_sound hb), hc _ hcm⟩
      · cases hra
    · exact checkTiered_sound (fun q hq => hparts q (List.mem_cons_of_mem _ hq))
        (fun c hcm => hc c (List.mem_filter.mp hcm).1) hM ax hax

/-- A data property below the bottom one is below every data property. -/
theorem entails_subData_of_bottom {d : DatatypeMap} {o : Ontology} {r s : IRI}
    (h : Entails d o [.subDataProperty r bottomDataProperty]) :
    Entails d o [.subDataProperty r s] := by
  intro i hm
  obtain ⟨assign, hs⟩ := h i hm
  refine ⟨assign, fun ax hax => ?_⟩
  rw [List.mem_singleton.mp hax]
  intro x y hxy
  exact absurd (hs _ (List.mem_singleton_self _) x y hxy)
    ((i.withAnonymous assign).bottomDataExt x y)

/-- Every inferred `SubDataPropertyOf` axiom is entailed: each one passed an exact check
    (`counterexample_branches_sat_iff`, fresh-data-property case) on a part of `o`, or its
    property was proved empty. -/
theorem materializeSubDataProps_sound {o : Ontology} {decls : List EntityDecl} {w : Nat}
    {tctx? : Option TBoxFastCtx} (ht : TctxOK o tctx?) {L : List Axiom}
    (h : materializeSubDataProps o decls w tctx? = some L) : ∀ ax ∈ L, Inferred o ax := by
  unfold materializeSubDataProps at h
  simp only [Observability.timed_eq] at h
  split at h
  · cases h; intro ax hax; cases hax
  obtain ⟨empties, hE, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨checked, hC, rfl⟩ := Option.map_eq_some_iff.mp h
  have htb : ∀ q ∈ (match tctx? with
      | some tctx => [(tctx.tboxOnt, tctx.tboxIdx)]
      | none => []), ∀ a ∈ q.1, a ∈ o := by
    intro q hq a ha
    cases htc : tctx? with
    | none => rw [htc] at hq; cases hq
    | some tctx =>
      rw [htc] at hq
      rw [List.mem_singleton.mp hq] at ha
      exact ht tctx htc a ha
  have hsubT : ∀ a ∈ o.filter (fun
      | .subDataProperty .. | .equivalentDataProperties .. => true
      | _ => false), a ∈ o := fun a ha => (List.mem_filter.mp ha).1
  intro ax hax
  rcases List.mem_append.mp hax with hax | hax
  · obtain ⟨e, he, hax⟩ := List.mem_flatMap.mp hax
    have hinf := checkTiered_sound htb (fun c hc => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc; rfl) hE e he
    split at hax
    · split at hax
      · rename_i heq
        have he' := beq_iff_eq.mp heq
        obtain ⟨s, -, rfl⟩ := List.mem_map.mp hax
        rw [he'] at hinf
        exact ⟨entails_subData_of_bottom hinf.1, rfl⟩
      · cases hax
    · cases hax
  · refine checkTiered_sound (fun q hq => ?_) (fun c hc => ?_) hC ax hax
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hsubT
      · exact htb q hq
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc; rfl

/-- A data assertion is a fine candidate: it mentions no anonymous individual. -/
theorem candOK_data (dp a : IRI) (lit : Literal) : CandOK (.dataAssertion dp (.named a) lit) := rfl

theorem materializeDataAssertions_sound {o : Ontology}
    {decls : List EntityDecl} {inds : List IRI} {idx : LocalityIndex} {tctx? : Option TBoxFastCtx}
    (ht : TctxOK o tctx?) {egoIdx? : Option ABoxEgoIndex} (he : EgoOK o egoIdx?)
    {midx? : Option (Sigma fun m => Problem × ModelIndex m)} {closure? : Option CState}
    (hcl : CloOK o closure?) {w : Nat} {L : List Axiom}
    (h : materializeDataAssertions o decls inds idx tctx? egoIdx? midx? closure? w = some L) :
    ∀ ax ∈ L, Inferred o ax := by
  unfold materializeDataAssertions at h
  dsimp only at h
  split at h
  · cases h; intro ax hax; cases hax
  · split at h
    · obtain ⟨checked, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      intro ax hax
      rcases List.mem_append.mp hax with hax | hax
      · obtain ⟨⟨dp, a, lit⟩, hcm, rfl⟩ := List.mem_map.mp hax
        have htold := (List.mem_filter.mp hcm).2
        refine ⟨?_, rfl⟩
        revert htold
        cases hclo : closure? with
        | none =>
          intro htold
          unfold toldDataHas at htold
          split at htold <;> simp at htold
        | some cl =>
          intro htold
          unfold toldDataHas at htold
          split at htold
          · rename_i v hv
            obtain ⟨defs, p, hn, hcs⟩ := hcl cl hclo
            apply entails_of_pmodels_real hn
            intro I hm
            have := ((hcs I hm).2.2.2.2.1 dp a v (List.contains_iff_mem.mp htold)).2
            show I.dataProperties dp (I.individuals (.named a)) (I.literalValue lit)
            rw [I.lexicalAgreement lit (.inl v) (realDatatypeMap_lexical lit v hv)]
            exact this
          · cases htold
      · exact checkBatchRuntime_sound ht he (fun c hcm => by
          obtain ⟨⟨dp, a, lit⟩, -, rfl⟩ := List.mem_map.mp hcm
          exact candOK_data dp a lit) hc ax hax
    · exact checkBatchRuntime_sound ht he (fun c hcm => by
        obtain ⟨dp, -, h1⟩ := List.mem_flatMap.mp hcm
        obtain ⟨a, -, h2⟩ := List.mem_flatMap.mp h1
        obtain ⟨lit, -, rfl⟩ := List.mem_map.mp h2
        exact candOK_data dp a lit) h

/-! ## 4. Extra entailments and the materializer -/

theorem proposeVerifiedModel_normalize {o : Ontology} {m : SROIQDModel} {q : Problem}
    (h : proposeVerifiedModel o = some (m, q)) : ∃ defs, normalizeWithDefs o = some (defs, q) := by
  unfold proposeVerifiedModel at h
  cases hn : normalizeWithDefs o with
  | none => simp [hn] at h
  | some dp =>
    obtain ⟨defs, p⟩ := dp
    simp only [hn] at h
    split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact ⟨defs, rfl⟩
        · cases h
      · cases h
    · cases h

theorem materializeExtraRuntime_sound {o : Ontology} (hA : RealAgree o)
    {decls : List EntityDecl} {props inds : List IRI} {hier : ClassHierarchy} {NC : List IRI}
    (hh : HierarchyCorrect realDatatypeMap o NC hier) (hcon : hier.consistent = true)
    {opts : MaterializeOptions} {vm? : Option (SROIQDModel × Problem)}
    (hvm : ∀ m p, vm? = some (m, p) → ∃ defs, normalizeWithDefs o = some (defs, p)) {w : Nat}
    {L : List Axiom} (h : materializeExtraRuntime o decls props inds hier opts vm? w = some L) :
    ∀ ax ∈ L, Inferred o ax := by
  unfold materializeExtraRuntime at h
  have ht : TctxOK o (extraTctx o vm?) := by
    intro t htt
    unfold extraTctx at htt
    cases hv : vm? with
    | none => rw [hv] at htt; cases htt
    | some mp => rw [hv] at htt; exact tctxOK_build t htt
  have he : EgoOK o (extraEgo o inds) := by
    unfold extraEgo
    split
    · exact egoSound_build o
    · trivial
  have hmi : MidxOK o (extraMidx vm?) := by
    intro x hx
    obtain ⟨⟨m, p⟩, hv, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact hvm m p hv
  have hs := supersSound_of_hierarchy hA hh hcon
  have hcl : CloOK o (extraClosure opts vm? hier inds) := by
    intro cl hcl
    unfold extraClosure at hcl
    split at hcl
    · obtain ⟨⟨m, p⟩, hv, rfl⟩ := Option.map_eq_some_iff.mp hcl
      obtain ⟨defs, hn⟩ := hvm m p hv
      refine ⟨defs, p, hn, fun I hm => checkClosureLog_sound_real hm (fun x y hxy z hz => ?_) _⟩
      exact (normalizeWithDefs_entails_subClass_iff_models (dm := realDatatypeMap)
        (fun _ ht => ht) (fun d => SROIQD.Termination.WiderData.lowerSmallRanges_real_iff d)
        hn x y).mp ((hA.sub x y).mp (hs x y hxy)) I hm z hz
    · cases hcl
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨sub, hsub, obj, hobj, same, hsame, dat, hdat, rfl⟩ := h
  have hpart : ∀ (b : Bool) (X : Unit → Option (List Axiom)) (Y : List Axiom),
      (∀ L, X () = some L → ∀ ax ∈ L, Inferred o ax) →
      optPart b X = some Y → ∀ ax ∈ Y, Inferred o ax := by
    intro b X Y hX hY
    unfold optPart at hY
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hY
      subst hY; intro ax hax; cases hax
    · exact hX Y hY
  have h1 := hpart _ _ _ (fun L hL => materializeSubProps_sound ht he hmi hL) hsub
  have h2 := hpart _ _ _ (fun L hL => materializeObjAssertions_sound ht he hcl hL) hobj
  have h3 := hpart _ _ _ (fun L hL => materializeSameInds_sound ht he hL) hsame
  have h4 := hpart _ _ _ (fun L hL => materializeDataAssertions_sound ht he hcl hL) hdat
  intro ax hax
  simp only [List.mem_append] at hax
  rcases hax with ((hax | hax) | hax) | hax
  · exact h1 ax hax
  · exact h2 ax hax
  · exact h3 ax hax
  · exact h4 ax hax

end Sabrina.OWL2.Materialize

namespace Sabrina.OWL2.CoupledMaterialize

open Sabrina.OWL2
open Sabrina.OWL2.Materialize

theorem mem_subMissingFrom {subs : List (IRI × IRI)} {opts : MaterializeOptions} {raw : List Axiom} {ax : Axiom}
    (h : ax ∈ subMissingFrom subs opts raw) :
    ∃ a b, (a, b) ∈ subs ∧ ax = .subClassOf (.named a) (.named b) := by
  unfold subMissingFrom at h
  split at h
  · obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
    split at he
    · cases he
    · cases he; exact ⟨p.1, p.2, hp, rfl⟩
  · cases h

theorem mem_typeMissingFrom {subs types : List (IRI × IRI)} {opts : MaterializeOptions} {raw : List Axiom} {ax : Axiom}
    (h : ax ∈ typeMissingFrom subs types opts raw) :
    ∃ a c, (a, c) ∈ types ∧ ax = .classAssertion (.named c) (.named a) := by
  unfold typeMissingFrom at h
  split at h
  · obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
    split at he
    · cases he
    · cases he; exact ⟨p.1, p.2, hp, rfl⟩
  · cases h

end Sabrina.OWL2.CoupledMaterialize

namespace Sabrina.OWL2.Materialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.Classifiers
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Profile
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-- **The runtime materializer is sound for the OWL 2 semantics** whenever the two datatype maps
    agree on `o` (`RealAgree o`, which holds for real-free ontologies, real-free after unfolding,
    and whenever `o.realWider = true`): an inconsistent verdict is right; otherwise the ontology is
    satisfiable, every inferred axiom is entailed and mentions no anonymous individual, and with
    the asserted axioms kept the materialized ontology has the same models as the input. -/
theorem materializeOntologyRuntime_sound {o : Ontology} {decls : List EntityDecl}
    {opts : MaterializeOptions} {w : Nat} {aux : Option IRI} {strategy : Strategy}
    {res : MaterializeResult} (hA : RealAgree o)
    (h : materializeOntologyRuntime o decls opts w aux strategy = some res) :
    (res.consistent = false → ¬ Satisfiable realDatatypeMap o) ∧
    (res.consistent = true →
      Satisfiable realDatatypeMap o ∧
      (∀ a ∈ res.inferredAxioms, Entails realDatatypeMap o [a] ∧ axiomAnonDocs a = []) ∧
      (opts.includeAsserted = true →
        ∀ i : Interpretation realDatatypeMap, models i res.materializedOntology ↔ models i o)) := by
  unfold materializeOntologyRuntime at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨hier, hcls, h⟩ := h
  have hvm : ∀ m p, proposeVerifiedModel o = some (m, p) → ∃ defs, normalizeWithDefs o = some (defs, p) :=
    fun m p hv => proposeVerifiedModel_normalize hv
  have hm0 : ∀ m, (proposeVerifiedModel o).map Prod.fst = some m → ModelOf o m := by
    intro m hm
    obtain ⟨⟨m', q⟩, hq, he⟩ := Option.map_eq_some_iff.mp hm
    cases he
    exact proposeVerifiedModel_modelOf hq
  have hp0 : ∀ p, (proposeVerifiedModel o).map Prod.snd = some p →
      ∃ defs, normalizeWithDefs o = some (defs, p) := by
    intro p hp
    obtain ⟨⟨m', q⟩, hq, he⟩ := Option.map_eq_some_iff.mp hp
    cases he
    exact hvm m' _ hq
  have hh := classifyOntologyFastWithModelRuntime_correct hA hm0 hcls
  simp only [Option.getD_none] at hh
  cases hcon : hier.consistent with
  | false =>
    rw [hcon] at h
    simp only [Bool.not_false, ↓reduceIte, pure, Option.some.injEq] at h
    subst h
    exact ⟨fun _ => hh.1 hcon, fun hc => absurd hc (by simp)⟩
  | true =>
    rw [hcon] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h
    obtain ⟨real, hreal, extra, hextra, h⟩ := h
    simp only [pure, Option.some.injEq] at h
    subst h
    obtain ⟨hSat, hUnsat, hSub⟩ := hh.2 hcon
    have hR := realizeFromHierarchyWithModelRuntime_correct hA hh hm0 hp0 hreal
    have hrc : real.consistent = true := by
      cases hr : real.consistent
      · exact absurd hSat (hR.1 hr)
      · rfl
    obtain ⟨-, hEnt, -⟩ := hR.2 hrc
    have hClsSound := materializedClassAxioms_sound opts hUnsat hSub
    have hTypSound := materializedTypeAxioms_sound opts (fun e he =>
      let h := hEnt e he; ⟨h.2.1, h.2.2⟩)
    have hExtraSound : ∀ a ∈ extra, Inferred o a := by
      unfold optPart at hextra
      split at hextra
      · exact materializeExtraRuntime_sound hA hh hcon hvm hextra
      · simp only [Option.some.injEq] at hextra
        subst hextra; intro a ha; cases ha
    have hInfSound : ∀ a ∈ freshAxioms o (materializedClassAxioms hier opts ++
        materializedTypeAxioms real opts ++
        CoupledMaterialize.subMissingFrom hier.subsumptions opts
          (materializedClassAxioms hier opts ++ materializedTypeAxioms real opts) ++
        CoupledMaterialize.typeMissingFrom hier.subsumptions
          (real.entries.flatMap fun e => e.allTypes.map fun c => (e.individual, c)) opts
          (materializedClassAxioms hier opts ++ materializedTypeAxioms real opts) ++ extra),
        Entails realDatatypeMap o [a] ∧ axiomAnonDocs a = [] := by
      intro a ha
      have hmem := mem_freshAxioms ha
      simp only [List.mem_append] at hmem
      rcases hmem with (((h1 | h2) | h3) | h4) | h5
      · exact hClsSound a h1
      · exact hTypSound a h2
      · obtain ⟨x, y, hxy, rfl⟩ := CoupledMaterialize.mem_subMissingFrom h3
        exact ⟨((hSub x y).mp hxy).2.2, by simp [axiomAnonDocs, classAnonDocs]⟩
      · obtain ⟨x, c, hxc, rfl⟩ := CoupledMaterialize.mem_typeMissingFrom h4
        obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hxc
        obtain ⟨c', hc', hpe⟩ := List.mem_map.mp hce
        simp only [Prod.mk.injEq] at hpe
        obtain ⟨rfl, rfl⟩ := hpe
        exact ⟨(((hEnt e he).2.1 c').mp hc').2, by simp [axiomAnonDocs, classAnonDocs, indAnonDocs]⟩
      · exact hExtraSound a h5
    refine ⟨fun hc => absurd hc (by simp), fun _ => ⟨hSat, hInfSound, fun hinc i => ?_⟩⟩
    simp only [hinc, ↓reduceIte]
    constructor
    · rintro ⟨assign, hsat⟩
      exact ⟨assign, fun a ha => hsat a (List.mem_append_left _ ha)⟩
    · rintro ⟨assign, hsat⟩
      refine ⟨assign, fun a ha => ?_⟩
      rcases List.mem_append.mp ha with ho' | hi
      · exact hsat a ho'
      · obtain ⟨hent, hno⟩ := hInfSound a hi
        exact entails_to_axiomHolds_of_noAnon hno hent hsat

/-- **Unconditional materialization soundness** for every rule-free OWL 2 DL ontology under the
    official OWL 2 semantics (`realDatatypeMap`), via `RealAgree.universal`. -/
theorem materializeOntologyRuntime_sound_all {o : Ontology} {decls : List EntityDecl}
    {opts : MaterializeOptions} {w : Nat} {aux : Option IRI} {strategy : Strategy}
    {res : MaterializeResult}
    (h : materializeOntologyRuntime o decls opts w aux strategy = some res) :
    (res.consistent = false → ¬ Satisfiable realDatatypeMap o) ∧
    (res.consistent = true →
      Satisfiable realDatatypeMap o ∧
      (∀ a ∈ res.inferredAxioms, Entails realDatatypeMap o [a] ∧ axiomAnonDocs a = []) ∧
      (opts.includeAsserted = true →
        ∀ i : Interpretation realDatatypeMap, models i res.materializedOntology ↔ models i o)) :=
  materializeOntologyRuntime_sound (RealAgree.universal o) h

end Sabrina.OWL2.Materialize
