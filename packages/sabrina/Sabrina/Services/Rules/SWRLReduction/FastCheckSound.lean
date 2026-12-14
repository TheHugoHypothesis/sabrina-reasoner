import Sabrina.Services.Rules.SWRLReduction.ConcreteComplete
import Sabrina.Procedures.Classification.FastConsistencySound

/-!
# The fast SWRL check, end to end

`decideWithSWRLFastWitness?` decides satisfiability with DL-safe rules under the official
semantics (`realDatatypeMap`, `realBuiltinSem`) on the inputs the runtime certifies
(`decideWithSWRLFastWitness_sound`).

1. Ground rule instances added by the CEGAR loop are consequences of the rules
   (`encodeGroundRuleSmart_sound`).
2. The violated instances are ground instances of the lazy rules (`encodeViolated_sound`).
3. The CEGAR loop: a refutation refutes the base ontology with the rules; a model in which every
   ground instance holds is a `datatypeMap` model with the rules, carried to `realDatatypeMap`
   (`cegarLoop_sound`).
4. The static encodings (`staticPass_iff`) and the guarded fallback encoding.
5. Assembly, with data-variable roll-up and concrete grounding (`fastCheck_chain`).
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

/-! ## 1. Ground rule instances -/

section Ground

variable {dm : DatatypeMap} (bSem : BuiltinSemantics dm) (i : Interpretation dm)

/-- `r` holds under every assignment, with no domain condition on its variables. -/
def GHolds (r : SWRLRule) : Prop :=
  ∀ (σI : IRI → i.Object) (σD : IRI → i.Data),
    (∀ a ∈ r.body, atomHolds bSem i σI σD a) → ∀ a ∈ r.head, atomHolds bSem i σI σD a

theorem mem_rule_iVars {r : SWRLRule} {u : IRI} (h : u ∈ r.iVars) :
    ∃ a, (a ∈ r.body ∨ a ∈ r.head) ∧ u ∈ a.iVars := by
  simp only [SWRLRule.iVars, SWRLRule.bodyIVars, SWRLRule.headIVars, List.mem_eraseDups,
    List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨a, ha, hu⟩ | ⟨a, ha, hu⟩
  · exact ⟨a, .inl ha, hu⟩
  · exact ⟨a, .inr ha, hu⟩

theorem gHolds_of_rule {namedInds : List IRI} {r : SWRLRule} (hv : r.iVars = [])
    (h : satisfiesDLSafeRule bSem namedInds i r) : GHolds bSem i r :=
  fun σI σD hb => h σI σD (fun v hv' => by simp [hv] at hv') hb

theorem rule_of_gHolds {namedInds : List IRI} {r : SWRLRule}
    (h : GHolds bSem i r) : satisfiesDLSafeRule bSem namedInds i r :=
  fun σI σD _ hb => h σI σD hb

theorem abstractIndIArg_vars {a v u : IRI} {x : IArg}
    (h : u ∈ (abstractIndIArg a v x).vars) : u = v ∨ u ∈ x.vars := by
  cases x with
  | var w => exact .inr h
  | ind ind =>
    cases ind with
    | named y =>
      simp only [abstractIndIArg] at h
      split at h
      · simp only [IArg.vars, List.mem_singleton] at h; exact .inl h
      · simp [IArg.vars] at h
    | anonymous => simp [abstractIndIArg, IArg.vars] at h

theorem abstractIndAtom_iVars {a v u : IRI} {t : SWRLAtom}
    (h : u ∈ (abstractIndAtom a v t).iVars) : u = v ∨ u ∈ t.iVars := by
  cases t with
  | classAtom c x => exact abstractIndIArg_vars h
  | dataPropertyAtom p x y => exact abstractIndIArg_vars h
  | objectPropertyAtom r x y | sameIndividualAtom x y | differentIndividualsAtom x y =>
    simp only [abstractIndAtom, SWRLAtom.iVars, List.mem_eraseDups, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases abstractIndIArg_vars h with e | e
      · exact .inl e
      · exact .inr (.inl e)
    · rcases abstractIndIArg_vars h with e | e
      · exact .inl e
      · exact .inr (.inr e)
  | dataRangeAtom | builtinAtom => simp [abstractIndAtom, SWRLAtom.iVars] at h

theorem eval_abstractIndIArg {a v : IRI} {σI : IRI → i.Object} {x : IArg}
    (hv : v ∈ (abstractIndIArg a v x).vars → σI v = i.individuals (.named a)) :
    evalIArg i σI (abstractIndIArg a v x) = evalIArg i σI x := by
  cases x with
  | var w => rfl
  | ind ind =>
    cases ind with
    | named y =>
      simp only [abstractIndIArg]
      split
      · rename_i hy
        have := hv (by simp only [abstractIndIArg, hy, ↓reduceIte, IArg.vars, List.mem_singleton])
        simp only [evalIArg, this, beq_iff_eq.mp hy]
      · rfl
    | anonymous => rfl

theorem atomHolds_abstract {a v : IRI} {σI : IRI → i.Object} {σD : IRI → i.Data} {t : SWRLAtom}
    (hv : v ∈ (abstractIndAtom a v t).iVars → σI v = i.individuals (.named a)) :
    atomHolds bSem i σI σD (abstractIndAtom a v t) ↔ atomHolds bSem i σI σD t := by
  cases t with
  | classAtom c x =>
    simp only [abstractIndAtom, atomHolds]; rw [eval_abstractIndIArg i hv]
  | dataPropertyAtom p x y =>
    simp only [abstractIndAtom, atomHolds]; rw [eval_abstractIndIArg i hv]
  | objectPropertyAtom r x y =>
    simp only [abstractIndAtom, atomHolds]
    rw [eval_abstractIndIArg i (x := x) fun h => hv (List.mem_eraseDups.mpr (List.mem_append_left _ h)),
      eval_abstractIndIArg i (x := y) fun h => hv (List.mem_eraseDups.mpr (List.mem_append_right _ h))]
  | sameIndividualAtom x y =>
    simp only [abstractIndAtom, atomHolds]
    rw [eval_abstractIndIArg i (x := x) fun h => hv (List.mem_eraseDups.mpr (List.mem_append_left _ h)),
      eval_abstractIndIArg i (x := y) fun h => hv (List.mem_eraseDups.mpr (List.mem_append_right _ h))]
  | differentIndividualsAtom x y =>
    simp only [abstractIndAtom, atomHolds]
    rw [eval_abstractIndIArg i (x := x) fun h => hv (List.mem_eraseDups.mpr (List.mem_append_left _ h)),
      eval_abstractIndIArg i (x := y) fun h => hv (List.mem_eraseDups.mpr (List.mem_append_right _ h))]
  | dataRangeAtom | builtinAtom => rfl

/-- The variables of a rolled-up rule are variables of the source rule, other than the rolled one. -/
theorem rollupOneIndVar_iVars {namedInds : List IRI} {r r' : SWRLRule} {iv u : IRI}
    (h : rollupOneIndVar namedInds r iv = some r') (hu : u ∈ r'.iVars) :
    u ∈ r.iVars ∧ u ≠ iv := by
  unfold rollupOneIndVar at h
  split at h
  · cases h
  · rename_i hNotHead
    dsimp only at h
    split at h
    · cases h
    · rename_i rel anchor restMent hext
      split at h
      · cases h
      · rename_i ces hces
        cases h
        obtain ⟨hanc, link, hlink, hshape, -, -⟩ := extractFirstIndLink_spec hext
        have hlinkB : link ∈ r.body := (List.mem_filter.mp hlink).1
        obtain ⟨a, ha, hua⟩ := mem_rule_iVars hu
        rcases ha with ha | ha
        · rcases List.mem_cons.mp ha with rfl | ha
          · -- the new class atom at the anchor
            have hua' : u ∈ link.iVars := by
              rcases hshape with rfl | ⟨rel0, -, rfl⟩
              · exact List.mem_eraseDups.mpr (List.mem_append_left _ hua)
              · exact List.mem_eraseDups.mpr (List.mem_append_right _ hua)
            refine ⟨iVars_mem_of_body hlinkB hua', ?_⟩
            rintro rfl
            cases anchor with
            | var w =>
              simp only [SWRLAtom.iVars, IArg.vars, List.mem_singleton] at hua
              exact hanc (by rw [hua])
            | ind _ => simp [SWRLAtom.iVars, IArg.vars] at hua
          · obtain ⟨haB, hnc⟩ := List.mem_filter.mp ha
            refine ⟨iVars_mem_of_body haB hua, ?_⟩
            rintro rfl
            rw [List.contains_iff_mem.mpr hua] at hnc
            cases hnc
        · refine ⟨iVars_mem_of_head (r := r) ha hua, ?_⟩
          rintro rfl
          exact hNotHead (List.contains_iff_mem.mpr
            (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨a, ha, hua⟩)))

theorem rollStep_sound {a v : IRI} {acc rolled : SWRLRule} (hv : acc.iVars = [])
    (hg : GHolds bSem i acc)
    (h : rollupOneIndVar [a] { body := acc.body.map (abstractIndAtom a v), head := acc.head } v =
      some rolled) :
    rolled.iVars = [] ∧ GHolds bSem i rolled := by
  have hiv : ∀ u ∈ ({ body := acc.body.map (abstractIndAtom a v), head := acc.head } : SWRLRule).iVars,
      u = v := by
    intro u hu
    obtain ⟨t, ht, hu⟩ := mem_rule_iVars hu
    rcases ht with ht | ht
    · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
      rcases abstractIndAtom_iVars hu with e | e
      · exact e
      · exact absurd (iVars_mem_of_body ht0 e) (by simp [hv])
    · exact absurd (iVars_mem_of_head (r := acc) ht hu) (by simp [hv])
  have hnil : rolled.iVars = [] := List.eq_nil_iff_forall_not_mem.mpr fun u hu =>
    let ⟨h1, h2⟩ := rollupOneIndVar_iVars h hu; h2 (hiv u h1)
  refine ⟨hnil, fun σI σD hb => ?_⟩
  have hrule : satisfiesDLSafeRule bSem [a] i
      { body := acc.body.map (abstractIndAtom a v), head := acc.head } := by
    intro σI' σD' hdom hb' t ht
    have hvd : v ∈ ({ body := acc.body.map (abstractIndAtom a v), head := acc.head } : SWRLRule).iVars →
        σI' v = i.individuals (.named a) := fun hm => by
      obtain ⟨b, hb, e⟩ := hdom v hm
      simp only [List.mem_singleton] at hb
      subst hb; exact e
    exact hg σI' σD' (fun t0 ht0 => (atomHolds_abstract bSem i fun hm =>
      hvd (iVars_mem_of_body (List.mem_map_of_mem (f := abstractIndAtom a v) ht0) hm)).mp
        (hb' _ (List.mem_map_of_mem (f := abstractIndAtom a v) ht0))) t ht
  exact (rollupOneIndVar_holds_iff bSem h).mpr hrule σI σD (fun u hu => by simp [hnil] at hu) hb

theorem rollFold_sound : ∀ (l : List IRI) (cur : SWRLRule), cur.iVars = [] → GHolds bSem i cur →
    let res := l.foldl (fun acc a =>
      let v := "urn:swrl:ground#" ++ a
      let absRule : SWRLRule := { body := acc.body.map (abstractIndAtom a v), head := acc.head }
      match rollupOneIndVar [a] absRule v with
      | some rolled => rolled
      | none => acc) cur
    res.iVars = [] ∧ GHolds bSem i res
  | [], _, hv, hg => ⟨hv, hg⟩
  | a :: l, cur, hv, hg => by
    simp only [List.foldl_cons]
    split
    · rename_i rolled h
      obtain ⟨hv', hg'⟩ := rollStep_sound bSem i hv hg h
      exact rollFold_sound l rolled hv' hg'
    · exact rollFold_sound l cur hv hg

private def σI0 : IRI → i.Object := fun _ => i.individuals (.named "")
private def σD0 : IRI → i.Data := fun _ => i.literalValue ⟨"", ""⟩

private theorem orElse_some {α : Type} {x y : Option α} {z : α} (h : (x <|> y) = some z) :
    x = some z ∨ y = some z := by
  cases x with
  | none => exact .inr h
  | some _ => exact .inl h

theorem encodeSingleHeadGroundRuleSmart_sound {gr : SWRLRule} {axs : List Axiom}
    (hv : gr.iVars = []) (hg : GHolds bSem i gr)
    (h : encodeSingleHeadGroundRuleSmart gr = some axs) : satisfies i axs := by
  unfold encodeSingleHeadGroundRuleSmart at h
  split at h
  · rename_i axs' he
    cases h
    exact (encodeSingleIndGroundRule_holds_iff bSem i (σI0 i) (σD0 i) he).mpr (hg _ _)
  · dsimp only at h
    rcases orElse_some h with h1 | h1
    · refine (encodeSingleIndGroundRule_holds_iff bSem i (σI0 i) (σD0 i) h1).mpr ?_
      refine (rollFold_sound bSem i _ _ ?_ ?_).2 _ _
      · exact (rollFold_sound bSem i _ gr hv hg).1
      · exact (rollFold_sound bSem i _ gr hv hg).2
    · exact (encodeGroundRule_holds_iff bSem i (σI0 i) (σD0 i) h1).mpr (hg _ _)

/-- **Ground rule instances are encoded soundly**: when a variable-free rule holds under every
    assignment, the axioms `encodeGroundRuleSmart` emits for it hold. -/
theorem encodeGroundRuleSmart_sound {gr : SWRLRule} {axs : List Axiom}
    (hv : gr.iVars = []) (hg : GHolds bSem i gr)
    (h : encodeGroundRuleSmart gr = some axs) : satisfies i axs := by
  unfold encodeGroundRuleSmart at h
  split at h
  · exact encodeSingleHeadGroundRuleSmart_sound bSem i hv hg h
  · obtain ⟨parts, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    intro ax hax
    obtain ⟨piece, hp, hax'⟩ := List.mem_flatten.mp hax
    obtain ⟨hd, hhd, he⟩ := (mem_mapM_some hm).2 piece hp
    refine encodeSingleHeadGroundRuleSmart_sound bSem i ?_ ?_ he ax hax'
    · refine List.eq_nil_iff_forall_not_mem.mpr fun u hu => ?_
      obtain ⟨t, ht, hut⟩ := mem_rule_iVars hu
      rcases ht with ht | ht
      · exact absurd (iVars_mem_of_body (r := gr) ht hut) (by simp [hv])
      · simp only [List.mem_singleton] at ht
        subst ht
        exact absurd (iVars_mem_of_head hhd hut) (by simp [hv])
    · intro σI σD hb t ht
      simp only [List.mem_singleton] at ht
      subst ht
      exact hg σI σD hb t hhd

end Ground

/-! ## 2. Violated instances are ground instances of the lazy rules -/

section Instances

theorem mem_candidateIndsForVar {m : SROIQDModel} {namedInds : List IRI} {body : List SWRLAtom}
    {v a : IRI} (h : a ∈ candidateIndsForVar m namedInds body v) : a ∈ namedInds := by
  unfold candidateIndsForVar at h
  exact (List.mem_filter.mp h).1

theorem filteredVarAssignments_bound {m : SROIQDModel} {namedInds : List IRI}
    {body : List SWRLAtom} :
    ∀ {vs : List IRI} {env : List (IRI × IRI)}, env ∈ filteredVarAssignments m namedInds body vs →
      ∀ v ∈ vs, ∃ a ∈ namedInds, env.lookup v = some a
  | [], _, _, v, hv => nomatch hv
  | w :: vs, env, h, v, hv => by
    unfold filteredVarAssignments at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨env', he', rfl⟩ := List.mem_map.mp hm
      have haN := mem_candidateIndsForVar ha
      by_cases hvw : v = w
      · subst hvw
        exact ⟨a, haN, by simp [List.lookup]⟩
      · rcases List.mem_cons.mp hv with e | hv'
        · exact absurd e hvw
        · obtain ⟨b, hb, hl⟩ := filteredVarAssignments_bound he' v hv'
          refine ⟨b, hb, ?_⟩
          have : (v == w) = false := by simp [hvw]
          simp only [List.lookup, this]
          exact hl

theorem scanInstances_mem {m : SROIQDModel} {maxBatch : Nat} {r : SWRLRule} :
    ∀ (envs : List (List (IRI × IRI))) (acc out : List SWRLRule),
      (scanInstances m maxBatch r envs acc = .full out ∨
        scanInstances m maxBatch r envs acc = .cont out) →
      ∀ gr ∈ out, gr ∈ acc ∨ ∃ env ∈ envs, gr = groundInstance r env
  | [], acc, out, h, gr, hg => by
    simp only [scanInstances] at h
    rcases h with h | h
    · cases h
    · cases h; exact .inl hg
  | env :: envs, acc, out, h, gr, hg => by
    simp only [scanInstances] at h
    split at h
    · rcases scanInstances_mem envs acc out h gr hg with h1 | ⟨e, he, rfl⟩
      · exact .inl h1
      · exact .inr ⟨e, List.mem_cons_of_mem _ he, rfl⟩
    · simp at h
    · split at h
      · rcases h with h | h
        · cases h
          rcases List.mem_cons.mp hg with rfl | h1
          · exact .inr ⟨env, List.mem_cons_self .., rfl⟩
          · exact .inl h1
        · cases h
      · rcases scanInstances_mem envs _ out h gr hg with h1 | ⟨e, he, rfl⟩
        · rcases List.mem_cons.mp h1 with rfl | h1
          · exact .inr ⟨env, List.mem_cons_self .., rfl⟩
          · exact .inl h1
        · exact .inr ⟨e, List.mem_cons_of_mem _ he, rfl⟩

/-- A ground rule produced by scanning `r` at individual assignment `env`: either a direct
    object-only ground instance, or a concrete data-variable ground instance whose verified-true
    body built-ins and `isSROIQD` data-range atoms were stripped. -/
def IsViolatedFrom (m : SROIQDModel) (r : SWRLRule) (env : List (IRI × IRI)) (gr : SWRLRule) : Prop :=
  gr = groundInstance r env ∨
  ∃ envD grs, DataModelCheck.dataBodyStatus m (evalGroundAtomInModel m) envD (groundInstance r env).body = some true ∧
    DataModelCheck.buildViolatedDataRules (groundInstance r env) envD = some grs ∧ gr ∈ grs

private theorem scanDataEnvs_mem {m : SROIQDModel} {maxBatch : Nat} {r : SWRLRule}
    {env : List (IRI × IRI)} :
    ∀ (envsD : List (List (IRI × Value))) (acc out : List SWRLRule),
      (scanDataEnvs m maxBatch (groundInstance r env) envsD acc = .full out ∨
       scanDataEnvs m maxBatch (groundInstance r env) envsD acc = .cont out) →
      ∀ gr ∈ out, gr ∈ acc ∨ IsViolatedFrom m r env gr
  | [], acc, out, h, gr, hg => by
    rcases h with h | h
    · simp [scanDataEnvs] at h
    · simp only [scanDataEnvs, ScanResult.cont.injEq] at h
      subst h; exact .inl hg
  | envD :: rest, acc, out, h, gr, hg => by
    simp only [scanDataEnvs] at h
    cases hc : DataModelCheck.checkDataRule m (evalGroundAtomInModel m) (groundInstance r env) envD with
    | ok =>
      simp only [hc] at h
      exact scanDataEnvs_mem rest acc out h gr hg
    | unknown => simp [hc] at h
    | violated =>
      simp only [hc] at h
      have hbody : DataModelCheck.dataBodyStatus m (evalGroundAtomInModel m) envD (groundInstance r env).body = some true := by
        unfold DataModelCheck.checkDataRule at hc
        cases hb : DataModelCheck.dataBodyStatus m (evalGroundAtomInModel m) envD (groundInstance r env).body with
        | none => simp [hb] at hc
        | some b =>
          cases b with
          | false => simp [hb] at hc
          | true => rfl
      cases hb : DataModelCheck.buildViolatedDataRules (groundInstance r env) envD with
      | none => simp [hb] at h
      | some grs0 =>
        simp only [hb] at h
        split at h
        · rcases h with h | h
          · cases h
            rcases List.mem_append.mp hg with h1 | h1
            · exact .inr (.inr ⟨envD, grs0, hbody, hb, h1⟩)
            · exact .inl h1
          · cases h
        · rcases scanDataEnvs_mem rest (grs0 ++ acc) out h gr hg with h1 | h1
          · rcases List.mem_append.mp h1 with h2 | h2
            · exact .inr (.inr ⟨envD, grs0, hbody, hb, h2⟩)
            · exact .inl h2
          · exact .inr h1

private theorem scanDataInstances_mem {m : SROIQDModel} {maxBatch : Nat} {r : SWRLRule} :
    ∀ (envs : List (List (IRI × IRI))) (acc out : List SWRLRule),
      (scanDataInstances m maxBatch r envs acc = .full out ∨
       scanDataInstances m maxBatch r envs acc = .cont out) →
      ∀ gr ∈ out, gr ∈ acc ∨ ∃ env ∈ envs, IsViolatedFrom m r env gr
  | [], acc, out, h, gr, hg => by
    rcases h with h | h
    · simp [scanDataInstances] at h
    · simp only [scanDataInstances, ScanResult.cont.injEq] at h
      subst h; exact .inl hg
  | env :: envs, acc, out, h, gr, hg => by
    simp only [scanDataInstances] at h
    cases he : DataModelCheck.enumDataEnvs m (groundInstance r env).body (groundInstance r env).dVars with
    | none => simp [he] at h
    | some envsD =>
      simp only [he] at h
      cases hs : scanDataEnvs m maxBatch (groundInstance r env) envsD acc with
      | abort => simp [hs] at h
      | full a =>
        simp only [hs] at h
        rcases h with h | h
        · cases h
          rcases scanDataEnvs_mem envsD acc out (.inl hs) gr hg with h1 | h1
          · exact .inl h1
          · exact .inr ⟨env, List.mem_cons_self .., h1⟩
        · cases h
      | cont a =>
        simp only [hs] at h
        rcases scanDataInstances_mem envs a out h gr hg with h1 | ⟨e, he', hv⟩
        · rcases scanDataEnvs_mem envsD acc a (.inr hs) gr h1 with h2 | h2
          · exact .inl h2
          · exact .inr ⟨env, List.mem_cons_self .., h2⟩
        · exact .inr ⟨e, List.mem_cons_of_mem _ he', hv⟩

theorem scanRules_mem {m : SROIQDModel} {namedInds : List IRI} {maxBatch : Nat} :
    ∀ (rules acc out : List SWRLRule), scanRules m namedInds maxBatch rules acc = some out →
      ∀ gr ∈ out, gr ∈ acc ∨ ∃ r ∈ rules,
        ∃ env ∈ filteredVarAssignments m namedInds r.body r.iVars, IsViolatedFrom m r env gr
  | [], acc, out, h, gr, hg => by
    simp only [scanRules, Option.some.injEq] at h
    subst h
    exact .inl (List.mem_reverse.mp hg)
  | r :: rs, acc, out, h, gr, hg => by
    simp only [scanRules] at h
    by_cases hd : (r.hasDVars || r.hasBuiltins) = true
    · simp only [hd, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i acc' hs
        simp only [Option.some.injEq] at h
        subst h
        rcases scanDataInstances_mem _ acc acc' (.inl hs) gr (List.mem_reverse.mp hg) with h1 | ⟨e, he, hv⟩
        · exact .inl h1
        · exact .inr ⟨r, List.mem_cons_self .., e, he, hv⟩
      · rename_i acc' hs
        rcases scanRules_mem rs acc' out h gr hg with h1 | ⟨r', hr', e, he, hv⟩
        · rcases scanDataInstances_mem _ acc acc' (.inr hs) gr h1 with h2 | ⟨e, he, hv⟩
          · exact .inl h2
          · exact .inr ⟨r, List.mem_cons_self .., e, he, hv⟩
        · exact .inr ⟨r', List.mem_cons_of_mem _ hr', e, he, hv⟩
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i acc' hs
        simp only [Option.some.injEq] at h
        subst h
        rcases scanInstances_mem _ acc acc' (.inl hs) gr (List.mem_reverse.mp hg) with h1 | ⟨e, he, rfl⟩
        · exact .inl h1
        · exact .inr ⟨r, List.mem_cons_self .., e, he, .inl rfl⟩
      · rename_i acc' hs
        rcases scanRules_mem rs acc' out h gr hg with h1 | ⟨r', hr', e, he, hv⟩
        · rcases scanInstances_mem _ acc acc' (.inr hs) gr h1 with h2 | ⟨e, he, rfl⟩
          · exact .inl h2
          · exact .inr ⟨r, List.mem_cons_self .., e, he, .inl rfl⟩
        · exact .inr ⟨r', List.mem_cons_of_mem _ hr', e, he, hv⟩

theorem mem_findViolatedGroundRules {m : SROIQDModel} {namedInds : List IRI}
    {rules grs : List SWRLRule} {maxBatch : Nat}
    (h : findViolatedGroundRules m namedInds rules maxBatch = some grs) {gr : SWRLRule}
    (hg : gr ∈ grs) : ∃ r ∈ rules,
      ∃ env ∈ filteredVarAssignments m namedInds r.body r.iVars, IsViolatedFrom m r env gr := by
  rcases scanRules_mem rules [] grs h gr hg with h1 | h1
  · cases h1
  · exact h1

theorem iarg_subst_vars {envI : List (IRI × Individual)} {x : IArg} {u : IRI}
    (h : u ∈ (x.subst envI).vars) : u ∈ x.vars ∧ envI.lookup u = none := by
  cases x with
  | ind _ => simp [IArg.subst, IArg.vars] at h
  | var w =>
    simp only [IArg.subst] at h
    split at h
    · simp [IArg.vars] at h
    · rename_i hl
      simp only [IArg.vars, List.mem_singleton] at h
      subst h
      exact ⟨by simp [IArg.vars], hl⟩

theorem atom_subst_iVars {envI : List (IRI × Individual)} {envD : List (IRI × Literal)}
    {t : SWRLAtom} {u : IRI} (h : u ∈ (t.subst envI envD).iVars) :
    u ∈ t.iVars ∧ envI.lookup u = none := by
  cases t with
  | classAtom c x => exact iarg_subst_vars h
  | dataPropertyAtom p x y => exact iarg_subst_vars h
  | objectPropertyAtom r x y | sameIndividualAtom x y | differentIndividualsAtom x y =>
    simp only [SWRLAtom.subst, SWRLAtom.iVars, List.mem_eraseDups, List.mem_append] at h ⊢
    rcases h with h | h
    · exact ⟨.inl (iarg_subst_vars h).1, (iarg_subst_vars h).2⟩
    · exact ⟨.inr (iarg_subst_vars h).1, (iarg_subst_vars h).2⟩
  | dataRangeAtom | builtinAtom => simp [SWRLAtom.subst, SWRLAtom.iVars] at h

/-- A ground instance over an assignment of every individual variable has no individual
    variable left. -/
theorem groundInstance_iVars {r : SWRLRule} {env : List (IRI × IRI)}
    (hb : ∀ v ∈ r.iVars, ∃ a, env.lookup v = some a) : (groundInstance r env).iVars = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun u hu => ?_
  obtain ⟨t, ht, hut⟩ := mem_rule_iVars hu
  have key : ∀ t0, (t0 ∈ r.body ∨ t0 ∈ r.head) →
      u ∈ (t0.subst (env.map fun (v, a) => (v, Individual.named a)) []).iVars → False := by
    intro t0 ht0 hu0
    obtain ⟨hu1, hl⟩ := atom_subst_iVars hu0
    have hur : u ∈ r.iVars := by
      rcases ht0 with h0 | h0
      · exact iVars_mem_of_body h0 hu1
      · exact iVars_mem_of_head h0 hu1
    obtain ⟨a, ha⟩ := hb u hur
    rw [lookup_map_named ha] at hl
    cases hl
  unfold groundInstance SWRLRule.subst at ht
  rcases ht with ht | ht
  · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    exact key t0 (.inl ht0) hut
  · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    exact key t0 (.inr ht0) hut

theorem groundInstance_gHolds {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {i : Interpretation dm} {namedInds : List IRI} {r : SWRLRule} {env : List (IRI × IRI)}
    (hr : satisfiesDLSafeRule bSem namedInds i r)
    (hb : ∀ v ∈ r.iVars, ∃ a ∈ namedInds, env.lookup v = some a) :
    GHolds bSem i (groundInstance r env) :=
  fun σI σD => satisfiesDLSafeRule_ground_instance bSem hr env [] hb σI σD

/-- **The CEGAR loop adds only consequences**: in every `realDatatypeMap` interpretation where
    the lazy rules hold, the encoding of each violated ground instance holds. -/
theorem encodeViolated_sound
    {i : Interpretation realDatatypeMap} {m : SROIQDModel} {namedInds : List IRI}
    {rules grs : List SWRLRule} {maxBatch : Nat}
    (h : findViolatedGroundRules m namedInds rules maxBatch = some grs)
    (hr : ∀ r ∈ rules, satisfiesDLSafeRule realBuiltinSem namedInds i r) :
    satisfies i (grs.filterMap encodeGroundRuleSmart).flatten := by
  intro ax hax
  obtain ⟨axs, haxs, hax'⟩ := List.mem_flatten.mp hax
  obtain ⟨gr, hgr, he⟩ := List.mem_filterMap.mp haxs
  obtain ⟨r, hrm, env, henv, hv⟩ := mem_findViolatedGroundRules h hgr
  have hb := filteredVarAssignments_bound henv
  have hi1 : (groundInstance r env).iVars = [] :=
    groundInstance_iVars fun v hv => let ⟨a, _, ha⟩ := hb v hv; ⟨a, ha⟩
  have hg1 : GHolds realBuiltinSem i (groundInstance r env) :=
    groundInstance_gHolds realBuiltinSem (hr r hrm) hb
  rcases hv with rfl | ⟨envD, grs0, hbody, hbuild, hmem⟩
  · exact encodeGroundRuleSmart_sound realBuiltinSem i hi1 hg1 he ax hax'
  · exact encodeGroundRuleSmart_sound realBuiltinSem i
      (DataModelCheck.buildViolatedDataRules_iVars hi1 hbuild hmem)
      (DataModelCheck.buildViolatedDataRules_sound hbody hbuild hmem i hg1) he ax hax'

end Instances

/-! ## 3. The CEGAR loop -/

section Cegar

theorem problemSat_iff {o : Ontology} {defs : Normalize.DatatypeDefs} {p : Problem}
    (hn : Normalize.normalizeWithDefs o = some (defs, p)) : p.Sat ↔ Satisfiable datatypeMap o :=
  (Classification.sat_iff_models_of_root_top (Normalize.normalizeWithDefs_root hn)).trans
    (Normalize.normalizeWithDefs_satisfiable_iff_models (fun _ h => h)
      (fun d => (DataRanges.lowerSmallRanges d).2) hn).symm

theorem realFree_append {a b : Ontology} (ha : a.realFree = true) (hb : b.realFree = true) :
    (a ++ b).realFree = true := by
  simp only [Ontology.realFree, List.all_append, Bool.and_eq_true] at ha hb ⊢
  exact ⟨ha, hb⟩

/-- The CEGAR invariant: the active axioms hold wherever the base ontology and the lazy rules do. -/
def CegarInv (namedInds : List IRI) (baseOnt : Ontology) (lazyRules : List SWRLRule)
    (active : List Axiom) : Prop :=
  ∀ j : Interpretation realDatatypeMap, satisfies j baseOnt →
    (∀ r ∈ lazyRules, satisfiesDLSafeRule realBuiltinSem namedInds j r) → satisfies j active

/-- **The CEGAR loop decides satisfiability with the lazy rules under the official semantics**,
    when its ontologies are real-free (`realGate` checks the active axioms each round) and the
    lazy rules are real-safe. A model of the normalized problem in which every ground instance
    holds gives a `datatypeMap` model with the rules, carried to `realDatatypeMap` by
    `satisfiableWithRules_real_iff_builtins`. A refutation refutes the base ontology with the
    rules, since the active axioms are consequences of them (`encodeViolated_sound`). -/
theorem cegarLoop_sound {baseOnt : Ontology} {namedInds : List IRI} {lazyRules : List SWRLRule}
    {gate : Ontology → Bool} (hgate : ∀ x, gate x = true → x.realFree = true)
    (hbase : baseOnt.realFree = true) (hlazy : rulesRealSafeBuiltins lazyRules = true) :
    ∀ (n : Nat) (active : List Axiom) {b : Bool} {w : Option FastWitness},
      CegarInv namedInds baseOnt lazyRules active →
      cegarLoop baseOnt namedInds lazyRules gate n active = some (some b, w) →
      (b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds baseOnt lazyRules)
  | 0, _, _, _, _, h => by simp [cegarLoop] at h
  | n + 1, active, b, w, hinv, h => by
    unfold cegarLoop at h
    dsimp only at h
    split at h
    · cases h
    rename_i hg
    have hcur : (baseOnt ++ active).realFree = true :=
      realFree_append hbase (hgate active (by simpa using hg))
    split at h
    · rename_i defs p hn
      split at h
      · cases h
      split at h
      · rename_i ev hprop
        split at h
        · rename_i hchk
          simp only [Bool.and_eq_true] at hchk
          split at h
          · rename_i m
            split at h
            · rename_i hRules
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simp only [true_iff]
              have hsat := satisfiableWithRules_of_checkModel hn hchk.2 hRules
              obtain ⟨i, assign, hs, hr⟩ :=
                (satisfiableWithRules_real_iff_builtins namedInds hcur hlazy).mp hsat
              exact ⟨i, assign, fun ax hax => hs ax (List.mem_append_left _ hax), hr⟩
            · rename_i grs hne hRules
              split at h
              · cases h
              · refine cegarLoop_sound hgate hbase hlazy n _ ?_ h
                intro j hj hr
                intro ax hax
                rcases List.mem_append.mp hax with hax | hax
                · exact hinv j hj hr ax hax
                · exact encodeViolated_sound hRules hr ax hax
            · cases h
          · rename_i depth
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            simp only [Bool.false_eq_true, false_iff]
            have hc := SROIQD.checkEvidence_sound hchk.2
            simp only [SROIQD.evidenceClaim, SROIQD.Evidence.isModel, Bool.false_eq_true,
              ↓reduceIte] at hc
            rintro ⟨i, assign, hs, hr⟩
            apply hc
            refine (problemSat_iff hn).mpr ((satisfiable_real_iff hcur).mpr ?_)
            refine ⟨i.withAnonymous assign, satisfies_models fun ax hax => ?_⟩
            rcases List.mem_append.mp hax with hax | hax
            · exact hs ax hax
            · exact hinv _ hs hr ax hax
        · split at h
          · rename_i hfc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            simp only [Bool.false_eq_true, false_iff]
            have hunsat : ¬ Satisfiable realDatatypeMap (baseOnt ++ active) := by
              have := Classification.fastConsistencyCheck_sound
                (by simp [Ontology.realFreeUnfolded, hcur]) (beq_iff_eq.mp hfc)
              simpa using this
            rintro ⟨i, assign, hs, hr⟩
            apply hunsat
            refine ⟨i.withAnonymous assign, satisfies_models fun ax hax => ?_⟩
            rcases List.mem_append.mp hax with hax | hax
            · exact hs ax hax
            · exact hinv _ hs hr ax hax
          · cases h
      · split at h
        · rename_i hfc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp only [Bool.false_eq_true, false_iff]
          have hunsat : ¬ Satisfiable realDatatypeMap (baseOnt ++ active) := by
            have := Classification.fastConsistencyCheck_sound
              (by simp [Ontology.realFreeUnfolded, hcur]) (beq_iff_eq.mp hfc)
            simpa using this
          rintro ⟨i, assign, hs, hr⟩
          apply hunsat
          refine ⟨i.withAnonymous assign, satisfies_models fun ax hax => ?_⟩
          rcases List.mem_append.mp hax with hax | hax
          · exact hs ax hax
          · exact hinv _ hs hr ax hax
        · cases h
    · cases h

end Cegar

/-! ## 4. The static encodings and the fallback -/

section Static

variable {dm : DatatypeMap} (bSem : BuiltinSemantics dm)

theorem satisfies_append_iff {i : Interpretation dm} {a b : List Axiom} :
    satisfies i (a ++ b) ↔ satisfies i a ∧ satisfies i b :=
  ⟨fun h => ⟨fun ax hax => h ax (List.mem_append_left _ hax),
     fun ax hax => h ax (List.mem_append_right _ hax)⟩,
   fun ⟨h1, h2⟩ ax hax => (List.mem_append.mp hax).elim (h1 ax) (h2 ax)⟩

/-- The axioms and the lazy rules hold. -/
def StaticHolds (namedInds : List IRI) (i : Interpretation dm) (axs : List Axiom)
    (lazy : List SWRLRule) : Prop :=
  satisfies i axs ∧ ∀ r ∈ lazy, satisfiesDLSafeRule bSem namedInds i r

theorem staticHolds_lazy {namedInds : List IRI} {i : Interpretation dm} {axs : List Axiom}
    {lazy : List SWRLRule} {r r' : SWRLRule}
    (he : satisfiesDLSafeRule bSem namedInds i r' ↔ satisfiesDLSafeRule bSem namedInds i r) :
    StaticHolds bSem namedInds i axs (lazy ++ [r']) ↔
      StaticHolds bSem namedInds i axs lazy ∧ satisfiesDLSafeRule bSem namedInds i r := by
  unfold StaticHolds
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun r0 h0 => h2 r0 (List.mem_append_left _ h0)⟩,
      he.mp (h2 r' (List.mem_append_right _ (List.mem_singleton_self _)))⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun r0 h0 => ?_⟩
    rcases List.mem_append.mp h0 with h0 | h0
    · exact h2 r0 h0
    · rw [List.mem_singleton.mp h0]; exact he.mpr h3

theorem staticHolds_axs {namedInds : List IRI} {i : Interpretation dm} {axs a : List Axiom}
    {lazy : List SWRLRule} {r : SWRLRule}
    (he : satisfies i a ↔ satisfiesDLSafeRule bSem namedInds i r) :
    StaticHolds bSem namedInds i (axs ++ a) lazy ↔
      StaticHolds bSem namedInds i axs lazy ∧ satisfiesDLSafeRule bSem namedInds i r := by
  unfold StaticHolds
  rw [satisfies_append_iff, ← he]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

private theorem cons_step {A X Y : Prop} {P : SWRLRule → Prop} {r : SWRLRule} {rs : List SWRLRule}
    (ih : A ↔ X ∧ ∀ r' ∈ rs, P r') (step : X ↔ Y ∧ P r) : A ↔ Y ∧ ∀ r' ∈ r :: rs, P r' :=
  ih.trans ⟨fun ⟨hx, hrs⟩ => let ⟨hy, hr⟩ := step.mp hx
      ⟨hy, fun r' h' => (List.mem_cons.mp h').elim (fun e => e ▸ hr) (hrs r')⟩,
    fun ⟨hy, hall⟩ => ⟨step.mpr ⟨hy, hall r List.mem_cons_self⟩,
      fun r' h' => hall r' (List.mem_cons_of_mem _ h')⟩⟩

/-- **The static pass is exact**: in every interpretation, its axioms and lazy rules hold iff the
    initial axioms and lazy rules and all the static rules do. -/
theorem staticPass_iff {namedInds : List IRI} (i : Interpretation dm) :
    ∀ {rules : List SWRLRule} {axs0 : List Axiom} {lazy0 : List SWRLRule} {axs : List Axiom}
      {lazy : List SWRLRule}, staticPass namedInds rules axs0 lazy0 = .ok (axs, lazy) →
      (StaticHolds bSem namedInds i axs lazy ↔ StaticHolds bSem namedInds i axs0 lazy0 ∧
        ∀ r ∈ rules, satisfiesDLSafeRule bSem namedInds i r)
  | [], axs0, lazy0, axs, lazy, h => by
    simp only [staticPass, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun h => ⟨h, fun _ h' => nomatch h'⟩, fun h => h.1⟩
  | r :: rs, axs0, lazy0, axs, lazy, h => by
    simp only [staticPass] at h
    split at h
    · exact cons_step (staticPass_iff i h) (staticHolds_lazy bSem Iff.rfl)
    · split at h
      · rename_i a ha
        exact cons_step (staticPass_iff i h) (staticHolds_axs bSem
          ((encodeUnaryRule_holds_iff bSem ha).trans (rollupLocalIndVars_holds_iff bSem r)))
      · split at h
        · split at h
          · rename_i a ha
            exact cons_step (staticPass_iff i h) (staticHolds_axs bSem
              ((encodeDLSafeRule_holds_iff bSem ha).trans (rollupLocalIndVars_holds_iff bSem r)))
          · cases h
        · exact cons_step (staticPass_iff i h)
            (staticHolds_lazy bSem (rollupLocalIndVars_holds_iff bSem r))

/-- The guarded encoding with the nominal guard `{namedInds}` is exact in every interpretation. -/
theorem groundAllRulesWithGuard_oneOf_iff {namedInds : List IRI} {rules : List SWRLRule}
    {ruleAxs : List Axiom}
    (hG : groundAllRulesWithGuard namedInds (.oneOf (namedInds.map Individual.named)) rules =
      some ruleAxs) (i : Interpretation dm) :
    satisfies i ruleAxs ↔ ∀ r ∈ rules, satisfiesDLSafeRule bSem namedInds i r := by
  have hEx : GuardExact namedInds i (.oneOf (namedInds.map Individual.named)) := by
    intro x
    simp only [classHolds, List.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  unfold groundAllRulesWithGuard at hG
  obtain ⟨axLists, hM, rfl⟩ := Option.map_eq_some_iff.mp hG
  obtain ⟨hFwd, hBwd⟩ := mem_mapM_some hM
  constructor
  · intro hs r hr
    obtain ⟨rAxs, hrAxsMem, hEnc⟩ := hFwd r hr
    exact encodeRuleSmartAuxWithGuard_sound bSem hEx.covers _ _ hEnc fun ax hax =>
      hs ax (List.mem_flatten.mpr ⟨rAxs, hrAxsMem, hax⟩)
  · intro hr ax hax
    obtain ⟨rAxs, hrAxsMem, haxIn⟩ := List.mem_flatten.mp hax
    obtain ⟨r, hrMem, hEnc⟩ := hBwd rAxs hrAxsMem
    exact encodeRuleSmartAuxWithGuard_complete bSem hEx _ _ hEnc (hr r hrMem) ax haxIn

/-- Rule sets that hold in the same interpretations, with ontologies extended by axioms that do
    too, give the same satisfiability. -/
theorem satisfiableWithRules_congr {namedInds : List IRI} {o : Ontology} {a b : List Axiom}
    {R S : List SWRLRule}
    (h : ∀ i : Interpretation dm, (satisfies i a ∧ ∀ r ∈ R, satisfiesDLSafeRule bSem namedInds i r) ↔
      (satisfies i b ∧ ∀ r ∈ S, satisfiesDLSafeRule bSem namedInds i r)) :
    SatisfiableWithRules dm bSem namedInds (o ++ a) R ↔
      SatisfiableWithRules dm bSem namedInds (o ++ b) S := by
  constructor
  · rintro ⟨i, assign, hs, hr⟩
    obtain ⟨ho, ha⟩ := satisfies_append_iff.mp hs
    obtain ⟨hb, hs'⟩ := (h _).mp ⟨ha, hr⟩
    exact ⟨i, assign, satisfies_append_iff.mpr ⟨ho, hb⟩, hs'⟩
  · rintro ⟨i, assign, hs, hr⟩
    obtain ⟨ho, hb⟩ := satisfies_append_iff.mp hs
    obtain ⟨ha, hs'⟩ := (h _).mpr ⟨hb, hr⟩
    exact ⟨i, assign, satisfies_append_iff.mpr ⟨ho, ha⟩, hs'⟩

end Static

/-! ## 5. Assembly -/

section Assembly

/-- The rewriting before the lazy rules: data-variable roll-up, concrete grounding, then the
    static pass. -/
theorem fastCheck_chain {o : Ontology} {namedInds : List IRI} {rules : List SWRLRule}
    {out : List (Axiom × SWRLRule)} {staticAxs : List Axiom} {lazy : List SWRLRule}
    (hx : concreteGroundingExact o rules = true)
    (hground : groundConcreteRules o namedInds
      ((rules.map fun r => (r, rollupLocalDataVars r)).partition
        (fun x => needsConcreteGrounding x.snd)).fst
      (((rules.map fun r => (r, rollupLocalDataVars r)).partition
        (fun x => needsConcreteGrounding x.snd)).snd.flatMap fun x => headDataCandidates x.snd) =
      .ok out)
    (hs : staticPass namedInds
      (((rules.map fun r => (r, rollupLocalDataVars r)).partition
        (fun x => needsConcreteGrounding x.snd)).snd.map Prod.snd) (out.map Prod.fst) [] =
      .ok (staticAxs, lazy)) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds o rules ↔
      SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds (o ++ staticAxs) lazy := by
  have h1 : SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds o rules ↔
      SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds o
        (rules.map rollupLocalDataVars) := by
    have := satisfiableWithRules_congr realBuiltinSem (namedInds := namedInds) (o := o)
      (a := []) (b := []) (R := rules) (S := rules.map rollupLocalDataVars) fun i => by
        simp only [List.forall_mem_map]
        exact and_congr Iff.rfl (forall_congr' fun r => imp_congr_right fun _ =>
          (rollupLocalDataVars_real_holds_iff namedInds i r).symm)
    simpa using this
  refine h1.trans ((concreteGrounding_sat_iff hx rfl hground).trans ?_)
  refine satisfiableWithRules_congr realBuiltinSem fun i => ?_
  have := staticPass_iff realBuiltinSem (namedInds := namedInds) i hs
  unfold StaticHolds at this
  exact ⟨fun ⟨ha, hR⟩ => this.mpr ⟨⟨ha, fun _ h => nomatch h⟩, hR⟩,
    fun hb => let ⟨⟨ha, _⟩, hR⟩ := this.mp hb; ⟨ha, hR⟩⟩

theorem consistencyForCert_sound {x : Ontology} {b : Bool}
    (h : consistencyForCert true x = some b) : b = true ↔ Satisfiable realDatatypeMap x := by
  unfold consistencyForCert at h
  split at h
  · exact SROIQD.Termination.WiderData.decideRealOntology_iff h
  · rename_i hc
    have : x.realFree = true := by simpa using hc
    exact Classification.fastConsistencyCheck_sound
      (by simp [Ontology.realFreeUnfolded, this]) h

/-- The rewriting for `decideWithSWRLDataCegar?`: local data-variable roll-up, partition, and
    static pass on object-only rules (keeping data-variable rules in `lazyAll`). No
    `concreteGroundingExact` hypothesis is needed. -/
theorem dataCegar_chain {o : Ontology} {namedInds : List IRI} {rules : List SWRLRule}
    {staticAxs : List Axiom} {lazyObj : List SWRLRule}
    (hs : staticPass namedInds
      (((rules.map fun r => (r, rollupLocalDataVars r)).partition
        (fun x => needsConcreteGrounding x.snd)).snd.map Prod.snd) [] [] =
      .ok (staticAxs, lazyObj)) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds o rules ↔
      SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds (o ++ staticAxs)
        (lazyObj ++ ((rules.map fun r => (r, rollupLocalDataVars r)).partition
          (fun x => needsConcreteGrounding x.snd)).fst.map Prod.snd) := by
  let rolled := rules.map fun r => (r, rollupLocalDataVars r)
  let part := rolled.partition (fun x => needsConcreteGrounding x.snd)
  have h1 : SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds o rules ↔
      SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds o (rolled.map Prod.snd) := by
    have hmap : rolled.map Prod.snd = rules.map rollupLocalDataVars := by
      simp [rolled, List.map_map]
    rw [hmap]
    have := satisfiableWithRules_congr realBuiltinSem (namedInds := namedInds) (o := o)
      (a := []) (b := []) (R := rules) (S := rules.map rollupLocalDataVars) fun i => by
        simp only [List.forall_mem_map]
        exact and_congr Iff.rfl (forall_congr' fun r => imp_congr_right fun _ =>
          (rollupLocalDataVars_real_holds_iff namedInds i r).symm)
    simpa using this
  refine h1.trans ?_
  have := satisfiableWithRules_congr realBuiltinSem (namedInds := namedInds) (o := o)
    (a := []) (b := staticAxs) (R := rolled.map Prod.snd)
    (S := lazyObj ++ part.1.map Prod.snd) fun i => by
      have hst := staticPass_iff realBuiltinSem (namedInds := namedInds) i hs
      unfold StaticHolds at hst
      have hpart : (∀ r ∈ rolled.map Prod.snd, satisfiesDLSafeRule realBuiltinSem namedInds i r) ↔
          (∀ r ∈ part.2.map Prod.snd, satisfiesDLSafeRule realBuiltinSem namedInds i r) ∧
          (∀ r ∈ part.1.map Prod.snd, satisfiesDLSafeRule realBuiltinSem namedInds i r) := by
        simp only [List.forall_mem_map, part, List.partition_eq_filter_filter, List.mem_filter]
        constructor
        · intro h
          exact ⟨fun x hx => h x hx.1, fun x hx => h x hx.1⟩
        · intro ⟨h2, h1'⟩ x hx
          by_cases hn : needsConcreteGrounding x.2 = true
          · exact h1' x ⟨hx, hn⟩
          · exact h2 x ⟨hx, by simpa using hn⟩
      constructor
      · intro ⟨_, hR⟩
        obtain ⟨hS, hC⟩ := hpart.mp hR
        obtain ⟨hA, hL⟩ := hst.mpr ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩, hS⟩
        exact ⟨hA, fun r hr => by
          rcases List.mem_append.mp hr with hr | hr
          · exact hL r hr
          · exact hC r hr⟩
      · intro ⟨hA, hLC⟩
        have hL : ∀ r ∈ lazyObj, satisfiesDLSafeRule realBuiltinSem namedInds i r :=
          fun r hr => hLC r (List.mem_append_left _ hr)
        have hC : ∀ r ∈ part.1.map Prod.snd, satisfiesDLSafeRule realBuiltinSem namedInds i r :=
          fun r hr => hLC r (List.mem_append_right _ hr)
        have hS := (hst.mp ⟨hA, hL⟩).2
        exact ⟨(fun _ h => nomatch h), hpart.mpr ⟨hS, hC⟩⟩
  simpa only [List.append_nil] using this

/-- **Data-aware CEGAR is sound and complete for the official OWL 2 + SWRL semantics** on any
    real-free ontology with real-safe rules — **without** requiring `concreteGroundingExact`. -/
theorem decideWithSWRLDataCegar_sound {o : Ontology} {namedInds : List IRI}
    {rules : List SWRLRule} {b : Bool} {w : Option FastWitness}
    (ho : o.realFree = true) (hr : rulesRealSafeBuiltins rules = true)
    (h : decideWithSWRLDataCegar? o namedInds rules = .ok (some b, w)) :
    b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds o rules := by
  unfold decideWithSWRLDataCegar? at h
  split at h
  · rename_i hemp
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [List.isEmpty_iff.mp hemp, satisfiableWithRules_nil_iff]
    exact Classification.fastConsistencyCheck_sound
      (by simp [Ontology.realFreeUnfolded, ho]) h.1
  · simp only [bind, Except.bind, pure, Except.pure, ho, hr, Bool.and_self, Bool.not_true,
      Bool.false_or] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · split at h
      · cases h
      · rename_i sl hs
        obtain ⟨staticAxs, lazyObj⟩ := sl
        have hchain := dataCegar_chain (o := o) hs
        rw [hchain]
        dsimp only at h
        split at h
        · rename_i hlz
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rw [List.isEmpty_iff.mp hlz, satisfiableWithRules_nil_iff]
          exact consistencyForCert_sound h.1
        · split at h
          · rename_i hc
            simp only [Bool.and_eq_true] at hc
            split at h
            · rename_i res hcg
              simp only [Except.ok.injEq] at h
              subst h
              exact cegarLoop_sound (fun _ h => h) hc.1 hc.2 32 [] (fun _ _ _ _ h => nomatch h) hcg
            · simp at h
          · simp at h

/-- **The fast SWRL check is sound and complete for the OWL 2 semantics** on inputs the runtime
    certifies (`real_semantics_certified`): a real-free ontology, real-safe DL-safe rules, and
    exact concrete grounding. Every answer of `decideWithSWRLFastWitness?` decides
    satisfiability with the rules under `realDatatypeMap` and `realBuiltinSem`. -/
theorem decideWithSWRLFastWitness_sound {o : Ontology} {namedInds : List IRI}
    {rules : List SWRLRule} {b : Bool} {w : Option FastWitness}
    (ho : o.realFree = true) (hr : rulesRealSafeBuiltins rules = true)
    (hx : concreteGroundingExact o rules = true)
    (h : decideWithSWRLFastWitness? o namedInds rules = .ok (some b, w)) :
    b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds o rules := by
  unfold decideWithSWRLFastWitness? at h
  split at h
  · rename_i hemp
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hb, -⟩ := h
    rw [List.isEmpty_iff.mp hemp, satisfiableWithRules_nil_iff]
    exact Classification.fastConsistencyCheck_sound
      (by simp [Ontology.realFreeUnfolded, ho]) hb
  · simp only [bind, Except.bind, pure, Except.pure, ho, hr, hx, Bool.and_self, Bool.not_true,
      Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · split at h
      · cases h
      · rename_i out hground
        split at h
        · cases h
        · rename_i sl hs
          obtain ⟨staticAxs, lazy⟩ := sl
          have hchain := fastCheck_chain hx hground hs
          rw [hchain]
          dsimp only at h
          split at h
          · rename_i hlz
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rw [List.isEmpty_iff.mp hlz, satisfiableWithRules_nil_iff]
            exact consistencyForCert_sound h.1
          · rename_i hlz
            cases hcg : (if ((o ++ staticAxs).realFree && rulesRealSafeBuiltins lazy) = true then
                cegarLoop (o ++ staticAxs) namedInds lazy (fun active => active.realFree) 32 []
              else none) with
            | some res =>
              rw [hcg] at h
              simp only [Except.ok.injEq] at h
              subst h
              split at hcg
              · rename_i hc
                simp only [Bool.and_eq_true] at hc
                exact cegarLoop_sound (fun _ h => h) hc.1 hc.2 32 [] (fun _ _ _ _ h => nomatch h) hcg
              · cases hcg
            | none =>
              rw [hcg] at h
              dsimp only at h
              generalize hg0 : freshGuardClass (o ++ staticAxs) lazy = g0 at h
              cases hgc : (if namedInds.length > 8 then
                  if (g0 != thing && g0 != nothing && !ontologyHasClass g0 (o ++ staticAxs) &&
                      !rulesHaveClass g0 lazy) = true then some g0 else none
                else none) with
              | some g =>
                rw [hgc] at h
                dsimp only at h
                split at h
                · rename_i ruleAxs hG
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  refine (consistencyForCert_sound h.1).trans ?_
                  split at hgc
                  · split at hgc
                    · rename_i _ hc
                      cases hgc
                      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
                      obtain ⟨⟨⟨hT, hN⟩, hO⟩, hR⟩ := hc
                      rw [← List.append_assoc]
                      exact groundAllRulesWithGuard_real_sat_iff hT hN hO hR hG
                    · cases hgc
                  · cases hgc
                · simp [throw, throwThe, MonadExceptOf.throw] at h
              | none =>
                rw [hgc] at h
                dsimp only at h
                split at h
                · rename_i ruleAxs hG
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  refine (consistencyForCert_sound h.1).trans ?_
                  rw [List.nil_append, ← satisfiableWithRules_nil_iff realBuiltinSem namedInds]
                  have := satisfiableWithRules_congr realBuiltinSem (namedInds := namedInds)
                    (o := o ++ staticAxs) (a := ruleAxs) (b := []) (R := []) (S := lazy) fun i => by
                      rw [groundAllRulesWithGuard_oneOf_iff realBuiltinSem hG i]
                      exact ⟨fun ⟨h1, _⟩ => ⟨(fun _ h => nomatch h), h1⟩,
                        fun ⟨_, h2⟩ => ⟨h2, (fun _ h => nomatch h)⟩⟩
                  simpa using this
                · simp [throw, throwThe, MonadExceptOf.throw] at h


/-- The same for `decideWithSWRLFast?`, which drops the witness. -/
theorem decideWithSWRLFast_sound {o : Ontology} {namedInds : List IRI}
    {rules : List SWRLRule} {b : Bool}
    (ho : o.realFree = true) (hr : rulesRealSafeBuiltins rules = true)
    (hx : concreteGroundingExact o rules = true)
    (h : decideWithSWRLFast? o namedInds rules = .ok (some b)) :
    b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds o rules := by
  unfold decideWithSWRLFast? at h
  cases hw : decideWithSWRLFastWitness? o namedInds rules with
  | error e => rw [hw] at h; cases h
  | ok res =>
    rw [hw] at h
    obtain ⟨a, w⟩ := res
    simp only [Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    exact decideWithSWRLFastWitness_sound ho hr hx hw

end Assembly

end Sabrina.OWL2.SWRL
