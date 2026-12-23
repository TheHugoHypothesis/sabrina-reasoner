import Sabrina.Services.Rules.SWRLReduction.ConcreteComplete
import Proofs.Services.Rules.SWRLReduction.ConcreteSound

/-! Proofs about `Sabrina.Services.Rules.SWRLReduction.ConcreteComplete`. -/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-! ## 6. The rounds -/

theorem mem_expandDataCandidates {sub : List (IRI × IRI)} {facts : DataCandidates}
    {f : IRI × Literal} (h : f ∈ expandDataCandidates sub facts) :
    ∃ g ∈ facts, f.2 = g.2 ∧ (f.1 = g.1 ∨ (g.1, f.1) ∈ sub) := by
  simp only [expandDataCandidates, List.mem_eraseDups, List.mem_flatMap] at h
  obtain ⟨⟨p, l⟩, hg, hf⟩ := h
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨_, hg, rfl, .inl rfl⟩
  · obtain ⟨⟨q, r⟩, hqr, he⟩ := List.mem_filterMap.mp hf
    dsimp only at he
    split at he
    · rename_i hq
      cases he
      simp only [beq_iff_eq] at hq
      subst hq
      exact ⟨_, hg, rfl, .inr hqr⟩
    · cases he

theorem expandDataCandidates_mem {sub : List (IRI × IRI)} {facts : DataCandidates}
    {g : IRI × Literal} (hg : g ∈ facts) {q : IRI} (hq : g.1 = q ∨ (g.1, q) ∈ sub) :
    (q, g.2) ∈ expandDataCandidates sub facts := by
  simp only [expandDataCandidates, List.mem_eraseDups, List.mem_flatMap]
  refine ⟨g, hg, ?_⟩
  rcases hq with rfl | hq
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_, hq, by simp⟩)

theorem groundConcreteInstance_outs_decode {emit : Bool} {rI : SWRLRule}
    {envD : List (IRI × Literal)} {axs : List Axiom} {hd : DataCandidates}
    (h : groundConcreteInstance emit rI envD = .ok (axs, hd)) :
    ∀ q ∈ hd, (decodeLiteral q.2).isSome = true := by
  simp only [groundConcreteInstance, bind, Except.bind] at h
  cases hp : propagateBuiltinsAux (rI.body.length + 2) envD rI.body with
  | error e => rw [hp] at h; cases h
  | ok r =>
    rw [hp] at h
    cases r with
    | none =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro q hq; cases hq
    | some r =>
      obtain ⟨env, rem⟩ := r
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      rename_i hchk
      have hhd : hd = headDataCandidates
          ⟨rem.map (SWRLAtom.subst [] env), rI.head.map (SWRLAtom.subst [] env)⟩ := by
        split at h
        · split at h
          · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            exact h.2.symm
          · cases h
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          exact h.2.symm
      subst hhd
      intro q hq
      obtain ⟨a, ha, hqa⟩ := List.mem_filterMap.mp hq
      cases a with
      | dataPropertyAtom p x y =>
        cases y with
        | lit l =>
          simp only [Option.some.injEq] at hqa
          subst hqa
          have hf := List.any_eq_false.mp (Bool.eq_false_iff.mpr hchk) _
            (List.mem_append_right _ ha)
          cases hv : decodeLiteral l with
          | none => simp [hv] at hf
          | some _ => rfl
        | var => cases hqa
      | _ => cases hqa

theorem groundConcreteRule_outs_decode {F : DataCandidates} {namedInds : List IRI} {r : SWRLRule}
    {emit : Bool} {axs : List Axiom} {outs : DataCandidates}
    (h : groundConcreteRule F namedInds r emit = .ok (axs, outs)) :
    ∀ q ∈ outs, (decodeLiteral q.2).isSome = true := by
  simp only [groundConcreteRule, bind, Except.bind] at h
  split at h
  · cases h
  simp only [pure, Except.pure] at h
  split at h
  · cases h
  rename_i envs? _
  cases envs? with
  | none =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro q hq; cases hq
  | some envsD =>
    dsimp only at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro q hq; cases hq
    split at h
    · cases h
    rename_i results hm
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro q hq
    obtain ⟨o1, ho1, hq⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hq)
    obtain ⟨x, -, hx⟩ := mem_mapM_except hm o1 ho1
    exact groundConcreteInstance_outs_decode hx q hq

section Rounds

variable (sub : List (IRI × IRI)) (namedInds : List IRI) (inputs : List ConcreteRuleInput)
variable (keepB : IRI × Literal → Bool)

theorem groundRoundsAux_complete :
    ∀ (n : Nat) {facts : DataCandidates} {pending : List ConcreteRuleInput}
      {lowered out : List (Axiom × SWRLRule)},
    (∀ inp ∈ inputs, inp ∈ pending ∨ RoundDone sub namedInds keepB facts lowered inp) →
    (∀ inp ∈ pending, inp ∈ inputs) →
    groundRoundsAux sub namedInds inputs keepB true n facts pending lowered = .ok out →
    ∃ F : DataCandidates, (∀ f ∈ facts, f ∈ F) ∧
      (∀ f ∈ F, f ∈ facts ∨ (keepB f = true ∧ (decodeLiteral f.2).isSome = true)) ∧
      ∀ inp ∈ inputs, RoundDone sub namedInds keepB F out inp
  | 0, _, _, _, _, _, _, h => by simp [groundRoundsAux] at h
  | n + 1, facts, pending, lowered, out, hinv, hpend, h => by
    simp only [groundRoundsAux, bind, Except.bind] at h
    split at h
    · cases h
    rename_i res hm
    -- each pending input was grounded on `facts`
    have hstep : ∀ inp ∈ pending, ∃ axs outs,
        groundConcreteRule facts namedInds inp.2.1 true = .ok (axs, outs) ∧
        (∀ a ∈ axs, (a, inp.1) ∈ res.flatMap (·.1)) ∧ (∀ q ∈ outs, q ∈ res.flatMap (·.2)) := by
      intro inp hinp
      obtain ⟨y, hy, hf⟩ := mapM_except_of_mem hm inp hinp
      cases hg : groundConcreteRule facts namedInds inp.2.1 true with
      | error e => rw [hg] at hf; cases hf
      | ok ao =>
        rw [hg] at hf
        simp only [pure, Except.pure, Except.ok.injEq] at hf
        subst hf
        exact ⟨ao.1, ao.2, rfl, fun a ha => List.mem_flatMap.mpr ⟨_, hy, List.mem_map_of_mem ha⟩,
          fun q hq => List.mem_flatMap.mpr ⟨_, hy, hq⟩⟩
    have hdec : ∀ f ∈ expandDataCandidates sub (res.flatMap (·.2)),
        (decodeLiteral f.2).isSome = true := by
      intro f hf
      obtain ⟨g, hg, h2, -⟩ := mem_expandDataCandidates hf
      obtain ⟨y, hy, hgy⟩ := List.mem_flatMap.mp hg
      obtain ⟨inp, -, hf'⟩ := mem_mapM_except hm y hy
      cases hc : groundConcreteRule facts namedInds inp.2.1 true with
      | error e => rw [hc] at hf'; cases hf'
      | ok ao =>
        rw [hc] at hf'
        simp only [pure, Except.pure, Except.ok.injEq] at hf'
        subst hf'
        rw [h2]; exact groundConcreteRule_outs_decode hc g hgy
    have hmono : ∀ {F : DataCandidates} {low low' : List (Axiom × SWRLRule)} {inp},
        (∀ x ∈ low, x ∈ low') → (∀ f ∈ F, f ∈ F) →
        RoundDone sub namedInds keepB F low inp → RoundDone sub namedInds keepB F low' inp := by
      intro F low low' inp hl _ ⟨F', axs, outs, hag, hg, ha, ho⟩
      exact ⟨F', axs, outs, hag, hg, fun a h => hl _ (ha a h), ho⟩
    split at h
    · -- no new candidate: done
      rename_i hemp
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨facts, fun f h => h, fun f h => .inl h, fun inp hinp => ?_⟩
      have hlow : ∀ x ∈ lowered ++ res.flatMap (·.1), x ∈ (lowered ++ res.flatMap (·.1)).eraseDups :=
        fun x hx => List.mem_eraseDups.mpr hx
      rcases hinv inp hinp with hp | hd
      · obtain ⟨axs, outs, hg, ha, ho⟩ := hstep inp hp
        refine ⟨facts, axs, outs, fun _ _ => Iff.rfl, hg,
          fun a h => hlow _ (List.mem_append_right _ (ha a h)), fun f hf hk => ?_⟩
        by_cases hn : f ∈ facts
        · exact hn
        exfalso
        have : f ∈ (expandDataCandidates sub (res.flatMap (·.2))).filter
            (fun fact => keepB fact && !facts.contains fact) := by
          refine List.mem_filter.mpr ⟨?_, by simp [hk, hn]⟩
          obtain ⟨g, hg', h2, h1⟩ := mem_expandDataCandidates hf
          have := expandDataCandidates_mem (sub := sub) (ho g hg') (h1.elim (fun e => .inl e.symm) .inr)
          obtain ⟨f1, f2⟩ := f
          dsimp only at h2; subst h2; exact this
        rw [List.isEmpty_iff] at hemp
        rw [hemp] at this; cases this
      · exact hmono (fun x hx => hlow _ (List.mem_append_left _ hx)) (fun f h => h) hd
    split at h
    · cases h
    -- recurse with the new candidates
    rename_i hemp _
    let delta := (expandDataCandidates sub (res.flatMap (·.2))).filter
      (fun fact => keepB fact && !facts.contains fact)
    let changed := (delta.map Prod.fst).eraseDups
    have hagree : ∀ inp : ConcreteRuleInput, (inp.2.2.any changed.contains) = false →
        ∀ f : IRI × Literal, f.1 ∈ inp.2.2 → (f ∈ facts ↔ f ∈ facts ++ delta) := by
      intro inp hc f hf
      refine ⟨fun h => List.mem_append_left _ h, fun h => ?_⟩
      rcases List.mem_append.mp h with h | h
      · exact h
      · have : f.1 ∈ changed := List.mem_eraseDups.mpr (List.mem_map_of_mem h)
        have := List.any_eq_false.mp hc f.1 hf
        simp_all
    have hinv' : ∀ inp ∈ inputs, inp ∈ inputs.filter (fun (inp : ConcreteRuleInput) =>
        inp.2.2.any changed.contains) ∨
        RoundDone sub namedInds keepB (facts ++ delta) (lowered ++ res.flatMap (·.1)) inp := by
      intro inp hinp
      by_cases hc : (inp.2.2.any changed.contains) = true
      · exact .inl (List.mem_filter.mpr ⟨hinp, hc⟩)
      right
      have hc' : (inp.2.2.any changed.contains) = false := by simpa using hc
      have hag := hagree inp hc'
      rcases hinv inp hinp with hp | ⟨F', axs, outs, hag', hg, ha, ho⟩
      · obtain ⟨axs, outs, hg, ha, ho⟩ := hstep inp hp
        refine ⟨facts, axs, outs, hag, hg, fun a h => List.mem_append_right _ (ha a h),
          fun f hf hk => ?_⟩
        by_cases hin : f ∈ facts
        · exact List.mem_append_left _ hin
        · refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, by simp [hk, hin]⟩)
          obtain ⟨g, hg', h2, h1⟩ := mem_expandDataCandidates hf
          have := expandDataCandidates_mem (sub := sub) (ho g hg') (h1.elim (fun e => .inl e.symm) .inr)
          obtain ⟨f1, f2⟩ := f
          dsimp only at h2; subst h2; exact this
      · exact ⟨F', axs, outs, fun f hf => (hag' f hf).trans (hag f hf), hg,
          fun a h => List.mem_append_left _ (ha a h),
          fun f hf hk => List.mem_append_left _ (ho f hf hk)⟩

    obtain ⟨F, hsub, hF, hdone⟩ := groundRoundsAux_complete n (facts := facts ++ delta)
      (lowered := lowered ++ res.flatMap (·.1)) hinv'
      (fun inp hinp => (List.mem_filter.mp hinp).1) h
    refine ⟨F, fun f hf => hsub f (List.mem_append_left _ hf), fun f hf => ?_, hdone⟩
    rcases hF f hf with hf | hf
    · rcases List.mem_append.mp hf with hf | hf
      · exact .inl hf
      · obtain ⟨hf1, hf2⟩ := List.mem_filter.mp hf
        simp only [Bool.and_eq_true] at hf2
        exact .inr ⟨hf2.1, hdec f hf1⟩
    · exact .inr hf

end Rounds

/-! ## 7. Concrete grounding is complete -/

/-- **Concrete grounding is complete** under the conditions `concreteDataClosed` checks, stated
    for a set `P` of data properties that contains every source property, is closed under
    subproperties, and does not contain `owl:topDataProperty`. A model `I` of the grounded axioms
    yields a restriction (`restrictData`) that satisfies every concretely grounded rule. The
    restriction keeps every property outside `P`, every seed value, and follows the data property
    hierarchy, so the ontology and the other rules survive it (`restrict_axiomHolds`). -/
theorem groundConcreteRules_complete {o : Ontology} {namedInds : List IRI}
    {rules : List (SWRLRule × SWRLRule)} {seedHeads : DataCandidates}
    {out : List (Axiom × SWRLRule)} (I : Interpretation realDatatypeMap) (P : List IRI)
    (h : groundConcreteRules o namedInds rules seedHeads = .ok out)
    (hPsrc : ∀ pr ∈ rules, ∀ v ∈ pr.2.bodyNonBuiltinDVars, ∀ q ∈ sourceProperties pr.2 v, q ∈ P)
    (hPdown : ∀ p q, (p, q) ∈ dataPropertyClosure o → q ∈ P → p ∈ P)
    (htopP : P.contains topDataProperty = false)
    (hseed : ∀ g ∈ dataCandidateSeed o ++ seedHeads, P.contains g.1 = true →
      (decodeLiteral g.2).isSome = true)
    (hok : ∀ pr ∈ rules, ∀ a ∈ pr.2.body, AtomOK a)
    (hcb : ∀ pr ∈ rules, ∀ a ∈ pr.2.body, ClassAtomOK P false a)
    (hch : ∀ pr ∈ rules, ∀ a ∈ pr.2.head, ClassAtomOK P true a)
    (hI : ∀ x ∈ out, axiomHolds I x.1) :
    ∃ (keep : IRI → I.Data → Prop) (htop : ∀ y, keep topDataProperty y),
      (∀ p, P.contains p = false → ∀ y, keep p y) ∧
      (∀ g ∈ dataCandidateSeed o ++ seedHeads, keep g.1 (I.literalValue g.2)) ∧
      (∀ p s, (p, s) ∈ dataPropertyClosure o → ∀ y, keep p y → keep s y) ∧
      ∀ pr ∈ rules, satisfiesDLSafeRule realBuiltinSem namedInds (restrictData I keep htop) pr.2 := by
  classical
  unfold groundConcreteRules at h
  split at h
  · rename_i hemp
    rw [List.isEmpty_iff] at hemp
    subst hemp
    exact ⟨fun _ _ => True, fun _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial,
      fun _ _ _ _ _ => trivial, fun pr hpr => nomatch hpr⟩
  let sub := dataPropertyClosure o
  let inputs : List ConcreteRuleInput := rules.map fun (original, r) =>
    (original, r, (r.bodyNonBuiltinDVars.flatMap (sourceProperties r)).eraseDups)
  let seed := dataCandidateSeed o ++ seedHeads
  have hreal : groundConcreteRounds sub namedInds inputs seed true = .ok out := by
    simp only [bind, Except.bind] at h
    split at h
    · split at h
      · cases h
      · exact h
    · exact h
  -- the source properties of the inputs
  let N := fun q => ∃ pr ∈ rules, ∃ v ∈ pr.2.bodyNonBuiltinDVars, q ∈ sourceProperties pr.2 v
  have hN : ∀ q, (∃ inp ∈ inputs, q ∈ inp.2.2) ↔ N q := by
    intro q
    constructor
    · rintro ⟨inp, hinp, hq⟩
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hinp
      simp only [List.mem_eraseDups, List.mem_flatMap] at hq
      obtain ⟨v, hv, hq⟩ := hq
      exact ⟨pr, hpr, v, hv, hq⟩
    · rintro ⟨pr, hpr, v, hv, hq⟩
      exact ⟨_, List.mem_map.mpr ⟨pr, hpr, rfl⟩,
        List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨v, hv, hq⟩)⟩
  have hNP : ∀ q, N q → q ∈ P := fun q ⟨pr, hpr, v, hv, hq⟩ => hPsrc pr hpr v hv q hq
  unfold groundConcreteRounds at hreal
  obtain ⟨F, hsub0, hF, hdone⟩ := groundRoundsAux_complete sub namedInds inputs _ _
    (fun inp hinp => .inl hinp) (fun inp h => h) hreal
  have hkeepB : ∀ f : IRI × Literal,
      ((inputs.flatMap fun (_, _, props) => props).eraseDups.contains f.1) = true ↔ N f.1 := by
    intro f
    rw [← hN]
    simp only [List.contains_iff_mem, List.mem_eraseDups, List.mem_flatMap]
  have hFkeep : ∀ f ∈ F, N f.1 ∧ (decodeLiteral f.2).isSome = true := by
    intro f hf
    rcases hF f hf with hf | ⟨hk, hd⟩
    · obtain ⟨hf1, hk⟩ := List.mem_filter.mp hf
      have hNf : N f.1 := (hkeepB f).mp hk
      refine ⟨hNf, ?_⟩
      obtain ⟨g, hg, h2, h1⟩ := mem_expandDataCandidates hf1
      rw [h2]
      refine hseed g hg (List.contains_iff_mem.mpr ?_)
      rcases h1 with h1 | h1
      · rw [← h1]; exact hNP _ hNf
      · exact hPdown _ _ h1 (hNP _ hNf)
    · exact ⟨(hkeepB f).mp hk, hd⟩
  have hseedF : ∀ g ∈ seed, ∀ q, N q → (g.1 = q ∨ (g.1, q) ∈ sub) → (q, g.2) ∈ F := by
    intro g hg q hq hgq
    refine hsub0 _ (List.mem_filter.mpr ⟨expandDataCandidates_mem hg hgq, ?_⟩)
    exact (hkeepB (q, g.2)).mpr hq
  let keep : IRI → I.Data → Prop := fun p y =>
    ∀ q, N q → (p = q ∨ (p, q) ∈ sub) → ∃ l, (q, l) ∈ F ∧ y = I.literalValue l
  have hPkeep : ∀ p, P.contains p = false → ∀ y, keep p y := by
    intro p hp y q hq hpq
    exfalso
    have hpP : p ∈ P := by
      rcases hpq with rfl | hpq
      · exact hNP _ hq
      · exact hPdown _ _ hpq (hNP _ hq)
    rw [List.contains_iff_mem.mpr hpP] at hp; cases hp
  have htop : ∀ y, keep topDataProperty y := hPkeep _ htopP
  refine ⟨keep, htop, hPkeep, fun g hg q hq hgq => ⟨g.2, hseedF g hg q hq hgq, rfl⟩,
    fun p s hps y hk q hq hsq => hk q hq ?_, fun pr hpr => ?_⟩
  · rcases hsq with rfl | hsq
    · exact .inr hps
    · refine .inr ?_
      have hsq' : (s, q) ∈ dataPropertyClosure o := hsq
      show (p, q) ∈ dataPropertyClosure o
      unfold dataPropertyClosure at hps hsq' ⊢
      rw [Sabrina.ALCH.closeIndexed_eq] at hps hsq' ⊢
      exact Sabrina.ALCH.close_trans hps hsq'
  · obtain ⟨F', axs, outs, hag, hg, ha, ho⟩ := hdone _ (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
    refine groundConcreteRule_complete I keep htop P hPkeep (hok pr hpr) (hcb pr hpr) (hch pr hpr)
      hg (fun a hax => hI _ (ha a hax)) (fun q hq q' hq' hqq' => ?_) ?_
    · exact ⟨q.2, ho _ (expandDataCandidates_mem hq hqq') ((hkeepB (q', q.2)).mpr hq'), rfl⟩
    · intro v hv q hq y hk
      have hNq : N q := ⟨pr, hpr, v, hv, hq⟩
      obtain ⟨l, hl, rfl⟩ := hk q hNq (.inl rfl)
      refine ⟨l, (hag (q, l) ?_).mpr hl, rfl, (hFkeep _ hl).2⟩
      exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨v, hv, hq⟩)

section Seeds

open Profile

theorem classDataValues_sig :
    ∀ (c : ClassExpr), ∀ q ∈ classDataValues c, q.1 ≠ topDataProperty →
      q.1 ≠ bottomDataProperty → (exprSig c).hasData q.1 = true ∧ q.2 ∈ classExprLiterals c
  | .complement c, q, hq, h1, h2 => classDataValues_sig c q hq h1 h2
  | .intersection a b, q, hq, h1, h2 | .union a b, q, hq, h1, h2 => by
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨hs, hl⟩ := classDataValues_sig a q hq h1 h2
      exact ⟨(Sig.subset_union_left _ _).2.2 _ hs, List.mem_append_left _ hl⟩
    · obtain ⟨hs, hl⟩ := classDataValues_sig b q hq h1 h2
      exact ⟨(Sig.subset_union_right _ _).2.2 _ hs, List.mem_append_right _ hl⟩
  | .objectSome _ c, q, hq, h1, h2 | .objectAll _ c, q, hq, h1, h2
  | .objectMin _ _ c, q, hq, h1, h2 | .objectMax _ _ c, q, hq, h1, h2
  | .objectExact _ _ c, q, hq, h1, h2 => by
    obtain ⟨hs, hl⟩ := classDataValues_sig c q hq h1 h2
    exact ⟨(Sig.subset_addObj _ _).2.2 _ hs, hl⟩
  | .dataValue p l, q, hq, h1, h2 => by
    simp only [classDataValues, List.mem_singleton] at hq
    subst hq
    exact ⟨Sig.hasData_addData_self _ _ h1 h2, List.mem_singleton_self _⟩
  | .named _, q, hq, _, _ | .oneOf _, q, hq, _, _ | .objectValue _ _, q, hq, _, _
  | .objectSelf _, q, hq, _, _ | .dataSome _ _, q, hq, _, _ | .dataAll _ _, q, hq, _, _
  | .dataMin _ _ _, q, hq, _, _ | .dataMax _ _ _, q, hq, _, _
  | .dataExact _ _ _, q, hq, _, _ => by simp [classDataValues] at hq

/-- The asserted values of an axiom of `o` are candidate seeds. -/
theorem axiomDataValues_seed {o : Ontology} {a : Axiom} (ha : a ∈ o) {q : IRI × Literal}
    (hq : q ∈ axiomDataValues a) (h1 : q.1 ≠ topDataProperty) (h2 : q.1 ≠ bottomDataProperty) :
    q ∈ dataCandidateSeed o := by
  have key : (axiomSig a).hasData q.1 = true ∧ q.2 ∈ axiomLiterals a := by
    cases a with
    | subClassOf a b =>
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨hs, hl⟩ := classDataValues_sig a q hq h1 h2
        exact ⟨(Sig.subset_union_left _ _).2.2 _ hs, List.mem_append_left _ hl⟩
      · obtain ⟨hs, hl⟩ := classDataValues_sig b q hq h1 h2
        exact ⟨(Sig.subset_union_right _ _).2.2 _ hs, List.mem_append_right _ hl⟩
    | equivalentClasses cs | disjointClasses cs =>
      obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨hs, hl⟩ := classDataValues_sig c q hq h1 h2
      exact ⟨(exprListSig_mem hc).2.2 _ hs, List.mem_flatMap.mpr ⟨c, hc, hl⟩⟩
    | disjointUnion h cs =>
      obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨hs, hl⟩ := classDataValues_sig c q hq h1 h2
      exact ⟨(Sig.subset_addCls _ _).2.2 _ ((exprListSig_mem hc).2.2 _ hs),
        List.mem_flatMap.mpr ⟨c, hc, hl⟩⟩
    | objectPropertyDomain r c | objectPropertyRange r c =>
      obtain ⟨hs, hl⟩ := classDataValues_sig c q hq h1 h2
      exact ⟨(Sig.subset_addObj _ _).2.2 _ hs, hl⟩
    | dataPropertyDomain r c =>
      obtain ⟨hs, hl⟩ := classDataValues_sig c q hq h1 h2
      exact ⟨(Sig.subset_addData _ _).2.2 _ hs, hl⟩
    | hasKey c rs ds =>
      obtain ⟨hs, hl⟩ := classDataValues_sig c q hq h1 h2
      exact ⟨(Sig.subset_union_left _ _).2.2 _ ((Sig.subset_union_left _ _).2.2 _ hs), hl⟩
    | classAssertion c _ => exact classDataValues_sig c q hq h1 h2
    | dataAssertion p _ l =>
      simp only [axiomDataValues, List.mem_singleton] at hq
      subst hq
      exact ⟨Sig.hasData_addData_self _ _ h1 h2, List.mem_singleton_self _⟩
    | _ => simp [axiomDataValues] at hq
  obtain ⟨hs, hl⟩ := key
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨q.1, List.contains_iff_mem.mp hs,
    List.mem_map.mpr ⟨q.2, hl, rfl⟩⟩⟩

theorem mem_dataCandidateSeed {o : Ontology} {g : IRI × Literal} (hg : g ∈ dataCandidateSeed o) :
    ∃ a ∈ o, g.1 ∈ (axiomSig a).data ∧ g.2 ∈ axiomLiterals a := by
  obtain ⟨a, ha, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨p, hp, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg
  exact ⟨a, ha, hp, hl⟩

end Seeds

theorem dataOpenIn_nil : ∀ (pos : Bool) (c : ClassExpr), dataOpenIn [] pos c = false
  | pos, .complement c => dataOpenIn_nil (!pos) c
  | pos, .intersection a b | pos, .union a b => by
    simp [dataOpenIn, dataOpenIn_nil pos a, dataOpenIn_nil pos b]
  | pos, .objectSome _ c | pos, .objectAll _ c | pos, .objectMin _ _ c => by
    simp [dataOpenIn, dataOpenIn_nil pos c]
  | pos, .objectMax _ _ c => by simp [dataOpenIn, dataOpenIn_nil (!pos) c]
  | _, .objectExact _ _ c => by simp [dataOpenIn, dataOpenIn_nil true c, dataOpenIn_nil false c]
  | _, .named _ | _, .oneOf _ | _, .objectValue _ _ | _, .objectSelf _ | _, .dataSome _ _
  | _, .dataAll _ _ | _, .dataMin _ _ _ | _, .dataMax _ _ _ | _, .dataExact _ _ _
  | _, .dataValue _ _ => by simp [dataOpenIn]

theorem dataValueOn_nil : ∀ (c : ClassExpr), dataValueOn [] c = false
  | .complement c => dataValueOn_nil c
  | .intersection a b | .union a b => by simp [dataValueOn, dataValueOn_nil a, dataValueOn_nil b]
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c
  | .objectExact _ _ c => by simp [dataValueOn, dataValueOn_nil c]
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ | .dataSome _ _ | .dataAll _ _
  | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ | .dataValue _ _ => by simp [dataValueOn]

theorem axiomDataOpen_nil (a : Axiom) : axiomDataOpen [] a = false := by
  cases a <;> simp [axiomDataOpen, dataOpenIn_nil, dataOpenBoth]

theorem atomDataOpen_classAtomOK {P : List IRI} {pos : Bool} {a : SWRLAtom}
    (h1 : atomDataOpen P pos a = false) (h2 : atomValueOpen P a = false) : ClassAtomOK P pos a := by
  cases a with
  | classAtom c x => exact ⟨h1, h2⟩
  | _ => trivial

theorem concreteDataClosed_facts {o : Ontology} {rules : List SWRLRule}
    (h : concreteDataClosed o rules = true) :
    ClosedFacts o rules (concreteSourceProps o rules) := by
  unfold concreteDataClosed at h
  -- the source properties form `P`, closed downward
  have hsrc : ∀ r ∈ (rules.map rollupLocalDataVars).filter needsConcreteGrounding,
      ∀ v ∈ r.bodyNonBuiltinDVars, ∀ q ∈ sourceProperties r v, q ∈ concreteSourceProps o rules := by
    intro r hr v hv q hq
    have hs : q ∈ (((rules.map rollupLocalDataVars).filter needsConcreteGrounding).flatMap
        fun r => r.bodyNonBuiltinDVars.flatMap (sourceProperties r)).eraseDups :=
      List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨v, hv, hq⟩⟩)
    unfold concreteSourceProps
    dsimp only
    split
    · rename_i he; rw [List.isEmpty_iff] at he; rw [he] at hs; cases hs
    · exact List.mem_eraseDups.mpr (List.mem_append_left _ hs)
  have hdown : ∀ p q, (p, q) ∈ dataPropertyClosure o → q ∈ concreteSourceProps o rules →
      p ∈ concreteSourceProps o rules := by
    intro p q hpq hq
    unfold concreteSourceProps at hq ⊢
    dsimp only at hq ⊢
    split at hq
    · cases hq
    rename_i hne
    rw [if_neg hne]
    rcases List.mem_append.mp (List.mem_eraseDups.mp hq) with hq | hq
    · refine List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hpq, ?_⟩))
      simp only [List.contains_iff_mem.mpr hq, ↓reduceIte]
    · obtain ⟨⟨q', s⟩, hqs, he⟩ := List.mem_filterMap.mp hq
      dsimp only at he
      split at he
      · rename_i hs
        cases he
        have hps : (p, s) ∈ dataPropertyClosure o := by
          unfold dataPropertyClosure at hpq hqs ⊢
          rw [Sabrina.ALCH.closeIndexed_eq] at hpq hqs ⊢
          exact Sabrina.ALCH.close_trans hpq hqs
        refine List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hps, ?_⟩))
        simp only [hs, ↓reduceIte]
      · cases he
  dsimp only at h
  rcases Bool.or_eq_true_iff.mp h with he | h
  · -- no source property
    rw [List.isEmpty_iff] at he
    rw [he] at hsrc hdown ⊢
    exact ⟨hsrc, hdown, rfl, fun a _ => axiomDataOpen_nil a, fun a _ hs => by simp at hs,
      fun r _ a _ => by cases a <;> first | trivial | exact ⟨dataOpenIn_nil _ _, dataValueOn_nil _⟩,
      fun r _ a _ => by cases a <;> first | trivial | exact ⟨dataOpenIn_nil _ _, dataValueOn_nil _⟩,
      fun r _ a _ => by cases a <;> simp [atomValueOpen, dataValueOn_nil] <;> split <;> simp⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨htop, hax⟩, hlits⟩, hrules⟩ := h
  refine ⟨hsrc, hdown, htop, fun a ha => by simpa using hax a ha, fun a ha hs l hl => ?_,
    fun r hr a ha => ?_, fun r hr a ha => ?_, fun r hr a ha => ?_⟩
  · rcases hlits a ha with h1 | h1
    · exfalso
      obtain ⟨x, hx, hxc⟩ := List.any_eq_true.mp hs
      exact h1 x hx (by simpa using hxc)
    · exact h1 l hl
  · obtain ⟨⟨hb, -⟩, hv⟩ := hrules r hr
    exact atomDataOpen_classAtomOK (by simpa using hb a ha)
      (by simpa using hv a (List.mem_append_left _ ha))
  · obtain ⟨⟨-, hh⟩, hv⟩ := hrules r hr
    exact atomDataOpen_classAtomOK (by simpa using hh a ha)
      (by simpa using hv a (List.mem_append_right _ ha))
  · obtain ⟨-, hv⟩ := hrules r hr
    simpa using hv a ha

/-! ## 9. Concrete grounding is exact -/

theorem mem_dataPropertyClosure_of_edge {o : Ontology} {a : Axiom} (ha : a ∈ o) {r s : IRI}
    (h : (r, s) ∈ axiomDataEdges a) : (r, s) ∈ dataPropertyClosure o := by
  unfold dataPropertyClosure
  rw [Sabrina.ALCH.closeIndexed_eq]
  refine Sabrina.ALCH.mem_close (List.mem_flatMap.mpr ⟨a, ha, ?_⟩)
  cases a <;> simp_all [axiomDataEdges]

theorem head_dataProperty_lit {r : SWRLRule} (hn : needsConcreteGrounding r = false)
    {p : IRI} {x : IArg} {y : DArg} (ha : SWRLAtom.dataPropertyAtom p x y ∈ r.head) :
    ∃ l, y = .lit l ∧ (p, l) ∈ headDataCandidates r := by
  cases y with
  | lit l => exact ⟨l, rfl, List.mem_filterMap.mpr ⟨_, ha, rfl⟩⟩
  | var v =>
    exfalso
    simp only [needsConcreteGrounding, SWRLRule.hasDVars, Bool.or_eq_false_iff,
      Bool.not_eq_false', List.isEmpty_iff] at hn
    have : v ∈ r.dVars := by
      simp only [SWRLRule.dVars, SWRLRule.headDVars, List.mem_eraseDups, List.mem_append,
        List.mem_flatMap]
      exact .inr ⟨_, ha, by simp [SWRLAtom.dVars, DArg.vars]⟩
    rw [hn.1] at this; cases this

/-- **Concrete grounding is exact** under `concreteGroundingExact`: the ontology with the
    rolled-up rules is satisfiable exactly when the ontology with the grounded axioms and the
    rules that need no concrete grounding is, under the official semantics. -/
theorem concreteGrounding_sat_iff {o : Ontology} {namedInds : List IRI} {rules : List SWRLRule}
    {concrete static : List (SWRLRule × SWRLRule)} {out : List (Axiom × SWRLRule)}
    (hexact : concreteGroundingExact o rules = true)
    (hpart : (rules.map fun r => (r, rollupLocalDataVars r)).partition
      (fun (_, r) => needsConcreteGrounding r) = (concrete, static))
    (h : groundConcreteRules o namedInds concrete
      (static.flatMap fun (_, r) => headDataCandidates r) = .ok out) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds o
        (rules.map rollupLocalDataVars) ↔
      SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds (o ++ out.map Prod.fst)
        (static.map Prod.snd) := by
  classical
  unfold concreteGroundingExact at hexact
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hexact
  obtain ⟨⟨hclosed, -⟩, hokB⟩ := hexact
  have facts := concreteDataClosed_facts hclosed
  rw [List.partition_eq_filter_filter] at hpart
  simp only [Prod.mk.injEq] at hpart
  obtain ⟨hc, hs⟩ := hpart
  have hmemc : ∀ pr ∈ concrete, pr.2 ∈ (rules.map rollupLocalDataVars).filter
      needsConcreteGrounding := by
    intro pr hpr
    rw [← hc] at hpr
    obtain ⟨hpr, hn⟩ := List.mem_filter.mp hpr
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hpr
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem hr, hn⟩
  have hmems : ∀ pr ∈ static, pr.2 ∈ rules.map rollupLocalDataVars ∧
      needsConcreteGrounding pr.2 = false := by
    intro pr hpr
    rw [← hs] at hpr
    obtain ⟨hpr, hn⟩ := List.mem_filter.mp hpr
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hpr
    exact ⟨List.mem_map_of_mem hr, by simpa using hn⟩
  have hsplit : ∀ r ∈ rules.map rollupLocalDataVars,
      (∃ pr ∈ concrete, pr.2 = r) ∨ (∃ pr ∈ static, pr.2 = r) := by
    intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    cases hn : needsConcreteGrounding (rollupLocalDataVars r0)
    · refine .inr ⟨(r0, rollupLocalDataVars r0), ?_, rfl⟩
      rw [← hs]
      exact List.mem_filter.mpr ⟨List.mem_map_of_mem (f := fun r => (r, rollupLocalDataVars r)) hr0,
        by simp [hn]⟩
    · refine .inl ⟨(r0, rollupLocalDataVars r0), ?_, rfl⟩
      rw [← hc]
      exact List.mem_filter.mpr ⟨List.mem_map_of_mem (f := fun r => (r, rollupLocalDataVars r)) hr0,
        hn⟩
  have hok : ∀ pr ∈ concrete, ∀ a ∈ pr.2.body, AtomOK a := fun pr hpr a ha =>
    atomOK_of_concreteOK (hokB _ (hmemc pr hpr) a ha)
  constructor
  · rintro ⟨I0, assign, hsat, hrules⟩
    refine ⟨I0, assign, fun a ha => ?_, fun r hr => ?_⟩
    · rcases List.mem_append.mp ha with ha | ha
      · exact hsat a ha
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        exact groundConcreteRules_sound (fun pr hpr => ⟨hok pr hpr,
          hrules _ (List.mem_filter.mp (hmemc pr hpr)).1⟩) h x hx
    · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hr
      exact hrules _ (hmems pr hpr).1
  · rintro ⟨I0, assign, hsat, hstatic⟩
    let I := I0.withAnonymous assign
    let P := concreteSourceProps o rules
    have hseed : ∀ g ∈ dataCandidateSeed o ++ static.flatMap (fun (_, r) => headDataCandidates r),
        P.contains g.1 = true → (decodeLiteral g.2).isSome = true := by
      intro g hg hP
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨a, ha, hp, hl⟩ := mem_dataCandidateSeed hg
        exact facts.lits a ha (List.any_eq_true.mpr ⟨g.1, hp, hP⟩) g.2 hl
      · obtain ⟨pr, hpr, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨a, ha, hga⟩ := List.mem_filterMap.mp hg
        cases a with
        | dataPropertyAtom p x y =>
          cases y with
          | lit l =>
            simp only [Option.some.injEq] at hga
            subst hga
            have := facts.values _ (hmems pr hpr).1 _ (List.mem_append_right _ ha)
            simp only [atomValueOpen, Bool.and_eq_false_iff] at this
            rcases this with h1 | h1
            · rw [hP] at h1; cases h1
            · simpa using h1
          | var => cases hga
        | _ => cases hga
    obtain ⟨keep, htop, hPkeep, hseedK, hmono, hconc⟩ := groundConcreteRules_complete
      (out := out) I P h (fun pr hpr => facts.src _ (hmemc pr hpr)) facts.down facts.top hseed hok
      (fun pr hpr => facts.body _ (List.mem_filter.mp (hmemc pr hpr)).1)
      (fun pr hpr => facts.head _ (List.mem_filter.mp (hmemc pr hpr)).1)
      (fun x hx => hsat _ (List.mem_append_right _ (List.mem_map_of_mem hx)))
    refine ⟨restrictData I0 keep htop, assign, ?_, ?_⟩
    · show satisfies (restrictData I keep htop) o
      intro a ha
      refine restrict_axiomHolds I keep htop P hPkeep a (facts.axioms a ha) (fun q hq hP hb => ?_)
        (fun r s hrs y hk => hmono r s (mem_dataPropertyClosure_of_edge ha hrs) y hk)
        (hsat a (List.mem_append_left _ ha))
      have ht : q.1 ≠ topDataProperty := fun he => by
        have := facts.top; rw [← he, hP] at this; cases this
      exact hseedK q (List.mem_append_left _ (axiomDataValues_seed ha hq ht hb))
    · show ∀ r ∈ rules.map rollupLocalDataVars,
        satisfiesDLSafeRule realBuiltinSem namedInds (restrictData I keep htop) r
      intro r hr
      rcases hsplit r hr with ⟨pr, hpr, rfl⟩ | ⟨pr, hpr, rfl⟩
      · exact hconc pr hpr
      · intro σI σD hbound hbody a ha
        have hI := hstatic _ (List.mem_map_of_mem hpr) σI σD hbound
          (fun b hb => restrict_atom_down I keep htop P hPkeep (facts.body _ hr b hb) σI σD
            (hbody b hb)) a ha
        refine restrict_atom_up I keep htop P hPkeep (facts.head _ hr a ha) σI σD
          (fun p x y hax => ?_) hI
        subst hax
        obtain ⟨l, rfl, hpl⟩ := head_dataProperty_lit (hmems pr hpr).2 ha
        exact hseedK (p, l) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨pr, hpr, hpl⟩))

end Sabrina.OWL2.SWRL
