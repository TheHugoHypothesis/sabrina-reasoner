import Sabrina.Kernel.SaturationSoundness.StepRules

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph

variable {p : Problem}

theorem satStepNode_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf)
    {adds : WorkQueue} (hadds : AddsSound c i st scopeOf adds)
    {forward : Std.HashSet Nat} (hfwd : ∀ u ∈ forward, u < st.rep.size)
    {v lbl : Nat} (hv : v < st.rep.size)
    (hlbl : ∀ x, nodePremise c i st.rep scopeOf v x → holds i x (c.concept lbl)) :
    let res := satStepNode c c.index paths (SatConfig.build c c.index) ⟨st, adds, forward⟩ v lbl
    ∃ scopeOf',
      StateSoundWith c i spec res.st scopeOf' ∧
      GrowsState st res.st scopeOf scopeOf' ∧
      AddsSound c i res.st scopeOf' res.adds ∧
      (∀ u ∈ res.forward, u < res.st.rep.size) := by
  unfold satStepNode State.markClashed State.addFunctional State.addUniversal
    State.addNominalWatch State.addDisjWatch modifyPushPair modifyPushNat setBoolTrue
  dsimp only
  cases hnd : c.table.nodes.getD lbl .top with
  | bottom =>
    dsimp only
    have hbot := concept_of_nodeAt_bottom c hnd
    have hsCl := setClashed_sound c i spec hs (v := v) (fun x hx => by
      have h := hlbl x hx; rw [hbot] at h; exact h)
    exact ⟨scopeOf, hsCl, GrowsState.of_same rfl rfl, hadds, hfwd⟩
  | conj l r =>
    dsimp only
    have hconj := concept_of_nodeAt_conj c hnd
    have hfinConj : ∀ a, AddsSound c i st scopeOf a →
        ∃ scopeOf',
          let res := (if !(st.labels.getD v {}).contains r = true then pure { st, adds := a.push v r, forward }
                      else pure { st, adds := a, forward } : Id StepAcc).run
          StateSoundWith c i spec res.st scopeOf' ∧
          GrowsState st res.st scopeOf scopeOf' ∧
          AddsSound c i res.st scopeOf' res.adds ∧
          (∀ u ∈ res.forward, u < res.st.rep.size) := by
      intro a ha
      split
      · simp only [Id.run_pure]
        exact ⟨scopeOf, hs, GrowsState.refl st scopeOf,
          workQueue_push_sound
            (P := fun u k => u < st.rep.size ∧ ∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept k))
            ha.1 ha.2 ⟨hv, fun x hx => by have h := hlbl x hx; rw [hconj] at h; exact h.2⟩, hfwd⟩
      · simp only [Id.run_pure]
        exact ⟨scopeOf, hs, GrowsState.refl st scopeOf, ha, hfwd⟩
    split
    · exact hfinConj (adds.push v l) (workQueue_push_sound
        (P := fun u k => u < st.rep.size ∧ ∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept k))
        hadds.1 hadds.2 ⟨hv, fun x hx => by have h := hlbl x hx; rw [hconj] at h; exact h.1⟩)
    · exact hfinConj adds hadds
  | disj l r =>
    dsimp only
    obtain ⟨hndGet, hdisjC⟩ := concept_of_nodeAt_disj c hnd
    have hres := resolveUnits_sound c i spec hs hv #[lbl] (fun d hd => by
      simp at hd; subst hd; exact ⟨l, r, hndGet⟩)
    let st0 := resolveUnits (SatConfig.build c c.index).disjunctions (st.labels.getD v {}) v #[lbl] st
    have hs0 : StateSoundWith c i spec st0 scopeOf := hres.1
    have hrep0 : st0.rep = st.rep := hres.2.1
    have hno0 : st0.nodeOf = st.nodeOf := hres.2.2.1
    have hew1S := ensureWitness_sound c i spec hs0 l #[] (SatConfig.build c c.index).initial
      (fun tp htp => satConfig_initial_sound c i hm htp)
    have hno1L := ensureWitness_empty_nodeOf st0 l (SatConfig.build c c.index).initial
    cases hew1 : st0.ensureWitness l #[] (SatConfig.build c c.index).initial with
    | mk vl st1 =>
      dsimp only
      rw [hew1] at hew1S hno1L
      obtain ⟨sc1, hs1, hext1, hvllt, hvlrep, hvlsc⟩ := hew1S
      have hew2S := ensureWitness_sound c i spec hs1 r #[] (SatConfig.build c c.index).initial
        (fun tp htp => satConfig_initial_sound c i hm htp)
      have hno2R := ensureWitness_empty_nodeOf st1 r (SatConfig.build c c.index).initial
      cases hew2 : st1.ensureWitness r #[] (SatConfig.build c c.index).initial with
      | mk vr st2 =>
        dsimp only
        rw [hew2] at hew2S hno2R
        obtain ⟨sc2, hs2, hext2, hvrlt, hvrrep, hvrsc⟩ := hew2S
        have hno2L : st2.nodeOf[l]? = some vl := hext2.nodeOfMono l vl hno1L
        have hvllt2 : vl < st2.rep.size := Nat.lt_of_lt_of_le hvllt hext2.sizeLe
        have hg02 : GrowsState st st2 scopeOf sc2 :=
          (GrowsState.of_same hrep0 hno0).trans ((GrowsState.of_extends hext1).trans (GrowsState.of_extends hext2))
        have hv2 : v < st2.rep.size := Nat.lt_of_lt_of_le hv hg02.sizeLe
        have hlbl2 : ∀ x, nodePremise c i st2.rep sc2 v x → holds i x (c.concept lbl) :=
          fun x hx => hlbl x ((hg02.nodePremise_iff hv x).mp hx)
        let dw2 := (st2.disjWatch.modify vl (·.push (v, lbl))).modify vr (·.push (v, lbl))
        let st3 : State := { st2 with disjWatch := dw2 }
        have hs3 : StateSoundWith c i spec st3 sc2 := { hs2 with
          disjWatchSound := by
            intro w u d hud
            dsimp only [st3] at hud
            rcases (mem_getD_modify_push _ vr w (v, lbl) (u, d)).mp hud with h1 | ⟨rfl, heq, _⟩
            · rcases (mem_getD_modify_push _ vl w (v, lbl) (u, d)).mp h1 with h0 | ⟨rfl, heq, _⟩
              · exact hs2.disjWatchSound w u d h0
              · cases heq
                refine ⟨hvllt2, hv2, hlbl2, fun l' r' hlr' => ?_⟩
                rw [hnd] at hlr'; cases hlr'; exact .inl hno2L
            · cases heq
              refine ⟨hvrlt, hv2, hlbl2, fun l' r' hlr' => ?_⟩
              rw [hnd] at hlr'; cases hlr'; exact .inr hno2R
        }
        have hg03 : GrowsState st st3 scopeOf sc2 := hg02.trans (GrowsState.of_same rfl rfl)
        have hadds3 : AddsSound c i st3 sc2 adds := addsSound_of_grows hg03 hadds
        have hvlRep2 : st3.rep.getD vl 0 = l := (hext2.repEq vl hvllt).trans hvlrep
        have hvlSc2 : sc2 vl = [] := (hext2.scopeEq vl hvllt).trans (by simpa using hvlsc)
        have hvrSc2 : sc2 vr = [] := by simpa using hvrsc
        let Q (res : StepAcc) : Prop :=
          ∃ scopeOf', StateSoundWith c i spec res.st scopeOf' ∧
            GrowsState st res.st scopeOf scopeOf' ∧
            AddsSound c i res.st scopeOf' res.adds ∧
            (∀ u ∈ res.forward, u < res.st.rep.size)
        refine id_bind_inv (AddsSound c i st3 sc2) Q ?_ ?_
        · apply forIn_array_inv (P := AddsSound c i st3 sc2) hadds3
          intro d hd acc hacc
          by_cases hc : ((st2.labels.getD vl {}).contains d && !(st.labels.getD v {}).contains d) = true
          · simp only [hc, ↓reduceIte, Id.run_pure]
            have hcl : (st2.labels.getD vl {}).contains d = true := (Bool.and_eq_true_iff.mp hc).1
            exact workQueue_push_sound
              (P := fun u k => u < st3.rep.size ∧ ∀ x, nodePremise c i st3.rep sc2 u x → holds i x (c.concept k))
              hacc.1 hacc.2
              ⟨hv2, fun x hx => by
                have hlr : holds i x (c.concept l) ∨ holds i x (c.concept r) := by
                  have h := hlbl2 x hx; rw [hdisjC] at h; exact h
                rcases hlr with hlH | hrH
                · exact hs3.labelsSound vl hvllt2 d (Std.HashSet.contains_iff_mem.mp hcl) x
                    ⟨by simpa [hvlRep2] using hlH, by simp [hvlSc2]⟩
                · exact hs3.labelListSound hvrlt hd x
                    ⟨by simpa [st3, hvrrep] using hrH, by simp [hvrSc2]⟩⟩
          · have hcf : ((st2.labels.getD vl {}).contains d && !(st.labels.getD v {}).contains d) = false :=
              Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc
        · intro addsF haddsF
          simp only [Id.run_pure]
          exact ⟨sc2, hs3, hg03, haddsF, fun u hu => Nat.lt_of_lt_of_le (hfwd u hu) hg03.sizeLe⟩
  | some ρ f =>
    dsimp only
    have hsome := concept_of_nodeAt_some c hnd
    have hcnt : ∀ x, nodePremise c i st.rep scopeOf v x →
        AtLeast 1 (fun y => holdsOriented i (c.role ρ) x y ∧ holds i y (c.concept f)) := by
      intro x hx
      have h := hlbl x hx; rw [hsome] at h
      obtain ⟨y, hr, hf⟩ := h
      exact ⟨[y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun z hz => (List.mem_singleton.mp hz) ▸ ⟨hr, hf⟩⟩
    have hex := satStepExist_sound c i hm spec hs hadds hfwd hv hcnt
    cases hexEq : satStepExist c c.index paths (SatConfig.build c c.index) st adds forward v ρ f 1 with
    | mk st' af =>
      cases af with
      | mk adds' fwd' =>
        dsimp only; rw [hexEq] at hex; exact hex
  | min n ρ f =>
    dsimp only
    have hmin := concept_of_nodeAt_min c hnd
    have hcnt : ∀ x, nodePremise c i st.rep scopeOf v x →
        AtLeast n (fun y => holdsOriented i (c.role ρ) x y ∧ holds i y (c.concept f)) := by
      intro x hx; have h := hlbl x hx; rw [hmin] at h; exact h
    have hex := satStepExist_sound c i hm spec hs hadds hfwd hv hcnt
    cases hexEq : satStepExist c c.index paths (SatConfig.build c c.index) st adds forward v ρ f n with
    | mk st' af =>
      cases af with
      | mk adds' fwd' =>
        dsimp only; rw [hexEq] at hex; exact hex
  | max n r d =>
    cases n with
    | zero =>
      exact ⟨scopeOf, hs, GrowsState.refl st scopeOf, hadds, hfwd⟩
    | succ m =>
      cases m with
      | zero =>
        have hmax := concept_of_nodeAt_max c hnd
        have hs1 : StateSoundWith c i spec { st with functional := st.functional.modify v (·.push (r, d)) } scopeOf := { hs with
          functionalSize := by simp [hs.functionalSize]
          functionalSound := by
            intro u hu rd hrd x hx
            rcases (mem_getD_modify_push st.functional v u (r, d) rd).mp hrd with h0 | ⟨rfl, rfl, _⟩
            · exact hs.functionalSound u hu rd h0 x hx
            · have h := hlbl x hx; rw [hmax] at h; exact h
        }
        refine ⟨scopeOf, hs1, GrowsState.of_same rfl rfl, hadds, ?_⟩
        intro u hu
        rcases Std.HashSet.mem_insert.mp hu with heq | h0
        · rw [← beq_iff_eq.mp heq]; exact hv
        · exact hfwd u h0
      | succ _ =>
        exact ⟨scopeOf, hs, GrowsState.refl st scopeOf, hadds, hfwd⟩
  | all ρ' g =>
    dsimp only
    have hall := concept_of_nodeAt_all c hnd
    let st1 : State := { st with universals := st.universals.modify v (·.push (ρ', g)) }
    have hs1 : StateSoundWith c i spec st1 scopeOf := { hs with
      universalsSize := by simp [st1, hs.universalsSize]
      universalsSound := by
        intro u hu rg hrg x hx y hxy
        dsimp only [st1] at hrg
        rcases (mem_getD_modify_push st.universals v u (ρ', g) rg).mp hrg with h0 | ⟨rfl, rfl, _⟩
        · exact hs.universalsSound u hu rg h0 x hx y hxy
        · have h := hlbl x hx; rw [hall] at h; exact h y hxy
    }
    have hrsub : ∀ a b, (SatConfig.build c c.index).roleSub.sub c.index a b = true →
        b ∈ (c.index.superRoles.getD a #[]).toList := fun _ _ h => roleSubTable_sub_sound c.index h
    have haddsLoop : ∀ (adds0 : WorkQueue) (fwd0 : Std.HashSet Nat),
        AddsSound c i st1 scopeOf adds0 → (∀ u ∈ fwd0, u < st1.rep.size) →
        let res := (do
          let __s ← forIn (st.inn.getD v #[]) adds0 fun x __s =>
            if ((SatConfig.build c c.index).roleSub.sub c.index (c.index.inverse.getD x.fst x.fst) ρ' &&
                !(st.labels.getD x.snd ∅).contains g) = true then
              pure (ForInStep.yield (__s.push x.snd g))
            else pure (ForInStep.yield __s)
          pure { st := st1, adds := __s, forward := fwd0 } : Id StepAcc).run
        ∃ scopeOf', StateSoundWith c i spec res.st scopeOf' ∧
          GrowsState st res.st scopeOf scopeOf' ∧
          AddsSound c i res.st scopeOf' res.adds ∧
          (∀ u ∈ res.forward, u < res.st.rep.size) := by
      intro adds0 fwd0 hadds0 hfwd0
      let Q (res : StepAcc) : Prop :=
        ∃ scopeOf', StateSoundWith c i spec res.st scopeOf' ∧
          GrowsState st res.st scopeOf scopeOf' ∧
          AddsSound c i res.st scopeOf' res.adds ∧
          (∀ u ∈ res.forward, u < res.st.rep.size)
      refine id_bind_inv (AddsSound c i st1 scopeOf) Q ?_ ?_
      · apply forIn_array_inv (P := AddsSound c i st1 scopeOf) hadds0
        intro ρu hρu acc hacc
        by_cases hsub : ((SatConfig.build c c.index).roleSub.sub c.index (c.index.inverse.getD ρu.1 ρu.1) ρ' &&
            !(st.labels.getD ρu.2 {}).contains g) = true
        · simp only [hsub, ↓reduceIte, Id.run_pure]
          have hsub' : ρ' ∈ (c.index.superRoles.getD (c.index.inverse.getD ρu.1 ρu.1) #[]).toList :=
            hrsub _ _ (Bool.and_eq_true_iff.mp hsub).1
          obtain ⟨hult, hinn⟩ := hs.innSound v hv ρu hρu
          exact workQueue_push_sound
            (P := fun u k => u < st1.rep.size ∧ ∀ x, nodePremise c i st1.rep scopeOf u x → holds i x (c.concept k))
            hacc.1 hacc.2
            ⟨hult, fun x hx => by
              obtain ⟨y, hxy, hvy⟩ := hinn x hx
              have hyAll := hlbl y hvy; rw [hall] at hyAll
              have hρlt : ρu.1 < c.table.roles.size := by
                apply Classical.byContradiction; intro hnot
                have hge : c.table.roles.size ≤ ρu.1 := Nat.le_of_not_lt hnot
                have hisz : c.index.inverse.size = c.table.roles.size := by simp [CoreTBox.index]
                have hinv : c.index.inverse.getD ρu.1 ρu.1 = ρu.1 := by
                  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hisz ▸ hge)]
                rw [hinv] at hsub'
                have hssz : c.index.superRoles.size = c.table.roles.size := by simp [CoreTBox.index]
                have hem : c.index.superRoles.getD ρu.1 #[] = #[] := by
                  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hssz ▸ hge)]
                rw [hem] at hsub'; simp at hsub'
              have hinvR := (holdsOriented_index_inverse c i hρlt y x).mpr hxy
              exact hyAll x (c.index_superRoles_sound i hm hsub' y x hinvR)⟩
        · have hsubf : ((SatConfig.build c c.index).roleSub.sub c.index (c.index.inverse.getD ρu.1 ρu.1) ρ' &&
              !(st.labels.getD ρu.2 {}).contains g) = false :=
            Bool.eq_false_iff.mpr hsub
          simp only [hsubf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc
      · intro addsF haddsF
        simp only [Id.run_pure]
        exact ⟨scopeOf, hs1, GrowsState.of_same rfl rfl, haddsF, hfwd0⟩
    have haddsPush : ((st.loops.getD v {}).contains ρ' && !(st.labels.getD v {}).contains g) = true →
        AddsSound c i st1 scopeOf (adds.push v g) := by
      intro hlc
      have hlc' : (st.loops.getD v {}).contains ρ' = true := (Bool.and_eq_true_iff.mp hlc).1
      exact workQueue_push_sound
        (P := fun u k => u < st1.rep.size ∧ ∀ x, nodePremise c i st1.rep scopeOf u x → holds i x (c.concept k))
        hadds.1 hadds.2
        ⟨hv, fun x hx => by
          have h := hlbl x hx; rw [hall] at h
          exact h x (hs.loopsSound v hv ρ' (Std.HashSet.contains_iff_mem.mp hlc') x hx)⟩
    have hfwdIns : ∀ u ∈ forward.insert v, u < st1.rep.size := by
      intro u hu
      rcases Std.HashSet.mem_insert.mp hu with heq | h0
      · rw [← beq_iff_eq.mp heq]; exact hv
      · exact hfwd u h0
    have hnomOut : ∀ (adds0 : WorkQueue), AddsSound c i st1 scopeOf adds0 →
        let adds1 := (if isBareNominal c.table st1 v = true then
          forIn (st1.out.getD v #[]) adds0 fun edge r =>
            if ((SatConfig.build c c.index).roleSub.sub c.index edge.role ρ' && isBareNominal c.table st1 edge.target) = true then
              if !(st1.labels.getD edge.target {}).contains g = true then pure (.yield (r.push edge.target g))
              else pure (.yield r)
            else pure (.yield r)
          else pure adds0 : Id WorkQueue).run
        AddsSound c i st1 scopeOf adds1 := by
      intro adds0 hadds0
      cases hvb : isBareNominal c.table st1 v with
      | false => simpa [Bool.false_eq_true] using hadds0
      | true =>
        simp only [↓reduceIte]
        obtain ⟨_, a, haIff⟩ := isBareNominal_exists c i hs1 hvb
        apply forIn_array_inv (P := AddsSound c i st1 scopeOf) hadds0
        intro edge hedge acc hacc
        by_cases hcond : ((SatConfig.build c c.index).roleSub.sub c.index edge.role ρ' &&
            isBareNominal c.table st1 edge.target) = true
        · simp only [hcond, ↓reduceIte]
          obtain ⟨hsubE, htb⟩ := Bool.and_eq_true_iff.mp hcond
          obtain ⟨htlt, b, hbIff⟩ := isBareNominal_exists c i hs1 htb
          split
          · simp only [Id.run_pure]
            refine workQueue_push_sound
              (P := fun u k => u < st1.rep.size ∧ ∀ x, nodePremise c i st1.rep scopeOf u x → holds i x (c.concept k))
              hacc.1 hacc.2 ⟨htlt, fun y hy => ?_⟩
            have hyB : y = i.individuals b := (hbIff y).mp hy
            have hva : nodePremise c i st1.rep scopeOf v (i.individuals a) := (haIff _).mpr rfl
            obtain ⟨y', hy'⟩ := hs1.outGroupSound v hv edge.group ⟨edge, hedge, rfl⟩ _ hva
            obtain ⟨hrel, _, hnp⟩ := hy' edge hedge rfl
            have hy'B : y' = i.individuals b := (hbIff y').mp hnp
            have hrelAB : holdsOriented i (c.role edge.role) (i.individuals a) y := hyB ▸ hy'B ▸ hrel
            have hsubR := c.index_superRoles_sound i hm (hrsub _ _ hsubE) _ _ hrelAB
            have haAll := hlbl (i.individuals a) hva; rw [hall] at haAll
            exact haAll y hsubR
          · simp only [Id.run_pure]; exact hacc
        · have hcondf : ((SatConfig.build c c.index).roleSub.sub c.index edge.role ρ' &&
              isBareNominal c.table st1 edge.target) = false := Bool.eq_false_iff.mpr hcond
          simp only [hcondf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc
    have hrunAfterNom : ∀ (adds0 : WorkQueue), AddsSound c i st1 scopeOf adds0 →
        let Q (res : StepAcc) : Prop :=
          ∃ scopeOf', StateSoundWith c i spec res.st scopeOf' ∧
            GrowsState st res.st scopeOf scopeOf' ∧
            AddsSound c i res.st scopeOf' res.adds ∧
            (∀ u ∈ res.forward, u < res.st.rep.size)
        Q (Id.run do
          let mut adds := adds0
          if isBareNominal c.table st1 v then
            for edge in st1.out.getD v #[] do
              if (SatConfig.build c c.index).roleSub.sub c.index edge.role ρ' && isBareNominal c.table st1 edge.target then
                if !(st1.labels.getD edge.target {}).contains g then
                  adds := adds.push edge.target g
          let mut fwd := forward
          if (st1.out.getD v #[]).any (fun edge => (SatConfig.build c c.index).roleSub.sub c.index edge.role ρ') then
            fwd := fwd.insert v
          for (ρ, u) in st1.inn.getD v #[] do
            if (SatConfig.build c c.index).roleSub.sub c.index (c.index.inverse.getD ρ ρ) ρ' && !(st1.labels.getD u {}).contains g then
              adds := adds.push u g
          return { st := st1, adds, forward := fwd }) := by
      intro adds0 hadds0
      have h1 := hnomOut adds0 hadds0
      let Q (res : StepAcc) : Prop :=
        ∃ scopeOf', StateSoundWith c i spec res.st scopeOf' ∧
          GrowsState st res.st scopeOf scopeOf' ∧
          AddsSound c i res.st scopeOf' res.adds ∧
          (∀ u ∈ res.forward, u < res.st.rep.size)
      cases hvb : isBareNominal c.table st1 v with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hany : (st1.out.getD v #[]).any (fun edge => (SatConfig.build c c.index).roleSub.sub c.index edge.role ρ') = true
        · simp only [hany, ↓reduceIte]; exact haddsLoop _ _ hadds0 hfwdIns
        · have hanyf : (st1.out.getD v #[]).any (fun edge => (SatConfig.build c c.index).roleSub.sub c.index edge.role ρ') = false :=
            Bool.eq_false_iff.mpr hany
          simp only [hanyf, Bool.false_eq_true, ↓reduceIte]; exact haddsLoop _ _ hadds0 hfwd
      | true =>
        simp only [hvb, ↓reduceIte] at h1
        simp only [↓reduceIte]
        refine id_bind_inv (AddsSound c i st1 scopeOf) Q h1 ?_
        intro adds1 hadds1
        by_cases hany : (st1.out.getD v #[]).any (fun edge => (SatConfig.build c c.index).roleSub.sub c.index edge.role ρ') = true
        · simp only [hany, ↓reduceIte]; exact haddsLoop _ _ hadds1 hfwdIns
        · have hanyf : (st1.out.getD v #[]).any (fun edge => (SatConfig.build c c.index).roleSub.sub c.index edge.role ρ') = false :=
            Bool.eq_false_iff.mpr hany
          simp only [hanyf, Bool.false_eq_true, ↓reduceIte]; exact haddsLoop _ _ hadds1 hfwd
    by_cases hlc : ((st.loops.getD v {}).contains ρ' && !(st.labels.getD v {}).contains g) = true
    · simp only [hlc, ↓reduceIte]
      exact hrunAfterNom (adds.push v g) (haddsPush hlc)
    · have hlcf : ((st.loops.getD v {}).contains ρ' && !(st.labels.getD v {}).contains g) = false :=
        Bool.eq_false_iff.mpr hlc
      simp only [hlcf, Bool.false_eq_true, ↓reduceIte]
      exact hrunAfterNom adds hadds
  | atom cpt =>
    cases cpt with
    | nom a pos =>
      cases pos with
      | false => dsimp only; exact ⟨scopeOf, hs, GrowsState.refl st scopeOf, hadds, hfwd⟩
      | true =>
        dsimp only
        have hewS := ensureWitness_sound c i spec hs lbl #[] (SatConfig.build c c.index).initial
          (fun tp htp => satConfig_initial_sound c i hm htp)
        cases hew : st.ensureWitness lbl #[] (SatConfig.build c c.index).initial with
        | mk nominal next =>
          dsimp only
          rw [hew] at hewS
          obtain ⟨sc1, hs1, hext1, hnomLt, hnomRep, hnomSc⟩ := hewS
          have hv1 : v < next.rep.size := Nat.lt_of_lt_of_le hv hext1.sizeLe
          have hnomScNil : sc1 nominal = [] := by simpa using hnomSc
          have htoNom : ∀ x, nodePremise c i next.rep sc1 v x → nodePremise c i next.rep sc1 nominal x := by
            intro x hx
            have h := hlbl x ((hext1.nodePremise_iff hv x).mp hx)
            exact ⟨by simpa [hnomRep] using h, by simp [hnomScNil]⟩
          by_cases hne : (v != nominal) = true
          · simp only [hne, ↓reduceIte]
            let st2 : State := { next with
              nominalWatch := next.nominalWatch.modify nominal (·.push v) }
            have hs2 : StateSoundWith c i spec st2 sc1 := { hs1 with
              nominalWatchSound := by
                intro w u hu
                dsimp only [st2] at hu
                rcases (mem_getD_modify_push next.nominalWatch nominal w v u).mp hu with h0 | ⟨rfl, rfl, _⟩
                · exact hs1.nominalWatchSound w u h0
                · exact ⟨hnomLt, hv1, htoNom⟩
            }
            have hg2 : GrowsState st st2 scopeOf sc1 :=
              (GrowsState.of_extends hext1).trans (GrowsState.of_same rfl rfl)
            have hadds2 : AddsSound c i st2 sc1 adds := addsSound_of_grows hg2 hadds
            let Q (res : StepAcc) : Prop :=
              ∃ scopeOf', StateSoundWith c i spec res.st scopeOf' ∧
                GrowsState st res.st scopeOf scopeOf' ∧
                AddsSound c i res.st scopeOf' res.adds ∧
                (∀ u ∈ res.forward, u < res.st.rep.size)
            refine id_bind_inv (AddsSound c i st2 sc1) Q ?_ ?_
            · apply forIn_array_inv (P := AddsSound c i st2 sc1) hadds2
              intro j hj acc hacc
              split
              · simp only [Id.run_pure]
                exact workQueue_push_sound
                  (P := fun u k => u < st2.rep.size ∧ ∀ x, nodePremise c i st2.rep sc1 u x → holds i x (c.concept k))
                  hacc.1 hacc.2 ⟨hv1, fun x hx => hs2.labelListSound hnomLt hj x (htoNom x hx)⟩
              · simp only [Id.run_pure]; exact hacc
            · intro addsF haddsF
              cases hvb : isBareNominal c.table st2 v with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Id.run_pure]
                exact ⟨sc1, hs2, hg2, haddsF, fun u hu => Nat.lt_of_lt_of_le (hfwd u hu) hg2.sizeLe⟩
              | true =>
                simp only [↓reduceIte]
                obtain ⟨_, a', ha'Iff⟩ := isBareNominal_exists c i hs2 hvb
                have hlblLt : lbl < c.table.nodes.size := by
                  apply Classical.byContradiction; intro hge
                  have hge' : c.table.nodes.size ≤ lbl := Nat.le_of_not_lt hge
                  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge'] at hnd
                  cases hnd
                have hcon : c.concept lbl = .nom a true := concept_eq_nom_of_node c hlblLt hnd
                have hfromNom : ∀ x, nodePremise c i st2.rep sc1 nominal x → nodePremise c i st2.rep sc1 v x := by
                  intro x hx
                  have hnomA : nodePremise c i st2.rep sc1 nominal (i.individuals a') :=
                    htoNom _ ((ha'Iff _).mpr rfl)
                  have hxEq : x = i.individuals a := by
                    have h1 := hx.1; rw [hnomRep, hcon] at h1; exact h1
                  have ha'Eq : i.individuals a' = i.individuals a := by
                    have h1 := hnomA.1; rw [hnomRep, hcon] at h1; exact h1
                  exact (ha'Iff x).mpr (hxEq.trans ha'Eq.symm)
                let st3 : State := { st2 with
                  nominalWatch := st2.nominalWatch.modify v (·.push nominal) }
                have hs3 : StateSoundWith c i spec st3 sc1 := { hs2 with
                  nominalWatchSound := by
                    intro w u hu
                    dsimp only [st3] at hu
                    rcases (mem_getD_modify_push st2.nominalWatch v w nominal u).mp hu with h0 | ⟨rfl, rfl, _⟩
                    · exact hs2.nominalWatchSound w u h0
                    · exact ⟨hv1, hnomLt, hfromNom⟩
                }
                have hg3 : GrowsState st st3 scopeOf sc1 :=
                  hg2.trans (GrowsState.of_same rfl rfl)
                have hadds3 : AddsSound c i st3 sc1 addsF := haddsF
                refine id_bind_inv (AddsSound c i st3 sc1) Q ?_ ?_
                · apply forIn_array_inv (P := AddsSound c i st3 sc1) hadds3
                  intro j hj acc hacc
                  split
                  · simp only [Id.run_pure]
                    exact workQueue_push_sound
                      (P := fun u k => u < st3.rep.size ∧ ∀ x, nodePremise c i st3.rep sc1 u x → holds i x (c.concept k))
                      hacc.1 hacc.2 ⟨hnomLt, fun x hx => hs3.labelListSound hv1 hj x (hfromNom x hx)⟩
                  · simp only [Id.run_pure]; exact hacc
                · intro addsF2 haddsF2
                  simp only [Id.run_pure]
                  exact ⟨sc1, hs3, hg3, haddsF2, fun u hu => Nat.lt_of_lt_of_le (hfwd u hu) hg3.sizeLe⟩
          · have hnef : (v != nominal) = false := Bool.eq_false_iff.mpr hne
            simp only [hnef, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
            have hg1 : GrowsState st next scopeOf sc1 := GrowsState.of_extends hext1
            exact ⟨sc1, hs1, hg1, addsSound_of_grows hg1 hadds,
              fun u hu => Nat.lt_of_lt_of_le (hfwd u hu) hg1.sizeLe⟩
    | self r pos =>
      cases pos with
      | true =>
        dsimp only
        have hselfC := concept_of_nodeAt_atom c hnd
        have hself : ∀ x, nodePremise c i st.rep scopeOf v x → holdsOriented i r x x := by
          intro x hx; have h := hlbl x hx; rw [hselfC] at h; exact h
        have hss := satStepSelf_sound c i hm spec hs hadds hv hself
        cases hssEq : satStepSelf c c.index paths (SatConfig.build c c.index) st adds v r with
        | mk st' adds' =>
          dsimp only; rw [hssEq] at hss
          obtain ⟨hs', hrep', hno', hadds'⟩ := hss
          exact ⟨scopeOf, hs', GrowsState.of_same hrep' hno', hadds', fun u hu => hrep' ▸ hfwd u hu⟩
      | false =>
        dsimp only
        have hselfC := concept_of_nodeAt_atom c hnd
        by_cases hany : (c.table.lookupRole r).any (st.loops.getD v {}).contains = true
        · simp only [hany, ↓reduceIte, Id.run_pure]
          have hunsat : ∀ x, ¬ nodePremise c i st.rep scopeOf v x := by
            intro x hx
            cases hrl : c.table.lookupRole r with
            | none => simp [hrl] at hany
            | some ρ =>
              rw [hrl] at hany; simp only [Option.any_some] at hany
              have hnot := hlbl x hx; rw [hselfC] at hnot
              have hloop := hs.loopsSound v hv ρ (Std.HashSet.contains_iff_mem.mp hany) x hx
              rw [c.role_eq_of_getElem? (Table.lookupRole_spec hrl)] at hloop
              exact hnot hloop
          exact ⟨scopeOf, setClashed_sound c i spec hs hunsat, GrowsState.of_same rfl rfl, hadds, hfwd⟩
        · have hanyf : (c.table.lookupRole r).any (st.loops.getD v {}).contains = false :=
            Bool.eq_false_iff.mpr hany
          simp only [hanyf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
          exact ⟨scopeOf, hs, GrowsState.refl st scopeOf, hadds, hfwd⟩
    | _ => dsimp only; exact ⟨scopeOf, hs, GrowsState.refl st scopeOf, hadds, hfwd⟩
  | _ => dsimp only; exact ⟨scopeOf, hs, GrowsState.refl st scopeOf, hadds, hfwd⟩

theorem satStepPop_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {qi pi : Nat} {forward : Std.HashSet Nat} {clashDirty : Bool}
    (hw : WorkSound c i spec { st, qi, pi, forward, clashDirty })
    (hqi : qi < st.queue.size) :
    WorkSound c i spec
      (satStepPop c c.index paths (Relevance.build c c.index) (SatConfig.build c c.index)
        st qi pi forward clashDirty) := by
  obtain ⟨scopeOf, hs⟩ := hw.sound
  have hfwd := hw.forwardLt
  unfold satStepPop State.takeQueue State.putQueue
  dsimp only
  obtain ⟨hv, hlbl⟩ := hs.queueSound.2 qi hqi
  by_cases hc : (if h : st.queue.nodes[qi]! < st.labels.size then st.labels[st.queue.nodes[qi]!].contains st.queue.labels[qi]! else false) = true
  · simp only [hc, ↓reduceIte]
    exact ⟨⟨scopeOf, hs⟩, hfwd⟩
  · have hcf : (if h : st.queue.nodes[qi]! < st.labels.size then st.labels[st.queue.nodes[qi]!].contains st.queue.labels[qi]! else false) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    let st0 : State := { st with queue := {} }
    have hs0 : StateSoundWith c i spec st0 scopeOf :=
      { hs with queueSound := ⟨rfl, fun _ h => by cases h⟩ }
    have hq0 : AddsSound c i st0 scopeOf st.queue := hs.queueSound
    have htrig := satStepTriggers_sound c i hm spec hs0 hq0 hfwd hv hlbl
    cases htrEq : satStepTriggers c c.index paths (Relevance.build c c.index)
        (SatConfig.build c c.index) ⟨st0, st.queue, forward⟩ st.queue.nodes[qi]! st.queue.labels[qi]! with
    | mk st1 adds1 fwd1 =>
      rw [htrEq] at htrig
      obtain ⟨hs1, hrep1, _, hadds1, hfwd1⟩ := htrig
      have hnode := satStepNode_sound c i hm spec hs1 hadds1 hfwd1 (hrep1 ▸ hv)
        (fun x hx => hlbl x (hrep1 ▸ hx))
      cases hndEq : satStepNode c c.index paths (SatConfig.build c c.index)
          ⟨st1, adds1, fwd1⟩ st.queue.nodes[qi]! st.queue.labels[qi]! with
      | mk st2 adds2 fwd2 =>
        rw [hndEq] at hnode
        obtain ⟨sc2, hs2, _, hadds2, hfwd2⟩ := hnode
        exact ⟨⟨sc2, pushAdds_sound c i spec hs2 hadds2⟩, hfwd2⟩

theorem satStepIdle_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {qi pi : Nat} {forward : Std.HashSet Nat} {clashDirty : Bool}
    (hw : WorkSound c i spec { st, qi, pi, forward, clashDirty }) :
    WorkSound c i spec
      (satStepIdle c c.index paths (SatConfig.build c c.index) st qi pi forward clashDirty) := by
  obtain ⟨scopeOf, hs⟩ := hw.sound
  have hfwd := hw.forwardLt
  unfold satStepIdle
  dsimp only
  by_cases hpi : pi < st.pathQueue.size
  · simp only [hpi, ↓reduceIte, Id.run_pure]
    obtain ⟨hv, hfact⟩ := hs.pathQueueSound.2.2 pi hpi
    have hadv := advance_sound c i spec hs hv hfact
    exact ⟨⟨scopeOf, hadv.1⟩, fun u hu => by rw [hadv.2.1]; exact hfwd u hu⟩
  · simp only [hpi, ↓reduceIte]
    have hrsub : ∀ a b, (SatConfig.build c c.index).roleSub.sub c.index a b = true →
        b ∈ (c.index.superRoles.getD a #[]).toList := fun _ _ h => roleSubTable_sub_sound c.index h
    by_cases hemp : forward.isEmpty = true
    · simp only [hemp, ↓reduceIte, Id.run_pure]
      have hcl := closeClashes_sound c i hm spec hs hrsub
      exact ⟨⟨scopeOf, hcl.1⟩, fun u hu => by rw [hcl.2]; exact hfwd u hu⟩
    · have hempf : forward.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hempf, Bool.false_eq_true, ↓reduceIte]
      let P (acc : State × Std.HashMap Nat (Std.HashSet (Nat × Nat)) ×
          Std.HashMap Nat (Array (Nat × Nat))) : Prop :=
        ∃ sc, StateSoundWith c i spec acc.1 sc ∧
          InnAddSound c i acc.1.rep sc acc.2.2 ∧
          st.rep.size ≤ acc.1.rep.size
      refine id_bind_inv P (WorkSound c i spec) ?_ ?_
      · apply forIn_hashSet_inv (P := P) ⟨scopeOf, hs,
          fun _ _ _ h => by simp [Std.HashMap.getD_eq_getD_getElem?] at h, Nat.le_refl _⟩
        intro v hvFwd ⟨s, rem, addM⟩ ⟨sc, hsS, haddS, hszLe⟩
        have hv : v < s.rep.size := Nat.lt_of_lt_of_le (hfwd v hvFwd) hszLe
        have hrefS := refineEdges_sound c i hm spec hsS hrsub hv (SatConfig.build c c.index).initial
          (fun tp htp => satConfig_initial_sound c i hm htp)
        cases href : s.refineEdges c.index (SatConfig.build c c.index).roleSub v (SatConfig.build c c.index).initial with
        | mk next edges =>
          dsimp only
          rw [href] at hrefS
          obtain ⟨sc1, hs1, hext1, hszE, hedgesS⟩ := hrefS
          have hszLe1 : st.rep.size ≤ next.rep.size := Nat.le_trans hszLe hext1.sizeLe
          have hadd1 : InnAddSound c i next.rep sc1 addM := innAddSound_of_extends hext1 haddS
          by_cases hsame : (s.out.getD v #[] == edges) = true
          · simp only [hsame, ↓reduceIte, Id.run_pure]
            exact ⟨sc1, hs1, hadd1, hszLe1⟩
          · have hsamef : (s.out.getD v #[] == edges) = false := Bool.eq_false_iff.mpr hsame
            simp only [hsamef, Bool.false_eq_true, ↓reduceIte]
            have hv1 : v < next.rep.size := Nat.lt_of_lt_of_le hv hext1.sizeLe
            have hsetO := setOut_sound c i spec hs1 hv1 hedgesS
            let st1 : State := { next with out := next.out.set! v edges }
            let Pinner (accI : State × Std.HashMap Nat (Std.HashSet (Nat × Nat)) ×
                Std.HashMap Nat (Array (Nat × Nat))) : Prop :=
              StateSoundWith c i spec accI.1 sc1 ∧
              InnAddSound c i accI.1.rep sc1 accI.2.2 ∧
              accI.1.rep = next.rep ∧
              accI.1.out.getD v #[] = edges
            refine id_bind_inv Pinner (stepInv P) ?_ ?_
            · apply forIn_range_inv (P := Pinner) ⟨hsetO.1, hadd1, rfl, hsetO.2⟩
              intro idx _ hidx ⟨sI, remI, addI⟩ ⟨hsI, haddI, hrepI, houtI⟩
              by_cases hne : (edges[idx]!.target != (s.out.getD v #[])[idx]!.target) = true
              · simp only [hne, ↓reduceIte]
                have hedgeMem : edges[idx]! ∈ edges.toList := by
                  rw [getElem!_pos edges idx hidx]; exact Array.getElem_mem_toList hidx
                have hedgeOut : edges[idx]! ∈ (sI.out.getD v #[]).toList := houtI ▸ hedgeMem
                have htlt : edges[idx]!.target < sI.rep.size :=
                  (hsI.outCountSound v (hrepI ▸ hv1) edges[idx]! hedgeOut).1
                have hedgeWit : ∀ x, nodePremise c i sI.rep sc1 v x →
                    ∃ y, holdsOriented i (c.role edges[idx]!.role) x y ∧
                      nodePremise c i sI.rep sc1 edges[idx]!.target y := by
                  intro x hx
                  obtain ⟨y, hy⟩ := hsI.outGroupSound v (hrepI ▸ hv1) edges[idx]!.group
                    ⟨edges[idx]!, hedgeOut, rfl⟩ x hx
                  obtain ⟨hr, _, hnp⟩ := hy edges[idx]! hedgeOut rfl
                  exact ⟨y, hr, hnp⟩
                have haddI' : InnAddSound c i sI.rep sc1
                    (addI.alter edges[idx]!.target fun a => some ((a.getD #[]).push (edges[idx]!.role, v))) := by
                  intro w r u hmem
                  rcases (mem_alter_push addI edges[idx]!.target w (edges[idx]!.role, v) (r, u)).mp hmem with h0 | ⟨hwEq, hpEq⟩
                  · exact haddI w r u h0
                  · cases hwEq; cases hpEq
                    exact ⟨htlt, hrepI ▸ hv1, hedgeWit⟩
                have hplay := replay_sound c i spec hsI (u := v) (r := edges[idx]!.role)
                  (v := edges[idx]!.target) (hrepI ▸ hv1) hedgeWit
                let s1 := paths.replay sI v edges[idx]!.role edges[idx]!.target
                have hs1' : StateSoundWith c i spec s1 sc1 := hplay.1
                have hrep1' : s1.rep = sI.rep := hplay.2.1
                have hout1' : s1.out = sI.out := hplay.2.2.2.2.2.1
                let s2 : State := { s1 with queue := {} }
                have hs2' : StateSoundWith c i spec s2 sc1 :=
                  { hs1' with queueSound := ⟨rfl, fun _ h => by cases h⟩ }
                have haddsQ : AddsSound c i s2 sc1 s1.queue := hs1'.queueSound
                have haddsNew : AddsSound c i s2 sc1
                    (replayWitness c.index (SatConfig.build c c.index).roleSub
                      (SatConfig.build c c.index).witnessed (SatConfig.build c c.index).witnessedFillers s2 s1.queue
                      v edges[idx]!.role edges[idx]!.target) :=
                  replayWitness_sound c i hm spec hs2' hrsub (SatConfig.build c c.index).witnessedFillers
                    (hrep1' ▸ hrepI ▸ hv1) (hrep1' ▸ htlt)
                    haddsQ (fun x hx => by
                      obtain ⟨y, hr, hnp⟩ := hedgeWit x (hrep1' ▸ hx)
                      exact ⟨y, hr, hrep1' ▸ hnp⟩)
                let q3 := replayWitness c.index (SatConfig.build c c.index).roleSub
                  (SatConfig.build c c.index).witnessed (SatConfig.build c c.index).witnessedFillers s2 s1.queue
                  v edges[idx]!.role edges[idx]!.target
                let s3 : State := { s2 with queue := q3 }
                have hres : ∀ r', Pinner (s3, r',
                    addI.alter edges[idx]!.target fun a => some ((a.getD #[]).push (edges[idx]!.role, v))) := by
                  intro _
                  refine ⟨{ hs2' with queueSound := haddsNew }, ?_, hrep1'.trans hrepI, ?_⟩
                  · change InnAddSound c i s1.rep sc1 _
                    rw [hrep1']; exact haddI'
                  · change s1.out.getD v #[] = edges
                    rw [hout1']; exact houtI
                split
                · simp only [Id.run_pure]; exact hres _
                · simp only [Id.run_pure]; exact hres _
              · have hnef : (edges[idx]!.target != (s.out.getD v #[])[idx]!.target) = false :=
                  Bool.eq_false_iff.mpr hne
                simp only [hnef, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
                exact ⟨hsI, haddI, hrepI, houtI⟩
            · intro ⟨sF, remF, addF⟩ ⟨hsF, haddF, hrepF, _⟩
              simp only [Id.run_pure]
              exact ⟨sc1, hsF, haddF, hrepF ▸ hszLe1⟩
      · intro ⟨sFinal, remFinal, addFinal⟩ ⟨scF, hsF, haddF, _⟩
        simp only [Id.run_pure]
        exact ⟨⟨scF, applyInnBatch_sound c i spec hsF remFinal haddF⟩, fun _ hu => by simp at hu⟩

theorem satLoopGo_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    (fuel : Nat) (acc : StepAcc) (qi pi : Nat) (clashDirty : Bool)
    (hacc : ∃ scopeOf, StateSoundWith c i spec acc.st scopeOf ∧
      AddsSound c i acc.st scopeOf acc.adds ∧
      (∀ u ∈ acc.forward, u < acc.st.rep.size)) :
    ∃ scopeOf, StateSoundWith c i spec
      (satLoopGo c c.index paths (Relevance.build c c.index) (SatConfig.build c c.index)
        fuel acc qi pi clashDirty) scopeOf := by
  induction fuel generalizing acc qi pi clashDirty with
  | zero =>
    obtain ⟨sc, hs, hadds, _⟩ := hacc
    unfold satLoopGo State.putQueue
    exact ⟨sc, { pushAdds_sound c i spec hs hadds with }⟩
  | succ fuel ih =>
    unfold satLoopGo
    by_cases hq : qi < acc.adds.size
    · simp only [hq, ↓reduceIte]
      obtain ⟨sc, hs, hadds, hfwd⟩ := hacc
      obtain ⟨hv, hlbl⟩ := hadds.2 qi hq
      by_cases hc : (if h : acc.adds.nodes[qi]! < acc.st.labels.size then
          acc.st.labels[acc.adds.nodes[qi]!].contains acc.adds.labels[qi]! else false) = true
      · simp only [hc, ↓reduceIte]
        exact ih acc (qi + 1) pi clashDirty ⟨sc, hs, hadds, hfwd⟩
      · have hcf : (if h : acc.adds.nodes[qi]! < acc.st.labels.size then
            acc.st.labels[acc.adds.nodes[qi]!].contains acc.adds.labels[qi]! else false) = false :=
          Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        cases acc with
        | mk st0 adds0 fwd0 =>
          dsimp only at hs hadds hfwd hv hlbl ⊢
          have htrig := satStepTriggers_sound c i hm spec hs hadds hfwd hv hlbl
          cases htrEq : satStepTriggers c c.index paths (Relevance.build c c.index)
              (SatConfig.build c c.index) ⟨st0, adds0, fwd0⟩ adds0.nodes[qi]! adds0.labels[qi]! with
          | mk st1 adds1 fwd1 =>
            rw [htrEq] at htrig
            obtain ⟨hs1, hrep1, _, hadds1, hfwd1⟩ := htrig
            have hnode := satStepNode_sound c i hm spec hs1 hadds1 hfwd1 (hrep1 ▸ hv)
              (fun x hx => hlbl x (hrep1 ▸ hx))
            cases hndEq : satStepNode c c.index paths (SatConfig.build c c.index)
                ⟨st1, adds1, fwd1⟩ adds0.nodes[qi]! adds0.labels[qi]! with
            | mk st2 adds2 fwd2 =>
              rw [hndEq] at hnode
              obtain ⟨sc2, hs2, _, hadds2, hfwd2⟩ := hnode
              have hdrain : ∃ scopeOf, StateSoundWith c i spec (StepAcc.drainStateQueue ⟨st2, adds2, fwd2⟩).st scopeOf ∧
                  AddsSound c i (StepAcc.drainStateQueue ⟨st2, adds2, fwd2⟩).st scopeOf
                    (StepAcc.drainStateQueue ⟨st2, adds2, fwd2⟩).adds ∧
                  (∀ u ∈ (StepAcc.drainStateQueue ⟨st2, adds2, fwd2⟩).forward,
                    u < (StepAcc.drainStateQueue ⟨st2, adds2, fwd2⟩).st.rep.size) := by
                unfold StepAcc.drainStateQueue State.takeQueue
                split
                · exact ⟨sc2, hs2, hadds2, hfwd2⟩
                · exact ⟨sc2, { hs2 with queueSound := ⟨rfl, fun _ h => by cases h⟩ },
                    workQueue_append_sound
                      (P := fun u l => u < st2.rep.size ∧ ∀ x, nodePremise c i st2.rep sc2 u x → holds i x (c.concept l))
                      hadds2 hs2.queueSound,
                    hfwd2⟩
              exact ih _ (qi + 1) pi true hdrain
    · simp only [hq, ↓reduceIte]
      obtain ⟨sc, hs, hadds, hfwd⟩ := hacc
      by_cases hidle : (pi < acc.st.pathQueue.size || !acc.forward.isEmpty || clashDirty) = true
      · simp only [hidle, ↓reduceIte]
        have hw : WorkSound c i spec
            { st := acc.st.putQueue acc.adds, qi, pi, forward := acc.forward, clashDirty } := by
          unfold State.putQueue
          exact ⟨⟨sc, pushAdds_sound c i spec hs hadds⟩, hfwd⟩
        have hid := satStepIdle_sound c i hm spec hw
        cases hidEq : satStepIdle c c.index paths (SatConfig.build c c.index)
            (acc.st.putQueue acc.adds) qi pi acc.forward clashDirty with
        | mk st' qi' pi' fwd' cd' =>
          rw [hidEq] at hid
          obtain ⟨⟨sc', hs'⟩, hfwd'⟩ := hid
          dsimp only [State.takeQueue]
          exact ih ⟨{ st' with queue := {} }, st'.queue, fwd'⟩ qi' pi' cd'
            ⟨sc', { hs' with queueSound := ⟨rfl, fun _ h => by cases h⟩ }, hs'.queueSound, hfwd'⟩
      · have hidlef : (pi < acc.st.pathQueue.size || !acc.forward.isEmpty || clashDirty) = false :=
          Bool.eq_false_iff.mpr hidle
        simp only [hidlef, Bool.false_eq_true, ↓reduceIte]
        unfold State.putQueue
        exact ⟨sc, { pushAdds_sound c i spec hs hadds with }⟩

theorem satLoop_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    (fuel : Nat) (w : SatWork) (hw : WorkSound c i spec w) :
    ∃ scopeOf, StateSoundWith c i spec
      (satLoop c c.index paths (Relevance.build c c.index) (SatConfig.build c c.index) fuel w)
      scopeOf := by
  unfold satLoop State.takeQueue
  obtain ⟨sc, hs⟩ := hw.sound
  exact satLoopGo_sound c i hm spec fuel ⟨{ w.st with queue := {} }, w.st.queue, w.forward⟩ w.qi w.pi w.clashDirty
    ⟨sc, { hs with queueSound := ⟨rfl, fun _ h => by cases h⟩ }, hs.queueSound, hw.forwardLt⟩

theorem postClashPass_sound (c : CoreTBox p) (i : Interpretation Datatypes.datatypeMap)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) :
    StateSoundWith c i spec (postClashPass c c.index (SatConfig.build c c.index) st) scopeOf := by
  unfold postClashPass
  dsimp only
  let asymIds := p.chars.asymmetric.filterMap fun r => c.table.lookupRole (r, false)
  let P (sb : State × Bool) : Prop :=
    StateSoundWith c i spec sb.1 scopeOf ∧
    sb.1.rep = st.rep ∧ sb.1.out = st.out ∧ sb.1.labelList = st.labelList
  let Q (s : State) : Prop := StateSoundWith c i spec s scopeOf
  have hAfter1 : ∀ (sb1 : State × Bool), P sb1 →
      Q (do
        let mut st := sb1.1
        let mut dataClash := sb1.2
        if c.table.concepts.any isDataConcept then
          for v in [0:st.rep.size] do
            let ds := nodeData c.table st v
            if ds.isEmpty then continue
            let csp := SROIQD.Termination.mkSubjectsDataCSP p [(0, ds)] []
            if csp.isSROIQD && (SROIQD.Termination.solveDataCSP csp).isNone then
              st := { st with clashed := st.clashed.set! v true }
              dataClash := true
        if dataClash then st := st.closeClashes c.table c.index (SatConfig.build c c.index).roleSub
        return st : Id _).run := by
    intro ⟨s1, dc1⟩ hP1
    have hAfter2 : ∀ (sb2 : State × Bool), P sb2 →
        Q (if sb2.2 = true then pure (f := Id) (sb2.1.closeClashes c.table c.index (SatConfig.build c c.index).roleSub)
           else pure (f := Id) sb2.1).run := by
      intro ⟨s2, dc2⟩ ⟨hs2, _, _, _⟩
      cases dc2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Id.run_pure]
        exact hs2
      | true =>
        simp only [↓reduceIte, Id.run_pure]
        exact (closeClashes_sound c i hm spec hs2 (fun _ _ h => roleSubTable_sub_sound c.index h)).1
    split
    · refine id_bind_inv P Q ?_ hAfter2
      -- Loop 2: per-node DataCSP clashes
      apply forIn_range_inv (P := P) hP1
      intro v _ hv ⟨s, dc⟩ ⟨hsS, hrepS, houtS, hllS⟩
      by_cases hemp : (nodeData c.table s v).isEmpty = true
      · simp only [hemp, ↓reduceIte, Id.run_pure]
        exact ⟨hsS, hrepS, houtS, hllS⟩
      · have hempf : (nodeData c.table s v).isEmpty = false := Bool.eq_false_iff.mpr hemp
        simp only [hempf, Bool.false_eq_true, ↓reduceIte]
        let csp := SROIQD.Termination.mkSubjectsDataCSP p [(0, nodeData c.table s v)] []
        by_cases hbad : (csp.isSROIQD && (SROIQD.Termination.solveDataCSP csp).isNone) = true
        · simp only [csp] at hbad
          simp only [hbad, ↓reduceIte, Id.run_pure]
          obtain ⟨hcsp, hnoneB⟩ := Bool.and_eq_true_iff.mp hbad
          have hnone : SROIQD.Termination.solveDataCSP csp = none :=
            Option.isNone_iff_eq_none.mp hnoneB
          have hvS : v < s.rep.size := hrepS ▸ hP1.2.1 ▸ hv
          have hunsat : ∀ x, ¬ nodePremise c i s.rep scopeOf v x := by
            intro x hx
            have hreal : csp.Realizes i (fun _ => x) := by
              refine SROIQD.Termination.mkSubjectsDataCSP_realizes_of_models hm ?_
                (fun _ h => by simp at h)
              intro sl hsl cpt hcpt
              simp only [List.mem_singleton] at hsl
              subst hsl
              unfold nodeData at hcpt
              obtain ⟨j, hj, hfilt⟩ := List.mem_filterMap.mp hcpt
              cases hcj : c.table.concepts[j]? with
              | none => simp [hcj] at hfilt
              | some cj =>
                rw [hcj] at hfilt
                have heq : cj = cpt := by
                  simp only [Option.filter] at hfilt
                  split at hfilt <;> simp at hfilt
                  exact hfilt
                subst heq
                have hjHold := hsS.labelListSound hvS hj x hx
                rw [c.concept_eq_of_getElem? hcj] at hjHold
                exact hjHold
            exact SROIQD.Termination.solveDataCSP_none_unsat hcsp hnone hreal
          exact ⟨setClashed_sound c i spec hsS hunsat, hrepS, houtS, hllS⟩
        · have hbadf : (csp.isSROIQD && (SROIQD.Termination.solveDataCSP csp).isNone) = false :=
            Bool.eq_false_iff.mpr hbad
          simp only [csp] at hbadf
          simp only [hbadf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
          exact ⟨hsS, hrepS, houtS, hllS⟩
    · exact hAfter2 (s1, dc1) hP1
  split
  · refine id_bind_inv P Q ?_ hAfter1
    -- Loop 1: role-characteristic edge clashes
    apply forIn_range_inv (P := P) ⟨hs, rfl, rfl, rfl⟩
    intro v _ hv ⟨s, dc⟩ hP
    apply forIn_array_inv (P := P) hP
    intro edge hedge ⟨s1, dc1⟩ ⟨hs1, hrep1, hout1, hll1⟩
    let sup := c.index.superRoles.getD edge.role #[]
    let cond := asymIds.any (fun r => sup.contains r && sup.contains (c.index.inverse.getD r r)) ||
      (SatConfig.build c c.index).disjointLoops.any (fun (a, b) =>
        (sup.contains a && sup.contains b) ||
        (sup.contains (c.index.inverse.getD a a) && sup.contains (c.index.inverse.getD b b)))
    by_cases hcond : cond = true
    · simp only [cond, asymIds, sup] at hcond
      simp only [hcond, ↓reduceIte, Id.run_pure]
      have hv1 : v < s1.rep.size := hrep1 ▸ hv
      have hedge1 : edge ∈ (s1.out.getD v #[]).toList := by
        rw [hout1, ← hP.2.2.1]; exact hedge
      have hunsat : ∀ x, ¬ nodePremise c i s1.rep scopeOf v x := by
        intro x hx
        obtain ⟨y, hy⟩ := hs1.outGroupSound v hv1 edge.group ⟨edge, hedge1, rfl⟩ x hx
        obtain ⟨hre, _, _⟩ := hy edge hedge1 rfl
        rcases Bool.or_eq_true_iff.mp hcond with hasym | hdisj
        · obtain ⟨r, hrMem, hrBoth⟩ := List.any_eq_true.mp hasym
          obtain ⟨hr1, hr2⟩ := Bool.and_eq_true_iff.mp hrBoth
          obtain ⟨rn, hrn, hlook⟩ := List.mem_filterMap.mp hrMem
          have hrSpec := Table.lookupRole_spec hlook
          have hrLt : r < c.table.roles.size := Table.lt_of_getElem? hrSpec
          have hxy : holdsOriented i (c.role r) x y :=
            c.index_superRoles_sound i hm (mem_of_contains_array hr1) x y hre
          have hinvxy : holdsOriented i (c.role (c.index.inverse.getD r r)) x y :=
            c.index_superRoles_sound i hm (mem_of_contains_array hr2) x y hre
          have hyx : holdsOriented i (c.role r) y x :=
            (holdsOriented_index_inverse c i hrLt x y).mp hinvxy
          rw [c.role_eq_of_getElem? hrSpec] at hxy hyx
          exact hm.asymmetric rn hrn x y hxy hyx
        · obtain ⟨⟨a, b⟩, habMem, habBoth⟩ := List.any_eq_true.mp hdisj
          rcases Bool.or_eq_true_iff.mp habBoth with hfwd | hrev
          · obtain ⟨ha1, hb1⟩ := Bool.and_eq_true_iff.mp hfwd
            exact satConfig_disjointLoops_sound c i hm habMem x y
              ⟨c.index_superRoles_sound i hm (mem_of_contains_array ha1) x y hre,
               c.index_superRoles_sound i hm (mem_of_contains_array hb1) x y hre⟩
          · obtain ⟨ha1, hb1⟩ := Bool.and_eq_true_iff.mp hrev
            obtain ⟨haLt, hbLt⟩ := satConfig_disjointLoops_lt c habMem
            have hayx : holdsOriented i (c.role a) y x :=
              (holdsOriented_index_inverse c i haLt x y).mp
                (c.index_superRoles_sound i hm (mem_of_contains_array ha1) x y hre)
            have hbyx : holdsOriented i (c.role b) y x :=
              (holdsOriented_index_inverse c i hbLt x y).mp
                (c.index_superRoles_sound i hm (mem_of_contains_array hb1) x y hre)
            exact satConfig_disjointLoops_sound c i hm habMem y x ⟨hayx, hbyx⟩
      exact ⟨setClashed_sound c i spec hs1 hunsat, hrep1, hout1, hll1⟩
    · have hcondf : cond = false := Bool.eq_false_iff.mpr hcond
      simp only [cond, asymIds, sup] at hcondf
      simp only [hcondf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      exact ⟨hs1, hrep1, hout1, hll1⟩
  · exact hAfter1 (st, false) ⟨hs, rfl, rfl, rfl⟩

/-! ### 6b. `∀`-weakening -/

theorem allWeakenOk_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} {spec : PathSpec paths c i}
    {st : State} {sc : Nat → List Nat} (hs : StateSoundWith c i spec st sc) {v k : Nat}
    (h : allWeakenOk c c.index st v k = true) :
    v < st.rep.size ∧ ∀ x, nodePremise c i st.rep sc v x → holds i x (c.concept k) := by
  unfold allWeakenOk at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, h⟩ := h
  refine ⟨hv, fun x hx => ?_⟩
  split at h
  · rename_i ρ g hk
    rw [c.concept_of_node_all hk]
    obtain ⟨rz, hrzMem, hrz⟩ := Array.any_eq_true'.mp h
    rw [Bool.and_eq_true] at hrz
    obtain ⟨hsup, hz⟩ := hrz
    have hU := hs.universalsSound v hv rz (Array.mem_toList_iff.mpr hrzMem) x hx
    intro y hxy
    have hzy := hU y (c.index_superRoles_sound i hm (mem_of_contains_array hsup) x y hxy)
    rcases Bool.or_eq_true_iff.mp hz with hzg | hnode
    · rw [beq_iff_eq.mp hzg] at hzy; exact hzy
    · split at hnode
      · rename_i w hw
        obtain ⟨hwlt, hwrep, hwsc⟩ := hs.nodeOfSound _ w hw
        exact hs.labelsSound w hwlt g (Std.HashSet.contains_iff_mem.mp hnode) y
          ⟨by rw [hwrep]; exact hzy, by rw [hwsc]; simp⟩
      · cases hnode
  · cases h

/-- Pushing checked `∀`-weakening consequences keeps the state sound. -/
theorem allWeakenPush_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} {spec : PathSpec paths c i}
    (cands : Std.HashMap Nat (Array (Nat × Nat)))
    {st : State} {sc : Nat → List Nat} (hs : StateSoundWith c i spec st sc) :
    StateSoundWith c i spec (allWeakenPush c c.index cands st) sc := by
  unfold allWeakenPush
  dsimp only
  let P := fun (q : WorkQueue) => q.nodes.size = q.labels.size ∧ ∀ k, k < q.nodes.size →
    q.nodes[k]! < st.rep.size ∧
    (∀ x, nodePremise c i st.rep sc q.nodes[k]! x → holds i x (c.concept q.labels[k]!))
  refine id_bind_inv P (fun s => StateSoundWith c i spec s sc) ?_ ?_
  · apply forIn_array_inv (P := P) hs.queueSound
    intro vk _ q hq
    split
    · rename_i hok
      obtain ⟨hv, hhold⟩ := allWeakenOk_sound c i hm hs hok
      exact workQueue_push_sound (P := fun u k => u < st.rep.size ∧
        ∀ x, nodePremise c i st.rep sc u x → holds i x (c.concept k)) hq.1 hq.2 ⟨hv, hhold⟩
    · exact hq
  · intro q hq
    exact { hs with queueSound := hq }

theorem allWeakenRounds_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    (cands : Std.HashMap Nat (Array (Nat × Nat))) (budget : Nat) :
    ∀ (n : Nat) (st : State), (∃ sc, StateSoundWith c i spec st sc) →
      ∃ sc, StateSoundWith c i spec
        (allWeakenRounds c c.index paths (Relevance.build c c.index) (SatConfig.build c c.index)
          cands budget n st) sc
  | 0, st, h => by unfold allWeakenRounds; exact h
  | n + 1, st, ⟨sc, hs⟩ => by
    unfold allWeakenRounds
    dsimp only
    split
    · exact ⟨sc, hs⟩
    · let w : SatWork := ⟨allWeakenPush c c.index cands st, st.queue.nodes.size,
        (allWeakenPush c c.index cands st).pathQueue.size, {}, true⟩
      have hw : WorkSound c i spec w := ⟨⟨sc, allWeakenPush_sound c i hm cands hs⟩, fun _ h => by simp [w] at h⟩
      exact allWeakenRounds_sound c i hm spec cands budget n _ (satLoop_sound c i hm spec budget _ hw)

/-! ### 7. Headline soundness theorems -/

theorem saturateWithPaths_sound (c : CoreTBox p) (i : Interpretation Datatypes.datatypeMap)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    (seeds : Array Nat) (extra : Array (Nat × Nat) := #[])
    (hextra : ∀ sl ∈ extra.toList, ∀ x, holds i x (c.concept sl.1) → holds i x (c.concept sl.2)) :
    ∃ scopeOf, StateSoundWith c i spec
      (saturateWithPaths c c.index paths (Relevance.build c c.index) seeds extra) scopeOf := by
  unfold saturateWithPaths
  dsimp only
  let Pst (s : State) : Prop := ∃ sc, StateSoundWith c i spec s sc
  refine id_bind_inv Pst Pst ?_ ?_
  · apply forIn_array_inv (P := Pst) ⟨fun _ => [], stateSoundWith_empty c i spec⟩
    intro seed _ s ⟨sc, hsS⟩
    simp only [Id.run_pure]
    obtain ⟨sc', hs', _, _, _, _⟩ :=
      ensureWitness_sound c i spec hsS seed #[] (SatConfig.build c c.index).initial
        (fun tp htp => satConfig_initial_sound c i hm htp)
    exact ⟨sc', hs'⟩
  · intro st0 ⟨sc0, hs0⟩
    refine id_bind_inv (fun s => StateSoundWith c i spec s sc0) Pst ?_ ?_
    · apply forIn_array_inv (P := fun s => StateSoundWith c i spec s sc0) hs0
      intro sl hsl s hsS
      cases hns : s.nodeOf[sl.1]? with
      | none => simp only [Id.run_pure]; exact hsS
      | some v =>
        simp only [Id.run_pure]
        obtain ⟨hvlt, hvrep, hvsc⟩ := hsS.nodeOfSound sl.1 v hns
        exact { hsS with queueSound := (workQueue_push_sound
            (P := fun u k => u < s.rep.size ∧ ∀ x, nodePremise c i s.rep sc0 u x → holds i x (c.concept k))
            hsS.queueSound.1 hsS.queueSound.2
            ⟨hvlt, fun x hx => hextra sl hsl x (by simpa [nodePremise, hvrep] using hx.1)⟩) }
    · intro st1 hs1
      simp only [Id.run_pure]
      have hw : WorkSound c i spec { st := st1, qi := 0, pi := 0, forward := {}, clashDirty := true } :=
        ⟨⟨sc0, hs1⟩, fun _ h => by simp at h⟩
      obtain ⟨scLoop, hsLoop⟩ := allWeakenRounds_sound c i hm spec (allWeakenCands c)
        (max 20_000_000 (c.table.concepts.size * c.table.concepts.size * 16)) 8 _
        (satLoop_sound c i hm spec
          (max 20_000_000 (c.table.concepts.size * c.table.concepts.size * 16)) _ hw)
      have hsPost := postClashPass_sound c i hm spec hsLoop
      exact ⟨scLoop, { hsPost with
        disjWatchSound := fun _ _ _ h => by simp at h
        queueSound := ⟨rfl, fun _ h => by cases h⟩
        pathFactsSound := fun _ _ h => by simp at h
        pathQueueSound := ⟨rfl, rfl, fun _ h => by cases h⟩
      }⟩

theorem saturate_labels_sound (c : CoreTBox p) (i : Interpretation Datatypes.datatypeMap)
    (hm : p.Models i) (seeds : Array Nat) {a v b : Nat}
    (hnode : (saturate c c.index seeds).nodeOf[a]? = some v)
    (hmem : b ∈ (saturate c c.index seeds).labels.getD v {}) :
    ∀ x, holds i x (c.concept a) → holds i x (c.concept b) := by
  intro x hx
  obtain ⟨spec⟩ := pathConsequences_sound c i hm
  obtain ⟨sc, hs⟩ := saturateWithPaths_sound c i hm spec seeds #[] (fun _ h => by simp at h)
  unfold saturate at hnode hmem
  obtain ⟨hvlt, hvrep, hvsc⟩ := hs.nodeOfSound a v hnode
  exact hs.labelsSound v hvlt b hmem x ⟨by simpa [hvrep] using hx, by simp [hvsc]⟩

theorem saturate_clashed_unsat (c : CoreTBox p) (i : Interpretation Datatypes.datatypeMap)
    (hm : p.Models i) (seeds : Array Nat) {a v : Nat}
    (hnode : (saturate c c.index seeds).nodeOf[a]? = some v)
    (hcl : (saturate c c.index seeds).clashed.getD v false = true) :
    ∀ x, ¬ holds i x (c.concept a) := by
  intro x hx
  obtain ⟨spec⟩ := pathConsequences_sound c i hm
  obtain ⟨sc, hs⟩ := saturateWithPaths_sound c i hm spec seeds #[] (fun _ h => by simp at h)
  unfold saturate at hnode hcl
  obtain ⟨hvlt, hvrep, hvsc⟩ := hs.nodeOfSound a v hnode
  exact hs.clashedSound v hvlt hcl x ⟨by simpa [hvrep] using hx, by simp [hvsc]⟩

private theorem id_bind_const {α β : Type} {m : Id α} {f : α → Id β} {P : β → Prop}
    (hf : ∀ a, P (f a).run) : P (m >>= f).run := by
  rw [Id.run_bind]; exact hf m.run

private theorem statusWithPaths_state (c : CoreTBox p) (ix : CoreTBox.Index)
    (paths : PathConsequences) (st : State) :
    (statusWithPaths c ix paths st).state = st := by
  unfold statusWithPaths
  dsimp only
  let P (r : Result) : Prop := r.state = st
  change P _
  refine id_bind_const (P := P) (fun _ => id_bind_const (P := P) (fun _ =>
    id_bind_const (P := P) (fun _ => id_bind_const (P := P) (fun _ => rfl))))

theorem run_subsumers_sound (c : CoreTBox p) (i : Interpretation Datatypes.datatypeMap)
    (hm : p.Models i) (classes : List IRI) (signature : Std.HashSet IRI)
    {a b : IRI} {idx : Nat}
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hsub : b ∈ (subsumers c (run c classes).2 signature idx).toList) :
    ∀ x, i.classes a x → i.classes b x := by
  intro x hx
  unfold run at hsub
  dsimp only at hsub
  unfold subsumers at hsub
  rw [statusWithPaths_state] at hsub
  obtain ⟨spec⟩ := pathConsequences_sound c i hm
  have hsat := saturateWithPaths_sound c i hm spec
    ((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2)) #[]
    (fun _ h => by simp at h)
  generalize hstEq : saturateWithPaths c c.index (PathConsequences.build c c.index)
      (Relevance.build c c.index)
      ((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2)) = st at hsub hsat
  cases hno : st.nodeOf[idx]? with
  | none =>
    rw [hno] at hsub
    dsimp only at hsub
    simp [Id.run_pure] at hsub
  | some v =>
    rw [hno] at hsub
    dsimp only at hsub
    obtain ⟨sc, hs⟩ := hsat
    obtain ⟨hvlt, hvrep, hvsc⟩ := hs.nodeOfSound idx v hno
    have hprem : nodePremise c i st.rep sc v x := by
      refine ⟨?_, by simp [hvsc]⟩
      rw [hvrep, c.concept_eq_of_getElem? (Table.lookup_spec hlook)]
      exact hx
    let P (out : Array IRI) : Prop := ∀ cls ∈ out.toList, i.classes cls x
    have hall : P (do
        let __s ← forIn (st.labelList.getD v #[]) #[] fun j __s =>
          match c.table.nodes.getD j .top with
          | .lit a_1 true =>
            if signature.contains a_1 = true then pure (ForInStep.yield (__s.push a_1))
            else pure (ForInStep.yield __s)
          | _ => pure (ForInStep.yield __s)
        pure __s : Id _).run := by
      apply forIn_array_inv (P := P) (fun _ h => by simp at h)
      intro j hj out hout
      cases hnd : c.table.nodes.getD j .top with
      | lit cls pos =>
        cases pos with
        | false => simp only [Id.run_pure]; exact hout
        | true =>
          by_cases hsig : signature.contains cls = true
          · simp only [hsig, ↓reduceIte, Id.run_pure]
            intro cls' hcls'
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hcls'
            rcases hcls' with h0 | rfl
            · exact hout cls' h0
            · have hjH := hs.labelListSound hvlt hj x hprem
              rw [concept_of_nodeAt_lit c hnd] at hjH
              exact hjH
          · have hsigf : signature.contains cls = false := Bool.eq_false_iff.mpr hsig
            simp only [hsigf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hout
      | _ => simp only [Id.run_pure]; exact hout
    exact hall b hsub

theorem aboxSeeds_labels_sound {p : Problem} {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {a : Individual} {cpt : Concept}
    (hmem : (a, cpt) ∈ (aboxSeeds p).labels) :
    holds i (i.individuals a) cpt := by
  have hall : ∀ ac ∈ (aboxSeeds p).labels, holds i (i.individuals ac.1) ac.2 := by
    unfold aboxSeeds
    dsimp only
    let P (tup : Array Individual × Std.HashSet String × List (Individual × Concept)) : Prop :=
      ∀ ac ∈ tup.2.2, holds i (i.individuals ac.1) ac.2
    let Q (res : ABoxSeeds) : Prop := ∀ ac ∈ res.labels, holds i (i.individuals ac.1) ac.2
    refine id_bind_inv P Q ?_ ?_
    · apply forIn_list_inv (P := P) (fun _ h => by simp at h)
      intro ac hac ⟨inds, seen, labels⟩ hP
      simp only [Id.run_pure]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hm.classAssertions ac hac
      · exact hP x htl
    · intro s1 hs1
      refine id_bind_inv P Q ?_ ?_
      · apply forIn_list_inv (P := P) hs1
        intro rab hrab ⟨inds, seen, labels⟩ hP
        simp only [Id.run_pure]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ⟨i.individuals rab.2.2, hm.objAssertions rab hrab, rfl⟩
        · exact hP x htl
      · intro s2 hs2
        refine id_bind_const (P := Q) fun x1 => ?_
        refine id_bind_inv P Q ?_ ?_
        · apply forIn_list_inv (P := P) (init := (x1.1, x1.2, s2.2.2)) hs2
          intro ab hab ⟨inds, seen, labels⟩ hP
          simp only [Id.run_pure]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | h1
          · exact hm.sameInds ab hab
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact (hm.sameInds ab hab).symm
            · exact hP x h2
        · intro s4 hs4
          refine id_bind_const (P := Q) fun x2 => ?_
          refine id_bind_inv P Q ?_ ?_
          · apply forIn_list_inv (P := P) (init := (x2.1, x2.2, s4.2.2)) hs4
            intro dal hdal ⟨inds, seen, labels⟩ hP
            simp only [Id.run_pure]
            intro x hx
            rcases List.mem_cons.mp hx with rfl | htl
            · exact hm.dataAssertions dal hdal
            · exact hP x htl
          · intro s6 hs6
            refine id_bind_inv P Q ?_ ?_
            · apply forIn_list_inv (P := P) hs6
              intro dal hdal ⟨inds, seen, labels⟩ hP
              simp only [Id.run_pure]
              intro x hx
              rcases List.mem_cons.mp hx with rfl | htl
              · exact hm.negDataAssertions dal hdal
              · exact hP x htl
            · intro s7 hs7
              simp only [Id.run_pure]
              intro ac hac
              exact hs7 ac (List.mem_reverse.mp hac)
  exact hall (a, cpt) hmem

theorem runWithABox_inconsistent_unsat (c : CoreTBox p) (classes : List IRI)
    (hinc : (runWithABox c classes (aboxSeeds p)).2.2.inconsistent = true) :
    ∀ (i : Interpretation Datatypes.datatypeMap), ¬ p.Models i := by
  intro i hm
  have hfalse : (runWithABox c classes (aboxSeeds p)).2.2.inconsistent = false := by
    unfold runWithABox
    dsimp only
    let t := c.table
    let Pex (me : Bool × Array (Nat × Nat)) : Prop :=
      ∀ sl ∈ me.2.toList, ∀ x, holds i x (c.concept sl.1) → holds i x (c.concept sl.2)
    let Q (res : Array (IRI × Option Nat) × Result × ABoxStatus) : Prop :=
      res.2.2.inconsistent = false
    refine id_bind_inv Pex Q ?_ ?_
    · apply forIn_list_inv (P := Pex) (fun _ h => by simp at h)
      intro ac hac ⟨missing, extra⟩ hP
      cases hn : t.lookup (.nom ac.1 true) with
      | none => simp only [Id.run_pure]; exact hP
      | some n =>
        cases hl : t.lookup ac.2 with
        | none => simp only [Id.run_pure]; exact hP
        | some l =>
          simp only [Id.run_pure]
          intro sl hsl x hx
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hsl
          rcases hsl with h0 | rfl
          · exact hP sl h0 x hx
          · rw [c.concept_eq_of_getElem? (Table.lookup_spec hn)] at hx
            have hxeq : x = i.individuals ac.1 := hx
            subst hxeq
            rw [c.concept_eq_of_getElem? (Table.lookup_spec hl)]
            exact aboxSeeds_labels_sound i hm hac
    · intro ⟨missing, extra⟩ hextra
      dsimp only
      obtain ⟨spec⟩ := pathConsequences_sound c i hm
      have hsat := saturateWithPaths_sound c i hm spec
        ((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2) ++
          ((aboxSeeds p).individuals.map fun a => c.table.lookup (.nom a true)).filterMap id)
        extra hextra
      generalize hstEq : saturateWithPaths c c.index (PathConsequences.build c c.index)
          (Relevance.build c c.index)
          ((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2) ++
            ((aboxSeeds p).individuals.map fun a => c.table.lookup (.nom a true)).filterMap id)
          extra = st at hsat ⊢
      obtain ⟨sc, hs⟩ := hsat
      have hnodePrem : ∀ (a : Individual) (v : Nat),
          ((c.table.lookup (.nom a true)).bind fun k => st.nodeOf[k]?) = some v →
          v < st.rep.size ∧ nodePremise c i st.rep sc v (i.individuals a) := by
        intro a v hbind
        cases hj : c.table.lookup (.nom a true) with
        | none => simp [hj] at hbind
        | some j =>
          rw [hj] at hbind; simp only [Option.bind_some] at hbind
          obtain ⟨hvlt, hvrep, hvsc⟩ := hs.nodeOfSound j v hbind
          refine ⟨hvlt, ?_, by simp [hvsc]⟩
          rw [hvrep, c.concept_eq_of_getElem? (Table.lookup_spec hj)]
          rfl
      have hholdsNom : ∀ (v : Nat) (hv : v < st.rep.size) (b : Individual) (x : i.Object),
          nodePremise c i st.rep sc v x →
          (match c.table.lookup (.nom b true) with | some j => (st.labels.getD v {}).contains j | none => false) = true →
          x = i.individuals b := by
        intro v hv b x hx hnom
        cases hj : c.table.lookup (.nom b true) with
        | none => simp [hj] at hnom
        | some j =>
          rw [hj] at hnom
          have h := hs.labelsSound v hv j (Std.HashSet.contains_iff_mem.mp hnom) x hx
          rw [c.concept_eq_of_getElem? (Table.lookup_spec hj)] at h
          exact h
      -- Loop 1: abox.individuals
      let P1 (tup : Bool × Bool × Std.HashMap Nat Nat) : Prop := tup.1 = false
      refine id_bind_inv P1 Q ?_ ?_
      · apply forIn_array_inv (P := P1) rfl
        intro a _ ⟨inc, incomp, cr⟩ hinc0
        cases hna : ((c.table.lookup (.nom a true)).bind fun k => st.nodeOf[k]?) with
        | none => simp only [Id.run_pure]; exact hinc0
        | some v =>
          dsimp only
          obtain ⟨hvlt, hvprem⟩ := hnodePrem a v hna
          by_cases hcl : st.clashed.getD v false = true
          · exact absurd hvprem (hs.clashedSound v hvlt hcl (i.individuals a))
          · have hclf : st.clashed.getD v false = false := Bool.eq_false_iff.mpr hcl
            simp only [hclf, Bool.false_eq_true, ↓reduceIte]
            split <;> simp only [Id.run_pure] <;> exact hinc0
      · intro ⟨inc1, incomp1, cr1⟩ hinc1
        -- Loop 2: p.diffInds
        refine id_bind_inv (fun b => b = false) Q ?_ ?_
        · apply forIn_list_inv (P := fun b => b = false) hinc1
          intro ab hab incC hincC
          split
          · rename_i hany
            exfalso
            cases hna : ((c.table.lookup (.nom ab.1 true)).bind fun k => st.nodeOf[k]?) with
            | none => rw [hna] at hany; simp at hany
            | some va =>
              rw [hna] at hany; simp only [Option.any_some] at hany
              obtain ⟨hvalt, hvaprem⟩ := hnodePrem ab.1 va hna
              exact hm.diffInds ab hab (hholdsNom va hvalt ab.2 (i.individuals ab.1) hvaprem hany)
          · simp only [Id.run_pure]; exact hincC
        · intro inc2 hinc2
          -- Loop 3: p.negObjAssertions
          by_cases hnegNe : (!p.negObjAssertions.isEmpty) = true
          · simp only [hnegNe, ↓reduceIte]
            let nomReps : Array Nat := st.nodeOf.fold (init := #[]) fun acc j u =>
              match c.table.nodes.getD j .top with
              | .atom (.nom _ true) => acc.push u
              | _ => acc
            have hnomRepPrem : ∀ u ∈ nomReps.toList,
                u < st.rep.size ∧ ∃ ind, nodePremise c i st.rep sc u (i.individuals ind) := by
              have hfold : ∀ (l : List (Nat × Nat)) (acc : Array Nat),
                  (∀ j u, (j, u) ∈ l → st.nodeOf[j]? = some u) →
                  (∀ u ∈ acc.toList, u < st.rep.size ∧ ∃ ind, nodePremise c i st.rep sc u (i.individuals ind)) →
                  ∀ u ∈ (l.foldl (fun acc kv =>
                    match c.table.nodes.getD kv.1 .top with
                    | .atom (.nom _ true) => acc.push kv.2
                    | _ => acc) acc).toList,
                    u < st.rep.size ∧ ∃ ind, nodePremise c i st.rep sc u (i.individuals ind) := by
                intro l
                induction l with
                | nil => intro acc _ hacc; exact hacc
                | cons kv rest ih =>
                  intro acc hmem hacc
                  apply ih _ (fun j u h => hmem j u (List.mem_cons_of_mem kv h))
                  intro u hu
                  dsimp only at hu
                  split at hu
                  · rename_i ind hnd
                    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
                    rcases hu with hu0 | rfl
                    · exact hacc u hu0
                    · have hget := hmem kv.1 kv.2 (List.mem_cons_self ..)
                      obtain ⟨hult, hrep, hsc⟩ := hs.nodeOfSound kv.1 kv.2 hget
                      have hlt : kv.1 < c.table.nodes.size := Classical.byContradiction fun hge => by
                        have htop : c.table.nodes.getD kv.1 .top = .top := by
                          simp [Array.getD_eq_getD_getElem?, Nat.le_of_not_lt hge]
                        rw [htop] at hnd; cases hnd
                      have hnode : c.table.nodes[kv.1]? = some (.atom (.nom ind true)) := by
                        have hge := Array.getElem?_eq_getElem hlt
                        have hgetD : c.table.nodes.getD kv.1 .top = c.table.nodes[kv.1] := by
                          simp [Array.getD_eq_getD_getElem?, hge]
                        exact hge.trans (congrArg some (hgetD.symm.trans hnd))
                      have hconc : c.concept kv.1 = .nom ind true := c.concept_of_node_atom hnode
                      refine ⟨hult, ind, ?_⟩
                      unfold nodePremise
                      rw [hrep, hsc]
                      exact ⟨by rw [hconc]; rfl, fun _ h => by simp at h⟩
                  · exact hacc u hu
              have hEq : nomReps = st.nodeOf.toList.foldl (fun acc kv =>
                  match c.table.nodes.getD kv.1 .top with
                  | .atom (.nom _ true) => acc.push kv.2
                  | _ => acc) #[] := by
                exact Std.HashMap.fold_eq_foldl_toList
              rw [hEq]
              exact hfold st.nodeOf.toList #[]
                (fun j u h => Std.HashMap.mem_toList_iff_getElem?_eq_some.mp h)
                (fun _ h => by simp at h)
            let P3 (ii : Bool × Bool) : Prop := ii.1 = false
            refine id_bind_inv P3 Q ?_ ?_
            · apply forIn_list_inv (P := P3) hinc2
              intro rab hrab ⟨incC, incompC⟩ hincC
              have hneg := hm.negObjAssertions rab hrab
              cases hna : ((c.table.lookup (.nom rab.2.1 true)).bind fun k => st.nodeOf[k]?) with
              | none => simp only [Id.run_pure]; exact hincC
              | some va =>
                cases hnb : ((c.table.lookup (.nom rab.2.2 true)).bind fun k => st.nodeOf[k]?) with
                | none => simp only [Id.run_pure]; exact hincC
                | some vb =>
                  cases hρ : c.table.lookupRole (rab.1, false) with
                  | none => simp only [Id.run_pure]; exact hincC
                  | some ρ =>
                    dsimp only
                    have hρSpec := Table.lookupRole_spec hρ
                    have hρLt : ρ < c.table.roles.size := Table.lt_of_getElem? hρSpec
                    refine id_bind_inv (fun b => b = false) (stepInv P3) ?_ ?_
                    · apply forIn_array_inv (P := fun b => b = false) hincC
                      intro u hu b hb
                      obtain ⟨hult, ind, hindPrem⟩ := hnomRepPrem u hu
                      have hrevLoop : ∀ (b0 : Bool), b0 = false →
                          stepInv (fun b => b = false)
                            (Id.run (if (match c.table.lookup (.nom rab.2.2 true) with
                                | some j => (st.labels.getD u ∅).contains j
                                | none => false) = true then do
                              let __s ← forIn (st.out.getD u #[]) b0 fun (edge : WitnessEdge) __s =>
                                if ((c.index.superRoles.getD edge.role #[]).contains (c.index.inverse.getD ρ ρ) &&
                                    match c.table.lookup (.nom rab.2.1 true) with
                                    | some j => (st.labels.getD edge.target ∅).contains j
                                    | none => false) = true then
                                  pure (ForInStep.yield true)
                                else pure (ForInStep.yield __s)
                              pure (ForInStep.yield __s)
                            else pure (ForInStep.yield b0))) := by
                        intro b0 hb0
                        by_cases hub : (match c.table.lookup (.nom rab.2.2 true) with
                            | some j => (st.labels.getD u ∅).contains j
                            | none => false) = true
                        · rw [ite_eq_left hub]
                          have hindEqB := hholdsNom u hult rab.2.2 (i.individuals ind) hindPrem hub
                          have hubPrem : nodePremise c i st.rep sc u (i.individuals rab.2.2) :=
                            hindEqB ▸ hindPrem
                          refine id_bind_inv (fun b => b = false) (stepInv (fun b => b = false)) ?_ ?_
                          · apply forIn_array_inv (P := fun b => b = false) hb0
                            intro edge hedge b1 hb1
                            by_cases hcond : ((c.index.superRoles.getD edge.role #[]).contains (c.index.inverse.getD ρ ρ) &&
                                match c.table.lookup (.nom rab.2.1 true) with
                                | some j => (st.labels.getD edge.target ∅).contains j
                                | none => false) = true
                            · rw [ite_eq_left hcond]
                              exfalso
                              obtain ⟨hsup, hnaH⟩ := Bool.and_eq_true_iff.mp hcond
                              have htlt := (hs.outCountSound u hult edge hedge).1
                              obtain ⟨y, hy⟩ := hs.outGroupSound u hult edge.group ⟨edge, hedge, rfl⟩ (i.individuals rab.2.2) hubPrem
                              obtain ⟨hre, _, hynp⟩ := hy edge hedge rfl
                              have hinv := c.index_superRoles_sound i hm (mem_of_contains_array hsup) (i.individuals rab.2.2) y hre
                              have hry := (holdsOriented_index_inverse c i hρLt (i.individuals rab.2.2) y).mp hinv
                              rw [c.role_eq_of_getElem? hρSpec] at hry
                              have hya := hholdsNom edge.target htlt rab.2.1 y hynp hnaH
                              rw [hya] at hry
                              exact hneg hry
                            · rw [ite_eq_right hcond]; simp only [Id.run_pure]; exact hb1
                          · intro b1 hb1; simp only [Id.run_pure]; exact hb1
                        · rw [ite_eq_right hub]; simp only [Id.run_pure]; exact hb0
                      split
                      · rename_i hua
                        have hindEqA := hholdsNom u hult rab.2.1 (i.individuals ind) hindPrem hua
                        have huaPrem : nodePremise c i st.rep sc u (i.individuals rab.2.1) :=
                          hindEqA ▸ hindPrem
                        split
                        · rename_i hboth
                          exfalso
                          obtain ⟨hlo, hnbH⟩ := Bool.and_eq_true_iff.mp hboth
                          have hrr := hs.loopsSound u hult ρ (Std.HashSet.contains_iff_mem.mp hlo) (i.individuals rab.2.1) huaPrem
                          rw [c.role_eq_of_getElem? hρSpec] at hrr
                          have heq := hholdsNom u hult rab.2.2 (i.individuals rab.2.1) huaPrem hnbH
                          rw [← heq] at hneg
                          exact hneg hrr
                        · refine id_bind_inv (fun b => b = false) (stepInv (fun b => b = false)) ?_ ?_
                          · apply forIn_array_inv (P := fun b => b = false) hb
                            intro edge hedge b1 hb1
                            split
                            · rename_i hcond
                              exfalso
                              obtain ⟨hsup, hnbH⟩ := Bool.and_eq_true_iff.mp hcond
                              have htlt := (hs.outCountSound u hult edge hedge).1
                              obtain ⟨y, hy⟩ := hs.outGroupSound u hult edge.group ⟨edge, hedge, rfl⟩ (i.individuals rab.2.1) huaPrem
                              obtain ⟨hre, _, hynp⟩ := hy edge hedge rfl
                              have hry := c.index_superRoles_sound i hm (mem_of_contains_array hsup) (i.individuals rab.2.1) y hre
                              rw [c.role_eq_of_getElem? hρSpec] at hry
                              have hyb := hholdsNom edge.target htlt rab.2.2 y hynp hnbH
                              rw [hyb] at hry
                              exact hneg hry
                            · simp only [Id.run_pure]; exact hb1
                          · intro b1 hb1; exact hrevLoop b1 hb1
                      · exact hrevLoop b hb
                    · intro b1 hb1; simp only [Id.run_pure]; exact hb1
            · intro ⟨inc3, incomp3⟩ hinc3
              split <;> simp only [Id.run_pure] <;> exact hinc3
          · rw [ite_eq_right hnegNe]
            split <;> exact hinc2
  rw [hfalse] at hinc; cases hinc

