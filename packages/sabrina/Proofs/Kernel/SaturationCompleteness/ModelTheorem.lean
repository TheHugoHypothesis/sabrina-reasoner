import Sabrina.Kernel.SaturationCompleteness.Cardinality
import Proofs.Kernel.SaturationCompleteness.TruthLemma

/-! ### 7. Positive antecedents, Model Theorem (`unravel_models`), and Exactness -/

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

private theorem isUnsupportedAntecedent_sub {t : Table} (hwf : t.WF) :
    ∀ {fuel a k : Nat}, k < t.nodes.size → a < t.nodes.size →
      a < fuel →
      PosSubterm t a k →
      isUnsupportedAntecedent t fuel a = false →
      isUnsupportedAntecedent t (k + 1) k = false := by
  intro fuel a k hk ha hlt hpos hunsup
  induction hpos generalizing fuel with
  | refl =>
    have hrec : ∀ {f₁ f₂ i : Nat}, i < t.nodes.size → i < f₁ → i < f₂ →
        isUnsupportedAntecedent t f₁ i = isUnsupportedAntecedent t f₂ i := by
      intro f₁ f₂ i
      induction i using Nat.strongRecOn generalizing f₁ f₂ with
      | ind i ih =>
        intro hilt hf1 hf2
        cases f₁ with
        | zero => omega
        | succ f1 =>
          cases f₂ with
          | zero => omega
          | succ f2 =>
            unfold isUnsupportedAntecedent
            rw [Array.getElem?_eq_getElem hilt]
            have hnok := hwf.nodes i hilt
            unfold Table.NodeOK at hnok
            rw [Array.getElem?_eq_getElem hilt, Array.getElem?_eq_getElem (hwf.size ▸ hilt)] at hnok
            cases hni : t.nodes[i] with
            | conj l r =>
              rw [hni] at hnok; dsimp only
              obtain ⟨hli, hri, _⟩ := hnok
              rw [ih l hli (f₁ := f1) (f₂ := f2) (Nat.lt_trans hli hilt) (by omega) (by omega),
                  ih r hri (f₁ := f1) (f₂ := f2) (Nat.lt_trans hri hilt) (by omega) (by omega)]
            | disj l r =>
              rw [hni] at hnok; dsimp only
              obtain ⟨hli, hri, _⟩ := hnok
              rw [ih l hli (f₁ := f1) (f₂ := f2) (Nat.lt_trans hli hilt) (by omega) (by omega),
                  ih r hri (f₁ := f1) (f₂ := f2) (Nat.lt_trans hri hilt) (by omega) (by omega)]
            | some _ f =>
              rw [hni] at hnok; dsimp only
              obtain ⟨hfi, _⟩ := hnok
              exact ih f hfi (Nat.lt_trans hfi hilt) (by omega) (by omega)
            | min n _ f =>
              cases n with
              | zero => rfl
              | succ m =>
                cases m with
                | zero =>
                  rw [hni] at hnok
                  obtain ⟨hfi, _⟩ := hnok
                  exact ih f hfi (f₁ := f1) (f₂ := f2) (Nat.lt_trans hfi hilt) (by omega) (by omega)
                | succ _ => rfl
            | lit _ b => cases b <;> rfl
            | atom c' =>
              cases c' with
              | nom _ b | self _ b | dataValue _ _ b => cases b <;> rfl
              | dataMin n _ _ => cases n <;> rfl
              | _ => rfl
            | top | bottom | all _ _ | max _ _ _ => rfl
    rw [hrec ha (by omega) hlt]
    exact hunsup
  | @conjL a l r k hnd hsub ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hget : t.nodes[a] = .conj l r := by
        simpa [Array.getD_eq_getD_getElem?, ha] using hnd
      have hnok := hwf.nodes a ha
      unfold Table.NodeOK at hnok
      rw [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem (hwf.size ▸ ha), hget] at hnok
      obtain ⟨hla, _, _⟩ := hnok
      unfold isUnsupportedAntecedent at hunsup
      rw [Array.getElem?_eq_getElem ha, hget] at hunsup
      exact ih hk (Nat.lt_trans hla ha) (by omega) (Bool.or_eq_false_iff.mp hunsup).1
  | @conjR a l r k hnd hsub ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hget : t.nodes[a] = .conj l r := by
        simpa [Array.getD_eq_getD_getElem?, ha] using hnd
      have hnok := hwf.nodes a ha
      unfold Table.NodeOK at hnok
      rw [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem (hwf.size ▸ ha), hget] at hnok
      obtain ⟨_, hra, _⟩ := hnok
      unfold isUnsupportedAntecedent at hunsup
      rw [Array.getElem?_eq_getElem ha, hget] at hunsup
      exact ih hk (Nat.lt_trans hra ha) (by omega) (Bool.or_eq_false_iff.mp hunsup).2
  | @disjL a l r k hnd hsub ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hget : t.nodes[a] = .disj l r := by
        simpa [Array.getD_eq_getD_getElem?, ha] using hnd
      have hnok := hwf.nodes a ha
      unfold Table.NodeOK at hnok
      rw [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem (hwf.size ▸ ha), hget] at hnok
      obtain ⟨hla, _, _⟩ := hnok
      unfold isUnsupportedAntecedent at hunsup
      rw [Array.getElem?_eq_getElem ha, hget] at hunsup
      exact ih hk (Nat.lt_trans hla ha) (by omega) (Bool.or_eq_false_iff.mp hunsup).1
  | @disjR a l r k hnd hsub ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hget : t.nodes[a] = .disj l r := by
        simpa [Array.getD_eq_getD_getElem?, ha] using hnd
      have hnok := hwf.nodes a ha
      unfold Table.NodeOK at hnok
      rw [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem (hwf.size ▸ ha), hget] at hnok
      obtain ⟨_, hra, _⟩ := hnok
      unfold isUnsupportedAntecedent at hunsup
      rw [Array.getElem?_eq_getElem ha, hget] at hunsup
      exact ih hk (Nat.lt_trans hra ha) (by omega) (Bool.or_eq_false_iff.mp hunsup).2
  | @someF a r f k hnd hsub ih =>
    cases fuel with
    | zero => omega
    | succ fu =>
      have hget : t.nodes[a] = .some r f := by
        simpa [Array.getD_eq_getD_getElem?, ha] using hnd
      have hnok := hwf.nodes a ha
      unfold Table.NodeOK at hnok
      rw [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem (hwf.size ▸ ha), hget] at hnok
      obtain ⟨hfa, _⟩ := hnok
      unfold isUnsupportedAntecedent at hunsup
      rw [Array.getElem?_eq_getElem ha, hget] at hunsup
      exact ih hk (Nat.lt_trans hfa ha) (by omega) hunsup
  | @min1F a r f k hnd hsub ih =>
    cases fuel with
    | zero => omega
    | succ fu =>
      have hget : t.nodes[a] = .min 1 r f := by
        simpa [Array.getD_eq_getD_getElem?, ha] using hnd
      have hnok := hwf.nodes a ha
      unfold Table.NodeOK at hnok
      rw [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem (hwf.size ▸ ha), hget] at hnok
      obtain ⟨hfa, _⟩ := hnok
      unfold isUnsupportedAntecedent at hunsup
      rw [Array.getElem?_eq_getElem ha, hget] at hunsup
      exact ih hk (Nat.lt_trans hfa ha) (by omega) hunsup

theorem PosSubterm.le {t : Table} (hwf : t.WF) {a k : Nat} (h : PosSubterm t a k) : k ≤ a := by
  have hchild : ∀ {a : Nat} {nd : Interned.Node}, t.nodes.getD a .top = nd → nd ≠ .top →
      ∃ hlt : a < t.nodes.size, t.nodes[a] = nd := by
    intro a nd hnd hne
    by_cases hlt : a < t.nodes.size
    · exact ⟨hlt, by simpa [Array.getD_eq_getD_getElem?, hlt] using hnd⟩
    · simp [hlt] at hnd; exact absurd hnd.symm hne
  have hok : ∀ {a : Nat} (hlt : a < t.nodes.size), t.NodeOK a := fun hlt => hwf.nodes _ hlt
  induction h with
  | refl => exact Nat.le_refl _
  | conjL hnd _ ih | disjL hnd _ ih | conjR hnd _ ih | disjR hnd _ ih | someF hnd _ ih | min1F hnd _ ih =>
    obtain ⟨hlt, heq⟩ := hchild hnd (by simp)
    have h := hok hlt
    unfold Table.NodeOK at h
    rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem (hwf.size ▸ hlt), heq] at h
    exact Nat.le_trans ih (Nat.le_of_lt (by first | exact h.1 | exact h.2.1))

theorem PosSubterm.trans {t : Table} {a b k : Nat}
    (h1 : PosSubterm t a b) (h2 : PosSubterm t b k) : PosSubterm t a k := by
  induction h1 with
  | refl => exact h2
  | conjL hnd _ ih => exact .conjL hnd (ih h2)
  | conjR hnd _ ih => exact .conjR hnd (ih h2)
  | disjL hnd _ ih => exact .disjL hnd (ih h2)
  | disjR hnd _ ih => exact .disjR hnd (ih h2)
  | someF hnd _ ih => exact .someF hnd (ih h2)
  | min1F hnd _ ih => exact .min1F hnd (ih h2)

theorem posSubAny_complete {t : Table} {pred : Nat → Bool} {a k : Nat}
    (h : PosSubterm t a k) : pred k = true → ∀ fuel, posSubAny t pred fuel a = true := by
  induction h with
  | refl =>
    intro hk fuel; cases fuel with
    | zero => rfl
    | succ n => simp [posSubAny, hk]
  | conjL hnd _ ih =>
    intro hk fuel; cases fuel with
    | zero => rfl
    | succ n => simp [posSubAny, hnd, ih hk n]
  | conjR hnd _ ih =>
    intro hk fuel; cases fuel with
    | zero => rfl
    | succ n => simp [posSubAny, hnd, ih hk n]
  | disjL hnd _ ih =>
    intro hk fuel; cases fuel with
    | zero => rfl
    | succ n => simp [posSubAny, hnd, ih hk n]
  | disjR hnd _ ih =>
    intro hk fuel; cases fuel with
    | zero => rfl
    | succ n => simp [posSubAny, hnd, ih hk n]
  | someF hnd _ ih =>
    intro hk fuel; cases fuel with
    | zero => rfl
    | succ n => simp [posSubAny, hnd, ih hk n]
  | min1F hnd _ ih =>
    intro hk fuel; cases fuel with
    | zero => rfl
    | succ n => simp [posSubAny, hnd, ih hk n]

/-- `selfCharAffected` detects every unsafe `Self` restriction over an affected role. -/
theorem selfCharAffected_of {c : CoreTBox p} {aff : Nat → Bool} {r : Sabrina.ALC.OrientedRole}
    {pos : Bool} {k : Nat} (hklt : k < c.table.concepts.size) (hck : c.concept k = .self r pos)
    (hpos : pos = false ∨ ∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k)
    {ρ : Nat} (hlk : c.table.lookupRole r = some ρ) (haff : aff ρ = true) :
    selfCharAffected c aff = true := by
  unfold selfCharAffected
  simp only [Bool.or_eq_true]
  rcases hpos with hp | ⟨e, he, hps⟩
  · subst hp
    exact Or.inl (List.any_eq_true.mpr ⟨k, List.mem_range.mpr hklt, by rw [hck]; simp [hlk, haff]⟩)
  · cases pos with
    | false =>
      exact Or.inl (List.any_eq_true.mpr ⟨k, List.mem_range.mpr hklt, by rw [hck]; simp [hlk, haff]⟩)
    | true =>
      refine Or.inr (Array.any_eq_true'.mpr ⟨e, Array.mem_toList_iff.mp he, posSubAny_complete hps ?_ _⟩)
      rw [hck]; simp [hlk, haff]

/-- Positive TBox antecedent closure: if a positive TBox antecedent subterm `k` holds at `x`
    in `unravelInterp`, then `st.labels[objProj x]` covers `k`. -/
theorem unravel_pos_ante {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hcore : CoreProblem c) (hv₀ : ActiveNode st crit v₀) :
    ∀ k, k < c.table.concepts.size →
      isUnsupportedAntecedent c.table (k + 1) k = false →
      (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
      ∀ x : UnravelObj c st crit v₀ hcl,
        holds (unravelInterp c st crit v₀ hcl hv₀) x (c.concept k) →
        Covers c (st.labels.getD (objProj x) {}) k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hklt hunsupK hpos x hholds
    have hkN : k < c.table.nodes.size := c.wf.size ▸ hklt
    obtain ⟨etb, hetbMem, hetbPos⟩ := hpos
    have hpart : ∀ {j : Nat}, j < k → PosSubterm c.table etb.1 j →
        Covers c (st.labels.getD (objProj x) {}) j → j ∈ st.labels.getD (objProj x) {} := fun hlt hsub h =>
      h.mem hetbMem hsub (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt (hetbPos.le c.wf)))
    have hok := c.wf.nodes k hkN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hkN, Array.getElem?_eq_getElem hklt] at hok
    have hckGet : c.concept k = c.table.concepts[k] := by
      simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hklt]
    have hndGet : c.table.nodes.getD k .top = c.table.nodes[k] := by
      simp [Array.getD_eq_getD_getElem?, hkN]
    unfold isUnsupportedAntecedent at hunsupK
    rw [Array.getElem?_eq_getElem hkN] at hunsupK
    cases hnk : c.table.nodes[k] with
    | top =>
      refine .inl ?_
      rw [hnk] at hok
      have hlk : c.table.lookup .top = some k := by
        have hlc := hcore.canon.lookupComplete k hklt
        rwa [hok] at hlc
      exact hcl.topInLabels _ x.2.active k hlk
    | bottom =>
      rw [hnk] at hok
      rw [hckGet, hok] at hholds
      exact False.elim hholds
    | lit a pos =>
      refine .inl ?_
      rw [hnk] at hok hunsupK
      cases pos with
      | false => simp at hunsupK
      | true =>
        have hck : c.concept k = .lit a true := hckGet.trans hok
        have hcc := hcore.conceptsCore k hklt
        rw [hck] at hcc hholds
        have ⟨hnt, hnb⟩ : a ≠ thing ∧ a ≠ nothing := by
          unfold isCoreClassIRI at hcc
          simp only [Bool.and_eq_true, bne_iff_ne] at hcc
          exact hcc
        simp only [holds, unravelInterp, hnt, hnb, ↓reduceIte] at hholds
        obtain ⟨j', hj', hcj'⟩ := hholds
        have hj'lt := hcl.labelInBounds _ x.2.active j' hj'
        have heq : j' = k := hcore.canon.concept_inj hj'lt hklt (hcj'.trans hck.symm)
        exact heq ▸ hj'
    | conj l r =>
      refine .inl ?_
      rw [hnk] at hok hndGet hunsupK
      obtain ⟨hunsL, hunsR⟩ := Bool.or_eq_false_iff.mp hunsupK
      obtain ⟨hlk, hrk, cl, cr, hclGet, hcrGet, hckEq⟩ := hok
      have hllt : l < c.table.concepts.size := Table.lt_of_getElem? hclGet
      have hrlt : r < c.table.concepts.size := Table.lt_of_getElem? hcrGet
      have hlN : l < c.table.nodes.size := c.wf.size ▸ hllt
      have hrN : r < c.table.nodes.size := c.wf.size ▸ hrlt
      have hck : c.concept k = .conj (c.concept l) (c.concept r) := by
        rw [hckGet, hckEq, c.concept_eq_of_getElem? hclGet, c.concept_eq_of_getElem? hcrGet]
      rw [hck] at hholds
      have hlMem := hpart hlk (hetbPos.trans (.conjL hndGet (.refl l))) (ih l hlk hllt
        (isUnsupportedAntecedent_sub c.wf hlN hlN (by omega) (.refl l) hunsL)
        ⟨etb, hetbMem, hetbPos.trans (.conjL hndGet (.refl l))⟩ x hholds.1)
      have hrMem := hpart hrk (hetbPos.trans (.conjR hndGet (.refl r))) (ih r hrk hrlt
        (isUnsupportedAntecedent_sub c.wf hrN hrN (by omega) (.refl r) hunsR)
        ⟨etb, hetbMem, hetbPos.trans (.conjR hndGet (.refl r))⟩ x hholds.2)
      exact hcl.tboxConj _ x.2.active k hkN l r hndGet ⟨etb, hetbMem, hetbPos⟩ hlMem hrMem
    | disj l r =>
      refine .inl ?_
      rw [hnk] at hok hndGet hunsupK
      obtain ⟨hunsL, hunsR⟩ := Bool.or_eq_false_iff.mp hunsupK
      obtain ⟨hlk, hrk, cl, cr, hclGet, hcrGet, hckEq⟩ := hok
      have hllt : l < c.table.concepts.size := Table.lt_of_getElem? hclGet
      have hrlt : r < c.table.concepts.size := Table.lt_of_getElem? hcrGet
      have hlN : l < c.table.nodes.size := c.wf.size ▸ hllt
      have hrN : r < c.table.nodes.size := c.wf.size ▸ hrlt
      have hck : c.concept k = .disj (c.concept l) (c.concept r) := by
        rw [hckGet, hckEq, c.concept_eq_of_getElem? hclGet, c.concept_eq_of_getElem? hcrGet]
      rw [hck] at hholds
      rcases hholds with hl | hr
      · have hlMem := hpart hlk (hetbPos.trans (.disjL hndGet (.refl l))) (ih l hlk hllt
          (isUnsupportedAntecedent_sub c.wf hlN hlN (by omega) (.refl l) hunsL)
          ⟨etb, hetbMem, hetbPos.trans (.disjL hndGet (.refl l))⟩ x hl)
        exact hcl.tboxDisj _ x.2.active k hkN l r hndGet ⟨etb, hetbMem, hetbPos⟩ (.inl hlMem)
      · have hrMem := hpart hrk (hetbPos.trans (.disjR hndGet (.refl r))) (ih r hrk hrlt
          (isUnsupportedAntecedent_sub c.wf hrN hrN (by omega) (.refl r) hunsR)
          ⟨etb, hetbMem, hetbPos.trans (.disjR hndGet (.refl r))⟩ x hr)
        exact hcl.tboxDisj _ x.2.active k hkN l r hndGet ⟨etb, hetbMem, hetbPos⟩ (.inr hrMem)
    | some ρ f =>
      rw [hnk] at hok hndGet hunsupK
      obtain ⟨hfk, rr, cf, hrrGet, hcfGet, hckEq⟩ := hok
      have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? hrrGet
      have hflt : f < c.table.concepts.size := Table.lt_of_getElem? hcfGet
      have hfN : f < c.table.nodes.size := c.wf.size ▸ hflt
      have hck : c.concept k = .some (c.role ρ) (c.concept f) := by
        rw [hckGet, hckEq, c.role_eq_of_getElem? hrrGet, c.concept_eq_of_getElem? hcfGet]
      rw [hck] at hholds
      obtain ⟨y, hrel, hyf⟩ := hholds
      have hclRel := (holdsOriented_unravel_iff hcl hv₀ (hcore.rolesCore ρ hρlt) x y).mp hrel
      have hfMem := (ih f hfk hflt
        (isUnsupportedAntecedent_sub c.wf hfN hfN (by omega) (.refl f) hunsupK)
        ⟨etb, hetbMem, hetbPos.trans (.someF hndGet (.refl f))⟩ y hyf).mem hetbMem (hetbPos.trans (.someF hndGet (.refl f)))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le hfk (hetbPos.le c.wf)))
      by_cases hae : ∃ auto, RoleAutoCert c auto ∧ AnyAutoExistClosed c st crit auto (objProj x) ρ f
      · obtain ⟨auto, hcert, hclA⟩ := hae
        exact False.elim (anyAutoExistClosed_contradiction hcore hcert hρlt hclA hclRel hfMem)
      · by_cases haff : AffectedRole p (c.role ρ)
        · obtain ⟨r', z, hraw⟩ := closedRel_has_raw_step hcore hclRel
          rcases hraw with ⟨rfl, ρ₀, hρ₀, _⟩ | ⟨_, _, _, _, e, he, _, _, _⟩ |
            ⟨_, _, _, hx, e, he, hg, _, _⟩ | ⟨_, _, e, he, _, _⟩ |
            ⟨rnom, hx, e, he, ⟨hnom, hcanon⟩, _⟩
          · exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inr (.inr ⟨haff, .inr (.inr ⟨ρ₀, hρ₀⟩), hae⟩)))
          · exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inr (.inr ⟨haff, .inl (fun h => by
                have h' : st.out.getD (objProj x) #[] = #[] := h
                rw [h'] at he; simp at he), hae⟩)))
          · have ht := rawRel_child_target_eq (x := z) (y := x) hx he hg
            have hinn := (hcl.outWf _ z.2.active e he).2.2.2.1
            rw [ht] at hinn
            exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inr (.inr ⟨haff, .inr (.inl (fun h => by
                have h' : st.inn.getD (objProj x) #[] = #[] := h
                rw [h'] at hinn; simp at hinn)), hae⟩)))
          · exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inr (.inr ⟨haff, .inl (fun h => by
                have h' : st.out.getD (objProj x) #[] = #[] := h
                rw [h'] at he; simp at he), hae⟩)))
          · have hwAct := hcl.activeOut _ z.2.active e he
            have hinn := (hcl.outWf _ z.2.active e he).2.2.2.1
            have hcanEq : canonNom c st crit e.target = canonNom c st crit (objProj x) := by
              rw [objProj_canonNom x, canonNom_eq_nomCanon c hcl hwAct hnom, hcanon]
              simp only [objProj, hx, rawProj]
            have haeW : ¬ ∃ auto, RoleAutoCert c auto ∧ AnyAutoExistClosed c st crit auto e.target ρ f := by
              rintro ⟨auto, hcert, hclW⟩
              exact hae ⟨auto, hcert, hclW.imp (fun h1 => by unfold AutoExistClosed at h1 ⊢; rwa [← hcanEq]) (fun h2 => by unfold TreeAutoExistClosed at h2 ⊢; rwa [← hcanEq])⟩
            have hkW := hcl.tboxExist e.target hwAct k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inr (.inr ⟨haff, .inr (.inl fun h => by rw [h] at hinn; simp at hinn), haeW⟩)))
            have hsp := nomCanon_spec c hcl hwAct hnom
            simp only [objProj, hx, rawProj, ← hcanon]
            exact hkW.congr hsp.2.2
        · obtain ⟨r₀, hraw, hsub⟩ := closedRel_of_not_affected haff hclRel
          rcases hraw with ⟨rfl, ρ₀, hρ₀, hcr⟩ | ⟨g, copy, w, hyChild, e, he, hg, _, hcr⟩ |
            ⟨g, copy, u, hxChild, e, he, hg, _, hcr⟩ | ⟨rnom, hyNom, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
            ⟨rnom, hxNom, e, he, ⟨hnom, hcanon⟩, hcr⟩
          · have hsup := superRoles_of_roleSubStar c hcore.canon
              (hcl.loopsWf _ x.2.active ρ₀ hρ₀) hρlt (hcr.symm ▸ hsub)
            exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inl ⟨ρ₀, hρ₀, hsup, hfMem⟩)
          · have ht := rawRel_child_target_eq hyChild he hg
            have hwf := hcl.outWf _ x.2.active e he
            have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt (hcr.symm ▸ hsub)
            exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inl ⟨e, he, hsup, ht.symm ▸ hfMem⟩))
          · have ht := rawRel_child_target_eq (x := y) (y := x) hxChild he hg
            have hwf := hcl.outWf _ y.2.active e he
            have hinn := hwf.2.2.2.1; rw [ht] at hinn
            have hinv := c.index_inverse_sound hwf.2.1
            have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
              have h2 := hinv.2
              change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
              rw [h2, hcr, flipRole_flip]
            have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρlt (hinvRole.symm ▸ hsub)
            exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inr (.inl ⟨⟨e.role, objProj y, hinn, hsup, hfMem⟩, hae⟩)))
          · have hwf := hcl.outWf _ x.2.active e he
            have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt (hcr.symm ▸ hsub)
            have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnom
            have hfT : f ∈ st.labels.getD e.target {} := by
              simp only [objProj, hyNom, rawProj, ← hcanon] at hfMem
              exact (hsp.2.2 f).mpr hfMem
            exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inl ⟨e, he, hsup, hfT⟩))
          · have hwAct := hcl.activeOut _ y.2.active e he
            have hwf := hcl.outWf _ y.2.active e he
            have hinv := c.index_inverse_sound hwf.2.1
            have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
              have h2 := hinv.2
              change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
              rw [h2, hcr, flipRole_flip]
            have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρlt (hinvRole.symm ▸ hsub)
            have hcanEq : canonNom c st crit e.target = canonNom c st crit (objProj x) := by
              rw [objProj_canonNom x, canonNom_eq_nomCanon c hcl hwAct hnom, hcanon]
              simp only [objProj, hxNom, rawProj]
            have haeW : ¬ ∃ auto, RoleAutoCert c auto ∧ AnyAutoExistClosed c st crit auto e.target ρ f := by
              rintro ⟨auto, hcert, hclW⟩
              exact hae ⟨auto, hcert, hclW.imp (fun h1 => by unfold AutoExistClosed at h1 ⊢; rwa [← hcanEq]) (fun h2 => by unfold TreeAutoExistClosed at h2 ⊢; rwa [← hcanEq])⟩
            have hkW := hcl.tboxExist e.target hwAct k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inr (.inl ⟨⟨e.role, objProj y, hwf.2.2.2.1, hsup, hfMem⟩, haeW⟩)))
            have hsp := nomCanon_spec c hcl hwAct hnom
            simp only [objProj, hxNom, rawProj, ← hcanon]
            exact hkW.congr hsp.2.2
    | min n ρ f =>
      rw [hnk] at hok hndGet hunsupK
      cases n with
      | zero => simp at hunsupK
      | succ m' =>
        cases m' with
        | succ _ => simp at hunsupK
        | zero =>
          obtain ⟨hfk, rr, cf, hrrGet, hcfGet, hckEq⟩ := hok
          have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? hrrGet
          have hflt : f < c.table.concepts.size := Table.lt_of_getElem? hcfGet
          have hck : c.concept k = .min 1 (c.role ρ) (c.concept f) := by
            rw [hckGet, hckEq, c.role_eq_of_getElem? hrrGet, c.concept_eq_of_getElem? hcfGet]
          rw [hck] at hholds
          obtain ⟨ys, hylen, _, hyq⟩ := hholds
          cases ys with
          | nil => simp at hylen
          | cons y _ =>
            obtain ⟨hrel, hyf⟩ := hyq y (List.mem_cons_self ..)
            have hclRel := (holdsOriented_unravel_iff hcl hv₀ (hcore.rolesCore ρ hρlt) x y).mp hrel
            have hfN : f < c.table.nodes.size := c.wf.size ▸ hflt
            have hfMem := (ih f hfk hflt
              (isUnsupportedAntecedent_sub c.wf hfN hfN (by omega) (.refl f) hunsupK)
              ⟨etb, hetbMem, hetbPos.trans (.min1F hndGet (.refl f))⟩ y hyf).mem hetbMem (hetbPos.trans (.min1F hndGet (.refl f)))
              (Nat.ne_of_gt (Nat.lt_of_lt_of_le hfk (hetbPos.le c.wf)))
            by_cases hae : ∃ auto, RoleAutoCert c auto ∧ AnyAutoExistClosed c st crit auto (objProj x) ρ f
            · obtain ⟨auto, hcert, hclA⟩ := hae
              exact False.elim (anyAutoExistClosed_contradiction hcore hcert hρlt hclA hclRel hfMem)
            · by_cases haff : AffectedRole p (c.role ρ)
              · obtain ⟨r', z, hraw⟩ := closedRel_has_raw_step hcore hclRel
                rcases hraw with ⟨rfl, ρ₀, hρ₀, _⟩ | ⟨_, _, _, _, e, he, _, _, _⟩ |
                  ⟨_, _, _, hx, e, he, hg, _, _⟩ | ⟨_, _, e, he, _, _⟩ |
                  ⟨rnom, hx, e, he, ⟨hnom, hcanon⟩, _⟩
                · exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inr (.inr ⟨haff, .inr (.inr ⟨ρ₀, hρ₀⟩), hae⟩)))
                · exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inr (.inr ⟨haff, .inl (fun h => by
                      have h' : st.out.getD (objProj x) #[] = #[] := h
                      rw [h'] at he; simp at he), hae⟩)))
                · have ht := rawRel_child_target_eq (x := z) (y := x) hx he hg
                  have hinn := (hcl.outWf _ z.2.active e he).2.2.2.1
                  rw [ht] at hinn
                  exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inr (.inr ⟨haff, .inr (.inl (fun h => by
                      have h' : st.inn.getD (objProj x) #[] = #[] := h
                      rw [h'] at hinn; simp at hinn)), hae⟩)))
                · exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inr (.inr ⟨haff, .inl (fun h => by
                      have h' : st.out.getD (objProj x) #[] = #[] := h
                      rw [h'] at he; simp at he), hae⟩)))
                · have hwAct := hcl.activeOut _ z.2.active e he
                  have hinn := (hcl.outWf _ z.2.active e he).2.2.2.1
                  have hcanEq : canonNom c st crit e.target = canonNom c st crit (objProj x) := by
                    rw [objProj_canonNom x, canonNom_eq_nomCanon c hcl hwAct hnom, hcanon]
                    simp only [objProj, hx, rawProj]
                  have haeW : ¬ ∃ auto, RoleAutoCert c auto ∧ AnyAutoExistClosed c st crit auto e.target ρ f := by
                    rintro ⟨auto, hcert, hclW⟩
                    exact hae ⟨auto, hcert, hclW.imp (fun h1 => by unfold AutoExistClosed at h1 ⊢; rwa [← hcanEq]) (fun h2 => by unfold TreeAutoExistClosed at h2 ⊢; rwa [← hcanEq])⟩
                  have hkW := hcl.tboxExist e.target hwAct k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inr (.inr ⟨haff, .inr (.inl fun h => by rw [h] at hinn; simp at hinn), haeW⟩)))
                  have hsp := nomCanon_spec c hcl hwAct hnom
                  simp only [objProj, hx, rawProj, ← hcanon]
                  exact hkW.congr hsp.2.2
              · obtain ⟨r₀, hraw, hsub⟩ := closedRel_of_not_affected haff hclRel
                rcases hraw with ⟨rfl, ρ₀, hρ₀, hcr⟩ | ⟨g, copy, w, hyChild, e, he, hg, _, hcr⟩ |
                  ⟨g, copy, u, hxChild, e, he, hg, _, hcr⟩ | ⟨rnom, hyNom, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
                  ⟨rnom, hxNom, e, he, ⟨hnom, hcanon⟩, hcr⟩
                · have hsup := superRoles_of_roleSubStar c hcore.canon
                    (hcl.loopsWf _ x.2.active ρ₀ hρ₀) hρlt (hcr.symm ▸ hsub)
                  exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inl ⟨ρ₀, hρ₀, hsup, hfMem⟩)
                · have ht := rawRel_child_target_eq hyChild he hg
                  have hwf := hcl.outWf _ x.2.active e he
                  have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt (hcr.symm ▸ hsub)
                  exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inl ⟨e, he, hsup, ht.symm ▸ hfMem⟩))
                · have ht := rawRel_child_target_eq (x := y) (y := x) hxChild he hg
                  have hwf := hcl.outWf _ y.2.active e he
                  have hinn := hwf.2.2.2.1; rw [ht] at hinn
                  have hinv := c.index_inverse_sound hwf.2.1
                  have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
                    have h2 := hinv.2
                    change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
                    rw [h2, hcr, flipRole_flip]
                  have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρlt (hinvRole.symm ▸ hsub)
                  exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inr (.inl ⟨⟨e.role, objProj y, hinn, hsup, hfMem⟩, hae⟩)))
                · have hwf := hcl.outWf _ x.2.active e he
                  have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt (hcr.symm ▸ hsub)
                  have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnom
                  have hfT : f ∈ st.labels.getD e.target {} := by
                    simp only [objProj, hyNom, rawProj, ← hcanon] at hfMem
                    exact (hsp.2.2 f).mpr hfMem
                  exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inl ⟨e, he, hsup, hfT⟩))
                · have hwAct := hcl.activeOut _ y.2.active e he
                  have hwf := hcl.outWf _ y.2.active e he
                  have hinv := c.index_inverse_sound hwf.2.1
                  have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
                    have h2 := hinv.2
                    change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
                    rw [h2, hcr, flipRole_flip]
                  have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρlt (hinvRole.symm ▸ hsub)
                  have hcanEq : canonNom c st crit e.target = canonNom c st crit (objProj x) := by
                    rw [objProj_canonNom x, canonNom_eq_nomCanon c hcl hwAct hnom, hcanon]
                    simp only [objProj, hxNom, rawProj]
                  have haeW : ¬ ∃ auto, RoleAutoCert c auto ∧ AnyAutoExistClosed c st crit auto e.target ρ f := by
                    rintro ⟨auto, hcert, hclW⟩
                    exact hae ⟨auto, hcert, hclW.imp (fun h1 => by unfold AutoExistClosed at h1 ⊢; rwa [← hcanEq]) (fun h2 => by unfold TreeAutoExistClosed at h2 ⊢; rwa [← hcanEq])⟩
                  have hkW := hcl.tboxExist e.target hwAct k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inr (.inl ⟨⟨e.role, objProj y, hwf.2.2.2.1, hsup, hfMem⟩, haeW⟩)))
                  have hsp := nomCanon_spec c hcl hwAct hnom
                  simp only [objProj, hxNom, rawProj, ← hcanon]
                  exact hkW.congr hsp.2.2
    | all _ _ | max _ _ _ =>
      rw [hnk] at hunsupK; simp at hunsupK
    | atom c' =>
      refine .inl ?_
      rw [hnk] at hok hndGet hunsupK
      have hck : c.concept k = c' := hckGet.trans hok
      have hcc := hcore.conceptsCore k hklt
      rw [hck] at hcc hholds
      cases c' with
      | nom a pos =>
        cases pos with
        | false => simp at hunsupK
        | true =>
          obtain ⟨r, hno, hrAct⟩ := hcl.tboxNomSeeded k hkN ⟨etb, hetbMem, hetbPos⟩ a hndGet
          have hlk : c.table.lookup (.nom a true) = some k := by
            have hlc := hcore.canon.lookupComplete k hklt
            have : c.table.concepts[k] = .nom a true := hckGet.symm.trans hck
            rwa [this] at hlc
          obtain ⟨hnomR, hindVal⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlk hno hrAct
          change x = unravelInd c st crit v₀ hcl hv₀ a at hholds
          have hxVal : x.val = .nom (nomCanon c st crit r hcl hrAct hnomR) :=
            (congrArg Subtype.val hholds).trans hindVal
          have hkR : k ∈ st.labels.getD r {} := by
            have hrep := (hcl.nodeOfWf k r hno).2
            rw [← hrep]; exact hcl.repInLabels r hrAct
          have hsp := nomCanon_spec c hcl hrAct hnomR
          simp only [objProj, hxVal, rawProj]
          exact (hsp.2.2 k).mp hkR
      | self r pos =>
        cases pos with
        | false => simp at hunsupK
        | true =>
          dsimp only at hcc
          have hclRel := (holdsOriented_unravel_iff hcl hv₀ hcc.1 x x).mp hholds
          by_cases haff : AffectedRole p r
          · obtain ⟨r', z, hraw⟩ := closedRel_has_raw_step hcore hclRel
            exact False.elim (rawRel_no_incident_false
              (fun w hw _ => hcl.nonSimpleChar w hw (.inr (.inr (.inr ⟨r, true, ⟨k, hklt, hck, .inr ⟨etb, hetbMem, hetbPos⟩⟩, haff⟩))))
              hraw)
          · obtain ⟨r₀, hraw, hsub⟩ := closedRel_of_not_affected haff hclRel
            cases hlk : c.table.lookupRole r with
            | none => rw [hlk] at hcc; simp at hcc
            | some ρ =>
              have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hlk)
              have hρeq : c.role ρ = r := c.role_eq_of_getElem? (Table.lookupRole_spec hlk)
              rcases hraw with ⟨_, ρ₀, hρ₀, hcr⟩ | ⟨g, copy, w, hx, _⟩ | ⟨g, copy, u, hx, _⟩ |
                ⟨rnom, hx, e, he, ⟨hnom, hnc⟩, hcr⟩ | ⟨rnom, hx, e, he, ⟨hnom, hnc⟩, hcr⟩
              · have hsup := superRoles_of_roleSubStar c hcore.canon
                  (hcl.loopsWf _ x.2.active ρ₀ hρ₀) hρlt (hcr.symm ▸ hρeq.symm ▸ hsub)
                exact hcl.tboxSelf _ x.2.active k hkN r hndGet ρ hlk
                  (hcl.loopsUpClosed _ x.2.active ρ₀ hρ₀ ρ hsup)
              · exact False.elim (RawObj.child_ne_self x.val g copy w hx)
              · exact False.elim (RawObj.child_ne_self x.val g copy u hx)
              · have hwf := hcl.outWf _ x.2.active e he
                have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt
                  (hcr.symm ▸ hρeq.symm ▸ hsub)
                obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx
                have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e.target :=
                  hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e he) hnom).trans hnc).symm
                exact False.elim (((hcl.nomEdgeNoChar.1 _ x.2.active e he hnomX hnom hcanEq).2.2.2 r true ⟨k, hklt, hck⟩ ρ hlk).1 hsup)
              · have hwf := hcl.outWf _ x.2.active e he
                have hinv := c.index_inverse_sound hρlt
                have hinvEq : c.role (c.index.inverse.getD ρ ρ) = flipRole r := by
                  have h2 := hinv.2
                  change c.role (c.index.inverse.getD ρ ρ) = flipRole (c.role ρ) at h2
                  rw [h2, hρeq]
                have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hinv.1
                  (by rw [hcr, hinvEq]; exact hsub.flip)
                obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx
                have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e.target :=
                  hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e he) hnom).trans hnc).symm
                exact False.elim (((hcl.nomEdgeNoChar.1 _ x.2.active e he hnomX hnom hcanEq).2.2.2 r true ⟨k, hklt, hck⟩ ρ hlk).2 hsup)
      | dataSome dp dr =>
        dsimp only at hcc
        apply Classical.byContradiction
        intro hkNot
        obtain ⟨y, hyDp, hyR⟩ := hholds
        have ⟨hnt, hnb⟩ : dp ≠ topDataProperty ∧ dp ≠ bottomDataProperty := by
          unfold isCoreDataPropIRI at hcc
          simp only [Bool.and_eq_true, bne_iff_ne] at hcc
          exact hcc
        simp only [unravelInterp, hnt, hnb, ↓reduceIte] at hyDp
        obtain ⟨vVal, hyV, hvSol⟩ := hyDp
        have hne : nodeData c.table st (objProj x) ≠ [] := by
          intro hempty; simp [nodeDataSol, hempty] at hvSol
        obtain ⟨_, hsol, _⟩ := unravel_data_sol hcl hv₀ hne
        obtain ⟨L, hLmem, _, hdpSub, hrngEval⟩ := solveDataCSP_edge_origin_range hsol hvSol
        -- Refutation by the solution: the witness value lies in `dr`, so some `dp` edge does.
        have hnoRef : dataSolRefutes (c.concept k)
            ((solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] [])).getD []) = false := by
          rw [hck]
          have hneB : (nodeData c.table st (objProj x)).isEmpty = false := by
            cases h : nodeData c.table st (objProj x) with
            | nil => exact absurd h hne
            | cons _ _ => rfl
          have hsolEq : nodeDataSol c st (objProj x) =
              (solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] [])).getD [] := by
            simp only [nodeDataSol, hneB]; rfl
          rw [← hsolEq]
          cases hdr : dr.isSROIQD with
          | false => simp [dataSolRefutes, hdr]
          | true =>
            have hev : evalDataRange dr vVal = true := by
              rw [evalDataRange_iff hdr (unravelInterp c st crit v₀ hcl hv₀) vVal]
              rw [hyV] at hyR; exact hyR
            simp only [dataSolRefutes, hdr, Bool.true_and, List.all_eq_false]
            exact ⟨(dp, 0, vVal), hvSol, by simp [hev]⟩
        simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_singleton, List.mem_filterMap] at hLmem
        obtain ⟨_, rfl, d, hdMem, hdLow⟩ := hLmem
        have hlow : ∃ low, dataLower d = some low ∧ low.1 = L.dp ∧ low.2.1 = L.range := by
          cases d <;> simp [conceptToLower, dataLower] at hdLow ⊢
          · obtain rfl := hdLow; simp
          · rename_i pos; cases pos <;> simp at hdLow; obtain rfl := hdLow; simp
          · obtain rfl := hdLow; simp
        obtain ⟨⟨q, rng, cnt⟩, hdlEq, hlowDp, hlowRng⟩ := hlow
        have himp := ((hcl.dataAnteClosed _ x.2.active k hklt ⟨etb, hetbMem, hetbPos⟩
          (by rw [hck]; rfl) hkNot).resolve_right (fun h => Bool.false_ne_true (hnoRef.symm.trans h)))
          d hdMem (q, rng, cnt) hdlEq
        rw [hck] at himp
        unfold dataImplies dataImpliesWith dataSupers at himp
        dsimp only at himp hlowDp hlowRng
        rw [hlowDp] at himp
        rw [← hlowRng] at hrngEval
        have hcon : (subDataStar p.subData L.dp).contains dp = true := List.contains_iff_mem.mpr hdpSub
        simp only [hcon, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at himp
        split at himp
        · cases himp
        · cases rng with
          | oneOf ls =>
            cases ls with
            | nil => simp at himp
            | cons l rest =>
              cases rest with
              | cons _ _ => simp at himp
              | nil =>
                dsimp only at himp
                split at himp
                · rename_i hdr
                  cases hdec : decodeLiteral l with
                  | none => rw [hdec] at himp; simp at himp
                  | some v =>
                    rw [hdec] at himp; dsimp only at himp
                    split at himp
                    · split at himp <;> cases himp
                    · rename_i hneEv
                      have hvEq : vVal = v := by
                        simpa [evalDataRange, evalAtom, decodeLiteralsList, hdec] using hrngEval.symm
                      subst hvEq
                      rw [hyV] at hyR
                      exact hneEv ((evalDataRange_iff hdr (unravelInterp c st crit v₀ hcl hv₀) vVal).mpr hyR)
                · cases himp
          | _ => cases himp
      | dataValue dp lit pos =>
        cases pos with
        | false => simp at hunsupK
        | true =>
          dsimp only at hcc
          apply Classical.byContradiction
          intro hkNot
          have ⟨hnt, hnb⟩ : dp ≠ topDataProperty ∧ dp ≠ bottomDataProperty := by
            unfold isCoreDataPropIRI at hcc
            simp only [Bool.and_eq_true, bne_iff_ne] at hcc
            exact hcc
          simp only [holds, unravelInterp, hnt, hnb, ↓reduceIte] at hholds
          obtain ⟨vVal, hvLit, hvSol⟩ := hholds
          have hne : nodeData c.table st (objProj x) ≠ [] := by
            intro hempty; simp [nodeDataSol, hempty] at hvSol
          obtain ⟨_, hsol, _⟩ := unravel_data_sol hcl hv₀ hne
          obtain ⟨L, hLmem, _, hdpSub, hrngEval⟩ := solveDataCSP_edge_origin_range hsol hvSol
          simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_singleton, List.mem_filterMap] at hLmem
          obtain ⟨_, rfl, d, hdMem, hdLow⟩ := hLmem
          have hlow : ∃ low, dataLower d = some low ∧ low.1 = L.dp ∧ low.2.1 = L.range := by
            cases d <;> simp [conceptToLower, dataLower] at hdLow ⊢ <;>
              first
              | (obtain rfl := hdLow; simp)
              | (rename_i pos; cases pos <;> simp at hdLow ⊢; obtain rfl := hdLow; simp)
          obtain ⟨⟨q, rng, cnt⟩, hdlEq, hlowDp, hlowRng⟩ := hlow
          rcases hcl.dataAnteClosed _ x.2.active k hklt ⟨etb, hetbMem, hetbPos⟩
            (by rw [hck]; rfl) hkNot with hallLow | hsr
          rotate_left
          · rw [hck] at hsr
            have hneB : (nodeData c.table st (objProj x)).isEmpty = false := by
              cases h : nodeData c.table st (objProj x) with
              | nil => exact absurd h hne
              | cons _ _ => rfl
            have hsolEq : nodeDataSol c st (objProj x) =
                (solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] [])).getD [] := by
              simp only [nodeDataSol, hneB]; rfl
            rw [hsolEq] at hvSol
            have hdec : decodeLiteral lit = some vVal := by
              first | exact hvLit | exact hvLit.symm
            simp only [dataSolRefutes, hdec, Bool.not_eq_true'] at hsr
            exact Bool.false_ne_true (hsr.symm.trans (List.contains_iff_mem.mpr hvSol))
          have himp := hallLow d hdMem (q, rng, cnt) hdlEq
          rw [hck] at himp
          unfold dataImplies dataImpliesWith dataSupers at himp
          dsimp only at himp hlowDp hlowRng
          rw [hlowDp] at himp
          rw [← hlowRng] at hrngEval
          have hcon : (subDataStar p.subData L.dp).contains dp = true := List.contains_iff_mem.mpr hdpSub
          simp only [hcon, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at himp
          split at himp
          · cases himp
          · split at himp
            · rename_i l'
              split at himp
              · rename_i v' v hv' hv
                split at himp
                · cases himp
                · rename_i hne'
                  apply hne'
                  have h1 : vVal = v' := by
                    simpa [evalDataRange, evalAtom, decodeLiteralsList, hv'] using hrngEval.symm
                  have h2 : vVal = v := by
                    have := hvLit
                    simp only [hv, Option.some.injEq] at this
                    exact this.symm
                  rw [← h1, h2]
              · cases himp
            · cases himp
      | dataMin n dp dr =>
        cases n with
        | zero => simp at hunsupK
        | succ m' =>
          dsimp only at hcc
          apply Classical.byContradiction
          intro hkNot
          obtain ⟨ys, hylen, hynd, hyq⟩ := hholds
          cases ys with
          | nil => simp at hylen
          | cons y ysTail =>
            obtain ⟨hyDp, hyR⟩ := hyq y (List.mem_cons_self ..)
            have ⟨hnt, hnb⟩ : dp ≠ topDataProperty ∧ dp ≠ bottomDataProperty := by
              unfold isCoreDataPropIRI at hcc
              simp only [Bool.and_eq_true, bne_iff_ne] at hcc
              exact hcc
            simp only [unravelInterp, hnt, hnb, ↓reduceIte] at hyDp
            obtain ⟨vVal, hyV, hvSol⟩ := hyDp
            have hne : nodeData c.table st (objProj x) ≠ [] := by
              intro hempty; simp [nodeDataSol, hempty] at hvSol
            obtain ⟨_, hsol, _⟩ := unravel_data_sol hcl hv₀ hne
            obtain ⟨L, hLmem, _, hdpSub, hrngEval⟩ := solveDataCSP_edge_origin_range hsol hvSol
            have hnoRef : dataSolRefutes (c.concept k)
                ((solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] [])).getD []) = false := by
              rw [hck]
              have hneB : (nodeData c.table st (objProj x)).isEmpty = false := by
                cases h : nodeData c.table st (objProj x) with
                | nil => exact absurd h hne
                | cons _ _ => rfl
              have hsolEq : nodeDataSol c st (objProj x) =
                  (solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] [])).getD [] := by
                simp only [nodeDataSol, hneB]; rfl
              rw [← hsolEq]
              cases hdr : dr.isSROIQD with
              | false => simp [dataSolRefutes, hdr]
              | true =>
                simp only [dataSolRefutes, hdr, Bool.true_and, decide_eq_false_iff_not, Nat.not_lt]
                let filt := (nodeDataSol c st (objProj x)).filter fun e =>
                  e.1 == dp && e.2.1 == 0 && evalDataRange dr e.2.2
                have hsub : ∀ z ∈ (y :: ysTail), z ∈ filt.map (fun e => some e.2.2) := by
                  intro z hz
                  obtain ⟨hzDp, hzR⟩ := hyq z hz
                  simp only [unravelInterp, hnt, hnb, ↓reduceIte] at hzDp
                  obtain ⟨vZ, hzEq, hvZSol⟩ := hzDp
                  have hevZ : evalDataRange dr vZ = true := by
                    rw [evalDataRange_iff hdr (unravelInterp c st crit v₀ hcl hv₀) vZ]
                    rw [hzEq] at hzR; exact hzR
                  refine List.mem_map.mpr ⟨(dp, 0, vZ), ?_, hzEq.symm⟩
                  exact List.mem_filter.mpr ⟨hvZSol, by simp [hevZ]⟩
                have hle := hynd.length_le_of_subset hsub
                exact Nat.le_trans (Nat.le_of_eq hylen.symm) (Nat.le_trans hle (Nat.le_of_eq (List.length_map ..)))
            simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_singleton, List.mem_filterMap] at hLmem
            obtain ⟨_, rfl, d, hdMem, hdLow⟩ := hLmem
            have hlow : ∃ low, dataLower d = some low ∧ low.1 = L.dp ∧ low.2.1 = L.range := by
              cases d <;> simp [conceptToLower, dataLower] at hdLow ⊢
              · obtain rfl := hdLow; simp
              · rename_i pos; cases pos <;> simp at hdLow; obtain rfl := hdLow; simp
              · obtain rfl := hdLow; simp
            obtain ⟨⟨q, rng, cnt⟩, hdlEq, hlowDp, hlowRng⟩ := hlow
            have himp := ((hcl.dataAnteClosed _ x.2.active k hklt ⟨etb, hetbMem, hetbPos⟩
              (by rw [hck]; rfl) hkNot).resolve_right (fun h => Bool.false_ne_true (hnoRef.symm.trans h)))
              d hdMem (q, rng, cnt) hdlEq
            rw [hck] at himp
            unfold dataImplies dataImpliesWith dataSupers at himp
            dsimp only at himp hlowDp hlowRng
            rw [hlowDp] at himp
            rw [← hlowRng] at hrngEval
            have hcon : (subDataStar p.subData L.dp).contains dp = true := List.contains_iff_mem.mpr hdpSub
            simp only [hcon, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at himp
            split at himp
            · cases himp
            · cases rng with
              | oneOf ls =>
                cases ls with
                | nil => simp at himp
                | cons l rest =>
                  cases rest with
                  | cons _ _ => simp at himp
                  | nil =>
                    dsimp only at himp
                    split at himp
                    · rename_i hdr
                      cases hdec : decodeLiteral l with
                      | none => rw [hdec] at himp; simp at himp
                      | some v =>
                        rw [hdec] at himp; dsimp only at himp
                        split at himp
                        · split at himp <;> cases himp
                        · rename_i hneEv
                          have hvEq : vVal = v := by
                            simpa [evalDataRange, evalAtom, decodeLiteralsList, hdec] using hrngEval.symm
                          subst hvEq
                          rw [hyV] at hyR
                          exact hneEv ((evalDataRange_iff hdr (unravelInterp c st crit v₀ hcl hv₀) vVal).mpr hyR)
                    · cases himp
              | _ => cases himp
      | top | bottom | lit _ _ | conj _ _ | disj _ _ | some _ _ | all _ _ | min _ _ _ | max _ _ _
      | dataAll _ _ | dataMax _ _ =>
        simp at hunsupK

/-! #### `aboxSeeds` completeness helpers -/

theorem id_bind_const' {α β : Type} {x : Id α} {f : α → Id β} {P : β → Prop}
    (hf : ∀ a, P (f a).run) : P (x >>= f).run :=
  hf x.run

private theorem forIn_list_collect {α β γ : Type} (xs : List α) (init : β)
    (body : α → β → Id (ForInStep β)) (get : β → List γ) (g : α → γ)
    (hstep : ∀ a s, (∃ s', (body a s).run = .yield s' ∧
      (∀ z ∈ get s, z ∈ get s') ∧ g a ∈ get s')) :
    (∀ z ∈ get init, z ∈ get (forIn (m := Id) xs init body).run) ∧
    (∀ a ∈ xs, g a ∈ get (forIn (m := Id) xs init body).run) := by
  induction xs generalizing init with
  | nil => exact ⟨fun _ h => h, fun _ h => by simp at h⟩
  | cons a rest ih =>
    obtain ⟨s', hs', hmono, hga⟩ := hstep a init
    have hfor : (forIn (m := Id) (a :: rest) init body).run =
        (forIn (m := Id) rest s' body).run := by
      simp only [forIn, List.forIn'_cons, Bind.bind, Id.run] at hs' ⊢
      rw [hs']
    rw [hfor]
    have hrec := ih s'
    refine ⟨fun z hz => hrec.1 z (hmono z hz), fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | htl
    · exact hrec.1 (g b) hga
    · exact hrec.2 b htl

private theorem forIn_list_collect_goal {α β γ : Type} (xs : List α) (init : β)
    (body : α → β → Id (ForInStep β)) (get : β → List γ) (g : α → γ)
    (P : β → Prop)
    (hstep : ∀ a s, ∃ s', (body a s).run = .yield s' ∧
      (∀ z ∈ get s, z ∈ get s') ∧ g a ∈ get s')
    (hgoal : ∀ res, (∀ z ∈ get init, z ∈ get res) → (∀ a ∈ xs, g a ∈ get res) → P res) :
    P (forIn (m := Id) xs init body).run :=
  let h := forIn_list_collect xs init body get g hstep
  hgoal _ h.1 h.2

private theorem aboxSeeds_labels_complete (p : Problem) :
    (∀ ac ∈ p.classAssertions, ac ∈ (aboxSeeds p).labels) ∧
    (∀ rab ∈ p.objAssertions, (rab.2.1, .some (rab.1, false) (.nom rab.2.2 true)) ∈ (aboxSeeds p).labels) ∧
    (∀ ab ∈ p.sameInds, (ab.1, .nom ab.2 true) ∈ (aboxSeeds p).labels) ∧
    (∀ dal ∈ p.dataAssertions, (dal.2.1, .dataValue dal.1 dal.2.2 true) ∈ (aboxSeeds p).labels) ∧
    (∀ dal ∈ p.negDataAssertions, (dal.2.1, .dataValue dal.1 dal.2.2 false) ∈ (aboxSeeds p).labels) := by
  let Q (res : ABoxSeeds) : Prop :=
    (∀ ac ∈ p.classAssertions, ac ∈ res.labels) ∧
    (∀ rab ∈ p.objAssertions, (rab.2.1, .some (rab.1, false) (.nom rab.2.2 true)) ∈ res.labels) ∧
    (∀ ab ∈ p.sameInds, (ab.1, .nom ab.2 true) ∈ res.labels) ∧
    (∀ dal ∈ p.dataAssertions, (dal.2.1, .dataValue dal.1 dal.2.2 true) ∈ res.labels) ∧
    (∀ dal ∈ p.negDataAssertions, (dal.2.1, .dataValue dal.1 dal.2.2 false) ∈ res.labels)
  show Q (aboxSeeds p)
  unfold aboxSeeds
  dsimp only
  let P1 (s : Array Individual × Std.HashSet Individual × List (Individual × Concept)) : Prop :=
    ∀ ac ∈ p.classAssertions, ac ∈ s.2.2
  let P2 (s : Array Individual × Std.HashSet Individual × List (Individual × Concept)) : Prop :=
    P1 s ∧ ∀ rab ∈ p.objAssertions, (rab.2.1, .some (rab.1, false) (.nom rab.2.2 true)) ∈ s.2.2
  let P4 (s : Array Individual × Std.HashSet Individual × List (Individual × Concept)) : Prop :=
    P2 s ∧ ∀ ab ∈ p.sameInds, (ab.1, .nom ab.2 true) ∈ s.2.2
  let P6 (s : Array Individual × Std.HashSet Individual × List (Individual × Concept)) : Prop :=
    P4 s ∧ ∀ dal ∈ p.dataAssertions, (dal.2.1, .dataValue dal.1 dal.2.2 true) ∈ s.2.2
  let P7 (s : Array Individual × Std.HashSet Individual × List (Individual × Concept)) : Prop :=
    P6 s ∧ ∀ dal ∈ p.negDataAssertions, (dal.2.1, .dataValue dal.1 dal.2.2 false) ∈ s.2.2
  refine id_bind_inv P1 Q ?_ ?_
  · exact forIn_list_collect_goal (get := fun s => s.2.2) (g := fun ac => ac) (P := P1) _ _ _
      (fun ac s => ⟨_, rfl, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self ..⟩)
      (fun _ _ hall => hall)
  · intro s1 hs1
    refine id_bind_inv P2 Q ?_ ?_
    · exact forIn_list_collect_goal (get := fun s => s.2.2)
        (g := fun rab => (rab.2.1, .some (rab.1, false) (.nom rab.2.2 true))) (P := P2) _ _ _
        (fun rab s => ⟨_, rfl, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self ..⟩)
        (fun _ hmono hall => ⟨fun ac hac => hmono ac (hs1 ac hac), hall⟩)
    · intro s2 hs2
      refine id_bind_const' (P := Q) fun x1 => ?_
      refine id_bind_inv P4 Q ?_ ?_
      · exact forIn_list_collect_goal (get := fun s => s.2.2)
          (g := fun ab => (ab.1, .nom ab.2 true)) (P := P4) _ _ _
          (fun ab s => ⟨_, rfl, fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), List.mem_cons_self ..⟩)
          (fun _ hmono hall => ⟨⟨fun ac hac => hmono ac (hs2.1 ac hac), fun rab hrab => hmono _ (hs2.2 rab hrab)⟩, hall⟩)
      · intro s4 hs4
        refine id_bind_const' (P := Q) fun x2 => ?_
        refine id_bind_inv P6 Q ?_ ?_
        · exact forIn_list_collect_goal (get := fun s => s.2.2)
            (g := fun dal => (dal.2.1, .dataValue dal.1 dal.2.2 true)) (P := P6) _ _ _
            (fun dal s => ⟨_, rfl, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self ..⟩)
            (fun _ hmono hall => ⟨⟨⟨fun ac hac => hmono ac (hs4.1.1 ac hac), fun rab hrab => hmono _ (hs4.1.2 rab hrab)⟩,
              fun ab hab => hmono _ (hs4.2 ab hab)⟩, hall⟩)
        · intro s6 hs6
          refine id_bind_inv P7 Q ?_ ?_
          · exact forIn_list_collect_goal (get := fun s => s.2.2)
              (g := fun dal => (dal.2.1, .dataValue dal.1 dal.2.2 false)) (P := P7) _ _ _
              (fun dal s => ⟨_, rfl, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self ..⟩)
              (fun _ hmono hall => ⟨⟨⟨⟨fun ac hac => hmono ac (hs6.1.1.1 ac hac), fun rab hrab => hmono _ (hs6.1.1.2 rab hrab)⟩,
                fun ab hab => hmono _ (hs6.1.2 ab hab)⟩, fun dal hdal => hmono _ (hs6.2 dal hdal)⟩, hall⟩)
          · intro s7 hs7
            simp only [Id.run_pure, Q]
            exact ⟨fun ac hac => List.mem_reverse.mpr (hs7.1.1.1.1 ac hac),
                   fun rab hrab => List.mem_reverse.mpr (hs7.1.1.1.2 rab hrab),
                   fun ab hab => List.mem_reverse.mpr (hs7.1.1.2 ab hab),
                   fun dal hdal => List.mem_reverse.mpr (hs7.1.2 dal hdal),
                   fun dal hdal => List.mem_reverse.mpr (hs7.2 dal hdal)⟩

private theorem unravel_holds_aboxLabel {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hcore : CoreProblem c) (hv₀ : ActiveNode st crit v₀)
    (hroot : RootSomeOk c st crit v₀)
    {a : Individual} {cpt : Concept} (hmem : (a, cpt) ∈ (aboxSeeds p).labels) :
    holds (unravelInterp c st crit v₀ hcl hv₀) (unravelInd c st crit v₀ hcl hv₀ a) cpt := by
  obtain ⟨j, v, l, hlkA, hnoA, hvAct, hlkC, hlMem⟩ := hcl.aboxLabels (a, cpt) hmem
  obtain ⟨hnomV, hindVal⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlkA hnoA hvAct
  have hsp := nomCanon_spec c hcl hvAct hnomV
  have hlInd : l ∈ st.labels.getD (objProj (unravelInd c st crit v₀ hcl hv₀ a)) {} := by
    simp only [objProj, hindVal, rawProj]
    exact (hsp.2.2 l).mp hlMem
  have hllt : l < c.table.concepts.size := Table.lt_of_getElem? (Table.lookup_spec hlkC)
  have hlEq : c.concept l = cpt := c.concept_eq_of_getElem? (Table.lookup_spec hlkC)
  rw [← hlEq]
  exact unravel_holds_label hcl hcore hv₀ hroot l hllt _ hlInd

private theorem nomCanon_is_nodeOf {c : CoreTBox p} {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v : Nat} (hv : ActiveNode st crit v) (hnom : hasPosNom c st v) :
    ∃ jc : Nat, st.nodeOf[jc]? = some (nomCanon c st crit v hcl hv hnom) := by
  have hspec := minNat_spec (nomCanon_exists c hcl hv hnom)
  obtain ⟨jc, _, _, _, hno, _⟩ := hspec
  exact ⟨jc, hno⟩

/-- **Unravelling Lemma (JAIR 54, Lemma 14):** For any non-critical, non-clashed node `v₀` of a
    closed saturation graph over a core OWL 2 DL problem, `unravelInterp` is a genuine model of
    `p` that realizes every label of `v₀` at `rootObj`. -/
theorem unravel_models (c : CoreTBox p) {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hcore : CoreProblem c) (hv₀ : ActiveNode st crit v₀)
    (hroot : RootSomeOk c st crit v₀) :
    p.Models (unravelInterp c st crit v₀ hcl hv₀) := by
  have habox := aboxSeeds_labels_complete p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- tbox
    intro q hq x hx
    obtain ⟨e, heMem, h1, h2⟩ := c.tboxComplete q hq
    have h1lt : e.1 < c.table.concepts.size := Table.lt_of_getElem? h1
    have h1N : e.1 < c.table.nodes.size := c.wf.size ▸ h1lt
    have h2lt : e.2 < c.table.concepts.size := Table.lt_of_getElem? h2
    have he1 : c.concept e.1 = q.sub := c.concept_eq_of_getElem? h1
    have he2 : c.concept e.2 = q.sup := c.concept_eq_of_getElem? h2
    by_cases hsup : e.2 ∈ st.labels.getD (objProj x) {}
    · exact he2 ▸ unravel_holds_label hcl hcore hv₀ hroot e.2 h2lt x hsup
    exfalso
    rcases hcl.tboxAnteHandled _ x.2.active e heMem with hposE | hsupMem | href
    · have hunsE : isUnsupportedAntecedent c.table (e.1 + 1) e.1 = false :=
        isUnsupportedAntecedent_sub c.wf h1N h1N (by omega) (.refl e.1) hposE
      rcases unravel_pos_ante hcl hcore hv₀ e.1 h1lt hunsE ⟨e, heMem, .refl _⟩ x (he1.symm ▸ hx) with hmem | hall
      · exact hsup (hcl.tboxTold _ x.2.active e heMem hmem)
      · exact hsup (hall.2 e heMem rfl)
    · exact hsup hsupMem
    · have hrefFalse : ∀ k, ConjRefuted c st (objProj x) k →
          PosSubterm c.table e.1 k →
          ¬ holds (unravelInterp c st crit v₀ hcl hv₀) x (c.concept k) := by
        intro k hk
        induction hk with
        | @posAbsent k hklt huns hnot =>
          intro hps hkh
          rcases unravel_pos_ante hcl hcore hv₀ k hklt huns ⟨e, heMem, hps⟩ x hkh with hmem | hall
          · exact hnot hmem
          · exact hsup (hall.2 e heMem (hall.1 e heMem hps))
        | @dualPresent k nk hnklt hdual hnkMem =>
          intro _ hkh
          have hholdsNk := unravel_holds_label hcl hcore hv₀ hroot nk hnklt x hnkMem
          rw [hdual] at hholdsNk
          exact (holds_dual (unravelInterp c st crit v₀ hcl hv₀) x (c.concept k)).mp hholdsNk hkh
        | @conjL k l r hkN hnd _ ih =>
          intro hps hkh
          have hget : c.table.nodes[k]? = some (.conj l r) := by
            have h1' := Array.getElem?_eq_getElem hkN
            have h2' : c.table.nodes.getD k .top = c.table.nodes[k] := by simp [Array.getD_eq_getD_getElem?, h1']
            exact h1'.trans (congrArg some (h2'.symm.trans hnd))
          rw [c.concept_of_node_conj hget] at hkh
          exact ih (hps.trans (.conjL hnd (.refl l))) hkh.1
        | @conjR k l r hkN hnd _ ih =>
          intro hps hkh
          have hget : c.table.nodes[k]? = some (.conj l r) := by
            have h1' := Array.getElem?_eq_getElem hkN
            have h2' : c.table.nodes.getD k .top = c.table.nodes[k] := by simp [Array.getD_eq_getD_getElem?, h1']
            exact h1'.trans (congrArg some (h2'.symm.trans hnd))
          rw [c.concept_of_node_conj hget] at hkh
          exact ih (hps.trans (.conjR hnd (.refl r))) hkh.2
      exact hrefFalse e.1 href (.refl e.1) (he1.symm ▸ hx)
  · -- rules
    intro rs hrs x y hxy
    have ⟨hc1, hc2⟩ := hcore.rulesCore rs hrs
    exact (holdsOriented_unravel_iff hcl hv₀ hc2 x y).mpr
      (.rule hrs ((holdsOriented_unravel_iff hcl hv₀ hc1 x y).mp hxy))
  · -- chains
    intro ch hch x y hpath
    have ⟨hcHead, hcBody⟩ := hcore.chainsCore ch hch
    have hrelPath : ∀ (w : List Sabrina.ALC.OrientedRole) (u v : UnravelObj c st crit v₀ hcl),
        (∀ r ∈ w, isCoreObjPropIRI r.1 = true) →
        objPath (unravelInterp c st crit v₀ hcl hv₀) w u v →
        relPath (ClosedRel c st crit v₀ hcl) w u v := by
      intro w
      induction w with
      | nil => intro _ _ _ h; exact h
      | cons r rs ihw =>
        intro u v hcw ⟨z, hz, hrest⟩
        exact ⟨z, (holdsOriented_unravel_iff hcl hv₀ (hcw r (List.mem_cons_self ..)) u z).mp hz,
          ihw z v (fun r' hr' => hcw r' (List.mem_cons_of_mem _ hr')) hrest⟩
    exact (holdsOriented_unravel_iff hcl hv₀ hcHead x y).mpr
      (.chain hch (hrelPath ch.body x y hcBody hpath))
  · -- reflexive
    intro r hr x
    exact (holdsOriented_unravel_iff hcl hv₀ (hcore.charsCore.1 r hr).1 x x).mpr
      (unravel_reflexive hcore hr x)
  · -- irreflexive
    intro r hr x hxx
    exact unravel_irreflexive hcore hr x
      ((holdsOriented_unravel_iff hcl hv₀ (hcore.charsCore.2.1 r hr).1 x x).mp hxx)
  · -- asymmetric
    intro r hr x y hxy hyx
    have hc := (hcore.charsCore.2.2.1 r hr).1
    exact unravel_asymmetric hcore hr x y
      ⟨(holdsOriented_unravel_iff hcl hv₀ hc x y).mp hxy,
       (holdsOriented_unravel_iff hcl hv₀ hc y x).mp hyx⟩
  · -- disjoint
    intro rs hrs x y ⟨h1, h2⟩
    have ⟨hc1, hc2, _, _⟩ := hcore.charsCore.2.2.2 rs hrs
    exact unravel_disjoint hcore hrs x y
      ⟨(holdsOriented_unravel_iff hcl hv₀ hc1 x y).mp h1,
       (holdsOriented_unravel_iff hcl hv₀ hc2 x y).mp h2⟩
  · -- subData
    intro rs hrs x y hxy
    have ⟨hc1, hc2⟩ := hcore.dataCore.1 rs hrs
    by_cases hne : nodeData c.table st (objProj x) = []
    · have ⟨hnt, hnb⟩ : rs.1 ≠ topDataProperty ∧ rs.1 ≠ bottomDataProperty := by
        unfold isCoreDataPropIRI at hc1; simp only [Bool.and_eq_true, bne_iff_ne] at hc1; exact hc1
      simp [unravelInterp, hnt, hnb, nodeDataSol, hne] at hxy
    · obtain ⟨_, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
      exact (hdpIff rs.2 hc2 y).mpr
        (solEdge_subData hsol (unravelInterp c st crit v₀ hcl hv₀) hrs 0 y ((hdpIff rs.1 hc1 y).mp hxy))
  · -- disjointData
    intro rs hrs x y ⟨h1, h2⟩
    have ⟨hc1, hc2⟩ := hcore.dataCore.2.1 rs hrs
    by_cases hne : nodeData c.table st (objProj x) = []
    · have ⟨hnt, hnb⟩ : rs.1 ≠ topDataProperty ∧ rs.1 ≠ bottomDataProperty := by
        unfold isCoreDataPropIRI at hc1; simp only [Bool.and_eq_true, bne_iff_ne] at hc1; exact hc1
      simp [unravelInterp, hnt, hnb, nodeDataSol, hne] at h1
    · obtain ⟨_, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
      exact solEdge_disjointData hsol (unravelInterp c st crit v₀ hcl hv₀) hrs 0 y
        ⟨(hdpIff rs.1 hc1 y).mp h1, (hdpIff rs.2 hc2 y).mp h2⟩
  · -- funcData
    intro r hr x y z hy hz
    have hc := hcore.dataCore.2.2.1 r hr
    by_cases hne : nodeData c.table st (objProj x) = []
    · have ⟨hnt, hnb⟩ : r ≠ topDataProperty ∧ r ≠ bottomDataProperty := by
        unfold isCoreDataPropIRI at hc; simp only [Bool.and_eq_true, bne_iff_ne] at hc; exact hc
      simp [unravelInterp, hnt, hnb, nodeDataSol, hne] at hy
    · obtain ⟨_, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
      exact solEdge_funcData hsol (unravelInterp c st crit v₀ hcl hv₀) (List.mem_cons_self ..) hr
        y z ((hdpIff r hc y).mp hy) ((hdpIff r hc z).mp hz)
  · -- dataRanges
    intro rd hrd x y hy
    have ⟨hc, hdOk⟩ := hcore.dataCore.2.2.2 rd hrd
    by_cases hne : nodeData c.table st (objProj x) = []
    · have ⟨hnt, hnb⟩ : rd.1 ≠ topDataProperty ∧ rd.1 ≠ bottomDataProperty := by
        unfold isCoreDataPropIRI at hc; simp only [Bool.and_eq_true, bne_iff_ne] at hc; exact hc
      simp [unravelInterp, hnt, hnb, nodeDataSol, hne] at hy
    · obtain ⟨_, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
      exact solEdge_dataRanges hsol (unravelInterp c st crit v₀ hcl hv₀) (List.mem_cons_self ..)
        hrd hdOk y ((hdpIff rd.1 hc y).mp hy)
  · -- keys
    intro k hk x y hxCls hyCls hxNamed hyNamed hobj hdata
    apply Classical.byContradiction
    intro hne
    have hnamedShape : ∀ z : UnravelObj c st crit v₀ hcl,
        (unravelInterp c st crit v₀ hcl hv₀).named z →
        z.val = .root ∨ ∃ r, z.val = .nom r := by
      intro z ⟨a, ha⟩
      subst ha
      unfold unravelInd
      split
      · exact .inr ⟨_, rfl⟩
      · unfold rootObj
        split
        · exact .inr ⟨_, rfl⟩
        · exact .inl rfl
    have huv : objProj x ≠ objProj y := by
      intro heq
      apply hne
      rcases hnamedShape x hxNamed with hxR | ⟨rx, hxN⟩ <;>
        rcases hnamedShape y hyNamed with hyR | ⟨ry, hyN⟩
      · exact Subtype.ext (hxR.trans hyR.symm)
      · exfalso
        have hnoNom : ¬ hasPosNom c st (objProj x) := by
          rcases x with ⟨xr, hxV⟩; dsimp only at hxR; subst hxR
          cases hxV with | root _ h => exact h
        have hnomY : hasPosNom c st (objProj y) := by
          rcases y with ⟨yr, hyV⟩; dsimp only at hyN; subst hyN
          cases hyV with | nom _ _ h _ => exact h
        exact hnoNom (heq ▸ hnomY)
      · exfalso
        have hnoNom : ¬ hasPosNom c st (objProj y) := by
          rcases y with ⟨yr, hyV⟩; dsimp only at hyR; subst hyR
          cases hyV with | root _ h => exact h
        have hnomX : hasPosNom c st (objProj x) := by
          rcases x with ⟨xr, hxV⟩; dsimp only at hxN; subst hxN
          cases hxV with | nom _ _ h _ => exact h
        exact hnoNom (heq.symm ▸ hnomX)
      · have hreq : rx = ry := by simpa [objProj, hxN, hyN, rawProj] using heq
        exact Subtype.ext (by rw [hxN, hyN, hreq])
    rcases hcl.keysClosed k hk (objProj x) (objProj y) x.2.active y.2.active huv with
      ⟨nd, hndMem, hndEq⟩ | ⟨nd, hndMem, hndEq⟩ | ⟨dp, hdpMem, hdisj⟩ | ⟨r, hrMem, hna, ρ, hlkR, hnoR⟩
    · have hndlt := hcl.labelInBounds _ x.2.active nd hndMem
      have hholds := hndEq ▸ unravel_holds_label hcl hcore hv₀ hroot nd hndlt x hndMem
      exact (holds_dual (unravelInterp c st crit v₀ hcl hv₀) x k.cls).mp hholds hxCls
    · have hndlt := hcl.labelInBounds _ y.2.active nd hndMem
      have hholds := hndEq ▸ unravel_holds_label hcl hcore hv₀ hroot nd hndlt y hndMem
      exact (holds_dual (unravelInterp c st crit v₀ hcl hv₀) y k.cls).mp hholds hyCls
    · obtain ⟨z, hzx, hzy⟩ := hdata dp hdpMem
      have hcDp := (hcore.keysCore k hk).2 dp hdpMem
      have ⟨hnt, hnb⟩ : dp ≠ topDataProperty ∧ dp ≠ bottomDataProperty := by
        unfold isCoreDataPropIRI at hcDp; simp only [Bool.and_eq_true, bne_iff_ne] at hcDp; exact hcDp
      simp only [unravelInterp, hnt, hnb, ↓reduceIte] at hzx hzy
      obtain ⟨v₁, rfl, hv₁⟩ := hzx
      obtain ⟨v₂, heq, hv₂⟩ := hzy
      have hvEq : v₁ = v₂ := Option.some.inj heq
      exact hdisj v₁ ⟨hv₁, hvEq ▸ hv₂⟩
    · obtain ⟨z, _, hxz, _⟩ := hobj r hrMem
      have hcR := (hcore.keysCore k hk).1 r hrMem
      have hclR := (holdsOriented_unravel_iff hcl hv₀ hcR x z).mp hxz
      obtain ⟨r₀, hraw, hsub⟩ := closedRel_of_not_affected hna hclR
      have hρSpec := Table.lookupRole_spec hlkR
      have hρlt := Table.lt_of_getElem? hρSpec
      have hρEq := c.role_eq_of_getElem? hρSpec
      rcases hraw with ⟨_, ρ₀, hρ₀, hcr⟩ | ⟨_, _, _, _, e, he, _, _, hcr⟩ |
        ⟨_, _, _, _, e, he, _, _, hcr⟩ | ⟨_, _, e, he, _, hcr⟩ | ⟨_, _, e, he, _, hcr⟩
      · have hsup := superRoles_of_roleSubStar c hcore.canon
          (hcl.loopsWf _ x.2.active ρ₀ hρ₀) hρlt (by rw [hcr, hρEq]; exact hsub)
        exact (hnoR _ x.2.active).1 (hcl.loopsUpClosed _ x.2.active ρ₀ hρ₀ ρ hsup)
      · have hwf := hcl.outWf _ x.2.active e he
        have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt (by rw [hcr, hρEq]; exact hsub)
        exact ((hnoR _ x.2.active).2 e he).1 hsup
      · have hwf := hcl.outWf _ z.2.active e he
        have hinv := c.index_inverse_sound hwf.2.1
        have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
          have h2 := hinv.2
          change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
          rw [h2, hcr, flipRole_flip]
        have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρlt (by rw [hinvRole, hρEq]; exact hsub)
        exact ((hnoR _ z.2.active).2 e he).2 hsup
      · have hwf := hcl.outWf _ x.2.active e he
        have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt (by rw [hcr, hρEq]; exact hsub)
        exact ((hnoR _ x.2.active).2 e he).1 hsup
      · have hwf := hcl.outWf _ z.2.active e he
        have hinv := c.index_inverse_sound hwf.2.1
        have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
          have h2 := hinv.2
          change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
          rw [h2, hcr, flipRole_flip]
        have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρlt (by rw [hinvRole, hρEq]; exact hsub)
        exact ((hnoR _ z.2.active).2 e he).2 hsup
  · -- classAssertions
    intro ac hac
    exact unravel_holds_aboxLabel hcl hcore hv₀ hroot (habox.1 ac hac)
  · -- objAssertions
    intro rab hrab
    have h := unravel_holds_aboxLabel hcl hcore hv₀ hroot (habox.2.1 rab hrab)
    obtain ⟨y, hrel, hyEq⟩ := h
    exact hyEq ▸ hrel
  · -- negObjAssertions
    intro rab hrab hrel
    have ⟨hna, ja, va, jb, vb, ρ, hlkA, hnoA, hvaAct, hlkB, hnoB, hvbAct, hlkR, hnoAOut, hnoBOut⟩ :=
      hcl.aboxNegObj rab hrab
    have hclRel : ClosedRel c st crit v₀ hcl (rab.1, false)
        (unravelInd c st crit v₀ hcl hv₀ rab.2.1) (unravelInd c st crit v₀ hcl hv₀ rab.2.2) :=
      (holdsOriented_unravel_iff hcl hv₀ (r := (rab.1, false))
        (hcore.aboxCore.2.1 rab hrab).1 _ _).mp hrel
    obtain ⟨r₀, hraw, hsub⟩ := closedRel_of_not_affected hna hclRel
    obtain ⟨hnomA, hindA⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlkA hnoA hvaAct
    obtain ⟨hnomB, hindB⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlkB hnoB hvbAct
    have hspA := nomCanon_spec c hcl hvaAct hnomA
    have hspB := nomCanon_spec c hcl hvbAct hnomB
    have hjaVa : ja ∈ st.labels.getD va {} := by
      have hrep := (hcl.nodeOfWf ja va hnoA).2; rw [← hrep]; exact hcl.repInLabels va hvaAct
    have hjbVb : jb ∈ st.labels.getD vb {} := by
      have hrep := (hcl.nodeOfWf jb vb hnoB).2; rw [← hrep]; exact hcl.repInLabels vb hvbAct
    have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hlkR)
    have hρeq : c.role ρ = (rab.1, false) := c.role_eq_of_getElem? (Table.lookupRole_spec hlkR)
    have ⟨jcA, hnoCA⟩ := nomCanon_is_nodeOf hcl hvaAct hnomA
    have ⟨jdB, hnoCB⟩ := nomCanon_is_nodeOf hcl hvbAct hnomB
    have hjaCA : ja ∈ st.labels.getD (nomCanon c st crit va hcl hvaAct hnomA) {} := (hspA.2.2 ja).mp hjaVa
    have hjbCB : jb ∈ st.labels.getD (nomCanon c st crit vb hcl hvbAct hnomB) {} := (hspB.2.2 jb).mp hjbVb
    rcases hraw with ⟨heqInd, ρ₀, hρ₀, hcr⟩ | ⟨_, _, _, hyC, _⟩ | ⟨_, _, _, hxC, _⟩ |
      ⟨rnomB, hyNom, e, he, ⟨hnomE, hcanonE⟩, hcr⟩ | ⟨rnomA, hxNom, e, he, ⟨hnomE, hcanonE⟩, hcr⟩
    · -- Self-loop on `ca = cb`
      have hcaEq : nomCanon c st crit va hcl hvaAct hnomA = nomCanon c st crit vb hcl hvbAct hnomB := by
        have hv : (unravelInd c st crit v₀ hcl hv₀ rab.2.1).val =
            (unravelInd c st crit v₀ hcl hv₀ rab.2.2).val := congrArg Subtype.val heqInd
        rw [hindA, hindB] at hv; injection hv
      have hρ₀' : ρ₀ ∈ st.loops.getD (nomCanon c st crit va hcl hvaAct hnomA) {} := by
        simpa [objProj, hindA, rawProj] using hρ₀
      have hsup := superRoles_of_roleSubStar c hcore.canon
        (hcl.loopsWf _ hspA.1 ρ₀ hρ₀') hρlt (hcr.symm ▸ hρeq.symm ▸ hsub)
      exact (hnoAOut jcA _ hnoCA hspA.1 hjaCA).1
        ⟨hcl.loopsUpClosed _ hspA.1 ρ₀ hρ₀' ρ hsup, hcaEq.symm ▸ hjbCB⟩
    · rw [hindB] at hyC; cases hyC
    · rw [hindA] at hxC; cases hxC
    · -- Forward nominal edge from `ca` to `cb`
      have hrnomEq : rnomB = nomCanon c st crit vb hcl hvbAct hnomB := by
        rw [hindB] at hyNom; injection hyNom with h; exact h.symm
      have he' : e ∈ (st.out.getD (nomCanon c st crit va hcl hvaAct hnomA) #[]).toList := by
        simpa [objProj, hindA, rawProj] using he
      have hwf := hcl.outWf _ hspA.1 e he'
      have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt (hcr.symm ▸ hρeq.symm ▸ hsub)
      have hspE := nomCanon_spec c hcl (hcl.activeOut _ hspA.1 e he') hnomE
      have hjbE : jb ∈ st.labels.getD e.target {} := (hspE.2.2 jb).mpr (by rw [hcanonE, hrnomEq]; exact hjbCB)
      exact (hnoAOut jcA _ hnoCA hspA.1 hjaCA).2 e he' ⟨hsup, hjbE⟩
    · -- Backward nominal edge from `cb` to `ca`
      have hrnomEq : rnomA = nomCanon c st crit va hcl hvaAct hnomA := by
        rw [hindA] at hxNom; injection hxNom with h; exact h.symm
      have he' : e ∈ (st.out.getD (nomCanon c st crit vb hcl hvbAct hnomB) #[]).toList := by
        simpa [objProj, hindB, rawProj] using he
      have hwf := hcl.outWf _ hspB.1 e he'
      have hinv := c.index_inverse_sound hρlt
      have hinvEq : c.role (c.index.inverse.getD ρ ρ) = flipRole (rab.1, false) := by
        have h2 := hinv.2
        change c.role (c.index.inverse.getD ρ ρ) = flipRole (c.role ρ) at h2
        rw [h2, hρeq]
      have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hinv.1
        (by rw [hcr, hinvEq]; exact hsub.flip)
      have hspE := nomCanon_spec c hcl (hcl.activeOut _ hspB.1 e he') hnomE
      have hjaE : ja ∈ st.labels.getD e.target {} := (hspE.2.2 ja).mpr (by rw [hcanonE, hrnomEq]; exact hjaCA)
      exact hnoBOut jdB _ hnoCB hspB.1 hjbCB e he' ⟨hsup, hjaE⟩
  · -- sameInds
    intro ab hab
    exact unravel_holds_aboxLabel hcl hcore hv₀ hroot (habox.2.2.1 ab hab)
  · -- diffInds
    intro ab hab heq
    obtain ⟨ja, va, jb, vb, hlkA, hnoA, hvaAct, hlkB, hnoB, hvbAct, hjbNotVa⟩ :=
      hcl.aboxDiffInds ab hab
    obtain ⟨hnomA, hindA⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlkA hnoA hvaAct
    obtain ⟨hnomB, hindB⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlkB hnoB hvbAct
    have hcaEq : nomCanon c st crit va hcl hvaAct hnomA = nomCanon c st crit vb hcl hvbAct hnomB := by
      have hv : (unravelInd c st crit v₀ hcl hv₀ ab.1).val =
          (unravelInd c st crit v₀ hcl hv₀ ab.2).val := congrArg Subtype.val heq
      rw [hindA, hindB] at hv; injection hv
    have hspA := nomCanon_spec c hcl hvaAct hnomA
    have hspB := nomCanon_spec c hcl hvbAct hnomB
    have hjbVb : jb ∈ st.labels.getD vb {} := by
      have hrep := (hcl.nodeOfWf jb vb hnoB).2; rw [← hrep]; exact hcl.repInLabels vb hvbAct
    have hjbVa : jb ∈ st.labels.getD va {} :=
      (hspA.2.2 jb).mpr (hcaEq ▸ (hspB.2.2 jb).mp hjbVb)
    exact hjbNotVa hjbVa
  · -- dataAssertions
    intro dal hdal
    exact unravel_holds_aboxLabel hcl hcore hv₀ hroot (habox.2.2.2.1 dal hdal)
  · -- negDataAssertions
    intro dal hdal
    exact unravel_holds_aboxLabel hcl hcore hv₀ hroot (habox.2.2.2.2 dal hdal)

/-- Exact named-class membership at `rootObj`: a core named class `A` holds at `rootObj`
    in `unravelInterp` iff `A` appears as a positive literal label of `v₀`. -/
theorem unravel_named_iff (c : CoreTBox p) {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀)
    {a : IRI} (hcoreA : isCoreClassIRI a = true) :
    (unravelInterp c st crit v₀ hcl hv₀).classes a (rootObj c st crit v₀ hcl hv₀) ↔
      ∃ j ∈ st.labels.getD v₀ {}, c.concept j = .lit a true := by
  have ⟨hnt, hnb⟩ : a ≠ thing ∧ a ≠ nothing := by
    unfold isCoreClassIRI at hcoreA
    simp only [Bool.and_eq_true, bne_iff_ne] at hcoreA
    exact hcoreA
  simp only [unravelInterp, hnt, hnb, ↓reduceIte]
  constructor
  · rintro ⟨j, hj, hcj⟩
    exact ⟨j, (rootObj_labels_iff c hcl hv₀ j).mp hj, hcj⟩
  · rintro ⟨j, hj, hcj⟩
    exact ⟨j, (rootObj_labels_iff c hcl hv₀ j).mpr hj, hcj⟩

/-- Unravelling corollary: if `v₀` is non-critical and non-clashed in a closed saturation graph,
    then its representative concept is satisfiable, and a core named class `B` subsumes `v₀`'s
    representative across all models of `p` iff `B` is in `st.labels[v₀]`. -/
theorem unravel_root_sat_and_complete (c : CoreTBox p) {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hcore : CoreProblem c) (hv₀ : ActiveNode st crit v₀)
    (hroot : RootSomeOk c st crit v₀) :
    let i := unravelInterp c st crit v₀ hcl hv₀
    let x₀ := rootObj c st crit v₀ hcl hv₀
    p.Models i ∧
    holds i x₀ (c.concept (st.rep.getD v₀ 0)) ∧
    ∀ a : IRI, isCoreClassIRI a = true →
      ((∀ (i' : Interpretation datatypeMap), p.Models i' →
          ∀ x : i'.Object, holds i' x (c.concept (st.rep.getD v₀ 0)) → i'.classes a x) →
        ∃ j ∈ st.labels.getD v₀ {}, c.concept j = .lit a true) := by
  have hm := unravel_models c hcl hcore hv₀ hroot
  have hrepMem : st.rep.getD v₀ 0 ∈ st.labels.getD v₀ {} := hcl.repInLabels v₀ hv₀
  have hreplt : st.rep.getD v₀ 0 < c.table.concepts.size := hcl.labelInBounds v₀ hv₀ _ hrepMem
  have hrepRoot : st.rep.getD v₀ 0 ∈ st.labels.getD (objProj (rootObj c st crit v₀ hcl hv₀)) {} :=
    (rootObj_labels_iff c hcl hv₀ _).mpr hrepMem
  have hholds := unravel_holds_label hcl hcore hv₀ hroot _ hreplt (rootObj c st crit v₀ hcl hv₀) hrepRoot
  refine ⟨hm, hholds, fun a hcoreA hsub => ?_⟩
  exact (unravel_named_iff c hcl hv₀ hcoreA).mp (hsub _ hm _ hholds)

end Sabrina.OWL2.SatGraph.Verification
