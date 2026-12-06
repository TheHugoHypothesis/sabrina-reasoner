import Sabrina.Kernel.SaturationCompleteness.Spec

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

/-! ### 3. Canonical nominal representatives and tree unravelling domain -/

private theorem exists_min_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k, k < n ∧ P k
    · obtain ⟨k, hkn, hk⟩ := hlt
      exact ih k hkn hk
    · refine ⟨n, hn, fun k hk => ?_⟩
      by_cases hkn : k < n
      · exact absurd ⟨k, hkn, hk⟩ hlt
      · omega

private noncomputable def minNat {P : Nat → Prop} (h : ∃ n, P n) : Nat :=
  Classical.choose (exists_min_nat h)

theorem minNat_spec {P : Nat → Prop} (h : ∃ n, P n) : P (minNat h) :=
  (Classical.choose_spec (exists_min_nat h)).1

theorem minNat_le {P : Nat → Prop} (h : ∃ n, P n) {k : Nat} (hk : P k) :
    minNat h ≤ k :=
  (Classical.choose_spec (exists_min_nat h)).2 k hk

theorem nomCanon_exists (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v : Nat} (hv : ActiveNode st crit v) (hnom : hasPosNom c st v) :
    ∃ r, ∃ j ∈ st.labels.getD v {}, j < c.table.concepts.size ∧
      (∃ a, c.concept j = .nom a true) ∧ st.nodeOf[j]? = some r ∧ ActiveNode st crit r := by
  obtain ⟨j, hj, hjlt, a, hca⟩ := hnom
  have hnd : c.table.nodes.getD j .top = .atom (.nom a true) := by
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
    have hcj : c.table.concepts[j] = .nom a true := by
      simpa [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt] using hca
    rw [hcj] at hok
    cases hn : c.table.nodes[j] <;> simp [hn] at hok
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjN, hn]; simp [hok]
    all_goals
      obtain ⟨_, _, _, _, _, heq⟩ := hok; cases heq
  obtain ⟨r, hno, hrAct, _⟩ := hcl.nomCoo v hv j hj a hnd
  exact ⟨r, j, hj, hjlt, ⟨a, hca⟩, hno, hrAct⟩

/-- Canonical representative node for an active nominal node `v`: the least active
    representative `r` of a positive nominal held at `v`. -/
noncomputable def nomCanon (c : CoreTBox p) (st : State) (crit : Array Bool) (v : Nat)
    (hcl : SatClosed c st crit) (hv : ActiveNode st crit v) (hnom : hasPosNom c st v) : Nat :=
  minNat (nomCanon_exists c hcl hv hnom)

theorem nomCanon_spec (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v : Nat} (hv : ActiveNode st crit v) (hnom : hasPosNom c st v) :
    let r := nomCanon c st crit v hcl hv hnom
    ActiveNode st crit r ∧
    hasPosNom c st r ∧
    (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}) := by
  dsimp only [nomCanon]
  have hspec := minNat_spec (nomCanon_exists c hcl hv hnom)
  obtain ⟨j, hj, hjlt, ⟨a, hca⟩, hno, hrAct⟩ := hspec
  have hnd : c.table.nodes.getD j .top = .atom (.nom a true) := by
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
    have hcj : c.table.concepts[j] = .nom a true := by
      simpa [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt] using hca
    rw [hcj] at hok
    cases hn : c.table.nodes[j] <;> simp [hn] at hok
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjN, hn]; simp [hok]
    all_goals
      obtain ⟨_, _, _, _, _, heq⟩ := hok; cases heq
  obtain ⟨r', hno', _, hlabEq⟩ := hcl.nomCoo v hv j hj a hnd
  have heq : minNat (nomCanon_exists c hcl hv hnom) = r' :=
    Option.some.inj (hno.symm.trans hno')
  rw [heq] at hrAct ⊢
  refine ⟨hrAct, ⟨j, (hlabEq j).mp hj, hjlt, a, hca⟩, hlabEq⟩

theorem nomCanon_eq_of_labels_iff (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v w : Nat}
    (hv : ActiveNode st crit v) (hw : ActiveNode st crit w)
    (hnomV : hasPosNom c st v) (hnomW : hasPosNom c st w)
    (hiff : ∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD w {}) :
    nomCanon c st crit v hcl hv hnomV = nomCanon c st crit w hcl hw hnomW := by
  unfold nomCanon
  apply Nat.le_antisymm
  · apply minNat_le
    obtain ⟨j, hj, hjlt, ha, hno, hrAct⟩ := minNat_spec (nomCanon_exists c hcl hw hnomW)
    exact ⟨j, (hiff j).mpr hj, hjlt, ha, hno, hrAct⟩
  · apply minNat_le
    obtain ⟨j, hj, hjlt, ha, hno, hrAct⟩ := minNat_spec (nomCanon_exists c hcl hv hnomV)
    exact ⟨j, (hiff j).mp hj, hjlt, ha, hno, hrAct⟩

theorem nomCanon_idem (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v : Nat}
    (hv : ActiveNode st crit v) (hnom : hasPosNom c st v) :
    let r := nomCanon c st crit v hcl hv hnom
    let hsp := nomCanon_spec c hcl hv hnom
    nomCanon c st crit r hcl hsp.1 hsp.2.1 = r := by
  exact (nomCanon_eq_of_labels_iff c hcl hv (nomCanon_spec c hcl hv hnom).1 hnom
    (nomCanon_spec c hcl hv hnom).2.1 (nomCanon_spec c hcl hv hnom).2.2).symm

/-- Predicate characterizing candidate canonical representatives `(j, r)` inspected by `canonNomStep`. -/
private def IsNomCand (c : CoreTBox p) (st : State) (crit : Array Bool) (j r : Nat) : Prop :=
  j < c.table.concepts.size ∧ (∃ a, c.concept j = .nom a true) ∧
  st.nodeOf[j]? = some r ∧ ActiveNode st crit r

private theorem canonNomStep_spec (c : CoreTBox p) {st : State} {crit : Array Bool}
    (acc : Option Nat) (j : Nat) :
    (canonNomStep c st crit acc j = acc ∧ ∀ r, ¬ IsNomCand c st crit j r) ∨
    (∃ r, IsNomCand c st crit j r ∧
      canonNomStep c st crit acc j = some (match acc with | none => r | some cur => min cur r)) := by
  unfold canonNomStep
  by_cases hj : j < c.table.concepts.size
  · simp only [hj, decide_true, ↓reduceIte]
    cases hc : c.concept j with
    | nom a pos =>
      cases pos with
      | false =>
        left; exact ⟨rfl, fun r ⟨_, ⟨a', h⟩, _, _⟩ => by rw [hc] at h; cases h⟩
      | true =>
        cases hno : st.nodeOf[j]? with
        | none =>
          left; exact ⟨rfl, fun r ⟨_, _, h, _⟩ => by rw [hno] at h; cases h⟩
        | some r =>
          by_cases hact : (decide (r < st.rep.size) && !crit.getD r false && !st.clashed.getD r false) = true
          · right
            simp only [hact, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hact
            exact ⟨r, ⟨hj, ⟨a, hc⟩, hno, hact.1.1, hact.1.2, hact.2⟩, rfl⟩
          · left
            simp only [hact, Bool.false_eq_true, ↓reduceIte]
            refine ⟨trivial, fun r' ⟨_, _, hno', hr'⟩ => ?_⟩
            have hrEq : r = r' := Option.some.inj (hno.symm.trans hno')
            subst hrEq
            apply hact
            simp [hr'.1, hr'.2.1, hr'.2.2]
    | _ =>
      left; exact ⟨rfl, fun r ⟨_, ⟨a', h⟩, _, _⟩ => by rw [hc] at h; cases h⟩
  · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
    left; exact ⟨trivial, fun r ⟨h, _, _, _⟩ => hj h⟩

private theorem foldl_canonNomStep_spec (c : CoreTBox p) {st : State} {crit : Array Bool}
    (l : List Nat) (acc : Option Nat) :
    (l.foldl (canonNomStep c st crit) acc = none →
      acc = none ∧ ∀ j ∈ l, ∀ r, ¬ IsNomCand c st crit j r) ∧
    (∀ m, l.foldl (canonNomStep c st crit) acc = some m →
      (acc = some m ∨ ∃ j ∈ l, IsNomCand c st crit j m) ∧
      (∀ x, acc = some x → m ≤ x) ∧
      (∀ j ∈ l, ∀ r, IsNomCand c st crit j r → m ≤ r)) := by
  induction l generalizing acc with
  | nil =>
    refine ⟨fun h => ⟨h, fun _ hm => by cases hm⟩, fun m h => ?_⟩
    exact ⟨.inl h, fun x hx => by rw [hx] at h; exact Nat.le_of_eq (Option.some.inj h).symm,
      fun _ hm => by cases hm⟩
  | cons j rest ih =>
    simp only [List.foldl_cons]
    rcases canonNomStep_spec c acc j with ⟨hstep, hnoc⟩ | ⟨r₀, hc₀, hstep⟩
    · rw [hstep]
      obtain ⟨hnone, hsome⟩ := ih acc
      refine ⟨fun h => ?_, fun m h => ?_⟩
      · obtain ⟨ha, hall⟩ := hnone h
        refine ⟨ha, fun j' hj' r hcand => ?_⟩
        rcases List.mem_cons.mp hj' with rfl | hmem
        · exact hnoc r hcand
        · exact hall j' hmem r hcand
      · obtain ⟨hsrc, hleAcc, hleAll⟩ := hsome m h
        refine ⟨hsrc.elim .inl (fun ⟨j', hj', hc⟩ => .inr ⟨j', List.mem_cons_of_mem _ hj', hc⟩),
          hleAcc, fun j' hj' r hcand => ?_⟩
        rcases List.mem_cons.mp hj' with rfl | hmem
        · exact absurd hcand (hnoc r)
        · exact hleAll j' hmem r hcand
    · rw [hstep]
      let acc' := match acc with | none => r₀ | some cur => min cur r₀
      obtain ⟨hnone, hsome⟩ := ih (some acc')
      refine ⟨(fun h => False.elim (by cases (hnone h).1)), fun m h => ?_⟩
      obtain ⟨hsrc, hleAcc', hleAll⟩ := hsome m h
      have hmLeAcc' : m ≤ acc' := hleAcc' acc' rfl
      refine ⟨?_, ?_, ?_⟩
      · rcases hsrc with hEq | ⟨j', hj', hc⟩
        · have hmEq : acc' = m := Option.some.inj hEq
          cases acc with
          | none =>
            simp only [acc'] at hmEq; subst hmEq
            exact .inr ⟨j, List.mem_cons_self .., hc₀⟩
          | some cur =>
            simp only [acc'] at hmEq
            by_cases hle : cur ≤ r₀
            · rw [Nat.min_eq_left hle] at hmEq; subst hmEq; exact .inl rfl
            · rw [Nat.min_eq_right (Nat.le_of_not_le hle)] at hmEq; subst hmEq
              exact .inr ⟨j, List.mem_cons_self .., hc₀⟩
        · exact .inr ⟨j', List.mem_cons_of_mem _ hj', hc⟩
      · intro x hx
        dsimp only [acc'] at hmLeAcc'
        rw [hx] at hmLeAcc'
        exact Nat.le_trans hmLeAcc' (Nat.min_le_left x r₀)
      · intro j' hj' r hcand
        rcases List.mem_cons.mp hj' with rfl | hmem
        · have hrEq : r = r₀ := Option.some.inj (hcand.2.2.1.symm.trans hc₀.2.2.1)
          subst hrEq
          cases acc with
          | none => exact hmLeAcc'
          | some cur => exact Nat.le_trans hmLeAcc' (Nat.min_le_right cur r)
        · exact hleAll j' hmem r hcand

theorem canonNom_eq_self_of_noNom (c : CoreTBox p) {st : State} {crit : Array Bool} {v : Nat}
    (hll : ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hno : ¬ hasPosNom c st v) :
    canonNom c st crit v = v := by
  unfold canonNom
  rw [← Array.foldl_toList]
  cases hfold : (st.labelList.getD v #[]).toList.foldl (canonNomStep c st crit) none with
  | none => rfl
  | some m =>
    obtain ⟨hsrc, _, _⟩ := (foldl_canonNomStep_spec c (st.labelList.getD v #[]).toList none).2 m hfold
    rcases hsrc with hnone | ⟨j, hj, hcand⟩
    · cases hnone
    · exact absurd ⟨j, (hll j).mp hj, hcand.1, hcand.2.1⟩ hno

theorem canonNom_spec_of_nomCoo (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hcoo : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}))
    {v : Nat} (hv : ActiveNode st crit v) :
    let r := canonNom c st crit v
    ActiveNode st crit r ∧
    (hasPosNom c st v ↔ hasPosNom c st r) ∧
    (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}) ∧
    canonNom c st crit r = r := by
  have hndOf : ∀ j, j < c.table.concepts.size → ∀ a, c.concept j = .nom a true →
      c.table.nodes.getD j .top = .atom (.nom a true) := by
    intro j hjlt a hca
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
    have hcj : c.table.concepts[j] = .nom a true := by
      simpa [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt] using hca
    rw [hcj] at hok
    cases hn : c.table.nodes[j] <;> simp [hn] at hok
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjN, hn]; simp [hok]
    all_goals obtain ⟨_, _, _, _, _, heq⟩ := hok; cases heq
  by_cases hnom : hasPosNom c st v
  · obtain ⟨j0, hj0, hj0lt, a0, hca0⟩ := hnom
    obtain ⟨r0, hno0, hr0Act, _⟩ := hcoo v hv j0 hj0 a0 (hndOf j0 hj0lt a0 hca0)
    have hfoldSome : ∃ m, (st.labelList.getD v #[]).toList.foldl (canonNomStep c st crit) none = some m := by
      cases hf : (st.labelList.getD v #[]).toList.foldl (canonNomStep c st crit) none with
      | some m => exact ⟨m, rfl⟩
      | none =>
        have hnoc := (foldl_canonNomStep_spec c (st.labelList.getD v #[]).toList none).1 hf
        exact absurd ⟨hj0lt, ⟨a0, hca0⟩, hno0, hr0Act⟩ (hnoc.2 j0 ((hll v hv j0).mpr hj0) r0)
    obtain ⟨m, hm⟩ := hfoldSome
    have hcanEq : canonNom c st crit v = m := by
      unfold canonNom; rw [← Array.foldl_toList, hm]; rfl
    obtain ⟨hsrc, _, hmin⟩ := (foldl_canonNomStep_spec c (st.labelList.getD v #[]).toList none).2 m hm
    rcases hsrc with hnone | ⟨jm, hjm, hcandM⟩
    · cases hnone
    · obtain ⟨am, hcam⟩ := hcandM.2.1
      have hjmLab : jm ∈ st.labels.getD v {} := (hll v hv jm).mp hjm
      obtain ⟨r', hno', hr'Act, hlabEq⟩ := hcoo v hv jm hjmLab am (hndOf jm hcandM.1 am hcam)
      have hmEqR : m = r' := Option.some.inj (hcandM.2.2.1.symm.trans hno')
      subst hmEqR
      have hnomM : hasPosNom c st m := ⟨jm, (hlabEq jm).mp hjmLab, hcandM.1, am, hcam⟩
      have hidem : canonNom c st crit m = m := by
        unfold canonNom; rw [← Array.foldl_toList]
        cases hfm : (st.labelList.getD m #[]).toList.foldl (canonNomStep c st crit) none with
        | none =>
          have hnoc := (foldl_canonNomStep_spec c (st.labelList.getD m #[]).toList none).1 hfm
          exact absurd hcandM (hnoc.2 jm ((hll m hr'Act jm).mpr ((hlabEq jm).mp hjmLab)) m)
        | some m2 =>
          obtain ⟨hsrc2, _, hmin2⟩ := (foldl_canonNomStep_spec c (st.labelList.getD m #[]).toList none).2 m2 hfm
          rcases hsrc2 with hnone | ⟨j2, hj2, hcand2⟩
          · cases hnone
          · have hle1 : m ≤ m2 := hmin j2 ((hll v hv j2).mpr ((hlabEq j2).mpr ((hll m hr'Act j2).mp hj2))) m2 hcand2
            have hle2 : m2 ≤ m := hmin2 jm ((hll m hr'Act jm).mpr ((hlabEq jm).mp hjmLab)) m hcandM
            exact Nat.le_antisymm hle2 hle1
      rw [hcanEq]
      exact ⟨hr'Act, ⟨fun _ => hnomM, fun _ => ⟨j0, hj0, hj0lt, a0, hca0⟩⟩, hlabEq, hidem⟩
  · have hcanEq : canonNom c st crit v = v := canonNom_eq_self_of_noNom c (hll v hv) hnom
    rw [hcanEq]
    exact ⟨hv, Iff.rfl, fun _ => Iff.rfl, hcanEq⟩

theorem canonNom_eq_nomCanon (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v : Nat} (hv : ActiveNode st crit v) (hnom : hasPosNom c st v) :
    canonNom c st crit v = nomCanon c st crit v hcl hv hnom := by
  unfold canonNom nomCanon
  rw [← Array.foldl_toList]
  have hspec := minNat_spec (nomCanon_exists c hcl hv hnom)
  obtain ⟨j0, hj0, hj0lt, ha0, hno0, hr0Act⟩ := hspec
  cases hf : (st.labelList.getD v #[]).toList.foldl (canonNomStep c st crit) none with
  | none =>
    have hnoc := (foldl_canonNomStep_spec c (st.labelList.getD v #[]).toList none).1 hf
    exact absurd ⟨hj0lt, ha0, hno0, hr0Act⟩ (hnoc.2 j0 ((hcl.labelListIff v hv j0).mpr hj0) _)
  | some m =>
    obtain ⟨hsrc, _, hmin⟩ := (foldl_canonNomStep_spec c (st.labelList.getD v #[]).toList none).2 m hf
    rcases hsrc with hnone | ⟨jm, hjm, hcandM⟩
    · cases hnone
    · apply Nat.le_antisymm
      · exact hmin j0 ((hcl.labelListIff v hv j0).mpr hj0) _ ⟨hj0lt, ha0, hno0, hr0Act⟩
      · exact minNat_le (nomCanon_exists c hcl hv hnom)
          ⟨jm, (hcl.labelListIff v hv jm).mp hjm, hcandM.1, hcandM.2.1, hcandM.2.2.1, hcandM.2.2.2⟩

/-- Bridge lemma: an old-style `AutoAllClosed` witness (blocking nominals at non-dead-end states)
    yields a new nominal-collapsed `AutoAllClosed` witness. -/
theorem autoAllClosed_of_noNom (c : CoreTBox p) {st : State} {crit : Array Bool}
    {auto : RoleAuto} (hcert : RoleAutoCert c auto)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hcoo : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}))
    {v ρ' g : Nat} (hv : ActiveNode st crit v) (hρ' : ρ' < c.table.roles.size)
    (R : Nat → Nat → Prop)
    (hstart : R v (auto.init.getD ρ' 0))
    (hnoNom : ∀ u q, R u q → hasPosNom c st u → (auto.stepList.getD q #[]).isEmpty = true)
    (hacc : ∀ u q, R u q → auto.nullable.getD q false = true → g ∈ st.labels.getD u {})
    (hstep : ∀ u q, R u q → ∀ fwd a u', ActiveNode st crit u' → GraphStep c st u fwd a u' →
      ∀ q', (auto.step.getD q {})[a]? = some q' → R u' q') :
    AutoAllClosed c st crit auto v ρ' g := by
  refine ⟨fun u q => q < auto.numStates ∧
    ((u = canonNom c st crit v ∧ R v q) ∨
     (R u q ∧ canonNom c st crit u = u) ∨
     (∃ w, ActiveNode st crit w ∧ canonNom c st crit w = u ∧ hasPosNom c st w ∧ R w q)),
    ⟨hcert.wf.initLt ρ' hρ', .inl ⟨rfl, hstart⟩⟩, ?_, ?_⟩
  · intro u q ⟨_, hR⟩ hnull
    rcases hR with ⟨rfl, hRv⟩ | ⟨hRu, _⟩ | ⟨w, hwAct, rfl, _, hRw⟩
    · exact ((canonNom_spec_of_nomCoo c hll hcoo hv).2.2.1 g).mp (hacc v q hRv hnull)
    · exact hacc u q hRu hnull
    · exact ((canonNom_spec_of_nomCoo c hll hcoo hwAct).2.2.1 g).mp (hacc w q hRw hnull)
  · intro u q ⟨hqlt, hR⟩ a u' hu'Act hu'Can hgs q' hstq
    obtain ⟨hlist, hq'lt⟩ := hcert.wf.stepMemList q hqlt a q' hstq
    have hne : (auto.stepList.getD q #[]).isEmpty = false := by
      cases hemp : (auto.stepList.getD q #[]).isEmpty with
      | false => rfl
      | true => rw [Array.isEmpty_iff.mp hemp] at hlist; simp at hlist
    have ⟨hRu, hnoNomU⟩ : R u q ∧ ¬ hasPosNom c st u := by
      rcases hR with ⟨rfl, hRv⟩ | ⟨hRu, _⟩ | ⟨w, _, _, hnomW, hRw⟩
      · have hnoV : ¬ hasPosNom c st v := fun hnom => by
          rw [hnoNom v q hRv hnom] at hne; cases hne
        have hcanV : canonNom c st crit v = v := canonNom_eq_self_of_noNom c (hll v hv) hnoV
        rw [hcanV]; exact ⟨hRv, hnoV⟩
      · exact ⟨hRu, fun hnom => by rw [hnoNom u q hRu hnom] at hne; cases hne⟩
      · exact absurd (hnoNom w q hRw hnomW) (by rw [hne]; decide)
    refine ⟨hq'lt, ?_⟩
    rcases hgs with ⟨rfl, hlo⟩ | ⟨e, he, htAct, rfl, rfl⟩ | ⟨w, ρ_in, hwAct, hwCan, hin, rfl⟩
    · exact .inr (.inl ⟨hstep u' q hRu false a u' hu'Act (.inr (.inr ⟨rfl, rfl, hlo⟩)) q' hstq, hu'Can⟩)
    · have hRt := hstep u q hRu true e.role e.target htAct (.inl ⟨rfl, e, he, rfl, rfl⟩) q' hstq
      by_cases hnomT : hasPosNom c st e.target
      · exact .inr (.inr ⟨e.target, htAct, rfl, hnomT, hRt⟩)
      · have hcanT : canonNom c st crit e.target = e.target :=
          canonNom_eq_self_of_noNom c (hll e.target htAct) hnomT
        rw [hcanT]; exact .inr (.inl ⟨hRt, hcanT⟩)
    · have hnoW : ¬ hasPosNom c st w := fun hnomW => by
        have hnomU := (canonNom_spec_of_nomCoo c hll hcoo hwAct).2.1.mp hnomW
        rw [hwCan] at hnomU; exact hnoNomU hnomU
      have hwEq : w = u := (canonNom_eq_self_of_noNom c (hll w hwAct) hnoW).symm.trans hwCan
      subst hwEq
      exact .inr (.inl ⟨hstep w q hRu false _ u' hu'Act (.inr (.inl ⟨rfl, ρ_in, hin, rfl⟩)) q' hstq, hu'Can⟩)

/-- Bridge lemma: an old-style `AutoExistClosed` witness (marking nominals bad at non-dead-end states)
    yields a new nominal-collapsed `AutoExistClosed` witness. -/
theorem autoExistClosed_of_noNom (c : CoreTBox p) {st : State} {crit : Array Bool}
    {auto : RoleAuto} (hcert : RoleAutoCert c auto)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hcoo : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}))
    {v r f : Nat} (hv : ActiveNode st crit v) (hr : r < c.table.roles.size)
    (B : Nat → Nat → Prop)
    (hnotB : ¬ B v (auto.init.getD r 0))
    (hnomB : ∀ u q, ActiveNode st crit u → AutoReach auto (auto.init.getD r 0) q →
      hasPosNom c st u → (auto.stepList.getD q #[]).isEmpty = false → B u q)
    (haccB : ∀ u q, ActiveNode st crit u → AutoReach auto (auto.init.getD r 0) q →
      auto.nullable.getD q false = true → f ∈ st.labels.getD u {} → B u q)
    (hstepB : ∀ u u' a q q', ActiveNode st crit u → ActiveNode st crit u' →
      AutoReach auto (auto.init.getD r 0) q →
      RevGraphStep c st u' a u → (auto.step.getD q {})[a]? = some q' →
      B u' q' → B u q) :
    AutoExistClosed c st crit auto v r f := by
  have hreachLt : ∀ q, AutoReach auto (auto.init.getD r 0) q → q < auto.numStates := by
    intro q hqr
    induction hqr with
    | refl => exact hcert.wf.initLt r hr
    | step _ hst ih => exact (hcert.wf.stepMemList _ ih _ _ hst).2
  let B' : Nat → Nat → Prop := fun u q =>
    if (auto.stepList.getD q #[]).isEmpty then
      auto.nullable.getD q false = true ∧ f ∈ st.labels.getD u {}
    else B u q
  have hq0Ne : (auto.stepList.getD (auto.init.getD r 0) #[]).isEmpty = false := by
    have hsingle := hcert.single r hr
    cases hsingle with
    | @cons _ _ q' _ hstA _ =>
      obtain ⟨hlist, _⟩ := hcert.wf.stepMemList _ (hcert.wf.initLt r hr) r q' hstA
      cases hemp : (auto.stepList.getD (auto.init.getD r 0) #[]).isEmpty with
      | false => rfl
      | true => rw [Array.isEmpty_iff.mp hemp] at hlist; simp at hlist
  have hnoNomV : ¬ hasPosNom c st v := fun hnom =>
    hnotB (hnomB v (auto.init.getD r 0) hv (.refl _) hnom hq0Ne)
  refine ⟨B', ?_, ?_, ?_⟩
  · rw [canonNom_eq_self_of_noNom c (hll v hv) hnoNomV]
    simp only [B', hq0Ne, Bool.false_eq_true, ↓reduceIte]
    exact hnotB
  · intro u q hu _ hqr hnull hfU
    simp only [B']
    split
    · exact ⟨hnull, hfU⟩
    · exact haccB u q hu hqr hnull hfU
  · intro u u' a q q' hu _ hu' _ hqr hrev hst hB'
    have hqlt := hreachLt q hqr
    obtain ⟨hlist, _⟩ := hcert.wf.stepMemList q hqlt a q' hst
    have hqNe : (auto.stepList.getD q #[]).isEmpty = false := by
      cases hemp : (auto.stepList.getD q #[]).isEmpty with
      | false => rfl
      | true => rw [Array.isEmpty_iff.mp hemp] at hlist; simp at hlist
    simp only [B', hqNe, Bool.false_eq_true, ↓reduceIte]
    by_cases hnomU : hasPosNom c st u
    · exact hnomB u q hu hqr hnomU hqNe
    · have hqr' : AutoReach auto (auto.init.getD r 0) q' := .step hqr hst
      have hBu' : B u' q' := by
        simp only [B'] at hB'
        split at hB'
        · exact haccB u' q' hu' hqr' hB'.1 hB'.2
        · exact hB'
      rcases hrev with ⟨rfl, hlo⟩ | ⟨w, hwAct, hwCan, hin⟩ | ⟨e, he, htAct, htCan, rfl⟩
      · exact hstepB u u a q q' hu hu' hqr (.inr (.inr ⟨rfl, hlo⟩)) hst hBu'
      · have hBw : B w q' := by
          by_cases hnomW : hasPosNom c st w
          · cases hemp' : (auto.stepList.getD q' #[]).isEmpty with
            | false => exact hnomB w q' hwAct hqr' hnomW hemp'
            | true =>
              simp only [B', hemp', ↓reduceIte] at hB'
              have hlabEq := (canonNom_spec_of_nomCoo c hll hcoo hwAct).2.2.1 f
              rw [hwCan] at hlabEq
              exact haccB w q' hwAct hqr' hB'.1 (hlabEq.mpr hB'.2)
          · have hwEq : w = u' := (canonNom_eq_self_of_noNom c (hll w hwAct) hnomW).symm.trans hwCan
            subst hwEq; exact hBu'
        exact hstepB u w a q q' hu hwAct hqr (.inl hin) hst hBw
      · have hnoT : ¬ hasPosNom c st e.target := fun hnomT => by
          have hnomU' := (canonNom_spec_of_nomCoo c hll hcoo htAct).2.1.mp hnomT
          rw [htCan] at hnomU'; exact hnomU hnomU'
        have htEq : e.target = u := (canonNom_eq_self_of_noNom c (hll e.target htAct) hnoT).symm.trans htCan
        exact hstepB u u' (c.index.inverse.getD e.role e.role) q q' hu hu' hqr
          (.inr (.inl ⟨e, he, htEq, rfl⟩)) hst hBu'

/-- Raw tree-unravelling elements: a root (for non-nominal `v₀`), canonical nominal nodes,
    and fresh tree children indexed by `(group, copy, target)`. -/
inductive RawObj where
  | root : RawObj
  | nom (r : Nat) : RawObj
  | child (parent : RawObj) (group : Nat) (copy : Nat) (target : Nat) : RawObj
  deriving DecidableEq

/-- Projection from a raw object to its saturation graph node. -/
def rawProj (v₀ : Nat) : RawObj → Nat
  | .root => v₀
  | .nom r => r
  | .child _ _ _ w => w

/-- Validity predicate selecting the reachable non-critical, non-clashed tree objects. -/
inductive ValidObj (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) : RawObj → Prop
  | root : ActiveNode st crit v₀ → ¬ hasPosNom c st v₀ → ValidObj c st crit v₀ hcl .root
  | nom (r : Nat) (hr : ActiveNode st crit r) (hnom : hasPosNom c st r) :
      nomCanon c st crit r hcl hr hnom = r → ValidObj c st crit v₀ hcl (.nom r)
  | child {parent : RawObj} {g k w : Nat} :
      ValidObj c st crit v₀ hcl parent →
      ¬ hasPosNom c st w →
      (∃ e ∈ (st.out.getD (rawProj v₀ parent) #[]).toList,
        e.group = g ∧ e.target = w ∧ k < e.count) →
      ValidObj c st crit v₀ hcl (.child parent g k w)

abbrev UnravelObj (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) :=
  { x : RawObj // ValidObj c st crit v₀ hcl x }

def objProj {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (x : UnravelObj c st crit v₀ hcl) : Nat :=
  rawProj v₀ x.val

theorem ValidObj.active {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x : RawObj} (hx : ValidObj c st crit v₀ hcl x) :
    ActiveNode st crit (rawProj v₀ x) := by
  induction hx with
  | root hact _ => exact hact
  | nom _ hr _ _ => exact hr
  | child _ _ hedge ih =>
    obtain ⟨e, he, _, rfl, _⟩ := hedge
    exact hcl.activeOut _ ih e he

theorem ValidObj.hasPosNom_iff {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x : RawObj} (hx : ValidObj c st crit v₀ hcl x) :
    hasPosNom c st (rawProj v₀ x) ↔ ∃ r, x = .nom r := by
  cases hx with
  | root _ hno => exact ⟨fun h => absurd h hno, fun ⟨_, heq⟩ => by cases heq⟩
  | nom r _ hnom _ => exact ⟨fun _ => ⟨r, rfl⟩, fun _ => hnom⟩
  | child _ hno _ => exact ⟨fun h => absurd h hno, fun ⟨_, heq⟩ => by cases heq⟩

theorem ValidObj.canonNom_eq {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x : RawObj} (hx : ValidObj c st crit v₀ hcl x) :
    canonNom c st crit (rawProj v₀ x) = rawProj v₀ x := by
  cases hx with
  | root hact hno => exact canonNom_eq_self_of_noNom c (hcl.labelListIff _ hact) hno
  | nom r hr hnom hcan => exact (canonNom_eq_nomCanon c hcl hr hnom).trans hcan
  | child hp hno hedge =>
    obtain ⟨e, he, _, rfl, _⟩ := hedge
    exact canonNom_eq_self_of_noNom c (hcl.labelListIff _ (hcl.activeOut _ hp.active e he)) hno

theorem objProj_canonNom {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (x : UnravelObj c st crit v₀ hcl) :
    canonNom c st crit (objProj x) = objProj x :=
  x.2.canonNom_eq

/-- Canonical root element corresponding to `v₀` in `UnravelObj`. -/
noncomputable def rootObj (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀) : UnravelObj c st crit v₀ hcl := by
  classical
  by_cases hnom : hasPosNom c st v₀
  · exact ⟨.nom (nomCanon c st crit v₀ hcl hv₀ hnom),
      .nom _ (nomCanon_spec c hcl hv₀ hnom).1 (nomCanon_spec c hcl hv₀ hnom).2.1
        (nomCanon_idem c hcl hv₀ hnom)⟩
  · exact ⟨.root, .root hv₀ hnom⟩

theorem rootObj_labels_iff (c : CoreTBox p) {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀) (k : Nat) :
    k ∈ st.labels.getD (objProj (rootObj c st crit v₀ hcl hv₀)) {} ↔ k ∈ st.labels.getD v₀ {} := by
  classical
  unfold rootObj objProj
  by_cases hnom : hasPosNom c st v₀
  · simp only [hnom, ↓reduceDIte, rawProj]
    exact (nomCanon_spec c hcl hv₀ hnom).2.2 k |>.symm
  · simp only [hnom, ↓reduceDIte, rawProj]

/-- Raw (pre-RBox/chain closure) object-property edges in the tree unravelling. -/
def rawRel (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) (r : Sabrina.ALC.OrientedRole)
    (x y : UnravelObj c st crit v₀ hcl) : Prop :=
  -- 1. Self-loop
  (x = y ∧ ∃ ρ ∈ st.loops.getD (objProj x) {}, c.role ρ = r) ∨
  -- 2. Forward tree edge
  (∃ g k w, y.val = .child x.val g k w ∧
    ∃ e ∈ (st.out.getD (objProj x) #[]).toList, e.group = g ∧ k < e.count ∧ c.role e.role = r) ∨
  -- 3. Backward tree edge
  (∃ g k u, x.val = .child y.val g k u ∧
    ∃ e ∈ (st.out.getD (objProj y) #[]).toList, e.group = g ∧ k < e.count ∧ c.role e.role = flipRole r) ∨
  -- 4. Forward nominal edge
  (∃ rnom, y.val = .nom rnom ∧
    ∃ e, ∃ (he : e ∈ (st.out.getD (objProj x) #[]).toList),
      (∃ (hnom : hasPosNom c st e.target),
        nomCanon c st crit e.target hcl (hcl.activeOut _ x.2.active e he) hnom = rnom) ∧
      c.role e.role = r) ∨
  -- 5. Backward nominal edge
  (∃ rnom, x.val = .nom rnom ∧
    ∃ e, ∃ (he : e ∈ (st.out.getD (objProj y) #[]).toList),
      (∃ (hnom : hasPosNom c st e.target),
        nomCanon c st crit e.target hcl (hcl.activeOut _ y.2.active e he) hnom = rnom) ∧
      c.role e.role = flipRole r)

/-- Path of object-property edges for an arbitrary relation `R`. -/
def relPath {α : Type} (R : Sabrina.ALC.OrientedRole → α → α → Prop) :
    List Sabrina.ALC.OrientedRole → α → α → Prop
  | [], x, y => x = y
  | r :: rs, x, y => ∃ z, R r x z ∧ relPath R rs z y

/-- Step-indexed closure of `rawRel` under converse, `p.rules`, and `p.chains`. -/
def ClosedRelStep (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) :
    Nat → Sabrina.ALC.OrientedRole → UnravelObj c st crit v₀ hcl → UnravelObj c st crit v₀ hcl → Prop
  | 0, r, x, y => rawRel c st crit v₀ hcl r x y
  | n + 1, r, x, y =>
      ClosedRelStep c st crit v₀ hcl n r x y ∨
      ClosedRelStep c st crit v₀ hcl n (flipRole r) y x ∨
      (∃ r₁, (r₁, r) ∈ p.rules ∧ ClosedRelStep c st crit v₀ hcl n r₁ x y) ∨
      (∃ ch ∈ p.chains, r = (ch.head, false) ∧
        relPath (ClosedRelStep c st crit v₀ hcl n) ch.body x y)

/-- Full object-property relation: least closure of `rawRel` under converse, `p.rules`, and `p.chains`. -/
def ClosedRel (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) (r : Sabrina.ALC.OrientedRole)
    (x y : UnravelObj c st crit v₀ hcl) : Prop :=
  ∃ n, ClosedRelStep c st crit v₀ hcl n r x y

/-- Per-node solved data edges from `solveDataCSP`. -/
noncomputable def nodeDataSol (c : CoreTBox p) (st : State) (v : Nat) : List DataEdge :=
  let ds := nodeData c.table st v
  if ds.isEmpty then []
  else (solveDataCSP (mkSubjectsDataCSP p [(0, ds)] [])).getD []

/-- Interpretation of individuals in the unravelling: every individual with an active nominal node
    maps to its canonical nominal object; unmentioned individuals default to `rootObj`. -/
noncomputable def unravelInd (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀) (a : Individual) :
    UnravelObj c st crit v₀ hcl := by
  classical
  exact if h : ∃ j r, c.table.lookup (.nom a true) = some j ∧ st.nodeOf[j]? = some r ∧ ActiveNode st crit r then
    let j := Classical.choose h
    let hr := Classical.choose_spec h
    let r := Classical.choose hr
    let hspec := Classical.choose_spec hr
    have hnomR : hasPosNom c st r := by
      have hjlt : j < c.table.concepts.size := Table.lt_of_getElem? (Table.lookup_spec hspec.1)
      have hjMem : j ∈ st.labels.getD r {} := by
        have hrep := (hcl.nodeOfWf j r hspec.2.1).2
        rw [← hrep]; exact hcl.repInLabels r hspec.2.2
      exact ⟨j, hjMem, hjlt, a, c.concept_eq_of_getElem? (Table.lookup_spec hspec.1)⟩
    ⟨.nom (nomCanon c st crit r hcl hspec.2.2 hnomR),
      .nom _ (nomCanon_spec c hcl hspec.2.2 hnomR).1 (nomCanon_spec c hcl hspec.2.2 hnomR).2.1
        (nomCanon_idem c hcl hspec.2.2 hnomR)⟩
  else
    rootObj c st crit v₀ hcl hv₀

/-- The unravelled OWL 2 Direct Semantics interpretation over `Datatypes.datatypeMap`. -/
noncomputable def unravelInterp (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀) :
    Interpretation datatypeMap where
  Object := UnravelObj c st crit v₀ hcl
  objectNonempty := ⟨rootObj c st crit v₀ hcl hv₀⟩
  Data := Option Value
  dataNonempty := ⟨none⟩
  embedValue := some
  embedValue_injective := Option.some.inj
  classes r x :=
    if r = thing then True
    else if r = nothing then False
    else ∃ j ∈ st.labels.getD (objProj x) {}, c.concept j = .lit r true
  objectProperties r x y :=
    if r = topObjectProperty then True
    else if r = bottomObjectProperty then False
    else ClosedRel c st crit v₀ hcl (r, false) x y
  dataProperties r x y :=
    if r = topDataProperty then True
    else if r = bottomDataProperty then False
    else ∃ v : Value, y = some v ∧ (r, 0, v) ∈ nodeDataSol c st (objProj x)
  individuals := unravelInd c st crit v₀ hcl hv₀
  datatypes t y := t = literalDatatype ∨ ∃ v, datatypeMap.valueSpace t v ∧ some v = y
  literalValue l := decodeLiteral l
  lexicalAgreement := fun _ _ h => h
  named x := ∃ a : IRI, unravelInd c st crit v₀ hcl hv₀ (.named a) = x
  namedIndividual a := ⟨a, rfl⟩
  thingExt := by simp
  nothingExt := by
    have h : nothing ≠ thing := by decide
    simp [h]
  topObjectExt := by simp
  bottomObjectExt := by
    have h : bottomObjectProperty ≠ topObjectProperty := by decide
    simp [h]
  topDataExt := by simp
  bottomDataExt := by
    have h : bottomDataProperty ≠ topDataProperty := by decide
    simp [h]
  literalDatatypeExt := fun _ => .inl rfl
  datatypeAgreement := fun r hr y => by
    have hne : r ≠ literalDatatype := fun heq => datatypeMap.literal_not_builtin (heq ▸ hr)
    simp [hne]
    exact Iff.rfl


end Sabrina.OWL2.SatGraph.Verification
