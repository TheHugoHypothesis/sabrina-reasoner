import Sabrina.Calculi.Saturation.Horn.Canonical.UnravelModel
import Proofs.Calculi.Saturation.Horn.Canonical.Checker

/-! Proofs about `Sabrina.Calculi.Saturation.Horn.Canonical.UnravelModel`. -/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

attribute [local instance] instInhabitedObjectProperty

attribute [local instance] instHashableObjectProperty

private theorem objectProperty_converse_converse (r : ObjectProperty) :
    r.converse.converse = r := by
  cases r <;> rfl

private theorem rboxClosure_converse_iff {o : Ontology} {α : Type}
    {base : ObjectProperty → α → α → Prop} {r : ObjectProperty} {x y : α} :
    RBoxClosure o base r.converse y x ↔ RBoxClosure o base r x y := by
  constructor
  · intro h; simpa [objectProperty_converse_converse] using RBoxClosure.conv h
  · exact RBoxClosure.conv

private theorem rboxClosure_map {o : Ontology} {α β : Type}
    {b1 : ObjectProperty → α → α → Prop} {b2 : ObjectProperty → β → β → Prop}
    (f : α → β) (hf : ∀ r x y, b1 r x y → b2 r (f x) (f y)) :
    ∀ {r x y}, RBoxClosure o b1 r x y → RBoxClosure o b2 r (f x) (f y)
  | _, _, _, .base h => .base (hf _ _ _ h)
  | _, _, _, .conv h => .conv (rboxClosure_map f hf h)
  | _, _, _, .top => .top
  | _, _, _, .sub hax h => .sub hax (rboxClosure_map f hf h)
  | _, _, _, .equiv hax h1 h2 h => .equiv hax h1 h2 (rboxClosure_map f hf h)
  | _, _, _, .inv_lr hax h => .inv_lr hax (rboxClosure_map f hf h)
  | _, _, _, .inv_rl hax h => .inv_rl hax (rboxClosure_map f hf h)
  | _, _, _, .symm hax h => .symm hax (rboxClosure_map f hf h)
  | _, _, _, .trans hax h1 h2 => .trans hax (rboxClosure_map f hf h1) (rboxClosure_map f hf h2)
  | _, _, _, .chain1 hax h => .chain1 hax (rboxClosure_map f hf h)
  | _, _, _, .chain0 hax => .chain0 hax
  | _, _, _, .refl hax => .refl hax

private theorem array_all_iff_u {α : Type} {xs : Array α} {p : α → Bool} :
    xs.all p = true ↔ ∀ x ∈ xs.toList, p x = true := by
  rw [← Array.all_toList, List.all_eq_true]

private theorem array_any_iff_u {α : Type} {xs : Array α} {p : α → Bool} :
    xs.any p = true ↔ ∃ x ∈ xs.toList, p x = true := by
  rw [← Array.any_toList, List.any_eq_true]

private theorem array_contains_iff_u {α : Type} [BEq α] [LawfulBEq α] {xs : Array α} {a : α} :
    xs.contains a = true ↔ a ∈ xs.toList := by
  rw [Array.contains_iff_mem, Array.mem_def]

private theorem mem_of_getElem?_u {α : Type} {xs : Array α} {idx : Nat} {v : α}
    (h : xs[idx]? = some v) : v ∈ xs.toList := by
  have hlt : idx < xs.size := by
    apply Classical.byContradiction; intro hge
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  rw [Array.getElem?_eq_getElem hlt] at h
  cases h
  exact Array.getElem_mem_toList hlt

private theorem checkRStepFact_sound {o : Ontology} {α : Type}
    {base : ObjectProperty → α → α → Prop} {steps : Array RStepFact}
    (hall : ∀ idx, idx < steps.size → checkRStepFact o.toArray steps idx = true) :
    ∀ (idx : Nat) (rf : RStepFact), steps[idx]? = some rf →
      ∀ x y, RBoxClosure o base rf.r x y → RBoxClosure o base rf.s x y := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro rf hrf
    have hlt : idx < steps.size := by
      apply Classical.byContradiction; intro hge
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrf; cases hrf
    have hchk := hall idx hlt
    unfold checkRStepFact at hchk
    rw [hrf] at hchk
    cases hj : rf.just with
    | refl =>
      simp only [hj, beq_iff_eq] at hchk
      intro x y hxy; rwa [← hchk]
    | sub axIdx conv =>
      simp only [hj] at hchk
      cases hax : o.toArray[axIdx]? with
      | none => rw [hax] at hchk; cases hchk
      | some ax =>
        rw [hax] at hchk
        cases ax with
        | subObjectProperty a b =>
          have hmem : Axiom.subObjectProperty a b ∈ o := by
            have := mem_of_getElem?_u hax; simpa using this
          cases conv
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
            obtain ⟨hr, hs⟩ := hchk
            intro x y hxy; rw [← hs]; exact .sub hmem (hr ▸ hxy)
          · simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
            obtain ⟨hr, hs⟩ := hchk
            intro x y hxy
            rw [← hs]; apply RBoxClosure.conv
            exact .sub hmem (rboxClosure_converse_iff.mp (hr ▸ hxy))
        | _ => cases hchk
    | equiv axIdx conv =>
      simp only [hj] at hchk
      cases hax : o.toArray[axIdx]? with
      | none => rw [hax] at hchk; cases hchk
      | some ax =>
        rw [hax] at hchk
        cases ax with
        | equivalentObjectProperties rs =>
          have hmem : Axiom.equivalentObjectProperties rs ∈ o := by
            have := mem_of_getElem?_u hax; simpa using this
          cases conv
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.contains_iff_mem] at hchk
            intro x y hxy; exact .equiv hmem hchk.1 hchk.2 hxy
          · simp only [↓reduceIte, Bool.and_eq_true, List.contains_iff_mem] at hchk
            intro x y hxy
            rw [← objectProperty_converse_converse rf.s]
            exact .conv (.equiv hmem hchk.1 hchk.2 (.conv hxy))
        | _ => cases hchk
    | inv axIdx swap conv =>
      simp only [hj] at hchk
      cases hax : o.toArray[axIdx]? with
      | none => rw [hax] at hchk; cases hchk
      | some ax =>
        rw [hax] at hchk
        cases ax with
        | inverseObjectProperties a b =>
          have hmem : Axiom.inverseObjectProperties a b ∈ o := by
            have := mem_of_getElem?_u hax; simpa using this
          cases swap <;> cases conv <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
          · obtain ⟨hr, hs⟩ := hchk
            intro x y hxy; rw [← hs]; exact .conv (.inv_lr hmem (hr ▸ hxy))
          · obtain ⟨hr, hs⟩ := hchk
            intro x y hxy
            rw [← hs, objectProperty_converse_converse]
            exact .inv_lr hmem (rboxClosure_converse_iff.mp (hr ▸ hxy))
          · obtain ⟨hr, hs⟩ := hchk
            intro x y hxy; rw [← hs]; exact .conv (.inv_rl hmem (hr ▸ hxy))
          · obtain ⟨hr, hs⟩ := hchk
            intro x y hxy
            rw [← hs, objectProperty_converse_converse]
            exact .inv_rl hmem (rboxClosure_converse_iff.mp (hr ▸ hxy))
        | _ => cases hchk
    | symm axIdx conv =>
      simp only [hj] at hchk
      cases hax : o.toArray[axIdx]? with
      | none => rw [hax] at hchk; cases hchk
      | some ax =>
        rw [hax] at hchk
        cases ax with
        | symmetricObjectProperty a =>
          have hmem : Axiom.symmetricObjectProperty a ∈ o := by
            have := mem_of_getElem?_u hax; simpa using this
          cases conv <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
          · obtain ⟨hr, hs⟩ := hchk
            intro x y hxy; rw [← hs]; exact .conv (.symm hmem (hr ▸ hxy))
          · obtain ⟨hr, hs⟩ := hchk
            intro x y hxy
            rw [← hs]; exact .symm hmem (rboxClosure_converse_iff.mp (hr ▸ hxy))
        | _ => cases hchk
    | chain1 axIdx conv =>
      simp only [hj] at hchk
      cases hax : o.toArray[axIdx]? with
      | none => rw [hax] at hchk; cases hchk
      | some ax =>
        rw [hax] at hchk
        cases ax with
        | subObjectPropertyChain rs b =>
          cases rs with
          | nil => cases hchk
          | cons a tl =>
            cases tl with
            | cons _ _ => cases hchk
            | nil =>
              have hmem : Axiom.subObjectPropertyChain [a] b ∈ o := by
                have := mem_of_getElem?_u hax; simpa using this
              cases conv <;>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
              · obtain ⟨hr, hs⟩ := hchk
                intro x y hxy; rw [← hs]; exact .chain1 hmem (hr ▸ hxy)
              · obtain ⟨hr, hs⟩ := hchk
                intro x y hxy
                rw [← hs]; exact .conv (.chain1 hmem (rboxClosure_converse_iff.mp (hr ▸ hxy)))
        | _ => cases hchk
    | trans i1 i2 =>
      simp only [hj, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hi1, hi2⟩, hrest⟩ := hchk
      cases h1 : steps[i1]? with
      | none => rw [h1] at hrest; cases hrest
      | some f1 =>
        cases h2 : steps[i2]? with
        | none => rw [h1, h2] at hrest; cases hrest
        | some f2 =>
          rw [h1, h2] at hrest
          simp only [Bool.and_eq_true, beq_iff_eq] at hrest
          obtain ⟨⟨he1, he2⟩, he3⟩ := hrest
          intro x y hxy
          rw [← he3]
          exact ih i2 hi2 f2 h2 x y (he2 ▸ ih i1 hi1 f1 h1 x y (he1.symm ▸ hxy))

private theorem mem_stepSet_of_foldl {steps : List RStepFact}
    {s0 : Std.HashSet (ObjectProperty × ObjectProperty)} {p : ObjectProperty × ObjectProperty}
    (h : p ∈ steps.foldl (fun acc f => acc.insert (f.r, f.s)) s0) :
    p ∈ s0 ∨ ∃ f ∈ steps, (f.r, f.s) = p := by
  induction steps generalizing s0 with
  | nil => exact .inl h
  | cons f rest ih =>
    rcases ih h with h' | ⟨f', hf', heq⟩
    · rcases Std.HashSet.mem_insert.mp h' with heq | hmem
      · exact .inr ⟨f, List.mem_cons_self .., (beq_iff_eq.mp heq)⟩
      · exact .inl hmem
    · exact .inr ⟨f', List.mem_cons_of_mem _ hf', heq⟩

private theorem getD_mem_toList_of_contains {κ ν : Type} [BEq κ] [LawfulBEq κ] [Hashable κ]
    {m : Std.HashMap κ (Array ν)} {k : κ} {v : ν} [BEq ν] [LawfulBEq ν]
    (h : (m.getD k #[]).contains v = true) :
    ∃ vs, (k, vs) ∈ m.toList ∧ v ∈ vs.toList := by
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  cases hk : m[k]? with
  | none => rw [hk] at h; simp at h
  | some vs =>
    rw [hk] at h
    exact ⟨vs, Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hk, array_contains_iff_u.mp h⟩

theorem RBoxInfo.hasSup_sound {o : Ontology} {α : Type}
    {base : ObjectProperty → α → α → Prop} {rb : RBoxInfo}
    (hchk : checkRBoxInfo o rb = true) {r s : ObjectProperty}
    (hs : rb.hasSup r s = true) :
    ∀ x y, RBoxClosure o base r x y → RBoxClosure o base s x y := by
  unfold RBoxInfo.hasSup at hs
  rcases Bool.or_eq_true _ _ |>.mp hs with heq | hmem
  · have := beq_iff_eq.mp heq; subst this; intro x y h; exact h
  · unfold checkRBoxInfo at hchk
    simp only [Bool.and_eq_true, allRangeSeq_iff, List.all_eq_true] at hchk
    obtain ⟨⟨⟨hsteps, hsound⟩, _⟩, _⟩ := hchk
    obtain ⟨vs, hkv, hv⟩ := getD_mem_toList_of_contains hmem
    have hsOk := array_all_iff_u.mp (hsound (r, vs) hkv) s hv
    rcases Bool.or_eq_true _ _ |>.mp hsOk with heq | hstep
    · have := beq_iff_eq.mp heq; subst this; intro x y h; exact h
    · have hmemSet : (r, s) ∈ rb.steps.foldl (fun (acc : Std.HashSet (ObjectProperty × ObjectProperty)) f => acc.insert (f.r, f.s)) {} :=
        Std.HashSet.contains_iff_mem.mp (by simpa using hstep)
      rw [← Array.foldl_toList] at hmemSet
      rcases mem_stepSet_of_foldl hmemSet with hbot | ⟨f, hf, heq⟩
      · simp at hbot
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hf
        have hidx' : idx < rb.steps.size := by simpa using hidx
        have hget : rb.steps[idx]? = some rb.steps[idx] := Array.getElem?_eq_getElem hidx'
        have hr : rb.steps[idx].r = r := congrArg Prod.fst heq
        have hs' : rb.steps[idx].s = s := congrArg Prod.snd heq
        intro x y hxy
        rw [← hs']
        exact checkRStepFact_sound (fun i hi => hsteps i (Nat.zero_le _) hi) idx rb.steps[idx] hget x y (hr.symm ▸ hxy)

theorem RBoxInfo.hasSup_refl (rb : RBoxInfo) (r : ObjectProperty) :
    rb.hasSup r r = true := by
  simp [RBoxInfo.hasSup]

theorem RBoxInfo.hasSup_conv {o : Ontology} {rb : RBoxInfo}
    (hchk : checkRBoxInfo o rb = true) {r s : ObjectProperty}
    (h : rb.hasSup r s = true) : rb.hasSup r.converse s.converse = true := by
  unfold RBoxInfo.hasSup at h
  rcases Bool.or_eq_true _ _ |>.mp h with heq | hmem
  · have := beq_iff_eq.mp heq; subst this; exact rb.hasSup_refl _
  · unfold checkRBoxInfo at hchk
    simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    obtain ⟨⟨_, htrans⟩, _⟩ := hchk
    obtain ⟨vs, hkv, hv⟩ := getD_mem_toList_of_contains hmem
    have h1 := array_all_iff_u.mp (htrans (r, vs) hkv) s hv
    simp only [Bool.and_eq_true] at h1
    exact h1.1.1

theorem RBoxInfo.hasSup_trans {o : Ontology} {rb : RBoxInfo}
    (hchk : checkRBoxInfo o rb = true) {r s t : ObjectProperty}
    (h1 : rb.hasSup r s = true) (h2 : rb.hasSup s t = true) : rb.hasSup r t = true := by
  unfold RBoxInfo.hasSup at h1 h2
  rcases Bool.or_eq_true _ _ |>.mp h1 with heq | hm1
  · have := beq_iff_eq.mp heq; subst this
    simpa [RBoxInfo.hasSup] using h2
  · rcases Bool.or_eq_true _ _ |>.mp h2 with heq | hm2
    · have := beq_iff_eq.mp heq; subst this
      simpa [RBoxInfo.hasSup] using Or.inr hm1
    · unfold checkRBoxInfo at hchk
      simp only [Bool.and_eq_true, List.all_eq_true] at hchk
      obtain ⟨⟨_, htrans⟩, _⟩ := hchk
      obtain ⟨vs, hkv, hv⟩ := getD_mem_toList_of_contains hm1
      have hrow := array_all_iff_u.mp (htrans (r, vs) hkv) s hv
      simp only [Bool.and_eq_true] at hrow
      exact array_all_iff_u.mp hrow.1.2 t (array_contains_iff_u.mp hm2)

theorem RBoxInfo.subs_complete {o : Ontology} {rb : RBoxInfo}
    (hchk : checkRBoxInfo o rb = true) {r s : ObjectProperty}
    (h : rb.hasSup r s = true) : r = s ∨ r ∈ (rb.subs.getD s #[]).toList := by
  unfold RBoxInfo.hasSup at h
  rcases Bool.or_eq_true _ _ |>.mp h with heq | hm
  · exact .inl (beq_iff_eq.mp heq)
  · unfold checkRBoxInfo at hchk
    simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    obtain ⟨⟨_, htrans⟩, _⟩ := hchk
    obtain ⟨vs, hkv, hv⟩ := getD_mem_toList_of_contains hm
    have hrow := array_all_iff_u.mp (htrans (r, vs) hkv) s hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrow
    rcases hrow.2 with rfl | hsub
    · exact .inl rfl
    · exact .inr (array_contains_iff_u.mp hsub)

/-- On a simple role `f`, every `RBoxClosure` edge comes from a single `base` edge
    (or its converse) along a 1-step subrole of `f`. -/
theorem rboxClosure_simple {o : Ontology} {α : Type}
    {base : ObjectProperty → α → α → Prop} {rb : RBoxInfo}
    (hchk : checkRBoxInfo o rb = true) {f : ObjectProperty}
    (hsimp : isSimpleRole rb f = true) :
    ∀ {s x y}, RBoxClosure o base s x y →
      (rb.hasSup s f = true →
        ∃ r, rb.hasSup r f = true ∧ (base r x y ∨ base r.converse y x)) ∧
      (rb.hasSup s.converse f = true →
        ∃ r, rb.hasSup r f = true ∧ (base r y x ∨ base r.converse x y)) := by
  have haxAll : ∀ ax ∈ o,
      (match ax with
       | .subObjectProperty r s =>
         Profile.objPropIRI s != bottomObjectProperty && rb.hasSup r s && rb.hasSup r.converse s.converse
       | .equivalentObjectProperties rs =>
         rs.all fun r => Profile.objPropIRI r != bottomObjectProperty &&
           rs.all fun s => rb.hasSup r s && rb.hasSup r.converse s.converse
       | .inverseObjectProperties r s =>
         Profile.objPropIRI r != bottomObjectProperty && Profile.objPropIRI s != bottomObjectProperty &&
         rb.hasSup r s.converse && rb.hasSup r.converse s &&
         rb.hasSup s r.converse && rb.hasSup s.converse r
       | .symmetricObjectProperty r =>
         Profile.objPropIRI r != bottomObjectProperty && rb.hasSup r r.converse && rb.hasSup r.converse r
       | .transitiveObjectProperty r =>
         Profile.objPropIRI r != bottomObjectProperty && rb.transRoles.contains r && rb.transRoles.contains r.converse
       | .subObjectPropertyChain rs s =>
         Profile.objPropIRI s != bottomObjectProperty &&
         match rs with
         | [] => rb.reflRoles.contains s && rb.reflRoles.contains s.converse
         | [r] => rb.hasSup r s && rb.hasSup r.converse s.converse
         | _ => false
       | .reflexiveObjectProperty r =>
         Profile.objPropIRI r != bottomObjectProperty && rb.reflRoles.contains r && rb.reflRoles.contains r.converse
       | _ => true) = true := by
    unfold checkRBoxInfo at hchk
    simp only [Bool.and_eq_true] at hchk
    have := array_all_iff_u.mp hchk.2
    intro ax hax; exact this ax (by simpa using hax)
  unfold isSimpleRole at hsimp
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hsimp
  obtain ⟨⟨⟨⟨_, _⟩, htop1⟩, htop2⟩, hnoTR⟩ := hsimp
  have htopNoSup : rb.hasSup (.named topObjectProperty) f = false ∧
      rb.hasSup (.inverse topObjectProperty) f = false := ⟨htop1, htop2⟩
  have hsubMem : ∀ r0, rb.hasSup r0 f = true → r0 ∈ ((rb.subs.getD f #[]).push f).toList := by
    intro r0 hr0
    rcases rb.subs_complete hchk hr0 with rfl | hsub
    · simp
    · simp [hsub]
  have hnoTrans : ∀ r0, rb.hasSup r0 f = true → rb.transRoles.contains r0 = false := by
    intro r0 hr0
    have h1 := array_all_iff_u.mp hnoTR r0 (hsubMem r0 hr0)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact h1.1
  have hnoRefl : ∀ r0, rb.hasSup r0 f = true → rb.reflRoles.contains r0 = false := by
    intro r0 hr0
    have h1 := array_all_iff_u.mp hnoTR r0 (hsubMem r0 hr0)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact h1.2
  intro s x y hrel
  induction hrel with
  | base hb =>
    rename_i r x y
    exact ⟨fun hs => ⟨r, hs, .inl hb⟩,
           fun hs => ⟨r.converse, hs, .inr (by simpa [objectProperty_converse_converse] using hb)⟩⟩
  | conv _ ih =>
    simpa [objectProperty_converse_converse] using And.intro ih.2 ih.1
  | top =>
    exact ⟨fun hs => (by rw [htopNoSup.1] at hs; cases hs),
           fun hs => (by change rb.hasSup (.inverse topObjectProperty) f = true at hs; rw [htopNoSup.2] at hs; cases hs)⟩
  | sub hax _ ih =>
    have h1 := haxAll _ hax
    simp only [Bool.and_eq_true] at h1
    exact ⟨fun hs => ih.1 (rb.hasSup_trans hchk h1.1.2 hs),
           fun hs => ih.2 (rb.hasSup_trans hchk h1.2 hs)⟩
  | equiv hax h1 h2 _ ih =>
    have he := haxAll _ hax
    have he1 := List.all_eq_true.mp he _ h1
    simp only [Bool.and_eq_true] at he1
    have he2 := List.all_eq_true.mp he1.2 _ h2
    simp only [Bool.and_eq_true] at he2
    exact ⟨fun hs => ih.1 (rb.hasSup_trans hchk he2.1 hs),
           fun hs => ih.2 (rb.hasSup_trans hchk he2.2 hs)⟩
  | inv_lr hax _ ih =>
    have hi := haxAll _ hax
    simp only [Bool.and_eq_true] at hi
    exact ⟨fun hs => ih.2 (rb.hasSup_trans hchk hi.1.1.2 hs),
           fun hs => ih.1 (rb.hasSup_trans hchk hi.1.1.1.2 hs)⟩
  | inv_rl hax _ ih =>
    have hi := haxAll _ hax
    simp only [Bool.and_eq_true] at hi
    exact ⟨fun hs => ih.2 (rb.hasSup_trans hchk hi.2 hs),
           fun hs => ih.1 (rb.hasSup_trans hchk hi.1.2 hs)⟩
  | symm hax _ ih =>
    have hsy := haxAll _ hax
    simp only [Bool.and_eq_true] at hsy
    exact ⟨fun hs => ih.2 (rb.hasSup_trans hchk hsy.2 hs),
           fun hs => ih.1 (rb.hasSup_trans hchk hsy.1.2 hs)⟩
  | @trans t _ _ _ hax _ _ _ _ =>
    have ht := haxAll _ hax
    simp only [Bool.and_eq_true] at ht
    exact ⟨fun hs => (by have := hnoTrans t hs; rw [ht.1.2] at this; cases this),
           fun hs => (by have := hnoTrans t.converse hs; rw [ht.2] at this; cases this)⟩
  | chain1 hax _ ih =>
    have hc := haxAll _ hax
    simp only [Bool.and_eq_true] at hc
    exact ⟨fun hs => ih.1 (rb.hasSup_trans hchk hc.2.1 hs),
           fun hs => ih.2 (rb.hasSup_trans hchk hc.2.2 hs)⟩
  | @chain0 s0 _ hax =>
    have hc := haxAll _ hax
    simp only [Bool.and_eq_true] at hc
    exact ⟨fun hs => (by have := hnoRefl s0 hs; rw [hc.2.1] at this; cases this),
           fun hs => (by have := hnoRefl s0.converse hs; rw [hc.2.2] at this; cases this)⟩
  | @refl r0 _ hax =>
    have hr := haxAll _ hax
    simp only [Bool.and_eq_true] at hr
    exact ⟨fun hs => (by have := hnoRefl r0 hs; rw [hr.1.2] at this; cases this),
           fun hs => (by have := hnoRefl r0.converse hs; rw [hr.2] at this; cases this)⟩

private theorem reusesParent_hitsAnyInvFunc {g : UnravelGraph} {pRs cRs : Array ObjectProperty}
    (h : g.reusesParent pRs cRs = true) : bundleHitsAnyInvFunc g pRs = true := by
  unfold UnravelGraph.reusesParent at h
  obtain ⟨r1, hr1, hf⟩ := array_any_iff_u.mp h
  obtain ⟨f, hfMem, hfOk⟩ := array_any_iff_u.mp hf
  simp only [Bool.and_eq_true] at hfOk
  unfold bundleHitsAnyInvFunc
  exact array_any_iff_u.mpr ⟨r1, hr1, array_any_iff_u.mpr ⟨f, hfMem, hfOk.1⟩⟩

private theorem reusesParent_hitsAnyFunc {g : UnravelGraph} {pRs cRs : Array ObjectProperty}
    (h : g.reusesParent pRs cRs = true) : bundleHitsAnyFunc g cRs = true := by
  unfold UnravelGraph.reusesParent at h
  obtain ⟨r1, _, hf⟩ := array_any_iff_u.mp h
  obtain ⟨f, _, hfOk⟩ := array_any_iff_u.mp hf
  simp only [Bool.and_eq_true] at hfOk
  obtain ⟨r2, hr2, hsup⟩ := array_any_iff_u.mp hfOk.2
  have hfIn : f ∈ ((g.rb.sups.getD r2 #[]).push r2).toList := by
    unfold RBoxInfo.hasSup at hsup
    rcases Bool.or_eq_true _ _ |>.mp hsup with heq | hmem
    · have := beq_iff_eq.mp heq; subst this; simp
    · simp [array_contains_iff_u.mp hmem]
  unfold bundleHitsAnyFunc
  exact array_any_iff_u.mpr ⟨r2, hr2, array_any_iff_u.mpr ⟨f, hfIn, hfOk.1⟩⟩

private theorem tip_baseEdge {g : UnravelGraph} {r : ObjectProperty} {x y : UnravelNode g}
    (h : g.baseEdge r x y) : g.projBase r x.tip y.tip := by
  rcases h with ⟨pRs, bIdx, h, hyEq, hr⟩ | ⟨pRs, bIdx, h, hxEq, rs, k, hbk, hreu, hr⟩ | ⟨rfl, hr⟩
  · left
    have hvy := y.property
    rw [hyEq] at hvy
    have htip : y.tip = h := by simp [UnravelNode.tip, hyEq, RawUnravelNode.tip]
    rw [htip]
    exact ⟨pRs, mem_of_getElem?_u hvy.2.1, hr⟩
  · right; left
    have hvx := x.property
    rw [hxEq] at hvx
    have htip : x.tip = h := by simp [UnravelNode.tip, hxEq, RawUnravelNode.tip]
    rw [htip]
    exact ⟨pRs, mem_of_getElem?_u hvx.2.1, rs, k, hbk, hreu, hr⟩
  · right; right; exact ⟨rfl, hr⟩

private theorem objectHolds_unravel_iff {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph}
    (hne : 0 < g.numNodes) (hnoBot : ∀ r x y, RBoxClosure o g.baseEdge r x y →
      Profile.objPropIRI r ≠ bottomObjectProperty)
    (r : ObjectProperty) (x y : UnravelNode g) :
    objectHolds (g.toInterpretation o dm hne) r x y ↔
      RBoxClosure o g.baseEdge r x y := by
  cases r with
  | named p =>
    simp only [objectHolds, UnravelGraph.toInterpretation]
    by_cases ht : p = topObjectProperty
    · subst ht; simp only [↓reduceIte, true_iff]; exact .top
    · by_cases hb : p = bottomObjectProperty
      · subst hb; simp only [ht, ↓reduceIte, false_iff]
        intro h; exact hnoBot _ _ _ h rfl
      · simp [ht, hb]
  | inverse p =>
    simp only [objectHolds, UnravelGraph.toInterpretation]
    by_cases ht : p = topObjectProperty
    · subst ht; simp only [↓reduceIte, true_iff]; exact .conv .top
    · by_cases hb : p = bottomObjectProperty
      · subst hb; simp only [ht, ↓reduceIte, false_iff]
        intro h; exact hnoBot _ _ _ h rfl
      · simp only [ht, hb, ↓reduceIte]
        exact rboxClosure_converse_iff.symm

private theorem checkUnravelConsistent_noBot {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) :
    ∀ (r : ObjectProperty) (x y : UnravelNode g), RBoxClosure o g.baseEdge r x y →
      Profile.objPropIRI r ≠ bottomObjectProperty := by
  unfold checkUnravelConsistent at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allRangePar_iff] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hrb⟩, hnodes⟩ := hc
  have haxAll : ∀ ax ∈ o,
      (match ax with
       | .subObjectProperty _ s => Profile.objPropIRI s != bottomObjectProperty
       | .equivalentObjectProperties rs => rs.all fun r => Profile.objPropIRI r != bottomObjectProperty
       | .inverseObjectProperties r s =>
         Profile.objPropIRI r != bottomObjectProperty && Profile.objPropIRI s != bottomObjectProperty
       | .symmetricObjectProperty r => Profile.objPropIRI r != bottomObjectProperty
       | .transitiveObjectProperty r => Profile.objPropIRI r != bottomObjectProperty
       | .subObjectPropertyChain _ s => Profile.objPropIRI s != bottomObjectProperty
       | .reflexiveObjectProperty r => Profile.objPropIRI r != bottomObjectProperty
       | _ => true) = true := by
    unfold checkRBoxInfo at hrb
    simp only [Bool.and_eq_true] at hrb
    have := array_all_iff_u.mp hrb.2
    intro ax hax
    have h1 := this ax (by simpa using hax)
    cases ax with
    | subObjectProperty _ _ => simp only [Bool.and_eq_true] at h1; exact h1.1.1
    | equivalentObjectProperties rs =>
      simp only [List.all_eq_true, Bool.and_eq_true] at h1 ⊢
      intro r hr; exact (h1 r hr).1
    | inverseObjectProperties _ _ =>
      simp only [Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1.1.1.1.1, h1.1.1.1.1.2⟩
    | symmetricObjectProperty _ => simp only [Bool.and_eq_true] at h1; exact h1.1.1
    | transitiveObjectProperty _ => simp only [Bool.and_eq_true] at h1; exact h1.1.1
    | subObjectPropertyChain _ _ => simp only [Bool.and_eq_true] at h1; exact h1.1
    | reflexiveObjectProperty _ => simp only [Bool.and_eq_true] at h1; exact h1.1.1
    | _ => rfl
  intro r x y hrel
  induction hrel with
  | @base r0 x0 y0 hb =>
    rcases hb with ⟨pRs, bIdx, h, hyEq, hr⟩ | ⟨pRs, bIdx, h, hxEq, rs, k, hbk, _, hr⟩ | ⟨rfl, hr⟩
    · have hvy := y0.property
      rw [hyEq] at hvy
      have hbnd := (hnodes x0.tip.val x0.tip.isLt).1.1.2
      have hitem := array_all_iff_u.mp hbnd (pRs, h.val) (mem_of_getElem?_u hvy.2.1)
      simp only [Bool.and_eq_true] at hitem
      have hrOk := array_all_iff_u.mp hitem.2 r0 hr
      simp only [Bool.and_eq_true, bne_iff_ne] at hrOk
      exact hrOk.1.1.1.1
    · have hbnd := (hnodes h.val h.isLt).1.1.2
      have hitem := array_all_iff_u.mp hbnd (rs, k) hbk
      simp only [Bool.and_eq_true] at hitem
      have hrOk := array_all_iff_u.mp hitem.2 r0 hr
      simp only [Bool.and_eq_true, bne_iff_ne] at hrOk
      exact hrOk.1.1.1.1
    · have hself := (hnodes x0.tip.val x0.tip.isLt).2
      have hrOk := array_all_iff_u.mp hself r0 hr
      simp only [Bool.and_eq_true, bne_iff_ne] at hrOk
      exact hrOk.1.1.1.1
  | @conv r0 _ _ _ ih =>
    cases r0 <;> exact ih
  | top => simp [Profile.objPropIRI, topObjectProperty, bottomObjectProperty]
  | sub hax _ _ => exact bne_iff_ne.mp (haxAll _ hax)
  | equiv hax _ h2 _ _ =>
    have := List.all_eq_true.mp (haxAll _ hax) _ h2
    exact bne_iff_ne.mp this
  | inv_lr hax _ _ => exact bne_iff_ne.mp ((Bool.and_eq_true _ _).mp (haxAll _ hax)).2
  | inv_rl hax _ _ => exact bne_iff_ne.mp ((Bool.and_eq_true _ _).mp (haxAll _ hax)).1
  | symm hax _ _ => exact bne_iff_ne.mp (haxAll _ hax)
  | trans hax _ _ _ _ => exact bne_iff_ne.mp (haxAll _ hax)
  | chain1 hax _ _ => exact bne_iff_ne.mp (haxAll _ hax)
  | chain0 hax => exact bne_iff_ne.mp (haxAll _ hax)
  | refl hax => exact bne_iff_ne.mp (haxAll _ hax)

private theorem checkUnravelConsistent_rb {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) : checkRBoxInfo o g.rb = true := by
  unfold checkUnravelConsistent at hc
  simp only [Bool.and_eq_true] at hc
  exact hc.1.2

private theorem checkUnravelConsistent_hne {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) : 0 < g.numNodes := by
  unfold checkUnravelConsistent at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.1.1.1.1.1.1.1

private theorem checkUnravelConsistent_cls_mem {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) {c : IRI} {h : Nat}
    (hh : h < g.numNodes) (hct : (g.nodeClasses.getD h {}).contains c = true)
    (hnt : c ≠ thing) (hnn : c ≠ nothing) :
    h ∈ (g.clsNodes.getD c #[]).toList := by
  unfold checkUnravelConsistent at hc
  simp only [Bool.and_eq_true, allRangePar_iff] at hc
  have h1 := (hc.2 h hh).1.1.1
  have h2 := List.all_eq_true.mp h1 c (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hct))
  simp only [Bool.or_eq_true, beq_iff_eq] at h2
  rcases h2 with (rfl | rfl) | hbin
  · exact absurd rfl hnt
  · exact absurd rfl hnn
  · exact binSearchContains_mem hbin

private theorem checkUnravelConsistent_inBundle {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) {p k : Nat} {rs : Array ObjectProperty}
    (hp : p < g.numNodes) (hmem : (rs, k) ∈ (g.bundles.getD p #[]).toList) :
    k < g.numNodes ∧ (bundleHitsAnyInvFunc g rs = true → (p, rs) ∈ (g.inBundles.getD k #[]).toList) := by
  unfold checkUnravelConsistent at hc
  simp only [Bool.and_eq_true, allRangePar_iff] at hc
  have h1 := (hc.2 p hp).1.1.2
  have h2 := array_all_iff_u.mp h1 (rs, k) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h2
  refine ⟨h2.1.1, fun hinv => ?_⟩
  rcases h2.1.2 with hfalse | hcon
  · rw [hinv] at hfalse; cases hfalse
  · exact array_contains_iff_u.mp hcon

private theorem checkUnravelConsistent_proj {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) {r : ObjectProperty} {u v : Fin g.numNodes}
    (hp : g.projBase r u v) :
    v.val ∈ ((g.projOut.getD u.val {}).getD r #[]).toList ∧
    u.val ∈ ((g.projIn.getD v.val {}).getD r #[]).toList ∧
    u.val ∈ ((g.projOut.getD v.val {}).getD r.converse #[]).toList ∧
    v.val ∈ ((g.projIn.getD u.val {}).getD r.converse #[]).toList := by
  have hc0 := hc
  unfold checkUnravelConsistent at hc
  simp only [Bool.and_eq_true, allRangePar_iff] at hc
  rcases hp with ⟨rs, hbk, hr⟩ | ⟨pRs, hpb, rs, k, hbk, hreu, hr⟩ | ⟨rfl, hr⟩
  · have h1 := array_all_iff_u.mp (hc.2 u.val u.isLt).1.1.2 (rs, v.val) hbk
    simp only [Bool.and_eq_true] at h1
    have h2 := array_all_iff_u.mp h1.2 r hr
    simp only [Bool.and_eq_true] at h2
    exact ⟨binSearchContains_mem h2.1.1.1.2, binSearchContains_mem h2.1.1.2,
           binSearchContains_mem h2.1.2, binSearchContains_mem h2.2⟩
  · have hin : (v.val, pRs) ∈ (g.inBundles.getD u.val #[]).toList :=
      (checkUnravelConsistent_inBundle hc0 v.isLt hpb).2 (reusesParent_hitsAnyInvFunc hreu)
    have h1 := array_all_iff_u.mp (hc.2 u.val u.isLt).1.2 (rs, k) hbk
    have hbf := reusesParent_hitsAnyFunc hreu
    simp only [Bool.or_eq_true, Bool.not_eq_true', hbf, Bool.true_eq_false, false_or] at h1
    have h2 := array_all_iff_u.mp h1 (v.val, pRs) hin
    simp only [Bool.or_eq_true, Bool.not_eq_true', hreu, Bool.true_eq_false, false_or] at h2
    have h3 := array_all_iff_u.mp h2 r hr
    simp only [Bool.and_eq_true] at h3
    exact ⟨binSearchContains_mem h3.1.1.1, binSearchContains_mem h3.1.1.2,
           binSearchContains_mem h3.1.2, binSearchContains_mem h3.2⟩
  · have h1 := array_all_iff_u.mp (hc.2 u.val u.isLt).2 r hr
    simp only [Bool.and_eq_true] at h1
    exact ⟨binSearchContains_mem h1.1.1.1.2, binSearchContains_mem h1.1.1.2,
           binSearchContains_mem h1.1.2, binSearchContains_mem h1.2⟩

private theorem bundleHitsInvFunc_hitsAnyInvFunc {g : UnravelGraph} {f : ObjectProperty}
    {rs : Array ObjectProperty} (hfSet : g.funcRoleSet.contains f = true)
    (h : bundleHitsInvFunc g.rb f rs = true) : bundleHitsAnyInvFunc g rs = true := by
  unfold bundleHitsInvFunc at h
  obtain ⟨r, hr, hsup⟩ := array_any_iff_u.mp h
  have hfIn : f ∈ ((g.rb.sups.getD r.converse #[]).push r.converse).toList := by
    unfold RBoxInfo.hasSup at hsup
    rcases Bool.or_eq_true _ _ |>.mp hsup with heq | hmem
    · have := beq_iff_eq.mp heq; subst this; simp
    · simp [array_contains_iff_u.mp hmem]
  unfold bundleHitsAnyInvFunc
  exact array_any_iff_u.mpr ⟨r, hr, array_any_iff_u.mpr ⟨f, hfIn, hfSet⟩⟩

private theorem foldl_count_unique {α : Type} {xs : Array α} {p : α → Bool}
    (hle : xs.foldl (fun cnt b => if p b then cnt + 1 else cnt) 0 ≤ 1)
    {i j : Nat} (hi : i < xs.size) (hj : j < xs.size)
    (hpi : p xs[i] = true) (hpj : p xs[j] = true) : i = j := by
  have hcnt : ∀ (L : List α) (acc : Nat),
      L.foldl (fun cnt b => if p b then cnt + 1 else cnt) acc = acc + (L.filter p).length := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons a tl ih =>
      intro acc
      simp only [List.foldl_cons, List.filter_cons, ih]
      cases p a <;> simp <;> omega
  rw [← Array.foldl_toList, hcnt, Nat.zero_add] at hle
  -- If `i ≠ j`, the filter has length ≥ 2
  apply Classical.byContradiction
  intro hne
  have h2 : ∀ (L : List α) (a b : Nat) (ha : a < L.length) (hb : b < L.length), a < b →
      p (L[a]'ha) = true → p (L[b]'hb) = true → 2 ≤ (L.filter p).length := by
    intro L
    induction L with
    | nil => intro a _ ha; cases ha
    | cons hd tl ih =>
      intro a b ha hb hlt hpa hpb
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          simp only [List.getElem_cons_zero] at hpa
          simp only [List.getElem_cons_succ] at hpb
          simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons]
          have hb' : b' < tl.length := by simpa using hb
          have hmem : tl[b']'hb' ∈ tl.filter p :=
            List.mem_filter.mpr ⟨List.getElem_mem hb', hpb⟩
          have hpos : 0 < (tl.filter p).length := List.length_pos_of_mem hmem
          omega
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          simp only [List.getElem_cons_succ] at hpa hpb
          have hsub := ih a' b' (by simpa using ha) (by simpa using hb) (by omega) hpa hpb
          simp only [List.filter_cons]
          cases p hd <;> simp <;> omega
  have hi' : i < xs.toList.length := by simpa using hi
  have hj' : j < xs.toList.length := by simpa using hj
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := h2 xs.toList i j hi' hj' hlt hpi hpj; omega
  · have := h2 xs.toList j i hj' hi' hgt hpj hpi; omega

private theorem array_not_isEmpty_of_mem {α : Type} {xs : Array α} {a : α}
    (h : a ∈ xs.toList) : (!xs.isEmpty) = true := by
  cases xs with
  | mk l =>
    cases l with
    | nil => cases h
    | cons _ _ => rfl

/-- Soundness of `checkFuncOnGraph`: `f` is functional across the entire infinite tree `UnravelNode g`. -/
theorem checkFuncOnGraph_sound {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) {f : ObjectProperty}
    (hf : checkFuncOnGraph g f = true) :
    ∀ x y₁ y₂ : UnravelNode g,
      RBoxClosure o g.baseEdge f x y₁ → RBoxClosure o g.baseEdge f x y₂ → y₁ = y₂ := by
  have hrb := checkUnravelConsistent_rb hc
  unfold checkFuncOnGraph at hf
  dsimp only at hf
  simp only [Bool.and_eq_true, allRangeSeq_iff] at hf
  obtain ⟨⟨hfSet, hsimp⟩, hnodes⟩ := hf
  let fSubs := (g.rb.subs.getD f #[]).push f
  have hfSubMem : ∀ r, g.rb.hasSup r f = true → r ∈ fSubs.toList := by
    intro r hr
    rcases g.rb.subs_complete hrb hr with rfl | hsub
    · simp [fSubs]
    · simp [fSubs, hsub]
  have hhasProj : ∀ (x y : UnravelNode g), RBoxClosure o g.baseEdge f x y →
      fSubs.any (fun r0 => !((g.projOut.getD x.tip.val {}).getD r0 #[]).isEmpty) = true := by
    intro x y hrel
    obtain ⟨r, hrSup, hdir⟩ := (rboxClosure_simple hrb hsimp hrel).1 (g.rb.hasSup_refl f)
    refine array_any_iff_u.mpr ⟨r, hfSubMem r hrSup, ?_⟩
    rcases hdir with hfwd | hbwd
    · exact array_not_isEmpty_of_mem (checkUnravelConsistent_proj hc (tip_baseEdge hfwd)).1
    · have hp := (checkUnravelConsistent_proj hc (tip_baseEdge hbwd)).2.2.1
      rw [objectProperty_converse_converse] at hp
      exact array_not_isEmpty_of_mem hp
  have hnodeActive : ∀ (x y : UnravelNode g), RBoxClosure o g.baseEdge f x y →
      (((g.selfLoops.getD x.tip.val #[]).all fun r => !g.rb.hasSup r f && !g.rb.hasSup r.converse f) = true ∧
       ((g.bundles.getD x.tip.val #[]).foldl (fun cnt b => if bundleYieldsChildFunc g f fSubs b then cnt + 1 else cnt) 0 ≤ 1)) ∧
      ((g.inBundles.getD x.tip.val #[]).all fun (_, pRs) =>
        !(bundleHitsInvFunc g.rb f pRs ||
          (g.bundles.getD x.tip.val #[]).any fun (crs, _) => g.reusesParent pRs crs && bundleHitsFunc g.rb f crs) ||
        (g.bundles.getD x.tip.val #[]).all fun b =>
          g.reusesParent pRs b.1 || !bundleYieldsChildFunc g f fSubs b) = true := by
    intro x y hrel
    have hact := hhasProj x y hrel
    dsimp only [fSubs] at hact
    have hn := hnodes x.tip.val (Nat.zero_le _) x.tip.isLt
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hn
    exact hn
  -- Classify any `f`-neighbor `y` of `x` as either `parent` (when `x = child`) or a unique child `bIdx`
  have hclassify : ∀ (x y : UnravelNode g), RBoxClosure o g.baseEdge f x y →
      (∃ (pRs : Array ObjectProperty) (bIdx : Nat) (hx : Fin g.numNodes),
        x.val = .child y.val pRs bIdx hx ∧
        (bundleHitsInvFunc g.rb f pRs = true ∨
         (g.bundles.getD hx.val #[]).any (fun (crs, _) => g.reusesParent pRs crs && bundleHitsFunc g.rb f crs) = true)) ∨
      (∃ (cRs : Array ObjectProperty) (bIdx : Nat) (hy : Fin g.numNodes),
        y.val = .child x.val cRs bIdx hy ∧
        bundleYieldsChildFunc g f fSubs (cRs, hy.val) = true) := by
    intro x y hrel
    obtain ⟨r, hrSup, hdir⟩ := (rboxClosure_simple hrb hsimp hrel).1 (g.rb.hasSup_refl f)
    have hselfNo := (hnodeActive x y hrel).1.1
    rcases hdir with hfwd | hbwd
    · rcases hfwd with ⟨cRs, bIdx, hy, hyEq, hrIn⟩ | ⟨pRs, bIdx, hx, hxEq, rs, k, hbk, hreu, hrIn⟩ | ⟨rfl, hrIn⟩
      · right
        refine ⟨cRs, bIdx, hy, hyEq, ?_⟩
        unfold bundleYieldsChildFunc bundleHitsFunc
        simp only [Bool.or_eq_true]
        left
        exact array_any_iff_u.mpr ⟨r, hrIn, hrSup⟩
      · left
        refine ⟨pRs, bIdx, hx, hxEq, .inr ?_⟩
        exact array_any_iff_u.mpr ⟨(rs, k), hbk, by
          simp only [Bool.and_eq_true, hreu, true_and]
          exact array_any_iff_u.mpr ⟨r, hrIn, hrSup⟩⟩
      · have hbad := array_all_iff_u.mp hselfNo r hrIn
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbad
        rw [hrSup] at hbad; cases hbad.1
    · rcases hbwd with ⟨pRs, bIdx, hx, hxEq, hrIn⟩ | ⟨cRs, bIdx, hy, hyEq, rs, k, hbk, hreu, hrIn⟩ | ⟨rfl, hrIn⟩
      · left
        refine ⟨pRs, bIdx, hx, hxEq, .inl ?_⟩
        exact array_any_iff_u.mpr ⟨r.converse, hrIn, by
          simpa [objectProperty_converse_converse] using hrSup⟩
      · right
        refine ⟨cRs, bIdx, hy, hyEq, ?_⟩
        unfold bundleYieldsChildFunc childCanReuseInvFunc
        simp only [Bool.or_eq_true, Bool.and_eq_true]
        right
        have hyTip : y.tip = hy := by simp [UnravelNode.tip, hyEq, RawUnravelNode.tip]
        have hpOut := (checkUnravelConsistent_proj hc (tip_baseEdge (.inr (.inl ⟨cRs, bIdx, hy, hyEq, rs, k, hbk, hreu, hrIn⟩)))).1
        rw [hyTip] at hpOut
        refine ⟨⟨reusesParent_hitsAnyInvFunc hreu,
                 array_any_iff_u.mpr ⟨r, hfSubMem r hrSup, array_not_isEmpty_of_mem hpOut⟩⟩, ?_⟩
        exact array_any_iff_u.mpr ⟨(rs, k), hbk, by
          simp only [Bool.and_eq_true, hreu, true_and]
          exact array_any_iff_u.mpr ⟨r.converse, hrIn, by
            simpa [objectProperty_converse_converse] using hrSup⟩⟩
      · have hbad := array_all_iff_u.mp hselfNo r.converse hrIn
        simp only [Bool.and_eq_true, Bool.not_eq_true', objectProperty_converse_converse] at hbad
        rw [hrSup] at hbad; cases hbad.2
  have hparInv : ∀ {hx : Fin g.numNodes} {pRs : Array ObjectProperty},
      (bundleHitsInvFunc g.rb f pRs = true ∨
       (g.bundles.getD hx.val #[]).any (fun (crs, _) => g.reusesParent pRs crs && bundleHitsFunc g.rb f crs) = true) →
      bundleHitsAnyInvFunc g pRs = true := by
    intro hx pRs hpar
    rcases hpar with h1 | h2
    · exact bundleHitsInvFunc_hitsAnyInvFunc hfSet h1
    · obtain ⟨⟨crs, _⟩, _, hok⟩ := array_any_iff_u.mp h2
      simp only [Bool.and_eq_true] at hok
      exact reusesParent_hitsAnyInvFunc hok.1
  intro x y₁ y₂ h1 h2
  have hnx := hnodeActive x y₁ h1
  rcases hclassify x y₁ h1 with ⟨pRs1, bIdx1, hx1, hxEq1, hpar1⟩ | ⟨cRs1, bIdx1, hy1, hyEq1, hch1⟩
  · rcases hclassify x y₂ h2 with ⟨pRs2, bIdx2, hx2, hxEq2, _⟩ | ⟨cRs2, bIdx2, hy2, hyEq2, hch2⟩
    · rw [hxEq1] at hxEq2
      have hval : y₁.val = y₂.val := by injection hxEq2
      exact Subtype.ext hval
    · have hvx := x.property; rw [hxEq1] at hvx
      have hvy2 := y₂.property; rw [hyEq2] at hvy2
      have hxtip : x.tip = hx1 := by simp [UnravelNode.tip, hxEq1, RawUnravelNode.tip]
      have hinP : (y₁.tip.val, pRs1) ∈ (g.inBundles.getD hx1.val #[]).toList :=
        (checkUnravelConsistent_inBundle hc y₁.tip.isLt (mem_of_getElem?_u hvx.2.1)).2 (hparInv hpar1)
      rw [hxtip] at hnx
      have hparOk := array_all_iff_u.mp hnx.2 (y₁.tip.val, pRs1) hinP
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hparOk
      have hparTrue : (bundleHitsInvFunc g.rb f pRs1 ||
          (g.bundles.getD hx1.val #[]).any fun (crs, _) => g.reusesParent pRs1 crs && bundleHitsFunc g.rb f crs) = true := by
        simp only [Bool.or_eq_true]; exact hpar1
      rcases hparOk with hfalse | hallB
      · rw [hparTrue] at hfalse; cases hfalse
      · have hget2 := hvy2.2.1
        rw [show x.val.tip = hx1 from hxtip] at hget2
        have hbMem : (cRs2, hy2.val) ∈ (g.bundles.getD hx1.val #[]).toList := mem_of_getElem?_u hget2
        have hok := array_all_iff_u.mp hallB (cRs2, hy2.val) hbMem
        have hnotReu := hvy2.2.2
        rw [hxEq1] at hnotReu
        simp only [Bool.or_eq_true, Bool.not_eq_true', hnotReu, hch2] at hok
        cases hok <;> cases ‹_›
  · rcases hclassify x y₂ h2 with ⟨pRs2, bIdx2, hx2, hxEq2, hpar2⟩ | ⟨cRs2, bIdx2, hy2, hyEq2, hch2⟩
    · have hvx := x.property; rw [hxEq2] at hvx
      have hvy1 := y₁.property; rw [hyEq1] at hvy1
      have hxtip : x.tip = hx2 := by simp [UnravelNode.tip, hxEq2, RawUnravelNode.tip]
      have hinP : (y₂.tip.val, pRs2) ∈ (g.inBundles.getD hx2.val #[]).toList :=
        (checkUnravelConsistent_inBundle hc y₂.tip.isLt (mem_of_getElem?_u hvx.2.1)).2 (hparInv hpar2)
      rw [hxtip] at hnx
      have hparOk := array_all_iff_u.mp hnx.2 (y₂.tip.val, pRs2) hinP
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hparOk
      have hparTrue : (bundleHitsInvFunc g.rb f pRs2 ||
          (g.bundles.getD hx2.val #[]).any fun (crs, _) => g.reusesParent pRs2 crs && bundleHitsFunc g.rb f crs) = true := by
        simp only [Bool.or_eq_true]; exact hpar2
      rcases hparOk with hfalse | hallB
      · rw [hparTrue] at hfalse; cases hfalse
      · have hget1 := hvy1.2.1
        rw [show x.val.tip = hx2 from hxtip] at hget1
        have hbMem : (cRs1, hy1.val) ∈ (g.bundles.getD hx2.val #[]).toList := mem_of_getElem?_u hget1
        have hok := array_all_iff_u.mp hallB (cRs1, hy1.val) hbMem
        have hnotReu := hvy1.2.2
        rw [hxEq2] at hnotReu
        simp only [Bool.or_eq_true, Bool.not_eq_true', hnotReu, hch1] at hok
        cases hok <;> cases ‹_›
    · have hvy1 := y₁.property; rw [hyEq1] at hvy1
      have hvy2 := y₂.property; rw [hyEq2] at hvy2
      have hget1 : (g.bundles.getD x.tip.val #[])[bIdx1]? = some (cRs1, hy1.val) := hvy1.2.1
      have hget2 : (g.bundles.getD x.tip.val #[])[bIdx2]? = some (cRs2, hy2.val) := hvy2.2.1
      obtain ⟨hlt1, heq1⟩ := Array.getElem?_eq_some_iff.mp hget1
      obtain ⟨hlt2, heq2⟩ := Array.getElem?_eq_some_iff.mp hget2
      have hbi : bIdx1 = bIdx2 :=
        foldl_count_unique hnx.1.2 hlt1 hlt2 (heq1 ▸ hch1) (heq2 ▸ hch2)
      subst hbi
      rw [hget1] at hget2
      have hpair := Option.some.inj hget2
      have hcEq : cRs1 = cRs2 := congrArg Prod.fst hpair
      have hhEq : hy1.val = hy2.val := congrArg Prod.snd hpair
      subst hcEq
      have hhy : hy1 = hy2 := Fin.ext hhEq
      subst hhy
      exact Subtype.ext (hyEq1.trans hyEq2.symm)

private theorem mem_foldl_insert_op {xs : List ObjectProperty} {s0 : Std.HashSet ObjectProperty}
    {v : ObjectProperty} :
    v ∈ xs.foldl (fun s x => s.insert x) s0 ↔ v ∈ s0 ∨ v ∈ xs := by
  induction xs generalizing s0 with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((rfl | h) | h)
      · exact .inr (.inl rfl)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | rfl | h)
      · exact .inl (.inr h)
      · exact .inl (.inl rfl)
      · exact .inr h

/-- Soundness of `checkReachClosedTrans`: any `RBoxClosure o g.projBase s u v` with `s ⊑*_1 r`
    maps `v ∈ targets` or `v ∈ reach` to `u ∈ reach`. -/
theorem checkReachClosedTrans_sound {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) {r : ObjectProperty}
    {targets : Array Nat} {reach : Std.HashSet Nat}
    (hclosed : checkReachClosedTrans g r targets reach = true) :
    ∀ {s : ObjectProperty} {u v : Fin g.numNodes},
      RBoxClosure o g.projBase s u v →
      (g.rb.hasSup s r = true →
        (v.val ∈ targets.toList → reach.contains u.val = true) ∧
        (reach.contains v.val = true → reach.contains u.val = true)) ∧
      (g.rb.hasSup s.converse r = true →
        (u.val ∈ targets.toList → reach.contains v.val = true) ∧
        (reach.contains u.val = true → reach.contains v.val = true)) := by
  have hrb := checkUnravelConsistent_rb hc
  have haxAll : ∀ ax ∈ o,
      (match ax with
       | .subObjectProperty a b =>
         Profile.objPropIRI b != bottomObjectProperty && g.rb.hasSup a b && g.rb.hasSup a.converse b.converse
       | .equivalentObjectProperties rs =>
         rs.all fun a => Profile.objPropIRI a != bottomObjectProperty &&
           rs.all fun b => g.rb.hasSup a b && g.rb.hasSup a.converse b.converse
       | .inverseObjectProperties a b =>
         Profile.objPropIRI a != bottomObjectProperty && Profile.objPropIRI b != bottomObjectProperty &&
         g.rb.hasSup a b.converse && g.rb.hasSup a.converse b &&
         g.rb.hasSup b a.converse && g.rb.hasSup b.converse a
       | .symmetricObjectProperty a =>
         Profile.objPropIRI a != bottomObjectProperty && g.rb.hasSup a a.converse && g.rb.hasSup a.converse a
       | .transitiveObjectProperty a =>
         Profile.objPropIRI a != bottomObjectProperty && g.rb.transRoles.contains a && g.rb.transRoles.contains a.converse
       | .subObjectPropertyChain rs b =>
         Profile.objPropIRI b != bottomObjectProperty &&
         match rs with
         | [] => g.rb.reflRoles.contains b && g.rb.reflRoles.contains b.converse
         | [a] => g.rb.hasSup a b && g.rb.hasSup a.converse b.converse
         | _ => false
       | .reflexiveObjectProperty a =>
         Profile.objPropIRI a != bottomObjectProperty && g.rb.reflRoles.contains a && g.rb.reflRoles.contains a.converse
       | _ => true) = true := by
    unfold checkRBoxInfo at hrb
    simp only [Bool.and_eq_true] at hrb
    have := array_all_iff_u.mp hrb.2
    intro ax hax; exact this ax (by simpa using hax)
  unfold checkReachClosedTrans at hclosed
  dsimp only at hclosed
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hclosed
  obtain ⟨⟨⟨⟨htop1, htop2⟩, hbase⟩, hstep⟩, hrefl⟩ := hclosed
  let relRoles := (g.rb.subs.getD r #[]).push r
  let relSet : Std.HashSet ObjectProperty := relRoles.foldl (fun s x => s.insert x) {}
  have hrelMem : ∀ s, g.rb.hasSup s r = true → s ∈ relRoles.toList := by
    intro s hs
    rcases g.rb.subs_complete hrb hs with rfl | hsub
    · simp [relRoles]
    · simp [relRoles, hsub]
  have hrelSetMem : ∀ s, g.rb.hasSup s r = true → relSet.contains s = true := by
    intro s hs
    apply Std.HashSet.contains_iff_mem.mpr
    show s ∈ relRoles.foldl (fun (acc : Std.HashSet ObjectProperty) x => acc.insert x) {}
    rw [← Array.foldl_toList, mem_foldl_insert_op]
    exact .inr (hrelMem s hs)
  have hcheckNodeApply : ∀ {k : Nat} {s : ObjectProperty} {h : Nat},
      (let kIn := g.projIn.getD k {}
       if kIn.size ≤ relRoles.size then
         kIn.toList.all fun (s, hs) => !relSet.contains s || hs.all fun h => reach.contains h
       else
         relRoles.all fun s => (kIn.getD s #[]).all fun h => reach.contains h) = true →
      g.rb.hasSup s r = true →
      h ∈ ((g.projIn.getD k {}).getD s #[]).toList →
      reach.contains h = true := by
    intro k s h hcn hsr hmem
    dsimp only at hcn
    split at hcn
    · rw [Std.HashMap.getD_eq_getD_getElem?] at hmem
      cases hget : (g.projIn.getD k {})[s]? with
      | none => rw [hget] at hmem; simp at hmem
      | some hs =>
        rw [hget] at hmem
        have hkv : (s, hs) ∈ (g.projIn.getD k {}).toList :=
          Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget
        have hrow := List.all_eq_true.mp hcn (s, hs) hkv
        have hsrS := hrelSetMem s hsr
        simp only [Bool.or_eq_true, Bool.not_eq_true', hsrS, Bool.true_eq_false, false_or] at hrow
        exact array_all_iff_u.mp hrow h hmem
    · exact array_all_iff_u.mp (array_all_iff_u.mp hcn s (hrelMem s hsr)) h hmem
  intro s u v hrel
  induction hrel with
  | base hb =>
    rename_i s u v
    have hproj := checkUnravelConsistent_proj hc hb
    constructor
    · intro hsr
      exact ⟨fun hv => hcheckNodeApply (array_all_iff_u.mp hbase v.val hv) hsr hproj.2.1,
             fun hv => hcheckNodeApply (List.all_eq_true.mp hstep v.val (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hv))) hsr hproj.2.1⟩
    · intro hsr
      exact ⟨fun hu => hcheckNodeApply (array_all_iff_u.mp hbase u.val hu) hsr hproj.2.2.2,
             fun hu => hcheckNodeApply (List.all_eq_true.mp hstep u.val (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hu))) hsr hproj.2.2.2⟩
  | conv _ ih =>
    simpa [objectProperty_converse_converse] using And.intro ih.2 ih.1
  | top =>
    exact ⟨fun hs => (by rw [htop1] at hs; cases hs),
           fun hs => (by change g.rb.hasSup (.inverse topObjectProperty) r = true at hs; rw [htop2] at hs; cases hs)⟩
  | sub hax _ ih =>
    have h1 := haxAll _ hax; simp only [Bool.and_eq_true] at h1
    exact ⟨fun hsr => ih.1 (g.rb.hasSup_trans hrb h1.1.2 hsr),
           fun hsr => ih.2 (g.rb.hasSup_trans hrb h1.2 hsr)⟩
  | equiv hax h1 h2 _ ih =>
    have he := haxAll _ hax
    have he1 := List.all_eq_true.mp he _ h1; simp only [Bool.and_eq_true] at he1
    have he2 := List.all_eq_true.mp he1.2 _ h2; simp only [Bool.and_eq_true] at he2
    exact ⟨fun hsr => ih.1 (g.rb.hasSup_trans hrb he2.1 hsr),
           fun hsr => ih.2 (g.rb.hasSup_trans hrb he2.2 hsr)⟩
  | inv_lr hax _ ih =>
    have hi := haxAll _ hax; simp only [Bool.and_eq_true] at hi
    exact ⟨fun hsr => ih.2 (g.rb.hasSup_trans hrb hi.1.1.2 hsr),
           fun hsr => ih.1 (g.rb.hasSup_trans hrb hi.1.1.1.2 hsr)⟩
  | inv_rl hax _ ih =>
    have hi := haxAll _ hax; simp only [Bool.and_eq_true] at hi
    exact ⟨fun hsr => ih.2 (g.rb.hasSup_trans hrb hi.2 hsr),
           fun hsr => ih.1 (g.rb.hasSup_trans hrb hi.1.2 hsr)⟩
  | symm hax _ ih =>
    have hsy := haxAll _ hax; simp only [Bool.and_eq_true] at hsy
    exact ⟨fun hsr => ih.2 (g.rb.hasSup_trans hrb hsy.2 hsr),
           fun hsr => ih.1 (g.rb.hasSup_trans hrb hsy.1.2 hsr)⟩
  | trans _ _ _ ih1 ih2 =>
    exact ⟨fun hsr => ⟨fun hz => (ih1.1 hsr).2 ((ih2.1 hsr).1 hz),
                       fun hz => (ih1.1 hsr).2 ((ih2.1 hsr).2 hz)⟩,
           fun hsr => ⟨fun hx => (ih2.2 hsr).2 ((ih1.2 hsr).1 hx),
                       fun hx => (ih2.2 hsr).2 ((ih1.2 hsr).2 hx)⟩⟩
  | chain1 hax _ ih =>
    have hc1 := haxAll _ hax; simp only [Bool.and_eq_true] at hc1
    exact ⟨fun hsr => ih.1 (g.rb.hasSup_trans hrb hc1.2.1 hsr),
           fun hsr => ih.2 (g.rb.hasSup_trans hrb hc1.2.2 hsr)⟩
  | chain0 hax =>
    rename_i s0 x
    have hax0 := haxAll _ hax; simp only [Bool.and_eq_true] at hax0
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hrefl
    constructor
    · intro hsr
      refine ⟨fun hx => ?_, fun hx => hx⟩
      rcases hrefl with hno | hall
      · have : relRoles.any (fun s => g.rb.reflRoles.contains s) = true :=
          array_any_iff_u.mpr ⟨s0, hrelMem s0 hsr, hax0.2.1⟩
        rw [this] at hno; cases hno
      · exact array_all_iff_u.mp hall x.val hx
    · intro hsr
      refine ⟨fun hx => ?_, fun hx => hx⟩
      rcases hrefl with hno | hall
      · have : relRoles.any (fun s => g.rb.reflRoles.contains s) = true :=
          array_any_iff_u.mpr ⟨s0.converse, hrelMem s0.converse hsr, hax0.2.2⟩
        rw [this] at hno; cases hno
      · exact array_all_iff_u.mp hall x.val hx
  | refl hax =>
    rename_i s0 x
    have hax0 := haxAll _ hax; simp only [Bool.and_eq_true] at hax0
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hrefl
    constructor
    · intro hsr
      refine ⟨fun hx => ?_, fun hx => hx⟩
      rcases hrefl with hno | hall
      · have : relRoles.any (fun s => g.rb.reflRoles.contains s) = true :=
          array_any_iff_u.mpr ⟨s0, hrelMem s0 hsr, hax0.1.2⟩
        rw [this] at hno; cases hno
      · exact array_all_iff_u.mp hall x.val hx
    · intro hsr
      refine ⟨fun hx => ?_, fun hx => hx⟩
      rcases hrefl with hno | hall
      · have : relRoles.any (fun s => g.rb.reflRoles.contains s) = true :=
          array_any_iff_u.mpr ⟨s0.converse, hrelMem s0.converse hsr, hax0.2⟩
        rw [this] at hno; cases hno
      · exact array_all_iff_u.mp hall x.val hx

/-- Soundness of `checkReachClosed`: any `RBoxClosure o g.projBase s u v` with `s ⊑*_1 r`
    and `v ∈ targets` implies `u ∈ reach[s]`, and for any transitive `t` with `s ⊑*_1 t ⊑*_1 r`,
    `v ∈ reach[t] → u ∈ reach[t]`. -/
theorem checkReachClosed_sound {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) {r : ObjectProperty}
    {targets : Array Nat} {reach : Std.HashMap ObjectProperty (Std.HashSet Nat)}
    (hclosed : checkReachClosed g r targets reach = true) :
    ∀ {s : ObjectProperty} {u v : Fin g.numNodes},
      RBoxClosure o g.projBase s u v →
      (g.rb.hasSup s r = true →
        (v.val ∈ targets.toList → (reach.getD s {}).contains u.val = true) ∧
        (∀ t, g.rb.hasSup s t = true → g.rb.hasSup t r = true → g.rb.transRoles.contains t = true →
          (reach.getD t {}).contains v.val = true → (reach.getD t {}).contains u.val = true)) ∧
      (g.rb.hasSup s.converse r = true →
        (u.val ∈ targets.toList → (reach.getD s.converse {}).contains v.val = true) ∧
        (∀ t, g.rb.hasSup s.converse t = true → g.rb.hasSup t r = true → g.rb.transRoles.contains t = true →
          (reach.getD t {}).contains u.val = true → (reach.getD t {}).contains v.val = true)) := by
  have hrb := checkUnravelConsistent_rb hc
  have haxAll : ∀ ax ∈ o,
      (match ax with
       | .subObjectProperty a b =>
         Profile.objPropIRI b != bottomObjectProperty && g.rb.hasSup a b && g.rb.hasSup a.converse b.converse
       | .equivalentObjectProperties rs =>
         rs.all fun a => Profile.objPropIRI a != bottomObjectProperty &&
           rs.all fun b => g.rb.hasSup a b && g.rb.hasSup a.converse b.converse
       | .inverseObjectProperties a b =>
         Profile.objPropIRI a != bottomObjectProperty && Profile.objPropIRI b != bottomObjectProperty &&
         g.rb.hasSup a b.converse && g.rb.hasSup a.converse b &&
         g.rb.hasSup b a.converse && g.rb.hasSup b.converse a
       | .symmetricObjectProperty a =>
         Profile.objPropIRI a != bottomObjectProperty && g.rb.hasSup a a.converse && g.rb.hasSup a.converse a
       | .transitiveObjectProperty a =>
         Profile.objPropIRI a != bottomObjectProperty && g.rb.transRoles.contains a && g.rb.transRoles.contains a.converse
       | .subObjectPropertyChain rs b =>
         Profile.objPropIRI b != bottomObjectProperty &&
         match rs with
         | [] => g.rb.reflRoles.contains b && g.rb.reflRoles.contains b.converse
         | [a] => g.rb.hasSup a b && g.rb.hasSup a.converse b.converse
         | _ => false
       | .reflexiveObjectProperty a =>
         Profile.objPropIRI a != bottomObjectProperty && g.rb.reflRoles.contains a && g.rb.reflRoles.contains a.converse
       | _ => true) = true := by
    unfold checkRBoxInfo at hrb
    simp only [Bool.and_eq_true] at hrb
    have := array_all_iff_u.mp hrb.2
    intro ax hax; exact this ax (by simpa using hax)
  unfold checkReachClosed at hclosed
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hclosed
  obtain ⟨⟨⟨⟨⟨htop1, htop2⟩, hbase⟩, htrans⟩, hmono⟩, hrefl⟩ := hclosed
  have hrelMem : ∀ s, g.rb.hasSup s r = true → s ∈ ((g.rb.subs.getD r #[]).push r).toList := by
    intro s hs
    rcases g.rb.subs_complete hrb hs with rfl | hsub
    · simp
    · simp [hsub]
  have hsubMem : ∀ s t, g.rb.hasSup s t = true → s ∈ ((g.rb.subs.getD t #[]).push t).toList := by
    intro s t hs
    rcases g.rb.subs_complete hrb hs with rfl | hsub
    · simp
    · simp [hsub]
  have hmonoApply : ∀ {s1 s2 h}, g.rb.hasSup s1 s2 = true → g.rb.hasSup s2 r = true →
      (reach.getD s1 {}).contains h = true → (reach.getD s2 {}).contains h = true := by
    intro s1 s2 h h12 h2r hm1
    have h1r := g.rb.hasSup_trans hrb h12 h2r
    have hs1Ok := array_all_iff_u.mp hmono s1 (hrelMem s1 h1r)
    have hs2In : s2 ∈ ((g.rb.sups.getD s1 #[]).push s1).toList := by
      unfold RBoxInfo.hasSup at h12
      rcases Bool.or_eq_true _ _ |>.mp h12 with heq | hmem
      · have := beq_iff_eq.mp heq; subst this; simp
      · simp [array_contains_iff_u.mp hmem]
    have hs2Ok := array_all_iff_u.mp hs1Ok s2 hs2In
    simp only [Bool.or_eq_true, Bool.not_eq_true', h2r, Bool.true_eq_false, false_or] at hs2Ok
    exact List.all_eq_true.mp hs2Ok h (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hm1))
  intro s u v hrel
  induction hrel with
  | base hb =>
    rename_i s u v
    have hproj := checkUnravelConsistent_proj hc hb
    constructor
    · intro hsr
      refine ⟨fun hv => ?_, fun t hst htr httr hvt => ?_⟩
      · have hkOk := array_all_iff_u.mp hbase v.val hv
        have hsOk := array_all_iff_u.mp hkOk s (hrelMem s hsr)
        exact array_all_iff_u.mp hsOk u.val hproj.2.1
      · have htOk := array_all_iff_u.mp htrans t (hrelMem t htr)
        simp only [httr] at htOk
        have hkOk := List.all_eq_true.mp htOk v.val (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvt))
        have hsOk := array_all_iff_u.mp hkOk s (hsubMem s t hst)
        exact array_all_iff_u.mp hsOk u.val hproj.2.1
    · intro hsr
      refine ⟨fun hu => ?_, fun t hst htr httr hut => ?_⟩
      · have hkOk := array_all_iff_u.mp hbase u.val hu
        have hsOk := array_all_iff_u.mp hkOk s.converse (hrelMem s.converse hsr)
        exact array_all_iff_u.mp hsOk v.val hproj.2.2.2
      · have htOk := array_all_iff_u.mp htrans t (hrelMem t htr)
        simp only [httr] at htOk
        have hkOk := List.all_eq_true.mp htOk u.val (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hut))
        have hsOk := array_all_iff_u.mp hkOk s.converse (hsubMem s.converse t hst)
        exact array_all_iff_u.mp hsOk v.val hproj.2.2.2
  | conv _ ih =>
    simpa [objectProperty_converse_converse] using And.intro ih.2 ih.1
  | top =>
    exact ⟨fun hs => (by rw [htop1] at hs; cases hs),
           fun hs => (by change g.rb.hasSup (.inverse topObjectProperty) r = true at hs; rw [htop2] at hs; cases hs)⟩
  | sub hax _ ih =>
    have h1 := haxAll _ hax
    simp only [Bool.and_eq_true] at h1
    constructor
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb h1.1.2 hsr
      exact ⟨fun hv => hmonoApply h1.1.2 hsr ((ih.1 h1r).1 hv),
             fun t hst htr httr hvt => (ih.1 h1r).2 t (g.rb.hasSup_trans hrb h1.1.2 hst) htr httr hvt⟩
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb h1.2 hsr
      exact ⟨fun hu => hmonoApply h1.2 hsr ((ih.2 h1r).1 hu),
             fun t hst htr httr hut => (ih.2 h1r).2 t (g.rb.hasSup_trans hrb h1.2 hst) htr httr hut⟩
  | equiv hax h1 h2 _ ih =>
    have he := haxAll _ hax
    have he1 := List.all_eq_true.mp he _ h1
    simp only [Bool.and_eq_true] at he1
    have he2 := List.all_eq_true.mp he1.2 _ h2
    simp only [Bool.and_eq_true] at he2
    constructor
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb he2.1 hsr
      exact ⟨fun hv => hmonoApply he2.1 hsr ((ih.1 h1r).1 hv),
             fun t hst htr httr hvt => (ih.1 h1r).2 t (g.rb.hasSup_trans hrb he2.1 hst) htr httr hvt⟩
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb he2.2 hsr
      exact ⟨fun hu => hmonoApply he2.2 hsr ((ih.2 h1r).1 hu),
             fun t hst htr httr hut => (ih.2 h1r).2 t (g.rb.hasSup_trans hrb he2.2 hst) htr httr hut⟩
  | inv_lr hax _ ih =>
    have hi := haxAll _ hax
    simp only [Bool.and_eq_true] at hi
    constructor
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hi.1.1.2 hsr
      exact ⟨fun hv => hmonoApply hi.1.1.2 hsr ((ih.2 h1r).1 hv),
             fun t hst htr httr hvt => (ih.2 h1r).2 t (g.rb.hasSup_trans hrb hi.1.1.2 hst) htr httr hvt⟩
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hi.1.1.1.2 hsr
      exact ⟨fun hu => hmonoApply hi.1.1.1.2 hsr ((ih.1 h1r).1 hu),
             fun t hst htr httr hut => (ih.1 h1r).2 t (g.rb.hasSup_trans hrb hi.1.1.1.2 hst) htr httr hut⟩
  | inv_rl hax _ ih =>
    have hi := haxAll _ hax
    simp only [Bool.and_eq_true] at hi
    constructor
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hi.2 hsr
      exact ⟨fun hv => hmonoApply hi.2 hsr ((ih.2 h1r).1 hv),
             fun t hst htr httr hvt => (ih.2 h1r).2 t (g.rb.hasSup_trans hrb hi.2 hst) htr httr hvt⟩
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hi.1.2 hsr
      exact ⟨fun hu => hmonoApply hi.1.2 hsr ((ih.1 h1r).1 hu),
             fun t hst htr httr hut => (ih.1 h1r).2 t (g.rb.hasSup_trans hrb hi.1.2 hst) htr httr hut⟩
  | symm hax _ ih =>
    have hsy := haxAll _ hax
    simp only [Bool.and_eq_true] at hsy
    constructor
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hsy.2 hsr
      exact ⟨fun hv => hmonoApply hsy.2 hsr ((ih.2 h1r).1 hv),
             fun t hst htr httr hvt => (ih.2 h1r).2 t (g.rb.hasSup_trans hrb hsy.2 hst) htr httr hvt⟩
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hsy.1.2 hsr
      exact ⟨fun hu => hmonoApply hsy.1.2 hsr ((ih.1 h1r).1 hu),
             fun t hst htr httr hut => (ih.1 h1r).2 t (g.rb.hasSup_trans hrb hsy.1.2 hst) htr httr hut⟩
  | @trans s0 x y z hax _ _ ih1 ih2 =>
    have htrAx := haxAll _ hax
    simp only [Bool.and_eq_true] at htrAx
    constructor
    · intro hsr
      refine ⟨fun hz => ?_, fun t hst htr httr hzt => ?_⟩
      · have hy := (ih2.1 hsr).1 hz
        exact (ih1.1 hsr).2 s0 (g.rb.hasSup_refl s0) hsr htrAx.1.2 hy
      · have hy := (ih2.1 hsr).2 t hst htr httr hzt
        exact (ih1.1 hsr).2 t hst htr httr hy
    · intro hsr
      refine ⟨fun hx => ?_, fun t hst htr httr hxt => ?_⟩
      · have hy := (ih1.2 hsr).1 hx
        exact (ih2.2 hsr).2 s0.converse (g.rb.hasSup_refl s0.converse) hsr htrAx.2 hy
      · have hy := (ih1.2 hsr).2 t hst htr httr hxt
        exact (ih2.2 hsr).2 t hst htr httr hy
  | chain1 hax _ ih =>
    have hc1 := haxAll _ hax
    simp only [Bool.and_eq_true] at hc1
    constructor
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hc1.2.1 hsr
      exact ⟨fun hv => hmonoApply hc1.2.1 hsr ((ih.1 h1r).1 hv),
             fun t hst htr httr hvt => (ih.1 h1r).2 t (g.rb.hasSup_trans hrb hc1.2.1 hst) htr httr hvt⟩
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hc1.2.2 hsr
      exact ⟨fun hu => hmonoApply hc1.2.2 hsr ((ih.2 h1r).1 hu),
             fun t hst htr httr hut => (ih.2 h1r).2 t (g.rb.hasSup_trans hrb hc1.2.2 hst) htr httr hut⟩
  | chain0 hax =>
    rename_i s0 x
    have hax0 := haxAll _ hax
    simp only [Bool.and_eq_true] at hax0
    constructor
    · intro hsr
      refine ⟨fun hx => ?_, fun t hst htr httr hxt => hxt⟩
      have hrf := array_all_iff_u.mp hrefl s0 (hrelMem s0 hsr)
      simp only [Bool.or_eq_true, Bool.not_eq_true', hax0.2.1, Bool.true_eq_false, false_or] at hrf
      exact array_all_iff_u.mp hrf x.val hx
    · intro hsr
      refine ⟨fun hx => ?_, fun t hst htr httr hxt => hxt⟩
      have hrf := array_all_iff_u.mp hrefl s0.converse (hrelMem s0.converse hsr)
      simp only [Bool.or_eq_true, Bool.not_eq_true', hax0.2.2, Bool.true_eq_false, false_or] at hrf
      exact array_all_iff_u.mp hrf x.val hx
  | refl hax =>
    rename_i s0 x
    have hax0 := haxAll _ hax
    simp only [Bool.and_eq_true] at hax0
    constructor
    · intro hsr
      refine ⟨fun hx => ?_, fun t hst htr httr hxt => hxt⟩
      have hrf := array_all_iff_u.mp hrefl s0 (hrelMem s0 hsr)
      simp only [Bool.or_eq_true, Bool.not_eq_true', hax0.1.2, Bool.true_eq_false, false_or] at hrf
      exact array_all_iff_u.mp hrf x.val hx
    · intro hsr
      refine ⟨fun hx => ?_, fun t hst htr httr hxt => hxt⟩
      have hrf := array_all_iff_u.mp hrefl s0.converse (hrelMem s0.converse hsr)
      simp only [Bool.or_eq_true, Bool.not_eq_true', hax0.2, Bool.true_eq_false, false_or] at hrf
      exact array_all_iff_u.mp hrf x.val hx

private theorem mem_foldl_insert_nat {xs : List Nat} {s0 : Std.HashSet Nat} {v : Nat} :
    v ∈ xs.foldl (fun s x => s.insert x) s0 ↔ v ∈ s0 ∨ v ∈ xs := by
  induction xs generalizing s0 with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((rfl | h) | h)
      · exact .inr (.inl rfl)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | rfl | h)
      · exact .inl (.inr h)
      · exact .inl (.inl rfl)
      · exact .inr h

private theorem intersectNodeArrays_mem {xa xb : Array Nat} {v : Nat}
    (ha : v ∈ xa.toList) (hb : v ∈ xb.toList) :
    v ∈ (intersectNodeArrays xa xb).toList := by
  unfold intersectNodeArrays
  dsimp only
  split
  · rw [Array.toList_filter, List.mem_filter]
    refine ⟨ha, Std.HashSet.contains_iff_mem.mpr ?_⟩
    rw [← Array.foldl_toList, mem_foldl_insert_nat]
    exact .inr hb
  · rw [Array.toList_filter, List.mem_filter]
    refine ⟨hb, Std.HashSet.contains_iff_mem.mpr ?_⟩
    rw [← Array.foldl_toList, mem_foldl_insert_nat]
    exact .inr ha

private theorem simplePredecessors_mem {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) {r r0 : ObjectProperty}
    {targets : Array Nat} {u v : Fin g.numNodes}
    (hsup : g.rb.hasSup r0 r = true)
    (hproj : u.val ∈ ((g.projIn.getD v.val {}).getD r0 #[]).toList)
    (hv : v.val ∈ targets.toList) :
    u.val ∈ (simplePredecessors g r targets).toList := by
  have hrb := checkUnravelConsistent_rb hc
  unfold simplePredecessors
  have hmemSet : u.val ∈ targets.foldl (fun s k =>
      let kIn := g.projIn.getD k {}
      ((g.rb.subs.getD r #[]).push r).foldl (fun s r0 =>
        (kIn.getD r0 #[]).foldl (fun s h => s.insert h) s) s) ({} : Std.HashSet Nat) := by
    have hfold : ∀ (ts : List Nat) (s0 : Std.HashSet Nat),
        (u.val ∈ s0 ∨ v.val ∈ ts) →
        u.val ∈ ts.foldl (fun s k =>
          let kIn := g.projIn.getD k {}
          ((g.rb.subs.getD r #[]).push r).foldl (fun s r0 =>
            (kIn.getD r0 #[]).foldl (fun s h => s.insert h) s) s) s0 := by
      intro ts
      induction ts with
      | nil => intro s0 h; rcases h with h | h; exact h; cases h
      | cons k rest ih =>
        intro s0 h
        rw [List.foldl_cons]
        apply ih
        rcases h with h0 | hmem
        · left
          have hmono : ∀ (rs : List ObjectProperty) (s : Std.HashSet Nat), u.val ∈ s →
              u.val ∈ rs.foldl (fun s r0 => ((g.projIn.getD k {}).getD r0 #[]).foldl (fun s h => s.insert h) s) s := by
            intro rs
            induction rs with
            | nil => intro s hs; exact hs
            | cons r1 rtl ihr =>
              intro s hs; rw [List.foldl_cons]; apply ihr
              rw [← Array.foldl_toList, mem_foldl_insert_nat]; exact .inl hs
          rw [← Array.foldl_toList]
          exact hmono _ s0 h0
        · rcases List.mem_cons.mp hmem with rfl | hrest
          · left
            have hr0In : r0 ∈ ((g.rb.subs.getD r #[]).push r).toList := by
              rcases g.rb.subs_complete hrb hsup with rfl | hsub
              · simp
              · simp [hsub]
            have hstep : ∀ (rs : List ObjectProperty) (s : Std.HashSet Nat),
                (u.val ∈ s ∨ r0 ∈ rs) →
                u.val ∈ rs.foldl (fun s r1 => ((g.projIn.getD v.val {}).getD r1 #[]).foldl (fun s h => s.insert h) s) s := by
              intro rs
              induction rs with
              | nil => intro s hs; rcases hs with h | h; exact h; cases h
              | cons r1 rtl ihr =>
                intro s hs; rw [List.foldl_cons]; apply ihr
                rcases hs with h | hrm
                · left; rw [← Array.foldl_toList, mem_foldl_insert_nat]; exact .inl h
                · rcases List.mem_cons.mp hrm with rfl | hrtl
                  · left; rw [← Array.foldl_toList, mem_foldl_insert_nat]; exact .inr hproj
                  · exact .inr hrtl
            rw [← Array.foldl_toList]
            exact hstep _ s0 (.inr hr0In)
          · exact .inr hrest
    rw [← Array.foldl_toList]
    exact hfold targets.toList {} (.inr hv)
  have htoList : u.val ∈ (targets.foldl (fun s k =>
      let kIn := g.projIn.getD k {}
      ((g.rb.subs.getD r #[]).push r).foldl (fun s r0 =>
        (kIn.getD r0 #[]).foldl (fun s h => s.insert h) s) s) ({} : Std.HashSet Nat)).toList :=
    Std.HashSet.mem_toList.mpr hmemSet
  simpa using htoList

private theorem mayHoldSet_exist_complete {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes)
    (r : ObjectProperty) (f : ClassExpr) {xs : Array Nat}
    (ihf : ∀ {ys : Array Nat}, mayHoldSet o g f = some ys →
      ∀ (y : UnravelNode g), classHolds (g.toInterpretation o dm hne) y f → y.tip.val ∈ ys.toList)
    (h : (if Profile.objPropIRI r == bottomObjectProperty then some #[]
      else if Profile.objPropIRI r == topObjectProperty then
        match mayHoldSet o g f with
        | some ys => if ys.isEmpty then some #[] else none
        | none => none
      else
        match mayHoldSet o g f with
        | none => none
        | some targets =>
          if targets.isEmpty then some #[]
          else if isSimpleRole g.rb r then
            some (simplePredecessors g r targets)
          else if g.rb.transRoles.contains r then
            let reach := computeBackwardReachTrans g r targets
            if checkReachClosedTrans g r targets reach then
              some reach.toList.toArray
            else none
          else
            let reach := computeBackwardReach g r targets
            if checkReachClosed g r targets reach then
              some (reach.getD r {}).toList.toArray
            else none) = some xs)
    (x y : UnravelNode g) (hxy : objectHolds (g.toInterpretation o dm hne) r x y)
    (hyf : classHolds (g.toInterpretation o dm hne) y f) :
    x.tip.val ∈ xs.toList := by
  have hrb := checkUnravelConsistent_rb hc
  have hnoBot := checkUnravelConsistent_noBot hc
  have hrel : RBoxClosure o g.baseEdge r x y := (objectHolds_unravel_iff hne hnoBot r x y).mp hxy
  split at h
  · rename_i hbot
    exact absurd (beq_iff_eq.mp hbot) (hnoBot r x y hrel)
  · split at h
    · cases hf : mayHoldSet o g f with
      | none => simp [hf] at h
      | some ys =>
        simp only [hf] at h
        have hym := ihf hf y hyf
        split at h
        · rename_i hemp
          have hnil : ys.toList = [] := by
            revert hemp; cases ys with | mk l => intro hemp; cases l with | nil => rfl | cons _ _ => simp [Array.isEmpty] at hemp
          rw [hnil] at hym; cases hym
        · cases h
    · cases hf : mayHoldSet o g f with
      | none => simp [hf] at h
      | some targets =>
        simp only [hf] at h
        have hym := ihf hf y hyf
        split at h
        · rename_i hemp
          have hnil : targets.toList = [] := by
            revert hemp; cases targets with | mk l => intro hemp; cases l with | nil => rfl | cons _ _ => simp [Array.isEmpty] at hemp
          rw [hnil] at hym; cases hym
        · split at h
          · rename_i hsimp
            cases h
            obtain ⟨r0, hr0Sup, hdir⟩ := (rboxClosure_simple hrb hsimp hrel).1 (g.rb.hasSup_refl r)
            rcases hdir with hfwd | hbwd
            · have hp := checkUnravelConsistent_proj hc (tip_baseEdge hfwd)
              exact simplePredecessors_mem hc hr0Sup hp.2.1 hym
            · have hp := checkUnravelConsistent_proj hc (tip_baseEdge hbwd)
              have hinv : x.tip.val ∈ ((g.projIn.getD y.tip.val {}).getD r0 #[]).toList := by
                simpa [objectProperty_converse_converse] using hp.2.2.2
              exact simplePredecessors_mem hc hr0Sup hinv hym
          · split at h
            · split at h
              · rename_i hclosed
                cases h
                have hprojRel : RBoxClosure o g.projBase r x.tip y.tip :=
                  rboxClosure_map UnravelNode.tip (fun _ _ _ hb => tip_baseEdge hb) hrel
                have hin := ((checkReachClosedTrans_sound hc hclosed hprojRel).1 (g.rb.hasSup_refl r)).1 hym
                exact List.toList_toArray ▸ Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hin)
              · cases h
            · split at h
              · rename_i hclosed
                cases h
                have hprojRel : RBoxClosure o g.projBase r x.tip y.tip :=
                  rboxClosure_map UnravelNode.tip (fun _ _ _ hb => tip_baseEdge hb) hrel
                have hin := ((checkReachClosed_sound hc hclosed hprojRel).1 (g.rb.hasSup_refl r)).1 hym
                exact List.toList_toArray ▸ Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hin)
              · cases h

theorem mayHoldSet_complete {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes) :
    ∀ (e : ClassExpr) {xs : Array Nat},
      mayHoldSet o g e = some xs →
      ∀ (x : UnravelNode g), classHolds (g.toInterpretation o dm hne) x e →
      x.tip.val ∈ xs.toList
  | .named c, xs, h, x, hx => by
    unfold mayHoldSet at h
    by_cases ht : c = thing
    · subst ht; simp at h
    · by_cases hn : c = nothing
      · subst hn; exact ((g.toInterpretation o dm hne).nothingExt x hx).elim
      · have hnt : (c == thing) = false := beq_false_of_ne ht
        have hnn : (c == nothing) = false := beq_false_of_ne hn
        simp only [hnt, hnn, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hct : (g.nodeClasses.getD x.tip.val {}).contains c = true := by
          simpa [classHolds, UnravelGraph.toInterpretation, UnravelGraph.hasCls, hnt, hnn] using hx
        exact checkUnravelConsistent_cls_mem hc x.tip.isLt hct ht hn
  | .intersection a b, xs, h, x, ⟨hxa, hxb⟩ => by
    unfold mayHoldSet at h
    cases ha : mayHoldSet o g a <;> cases hb : mayHoldSet o g b <;> simp only [ha, hb] at h
    · cases h
    · cases h; exact mayHoldSet_complete hc hne b hb x hxb
    · cases h; exact mayHoldSet_complete hc hne a ha x hxa
    · cases h
      exact intersectNodeArrays_mem (mayHoldSet_complete hc hne a ha x hxa)
        (mayHoldSet_complete hc hne b hb x hxb)
  | .union a b, xs, h, x, hx => by
    unfold mayHoldSet at h
    cases ha : mayHoldSet o g a <;> cases hb : mayHoldSet o g b <;> simp only [ha, hb] at h
    · cases h
    · cases h
    · cases h
    · cases h
      rcases hx with hxa | hxb
      · simpa using Or.inl (mayHoldSet_complete hc hne a ha x hxa)
      · simpa using Or.inr (mayHoldSet_complete hc hne b hb x hxb)
  | .objectSome r f, xs, h, x, ⟨y, hxy, hyf⟩ =>
    mayHoldSet_exist_complete hc hne r f (mayHoldSet_complete hc hne f) h x y hxy hyf
  | .objectMin (_ + 1) r f, xs, h, x, ⟨ys, hlen, _, hpy⟩ => by
    cases ys with
    | nil => simp at hlen
    | cons y _ =>
      have ⟨hxy, hyf⟩ := hpy y (List.mem_cons_self ..)
      exact mayHoldSet_exist_complete hc hne r f (mayHoldSet_complete hc hne f) h x y hxy hyf
  | .objectExact (_ + 1) r f, xs, h, x, ⟨⟨ys, hlen, _, hpy⟩, _⟩ => by
    cases ys with
    | nil => simp at hlen
    | cons y _ =>
      have ⟨hxy, hyf⟩ := hpy y (List.mem_cons_self ..)
      exact mayHoldSet_exist_complete hc hne r f (mayHoldSet_complete hc hne f) h x y hxy hyf
  | .objectMin 0 _ _, _, h, _, _ => by cases h
  | .objectExact 0 _ _, _, h, _, _ => by cases h
  | .complement _, _, h, _, _ => by cases h
  | .oneOf _, _, h, _, _ => by cases h
  | .objectAll _ _, _, h, _, _ => by cases h
  | .objectValue _ _, _, h, _, _ => by cases h
  | .objectSelf _, _, h, _, _ => by cases h
  | .objectMax _ _ _, _, h, _, _ => by cases h
  | .dataSome _ _, _, h, _, _ => by cases h
  | .dataAll _ _, _, h, _, _ => by cases h
  | .dataValue _ _, _, h, _, _ => by cases h
  | .dataMin _ _ _, _, h, _, _ => by cases h
  | .dataMax _ _ _, _, h, _, _ => by cases h
  | .dataExact _ _ _, _, h, _, _ => by cases h

private theorem mustHoldSome_sound {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes)
    (r : ObjectProperty) {P : UnravelNode g → Prop} {fOk : Nat → Bool}
    (ihf : ∀ (y : UnravelNode g), fOk y.tip.val = true → P y)
    (x : UnravelNode g)
    (hm : mustHoldSome o g x.tip.val r fOk = true) :
    ∃ y : UnravelNode g, objectHolds (g.toInterpretation o dm hne) r x y ∧ P y := by
  have hrb := checkUnravelConsistent_rb hc
  have hnoBot := checkUnravelConsistent_noBot hc
  unfold mustHoldSome at hm
  split at hm
  · cases hm
  · split at hm
    · rename_i htop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      refine ⟨UnravelNode.mkRoot ⟨0, hne⟩, ?_, ihf (UnravelNode.mkRoot ⟨0, hne⟩) hm.2⟩
      have htop' : Profile.objPropIRI r = topObjectProperty := beq_iff_eq.mp htop
      cases r with
      | named p => simp [Profile.objPropIRI] at htop'; subst htop'; simp [objectHolds, UnravelGraph.toInterpretation]
      | inverse p => simp [Profile.objPropIRI] at htop'; subst htop'; simp [objectHolds, UnravelGraph.toInterpretation]
    · simp only [Bool.or_eq_true] at hm
      rcases hm with hself | hbnd
      · simp only [Bool.and_eq_true] at hself
        obtain ⟨r0, hr0In, hr0Sup⟩ := array_any_iff_u.mp hself.1
        have hbase : g.baseEdge r0 x x := .inr (.inr ⟨rfl, hr0In⟩)
        have hrel : RBoxClosure o g.baseEdge r x x := g.rb.hasSup_sound hrb hr0Sup x x (.base hbase)
        exact ⟨x, (objectHolds_unravel_iff hne hnoBot r x x).mpr hrel, ihf x hself.2⟩
      · obtain ⟨⟨rs, k⟩, hmemList, hok⟩ := array_any_iff_u.mp hbnd
        simp only [Bool.and_eq_true] at hok
        obtain ⟨⟨hhasR, hkf⟩, hparAll⟩ := hok
        obtain ⟨r0, hr0In, hr0Sup⟩ := array_any_iff_u.mp hhasR
        obtain ⟨bIdx, hbLt, hbEq⟩ := List.getElem_of_mem hmemList
        have hbLt' : bIdx < (g.bundles.getD x.tip.val #[]).size := by simpa using hbLt
        have hbGet : (g.bundles.getD x.tip.val #[])[bIdx]? = some (rs, k) := by
          rw [Array.getElem?_eq_getElem hbLt']; exact congrArg some hbEq
        have hkLt : k < g.numNodes := (checkUnravelConsistent_inBundle hc x.tip.isLt hmemList).1
        rcases x with ⟨xraw, xval⟩
        cases xraw with
        | root h =>
          let y : UnravelNode g := ⟨.child (.root h) rs bIdx ⟨k, hkLt⟩, ⟨xval, hbGet, trivial⟩⟩
          have hbase : g.baseEdge r0 ⟨.root h, xval⟩ y := .inl ⟨rs, bIdx, ⟨k, hkLt⟩, rfl, hr0In⟩
          have hrel := g.rb.hasSup_sound hrb hr0Sup _ _ (.base hbase)
          exact ⟨y, (objectHolds_unravel_iff hne hnoBot r _ _).mpr hrel, ihf y hkf⟩
        | child parRaw pRs pIdx h =>
          let par : UnravelNode g := ⟨parRaw, xval.1⟩
          cases hreu : g.reusesParent pRs rs with
          | false =>
            let y : UnravelNode g := ⟨.child (.child parRaw pRs pIdx h) rs bIdx ⟨k, hkLt⟩, ⟨xval, hbGet, hreu⟩⟩
            have hbase : g.baseEdge r0 ⟨.child parRaw pRs pIdx h, xval⟩ y :=
              .inl ⟨rs, bIdx, ⟨k, hkLt⟩, rfl, hr0In⟩
            have hrel := g.rb.hasSup_sound hrb hr0Sup _ _ (.base hbase)
            exact ⟨y, (objectHolds_unravel_iff hne hnoBot r _ _).mpr hrel, ihf y hkf⟩
          | true =>
            have hinP : (par.tip.val, pRs) ∈ (g.inBundles.getD h.val #[]).toList :=
              (checkUnravelConsistent_inBundle hc par.tip.isLt (mem_of_getElem?_u xval.2.1)).2 (reusesParent_hitsAnyInvFunc hreu)
            have hbf := reusesParent_hitsAnyFunc hreu
            simp only [Bool.or_eq_true, Bool.not_eq_true', hbf, Bool.true_eq_false, false_or] at hparAll
            have hpOk := array_all_iff_u.mp hparAll (par.tip.val, pRs) hinP
            simp only [Bool.or_eq_true, Bool.not_eq_true', hreu, Bool.true_eq_false, false_or] at hpOk
            have hbase : g.baseEdge r0 ⟨.child parRaw pRs pIdx h, xval⟩ par :=
              .inr (.inl ⟨pRs, pIdx, h, rfl, rs, k, hmemList, hreu, hr0In⟩)
            have hrel := g.rb.hasSup_sound hrb hr0Sup _ _ (.base hbase)
            exact ⟨par, (objectHolds_unravel_iff hne hnoBot r _ _).mpr hrel, ihf par hpOk⟩

private theorem mustHoldAll_sound {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes)
    (r : ObjectProperty) {P : UnravelNode g → Prop} {fOk : Nat → Bool}
    (ihf : ∀ (y : UnravelNode g), fOk y.tip.val = true → P y)
    (x : UnravelNode g)
    (hm : mustHoldAll o g x.tip.val r fOk = true) :
    ∀ y : UnravelNode g, objectHolds (g.toInterpretation o dm hne) r x y → P y := by
  have hrb := checkUnravelConsistent_rb hc
  have hnoBot := checkUnravelConsistent_noBot hc
  unfold mustHoldAll at hm
  intro y hxy
  have hrel := (objectHolds_unravel_iff hne hnoBot r x y).mp hxy
  split at hm
  · rename_i hbot; exact absurd (beq_iff_eq.mp hbot) (hnoBot r x y hrel)
  · split at hm
    · rename_i hsimp
      obtain ⟨r0, hr0Sup, hdir⟩ := (rboxClosure_simple hrb hsimp hrel).1 (g.rb.hasSup_refl r)
      have hr0Mem : r0 ∈ ((g.rb.subs.getD r #[]).push r).toList := by
        rcases g.rb.subs_complete hrb hr0Sup with rfl | hsub
        · simp
        · simp [hsub]
      have hr0Ok := array_all_iff_u.mp hm r0 hr0Mem
      rcases hdir with hfwd | hbwd
      · have hp := checkUnravelConsistent_proj hc (tip_baseEdge hfwd)
        exact ihf y (array_all_iff_u.mp hr0Ok y.tip.val hp.1)
      · have hp := checkUnravelConsistent_proj hc (tip_baseEdge hbwd)
        have hmem : y.tip.val ∈ ((g.projOut.getD x.tip.val {}).getD r0 #[]).toList := by
          simpa [objectProperty_converse_converse] using hp.2.2.1
        exact ihf y (array_all_iff_u.mp hr0Ok y.tip.val hmem)
    · cases hm

theorem mustHold_sound {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes) :
    ∀ (e : ClassExpr) (x : UnravelNode g),
      mustHold o g x.tip.val e = true →
      classHolds (g.toInterpretation o dm hne) x e
  | .named c, x, hm => by simpa [mustHold, classHolds, UnravelGraph.toInterpretation] using hm
  | .intersection a b, x, hm => by
    simp only [mustHold, Bool.and_eq_true] at hm
    exact ⟨mustHold_sound hc hne a x hm.1, mustHold_sound hc hne b x hm.2⟩
  | .union a b, x, hm => by
    simp only [mustHold, Bool.or_eq_true] at hm
    rcases hm with ha | hb
    · exact .inl (mustHold_sound hc hne a x ha)
    · exact .inr (mustHold_sound hc hne b x hb)
  | .complement c, x, hm => by
    unfold mustHold at hm
    cases hms : mayHoldSet o g c with
    | none => simp [hms] at hm
    | some xs =>
      simp only [hms, Bool.not_eq_true'] at hm
      intro hcx
      have hmem := mayHoldSet_complete hc hne c hms x hcx
      have hcon : xs.contains x.tip.val = true := array_contains_iff_u.mpr hmem
      rw [hm] at hcon; cases hcon
  | .objectSome r f, x, hm =>
    mustHoldSome_sound hc hne r (mustHold_sound hc hne f) x hm
  | .objectMin 0 _ _, _, _ => ⟨[], rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | .objectMin 1 r f, x, hm => by
    obtain ⟨y, hxy, hyf⟩ := mustHoldSome_sound hc hne r (mustHold_sound hc hne f) x hm
    exact ⟨[y], rfl, List.pairwise_singleton _ _, fun z hz => (List.mem_singleton.mp hz) ▸ ⟨hxy, hyf⟩⟩
  | .objectAll r f, x, hm =>
    mustHoldAll_sound hc hne r (mustHold_sound hc hne f) x hm
  | .objectMax 0 r f, x, hm => by
    simp only [mustHold] at hm
    cases hms : mayHoldSet o g f with
    | none => simp [hms] at hm
    | some xs =>
      simp only [hms] at hm
      have hall := mustHoldAll_sound (dm := dm) hc hne r (P := fun y => ¬ classHolds (g.toInterpretation o dm hne) y f)
        (fun y hy hfy => by
          have hmem := mayHoldSet_complete hc hne f hms y hfy
          have hcon : xs.contains y.tip.val = true := array_contains_iff_u.mpr hmem
          have hyf : xs.contains y.tip.val = false := (Bool.not_eq_true' _).mp hy
          rw [hyf] at hcon; cases hcon) x hm
      intro ⟨ys, hlen, _, hpy⟩
      cases ys with
      | nil => simp at hlen
      | cons y _ =>
        have ⟨hxy, hyf⟩ := hpy y (List.mem_cons_self ..)
        exact hall y hxy hyf
  | .objectMax 1 r _, x, hm => by
    have hnoBot := checkUnravelConsistent_noBot hc
    have hfunc := checkFuncOnGraph_sound hc hm
    intro ⟨xs, hlen, hnd, hpx⟩
    cases xs with
    | nil => simp at hlen
    | cons y1 tl =>
      cases tl with
      | nil => simp at hlen
      | cons y2 _ =>
        have h1 := (objectHolds_unravel_iff hne hnoBot r x y1).mp (hpx y1 (by simp)).1
        have h2 := (objectHolds_unravel_iff hne hnoBot r x y2).mp (hpx y2 (by simp)).1
        have heq := hfunc x y1 y2 h1 h2
        subst heq
        have hne12 := (List.nodup_cons.mp hnd).1
        exact hne12 (by simp)
  | .objectExact 1 r f, x, hm => by
    simp only [mustHold, Bool.and_eq_true] at hm
    constructor
    · obtain ⟨y, hxy, hyf⟩ := mustHoldSome_sound hc hne r (mustHold_sound hc hne f) x hm.1
      exact ⟨[y], rfl, List.pairwise_singleton _ _, fun z hz => (List.mem_singleton.mp hz) ▸ ⟨hxy, hyf⟩⟩
    · have hnoBot := checkUnravelConsistent_noBot hc
      have hfunc := checkFuncOnGraph_sound hc hm.2
      intro ⟨xs, hlen, hnd, hpx⟩
      cases xs with
      | nil => simp at hlen
      | cons y1 tl =>
        cases tl with
        | nil => simp at hlen
        | cons y2 _ =>
          have h1 := (objectHolds_unravel_iff hne hnoBot r x y1).mp (hpx y1 (by simp)).1
          have h2 := (objectHolds_unravel_iff hne hnoBot r x y2).mp (hpx y2 (by simp)).1
          have heq := hfunc x y1 y2 h1 h2
          subst heq
          have hne12 := (List.nodup_cons.mp hnd).1
          exact hne12 (by simp)
  | .objectSelf r, x, hm => by
    have hrb := checkUnravelConsistent_rb hc
    have hnoBot := checkUnravelConsistent_noBot hc
    unfold mustHold at hm
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hm
    rcases hm with htop | ⟨_, hself⟩
    · have htop' : Profile.objPropIRI r = topObjectProperty := beq_iff_eq.mp htop
      cases r with
      | named p => simp [Profile.objPropIRI] at htop'; subst htop'; simp [classHolds, objectHolds, UnravelGraph.toInterpretation]
      | inverse p => simp [Profile.objPropIRI] at htop'; subst htop'; simp [classHolds, objectHolds, UnravelGraph.toInterpretation]
    · obtain ⟨r0, hr0In, hr0Sup⟩ := array_any_iff_u.mp hself
      have hbase : g.baseEdge r0 x x := .inr (.inr ⟨rfl, hr0In⟩)
      have hrel := g.rb.hasSup_sound hrb hr0Sup x x (.base hbase)
      exact (objectHolds_unravel_iff hne hnoBot r x x).mpr hrel
  | .objectMin (_ + 2) _ _, _, hm => by simp [mustHold] at hm
  | .objectMax (_ + 2) _ _, _, hm => by simp [mustHold] at hm
  | .objectExact 0 _ _, _, hm => by simp [mustHold] at hm
  | .objectExact (_ + 2) _ _, _, hm => by simp [mustHold] at hm
  | .oneOf _, _, hm => by simp [mustHold] at hm
  | .objectValue _ _, _, hm => by simp [mustHold] at hm
  | .dataSome _ _, _, hm => by simp [mustHold] at hm
  | .dataAll _ _, _, hm => by simp [mustHold] at hm
  | .dataValue _ _, _, hm => by simp [mustHold] at hm
  | .dataMin _ _ _, _, hm => by simp [mustHold] at hm
  | .dataMax _ _ _, _, hm => by simp [mustHold] at hm
  | .dataExact _ _ _, _, hm => by simp [mustHold] at hm

private theorem checkUnravelSub_sound {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes) {a b : ClassExpr}
    (hchk : checkUnravelSub o g a b = true) :
    ∀ x : UnravelNode g, classHolds (g.toInterpretation o dm hne) x a →
      classHolds (g.toInterpretation o dm hne) x b := by
  intro x hxa
  unfold checkUnravelSub at hchk
  cases hms : mayHoldSet o g a with
  | none =>
    rw [hms] at hchk
    exact mustHold_sound hc hne b x ((allRangeSeq_iff ..).mp hchk x.tip.val (Nat.zero_le _) x.tip.isLt)
  | some xs =>
    rw [hms] at hchk
    have hmem := mayHoldSet_complete hc hne a hms x hxa
    exact mustHold_sound hc hne b x (array_all_iff_u.mp hchk x.tip.val hmem)

private theorem checkUnravelDisjoint_sound {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes) :
    ∀ cs : List ClassExpr, checkUnravelDisjoint o g cs = true →
      cs.Pairwise fun a b => ∀ x : UnravelNode g,
        ¬ (classHolds (g.toInterpretation o dm hne) x a ∧ classHolds (g.toInterpretation o dm hne) x b)
  | [], _ => List.Pairwise.nil
  | a :: rest, hchk => by
    simp only [checkUnravelDisjoint, Bool.and_eq_true, List.all_eq_true] at hchk
    refine List.pairwise_cons.mpr ⟨fun b hb x ⟨hxa, hxb⟩ => ?_, checkUnravelDisjoint_sound hc hne rest hchk.2⟩
    have hbot := checkUnravelSub_sound hc hne (hchk.1 b hb) x ⟨hxa, hxb⟩
    exact (g.toInterpretation o dm hne).nothingExt x hbot

private theorem mem_array_range {n k : Nat} (hk : k < n) : k ∈ (Array.range n).toList := by
  have hlen : k < (Array.range n).size := by simpa using hk
  have hget : (Array.range n)[k] = k := Array.getElem_range hlen
  rw [← hget]
  exact Array.getElem_mem_toList hlen

private theorem checkUnravelDomain_sound {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes)
    {r : ObjectProperty} {dom : ClassExpr}
    (hchk : (let allNodes := Array.range g.numNodes
      if Profile.objPropIRI r == bottomObjectProperty then true
      else if Profile.objPropIRI r == topObjectProperty then
        allRangeSeq (fun h => mustHold o g h dom) 0 g.numNodes
      else if isSimpleRole g.rb r then
        (simplePredecessors g r allNodes).all fun h => mustHold o g h dom
      else if g.rb.transRoles.contains r then
        let reach := computeBackwardReachTrans g r allNodes
        if checkReachClosedTrans g r allNodes reach then
          reach.toList.toArray.all fun h => mustHold o g h dom
        else allRangeSeq (fun h => mustHold o g h dom) 0 g.numNodes
      else
        let reach := computeBackwardReach g r allNodes
        if checkReachClosed g r allNodes reach then
          (reach.getD r {}).toList.toArray.all fun h => mustHold o g h dom
        else allRangeSeq (fun h => mustHold o g h dom) 0 g.numNodes) = true)
    (x y : UnravelNode g) (hxy : objectHolds (g.toInterpretation o dm hne) r x y) :
    classHolds (g.toInterpretation o dm hne) x dom := by
  have hrb := checkUnravelConsistent_rb hc
  have hnoBot := checkUnravelConsistent_noBot hc
  have hrel := (objectHolds_unravel_iff hne hnoBot r x y).mp hxy
  dsimp only at hchk
  split at hchk
  · rename_i hbot; exact absurd (beq_iff_eq.mp hbot) (hnoBot _ _ _ hrel)
  · split at hchk
    · exact mustHold_sound hc hne dom x ((allRangeSeq_iff ..).mp hchk x.tip.val (Nat.zero_le _) x.tip.isLt)
    · split at hchk
      · rename_i hsimp
        obtain ⟨r0, hr0Sup, hdir⟩ := (rboxClosure_simple hrb hsimp hrel).1 (g.rb.hasSup_refl r)
        have hyIn : y.tip.val ∈ (Array.range g.numNodes).toList := mem_array_range y.tip.isLt
        rcases hdir with hfwd | hbwd
        · have hp := checkUnravelConsistent_proj hc (tip_baseEdge hfwd)
          exact mustHold_sound hc hne dom x (array_all_iff_u.mp hchk x.tip.val (simplePredecessors_mem hc hr0Sup hp.2.1 hyIn))
        · have hp := checkUnravelConsistent_proj hc (tip_baseEdge hbwd)
          have hinv : x.tip.val ∈ ((g.projIn.getD y.tip.val {}).getD r0 #[]).toList := by
            simpa [objectProperty_converse_converse] using hp.2.2.2
          exact mustHold_sound hc hne dom x (array_all_iff_u.mp hchk x.tip.val (simplePredecessors_mem hc hr0Sup hinv hyIn))
      · split at hchk
        · split at hchk
          · rename_i hclosed
            have hprojRel : RBoxClosure o g.projBase r x.tip y.tip :=
              rboxClosure_map UnravelNode.tip (fun _ _ _ hb => tip_baseEdge hb) hrel
            have hin := ((checkReachClosedTrans_sound hc hclosed hprojRel).1 (g.rb.hasSup_refl r)).1 (mem_array_range y.tip.isLt)
            have hmem : x.tip.val ∈ (computeBackwardReachTrans g r (Array.range g.numNodes)).toList.toArray.toList := by
              have := Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hin)
              simpa using this
            exact mustHold_sound hc hne dom x (array_all_iff_u.mp hchk x.tip.val hmem)
          · exact mustHold_sound hc hne dom x ((allRangeSeq_iff ..).mp hchk x.tip.val (Nat.zero_le _) x.tip.isLt)
        · split at hchk
          · rename_i hclosed
            have hprojRel : RBoxClosure o g.projBase r x.tip y.tip :=
              rboxClosure_map UnravelNode.tip (fun _ _ _ hb => tip_baseEdge hb) hrel
            have hin := ((checkReachClosed_sound hc hclosed hprojRel).1 (g.rb.hasSup_refl r)).1 (mem_array_range y.tip.isLt)
            have hmem : x.tip.val ∈ (computeBackwardReach g r (Array.range g.numNodes) |>.getD r {}).toList.toArray.toList := by
              have := Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hin)
              simpa using this
            exact mustHold_sound hc hne dom x (array_all_iff_u.mp hchk x.tip.val hmem)
          · exact mustHold_sound hc hne dom x ((allRangeSeq_iff ..).mp hchk x.tip.val (Nat.zero_le _) x.tip.isLt)

theorem checkUnravelConsistent_workers_eq (o : Ontology) (g : UnravelGraph) (w : Nat) :
    checkUnravelConsistent o g w = checkUnravelConsistent o g 1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkUnravelConsistent, Bool.and_eq_true, allRangePar_iff]

theorem checkUnravelModel_workers_eq (o : Ontology) (g : UnravelGraph) (w : Nat) :
    checkUnravelModel o g w = checkUnravelModel o g 1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkUnravelModel, Bool.and_eq_true, checkUnravelConsistent_workers_eq, allRangePar_iff]

/-- Headline soundness theorem for `checkUnravelModel`:
    whenever `checkUnravelModel o g w = true`, the infinite unravelled interpretation
    `g.toInterpretation o dm hne` satisfies EVERY axiom of `o`. -/
theorem checkUnravelModel_sound {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hcheck : checkUnravelModel o g w = true) :
    ∃ hne : 0 < g.numNodes, satisfies (g.toInterpretation o dm hne) o := by
  unfold checkUnravelModel at hcheck
  simp only [Bool.and_eq_true, allRangePar_iff] at hcheck
  obtain ⟨hc, haxs⟩ := hcheck
  have hne := checkUnravelConsistent_hne hc
  have hnoBot := checkUnravelConsistent_noBot hc
  have hrb := checkUnravelConsistent_rb hc
  have hnoLongChain : ∀ rs s, Axiom.subObjectPropertyChain rs s ∈ o → rs = [] ∨ ∃ r, rs = [r] := by
    unfold checkRBoxInfo at hrb
    simp only [Bool.and_eq_true] at hrb
    intro rs s hmem
    have h1 := array_all_iff_u.mp hrb.2 (.subObjectPropertyChain rs s) (by simpa using hmem)
    simp only [Bool.and_eq_true] at h1
    cases rs with
    | nil => exact .inl rfl
    | cons r tl =>
      cases tl with
      | nil => exact .inr ⟨r, rfl⟩
      | cons _ _ => simp at h1
  refine ⟨hne, fun ax hax => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hax
  have hidx' : idx < o.toArray.size := by simpa using hidx
  have hchk := haxs idx hidx'
  have hget : o.toArray[idx]? = some o[idx] := by
    rw [Array.getElem?_eq_getElem hidx']; rfl
  rw [hget] at hchk
  cases haxEq : o[idx] with
  | subClassOf a b =>
    rw [haxEq] at hchk
    exact checkUnravelSub_sound hc hne hchk
  | equivalentClasses cs =>
    rw [haxEq] at hchk
    cases cs with
    | nil => intro a ha; cases ha
    | cons c0 rest =>
      cases rest with
      | nil =>
        intro a ha b hb x
        have := List.mem_singleton.mp ha; have := List.mem_singleton.mp hb
        subst_vars; rfl
      | cons c1 tl =>
        simp only [checkUnravelAxiom, List.all_eq_true, Bool.and_eq_true] at hchk
        have hiff0 : ∀ c ∈ c0 :: c1 :: tl, ∀ x : UnravelNode g,
            classHolds (g.toInterpretation o dm hne) x c0 ↔
            classHolds (g.toInterpretation o dm hne) x c := by
          intro c hcMem x
          rcases List.mem_cons.mp hcMem with rfl | hrest
          · rfl
          · have hp := hchk c hrest
            exact ⟨checkUnravelSub_sound hc hne hp.1 x, checkUnravelSub_sound hc hne hp.2 x⟩
        intro a ha b hb x
        exact (hiff0 a ha x).symm.trans (hiff0 b hb x)
  | disjointClasses cs =>
    rw [haxEq] at hchk
    exact checkUnravelDisjoint_sound hc hne cs hchk
  | subObjectProperty r s =>
    have hmem : Axiom.subObjectProperty r s ∈ o := haxEq ▸ hax
    intro x y hxy
    exact (objectHolds_unravel_iff hne hnoBot s x y).mpr
      (.sub hmem ((objectHolds_unravel_iff hne hnoBot r x y).mp hxy))
  | equivalentObjectProperties rs =>
    have hmem : Axiom.equivalentObjectProperties rs ∈ o := haxEq ▸ hax
    intro r hr s hs x y
    constructor
    · intro hxy
      exact (objectHolds_unravel_iff hne hnoBot s x y).mpr
        (.equiv hmem hr hs ((objectHolds_unravel_iff hne hnoBot r x y).mp hxy))
    · intro hxy
      exact (objectHolds_unravel_iff hne hnoBot r x y).mpr
        (.equiv hmem hs hr ((objectHolds_unravel_iff hne hnoBot s x y).mp hxy))
  | inverseObjectProperties r s =>
    have hmem : Axiom.inverseObjectProperties r s ∈ o := haxEq ▸ hax
    intro x y
    constructor
    · intro hxy
      exact (objectHolds_unravel_iff hne hnoBot s y x).mpr
        (.inv_lr hmem ((objectHolds_unravel_iff hne hnoBot r x y).mp hxy))
    · intro hyx
      exact (objectHolds_unravel_iff hne hnoBot r x y).mpr
        (.inv_rl hmem ((objectHolds_unravel_iff hne hnoBot s y x).mp hyx))
  | symmetricObjectProperty r =>
    have hmem : Axiom.symmetricObjectProperty r ∈ o := haxEq ▸ hax
    intro x y hxy
    exact (objectHolds_unravel_iff hne hnoBot r y x).mpr
      (.symm hmem ((objectHolds_unravel_iff hne hnoBot r x y).mp hxy))
  | transitiveObjectProperty r =>
    have hmem : Axiom.transitiveObjectProperty r ∈ o := haxEq ▸ hax
    intro x y z hxy hyz
    exact (objectHolds_unravel_iff hne hnoBot r x z).mpr
      (.trans hmem
        ((objectHolds_unravel_iff hne hnoBot r x y).mp hxy)
        ((objectHolds_unravel_iff hne hnoBot r y z).mp hyz))
  | subObjectPropertyChain rs s =>
    have hmem : Axiom.subObjectPropertyChain rs s ∈ o := haxEq ▸ hax
    intro x y hpath
    rcases hnoLongChain rs s hmem with rfl | ⟨r, rfl⟩
    · simp only [rolePath] at hpath; subst hpath
      exact (objectHolds_unravel_iff hne hnoBot s x x).mpr (.chain0 hmem)
    · simp only [rolePath] at hpath
      obtain ⟨z, hxz, rfl⟩ := hpath
      exact (objectHolds_unravel_iff hne hnoBot s x z).mpr
        (.chain1 hmem ((objectHolds_unravel_iff hne hnoBot r x z).mp hxz))
  | reflexiveObjectProperty r =>
    have hmem : Axiom.reflexiveObjectProperty r ∈ o := haxEq ▸ hax
    intro x
    exact (objectHolds_unravel_iff hne hnoBot r x x).mpr (.refl hmem)
  | functionalObjectProperty r =>
    rw [haxEq] at hchk
    intro x y1 y2 h1 h2
    exact checkFuncOnGraph_sound hc hchk x y1 y2
      ((objectHolds_unravel_iff hne hnoBot r x y1).mp h1)
      ((objectHolds_unravel_iff hne hnoBot r x y2).mp h2)
  | inverseFunctionalObjectProperty r =>
    rw [haxEq] at hchk
    intro x y1 y2 h1 h2
    have h1' : objectHolds (g.toInterpretation o dm hne) r.converse x y1 := by
      cases r <;> exact h1
    have h2' : objectHolds (g.toInterpretation o dm hne) r.converse x y2 := by
      cases r <;> exact h2
    exact checkFuncOnGraph_sound hc hchk x y1 y2
      ((objectHolds_unravel_iff hne hnoBot r.converse x y1).mp h1')
      ((objectHolds_unravel_iff hne hnoBot r.converse x y2).mp h2')
  | objectPropertyDomain r dom =>
    rw [haxEq] at hchk
    intro x y hxy
    exact checkUnravelDomain_sound hc hne hchk x y hxy
  | objectPropertyRange r rng =>
    rw [haxEq] at hchk
    intro x y hxy
    have hyx : objectHolds (g.toInterpretation o dm hne) r.converse y x := by
      cases r <;> exact hxy
    exact checkUnravelDomain_sound hc hne hchk y x hyx
  | _ => rw [haxEq] at hchk; cases hchk

end Sabrina.OWL2.HornCB
