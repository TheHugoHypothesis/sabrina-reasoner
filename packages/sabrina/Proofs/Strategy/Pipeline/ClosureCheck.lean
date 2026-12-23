import Sabrina.Strategy.Pipeline.ClosureCheck
import Proofs.Calculi.Tableau.SROIQD.Termination.DataCSP
import Proofs.Frontend.Preprocess.Normalize
import Proofs.Semantics.OWL2.RealTransfer

/-! Proofs about `Sabrina.Strategy.Pipeline.ClosureCheck`. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Datatypes (Value datatypeMap realDatatypeMap decodeLiteral decodeLiteral_not_witness realDatatypeMap_lexical)
open Sabrina.ALC (OrientedRole)
open Sabrina.RoleChains (Chain)

section Sound

theorem CState.hasEdgeO_sound {dm : DatatypeMap} {ve : ValEmbed dm} {I : Interpretation dm}
    {st : CState} (hs : CSoundWith ve I st) {r : OrientedRole} {a b : IRI}
    (h : st.hasEdgeO r a b = true) : holdsOriented I r (ιn I a) (ιn I b) := by
  obtain ⟨r1, r2⟩ := r
  unfold CState.hasEdgeO at h
  unfold holdsOriented
  cases r2
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact hs.2.1 _ _ _ (Std.HashSet.contains_iff_mem.mp h)
  · simp only [↓reduceIte] at h ⊢
    exact hs.2.1 _ _ _ (Std.HashSet.contains_iff_mem.mp h)

theorem CState.nbrs_sound {dm : DatatypeMap} {ve : ValEmbed dm} {I : Interpretation dm}
    {st : CState} (hs : CSoundWith ve I st) {r : OrientedRole} {a b : IRI}
    (h : b ∈ st.nbrs r a) : holdsOriented I r (ιn I a) (ιn I b) := by
  obtain ⟨r1, r2⟩ := r
  unfold CState.nbrs at h
  unfold holdsOriented
  cases r2
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact hs.2.2.1 _ _ _ h
  · simp only [↓reduceIte] at h ⊢
    exact hs.2.2.2.1 _ _ _ h

theorem atLeast_one {α : Type} {P : α → Prop} {y : α} (h : P y) : AtLeast 1 P :=
  ⟨[y], rfl, by simp, fun x hx => by rw [List.mem_singleton.mp hx]; exact h⟩

theorem atLeast_zero {α : Type} (P : α → Prop) : AtLeast 0 P :=
  ⟨[], rfl, List.nodup_nil, fun _ hx => by cases hx⟩

theorem CState.posHolds_sound {dm : DatatypeMap} {ve : ValEmbed dm} {I : Interpretation dm}
    {st : CState} (hs : CSoundWith ve I st) :
    ∀ (c : Concept) (a : IRI), st.posHolds a c = true → holds I (ιn I a) c := by
  intro c
  induction c with
  | top => intro _ _; trivial
  | bottom => intro _ h; simp [CState.posHolds] at h
  | lit cls pos =>
    intro a h
    cases pos
    · simp [CState.posHolds] at h
    · simp only [CState.posHolds] at h
      exact hs.1 a cls (Std.HashSet.contains_iff_mem.mp h)
  | nom ind pos =>
    intro a h
    cases pos
    · cases ind <;> simp [CState.posHolds] at h
    · cases ind with
      | named j =>
        simp only [CState.posHolds, beq_iff_eq] at h
        subst h; rfl
      | anonymous => simp [CState.posHolds] at h
  | self r pos =>
    intro a h
    cases pos
    · simp [CState.posHolds] at h
    · simp only [CState.posHolds] at h
      have := hs.2.1 r.1 a a (Std.HashSet.contains_iff_mem.mp h)
      show holdsOriented I r (ιn I a) (ιn I a)
      unfold holdsOriented
      split <;> exact this
  | conj c1 c2 ih1 ih2 =>
    intro a h
    simp only [CState.posHolds, Bool.and_eq_true] at h
    exact ⟨ih1 a h.1, ih2 a h.2⟩
  | disj c1 c2 ih1 ih2 =>
    intro a h
    simp only [CState.posHolds, Bool.or_eq_true] at h
    rcases h with h | h
    · exact .inl (ih1 a h)
    · exact .inr (ih2 a h)
  | some r body ih =>
    intro a h
    simp only [CState.posHolds, List.any_eq_true] at h
    obtain ⟨b, hb, hb'⟩ := h
    exact ⟨_, CState.nbrs_sound hs hb, ih b hb'⟩
  | all => intro _ h; simp [CState.posHolds] at h
  | min n r body ih =>
    intro a h
    match n, h with
    | 0, _ => exact atLeast_zero _
    | 1, h =>
      simp only [CState.posHolds, List.any_eq_true] at h
      obtain ⟨b, hb, hb'⟩ := h
      exact atLeast_one ⟨CState.nbrs_sound hs hb, ih b hb'⟩
    | n + 2, h => simp [CState.posHolds] at h
  | max => intro _ h; simp [CState.posHolds] at h
  | dataSome dp dr =>
    intro a h
    simp only [CState.posHolds, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨hd, v, hv, he⟩ := h
    have ⟨hok, hdp⟩ := hs.2.2.2.2.1 dp a v hv
    exact ⟨_, hdp, (ve.evalDR I hd v hok).mp he⟩
  | dataAll => intro _ h; simp [CState.posHolds] at h
  | dataValue dp l pos =>
    intro a h
    cases pos
    · simp [CState.posHolds] at h
    · simp only [CState.posHolds] at h
      split at h
      · rename_i v hv
        have ⟨_, hlex⟩ := ve.lex l v hv
        have hl : I.literalValue l = I.embedValue (ve.emb v) := I.lexicalAgreement l (ve.emb v) hlex
        show I.dataProperties dp (ιn I a) (I.literalValue l)
        rw [hl]
        exact (hs.2.2.2.2.1 dp a v (List.contains_iff_mem.mp h)).2
      · cases h
  | dataMin n dp dr =>
    intro a h
    match n, h with
    | 0, _ => exact atLeast_zero _
    | 1, h =>
      simp only [CState.posHolds, Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨hd, v, hv, he⟩ := h
      have ⟨hok, hdp⟩ := hs.2.2.2.2.1 dp a v hv
      exact atLeast_one ⟨hdp, (ve.evalDR I hd v hok).mp he⟩
    | n + 2, h => simp [CState.posHolds] at h
  | dataMax => intro _ h; simp [CState.posHolds] at h

theorem mem_of_toArray_getElem? {α : Type} {l : List α} {k : Nat} {x : α} (h : l.toArray[k]? = some x) :
    x ∈ l := by
  rw [List.getElem?_toArray] at h
  exact List.mem_of_getElem? h

theorem holds_of_mem_leaves {dm : DatatypeMap} {I : Interpretation dm} {x : I.Object} :
    ∀ (c : Concept) (l : Concept), l ∈ collectPosLeaves c → holds I x c → holds I x l := by
  intro c
  induction c with
  | conj a b iha ihb =>
    intro l hl h
    simp only [collectPosLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact iha l hl h.1
    · exact ihb l hl h.2
  | _ => intro l hl h; simp only [collectPosLeaves, List.mem_singleton] at hl; subst hl; exact h

theorem CState.pathEnd_sound {dm : DatatypeMap} {ve : ValEmbed dm} {I : Interpretation dm}
    {st : CState} (hs : CSoundWith ve I st) :
    ∀ (rs : List OrientedRole) (x : IRI) (zs : List IRI) (y : IRI), st.pathEnd rs x zs = some y →
      objPath I rs (ιn I x) (ιn I y) := by
  intro rs
  induction rs with
  | nil =>
    intro x zs y h
    cases zs with
    | nil => simp only [CState.pathEnd, Option.some.injEq] at h; subst h; rfl
    | cons => simp [CState.pathEnd] at h
  | cons r rs ih =>
    intro x zs y h
    cases zs with
    | nil => simp [CState.pathEnd] at h
    | cons z zs =>
      simp only [CState.pathEnd] at h
      split at h
      · rename_i he
        exact ⟨_, CState.hasEdgeO_sound hs he, ih z zs y h⟩
      · cases h

theorem memFact_sound {dm : DatatypeMap} {ve : ValEmbed dm} {p : Problem} {I : Interpretation dm}
    (hm : p.Models I) {sm : Std.HashMap IRI (List IRI)} (hsm : SmSound I sm)
    {st : CState} (hs : CSoundWith ve I st)
    {j : MemJ} {a : IRI} {c : Concept} (h : memFact (PArrays.of p) sm st j = some (a, c)) :
    holds I (ιn I a) c := by
  cases j with
  | assert k =>
    simp only [memFact] at h
    split at h
    · rename_i a' c' hk
      cases h
      exact hm.classAssertions _ (mem_of_toArray_getElem? hk)
    · cases h
  | top k a' =>
    simp only [memFact] at h
    split at h
    · rename_i q hk
      split at h
      · rename_i hsub
        cases h
        have := hm.tbox q (mem_of_toArray_getElem? hk) (ιn I a)
        rw [hsub] at this
        exact this trivial
      · cases h
    · cases h
  | gci k a' =>
    simp only [memFact] at h
    split at h
    · rename_i q hk
      split at h
      · rename_i hp
        cases h
        exact hm.tbox q (mem_of_toArray_getElem? hk) _ (CState.posHolds_sound hs _ _ hp)
      · cases h
    · cases h
  | leaf j idx =>
    simp only [memFact] at h
    split at h
    · rename_i a' c' hj
      obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact holds_of_mem_leaves c' c (List.mem_of_getElem? hl) (hs.2.2.2.2.2 j a c' hj)
    · cases h
  | allE j b =>
    simp only [memFact] at h
    split at h
    · rename_i a' r body hj
      split at h
      · rename_i he
        cases h
        exact hs.2.2.2.2.2 j a' (.all r _) hj _ (CState.hasEdgeO_sound hs he)
      · cases h
    · cases h
  | super a' cls sup =>
    simp only [memFact] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      exact hsm cls sup (List.contains_iff_mem.mp hc.2) _
        (hs.1 a cls (Std.HashSet.contains_iff_mem.mp hc.1))
    · cases h

theorem edgeFact_sound {dm : DatatypeMap} {ve : ValEmbed dm} {p : Problem} {I : Interpretation dm}
    (hm : p.Models I) {st : CState} (hs : CSoundWith ve I st) {j : EdgeJ} {r a b : IRI}
    (h : edgeFact (PArrays.of p) st j = some (r, a, b)) :
    I.objectProperties r (ιn I a) (ιn I b) := by
  cases j with
  | assert k =>
    simp only [edgeFact] at h
    split at h
    · rename_i r' a' b' hk
      cases h
      exact hm.objAssertions _ (mem_of_toArray_getElem? hk)
    · cases h
  | refl k a' =>
    simp only [edgeFact] at h
    obtain ⟨r', hk, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact hm.reflexive _ (mem_of_toArray_getElem? hk) _
  | rule k u v =>
    simp only [edgeFact] at h
    split at h
    · rename_i r0 t hk
      split at h
      · rename_i he
        have huv := hs.2.1 _ _ _ (Std.HashSet.contains_iff_mem.mp he)
        have hr := hm.rules (r0, t) (mem_of_toArray_getElem? hk)
        obtain ⟨r1, r2⟩ := r0
        obtain ⟨t1, t2⟩ := t
        cases r2 <;> cases t2 <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl, rfl⟩ := h <;>
          simpa [holdsOriented] using hr _ _ (by simpa [holdsOriented] using huv)
      · cases h
    · cases h
  | chainNil k a' =>
    simp only [edgeFact] at h
    split at h
    · rename_i c hk
      split at h
      · rename_i hb
        cases h
        exact hm.chains c (mem_of_toArray_getElem? hk) _ _ (by rw [hb]; rfl)
      · cases h
    · cases h
  | chain k u v path =>
    simp only [edgeFact] at h
    split at h
    · rename_i c hk
      split at h
      · rename_i r0 rs hb
        split at h
        · rename_i he
          obtain ⟨y, hy, hye⟩ := Option.map_eq_some_iff.mp h
          cases hye
          have huv := hs.2.1 _ _ _ (Std.HashSet.contains_iff_mem.mp he)
          have hpath := CState.pathEnd_sound hs rs _ path _ hy
          apply hm.chains c (mem_of_toArray_getElem? hk)
          rw [hb]
          obtain ⟨r1, r2⟩ := r0
          cases r2
          · exact ⟨_, by simpa [holdsOriented] using huv, hpath⟩
          · exact ⟨_, by simpa [holdsOriented] using huv, hpath⟩
        · cases h
      · cases h
    · cases h
  | self j =>
    simp only [edgeFact] at h
    split at h
    · rename_i a' r' hj
      cases h
      have := hs.2.2.2.2.2 j _ (.self _ true) hj
      simp only [holds, holdsOriented] at this
      split at this <;> exact this
    · cases h

theorem dataFact_sound {dm : DatatypeMap} {ve : ValEmbed dm} {p : Problem} {I : Interpretation dm}
    (hm : p.Models I) {st : CState} (hs : CSoundWith ve I st) {j : DataJ} {dp a : IRI} {v : Value}
    (h : dataFact (PArrays.of p) st j = some (dp, a, v)) :
    ve.ok v ∧ I.dataProperties dp (ιn I a) (I.embedValue (ve.emb v)) := by
  cases j with
  | assert k =>
    simp only [dataFact] at h
    split at h
    · rename_i dp' a' l hk
      obtain ⟨v', hv, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      have ⟨hok, hlex⟩ := ve.lex l v hv
      have := hm.dataAssertions _ (mem_of_toArray_getElem? hk)
      rw [I.lexicalAgreement l (ve.emb v) hlex] at this
      exact ⟨hok, this⟩
    · cases h
  | sub k a' v' =>
    simp only [dataFact] at h
    split at h
    · rename_i r t hk
      split at h
      · rename_i hc
        cases h
        have ⟨hok, hdp⟩ := hs.2.2.2.2.1 r a v (List.contains_iff_mem.mp hc)
        exact ⟨hok, hm.subData (r, dp) (mem_of_toArray_getElem? hk) _ _ hdp⟩
      · cases h
    · cases h
  | value j =>
    simp only [dataFact] at h
    split at h
    · rename_i a' dp' l hj
      obtain ⟨v', hv, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      have ⟨hok, hlex⟩ := ve.lex l v hv
      have := hs.2.2.2.2.2 j a (.dataValue dp l true) hj
      simp only [holds] at this
      rw [I.lexicalAgreement l (ve.emb v) hlex] at this
      exact ⟨hok, this⟩
    · cases h

theorem CState.addType_sound {dm : DatatypeMap} {ve : ValEmbed dm} {I : Interpretation dm}
    {st : CState} (hs : CSoundWith ve I st) {a cls : IRI} (h : I.classes cls (ιn I a)) :
    CSoundWith ve I (st.addType a cls) := by
  refine ⟨fun x c hc => ?_, hs.2⟩
  simp only [CState.addType] at hc
  rw [Std.HashMap.getD_insert] at hc
  split at hc
  · rename_i hax
    have : a = x := beq_iff_eq.mp hax
    subst this
    rcases Std.HashSet.mem_insert.mp hc with hc | hc
    · have : cls = c := beq_iff_eq.mp hc
      subst this; exact h
    · exact hs.1 a c hc
  · exact hs.1 x c hc

theorem CState.addEdge_sound {dm : DatatypeMap} {ve : ValEmbed dm} {I : Interpretation dm}
    {st : CState} (hs : CSoundWith ve I st)
    {r a b : IRI} (h : I.objectProperties r (ιn I a) (ιn I b)) :
    CSoundWith ve I (st.addEdge r a b) := by
  unfold CState.addEdge
  split
  · exact hs
  · refine ⟨hs.1, fun r' x y hxy => ?_, fun r' x y hxy => ?_, fun r' y x hxy => ?_, hs.2.2.2.2⟩
    · rcases Std.HashSet.mem_insert.mp hxy with he | he
      · simp only [beq_iff_eq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact h
      · exact hs.2.1 _ _ _ he
    · simp only at hxy
      rw [Std.HashMap.getD_insert] at hxy
      split at hxy
      · rename_i he
        simp only [beq_iff_eq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rcases List.mem_cons.mp hxy with rfl | hxy
        · exact h
        · exact hs.2.2.1 _ _ _ hxy
      · exact hs.2.2.1 _ _ _ hxy
    · simp only at hxy
      rw [Std.HashMap.getD_insert] at hxy
      split at hxy
      · rename_i he
        simp only [beq_iff_eq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rcases List.mem_cons.mp hxy with rfl | hxy
        · exact h
        · exact hs.2.2.2.1 _ _ _ hxy
      · exact hs.2.2.2.1 _ _ _ hxy

theorem CState.addData_sound {dm : DatatypeMap} {ve : ValEmbed dm} {I : Interpretation dm}
    {st : CState} (hs : CSoundWith ve I st)
    {dp a : IRI} {v : Value} (h : ve.ok v ∧ I.dataProperties dp (ιn I a) (I.embedValue (ve.emb v))) :
    CSoundWith ve I (st.addData dp a v) := by
  unfold CState.addData
  dsimp only
  split
  · exact hs
  · refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, fun dp' x w hw => ?_, hs.2.2.2.2.2⟩
    simp only at hw
    rw [Std.HashMap.getD_insert] at hw
    split at hw
    · rename_i he
      simp only [beq_iff_eq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases List.mem_cons.mp hw with rfl | hw
      · exact h
      · exact hs.2.2.2.2.1 _ _ _ hw
    · exact hs.2.2.2.2.1 _ _ _ hw

theorem checkStep_sound {dm : DatatypeMap} {ve : ValEmbed dm} {p : Problem} {I : Interpretation dm}
    (hm : p.Models I) {sm : Std.HashMap IRI (List IRI)} (hsm : SmSound I sm)
    {st : CState} (hs : CSoundWith ve I st) (step : PStep) :
    CSoundWith ve I (checkStep (PArrays.of p) sm st step) := by
  cases step with
  | mem j =>
    simp only [checkStep]
    have hpush : CSoundWith ve I { st with mems := st.mems.push (memFact (PArrays.of p) sm st j) } := by
      refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun k a c hk => ?_⟩
      simp only [Array.getElem?_push] at hk
      split at hk
      · exact memFact_sound hm hsm hs (Option.some.inj hk)
      · exact hs.2.2.2.2.2 k a c hk
    split
    · rename_i a cls hf
      exact CState.addType_sound hpush (by simpa [holds] using memFact_sound hm hsm hs hf)
    · exact hpush
  | edge j =>
    simp only [checkStep]
    split
    · rename_i r a b hf
      exact CState.addEdge_sound hs (edgeFact_sound hm hs hf)
    · exact hs
  | data j =>
    simp only [checkStep]
    split
    · rename_i dp a v hf
      exact CState.addData_sound hs (dataFact_sound hm hs hf)
    · exact hs

/-- **Every fact the checker keeps holds in every model of the problem** (for any `ValEmbed dm`). -/
theorem checkClosureLog_sound_with {dm : DatatypeMap} (ve : ValEmbed dm) {p : Problem}
    {I : Interpretation dm} (hm : p.Models I)
    {sm : Std.HashMap IRI (List IRI)} (hsm : SmSound I sm) (log : Array PStep) :
    CSoundWith ve I (checkClosureLog p sm log) := by
  unfold checkClosureLog
  rw [← Array.foldl_toList]
  have key : ∀ (L : List PStep) (st : CState), CSoundWith ve I st →
      CSoundWith ve I (L.foldl (checkStep (PArrays.of p) sm) st) := by
    intro L
    induction L with
    | nil => intro st h; exact h
    | cons s rest ih => intro st h; exact ih _ (checkStep_sound hm hsm h s)
  apply key
  refine ⟨fun a c h => ?_, fun r a b h => ?_, fun r a b h => ?_, fun r b a h => ?_,
    fun dp a v h => ?_, fun j a c h => ?_⟩ <;> simp at h

/-- **Every fact the checker keeps holds in every `datatypeMap` model of the problem.** -/
theorem checkClosureLog_sound {p : Problem} {I : Interpretation datatypeMap} (hm : p.Models I)
    {sm : Std.HashMap IRI (List IRI)} (hsm : SmSound I sm) (log : Array PStep) :
    CSound I (checkClosureLog p sm log) :=
  checkClosureLog_sound_with ValEmbed.std hm hsm log

/-- **Every fact the checker keeps holds in every `realDatatypeMap` model of the problem.** -/
theorem checkClosureLog_sound_real {p : Problem} {I : Interpretation realDatatypeMap} (hm : p.Models I)
    {sm : Std.HashMap IRI (List IRI)} (hsm : SmSound I sm) (log : Array PStep) :
    CSoundReal I (checkClosureLog p sm log) :=
  checkClosureLog_sound_with ValEmbed.real hm hsm log

end Sound

end Sabrina.OWL2.Classifiers
