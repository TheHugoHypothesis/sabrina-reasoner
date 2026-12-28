import Proofs.Frontend.IO.FunctionalSyntaxFastSeqDoc

/-! Suffix-invariance and cache/budget monotonicity for the reference parser
    (`Sabrina.OWL2.FunctionalSyntax`), plus the `RefBodyItems` chunk-composition relation.

    Used by `FunctionalSyntaxFastSplit` (Step B3d) to prove that parsing top-level body chunks
    in parallel (each starting with an empty `expanded` cache and the full remaining header
    budget `B`) and joining them in order produces the exact same result as sequential parsing
    whenever total chunk budget spent is at most `B`. -/

namespace Sabrina.OWL2.FunctionalSyntaxFast.Proofs

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.FunctionalSyntaxFast

/-! ### 1. `ExpandStateSub` and `expandIRI` Monotonicity -/

/-- `ExpandStateSub st1 st2` says `st2` has the same prefix table as `st1`, a superset
    expansion cache, well-formed `prefixIndex` tables, no `:` in any declared prefix name,
    and every cached expansion in `st2` agrees with `st2.lookupPrefix`. -/
structure ExpandStateSub (st1 st2 : ExpandState) : Prop where
  prefixes_eq : st2.prefixes = st1.prefixes
  prefixIdx_wf1 : ∀ k, st1.prefixIndex.get? k = st1.prefixes.lookup k
  prefixIdx_wf2 : ∀ k, st2.prefixIndex.get? k = st2.prefixes.lookup k
  expanded_sub : ∀ k v, st1.expanded.get? k = some v → st2.expanded.get? k = some v
  valid_expanded2 : ∀ pfx loc base iri,
    st2.lookupPrefix pfx = some base →
    st2.expanded.get? (pfx ++ ":" ++ loc) = some iri →
    iri = base ++ loc
  no_colon : ∀ kv ∈ st2.prefixes, ':' ∉ kv.1.toList

private theorem lookupPrefix_eq_lookup {st : ExpandState}
    (hwf : ∀ k, st.prefixIndex.get? k = st.prefixes.lookup k) (pfx : String) :
    st.lookupPrefix pfx = st.prefixes.lookup pfx := by
  unfold ExpandState.lookupPrefix
  rw [hwf pfx]
  cases st.prefixes.lookup pfx <;> rfl

theorem ExpandStateSub.lookupPrefix_eq {st1 st2 : ExpandState} (h : ExpandStateSub st1 st2)
    (pfx : String) : st2.lookupPrefix pfx = st1.lookupPrefix pfx := by
  rw [lookupPrefix_eq_lookup h.prefixIdx_wf2, lookupPrefix_eq_lookup h.prefixIdx_wf1, h.prefixes_eq]

private theorem lookup_mem_prefixes {pm : PrefixMap} {k v : String}
    (h : pm.lookup k = some v) : (k, v) ∈ pm := by
  induction pm with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup] at h
    by_cases heq : (k == a) = true
    · simp only [heq, Option.some.injEq] at h
      have hka : k = a := beq_iff_eq.mp heq
      subst hka; subst h; exact List.Mem.head _
    · simp only [Bool.eq_false_iff.mpr heq] at h
      exact List.Mem.tail _ (ih h)

private theorem split_colon_eq {p1 l1 p2 l2 : String}
    (h1 : ':' ∉ p1.toList) (h2 : ':' ∉ p2.toList)
    (heq : p1 ++ ":" ++ l1 = p2 ++ ":" ++ l2) : p1 = p2 ∧ l1 = l2 := by
  have hlist : p1.toList ++ ':' :: l1.toList = p2.toList ++ ':' :: l2.toList := by
    have := congrArg String.toList heq
    simpa [String.toList_append] using this
  have hgo : ∀ (a b c d : List Char), ':' ∉ a → ':' ∉ b →
      a ++ ':' :: c = b ++ ':' :: d → a = b ∧ c = d := by
    intro a
    induction a with
    | nil =>
      intro b c d _ hb h
      cases b with
      | nil => injection h with _ hcd; exact ⟨rfl, hcd⟩
      | cons x xs =>
        injection h with hxc _; subst hxc
        exact False.elim (hb (List.Mem.head _))
    | cons x xs ih =>
      intro b c d ha hb h
      cases b with
      | nil =>
        injection h with hxc _; subst hxc
        exact False.elim (ha (List.Mem.head _))
      | cons y ys =>
        injection h with hxy hrest; subst hxy
        have ⟨h1', h2'⟩ := ih ys c d (fun hm => ha (List.Mem.tail _ hm))
          (fun hm => hb (List.Mem.tail _ hm)) hrest
        exact ⟨congrArg (x :: ·) h1', h2'⟩
  have ⟨hp, hl⟩ := hgo p1.toList p2.toList l1.toList l2.toList h1 h2 hlist
  exact ⟨by have := congrArg String.ofList hp; simpa using this,
         by have := congrArg String.ofList hl; simpa using this⟩

private theorem expandIRI_lift {pfx loc : String} {st1 st1' st2 : ExpandState} {iri : IRI}
    {b1 b2 : Nat}
    (h1 : FunctionalSyntax.expandIRI pfx loc st1 = .ok (iri, st1'))
    (hb1 : st1.iriBudget = some b1)
    (hsub : ExpandStateSub st1 st2)
    (hb2 : st2.iriBudget = some b2) :
    ∃ b1', st1'.iriBudget = some b1' ∧ b1' ≤ b1 ∧
      (b1 - b1' ≤ b2 → ∃ st2' b2',
        FunctionalSyntax.expandIRI pfx loc st2 = .ok (iri, st2') ∧
        ExpandStateSub st1' st2' ∧
        st2'.iriBudget = some b2' ∧
        b2' ≤ b2 ∧
        b2 - b2' ≤ b1 - b1') := by
  unfold FunctionalSyntax.expandIRI at h1 ⊢
  dsimp only at h1 ⊢
  cases hg1 : st1.expanded.get? (pfx ++ ":" ++ loc) with
  | some v1 =>
    rw [hg1] at h1; dsimp only at h1
    injection h1 with h'; injection h' with hv hs; subst hv; subst hs
    have hg2 := hsub.expanded_sub _ _ hg1
    refine ⟨b1, hb1, Nat.le_refl _, fun _ => ?_⟩
    rw [hg2]
    exact ⟨st2, b2, rfl, hsub, hb2, Nat.le_refl _, by omega⟩
  | none =>
    rw [hg1] at h1; dsimp only at h1
    cases hl1 : st1.lookupPrefix pfx with
    | none => rw [hl1] at h1; cases h1
    | some base =>
      rw [hl1, hb1] at h1; dsimp only at h1
      split at h1
      · cases h1
      · rename_i hle_b1
        injection h1 with h'; injection h' with hiri hs1; subst hiri; subst hs1
        have hl2 : st2.lookupPrefix pfx = some base := by rw [hsub.lookupPrefix_eq, hl1]
        have hnc_pfx : ':' ∉ pfx.toList := by
          rw [lookupPrefix_eq_lookup hsub.prefixIdx_wf2] at hl2
          exact hsub.no_colon _ (lookup_mem_prefixes hl2)
        refine ⟨b1 - (base ++ loc).utf8ByteSize, rfl, Nat.sub_le _ _, fun hbud => ?_⟩
        cases hg2 : st2.expanded.get? (pfx ++ ":" ++ loc) with
        | some v2 =>
          have hv2 : v2 = base ++ loc := hsub.valid_expanded2 pfx loc base v2 hl2 hg2
          subst hv2
          refine ⟨st2, b2, rfl, ?_, hb2, Nat.le_refl _, by omega⟩
          refine ⟨hsub.prefixes_eq, hsub.prefixIdx_wf1, hsub.prefixIdx_wf2, ?_,
            hsub.valid_expanded2, hsub.no_colon⟩
          intro k v hk
          rw [Std.HashMap.get?_insert] at hk
          by_cases hkeq : (pfx ++ ":" ++ loc == k) = true
          · simp only [hkeq, ↓reduceIte, Option.some.injEq] at hk
            have := beq_iff_eq.mp hkeq; subst this; subst hk; exact hg2
          · simp only [Bool.eq_false_iff.mpr hkeq] at hk
            exact hsub.expanded_sub k v hk
        | none =>
          rw [hl2, hb2]; dsimp only
          have hnotgt : ¬ (base ++ loc).utf8ByteSize > b2 := by omega
          simp only [hnotgt, ↓reduceIte]
          refine ⟨{ st2 with
            expanded := st2.expanded.insert (pfx ++ ":" ++ loc) (base ++ loc)
            iriBudget := some (b2 - (base ++ loc).utf8ByteSize) },
            b2 - (base ++ loc).utf8ByteSize, rfl, ?_, rfl, Nat.sub_le _ _, by omega⟩
          refine ⟨hsub.prefixes_eq, hsub.prefixIdx_wf1, hsub.prefixIdx_wf2, ?_, ?_, hsub.no_colon⟩
          · intro k v hk
            rw [Std.HashMap.get?_insert] at hk ⊢
            by_cases hkeq : (pfx ++ ":" ++ loc == k) = true
            · simp only [hkeq, ↓reduceIte] at hk ⊢; exact hk
            · simp only [Bool.eq_false_iff.mpr hkeq] at hk ⊢
              exact hsub.expanded_sub k v hk
          · intro pfx' loc' base' iri' hl' hg'
            rw [Std.HashMap.get?_insert] at hg'
            by_cases hkeq : (pfx ++ ":" ++ loc == pfx' ++ ":" ++ loc') = true
            · simp only [hkeq, ↓reduceIte, Option.some.injEq] at hg'
              have hnc' : ':' ∉ pfx'.toList := by
                have hl'' : st2.prefixes.lookup pfx' = some base' := by
                  rw [← lookupPrefix_eq_lookup hsub.prefixIdx_wf2]; exact hl'
                exact hsub.no_colon _ (lookup_mem_prefixes hl'')
              have ⟨hp, hl⟩ := split_colon_eq hnc_pfx hnc' (beq_iff_eq.mp hkeq)
              subst hp; subst hl
              have hbeq : base' = base := by
                have : some base' = some base := by rw [← hl', ← hl2]; rfl
                injection this
              subst hbeq; exact hg'.symm
            · simp only [Bool.eq_false_iff.mpr hkeq] at hg'
              exact hsub.valid_expanded2 pfx' loc' base' iri' hl' hg'

/-! ### 2. Generic `LiftSpec` and Composition Combinators -/

/-- Unified suffix-invariance + cache/budget monotonicity specification for a reference parser. -/
def LiftSpec {α : Type}
    (p : List Token → ExpandState → Except String (α × List Token × ExpandState))
    (needNonEmpty : Bool := false) : Prop :=
  ∀ {ts rem suf : List Token} {st1 st1' st2 : ExpandState} {v : α} {b1 b2 : Nat},
    p ts st1 = .ok (v, rem, st1') →
    (needNonEmpty = true → rem ≠ []) →
    st1.iriBudget = some b1 →
    ExpandStateSub st1 st2 →
    st2.iriBudget = some b2 →
    ∃ b1', st1'.iriBudget = some b1' ∧ b1' ≤ b1 ∧
      (b1 - b1' ≤ b2 → ∃ st2' b2',
        p (ts ++ suf) st2 = .ok (v, rem ++ suf, st2') ∧
        ExpandStateSub st1' st2' ∧
        st2'.iriBudget = some b2' ∧
        b2' ≤ b2 ∧
        b2 - b2' ≤ b1 - b1')

/-- Length-bounded version of `LiftSpec`, used for well-founded inductions. -/
def LiftSpecLe {α : Type} (n : Nat)
    (p : List Token → ExpandState → Except String (α × List Token × ExpandState))
    (needNonEmpty : Bool := false) : Prop :=
  ∀ {ts rem suf : List Token} {st1 st1' st2 : ExpandState} {v : α} {b1 b2 : Nat},
    ts.length ≤ n →
    p ts st1 = .ok (v, rem, st1') →
    (needNonEmpty = true → rem ≠ []) →
    st1.iriBudget = some b1 →
    ExpandStateSub st1 st2 →
    st2.iriBudget = some b2 →
    ∃ b1', st1'.iriBudget = some b1' ∧ b1' ≤ b1 ∧
      (b1 - b1' ≤ b2 → ∃ st2' b2',
        p (ts ++ suf) st2 = .ok (v, rem ++ suf, st2') ∧
        ExpandStateSub st1' st2' ∧
        st2'.iriBudget = some b2' ∧
        b2' ≤ b2 ∧
        b2 - b2' ≤ b1 - b1')

private theorem liftSpec_to_le {α : Type} {n : Nat}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)} {ne : Bool}
    (h : LiftSpec p ne) : LiftSpecLe n p ne :=
  fun _ hp hne hb1 hsub hb2 => h hp hne hb1 hsub hb2

private theorem ExpandStateSub.withBudget {st1 st2 : ExpandState} (h : ExpandStateSub st1 st2)
    (b : Option Nat) : ExpandStateSub st1 { st2 with iriBudget := b } :=
  ⟨h.prefixes_eq, h.prefixIdx_wf1, h.prefixIdx_wf2, h.expanded_sub, h.valid_expanded2, h.no_colon⟩

private theorem lift_chain2_le {α β : Type} {n1 n2 : Nat}
    {p1 : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {p2 : List Token → ExpandState → Except String (β × List Token × ExpandState)}
    {ne1 ne2 : Bool} (h1 : LiftSpecLe n1 p1 ne1) (h2 : LiftSpecLe n2 p2 ne2)
    {ts rem1 rem2 suf : List Token} {st1 st1a st1b st2 : ExpandState} {a : α} {b : β} {b1 b2 : Nat}
    (hl1 : ts.length ≤ n1) (hl2 : rem1.length ≤ n2)
    (hp1 : p1 ts st1 = .ok (a, rem1, st1a))
    (hp2 : p2 rem1 st1a = .ok (b, rem2, st1b))
    (hne1 : ne1 = true → rem1 ≠ []) (hne2 : ne2 = true → rem2 ≠ [])
    (hb1 : st1.iriBudget = some b1) (hsub : ExpandStateSub st1 st2) (hb2 : st2.iriBudget = some b2) :
    ∃ b1b, st1b.iriBudget = some b1b ∧ b1b ≤ b1 ∧
      (b1 - b1b ≤ b2 → ∃ st2a st2b b2b,
        p1 (ts ++ suf) st2 = .ok (a, rem1 ++ suf, st2a) ∧
        p2 (rem1 ++ suf) st2a = .ok (b, rem2 ++ suf, st2b) ∧
        ExpandStateSub st1b st2b ∧ st2b.iriBudget = some b2b ∧ b2b ≤ b2 ∧ b2 - b2b ≤ b1 - b1b) := by
  obtain ⟨b1a, hb1a, hle1a, hgo1⟩ := h1 (suf := suf) hl1 hp1 hne1 hb1 hsub hb2
  have hsub_big := hsub.withBudget (some b1)
  obtain ⟨b1a', hb1a', _, hgo1_big⟩ := h1 (suf := []) hl1 hp1 hne1 hb1 hsub_big (b2 := b1) rfl
  have hbeq_a : b1a' = b1a := Option.some.inj (hb1a'.symm.trans hb1a)
  rw [hbeq_a] at hgo1_big
  obtain ⟨st2a_big, b2a_big, _, hsub_a_big, hb2a_big, _, _⟩ := hgo1_big (by omega)
  obtain ⟨b1b, hb1b, hle1b, _⟩ := h2 (suf := []) hl2 hp2 hne2 hb1a hsub_a_big hb2a_big
  refine ⟨b1b, hb1b, by omega, fun hbud => ?_⟩
  obtain ⟨st2a, b2a, hp1', hsub2a, hb2a, hle2a, hsp2a⟩ := hgo1 (by omega)
  obtain ⟨b1b', hb1b', _, hgo2⟩ := h2 (suf := suf) hl2 hp2 hne2 hb1a hsub2a hb2a
  have hbeq : b1b' = b1b := Option.some.inj (hb1b'.symm.trans hb1b)
  rw [hbeq] at hgo2
  have hbud2 : b1a - b1b ≤ b2a := by clear h1 h2 hgo1 hgo1_big hgo2; omega
  obtain ⟨st2b, b2b, hp2', hsub2b, hb2b, hle2b, hsp2b⟩ := hgo2 hbud2
  have hle_tot : b2b ≤ b2 := Nat.le_trans hle2b hle2a
  have hsp_tot : b2 - b2b ≤ b1 - b1b := by
    clear h1 h2 hgo1 hgo1_big hgo2
    omega
  exact ⟨st2a, st2b, b2b, hp1', hp2', hsub2b, hb2b, hle_tot, hsp_tot⟩

private theorem lift_chain3_le {α β γ : Type} {n1 n2 n3 : Nat}
    {p1 : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {p2 : List Token → ExpandState → Except String (β × List Token × ExpandState)}
    {p3 : List Token → ExpandState → Except String (γ × List Token × ExpandState)}
    {ne1 ne2 ne3 : Bool}
    (h1 : LiftSpecLe n1 p1 ne1) (h2 : LiftSpecLe n2 p2 ne2) (h3 : LiftSpecLe n3 p3 ne3)
    {ts rem1 rem2 rem3 suf : List Token} {st1 st1a st1b st1c st2 : ExpandState}
    {a : α} {b : β} {c : γ} {b1 b2 : Nat}
    (hl1 : ts.length ≤ n1) (hl2 : rem1.length ≤ n2) (hl3 : rem2.length ≤ n3)
    (hp1 : p1 ts st1 = .ok (a, rem1, st1a))
    (hp2 : p2 rem1 st1a = .ok (b, rem2, st1b))
    (hp3 : p3 rem2 st1b = .ok (c, rem3, st1c))
    (hne1 : ne1 = true → rem1 ≠ []) (hne2 : ne2 = true → rem2 ≠ []) (hne3 : ne3 = true → rem3 ≠ [])
    (hb1 : st1.iriBudget = some b1) (hsub : ExpandStateSub st1 st2) (hb2 : st2.iriBudget = some b2) :
    ∃ b1c, st1c.iriBudget = some b1c ∧ b1c ≤ b1 ∧
      (b1 - b1c ≤ b2 → ∃ st2a st2b st2c b2c,
        p1 (ts ++ suf) st2 = .ok (a, rem1 ++ suf, st2a) ∧
        p2 (rem1 ++ suf) st2a = .ok (b, rem2 ++ suf, st2b) ∧
        p3 (rem2 ++ suf) st2b = .ok (c, rem3 ++ suf, st2c) ∧
        ExpandStateSub st1c st2c ∧ st2c.iriBudget = some b2c ∧ b2c ≤ b2 ∧ b2 - b2c ≤ b1 - b1c) := by
  obtain ⟨b1b, hb1b, hle1b, hgo12⟩ :=
    lift_chain2_le h1 h2 (suf := suf) hl1 hl2 hp1 hp2 hne1 hne2 hb1 hsub hb2
  have hsub_big := hsub.withBudget (some b1)
  obtain ⟨b1b', hb1b', _, hgo12_big⟩ :=
    lift_chain2_le h1 h2 (suf := []) hl1 hl2 hp1 hp2 hne1 hne2 hb1 hsub_big (b2 := b1) rfl
  have hbeq_b : b1b' = b1b := Option.some.inj (hb1b'.symm.trans hb1b)
  rw [hbeq_b] at hgo12_big
  obtain ⟨_, st2b_big, b2b_big, _, _, hsub_b_big, hb2b_big, _, _⟩ := hgo12_big (by omega)
  obtain ⟨b1c, hb1c, hle1c, _⟩ := h3 (suf := []) hl3 hp3 hne3 hb1b hsub_b_big hb2b_big
  refine ⟨b1c, hb1c, by omega, fun hbud => ?_⟩
  obtain ⟨st2a, st2b, b2b, hp1', hp2', hsub2b, hb2b, hle2b, hsp2b⟩ := hgo12 (by omega)
  obtain ⟨b1c', hb1c', _, hgo3⟩ := h3 (suf := suf) hl3 hp3 hne3 hb1b hsub2b hb2b
  have hbeq : b1c' = b1c := Option.some.inj (hb1c'.symm.trans hb1c)
  rw [hbeq] at hgo3
  have hbud3 : b1b - b1c ≤ b2b := by clear h1 h2 h3 hgo12 hgo12_big hgo3; omega
  obtain ⟨st2c, b2c, hp3', hsub2c, hb2c, hle2c, hsp2c⟩ := hgo3 hbud3
  have hle_tot : b2c ≤ b2 := Nat.le_trans hle2c hle2b
  have hsp_tot : b2 - b2c ≤ b1 - b1c := by
    clear h1 h2 h3 hgo12 hgo12_big hgo3
    omega
  exact ⟨st2a, st2b, st2c, b2c, hp1', hp2', hp3', hsub2c, hb2c, hle_tot, hsp_tot⟩

private theorem lift_chain2 {α β : Type}
    {p1 : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {p2 : List Token → ExpandState → Except String (β × List Token × ExpandState)}
    {ne1 ne2 : Bool} (h1 : LiftSpec p1 ne1) (h2 : LiftSpec p2 ne2)
    {ts rem1 rem2 suf : List Token} {st1 st1a st1b st2 : ExpandState} {a : α} {b : β} {b1 b2 : Nat}
    (hp1 : p1 ts st1 = .ok (a, rem1, st1a))
    (hp2 : p2 rem1 st1a = .ok (b, rem2, st1b))
    (hne1 : ne1 = true → rem1 ≠ []) (hne2 : ne2 = true → rem2 ≠ [])
    (hb1 : st1.iriBudget = some b1) (hsub : ExpandStateSub st1 st2) (hb2 : st2.iriBudget = some b2) :
    ∃ b1b, st1b.iriBudget = some b1b ∧ b1b ≤ b1 ∧
      (b1 - b1b ≤ b2 → ∃ st2a st2b b2b,
        p1 (ts ++ suf) st2 = .ok (a, rem1 ++ suf, st2a) ∧
        p2 (rem1 ++ suf) st2a = .ok (b, rem2 ++ suf, st2b) ∧
        ExpandStateSub st1b st2b ∧ st2b.iriBudget = some b2b ∧ b2b ≤ b2 ∧ b2 - b2b ≤ b1 - b1b) :=
  lift_chain2_le (liftSpec_to_le (n := ts.length) h1) (liftSpec_to_le (n := rem1.length) h2)
    (suf := suf) (Nat.le_refl _) (Nat.le_refl _) hp1 hp2 hne1 hne2 hb1 hsub hb2

private theorem lift_chain3 {α β γ : Type}
    {p1 : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {p2 : List Token → ExpandState → Except String (β × List Token × ExpandState)}
    {p3 : List Token → ExpandState → Except String (γ × List Token × ExpandState)}
    {ne1 ne2 ne3 : Bool} (h1 : LiftSpec p1 ne1) (h2 : LiftSpec p2 ne2) (h3 : LiftSpec p3 ne3)
    {ts rem1 rem2 rem3 suf : List Token} {st1 st1a st1b st1c st2 : ExpandState}
    {a : α} {b : β} {c : γ} {b1 b2 : Nat}
    (hp1 : p1 ts st1 = .ok (a, rem1, st1a))
    (hp2 : p2 rem1 st1a = .ok (b, rem2, st1b))
    (hp3 : p3 rem2 st1b = .ok (c, rem3, st1c))
    (hne1 : ne1 = true → rem1 ≠ []) (hne2 : ne2 = true → rem2 ≠ []) (hne3 : ne3 = true → rem3 ≠ [])
    (hb1 : st1.iriBudget = some b1) (hsub : ExpandStateSub st1 st2) (hb2 : st2.iriBudget = some b2) :
    ∃ b1c, st1c.iriBudget = some b1c ∧ b1c ≤ b1 ∧
      (b1 - b1c ≤ b2 → ∃ st2a st2b st2c b2c,
        p1 (ts ++ suf) st2 = .ok (a, rem1 ++ suf, st2a) ∧
        p2 (rem1 ++ suf) st2a = .ok (b, rem2 ++ suf, st2b) ∧
        p3 (rem2 ++ suf) st2b = .ok (c, rem3 ++ suf, st2c) ∧
        ExpandStateSub st1c st2c ∧ st2c.iriBudget = some b2c ∧ b2c ≤ b2 ∧ b2 - b2c ≤ b1 - b1c) :=
  lift_chain3_le (liftSpec_to_le (n := ts.length) h1) (liftSpec_to_le (n := rem1.length) h2)
    (liftSpec_to_le (n := rem2.length) h3)
    (suf := suf) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hp1 hp2 hp3 hne1 hne2 hne3 hb1 hsub hb2

private theorem expectRParenTok_append {ctx : String} {ts rem suf : List Token}
    (h : expectRParenTok ctx ts = .ok rem) :
    expectRParenTok ctx (ts ++ suf) = .ok (rem ++ suf) ∧ ts ≠ [] := by
  cases ts with
  | nil => simp [expectRParenTok] at h
  | cons t r =>
    cases t <;> simp [expectRParenTok] at h
    subst h; exact ⟨rfl, by simp⟩

private theorem expectKwLParen_append {kw : String} {ts rem suf : List Token}
    (h : expectKwLParen kw ts = .ok rem) :
    expectKwLParen kw (ts ++ suf) = .ok (rem ++ suf) ∧ ts ≠ [] := by
  cases ts with
  | nil => simp [expectKwLParen] at h
  | cons t1 r1 =>
    cases r1 with
    | nil => cases t1 <;> simp [expectKwLParen] at h
    | cons t2 r2 =>
      cases t1 <;> cases t2 <;> simp only [expectKwLParen] at h
      all_goals try cases h
      split at h
      · rename_i hkw; injection h with hr; subst hr
        exact ⟨by simp [expectKwLParen, hkw], by simp⟩
      · cases h

private theorem skipBalancedLoop_append (depth : Nat) {ts rem suf : List Token}
    (h : FunctionalSyntax.skipBalancedLoop depth ts = .ok rem) :
    FunctionalSyntax.skipBalancedLoop depth (ts ++ suf) = .ok (rem ++ suf) := by
  induction ts generalizing depth with
  | nil => simp [FunctionalSyntax.skipBalancedLoop] at h
  | cons t r ih =>
    cases t with
    | lparen =>
      simp only [List.cons_append, FunctionalSyntax.skipBalancedLoop] at h ⊢
      exact ih (depth + 1) h
    | rparen =>
      cases depth with
      | zero =>
        simp only [List.cons_append, FunctionalSyntax.skipBalancedLoop] at h ⊢
        injection h with hr; subst hr; rfl
      | succ d =>
        simp only [List.cons_append, FunctionalSyntax.skipBalancedLoop] at h ⊢
        exact ih d h
    | _ =>
      simp only [List.cons_append, FunctionalSyntax.skipBalancedLoop] at h ⊢
      exact ih depth h

private theorem skipBalanced_append {ts rem suf : List Token}
    (h : FunctionalSyntax.skipBalanced ts = .ok rem) :
    FunctionalSyntax.skipBalanced (ts ++ suf) = .ok (rem ++ suf) := by
  cases ts with
  | nil => simp [FunctionalSyntax.skipBalanced] at h
  | cons t r =>
    cases t <;> simp only [List.cons_append, FunctionalSyntax.skipBalanced] at h ⊢
    all_goals try cases h
    cases hs : FunctionalSyntax.skipBalancedLoop 0 r with
    | error _ => rw [hs] at h; cases h
    | ok r1 =>
      rw [hs] at h
      rw [skipBalancedLoop_append (suf := suf) 0 hs]
      cases r1 with
      | nil => cases h
      | cons t2 r2 =>
        cases t2 with
        | rparen => injection h with hr; subst hr; rfl
        | _ => cases h

private theorem skipBalanced_len_lt {a b : List Token}
    (hab : FunctionalSyntax.skipBalanced a = .ok b) : b.length < a.length := by
  cases a with
  | nil => simp [FunctionalSyntax.skipBalanced] at hab
  | cons ta ra =>
    cases ta <;> simp only [FunctionalSyntax.skipBalanced] at hab
    all_goals try cases hab
    cases hloop : FunctionalSyntax.skipBalancedLoop 0 ra with
    | error _ => rw [hloop] at hab; cases hab
    | ok rl =>
      rw [hloop] at hab
      cases rl with
      | nil => cases hab
      | cons t2 r2 =>
        cases t2 with
        | rparen =>
          injection hab with hr; subst hr
          have hle : ∀ d x y, FunctionalSyntax.skipBalancedLoop d x = .ok y → y.length ≤ x.length := by
            intro d x; induction x generalizing d with
            | nil => intro y hy; simp [FunctionalSyntax.skipBalancedLoop] at hy
            | cons tx rx ihrx =>
              intro y hy; cases tx <;> simp only [FunctionalSyntax.skipBalancedLoop] at hy
              · exact Nat.le_succ_of_le (ihrx _ _ hy)
              · split at hy
                · injection hy with hy'; subst hy'; exact Nat.le_refl _
                · exact Nat.le_succ_of_le (ihrx _ _ hy)
              all_goals exact Nat.le_succ_of_le (ihrx _ _ hy)
          have := hle 0 ra (.rparen :: r2) hloop
          simp only [List.length_cons] at this ⊢; omega
        | _ => cases hab

private theorem skipAnnotations_append_aux (n : Nat) :
    ∀ {ts rem suf : List Token}, ts.length ≤ n →
      FunctionalSyntax.skipAnnotations ts = .ok rem → rem ≠ [] →
      FunctionalSyntax.skipAnnotations (ts ++ suf) = .ok (rem ++ suf) := by
  induction n with
  | zero =>
    intro ts rem suf hlen h hne
    cases ts with
    | nil =>
      rw [FunctionalSyntax.skipAnnotations] at h
      · injection h with hr; exact False.elim (hne hr.symm)
      · intro _ hc; cases hc
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ts rem suf hlen h hne
    cases ts with
    | nil =>
      rw [FunctionalSyntax.skipAnnotations] at h
      · injection h with hr; exact False.elim (hne hr.symm)
      · intro _ hc; cases hc
    | cons t r =>
      by_cases hka : t = .keyword "Annotation"
      · subst hka
        rw [FunctionalSyntax.skipAnnotations] at h
        rw [List.cons_append, FunctionalSyntax.skipAnnotations]
        split at h
        · cases h
        · rename_i rem1 hs
          have hlt := skipBalanced_len_lt hs
          have hs' := skipBalanced_append (suf := suf) hs
          split
          · rename_i _ h2; rw [hs'] at h2; cases h2
          · rename_i rem1' h2; rw [hs'] at h2; injection h2 with h2'; subst h2'
            exact ih (by simp only [List.length_cons] at hlen; omega) h hne
      · have hne_ann : ∀ r', t :: r ≠ .keyword "Annotation" :: r' := fun _ heq => hka (by injection heq)
        have hne_ann2 : ∀ r', t :: (r ++ suf) ≠ .keyword "Annotation" :: r' := fun _ heq => hka (by injection heq)
        rw [FunctionalSyntax.skipAnnotations] at h
        · rw [List.cons_append, FunctionalSyntax.skipAnnotations]
          · injection h with hr; subst hr; rfl
          · exact hne_ann2
        · exact hne_ann

private theorem skipAnnotations_append {ts rem suf : List Token}
    (h : FunctionalSyntax.skipAnnotations ts = .ok rem) (hne : rem ≠ []) :
    FunctionalSyntax.skipAnnotations (ts ++ suf) = .ok (rem ++ suf) :=
  skipAnnotations_append_aux ts.length (Nat.le_refl _) h hne

/-! ### 3. `LiftSpec` for Primitives and Combinators -/

theorem parseIRI_lift : LiftSpec FunctionalSyntax.parseIRI false := by
  intro ts rem suf st1 st1' st2 v b1 b2 hp _ hb1 hsub hb2
  cases ts with
  | nil => simp [FunctionalSyntax.parseIRI] at hp
  | cons t r =>
    cases t with
    | fullIRI s =>
      simp only [FunctionalSyntax.parseIRI, List.cons_append] at hp ⊢
      injection hp with h1; injection h1 with hv h2; injection h2 with hr hs
      subst hv; subst hr; subst hs
      exact ⟨b1, hb1, Nat.le_refl _, fun _ => ⟨st2, b2, rfl, hsub, hb2, Nat.le_refl _, by omega⟩⟩
    | abbrevIRI pfx loc =>
      simp only [FunctionalSyntax.parseIRI, List.cons_append] at hp ⊢
      obtain ⟨⟨iri, st1a⟩, hexp, hret⟩ := except_bind_ok hp
      injection hret with h1; injection h1 with hv h2; injection h2 with hr hs
      subst hv; subst hr; subst hs
      obtain ⟨b1', hb1', hle1, hgo⟩ := expandIRI_lift hexp hb1 hsub hb2
      refine ⟨b1', hb1', hle1, fun hbud => ?_⟩
      obtain ⟨st2', b2', hexp2, hsub2, hb2', hle2, hsp2⟩ := hgo hbud
      exact ⟨st2', b2', by simp [bind, Except.bind, hexp2], hsub2, hb2', hle2, hsp2⟩
    | prefixName pfx =>
      simp only [FunctionalSyntax.parseIRI, List.cons_append] at hp ⊢
      obtain ⟨⟨iri, st1a⟩, hexp, hret⟩ := except_bind_ok hp
      injection hret with h1; injection h1 with hv h2; injection h2 with hr hs
      subst hv; subst hr; subst hs
      obtain ⟨b1', hb1', hle1, hgo⟩ := expandIRI_lift hexp hb1 hsub hb2
      refine ⟨b1', hb1', hle1, fun hbud => ?_⟩
      obtain ⟨st2', b2', hexp2, hsub2, hb2', hle2, hsp2⟩ := hgo hbud
      exact ⟨st2', b2', by simp [bind, Except.bind, hexp2], hsub2, hb2', hle2, hsp2⟩
    | _ => simp [FunctionalSyntax.parseIRI] at hp

theorem parseIndividual_lift (docId : String) : LiftSpec (FunctionalSyntax.parseIndividual docId) false := by
  intro ts rem suf st1 st1' st2 v b1 b2 hp _ hb1 hsub hb2
  cases ts with
  | nil =>
    simp [FunctionalSyntax.parseIndividual, FunctionalSyntax.parseIRI, bind, Except.bind] at hp
  | cons t r =>
    cases t with
    | nodeID lid =>
      simp only [FunctionalSyntax.parseIndividual, List.cons_append] at hp ⊢
      injection hp with h1; injection h1 with hv h2; injection h2 with hr hs
      subst hv; subst hr; subst hs
      exact ⟨b1, hb1, Nat.le_refl _, fun _ => ⟨st2, b2, rfl, hsub, hb2, Nat.le_refl _, by omega⟩⟩
    | _ =>
      unfold FunctionalSyntax.parseIndividual at hp ⊢
      simp only [List.cons_append] at ⊢
      dsimp only at hp ⊢
      obtain ⟨⟨iri, rest, st1a⟩, hi, hret⟩ := except_bind_ok hp
      injection hret with h1; injection h1 with hv h2; injection h2 with hr hs
      subst hv; subst hr; subst hs
      obtain ⟨b1', hb1', hle1, hgo⟩ := parseIRI_lift (suf := suf) hi (fun h => by cases h) hb1 hsub hb2
      refine ⟨b1', hb1', hle1, fun hbud => ?_⟩
      obtain ⟨st2', b2', hi2, hsub2, hb2', hle2, hsp2⟩ := hgo hbud
      exact ⟨st2', b2', by simp only [← List.cons_append, bind, Except.bind, hi2], hsub2, hb2', hle2, hsp2⟩

theorem parseLiteral_lift : LiftSpec FunctionalSyntax.parseLiteral true := by
  intro ts rem suf st1 st1' st2 v b1 b2 hp hne hb1 hsub hb2
  have hrem_ne := hne rfl
  cases ts with
  | nil => simp [FunctionalSyntax.parseLiteral] at hp
  | cons t r =>
    cases t with
    | quotedStr raw =>
      cases r with
      | nil =>
        simp only [FunctionalSyntax.parseLiteral] at hp
        injection hp with h1; injection h1 with _ h2; injection h2 with hr _
        exact False.elim (hrem_ne hr.symm)
      | cons t2 r2 =>
        cases t2 with
        | caret2 =>
          simp only [FunctionalSyntax.parseLiteral, List.cons_append] at hp ⊢
          obtain ⟨⟨dt, rem1, st1a⟩, hi, hret⟩ := except_bind_ok hp
          injection hret with h1; injection h1 with hv h2; injection h2 with hr hs
          subst hv; subst hr; subst hs
          obtain ⟨b1', hb1', hle1, hgo⟩ := parseIRI_lift (suf := suf) hi (fun h => by cases h) hb1 hsub hb2
          refine ⟨b1', hb1', hle1, fun hbud => ?_⟩
          obtain ⟨st2', b2', hi2, hsub2, hb2', hle2, hsp2⟩ := hgo hbud
          exact ⟨st2', b2', by simp [bind, Except.bind, hi2], hsub2, hb2', hle2, hsp2⟩
        | langTag tag =>
          simp only [FunctionalSyntax.parseLiteral, List.cons_append] at hp ⊢
          injection hp with h1; injection h1 with hv h2; injection h2 with hr hs
          subst hv; subst hr; subst hs
          exact ⟨b1, hb1, Nat.le_refl _, fun _ => ⟨st2, b2, rfl, hsub, hb2, Nat.le_refl _, by omega⟩⟩
        | _ =>
          simp only [FunctionalSyntax.parseLiteral, List.cons_append] at hp ⊢
          injection hp with h1; injection h1 with hv h2; injection h2 with hr hs
          subst hv; subst hr; subst hs
          exact ⟨b1, hb1, Nat.le_refl _, fun _ => ⟨st2, b2, rfl, hsub, hb2, Nat.le_refl _, by omega⟩⟩
    | _ => simp [FunctionalSyntax.parseLiteral] at hp

theorem parseObjProp_lift : LiftSpec FunctionalSyntax.parseObjProp false := by
  intro ts rem suf st1 st1' st2 v b1 b2 hp _ hb1 hsub hb2
  cases ts with
  | nil => simp [FunctionalSyntax.parseObjProp, FunctionalSyntax.parseIRI, bind, Except.bind] at hp
  | cons t1 r1 =>
    cases t1 with
    | keyword k =>
      by_cases hk : k = "ObjectInverseOf"
      · subst hk
        cases r1 with
        | nil => simp [FunctionalSyntax.parseObjProp] at hp
        | cons t2 r2 =>
          cases t2 with
          | lparen =>
            simp only [FunctionalSyntax.parseObjProp, List.cons_append] at hp ⊢
            obtain ⟨⟨r, rem1, st1a⟩, hi, hret⟩ := except_bind_ok hp
            cases rem1 with
            | nil => cases hret
            | cons t3 r3 =>
              cases t3 with
              | rparen =>
                injection hret with h1; injection h1 with hv h2; injection h2 with hr hs
                subst hv; subst hr; subst hs
                obtain ⟨b1', hb1', hle1, hgo⟩ := parseIRI_lift (suf := suf) hi (fun h => by cases h) hb1 hsub hb2
                refine ⟨b1', hb1', hle1, fun hbud => ?_⟩
                obtain ⟨st2', b2', hi2, hsub2, hb2', hle2, hsp2⟩ := hgo hbud
                exact ⟨st2', b2', by simp [bind, Except.bind, hi2], hsub2, hb2', hle2, hsp2⟩
              | _ => cases hret
          | _ => simp [FunctionalSyntax.parseObjProp] at hp
      · cases r1 with
        | nil => simp [FunctionalSyntax.parseObjProp, hk, FunctionalSyntax.parseIRI, bind, Except.bind] at hp
        | cons t2 r2 =>
          cases t2 <;> simp [FunctionalSyntax.parseObjProp, hk, FunctionalSyntax.parseIRI, bind, Except.bind] at hp
    | _ =>
      unfold FunctionalSyntax.parseObjProp at hp ⊢
      simp only [List.cons_append] at ⊢
      dsimp only at hp ⊢
      obtain ⟨⟨r, rest, st1a⟩, hi, hret⟩ := except_bind_ok hp
      injection hret with h1; injection h1 with hv h2; injection h2 with hr hs
      subst hv; subst hr; subst hs
      obtain ⟨b1', hb1', hle1, hgo⟩ := parseIRI_lift (suf := suf) hi (fun h => by cases h) hb1 hsub hb2
      refine ⟨b1', hb1', hle1, fun hbud => ?_⟩
      obtain ⟨st2', b2', hi2, hsub2, hb2', hle2, hsp2⟩ := hgo hbud
      exact ⟨st2', b2', by simp only [← List.cons_append, bind, Except.bind, hi2], hsub2, hb2', hle2, hsp2⟩

theorem parseFacetPair_lift : LiftSpec FunctionalSyntax.parseFacetPair true := by
  intro ts rem suf st1 st1' st2 v b1 b2 hp hne hb1 hsub hb2
  obtain ⟨⟨f, rem1, st1a⟩, h1, hrest⟩ := except_bind_ok hp
  obtain ⟨⟨b, rem2, st1b⟩, h2, hret⟩ := except_bind_ok hrest
  injection hret with h'; injection h' with hv h''; injection h'' with hr hs
  subst hv; subst hr; subst hs
  obtain ⟨b1b, hb1b, hle1b, hgo⟩ := lift_chain2 parseIRI_lift parseLiteral_lift
    (suf := suf) h1 h2 (fun h => by cases h) hne hb1 hsub hb2
  refine ⟨b1b, hb1b, hle1b, fun hbud => ?_⟩
  obtain ⟨st2a, st2b, b2b, hf2, hb2_ok, hsub2b, hb2b, hle2b, hsp2b⟩ := hgo hbud
  exact ⟨st2b, b2b, by
    unfold FunctionalSyntax.parseFacetPair
    simp only [bind, Except.bind, hf2, hb2_ok], hsub2b, hb2b, hle2b, hsp2b⟩

private theorem parseManyUntilRParen_nonempty {α : Type}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length}
    {acc xs : List α} {ts rem : List Token} {st st' : ExpandState}
    (h : FunctionalSyntax.parseManyUntilRParen p hdec acc ts st = .ok (xs, rem, st')) :
    ts ≠ [] := by
  intro hnil; subst hnil
  rw [FunctionalSyntax.parseManyUntilRParen] at h
  · split at h
    · cases h
    · rename_i x r s hp
      have := hdec [] st x r s hp; simp at this
  · intro _ hc; cases hc

theorem parseManyUntilRParen_lift {α : Type}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length}
    {neP : Bool} (hpLift : LiftSpec p neP) (acc : List α) :
    LiftSpec (FunctionalSyntax.parseManyUntilRParen p hdec acc) false := by
  suffices ∀ (n : Nat) (acc : List α),
      LiftSpecLe n (FunctionalSyntax.parseManyUntilRParen p hdec acc) false by
    intro ts rem suf st1 st1' st2 v b1 b2 h _ hb1 hsub hb2
    exact this ts.length acc (Nat.le_refl _) h (fun h => by cases h) hb1 hsub hb2
  intro n; induction n with
  | zero =>
    intro acc ts rem suf st1 st1' st2 v b1 b2 hlen h _ _ _ _
    cases ts with
    | nil => exact False.elim (parseManyUntilRParen_nonempty h rfl)
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro acc ts rem suf st1 st1' st2 v b1 b2 hlen h _ hb1 hsub hb2
    cases ts with
    | nil => exact False.elim (parseManyUntilRParen_nonempty h rfl)
    | cons t r =>
      by_cases hrp : t = .rparen
      · subst hrp
        rw [FunctionalSyntax.parseManyUntilRParen] at h
        rw [List.cons_append, FunctionalSyntax.parseManyUntilRParen]
        injection h with h1; injection h1 with hv h2; injection h2 with hr hs
        subst hv; subst hr; subst hs
        exact ⟨b1, hb1, Nat.le_refl _, fun _ => ⟨st2, b2, rfl, hsub, hb2, Nat.le_refl _, by omega⟩⟩
      · have hne_rp : ∀ rest, t :: r ≠ Token.rparen :: rest := fun _ heq => hrp (by injection heq)
        have hne_rp2 : ∀ rest, t :: (r ++ suf) ≠ Token.rparen :: rest := fun _ heq => hrp (by injection heq)
        rw [FunctionalSyntax.parseManyUntilRParen] at h
        · split at h
          · cases h
          · rename_i x rem1 st1a hp1
            have hlt1 := hdec _ st1 x rem1 st1a hp1
            have hrem1_ne : rem1 ≠ [] := parseManyUntilRParen_nonempty h
            obtain ⟨b1b, hb1b, hle1b, hgo⟩ :=
              lift_chain2_le (liftSpec_to_le (n := (t :: r).length) hpLift) (ih (x :: acc))
                (suf := suf) (Nat.le_refl _) (by omega) hp1 h (fun _ => hrem1_ne) (fun h => by cases h)
                hb1 hsub hb2
            refine ⟨b1b, hb1b, hle1b, fun hbud => ?_⟩
            obtain ⟨st2a, st2b, b2b, hp2, hm2, hsub2b, hb2b, hle2b, hsp2b⟩ := hgo hbud
            refine ⟨st2b, b2b, ?_, hsub2b, hb2b, hle2b, hsp2b⟩
            rw [List.cons_append, FunctionalSyntax.parseManyUntilRParen]
            · split
              · rename_i _ h'; rw [← List.cons_append, hp2] at h'; cases h'
              · rename_i x' r1' s1' h'; rw [← List.cons_append, hp2] at h'
                injection h' with h1; injection h1 with hx h2; injection h2 with hr1 hs1
                subst hx; subst hr1; subst hs1; exact hm2
            · exact hne_rp2
        · exact hne_rp

theorem parseAtLeastTwo_lift {α : Type} {ctx : String}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length}
    {neP : Bool} (hpLift : LiftSpec p neP) :
    LiftSpec (FunctionalSyntax.parseAtLeastTwo ctx p hdec) false := by
  intro ts rem suf st1 st1' st2 v b1 b2 h _ hb1 hsub hb2
  cases ts with
  | nil =>
    unfold FunctionalSyntax.parseAtLeastTwo at h
    obtain ⟨⟨x1, rem1, st1a⟩, hp1, _⟩ := except_bind_ok h
    have := hdec [] st1 x1 rem1 st1a hp1; simp at this
  | cons t r =>
    by_cases hrp : t = .rparen
    · subst hrp; simp [FunctionalSyntax.parseAtLeastTwo] at h
    · have hne1 : ∀ rest, t :: r ≠ Token.rparen :: rest := fun _ heq => hrp (by injection heq)
      have hne1' : ∀ rest, t :: (r ++ suf) ≠ Token.rparen :: rest := fun _ heq => hrp (by injection heq)
      unfold FunctionalSyntax.parseAtLeastTwo at h ⊢
      split at h
      · cases h
      · obtain ⟨⟨a1, rem1, st1a⟩, hp1, h⟩ := except_bind_ok h
        cases rem1 with
        | nil =>
          dsimp only at h
          obtain ⟨⟨x2, rem2, st1b⟩, hp2, _⟩ := except_bind_ok h
          have := hdec [] st1a x2 rem2 st1b hp2; simp at this
        | cons t2 r2 =>
          by_cases hrp2 : t2 = .rparen
          · subst hrp2; cases h
          · dsimp only at h
            split at h
            · cases h
            · obtain ⟨⟨a2, rem2, st1b⟩, hp2, h⟩ := except_bind_ok h
              obtain ⟨⟨rest, rem3, st1c⟩, hm, hret⟩ := except_bind_ok h
              injection hret with h1; injection h1 with hv h2; injection h2 with hr hs
              subst hv; subst hr; subst hs
              have hrem2_ne : rem2 ≠ [] := parseManyUntilRParen_nonempty hm
              obtain ⟨b1c, hb1c, hle1c, hgo⟩ :=
                lift_chain3 hpLift hpLift (parseManyUntilRParen_lift hpLift [])
                  (suf := suf) hp1 hp2 hm (fun _ => by simp) (fun _ => hrem2_ne) (fun h => by cases h)
                  hb1 hsub hb2
              refine ⟨b1c, hb1c, hle1c, fun hbud => ?_⟩
              obtain ⟨st2a, st2b, st2c, b2c, hp1', hp2', hm', hsub2c, hb2c, hle2c, hsp2c⟩ := hgo hbud
              refine ⟨st2c, b2c, ?_, hsub2c, hb2c, hle2c, hsp2c⟩
              simp only [List.cons_append] at hp1' hp2' ⊢
              simp only [bind, Except.bind, hp1']
              split
              · rename_i tail h2'
                injection h2' with ht2; exact False.elim (hrp2 ht2)
              · simp only [hp2', hm']

/-! ### 4. `LiftSpec` for `parseDataRange` and `parseClassExpr` -/

private def unwrapLoopRes {α : Type} {n : Nat} :
    Except String (α × {r : List Token // r.length < n} × ExpandState) →
    Except String (α × List Token × ExpandState)
  | .error e => .error e
  | .ok (xs, ⟨rem, _⟩, st') => .ok (xs, rem, st')

private def unwrapDataRangesLoop (acc : List DataRange) (ts : List Token) (st : ExpandState) :
    Except String (List DataRange × List Token × ExpandState) :=
  unwrapLoopRes (FunctionalSyntax.parseDataRangesLoop ts.length acc ts (Nat.le_refl _) st)

private theorem parseDataRangesLoop_bound_irrel :
    ∀ (n : Nat) {b1 b2 : Nat} (acc : List DataRange) {ts : List Token}
      (hb1 : ts.length ≤ b1) (hb2 : ts.length ≤ b2) (st : ExpandState),
      ts.length ≤ n →
      unwrapLoopRes (FunctionalSyntax.parseDataRangesLoop b1 acc ts hb1 st) =
      unwrapLoopRes (FunctionalSyntax.parseDataRangesLoop b2 acc ts hb2 st) := by
  intro n; induction n with
  | zero =>
    intro b1 b2 acc ts hb1 hb2 st hlen
    cases ts with
    | nil =>
      rw [FunctionalSyntax.parseDataRangesLoop, FunctionalSyntax.parseDataRangesLoop]
      · cases FunctionalSyntax.parseDataRangeCore [] st with
        | error _ => rfl | ok q => rcases q with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
      · intro _ _ hc _; cases hc
      · intro _ _ hc _; cases hc
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro b1 b2 acc ts hb1 hb2 st hlen
    cases ts with
    | nil =>
      rw [FunctionalSyntax.parseDataRangesLoop, FunctionalSyntax.parseDataRangesLoop]
      · cases FunctionalSyntax.parseDataRangeCore [] st with
        | error _ => rfl | ok q => rcases q with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
      · intro _ _ hc _; cases hc
      · intro _ _ hc _; cases hc
    | cons t r =>
      by_cases hrp : t = .rparen
      · subst hrp; rw [FunctionalSyntax.parseDataRangesLoop, FunctionalSyntax.parseDataRangesLoop]; rfl
      · rw [FunctionalSyntax.parseDataRangesLoop, FunctionalSyntax.parseDataRangesLoop]
        · cases FunctionalSyntax.parseDataRangeCore (t :: r) st with
          | error _ => rfl
          | ok q =>
            rcases q with ⟨d, ⟨rem, hlt⟩, st'⟩
            exact ih (d :: acc) _ _ st' (by omega)
        · intro _ _ heq _; exact hrp (by injection heq)
        · intro _ _ heq _; exact hrp (by injection heq)

local macro "dmatch_step " h:ident : tactic =>
  `(tactic| (
    split
    · rename_i _ h_err; rw [$h:ident] at h_err; cases h_err
    rename_i _ _ _ h_ok; rw [$h:ident] at h_ok
    injection h_ok with h_p
    injection h_p with h_a h_p2
    injection h_p2 with h_b h_c
    subst h_a; subst h_b; subst h_c; try dsimp only; try rfl))

private theorem parseDataRange_mutual_lift :
    ∀ (n : Nat),
      LiftSpecLe n FunctionalSyntax.parseDataRange false ∧
      (∀ acc, LiftSpecLe n (unwrapDataRangesLoop acc) false) := by
  intro n; induction n with
  | zero =>
    constructor
    · intro ts rem suf st1 st1' st2 v b1 b2 hlen h _ _ _ _
      cases ts with
      | nil =>
        unfold FunctionalSyntax.parseDataRange at h
        cases hc : FunctionalSyntax.parseDataRangeCore [] st1 with
        | error _ => rw [hc] at h; cases h
        | ok q => rcases q with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
      | cons _ _ => simp at hlen
    · intro acc ts rem suf st1 st1' st2 v b1 b2 hlen h _ _ _ _
      cases ts with
      | nil =>
        unfold unwrapDataRangesLoop at h
        rw [FunctionalSyntax.parseDataRangesLoop] at h
        · cases hc : FunctionalSyntax.parseDataRangeCore [] st1 with
          | error _ => rw [hc] at h; cases h
          | ok q => rcases q with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
        · intro _ _ hc _; cases hc
      | cons _ _ => simp at hlen
  | succ n ih =>
    have hcore : LiftSpecLe (n + 1) FunctionalSyntax.parseDataRange false := by
      intro ts rem suf st1 st1' st2 v b1 b2 hlen h _ hb1 hsub hb2
      unfold FunctionalSyntax.parseDataRange at h
      cases hc : FunctionalSyntax.parseDataRangeCore ts st1 with
      | error _ => rw [hc] at h; cases h
      | ok q =>
        rcases q with ⟨d, ⟨rem', hlt'⟩, st1a⟩
        rw [hc] at h; injection h with h1; injection h1 with hv h2; injection h2 with hr hs
        subst hv; subst hr; subst hs
        have hcore_ok : ∀ {ts0 rem0 : List Token} {st0 st0' : ExpandState} {d0 : DataRange}
            {hlt0 : rem0.length < ts0.length},
            FunctionalSyntax.parseDataRangeCore ts0 st0 = .ok (d0, ⟨rem0, hlt0⟩, st0') →
            FunctionalSyntax.parseDataRange ts0 st0 = .ok (d0, rem0, st0') := by
          intro ts0 rem0 st0 st0' d0 hlt0 h0; unfold FunctionalSyntax.parseDataRange; rw [h0]
        have hcore_of_ok : ∀ {ts0 rem0 : List Token} {st0 st0' : ExpandState} {d0 : DataRange},
            FunctionalSyntax.parseDataRange ts0 st0 = .ok (d0, rem0, st0') →
            ∃ hlt0, FunctionalSyntax.parseDataRangeCore ts0 st0 = .ok (d0, ⟨rem0, hlt0⟩, st0') := by
          intro ts0 rem0 st0 st0' d0 h0
          unfold FunctionalSyntax.parseDataRange at h0
          cases hc0 : FunctionalSyntax.parseDataRangeCore ts0 st0 with
          | error _ => rw [hc0] at h0; cases h0
          | ok q0 =>
            rcases q0 with ⟨d', ⟨r', hlt0⟩, s'⟩; rw [hc0] at h0
            injection h0 with h1; injection h1 with hd h2; injection h2 with hr hs
            subst hd; subst hr; subst hs; exact ⟨hlt0, rfl⟩
        have hloop_of_ok : ∀ {bound0 : Nat} {acc0 : List DataRange} {ts0 rem0 : List Token}
            {hb0 : ts0.length ≤ bound0} {st0 st0' : ExpandState} {ds0 : List DataRange},
            unwrapDataRangesLoop acc0 ts0 st0 = .ok (ds0, rem0, st0') →
            ∃ hlt0, FunctionalSyntax.parseDataRangesLoop bound0 acc0 ts0 hb0 st0 =
              .ok (ds0, ⟨rem0, hlt0⟩, st0') := by
          intro bound0 acc0 ts0 rem0 hb0 st0 st0' ds0 hu
          unfold unwrapDataRangesLoop at hu
          rw [parseDataRangesLoop_bound_irrel ts0.length acc0 (Nat.le_refl _) hb0 st0 (Nat.le_refl _)] at hu
          cases hl0 : FunctionalSyntax.parseDataRangesLoop bound0 acc0 ts0 hb0 st0 with
          | error _ => rw [hl0] at hu; unfold unwrapLoopRes at hu; cases hu
          | ok q0 =>
            rcases q0 with ⟨ds', ⟨r', hlt0⟩, s'⟩; rw [hl0] at hu
            unfold unwrapLoopRes at hu
            injection hu with h1; injection h1 with hds h2; injection h2 with hr hs
            subst hds; subst hr; subst hs; exact ⟨hlt0, rfl⟩
        have hloop_to_unwrap : ∀ {bound0 : Nat} {acc0 : List DataRange} {ts0 rem0 : List Token}
            {hb0 : ts0.length ≤ bound0} {st0 st0' : ExpandState} {ds0 : List DataRange}
            {hlt0 : rem0.length < bound0},
            FunctionalSyntax.parseDataRangesLoop bound0 acc0 ts0 hb0 st0 = .ok (ds0, ⟨rem0, hlt0⟩, st0') →
            unwrapDataRangesLoop acc0 ts0 st0 = .ok (ds0, rem0, st0') := by
          intro bound0 acc0 ts0 rem0 hb0 st0 st0' ds0 hlt0 hl0
          unfold unwrapDataRangesLoop
          rw [parseDataRangesLoop_bound_irrel ts0.length acc0 (Nat.le_refl _) hb0 st0 (Nat.le_refl _), hl0]; rfl
        unfold FunctionalSyntax.parseDataRangeCore at hc
        split at hc
        · -- DataIntersectionOf
          rename_i r2
          cases hd1 : FunctionalSyntax.parseDataRangeCore r2 st1 with
          | error _ => rw [hd1] at hc; cases hc
          | ok q1 =>
            rcases q1 with ⟨d1, ⟨rem1, hlt1⟩, st1x⟩; simp only [hd1] at hc
            cases hd2 : FunctionalSyntax.parseDataRangeCore rem1 st1x with
            | error _ => simp only [hd2] at hc; cases hc
            | ok q2 =>
              rcases q2 with ⟨d2, ⟨rem2, hlt2⟩, st1y⟩; simp only [hd2] at hc
              cases hds : FunctionalSyntax.parseDataRangesLoop (r2.length + 2) [] rem2 (by omega) st1y with
              | error _ => simp only [hds] at hc; cases hc
              | ok q3 =>
                rcases q3 with ⟨ds, ⟨rem3, hlt3⟩, st1z⟩; simp only [hds] at hc
                injection hc with hc1; injection hc1 with hdeq hc2; injection hc2 with hreq hseq
                injection hreq with hreq'; subst hdeq; subst hreq'; subst hseq
                simp only [List.length_cons] at hlen
                obtain ⟨b1z, hb1z, hle1z, hgo⟩ :=
                  lift_chain3_le ih.1 ih.1 (ih.2 []) (suf := suf)
                    (by omega) (by omega) (by omega)
                    (hcore_ok hd1) (hcore_ok hd2) (hloop_to_unwrap hds)
                    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
                    hb1 hsub hb2
                refine ⟨b1z, hb1z, hle1z, fun hbud => ?_⟩
                obtain ⟨st2x, st2y, st2z, b2z, hd1', hd2', hds', hsub2z, hb2z, hle2z, hsp2z⟩ := hgo hbud
                obtain ⟨hlt1', hc1'⟩ := hcore_of_ok hd1'
                obtain ⟨hlt2', hc2'⟩ := hcore_of_ok hd2'
                obtain ⟨hlt3', hds''⟩ := hloop_of_ok (bound0 := (r2 ++ suf).length + 2)
                  (hb0 := by simp only [List.length_append] at hlt1' hlt2' ⊢; omega) hds'
                refine ⟨st2z, b2z, ?_, hsub2z, hb2z, hle2z, hsp2z⟩
                simp only [List.cons_append]
                apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseDataRangeCore]; simp only [hc1', hc2', hds'']
        · cases hc
        · -- DataUnionOf
          rename_i r2
          cases hd1 : FunctionalSyntax.parseDataRangeCore r2 st1 with
          | error _ => rw [hd1] at hc; cases hc
          | ok q1 =>
            rcases q1 with ⟨d1, ⟨rem1, hlt1⟩, st1x⟩; simp only [hd1] at hc
            cases hd2 : FunctionalSyntax.parseDataRangeCore rem1 st1x with
            | error _ => simp only [hd2] at hc; cases hc
            | ok q2 =>
              rcases q2 with ⟨d2, ⟨rem2, hlt2⟩, st1y⟩; simp only [hd2] at hc
              cases hds : FunctionalSyntax.parseDataRangesLoop (r2.length + 2) [] rem2 (by omega) st1y with
              | error _ => simp only [hds] at hc; cases hc
              | ok q3 =>
                rcases q3 with ⟨ds, ⟨rem3, hlt3⟩, st1z⟩; simp only [hds] at hc
                injection hc with hc1; injection hc1 with hdeq hc2; injection hc2 with hreq hseq
                injection hreq with hreq'; subst hdeq; subst hreq'; subst hseq
                simp only [List.length_cons] at hlen
                obtain ⟨b1z, hb1z, hle1z, hgo⟩ :=
                  lift_chain3_le ih.1 ih.1 (ih.2 []) (suf := suf)
                    (by omega) (by omega) (by omega)
                    (hcore_ok hd1) (hcore_ok hd2) (hloop_to_unwrap hds)
                    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
                    hb1 hsub hb2
                refine ⟨b1z, hb1z, hle1z, fun hbud => ?_⟩
                obtain ⟨st2x, st2y, st2z, b2z, hd1', hd2', hds', hsub2z, hb2z, hle2z, hsp2z⟩ := hgo hbud
                obtain ⟨hlt1', hc1'⟩ := hcore_of_ok hd1'
                obtain ⟨hlt2', hc2'⟩ := hcore_of_ok hd2'
                obtain ⟨hlt3', hds''⟩ := hloop_of_ok (bound0 := (r2 ++ suf).length + 2)
                  (hb0 := by simp only [List.length_append] at hlt1' hlt2' ⊢; omega) hds'
                refine ⟨st2z, b2z, ?_, hsub2z, hb2z, hle2z, hsp2z⟩
                simp only [List.cons_append]
                apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseDataRangeCore]; simp only [hc1', hc2', hds'']
        · cases hc
        · -- DataComplementOf
          rename_i r2
          cases hd1 : FunctionalSyntax.parseDataRangeCore r2 st1 with
          | error _ => simp only [hd1] at hc; cases hc
          | ok q1 =>
            rcases q1 with ⟨d1, ⟨rem1, hlt1⟩, st1x⟩; simp only [hd1] at hc
            cases rem1 with
            | nil => cases hc
            | cons t3 r3 =>
              cases t3 with
              | rparen =>
                injection hc with hc1; injection hc1 with hdeq hc2; injection hc2 with hreq hseq
                injection hreq with hreq'; subst hdeq; subst hreq'; subst hseq
                simp only [List.length_cons] at hlen
                obtain ⟨b1x, hb1x, hle1x, hgo⟩ :=
                  ih.1 (suf := suf) (by omega) (hcore_ok hd1) (fun h => by cases h) hb1 hsub hb2
                refine ⟨b1x, hb1x, hle1x, fun hbud => ?_⟩
                obtain ⟨st2x, b2x, hd1', hsub2x, hb2x, hle2x, hsp2x⟩ := hgo hbud
                obtain ⟨hlt1', hc1'⟩ := hcore_of_ok hd1'
                refine ⟨st2x, b2x, ?_, hsub2x, hb2x, hle2x, hsp2x⟩
                simp only [List.cons_append] at hc1' ⊢
                apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseDataRangeCore, hc1']
              | _ => cases hc
        · cases hc
        · -- DataOneOf
          rename_i r2
          split at hc
          · cases hc
          · rename_i l1 rem1 st1x hl1
            split at hc
            · cases hc
            · rename_i ls rem2 st1y hm
              injection hc with hc1; injection hc1 with hdeq hc2; injection hc2 with hreq hseq
              injection hreq with hreq'; subst hdeq; subst hreq'; subst hseq
              have hrem1_ne := parseManyUntilRParen_nonempty hm
              obtain ⟨b1y, hb1y, hle1y, hgo⟩ :=
                lift_chain2 parseLiteral_lift (parseManyUntilRParen_lift parseLiteral_lift [])
                  (suf := suf) hl1 hm (fun _ => hrem1_ne) (fun h => by cases h) hb1 hsub hb2
              refine ⟨b1y, hb1y, hle1y, fun hbud => ?_⟩
              obtain ⟨st2x, st2y, b2y, hl1', hm', hsub2y, hb2y, hle2y, hsp2y⟩ := hgo hbud
              refine ⟨st2y, b2y, ?_, hsub2y, hb2y, hle2y, hsp2y⟩
              simp only [List.cons_append]
              apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseDataRangeCore]
              dmatch_step hl1'; dmatch_step hm'
        · cases hc
        · -- DatatypeRestriction
          rename_i r2
          split at hc
          · cases hc
          · rename_i dt rem1 st1x hdt
            split at hc
            · cases hc
            · rename_i f1 rem2 st1y hf1
              split at hc
              · cases hc
              · rename_i fs rem3 st1z hm
                injection hc with hc1; injection hc1 with hdeq hc2; injection hc2 with hreq hseq
                injection hreq with hreq'; subst hdeq; subst hreq'; subst hseq
                have hrem2_ne := parseManyUntilRParen_nonempty hm
                obtain ⟨b1z, hb1z, hle1z, hgo⟩ :=
                  lift_chain3 parseIRI_lift parseFacetPair_lift
                    (parseManyUntilRParen_lift parseFacetPair_lift [])
                    (suf := suf) hdt hf1 hm
                    (fun h => by cases h) (fun _ => hrem2_ne) (fun h => by cases h)
                    hb1 hsub hb2
                refine ⟨b1z, hb1z, hle1z, fun hbud => ?_⟩
                obtain ⟨st2x, st2y, st2z, b2z, hdt', hf1', hm', hsub2z, hb2z, hle2z, hsp2z⟩ := hgo hbud
                refine ⟨st2z, b2z, ?_, hsub2z, hb2z, hle2z, hsp2z⟩
                simp only [List.cons_append]
                apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseDataRangeCore]
                dmatch_step hdt'; dmatch_step hf1'; dmatch_step hm'
        · cases hc
        · -- Named datatype IRI fallback
          split at hc
          · cases hc
          · rename_i dt rem1 st1x hi
            injection hc with hc1; injection hc1 with hdeq hc2; injection hc2 with hreq hseq
            injection hreq with hreq'; subst hdeq; subst hreq'; subst hseq
            cases ts with
            | nil => simp [FunctionalSyntax.parseIRI] at hi
            | cons t0 r0 =>
              have hnotKw : ∀ k, t0 ≠ .keyword k := fun k hk => by
                subst hk; simp [FunctionalSyntax.parseIRI] at hi
              obtain ⟨b1x, hb1x, hle1x, hgo⟩ :=
                parseIRI_lift (suf := suf) hi (fun h => by cases h) hb1 hsub hb2
              refine ⟨b1x, hb1x, hle1x, fun hbud => ?_⟩
              obtain ⟨st2x, b2x, hi', hsub2x, hb2x, hle2x, hsp2x⟩ := hgo hbud
              refine ⟨st2x, b2x, ?_, hsub2x, hb2x, hle2x, hsp2x⟩
              simp only [List.cons_append] at hi' ⊢
              apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega)
              rw [FunctionalSyntax.parseDataRangeCore]
              · dmatch_step hi'
              all_goals (intros; rename_i heq; injection heq with ht0; exact hnotKw _ ht0)
    refine ⟨hcore, fun acc => ?_⟩
    intro ts rem suf st1 st1' st2 v b1 b2 hlen h _ hb1 hsub hb2
    cases ts with
    | nil =>
      unfold unwrapDataRangesLoop at h
      rw [FunctionalSyntax.parseDataRangesLoop] at h
      · cases hc : FunctionalSyntax.parseDataRangeCore [] st1 with
        | error _ => simp only [hc, unwrapLoopRes] at h; cases h
        | ok q => rcases q with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
      · intro _ _ hc _; cases hc
    | cons t r =>
      by_cases hrp : t = .rparen
      · subst hrp
        unfold unwrapDataRangesLoop at h ⊢
        rw [FunctionalSyntax.parseDataRangesLoop] at h
        rw [List.cons_append, FunctionalSyntax.parseDataRangesLoop]
        unfold unwrapLoopRes at h ⊢
        injection h with h1; injection h1 with hv h2; injection h2 with hr hs
        subst hv; subst hr; subst hs
        exact ⟨b1, hb1, Nat.le_refl _, fun _ => ⟨st2, b2, rfl, hsub, hb2, Nat.le_refl _, by omega⟩⟩
      · unfold unwrapDataRangesLoop at h ⊢
        rw [FunctionalSyntax.parseDataRangesLoop] at h
        · cases hc : FunctionalSyntax.parseDataRangeCore (t :: r) st1 with
          | error _ => simp only [hc, unwrapLoopRes] at h; cases h
          | ok q1 =>
            rcases q1 with ⟨d, ⟨rem1, hlt1⟩, st1a⟩
            simp only [hc] at h
            have hrem1_u : unwrapDataRangesLoop (d :: acc) rem1 st1a = .ok (v, rem, st1') := by
              unfold unwrapDataRangesLoop
              rw [parseDataRangesLoop_bound_irrel rem1.length (b2 := (t :: r).length) (d :: acc)
                (Nat.le_refl _) (by omega) st1a (Nat.le_refl _)]
              exact h
            have hc_ok : FunctionalSyntax.parseDataRange (t :: r) st1 = .ok (d, rem1, st1a) := by
              unfold FunctionalSyntax.parseDataRange; rw [hc]
            obtain ⟨b1b, hb1b, hle1b, hgo⟩ :=
              lift_chain2_le hcore (ih.2 (d :: acc)) (suf := suf) hlen (by omega)
                hc_ok hrem1_u (fun h => by cases h) (fun h => by cases h) hb1 hsub hb2
            refine ⟨b1b, hb1b, hle1b, fun hbud => ?_⟩
            obtain ⟨st2a, st2b, b2b, hc2, hloop2, hsub2b, hb2b, hle2b, hsp2b⟩ := hgo hbud
            unfold FunctionalSyntax.parseDataRange at hc2
            cases hc2' : FunctionalSyntax.parseDataRangeCore ((t :: r) ++ suf) st2 with
            | error _ => rw [hc2'] at hc2; cases hc2
            | ok q2 =>
              rcases q2 with ⟨d', ⟨rem1', hlt1'⟩, st2a'⟩
              rw [hc2'] at hc2; injection hc2 with h1; injection h1 with hd h2; injection h2 with hr hs
              subst d'; subst rem1'; subst st2a'
              refine ⟨st2b, b2b, ?_, hsub2b, hb2b, hle2b, hsp2b⟩
              rw [List.cons_append, FunctionalSyntax.parseDataRangesLoop]
              · simp only [← List.cons_append, hc2']
                rw [parseDataRangesLoop_bound_irrel (rem1 ++ suf).length (b2 := (rem1 ++ suf).length) (d :: acc)
                    (by omega) (Nat.le_refl _) st2a (Nat.le_refl _)]
                exact hloop2
              · intro _ _ heq _; exact hrp (by injection heq)
        · intro _ _ heq _; exact hrp (by injection heq)

theorem parseDataRange_lift : LiftSpec FunctionalSyntax.parseDataRange false :=
  fun h _ hb1 hsub hb2 => (parseDataRange_mutual_lift _).1 (Nat.le_refl _) h (fun h => by cases h) hb1 hsub hb2

private def unwrapClassExprsLoop (docId : String) (acc : List ClassExpr) (ts : List Token)
    (st : ExpandState) : Except String (List ClassExpr × List Token × ExpandState) :=
  unwrapLoopRes (FunctionalSyntax.parseClassExprsLoop docId ts.length acc ts (Nat.le_refl _) st)

private theorem parseClassExprsLoop_bound_irrel (docId : String) :
    ∀ (n : Nat) {b1 b2 : Nat} (acc : List ClassExpr) {ts : List Token}
      (hb1 : ts.length ≤ b1) (hb2 : ts.length ≤ b2) (st : ExpandState),
      ts.length ≤ n →
      unwrapLoopRes (FunctionalSyntax.parseClassExprsLoop docId b1 acc ts hb1 st) =
      unwrapLoopRes (FunctionalSyntax.parseClassExprsLoop docId b2 acc ts hb2 st) := by
  intro n; induction n with
  | zero =>
    intro b1 b2 acc ts hb1 hb2 st hlen
    cases ts with
    | nil =>
      rw [FunctionalSyntax.parseClassExprsLoop, FunctionalSyntax.parseClassExprsLoop]
      · cases FunctionalSyntax.parseClassExprCore docId [] st with
        | error _ => rfl | ok q => rcases q with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
      · intro _ _ hc _; cases hc
      · intro _ _ hc _; cases hc
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro b1 b2 acc ts hb1 hb2 st hlen
    cases ts with
    | nil =>
      rw [FunctionalSyntax.parseClassExprsLoop, FunctionalSyntax.parseClassExprsLoop]
      · cases FunctionalSyntax.parseClassExprCore docId [] st with
        | error _ => rfl | ok q => rcases q with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
      · intro _ _ hc _; cases hc
      · intro _ _ hc _; cases hc
    | cons t r =>
      by_cases hrp : t = .rparen
      · subst hrp; rw [FunctionalSyntax.parseClassExprsLoop, FunctionalSyntax.parseClassExprsLoop]; rfl
      · rw [FunctionalSyntax.parseClassExprsLoop, FunctionalSyntax.parseClassExprsLoop]
        · cases FunctionalSyntax.parseClassExprCore docId (t :: r) st with
          | error _ => rfl
          | ok q =>
            rcases q with ⟨c, ⟨rem, hlt⟩, st'⟩
            exact ih (c :: acc) _ _ st' (by omega)
        · intro _ _ heq _; exact hrp (by injection heq)
        · intro _ _ heq _; exact hrp (by injection heq)

set_option maxHeartbeats 600000 in
private theorem parseClassExpr_mutual_lift (docId : String) :
    ∀ (n : Nat),
      LiftSpecLe n (FunctionalSyntax.parseClassExpr docId) false ∧
      (∀ acc, LiftSpecLe n (unwrapClassExprsLoop docId acc) false) := by
  intro n; induction n with
  | zero =>
    constructor
    · intro ts rem suf st1 st1' st2 v b1 b2 hlen h _ _ _ _
      cases ts with
      | nil =>
        unfold FunctionalSyntax.parseClassExpr at h
        cases hc : FunctionalSyntax.parseClassExprCore docId [] st1 with
        | error _ => rw [hc] at h; cases h
        | ok q => rcases q with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
      | cons _ _ => simp at hlen
    · intro acc ts rem suf st1 st1' st2 v b1 b2 hlen h _ _ _ _
      cases ts with
      | nil =>
        unfold unwrapClassExprsLoop at h
        rw [FunctionalSyntax.parseClassExprsLoop] at h
        · cases hc : FunctionalSyntax.parseClassExprCore docId [] st1 with
          | error _ => simp only [hc, unwrapLoopRes] at h; cases h
          | ok q => rcases q with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
        · intro _ _ hc _; cases hc
      | cons _ _ => simp at hlen
  | succ n ih =>
    have hcore : LiftSpecLe (n + 1) (FunctionalSyntax.parseClassExpr docId) false := by
      intro ts rem suf st1 st1' st2 v b1 b2 hlen h _ hb1 hsub hb2
      unfold FunctionalSyntax.parseClassExpr at h
      cases hc : FunctionalSyntax.parseClassExprCore docId ts st1 with
      | error _ => rw [hc] at h; cases h
      | ok q =>
        rcases q with ⟨c, ⟨rem', hlt'⟩, st1a⟩
        rw [hc] at h; injection h with h1; injection h1 with hv h2; injection h2 with hr hs
        subst hv; subst hr; subst hs
        have hcore_ok : ∀ {ts0 rem0 : List Token} {st0 st0' : ExpandState} {c0 : ClassExpr}
            {hlt0 : rem0.length < ts0.length},
            FunctionalSyntax.parseClassExprCore docId ts0 st0 = .ok (c0, ⟨rem0, hlt0⟩, st0') →
            FunctionalSyntax.parseClassExpr docId ts0 st0 = .ok (c0, rem0, st0') := by
          intro ts0 rem0 st0 st0' c0 hlt0 h0; unfold FunctionalSyntax.parseClassExpr; rw [h0]
        have hcore_of_ok : ∀ {ts0 rem0 : List Token} {st0 st0' : ExpandState} {c0 : ClassExpr},
            FunctionalSyntax.parseClassExpr docId ts0 st0 = .ok (c0, rem0, st0') →
            ∃ hlt0, FunctionalSyntax.parseClassExprCore docId ts0 st0 = .ok (c0, ⟨rem0, hlt0⟩, st0') := by
          intro ts0 rem0 st0 st0' c0 h0
          unfold FunctionalSyntax.parseClassExpr at h0
          cases hc0 : FunctionalSyntax.parseClassExprCore docId ts0 st0 with
          | error _ => rw [hc0] at h0; cases h0
          | ok q0 =>
            rcases q0 with ⟨c', ⟨r', hlt0⟩, s'⟩; rw [hc0] at h0
            injection h0 with h1; injection h1 with hc' h2; injection h2 with hr hs
            subst hc'; subst hr; subst hs; exact ⟨hlt0, rfl⟩
        have hloop_of_ok : ∀ {bound0 : Nat} {acc0 : List ClassExpr} {ts0 rem0 : List Token}
            {hb0 : ts0.length ≤ bound0} {st0 st0' : ExpandState} {cs0 : List ClassExpr},
            unwrapClassExprsLoop docId acc0 ts0 st0 = .ok (cs0, rem0, st0') →
            ∃ hlt0, FunctionalSyntax.parseClassExprsLoop docId bound0 acc0 ts0 hb0 st0 =
              .ok (cs0, ⟨rem0, hlt0⟩, st0') := by
          intro bound0 acc0 ts0 rem0 hb0 st0 st0' cs0 hu
          unfold unwrapClassExprsLoop at hu
          rw [parseClassExprsLoop_bound_irrel docId ts0.length acc0 (Nat.le_refl _) hb0 st0 (Nat.le_refl _)] at hu
          cases hl0 : FunctionalSyntax.parseClassExprsLoop docId bound0 acc0 ts0 hb0 st0 with
          | error _ => rw [hl0] at hu; unfold unwrapLoopRes at hu; cases hu
          | ok q0 =>
            rcases q0 with ⟨cs', ⟨r', hlt0⟩, s'⟩; rw [hl0] at hu
            unfold unwrapLoopRes at hu
            injection hu with h1; injection h1 with hcs h2; injection h2 with hr hs
            subst hcs; subst hr; subst hs; exact ⟨hlt0, rfl⟩
        have hloop_to_unwrap : ∀ {bound0 : Nat} {acc0 : List ClassExpr} {ts0 rem0 : List Token}
            {hb0 : ts0.length ≤ bound0} {st0 st0' : ExpandState} {cs0 : List ClassExpr}
            {hlt0 : rem0.length < bound0},
            FunctionalSyntax.parseClassExprsLoop docId bound0 acc0 ts0 hb0 st0 = .ok (cs0, ⟨rem0, hlt0⟩, st0') →
            unwrapClassExprsLoop docId acc0 ts0 st0 = .ok (cs0, rem0, st0') := by
          intro bound0 acc0 ts0 rem0 hb0 st0 st0' cs0 hlt0 hl0
          unfold unwrapClassExprsLoop
          rw [parseClassExprsLoop_bound_irrel docId ts0.length acc0 (Nat.le_refl _) hb0 st0 (Nat.le_refl _), hl0]; rfl
        -- Dispatch on `parseClassExprCore` structure
        unfold FunctionalSyntax.parseClassExprCore at hc
        split at hc
        · -- ObjectIntersectionOf
          rename_i r2
          cases hc1 : FunctionalSyntax.parseClassExprCore docId r2 st1 with
          | error _ => rw [hc1] at hc; cases hc
          | ok q1 =>
            rcases q1 with ⟨c1, ⟨rem1, hlt1⟩, st1x⟩; simp only [hc1] at hc
            cases hc2 : FunctionalSyntax.parseClassExprCore docId rem1 st1x with
            | error _ => simp only [hc2] at hc; cases hc
            | ok q2 =>
              rcases q2 with ⟨c2, ⟨rem2, hlt2⟩, st1y⟩; simp only [hc2] at hc
              cases hcs : FunctionalSyntax.parseClassExprsLoop docId (r2.length + 2) [] rem2 (by omega) st1y with
              | error _ => simp only [hcs] at hc; cases hc
              | ok q3 =>
                rcases q3 with ⟨cs, ⟨rem3, hlt3⟩, st1z⟩; simp only [hcs] at hc
                injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                injection hre with hre'; subst hce; subst hre'; subst hs
                simp only [List.length_cons] at hlen
                obtain ⟨b1z, hb1z, hle1z, hgo⟩ :=
                  lift_chain3_le ih.1 ih.1 (ih.2 []) (suf := suf)
                    (by omega) (by omega) (by omega)
                    (hcore_ok hc1) (hcore_ok hc2) (hloop_to_unwrap hcs)
                    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hb1 hsub hb2
                refine ⟨b1z, hb1z, hle1z, fun hbud => ?_⟩
                obtain ⟨st2x, st2y, st2z, b2z, hc1', hc2', hcs', hsub2z, hb2z, hle2z, hsp2z⟩ := hgo hbud
                obtain ⟨hlt1', hc1''⟩ := hcore_of_ok hc1'
                obtain ⟨hlt2', hc2''⟩ := hcore_of_ok hc2'
                obtain ⟨hlt3', hcs''⟩ := hloop_of_ok (bound0 := (r2 ++ suf).length + 2)
                  (hb0 := by simp only [List.length_append] at hlt1' hlt2' ⊢; omega) hcs'
                refine ⟨st2z, b2z, ?_, hsub2z, hb2z, hle2z, hsp2z⟩
                simp only [List.cons_append]; apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; simp only [hc1'', hc2'', hcs'']
        · cases hc
        · -- ObjectUnionOf
          rename_i r2
          cases hc1 : FunctionalSyntax.parseClassExprCore docId r2 st1 with
          | error _ => rw [hc1] at hc; cases hc
          | ok q1 =>
            rcases q1 with ⟨c1, ⟨rem1, hlt1⟩, st1x⟩; simp only [hc1] at hc
            cases hc2 : FunctionalSyntax.parseClassExprCore docId rem1 st1x with
            | error _ => simp only [hc2] at hc; cases hc
            | ok q2 =>
              rcases q2 with ⟨c2, ⟨rem2, hlt2⟩, st1y⟩; simp only [hc2] at hc
              cases hcs : FunctionalSyntax.parseClassExprsLoop docId (r2.length + 2) [] rem2 (by omega) st1y with
              | error _ => simp only [hcs] at hc; cases hc
              | ok q3 =>
                rcases q3 with ⟨cs, ⟨rem3, hlt3⟩, st1z⟩; simp only [hcs] at hc
                injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                injection hre with hre'; subst hce; subst hre'; subst hs
                simp only [List.length_cons] at hlen
                obtain ⟨b1z, hb1z, hle1z, hgo⟩ :=
                  lift_chain3_le ih.1 ih.1 (ih.2 []) (suf := suf)
                    (by omega) (by omega) (by omega)
                    (hcore_ok hc1) (hcore_ok hc2) (hloop_to_unwrap hcs)
                    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hb1 hsub hb2
                refine ⟨b1z, hb1z, hle1z, fun hbud => ?_⟩
                obtain ⟨st2x, st2y, st2z, b2z, hc1', hc2', hcs', hsub2z, hb2z, hle2z, hsp2z⟩ := hgo hbud
                obtain ⟨hlt1', hc1''⟩ := hcore_of_ok hc1'
                obtain ⟨hlt2', hc2''⟩ := hcore_of_ok hc2'
                obtain ⟨hlt3', hcs''⟩ := hloop_of_ok (bound0 := (r2 ++ suf).length + 2)
                  (hb0 := by simp only [List.length_append] at hlt1' hlt2' ⊢; omega) hcs'
                refine ⟨st2z, b2z, ?_, hsub2z, hb2z, hle2z, hsp2z⟩
                simp only [List.cons_append]; apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; simp only [hc1'', hc2'', hcs'']
        · cases hc
        · -- ObjectComplementOf
          rename_i r2
          cases hc1 : FunctionalSyntax.parseClassExprCore docId r2 st1 with
          | error _ => simp only [hc1] at hc; cases hc
          | ok q1 =>
            rcases q1 with ⟨c1, ⟨rem1, hlt1⟩, st1x⟩; simp only [hc1] at hc
            cases rem1 with
            | nil => cases hc
            | cons t3 r3 =>
              cases t3 with
              | rparen =>
                injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                injection hre with hre'; subst hce; subst hre'; subst hs
                simp only [List.length_cons] at hlen
                obtain ⟨b1x, hb1x, hle1x, hgo⟩ :=
                  ih.1 (suf := suf) (by omega) (hcore_ok hc1) (fun h => by cases h) hb1 hsub hb2
                refine ⟨b1x, hb1x, hle1x, fun hbud => ?_⟩
                obtain ⟨st2x, b2x, hc1', hsub2x, hb2x, hle2x, hsp2x⟩ := hgo hbud
                obtain ⟨hlt1', hc1''⟩ := hcore_of_ok hc1'
                refine ⟨st2x, b2x, ?_, hsub2x, hb2x, hle2x, hsp2x⟩
                simp only [List.cons_append] at hc1'' ⊢
                apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore, hc1'']
              | _ => cases hc
        · cases hc
        · -- ObjectOneOf
          rename_i r2
          split at hc
          · cases hc
          · rename_i a1 rem1 st1x ha1
            split at hc
            · cases hc
            · rename_i inds rem2 st1y hm
              injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
              injection hre with hre'; subst hce; subst hre'; subst hs
              obtain ⟨b1y, hb1y, hle1y, hgo⟩ :=
                lift_chain2 (parseIndividual_lift docId) (parseManyUntilRParen_lift (parseIndividual_lift docId) [])
                  (suf := suf) ha1 hm (fun h => by cases h) (fun h => by cases h) hb1 hsub hb2
              refine ⟨b1y, hb1y, hle1y, fun hbud => ?_⟩
              obtain ⟨st2x, st2y, b2y, ha1', hm', hsub2y, hb2y, hle2y, hsp2y⟩ := hgo hbud
              refine ⟨st2y, b2y, ?_, hsub2y, hb2y, hle2y, hsp2y⟩
              simp only [List.cons_append]; apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step ha1'; dmatch_step hm'
        · cases hc
        · -- ObjectSomeValuesFrom
          rename_i r2
          split at hc
          · cases hc
          · rename_i r rem1 st1x hr
            have hlt1 := ref_parseObjProp_len_lt hr
            cases hc1 : FunctionalSyntax.parseClassExprCore docId rem1 st1x with
            | error _ => simp only [hc1] at hc; cases hc
            | ok q2 =>
              rcases q2 with ⟨c1, ⟨rem2, hlt2⟩, st1y⟩; simp only [hc1] at hc
              cases rem2 with
              | nil => cases hc
              | cons t3 r3 =>
                cases t3 with
                | rparen =>
                  injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                  injection hre with hre'; subst hce; subst hre'; subst hs
                  simp only [List.length_cons] at hlen
                  obtain ⟨b1y, hb1y, hle1y, hgo⟩ :=
                    lift_chain2_le (liftSpec_to_le (n := r2.length) parseObjProp_lift) ih.1 (suf := suf)
                      (Nat.le_refl _) (by omega) hr (hcore_ok hc1) (fun h => by cases h) (fun h => by cases h)
                      hb1 hsub hb2
                  refine ⟨b1y, hb1y, hle1y, fun hbud => ?_⟩
                  obtain ⟨st2x, st2y, b2y, hr', hc1', hsub2y, hb2y, hle2y, hsp2y⟩ := hgo hbud
                  obtain ⟨hlt2', hc1''⟩ := hcore_of_ok hc1'
                  refine ⟨st2y, b2y, ?_, hsub2y, hb2y, hle2y, hsp2y⟩
                  simp only [List.cons_append] at hc1'' ⊢
                  apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hr'; simp only [hc1'']
                | _ => cases hc
        · cases hc
        · -- ObjectAllValuesFrom
          rename_i r2
          split at hc
          · cases hc
          · rename_i r rem1 st1x hr
            have hlt1 := ref_parseObjProp_len_lt hr
            cases hc1 : FunctionalSyntax.parseClassExprCore docId rem1 st1x with
            | error _ => simp only [hc1] at hc; cases hc
            | ok q2 =>
              rcases q2 with ⟨c1, ⟨rem2, hlt2⟩, st1y⟩; simp only [hc1] at hc
              cases rem2 with
              | nil => cases hc
              | cons t3 r3 =>
                cases t3 with
                | rparen =>
                  injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                  injection hre with hre'; subst hce; subst hre'; subst hs
                  simp only [List.length_cons] at hlen
                  obtain ⟨b1y, hb1y, hle1y, hgo⟩ :=
                    lift_chain2_le (liftSpec_to_le (n := r2.length) parseObjProp_lift) ih.1 (suf := suf)
                      (Nat.le_refl _) (by omega) hr (hcore_ok hc1) (fun h => by cases h) (fun h => by cases h)
                      hb1 hsub hb2
                  refine ⟨b1y, hb1y, hle1y, fun hbud => ?_⟩
                  obtain ⟨st2x, st2y, b2y, hr', hc1', hsub2y, hb2y, hle2y, hsp2y⟩ := hgo hbud
                  obtain ⟨hlt2', hc1''⟩ := hcore_of_ok hc1'
                  refine ⟨st2y, b2y, ?_, hsub2y, hb2y, hle2y, hsp2y⟩
                  simp only [List.cons_append] at hc1'' ⊢
                  apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hr'; simp only [hc1'']
                | _ => cases hc
        · cases hc
        · -- ObjectHasValue
          rename_i r2
          split at hc
          · cases hc
          · rename_i r rem1 st1x hr
            split at hc
            · cases hc
            · rename_i a rem2 st1y ha
              cases rem2 with
              | nil => cases hc
              | cons t3 r3 =>
                cases t3 with
                | rparen =>
                  injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                  injection hre with hre'; subst hce; subst hre'; subst hs
                  obtain ⟨b1y, hb1y, hle1y, hgo⟩ :=
                    lift_chain2 parseObjProp_lift (parseIndividual_lift docId) (suf := suf)
                      hr ha (fun h => by cases h) (fun h => by cases h) hb1 hsub hb2
                  refine ⟨b1y, hb1y, hle1y, fun hbud => ?_⟩
                  obtain ⟨st2x, st2y, b2y, hr', ha', hsub2y, hb2y, hle2y, hsp2y⟩ := hgo hbud
                  refine ⟨st2y, b2y, ?_, hsub2y, hb2y, hle2y, hsp2y⟩
                  simp only [List.cons_append] at ha' ⊢
                  apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hr'; dmatch_step ha'
                | _ => cases hc
        · cases hc
        · -- ObjectHasSelf
          rename_i r2
          split at hc
          · cases hc
          · rename_i r rem1 st1x hr
            cases rem1 with
            | nil => cases hc
            | cons t3 r3 =>
              cases t3 with
              | rparen =>
                injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                injection hre with hre'; subst hce; subst hre'; subst hs
                obtain ⟨b1x, hb1x, hle1x, hgo⟩ :=
                  parseObjProp_lift (suf := suf) hr (fun h => by cases h) hb1 hsub hb2
                refine ⟨b1x, hb1x, hle1x, fun hbud => ?_⟩
                obtain ⟨st2x, b2x, hr', hsub2x, hb2x, hle2x, hsp2x⟩ := hgo hbud
                refine ⟨st2x, b2x, ?_, hsub2x, hb2x, hle2x, hsp2x⟩
                simp only [List.cons_append] at hr' ⊢
                apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hr'
              | _ => cases hc
        · cases hc
        · -- ObjectMinCardinality
          rename_i num r2
          simp only [List.length_cons] at hlen
          split at hc
          · cases hc
          · rename_i r rem1 st1x hr
            have hlt1 := ref_parseObjProp_len_lt hr
            cases rem1 with
            | nil =>
              cases hc1 : FunctionalSyntax.parseClassExprCore docId [] st1x with
              | error _ => simp only [hc1] at hc; cases hc
              | ok q => rcases q with ⟨_, ⟨_, hlt0⟩, _⟩; simp at hlt0
            | cons t3 r3 =>
              cases t3 with
              | rparen =>
                injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                injection hre with hre'; subst hce; subst hre'; subst hs
                obtain ⟨b1x, hb1x, hle1x, hgo⟩ := parseObjProp_lift (suf := suf) hr (fun h => by cases h) hb1 hsub hb2
                refine ⟨b1x, hb1x, hle1x, fun hbud => ?_⟩
                obtain ⟨st2x, b2x, hr', hsub2x, hb2x, hle2x, hsp2x⟩ := hgo hbud
                refine ⟨st2x, b2x, ?_, hsub2x, hb2x, hle2x, hsp2x⟩
                simp only [List.cons_append] at hr' ⊢
                apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hr'
              | _ =>
                dsimp only at hc
                split at hc
                · cases hc
                · rename_i c1 rem2 hlt2 st1y hc1
                  cases rem2 with
                  | nil => cases hc
                  | cons t4 r4 =>
                    cases t4 with
                    | rparen =>
                      injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                      injection hre with hre'; subst hce; subst hre'; subst hs
                      obtain ⟨b1y, hb1y, hle1y, hgo⟩ :=
                        lift_chain2_le (liftSpec_to_le (n := r2.length) parseObjProp_lift) ih.1 (suf := suf)
                          (Nat.le_refl _) (by omega) hr (hcore_ok hc1) (fun h => by cases h) (fun h => by cases h)
                          hb1 hsub hb2
                      refine ⟨b1y, hb1y, hle1y, fun hbud => ?_⟩
                      obtain ⟨st2x, st2y, b2y, hr', hc1', hsub2y, hb2y, hle2y, hsp2y⟩ := hgo hbud
                      obtain ⟨hlt2', hc1''⟩ := hcore_of_ok hc1'
                      refine ⟨st2y, b2y, ?_, hsub2y, hb2y, hle2y, hsp2y⟩
                      simp only [List.cons_append] at hr' hc1'' ⊢
                      apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hr'; simp only [hc1'']
                    | _ => cases hc
        · cases hc
        · -- ObjectMaxCardinality
          rename_i num r2
          simp only [List.length_cons] at hlen
          split at hc
          · cases hc
          · rename_i r rem1 st1x hr
            have hlt1 := ref_parseObjProp_len_lt hr
            cases rem1 with
            | nil =>
              cases hc1 : FunctionalSyntax.parseClassExprCore docId [] st1x with
              | error _ => simp only [hc1] at hc; cases hc
              | ok q => rcases q with ⟨_, ⟨_, hlt0⟩, _⟩; simp at hlt0
            | cons t3 r3 =>
              cases t3 with
              | rparen =>
                injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                injection hre with hre'; subst hce; subst hre'; subst hs
                obtain ⟨b1x, hb1x, hle1x, hgo⟩ := parseObjProp_lift (suf := suf) hr (fun h => by cases h) hb1 hsub hb2
                refine ⟨b1x, hb1x, hle1x, fun hbud => ?_⟩
                obtain ⟨st2x, b2x, hr', hsub2x, hb2x, hle2x, hsp2x⟩ := hgo hbud
                refine ⟨st2x, b2x, ?_, hsub2x, hb2x, hle2x, hsp2x⟩
                simp only [List.cons_append] at hr' ⊢
                apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hr'
              | _ =>
                dsimp only at hc
                split at hc
                · cases hc
                · rename_i c1 rem2 hlt2 st1y hc1
                  cases rem2 with
                  | nil => cases hc
                  | cons t4 r4 =>
                    cases t4 with
                    | rparen =>
                      injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                      injection hre with hre'; subst hce; subst hre'; subst hs
                      obtain ⟨b1y, hb1y, hle1y, hgo⟩ :=
                        lift_chain2_le (liftSpec_to_le (n := r2.length) parseObjProp_lift) ih.1 (suf := suf)
                          (Nat.le_refl _) (by omega) hr (hcore_ok hc1) (fun h => by cases h) (fun h => by cases h)
                          hb1 hsub hb2
                      refine ⟨b1y, hb1y, hle1y, fun hbud => ?_⟩
                      obtain ⟨st2x, st2y, b2y, hr', hc1', hsub2y, hb2y, hle2y, hsp2y⟩ := hgo hbud
                      obtain ⟨hlt2', hc1''⟩ := hcore_of_ok hc1'
                      refine ⟨st2y, b2y, ?_, hsub2y, hb2y, hle2y, hsp2y⟩
                      simp only [List.cons_append] at hr' hc1'' ⊢
                      apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hr'; simp only [hc1'']
                    | _ => cases hc
        · cases hc
        · -- ObjectExactCardinality
          rename_i num r2
          simp only [List.length_cons] at hlen
          split at hc
          · cases hc
          · rename_i r rem1 st1x hr
            have hlt1 := ref_parseObjProp_len_lt hr
            cases rem1 with
            | nil =>
              cases hc1 : FunctionalSyntax.parseClassExprCore docId [] st1x with
              | error _ => simp only [hc1] at hc; cases hc
              | ok q => rcases q with ⟨_, ⟨_, hlt0⟩, _⟩; simp at hlt0
            | cons t3 r3 =>
              cases t3 with
              | rparen =>
                injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                injection hre with hre'; subst hce; subst hre'; subst hs
                obtain ⟨b1x, hb1x, hle1x, hgo⟩ := parseObjProp_lift (suf := suf) hr (fun h => by cases h) hb1 hsub hb2
                refine ⟨b1x, hb1x, hle1x, fun hbud => ?_⟩
                obtain ⟨st2x, b2x, hr', hsub2x, hb2x, hle2x, hsp2x⟩ := hgo hbud
                refine ⟨st2x, b2x, ?_, hsub2x, hb2x, hle2x, hsp2x⟩
                simp only [List.cons_append] at hr' ⊢
                apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hr'
              | _ =>
                dsimp only at hc
                split at hc
                · cases hc
                · rename_i c1 rem2 hlt2 st1y hc1
                  cases rem2 with
                  | nil => cases hc
                  | cons t4 r4 =>
                    cases t4 with
                    | rparen =>
                      injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                      injection hre with hre'; subst hce; subst hre'; subst hs
                      obtain ⟨b1y, hb1y, hle1y, hgo⟩ :=
                        lift_chain2_le (liftSpec_to_le (n := r2.length) parseObjProp_lift) ih.1 (suf := suf)
                          (Nat.le_refl _) (by omega) hr (hcore_ok hc1) (fun h => by cases h) (fun h => by cases h)
                          hb1 hsub hb2
                      refine ⟨b1y, hb1y, hle1y, fun hbud => ?_⟩
                      obtain ⟨st2x, st2y, b2y, hr', hc1', hsub2y, hb2y, hle2y, hsp2y⟩ := hgo hbud
                      obtain ⟨hlt2', hc1''⟩ := hcore_of_ok hc1'
                      refine ⟨st2y, b2y, ?_, hsub2y, hb2y, hle2y, hsp2y⟩
                      simp only [List.cons_append] at hr' hc1'' ⊢
                      apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hr'; simp only [hc1'']
                    | _ => cases hc
        · cases hc
        · -- DataSomeValuesFrom
          rename_i r2
          split at hc
          · cases hc
          · rename_i dp rem1 st1x hp
            split at hc
            · cases hc
            · rename_i d rem2 st1y hd
              cases rem2 with
              | nil => cases hc
              | cons t3 r3 =>
                cases t3 with
                | rparen =>
                  injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                  injection hre with hre'; subst hce; subst hre'; subst hs
                  obtain ⟨b1y, hb1y, hle1y, hgo⟩ :=
                    lift_chain2 parseIRI_lift parseDataRange_lift (suf := suf)
                      hp hd (fun h => by cases h) (fun h => by cases h) hb1 hsub hb2
                  refine ⟨b1y, hb1y, hle1y, fun hbud => ?_⟩
                  obtain ⟨st2x, st2y, b2y, hp', hd', hsub2y, hb2y, hle2y, hsp2y⟩ := hgo hbud
                  refine ⟨st2y, b2y, ?_, hsub2y, hb2y, hle2y, hsp2y⟩
                  simp only [List.cons_append] at hd' ⊢
                  apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hp'; dmatch_step hd'
                | _ => cases hc
        · cases hc
        · -- DataAllValuesFrom
          rename_i r2
          split at hc
          · cases hc
          · rename_i dp rem1 st1x hp
            split at hc
            · cases hc
            · rename_i d rem2 st1y hd
              cases rem2 with
              | nil => cases hc
              | cons t3 r3 =>
                cases t3 with
                | rparen =>
                  injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                  injection hre with hre'; subst hce; subst hre'; subst hs
                  obtain ⟨b1y, hb1y, hle1y, hgo⟩ :=
                    lift_chain2 parseIRI_lift parseDataRange_lift (suf := suf)
                      hp hd (fun h => by cases h) (fun h => by cases h) hb1 hsub hb2
                  refine ⟨b1y, hb1y, hle1y, fun hbud => ?_⟩
                  obtain ⟨st2x, st2y, b2y, hp', hd', hsub2y, hb2y, hle2y, hsp2y⟩ := hgo hbud
                  refine ⟨st2y, b2y, ?_, hsub2y, hb2y, hle2y, hsp2y⟩
                  simp only [List.cons_append] at hd' ⊢
                  apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hp'; dmatch_step hd'
                | _ => cases hc
        · cases hc
        · -- DataHasValue
          rename_i r2
          split at hc
          · cases hc
          · rename_i dp rem1 st1x hp
            split at hc
            · cases hc
            · rename_i l rem2 st1y hl
              cases rem2 with
              | nil => cases hc
              | cons t3 r3 =>
                cases t3 with
                | rparen =>
                  injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                  injection hre with hre'; subst hce; subst hre'; subst hs
                  obtain ⟨b1y, hb1y, hle1y, hgo⟩ :=
                    lift_chain2 parseIRI_lift parseLiteral_lift (suf := suf)
                      hp hl (fun h => by cases h) (fun _ => by simp) hb1 hsub hb2
                  refine ⟨b1y, hb1y, hle1y, fun hbud => ?_⟩
                  obtain ⟨st2x, st2y, b2y, hp', hl', hsub2y, hb2y, hle2y, hsp2y⟩ := hgo hbud
                  refine ⟨st2y, b2y, ?_, hsub2y, hb2y, hle2y, hsp2y⟩
                  simp only [List.cons_append] at hl' ⊢
                  apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hp'; dmatch_step hl'
                | _ => cases hc
        · cases hc
        · -- DataMinCardinality
          rename_i num r2
          split at hc
          · cases hc
          · rename_i dp rem1 st1x hp
            cases rem1 with
            | nil =>
              dsimp only at hc
              split at hc
              · cases hc
              · rename_i d rem2 st1y hd
                have := ref_parseDataRange_len_lt hd; simp at this
            | cons t3 r3 =>
              cases t3 with
              | rparen =>
                injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                injection hre with hre'; subst hce; subst hre'; subst hs
                obtain ⟨b1x, hb1x, hle1x, hgo⟩ := parseIRI_lift (suf := suf) hp (fun h => by cases h) hb1 hsub hb2
                refine ⟨b1x, hb1x, hle1x, fun hbud => ?_⟩
                obtain ⟨st2x, b2x, hp', hsub2x, hb2x, hle2x, hsp2x⟩ := hgo hbud
                refine ⟨st2x, b2x, ?_, hsub2x, hb2x, hle2x, hsp2x⟩
                simp only [List.cons_append] at hp' ⊢
                apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hp'
              | _ =>
                dsimp only at hc
                split at hc
                · cases hc
                · rename_i d rem2 st1y hd
                  cases rem2 with
                  | nil => cases hc
                  | cons t4 r4 =>
                    cases t4 with
                    | rparen =>
                      injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                      injection hre with hre'; subst hce; subst hre'; subst hs
                      obtain ⟨b1y, hb1y, hle1y, hgo⟩ :=
                        lift_chain2 parseIRI_lift parseDataRange_lift (suf := suf)
                          hp hd (fun h => by cases h) (fun h => by cases h) hb1 hsub hb2
                      refine ⟨b1y, hb1y, hle1y, fun hbud => ?_⟩
                      obtain ⟨st2x, st2y, b2y, hp', hd', hsub2y, hb2y, hle2y, hsp2y⟩ := hgo hbud
                      refine ⟨st2y, b2y, ?_, hsub2y, hb2y, hle2y, hsp2y⟩
                      simp only [List.cons_append] at hp' hd' ⊢
                      apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hp'; dmatch_step hd'
                    | _ => cases hc
        · cases hc
        · -- DataMaxCardinality
          rename_i num r2
          split at hc
          · cases hc
          · rename_i dp rem1 st1x hp
            cases rem1 with
            | nil =>
              dsimp only at hc
              split at hc
              · cases hc
              · rename_i d rem2 st1y hd
                have := ref_parseDataRange_len_lt hd; simp at this
            | cons t3 r3 =>
              cases t3 with
              | rparen =>
                injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                injection hre with hre'; subst hce; subst hre'; subst hs
                obtain ⟨b1x, hb1x, hle1x, hgo⟩ := parseIRI_lift (suf := suf) hp (fun h => by cases h) hb1 hsub hb2
                refine ⟨b1x, hb1x, hle1x, fun hbud => ?_⟩
                obtain ⟨st2x, b2x, hp', hsub2x, hb2x, hle2x, hsp2x⟩ := hgo hbud
                refine ⟨st2x, b2x, ?_, hsub2x, hb2x, hle2x, hsp2x⟩
                simp only [List.cons_append] at hp' ⊢
                apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hp'
              | _ =>
                dsimp only at hc
                split at hc
                · cases hc
                · rename_i d rem2 st1y hd
                  cases rem2 with
                  | nil => cases hc
                  | cons t4 r4 =>
                    cases t4 with
                    | rparen =>
                      injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                      injection hre with hre'; subst hce; subst hre'; subst hs
                      obtain ⟨b1y, hb1y, hle1y, hgo⟩ :=
                        lift_chain2 parseIRI_lift parseDataRange_lift (suf := suf)
                          hp hd (fun h => by cases h) (fun h => by cases h) hb1 hsub hb2
                      refine ⟨b1y, hb1y, hle1y, fun hbud => ?_⟩
                      obtain ⟨st2x, st2y, b2y, hp', hd', hsub2y, hb2y, hle2y, hsp2y⟩ := hgo hbud
                      refine ⟨st2y, b2y, ?_, hsub2y, hb2y, hle2y, hsp2y⟩
                      simp only [List.cons_append] at hp' hd' ⊢
                      apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hp'; dmatch_step hd'
                    | _ => cases hc
        · cases hc
        · -- DataExactCardinality
          rename_i num r2
          split at hc
          · cases hc
          · rename_i dp rem1 st1x hp
            cases rem1 with
            | nil =>
              dsimp only at hc
              split at hc
              · cases hc
              · rename_i d rem2 st1y hd
                have := ref_parseDataRange_len_lt hd; simp at this
            | cons t3 r3 =>
              cases t3 with
              | rparen =>
                injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                injection hre with hre'; subst hce; subst hre'; subst hs
                obtain ⟨b1x, hb1x, hle1x, hgo⟩ := parseIRI_lift (suf := suf) hp (fun h => by cases h) hb1 hsub hb2
                refine ⟨b1x, hb1x, hle1x, fun hbud => ?_⟩
                obtain ⟨st2x, b2x, hp', hsub2x, hb2x, hle2x, hsp2x⟩ := hgo hbud
                refine ⟨st2x, b2x, ?_, hsub2x, hb2x, hle2x, hsp2x⟩
                simp only [List.cons_append] at hp' ⊢
                apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hp'
              | _ =>
                dsimp only at hc
                split at hc
                · cases hc
                · rename_i d rem2 st1y hd
                  cases rem2 with
                  | nil => cases hc
                  | cons t4 r4 =>
                    cases t4 with
                    | rparen =>
                      injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
                      injection hre with hre'; subst hce; subst hre'; subst hs
                      obtain ⟨b1y, hb1y, hle1y, hgo⟩ :=
                        lift_chain2 parseIRI_lift parseDataRange_lift (suf := suf)
                          hp hd (fun h => by cases h) (fun h => by cases h) hb1 hsub hb2
                      refine ⟨b1y, hb1y, hle1y, fun hbud => ?_⟩
                      obtain ⟨st2x, st2y, b2y, hp', hd', hsub2y, hb2y, hle2y, hsp2y⟩ := hgo hbud
                      refine ⟨st2y, b2y, ?_, hsub2y, hb2y, hle2y, hsp2y⟩
                      simp only [List.cons_append] at hp' hd' ⊢
                      apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega); rw [FunctionalSyntax.parseClassExprCore]; dmatch_step hp'; dmatch_step hd'
                    | _ => cases hc
        · cases hc
        · -- Named class IRI fallback
          split at hc
          · cases hc
          · rename_i cls rem1 st1x hi
            injection hc with h1; injection h1 with hce h2; injection h2 with hre hs
            injection hre with hre'; subst hce; subst hre'; subst hs
            cases ts with
            | nil => simp [FunctionalSyntax.parseIRI] at hi
            | cons t0 r0 =>
              have hnotKw : ∀ k, t0 ≠ .keyword k := fun k hk => by
                subst hk; simp [FunctionalSyntax.parseIRI] at hi
              obtain ⟨b1x, hb1x, hle1x, hgo⟩ :=
                parseIRI_lift (suf := suf) hi (fun h => by cases h) hb1 hsub hb2
              refine ⟨b1x, hb1x, hle1x, fun hbud => ?_⟩
              obtain ⟨st2x, b2x, hi', hsub2x, hb2x, hle2x, hsp2x⟩ := hgo hbud
              refine ⟨st2x, b2x, ?_, hsub2x, hb2x, hle2x, hsp2x⟩
              simp only [List.cons_append] at hi' ⊢
              apply hcore_ok (hlt0 := by simp only [List.length_cons, List.length_append] at hlt' ⊢; omega)
              rw [FunctionalSyntax.parseClassExprCore]
              · dmatch_step hi'
              all_goals (intros; rename_i heq; injection heq with ht0; exact hnotKw _ ht0)
    refine ⟨hcore, fun acc => ?_⟩
    intro ts rem suf st1 st1' st2 v b1 b2 hlen h _ hb1 hsub hb2
    cases ts with
    | nil =>
      unfold unwrapClassExprsLoop at h
      rw [FunctionalSyntax.parseClassExprsLoop] at h
      · cases hc : FunctionalSyntax.parseClassExprCore docId [] st1 with
        | error _ => simp only [hc, unwrapLoopRes] at h; cases h
        | ok q => rcases q with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
      · intro _ _ hc _; cases hc
    | cons t r =>
      by_cases hrp : t = .rparen
      · subst hrp
        unfold unwrapClassExprsLoop at h ⊢
        rw [FunctionalSyntax.parseClassExprsLoop] at h
        rw [List.cons_append, FunctionalSyntax.parseClassExprsLoop]
        unfold unwrapLoopRes at h ⊢
        injection h with h1; injection h1 with hv h2; injection h2 with hr hs
        subst hv; subst hr; subst hs
        exact ⟨b1, hb1, Nat.le_refl _, fun _ => ⟨st2, b2, rfl, hsub, hb2, Nat.le_refl _, by omega⟩⟩
      · unfold unwrapClassExprsLoop at h ⊢
        rw [FunctionalSyntax.parseClassExprsLoop] at h
        · cases hc : FunctionalSyntax.parseClassExprCore docId (t :: r) st1 with
          | error _ => simp only [hc, unwrapLoopRes] at h; cases h
          | ok q1 =>
            rcases q1 with ⟨c, ⟨rem1, hlt1⟩, st1a⟩
            simp only [hc] at h
            have hrem1_u : unwrapClassExprsLoop docId (c :: acc) rem1 st1a = .ok (v, rem, st1') := by
              unfold unwrapClassExprsLoop
              rw [parseClassExprsLoop_bound_irrel docId rem1.length (b2 := (t :: r).length) (c :: acc)
                (Nat.le_refl _) (by omega) st1a (Nat.le_refl _)]
              exact h
            have hc_ok : FunctionalSyntax.parseClassExpr docId (t :: r) st1 = .ok (c, rem1, st1a) := by
              unfold FunctionalSyntax.parseClassExpr; rw [hc]
            obtain ⟨b1b, hb1b, hle1b, hgo⟩ :=
              lift_chain2_le hcore (ih.2 (c :: acc)) (suf := suf) hlen (by omega)
                hc_ok hrem1_u (fun h => by cases h) (fun h => by cases h) hb1 hsub hb2
            refine ⟨b1b, hb1b, hle1b, fun hbud => ?_⟩
            obtain ⟨st2a, st2b, b2b, hc2, hloop2, hsub2b, hb2b, hle2b, hsp2b⟩ := hgo hbud
            unfold FunctionalSyntax.parseClassExpr at hc2
            cases hc2' : FunctionalSyntax.parseClassExprCore docId ((t :: r) ++ suf) st2 with
            | error _ => rw [hc2'] at hc2; cases hc2
            | ok q2 =>
              rcases q2 with ⟨c', ⟨rem1', hlt1'⟩, st2a'⟩
              rw [hc2'] at hc2; injection hc2 with h1; injection h1 with hce h2; injection h2 with hr hs
              subst c'; subst rem1'; subst st2a'
              refine ⟨st2b, b2b, ?_, hsub2b, hb2b, hle2b, hsp2b⟩
              rw [List.cons_append, FunctionalSyntax.parseClassExprsLoop]
              · simp only [← List.cons_append, hc2']
                rw [parseClassExprsLoop_bound_irrel docId (rem1 ++ suf).length (b2 := (rem1 ++ suf).length) (c :: acc)
                    (by omega) (Nat.le_refl _) st2a (Nat.le_refl _)]
                exact hloop2
              · intro _ _ heq _; exact hrp (by injection heq)
        · intro _ _ heq _; exact hrp (by injection heq)

theorem parseClassExpr_lift (docId : String) : LiftSpec (FunctionalSyntax.parseClassExpr docId) false :=
  fun h _ hb1 hsub hb2 => (parseClassExpr_mutual_lift docId _).1 (Nat.le_refl _) h (fun h => by cases h) hb1 hsub hb2

/-! ### 5. `LiftSpec` for Annotations, Entities, SWRL, and `parseBodyItem` -/

theorem parseAnnotationSubject_lift (docId : String) :
    LiftSpec (FunctionalSyntax.parseAnnotationSubject docId) false := by
  intro ts rem suf st1 st1' st2 v b1 b2 hp _ hb1 hsub hb2
  cases ts with
  | nil => simp [FunctionalSyntax.parseAnnotationSubject, FunctionalSyntax.parseIRI, bind, Except.bind] at hp
  | cons t r =>
    cases t with
    | nodeID lid =>
      simp only [FunctionalSyntax.parseAnnotationSubject, List.cons_append] at hp ⊢
      injection hp with h1; injection h1 with hv h2; injection h2 with hr hs
      subst hv; subst hr; subst hs
      exact ⟨b1, hb1, Nat.le_refl _, fun _ => ⟨st2, b2, rfl, hsub, hb2, Nat.le_refl _, by omega⟩⟩
    | _ =>
      have hp' : (FunctionalSyntax.parseIRI (_ :: r) st1 >>= fun (iri, rest, st') => .ok (.iri iri, rest, st')) = .ok (v, rem, st1') := hp
      obtain ⟨⟨iri, rest, st1a⟩, hi, hret⟩ := except_bind_ok hp'
      injection hret with h1; injection h1 with hv h2; injection h2 with hr hs
      subst hv; subst hr; subst hs
      obtain ⟨b1', hb1', hle1, hgo⟩ := parseIRI_lift (suf := suf) hi (fun h => by cases h) hb1 hsub hb2
      refine ⟨b1', hb1', hle1, fun hbud => ?_⟩
      obtain ⟨st2', b2', hi2, hsub2, hb2', hle2, hsp2⟩ := hgo hbud
      exact ⟨st2', b2', by simp only [List.cons_append] at hi2 ⊢; simp only [FunctionalSyntax.parseAnnotationSubject, bind, Except.bind, hi2], hsub2, hb2', hle2, hsp2⟩

theorem parseAnnotationValue_lift (docId : String) :
    LiftSpec (FunctionalSyntax.parseAnnotationValue docId) true := by
  intro ts rem suf st1 st1' st2 v b1 b2 hp hne hb1 hsub hb2
  cases ts with
  | nil => simp [FunctionalSyntax.parseAnnotationValue, FunctionalSyntax.parseIRI, bind, Except.bind] at hp
  | cons t r =>
    cases t with
    | nodeID lid =>
      simp only [FunctionalSyntax.parseAnnotationValue, List.cons_append] at hp ⊢
      injection hp with h1; injection h1 with hv h2; injection h2 with hr hs
      subst hv; subst hr; subst hs
      exact ⟨b1, hb1, Nat.le_refl _, fun _ => ⟨st2, b2, rfl, hsub, hb2, Nat.le_refl _, by omega⟩⟩
    | quotedStr raw =>
      simp only [FunctionalSyntax.parseAnnotationValue, List.cons_append] at hp ⊢
      obtain ⟨⟨l, rest, st1a⟩, hl, hret⟩ := except_bind_ok hp
      injection hret with h1; injection h1 with hv h2; injection h2 with hr hs
      subst hv; subst hr; subst hs
      obtain ⟨b1', hb1', hle1, hgo⟩ := parseLiteral_lift (suf := suf) hl hne hb1 hsub hb2
      refine ⟨b1', hb1', hle1, fun hbud => ?_⟩
      obtain ⟨st2', b2', hl2, hsub2, hb2', hle2, hsp2⟩ := hgo hbud
      exact ⟨st2', b2', by simp only [List.cons_append] at hl2 ⊢; simp only [bind, Except.bind, hl2], hsub2, hb2', hle2, hsp2⟩
    | _ =>
      have hp' : (FunctionalSyntax.parseIRI (_ :: r) st1 >>= fun (iri, rest, st') => .ok (.iri iri, rest, st')) = .ok (v, rem, st1') := hp
      obtain ⟨⟨iri, rest, st1a⟩, hi, hret⟩ := except_bind_ok hp'
      injection hret with h1; injection h1 with hv h2; injection h2 with hr hs
      subst hv; subst hr; subst hs
      obtain ⟨b1', hb1', hle1, hgo⟩ := parseIRI_lift (suf := suf) hi (fun h => by cases h) hb1 hsub hb2
      refine ⟨b1', hb1', hle1, fun hbud => ?_⟩
      obtain ⟨st2', b2', hi2, hsub2, hb2', hle2, hsp2⟩ := hgo hbud
      exact ⟨st2', b2', by simp only [List.cons_append] at hi2 ⊢; simp only [FunctionalSyntax.parseAnnotationValue, bind, Except.bind, hi2], hsub2, hb2', hle2, hsp2⟩

theorem parseEntity_lift : LiftSpec FunctionalSyntax.parseEntity false := by
  intro ts rem suf st1 st1' st2 v b1 b2 hp _ hb1 hsub hb2
  cases ts with
  | nil => simp [FunctionalSyntax.parseEntity] at hp
  | cons t1 r1 =>
    cases t1 <;> simp only [FunctionalSyntax.parseEntity] at hp
    all_goals try cases hp
    rename_i k
    cases r1 with
    | nil => cases hp
    | cons t2 r2 =>
      cases t2 <;> simp only at hp
      all_goals try cases hp
      cases hk : entityKindOfKeyword k with
      | none => rw [hk] at hp; cases hp
      | some kind =>
        rw [hk] at hp
        obtain ⟨⟨iri, rem1, st1a⟩, hi, hret⟩ := except_bind_ok hp
        cases rem1 with
        | nil => cases hret
        | cons t3 r3 =>
          cases t3 with
          | rparen =>
            injection hret with h1; injection h1 with hv h2; injection h2 with hr hs
            subst hv; subst hr; subst hs
            obtain ⟨b1', hb1', hle1, hgo⟩ := parseIRI_lift (suf := suf) hi (fun h => by cases h) hb1 hsub hb2
            refine ⟨b1', hb1', hle1, fun hbud => ?_⟩
            obtain ⟨st2', b2', hi2, hsub2, hb2', hle2, hsp2⟩ := hgo hbud
            refine ⟨st2', b2', ?_, hsub2, hb2', hle2, hsp2⟩
            simp only [List.cons_append, FunctionalSyntax.parseEntity, hk, bind, Except.bind, hi2]
          | _ => cases hret

theorem parseSWRLIArg_lift (docId : String) : LiftSpec (FunctionalSyntax.parseSWRLIArg docId) false := by
  intro ts rem suf st1 st1' st2 v b1 b2 hp _ hb1 hsub hb2
  cases ts with
  | nil => simp [FunctionalSyntax.parseSWRLIArg, FunctionalSyntax.parseIndividual, FunctionalSyntax.parseIRI, bind, Except.bind] at hp
  | cons t1 r1 =>
    cases t1 with
    | keyword k =>
      by_cases hk : k = "Variable"
      · subst hk
        cases r1 with
        | nil => simp [FunctionalSyntax.parseSWRLIArg] at hp
        | cons t2 r2 =>
          cases t2 with
          | lparen =>
            simp only [FunctionalSyntax.parseSWRLIArg, List.cons_append] at hp ⊢
            obtain ⟨⟨v', rem1, st1a⟩, hi, hret⟩ := except_bind_ok hp
            cases rem1 with
            | nil => cases hret
            | cons t3 r3 =>
              cases t3 with
              | rparen =>
                injection hret with h1; injection h1 with hv h2; injection h2 with hr hs
                subst hv; subst hr; subst hs
                obtain ⟨b1', hb1', hle1, hgo⟩ := parseIRI_lift (suf := suf) hi (fun h => by cases h) hb1 hsub hb2
                refine ⟨b1', hb1', hle1, fun hbud => ?_⟩
                obtain ⟨st2', b2', hi2, hsub2, hb2', hle2, hsp2⟩ := hgo hbud
                exact ⟨st2', b2', by simp [bind, Except.bind, hi2], hsub2, hb2', hle2, hsp2⟩
              | _ => cases hret
          | _ => simp [FunctionalSyntax.parseSWRLIArg] at hp
      · cases r1 with
        | nil => simp [FunctionalSyntax.parseSWRLIArg, hk, FunctionalSyntax.parseIndividual, FunctionalSyntax.parseIRI, bind, Except.bind] at hp
        | cons t2 r2 => cases t2 <;> simp [FunctionalSyntax.parseSWRLIArg, hk, FunctionalSyntax.parseIndividual, FunctionalSyntax.parseIRI, bind, Except.bind] at hp
    | _ =>
      have hp' : (FunctionalSyntax.parseIndividual docId (_ :: r1) st1 >>= fun (a, rest, st') => .ok (.ind a, rest, st')) = .ok (v, rem, st1') := hp
      obtain ⟨⟨a, rest, st1a⟩, ha, hret⟩ := except_bind_ok hp'
      injection hret with h1; injection h1 with hv h2; injection h2 with hr hs
      subst hv; subst hr; subst hs
      obtain ⟨b1', hb1', hle1, hgo⟩ := parseIndividual_lift docId (suf := suf) ha (fun h => by cases h) hb1 hsub hb2
      refine ⟨b1', hb1', hle1, fun hbud => ?_⟩
      obtain ⟨st2', b2', ha2, hsub2, hb2', hle2, hsp2⟩ := hgo hbud
      exact ⟨st2', b2', by simp only [List.cons_append] at ha2 ⊢; simp only [FunctionalSyntax.parseSWRLIArg, bind, Except.bind, ha2], hsub2, hb2', hle2, hsp2⟩

theorem parseSWRLDArg_lift : LiftSpec FunctionalSyntax.parseSWRLDArg true := by
  intro ts rem suf st1 st1' st2 v b1 b2 hp hne hb1 hsub hb2
  cases ts with
  | nil => simp [FunctionalSyntax.parseSWRLDArg, FunctionalSyntax.parseLiteral, bind, Except.bind] at hp
  | cons t1 r1 =>
    cases t1 with
    | keyword k =>
      by_cases hk : k = "Variable"
      · subst hk
        cases r1 with
        | nil => simp [FunctionalSyntax.parseSWRLDArg] at hp
        | cons t2 r2 =>
          cases t2 with
          | lparen =>
            simp only [FunctionalSyntax.parseSWRLDArg, List.cons_append] at hp ⊢
            obtain ⟨⟨v', rem1, st1a⟩, hi, hret⟩ := except_bind_ok hp
            cases rem1 with
            | nil => cases hret
            | cons t3 r3 =>
              cases t3 with
              | rparen =>
                injection hret with h1; injection h1 with hv h2; injection h2 with hr hs
                subst hv; subst hr; subst hs
                obtain ⟨b1', hb1', hle1, hgo⟩ := parseIRI_lift (suf := suf) hi (fun h => by cases h) hb1 hsub hb2
                refine ⟨b1', hb1', hle1, fun hbud => ?_⟩
                obtain ⟨st2', b2', hi2, hsub2, hb2', hle2, hsp2⟩ := hgo hbud
                exact ⟨st2', b2', by simp [bind, Except.bind, hi2], hsub2, hb2', hle2, hsp2⟩
              | _ => cases hret
          | _ => simp [FunctionalSyntax.parseSWRLDArg] at hp
      · cases r1 with
        | nil => simp [FunctionalSyntax.parseSWRLDArg, hk, FunctionalSyntax.parseLiteral, bind, Except.bind] at hp
        | cons t2 r2 => cases t2 <;> simp [FunctionalSyntax.parseSWRLDArg, hk, FunctionalSyntax.parseLiteral, bind, Except.bind] at hp
    | _ =>
      have hp' : (FunctionalSyntax.parseLiteral (_ :: r1) st1 >>= fun (l, rest, st') => .ok (.lit l, rest, st')) = .ok (v, rem, st1') := hp
      obtain ⟨⟨l, rest, st1a⟩, hl, hret⟩ := except_bind_ok hp'
      injection hret with h1; injection h1 with hv h2; injection h2 with hr hs
      subst hv; subst hr; subst hs
      obtain ⟨b1', hb1', hle1, hgo⟩ := parseLiteral_lift (suf := suf) hl hne hb1 hsub hb2
      refine ⟨b1', hb1', hle1, fun hbud => ?_⟩
      obtain ⟨st2', b2', hl2, hsub2, hb2', hle2, hsp2⟩ := hgo hbud
      exact ⟨st2', b2', by simp only [List.cons_append] at hl2 ⊢; simp only [FunctionalSyntax.parseSWRLDArg, bind, Except.bind, hl2], hsub2, hb2', hle2, hsp2⟩

private theorem lift_arg1_rp {α γ : Type} {ctx : String}
    {p1 : List Token → ExpandState → Except String (α × List Token × ExpandState)} {ne1 : Bool}
    (h1 : LiftSpec p1 ne1) (f : α → γ) :
    LiftSpec (fun ts st => p1 ts st >>= fun (a, rem1, st1) =>
      expectRParenTok ctx rem1 >>= fun rem2 => .ok (f a, rem2, st1)) false := by
  intro ts rem suf st1 st1' st2 v b1 b2 h _ hb1 hsub hb2
  obtain ⟨⟨a, rem1, st1a⟩, hp1, hrest⟩ := except_bind_ok h
  obtain ⟨rem2, hrp, hret⟩ := except_bind_ok hrest
  injection hret with h'; injection h' with hv h''; injection h'' with hr hs
  subst hv; subst hr; subst hs
  have ⟨hrp', hrem1_ne⟩ := expectRParenTok_append (suf := suf) hrp
  obtain ⟨b1a, hb1a, hle1a, hgo⟩ := h1 (suf := suf) hp1 (fun _ => hrem1_ne) hb1 hsub hb2
  refine ⟨b1a, hb1a, hle1a, fun hbud => ?_⟩
  obtain ⟨st2a, b2a, hp1', hsub2a, hb2a, hle2a, hsp2a⟩ := hgo hbud
  exact ⟨st2a, b2a, by simp [bind, Except.bind, hp1', hrp'], hsub2a, hb2a, hle2a, hsp2a⟩

private theorem lift_arg2_rp {α β γ : Type} {ctx : String}
    {p1 : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {p2 : List Token → ExpandState → Except String (β × List Token × ExpandState)}
    {ne1 ne2 : Bool} (h1 : LiftSpec p1 ne1) (h2 : LiftSpec p2 ne2) (f : α → β → γ)
    (hne1_of_p2 : ∀ ts st b r s, p2 ts st = .ok (b, r, s) → ts ≠ []) :
    LiftSpec (fun ts st => p1 ts st >>= fun (a, rem1, st1) =>
      p2 rem1 st1 >>= fun (b, rem2, st2) =>
      expectRParenTok ctx rem2 >>= fun rem3 => .ok (f a b, rem3, st2)) false := by
  intro ts rem suf st1 st1' st2 v b1 b2 h _ hb1 hsub hb2
  obtain ⟨⟨a, rem1, st1a⟩, hp1, hrest⟩ := except_bind_ok h
  obtain ⟨⟨b, rem2, st1b⟩, hp2, hrest2⟩ := except_bind_ok hrest
  obtain ⟨rem3, hrp, hret⟩ := except_bind_ok hrest2
  injection hret with h'; injection h' with hv h''; injection h'' with hr hs
  subst hv; subst hr; subst hs
  have ⟨hrp', hrem2_ne⟩ := expectRParenTok_append (suf := suf) hrp
  have hrem1_ne := hne1_of_p2 _ _ _ _ _ hp2
  obtain ⟨b1b, hb1b, hle1b, hgo⟩ :=
    lift_chain2 h1 h2 (suf := suf) hp1 hp2 (fun _ => hrem1_ne) (fun _ => hrem2_ne) hb1 hsub hb2
  refine ⟨b1b, hb1b, hle1b, fun hbud => ?_⟩
  obtain ⟨st2a, st2b, b2b, hp1', hp2', hsub2b, hb2b, hle2b, hsp2b⟩ := hgo hbud
  exact ⟨st2b, b2b, by simp [bind, Except.bind, hp1', hp2', hrp'], hsub2b, hb2b, hle2b, hsp2b⟩

private theorem lift_arg3_rp {α β γ δ : Type} {ctx : String}
    {p1 : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {p2 : List Token → ExpandState → Except String (β × List Token × ExpandState)}
    {p3 : List Token → ExpandState → Except String (γ × List Token × ExpandState)}
    {ne1 ne2 ne3 : Bool}
    (h1 : LiftSpec p1 ne1) (h2 : LiftSpec p2 ne2) (h3 : LiftSpec p3 ne3) (f : α → β → γ → δ)
    (hne1 : ∀ ts st b r s, p2 ts st = .ok (b, r, s) → ts ≠ [])
    (hne2 : ∀ ts st c r s, p3 ts st = .ok (c, r, s) → ts ≠ []) :
    LiftSpec (fun ts st => p1 ts st >>= fun (a, rem1, st1) =>
      p2 rem1 st1 >>= fun (b, rem2, st2) =>
      p3 rem2 st2 >>= fun (c, rem3, st3) =>
      expectRParenTok ctx rem3 >>= fun rem4 => .ok (f a b c, rem4, st3)) false := by
  intro ts rem suf st1 st1' st2 v b1 b2 h _ hb1 hsub hb2
  obtain ⟨⟨a, rem1, st1a⟩, hp1, hrest⟩ := except_bind_ok h
  obtain ⟨⟨b, rem2, st1b⟩, hp2, hrest2⟩ := except_bind_ok hrest
  obtain ⟨⟨c, rem3, st1c⟩, hp3, hrest3⟩ := except_bind_ok hrest2
  obtain ⟨rem4, hrp, hret⟩ := except_bind_ok hrest3
  injection hret with h'; injection h' with hv h''; injection h'' with hr hs
  subst hv; subst hr; subst hs
  have ⟨hrp', hrem3_ne⟩ := expectRParenTok_append (suf := suf) hrp
  obtain ⟨b1c, hb1c, hle1c, hgo⟩ :=
    lift_chain3 h1 h2 h3 (suf := suf) hp1 hp2 hp3
      (fun _ => hne1 _ _ _ _ _ hp2) (fun _ => hne2 _ _ _ _ _ hp3) (fun _ => hrem3_ne) hb1 hsub hb2
  refine ⟨b1c, hb1c, hle1c, fun hbud => ?_⟩
  obtain ⟨st2a, st2b, st2c, b2c, hp1', hp2', hp3', hsub2c, hb2c, hle2c, hsp2c⟩ := hgo hbud
  exact ⟨st2c, b2c, by simp [bind, Except.bind, hp1', hp2', hp3', hrp'], hsub2c, hb2c, hle2c, hsp2c⟩

private theorem lift_map_ok {α β : Type}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)} {ne : Bool}
    (hp : LiftSpec p ne) (f : α → β) :
    LiftSpec (fun ts st => p ts st >>= fun (a, rem, st') => .ok (f a, rem, st')) ne := by
  intro ts rem suf st1 st1' st2 v b1 b2 h hne hb1 hsub hb2
  obtain ⟨⟨a, rem1, st1a⟩, hp1, hret⟩ := except_bind_ok h
  injection hret with h'; injection h' with hv h''; injection h'' with hr hs
  subst hv; subst hr; subst hs
  obtain ⟨b1a, hb1a, hle1a, hgo⟩ := hp (suf := suf) hp1 hne hb1 hsub hb2
  refine ⟨b1a, hb1a, hle1a, fun hbud => ?_⟩
  obtain ⟨st2a, b2a, hp1', hsub2a, hb2a, hle2a, hsp2a⟩ := hgo hbud
  exact ⟨st2a, b2a, by simp [bind, Except.bind, hp1'], hsub2a, hb2a, hle2a, hsp2a⟩

private theorem nonempty_of_len_lt {α : Type}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    (hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length) :
    ∀ ts st a rem st', p ts st = .ok (a, rem, st') → ts ≠ [] := fun ts st a rem st' hp hnil => by
  subst hnil; have := hdec [] st a rem st' hp; simp at this

theorem parseSWRLAtom_lift (docId : String) : LiftSpec (FunctionalSyntax.parseSWRLAtom docId) false := by
  intro ts rem suf st1 st1' st2 v b1 b2 h _ hb1 hsub hb2
  unfold FunctionalSyntax.parseSWRLAtom at h
  split at h
  all_goals try cases h
  · rename_i r2
    exact lift_arg2_rp (ctx := "ClassAtom") (parseClassExpr_lift docId) (parseSWRLIArg_lift docId)
      SWRL.SWRLAtom.classAtom (nonempty_of_len_lt fun _ _ _ _ _ => ref_parseSWRLIArg_len_lt)
      (suf := suf) h (fun h => by cases h) hb1 hsub hb2
  · rename_i r2
    exact lift_arg2_rp (ctx := "DataRangeAtom") parseDataRange_lift parseSWRLDArg_lift
      SWRL.SWRLAtom.dataRangeAtom (nonempty_of_len_lt fun _ _ _ _ _ => ref_parseSWRLDArg_len_lt)
      (suf := suf) h (fun h => by cases h) hb1 hsub hb2
  · rename_i r2
    exact lift_arg3_rp (ctx := "ObjectPropertyAtom") parseObjProp_lift
      (parseSWRLIArg_lift docId) (parseSWRLIArg_lift docId) SWRL.SWRLAtom.objectPropertyAtom
      (nonempty_of_len_lt fun _ _ _ _ _ => ref_parseSWRLIArg_len_lt)
      (nonempty_of_len_lt fun _ _ _ _ _ => ref_parseSWRLIArg_len_lt)
      (suf := suf) h (fun h => by cases h) hb1 hsub hb2
  · rename_i r2
    exact lift_arg3_rp (ctx := "DataPropertyAtom") parseIRI_lift
      (parseSWRLIArg_lift docId) parseSWRLDArg_lift SWRL.SWRLAtom.dataPropertyAtom
      (nonempty_of_len_lt fun _ _ _ _ _ => ref_parseSWRLIArg_len_lt)
      (nonempty_of_len_lt fun _ _ _ _ _ => ref_parseSWRLDArg_len_lt)
      (suf := suf) h (fun h => by cases h) hb1 hsub hb2
  · rename_i r2
    exact lift_arg2_rp (ctx := "SameIndividualAtom")
      (parseSWRLIArg_lift docId) (parseSWRLIArg_lift docId) SWRL.SWRLAtom.sameIndividualAtom
      (nonempty_of_len_lt fun _ _ _ _ _ => ref_parseSWRLIArg_len_lt)
      (suf := suf) h (fun h => by cases h) hb1 hsub hb2
  · rename_i r2
    exact lift_arg2_rp (ctx := "DifferentIndividualsAtom")
      (parseSWRLIArg_lift docId) (parseSWRLIArg_lift docId) SWRL.SWRLAtom.differentIndividualsAtom
      (nonempty_of_len_lt fun _ _ _ _ _ => ref_parseSWRLIArg_len_lt)
      (suf := suf) h (fun h => by cases h) hb1 hsub hb2
  · rename_i r2
    obtain ⟨⟨b, rem1, st1a⟩, hi, hrest⟩ := except_bind_ok h
    obtain ⟨⟨args, rem2, st1b⟩, hm, hret⟩ := except_bind_ok hrest
    injection hret with h'; injection h' with hv h''; injection h'' with hr hs
    subst hv; subst hr; subst hs
    obtain ⟨b1b, hb1b, hle1b, hgo⟩ :=
      lift_chain2 parseIRI_lift (parseManyUntilRParen_lift parseSWRLDArg_lift []) (suf := suf)
        hi hm (fun h => by cases h) (fun h => by cases h) hb1 hsub hb2
    refine ⟨b1b, hb1b, hle1b, fun hbud => ?_⟩
    obtain ⟨st2a, st2b, b2b, hi', hm', hsub2b, hb2b, hle2b, hsp2b⟩ := hgo hbud
    refine ⟨st2b, b2b, ?_, hsub2b, hb2b, hle2b, hsp2b⟩
    simp only [List.cons_append, FunctionalSyntax.parseSWRLAtom, bind, Except.bind, hi', hm']

theorem parseSWRLRuleBody_lift (docId : String) :
    LiftSpec (FunctionalSyntax.parseSWRLRuleBody docId) false := by
  intro ts rem suf st1 st1' st2 v b1 b2 h _ hb1 hsub hb2
  obtain ⟨rem0, h0, h⟩ := except_bind_ok h
  obtain ⟨rem1, h1, h⟩ := except_bind_ok h
  obtain ⟨⟨body, rem2, st1a⟩, h2, h⟩ := except_bind_ok h
  obtain ⟨rem3, h3, h⟩ := except_bind_ok h
  obtain ⟨⟨head, rem4, st1b⟩, h4, h⟩ := except_bind_ok h
  obtain ⟨rem5, h5, hret⟩ := except_bind_ok h
  injection hret with h'; injection h' with hv h''; injection h'' with hr hs
  subst hv; subst hr; subst hs
  have ⟨h1', hrem0_ne⟩ := expectKwLParen_append (suf := suf) h1
  have h0' := skipAnnotations_append (suf := suf) h0 hrem0_ne
  have ⟨h3', _⟩ := expectKwLParen_append (suf := suf) h3
  have ⟨h5', _⟩ := expectRParenTok_append (suf := suf) h5
  -- Chain `h2` (body atoms) and `h4` (head atoms), bridging `rem2` -> `rem3` via `expectKwLParen "Head"`
  have h2_lift : LiftSpec (FunctionalSyntax.parseManyUntilRParen (FunctionalSyntax.parseSWRLAtom docId)
      (fun _ _ _ _ _ => ref_parseSWRLAtom_len_lt) []) false :=
    parseManyUntilRParen_lift (parseSWRLAtom_lift docId) []
      (hdec := fun _ _ _ _ _ => ref_parseSWRLAtom_len_lt)
  obtain ⟨b1a, hb1a, hle1a, hgo1⟩ := h2_lift (suf := suf) h2 (fun h => by cases h) hb1 hsub hb2
  have hsub_big := hsub.withBudget (some b1)
  obtain ⟨b1a', hb1a', _, hgo1_big⟩ := h2_lift (suf := []) h2 (fun h => by cases h) hb1 hsub_big (b2 := b1) rfl
  have hbeq_a : b1a' = b1a := Option.some.inj (hb1a'.symm.trans hb1a)
  rw [hbeq_a] at hgo1_big
  obtain ⟨st2a_big, b2a_big, _, hsub_a_big, hb2a_big, _, _⟩ := hgo1_big (by omega)
  obtain ⟨b1b, hb1b, hle1b, _⟩ := h2_lift (suf := []) h4 (fun h => by cases h) hb1a hsub_a_big hb2a_big
  refine ⟨b1b, hb1b, by omega, fun hbud => ?_⟩
  obtain ⟨st2a, b2a, h2', hsub2a, hb2a, hle2a, hsp2a⟩ := hgo1 (by omega)
  obtain ⟨b1b', hb1b', _, hgo2⟩ := h2_lift (suf := suf) h4 (fun h => by cases h) hb1a hsub2a hb2a
  have hbeq : b1b' = b1b := Option.some.inj (hb1b'.symm.trans hb1b)
  rw [hbeq] at hgo2
  have hbud2 : b1a - b1b ≤ b2a := by clear h2_lift hgo1 hgo1_big hgo2; omega
  obtain ⟨st2b, b2b, h4', hsub2b, hb2b, hle2b, hsp2b⟩ := hgo2 hbud2
  have hle_tot : b2b ≤ b2 := Nat.le_trans hle2b hle2a
  have hsp_tot : b2 - b2b ≤ b1 - b1b := by clear h2_lift hgo1 hgo1_big hgo2; omega
  refine ⟨st2b, b2b, ?_, hsub2b, hb2b, hle_tot, hsp_tot⟩
  unfold FunctionalSyntax.parseSWRLRuleBody
  simp only [bind, Except.bind, h0', h1', h2', h3', h4', h5']

private theorem ref_parseEntity_len_lt {ts rem : List Token} {st st' : ExpandState} {e : EntityDecl}
    (h : FunctionalSyntax.parseEntity ts st = .ok (e, rem, st')) : rem.length < ts.length := by
  cases ts with
  | nil => simp [FunctionalSyntax.parseEntity] at h
  | cons t1 r1 =>
    cases t1 with
    | keyword k =>
      cases r1 with
      | nil => simp [FunctionalSyntax.parseEntity] at h
      | cons t2 r2 =>
        cases t2 with
        | lparen =>
          simp only [FunctionalSyntax.parseEntity] at h
          cases hk : entityKindOfKeyword k with
          | none => rw [hk] at h; cases h
          | some kind =>
            rw [hk] at h
            obtain ⟨⟨_, rem1, _⟩, hi, hret⟩ := except_bind_ok h
            have hlt := ref_parseIRI_len_lt hi
            cases rem1 with
            | nil => cases hret
            | cons t3 r3 =>
              cases t3 with
              | rparen =>
                injection hret with h1; injection h1 with _ h2; injection h2 with hr _; subst hr
                simp only [List.length_cons] at hlt ⊢; omega
              | _ => cases hret
        | _ => simp [FunctionalSyntax.parseEntity] at h
    | _ => simp [FunctionalSyntax.parseEntity] at h

private theorem ref_parseAnnotationSubject_len_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {s : AnnotationSubject}
    (h : FunctionalSyntax.parseAnnotationSubject docId ts st = .ok (s, rem, st')) :
    rem.length < ts.length := by
  cases ts with
  | nil => simp [FunctionalSyntax.parseAnnotationSubject, FunctionalSyntax.parseIRI, bind, Except.bind] at h
  | cons t r =>
    cases t with
    | nodeID _ =>
      simp only [FunctionalSyntax.parseAnnotationSubject] at h
      injection h with h1; injection h1 with _ h2; injection h2 with hr _; subst hr; simp
    | _ =>
      have h' : (FunctionalSyntax.parseIRI (_ :: r) st >>= fun (i, r', s') => .ok (.iri i, r', s')) = .ok (s, rem, st') := h
      obtain ⟨⟨_, r', _⟩, hi, hret⟩ := except_bind_ok h'
      injection hret with h1; injection h1 with _ h2; injection h2 with hr _; subst hr
      exact ref_parseIRI_len_lt hi

private theorem ref_parseAnnotationValue_len_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {v : AnnotationValue}
    (h : FunctionalSyntax.parseAnnotationValue docId ts st = .ok (v, rem, st')) :
    rem.length < ts.length := by
  cases ts with
  | nil => simp [FunctionalSyntax.parseAnnotationValue, FunctionalSyntax.parseIRI, bind, Except.bind] at h
  | cons t r =>
    cases t with
    | nodeID _ =>
      simp only [FunctionalSyntax.parseAnnotationValue] at h
      injection h with h1; injection h1 with _ h2; injection h2 with hr _; subst hr; simp
    | quotedStr _ =>
      simp only [FunctionalSyntax.parseAnnotationValue] at h
      obtain ⟨⟨_, r', _⟩, hl, hret⟩ := except_bind_ok h
      injection hret with h1; injection h1 with _ h2; injection h2 with hr _; subst hr
      exact ref_parseLiteral_len_lt hl
    | _ =>
      have h' : (FunctionalSyntax.parseIRI (_ :: r) st >>= fun (i, r', s') => .ok (.iri i, r', s')) = .ok (v, rem, st') := h
      obtain ⟨⟨_, r', _⟩, hi, hret⟩ := except_bind_ok h'
      injection hret with h1; injection h1 with _ h2; injection h2 with hr _; subst hr
      exact ref_parseIRI_len_lt hi

private theorem parseBodyItemParen_lift (docId k : String) :
    LiftSpec (FunctionalSyntax.parseBodyItemParen docId k) false := by
  intro ts rem suf st1 st1' st2 v b1 b2 h _ hb1 hsub hb2
  unfold FunctionalSyntax.parseBodyItemParen at h ⊢
  by_cases himp : (k == "Import") = true
  · simp only [himp, ↓reduceIte] at h ⊢
    exact lift_arg1_rp (ctx := "Import") parseIRI_lift ParsedBodyItem.imp
      (suf := suf) h (fun h => by cases h) hb1 hsub hb2
  · simp only [Bool.eq_false_iff.mpr himp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hrule : (k == "DLSafeRule") = true
    · simp only [hrule, ↓reduceIte] at h ⊢
      exact lift_map_ok (parseSWRLRuleBody_lift docId) ParsedBodyItem.rule
        (suf := suf) h (fun h => by cases h) hb1 hsub hb2
    · simp only [Bool.eq_false_iff.mpr hrule, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨rem0, hsa, hbody⟩ := except_bind_ok h
      have hwith_rem0 : ∀ {p : List Token → ExpandState → Except String (ParsedBodyItem × List Token × ExpandState)},
          LiftSpec p false → p rem0 st1 = .ok (v, rem, st1') → rem0 ≠ [] →
          ∃ b1', st1'.iriBudget = some b1' ∧ b1' ≤ b1 ∧
            (b1 - b1' ≤ b2 → ∃ st2' b2',
              (FunctionalSyntax.skipAnnotations (ts ++ suf) >>= fun r0 => p r0 st2) = .ok (v, rem ++ suf, st2') ∧
              ExpandStateSub st1' st2' ∧ st2'.iriBudget = some b2' ∧ b2' ≤ b2 ∧ b2 - b2' ≤ b1 - b1') := by
        intro p hpl hp hne
        have hsa' := skipAnnotations_append (suf := suf) hsa hne
        obtain ⟨b1', hb1', hle1', hgo⟩ := hpl (suf := suf) hp (fun h => by cases h) hb1 hsub hb2
        refine ⟨b1', hb1', hle1', fun hbud => ?_⟩
        obtain ⟨st2', b2', hp', hsub2', hb2', hle2', hsp2'⟩ := hgo hbud
        exact ⟨st2', b2', by simp [bind, Except.bind, hsa', hp'], hsub2', hb2', hle2', hsp2'⟩
      have hdo_arg1 : ∀ {α : Type} {ctx : String}
          {p1 : List Token → ExpandState → Except String (α × List Token × ExpandState)}
          {f : α → ParsedBodyItem},
          LiftSpec p1 false →
          (∀ ts st a r s, p1 ts st = .ok (a, r, s) → r.length < ts.length) →
          (p1 rem0 st1 >>= fun (a, r1, s1) => expectRParenTok ctx r1 >>= fun r2 => .ok (f a, r2, s1)) =
            .ok (v, rem, st1') →
          ∃ b1', st1'.iriBudget = some b1' ∧ b1' ≤ b1 ∧
            (b1 - b1' ≤ b2 → ∃ st2' b2',
              (FunctionalSyntax.skipAnnotations (ts ++ suf) >>= fun r0 =>
                p1 r0 st2 >>= fun (a, r1, s1) => expectRParenTok ctx r1 >>= fun r2 => .ok (f a, r2, s1)) =
                .ok (v, rem ++ suf, st2') ∧
              ExpandStateSub st1' st2' ∧ st2'.iriBudget = some b2' ∧ b2' ≤ b2 ∧ b2 - b2' ≤ b1 - b1') := by
        intro α ctx p1 f hpl1 hd hp
        have hne : rem0 ≠ [] := by
          intro hnil; subst hnil; obtain ⟨⟨_, _, _⟩, h1, _⟩ := except_bind_ok hp
          have := hd _ _ _ _ _ h1; simp at this
        exact hwith_rem0 (p := fun r0 st => p1 r0 st >>= fun (a, r1, s1) => expectRParenTok ctx r1 >>= fun r2 => .ok (f a, r2, s1)) (lift_arg1_rp (ctx := ctx) hpl1 f) hp hne
      have hdo_arg2 : ∀ {α β : Type} {ctx : String} {ne1 ne2 : Bool}
          {p1 : List Token → ExpandState → Except String (α × List Token × ExpandState)}
          {p2 : List Token → ExpandState → Except String (β × List Token × ExpandState)}
          {f : α → β → ParsedBodyItem},
          LiftSpec p1 ne1 → LiftSpec p2 ne2 →
          (∀ ts st a r s, p1 ts st = .ok (a, r, s) → r.length < ts.length) →
          (∀ ts st b r s, p2 ts st = .ok (b, r, s) → ts ≠ []) →
          (p1 rem0 st1 >>= fun (a, r1, s1) => p2 r1 s1 >>= fun (b, r2, s2) =>
            expectRParenTok ctx r2 >>= fun r3 => .ok (f a b, r3, s2)) = .ok (v, rem, st1') →
          ∃ b1', st1'.iriBudget = some b1' ∧ b1' ≤ b1 ∧
            (b1 - b1' ≤ b2 → ∃ st2' b2',
              (FunctionalSyntax.skipAnnotations (ts ++ suf) >>= fun r0 =>
                p1 r0 st2 >>= fun (a, r1, s1) => p2 r1 s1 >>= fun (b, r2, s2) =>
                expectRParenTok ctx r2 >>= fun r3 => .ok (f a b, r3, s2)) = .ok (v, rem ++ suf, st2') ∧
              ExpandStateSub st1' st2' ∧ st2'.iriBudget = some b2' ∧ b2' ≤ b2 ∧ b2 - b2' ≤ b1 - b1') := by
        intro α β ctx ne1 ne2 p1 p2 f hpl1 hpl2 hd1 hne2 hp
        have hne : rem0 ≠ [] := by
          intro hnil; subst hnil; obtain ⟨⟨_, _, _⟩, h1, _⟩ := except_bind_ok hp
          have := hd1 _ _ _ _ _ h1; simp at this
        exact hwith_rem0 (p := fun r0 st => p1 r0 st >>= fun (a, r1, s1) => p2 r1 s1 >>= fun (b, r2, s2) => expectRParenTok ctx r2 >>= fun r3 => .ok (f a b, r3, s2)) (lift_arg2_rp (ctx := ctx) hpl1 hpl2 f hne2) hp hne
      have hdo_arg3 : ∀ {α β γ : Type} {ctx : String} {ne1 ne2 ne3 : Bool}
          {p1 : List Token → ExpandState → Except String (α × List Token × ExpandState)}
          {p2 : List Token → ExpandState → Except String (β × List Token × ExpandState)}
          {p3 : List Token → ExpandState → Except String (γ × List Token × ExpandState)}
          {f : α → β → γ → ParsedBodyItem},
          LiftSpec p1 ne1 → LiftSpec p2 ne2 → LiftSpec p3 ne3 →
          (∀ ts st a r s, p1 ts st = .ok (a, r, s) → r.length < ts.length) →
          (∀ ts st b r s, p2 ts st = .ok (b, r, s) → ts ≠ []) →
          (∀ ts st c r s, p3 ts st = .ok (c, r, s) → ts ≠ []) →
          (p1 rem0 st1 >>= fun (a, r1, s1) => p2 r1 s1 >>= fun (b, r2, s2) =>
            p3 r2 s2 >>= fun (c, r3, s3) => expectRParenTok ctx r3 >>= fun r4 => .ok (f a b c, r4, s3)) =
            .ok (v, rem, st1') →
          ∃ b1', st1'.iriBudget = some b1' ∧ b1' ≤ b1 ∧
            (b1 - b1' ≤ b2 → ∃ st2' b2',
              (FunctionalSyntax.skipAnnotations (ts ++ suf) >>= fun r0 =>
                p1 r0 st2 >>= fun (a, r1, s1) => p2 r1 s1 >>= fun (b, r2, s2) =>
                p3 r2 s2 >>= fun (c, r3, s3) => expectRParenTok ctx r3 >>= fun r4 => .ok (f a b c, r4, s3)) =
                .ok (v, rem ++ suf, st2') ∧
              ExpandStateSub st1' st2' ∧ st2'.iriBudget = some b2' ∧ b2' ≤ b2 ∧ b2 - b2' ≤ b1 - b1') := by
        intro α β γ ctx ne1 ne2 ne3 p1 p2 p3 f hpl1 hpl2 hpl3 hd1 hne2 hne3 hp
        have hne : rem0 ≠ [] := by
          intro hnil; subst hnil; obtain ⟨⟨_, _, _⟩, h1, _⟩ := except_bind_ok hp
          have := hd1 _ _ _ _ _ h1; simp at this
        exact hwith_rem0 (p := fun r0 st => p1 r0 st >>= fun (a, r1, s1) => p2 r1 s1 >>= fun (b, r2, s2) => p3 r2 s2 >>= fun (c, r3, s3) => expectRParenTok ctx r3 >>= fun r4 => .ok (f a b c, r4, s3)) (lift_arg3_rp (ctx := ctx) hpl1 hpl2 hpl3 f hne2 hne3) hp hne
      have hdo_at2 : ∀ {α : Type} {ctx : String} {ne1 : Bool}
          {p1 : List Token → ExpandState → Except String (α × List Token × ExpandState)}
          {hd : ∀ ts st a r s, p1 ts st = .ok (a, r, s) → r.length < ts.length}
          {f : List α → ParsedBodyItem},
          LiftSpec p1 ne1 →
          (FunctionalSyntax.parseAtLeastTwo ctx p1 hd rem0 st1 >>= fun (xs, r1, s1) => .ok (f xs, r1, s1)) =
            .ok (v, rem, st1') →
          ∃ b1', st1'.iriBudget = some b1' ∧ b1' ≤ b1 ∧
            (b1 - b1' ≤ b2 → ∃ st2' b2',
              (FunctionalSyntax.skipAnnotations (ts ++ suf) >>= fun r0 =>
                FunctionalSyntax.parseAtLeastTwo ctx p1 hd r0 st2 >>= fun (xs, r1, s1) => .ok (f xs, r1, s1)) =
                .ok (v, rem ++ suf, st2') ∧
              ExpandStateSub st1' st2' ∧ st2'.iriBudget = some b2' ∧ b2' ≤ b2 ∧ b2 - b2' ≤ b1 - b1') := by
        intro α ctx ne1 p1 hd f hpl1 hp
        have hne : rem0 ≠ [] := by
          intro hnil; subst hnil; obtain ⟨⟨_, _, _⟩, h1, _⟩ := except_bind_ok hp
          unfold FunctionalSyntax.parseAtLeastTwo at h1
          obtain ⟨⟨_, _, _⟩, h2, _⟩ := except_bind_ok h1
          have := hd _ _ _ _ _ h2; simp at this
        exact hwith_rem0 (p := fun r0 st => FunctionalSyntax.parseAtLeastTwo ctx p1 hd r0 st >>= fun (xs, r1, s1) => .ok (f xs, r1, s1)) (lift_map_ok (parseAtLeastTwo_lift (ctx := ctx) (hdec := hd) hpl1) f) hp hne
      split at hbody
      · -- Declaration
        exact hdo_arg1 (ctx := "Declaration") (f := ParsedBodyItem.decl) parseEntity_lift (fun _ _ _ _ _ h => ref_parseEntity_len_lt h) hbody
      · -- AnnotationAssertion
        exact hdo_arg3 (ctx := "AnnotationAssertion") (f := (fun p s val => ParsedBodyItem.annot (.assertion p s val))) parseIRI_lift (parseAnnotationSubject_lift docId) (parseAnnotationValue_lift docId) (fun _ _ _ _ _ h => ref_parseIRI_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseAnnotationSubject_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseAnnotationValue_len_lt h) hbody
      · -- SubAnnotationPropertyOf
        exact hdo_arg2 (ctx := "SubAnnotationPropertyOf") (f := (fun a b => ParsedBodyItem.annot (.subProperty a b))) parseIRI_lift parseIRI_lift (fun _ _ _ _ _ h => ref_parseIRI_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseIRI_len_lt h) hbody
      · -- AnnotationPropertyDomain
        exact hdo_arg2 (ctx := "AnnotationPropertyDomain") (f := (fun a b => ParsedBodyItem.annot (.domain a b))) parseIRI_lift parseIRI_lift (fun _ _ _ _ _ h => ref_parseIRI_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseIRI_len_lt h) hbody
      · -- AnnotationPropertyRange
        exact hdo_arg2 (ctx := "AnnotationPropertyRange") (f := (fun a b => ParsedBodyItem.annot (.range a b))) parseIRI_lift parseIRI_lift (fun _ _ _ _ _ h => ref_parseIRI_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseIRI_len_lt h) hbody
      · -- SubClassOf
        exact hdo_arg2 (ctx := "SubClassOf") (f := (fun a b => ParsedBodyItem.logical (.subClassOf a b))) (parseClassExpr_lift docId) (parseClassExpr_lift docId) (fun _ _ _ _ _ h => ref_parseClassExpr_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseClassExpr_len_lt h) hbody
      · -- EquivalentClasses
        exact hdo_at2 (f := (fun cs => ParsedBodyItem.logical (.equivalentClasses cs))) (parseClassExpr_lift docId) hbody
      · -- DisjointClasses
        exact hdo_at2 (f := (fun cs => ParsedBodyItem.logical (.disjointClasses cs))) (parseClassExpr_lift docId) hbody
      · -- DisjointUnion
        have hrem0_ne : rem0 ≠ [] := by
          intro heq; subst heq; obtain ⟨⟨_, _, _⟩, h1, _⟩ := except_bind_ok hbody
          have := ref_parseIRI_len_lt h1; simp at this
        have hsa' := skipAnnotations_append (suf := suf) hsa hrem0_ne
        obtain ⟨⟨hd, rem1, st1a⟩, h1, hrest⟩ := except_bind_ok hbody
        obtain ⟨⟨cs, rem2, st1b⟩, h2, hret⟩ := except_bind_ok hrest
        injection hret with h'; injection h' with hv h''; injection h'' with hr hs
        subst hv; subst hr; subst hs
        obtain ⟨b1b, hb1b, hle1b, hgo⟩ :=
          lift_chain2 parseIRI_lift (parseAtLeastTwo_lift (parseClassExpr_lift docId)) (suf := suf)
            h1 h2 (fun h => by cases h) (fun h => by cases h) hb1 hsub hb2
        refine ⟨b1b, hb1b, hle1b, fun hbud => ?_⟩
        obtain ⟨st2a, st2b, b2b, h1', h2', hsub2b, hb2b, hle2b, hsp2b⟩ := hgo hbud
        exact ⟨st2b, b2b, by simp [bind, Except.bind, hsa', h1', h2'], hsub2b, hb2b, hle2b, hsp2b⟩
      · -- SubObjectPropertyOf
        by_cases hch : ∃ r1, rem0 = .keyword "ObjectPropertyChain" :: .lparen :: r1
        · obtain ⟨r1, rfl⟩ := hch
          have hsa' := skipAnnotations_append (suf := suf) hsa (by simp)
          obtain ⟨⟨rs, rem2, st1a⟩, h1, hrest⟩ := except_bind_ok hbody
          obtain ⟨⟨sup, rem3, st1b⟩, h2, hrest2⟩ := except_bind_ok hrest
          obtain ⟨rem4, hrp, hret⟩ := except_bind_ok hrest2
          injection hret with h'; injection h' with hv h''; injection h'' with hr hs
          subst hv; subst hr; subst hs
          have ⟨hrp', _⟩ := expectRParenTok_append (suf := suf) hrp
          obtain ⟨b1b, hb1b, hle1b, hgo⟩ :=
            lift_chain2 (parseAtLeastTwo_lift parseObjProp_lift) parseObjProp_lift (suf := suf)
              h1 h2 (fun h => by cases h) (fun h => by cases h) hb1 hsub hb2
          refine ⟨b1b, hb1b, hle1b, fun hbud => ?_⟩
          obtain ⟨st2a, st2b, b2b, h1', h2', hsub2b, hb2b, hle2b, hsp2b⟩ := hgo hbud
          refine ⟨st2b, b2b, ?_, hsub2b, hb2b, hle2b, hsp2b⟩
          simp only [bind, Except.bind, hsa', List.cons_append, h1', h2', hrp']
        · have hbody' : (FunctionalSyntax.parseObjProp rem0 st1 >>= fun (r, rem1, st1) =>
              FunctionalSyntax.parseObjProp rem1 st1 >>= fun (s, rem2, st2) =>
              expectRParenTok "SubObjectPropertyOf" rem2 >>= fun rem3 =>
              .ok (ParsedBodyItem.logical (.subObjectProperty r s), rem3, st2)) = .ok (v, rem, st1') := by
            cases rem0 with
            | nil => exact hbody
            | cons t0 r0 =>
              cases t0 with
              | keyword kw =>
                by_cases hkw : kw = "ObjectPropertyChain"
                · subst hkw
                  cases r0 with
                  | nil => cases hbody
                  | cons t1 r1 =>
                    cases t1 with
                    | lparen => exact False.elim (hch ⟨r1, rfl⟩)
                    | _ => cases hbody
                · cases r0 with
                  | nil => simp [hkw] at hbody; exact hbody
                  | cons t1 r1 => cases t1 <;> (simp [hkw] at hbody; exact hbody)
              | _ => exact hbody
          have hrem0_ne : rem0 ≠ [] := by
            intro hnil; subst hnil
            obtain ⟨⟨_, _, _⟩, h1, _⟩ := except_bind_ok hbody'
            have := ref_parseObjProp_len_lt h1; simp at this
          have hsa' := skipAnnotations_append (suf := suf) hsa hrem0_ne
          have hsub_lift : LiftSpec (fun r0 st => FunctionalSyntax.parseObjProp r0 st >>= fun (r, rem1, st1) =>
              FunctionalSyntax.parseObjProp rem1 st1 >>= fun (s, rem2, st2) =>
              expectRParenTok "SubObjectPropertyOf" rem2 >>= fun rem3 =>
              .ok (ParsedBodyItem.logical (.subObjectProperty r s), rem3, st2)) false :=
            lift_arg2_rp (ctx := "SubObjectPropertyOf")
              parseObjProp_lift parseObjProp_lift (fun r s => ParsedBodyItem.logical (.subObjectProperty r s))
              (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseObjProp_len_lt h)
          obtain ⟨b1', hb1', hle1', hgo⟩ := hsub_lift (suf := suf) hbody' (fun h => by cases h) hb1 hsub hb2
          refine ⟨b1', hb1', hle1', fun hbud => ?_⟩
          obtain ⟨st2', b2', hp', hsub2', hb2', hle2', hsp2'⟩ := hgo hbud
          refine ⟨st2', b2', ?_, hsub2', hb2', hle2', hsp2'⟩
          simp only [bind, Except.bind, hsa']
          split
          · rename_i r1 heq
            cases rem0 with
            | nil => exact False.elim (hrem0_ne rfl)
            | cons t0 r0 =>
              simp only [List.cons_append] at heq
              injection heq with ht0 _
              subst ht0
              obtain ⟨⟨_, _, _⟩, h1, _⟩ := except_bind_ok hbody'
              simp [FunctionalSyntax.parseObjProp, FunctionalSyntax.parseIRI, bind, Except.bind] at h1
          · rename_i tail heq
            cases rem0 with
            | nil => exact False.elim (hrem0_ne rfl)
            | cons t0 r0 =>
              simp only [List.cons_append] at heq
              injection heq with ht0 _
              subst ht0
              obtain ⟨⟨_, _, _⟩, h1, _⟩ := except_bind_ok hbody'
              simp [FunctionalSyntax.parseObjProp, FunctionalSyntax.parseIRI, bind, Except.bind] at h1
          · exact hp'
      · -- EquivalentObjectProperties
        exact hdo_at2 (f := (fun rs => ParsedBodyItem.logical (.equivalentObjectProperties rs))) parseObjProp_lift hbody
      · -- DisjointObjectProperties
        exact hdo_at2 (f := (fun rs => ParsedBodyItem.logical (.disjointObjectProperties rs))) parseObjProp_lift hbody
      · -- InverseObjectProperties
        exact hdo_arg2 (ctx := "InverseObjectProperties") (f := (fun r s => ParsedBodyItem.logical (.inverseObjectProperties r s))) parseObjProp_lift parseObjProp_lift (fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) hbody
      · -- ObjectPropertyDomain
        exact hdo_arg2 (ctx := "ObjectPropertyDomain") (f := (fun r c => ParsedBodyItem.logical (.objectPropertyDomain r c))) parseObjProp_lift (parseClassExpr_lift docId) (fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseClassExpr_len_lt h) hbody
      · -- ObjectPropertyRange
        exact hdo_arg2 (ctx := "ObjectPropertyRange") (f := (fun r c => ParsedBodyItem.logical (.objectPropertyRange r c))) parseObjProp_lift (parseClassExpr_lift docId) (fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseClassExpr_len_lt h) hbody
      · -- FunctionalObjectProperty
        exact hdo_arg1 (ctx := "FunctionalObjectProperty") (f := (fun r => ParsedBodyItem.logical (.functionalObjectProperty r))) parseObjProp_lift (fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) hbody
      · -- InverseFunctionalObjectProperty
        exact hdo_arg1 (ctx := "InverseFunctionalObjectProperty") (f := (fun r => ParsedBodyItem.logical (.inverseFunctionalObjectProperty r))) parseObjProp_lift (fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) hbody
      · -- ReflexiveObjectProperty
        exact hdo_arg1 (ctx := "ReflexiveObjectProperty") (f := (fun r => ParsedBodyItem.logical (.reflexiveObjectProperty r))) parseObjProp_lift (fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) hbody
      · -- IrreflexiveObjectProperty
        exact hdo_arg1 (ctx := "IrreflexiveObjectProperty") (f := (fun r => ParsedBodyItem.logical (.irreflexiveObjectProperty r))) parseObjProp_lift (fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) hbody
      · -- SymmetricObjectProperty
        exact hdo_arg1 (ctx := "SymmetricObjectProperty") (f := (fun r => ParsedBodyItem.logical (.symmetricObjectProperty r))) parseObjProp_lift (fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) hbody
      · -- AsymmetricObjectProperty
        exact hdo_arg1 (ctx := "AsymmetricObjectProperty") (f := (fun r => ParsedBodyItem.logical (.asymmetricObjectProperty r))) parseObjProp_lift (fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) hbody
      · -- TransitiveObjectProperty
        exact hdo_arg1 (ctx := "TransitiveObjectProperty") (f := (fun r => ParsedBodyItem.logical (.transitiveObjectProperty r))) parseObjProp_lift (fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) hbody
      · -- SubDataPropertyOf
        exact hdo_arg2 (ctx := "SubDataPropertyOf") (f := (fun r s => ParsedBodyItem.logical (.subDataProperty r s))) parseIRI_lift parseIRI_lift (fun _ _ _ _ _ h => ref_parseIRI_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseIRI_len_lt h) hbody
      · -- EquivalentDataProperties
        exact hdo_at2 (f := (fun ds => ParsedBodyItem.logical (.equivalentDataProperties ds))) parseIRI_lift hbody
      · -- DisjointDataProperties
        exact hdo_at2 (f := (fun ds => ParsedBodyItem.logical (.disjointDataProperties ds))) parseIRI_lift hbody
      · -- DataPropertyDomain
        exact hdo_arg2 (ctx := "DataPropertyDomain") (f := (fun dp c => ParsedBodyItem.logical (.dataPropertyDomain dp c))) parseIRI_lift (parseClassExpr_lift docId) (fun _ _ _ _ _ h => ref_parseIRI_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseClassExpr_len_lt h) hbody
      · -- DataPropertyRange
        exact hdo_arg2 (ctx := "DataPropertyRange") (f := (fun dp d => ParsedBodyItem.logical (.dataPropertyRange dp d))) parseIRI_lift parseDataRange_lift (fun _ _ _ _ _ h => ref_parseIRI_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseDataRange_len_lt h) hbody
      · -- FunctionalDataProperty
        exact hdo_arg1 (ctx := "FunctionalDataProperty") (f := (fun dp => ParsedBodyItem.logical (.functionalDataProperty dp))) parseIRI_lift (fun _ _ _ _ _ h => ref_parseIRI_len_lt h) hbody
      · -- DatatypeDefinition
        exact hdo_arg2 (ctx := "DatatypeDefinition") (f := (fun dt d => ParsedBodyItem.logical (.datatypeDefinition dt d))) parseIRI_lift parseDataRange_lift (fun _ _ _ _ _ h => ref_parseIRI_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseDataRange_len_lt h) hbody
      · -- HasKey
        obtain ⟨⟨c, rem1, st1a⟩, hc, hrest⟩ := except_bind_ok hbody
        have hrem0_ne : rem0 ≠ [] := by intro hnil; subst hnil; have := ref_parseClassExpr_len_lt hc; simp at this
        have hsa' := skipAnnotations_append (suf := suf) hsa hrem0_ne
        cases rem1 with
        | nil => cases hrest
        | cons t1 rem2 =>
          cases t1 with
          | lparen =>
            obtain ⟨⟨os, rem3, st1b⟩, hos, hrest2⟩ := except_bind_ok hrest
            cases rem3 with
            | nil => cases hrest2
            | cons t2 rem4 =>
              cases t2 with
              | lparen =>
                obtain ⟨⟨ds, rem5, st1c⟩, hds, hrest3⟩ := except_bind_ok hrest2
                obtain ⟨rem6, hrp, hret⟩ := except_bind_ok hrest3
                injection hret with h'; injection h' with hv h''; injection h'' with hr hs
                subst hv; subst hr; subst hs
                have ⟨hrp', _⟩ := expectRParenTok_append (suf := suf) hrp
                have hce_lift : LiftSpec (FunctionalSyntax.parseClassExpr docId) false := parseClassExpr_lift docId
                have hos_lift : LiftSpec (FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseObjProp
                    (fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) []) false :=
                  parseManyUntilRParen_lift parseObjProp_lift [] (hdec := fun _ _ _ _ _ h => ref_parseObjProp_len_lt h)
                have hds_lift : LiftSpec (FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseIRI
                    (fun _ _ _ _ _ h => ref_parseIRI_len_lt h) []) false :=
                  parseManyUntilRParen_lift parseIRI_lift [] (hdec := fun _ _ _ _ _ h => ref_parseIRI_len_lt h)
                have hlp_os : LiftSpec (fun x s => match x with | .lparen :: r => FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseObjProp (fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) [] r s | _ => .error "") false := by
                  intro x r0 su s1 s1' s2' val' b1' b2' hx _ hb1' hsub' hb2'
                  cases x with
                  | nil => cases hx
                  | cons tx rx =>
                    cases tx with
                    | lparen => exact hos_lift (suf := su) hx (fun h => by cases h) hb1' hsub' hb2'
                    | _ => cases hx
                have hlp_ds : LiftSpec (fun x s => match x with | .lparen :: r => FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseIRI (fun _ _ _ _ _ h => ref_parseIRI_len_lt h) [] r s | _ => .error "") false := by
                  intro x r0 su s1 s1' s2' val' b1' b2' hx _ hb1' hsub' hb2'
                  cases x with
                  | nil => cases hx
                  | cons tx rx =>
                    cases tx with
                    | lparen => exact hds_lift (suf := su) hx (fun h => by cases h) hb1' hsub' hb2'
                    | _ => cases hx
                let p2 : List Token → ExpandState → Except String (List ObjectProperty × List Token × ExpandState) :=
                  fun x s => match x with
                    | .lparen :: r => FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseObjProp
                        (fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) [] r s
                    | _ => .error ""
                let p3 : List Token → ExpandState → Except String (List IRI × List Token × ExpandState) :=
                  fun x s => match x with
                    | .lparen :: r => FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseIRI
                        (fun _ _ _ _ _ h => ref_parseIRI_len_lt h) [] r s
                    | _ => .error ""
                obtain ⟨b1c, hb1c, hle1c, hgo⟩ :=
                  lift_chain3 (p2 := p2) (p3 := p3) hce_lift hlp_os hlp_ds (suf := suf) hc hos hds
                    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hb1 hsub hb2
                refine ⟨b1c, hb1c, hle1c, fun hbud => ?_⟩
                obtain ⟨st2a, st2b, st2c, b2c, hc', hos', hds', hsub2c, hb2c, hle2c, hsp2c⟩ := hgo hbud
                refine ⟨st2c, b2c, ?_, hsub2c, hb2c, hle2c, hsp2c⟩
                simp only [List.cons_append, p2, p3] at hos' hds'
                simp only [bind, Except.bind, hsa', hc', List.cons_append, hos', hds', hrp']
              | _ => cases hrest2
          | _ => cases hrest
      · -- SameIndividual
        exact hdo_at2 (f := (fun inds => ParsedBodyItem.logical (.sameIndividuals inds))) (parseIndividual_lift docId) hbody
      · -- DifferentIndividuals
        exact hdo_at2 (f := (fun inds => ParsedBodyItem.logical (.differentIndividuals inds))) (parseIndividual_lift docId) hbody
      · -- ClassAssertion
        exact hdo_arg2 (ctx := "ClassAssertion") (f := (fun c a => ParsedBodyItem.logical (.classAssertion c a))) (parseClassExpr_lift docId) (parseIndividual_lift docId) (fun _ _ _ _ _ h => ref_parseClassExpr_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseIndividual_len_lt h) hbody
      · -- ObjectPropertyAssertion
        exact hdo_arg3 (ctx := "ObjectPropertyAssertion") (f := (fun r a b => ParsedBodyItem.logical (.objectAssertion r a b))) parseObjProp_lift (parseIndividual_lift docId) (parseIndividual_lift docId) (fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseIndividual_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseIndividual_len_lt h) hbody
      · -- NegativeObjectPropertyAssertion
        exact hdo_arg3 (ctx := "NegativeObjectPropertyAssertion") (f := (fun r a b => ParsedBodyItem.logical (.negativeObjectAssertion r a b))) parseObjProp_lift (parseIndividual_lift docId) (parseIndividual_lift docId) (fun _ _ _ _ _ h => ref_parseObjProp_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseIndividual_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseIndividual_len_lt h) hbody
      · -- DataPropertyAssertion
        exact hdo_arg3 (ctx := "DataPropertyAssertion") (f := (fun dp a l => ParsedBodyItem.logical (.dataAssertion dp a l))) parseIRI_lift (parseIndividual_lift docId) parseLiteral_lift (fun _ _ _ _ _ h => ref_parseIRI_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseIndividual_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseLiteral_len_lt h) hbody
      · -- NegativeDataPropertyAssertion
        exact hdo_arg3 (ctx := "NegativeDataPropertyAssertion") (f := (fun dp a l => ParsedBodyItem.logical (.negativeDataAssertion dp a l))) parseIRI_lift (parseIndividual_lift docId) parseLiteral_lift (fun _ _ _ _ _ h => ref_parseIRI_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseIndividual_len_lt h) (nonempty_of_len_lt fun _ _ _ _ _ h => ref_parseLiteral_len_lt h) hbody
      · cases hbody
theorem parseBodyItem_lift (docId : String) : LiftSpec (FunctionalSyntax.parseBodyItem docId) false := by
  intro ts rem suf st1 st1' st2 v b1 b2 h _ hb1 hsub hb2
  cases ts with
  | nil => simp [FunctionalSyntax.parseBodyItem] at h
  | cons t1 r1 =>
    cases t1 with
    | keyword k =>
      by_cases hann : k = "Annotation"
      · subst hann
        simp only [FunctionalSyntax.parseBodyItem, List.cons_append] at h ⊢
        obtain ⟨rem1, hsb, hret⟩ := except_bind_ok h
        injection hret with h'; injection h' with hv h''; injection h'' with hr hs
        subst hv; subst hr; subst hs
        have hsb' := skipBalanced_append (suf := suf) hsb
        exact ⟨b1, hb1, Nat.le_refl _, fun _ => ⟨st2, b2, by simp [bind, Except.bind, hsb'], hsub, hb2, Nat.le_refl _, by omega⟩⟩
      · cases r1 with
        | nil => simp [FunctionalSyntax.parseBodyItem] at h
        | cons t2 r2 =>
          cases t2 with
          | lparen =>
            simp only [FunctionalSyntax.parseBodyItem, List.cons_append] at h ⊢
            exact parseBodyItemParen_lift docId k (suf := suf) h (fun h => by cases h) hb1 hsub hb2
          | _ => simp [FunctionalSyntax.parseBodyItem] at h
    | _ => simp [FunctionalSyntax.parseBodyItem] at h

/-! ### 6. `RefBodyItems` Chunk Relation & Composition -/

/-- Exact sequence of top-level body items parsed from a chunk token list `ts` starting at `st`,
    ending at `st'` with forward-order output lists `(imps, decls, annots, axioms, rules)`. -/
private def pushImp (item : ParsedBodyItem) (xs : List IRI) : List IRI :=
  match item with | .imp i => i :: xs | _ => xs

private def pushDecl (item : ParsedBodyItem) (xs : List EntityDecl) : List EntityDecl :=
  match item with | .decl d => d :: xs | _ => xs

private def pushAnnot (item : ParsedBodyItem) (xs : List AnnotationAxiom) : List AnnotationAxiom :=
  match item with | .annot a => a :: xs | _ => xs

private def pushAxiom (item : ParsedBodyItem) (xs : List Axiom) : List Axiom :=
  match item with | .logical ax => ax :: xs | _ => xs

private def pushRule (item : ParsedBodyItem) (xs : List SWRL.SWRLRule) : List SWRL.SWRLRule :=
  match item with | .rule r => r :: xs | _ => xs

inductive RefBodyItems (docId : String) :
    List Token → ExpandState →
    List IRI → List EntityDecl → List AnnotationAxiom → List Axiom → List SWRL.SWRLRule →
    ExpandState → Prop where
  | nil (st : ExpandState) :
      RefBodyItems docId [] st [] [] [] [] [] st
  | cons {ts rem : List Token} {st st1 st2 : ExpandState} {item : ParsedBodyItem}
      {imps : List IRI} {decls : List EntityDecl} {annots : List AnnotationAxiom}
      {axioms : List Axiom} {rules : List SWRL.SWRLRule}
      (hne : ∀ r, ts ≠ .rparen :: r)
      (hitem : FunctionalSyntax.parseBodyItem docId ts st = .ok (item, rem, st1))
      (hrest : RefBodyItems docId rem st1 imps decls annots axioms rules st2) :
      RefBodyItems docId ts st
        (pushImp item imps) (pushDecl item decls) (pushAnnot item annots)
        (pushAxiom item axioms) (pushRule item rules) st2

theorem RefBodyItems.lift {docId : String} {ts : List Token} {st1 st1' st2 : ExpandState}
    {imps : List IRI} {decls : List EntityDecl} {annots : List AnnotationAxiom}
    {axioms : List Axiom} {rules : List SWRL.SWRLRule} {b1 b2 : Nat}
    (h : RefBodyItems docId ts st1 imps decls annots axioms rules st1')
    (hb1 : st1.iriBudget = some b1) (hsub : ExpandStateSub st1 st2) (hb2 : st2.iriBudget = some b2) :
    ∃ b1', st1'.iriBudget = some b1' ∧ b1' ≤ b1 ∧
      (b1 - b1' ≤ b2 → ∃ st2' b2',
        RefBodyItems docId ts st2 imps decls annots axioms rules st2' ∧
        ExpandStateSub st1' st2' ∧ st2'.iriBudget = some b2' ∧ b2' ≤ b2 ∧ b2 - b2' ≤ b1 - b1') := by
  induction h generalizing st2 b1 b2 with
  | nil st =>
    exact ⟨b1, hb1, Nat.le_refl _, fun _ => ⟨st2, b2, .nil st2, hsub, hb2, Nat.le_refl _, by omega⟩⟩
  | @cons ts rem st st1a st1b item imps decls annots axioms rules hne hitem hrest ih =>
    obtain ⟨b1a, hb1a, hle1a, hgo1⟩ :=
      parseBodyItem_lift docId (suf := []) hitem (fun h => by cases h) hb1 hsub hb2
    have hsub_big := hsub.withBudget (some b1)
    obtain ⟨b1a', hb1a', _, hgo1_big⟩ :=
      parseBodyItem_lift docId (suf := []) hitem (fun h => by cases h) hb1 hsub_big (b2 := b1) rfl
    have hbeq_a : b1a' = b1a := Option.some.inj (hb1a'.symm.trans hb1a)
    rw [hbeq_a] at hgo1_big
    obtain ⟨st2a_big, b2a_big, _, hsub_a_big, hb2a_big, _, _⟩ := hgo1_big (by omega)
    obtain ⟨b1b, hb1b, hle1b, _⟩ := ih hb1a hsub_a_big hb2a_big
    refine ⟨b1b, hb1b, by omega, fun hbud => ?_⟩
    obtain ⟨st2a, b2a, hitem2, hsub2a, hb2a, hle2a, hsp2a⟩ := hgo1 (by omega)
    obtain ⟨b1b', hb1b', _, hgo2⟩ := ih hb1a hsub2a hb2a
    have hbeq : b1b' = b1b := Option.some.inj (hb1b'.symm.trans hb1b)
    rw [hbeq] at hgo2
    have hbud2 : b1a - b1b ≤ b2a := by clear hitem hrest ih hgo1 hgo1_big hgo2; omega
    obtain ⟨st2b, b2b, hrest2, hsub2b, hb2b, hle2b, hsp2b⟩ := hgo2 hbud2
    have hle_tot : b2b ≤ b2 := Nat.le_trans hle2b hle2a
    have hsp_tot : b2 - b2b ≤ b1 - b1b := by clear hitem hrest ih hgo1 hgo1_big hgo2; omega
    rw [List.append_nil, List.append_nil] at hitem2
    exact ⟨st2b, b2b, .cons hne hitem2 hrest2, hsub2b, hb2b, hle_tot, hsp_tot⟩

private theorem parseBodyItems_step {docId : String} {ts : List Token} {st : ExpandState}
    {imps : List IRI} {decls : List EntityDecl} {annots : List AnnotationAxiom}
    {axioms : List Axiom} {rules : List SWRL.SWRLRule}
    (hne : ∀ r, ts ≠ .rparen :: r)
    {item : ParsedBodyItem} {rem : List Token} {st1 : ExpandState}
    (hitem : FunctionalSyntax.parseBodyItem docId ts st = .ok (item, rem, st1)) :
    FunctionalSyntax.parseBodyItems docId ts st imps decls annots axioms rules =
      match item with
      | .imp iri => FunctionalSyntax.parseBodyItems docId rem st1 (iri :: imps) decls annots axioms rules
      | .ontAnnot => FunctionalSyntax.parseBodyItems docId rem st1 imps decls annots axioms rules
      | .decl d => FunctionalSyntax.parseBodyItems docId rem st1 imps (d :: decls) annots axioms rules
      | .annot a => FunctionalSyntax.parseBodyItems docId rem st1 imps decls (a :: annots) axioms rules
      | .logical ax => FunctionalSyntax.parseBodyItems docId rem st1 imps decls annots (ax :: axioms) rules
      | .rule r => FunctionalSyntax.parseBodyItems docId rem st1 imps decls annots axioms (r :: rules) := by
  cases ts with
  | nil => simp [FunctionalSyntax.parseBodyItem] at hitem
  | cons t r =>
    rw [FunctionalSyntax.parseBodyItems]
    · split
      · rename_i _ h; rw [hitem] at h; cases h
      · rename_i item' rem' st1' h; rw [hitem] at h
        injection h with h1; injection h1 with h2 h3; injection h3 with h4 h5
        subst h2; subst h4; subst h5; cases item <;> rfl
    · intro r' heq; exact hne r' heq

theorem RefBodyItems.budget_le {docId : String} {ts : List Token} {st1 st1' : ExpandState}
    {imps : List IRI} {decls : List EntityDecl} {annots : List AnnotationAxiom}
    {axioms : List Axiom} {rules : List SWRL.SWRLRule} {b1 : Nat}
    (h : RefBodyItems docId ts st1 imps decls annots axioms rules st1')
    (hb1 : st1.iriBudget = some b1) (hsub : ExpandStateSub st1 st1) :
    ∃ b1', st1'.iriBudget = some b1' ∧ b1' ≤ b1 := by
  obtain ⟨b1', hb1', hle, _⟩ := h.lift hb1 hsub hb1
  exact ⟨b1', hb1', hle⟩

theorem RefBodyItems.to_parseBodyItems {docId : String} {ts suf : List Token}
    {st1 st1' st2 : ExpandState}
    {imps : List IRI} {decls : List EntityDecl} {annots : List AnnotationAxiom}
    {axioms : List Axiom} {rules : List SWRL.SWRLRule}
    {impsAcc : List IRI} {declsAcc : List EntityDecl} {annotsAcc : List AnnotationAxiom}
    {axiomsAcc : List Axiom} {rulesAcc : List SWRL.SWRLRule} {b1 b1' b2 : Nat}
    (h : RefBodyItems docId ts st1 imps decls annots axioms rules st1')
    (hb1 : st1.iriBudget = some b1) (hb1' : st1'.iriBudget = some b1')
    (hsub : ExpandStateSub st1 st2) (hb2 : st2.iriBudget = some b2)
    (hbud : b1 - b1' ≤ b2) :
    ∃ st2' b2',
      ExpandStateSub st1' st2' ∧ st2'.iriBudget = some b2' ∧ b2' ≤ b2 ∧ b2 - b2' ≤ b1 - b1' ∧
      FunctionalSyntax.parseBodyItems docId (ts ++ suf) st2 impsAcc declsAcc annotsAcc axiomsAcc rulesAcc =
        FunctionalSyntax.parseBodyItems docId suf st2'
          (imps.reverse ++ impsAcc) (decls.reverse ++ declsAcc) (annots.reverse ++ annotsAcc)
          (axioms.reverse ++ axiomsAcc) (rules.reverse ++ rulesAcc) := by
  induction h generalizing st2 b1 b2 impsAcc declsAcc annotsAcc axiomsAcc rulesAcc with
  | nil st =>
    have hbeq : b1' = b1 := Option.some.inj (hb1'.symm.trans hb1)
    subst hbeq
    exact ⟨st2, b2, hsub, hb2, Nat.le_refl _, by omega, by simp⟩
  | @cons ts rem st st1a st1b item imps decls annots axioms rules hne hitem hrest ih =>
    obtain ⟨b1a, hb1a, hle1a, hgo1⟩ :=
      parseBodyItem_lift docId (suf := suf) hitem (fun h => by cases h) hb1 hsub hb2
    have hsub_big := hsub.withBudget (some b1)
    obtain ⟨b1a', hb1a', _, hgo1_big⟩ :=
      parseBodyItem_lift docId (suf := []) hitem (fun h => by cases h) hb1 hsub_big (b2 := b1) rfl
    have hbeq_a : b1a' = b1a := Option.some.inj (hb1a'.symm.trans hb1a)
    rw [hbeq_a] at hgo1_big
    obtain ⟨st2a_big, b2a_big, _, hsub_a_big, hb2a_big, _, _⟩ := hgo1_big (by omega)
    obtain ⟨b1b, hb1b, hle1b, _⟩ := hrest.lift hb1a hsub_a_big hb2a_big
    have hbeq : b1b = b1' := Option.some.inj (hb1b.symm.trans hb1')
    rw [hbeq] at hle1b
    have hbud1 : b1 - b1a ≤ b2 := by clear hitem hrest ih hgo1 hgo1_big; omega
    obtain ⟨st2a, b2a, hitem2, hsub2a, hb2a, hle2a, hsp2a⟩ := hgo1 hbud1
    have hbud2 : b1a - b1' ≤ b2a := by clear hitem hrest ih hgo1 hgo1_big; omega
    have hne_app : ∀ r, ts ++ suf ≠ .rparen :: r := by
      intro r heq
      cases ts with
      | nil => simp [FunctionalSyntax.parseBodyItem] at hitem
      | cons t0 r0 =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, _⟩; exact hne r0 rfl
    have hstep := parseBodyItems_step (imps := impsAcc) (decls := declsAcc)
      (annots := annotsAcc) (axioms := axiomsAcc) (rules := rulesAcc) hne_app hitem2
    cases item with
    | imp i =>
      obtain ⟨st2', b2', hsub', hb2', hle2', hsp2', heq_bi⟩ :=
        ih (impsAcc := i :: impsAcc) (declsAcc := declsAcc) (annotsAcc := annotsAcc)
           (axiomsAcc := axiomsAcc) (rulesAcc := rulesAcc) hb1a hb1' hsub2a hb2a hbud2
      have hle_t : b2' ≤ b2 := Nat.le_trans hle2' hle2a
      have hsp_t : b2 - b2' ≤ b1 - b1' := by clear hitem hrest ih hgo1 hgo1_big hstep heq_bi; omega
      refine ⟨st2', b2', hsub', hb2', hle_t, hsp_t, ?_⟩
      rw [hstep]; dsimp only; rw [heq_bi]; simp [pushImp, pushDecl, pushAnnot, pushAxiom, pushRule, List.reverse_cons, List.append_assoc]
    | ontAnnot =>
      obtain ⟨st2', b2', hsub', hb2', hle2', hsp2', heq_bi⟩ :=
        ih (impsAcc := impsAcc) (declsAcc := declsAcc) (annotsAcc := annotsAcc)
           (axiomsAcc := axiomsAcc) (rulesAcc := rulesAcc) hb1a hb1' hsub2a hb2a hbud2
      have hle_t : b2' ≤ b2 := Nat.le_trans hle2' hle2a
      have hsp_t : b2 - b2' ≤ b1 - b1' := by clear hitem hrest ih hgo1 hgo1_big hstep heq_bi; omega
      exact ⟨st2', b2', hsub', hb2', hle_t, hsp_t, by rw [hstep]; dsimp only; rw [heq_bi]; rfl⟩
    | decl d =>
      obtain ⟨st2', b2', hsub', hb2', hle2', hsp2', heq_bi⟩ :=
        ih (impsAcc := impsAcc) (declsAcc := d :: declsAcc) (annotsAcc := annotsAcc)
           (axiomsAcc := axiomsAcc) (rulesAcc := rulesAcc) hb1a hb1' hsub2a hb2a hbud2
      have hle_t : b2' ≤ b2 := Nat.le_trans hle2' hle2a
      have hsp_t : b2 - b2' ≤ b1 - b1' := by clear hitem hrest ih hgo1 hgo1_big hstep heq_bi; omega
      refine ⟨st2', b2', hsub', hb2', hle_t, hsp_t, ?_⟩
      rw [hstep]; dsimp only; rw [heq_bi]; simp [pushImp, pushDecl, pushAnnot, pushAxiom, pushRule, List.reverse_cons, List.append_assoc]
    | annot a =>
      obtain ⟨st2', b2', hsub', hb2', hle2', hsp2', heq_bi⟩ :=
        ih (impsAcc := impsAcc) (declsAcc := declsAcc) (annotsAcc := a :: annotsAcc)
           (axiomsAcc := axiomsAcc) (rulesAcc := rulesAcc) hb1a hb1' hsub2a hb2a hbud2
      have hle_t : b2' ≤ b2 := Nat.le_trans hle2' hle2a
      have hsp_t : b2 - b2' ≤ b1 - b1' := by clear hitem hrest ih hgo1 hgo1_big hstep heq_bi; omega
      refine ⟨st2', b2', hsub', hb2', hle_t, hsp_t, ?_⟩
      rw [hstep]; dsimp only; rw [heq_bi]; simp [pushImp, pushDecl, pushAnnot, pushAxiom, pushRule, List.reverse_cons, List.append_assoc]
    | logical ax =>
      obtain ⟨st2', b2', hsub', hb2', hle2', hsp2', heq_bi⟩ :=
        ih (impsAcc := impsAcc) (declsAcc := declsAcc) (annotsAcc := annotsAcc)
           (axiomsAcc := ax :: axiomsAcc) (rulesAcc := rulesAcc) hb1a hb1' hsub2a hb2a hbud2
      have hle_t : b2' ≤ b2 := Nat.le_trans hle2' hle2a
      have hsp_t : b2 - b2' ≤ b1 - b1' := by clear hitem hrest ih hgo1 hgo1_big hstep heq_bi; omega
      refine ⟨st2', b2', hsub', hb2', hle_t, hsp_t, ?_⟩
      rw [hstep]; dsimp only; rw [heq_bi]; simp [pushImp, pushDecl, pushAnnot, pushAxiom, pushRule, List.reverse_cons, List.append_assoc]
    | rule r =>
      obtain ⟨st2', b2', hsub', hb2', hle2', hsp2', heq_bi⟩ :=
        ih (impsAcc := impsAcc) (declsAcc := declsAcc) (annotsAcc := annotsAcc)
           (axiomsAcc := axiomsAcc) (rulesAcc := r :: rulesAcc) hb1a hb1' hsub2a hb2a hbud2
      have hle_t : b2' ≤ b2 := Nat.le_trans hle2' hle2a
      have hsp_t : b2 - b2' ≤ b1 - b1' := by clear hitem hrest ih hgo1 hgo1_big hstep heq_bi; omega
      refine ⟨st2', b2', hsub', hb2', hle_t, hsp_t, ?_⟩
      rw [hstep]; dsimp only; rw [heq_bi]; simp [pushImp, pushDecl, pushAnnot, pushAxiom, pushRule, List.reverse_cons, List.append_assoc]

/-! ### 7. `ExpandStateWF` and `ExpandStateSub` After `refParseHeader` -/

/-- Well-formedness of a single reference `ExpandState`. -/
structure ExpandStateWF (st : ExpandState) : Prop where
  prefixIdx_wf : ∀ k, st.prefixIndex.get? k = st.prefixes.lookup k
  valid_expanded : ∀ pfx loc base iri,
    st.lookupPrefix pfx = some base →
    st.expanded.get? (pfx ++ ":" ++ loc) = some iri →
    iri = base ++ loc
  no_colon : ∀ kv ∈ st.prefixes, ':' ∉ kv.1.toList

private theorem findSomeRev?_append_singleton {α β : Type} (f : α → Option β)
    (l : List α) (a : α) :
    (l ++ [a]).findSomeRev? f = (f a).or (l.findSomeRev? f) := by
  induction l with
  | nil => simp [List.findSomeRev?]
  | cons x xs ih =>
    simp only [List.cons_append, List.findSomeRev?, ih]
    cases f a <;> cases List.findSomeRev? f xs <;> rfl

private theorem findSomeRev?_reverse' {α β : Type} (f : α → Option β) (l : List α) :
    l.reverse.findSomeRev? f = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.reverse_cons, findSomeRev?_append_singleton, ih, List.findSome?_cons]
    cases f a <;> rfl

theorem expandStateWF_ofPrefixes {pm : PrefixMap} (hnc : ∀ kv ∈ pm, ':' ∉ kv.1.toList)
    (budget : Option Nat) : ExpandStateWF (ExpandState.ofPrefixes pm budget) := by
  refine ⟨fun k => ?_, fun _ _ _ _ _ h => by simp [ExpandState.ofPrefixes] at h, hnc⟩
  simp only [ExpandState.ofPrefixes]
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.ofList_eq_insertMany_empty,
    Std.HashMap.getElem?_insertMany_list]
  simp only [Std.HashMap.getElem?_empty, Option.or_none, findSomeRev?_reverse']
  clear hnc
  induction pm with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨p, v⟩ := kv
    simp only [List.findSome?_cons, List.lookup_cons]
    by_cases hp : p = k
    · subst hp; simp
    · have h1 : (p == k) = false := beq_eq_false_iff_ne.mpr hp
      have h2 : (k == p) = false := beq_eq_false_iff_ne.mpr (Ne.symm hp)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem expandStateSub_of_wf {st : ExpandState} (hwf : ExpandStateWF st) (budget : Option Nat) :
    ExpandStateSub (ExpandState.ofPrefixes st.prefixes budget) st :=
  ⟨rfl,
   (expandStateWF_ofPrefixes hwf.no_colon budget).prefixIdx_wf,
   hwf.prefixIdx_wf,
   fun _ _ h => by simp [ExpandState.ofPrefixes] at h,
   hwf.valid_expanded,
   hwf.no_colon⟩

private theorem expandStateWF_addPrefix {st : ExpandState} (hwf : ExpandStateWF st)
    {pfx iri : String} (hnc : ':' ∉ pfx.toList) :
    ExpandStateWF (st.addPrefix pfx iri) := by
  refine ⟨fun k => ?_, fun _ _ _ _ _ h => by simp [ExpandState.addPrefix] at h, ?_⟩
  · simp only [ExpandState.addPrefix, List.lookup, Std.HashMap.get?_insert]
    by_cases hkeq : (pfx == k) = true
    · have heq := beq_iff_eq.mp hkeq; subst heq; simp
    · have hne : (k == pfx) = false := by
        cases h2 : (k == pfx) with
        | false => rfl
        | true => rw [beq_iff_eq.mp h2] at hkeq; simp at hkeq
      simp only [Bool.eq_false_iff.mpr hkeq, hne]; exact hwf.prefixIdx_wf k
  · intro kv hmem
    simp only [ExpandState.addPrefix, List.mem_cons] at hmem
    rcases hmem with rfl | htl
    · exact hnc
    · exact hwf.no_colon kv htl

private theorem expandStateWF_expandIRI {pfx loc : String} {st st' : ExpandState} {iri : IRI}
    (hwf : ExpandStateWF st) (h : FunctionalSyntax.expandIRI pfx loc st = .ok (iri, st')) :
    ExpandStateWF st' := by
  unfold FunctionalSyntax.expandIRI at h; dsimp only at h
  cases hg : st.expanded.get? (pfx ++ ":" ++ loc) with
  | some v =>
    rw [hg] at h; dsimp only at h; injection h with h1; injection h1 with _ hs; subst hs; exact hwf
  | none =>
    rw [hg] at h; dsimp only at h
    cases hl : st.lookupPrefix pfx with
    | none => rw [hl] at h; cases h
    | some base =>
      rw [hl] at h; dsimp only at h
      have hnc_pfx : ':' ∉ pfx.toList := by
        rw [lookupPrefix_eq_lookup hwf.prefixIdx_wf] at hl
        exact hwf.no_colon _ (lookup_mem_prefixes hl)
      have hve : ∀ pfx' loc' base' iri',
          st.lookupPrefix pfx' = some base' →
          (st.expanded.insert (pfx ++ ":" ++ loc) (base ++ loc)).get? (pfx' ++ ":" ++ loc') = some iri' →
          iri' = base' ++ loc' := by
        intro pfx' loc' base' iri' hl' hg'
        rw [Std.HashMap.get?_insert] at hg'
        by_cases hkeq : (pfx ++ ":" ++ loc == pfx' ++ ":" ++ loc') = true
        · simp only [hkeq, ↓reduceIte, Option.some.injEq] at hg'
          have hnc' : ':' ∉ pfx'.toList := by
            rw [lookupPrefix_eq_lookup hwf.prefixIdx_wf] at hl'
            exact hwf.no_colon _ (lookup_mem_prefixes hl')
          have ⟨hp, hloc⟩ := split_colon_eq hnc_pfx hnc' (beq_iff_eq.mp hkeq)
          subst hp; subst hloc
          have hbeq : base' = base := by
            have : some base' = some base := by rw [← hl', ← hl]
            injection this
          subst hbeq; exact hg'.symm
        · simp only [Bool.eq_false_iff.mpr hkeq] at hg'
          exact hwf.valid_expanded pfx' loc' base' iri' hl' hg'
      cases hb : st.iriBudget with
      | none =>
        rw [hb] at h; injection h with h1; injection h1 with _ hs; subst hs
        exact ⟨hwf.prefixIdx_wf, hve, hwf.no_colon⟩
      | some b =>
        rw [hb] at h; dsimp only at h; split at h
        · cases h
        · injection h with h1; injection h1 with _ hs; subst hs
          exact ⟨hwf.prefixIdx_wf, hve, hwf.no_colon⟩

private theorem expandStateWF_parsePrefixDecls {ts rem : List Token} {st st' : ExpandState}
    (hwf : ExpandStateWF st) (hnc : ∀ pfx, .prefixName pfx ∈ ts → ':' ∉ pfx.toList)
    (h : FunctionalSyntax.parsePrefixDecls ts st = .ok (rem, st')) :
    ExpandStateWF st' := by
  suffices ∀ (n : Nat) {ts rem : List Token} {st st' : ExpandState},
      ts.length ≤ n → ExpandStateWF st →
      (∀ pfx, .prefixName pfx ∈ ts → ':' ∉ pfx.toList) →
      FunctionalSyntax.parsePrefixDecls ts st = .ok (rem, st') → ExpandStateWF st' from
    this ts.length (Nat.le_refl _) hwf hnc h
  intro n; induction n with
  | zero =>
    intro ts rem st st' hlen hwf _ h
    cases ts with
    | nil =>
      simp only [FunctionalSyntax.parsePrefixDecls] at h
      injection h with h1; injection h1 with _ hs; subst hs; exact hwf
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ts rem st st' hlen hwf hnc h
    unfold FunctionalSyntax.parsePrefixDecls at h
    split at h
    · rename_i pfx iri rest
      have hnc_p : ':' ∉ pfx.toList := hnc pfx (by simp)
      have hnc_r : ∀ p, .prefixName p ∈ rest → ':' ∉ p.toList := fun p hp =>
        hnc p (by simp [hp])
      exact ih (by simp only [List.length_cons] at hlen; omega)
        (expandStateWF_addPrefix hwf hnc_p) hnc_r h
    · cases h
    · injection h with h1; injection h1 with _ hs; subst hs; exact hwf

private theorem expandStateWF_parseOptionalHeaderIRI {ts rem : List Token} {st st' : ExpandState}
    {opt : Option IRI} (hwf : ExpandStateWF st)
    (h : FunctionalSyntax.parseOptionalHeaderIRI ts st = .ok (opt, rem, st')) :
    ExpandStateWF st' := by
  unfold FunctionalSyntax.parseOptionalHeaderIRI at h
  split at h
  · injection h with h1; injection h1 with _ h2; injection h2 with _ hs; subst hs; exact hwf
  · obtain ⟨⟨_, _⟩, hexp, hret⟩ := except_bind_ok h
    injection hret with h1; injection h1 with _ h2; injection h2 with _ hs; subst hs
    exact expandStateWF_expandIRI hwf hexp
  · obtain ⟨⟨_, _⟩, hexp, hret⟩ := except_bind_ok h
    injection hret with h1; injection h1 with _ h2; injection h2 with _ hs; subst hs
    exact expandStateWF_expandIRI hwf hexp
  · injection h with h1; injection h1 with _ h2; injection h2 with _ hs; subst hs; exact hwf

private theorem splitFirstColon_no_colon {acc cs pre loc : List Char}
    (hacc : ':' ∉ acc) (h : FunctionalSyntax.splitFirstColon acc cs = some (pre, loc)) :
    ':' ∉ pre := by
  induction cs generalizing acc with
  | nil => simp [FunctionalSyntax.splitFirstColon] at h
  | cons c r ih =>
    by_cases hc : c = ':'
    · subst hc; simp only [FunctionalSyntax.splitFirstColon] at h
      injection h with h1; injection h1 with hp _; subst hp
      intro hm; exact hacc (List.mem_reverse.mp hm)
    · have hstep : FunctionalSyntax.splitFirstColon acc (c :: r) =
          FunctionalSyntax.splitFirstColon (c :: acc) r := by
        conv => lhs; unfold FunctionalSyntax.splitFirstColon
        split
        · cases ‹c :: r = []›
        · rename_i rest heq; injection heq with hce; exact False.elim (hc hce)
        · rename_i c' rest' _ heq; injection heq with h1 h2; subst h1; subst h2; rfl
      rw [hstep] at h
      exact ih (fun hm => by rcases List.mem_cons.mp hm with h1 | ht; exact hc h1.symm; exact hacc ht) h

private theorem classifyWord_prefixName_no_colon {w : List Char} {pfx : String}
    (h : FunctionalSyntax.classifyWord w = .ok (.prefixName pfx)) :
    ':' ∉ pfx.toList := by
  unfold FunctionalSyntax.classifyWord at h
  cases hs : FunctionalSyntax.splitFirstColon [] w with
  | none =>
    rw [hs] at h; dsimp only at h
    split at h
    · cases h
    · split at h <;> cases h
  | some q =>
    rcases q with ⟨pre, loc⟩; rw [hs] at h; dsimp only at h
    by_cases hu : (pre == ['_']) = true
    · simp only [hu, ↓reduceIte] at h
      split at h <;> cases h
    · simp only [Bool.eq_false_iff.mpr hu, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · split at h
        · injection h with h1; injection h1 with hp; subst hp
          have hnc := splitFirstColon_no_colon (by simp) hs
          simpa [String.toList_ofList] using hnc
        · cases h
      · cases h

private theorem refScanNext_prefixName_no_colon {cs rest : List Char} {pfx : String}
    (h : refScanNext cs = .ok (some (.prefixName pfx, rest))) :
    ':' ∉ pfx.toList := by
  unfold refScanNext at h
  cases hsk : refSkipWSAndComments cs with
  | error _ => rw [hsk] at h; cases h
  | ok cs1 =>
    rw [hsk] at h; dsimp only at h
    cases cs1 with
    | nil => cases h
    | cons c r =>
      dsimp only [refScanNextAt] at h
      by_cases h1 : (c == '(') = true; · simp [h1] at h
      simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (c == ')') = true; · simp [h2] at h
      simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (c == '=') = true; · simp [h3] at h
      simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h4 : (c == '^') = true
      · simp only [h4, ↓reduceIte] at h; cases r with | nil => cases h | cons c2 r2 => split at h <;> cases h
      simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h5 : (c == '<') = true
      · simp only [h5, ↓reduceIte] at h
        cases hiri : FunctionalSyntax.scanIRIChars [] r with
        | error _ => rw [hiri] at h; cases h
        | ok q => rw [hiri] at h; dsimp only at h; split at h <;> cases h
      simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h6 : (c == '"') = true
      · simp only [h6, ↓reduceIte] at h
        cases hq : FunctionalSyntax.scanQuotedChars [] r with
        | error _ => rw [hq] at h; cases h
        | ok q => rw [hq] at h; dsimp only at h; split at h <;> cases h
      simp only [Bool.eq_false_iff.mpr h6, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h7 : (c == '@') = true
      · simp only [h7, ↓reduceIte] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h <;> cases h
      simp only [Bool.eq_false_iff.mpr h7, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h8 : FunctionalSyntax.isE2LocalChar c = true
      · simp only [h8, ↓reduceIte] at h
        split at h
        · cases h
        · cases hcl : FunctionalSyntax.classifyWord (FunctionalSyntax.spanE2Chars [c] r).1 with
          | error _ => rw [hcl] at h; cases h
          | ok t =>
            rw [hcl] at h; dsimp only at h
            injection h with h1'; injection h1' with h2'; injection h2' with ht _
            subst ht; exact classifyWord_prefixName_no_colon hcl
      · simp [Bool.eq_false_iff.mpr h8] at h

private theorem dropWhileWS_len_le (l : List Char) :
    (FunctionalSyntax.dropWhileWS l).length ≤ l.length := by
  induction l with
  | nil => simp [FunctionalSyntax.dropWhileWS]
  | cons c r ih =>
    unfold FunctionalSyntax.dropWhileWS
    split
    · simp only [List.length_cons]; omega
    · exact Nat.le_refl _

private theorem skipCommentChars_len_le {l r : List Char}
    (h : FunctionalSyntax.skipCommentChars l = .ok r) : r.length ≤ l.length := by
  induction l with
  | nil => simp [FunctionalSyntax.skipCommentChars] at h; subst h; simp
  | cons c tl ih =>
    unfold FunctionalSyntax.skipCommentChars at h
    split at h
    · injection h with hr; subst hr; simp
    · split at h
      · have := ih h; simp only [List.length_cons]; omega
      · cases h

private theorem refSkipWSAndComments_len_le :
    ∀ {cs cs' : List Char}, refSkipWSAndComments cs = .ok cs' → cs'.length ≤ cs.length := by
  suffices ∀ (n : Nat) {cs cs' : List Char}, cs.length ≤ n →
      refSkipWSAndComments cs = .ok cs' → cs'.length ≤ cs.length from
    fun {cs cs'} h => this cs.length (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro cs cs' hlen h
    cases cs with
    | nil => simp [refSkipWSAndComments] at h; subst h; simp
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro cs cs' hlen h
    cases cs with
    | nil => simp [refSkipWSAndComments] at h; subst h; simp
    | cons c r =>
      unfold refSkipWSAndComments at h
      by_cases hws : FunctionalSyntax.isWSChar c = true
      · simp only [hws, ↓reduceIte] at h
        have hdw := dropWhileWS_len_le r
        have := ih (by simp only [List.length_cons] at hlen; omega) h
        simp only [List.length_cons]; omega
      · simp only [Bool.eq_false_iff.mpr hws, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hhash : (c == '#') = true
        · simp only [hhash, ↓reduceIte] at h
          split at h
          · cases h
          · rename_i rest' hsc
            have hle := skipCommentChars_len_le hsc
            have := ih (by simp only [List.length_cons] at hlen; omega) h
            simp only [List.length_cons]; omega
        · simp only [Bool.eq_false_iff.mpr hhash, Bool.false_eq_true, ↓reduceIte] at h
          injection h with heq; subst heq; exact Nat.le_refl _

theorem tokenizeCharsGo_prefixName_no_colon :
    ∀ {cs : List Char} {toks : List Token},
      FunctionalSyntax.tokenizeCharsGo cs [] = .ok toks →
      ∀ pfx, .prefixName pfx ∈ toks → ':' ∉ pfx.toList := by
  intro cs toks htok
  suffices ∀ (n : Nat) {cs : List Char} {toks : List Token},
      cs.length ≤ n → FunctionalSyntax.tokenizeCharsGo cs [] = .ok toks →
      ∀ pfx, .prefixName pfx ∈ toks → ':' ∉ pfx.toList from
    this cs.length (Nat.le_refl _) htok
  intro n; induction n with
  | zero =>
    intro cs toks hlen htok pfx hmem
    cases cs with
    | nil =>
      have := tokenizeCharsGo_eq_nil_iff.mpr refScanNext_nil
      rw [this] at htok; injection htok with ht; subst ht; cases hmem
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro cs toks hlen htok pfx hmem
    cases toks with
    | nil => cases hmem
    | cons t r =>
      obtain ⟨restCs, href, htok_rest⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
      have hlt : restCs.length < cs.length := by
        unfold refScanNext at href
        cases hsk : refSkipWSAndComments cs with
        | error _ => rw [hsk] at href; cases href
        | ok cs1 =>
          rw [hsk] at href; dsimp only at href
          have hle := refSkipWSAndComments_len_le hsk
          have hlt1 := refScanNextAt_length_lt href
          omega
      rcases List.mem_cons.mp hmem with heq | htl
      · subst heq; exact refScanNext_prefixName_no_colon href
      · exact ih (by omega) htok_rest pfx htl

private theorem defaultPrefixes_no_colon_list :
    ∀ kv ∈ FunctionalSyntax.defaultPrefixes, ':' ∉ kv.1.toList := by
  intro kv hmem
  simp only [FunctionalSyntax.defaultPrefixes, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> decide

theorem expandStateWF_refParseHeader {toks rem : List Token} {ontIRI verIRI : Option IRI}
    {st2 : ExpandState} {B : Nat}
    (hnc : ∀ pfx, .prefixName pfx ∈ toks → ':' ∉ pfx.toList)
    (h : refParseHeader toks (ExpandState.ofPrefixes FunctionalSyntax.defaultPrefixes (some B)) =
      .ok ((ontIRI, verIRI), rem, st2)) :
    ExpandStateWF st2 := by
  unfold refParseHeader at h
  obtain ⟨⟨rem0, st0⟩, hpd, h⟩ := except_bind_ok h
  have hwf0 := expandStateWF_parsePrefixDecls
    (expandStateWF_ofPrefixes defaultPrefixes_no_colon_list (some B)) hnc hpd
  cases rem0 with
  | nil => cases h
  | cons t0 r0 =>
    cases t0 with
    | keyword k =>
      by_cases hk : k = "Ontology"
      · subst hk
        cases r0 with
        | nil => cases h
        | cons t1 r1 =>
          cases t1 with
          | lparen =>
            obtain ⟨⟨o1, rem2, st1⟩, ho1, h⟩ := except_bind_ok h
            have hwf1 := expandStateWF_parseOptionalHeaderIRI hwf0 ho1
            dsimp only at h
            split at h
            · obtain ⟨⟨v1, rem3, st2'⟩, hv1, hret⟩ := except_bind_ok h
              injection hret with h1; injection h1 with _ h2; injection h2 with _ hs; subst hs
              exact expandStateWF_parseOptionalHeaderIRI hwf1 hv1
            · simp only [bind, Except.bind] at h
              injection h with h1; injection h1 with _ h2; injection h2 with _ hs; subst hs
              exact hwf1
          | _ => cases h
      · cases r0 with | nil => simp at h | cons t1 r1 => cases t1 <;> simp [hk] at h
    | _ => cases h

end Sabrina.OWL2.FunctionalSyntaxFast.Proofs

