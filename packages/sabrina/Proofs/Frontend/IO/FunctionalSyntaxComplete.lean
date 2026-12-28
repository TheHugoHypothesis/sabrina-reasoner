import Sabrina.Frontend.IO.FunctionalSyntax
import Sabrina.Frontend.IO.FunctionalSyntaxSpec
import Proofs.Frontend.IO.FunctionalSyntaxReads
import Proofs.Frontend.IO.FunctionalSyntaxLexer

/-! # Soundness and Completeness of the Reference Functional-Style Syntax Parser

Proves that the total reference parser `FunctionalSyntax.parseDocumentUnbounded` is an exact
decision procedure for the reader specification `FunctionalSyntaxSpec.Reads`:

* `parseDocumentUnbounded_iff : parseDocumentUnbounded docId s = .ok doc ↔ Reads docId s doc`
* `parseDocumentUnbounded_of_Denotes : Denotes docId s doc → parseDocumentUnbounded docId s = .ok doc`

And for the budgeted entry point `FunctionalSyntax.parseDocumentWithId` (used by `parseDocument`):

* `parseDocumentWithId_sound : parseDocumentWithId docId s = .ok doc → Reads docId s doc`
* `parseDocumentWithId_complete_or_budget : Reads docId s doc →
    parseDocumentWithId docId s = .ok doc ∨ parseDocumentWithId docId s = .error iriExpansionError`
* `parseDocumentWithId_of_Denotes_or_budget : Denotes docId s doc →
    parseDocumentWithId docId s = .ok doc ∨ parseDocumentWithId docId s = .error iriExpansionError`

All proofs are constructive over the standard three Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no `sorry` and no `native_decide`. -/

namespace Sabrina.OWL2.FunctionalSyntaxComplete

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.FunctionalSyntaxSpec

/-! ### 1. `ExpandState` Invariant, Prefix-Colon Disjointness, and Budget Helpers -/

theorem defaultPrefixes_eq_standardPrefixes :
    FunctionalSyntax.defaultPrefixes = FunctionalSyntaxSpec.standardPrefixes := rfl

/-- Invariant relating the `HashMap` caches in `ExpandState` to its logical `PrefixMap`. -/
structure StateWF (st : ExpandState) : Prop where
  no_colon : ∀ kv ∈ st.prefixes, ':' ∉ kv.1.toList
  index_eq : ∀ pfx, st.prefixIndex.get? pfx = st.prefixes.lookup pfx
  cache_eq : ∀ pfx loc iri,
    ':' ∉ pfx.toList →
    st.expanded.get? (pfx ++ ":" ++ loc) = some iri →
    ∃ base, st.prefixes.lookup pfx = some base ∧ iri = base ++ loc

/-- Every prefix token in a stream produced by `tokenize` has a colon-free prefix name. -/
def NoColonPrefixes (ts : List Token) : Prop :=
  ∀ t ∈ ts, match t with
    | .abbrevIRI p _ => ':' ∉ p.toList
    | .prefixName p => ':' ∉ p.toList
    | _ => True

private theorem noColonPrefixes_tail {t : Token} {ts : List Token}
    (h : NoColonPrefixes (t :: ts)) : NoColonPrefixes ts :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- Predicate capturing the single permissible budget-exhaustion failure of `expandIRI`.
    When `budget = none` (`parseDocumentUnbounded`), this predicate is identically `False`. -/
def IsBudgetErr (budget : Option Nat) {α : Type} (r : Except String α) : Prop :=
  budget.isSome = true ∧ r = .error iriExpansionError

private theorem except_bind_ok' {α β : Type} {x : Except String α} {f : α → Except String β}
    {y : β} (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)}
    {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons kv rest ih =>
    obtain ⟨k0, v0⟩ := kv
    simp only [List.lookup_cons] at h
    by_cases hk : k = k0
    · subst hk; simp at h; subst h; exact List.mem_cons_self ..
    · have hne : (k == k0) = false := beq_eq_false_iff_ne.mpr hk
      simp only [hne] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem split_colon_unique {p1 l1 p2 l2 : String}
    (h1 : ':' ∉ p1.toList) (h2 : ':' ∉ p2.toList)
    (heq : p1 ++ ":" ++ l1 = p2 ++ ":" ++ l2) : p1 = p2 ∧ l1 = l2 := by
  have hlist : p1.toList ++ ':' :: l1.toList = p2.toList ++ ':' :: l2.toList := by
    have := congrArg String.toList heq
    simpa [String.toList_append, List.append_assoc] using this
  have hgo : ∀ (a b c d : List Char), ':' ∉ a → ':' ∉ c →
      a ++ ':' :: b = c ++ ':' :: d → a = c ∧ b = d := by
    intro a
    induction a with
    | nil =>
      intro b c d _ hc h
      cases c with
      | nil => injection h with _ htl; exact ⟨rfl, htl⟩
      | cons x xs =>
        injection h with h0 _; subst h0
        exact False.elim (hc (List.mem_cons_self ..))
    | cons x xs ih =>
      intro b c d ha hc h
      cases c with
      | nil =>
        injection h with h0 _; subst h0
        exact False.elim (ha (List.mem_cons_self ..))
      | cons y ys =>
        injection h with h0 htl; subst h0
        have ⟨hxs, hbd⟩ := ih b ys d
          (fun hm => ha (List.mem_cons_of_mem _ hm))
          (fun hm => hc (List.mem_cons_of_mem _ hm)) htl
        exact ⟨congrArg (x :: ·) hxs, hbd⟩
  obtain ⟨hp, hl⟩ := hgo p1.toList l1.toList p2.toList l2.toList h1 h2 hlist
  exact ⟨by rw [← String.ofList_toList (s := p1), hp, String.ofList_toList],
         by rw [← String.ofList_toList (s := l1), hl, String.ofList_toList]⟩

private theorem findSomeRev?_append_singleton {α β : Type} (f : α → Option β) (l : List α)
    (a : α) : (l ++ [a]).findSomeRev? f = (f a).or (l.findSomeRev? f) := by
  induction l with
  | nil => simp [List.findSomeRev?]
  | cons b bs ih =>
    simp only [List.cons_append, List.findSomeRev?, ih]
    cases f a <;> cases bs.findSomeRev? f <;> rfl

private theorem findSomeRev?_reverse {α β : Type} (f : α → Option β) (l : List α) :
    l.reverse.findSomeRev? f = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.reverse_cons, findSomeRev?_append_singleton, ih, List.findSome?_cons]
    cases f a <;> rfl

private theorem hashMap_ofList_reverse_get? (pm : PrefixMap) (k : String) :
    (Std.HashMap.ofList pm.reverse).get? k = pm.lookup k := by
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.ofList_eq_insertMany_empty,
    Std.HashMap.getElem?_insertMany_list]
  simp only [Std.HashMap.getElem?_empty, Option.or_none, findSomeRev?_reverse]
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

theorem stateWF_ofPrefixes {pm : PrefixMap} (hnc : ∀ kv ∈ pm, ':' ∉ kv.1.toList)
    (b : Option Nat) : StateWF (ExpandState.ofPrefixes pm b) where
  no_colon := hnc
  index_eq pfx := hashMap_ofList_reverse_get? pm pfx
  cache_eq _ _ _ _ h := by
    simp only [ExpandState.ofPrefixes, Std.HashMap.get?_eq_getElem?] at h
    simp at h

theorem defaultPrefixes_no_colon : ∀ kv ∈ defaultPrefixes, ':' ∉ kv.1.toList := by
  intro kv hmem
  simp only [defaultPrefixes, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> decide

theorem StateWF.lookupPrefix_eq {st : ExpandState} (hwf : StateWF st) (pfx : String) :
    st.lookupPrefix pfx = st.prefixes.lookup pfx := by
  simp only [ExpandState.lookupPrefix, hwf.index_eq pfx]
  cases st.prefixes.lookup pfx <;> rfl

theorem addPrefix_sound {st st' : ExpandState} {pfx iri : String}
    (hwf : StateWF st) (hnc : ':' ∉ pfx.toList) (h : st.addPrefix pfx iri = .ok st') :
    (st.prefixes.lookup pfx = none ∨ st.prefixes.lookup pfx = some iri) ∧
    st'.prefixes = (pfx, iri) :: st.prefixes ∧
    StateWF st' ∧
    st'.iriBudget = st.iriBudget := by
  simp only [ExpandState.addPrefix, hwf.lookupPrefix_eq pfx] at h
  have hwf_new : StateWF { st with
      prefixes := (pfx, iri) :: st.prefixes
      prefixIndex := st.prefixIndex.insert pfx iri
      expanded := {} } := by
    refine ⟨?_, fun q => ?_, fun _ _ _ _ hc => ?_⟩
    · intro kv hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact hnc
      · exact hwf.no_colon kv hm
    · simp only [List.lookup_cons, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      by_cases heq : pfx = q
      · subst heq; simp
      · have hne1 : (pfx == q) = false := beq_eq_false_iff_ne.mpr heq
        have hne2 : (q == pfx) = false := beq_eq_false_iff_ne.mpr (Ne.symm heq)
        simp only [hne1, hne2, ← Std.HashMap.get?_eq_getElem?]
        exact hwf.index_eq q
    · simp only [Std.HashMap.get?_eq_getElem?] at hc; simp at hc
  cases hl : st.prefixes.lookup pfx with
  | none =>
    simp only [hl] at h
    injection h with h'; subst h'
    exact ⟨Or.inl rfl, rfl, hwf_new, rfl⟩
  | some old =>
    simp only [hl] at h
    by_cases heq : old = iri
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at h
      injection h with h'; subst h'
      exact ⟨Or.inr rfl, rfl, hwf_new, rfl⟩
    · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at h
      cases h

theorem addPrefix_complete {st : ExpandState} {pfx iri : String}
    (hwf : StateWF st) (hnc : ':' ∉ pfx.toList)
    (hok : st.prefixes.lookup pfx = none ∨ st.prefixes.lookup pfx = some iri) :
    ∃ st', st.addPrefix pfx iri = .ok st' ∧
      st'.prefixes = (pfx, iri) :: st.prefixes ∧
      StateWF st' ∧
      st'.iriBudget = st.iriBudget := by
  have heq : st.addPrefix pfx iri = .ok { st with
      prefixes := (pfx, iri) :: st.prefixes
      prefixIndex := st.prefixIndex.insert pfx iri
      expanded := {} } := by
    simp only [ExpandState.addPrefix, hwf.lookupPrefix_eq pfx]
    rcases hok with hl | hl <;> simp [hl]
  obtain ⟨_, hp, hwf', hb⟩ := addPrefix_sound hwf hnc heq
  exact ⟨_, heq, hp, hwf', hb⟩

private theorem stateWF_insert_expanded {st : ExpandState} {pfx loc base : String}
    (hwf : StateWF st) (hlu : st.prefixes.lookup pfx = some base) (b' : Option Nat) :
    StateWF { st with
      expanded := st.expanded.insert (pfx ++ ":" ++ loc) (base ++ loc)
      iriBudget := b' } := by
  have hncPfx : ':' ∉ pfx.toList := hwf.no_colon (pfx, base) (lookup_mem hlu)
  refine ⟨hwf.no_colon, hwf.index_eq, fun p l v hncP hv => ?_⟩
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hv
  by_cases heq : (pfx ++ ":" ++ loc) = (p ++ ":" ++ l)
  · simp only [heq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv
    obtain ⟨hp, hl⟩ := split_colon_unique hncPfx hncP heq
    subst hp; subst hl; subst hv
    exact ⟨base, hlu, rfl⟩
  · have hne : ((pfx ++ ":" ++ loc) == (p ++ ":" ++ l)) = false := beq_eq_false_iff_ne.mpr heq
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Std.HashMap.get?_eq_getElem?] at hv
    exact hwf.cache_eq p l v hncP hv

theorem expandIRI_sound {pfx loc : String} {st st' : ExpandState} {iri : IRI}
    (hwf : StateWF st) (hnc : ':' ∉ pfx.toList)
    (h : expandIRI pfx loc st = .ok (iri, st')) :
    (∃ base, st.prefixes.lookup pfx = some base ∧ iri = base ++ loc) ∧
    st'.prefixes = st.prefixes ∧
    StateWF st' ∧
    st'.iriBudget.isSome = st.iriBudget.isSome := by
  unfold expandIRI at h
  dsimp only at h
  cases hc : st.expanded.get? (pfx ++ ":" ++ loc) with
  | some cached =>
    simp only [hc] at h
    injection h with h'; injection h' with h1 h2; subst h1; subst h2
    exact ⟨hwf.cache_eq pfx loc cached hnc hc, rfl, hwf, rfl⟩
  | none =>
    simp only [hc, hwf.lookupPrefix_eq pfx] at h
    cases hl : st.prefixes.lookup pfx with
    | none => simp only [hl] at h; cases h
    | some base =>
      simp only [hl] at h
      cases hb : st.iriBudget with
      | none =>
        simp only [hb] at h
        injection h with h'; injection h' with h1 h2; subst h1; subst h2
        exact ⟨⟨base, rfl, rfl⟩, rfl, stateWF_insert_expanded hwf hl none, by simp⟩
      | some budget =>
        simp only [hb] at h
        by_cases hgt : (base ++ loc).utf8ByteSize > budget
        · simp only [hgt, ↓reduceIte] at h; cases h
        · simp only [hgt, ↓reduceIte] at h
          injection h with h'; injection h' with h1 h2; subst h1; subst h2
          exact ⟨⟨base, rfl, rfl⟩, rfl, stateWF_insert_expanded hwf hl _, by simp⟩

theorem expandIRI_complete {pfx loc base : String} {st : ExpandState}
    (hwf : StateWF st) (hlu : st.prefixes.lookup pfx = some base) :
    (∃ st', expandIRI pfx loc st = .ok (base ++ loc, st') ∧
      st'.prefixes = st.prefixes ∧ StateWF st' ∧
      st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (expandIRI pfx loc st) := by
  have hncPfx : ':' ∉ pfx.toList := hwf.no_colon (pfx, base) (lookup_mem hlu)
  unfold expandIRI
  dsimp only
  cases hc : st.expanded.get? (pfx ++ ":" ++ loc) with
  | some cached =>
    obtain ⟨base', hlu', hval⟩ := hwf.cache_eq pfx loc cached hncPfx hc
    rw [hlu] at hlu'; injection hlu' with hb'; subst hb'; subst hval
    exact Or.inl ⟨st, rfl, rfl, hwf, rfl⟩
  | none =>
    simp only [hwf.lookupPrefix_eq pfx, hlu]
    cases hb : st.iriBudget with
    | none =>
      let st' : ExpandState :=
        { st with expanded := st.expanded.insert (pfx ++ ":" ++ loc) (base ++ loc),
                  iriBudget := none }
      exact Or.inl ⟨st', rfl, rfl, stateWF_insert_expanded (loc := loc) hwf hlu none, rfl⟩
    | some budget =>
      by_cases hgt : (base ++ loc).utf8ByteSize > budget
      · simp only [hgt, ↓reduceIte]
        exact Or.inr ⟨by simp, rfl⟩
      · simp only [hgt, ↓reduceIte]
        exact Or.inl ⟨_, rfl, rfl, stateWF_insert_expanded hwf hlu _, by simp⟩

/-! ### 2. `Token`/`Terminal` Helpers and `NoColonPrefixes` from `TokenizesR` -/

private theorem not_pnCharsBase_colon : ¬ IsPNCharsBase ':' := by
  rintro (ha | h | h | h | h | h | h | h | h | h | h | h | h)
  · exact isAsciiAlpha_ne_char ha (by decide) (by decide) rfl
  all_goals simp at h

private theorem not_pnChars_colon : ¬ IsPNChars ':' := by
  rintro ((hb | h') | h' | hd | h | h | h)
  · exact not_pnCharsBase_colon hb
  · cases h'
  · cases h'
  · exact isAsciiDigit_ne_char hd (by decide) rfl
  all_goals simp at h

private theorem noColon_of_pnPrefix {cs : List Char} (h : IsPNPrefix cs) : ':' ∉ cs := by
  rcases h with ⟨c0, rest, rfl, hbase, htail⟩
  intro hmem
  rcases List.mem_cons.mp hmem with rfl | hm
  · exact not_pnCharsBase_colon hbase
  · rcases htail with rfl | ⟨mid, last, rfl, hmid, hlast⟩
    · simp at hm
    · rcases List.mem_append.mp hm with h1 | h2
      · rcases hmid ':' h1 with hc | hdot
        · exact not_pnChars_colon hc
        · cases hdot
      · simp at h2; subst h2; exact not_pnChars_colon hlast

theorem noColonPrefixes_of_tokenizesR {cs : List Char} {ts : List Terminal}
    (h : TokenizesR cs ts) : NoColonPrefixes (ts.map ofTerminal) := by
  induction h with
  | nil => intro t ht; simp at ht
  | skipWS _ _ ih => exact ih
  | skipComment _ _ ih => exact ih
  | @emitNoSep _ t _ _ _ hgm _ _ ih =>
    intro tok hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · cases t with
      | abbrevIRI pfx loc =>
        rcases hgm.2.1 with ⟨_, hpfx, _, _⟩
        rcases hpfx with rfl | hpn
        · intro hc; cases hc
        · exact noColon_of_pnPrefix hpn
      | prefixName pfx =>
        rcases hgm.2.1 with ⟨_, hpfx⟩
        rcases hpfx with rfl | hpn
        · intro hc; cases hc
        · exact noColon_of_pnPrefix hpn
      | _ => trivial
    · exact ih tok hm
  | @emitWithSep _ t _ _ _ _ _ _ hgm _ _ _ _ _ _ ih =>
    intro tok hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · cases t with
      | abbrevIRI pfx loc =>
        rcases hgm.2.1 with ⟨_, hpfx, _, _⟩
        rcases hpfx with rfl | hpn
        · intro hc; cases hc
        · exact noColon_of_pnPrefix hpn
      | prefixName pfx =>
        rcases hgm.2.1 with ⟨_, hpfx⟩
        rcases hpfx with rfl | hpn
        · intro hc; cases hc
        · exact noColon_of_pnPrefix hpn
      | _ => trivial
    · exact ih tok hm

private theorem foldDataIntersection_eq (d1 d2 : DataRange) (ds : List DataRange) :
    FunctionalSyntax.foldDataIntersection d1 d2 ds =
    FunctionalSyntaxSpec.foldDataIntersection d1 d2 ds := by
  induction ds generalizing d1 d2 with
  | nil => rfl
  | cons d3 rest ih => simp [FunctionalSyntax.foldDataIntersection,
      FunctionalSyntaxSpec.foldDataIntersection, ih]

private theorem foldDataUnion_eq (d1 d2 : DataRange) (ds : List DataRange) :
    FunctionalSyntax.foldDataUnion d1 d2 ds =
    FunctionalSyntaxSpec.foldDataUnion d1 d2 ds := by
  induction ds generalizing d1 d2 with
  | nil => rfl
  | cons d3 rest ih => simp [FunctionalSyntax.foldDataUnion,
      FunctionalSyntaxSpec.foldDataUnion, ih]

private theorem foldClassIntersection_eq (c1 c2 : ClassExpr) (cs : List ClassExpr) :
    FunctionalSyntax.foldClassIntersection c1 c2 cs =
    FunctionalSyntaxSpec.foldClassIntersection c1 c2 cs := by
  induction cs generalizing c1 c2 with
  | nil => rfl
  | cons c3 rest ih => simp [FunctionalSyntax.foldClassIntersection,
      FunctionalSyntaxSpec.foldClassIntersection, ih]

private theorem foldClassUnion_eq (c1 c2 : ClassExpr) (cs : List ClassExpr) :
    FunctionalSyntax.foldClassUnion c1 c2 cs =
    FunctionalSyntaxSpec.foldClassUnion c1 c2 cs := by
  induction cs generalizing c1 c2 with
  | nil => rfl
  | cons c3 rest ih => simp [FunctionalSyntax.foldClassUnion,
      FunctionalSyntaxSpec.foldClassUnion, ih]

/-! ### 3. Leaf Parsers (`parseIRI`, `parseIndividual`, `parseLiteral`, `parseObjProp`, ...) -/

private theorem parseIRI_sound {ts rem : List Token} {st st' : ExpandState} {iri : IRI}
    (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseIRI ts st = .ok (iri, rem, st')) :
    IRIR st.prefixes (ts.map toTerminal) (rem.map toTerminal) iri ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  cases ts with
  | nil => simp [parseIRI] at h
  | cons t rest =>
    cases t with
    | fullIRI s =>
      simp only [parseIRI] at h
      injection h with h'; injection h' with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      exact ⟨.full, hwf, rfl, rfl, noColonPrefixes_tail hnc⟩
    | abbrevIRI pfx loc =>
      simp only [parseIRI] at h
      obtain ⟨⟨v, st1⟩, hexp, hret⟩ := except_bind_ok' h
      injection hret with h'; injection h' with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      have hncP : ':' ∉ pfx.toList := hnc (.abbrevIRI pfx loc) (List.mem_cons_self ..)
      obtain ⟨⟨base, hlu, rfl⟩, hp, hwf', hb⟩ := expandIRI_sound hwf hncP hexp
      exact ⟨.abbrev hlu, hwf', hp, hb, noColonPrefixes_tail hnc⟩
    | prefixName pfx =>
      simp only [parseIRI] at h
      obtain ⟨⟨v, st1⟩, hexp, hret⟩ := except_bind_ok' h
      injection hret with h'; injection h' with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      have hncP : ':' ∉ pfx.toList := hnc (.prefixName pfx) (List.mem_cons_self ..)
      obtain ⟨⟨base, hlu, rfl⟩, hp, hwf', hb⟩ := expandIRI_sound hwf hncP hexp
      simpa using ⟨.emptyLocal hlu, hwf', hp, hb, noColonPrefixes_tail hnc⟩
    | _ => simp [parseIRI] at h

private theorem parseIRI_complete {pm : PrefixMap} {ts rem : List Terminal} {iri : IRI}
    {st : ExpandState} (h : IRIR pm ts rem iri) (hwf : StateWF st) (hpm : st.prefixes = pm) :
    (∃ st', parseIRI (ts.map ofTerminal) st = .ok (iri, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseIRI (ts.map ofTerminal) st) := by
  subst hpm
  cases h with
  | full =>
    exact Or.inl ⟨st, rfl, hwf, rfl, rfl⟩
  | @«abbrev» pfx loc base rem hlu =>
    simp only [List.map_cons, ofTerminal, parseIRI]
    rcases expandIRI_complete (loc := loc) hwf hlu with ⟨st', hexp, hp, hwf', hb⟩ | ⟨hb, herr⟩
    · exact Or.inl ⟨st', by simp [hexp, bind, Except.bind], hwf', hp, hb⟩
    · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩
  | emptyLocal hlu =>
    simp only [List.map_cons, ofTerminal, parseIRI]
    rcases expandIRI_complete (loc := "") hwf hlu with ⟨st', hexp, hp, hwf', hb⟩ | ⟨hb, herr⟩
    · exact Or.inl ⟨st', by simp [hexp, bind, Except.bind], hwf', hp, hb⟩
    · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩

private theorem irir_head_ne {pm : PrefixMap} {ts rem : List Terminal} {iri : IRI}
    (h : IRIR pm ts rem iri) :
    ts.head? ≠ some .rparen ∧ ts.head? ≠ some .lparen ∧
    (∀ lid, ts.head? ≠ some (.nodeID lid)) ∧
    (∀ s, ts.head? ≠ some (.quotedStr s)) ∧
    (∀ k, ts.head? ≠ some (.keyword k)) := by
  cases h <;> simp

private theorem parseIndividual_sound {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {ind : Individual}
    (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseIndividual docId ts st = .ok (ind, rem, st')) :
    IndividualG IRIR docId st.prefixes (ts.map toTerminal) (rem.map toTerminal) ind ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  cases ts with
  | nil =>
    simp only [parseIndividual] at h
    obtain ⟨⟨_, _, _⟩, hp, _⟩ := except_bind_ok' h; simp [parseIRI] at hp
  | cons t rest =>
    cases t with
    | nodeID lid =>
      simp only [parseIndividual] at h
      injection h with h'; injection h' with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      exact ⟨.anon, hwf, rfl, rfl, noColonPrefixes_tail hnc⟩
    | _ =>
      simp only [parseIndividual] at h
      obtain ⟨⟨iri, rem1, st1⟩, hp, hret⟩ := except_bind_ok' h
      injection hret with h'; injection h' with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      obtain ⟨hiri, hwf', hpm, hb, hnc'⟩ := parseIRI_sound hwf hnc hp
      exact ⟨.named hiri, hwf', hpm, hb, hnc'⟩

private theorem parseIndividual_complete {docId : String} {pm : PrefixMap}
    {ts rem : List Terminal} {ind : Individual} {st : ExpandState}
    (h : IndividualG IRIR docId pm ts rem ind) (hwf : StateWF st) (hpm : st.prefixes = pm) :
    (∃ st', parseIndividual docId (ts.map ofTerminal) st = .ok (ind, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseIndividual docId (ts.map ofTerminal) st) := by
  cases h with
  | anon => exact Or.inl ⟨st, rfl, hwf, hpm, rfl⟩
  | named hiri =>
    unfold parseIndividual
    split
    · rename_i lid _ heq
      cases ts with
      | nil => cases heq
      | cons t _ => cases t <;> simp [ofTerminal] at heq; exact False.elim ((irir_head_ne hiri).2.2.1 _ rfl)
    · rcases parseIRI_complete hiri hwf hpm with ⟨st', hp, hwf', hpm', hb⟩ | ⟨hb, herr⟩
      · exact Or.inl ⟨st', by simp [hp, bind, Except.bind], hwf', hpm', hb⟩
      · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩

private theorem parseLiteral_sound {ts rem : List Token} {st st' : ExpandState} {l : Literal}
    (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseLiteral ts st = .ok (l, rem, st')) :
    LiteralG IRIR st.prefixes (ts.map toTerminal) (rem.map toTerminal) l ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  cases ts with
  | nil => simp [parseLiteral] at h
  | cons t1 rest1 =>
    cases t1 with
    | quotedStr raw =>
      cases rest1 with
      | nil =>
        simp only [parseLiteral] at h
        injection h with h'; injection h' with h1 h2; injection h2 with h2 h3
        subst h1; subst h2; subst h3
        exact ⟨.plainLit (by simp) (by simp), hwf, rfl, rfl, noColonPrefixes_tail hnc⟩
      | cons t2 rest2 =>
        cases t2 with
        | caret2 =>
          simp only [parseLiteral] at h
          obtain ⟨⟨dt, rem1, st1⟩, hp, hret⟩ := except_bind_ok' h
          injection hret with h'; injection h' with h1 h2; injection h2 with h2 h3
          subst h1; subst h2; subst h3
          have hnc2 := noColonPrefixes_tail (noColonPrefixes_tail hnc)
          obtain ⟨hiri, hwf', hpm, hb, hnc'⟩ := parseIRI_sound hwf hnc2 hp
          exact ⟨.typedLit hiri, hwf', hpm, hb, hnc'⟩
        | langTag tag =>
          simp only [parseLiteral] at h
          injection h with h'; injection h' with h1 h2; injection h2 with h2 h3
          subst h1; subst h2; subst h3
          exact ⟨.langLit, hwf, rfl, rfl, noColonPrefixes_tail (noColonPrefixes_tail hnc)⟩
        | _ =>
          simp only [parseLiteral] at h
          injection h with h'; injection h' with h1 h2; injection h2 with h2 h3
          subst h1; subst h2; subst h3
          exact ⟨.plainLit (by simp [toTerminal]) (by simp [toTerminal]), hwf, rfl, rfl,
            noColonPrefixes_tail hnc⟩
    | _ => simp [parseLiteral] at h

private theorem parseLiteral_complete {pm : PrefixMap} {ts rem : List Terminal} {l : Literal}
    {st : ExpandState} (h : LiteralG IRIR pm ts rem l) (hwf : StateWF st)
    (hpm : st.prefixes = pm) :
    (∃ st', parseLiteral (ts.map ofTerminal) st = .ok (l, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseLiteral (ts.map ofTerminal) st) := by
  cases h with
  | typedLit hiri =>
    simp only [List.map_cons, ofTerminal, parseLiteral]
    rcases parseIRI_complete hiri hwf hpm with ⟨st', hp, hwf', hpm', hb⟩ | ⟨hb, herr⟩
    · exact Or.inl ⟨st', by simp [hp, bind, Except.bind], hwf', hpm', hb⟩
    · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩
  | langLit =>
    exact Or.inl ⟨st, rfl, hwf, hpm, rfl⟩
  | @plainLit raw rem hncar hnlang =>
    cases rem with
    | nil => exact Or.inl ⟨st, rfl, hwf, hpm, rfl⟩
    | cons t rest =>
      cases t with
      | caret2 => exact False.elim (hncar rfl)
      | langTag tag => exact False.elim (hnlang tag rfl)
      | _ => exact Or.inl ⟨st, rfl, hwf, hpm, rfl⟩

private theorem parseObjProp_sound {ts rem : List Token} {st st' : ExpandState}
    {r : ObjectProperty} (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseObjProp ts st = .ok (r, rem, st')) :
    ObjPropG IRIR st.prefixes (ts.map toTerminal) (rem.map toTerminal) r ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  unfold parseObjProp at h
  split at h
  · rename_i rest
    obtain ⟨⟨iri, rem1, st1⟩, hp, hret⟩ := except_bind_ok' h
    have hnc2 := noColonPrefixes_tail (noColonPrefixes_tail hnc)
    obtain ⟨hiri, hwf', hpm, hb, hnc'⟩ := parseIRI_sound hwf hnc2 hp
    cases rem1 with
    | nil => simp at hret
    | cons t rem2 =>
      cases t <;> simp only at hret
      all_goals try cases hret
      exact ⟨.inverse hiri, hwf', hpm, hb, noColonPrefixes_tail hnc'⟩
  · cases h
  · obtain ⟨⟨iri, rem1, st1⟩, hp, hret⟩ := except_bind_ok' h
    injection hret with h'; injection h' with h1 h2; injection h2 with h2 h3
    subst h1; subst h2; subst h3
    obtain ⟨hiri, hwf', hpm, hb, hnc'⟩ := parseIRI_sound hwf hnc hp
    exact ⟨.named hiri, hwf', hpm, hb, hnc'⟩

private theorem parseObjProp_complete {pm : PrefixMap} {ts rem : List Terminal}
    {r : ObjectProperty} {st : ExpandState}
    (h : ObjPropG IRIR pm ts rem r) (hwf : StateWF st) (hpm : st.prefixes = pm) :
    (∃ st', parseObjProp (ts.map ofTerminal) st = .ok (r, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseObjProp (ts.map ofTerminal) st) := by
  cases h with
  | inverse hiri =>
    simp only [List.map_cons, ofTerminal, parseObjProp]
    rcases parseIRI_complete hiri hwf hpm with ⟨st', hp, hwf', hpm', hb⟩ | ⟨hb, herr⟩
    · exact Or.inl ⟨st', by simp [hp, bind, Except.bind, List.map_cons, ofTerminal], hwf', hpm', hb⟩
    · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩
  | named hiri =>
    unfold parseObjProp
    split
    · rename_i _ heq
      cases ts with
      | nil => cases heq
      | cons t _ => cases t <;> simp [ofTerminal] at heq; exact False.elim ((irir_head_ne hiri).2.2.2.2 _ rfl)
    · rename_i _ heq
      cases ts with
      | nil => cases heq
      | cons t _ => cases t <;> simp [ofTerminal] at heq; exact False.elim ((irir_head_ne hiri).2.2.2.2 _ rfl)
    · rcases parseIRI_complete hiri hwf hpm with ⟨st', hp, hwf', hpm', hb⟩ | ⟨hb, herr⟩
      · exact Or.inl ⟨st', by simp [hp, bind, Except.bind], hwf', hpm', hb⟩
      · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩

private theorem parseFacetPair_sound {ts rem : List Token} {st st' : ExpandState} {f : Facet}
    (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseFacetPair ts st = .ok (f, rem, st')) :
    FacetPairG IRIR st.prefixes (ts.map toTerminal) (rem.map toTerminal) f ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  obtain ⟨⟨fn, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
  obtain ⟨⟨bd, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
  injection h with h'; injection h' with hf h''; injection h'' with hr hs
  subst hf; subst hr; subst hs
  obtain ⟨hiri, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc h1
  obtain ⟨hlit, hwf2, hpm2, hb2, hnc2⟩ := parseLiteral_sound hwf1 hnc1 h2
  rw [hpm1] at hlit
  exact ⟨⟨rem1.map toTerminal, hiri, hlit⟩, hwf2, hpm2.trans hpm1, hb2.trans hb1, hnc2⟩

private theorem parseFacetPair_complete {pm : PrefixMap} {ts rem : List Terminal} {f : Facet}
    {st : ExpandState} (h : FacetPairG IRIR pm ts rem f) (hwf : StateWF st)
    (hpm : st.prefixes = pm) :
    (∃ st', parseFacetPair (ts.map ofTerminal) st = .ok (f, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseFacetPair (ts.map ofTerminal) st) := by
  obtain ⟨ts1, h1, h2⟩ := h
  unfold parseFacetPair
  rcases parseIRI_complete h1 hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb, herr⟩
  · simp only [hp1, bind, Except.bind]
    rcases parseLiteral_complete h2 hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
    · simp only [hp2]
      exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
    · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
  · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩

private theorem parseAnnotationSubject_sound {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {s : AnnotationSubject}
    (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseAnnotationSubject docId ts st = .ok (s, rem, st')) :
    AnnotationSubjectG IRIR docId st.prefixes (ts.map toTerminal) (rem.map toTerminal) s ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  cases ts with
  | nil =>
    simp only [parseAnnotationSubject] at h
    obtain ⟨⟨_, _, _⟩, hp, _⟩ := except_bind_ok' h; simp [parseIRI] at hp
  | cons t rest =>
    cases t with
    | nodeID lid =>
      simp only [parseAnnotationSubject] at h
      injection h with h'; injection h' with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      exact ⟨.anon, hwf, rfl, rfl, noColonPrefixes_tail hnc⟩
    | _ =>
      simp only [parseAnnotationSubject] at h
      obtain ⟨⟨v, rem1, st1⟩, hp, hret⟩ := except_bind_ok' h
      injection hret with h'; injection h' with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      obtain ⟨hiri, hwf', hpm, hb, hnc'⟩ := parseIRI_sound hwf hnc hp
      exact ⟨.iri hiri, hwf', hpm, hb, hnc'⟩

private theorem parseAnnotationSubject_complete {docId : String} {pm : PrefixMap}
    {ts rem : List Terminal} {s : AnnotationSubject} {st : ExpandState}
    (h : AnnotationSubjectG IRIR docId pm ts rem s) (hwf : StateWF st)
    (hpm : st.prefixes = pm) :
    (∃ st', parseAnnotationSubject docId (ts.map ofTerminal) st =
        .ok (s, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseAnnotationSubject docId (ts.map ofTerminal) st) := by
  cases h with
  | anon => exact Or.inl ⟨st, rfl, hwf, hpm, rfl⟩
  | iri hiri =>
    unfold parseAnnotationSubject
    split
    · rename_i lid _ heq
      cases ts with
      | nil => cases heq
      | cons t _ => cases t <;> simp [ofTerminal] at heq; exact False.elim ((irir_head_ne hiri).2.2.1 _ rfl)
    · rcases parseIRI_complete hiri hwf hpm with ⟨st', hp, hwf', hpm', hb⟩ | ⟨hb, herr⟩
      · exact Or.inl ⟨st', by simp [hp, bind, Except.bind], hwf', hpm', hb⟩
      · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩

private theorem parseAnnotationValue_sound {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {v : AnnotationValue}
    (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseAnnotationValue docId ts st = .ok (v, rem, st')) :
    AnnotationValueG IRIR docId st.prefixes (ts.map toTerminal) (rem.map toTerminal) v ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  cases ts with
  | nil =>
    simp only [parseAnnotationValue] at h
    obtain ⟨⟨_, _, _⟩, hp, _⟩ := except_bind_ok' h; simp [parseIRI] at hp
  | cons t rest =>
    cases t with
    | nodeID lid =>
      simp only [parseAnnotationValue] at h
      injection h with h'; injection h' with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      exact ⟨.anon, hwf, rfl, rfl, noColonPrefixes_tail hnc⟩
    | quotedStr raw =>
      simp only [parseAnnotationValue] at h
      obtain ⟨⟨l, rem1, st1⟩, hp, hret⟩ := except_bind_ok' h
      injection hret with h'; injection h' with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      obtain ⟨hlit, hwf', hpm, hb, hnc'⟩ := parseLiteral_sound hwf hnc hp
      exact ⟨.lit hlit, hwf', hpm, hb, hnc'⟩
    | _ =>
      simp only [parseAnnotationValue] at h
      obtain ⟨⟨u, rem1, st1⟩, hp, hret⟩ := except_bind_ok' h
      injection hret with h'; injection h' with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      obtain ⟨hiri, hwf', hpm, hb, hnc'⟩ := parseIRI_sound hwf hnc hp
      exact ⟨.iri hiri, hwf', hpm, hb, hnc'⟩

private theorem parseAnnotationValue_complete {docId : String} {pm : PrefixMap}
    {ts rem : List Terminal} {v : AnnotationValue} {st : ExpandState}
    (h : AnnotationValueG IRIR docId pm ts rem v) (hwf : StateWF st)
    (hpm : st.prefixes = pm) :
    (∃ st', parseAnnotationValue docId (ts.map ofTerminal) st =
        .ok (v, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseAnnotationValue docId (ts.map ofTerminal) st) := by
  cases h with
  | anon => exact Or.inl ⟨st, rfl, hwf, hpm, rfl⟩
  | lit hlit =>
    have hqt : ∃ raw rest', ts = .quotedStr raw :: rest' := by
      cases hlit <;> exact ⟨_, _, rfl⟩
    obtain ⟨raw, rest', rfl⟩ := hqt
    have hval : parseAnnotationValue docId ((Terminal.quotedStr raw :: rest').map ofTerminal) st =
        (parseLiteral ((Terminal.quotedStr raw :: rest').map ofTerminal) st >>=
          fun (l, rem', st') => .ok (.literal l, rem', st')) := rfl
    rw [hval]
    rcases parseLiteral_complete hlit hwf hpm with ⟨st', hp, hwf', hpm', hb⟩ | ⟨hb, herr⟩
    · exact Or.inl ⟨st', by simp only [hp, bind, Except.bind], hwf', hpm', hb⟩
    · exact Or.inr ⟨hb, by simp only [herr, bind, Except.bind]⟩
  | iri hiri =>
    unfold parseAnnotationValue
    split
    · rename_i lid _ heq
      cases ts with
      | nil => cases heq
      | cons t _ => cases t <;> simp [ofTerminal] at heq; exact False.elim ((irir_head_ne hiri).2.2.1 _ rfl)
    · rename_i raw _ heq
      cases ts with
      | nil => cases heq
      | cons t _ => cases t <;> simp [ofTerminal] at heq; exact False.elim ((irir_head_ne hiri).2.2.2.1 _ rfl)
    · rcases parseIRI_complete hiri hwf hpm with ⟨st', hp, hwf', hpm', hb⟩ | ⟨hb, herr⟩
      · exact Or.inl ⟨st', by simp [hp, bind, Except.bind], hwf', hpm', hb⟩
      · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩

private theorem parseEntity_sound {ts rem : List Token} {st st' : ExpandState} {d : EntityDecl}
    (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseEntity ts st = .ok (d, rem, st')) :
    EntityG IRIR st.prefixes (ts.map toTerminal) (rem.map toTerminal) d ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  unfold parseEntity at h
  split at h
  · rename_i k rest
    cases hk : entityKindOfKeyword k with
    | none => simp [hk] at h
    | some kind =>
      simp only [hk] at h
      obtain ⟨⟨iri, rem1, st1⟩, hp, hret⟩ := except_bind_ok' h
      have hnc2 := noColonPrefixes_tail (noColonPrefixes_tail hnc)
      obtain ⟨hiri, hwf', hpm, hb, hnc'⟩ := parseIRI_sound hwf hnc2 hp
      cases rem1 with
      | nil => simp at hret
      | cons t rem2 =>
        cases t <;> simp only at hret
        all_goals try cases hret
        have hnc'' := noColonPrefixes_tail hnc'
        unfold entityKindOfKeyword at hk
        split at hk <;> try cases hk
        · exact ⟨.cls hiri, hwf', hpm, hb, hnc''⟩
        · exact ⟨.datatype hiri, hwf', hpm, hb, hnc''⟩
        · exact ⟨.objectProperty hiri, hwf', hpm, hb, hnc''⟩
        · exact ⟨.dataProperty hiri, hwf', hpm, hb, hnc''⟩
        · exact ⟨.annotationProperty hiri, hwf', hpm, hb, hnc''⟩
        · exact ⟨.namedIndividual hiri, hwf', hpm, hb, hnc''⟩
  · cases h
  · cases h

private theorem parseEntity_complete {pm : PrefixMap} {ts rem : List Terminal} {d : EntityDecl}
    {st : ExpandState} (h : EntityG IRIR pm ts rem d) (hwf : StateWF st)
    (hpm : st.prefixes = pm) :
    (∃ st', parseEntity (ts.map ofTerminal) st = .ok (d, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseEntity (ts.map ofTerminal) st) := by
  cases h with
  | cls hiri | datatype hiri | objectProperty hiri | dataProperty hiri
  | annotationProperty hiri | namedIndividual hiri =>
    simp only [List.map_cons, ofTerminal, parseEntity, entityKindOfKeyword]
    rcases parseIRI_complete hiri hwf hpm with ⟨st', hp, hwf', hpm', hb⟩ | ⟨hb, herr⟩
    · exact Or.inl ⟨st', by simp [hp, bind, Except.bind, List.map_cons, ofTerminal], hwf', hpm', hb⟩
    · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩

private theorem parseSWRLIArg_sound {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {a : SWRL.IArg}
    (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseSWRLIArg docId ts st = .ok (a, rem, st')) :
    SWRLIArgG IRIR docId st.prefixes (ts.map toTerminal) (rem.map toTerminal) a ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  unfold parseSWRLIArg at h
  split at h
  · rename_i rest
    obtain ⟨⟨v, rem1, st1⟩, hp, hret⟩ := except_bind_ok' h
    obtain ⟨hiri, hwf', hpm, hb, hnc'⟩ :=
      parseIRI_sound hwf (noColonPrefixes_tail (noColonPrefixes_tail hnc)) hp
    cases rem1 with
    | nil => simp at hret
    | cons t rem2 =>
      cases t <;> simp only at hret
      all_goals try cases hret
      exact ⟨.var hiri, hwf', hpm, hb, noColonPrefixes_tail hnc'⟩
  · cases h
  · obtain ⟨⟨ind, rem1, st1⟩, hp, hret⟩ := except_bind_ok' h
    injection hret with h'; injection h' with h1 h2; injection h2 with h2 h3
    subst h1; subst h2; subst h3
    obtain ⟨hind, hwf', hpm, hb, hnc'⟩ := parseIndividual_sound hwf hnc hp
    exact ⟨.ind hind, hwf', hpm, hb, hnc'⟩

private theorem parseSWRLIArg_complete {docId : String} {pm : PrefixMap}
    {ts rem : List Terminal} {a : SWRL.IArg} {st : ExpandState}
    (h : SWRLIArgG IRIR docId pm ts rem a) (hwf : StateWF st) (hpm : st.prefixes = pm) :
    (∃ st', parseSWRLIArg docId (ts.map ofTerminal) st = .ok (a, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseSWRLIArg docId (ts.map ofTerminal) st) := by
  cases h with
  | var hiri =>
    simp only [List.map_cons, ofTerminal, parseSWRLIArg]
    rcases parseIRI_complete hiri hwf hpm with ⟨st', hp, hwf', hpm', hb⟩ | ⟨hb, herr⟩
    · exact Or.inl ⟨st', by simp [hp, bind, Except.bind, List.map_cons, ofTerminal], hwf', hpm', hb⟩
    · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩
  | ind hind =>
    unfold parseSWRLIArg
    split
    · rename_i _ heq
      cases hind with
      | anon => simp [ofTerminal] at heq
      | named hiri =>
        cases ts with
        | nil => cases heq
        | cons t _ => cases t <;> simp [ofTerminal] at heq; exact False.elim ((irir_head_ne hiri).2.2.2.2 _ rfl)
    · rename_i _ heq
      cases hind with
      | anon => simp [ofTerminal] at heq
      | named hiri =>
        cases ts with
        | nil => cases heq
        | cons t _ => cases t <;> simp [ofTerminal] at heq; exact False.elim ((irir_head_ne hiri).2.2.2.2 _ rfl)
    · rcases parseIndividual_complete hind hwf hpm with ⟨st', hp, hwf', hpm', hb⟩ | ⟨hb, herr⟩
      · exact Or.inl ⟨st', by simp [hp, bind, Except.bind], hwf', hpm', hb⟩
      · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩

private theorem parseSWRLDArg_sound {ts rem : List Token} {st st' : ExpandState} {a : SWRL.DArg}
    (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseSWRLDArg ts st = .ok (a, rem, st')) :
    SWRLDArgG IRIR st.prefixes (ts.map toTerminal) (rem.map toTerminal) a ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  unfold parseSWRLDArg at h
  split at h
  · rename_i rest
    obtain ⟨⟨v, rem1, st1⟩, hp, hret⟩ := except_bind_ok' h
    obtain ⟨hiri, hwf', hpm, hb, hnc'⟩ :=
      parseIRI_sound hwf (noColonPrefixes_tail (noColonPrefixes_tail hnc)) hp
    cases rem1 with
    | nil => simp at hret
    | cons t rem2 =>
      cases t <;> simp only at hret
      all_goals try cases hret
      exact ⟨.var hiri, hwf', hpm, hb, noColonPrefixes_tail hnc'⟩
  · cases h
  · obtain ⟨⟨l, rem1, st1⟩, hp, hret⟩ := except_bind_ok' h
    injection hret with h'; injection h' with h1 h2; injection h2 with h2 h3
    subst h1; subst h2; subst h3
    obtain ⟨hlit, hwf', hpm, hb, hnc'⟩ := parseLiteral_sound hwf hnc hp
    exact ⟨.lit hlit, hwf', hpm, hb, hnc'⟩

private theorem parseSWRLDArg_complete {pm : PrefixMap} {ts rem : List Terminal} {a : SWRL.DArg}
    {st : ExpandState} (h : SWRLDArgG IRIR pm ts rem a) (hwf : StateWF st)
    (hpm : st.prefixes = pm) :
    (∃ st', parseSWRLDArg (ts.map ofTerminal) st = .ok (a, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseSWRLDArg (ts.map ofTerminal) st) := by
  cases h with
  | var hiri =>
    simp only [List.map_cons, ofTerminal, parseSWRLDArg]
    rcases parseIRI_complete hiri hwf hpm with ⟨st', hp, hwf', hpm', hb⟩ | ⟨hb, herr⟩
    · exact Or.inl ⟨st', by simp [hp, bind, Except.bind, List.map_cons, ofTerminal], hwf', hpm', hb⟩
    · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩
  | lit hlit =>
    have hqt : ∃ raw rest', ts = .quotedStr raw :: rest' := by
      cases hlit <;> exact ⟨_, _, rfl⟩
    obtain ⟨raw, rest', rfl⟩ := hqt
    have hval : parseSWRLDArg ((Terminal.quotedStr raw :: rest').map ofTerminal) st =
        (parseLiteral ((Terminal.quotedStr raw :: rest').map ofTerminal) st >>=
          fun (l, rem', st') => .ok (.lit l, rem', st')) := rfl
    rw [hval]
    rcases parseLiteral_complete hlit hwf hpm with ⟨st', hp, hwf', hpm', hb⟩ | ⟨hb, herr⟩
    · exact Or.inl ⟨st', by simp only [hp, bind, Except.bind], hwf', hpm', hb⟩
    · exact Or.inr ⟨hb, by simp only [herr, bind, Except.bind]⟩

private theorem expectRParenTok_iff {ctx : String} {ts rem : List Token} :
    expectRParenTok ctx ts = .ok rem ↔ ts = .rparen :: rem := by
  cases ts with
  | nil => simp [expectRParenTok]
  | cons t rest => cases t <;> simp [expectRParenTok]

private theorem expectKwLParen_iff {kw : String} {ts rem : List Token} :
    expectKwLParen kw ts = .ok rem ↔ ts = .keyword kw :: .lparen :: rem := by
  cases ts with
  | nil => simp [expectKwLParen]
  | cons t1 rest1 =>
    cases rest1 with
    | nil => cases t1 <;> simp [expectKwLParen]
    | cons t2 rest2 =>
      cases t1 <;> cases t2 <;> simp [expectKwLParen]
      rename_i k
      by_cases hk : k = kw
      · subst hk; simp
      · simp [hk]

/-! ### 4. Extension E3: Balanced Annotations (`skipBalancedLoop`, `skipBalanced`, `skipAnnotations`) -/

private theorem skipBalancedLoop_zero_len_le {ts rem : List Token}
    (h : skipBalancedLoop 0 ts = .ok rem) : rem.length ≤ ts.length := by
  have hgo : ∀ (d : Nat) (xs r : List Token), skipBalancedLoop d xs = .ok r →
      r.length ≤ xs.length := by
    intro d xs
    induction xs generalizing d with
    | nil => intro r h; simp [skipBalancedLoop] at h
    | cons t rest ih =>
      intro r h
      cases t <;> simp only [skipBalancedLoop] at h
      · exact Nat.le_succ_of_le (ih _ _ h)
      · split at h
        · injection h with hr; subst hr; exact Nat.le_refl _
        · exact Nat.le_succ_of_le (ih _ _ h)
      all_goals exact Nat.le_succ_of_le (ih _ _ h)
  exact hgo 0 ts rem h

private theorem skipBalancedLoop_succ_iff_aux (n : Nat) :
    ∀ (d : Nat) (ts rem : List Token), ts.length ≤ n →
      (skipBalancedLoop (d + 1) ts = .ok rem ↔
       ∃ ts1, skipBalancedLoop 0 ts = .ok (.rparen :: ts1) ∧ skipBalancedLoop d ts1 = .ok rem) := by
  induction n with
  | zero =>
    intro d ts rem hlen
    cases ts with
    | nil => simp [skipBalancedLoop]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro d ts rem hlen
    cases ts with
    | nil => simp [skipBalancedLoop]
    | cons t rest =>
      have hrest : rest.length ≤ n := by simp only [List.length_cons] at hlen; omega
      cases t with
      | rparen => simp [skipBalancedLoop]
      | lparen =>
        simp only [skipBalancedLoop]
        rw [ih (d + 1) rest rem hrest]
        constructor
        · rintro ⟨ts1, h0, h1⟩
          have hle1 := skipBalancedLoop_zero_len_le h0
          have hts1 : ts1.length ≤ n := by simp only [List.length_cons] at hle1; omega
          obtain ⟨ts2, h2, h3⟩ := (ih d ts1 rem hts1).mp h1
          exact ⟨ts2, (ih 0 rest (.rparen :: ts2) hrest).mpr ⟨ts1, h0, h2⟩, h3⟩
        · rintro ⟨ts2, h0, h3⟩
          obtain ⟨ts1, h1, h2⟩ := (ih 0 rest (.rparen :: ts2) hrest).mp h0
          have hle1 := skipBalancedLoop_zero_len_le h1
          have hts1 : ts1.length ≤ n := by simp only [List.length_cons] at hle1; omega
          exact ⟨ts1, h1, (ih d ts1 rem hts1).mpr ⟨ts2, h2, h3⟩⟩
      | _ =>
        simp only [skipBalancedLoop]
        exact ih d rest rem hrest

private theorem skipBalancedLoop_succ_iff (d : Nat) (ts rem : List Token) :
    skipBalancedLoop (d + 1) ts = .ok rem ↔
    ∃ ts1, skipBalancedLoop 0 ts = .ok (.rparen :: ts1) ∧ skipBalancedLoop d ts1 = .ok rem :=
  skipBalancedLoop_succ_iff_aux ts.length d ts rem (Nat.le_refl _)

private theorem skipBalancedLoop_sound_aux (n : Nat) :
    ∀ {ts rem : List Token}, ts.length ≤ n → NoColonPrefixes ts →
      skipBalancedLoop 0 ts = .ok rem →
      ∃ rem', rem = .rparen :: rem' ∧
        BalancedR (ts.map toTerminal) (.rparen :: rem'.map toTerminal) ∧
        NoColonPrefixes rem' := by
  induction n with
  | zero =>
    intro ts rem hlen _ h
    cases ts with
    | nil => simp [skipBalancedLoop] at h
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ts rem hlen hnc h
    cases ts with
    | nil => simp [skipBalancedLoop] at h
    | cons t rest =>
      cases t with
      | rparen =>
        simp only [skipBalancedLoop, beq_self_eq_true, ↓reduceIte] at h
        injection h with hr; subst hr
        exact ⟨rest, rfl, .nil rfl, noColonPrefixes_tail hnc⟩
      | lparen =>
        simp only [skipBalancedLoop] at h
        obtain ⟨ts1, h1, h2⟩ := (skipBalancedLoop_succ_iff 0 rest rem).mp h
        have hle1 := skipBalancedLoop_zero_len_le h1
        obtain ⟨ts1', heq1, hb1, hnc1⟩ :=
          ih (by simp only [List.length_cons] at hlen; omega) (noColonPrefixes_tail hnc) h1
        injection heq1 with _ hts1; subst hts1
        obtain ⟨rem', rfl, hb2, hnc2⟩ :=
          ih (by simp only [List.length_cons] at hlen hle1; omega) hnc1 h2
        exact ⟨rem', rfl, .paren hb1 hb2, hnc2⟩
      | _ =>
        simp only [skipBalancedLoop] at h
        obtain ⟨rem', rfl, hb, hnc'⟩ :=
          ih (by simp only [List.length_cons] at hlen; omega) (noColonPrefixes_tail hnc) h
        exact ⟨rem', rfl, .atom (by simp [toTerminal]) (by simp [toTerminal]) hb, hnc'⟩

private theorem skipBalancedLoop_complete_aux {ts rem0 : List Terminal}
    (h : BalancedR ts rem0) :
    ∀ rem, rem0 = .rparen :: rem →
      skipBalancedLoop 0 (ts.map ofTerminal) = .ok (.rparen :: rem.map ofTerminal) := by
  induction h with
  | @nil ts hhd =>
    intro rem hrem
    subst hrem
    rfl
  | paren hb1 hb2 ih1 ih2 =>
    intro rem hrem
    simp only [List.map_cons, ofTerminal, skipBalancedLoop]
    exact (skipBalancedLoop_succ_iff 0 _ _).mpr ⟨_, ih1 _ rfl, ih2 rem hrem⟩
  | @atom t ts rem0 h1 h2 hb ih =>
    intro rem hrem
    cases t with
    | lparen => exact False.elim (h1 rfl)
    | rparen => exact False.elim (h2 rfl)
    | _ =>
      simp only [List.map_cons, ofTerminal, skipBalancedLoop]
      exact ih rem hrem

private theorem skipBalancedLoop_complete {ts rem : List Terminal}
    (h : BalancedR ts (.rparen :: rem)) :
    skipBalancedLoop 0 (ts.map ofTerminal) = .ok (.rparen :: rem.map ofTerminal) :=
  skipBalancedLoop_complete_aux h rem rfl

private theorem skipBalanced_sound {ts rem : List Token} (hnc : NoColonPrefixes ts)
    (h : skipBalanced ts = .ok rem) :
    ∃ rest, ts = .lparen :: rest ∧
      BalancedR (rest.map toTerminal) (.rparen :: rem.map toTerminal) ∧
      NoColonPrefixes rem := by
  cases ts with
  | nil => simp [skipBalanced] at h
  | cons t rest =>
    cases t <;> simp only [skipBalanced] at h
    all_goals try cases h
    cases hs : skipBalancedLoop 0 rest with
    | error e => simp [hs] at h
    | ok r =>
      simp only [hs] at h
      obtain ⟨rem', rfl, hb, hnc'⟩ :=
        skipBalancedLoop_sound_aux rest.length (Nat.le_refl _) (noColonPrefixes_tail hnc) hs
      simp only at h
      injection h with hr; subst hr
      exact ⟨rest, rfl, hb, hnc'⟩

private theorem skipBalanced_complete {rest rem : List Terminal}
    (h : BalancedR rest (.rparen :: rem)) :
    skipBalanced (.lparen :: rest.map ofTerminal) = .ok (rem.map ofTerminal) := by
  simp only [skipBalanced, skipBalancedLoop_complete h]

private theorem skipAnnotations_sound_aux (n : Nat) :
    ∀ {ts rem : List Token}, ts.length ≤ n → NoColonPrefixes ts →
      skipAnnotations ts = .ok rem →
      AnnotationsR (ts.map toTerminal) (rem.map toTerminal) ∧ NoColonPrefixes rem := by
  induction n with
  | zero =>
    intro ts rem hlen hnc h
    cases ts with
    | nil =>
      simp [skipAnnotations] at h; subst h
      exact ⟨.nil (by simp), hnc⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ts rem hlen hnc h
    unfold skipAnnotations at h
    split at h
    · rename_i rest
      split at h
      · cases h
      · rename_i rem1 hs
        obtain ⟨rest1, heq, hb, hnc1⟩ := skipBalanced_sound (noColonPrefixes_tail hnc) hs
        subst heq
        have hle : rem1.length < rest1.length + 1 := by
          have hr : skipBalancedLoop 0 rest1 = .ok (.rparen :: rem1) := by
            simp only [skipBalanced] at hs
            cases hloop : skipBalancedLoop 0 rest1 with
            | error _ => simp [hloop] at hs
            | ok r =>
              cases r with
              | nil => simp [hloop] at hs
              | cons t0 r0 =>
                cases t0 <;> simp [hloop] at hs
                subst hs; rfl
          have := skipBalancedLoop_zero_len_le hr; simp at this; omega
        obtain ⟨hann, hnc2⟩ := ih (by simp only [List.length_cons] at hlen; omega) hnc1 h
        exact ⟨.cons (.mk hb) hann, hnc2⟩
    · rename_i hne
      injection h with hr; subst hr
      refine ⟨.nil ?_, hnc⟩
      cases ts with
      | nil => simp
      | cons t rest =>
        cases t with
        | keyword k =>
          simp only [List.map_cons, toTerminal, List.head?_cons]
          intro hk; injection hk with hk'; injection hk' with hk''; subst hk''; exact hne rest rfl
        | _ => simp [toTerminal]

private theorem skipAnnotations_sound {ts rem : List Token} (hnc : NoColonPrefixes ts)
    (h : skipAnnotations ts = .ok rem) :
    AnnotationsR (ts.map toTerminal) (rem.map toTerminal) ∧ NoColonPrefixes rem :=
  skipAnnotations_sound_aux ts.length (Nat.le_refl _) hnc h

private theorem skipAnnotations_complete {ts rem : List Terminal}
    (h : AnnotationsR ts rem) :
    skipAnnotations (ts.map ofTerminal) = .ok (rem.map ofTerminal) := by
  induction h with
  | @nil ts hhd =>
    cases ts with
    | nil => unfold skipAnnotations; rfl
    | cons t rest =>
      cases t with
      | keyword k =>
        have hk : k ≠ "Annotation" := fun heq => hhd (by simp [heq])
        unfold skipAnnotations
        simp [ofTerminal, hk]
      | _ => unfold skipAnnotations; simp [ofTerminal]
  | cons ha _ ih =>
    cases ha with
    | mk hb =>
      unfold skipAnnotations
      simp only [List.map_cons, ofTerminal]
      split
      · rename_i e h'; rw [skipBalanced_complete hb] at h'; cases h'
      · rename_i rem1 h'
        rw [skipBalanced_complete hb] at h'; injection h' with h''; subst h''
        exact ih

/-! ### 5. Generic Combinators (`parseManyUntilRParen` and `parseAtLeastTwo`) -/

private theorem parseManyUntilRParen_sound_aux {α : Type}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length}
    {P : PrefixMap → List Terminal → List Terminal → α → Prop}
    (hpSound : ∀ {ts rem st st' a}, StateWF st → NoColonPrefixes ts →
      p ts st = .ok (a, rem, st') →
      P st.prefixes (ts.map toTerminal) (rem.map toTerminal) a ∧
      StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
      NoColonPrefixes rem)
    (n : Nat) :
    ∀ {acc xs : List α} {ts rem : List Token} {st st' : ExpandState},
      ts.length ≤ n → StateWF st → NoColonPrefixes ts →
      parseManyUntilRParen p hdec acc ts st = .ok (xs, rem, st') →
      ∃ tail, xs = acc.reverse ++ tail ∧
        ManyP (P st.prefixes) (fun t => t.head? = some .rparen)
          (ts.map toTerminal) (.rparen :: rem.map toTerminal) tail ∧
        StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
        NoColonPrefixes rem := by
  induction n with
  | zero =>
    intro acc xs ts rem st st' hlen hwf hnc h
    cases ts with
    | nil =>
      unfold parseManyUntilRParen at h
      split at h
      · cases h
      · rename_i x rem1 st1 hp
        have := hdec [] st x rem1 st1 hp; simp at this
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro acc xs ts rem st st' hlen hwf hnc h
    unfold parseManyUntilRParen at h
    split at h
    · rename_i rest
      injection h with h'; injection h' with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      exact ⟨[], by simp, .nil rfl, hwf, rfl, rfl, noColonPrefixes_tail hnc⟩
    · split at h
      · cases h
      · rename_i x rem1 st1 hp
        have hlt := hdec _ st x rem1 st1 hp
        obtain ⟨hP, hwf1, hpm1, hb1, hnc1⟩ := hpSound hwf hnc hp
        obtain ⟨tail, hxs, hmany, hwf2, hpm2, hb2, hnc2⟩ :=
          ih (by omega) hwf1 hnc1 h
        rw [hpm1] at hmany
        exact ⟨x :: tail, by simpa [List.reverse_cons, List.append_assoc] using hxs,
          .cons hP hmany, hwf2, hpm2.trans hpm1, hb2.trans hb1, hnc2⟩

private theorem parseManyUntilRParen_sound {α : Type}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length}
    {P : PrefixMap → List Terminal → List Terminal → α → Prop}
    (hpSound : ∀ {ts rem st st' a}, StateWF st → NoColonPrefixes ts →
      p ts st = .ok (a, rem, st') →
      P st.prefixes (ts.map toTerminal) (rem.map toTerminal) a ∧
      StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
      NoColonPrefixes rem)
    {xs : List α} {ts rem : List Token} {st st' : ExpandState}
    (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseManyUntilRParen p hdec [] ts st = .ok (xs, rem, st')) :
    ManyP (P st.prefixes) (fun t => t.head? = some .rparen)
      (ts.map toTerminal) (.rparen :: rem.map toTerminal) xs ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  obtain ⟨tail, hxs, hmany, hwf', hpm', hb', hnc'⟩ :=
    parseManyUntilRParen_sound_aux hpSound ts.length (Nat.le_refl _) hwf hnc h
  simp at hxs; subst hxs
  exact ⟨hmany, hwf', hpm', hb', hnc'⟩

private theorem parseManyUntilRParen_complete_aux {α : Type}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length}
    {P : PrefixMap → List Terminal → List Terminal → α → Prop}
    (hpNeRP : ∀ {pm ts rem a}, P pm ts rem a → ts.head? ≠ some .rparen)
    (hpComp : ∀ {pm ts rem a st}, P pm ts rem a → StateWF st → st.prefixes = pm →
      (∃ st', p (ts.map ofTerminal) st = .ok (a, rem.map ofTerminal, st') ∧
        StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
      IsBudgetErr st.iriBudget (p (ts.map ofTerminal) st))
    {pm : PrefixMap} {ts rem0 : List Terminal} {xs : List α}
    (h : ManyP (P pm) (fun t => t.head? = some .rparen) ts rem0 xs) :
    ∀ rem, rem0 = .rparen :: rem →
    ∀ acc st, StateWF st → st.prefixes = pm →
      (∃ st', parseManyUntilRParen p hdec acc (ts.map ofTerminal) st =
          .ok (acc.reverse ++ xs, rem.map ofTerminal, st') ∧
        StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
      IsBudgetErr st.iriBudget (parseManyUntilRParen p hdec acc (ts.map ofTerminal) st) := by
  induction h with
  | @nil ts hhd =>
    intro rem hrem acc st hwf hpm
    subst hrem
    unfold parseManyUntilRParen
    exact Or.inl ⟨st, by simp [ofTerminal], hwf, hpm, rfl⟩
  | @cons ts ts1 _ x xs hP _ ih =>
    intro rem hrem acc st hwf hpm
    have hne : ts.head? ≠ some .rparen := hpNeRP hP
    have hnotRP : ∀ r, ts.map ofTerminal ≠ .rparen :: r := by
      intro r heq
      cases ts with
      | nil => cases heq
      | cons t rest =>
        cases t <;> simp [ofTerminal] at heq
        exact hne rfl
    unfold parseManyUntilRParen
    split
    · rename_i r heq; exact False.elim (hnotRP r heq)
    · rcases hpComp hP hwf hpm with ⟨st1, hp, hwf1, hpm1, hb1⟩ | ⟨hb, herr⟩
      · split
        · rename_i e h'; rw [hp] at h'; cases h'
        · rename_i x' rem' st' h'
          rw [hp] at h'
          injection h' with h''; injection h'' with hx h'''; injection h''' with hrem' hst
          subst hx; subst hrem'; subst hst
          rcases ih rem hrem (x :: acc) st1 hwf1 hpm1 with ⟨st2, hm, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
          · exact Or.inl ⟨st2, by simpa [List.reverse_cons, List.append_assoc] using hm,
              hwf2, hpm2, hb2.trans hb1⟩
          · exact Or.inr ⟨hb1 ▸ hb2, herr2⟩
      · split
        · rename_i e h'; rw [herr] at h'; injection h' with he; subst he
          exact Or.inr ⟨hb, rfl⟩
        · rename_i _ _ _ h'; rw [herr] at h'; cases h'

private theorem parseManyUntilRParen_complete {α : Type}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length}
    {P : PrefixMap → List Terminal → List Terminal → α → Prop}
    (hpNeRP : ∀ {pm ts rem a}, P pm ts rem a → ts.head? ≠ some .rparen)
    (hpComp : ∀ {pm ts rem a st}, P pm ts rem a → StateWF st → st.prefixes = pm →
      (∃ st', p (ts.map ofTerminal) st = .ok (a, rem.map ofTerminal, st') ∧
        StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
      IsBudgetErr st.iriBudget (p (ts.map ofTerminal) st))
    {pm : PrefixMap} {ts rem : List Terminal} {xs : List α}
    (h : ManyP (P pm) (fun t => t.head? = some .rparen) ts (.rparen :: rem) xs)
    (acc : List α) (st : ExpandState) (hwf : StateWF st) (hpm : st.prefixes = pm) :
    (∃ st', parseManyUntilRParen p hdec acc (ts.map ofTerminal) st =
        .ok (acc.reverse ++ xs, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseManyUntilRParen p hdec acc (ts.map ofTerminal) st) :=
  parseManyUntilRParen_complete_aux hpNeRP hpComp h rem rfl acc st hwf hpm

private theorem parseManyUntilRParen_len_lt_aux {α : Type}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length} (n : Nat) :
    ∀ {acc xs : List α} {ts rem : List Token} {st st' : ExpandState},
      ts.length ≤ n → parseManyUntilRParen p hdec acc ts st = .ok (xs, rem, st') →
      rem.length < ts.length := by
  induction n with
  | zero =>
    intro acc xs ts rem st st' hlen h
    cases ts with
    | nil =>
      rw [parseManyUntilRParen.eq_def] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i x rem1 st1 hp; have := hdec [] st x rem1 st1 hp; simp at this
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro acc xs ts rem st st' hlen h
    rw [parseManyUntilRParen.eq_def] at h
    split at h
    · injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
    · split at h
      · cases h
      · rename_i x rem1 st1 hp
        have hlt := hdec _ st x rem1 st1 hp
        exact Nat.lt_trans (ih (by omega) h) hlt

private theorem parseAtLeastTwo_sound {α : Type} {ctx : String}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length}
    {P : PrefixMap → List Terminal → List Terminal → α → Prop}
    (hpSound : ∀ {ts rem st st' a}, StateWF st → NoColonPrefixes ts →
      p ts st = .ok (a, rem, st') →
      P st.prefixes (ts.map toTerminal) (rem.map toTerminal) a ∧
      StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
      NoColonPrefixes rem)
    {xs : List α} {ts rem : List Token} {st st' : ExpandState}
    (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseAtLeastTwo ctx p hdec ts st = .ok (xs, rem, st')) :
    ∃ x1 x2 rest xs1 xs2, xs = x1 :: x2 :: rest ∧
      P st.prefixes (ts.map toTerminal) xs1 x1 ∧
      P st.prefixes xs1 xs2 x2 ∧
      ManyP (P st.prefixes) (fun t => t.head? = some .rparen)
        xs2 (.rparen :: rem.map toTerminal) rest ∧
      StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
      NoColonPrefixes rem := by
  unfold parseAtLeastTwo at h
  split at h
  · cases h
  · obtain ⟨⟨x1, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨hP1, hwf1, hpm1, hb1, hnc1⟩ := hpSound hwf hnc h1
    cases rem1 with
    | nil =>
      obtain ⟨⟨x2, rem2, st2⟩, h2, _⟩ := except_bind_ok' h
      have := hdec [] st1 x2 rem2 st2 h2; simp at this
    | cons t1 rem1' =>
      cases t1 with
      | rparen => cases h
      | _ =>
        obtain ⟨⟨x2, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
        obtain ⟨⟨rest, rem3, st3⟩, h3, h⟩ := except_bind_ok' h
        injection h with h'; injection h' with hxs h''; injection h'' with hr hs
        subst hxs; subst hr; subst hs
        obtain ⟨hP2, hwf2, hpm2, hb2, hnc2⟩ := hpSound hwf1 hnc1 h2
        obtain ⟨hmany, hwf3, hpm3, hb3, hnc3⟩ :=
          parseManyUntilRParen_sound hpSound hwf2 hnc2 h3
        rw [hpm1] at hP2
        rw [hpm2, hpm1] at hmany
        exact ⟨x1, x2, rest, _, _, rfl, hP1, hP2, hmany, hwf3,
          hpm3.trans (hpm2.trans hpm1), hb3.trans (hb2.trans hb1), hnc3⟩

private theorem parseAtLeastTwo_complete {α : Type} {ctx : String}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length}
    {P : PrefixMap → List Terminal → List Terminal → α → Prop}
    (hpNeRP : ∀ {pm ts rem a}, P pm ts rem a → ts.head? ≠ some .rparen)
    (hpComp : ∀ {pm ts rem a st}, P pm ts rem a → StateWF st → st.prefixes = pm →
      (∃ st', p (ts.map ofTerminal) st = .ok (a, rem.map ofTerminal, st') ∧
        StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
      IsBudgetErr st.iriBudget (p (ts.map ofTerminal) st))
    {pm : PrefixMap} {ts ts1 ts2 rem : List Terminal} {x1 x2 : α} {xs : List α}
    {st : ExpandState}
    (h1 : P pm ts ts1 x1) (h2 : P pm ts1 ts2 x2)
    (h3 : ManyP (P pm) (fun t => t.head? = some .rparen) ts2 (.rparen :: rem) xs)
    (hwf : StateWF st) (hpm : st.prefixes = pm) :
    (∃ st', parseAtLeastTwo ctx p hdec (ts.map ofTerminal) st =
        .ok (x1 :: x2 :: xs, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseAtLeastTwo ctx p hdec (ts.map ofTerminal) st) := by
  have hnotRP : ∀ (l : List Terminal) (r : List Token), l.head? ≠ some .rparen →
      l.map ofTerminal ≠ .rparen :: r := by
    intro l r hne heq
    cases l with
    | nil => cases heq
    | cons t rest => cases t <;> simp [ofTerminal] at heq; exact hne rfl
  unfold parseAtLeastTwo
  split
  · rename_i r heq; exact False.elim (hnotRP ts r (hpNeRP h1) heq)
  · rcases hpComp h1 hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb, herr⟩
    · simp only [hp1, bind, Except.bind]
      split
      · rename_i r heq; exact False.elim (hnotRP ts1 r (hpNeRP h2) heq)
      · rcases hpComp h2 hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2]
          rcases parseManyUntilRParen_complete (hdec := hdec) hpNeRP hpComp h3 [] st2 hwf2 hpm2 with
            ⟨st3, hp3, hwf3, hpm3, hb3⟩ | ⟨hb3, herr3⟩
          · simp only [List.reverse_nil, List.nil_append] at hp3
            simp only [hp3]
            exact Or.inl ⟨st3, rfl, hwf3, hpm3, hb3.trans (hb2.trans hb1)⟩
          · exact Or.inr ⟨(hb2.trans hb1) ▸ hb3, by simp [herr3]⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
    · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩

/-! ### 6. Recursive Parsers (`parseDataRange` and `parseClassExpr`) -/

private theorem parseDataRangeCore_sound_aux (n : Nat) :
    (∀ {ts rem : List Token} {hlt : rem.length < ts.length} {st st' : ExpandState} {d : DataRange},
      ts.length ≤ n → StateWF st → NoColonPrefixes ts →
      parseDataRangeCore ts st = .ok (d, ⟨rem, hlt⟩, st') →
      DataRangeG IRIR st.prefixes (ts.map toTerminal) (rem.map toTerminal) d ∧
      StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
      NoColonPrefixes rem) ∧
    (∀ {bound : Nat} {acc ds : List DataRange} {ts rem : List Token}
      {hb : ts.length ≤ bound} {hlt : rem.length < bound} {st st' : ExpandState},
      ts.length ≤ n → StateWF st → NoColonPrefixes ts →
      parseDataRangesLoop bound acc ts hb st = .ok (ds, ⟨rem, hlt⟩, st') →
      ∃ tail, ds = acc.reverse ++ tail ∧
        DataRangesG IRIR st.prefixes (ts.map toTerminal) (.rparen :: rem.map toTerminal) tail ∧
        StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
        NoColonPrefixes rem) := by
  induction n with
  | zero =>
    constructor
    · intro ts rem hlt _ _ _ hlen _ _ _
      omega
    · intro bound acc ds ts rem hb hlt st st' hlen _ _ h
      cases ts with
      | nil =>
        unfold parseDataRangesLoop at h
        split at h
        · cases h
        · rename_i d rem1 h1 _ _; omega
      | cons _ _ => simp at hlen
  | succ n ih =>
    obtain ⟨ihCore, ihLoop⟩ := ih
    have hCore : ∀ {ts rem : List Token} {hlt : rem.length < ts.length}
        {st st' : ExpandState} {d : DataRange},
        ts.length ≤ n + 1 → StateWF st → NoColonPrefixes ts →
        parseDataRangeCore ts st = .ok (d, ⟨rem, hlt⟩, st') →
        DataRangeG IRIR st.prefixes (ts.map toTerminal) (rem.map toTerminal) d ∧
        StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
        NoColonPrefixes rem := by
      intro ts rem hlt st st' d hlen hwf hnc h
      unfold parseDataRangeCore at h
      split at h
      -- DataIntersectionOf
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        cases h1 : parseDataRangeCore rest st with
        | error _ => simp [h1] at h
        | ok res1 =>
          obtain ⟨d1, ⟨rem1, hlt1⟩, st1⟩ := res1; simp only [h1] at h
          cases h2 : parseDataRangeCore rem1 st1 with
          | error _ => simp [h2] at h
          | ok res2 =>
            obtain ⟨d2, ⟨rem2, hlt2⟩, st2⟩ := res2; simp only [h2] at h
            cases h3 : parseDataRangesLoop (rest.length + 2) [] rem2 (by omega) st2 with
            | error _ => simp [h3] at h
            | ok res3 =>
              obtain ⟨ds, ⟨rem3, hlt3⟩, st3⟩ := res3; simp only [h3] at h
              injection h with h'; injection h' with hd h''; injection h'' with hrem hst
              injection hrem with hrem; subst hd; subst hrem; subst hst
              have hlenR : rest.length ≤ n := by simp only [List.length_cons] at hlen; omega
              obtain ⟨hd1, hwf1, hpm1, hb1, hnc1⟩ := ihCore hlenR hwf hncR h1
              obtain ⟨hd2, hwf2, hpm2, hb2, hnc2⟩ := ihCore (by omega) hwf1 hnc1 h2
              obtain ⟨tail, hds, hdsG, hwf3, hpm3, hb3, hnc3⟩ := ihLoop (by omega) hwf2 hnc2 h3
              simp at hds; subst hds
              rw [hpm1] at hd2; rw [hpm2, hpm1] at hdsG
              rw [foldDataIntersection_eq]
              exact ⟨.intersection hd1 hd2 hdsG, hwf3, hpm3.trans (hpm2.trans hpm1),
                hb3.trans (hb2.trans hb1), hnc3⟩
      · cases h
      -- DataUnionOf
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        cases h1 : parseDataRangeCore rest st with
        | error _ => simp [h1] at h
        | ok res1 =>
          obtain ⟨d1, ⟨rem1, hlt1⟩, st1⟩ := res1; simp only [h1] at h
          cases h2 : parseDataRangeCore rem1 st1 with
          | error _ => simp [h2] at h
          | ok res2 =>
            obtain ⟨d2, ⟨rem2, hlt2⟩, st2⟩ := res2; simp only [h2] at h
            cases h3 : parseDataRangesLoop (rest.length + 2) [] rem2 (by omega) st2 with
            | error _ => simp [h3] at h
            | ok res3 =>
              obtain ⟨ds, ⟨rem3, hlt3⟩, st3⟩ := res3; simp only [h3] at h
              injection h with h'; injection h' with hd h''; injection h'' with hrem hst
              injection hrem with hrem; subst hd; subst hrem; subst hst
              have hlenR : rest.length ≤ n := by simp only [List.length_cons] at hlen; omega
              obtain ⟨hd1, hwf1, hpm1, hb1, hnc1⟩ := ihCore hlenR hwf hncR h1
              obtain ⟨hd2, hwf2, hpm2, hb2, hnc2⟩ := ihCore (by omega) hwf1 hnc1 h2
              obtain ⟨tail, hds, hdsG, hwf3, hpm3, hb3, hnc3⟩ := ihLoop (by omega) hwf2 hnc2 h3
              simp at hds; subst hds
              rw [hpm1] at hd2; rw [hpm2, hpm1] at hdsG
              rw [foldDataUnion_eq]
              exact ⟨.union hd1 hd2 hdsG, hwf3, hpm3.trans (hpm2.trans hpm1),
                hb3.trans (hb2.trans hb1), hnc3⟩
      · cases h
      -- DataComplementOf
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        cases h1 : parseDataRangeCore rest st with
        | error _ => simp [h1] at h
        | ok res1 =>
          obtain ⟨d1, ⟨rem1, hlt1⟩, st1⟩ := res1; simp only [h1] at h
          cases rem1 with
          | nil => simp at h
          | cons t rem2 =>
            cases t <;> simp only at h
            all_goals try cases h
            have hlenR : rest.length ≤ n := by simp only [List.length_cons] at hlen; omega
            obtain ⟨hd1, hwf1, hpm1, hb1, hnc1⟩ := ihCore hlenR hwf hncR h1
            exact ⟨.complement hd1, hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
      · cases h
      -- DataOneOf
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        split at h
        · cases h
        · rename_i l1 rem1 st1 hl1
          split at h
          · cases h
          · rename_i ls rem2 st2 hm
            injection h with h'; injection h' with hd h''; injection h'' with hrem hst
            injection hrem with hrem; subst hd; subst hrem; subst hst
            obtain ⟨hl1G, hwf1, hpm1, hb1, hnc1⟩ := parseLiteral_sound hwf hncR hl1
            obtain ⟨hlsG, hwf2, hpm2, hb2, hnc2⟩ :=
              parseManyUntilRParen_sound parseLiteral_sound hwf1 hnc1 hm
            rw [hpm1] at hlsG
            exact ⟨.oneOf hl1G hlsG, hwf2, hpm2.trans hpm1, hb2.trans hb1, hnc2⟩
      · cases h
      -- DatatypeRestriction
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        split at h
        · cases h
        · rename_i dt rem1 st1 hdt
          split at h
          · cases h
          · rename_i f1 rem2 st2 hf1
            split at h
            · cases h
            · rename_i fs rem3 st3 hm
              injection h with h'; injection h' with hd h''; injection h'' with hrem hst
              injection hrem with hrem; subst hd; subst hrem; subst hst
              obtain ⟨hdtG, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hncR hdt
              obtain ⟨hf1G, hwf2, hpm2, hb2, hnc2⟩ := parseFacetPair_sound hwf1 hnc1 hf1
              obtain ⟨hfsG, hwf3, hpm3, hb3, hnc3⟩ :=
                parseManyUntilRParen_sound parseFacetPair_sound hwf2 hnc2 hm
              rw [hpm1] at hf1G; rw [hpm2, hpm1] at hfsG
              exact ⟨.restriction hdtG hf1G hfsG, hwf3, hpm3.trans (hpm2.trans hpm1),
                hb3.trans (hb2.trans hb1), hnc3⟩
      · cases h
      -- Datatype IRI
      · split at h
        · cases h
        · rename_i dt rem1 st1 hi
          injection h with h'; injection h' with hd h''; injection h'' with hrem hst
          injection hrem with hrem; subst hd; subst hrem; subst hst
          obtain ⟨hiri, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc hi
          exact ⟨.datatype hiri, hwf1, hpm1, hb1, hnc1⟩
    refine ⟨hCore, ?_⟩
    intro bound acc ds ts rem hb hlt st st' hlen hwf hnc h
    unfold parseDataRangesLoop at h
    split at h
    · rename_i rest _
      injection h with h'; injection h' with hds h''; injection h'' with hrem hst
      injection hrem with hrem; subst hds; subst hrem; subst hst
      exact ⟨[], by simp, .nil rfl, hwf, rfl, rfl, noColonPrefixes_tail hnc⟩
    · cases h1 : parseDataRangeCore ts st with
      | error _ => simp [h1] at h
      | ok res1 =>
        obtain ⟨d1, ⟨rem1, hlt1⟩, st1⟩ := res1; simp only [h1] at h
        obtain ⟨hd1, hwf1, hpm1, hb1, hnc1⟩ := hCore hlen hwf hnc h1
        obtain ⟨tail, hds, hdsG, hwf2, hpm2, hb2, hnc2⟩ := ihLoop (by omega) hwf1 hnc1 h
        rw [hpm1] at hdsG
        exact ⟨d1 :: tail, by simpa [List.reverse_cons, List.append_assoc] using hds,
          .cons hd1 hdsG, hwf2, hpm2.trans hpm1, hb2.trans hb1, hnc2⟩

private theorem parseDataRange_sound {ts rem : List Token} {st st' : ExpandState}
    {d : DataRange} (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseDataRange ts st = .ok (d, rem, st')) :
    DataRangeG IRIR st.prefixes (ts.map toTerminal) (rem.map toTerminal) d ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  simp only [parseDataRange] at h
  cases hc : parseDataRangeCore ts st with
  | error _ => simp [hc] at h
  | ok res =>
    obtain ⟨d', ⟨rem', hlt⟩, st1⟩ := res; simp only [hc] at h
    injection h with h'; injection h' with hd h''; injection h'' with hrem hst
    subst hd; subst hrem; subst hst
    exact (parseDataRangeCore_sound_aux ts.length).1 (Nat.le_refl _) hwf hnc hc

private theorem dataRangeG_head_ne_rparen {pm : PrefixMap} {ts rem : List Terminal}
    {d : DataRange} (h : DataRangeG IRIR pm ts rem d) : ts.head? ≠ some .rparen := by
  cases h with
  | datatype hiri => exact (irir_head_ne hiri).1
  | _ => simp

private theorem parseIRI_len_lt {ts rem : List Token} {st st' : ExpandState} {iri : IRI}
    (h : parseIRI ts st = .ok (iri, rem, st')) : rem.length < ts.length := by
  cases ts with
  | nil => simp [parseIRI] at h
  | cons t rest =>
    cases t <;> simp only [parseIRI] at h
    all_goals try cases h
    · simp
    · obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok' h
      injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
    · obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok' h
      injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp

private theorem parseIndividual_len_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {ind : Individual}
    (h : parseIndividual docId ts st = .ok (ind, rem, st')) : rem.length < ts.length := by
  unfold parseIndividual at h
  split at h
  · injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    exact parseIRI_len_lt hp

private theorem parseLiteral_len_lt {ts rem : List Token} {st st' : ExpandState} {l : Literal}
    (h : parseLiteral ts st = .ok (l, rem, st')) : rem.length < ts.length := by
  unfold parseLiteral at h
  split at h
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    have := parseIRI_len_lt hp; simp only [List.length_cons]; omega
  · injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    simp only [List.length_cons]; omega
  · injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    simp only [List.length_cons]; omega
  · cases h
  · cases h

private theorem parseFacetPair_len_lt {ts rem : List Token} {st st' : ExpandState} {f : Facet}
    (h : parseFacetPair ts st = .ok (f, rem, st')) : rem.length < ts.length := by
  obtain ⟨⟨_, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
  obtain ⟨⟨_, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
  injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
  exact Nat.lt_trans (parseLiteral_len_lt h2) (parseIRI_len_lt h1)

private theorem parseDataRangeCore_complete {pm : PrefixMap} {ts rem : List Terminal}
    {d : DataRange} (h : DataRangeG IRIR pm ts rem d) :
    ∀ {st : ExpandState}, StateWF st → st.prefixes = pm →
      (∃ (hlt : (rem.map ofTerminal).length < (ts.map ofTerminal).length) (st' : ExpandState),
        parseDataRangeCore (ts.map ofTerminal) st = .ok (d, ⟨rem.map ofTerminal, hlt⟩, st') ∧
        StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
      IsBudgetErr st.iriBudget (parseDataRangeCore (ts.map ofTerminal) st) := by
  refine @DataRangeG.rec IRIR pm
    (fun ts rem d _ => ∀ {st : ExpandState}, StateWF st → st.prefixes = pm →
      (∃ (hlt : (rem.map ofTerminal).length < (ts.map ofTerminal).length) (st' : ExpandState),
        parseDataRangeCore (ts.map ofTerminal) st = .ok (d, ⟨rem.map ofTerminal, hlt⟩, st') ∧
        StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
      IsBudgetErr st.iriBudget (parseDataRangeCore (ts.map ofTerminal) st))
    (fun ts rem0 ds _ => ∀ rem, rem0 = .rparen :: rem →
      ∀ bound acc (hb : (ts.map ofTerminal).length ≤ bound) {st : ExpandState},
      StateWF st → st.prefixes = pm →
      (∃ (hlt : (rem.map ofTerminal).length < bound) (st' : ExpandState),
        parseDataRangesLoop bound acc (ts.map ofTerminal) hb st =
          .ok (acc.reverse ++ ds, ⟨rem.map ofTerminal, hlt⟩, st') ∧
        StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
      IsBudgetErr st.iriBudget (parseDataRangesLoop bound acc (ts.map ofTerminal) hb st))
    ?datatype ?intersection ?union ?complement ?oneOf ?restriction ?nil ?cons _ _ _ h
  case datatype =>
    intro ts rem dt hiri st hwf hpm
    have hfull : ∀ k r, ts.map ofTerminal ≠ .keyword k :: r := by
      intro k r heq
      cases ts with
      | nil => cases heq
      | cons t _ => cases t <;> simp [ofTerminal] at heq; exact False.elim ((irir_head_ne hiri).2.2.2.2 _ rfl)
    have hstep : parseDataRangeCore (ts.map ofTerminal) st =
        (match hi : parseIRI (ts.map ofTerminal) st with
         | .error e => .error e
         | .ok (dt, rem, st') => .ok (.datatype dt, ⟨rem, parseIRI_len_lt hi⟩, st')) := by
      cases hts : ts.map ofTerminal with
      | nil => rw [parseDataRangeCore.eq_def]; rfl
      | cons t rest =>
        cases t with
        | keyword k => exact False.elim (hfull k rest hts)
        | _ => rw [parseDataRangeCore.eq_def]; rfl
    rw [hstep]
    rcases parseIRI_complete hiri hwf hpm with ⟨st', hp, hwf', hpm', hb⟩ | ⟨hb, herr⟩
    · split
      · rename_i e h'; rw [hp] at h'; cases h'
      · rename_i dt' rem' st'' h'
        rw [hp] at h'; injection h' with h''; injection h'' with h1 h'''
        injection h''' with h2 h3; subst h1; subst h2; subst h3
        exact Or.inl ⟨parseIRI_len_lt hp, st', rfl, hwf', hpm', hb⟩
    · split
      · rename_i e h'; rw [herr] at h'; injection h' with he; subst he
        exact Or.inr ⟨hb, rfl⟩
      · rename_i _ _ _ h'; rw [herr] at h'; cases h'
  case intersection =>
    intro rest ts1 ts2 rem d1 d2 ds hd1 hd2 hds ih1 ih2 ih3 st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseDataRangeCore]
    rcases ih1 hwf hpm with ⟨hlt1, st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [h1]
      rcases ih2 hwf1 hpm1 with ⟨hlt2, st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
      · simp only [h2]
        rcases ih3 rem rfl ((rest.map ofTerminal).length + 2) [] (by omega) hwf2 hpm2 with
          ⟨hlt3, st3, h3, hwf3, hpm3, hb3⟩ | ⟨hb3, herr3⟩
        · simp only [List.reverse_nil, List.nil_append] at h3
          simp only [h3, foldDataIntersection_eq]
          exact Or.inl ⟨by simp only [List.length_cons]; omega, st3, rfl, hwf3, hpm3,
            hb3.trans (hb2.trans hb1)⟩
        · exact Or.inr ⟨(hb2.trans hb1) ▸ hb3, by simp [herr3]⟩
      · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
    · exact Or.inr ⟨hb1, by simp [herr1]⟩
  case union =>
    intro rest ts1 ts2 rem d1 d2 ds hd1 hd2 hds ih1 ih2 ih3 st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseDataRangeCore]
    rcases ih1 hwf hpm with ⟨hlt1, st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [h1]
      rcases ih2 hwf1 hpm1 with ⟨hlt2, st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
      · simp only [h2]
        rcases ih3 rem rfl ((rest.map ofTerminal).length + 2) [] (by omega) hwf2 hpm2 with
          ⟨hlt3, st3, h3, hwf3, hpm3, hb3⟩ | ⟨hb3, herr3⟩
        · simp only [List.reverse_nil, List.nil_append] at h3
          simp only [h3, foldDataUnion_eq]
          exact Or.inl ⟨by simp only [List.length_cons]; omega, st3, rfl, hwf3, hpm3,
            hb3.trans (hb2.trans hb1)⟩
        · exact Or.inr ⟨(hb2.trans hb1) ▸ hb3, by simp [herr3]⟩
      · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
    · exact Or.inr ⟨hb1, by simp [herr1]⟩
  case complement =>
    intro rest rem d hd ih1 st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseDataRangeCore]
    rcases ih1 hwf hpm with ⟨hlt1, st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [h1, List.map_cons, ofTerminal]
      exact Or.inl ⟨by simp only [List.map_cons, List.length_cons] at hlt1 ⊢; omega, st1, rfl,
        hwf1, hpm1, hb1⟩
    · exact Or.inr ⟨hb1, by simp [herr1]⟩
  case oneOf =>
    intro rest ts1 rem l1 ls hl1 hls st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseDataRangeCore]
    rcases parseLiteral_complete hl1 hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · split
      · rename_i e h'; rw [h1] at h'; cases h'
      · rename_i l1' rem1' st1' h'
        rw [h1] at h'; injection h' with h''; injection h'' with h1a h'''
        injection h''' with h1b h1c; subst h1a; subst h1b; subst h1c
        have hlNeRP : ∀ {pm' ts' rem' l'}, LiteralG IRIR pm' ts' rem' l' →
            ts'.head? ≠ some .rparen := fun h => by cases h <;> simp
        rcases parseManyUntilRParen_complete (p := parseLiteral) (P := LiteralG IRIR)
            (hdec := fun _ _ _ _ _ => parseLiteral_len_lt)
            hlNeRP (fun h => parseLiteral_complete h) hls [] st1 hwf1 hpm1 with
          ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [List.reverse_nil, List.nil_append] at h2
          split
          · rename_i e h'; rw [h2] at h'; cases h'
          · rename_i ls' rem2' st2' h'
            rw [h2] at h'; injection h' with h''; injection h'' with h2a h'''
            injection h''' with h2b h2c; subst h2a; subst h2b; subst h2c
            exact Or.inl ⟨by have := parseLiteral_len_lt h1
                             have := parseManyUntilRParen_len_lt_aux _ (Nat.le_refl _) h2
                             simp only [List.length_cons] at *; omega,
              st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · split
          · rename_i e h'; rw [herr2] at h'; injection h' with he; subst he
            exact Or.inr ⟨hb1 ▸ hb2, rfl⟩
          · rename_i _ _ _ h'; rw [herr2] at h'; cases h'
    · split
      · rename_i e h'; rw [herr1] at h'; injection h' with he; subst he
        exact Or.inr ⟨hb1, rfl⟩
      · rename_i _ _ _ h'; rw [herr1] at h'; cases h'
  case restriction =>
    intro rest ts1 ts2 rem dt f1 fs hdt hf1 hfs st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseDataRangeCore]
    rcases parseIRI_complete hdt hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · split
      · rename_i e h'; rw [h1] at h'; cases h'
      · rename_i dt' rem1' st1' h'
        rw [h1] at h'; injection h' with h''; injection h'' with h1a h'''
        injection h''' with h1b h1c; subst h1a; subst h1b; subst h1c
        rcases parseFacetPair_complete hf1 hwf1 hpm1 with
          ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · split
          · rename_i e h'; rw [h2] at h'; cases h'
          · rename_i f1' rem2' st2' h'
            rw [h2] at h'; injection h' with h''; injection h'' with h2a h'''
            injection h''' with h2b h2c; subst h2a; subst h2b; subst h2c
            have hfNeRP : ∀ {pm' ts' rem' f'}, FacetPairG IRIR pm' ts' rem' f' →
                ts'.head? ≠ some .rparen := fun ⟨_, hi, _⟩ => (irir_head_ne hi).1
            rcases parseManyUntilRParen_complete (p := parseFacetPair) (P := FacetPairG IRIR)
                (hdec := fun _ _ _ _ _ => parseFacetPair_len_lt)
                hfNeRP (fun h => parseFacetPair_complete h) hfs [] st2 hwf2 hpm2 with
              ⟨st3, h3, hwf3, hpm3, hb3⟩ | ⟨hb3, herr3⟩
            · simp only [List.reverse_nil, List.nil_append] at h3
              split
              · rename_i e h'; rw [h3] at h'; cases h'
              · rename_i fs' rem3' st3' h'
                rw [h3] at h'; injection h' with h''; injection h'' with h3a h'''
                injection h''' with h3b h3c; subst h3a; subst h3b; subst h3c
                exact Or.inl ⟨by have := parseIRI_len_lt h1; have := parseFacetPair_len_lt h2
                                 have := parseManyUntilRParen_len_lt_aux _ (Nat.le_refl _) h3
                                 simp only [List.length_cons] at *; omega,
                  st3, rfl, hwf3, hpm3, hb3.trans (hb2.trans hb1)⟩
            · split
              · rename_i e h'; rw [herr3] at h'; injection h' with he; subst he
                exact Or.inr ⟨(hb2.trans hb1) ▸ hb3, rfl⟩
              · rename_i _ _ _ h'; rw [herr3] at h'; cases h'
        · split
          · rename_i e h'; rw [herr2] at h'; injection h' with he; subst he
            exact Or.inr ⟨hb1 ▸ hb2, rfl⟩
          · rename_i _ _ _ h'; rw [herr2] at h'; cases h'
    · split
      · rename_i e h'; rw [herr1] at h'; injection h' with he; subst he
        exact Or.inr ⟨hb1, rfl⟩
      · rename_i _ _ _ h'; rw [herr1] at h'; cases h'
  case nil =>
    intro ts _ rem hrem bound acc hb st hwf hpm
    subst hrem
    dsimp only [List.map, ofTerminal]; simp only [List.append_nil]; rw [parseDataRangesLoop]
    exact Or.inl ⟨by simp only [List.map_cons, List.length_cons] at hb; omega, st, rfl,
      hwf, hpm, rfl⟩
  case cons =>
    intro ts ts1 rem0 d1 ds' hd1 hds' ih1 ih2 rem hrem bound acc hb st hwf hpm
    have hne : ts.head? ≠ some .rparen := dataRangeG_head_ne_rparen hd1
    have hnotRP : ∀ r, ts.map ofTerminal ≠ .rparen :: r := by
      intro r heq
      cases ts with
      | nil => cases heq
      | cons t rest => cases t <;> simp [ofTerminal] at heq; exact hne rfl
    have hstep : ∀ (l : List Token) (hb' : l.length ≤ bound), (∀ r, l ≠ .rparen :: r) →
        parseDataRangesLoop bound acc l hb' st =
          (match parseDataRangeCore l st with
           | .error e => .error e
           | .ok (d, ⟨rem, hlt⟩, st') =>
             parseDataRangesLoop bound (d :: acc) rem (by omega) st') := by
      intro l hb' hne'
      cases l with
      | nil => rw [parseDataRangesLoop.eq_def]; rfl
      | cons t rest =>
        cases t with
        | rparen => exact False.elim (hne' rest rfl)
        | _ => rw [parseDataRangesLoop.eq_def]; rfl
    rw [hstep _ hb hnotRP]
    rcases ih1 hwf hpm with ⟨hlt1, st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [h1]
      rcases ih2 rem hrem bound (d1 :: acc) (by omega) hwf1 hpm1 with
        ⟨hlt2, st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
      · exact Or.inl ⟨hlt2, st2,
          by simpa [List.reverse_cons, List.append_assoc] using h2,
          hwf2, hpm2, hb2.trans hb1⟩
      · exact Or.inr ⟨hb1 ▸ hb2, herr2⟩
    · exact Or.inr ⟨hb1, by simp [herr1]⟩

private theorem parseDataRange_complete {pm : PrefixMap} {ts rem : List Terminal} {d : DataRange}
    {st : ExpandState} (h : DataRangeG IRIR pm ts rem d) (hwf : StateWF st)
    (hpm : st.prefixes = pm) :
    (∃ st', parseDataRange (ts.map ofTerminal) st = .ok (d, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseDataRange (ts.map ofTerminal) st) := by
  unfold parseDataRange
  rcases parseDataRangeCore_complete h hwf hpm with ⟨_, st', hc, hwf', hpm', hb⟩ | ⟨hb, herr⟩
  · exact Or.inl ⟨st', by simp [hc], hwf', hpm', hb⟩
  · exact Or.inr ⟨hb, by simp [herr]⟩

private theorem parseDataRange_len_lt {ts rem : List Token} {st st' : ExpandState}
    {d : DataRange} (h : parseDataRange ts st = .ok (d, rem, st')) : rem.length < ts.length := by
  simp only [parseDataRange] at h
  cases hc : parseDataRangeCore ts st with
  | error _ => simp [hc] at h
  | ok res =>
    obtain ⟨_, ⟨_, hlt⟩, _⟩ := res; simp [hc] at h; rcases h with ⟨_, rfl, _⟩; exact hlt

private theorem parseObjProp_len_lt {ts rem : List Token} {st st' : ExpandState}
    {r : ObjectProperty} (h : parseObjProp ts st = .ok (r, rem, st')) : rem.length < ts.length := by
  have hir : ∀ {a b : List Token} {s1 s2 : ExpandState} {u : IRI},
      parseIRI a s1 = .ok (u, b, s2) → b.length < a.length := by
    intro a b s1 s2 u hp
    cases a with
    | nil => simp [parseIRI] at hp
    | cons t rest =>
      cases t <;> simp only [parseIRI] at hp
      all_goals try cases hp
      · simp
      · obtain ⟨⟨_, _⟩, _, hp⟩ := except_bind_ok' hp
        injection hp with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
      · obtain ⟨⟨_, _⟩, _, hp⟩ := except_bind_ok' hp
        injection hp with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
  unfold parseObjProp at h
  split at h
  · obtain ⟨⟨_, rem1, _⟩, hp, h⟩ := except_bind_ok' h
    cases rem1 with
    | nil => cases h
    | cons t rem' =>
      cases t <;> simp only at h
      all_goals try cases h
      have hlt := hir hp; simp only [List.length_cons] at hlt ⊢; omega
  · cases h
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    exact hir hp

/-! #### 6.2 `parseClassExprCore`, `parseClassExprsLoop`, and `parseClassExpr` -/

private theorem parseClassExprCore_sound_aux (docId : String) (n : Nat) :
    (∀ {ts rem : List Token} {hlt : rem.length < ts.length} {st st' : ExpandState} {c : ClassExpr},
      ts.length ≤ n → StateWF st → NoColonPrefixes ts →
      parseClassExprCore docId ts st = .ok (c, ⟨rem, hlt⟩, st') →
      ClassExprG IRIR docId st.prefixes (ts.map toTerminal) (rem.map toTerminal) c ∧
      StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
      NoColonPrefixes rem) ∧
    (∀ {bound : Nat} {acc cs : List ClassExpr} {ts rem : List Token}
      {hb : ts.length ≤ bound} {hlt : rem.length < bound} {st st' : ExpandState},
      ts.length ≤ n → StateWF st → NoColonPrefixes ts →
      parseClassExprsLoop docId bound acc ts hb st = .ok (cs, ⟨rem, hlt⟩, st') →
      ∃ tail, cs = acc.reverse ++ tail ∧
        ClassExprsG IRIR docId st.prefixes (ts.map toTerminal) (.rparen :: rem.map toTerminal) tail ∧
        StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
        NoColonPrefixes rem) := by
  induction n with
  | zero =>
    constructor
    · intro ts rem hlt _ _ _ hlen _ _ _; omega
    · intro bound acc cs ts rem hb hlt st st' hlen _ _ h
      cases ts with
      | nil =>
        unfold parseClassExprsLoop at h
        split at h
        · cases h
        · rename_i c rem1 h1 _ _; omega
      | cons _ _ => simp at hlen
  | succ n ih =>
    obtain ⟨ihCore, ihLoop⟩ := ih
    have hCore : ∀ {ts rem : List Token} {hlt : rem.length < ts.length}
        {st st' : ExpandState} {c : ClassExpr},
        ts.length ≤ n + 1 → StateWF st → NoColonPrefixes ts →
        parseClassExprCore docId ts st = .ok (c, ⟨rem, hlt⟩, st') →
        ClassExprG IRIR docId st.prefixes (ts.map toTerminal) (rem.map toTerminal) c ∧
        StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
        NoColonPrefixes rem := by
      intro ts rem hlt st st' c hlen hwf hnc h
      unfold parseClassExprCore at h
      split at h
      -- ObjectIntersectionOf
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        cases h1 : parseClassExprCore docId rest st with
        | error _ => simp [h1] at h
        | ok res1 =>
          obtain ⟨c1, ⟨rem1, hlt1⟩, st1⟩ := res1; simp only [h1] at h
          cases h2 : parseClassExprCore docId rem1 st1 with
          | error _ => simp [h2] at h
          | ok res2 =>
            obtain ⟨c2, ⟨rem2, hlt2⟩, st2⟩ := res2; simp only [h2] at h
            cases h3 : parseClassExprsLoop docId (rest.length + 2) [] rem2 (by omega) st2 with
            | error _ => simp [h3] at h
            | ok res3 =>
              obtain ⟨cs, ⟨rem3, hlt3⟩, st3⟩ := res3; simp only [h3] at h
              injection h with h'; injection h' with hc h''; injection h'' with hrem hst
              injection hrem with hrem; subst hc; subst hrem; subst hst
              have hlenR : rest.length ≤ n := by simp only [List.length_cons] at hlen; omega
              obtain ⟨hc1, hwf1, hpm1, hb1, hnc1⟩ := ihCore hlenR hwf hncR h1
              obtain ⟨hc2, hwf2, hpm2, hb2, hnc2⟩ := ihCore (by omega) hwf1 hnc1 h2
              obtain ⟨tail, hcs, hcsG, hwf3, hpm3, hb3, hnc3⟩ := ihLoop (by omega) hwf2 hnc2 h3
              simp at hcs; subst hcs
              rw [hpm1] at hc2; rw [hpm2, hpm1] at hcsG
              rw [foldClassIntersection_eq]
              exact ⟨.intersection hc1 hc2 hcsG, hwf3, hpm3.trans (hpm2.trans hpm1),
                hb3.trans (hb2.trans hb1), hnc3⟩
      · cases h
      -- ObjectUnionOf
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        cases h1 : parseClassExprCore docId rest st with
        | error _ => simp [h1] at h
        | ok res1 =>
          obtain ⟨c1, ⟨rem1, hlt1⟩, st1⟩ := res1; simp only [h1] at h
          cases h2 : parseClassExprCore docId rem1 st1 with
          | error _ => simp [h2] at h
          | ok res2 =>
            obtain ⟨c2, ⟨rem2, hlt2⟩, st2⟩ := res2; simp only [h2] at h
            cases h3 : parseClassExprsLoop docId (rest.length + 2) [] rem2 (by omega) st2 with
            | error _ => simp [h3] at h
            | ok res3 =>
              obtain ⟨cs, ⟨rem3, hlt3⟩, st3⟩ := res3; simp only [h3] at h
              injection h with h'; injection h' with hc h''; injection h'' with hrem hst
              injection hrem with hrem; subst hc; subst hrem; subst hst
              have hlenR : rest.length ≤ n := by simp only [List.length_cons] at hlen; omega
              obtain ⟨hc1, hwf1, hpm1, hb1, hnc1⟩ := ihCore hlenR hwf hncR h1
              obtain ⟨hc2, hwf2, hpm2, hb2, hnc2⟩ := ihCore (by omega) hwf1 hnc1 h2
              obtain ⟨tail, hcs, hcsG, hwf3, hpm3, hb3, hnc3⟩ := ihLoop (by omega) hwf2 hnc2 h3
              simp at hcs; subst hcs
              rw [hpm1] at hc2; rw [hpm2, hpm1] at hcsG
              rw [foldClassUnion_eq]
              exact ⟨.union hc1 hc2 hcsG, hwf3, hpm3.trans (hpm2.trans hpm1),
                hb3.trans (hb2.trans hb1), hnc3⟩
      · cases h
      -- ObjectComplementOf
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        cases h1 : parseClassExprCore docId rest st with
        | error _ => simp [h1] at h
        | ok res1 =>
          obtain ⟨c1, ⟨rem1, hlt1⟩, st1⟩ := res1; simp only [h1] at h
          cases rem1 with
          | nil => simp at h
          | cons t rem2 =>
            cases t <;> simp only at h
            all_goals try cases h
            have hlenR : rest.length ≤ n := by simp only [List.length_cons] at hlen; omega
            obtain ⟨hc1, hwf1, hpm1, hb1, hnc1⟩ := ihCore hlenR hwf hncR h1
            exact ⟨.complement hc1, hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
      · cases h
      -- ObjectOneOf
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        split at h
        · cases h
        · rename_i a1 rem1 st1 ha1
          split at h
          · cases h
          · rename_i inds rem2 st2 hm
            injection h with h'; injection h' with hc h''; injection h'' with hrem hst
            injection hrem with hrem; subst hc; subst hrem; subst hst
            obtain ⟨ha1G, hwf1, hpm1, hb1, hnc1⟩ := parseIndividual_sound hwf hncR ha1
            obtain ⟨hindsG, hwf2, hpm2, hb2, hnc2⟩ :=
              parseManyUntilRParen_sound parseIndividual_sound hwf1 hnc1 hm
            rw [hpm1] at hindsG
            exact ⟨.oneOf ha1G hindsG, hwf2, hpm2.trans hpm1, hb2.trans hb1, hnc2⟩
      · cases h
      -- ObjectSomeValuesFrom
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        split at h
        · cases h
        · rename_i r rem1 st1 hr
          cases h2 : parseClassExprCore docId rem1 st1 with
          | error _ => simp [h2] at h
          | ok res2 =>
            obtain ⟨c1, ⟨rem2, hlt2⟩, st2⟩ := res2; simp only [h2] at h
            cases rem2 with
            | nil => simp at h
            | cons t rem3 =>
              cases t <;> simp only at h
              all_goals try cases h
              obtain ⟨hrG, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hncR hr
              have hlen1 : rem1.length ≤ n := by
                have := parseObjProp_len_lt hr; simp at hlen; omega
              obtain ⟨hcG, hwf2, hpm2, hb2, hnc2⟩ := ihCore hlen1 hwf1 hnc1 h2
              rw [hpm1] at hcG
              exact ⟨.objectSome hrG hcG, hwf2, hpm2.trans hpm1, hb2.trans hb1,
                noColonPrefixes_tail hnc2⟩
      · cases h
      -- ObjectAllValuesFrom
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        split at h
        · cases h
        · rename_i r rem1 st1 hr
          cases h2 : parseClassExprCore docId rem1 st1 with
          | error _ => simp [h2] at h
          | ok res2 =>
            obtain ⟨c1, ⟨rem2, hlt2⟩, st2⟩ := res2; simp only [h2] at h
            cases rem2 with
            | nil => simp at h
            | cons t rem3 =>
              cases t <;> simp only at h
              all_goals try cases h
              obtain ⟨hrG, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hncR hr
              have hlen1 : rem1.length ≤ n := by
                have := parseObjProp_len_lt hr; simp at hlen; omega
              obtain ⟨hcG, hwf2, hpm2, hb2, hnc2⟩ := ihCore hlen1 hwf1 hnc1 h2
              rw [hpm1] at hcG
              exact ⟨.objectAll hrG hcG, hwf2, hpm2.trans hpm1, hb2.trans hb1,
                noColonPrefixes_tail hnc2⟩
      · cases h
      -- ObjectHasValue
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        split at h
        · cases h
        · rename_i r rem1 st1 hr
          split at h
          · cases h
          · rename_i a rem2 st2 ha
            cases rem2 with
            | nil => simp at h
            | cons t rem3 =>
              cases t <;> simp only at h
              all_goals try cases h
              obtain ⟨hrG, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hncR hr
              obtain ⟨haG, hwf2, hpm2, hb2, hnc2⟩ := parseIndividual_sound hwf1 hnc1 ha
              rw [hpm1] at haG
              exact ⟨.objectValue hrG haG, hwf2, hpm2.trans hpm1, hb2.trans hb1,
                noColonPrefixes_tail hnc2⟩
      · cases h
      -- ObjectHasSelf
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        split at h
        · cases h
        · rename_i r rem1 st1 hr
          cases rem1 with
          | nil => simp at h
          | cons t rem2 =>
            cases t <;> simp only at h
            all_goals try cases h
            obtain ⟨hrG, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hncR hr
            exact ⟨.objectSelf hrG, hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
      · cases h
      -- ObjectMinCardinality
      · rename_i num rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail (noColonPrefixes_tail hnc))
        split at h
        · cases h
        · rename_i r rem1 st1 hr
          obtain ⟨hrG, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hncR hr
          dsimp only at h
          split at h
          · rename_i rem2 _
            injection h with h'; injection h' with hc h''; injection h'' with hrem hst
            injection hrem with hrem; subst hc; subst hrem; subst hst
            exact ⟨.objectMinUnqual hrG, hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
          · cases h2 : parseClassExprCore docId rem1 st1 with
            | error _ => simp [h2] at h
            | ok res2 =>
              obtain ⟨c1, ⟨rem2, hlt2⟩, st2⟩ := res2; simp only [h2] at h
              cases rem2 with
              | nil => simp at h
              | cons t2 rem3 =>
                cases t2 <;> simp only at h
                all_goals try cases h
                have hlen1 : rem1.length ≤ n := by
                  have := parseObjProp_len_lt hr; simp at hlen; omega
                obtain ⟨hcG, hwf2, hpm2, hb2, hnc2⟩ := ihCore hlen1 hwf1 hnc1 h2
                rw [hpm1] at hcG
                exact ⟨.objectMinQual hrG hcG, hwf2, hpm2.trans hpm1, hb2.trans hb1,
                  noColonPrefixes_tail hnc2⟩
      · cases h
      -- ObjectMaxCardinality
      · rename_i num rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail (noColonPrefixes_tail hnc))
        split at h
        · cases h
        · rename_i r rem1 st1 hr
          obtain ⟨hrG, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hncR hr
          dsimp only at h
          split at h
          · rename_i rem2 _
            injection h with h'; injection h' with hc h''; injection h'' with hrem hst
            injection hrem with hrem; subst hc; subst hrem; subst hst
            exact ⟨.objectMaxUnqual hrG, hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
          · cases h2 : parseClassExprCore docId rem1 st1 with
            | error _ => simp [h2] at h
            | ok res2 =>
              obtain ⟨c1, ⟨rem2, hlt2⟩, st2⟩ := res2; simp only [h2] at h
              cases rem2 with
              | nil => simp at h
              | cons t2 rem3 =>
                cases t2 <;> simp only at h
                all_goals try cases h
                have hlen1 : rem1.length ≤ n := by
                  have := parseObjProp_len_lt hr; simp at hlen; omega
                obtain ⟨hcG, hwf2, hpm2, hb2, hnc2⟩ := ihCore hlen1 hwf1 hnc1 h2
                rw [hpm1] at hcG
                exact ⟨.objectMaxQual hrG hcG, hwf2, hpm2.trans hpm1, hb2.trans hb1,
                  noColonPrefixes_tail hnc2⟩
      · cases h
      -- ObjectExactCardinality
      · rename_i num rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail (noColonPrefixes_tail hnc))
        split at h
        · cases h
        · rename_i r rem1 st1 hr
          obtain ⟨hrG, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hncR hr
          dsimp only at h
          split at h
          · rename_i rem2 _
            injection h with h'; injection h' with hc h''; injection h'' with hrem hst
            injection hrem with hrem; subst hc; subst hrem; subst hst
            exact ⟨.objectExactUnqual hrG, hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
          · cases h2 : parseClassExprCore docId rem1 st1 with
            | error _ => simp [h2] at h
            | ok res2 =>
              obtain ⟨c1, ⟨rem2, hlt2⟩, st2⟩ := res2; simp only [h2] at h
              cases rem2 with
              | nil => simp at h
              | cons t2 rem3 =>
                cases t2 <;> simp only at h
                all_goals try cases h
                have hlen1 : rem1.length ≤ n := by
                  have := parseObjProp_len_lt hr; simp at hlen; omega
                obtain ⟨hcG, hwf2, hpm2, hb2, hnc2⟩ := ihCore hlen1 hwf1 hnc1 h2
                rw [hpm1] at hcG
                exact ⟨.objectExactQual hrG hcG, hwf2, hpm2.trans hpm1, hb2.trans hb1,
                  noColonPrefixes_tail hnc2⟩
      · cases h
      -- DataSomeValuesFrom
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        split at h
        · cases h
        · rename_i dp rem1 st1 hp
          split at h
          · cases h
          · rename_i d rem2 st2 hd
            cases rem2 with
            | nil => simp at h
            | cons t rem3 =>
              cases t <;> simp only at h
              all_goals try cases h
              obtain ⟨hpG, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hncR hp
              obtain ⟨hdG, hwf2, hpm2, hb2, hnc2⟩ := parseDataRange_sound hwf1 hnc1 hd
              rw [hpm1] at hdG
              exact ⟨.dataSome hpG hdG, hwf2, hpm2.trans hpm1, hb2.trans hb1,
                noColonPrefixes_tail hnc2⟩
      · cases h
      -- DataAllValuesFrom
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        split at h
        · cases h
        · rename_i dp rem1 st1 hp
          split at h
          · cases h
          · rename_i d rem2 st2 hd
            cases rem2 with
            | nil => simp at h
            | cons t rem3 =>
              cases t <;> simp only at h
              all_goals try cases h
              obtain ⟨hpG, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hncR hp
              obtain ⟨hdG, hwf2, hpm2, hb2, hnc2⟩ := parseDataRange_sound hwf1 hnc1 hd
              rw [hpm1] at hdG
              exact ⟨.dataAll hpG hdG, hwf2, hpm2.trans hpm1, hb2.trans hb1,
                noColonPrefixes_tail hnc2⟩
      · cases h
      -- DataHasValue
      · rename_i rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
        split at h
        · cases h
        · rename_i dp rem1 st1 hp
          split at h
          · cases h
          · rename_i l rem2 st2 hl
            cases rem2 with
            | nil => simp at h
            | cons t rem3 =>
              cases t <;> simp only at h
              all_goals try cases h
              obtain ⟨hpG, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hncR hp
              obtain ⟨hlG, hwf2, hpm2, hb2, hnc2⟩ := parseLiteral_sound hwf1 hnc1 hl
              rw [hpm1] at hlG
              exact ⟨.dataValue hpG hlG, hwf2, hpm2.trans hpm1, hb2.trans hb1,
                noColonPrefixes_tail hnc2⟩
      · cases h
      -- DataMinCardinality
      · rename_i num rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail (noColonPrefixes_tail hnc))
        split at h
        · cases h
        · rename_i dp rem1 st1 hp
          obtain ⟨hpG, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hncR hp
          dsimp only at h
          split at h
          · rename_i rem2 _
            injection h with h'; injection h' with hc h''; injection h'' with hrem hst
            injection hrem with hrem; subst hc; subst hrem; subst hst
            exact ⟨.dataMinUnqual hpG, hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
          · split at h
            · cases h
            · rename_i d rem2 st2 hd
              cases rem2 with
              | nil => simp at h
              | cons t2 rem3 =>
                cases t2 <;> simp only at h
                all_goals try cases h
                obtain ⟨hdG, hwf2, hpm2, hb2, hnc2⟩ := parseDataRange_sound hwf1 hnc1 hd
                rw [hpm1] at hdG
                exact ⟨.dataMinQual hpG hdG, hwf2, hpm2.trans hpm1, hb2.trans hb1,
                  noColonPrefixes_tail hnc2⟩
      · cases h
      -- DataMaxCardinality
      · rename_i num rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail (noColonPrefixes_tail hnc))
        split at h
        · cases h
        · rename_i dp rem1 st1 hp
          obtain ⟨hpG, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hncR hp
          dsimp only at h
          split at h
          · rename_i rem2 _
            injection h with h'; injection h' with hc h''; injection h'' with hrem hst
            injection hrem with hrem; subst hc; subst hrem; subst hst
            exact ⟨.dataMaxUnqual hpG, hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
          · split at h
            · cases h
            · rename_i d rem2 st2 hd
              cases rem2 with
              | nil => simp at h
              | cons t2 rem3 =>
                cases t2 <;> simp only at h
                all_goals try cases h
                obtain ⟨hdG, hwf2, hpm2, hb2, hnc2⟩ := parseDataRange_sound hwf1 hnc1 hd
                rw [hpm1] at hdG
                exact ⟨.dataMaxQual hpG hdG, hwf2, hpm2.trans hpm1, hb2.trans hb1,
                  noColonPrefixes_tail hnc2⟩
      · cases h
      -- DataExactCardinality
      · rename_i num rest
        have hncR := noColonPrefixes_tail (noColonPrefixes_tail (noColonPrefixes_tail hnc))
        split at h
        · cases h
        · rename_i dp rem1 st1 hp
          obtain ⟨hpG, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hncR hp
          dsimp only at h
          split at h
          · rename_i rem2 _
            injection h with h'; injection h' with hc h''; injection h'' with hrem hst
            injection hrem with hrem; subst hc; subst hrem; subst hst
            exact ⟨.dataExactUnqual hpG, hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
          · split at h
            · cases h
            · rename_i d rem2 st2 hd
              cases rem2 with
              | nil => simp at h
              | cons t2 rem3 =>
                cases t2 <;> simp only at h
                all_goals try cases h
                obtain ⟨hdG, hwf2, hpm2, hb2, hnc2⟩ := parseDataRange_sound hwf1 hnc1 hd
                rw [hpm1] at hdG
                exact ⟨.dataExactQual hpG hdG, hwf2, hpm2.trans hpm1, hb2.trans hb1,
                  noColonPrefixes_tail hnc2⟩
      · cases h
      -- Named class IRI
      · split at h
        · cases h
        · rename_i cls rem1 st1 hi
          injection h with h'; injection h' with hc h''; injection h'' with hrem hst
          injection hrem with hrem; subst hc; subst hrem; subst hst
          obtain ⟨hiri, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc hi
          exact ⟨.named hiri, hwf1, hpm1, hb1, hnc1⟩
    refine ⟨hCore, ?_⟩
    intro bound acc cs ts rem hb hlt st st' hlen hwf hnc h
    unfold parseClassExprsLoop at h
    split at h
    · rename_i rest _
      injection h with h'; injection h' with hcs h''; injection h'' with hrem hst
      injection hrem with hrem; subst hcs; subst hrem; subst hst
      exact ⟨[], by simp, .nil rfl, hwf, rfl, rfl, noColonPrefixes_tail hnc⟩
    · cases h1 : parseClassExprCore docId ts st with
      | error _ => simp [h1] at h
      | ok res1 =>
        obtain ⟨c1, ⟨rem1, hlt1⟩, st1⟩ := res1; simp only [h1] at h
        obtain ⟨hc1, hwf1, hpm1, hb1, hnc1⟩ := hCore hlen hwf hnc h1
        obtain ⟨tail, hcs, hcsG, hwf2, hpm2, hb2, hnc2⟩ := ihLoop (by omega) hwf1 hnc1 h
        rw [hpm1] at hcsG
        exact ⟨c1 :: tail, by simpa [List.reverse_cons, List.append_assoc] using hcs,
          .cons hc1 hcsG, hwf2, hpm2.trans hpm1, hb2.trans hb1, hnc2⟩

private theorem parseClassExpr_sound {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {c : ClassExpr} (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseClassExpr docId ts st = .ok (c, rem, st')) :
    ClassExprG IRIR docId st.prefixes (ts.map toTerminal) (rem.map toTerminal) c ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  simp only [parseClassExpr] at h
  cases hc : parseClassExprCore docId ts st with
  | error _ => simp [hc] at h
  | ok res =>
    obtain ⟨c', ⟨rem', hlt⟩, st1⟩ := res; simp only [hc] at h
    injection h with h'; injection h' with hc' h''; injection h'' with hrem hst
    subst hc'; subst hrem; subst hst
    exact (parseClassExprCore_sound_aux docId ts.length).1 (Nat.le_refl _) hwf hnc hc

private theorem classExprG_head_ne_rparen {docId : String} {pm : PrefixMap}
    {ts rem : List Terminal} {c : ClassExpr} (h : ClassExprG IRIR docId pm ts rem c) :
    ts.head? ≠ some .rparen := by
  cases h with
  | named hiri => exact (irir_head_ne hiri).1
  | _ => simp

private theorem objPropG_head_ne_rparen {pm : PrefixMap} {ts rem : List Terminal}
    {r : ObjectProperty} (h : ObjPropG IRIR pm ts rem r) : ts.head? ≠ some .rparen := by
  cases h with
  | named hiri => exact (irir_head_ne hiri).1
  | inverse _ => simp

private theorem individualG_head_ne_rparen {docId : String} {pm : PrefixMap}
    {ts rem : List Terminal} {a : Individual} (h : IndividualG IRIR docId pm ts rem a) :
    ts.head? ≠ some .rparen := by
  cases h with
  | named hiri => exact (irir_head_ne hiri).1
  | anon => simp

private theorem swrlDArgG_head_ne_rparen {pm : PrefixMap} {ts rem : List Terminal}
    {a : SWRL.DArg} (h : SWRLDArgG IRIR pm ts rem a) : ts.head? ≠ some .rparen := by
  cases h with
  | var _ => simp
  | lit hl => cases hl <;> simp

private theorem swrlAtomG_head_ne_rparen {docId : String} {pm : PrefixMap}
    {ts rem : List Terminal} {a : SWRL.SWRLAtom} (h : SWRLAtomG IRIR docId pm ts rem a) :
    ts.head? ≠ some .rparen := by
  cases h <;> simp

private theorem parseClassExprCore_complete {docId : String} {pm : PrefixMap}
    {ts rem : List Terminal} {c : ClassExpr} (h : ClassExprG IRIR docId pm ts rem c) :
    ∀ {st : ExpandState}, StateWF st → st.prefixes = pm →
      (∃ (hlt : (rem.map ofTerminal).length < (ts.map ofTerminal).length) (st' : ExpandState),
        parseClassExprCore docId (ts.map ofTerminal) st = .ok (c, ⟨rem.map ofTerminal, hlt⟩, st') ∧
        StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
      IsBudgetErr st.iriBudget (parseClassExprCore docId (ts.map ofTerminal) st) := by
  refine @ClassExprG.rec IRIR docId pm
    (fun ts rem c _ => ∀ {st : ExpandState}, StateWF st → st.prefixes = pm →
      (∃ (hlt : (rem.map ofTerminal).length < (ts.map ofTerminal).length) (st' : ExpandState),
        parseClassExprCore docId (ts.map ofTerminal) st = .ok (c, ⟨rem.map ofTerminal, hlt⟩, st') ∧
        StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
      IsBudgetErr st.iriBudget (parseClassExprCore docId (ts.map ofTerminal) st))
    (fun ts rem0 cs _ => ∀ rem, rem0 = .rparen :: rem →
      ∀ bound acc (hb : (ts.map ofTerminal).length ≤ bound) {st : ExpandState},
      StateWF st → st.prefixes = pm →
      (∃ (hlt : (rem.map ofTerminal).length < bound) (st' : ExpandState),
        parseClassExprsLoop docId bound acc (ts.map ofTerminal) hb st =
          .ok (acc.reverse ++ cs, ⟨rem.map ofTerminal, hlt⟩, st') ∧
        StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
      IsBudgetErr st.iriBudget (parseClassExprsLoop docId bound acc (ts.map ofTerminal) hb st))
    ?named ?intersection ?union ?complement ?oneOf
    ?objectSome ?objectAll ?objectValue ?objectSelf
    ?objectMinUnqual ?objectMinQual ?objectMaxUnqual ?objectMaxQual ?objectExactUnqual ?objectExactQual
    ?dataSome ?dataAll ?dataValue
    ?dataMinUnqual ?dataMinQual ?dataMaxUnqual ?dataMaxQual ?dataExactUnqual ?dataExactQual
    ?nil ?cons _ _ _ h
  case named =>
    intro ts rem c hiri st hwf hpm
    have hfull : ∀ k r, ts.map ofTerminal ≠ .keyword k :: r := by
      intro k r heq
      cases ts with
      | nil => cases heq
      | cons t _ => cases t <;> simp [ofTerminal] at heq; exact False.elim ((irir_head_ne hiri).2.2.2.2 _ rfl)
    have hstep : parseClassExprCore docId (ts.map ofTerminal) st =
        (match hi : parseIRI (ts.map ofTerminal) st with
         | .error e => .error e
         | .ok (c, rem, st') => .ok (.named c, ⟨rem, parseIRI_len_lt hi⟩, st')) := by
      cases hts : ts.map ofTerminal with
      | nil => rw [parseClassExprCore.eq_def]; rfl
      | cons t rest =>
        cases t with
        | keyword k => exact False.elim (hfull k rest hts)
        | _ => rw [parseClassExprCore.eq_def]; rfl
    rw [hstep]
    rcases parseIRI_complete hiri hwf hpm with ⟨st', hp, hwf', hpm', hb⟩ | ⟨hb, herr⟩
    · split
      · rename_i e h'; rw [hp] at h'; cases h'
      · rename_i c' rem' st'' h'
        rw [hp] at h'; injection h' with h''; injection h'' with h1 h'''
        injection h''' with h2 h3; subst h1; subst h2; subst h3
        exact Or.inl ⟨parseIRI_len_lt hp, st', rfl, hwf', hpm', hb⟩
    · split
      · rename_i e h'; rw [herr] at h'; injection h' with he; subst he
        exact Or.inr ⟨hb, rfl⟩
      · rename_i _ _ _ h'; rw [herr] at h'; cases h'
  case intersection =>
    intro rest ts1 ts2 rem c1 c2 cs hc1 hc2 hcs ih1 ih2 ih3 st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseClassExprCore]
    rcases ih1 hwf hpm with ⟨hlt1, st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [h1]
      rcases ih2 hwf1 hpm1 with ⟨hlt2, st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
      · simp only [h2]
        rcases ih3 rem rfl ((rest.map ofTerminal).length + 2) [] (by omega) hwf2 hpm2 with
          ⟨hlt3, st3, h3, hwf3, hpm3, hb3⟩ | ⟨hb3, herr3⟩
        · simp only [List.reverse_nil, List.nil_append] at h3
          simp only [h3, foldClassIntersection_eq]
          exact Or.inl ⟨by simp only [List.length_cons]; omega, st3, rfl, hwf3, hpm3,
            hb3.trans (hb2.trans hb1)⟩
        · exact Or.inr ⟨(hb2.trans hb1) ▸ hb3, by simp [herr3]⟩
      · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
    · exact Or.inr ⟨hb1, by simp [herr1]⟩
  case union =>
    intro rest ts1 ts2 rem c1 c2 cs hc1 hc2 hcs ih1 ih2 ih3 st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseClassExprCore]
    rcases ih1 hwf hpm with ⟨hlt1, st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [h1]
      rcases ih2 hwf1 hpm1 with ⟨hlt2, st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
      · simp only [h2]
        rcases ih3 rem rfl ((rest.map ofTerminal).length + 2) [] (by omega) hwf2 hpm2 with
          ⟨hlt3, st3, h3, hwf3, hpm3, hb3⟩ | ⟨hb3, herr3⟩
        · simp only [List.reverse_nil, List.nil_append] at h3
          simp only [h3, foldClassUnion_eq]
          exact Or.inl ⟨by simp only [List.length_cons]; omega, st3, rfl, hwf3, hpm3,
            hb3.trans (hb2.trans hb1)⟩
        · exact Or.inr ⟨(hb2.trans hb1) ▸ hb3, by simp [herr3]⟩
      · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
    · exact Or.inr ⟨hb1, by simp [herr1]⟩
  case complement =>
    intro rest rem c hc ih1 st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseClassExprCore]
    rcases ih1 hwf hpm with ⟨hlt1, st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [h1, List.map_cons, ofTerminal]
      exact Or.inl ⟨by simp only [List.map_cons, List.length_cons] at hlt1 ⊢; omega, st1, rfl,
        hwf1, hpm1, hb1⟩
    · exact Or.inr ⟨hb1, by simp [herr1]⟩
  case oneOf =>
    intro rest ts1 rem a1 inds ha1 hinds st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseClassExprCore]
    rcases parseIndividual_complete ha1 hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · split
      · rename_i e h'; rw [h1] at h'; cases h'
      · rename_i a1' rem1' st1' h'
        rw [h1] at h'; injection h' with h''; injection h'' with h1a h'''
        injection h''' with h1b h1c; subst h1a; subst h1b; subst h1c
        rcases parseManyUntilRParen_complete (p := parseIndividual docId)
            (P := IndividualG IRIR docId) (hdec := fun _ _ _ _ _ => parseIndividual_len_lt)
            (fun h => individualG_head_ne_rparen h) (fun h => parseIndividual_complete h)
            hinds [] st1 hwf1 hpm1 with
          ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [List.reverse_nil, List.nil_append] at h2
          split
          · rename_i e h'; rw [h2] at h'; cases h'
          · rename_i inds' rem2' st2' h'
            rw [h2] at h'; injection h' with h''; injection h'' with h2a h'''
            injection h''' with h2b h2c; subst h2a; subst h2b; subst h2c
            exact Or.inl ⟨by have := parseIndividual_len_lt h1
                             have := parseManyUntilRParen_len_lt_aux _ (Nat.le_refl _) h2
                             simp only [List.length_cons] at *; omega,
              st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · split
          · rename_i e h'; rw [herr2] at h'; injection h' with he; subst he
            exact Or.inr ⟨hb1 ▸ hb2, rfl⟩
          · rename_i _ _ _ h'; rw [herr2] at h'; cases h'
    · split
      · rename_i e h'; rw [herr1] at h'; injection h' with he; subst he
        exact Or.inr ⟨hb1, rfl⟩
      · rename_i _ _ _ h'; rw [herr1] at h'; cases h'
  case objectSome =>
    intro rest ts1 rem r c hr hc ihc st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseClassExprCore]
    rcases parseObjProp_complete hr hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · split
      · rename_i e h'; rw [h1] at h'; cases h'
      · rename_i r' rem1' st1' h'
        rw [h1] at h'; injection h' with h''; injection h'' with h1a h'''
        injection h''' with h1b h1c; subst h1a; subst h1b; subst h1c
        rcases ihc hwf1 hpm1 with ⟨hlt2, st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [h2, List.map_cons, ofTerminal]
          exact Or.inl ⟨by have := parseObjProp_len_lt h1
                           simp only [List.map_cons, List.length_cons] at hlt2 ⊢; omega,
            st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
    · split
      · rename_i e h'; rw [herr1] at h'; injection h' with he; subst he
        exact Or.inr ⟨hb1, rfl⟩
      · rename_i _ _ _ h'; rw [herr1] at h'; cases h'
  case objectAll =>
    intro rest ts1 rem r c hr hc ihc st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseClassExprCore]
    rcases parseObjProp_complete hr hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · split
      · rename_i e h'; rw [h1] at h'; cases h'
      · rename_i r' rem1' st1' h'
        rw [h1] at h'; injection h' with h''; injection h'' with h1a h'''
        injection h''' with h1b h1c; subst h1a; subst h1b; subst h1c
        rcases ihc hwf1 hpm1 with ⟨hlt2, st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [h2, List.map_cons, ofTerminal]
          exact Or.inl ⟨by have := parseObjProp_len_lt h1
                           simp only [List.map_cons, List.length_cons] at hlt2 ⊢; omega,
            st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
    · split
      · rename_i e h'; rw [herr1] at h'; injection h' with he; subst he
        exact Or.inr ⟨hb1, rfl⟩
      · rename_i _ _ _ h'; rw [herr1] at h'; cases h'
  case objectValue =>
    intro rest ts1 rem r a hr ha st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseClassExprCore]
    rcases parseObjProp_complete hr hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · split
      · rename_i e h'; rw [h1] at h'; cases h'
      · rename_i r' rem1' st1' h'
        rw [h1] at h'; injection h' with h''; injection h'' with h1a h'''
        injection h''' with h1b h1c; subst h1a; subst h1b; subst h1c
        rcases parseIndividual_complete ha hwf1 hpm1 with
          ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · split
          · rename_i e h'; rw [h2] at h'; cases h'
          · rename_i a' rem2' st2' h'
            rw [h2] at h'; injection h' with h''; injection h'' with h2a h'''
            injection h''' with h2b h2c; subst h2a; subst h2b; subst h2c
            exact Or.inl ⟨by have := parseObjProp_len_lt h1
                             have := parseIndividual_len_lt h2
                             simp only [List.map_cons, List.length_cons] at *; omega,
              st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · split
          · rename_i e h'; rw [herr2] at h'; injection h' with he; subst he
            exact Or.inr ⟨hb1 ▸ hb2, rfl⟩
          · rename_i _ _ _ h'; rw [herr2] at h'; cases h'
    · split
      · rename_i e h'; rw [herr1] at h'; injection h' with he; subst he
        exact Or.inr ⟨hb1, rfl⟩
      · rename_i _ _ _ h'; rw [herr1] at h'; cases h'
  case objectSelf =>
    intro rest rem r hr st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseClassExprCore]
    rcases parseObjProp_complete hr hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · split
      · rename_i e h'; rw [h1] at h'; cases h'
      · rename_i r' rem1' st1' h'
        rw [h1] at h'; injection h' with h''; injection h'' with h1a h'''
        injection h''' with h1b h1c; subst h1a; subst h1b; subst h1c
        exact Or.inl ⟨by have := parseObjProp_len_lt h1
                         simp only [List.map_cons, List.length_cons] at *; omega,
          st1, rfl, hwf1, hpm1, hb1⟩
    · split
      · rename_i e h'; rw [herr1] at h'; injection h' with he; subst he
        exact Or.inr ⟨hb1, rfl⟩
      · rename_i _ _ _ h'; rw [herr1] at h'; cases h'
  case objectMinUnqual | objectMaxUnqual | objectExactUnqual =>
    intro n rest rem r hr st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseClassExprCore]
    rcases parseObjProp_complete hr hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · split
      · rename_i e h'; rw [h1] at h'; cases h'
      · rename_i r' rem1' st1' h'
        rw [h1] at h'; injection h' with h''; injection h'' with h1a h'''
        injection h''' with h1b h1c; subst h1a; subst h1b; subst h1c
        exact Or.inl ⟨by have := parseObjProp_len_lt h1
                         simp only [List.map_cons, List.length_cons] at *; omega,
          st1, rfl, hwf1, hpm1, hb1⟩
    · split
      · rename_i e h'; rw [herr1] at h'; injection h' with he; subst he
        exact Or.inr ⟨hb1, rfl⟩
      · rename_i _ _ _ h'; rw [herr1] at h'; cases h'
  case objectMinQual | objectMaxQual | objectExactQual =>
    intro n rest ts1 rem r c hr hc ihc st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseClassExprCore]
    rcases parseObjProp_complete hr hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · split
      · rename_i e h'; rw [h1] at h'; cases h'
      · rename_i r' rem1' st1' h'
        rw [h1] at h'; injection h' with h''; injection h'' with h1a h'''
        injection h''' with h1b h1c; subst h1a; subst h1b; subst h1c
        have hne : ts1.head? ≠ some .rparen := classExprG_head_ne_rparen hc
        have hnotRP : ∀ x, ts1.map ofTerminal ≠ .rparen :: x := by
          intro x heq
          cases ts1 with
          | nil => cases heq
          | cons t rest' => cases t <;> simp [ofTerminal] at heq; exact hne rfl
        rcases ihc hwf1 hpm1 with ⟨hlt2, st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · refine Or.inl ⟨by simp only [List.map_cons, List.length_cons] at hlt2 ⊢
                            have := parseObjProp_len_lt h'; omega,
            st2, ?_, hwf2, hpm2, hb2.trans hb1⟩
          cases ts1 with
          | nil =>
            dsimp only [List.map] at h2 ⊢
            simp only [h2, ofTerminal]
          | cons t r =>
            cases t <;> first
              | exact False.elim (hne rfl)
              | (dsimp only [List.map, ofTerminal] at h2 ⊢; simp only [h2])
        · refine Or.inr ⟨hb1 ▸ hb2, ?_⟩
          cases ts1 with
          | nil =>
            dsimp only [List.map] at herr2 ⊢
            simp only [herr2]
          | cons t r =>
            cases t <;> first
              | exact False.elim (hne rfl)
              | (dsimp only [List.map, ofTerminal] at herr2 ⊢; simp only [herr2])
    · split
      · rename_i e h'; rw [herr1] at h'; injection h' with he; subst he
        exact Or.inr ⟨hb1, rfl⟩
      · rename_i _ _ _ h'; rw [herr1] at h'; cases h'
  case dataSome | dataAll =>
    intro rest ts1 rem dp d hp hd st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseClassExprCore]
    rcases parseIRI_complete hp hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · split
      · rename_i e h'; rw [h1] at h'; cases h'
      · rename_i dp' rem1' st1' h'
        rw [h1] at h'; injection h' with h''; injection h'' with h1a h'''
        injection h''' with h1b h1c; subst h1a; subst h1b; subst h1c
        rcases parseDataRange_complete hd hwf1 hpm1 with
          ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · split
          · rename_i e h'; rw [h2] at h'; cases h'
          · rename_i d' rem2' st2' h'
            rw [h2] at h'; injection h' with h''; injection h'' with h2a h'''
            injection h''' with h2b h2c; subst h2a; subst h2b; subst h2c
            exact Or.inl ⟨by have := parseIRI_len_lt h1; have := parseDataRange_len_lt h2
                             simp only [List.map_cons, List.length_cons] at *; omega,
              st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · split
          · rename_i e h'; rw [herr2] at h'; injection h' with he; subst he
            exact Or.inr ⟨hb1 ▸ hb2, rfl⟩
          · rename_i _ _ _ h'; rw [herr2] at h'; cases h'
    · split
      · rename_i e h'; rw [herr1] at h'; injection h' with he; subst he
        exact Or.inr ⟨hb1, rfl⟩
      · rename_i _ _ _ h'; rw [herr1] at h'; cases h'
  case dataValue =>
    intro rest ts1 rem dp l hp hl st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseClassExprCore]
    rcases parseIRI_complete hp hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · split
      · rename_i e h'; rw [h1] at h'; cases h'
      · rename_i dp' rem1' st1' h'
        rw [h1] at h'; injection h' with h''; injection h'' with h1a h'''
        injection h''' with h1b h1c; subst h1a; subst h1b; subst h1c
        rcases parseLiteral_complete hl hwf1 hpm1 with
          ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · split
          · rename_i e h'; rw [h2] at h'; cases h'
          · rename_i l' rem2' st2' h'
            rw [h2] at h'; injection h' with h''; injection h'' with h2a h'''
            injection h''' with h2b h2c; subst h2a; subst h2b; subst h2c
            exact Or.inl ⟨by have := parseIRI_len_lt h1; have := parseLiteral_len_lt h2
                             simp only [List.map_cons, List.length_cons] at *; omega,
              st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · split
          · rename_i e h'; rw [herr2] at h'; injection h' with he; subst he
            exact Or.inr ⟨hb1 ▸ hb2, rfl⟩
          · rename_i _ _ _ h'; rw [herr2] at h'; cases h'
    · split
      · rename_i e h'; rw [herr1] at h'; injection h' with he; subst he
        exact Or.inr ⟨hb1, rfl⟩
      · rename_i _ _ _ h'; rw [herr1] at h'; cases h'
  case dataMinUnqual | dataMaxUnqual | dataExactUnqual =>
    intro n rest rem dp hp st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseClassExprCore]
    rcases parseIRI_complete hp hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · split
      · rename_i e h'; rw [h1] at h'; cases h'
      · rename_i dp' rem1' st1' h'
        rw [h1] at h'; injection h' with h''; injection h'' with h1a h'''
        injection h''' with h1b h1c; subst h1a; subst h1b; subst h1c
        exact Or.inl ⟨by have := parseIRI_len_lt h1
                         simp only [List.map_cons, List.length_cons] at *; omega,
          st1, rfl, hwf1, hpm1, hb1⟩
    · split
      · rename_i e h'; rw [herr1] at h'; injection h' with he; subst he
        exact Or.inr ⟨hb1, rfl⟩
      · rename_i _ _ _ h'; rw [herr1] at h'; cases h'
  case dataMinQual | dataMaxQual | dataExactQual =>
    intro n rest ts1 rem dp d hp hd st hwf hpm
    dsimp only [List.map, ofTerminal]; rw [parseClassExprCore]
    rcases parseIRI_complete hp hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · split
      · rename_i e h'; rw [h1] at h'; cases h'
      · rename_i dp' rem1' st1' h'
        rw [h1] at h'; injection h' with h''; injection h'' with h1a h'''
        injection h''' with h1b h1c; subst h1a; subst h1b; subst h1c
        have hne : ts1.head? ≠ some .rparen := dataRangeG_head_ne_rparen hd
        have hnotRP : ∀ x, ts1.map ofTerminal ≠ .rparen :: x := by
          intro x heq
          cases ts1 with
          | nil => cases heq
          | cons t rest' => cases t <;> simp [ofTerminal] at heq; exact hne rfl
        rcases parseDataRange_complete hd hwf1 hpm1 with
          ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · refine Or.inl ⟨by have hlt1 := parseIRI_len_lt h'
                            have hlt2 := parseDataRange_len_lt h2
                            simp only [List.map_cons, List.length_cons] at hlt2 ⊢; omega,
            st2, ?_, hwf2, hpm2, hb2.trans hb1⟩
          cases ts1 with
          | nil =>
            dsimp only [List.map] at h2 ⊢
            split
            · rename_i e heq; rw [h2] at heq; cases heq
            · rename_i d' rem2' st2' heq
              rw [h2] at heq; injection heq with heq'; injection heq' with h2a h2'
              injection h2' with h2b h2c; subst h2a; subst h2b; subst h2c; rfl
          | cons t r =>
            cases t <;> first
              | exact False.elim (hne rfl)
              | (dsimp only [List.map, ofTerminal] at h2 ⊢; split
                 · rename_i e heq; rw [h2] at heq; cases heq
                 · rename_i d' rem2' st2' heq
                   rw [h2] at heq; injection heq with heq'; injection heq' with h2a h2'
                   injection h2' with h2b h2c; subst h2a; subst h2b; subst h2c; rfl)
        · refine Or.inr ⟨hb1 ▸ hb2, ?_⟩
          cases ts1 with
          | nil =>
            dsimp only [List.map] at herr2 ⊢
            split
            · rename_i e heq; rw [herr2] at heq; injection heq with he; subst he; rfl
            · rename_i _ _ _ heq; rw [herr2] at heq; cases heq
          | cons t r =>
            cases t <;> first
              | exact False.elim (hne rfl)
              | (dsimp only [List.map, ofTerminal] at herr2 ⊢; split
                 · rename_i e heq; rw [herr2] at heq; injection heq with he; subst he; rfl
                 · rename_i _ _ _ heq; rw [herr2] at heq; cases heq)
    · split
      · rename_i e h'; rw [herr1] at h'; injection h' with he; subst he
        exact Or.inr ⟨hb1, rfl⟩
      · rename_i _ _ _ h'; rw [herr1] at h'; cases h'
  case nil =>
    intro ts _ rem hrem bound acc hb st hwf hpm
    subst hrem
    dsimp only [List.map, ofTerminal]; simp only [List.append_nil]; rw [parseClassExprsLoop]
    exact Or.inl ⟨by simp only [List.map_cons, List.length_cons] at hb; omega, st, rfl,
      hwf, hpm, rfl⟩
  case cons =>
    intro ts ts1 rem0 c1 cs' hc1 hcs' ih1 ih2 rem hrem bound acc hb st hwf hpm
    have hne : ts.head? ≠ some .rparen := classExprG_head_ne_rparen hc1
    have hnotRP : ∀ r, ts.map ofTerminal ≠ .rparen :: r := by
      intro r heq
      cases ts with
      | nil => cases heq
      | cons t rest => cases t <;> simp [ofTerminal] at heq; exact hne rfl
    have hstep : ∀ (l : List Token) (hb' : l.length ≤ bound), (∀ r, l ≠ .rparen :: r) →
        parseClassExprsLoop docId bound acc l hb' st =
          (match parseClassExprCore docId l st with
           | .error e => .error e
           | .ok (c, ⟨rem, hlt⟩, st') =>
             parseClassExprsLoop docId bound (c :: acc) rem (by omega) st') := by
      intro l hb' hne'
      cases l with
      | nil => rw [parseClassExprsLoop.eq_def]; rfl
      | cons t rest =>
        cases t with
        | rparen => exact False.elim (hne' rest rfl)
        | _ => rw [parseClassExprsLoop.eq_def]; rfl
    rw [hstep _ hb hnotRP]
    rcases ih1 hwf hpm with ⟨hlt1, st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [h1]
      rcases ih2 rem hrem bound (c1 :: acc) (by omega) hwf1 hpm1 with
        ⟨hlt2, st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
      · exact Or.inl ⟨hlt2, st2,
          by simpa [List.reverse_cons, List.append_assoc] using h2,
          hwf2, hpm2, hb2.trans hb1⟩
      · exact Or.inr ⟨hb1 ▸ hb2, herr2⟩
    · exact Or.inr ⟨hb1, by simp [herr1]⟩

private theorem parseClassExpr_complete {docId : String} {pm : PrefixMap}
    {ts rem : List Terminal} {c : ClassExpr} {st : ExpandState}
    (h : ClassExprG IRIR docId pm ts rem c) (hwf : StateWF st) (hpm : st.prefixes = pm) :
    (∃ st', parseClassExpr docId (ts.map ofTerminal) st = .ok (c, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseClassExpr docId (ts.map ofTerminal) st) := by
  unfold parseClassExpr
  rcases parseClassExprCore_complete h hwf hpm with ⟨_, st', hc, hwf', hpm', hb⟩ | ⟨hb, herr⟩
  · exact Or.inl ⟨st', by simp [hc], hwf', hpm', hb⟩
  · exact Or.inr ⟨hb, by simp [herr]⟩

/-! ### 7. SWRL Atoms and Rules (`parseSWRLAtom`, `parseSWRLRuleBody`) -/

private theorem parseSWRLAtom_sound {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {a : SWRL.SWRLAtom} (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseSWRLAtom docId ts st = .ok (a, rem, st')) :
    SWRLAtomG IRIR docId st.prefixes (ts.map toTerminal) (rem.map toTerminal) a ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  unfold parseSWRLAtom at h
  split at h
  all_goals try cases h
  · rename_i rest
    have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
    obtain ⟨⟨c, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨arg, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with ha h''; injection h'' with hr hs
    subst ha; subst hr; subst hs
    rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨hcG, hwf1, hpm1, hb1, hnc1⟩ := parseClassExpr_sound hwf hncR h1
    obtain ⟨haG, hwf2, hpm2, hb2, hnc2⟩ := parseSWRLIArg_sound hwf1 hnc1 h2
    rw [hpm1] at haG
    exact ⟨.classAtom hcG haG, hwf2, hpm2.trans hpm1, hb2.trans hb1, noColonPrefixes_tail hnc2⟩
  · rename_i rest
    have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
    obtain ⟨⟨dr, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨arg, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with ha h''; injection h'' with hr hs
    subst ha; subst hr; subst hs
    rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨hdrG, hwf1, hpm1, hb1, hnc1⟩ := parseDataRange_sound hwf hncR h1
    obtain ⟨haG, hwf2, hpm2, hb2, hnc2⟩ := parseSWRLDArg_sound hwf1 hnc1 h2
    rw [hpm1] at haG
    exact ⟨.dataRangeAtom hdrG haG, hwf2, hpm2.trans hpm1, hb2.trans hb1, noColonPrefixes_tail hnc2⟩
  · rename_i rest
    have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
    obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨a1, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨⟨a2, rem3, st3⟩, h3, h⟩ := except_bind_ok' h
    obtain ⟨rem4, h4, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with ha h''; injection h'' with hr hs
    subst ha; subst hr; subst hs
    rw [expectRParenTok_iff] at h4; subst h4
    obtain ⟨hrG, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hncR h1
    obtain ⟨ha1G, hwf2, hpm2, hb2, hnc2⟩ := parseSWRLIArg_sound hwf1 hnc1 h2
    obtain ⟨ha2G, hwf3, hpm3, hb3, hnc3⟩ := parseSWRLIArg_sound hwf2 hnc2 h3
    rw [hpm1] at ha1G; rw [hpm2, hpm1] at ha2G
    exact ⟨.objectPropertyAtom hrG ha1G ha2G, hwf3, hpm3.trans (hpm2.trans hpm1),
      hb3.trans (hb2.trans hb1), noColonPrefixes_tail hnc3⟩
  · rename_i rest
    have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
    obtain ⟨⟨p, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨a1, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨⟨a2, rem3, st3⟩, h3, h⟩ := except_bind_ok' h
    obtain ⟨rem4, h4, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with ha h''; injection h'' with hr hs
    subst ha; subst hr; subst hs
    rw [expectRParenTok_iff] at h4; subst h4
    obtain ⟨hpG, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hncR h1
    obtain ⟨ha1G, hwf2, hpm2, hb2, hnc2⟩ := parseSWRLIArg_sound hwf1 hnc1 h2
    obtain ⟨ha2G, hwf3, hpm3, hb3, hnc3⟩ := parseSWRLDArg_sound hwf2 hnc2 h3
    rw [hpm1] at ha1G; rw [hpm2, hpm1] at ha2G
    exact ⟨.dataPropertyAtom hpG ha1G ha2G, hwf3, hpm3.trans (hpm2.trans hpm1),
      hb3.trans (hb2.trans hb1), noColonPrefixes_tail hnc3⟩
  · rename_i rest
    have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
    obtain ⟨⟨a1, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨a2, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with ha h''; injection h'' with hr hs
    subst ha; subst hr; subst hs
    rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨ha1G, hwf1, hpm1, hb1, hnc1⟩ := parseSWRLIArg_sound hwf hncR h1
    obtain ⟨ha2G, hwf2, hpm2, hb2, hnc2⟩ := parseSWRLIArg_sound hwf1 hnc1 h2
    rw [hpm1] at ha2G
    exact ⟨.sameIndividualAtom ha1G ha2G, hwf2, hpm2.trans hpm1, hb2.trans hb1,
      noColonPrefixes_tail hnc2⟩
  · rename_i rest
    have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
    obtain ⟨⟨a1, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨a2, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with ha h''; injection h'' with hr hs
    subst ha; subst hr; subst hs
    rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨ha1G, hwf1, hpm1, hb1, hnc1⟩ := parseSWRLIArg_sound hwf hncR h1
    obtain ⟨ha2G, hwf2, hpm2, hb2, hnc2⟩ := parseSWRLIArg_sound hwf1 hnc1 h2
    rw [hpm1] at ha2G
    exact ⟨.differentIndividualsAtom ha1G ha2G, hwf2, hpm2.trans hpm1, hb2.trans hb1,
      noColonPrefixes_tail hnc2⟩
  · rename_i rest
    have hncR := noColonPrefixes_tail (noColonPrefixes_tail hnc)
    obtain ⟨⟨b, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨args, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with ha h''; injection h'' with hr hs
    subst ha; subst hr; subst hs
    obtain ⟨hbG, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hncR h1
    obtain ⟨hargsG, hwf2, hpm2, hb2, hnc2⟩ :=
      parseManyUntilRParen_sound parseSWRLDArg_sound hwf1 hnc1 h2
    rw [hpm1] at hargsG
    exact ⟨.builtinAtom hbG hargsG, hwf2, hpm2.trans hpm1, hb2.trans hb1, hnc2⟩

private theorem parseClassExpr_len_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {c : ClassExpr}
    (h : parseClassExpr docId ts st = .ok (c, rem, st')) : rem.length < ts.length := by
  simp only [parseClassExpr] at h
  cases hc : parseClassExprCore docId ts st with
  | error _ => simp [hc] at h
  | ok res =>
    obtain ⟨_, ⟨_, hlt⟩, _⟩ := res; simp [hc] at h; rcases h with ⟨_, rfl, _⟩; exact hlt

private theorem parseSWRLIArg_len_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {a : SWRL.IArg}
    (h : parseSWRLIArg docId ts st = .ok (a, rem, st')) : rem.length < ts.length := by
  unfold parseSWRLIArg at h
  split at h
  · obtain ⟨⟨_, rem1, _⟩, hp, h⟩ := except_bind_ok' h
    cases rem1 with
    | nil => cases h
    | cons t rem2 =>
      cases t <;> simp at h; rcases h with ⟨_, rfl, _⟩
      have := parseIRI_len_lt hp; simp only [List.length_cons] at *; omega
  · cases h
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    exact parseIndividual_len_lt hp

private theorem parseSWRLDArg_len_lt {ts rem : List Token} {st st' : ExpandState} {a : SWRL.DArg}
    (h : parseSWRLDArg ts st = .ok (a, rem, st')) : rem.length < ts.length := by
  unfold parseSWRLDArg at h
  split at h
  · obtain ⟨⟨_, rem1, _⟩, hp, h⟩ := except_bind_ok' h
    cases rem1 with
    | nil => cases h
    | cons t rem2 =>
      cases t <;> simp at h; rcases h with ⟨_, rfl, _⟩
      have := parseIRI_len_lt hp; simp only [List.length_cons] at *; omega
  · cases h
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    exact parseLiteral_len_lt hp

private theorem parseSWRLAtom_len_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {a : SWRL.SWRLAtom}
    (h : parseSWRLAtom docId ts st = .ok (a, rem, st')) : rem.length < ts.length := by
  unfold parseSWRLAtom at h
  split at h
  all_goals try cases h
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok' h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨_, h3, h⟩ := except_bind_ok' h; simp at h; rcases h with ⟨_, rfl, _⟩
    rw [expectRParenTok_iff] at h3; subst h3
    have := parseClassExpr_len_lt h1; have := parseSWRLIArg_len_lt h2
    simp only [List.length_cons] at *; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok' h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨_, h3, h⟩ := except_bind_ok' h; simp at h; rcases h with ⟨_, rfl, _⟩
    rw [expectRParenTok_iff] at h3; subst h3
    have := parseDataRange_len_lt h1; have := parseSWRLDArg_len_lt h2
    simp only [List.length_cons] at *; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok' h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨⟨_, _, _⟩, h3, h⟩ := except_bind_ok' h; obtain ⟨_, h4, h⟩ := except_bind_ok' h
    simp at h; rcases h with ⟨_, rfl, _⟩; rw [expectRParenTok_iff] at h4; subst h4
    have := parseObjProp_len_lt h1; have := parseSWRLIArg_len_lt h2; have := parseSWRLIArg_len_lt h3
    simp only [List.length_cons] at *; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok' h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨⟨_, _, _⟩, h3, h⟩ := except_bind_ok' h; obtain ⟨_, h4, h⟩ := except_bind_ok' h
    simp at h; rcases h with ⟨_, rfl, _⟩; rw [expectRParenTok_iff] at h4; subst h4
    have := parseIRI_len_lt h1; have := parseSWRLIArg_len_lt h2; have := parseSWRLDArg_len_lt h3
    simp only [List.length_cons] at *; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok' h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨_, h3, h⟩ := except_bind_ok' h; simp at h; rcases h with ⟨_, rfl, _⟩
    rw [expectRParenTok_iff] at h3; subst h3
    have := parseSWRLIArg_len_lt h1; have := parseSWRLIArg_len_lt h2
    simp only [List.length_cons] at *; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok' h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨_, h3, h⟩ := except_bind_ok' h; simp at h; rcases h with ⟨_, rfl, _⟩
    rw [expectRParenTok_iff] at h3; subst h3
    have := parseSWRLIArg_len_lt h1; have := parseSWRLIArg_len_lt h2
    simp only [List.length_cons] at *; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok' h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok' h
    simp at h; rcases h with ⟨_, rfl, _⟩
    have := parseIRI_len_lt h1; have := parseManyUntilRParen_len_lt_aux _ (Nat.le_refl _) h2
    simp only [List.length_cons] at *; omega

private theorem parseSWRLAtom_complete {docId : String} {pm : PrefixMap}
    {ts rem : List Terminal} {a : SWRL.SWRLAtom} {st : ExpandState}
    (h : SWRLAtomG IRIR docId pm ts rem a) (hwf : StateWF st) (hpm : st.prefixes = pm) :
    (∃ st', parseSWRLAtom docId (ts.map ofTerminal) st = .ok (a, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseSWRLAtom docId (ts.map ofTerminal) st) := by
  cases h with
  | classAtom hc ha =>
    simp only [List.map_cons, ofTerminal, parseSWRLAtom]
    rcases parseClassExpr_complete hc hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [h1, bind, Except.bind]
      rcases parseSWRLIArg_complete ha hwf1 hpm1 with ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
      · simp only [h2, List.map_cons, ofTerminal, expectRParenTok]
        exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
      · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
    · exact Or.inr ⟨hb1, by simp [herr1, bind, Except.bind]⟩
  | dataRangeAtom hdr ha =>
    simp only [List.map_cons, ofTerminal, parseSWRLAtom]
    rcases parseDataRange_complete hdr hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [h1, bind, Except.bind]
      rcases parseSWRLDArg_complete ha hwf1 hpm1 with ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
      · simp only [h2, List.map_cons, ofTerminal, expectRParenTok]
        exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
      · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
    · exact Or.inr ⟨hb1, by simp [herr1, bind, Except.bind]⟩
  | objectPropertyAtom hr ha1 ha2 =>
    simp only [List.map_cons, ofTerminal, parseSWRLAtom]
    rcases parseObjProp_complete hr hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [h1, bind, Except.bind]
      rcases parseSWRLIArg_complete ha1 hwf1 hpm1 with ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
      · simp only [h2]
        rcases parseSWRLIArg_complete ha2 hwf2 hpm2 with ⟨st3, h3, hwf3, hpm3, hb3⟩ | ⟨hb3, herr3⟩
        · simp only [h3, List.map_cons, ofTerminal, expectRParenTok]
          exact Or.inl ⟨st3, rfl, hwf3, hpm3, hb3.trans (hb2.trans hb1)⟩
        · exact Or.inr ⟨(hb2.trans hb1) ▸ hb3, by simp [herr3]⟩
      · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
    · exact Or.inr ⟨hb1, by simp [herr1, bind, Except.bind]⟩
  | dataPropertyAtom hp ha1 ha2 =>
    simp only [List.map_cons, ofTerminal, parseSWRLAtom]
    rcases parseIRI_complete hp hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [h1, bind, Except.bind]
      rcases parseSWRLIArg_complete ha1 hwf1 hpm1 with ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
      · simp only [h2]
        rcases parseSWRLDArg_complete ha2 hwf2 hpm2 with ⟨st3, h3, hwf3, hpm3, hb3⟩ | ⟨hb3, herr3⟩
        · simp only [h3, List.map_cons, ofTerminal, expectRParenTok]
          exact Or.inl ⟨st3, rfl, hwf3, hpm3, hb3.trans (hb2.trans hb1)⟩
        · exact Or.inr ⟨(hb2.trans hb1) ▸ hb3, by simp [herr3]⟩
      · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
    · exact Or.inr ⟨hb1, by simp [herr1, bind, Except.bind]⟩
  | sameIndividualAtom ha1 ha2 =>
    simp only [List.map_cons, ofTerminal, parseSWRLAtom]
    rcases parseSWRLIArg_complete ha1 hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [h1, bind, Except.bind]
      rcases parseSWRLIArg_complete ha2 hwf1 hpm1 with ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
      · simp only [h2, List.map_cons, ofTerminal, expectRParenTok]
        exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
      · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
    · exact Or.inr ⟨hb1, by simp [herr1, bind, Except.bind]⟩
  | differentIndividualsAtom ha1 ha2 =>
    simp only [List.map_cons, ofTerminal, parseSWRLAtom]
    rcases parseSWRLIArg_complete ha1 hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [h1, bind, Except.bind]
      rcases parseSWRLIArg_complete ha2 hwf1 hpm1 with ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
      · simp only [h2, List.map_cons, ofTerminal, expectRParenTok]
        exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
      · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
    · exact Or.inr ⟨hb1, by simp [herr1, bind, Except.bind]⟩
  | builtinAtom hb hargs =>
    simp only [List.map_cons, ofTerminal, parseSWRLAtom]
    rcases parseIRI_complete hb hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [h1, bind, Except.bind]
      rcases parseManyUntilRParen_complete (p := parseSWRLDArg) (P := SWRLDArgG IRIR)
          (hdec := fun _ _ _ _ _ => parseSWRLDArg_len_lt)
          (fun h => swrlDArgG_head_ne_rparen h) (fun h => parseSWRLDArg_complete h)
          hargs [] st1 hwf1 hpm1 with
        ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
      · simp only [List.reverse_nil, List.nil_append] at h2
        simp only [h2]
        exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
      · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
    · exact Or.inr ⟨hb1, by simp [herr1, bind, Except.bind]⟩

private theorem parseSWRLRuleBody_sound {docId : String} {rest rem : List Token}
    {st st' : ExpandState} {r : SWRL.SWRLRule} (hwf : StateWF st) (hnc : NoColonPrefixes rest)
    (h : parseSWRLRuleBody docId rest st = .ok (r, rem, st')) :
    SWRLRuleG IRIR (fun _ _ => AnnotationsR) docId st.prefixes
      (.keyword "DLSafeRule" :: .lparen :: rest.map toTerminal) (rem.map toTerminal) r ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  obtain ⟨rem0, h0, h⟩ := except_bind_ok' h
  obtain ⟨rem1, h1, h⟩ := except_bind_ok' h
  obtain ⟨⟨body, rem2, st1⟩, h2, h⟩ := except_bind_ok' h
  obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
  obtain ⟨⟨head, rem4, st2⟩, h4, h⟩ := except_bind_ok' h
  obtain ⟨rem5, h5, h⟩ := except_bind_ok' h
  injection h with h'; injection h' with hr h''; injection h'' with hrem hst
  subst hr; subst hrem; subst hst
  obtain ⟨hann, hnc0⟩ := skipAnnotations_sound hnc h0
  rw [expectKwLParen_iff] at h1; subst h1
  obtain ⟨hbody, hwf1, hpm1, hb1, hnc2⟩ :=
    parseManyUntilRParen_sound parseSWRLAtom_sound hwf (noColonPrefixes_tail (noColonPrefixes_tail hnc0)) h2
  rw [expectKwLParen_iff] at h3; subst h3
  obtain ⟨hhead, hwf2, hpm2, hb2, hnc4⟩ :=
    parseManyUntilRParen_sound parseSWRLAtom_sound hwf1 (noColonPrefixes_tail (noColonPrefixes_tail hnc2)) h4
  rw [expectRParenTok_iff] at h5; subst h5
  rw [hpm1] at hhead
  exact ⟨.mk hann hbody hhead, hwf2, hpm2.trans hpm1, hb2.trans hb1, noColonPrefixes_tail hnc4⟩

private theorem parseSWRLRuleBody_complete {docId : String} {pm : PrefixMap}
    {rest rem : List Terminal} {r : SWRL.SWRLRule} {st : ExpandState}
    (h : SWRLRuleG IRIR (fun _ _ => AnnotationsR) docId pm
      (.keyword "DLSafeRule" :: .lparen :: rest) rem r)
    (hwf : StateWF st) (hpm : st.prefixes = pm) :
    (∃ st', parseSWRLRuleBody docId (rest.map ofTerminal) st =
        .ok (r, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseSWRLRuleBody docId (rest.map ofTerminal) st) := by
  cases h with
  | mk hann hbody hhead =>
    unfold parseSWRLRuleBody
    have hs := skipAnnotations_complete hann
    simp only [hs, List.map_cons, ofTerminal, bind, Except.bind, expectKwLParen, beq_self_eq_true,
      ↓reduceIte]
    rcases parseManyUntilRParen_complete (p := parseSWRLAtom docId) (P := SWRLAtomG IRIR docId)
        (hdec := fun _ _ _ _ _ => parseSWRLAtom_len_lt)
        (fun h => swrlAtomG_head_ne_rparen h) (fun h => parseSWRLAtom_complete h)
        hbody [] st hwf hpm with
      ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
    · simp only [List.reverse_nil, List.nil_append] at h1
      simp only [h1, List.map_cons, ofTerminal, beq_self_eq_true, ↓reduceIte]
      rcases parseManyUntilRParen_complete (p := parseSWRLAtom docId) (P := SWRLAtomG IRIR docId)
          (hdec := fun _ _ _ _ _ => parseSWRLAtom_len_lt)
          (fun h => swrlAtomG_head_ne_rparen h) (fun h => parseSWRLAtom_complete h)
          hhead [] st1 hwf1 hpm1 with
        ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
      · simp only [List.reverse_nil, List.nil_append] at h2
        simp only [h2, List.map_cons, ofTerminal, expectRParenTok]
        exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
      · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
    · exact Or.inr ⟨hb1, by simp [herr1]⟩

/-! ### 8. Top-Level Body Items (`parseBodyItemParen` and `parseBodyItem`) -/

/-- Map `FunctionalSyntax.ParsedBodyItem` to `FunctionalSyntaxSpec.BodyItemR`. -/
def toBodyItemR : ParsedBodyItem → BodyItemR
  | .imp iri => .imp iri
  | .ontAnnot => .ontAnnot
  | .decl d => .item (.decl d)
  | .annot a => .item (.annot a)
  | .logical ax => .item (.logical ax)
  | .rule r => .item (.rule r)

/-- Inverse map from `FunctionalSyntaxSpec.BodyItemR` to `FunctionalSyntax.ParsedBodyItem`. -/
def ofBodyItemR : BodyItemR → ParsedBodyItem
  | .imp iri => .imp iri
  | .ontAnnot => .ontAnnot
  | .item (.decl d) => .decl d
  | .item (.annot a) => .annot a
  | .item (.logical ax) => .logical ax
  | .item (.rule r) => .rule r

private theorem toBodyItemR_ofBodyItemR (b : BodyItemR) : toBodyItemR (ofBodyItemR b) = b := by
  cases b with
  | imp _ | ontAnnot => rfl
  | item d => cases d <;> rfl

private theorem parseBodyItemParen_sound {docId k : String} {rest rem : List Token}
    {st st' : ExpandState} {it : ParsedBodyItem}
    (hwf : StateWF st) (hnc : NoColonPrefixes rest)
    (h : parseBodyItemParen docId k rest st = .ok (it, rem, st')) :
    BodyItemP docId st.prefixes (.keyword k :: .lparen :: rest.map toTerminal) (rem.map toTerminal)
      (toBodyItemR it) ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  unfold parseBodyItemParen at h
  by_cases hImp : k = "Import"
  · subst hImp
    simp only [beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨⟨tgt, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨rem2, h2, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs
    rw [expectRParenTok_iff] at h2; subst h2
    obtain ⟨hiri, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc h1
    exact ⟨.imp (.mk hiri), hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
  simp only [beq_eq_false_iff_ne.mpr hImp, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hRule : k = "DLSafeRule"
  · subst hRule
    simp only [beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs
    obtain ⟨hrG, hwf1, hpm1, hb1, hnc1⟩ := parseSWRLRuleBody_sound hwf hnc h1
    exact ⟨.item (.dlSafeRule hrG), hwf1, hpm1, hb1, hnc1⟩
  simp only [beq_eq_false_iff_ne.mpr hRule, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨rem0, h0, h⟩ := except_bind_ok' h
  obtain ⟨hann, hnc0⟩ := skipAnnotations_sound hnc h0
  split at h
  -- Declaration
  · obtain ⟨⟨d, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨rem2, h2, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h2; subst h2
    obtain ⟨hd, hwf1, hpm1, hb1, hnc1⟩ := parseEntity_sound hwf hnc0 h1
    exact ⟨.item (.declaration hann hd), hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
  -- AnnotationAssertion
  · obtain ⟨⟨prop, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨subj, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨⟨val, rem3, st3⟩, h3, h⟩ := except_bind_ok' h
    obtain ⟨rem4, h4, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h4; subst h4
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseAnnotationSubject_sound hwf1 hnc1 h2
    obtain ⟨h3G, hwf3, hpm3, hb3, hnc3⟩ := parseAnnotationValue_sound hwf2 hnc2 h3
    rw [hpm1] at h2G; rw [hpm2, hpm1] at h3G
    exact ⟨.item (.annotAssertion hann h1G h2G h3G), hwf3, hpm3.trans (hpm2.trans hpm1),
      hb3.trans (hb2.trans hb1), noColonPrefixes_tail hnc3⟩
  -- SubAnnotationPropertyOf
  · obtain ⟨⟨sub, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨sup, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseIRI_sound hwf1 hnc1 h2
    rw [hpm1] at h2G
    exact ⟨.item (.subAnnotProp hann h1G h2G), hwf2, hpm2.trans hpm1, hb2.trans hb1,
      noColonPrefixes_tail hnc2⟩
  -- AnnotationPropertyDomain
  · obtain ⟨⟨prop, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨dom, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseIRI_sound hwf1 hnc1 h2
    rw [hpm1] at h2G
    exact ⟨.item (.annotDomain hann h1G h2G), hwf2, hpm2.trans hpm1, hb2.trans hb1,
      noColonPrefixes_tail hnc2⟩
  -- AnnotationPropertyRange
  · obtain ⟨⟨prop, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨rng, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseIRI_sound hwf1 hnc1 h2
    rw [hpm1] at h2G
    exact ⟨.item (.annotRange hann h1G h2G), hwf2, hpm2.trans hpm1, hb2.trans hb1,
      noColonPrefixes_tail hnc2⟩
  -- SubClassOf
  · obtain ⟨⟨a, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨b, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseClassExpr_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseClassExpr_sound hwf1 hnc1 h2
    rw [hpm1] at h2G
    exact ⟨.item (.subClassOf hann h1G h2G), hwf2, hpm2.trans hpm1, hb2.trans hb1,
      noColonPrefixes_tail hnc2⟩
  -- EquivalentClasses
  · obtain ⟨⟨cs, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs
    obtain ⟨c1, c2, restC, _, _, rfl, hc1, hc2, hcs, hwf1, hpm1, hb1, hnc1⟩ :=
      parseAtLeastTwo_sound parseClassExpr_sound hwf hnc0 h1
    exact ⟨.item (.equivalentClasses hann hc1 hc2 hcs), hwf1, hpm1, hb1, hnc1⟩
  -- DisjointClasses
  · obtain ⟨⟨cs, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs
    obtain ⟨c1, c2, restC, _, _, rfl, hc1, hc2, hcs, hwf1, hpm1, hb1, hnc1⟩ :=
      parseAtLeastTwo_sound parseClassExpr_sound hwf hnc0 h1
    exact ⟨.item (.disjointClasses hann hc1 hc2 hcs), hwf1, hpm1, hb1, hnc1⟩
  -- DisjointUnion
  · obtain ⟨⟨head, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨cs, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs
    obtain ⟨hhG, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc0 h1
    obtain ⟨c1, c2, restC, _, _, rfl, hc1, hc2, hcs, hwf2, hpm2, hb2, hnc2⟩ :=
      parseAtLeastTwo_sound parseClassExpr_sound hwf1 hnc1 h2
    rw [hpm1] at hc1 hc2 hcs
    exact ⟨.item (.disjointUnion hann hhG hc1 hc2 hcs), hwf2, hpm2.trans hpm1, hb2.trans hb1, hnc2⟩
  -- SubObjectPropertyOf
  · split at h
    · rename_i rem1
      obtain ⟨⟨rs, rem2, st1⟩, h1, h⟩ := except_bind_ok' h
      obtain ⟨⟨sup, rem3, st2⟩, h2, h⟩ := except_bind_ok' h
      obtain ⟨rem4, h3, h⟩ := except_bind_ok' h
      injection h with h'; injection h' with hit h''; injection h'' with hr hs
      subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h3; subst h3
      obtain ⟨r1, r2, restR, _, _, rfl, hr1, hr2, hrs, hwf1, hpm1, hb1, hnc1⟩ :=
        parseAtLeastTwo_sound parseObjProp_sound hwf (noColonPrefixes_tail (noColonPrefixes_tail hnc0)) h1
      obtain ⟨hsup, hwf2, hpm2, hb2, hnc2⟩ := parseObjProp_sound hwf1 hnc1 h2
      rw [hpm1] at hsup
      exact ⟨.item (.subObjectPropertyChain hann hr1 hr2 hrs hsup), hwf2, hpm2.trans hpm1,
        hb2.trans hb1, noColonPrefixes_tail hnc2⟩
    · cases h
    · obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
      obtain ⟨⟨s, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
      obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
      injection h with h'; injection h' with hit h''; injection h'' with hr hs
      subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h3; subst h3
      obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hnc0 h1
      obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseObjProp_sound hwf1 hnc1 h2
      rw [hpm1] at h2G
      exact ⟨.item (.subObjectProperty hann h1G h2G), hwf2, hpm2.trans hpm1, hb2.trans hb1,
        noColonPrefixes_tail hnc2⟩
  -- EquivalentObjectProperties
  · obtain ⟨⟨rs, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs
    obtain ⟨r1, r2, restR, _, _, rfl, hr1, hr2, hrs, hwf1, hpm1, hb1, hnc1⟩ :=
      parseAtLeastTwo_sound parseObjProp_sound hwf hnc0 h1
    exact ⟨.item (.equivalentObjectProperties hann hr1 hr2 hrs), hwf1, hpm1, hb1, hnc1⟩
  -- DisjointObjectProperties
  · obtain ⟨⟨rs, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs
    obtain ⟨r1, r2, restR, _, _, rfl, hr1, hr2, hrs, hwf1, hpm1, hb1, hnc1⟩ :=
      parseAtLeastTwo_sound parseObjProp_sound hwf hnc0 h1
    exact ⟨.item (.disjointObjectProperties hann hr1 hr2 hrs), hwf1, hpm1, hb1, hnc1⟩
  -- InverseObjectProperties
  · obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨s, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseObjProp_sound hwf1 hnc1 h2
    rw [hpm1] at h2G
    exact ⟨.item (.inverseObjectProperties hann h1G h2G), hwf2, hpm2.trans hpm1, hb2.trans hb1,
      noColonPrefixes_tail hnc2⟩
  -- ObjectPropertyDomain
  · obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨c, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseClassExpr_sound hwf1 hnc1 h2
    rw [hpm1] at h2G
    exact ⟨.item (.objectPropertyDomain hann h1G h2G), hwf2, hpm2.trans hpm1, hb2.trans hb1,
      noColonPrefixes_tail hnc2⟩
  -- ObjectPropertyRange
  · obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨c, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseClassExpr_sound hwf1 hnc1 h2
    rw [hpm1] at h2G
    exact ⟨.item (.objectPropertyRange hann h1G h2G), hwf2, hpm2.trans hpm1, hb2.trans hb1,
      noColonPrefixes_tail hnc2⟩
  -- FunctionalObjectProperty .. TransitiveObjectProperty (7 unary object property axioms)
  · obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨rem2, h2, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h2; subst h2
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hnc0 h1
    exact ⟨.item (.functionalObjectProperty hann h1G), hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
  · obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨rem2, h2, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h2; subst h2
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hnc0 h1
    exact ⟨.item (.inverseFunctionalObjectProperty hann h1G), hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
  · obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨rem2, h2, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h2; subst h2
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hnc0 h1
    exact ⟨.item (.reflexiveObjectProperty hann h1G), hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
  · obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨rem2, h2, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h2; subst h2
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hnc0 h1
    exact ⟨.item (.irreflexiveObjectProperty hann h1G), hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
  · obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨rem2, h2, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h2; subst h2
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hnc0 h1
    exact ⟨.item (.symmetricObjectProperty hann h1G), hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
  · obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨rem2, h2, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h2; subst h2
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hnc0 h1
    exact ⟨.item (.asymmetricObjectProperty hann h1G), hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
  · obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨rem2, h2, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h2; subst h2
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hnc0 h1
    exact ⟨.item (.transitiveObjectProperty hann h1G), hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
  -- SubDataPropertyOf
  · obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨s, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseIRI_sound hwf1 hnc1 h2
    rw [hpm1] at h2G
    exact ⟨.item (.subDataProperty hann h1G h2G), hwf2, hpm2.trans hpm1, hb2.trans hb1,
      noColonPrefixes_tail hnc2⟩
  -- EquivalentDataProperties
  · obtain ⟨⟨ds, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs
    obtain ⟨d1, d2, restD, _, _, rfl, hd1, hd2, hds, hwf1, hpm1, hb1, hnc1⟩ :=
      parseAtLeastTwo_sound parseIRI_sound hwf hnc0 h1
    exact ⟨.item (.equivalentDataProperties hann hd1 hd2 hds), hwf1, hpm1, hb1, hnc1⟩
  -- DisjointDataProperties
  · obtain ⟨⟨ds, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs
    obtain ⟨d1, d2, restD, _, _, rfl, hd1, hd2, hds, hwf1, hpm1, hb1, hnc1⟩ :=
      parseAtLeastTwo_sound parseIRI_sound hwf hnc0 h1
    exact ⟨.item (.disjointDataProperties hann hd1 hd2 hds), hwf1, hpm1, hb1, hnc1⟩
  -- DataPropertyDomain
  · obtain ⟨⟨dp, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨c, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseClassExpr_sound hwf1 hnc1 h2
    rw [hpm1] at h2G
    exact ⟨.item (.dataPropertyDomain hann h1G h2G), hwf2, hpm2.trans hpm1, hb2.trans hb1,
      noColonPrefixes_tail hnc2⟩
  -- DataPropertyRange
  · obtain ⟨⟨dp, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨d, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseDataRange_sound hwf1 hnc1 h2
    rw [hpm1] at h2G
    exact ⟨.item (.dataPropertyRange hann h1G h2G), hwf2, hpm2.trans hpm1, hb2.trans hb1,
      noColonPrefixes_tail hnc2⟩
  -- FunctionalDataProperty
  · obtain ⟨⟨dp, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨rem2, h2, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h2; subst h2
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc0 h1
    exact ⟨.item (.functionalDataProperty hann h1G), hwf1, hpm1, hb1, noColonPrefixes_tail hnc1⟩
  -- DatatypeDefinition
  · obtain ⟨⟨dt, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨d, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseDataRange_sound hwf1 hnc1 h2
    rw [hpm1] at h2G
    exact ⟨.item (.datatypeDefinition hann h1G h2G), hwf2, hpm2.trans hpm1, hb2.trans hb1,
      noColonPrefixes_tail hnc2⟩
  -- HasKey
  · obtain ⟨⟨c, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨hcG, hwf1, hpm1, hb1, hnc1⟩ := parseClassExpr_sound hwf hnc0 h1
    cases rem1 with
    | nil => cases h
    | cons t1 rem2 =>
      cases t1 <;> simp only at h
      all_goals try cases h
      obtain ⟨⟨os, rem3, st2⟩, h2, h⟩ := except_bind_ok' h
      obtain ⟨hosG, hwf2, hpm2, hb2, hnc2⟩ :=
        parseManyUntilRParen_sound parseObjProp_sound hwf1 (noColonPrefixes_tail hnc1) h2
      cases rem3 with
      | nil => cases h
      | cons t2 rem4 =>
        cases t2 <;> simp only at h
        all_goals try cases h
        obtain ⟨⟨ds, rem5, st3⟩, h3, h⟩ := except_bind_ok' h
        obtain ⟨rem6, h4, h⟩ := except_bind_ok' h
        injection h with h'; injection h' with hit h''; injection h'' with hr hs
        subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h4; subst h4
        obtain ⟨hdsG, hwf3, hpm3, hb3, hnc3⟩ :=
          parseManyUntilRParen_sound parseIRI_sound hwf2 (noColonPrefixes_tail hnc2) h3
        rw [hpm1] at hosG; rw [hpm2, hpm1] at hdsG
        exact ⟨.item (.hasKey hann hcG hosG hdsG), hwf3, hpm3.trans (hpm2.trans hpm1),
          hb3.trans (hb2.trans hb1), noColonPrefixes_tail hnc3⟩
  -- SameIndividual
  · obtain ⟨⟨inds, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs
    obtain ⟨a1, a2, restI, _, _, rfl, ha1, ha2, hinds, hwf1, hpm1, hb1, hnc1⟩ :=
      parseAtLeastTwo_sound parseIndividual_sound hwf hnc0 h1
    exact ⟨.item (.sameIndividual hann ha1 ha2 hinds), hwf1, hpm1, hb1, hnc1⟩
  -- DifferentIndividuals
  · obtain ⟨⟨inds, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs
    obtain ⟨a1, a2, restI, _, _, rfl, ha1, ha2, hinds, hwf1, hpm1, hb1, hnc1⟩ :=
      parseAtLeastTwo_sound parseIndividual_sound hwf hnc0 h1
    exact ⟨.item (.differentIndividuals hann ha1 ha2 hinds), hwf1, hpm1, hb1, hnc1⟩
  -- ClassAssertion
  · obtain ⟨⟨c, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨a, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨rem3, h3, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h3; subst h3
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseClassExpr_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseIndividual_sound hwf1 hnc1 h2
    rw [hpm1] at h2G
    exact ⟨.item (.classAssertion hann h1G h2G), hwf2, hpm2.trans hpm1, hb2.trans hb1,
      noColonPrefixes_tail hnc2⟩
  -- ObjectPropertyAssertion
  · obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨a, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨⟨b, rem3, st3⟩, h3, h⟩ := except_bind_ok' h
    obtain ⟨rem4, h4, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h4; subst h4
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseIndividual_sound hwf1 hnc1 h2
    obtain ⟨h3G, hwf3, hpm3, hb3, hnc3⟩ := parseIndividual_sound hwf2 hnc2 h3
    rw [hpm1] at h2G; rw [hpm2, hpm1] at h3G
    exact ⟨.item (.objectAssertion hann h1G h2G h3G), hwf3, hpm3.trans (hpm2.trans hpm1),
      hb3.trans (hb2.trans hb1), noColonPrefixes_tail hnc3⟩
  -- NegativeObjectPropertyAssertion
  · obtain ⟨⟨r, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨a, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨⟨b, rem3, st3⟩, h3, h⟩ := except_bind_ok' h
    obtain ⟨rem4, h4, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h4; subst h4
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseObjProp_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseIndividual_sound hwf1 hnc1 h2
    obtain ⟨h3G, hwf3, hpm3, hb3, hnc3⟩ := parseIndividual_sound hwf2 hnc2 h3
    rw [hpm1] at h2G; rw [hpm2, hpm1] at h3G
    exact ⟨.item (.negativeObjectAssertion hann h1G h2G h3G), hwf3, hpm3.trans (hpm2.trans hpm1),
      hb3.trans (hb2.trans hb1), noColonPrefixes_tail hnc3⟩
  -- DataPropertyAssertion
  · obtain ⟨⟨dp, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨a, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨⟨l, rem3, st3⟩, h3, h⟩ := except_bind_ok' h
    obtain ⟨rem4, h4, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h4; subst h4
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseIndividual_sound hwf1 hnc1 h2
    obtain ⟨h3G, hwf3, hpm3, hb3, hnc3⟩ := parseLiteral_sound hwf2 hnc2 h3
    rw [hpm1] at h2G; rw [hpm2, hpm1] at h3G
    exact ⟨.item (.dataAssertion hann h1G h2G h3G), hwf3, hpm3.trans (hpm2.trans hpm1),
      hb3.trans (hb2.trans hb1), noColonPrefixes_tail hnc3⟩
  -- NegativeDataPropertyAssertion
  · obtain ⟨⟨dp, rem1, st1⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨a, rem2, st2⟩, h2, h⟩ := except_bind_ok' h
    obtain ⟨⟨l, rem3, st3⟩, h3, h⟩ := except_bind_ok' h
    obtain ⟨rem4, h4, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs; rw [expectRParenTok_iff] at h4; subst h4
    obtain ⟨h1G, hwf1, hpm1, hb1, hnc1⟩ := parseIRI_sound hwf hnc0 h1
    obtain ⟨h2G, hwf2, hpm2, hb2, hnc2⟩ := parseIndividual_sound hwf1 hnc1 h2
    obtain ⟨h3G, hwf3, hpm3, hb3, hnc3⟩ := parseLiteral_sound hwf2 hnc2 h3
    rw [hpm1] at h2G; rw [hpm2, hpm1] at h3G
    exact ⟨.item (.negativeDataAssertion hann h1G h2G h3G), hwf3, hpm3.trans (hpm2.trans hpm1),
      hb3.trans (hb2.trans hb1), noColonPrefixes_tail hnc3⟩
  -- Unsupported keyword
  · cases h

private theorem parseBodyItem_sound {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {it : ParsedBodyItem}
    (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseBodyItem docId ts st = .ok (it, rem, st')) :
    BodyItemP docId st.prefixes (ts.map toTerminal) (rem.map toTerminal) (toBodyItemR it) ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  unfold parseBodyItem at h
  split at h
  · rename_i rest
    obtain ⟨rem1, h1, h⟩ := except_bind_ok' h
    injection h with h'; injection h' with hit h''; injection h'' with hr hs
    subst hit; subst hr; subst hs
    obtain ⟨rest1, heq, hb, hnc1⟩ := skipBalanced_sound (noColonPrefixes_tail hnc) h1
    subst heq
    exact ⟨.ontAnnot (.mk hb), hwf, rfl, rfl, hnc1⟩
  · rename_i k rest
    exact parseBodyItemParen_sound hwf (noColonPrefixes_tail (noColonPrefixes_tail hnc)) h
  · cases h
  · cases h
  · cases h

private theorem parseBodyItem_kw {docId k : String} {rest : List Token} {st : ExpandState}
    (h : k ≠ "Annotation") :
    parseBodyItem docId (.keyword k :: .lparen :: rest) st =
      parseBodyItemParen docId k rest st := by
  unfold parseBodyItem; split
  · rename_i _ heq; exact False.elim (h (Token.keyword.inj (List.cons.inj heq).1))
  · rename_i k' rest' _ heq
    injection heq with h1 h2; injection h1 with hk; injection h2 with _ hr; subst hk; subst hr; rfl
  · rename_i _ _ _ hx heq
    injection heq with _ h2; rw [← h2] at hx; exact False.elim (hx rest rfl)
  · rename_i _ _ _ _ hx heq
    injection heq with h1 _; rw [← h1] at hx; exact False.elim (hx k rfl)
  · rename_i heq; cases heq

private theorem parseBodyItem_complete {docId : String} {pm : PrefixMap}
    {ts rem : List Terminal} {it : BodyItemR} {st : ExpandState}
    (h : BodyItemP docId pm ts rem it) (hwf : StateWF st) (hpm : st.prefixes = pm) :
    (∃ st', parseBodyItem docId (ts.map ofTerminal) st =
        .ok (ofBodyItemR it, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseBodyItem docId (ts.map ofTerminal) st) := by
  cases h with
  | imp himp =>
    cases himp with
    | mk hiri =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, ↓reduceIte]
      rcases parseIRI_complete hiri hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [h1, bind, Except.bind, List.map_cons, ofTerminal, expectRParenTok]
        exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1, bind, Except.bind]⟩
  | ontAnnot ha =>
    cases ha with
    | mk hb =>
      simp only [List.map_cons, ofTerminal, parseBodyItem, skipBalanced_complete hb, bind,
        Except.bind, ofBodyItemR]
      exact Or.inl ⟨st, rfl, hwf, hpm, rfl⟩
  | item hax =>
    cases hax with
    | dlSafeRule hr =>
      cases hr with
      | mk hann hbody hhead =>
        simp only [List.map_cons, ofTerminal, ofBodyItemR]
        rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
        simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        rcases parseSWRLRuleBody_complete (.mk hann hbody hhead) hwf hpm with
          ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
        · simp only [h1, bind, Except.bind]
          exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
        · exact Or.inr ⟨hb1, by simp [herr1, bind, Except.bind]⟩
    | declaration hann hd =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseEntity_complete hd hwf hpm with ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [h1, List.map_cons, ofTerminal, expectRParenTok]
        exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | annotAssertion hann h1 h2 h3 =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseIRI_complete h1 hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseAnnotationSubject_complete h2 hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2]
          rcases parseAnnotationValue_complete h3 hwf2 hpm2 with ⟨st3, hp3, hwf3, hpm3, hb3⟩ | ⟨hb3, herr3⟩
          · simp only [hp3, List.map_cons, ofTerminal, expectRParenTok]
            exact Or.inl ⟨st3, rfl, hwf3, hpm3, hb3.trans (hb2.trans hb1)⟩
          · exact Or.inr ⟨(hb2.trans hb1) ▸ hb3, by simp [herr3]⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | subAnnotProp hann h1 h2 =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseIRI_complete h1 hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseIRI_complete h2 hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2, List.map_cons, ofTerminal, expectRParenTok]
          exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | annotDomain hann h1 h2 =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseIRI_complete h1 hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseIRI_complete h2 hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2, List.map_cons, ofTerminal, expectRParenTok]
          exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | annotRange hann h1 h2 =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseIRI_complete h1 hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseIRI_complete h2 hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2, List.map_cons, ofTerminal, expectRParenTok]
          exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | subClassOf hann h1 h2 =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseClassExpr_complete h1 hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseClassExpr_complete h2 hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2, List.map_cons, ofTerminal, expectRParenTok]
          exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | equivalentClasses hann hc1 hc2 hcs =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseAtLeastTwo_complete (ctx := "EquivalentClasses") (p := parseClassExpr docId)
          (P := ClassExprG IRIR docId) (hdec := fun _ _ _ _ _ => parseClassExpr_len_lt)
          (fun h => classExprG_head_ne_rparen h) (fun h => parseClassExpr_complete h)
          hc1 hc2 hcs hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]; exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | disjointClasses hann hc1 hc2 hcs =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseAtLeastTwo_complete (ctx := "DisjointClasses") (p := parseClassExpr docId)
          (P := ClassExprG IRIR docId) (hdec := fun _ _ _ _ _ => parseClassExpr_len_lt)
          (fun h => classExprG_head_ne_rparen h) (fun h => parseClassExpr_complete h)
          hc1 hc2 hcs hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]; exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | disjointUnion hann hh hc1 hc2 hcs =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseIRI_complete hh hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseAtLeastTwo_complete (ctx := "DisjointUnion") (p := parseClassExpr docId)
            (P := ClassExprG IRIR docId) (hdec := fun _ _ _ _ _ => parseClassExpr_len_lt)
            (fun h => classExprG_head_ne_rparen h) (fun h => parseClassExpr_complete h)
            hc1 hc2 hcs hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2]; exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | @subObjectProperty _ ts1 _ _ _ _ hann hr hs =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      have hnotChain : ∀ x, ts1.map ofTerminal ≠ .keyword "ObjectPropertyChain" :: x := by
        intro x heq
        cases hr with
        | inverse _ => simp [ofTerminal] at heq
        | named hiri =>
          cases ts1 with
          | nil => cases heq
          | cons t _ => cases t <;> simp [ofTerminal] at heq; exact False.elim ((irir_head_ne hiri).2.2.2.2 _ rfl)
      split
      · rename_i r heq; exact False.elim (hnotChain (.lparen :: r) heq)
      · rename_i r _ heq; exact False.elim (hnotChain r heq)
      · rcases parseObjProp_complete hr hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
        · simp only [hp1]
          rcases parseObjProp_complete hs hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
          · simp only [hp2, List.map_cons, ofTerminal, expectRParenTok]
            exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
          · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
        · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | subObjectPropertyChain hann hr1 hr2 hrs hsup =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind, List.map_cons, ofTerminal]
      rcases parseAtLeastTwo_complete (ctx := "ObjectPropertyChain") (p := parseObjProp)
          (P := ObjPropG IRIR) (hdec := fun _ _ _ _ _ => parseObjProp_len_lt)
          (fun h => objPropG_head_ne_rparen h) (fun h => parseObjProp_complete h)
          hr1 hr2 hrs hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseObjProp_complete hsup hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2, List.map_cons, ofTerminal, expectRParenTok]
          exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | equivalentObjectProperties hann hr1 hr2 hrs =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseAtLeastTwo_complete (ctx := "EquivalentObjectProperties") (p := parseObjProp)
          (P := ObjPropG IRIR) (hdec := fun _ _ _ _ _ => parseObjProp_len_lt)
          (fun h => objPropG_head_ne_rparen h) (fun h => parseObjProp_complete h)
          hr1 hr2 hrs hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]; exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | disjointObjectProperties hann hr1 hr2 hrs =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseAtLeastTwo_complete (ctx := "DisjointObjectProperties") (p := parseObjProp)
          (P := ObjPropG IRIR) (hdec := fun _ _ _ _ _ => parseObjProp_len_lt)
          (fun h => objPropG_head_ne_rparen h) (fun h => parseObjProp_complete h)
          hr1 hr2 hrs hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]; exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | inverseObjectProperties hann hr hs =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseObjProp_complete hr hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseObjProp_complete hs hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2, List.map_cons, ofTerminal, expectRParenTok]
          exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | objectPropertyDomain hann hr hc =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseObjProp_complete hr hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseClassExpr_complete hc hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2, List.map_cons, ofTerminal, expectRParenTok]
          exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | objectPropertyRange hann hr hc =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseObjProp_complete hr hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseClassExpr_complete hc hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2, List.map_cons, ofTerminal, expectRParenTok]
          exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | functionalObjectProperty hann hr =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseObjProp_complete hr hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1, List.map_cons, ofTerminal, expectRParenTok]
        exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | inverseFunctionalObjectProperty hann hr =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseObjProp_complete hr hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1, List.map_cons, ofTerminal, expectRParenTok]
        exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | reflexiveObjectProperty hann hr =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseObjProp_complete hr hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1, List.map_cons, ofTerminal, expectRParenTok]
        exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | irreflexiveObjectProperty hann hr =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseObjProp_complete hr hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1, List.map_cons, ofTerminal, expectRParenTok]
        exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | symmetricObjectProperty hann hr =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseObjProp_complete hr hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1, List.map_cons, ofTerminal, expectRParenTok]
        exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | asymmetricObjectProperty hann hr =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseObjProp_complete hr hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1, List.map_cons, ofTerminal, expectRParenTok]
        exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | transitiveObjectProperty hann hr =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseObjProp_complete hr hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1, List.map_cons, ofTerminal, expectRParenTok]
        exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | subDataProperty hann h1 h2 =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseIRI_complete h1 hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseIRI_complete h2 hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2, List.map_cons, ofTerminal, expectRParenTok]
          exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | equivalentDataProperties hann hd1 hd2 hds =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseAtLeastTwo_complete (ctx := "EquivalentDataProperties") (p := parseIRI) (P := IRIR)
          (hdec := fun _ _ _ _ _ => parseIRI_len_lt)
          (fun h => (irir_head_ne h).1) (fun h => parseIRI_complete h)
          hd1 hd2 hds hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]; exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | disjointDataProperties hann hd1 hd2 hds =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseAtLeastTwo_complete (ctx := "DisjointDataProperties") (p := parseIRI) (P := IRIR)
          (hdec := fun _ _ _ _ _ => parseIRI_len_lt)
          (fun h => (irir_head_ne h).1) (fun h => parseIRI_complete h)
          hd1 hd2 hds hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]; exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | dataPropertyDomain hann hp hc =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseIRI_complete hp hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseClassExpr_complete hc hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2, List.map_cons, ofTerminal, expectRParenTok]
          exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | dataPropertyRange hann hp hd =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseIRI_complete hp hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseDataRange_complete hd hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2, List.map_cons, ofTerminal, expectRParenTok]
          exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | functionalDataProperty hann hp =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseIRI_complete hp hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1, List.map_cons, ofTerminal, expectRParenTok]
        exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | datatypeDefinition hann hdt hd =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseIRI_complete hdt hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseDataRange_complete hd hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2, List.map_cons, ofTerminal, expectRParenTok]
          exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | hasKey hann hc hos hds =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseClassExpr_complete hc hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1, List.map_cons, ofTerminal]
        rcases parseManyUntilRParen_complete (p := parseObjProp) (P := ObjPropG IRIR)
            (hdec := fun _ _ _ _ _ => parseObjProp_len_lt)
            (fun h => objPropG_head_ne_rparen h) (fun h => parseObjProp_complete h)
            hos [] st1 hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [List.reverse_nil, List.nil_append] at hp2
          simp only [hp2, List.map_cons, ofTerminal]
          rcases parseManyUntilRParen_complete (p := parseIRI) (P := IRIR)
              (hdec := fun _ _ _ _ _ => parseIRI_len_lt)
              (fun h => (irir_head_ne h).1) (fun h => parseIRI_complete h)
              hds [] st2 hwf2 hpm2 with ⟨st3, hp3, hwf3, hpm3, hb3⟩ | ⟨hb3, herr3⟩
          · simp only [List.reverse_nil, List.nil_append] at hp3
            simp only [hp3, List.map_cons, ofTerminal, expectRParenTok]
            exact Or.inl ⟨st3, rfl, hwf3, hpm3, hb3.trans (hb2.trans hb1)⟩
          · exact Or.inr ⟨(hb2.trans hb1) ▸ hb3, by simp [herr3]⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | sameIndividual hann ha1 ha2 hinds =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseAtLeastTwo_complete (ctx := "SameIndividual") (p := parseIndividual docId)
          (P := IndividualG IRIR docId) (hdec := fun _ _ _ _ _ => parseIndividual_len_lt)
          (fun h => individualG_head_ne_rparen h) (fun h => parseIndividual_complete h)
          ha1 ha2 hinds hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]; exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | differentIndividuals hann ha1 ha2 hinds =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseAtLeastTwo_complete (ctx := "DifferentIndividuals") (p := parseIndividual docId)
          (P := IndividualG IRIR docId) (hdec := fun _ _ _ _ _ => parseIndividual_len_lt)
          (fun h => individualG_head_ne_rparen h) (fun h => parseIndividual_complete h)
          ha1 ha2 hinds hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]; exact Or.inl ⟨st1, rfl, hwf1, hpm1, hb1⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | classAssertion hann hc ha =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseClassExpr_complete hc hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseIndividual_complete ha hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2, List.map_cons, ofTerminal, expectRParenTok]
          exact Or.inl ⟨st2, rfl, hwf2, hpm2, hb2.trans hb1⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | objectAssertion hann hr ha hb =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseObjProp_complete hr hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseIndividual_complete ha hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2]
          rcases parseIndividual_complete hb hwf2 hpm2 with ⟨st3, hp3, hwf3, hpm3, hb3⟩ | ⟨hb3, herr3⟩
          · simp only [hp3, List.map_cons, ofTerminal, expectRParenTok]
            exact Or.inl ⟨st3, rfl, hwf3, hpm3, hb3.trans (hb2.trans hb1)⟩
          · exact Or.inr ⟨(hb2.trans hb1) ▸ hb3, by simp [herr3]⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | negativeObjectAssertion hann hr ha hb =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseObjProp_complete hr hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseIndividual_complete ha hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2]
          rcases parseIndividual_complete hb hwf2 hpm2 with ⟨st3, hp3, hwf3, hpm3, hb3⟩ | ⟨hb3, herr3⟩
          · simp only [hp3, List.map_cons, ofTerminal, expectRParenTok]
            exact Or.inl ⟨st3, rfl, hwf3, hpm3, hb3.trans (hb2.trans hb1)⟩
          · exact Or.inr ⟨(hb2.trans hb1) ▸ hb3, by simp [herr3]⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | dataAssertion hann hp ha hl =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseIRI_complete hp hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseIndividual_complete ha hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2]
          rcases parseLiteral_complete hl hwf2 hpm2 with ⟨st3, hp3, hwf3, hpm3, hb3⟩ | ⟨hb3, herr3⟩
          · simp only [hp3, List.map_cons, ofTerminal, expectRParenTok]
            exact Or.inl ⟨st3, rfl, hwf3, hpm3, hb3.trans (hb2.trans hb1)⟩
          · exact Or.inr ⟨(hb2.trans hb1) ▸ hb3, by simp [herr3]⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩
    | negativeDataAssertion hann hp ha hl =>
      simp only [List.map_cons, ofTerminal, ofBodyItemR]
      rw [parseBodyItem_kw (by decide), parseBodyItemParen.eq_def]
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte, skipAnnotations_complete hann,
        bind, Except.bind]
      rcases parseIRI_complete hp hwf hpm with ⟨st1, hp1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [hp1]
        rcases parseIndividual_complete ha hwf1 hpm1 with ⟨st2, hp2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [hp2]
          rcases parseLiteral_complete hl hwf2 hpm2 with ⟨st3, hp3, hwf3, hpm3, hb3⟩ | ⟨hb3, herr3⟩
          · simp only [hp3, List.map_cons, ofTerminal, expectRParenTok]
            exact Or.inl ⟨st3, rfl, hwf3, hpm3, hb3.trans (hb2.trans hb1)⟩
          · exact Or.inr ⟨(hb2.trans hb1) ▸ hb3, by simp [herr3]⟩
        · exact Or.inr ⟨hb1 ▸ hb2, by simp [herr2]⟩
      · exact Or.inr ⟨hb1, by simp [herr1]⟩

/-! ### 9. Document Structure (`parsePrefixDecls`, `parseOptionalHeaderIRI`, `parseBodyItems`, `parseDocumentTokens`) -/

private theorem parsePrefixDecls_sound_aux (n : Nat) :
    ∀ {ts rem : List Token} {st st' : ExpandState}, ts.length ≤ n →
      StateWF st → NoColonPrefixes ts →
      parsePrefixDecls ts st = .ok (rem, st') →
      PrefixDeclsR st.prefixes (ts.map toTerminal) (rem.map toTerminal) st'.prefixes ∧
      StateWF st' ∧ st'.iriBudget = st.iriBudget ∧ NoColonPrefixes rem := by
  induction n with
  | zero =>
    intro ts rem st st' hlen hwf hnc h
    cases ts with
    | nil =>
      simp [parsePrefixDecls] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨.nil (by simp), hwf, rfl, hnc⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ts rem st st' hlen hwf hnc h
    unfold parsePrefixDecls at h
    split at h
    · rename_i pfx iri rest
      cases ha : st.addPrefix pfx iri with
      | error _ => simp [ha] at h
      | ok st1 =>
        simp only [ha] at h
        have hncPfx : ':' ∉ pfx.toList :=
          hnc (.prefixName pfx) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        obtain ⟨hok, hpm1, hwf1, hb1⟩ := addPrefix_sound hwf hncPfx ha
        have hncR : NoColonPrefixes rest :=
          noColonPrefixes_tail (noColonPrefixes_tail (noColonPrefixes_tail
            (noColonPrefixes_tail (noColonPrefixes_tail (noColonPrefixes_tail hnc)))))
        obtain ⟨hpd, hwf2, hb2, hnc2⟩ :=
          ih (by simp only [List.length_cons] at hlen; omega) hwf1 hncR h
        rw [hpm1] at hpd
        exact ⟨.cons hok hpd, hwf2, hb2.trans hb1, hnc2⟩
    · cases h
    · rename_i hne1 hne2
      injection h with h'; injection h' with hrem hst; subst hrem; subst hst
      refine ⟨.nil ?_, hwf, rfl, hnc⟩
      cases ts with
      | nil => simp
      | cons t rest =>
        cases t with
        | keyword k =>
          intro hk
          simp only [List.map_cons, toTerminal, List.head?_cons] at hk
          injection hk with hk'; injection hk' with hk''; subst hk''
          exact hne2 rest rfl
        | _ => simp [toTerminal]

private theorem parsePrefixDecls_complete {pm pmFinal : PrefixMap}
    {ts rem : List Terminal} (h : PrefixDeclsR pm ts rem pmFinal) :
    ∀ {st : ExpandState}, StateWF st → st.prefixes = pm → NoColonPrefixes (ts.map ofTerminal) →
      ∃ st', parsePrefixDecls (ts.map ofTerminal) st = .ok (rem.map ofTerminal, st') ∧
        StateWF st' ∧ st'.prefixes = pmFinal ∧ st'.iriBudget = st.iriBudget := by
  induction h with
  | @nil pm ts hhd =>
    intro st hwf hpm _
    refine ⟨st, ?_, hwf, hpm, rfl⟩
    cases ts with
    | nil => rfl
    | cons t rest =>
      cases t with
      | keyword k =>
        have hk : k ≠ "Prefix" := fun heq => hhd (by simp [heq])
        unfold parsePrefixDecls; simp [ofTerminal, hk]
      | _ => unfold parsePrefixDecls; simp [ofTerminal]
  | @cons pm pfx iri rest rem pmFinal hok hrest ih =>
    intro st hwf hpm hnc
    have hncPfx : ':' ∉ pfx.toList :=
      hnc (.prefixName pfx) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rw [← hpm] at hok
    obtain ⟨st1, hadd, hpm1, hwf1, hb1⟩ := addPrefix_complete hwf hncPfx hok
    have hncR : NoColonPrefixes (rest.map ofTerminal) :=
      noColonPrefixes_tail (noColonPrefixes_tail (noColonPrefixes_tail
        (noColonPrefixes_tail (noColonPrefixes_tail (noColonPrefixes_tail hnc)))))
    obtain ⟨st2, hpd, hwf2, hpm2, hb2⟩ := ih hwf1 (by rw [hpm1, hpm]) hncR
    refine ⟨st2, ?_, hwf2, hpm2, hb2.trans hb1⟩
    simp only [List.map_cons, ofTerminal, parsePrefixDecls, hadd]
    exact hpd

private theorem parseOptionalHeaderIRI_sound {ts rem : List Token} {st st' : ExpandState}
    {opt : Option IRI} (hwf : StateWF st) (hnc : NoColonPrefixes ts)
    (h : parseOptionalHeaderIRI ts st = .ok (opt, rem, st')) :
    (match opt with
      | none => rem = ts ∧ NotIRIStartR (ts.map toTerminal)
      | some iri => IRIR st.prefixes (ts.map toTerminal) (rem.map toTerminal) iri) ∧
    StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
    NoColonPrefixes rem := by
  cases ts with
  | nil =>
    simp [parseOptionalHeaderIRI] at h; rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨⟨rfl, by simp [NotIRIStartR]⟩, hwf, rfl, rfl, hnc⟩
  | cons t rest =>
    cases t with
    | fullIRI s =>
      simp only [parseOptionalHeaderIRI] at h
      injection h with h'; injection h' with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      exact ⟨.full, hwf, rfl, rfl, noColonPrefixes_tail hnc⟩
    | abbrevIRI pfx loc =>
      simp only [parseOptionalHeaderIRI] at h
      obtain ⟨⟨v, st1⟩, hexp, hret⟩ := except_bind_ok' h
      injection hret with h'; injection h' with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      have hncP : ':' ∉ pfx.toList := hnc (.abbrevIRI pfx loc) (List.mem_cons_self ..)
      obtain ⟨⟨base, hlu, rfl⟩, hp, hwf', hb⟩ := expandIRI_sound hwf hncP hexp
      exact ⟨.abbrev hlu, hwf', hp, hb, noColonPrefixes_tail hnc⟩
    | prefixName pfx =>
      simp only [parseOptionalHeaderIRI] at h
      obtain ⟨⟨v, st1⟩, hexp, hret⟩ := except_bind_ok' h
      injection hret with h'; injection h' with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      have hncP : ':' ∉ pfx.toList := hnc (.prefixName pfx) (List.mem_cons_self ..)
      obtain ⟨⟨base, hlu, rfl⟩, hp, hwf', hb⟩ := expandIRI_sound hwf hncP hexp
      simpa using ⟨.emptyLocal hlu, hwf', hp, hb, noColonPrefixes_tail hnc⟩
    | _ =>
      simp only [parseOptionalHeaderIRI] at h
      injection h with h'; injection h' with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      exact ⟨⟨rfl, by simp [NotIRIStartR, toTerminal]⟩, hwf, rfl, rfl, hnc⟩

private theorem parseOptionalHeaderIRI_complete_some {pm : PrefixMap}
    {ts rem : List Terminal} {iri : IRI} {st : ExpandState}
    (h : IRIR pm ts rem iri) (hwf : StateWF st) (hpm : st.prefixes = pm) :
    (∃ st', parseOptionalHeaderIRI (ts.map ofTerminal) st =
        .ok (some iri, rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget (parseOptionalHeaderIRI (ts.map ofTerminal) st) := by
  subst hpm
  cases h with
  | full => exact Or.inl ⟨st, rfl, hwf, rfl, rfl⟩
  | @«abbrev» pfx loc base rem hlu =>
    simp only [List.map_cons, ofTerminal, parseOptionalHeaderIRI]
    rcases expandIRI_complete (loc := loc) hwf hlu with ⟨st', hexp, hp, hwf', hb⟩ | ⟨hb, herr⟩
    · exact Or.inl ⟨st', by simp [hexp, bind, Except.bind], hwf', hp, hb⟩
    · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩
  | emptyLocal hlu =>
    simp only [List.map_cons, ofTerminal, parseOptionalHeaderIRI]
    rcases expandIRI_complete (loc := "") hwf hlu with ⟨st', hexp, hp, hwf', hb⟩ | ⟨hb, herr⟩
    · exact Or.inl ⟨st', by simp [hexp, bind, Except.bind], hwf', hp, hb⟩
    · exact Or.inr ⟨hb, by simp [herr, bind, Except.bind]⟩

private theorem parseOptionalHeaderIRI_complete_none {ts : List Terminal} {st : ExpandState}
    (hstop : NotIRIStartR ts) :
    parseOptionalHeaderIRI (ts.map ofTerminal) st = .ok (none, ts.map ofTerminal, st) := by
  cases ts with
  | nil => rfl
  | cons t rest =>
    cases t with
    | fullIRI iri => exact False.elim (hstop.1 iri rfl)
    | abbrevIRI p l => exact False.elim (hstop.2.1 p l rfl)
    | prefixName p => exact False.elim (hstop.2.2 p rfl)
    | _ => rfl

/-! #### `parseBodyItems` and `mkParsedDocR` projections -/

private def bodyImps (b : List BodyItemR) : List IRI :=
  b.filterMap (fun | .imp iri => some iri | _ => none)

private def bodyDecls (b : List BodyItemR) : List EntityDecl :=
  (b.filterMap (fun | .item d => some d | _ => none)).filterMap
    (fun | .decl d => some d | _ => none)

private def bodyAnnots (b : List BodyItemR) : List AnnotationAxiom :=
  (b.filterMap (fun | .item d => some d | _ => none)).filterMap
    (fun | .annot a => some a | _ => none)

private def bodyAxioms (b : List BodyItemR) : List Axiom :=
  (b.filterMap (fun | .item d => some d | _ => none)).filterMap
    (fun | .logical ax => some ax | _ => none)

private def bodyRules (b : List BodyItemR) : List SWRL.SWRLRule :=
  (b.filterMap (fun | .item d => some d | _ => none)).filterMap
    (fun | .rule r => some r | _ => none)

private theorem irir_len_lt {pm : PrefixMap} {a b : List Terminal} {u : IRI}
    (h : IRIR pm a b u) : b.length < a.length := by
  cases h <;> simp

private theorem individualG_len_lt {docId : String} {pm : PrefixMap} {a b : List Terminal}
    {u : Individual} (h : IndividualG IRIR docId pm a b u) : b.length < a.length := by
  cases h with
  | anon => simp
  | named hi => exact irir_len_lt hi

private theorem literalG_len_lt {pm : PrefixMap} {a b : List Terminal} {u : Literal}
    (h : LiteralG IRIR pm a b u) : b.length < a.length := by
  cases h with
  | typedLit hi => have := irir_len_lt hi; simp only [List.length_cons]; omega
  | langLit => simp only [List.length_cons]; omega
  | plainLit _ _ => simp

private theorem objPropG_len_lt {pm : PrefixMap} {a b : List Terminal} {u : ObjectProperty}
    (h : ObjPropG IRIR pm a b u) : b.length < a.length := by
  cases h with
  | named hi => exact irir_len_lt hi
  | inverse hi => have := irir_len_lt hi; simp only [List.length_cons] at this ⊢; omega

private theorem manyP_len_le {α : Type} {P : List Terminal → List Terminal → α → Prop}
    {S : List Terminal → Prop} (hle : ∀ {x y z}, P x y z → y.length ≤ x.length)
    {a b : List Terminal} {xs : List α} (hm : ManyP P S a b xs) : b.length ≤ a.length := by
  induction hm with
  | nil _ => exact Nat.le_refl _
  | cons h1 _ ih => exact Nat.le_trans ih (hle h1)

private theorem balancedR_len_le {a b : List Terminal} (hb : BalancedR a b) : b.length ≤ a.length := by
  induction hb with
  | nil _ => exact Nat.le_refl _
  | paren _ _ ih1 ih2 => simp only [List.length_cons] at ih1 ⊢; omega
  | atom _ _ _ ih => simp only [List.length_cons]; omega

private theorem annotationsR_len_le {a b : List Terminal} (ha : AnnotationsR a b) :
    b.length ≤ a.length := by
  induction ha with
  | nil _ => exact Nat.le_refl _
  | cons h1 _ ih =>
    cases h1 with
    | mk hb => have := balancedR_len_le hb; simp only [List.length_cons] at this ⊢; omega

private theorem dataRangeG_len_le {pm : PrefixMap} {a b : List Terminal} {d : DataRange}
    (h : DataRangeG IRIR pm a b d) : b.length ≤ a.length := by
  refine @DataRangeG.rec IRIR pm (fun a b _ _ => b.length ≤ a.length)
    (fun a b _ _ => b.length ≤ a.length) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b d h
  · intro _ _ _ hi; exact Nat.le_of_lt (irir_len_lt hi)
  · intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ h1; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ h1 h2
    have := literalG_len_lt h1
    have := manyP_len_le (fun h => Nat.le_of_lt (literalG_len_lt h)) h2
    simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ _ _ h1 h2 h3
    have := irir_len_lt h1
    have hfp : ∀ {x y f}, FacetPairG IRIR pm x y f → y.length ≤ x.length := fun ⟨_, hi, hl⟩ =>
      Nat.le_of_lt (Nat.lt_trans (literalG_len_lt hl) (irir_len_lt hi))
    have := hfp h2; have := manyP_len_le hfp h3
    simp only [List.length_cons] at *; omega
  · intro _ _; exact Nat.le_refl _
  · intro _ _ _ _ _ _ _ h1 h2; exact Nat.le_trans h2 h1

private theorem classExprG_len_le {docId : String} {pm : PrefixMap} {a b : List Terminal}
    {c : ClassExpr} (h : ClassExprG IRIR docId pm a b c) : b.length ≤ a.length := by
  refine @ClassExprG.rec IRIR docId pm (fun a b _ _ => b.length ≤ a.length)
    (fun a b _ _ => b.length ≤ a.length)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b c h
  · intro _ _ _ hi; exact Nat.le_of_lt (irir_len_lt hi)
  · intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ h1; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ h1 h2
    have := individualG_len_lt h1
    have := manyP_len_le (fun h => Nat.le_of_lt (individualG_len_lt h)) h2
    simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ h1 _ h2; have := objPropG_len_lt h1; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ h1 _ h2; have := objPropG_len_lt h1; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ h1 h2
    have := objPropG_len_lt h1; have := individualG_len_lt h2
    simp only [List.length_cons] at *; omega
  · intro _ _ _ h1; have := objPropG_len_lt h1; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ h1; have := objPropG_len_lt h1; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ _ h1 _ h2; have := objPropG_len_lt h1; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ h1; have := objPropG_len_lt h1; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ _ h1 _ h2; have := objPropG_len_lt h1; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ h1; have := objPropG_len_lt h1; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ _ h1 _ h2; have := objPropG_len_lt h1; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ h1 h2
    have := irir_len_lt h1; have := dataRangeG_len_le h2; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ h1 h2
    have := irir_len_lt h1; have := dataRangeG_len_le h2; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ h1 h2
    have := irir_len_lt h1; have := literalG_len_lt h2; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ h1; have := irir_len_lt h1; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ _ h1 h2
    have := irir_len_lt h1; have := dataRangeG_len_le h2; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ h1; have := irir_len_lt h1; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ _ h1 h2
    have := irir_len_lt h1; have := dataRangeG_len_le h2; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ h1; have := irir_len_lt h1; simp only [List.length_cons] at *; omega
  · intro _ _ _ _ _ _ h1 h2
    have := irir_len_lt h1; have := dataRangeG_len_le h2; simp only [List.length_cons] at *; omega
  · intro _ _; exact Nat.le_refl _
  · intro _ _ _ _ _ _ _ h1 h2; exact Nat.le_trans h2 h1

private theorem bodyItemP_len_lt {docId : String} {pm : PrefixMap}
    {ts rem : List Terminal} {it : BodyItemR} (h : BodyItemP docId pm ts rem it) :
    rem.length < ts.length := by
  have hswrlI : ∀ {a b u}, SWRLIArgG IRIR docId pm a b u → b.length ≤ a.length := fun h => by
    cases h with
    | var hi => have := irir_len_lt hi; simp only [List.length_cons] at *; omega
    | ind hi => exact Nat.le_of_lt (individualG_len_lt hi)
  have hswrlD : ∀ {a b u}, SWRLDArgG IRIR pm a b u → b.length ≤ a.length := fun h => by
    cases h with
    | var hi => have := irir_len_lt hi; simp only [List.length_cons] at *; omega
    | lit hl => exact Nat.le_of_lt (literalG_len_lt hl)
  have hswrlA : ∀ {a b u}, SWRLAtomG IRIR docId pm a b u → b.length ≤ a.length := fun h => by
    cases h with
    | classAtom h1 h2 =>
      have := classExprG_len_le h1; have := hswrlI h2; simp only [List.length_cons] at *; omega
    | dataRangeAtom h1 h2 =>
      have := dataRangeG_len_le h1; have := hswrlD h2; simp only [List.length_cons] at *; omega
    | objectPropertyAtom h1 h2 h3 =>
      have := objPropG_len_lt h1; have := hswrlI h2; have := hswrlI h3
      simp only [List.length_cons] at *; omega
    | dataPropertyAtom h1 h2 h3 =>
      have := irir_len_lt h1; have := hswrlI h2; have := hswrlD h3
      simp only [List.length_cons] at *; omega
    | sameIndividualAtom h1 h2 | differentIndividualsAtom h1 h2 =>
      have := hswrlI h1; have := hswrlI h2; simp only [List.length_cons] at *; omega
    | builtinAtom h1 h2 =>
      have := irir_len_lt h1; have := manyP_len_le hswrlD h2
      simp only [List.length_cons] at *; omega
  cases h with
  | imp himp =>
    cases himp with
    | mk hi => have := irir_len_lt hi; simp only [List.length_cons] at *; omega
  | ontAnnot ha =>
    cases ha with
    | mk hb => have := balancedR_len_le hb; simp only [List.length_cons] at *; omega
  | item hax =>
    cases hax with
    | @declaration _ ts1 _ _ hann hd =>
      have := annotationsR_len_le hann
      have hde : rem.length + 1 ≤ ts1.length := by
        cases hd with
        | cls hi | datatype hi | objectProperty hi | dataProperty hi
        | annotationProperty hi | namedIndividual hi =>
          have := irir_len_lt hi; simp only [List.length_cons] at *; omega
      simp only [List.length_cons] at *; omega
    | @annotAssertion _ ts1 ts2 ts3 _ _ _ _ hann h1 h2 h3 =>
      have := annotationsR_len_le hann; have := irir_len_lt h1
      have h2l : ts3.length ≤ ts2.length := by
        cases h2 with | anon => simp | iri hi => exact Nat.le_of_lt (irir_len_lt hi)
      have h3l : (Terminal.rparen :: rem).length ≤ ts3.length := by
        cases h3 with
        | anon => simp
        | iri hi => exact Nat.le_of_lt (irir_len_lt hi)
        | lit hl => exact Nat.le_of_lt (literalG_len_lt hl)
      simp only [List.length_cons] at *; omega
    | subAnnotProp hann h1 h2 | annotDomain hann h1 h2 | annotRange hann h1 h2
    | subDataProperty hann h1 h2 =>
      have := annotationsR_len_le hann; have := irir_len_lt h1; have := irir_len_lt h2
      simp only [List.length_cons] at *; omega
    | subClassOf hann h1 h2 =>
      have := annotationsR_len_le hann; have := classExprG_len_le h1; have := classExprG_len_le h2
      simp only [List.length_cons] at *; omega
    | equivalentClasses hann h1 h2 h3 | disjointClasses hann h1 h2 h3 =>
      have := annotationsR_len_le hann; have := classExprG_len_le h1; have := classExprG_len_le h2
      have := manyP_len_le classExprG_len_le h3; simp only [List.length_cons] at *; omega
    | disjointUnion hann h0 h1 h2 h3 =>
      have := annotationsR_len_le hann; have := irir_len_lt h0
      have := classExprG_len_le h1; have := classExprG_len_le h2
      have := manyP_len_le classExprG_len_le h3; simp only [List.length_cons] at *; omega
    | subObjectProperty hann h1 h2 | inverseObjectProperties hann h1 h2 =>
      have := annotationsR_len_le hann; have := objPropG_len_lt h1; have := objPropG_len_lt h2
      simp only [List.length_cons] at *; omega
    | subObjectPropertyChain hann h1 h2 h3 h4 =>
      have := annotationsR_len_le hann; have := objPropG_len_lt h1; have := objPropG_len_lt h2
      have := manyP_len_le (fun h => Nat.le_of_lt (objPropG_len_lt h)) h3
      have := objPropG_len_lt h4; simp only [List.length_cons] at *; omega
    | equivalentObjectProperties hann h1 h2 h3 | disjointObjectProperties hann h1 h2 h3 =>
      have := annotationsR_len_le hann; have := objPropG_len_lt h1; have := objPropG_len_lt h2
      have := manyP_len_le (fun h => Nat.le_of_lt (objPropG_len_lt h)) h3
      simp only [List.length_cons] at *; omega
    | objectPropertyDomain hann h1 h2 | objectPropertyRange hann h1 h2 =>
      have := annotationsR_len_le hann; have := objPropG_len_lt h1; have := classExprG_len_le h2
      simp only [List.length_cons] at *; omega
    | functionalObjectProperty hann h1 | inverseFunctionalObjectProperty hann h1
    | reflexiveObjectProperty hann h1 | irreflexiveObjectProperty hann h1
    | symmetricObjectProperty hann h1 | asymmetricObjectProperty hann h1
    | transitiveObjectProperty hann h1 =>
      have := annotationsR_len_le hann; have := objPropG_len_lt h1
      simp only [List.length_cons] at *; omega
    | equivalentDataProperties hann h1 h2 h3 | disjointDataProperties hann h1 h2 h3 =>
      have := annotationsR_len_le hann; have := irir_len_lt h1; have := irir_len_lt h2
      have := manyP_len_le (fun h => Nat.le_of_lt (irir_len_lt h)) h3
      simp only [List.length_cons] at *; omega
    | dataPropertyDomain hann h1 h2 =>
      have := annotationsR_len_le hann; have := irir_len_lt h1; have := classExprG_len_le h2
      simp only [List.length_cons] at *; omega
    | dataPropertyRange hann h1 h2 | datatypeDefinition hann h1 h2 =>
      have := annotationsR_len_le hann; have := irir_len_lt h1; have := dataRangeG_len_le h2
      simp only [List.length_cons] at *; omega
    | functionalDataProperty hann h1 =>
      have := annotationsR_len_le hann; have := irir_len_lt h1
      simp only [List.length_cons] at *; omega
    | hasKey hann h1 h2 h3 =>
      have := annotationsR_len_le hann; have := classExprG_len_le h1
      have := manyP_len_le (fun h => Nat.le_of_lt (objPropG_len_lt h)) h2
      have := manyP_len_le (fun h => Nat.le_of_lt (irir_len_lt h)) h3
      simp only [List.length_cons] at *; omega
    | sameIndividual hann h1 h2 h3 | differentIndividuals hann h1 h2 h3 =>
      have := annotationsR_len_le hann; have := individualG_len_lt h1
      have := individualG_len_lt h2
      have := manyP_len_le (fun h => Nat.le_of_lt (individualG_len_lt h)) h3
      simp only [List.length_cons] at *; omega
    | classAssertion hann h1 h2 =>
      have := annotationsR_len_le hann; have := classExprG_len_le h1
      have := individualG_len_lt h2; simp only [List.length_cons] at *; omega
    | objectAssertion hann h1 h2 h3 | negativeObjectAssertion hann h1 h2 h3 =>
      have := annotationsR_len_le hann; have := objPropG_len_lt h1
      have := individualG_len_lt h2; have := individualG_len_lt h3
      simp only [List.length_cons] at *; omega
    | dataAssertion hann h1 h2 h3 | negativeDataAssertion hann h1 h2 h3 =>
      have := annotationsR_len_le hann; have := irir_len_lt h1
      have := individualG_len_lt h2; have := literalG_len_lt h3
      simp only [List.length_cons] at *; omega
    | dlSafeRule hr =>
      cases hr with
      | mk hann hb hh =>
        have := annotationsR_len_le hann
        have := manyP_len_le hswrlA hb; have := manyP_len_le hswrlA hh
        simp only [List.length_cons] at *; omega

private theorem parseBodyItems_sound_aux (docId : String) (n : Nat) :
    ∀ {ts rem : List Token} {st st' : ExpandState}
      {imps imps' : List IRI} {decls decls' : List EntityDecl}
      {annots annots' : List AnnotationAxiom} {axioms axioms' : List Axiom}
      {rules rules' : List SWRL.SWRLRule},
      ts.length ≤ n → StateWF st → NoColonPrefixes ts →
      parseBodyItems docId ts st imps decls annots axioms rules =
        .ok (imps', decls', annots', axioms', rules', rem, st') →
      ∃ body : List BodyItemR,
        imps' = imps.reverse ++ bodyImps body ∧
        decls' = decls.reverse ++ bodyDecls body ∧
        annots' = annots.reverse ++ bodyAnnots body ∧
        axioms' = axioms.reverse ++ bodyAxioms body ∧
        rules' = rules.reverse ++ bodyRules body ∧
        ManyP (BodyItemP docId st.prefixes) (fun t => t.head? = some .rparen)
          (ts.map toTerminal) (.rparen :: rem.map toTerminal) body ∧
        StateWF st' ∧ st'.prefixes = st.prefixes ∧ st'.iriBudget.isSome = st.iriBudget.isSome ∧
        NoColonPrefixes rem := by
  induction n with
  | zero =>
    intro ts rem st st' imps imps' decls decls' annots annots' axioms axioms' rules rules' hlen _ _ h
    cases ts with
    | nil =>
      rw [parseBodyItems.eq_def] at h
      simp [parseBodyItem] at h
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ts rem st st' imps imps' decls decls' annots annots' axioms axioms' rules rules'
      hlen hwf hnc h
    rw [parseBodyItems.eq_def] at h
    split at h
    · rename_i rest
      injection h with h'; injection h' with h1 h''; injection h'' with h2 h'''
      injection h''' with h3 h4; injection h4 with h4 h5; injection h5 with h5 h6
      injection h6 with h6 h7
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
      exact ⟨[], by simp [bodyImps], by simp [bodyDecls], by simp [bodyAnnots],
        by simp [bodyAxioms], by simp [bodyRules], .nil rfl, hwf, rfl, rfl, noColonPrefixes_tail hnc⟩
    · split at h
      · cases h
      · rename_i item rem1 st1 hi
        obtain ⟨hbi, hwf1, hpm1, hb1, hnc1⟩ := parseBodyItem_sound hwf hnc hi
        have hlt : rem1.length < ts.length := by
          have := bodyItemP_len_lt hbi; simpa using this
        cases item with
        | imp iri =>
          obtain ⟨body, hi', hd', ha', hax', hr', hmany, hwf2, hpm2, hb2, hnc2⟩ :=
            ih (by omega) hwf1 hnc1 h
          rw [hpm1] at hmany
          exact ⟨.imp iri :: body,
            by simpa [bodyImps, List.reverse_cons, List.append_assoc] using hi',
            by simpa [bodyDecls] using hd',
            by simpa [bodyAnnots] using ha',
            by simpa [bodyAxioms] using hax',
            by simpa [bodyRules] using hr',
            .cons hbi hmany, hwf2, hpm2.trans hpm1, hb2.trans hb1, hnc2⟩
        | ontAnnot =>
          obtain ⟨body, hi', hd', ha', hax', hr', hmany, hwf2, hpm2, hb2, hnc2⟩ :=
            ih (by omega) hwf1 hnc1 h
          rw [hpm1] at hmany
          exact ⟨.ontAnnot :: body,
            by simpa [bodyImps] using hi',
            by simpa [bodyDecls] using hd',
            by simpa [bodyAnnots] using ha',
            by simpa [bodyAxioms] using hax',
            by simpa [bodyRules] using hr',
            .cons hbi hmany, hwf2, hpm2.trans hpm1, hb2.trans hb1, hnc2⟩
        | decl d =>
          obtain ⟨body, hi', hd', ha', hax', hr', hmany, hwf2, hpm2, hb2, hnc2⟩ :=
            ih (by omega) hwf1 hnc1 h
          rw [hpm1] at hmany
          exact ⟨.item (.decl d) :: body,
            by simpa [bodyImps] using hi',
            by simpa [bodyDecls, List.reverse_cons, List.append_assoc] using hd',
            by simpa [bodyAnnots] using ha',
            by simpa [bodyAxioms] using hax',
            by simpa [bodyRules] using hr',
            .cons hbi hmany, hwf2, hpm2.trans hpm1, hb2.trans hb1, hnc2⟩
        | annot a =>
          obtain ⟨body, hi', hd', ha', hax', hr', hmany, hwf2, hpm2, hb2, hnc2⟩ :=
            ih (by omega) hwf1 hnc1 h
          rw [hpm1] at hmany
          exact ⟨.item (.annot a) :: body,
            by simpa [bodyImps] using hi',
            by simpa [bodyDecls] using hd',
            by simpa [bodyAnnots, List.reverse_cons, List.append_assoc] using ha',
            by simpa [bodyAxioms] using hax',
            by simpa [bodyRules] using hr',
            .cons hbi hmany, hwf2, hpm2.trans hpm1, hb2.trans hb1, hnc2⟩
        | logical ax =>
          obtain ⟨body, hi', hd', ha', hax', hr', hmany, hwf2, hpm2, hb2, hnc2⟩ :=
            ih (by omega) hwf1 hnc1 h
          rw [hpm1] at hmany
          exact ⟨.item (.logical ax) :: body,
            by simpa [bodyImps] using hi',
            by simpa [bodyDecls] using hd',
            by simpa [bodyAnnots] using ha',
            by simpa [bodyAxioms, List.reverse_cons, List.append_assoc] using hax',
            by simpa [bodyRules] using hr',
            .cons hbi hmany, hwf2, hpm2.trans hpm1, hb2.trans hb1, hnc2⟩
        | rule r =>
          obtain ⟨body, hi', hd', ha', hax', hr', hmany, hwf2, hpm2, hb2, hnc2⟩ :=
            ih (by omega) hwf1 hnc1 h
          rw [hpm1] at hmany
          exact ⟨.item (.rule r) :: body,
            by simpa [bodyImps] using hi',
            by simpa [bodyDecls] using hd',
            by simpa [bodyAnnots] using ha',
            by simpa [bodyAxioms] using hax',
            by simpa [bodyRules, List.reverse_cons, List.append_assoc] using hr',
            .cons hbi hmany, hwf2, hpm2.trans hpm1, hb2.trans hb1, hnc2⟩

private theorem bodyItemP_head_ne_rparen {docId : String} {pm : PrefixMap}
    {ts rem : List Terminal} {it : BodyItemR} (h : BodyItemP docId pm ts rem it) :
    ts.head? ≠ some .rparen := by
  cases h with
  | imp himp => cases himp; simp
  | ontAnnot ha => cases ha; simp
  | item hax =>
    cases hax with
    | dlSafeRule hr => cases hr; simp
    | _ => simp

private theorem parseBodyItems_complete_aux {docId : String} {pm : PrefixMap}
    {ts rem0 : List Terminal} {body : List BodyItemR}
    (h : ManyP (BodyItemP docId pm) (fun t => t.head? = some .rparen) ts rem0 body) :
    ∀ rem, rem0 = .rparen :: rem →
    ∀ st imps decls annots axioms rules, StateWF st → st.prefixes = pm →
      (∃ st', parseBodyItems docId (ts.map ofTerminal) st imps decls annots axioms rules =
          .ok (imps.reverse ++ bodyImps body,
               decls.reverse ++ bodyDecls body,
               annots.reverse ++ bodyAnnots body,
               axioms.reverse ++ bodyAxioms body,
               rules.reverse ++ bodyRules body,
               rem.map ofTerminal, st') ∧
        StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
      IsBudgetErr st.iriBudget
        (parseBodyItems docId (ts.map ofTerminal) st imps decls annots axioms rules) := by
  induction h with
  | @nil ts hhd =>
    intro rem hrem st imps decls annots axioms rules hwf hpm
    subst hrem
    rw [parseBodyItems.eq_def]
    exact Or.inl ⟨st, by simp [ofTerminal, bodyImps, bodyDecls, bodyAnnots, bodyAxioms, bodyRules],
      hwf, hpm, rfl⟩
  | @cons ts ts1 _ it body' hbi _ ih =>
    intro rem hrem st imps decls annots axioms rules hwf hpm
    have hne : ts.head? ≠ some .rparen := bodyItemP_head_ne_rparen hbi
    have hnotRP : ∀ r, ts.map ofTerminal ≠ .rparen :: r := by
      intro r heq
      cases ts with
      | nil => cases heq
      | cons t rest => cases t <;> simp [ofTerminal] at heq; exact hne rfl
    rw [parseBodyItems.eq_def]
    split
    · rename_i r heq; exact False.elim (hnotRP r heq)
    · rcases parseBodyItem_complete hbi hwf hpm with ⟨st1, hi, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · split
        · rename_i e h'; rw [hi] at h'; cases h'
        · rename_i it' rem' st' h'
          rw [hi] at h'; injection h' with h''; injection h'' with h1 h'''
          injection h''' with h2 h3; subst h1; subst h2; subst h3
          cases it with
          | imp iri =>
            rcases ih rem hrem st1 (iri :: imps) decls annots axioms rules hwf1 hpm1 with
              ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
            · exact Or.inl ⟨st2,
                by simpa [ofBodyItemR, bodyImps, bodyDecls, bodyAnnots, bodyAxioms, bodyRules,
                  List.reverse_cons, List.append_assoc] using h2,
                hwf2, hpm2, hb2.trans hb1⟩
            · exact Or.inr ⟨hb1 ▸ hb2, herr2⟩
          | ontAnnot =>
            rcases ih rem hrem st1 imps decls annots axioms rules hwf1 hpm1 with
              ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
            · exact Or.inl ⟨st2,
                by simpa [ofBodyItemR, bodyImps, bodyDecls, bodyAnnots, bodyAxioms, bodyRules] using h2,
                hwf2, hpm2, hb2.trans hb1⟩
            · exact Or.inr ⟨hb1 ▸ hb2, herr2⟩
          | item d =>
            cases d with
            | decl d =>
              rcases ih rem hrem st1 imps (d :: decls) annots axioms rules hwf1 hpm1 with
                ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
              · exact Or.inl ⟨st2,
                  by simpa [ofBodyItemR, bodyImps, bodyDecls, bodyAnnots, bodyAxioms, bodyRules,
                    List.reverse_cons, List.append_assoc] using h2,
                  hwf2, hpm2, hb2.trans hb1⟩
              · exact Or.inr ⟨hb1 ▸ hb2, herr2⟩
            | annot a =>
              rcases ih rem hrem st1 imps decls (a :: annots) axioms rules hwf1 hpm1 with
                ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
              · exact Or.inl ⟨st2,
                  by simpa [ofBodyItemR, bodyImps, bodyDecls, bodyAnnots, bodyAxioms, bodyRules,
                    List.reverse_cons, List.append_assoc] using h2,
                  hwf2, hpm2, hb2.trans hb1⟩
              · exact Or.inr ⟨hb1 ▸ hb2, herr2⟩
            | logical ax =>
              rcases ih rem hrem st1 imps decls annots (ax :: axioms) rules hwf1 hpm1 with
                ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
              · exact Or.inl ⟨st2,
                  by simpa [ofBodyItemR, bodyImps, bodyDecls, bodyAnnots, bodyAxioms, bodyRules,
                    List.reverse_cons, List.append_assoc] using h2,
                  hwf2, hpm2, hb2.trans hb1⟩
              · exact Or.inr ⟨hb1 ▸ hb2, herr2⟩
            | rule r =>
              rcases ih rem hrem st1 imps decls annots axioms (r :: rules) hwf1 hpm1 with
                ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
              · exact Or.inl ⟨st2,
                  by simpa [ofBodyItemR, bodyImps, bodyDecls, bodyAnnots, bodyAxioms, bodyRules,
                    List.reverse_cons, List.append_assoc] using h2,
                  hwf2, hpm2, hb2.trans hb1⟩
              · exact Or.inr ⟨hb1 ▸ hb2, herr2⟩
      · split
        · rename_i e h'; rw [herr1] at h'; injection h' with he; subst he
          exact Or.inr ⟨hb1, rfl⟩
        · rename_i _ _ _ h'; rw [herr1] at h'; cases h'

private theorem parseBodyItems_complete {docId : String} {pm : PrefixMap}
    {ts rem : List Terminal} {body : List BodyItemR}
    (h : ManyP (BodyItemP docId pm) (fun t => t.head? = some .rparen) ts (.rparen :: rem) body)
    (st : ExpandState) (imps : List IRI) (decls : List EntityDecl)
    (annots : List AnnotationAxiom) (axioms : List Axiom) (rules : List SWRL.SWRLRule)
    (hwf : StateWF st) (hpm : st.prefixes = pm) :
    (∃ st', parseBodyItems docId (ts.map ofTerminal) st imps decls annots axioms rules =
        .ok (imps.reverse ++ bodyImps body,
             decls.reverse ++ bodyDecls body,
             annots.reverse ++ bodyAnnots body,
             axioms.reverse ++ bodyAxioms body,
             rules.reverse ++ bodyRules body,
             rem.map ofTerminal, st') ∧
      StateWF st' ∧ st'.prefixes = pm ∧ st'.iriBudget.isSome = st.iriBudget.isSome) ∨
    IsBudgetErr st.iriBudget
      (parseBodyItems docId (ts.map ofTerminal) st imps decls annots axioms rules) :=
  parseBodyItems_complete_aux h rem rfl st imps decls annots axioms rules hwf hpm

private theorem parseDocumentTokens_sound {docId : String} {toks : List Token}
    {budget : Option Nat} {doc : ParsedDocument} (hnc : NoColonPrefixes toks)
    (h : parseDocumentTokens docId toks budget = .ok doc) :
    DocumentR docId (toks.map toTerminal) doc := by
  unfold parseDocumentTokens at h
  obtain ⟨⟨rem0, st0⟩, hpd, h⟩ := except_bind_ok' h
  have hwfInit := stateWF_ofPrefixes defaultPrefixes_no_colon budget
  obtain ⟨hpdR, hwf0, _, hnc0⟩ :=
    parsePrefixDecls_sound_aux toks.length (Nat.le_refl _) hwfInit hnc hpd
  dsimp only at h
  split at h
  · rename_i rem1
    obtain ⟨⟨ontIRI, rem2, st1⟩, hont, h1⟩ := except_bind_ok' h
    have hnc1 := noColonPrefixes_tail (noColonPrefixes_tail hnc0)
    obtain ⟨hontS, hwf1, hpm1, _, hnc2⟩ := parseOptionalHeaderIRI_sound hwf0 hnc1 hont
    have hstep : ∃ verIRI rem3 st2,
        OptHeaderIRIsG IRIR NotIRIStartR st0.prefixes
          (rem1.map toTerminal) (rem3.map toTerminal) (ontIRI, verIRI) ∧
        StateWF st2 ∧ st2.prefixes = st0.prefixes ∧ NoColonPrefixes rem3 ∧
        (do
          let (imps, decls, annots, axioms, rules, rem4, st3) ←
            parseBodyItems docId rem3 st2 [] [] [] [] []
          if !rem4.isEmpty then .error "trailing tokens after Ontology(...)"
          else
            .ok ({
              prefixes := st3.prefixes
              ontologyIRI := ontIRI
              versionIRI := verIRI
              imports := imps
              declarations := decls
              annotationAxioms := annots
              ontology := axioms
              rules := rules
              unmappedTriples := 0
            } : ParsedDocument)) = .ok doc := by
      dsimp only at h1
      cases ontIRI with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h1
        rcases hontS with ⟨rfl, hstop⟩
        exact ⟨none, rem2, st1, .none hstop, hwf1, hpm1, hnc2, h1⟩
      | some o =>
        simp only [Option.isSome_some, ↓reduceIte] at h1
        obtain ⟨⟨verIRI, rem3, st2⟩, hver, h2⟩ := except_bind_ok' h1
        obtain ⟨hverS, hwf2, hpm2, _, hnc3⟩ := parseOptionalHeaderIRI_sound hwf1 hnc2 hver
        cases verIRI with
        | none =>
          rcases hverS with ⟨rfl, hstop⟩
          exact ⟨none, rem3, st2, .ontOnly hontS hstop, hwf2, hpm2.trans hpm1, hnc3, h2⟩
        | some v =>
          rw [hpm1] at hverS
          exact ⟨some v, rem3, st2, .ontAndVer hontS hverS, hwf2, hpm2.trans hpm1, hnc3, h2⟩
    obtain ⟨verIRI, rem3, st2, hhdr, hwf2, hpm2, hnc3, h3⟩ := hstep
    obtain ⟨⟨imps, decls, annots, axioms, rules, rem4, st3⟩, hbody, h4⟩ := except_bind_ok' h3
    by_cases hemp : rem4.isEmpty = true
    · simp only [hemp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
      injection h4 with hdoc; subst hdoc
      have hrem4 : rem4 = [] := by cases rem4 with | nil => rfl | cons _ _ => simp at hemp
      subst hrem4
      obtain ⟨body, himps, hdecls, hannots, haxioms, hrules, hmany, _, hpm3, _, _⟩ :=
        parseBodyItems_sound_aux docId rem3.length (Nat.le_refl _) hwf2 hnc3 hbody
      simp only [List.reverse_nil, List.nil_append] at himps hdecls hannots haxioms hrules
      subst himps; subst hdecls; subst hannots; subst haxioms; subst hrules
      rw [hpm2] at hmany
      have hdocEq : ({
          prefixes := st3.prefixes
          ontologyIRI := ontIRI
          versionIRI := verIRI
          imports := bodyImps body
          declarations := bodyDecls body
          annotationAxioms := bodyAnnots body
          ontology := bodyAxioms body
          rules := bodyRules body
          unmappedTriples := 0
        } : ParsedDocument) = mkParsedDocR st0.prefixes ontIRI verIRI body := by
        rw [hpm3, hpm2]
        rfl
      rw [hdocEq]
      exact .mk hpdR hhdr hmany
    · simp only [Bool.eq_false_iff.mpr hemp, Bool.not_false, ↓reduceIte] at h4; cases h4
  · cases h
  · cases h

private theorem parseDocumentTokens_complete {docId : String} {ts : List Terminal}
    {doc : ParsedDocument} {budget : Option Nat}
    (h : DocumentR docId ts doc) (hnc : NoColonPrefixes (ts.map ofTerminal)) :
    parseDocumentTokens docId (ts.map ofTerminal) budget = .ok doc ∨
    IsBudgetErr budget (parseDocumentTokens docId (ts.map ofTerminal) budget) := by
  cases h with
  | mk hpd hhdr hbody =>
    unfold parseDocumentTokens
    have hwfInit := stateWF_ofPrefixes defaultPrefixes_no_colon budget
    obtain ⟨st0, hpd', hwf0, hpm0, hb0⟩ := parsePrefixDecls_complete hpd hwfInit rfl hnc
    dsimp only [ExpandState.ofPrefixes] at hb0
    simp only [hpd', bind, Except.bind, List.map_cons, ofTerminal]
    cases hhdr with
    | none hstop =>
      simp only [parseOptionalHeaderIRI_complete_none hstop, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte]
      rcases parseBodyItems_complete hbody st0 [] [] [] [] [] hwf0 hpm0 with
        ⟨st3, h3, _, hpm3, _⟩ | ⟨hb3, herr3⟩
      · simp only [List.reverse_nil, List.nil_append, List.map_nil] at h3
        simp only [h3, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpm3]
        exact Or.inl rfl
      · exact Or.inr ⟨by rw [← hb0]; exact hb3, by simp [herr3]⟩
    | ontOnly hont hstop =>
      rcases parseOptionalHeaderIRI_complete_some hont hwf0 hpm0 with
        ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [h1, Option.isSome_some, ↓reduceIte, parseOptionalHeaderIRI_complete_none hstop]
        rcases parseBodyItems_complete hbody st1 [] [] [] [] [] hwf1 hpm1 with
          ⟨st3, h3, _, hpm3, _⟩ | ⟨hb3, herr3⟩
        · simp only [List.reverse_nil, List.nil_append, List.map_nil] at h3
          simp only [h3, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpm3]
          exact Or.inl rfl
        · exact Or.inr ⟨by rw [← hb0, ← hb1]; exact hb3, by simp [herr3]⟩
      · exact Or.inr ⟨by rw [← hb0]; exact hb1, by simp [herr1]⟩
    | ontAndVer hont hver =>
      rcases parseOptionalHeaderIRI_complete_some hont hwf0 hpm0 with
        ⟨st1, h1, hwf1, hpm1, hb1⟩ | ⟨hb1, herr1⟩
      · simp only [h1, Option.isSome_some, ↓reduceIte]
        rcases parseOptionalHeaderIRI_complete_some hver hwf1 hpm1 with
          ⟨st2, h2, hwf2, hpm2, hb2⟩ | ⟨hb2, herr2⟩
        · simp only [h2]
          rcases parseBodyItems_complete hbody st2 [] [] [] [] [] hwf2 hpm2 with
            ⟨st3, h3, _, hpm3, _⟩ | ⟨hb3, herr3⟩
          · simp only [List.reverse_nil, List.nil_append, List.map_nil] at h3
            simp only [h3, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpm3]
            exact Or.inl rfl
          · exact Or.inr ⟨by rw [← hb0, ← hb1, ← hb2]; exact hb3, by simp [herr3]⟩
        · exact Or.inr ⟨by rw [← hb0, ← hb1]; exact hb2, by simp [herr2]⟩
      · exact Or.inr ⟨by rw [← hb0]; exact hb1, by simp [herr1]⟩

/-! ### 10. Top-Level Stage 2 Theorems -/

/-- **Soundness of the unbounded reference parser**: every document accepted by
    `parseDocumentUnbounded` satisfies `FunctionalSyntaxSpec.Reads`. -/
theorem parseDocumentUnbounded_sound {docId s : String} {doc : ParsedDocument}
    (h : parseDocumentUnbounded docId s = .ok doc) : Reads docId s doc := by
  unfold parseDocumentUnbounded at h
  obtain ⟨toks, htok, hparse⟩ := except_bind_ok' h
  have hlex := tokenize_sound htok
  have hnc : NoColonPrefixes toks := by
    have := noColonPrefixes_of_tokenizesR hlex
    rwa [map_ofTerminal_toTerminal] at this
  exact ⟨toks.map toTerminal, hlex, parseDocumentTokens_sound hnc hparse⟩

/-- **Completeness of the unbounded reference parser**: every document satisfying
    `FunctionalSyntaxSpec.Reads` is accepted by `parseDocumentUnbounded` with the exact same
    `ParsedDocument`. -/
theorem parseDocumentUnbounded_complete {docId s : String} {doc : ParsedDocument}
    (h : Reads docId s doc) : parseDocumentUnbounded docId s = .ok doc := by
  obtain ⟨ts, hlex, hdoc⟩ := h
  unfold parseDocumentUnbounded
  rw [tokenize_complete hlex]
  simp only [bind, Except.bind]
  rcases parseDocumentTokens_complete (budget := none) hdoc (noColonPrefixes_of_tokenizesR hlex) with
    hok | ⟨hb, _⟩
  · exact hok
  · cases hb

/-- **Main Reference-Parser Equivalence**: for all `docId`, `s`, and `doc`,
    `parseDocumentUnbounded docId s = .ok doc ↔ Reads docId s doc`. -/
theorem parseDocumentUnbounded_iff (docId s : String) (doc : ParsedDocument) :
    parseDocumentUnbounded docId s = .ok doc ↔ Reads docId s doc :=
  ⟨parseDocumentUnbounded_sound, parseDocumentUnbounded_complete⟩

/-- **W3C Completeness Corollary**: every document valid under the strict W3C 2012 specification
    `Denotes` is parsed into the exact same `ParsedDocument` by `parseDocumentUnbounded`. -/
theorem parseDocumentUnbounded_of_Denotes {docId s : String} {doc : ParsedDocument}
    (h : Denotes docId s doc) : parseDocumentUnbounded docId s = .ok doc :=
  parseDocumentUnbounded_complete (Denotes_imp_Reads h)

/-- **Soundness of the budgeted reference parser**: every document accepted by
    `parseDocumentWithId` satisfies `FunctionalSyntaxSpec.Reads`. -/
theorem parseDocumentWithId_sound {docId s : String} {doc : ParsedDocument}
    (h : parseDocumentWithId docId s = .ok doc) : Reads docId s doc := by
  unfold parseDocumentWithId at h
  obtain ⟨toks, htok, hparse⟩ := except_bind_ok' h
  have hlex := tokenize_sound htok
  have hnc : NoColonPrefixes toks := by
    have := noColonPrefixes_of_tokenizesR hlex
    rwa [map_ofTerminal_toTerminal] at this
  exact ⟨toks.map toTerminal, hlex, parseDocumentTokens_sound hnc hparse⟩

/-- **Completeness of the budgeted reference parser (up to `iriExpansionBudget`)**:
    every document satisfying `Reads` is either parsed into the exact same `ParsedDocument`
    by `parseDocumentWithId`, or rejected solely with `iriExpansionError`. -/
theorem parseDocumentWithId_complete_or_budget {docId s : String} {doc : ParsedDocument}
    (h : Reads docId s doc) :
    parseDocumentWithId docId s = .ok doc ∨
    parseDocumentWithId docId s = .error iriExpansionError := by
  obtain ⟨ts, hlex, hdoc⟩ := h
  unfold parseDocumentWithId
  rw [tokenize_complete hlex]
  simp only [bind, Except.bind]
  rcases parseDocumentTokens_complete (budget := some (iriExpansionBudget s.utf8ByteSize))
      hdoc (noColonPrefixes_of_tokenizesR hlex) with hok | ⟨_, herr⟩
  · exact Or.inl hok
  · exact Or.inr herr

/-- **W3C Completeness Corollary for `parseDocumentWithId` (up to `iriExpansionBudget`)**. -/
theorem parseDocumentWithId_of_Denotes_or_budget {docId s : String} {doc : ParsedDocument}
    (h : Denotes docId s doc) :
    parseDocumentWithId docId s = .ok doc ∨
    parseDocumentWithId docId s = .error iriExpansionError :=
  parseDocumentWithId_complete_or_budget (Denotes_imp_Reads h)

end Sabrina.OWL2.FunctionalSyntaxComplete
