/-
Copyright (c) 2026 SABRINA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Proofs.Frontend.IO.FunctionalSyntaxFastCaches

/-!
# FunctionalSyntaxFast Sequential Parser Equivalence (Step B3c)

Proves that the sequential path of `Sabrina.OWL2.FunctionalSyntaxFast` agrees exactly with
`Sabrina.OWL2.FunctionalSyntax.parseDocumentWithId` on every input string, producing the same
`ParsedDocument` whenever either succeeds and preserving the exact `iriExpansionBudget`
accounting (including exact `iriExpansionError` agreement on valid token streams).

## Main results

* `StreamStateRel` and `SimStep`: composable bidirectional simulation invariant tying
  `FunctionalSyntaxFast.ParseState` (with `CacheWF`, `PeekValid`, and `AtSlice`) to the
  reference parser's remaining character/token stream and `ExpandState`.
* Simulation theorems for every combinator and grammar production (`parseIRI`, `parseLiteral`,
  `parseObjProp`, `skipAnnotations`, `parseDataRange`, `parseClassExpr`, `parseEntityDecl`,
  `parseSWRLRule`, `parseItem`, `parseHeader`, `parseBodySeqLoop`).
* `parseDocumentWithIdWith_seq_equiv`: for every `docId`, `input`, `minBytes`, `minChunkBytes`,
  running `parseDocumentWithIdWith docId input 1 minBytes minChunkBytes` returns `.ok doc` iff
  `FunctionalSyntax.parseDocumentWithId docId input = .ok doc`, and returns
  `.error iriExpansionError` whenever `FunctionalSyntax.parseDocumentWithId` does on a
  tokenizable input.
-/

namespace Sabrina.OWL2.FunctionalSyntaxFast.Proofs

open Sabrina.OWL2
open Sabrina.OWL2.ByteScan (rawExtract)
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.FunctionalSyntaxFast

/-! ### 1. `TokKind` / `KwTag` LawfulBEq, Keyword Tag Injectivity, and Stream State Relation -/

private def tokKindArr : Array TokKind := #[
  .lparen, .rparen, .eq, .caret2, .iri, .str, .langTag, .keyword, .nat,
  .prefixName, .abbrevIRI, .nodeID
]

private theorem tokKindArr_ctorIdx (k : TokKind) : tokKindArr[k.ctorIdx]! = k := by
  cases k <;> rfl

private theorem tokKind_ctorIdx_inj {a b : TokKind} (h : a.ctorIdx = b.ctorIdx) : a = b := by
  rw [← tokKindArr_ctorIdx a, ← tokKindArr_ctorIdx b, h]

theorem tokKind_eq_of_beq {a b : TokKind} (h : (a == b) = true) : a = b :=
  tokKind_ctorIdx_inj (Nat.eq_of_beq_eq_true h)

scoped instance : DecidableEq TokKind := fun a b =>
  if h : a.ctorIdx = b.ctorIdx then isTrue (tokKind_ctorIdx_inj h)
  else isFalse (fun heq => h (congrArg TokKind.ctorIdx heq))

scoped instance : LawfulBEq TokKind where
  eq_of_beq {_a _b} h := tokKind_ctorIdx_inj (Nat.eq_of_beq_eq_true h)
  rfl {a} := Nat.beq_refl a.ctorIdx

private def kwTagArr : Array KwTag := #[
  .none, .kwPrefix, .kwOntology, .kwImport,
  .kwDeclaration, .kwClass, .kwDatatype, .kwObjectProperty, .kwDataProperty,
  .kwAnnotationProperty, .kwNamedIndividual,
  .kwAnnotation, .kwAnnotationAssertion, .kwSubAnnotationPropertyOf,
  .kwAnnotationPropertyDomain, .kwAnnotationPropertyRange,
  .kwObjectInverseOf,
  .kwDataIntersectionOf, .kwDataUnionOf, .kwDataComplementOf, .kwDataOneOf,
  .kwDatatypeRestriction,
  .kwObjectIntersectionOf, .kwObjectUnionOf, .kwObjectComplementOf, .kwObjectOneOf,
  .kwObjectSomeValuesFrom, .kwObjectAllValuesFrom, .kwObjectHasValue, .kwObjectHasSelf,
  .kwObjectMinCardinality, .kwObjectMaxCardinality, .kwObjectExactCardinality,
  .kwDataSomeValuesFrom, .kwDataAllValuesFrom, .kwDataHasValue,
  .kwDataMinCardinality, .kwDataMaxCardinality, .kwDataExactCardinality,
  .kwSubClassOf, .kwEquivalentClasses, .kwDisjointClasses, .kwDisjointUnion,
  .kwSubObjectPropertyOf, .kwObjectPropertyChain,
  .kwEquivalentObjectProperties, .kwDisjointObjectProperties, .kwInverseObjectProperties,
  .kwObjectPropertyDomain, .kwObjectPropertyRange,
  .kwFunctionalObjectProperty, .kwInverseFunctionalObjectProperty,
  .kwReflexiveObjectProperty, .kwIrreflexiveObjectProperty,
  .kwSymmetricObjectProperty, .kwAsymmetricObjectProperty, .kwTransitiveObjectProperty,
  .kwSubDataPropertyOf, .kwEquivalentDataProperties, .kwDisjointDataProperties,
  .kwDataPropertyDomain, .kwDataPropertyRange, .kwFunctionalDataProperty,
  .kwDatatypeDefinition, .kwHasKey,
  .kwSameIndividual, .kwDifferentIndividuals, .kwClassAssertion,
  .kwObjectPropertyAssertion, .kwNegativeObjectPropertyAssertion,
  .kwDataPropertyAssertion, .kwNegativeDataPropertyAssertion,
  .kwDLSafeRule, .kwBody, .kwHead, .kwVariable,
  .kwClassAtom, .kwDataRangeAtom, .kwObjectPropertyAtom, .kwDataPropertyAtom,
  .kwSameIndividualAtom, .kwDifferentIndividualsAtom, .kwBuiltInAtom
]

private theorem kwTagArr_ctorIdx (k : KwTag) : kwTagArr[k.ctorIdx]! = k := by
  cases k <;> rfl

private theorem kwTag_ctorIdx_inj {a b : KwTag} (h : a.ctorIdx = b.ctorIdx) : a = b := by
  rw [← kwTagArr_ctorIdx a, ← kwTagArr_ctorIdx b, h]

theorem kwTag_eq_of_beq {a b : KwTag} (h : (a == b) = true) : a = b :=
  kwTag_ctorIdx_inj (Nat.eq_of_beq_eq_true h)

scoped instance : DecidableEq KwTag := fun a b =>
  if h : a.ctorIdx = b.ctorIdx then isTrue (kwTag_ctorIdx_inj h)
  else isFalse (fun heq => h (congrArg KwTag.ctorIdx heq))

scoped instance : LawfulBEq KwTag where
  eq_of_beq {_a _b} h := kwTag_ctorIdx_inj (Nat.eq_of_beq_eq_true h)
  rfl {a} := Nat.beq_refl a.ctorIdx

theorem except_bind_ok {α β : Type} {x : Except String α} {f : α → Except String β}
    {y : β} (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error _ => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem peek_pos_eq {src : String} {len : Nat} {st st' : ParseState} {r : Option TokSlice}
    (h : peek src len st = .ok (r, st')) : st'.pos = st.pos := by
  unfold peek at h
  cases hp : st.peeked <;> rw [hp] at h <;> dsimp only at h
  · cases hs : scanNext src len st.pos <;> rw [hs] at h
    · cases h
    · rename_i opt; cases opt <;>
        (injection h with h'; injection h' with _ h2; subst h2; rfl)
  · injection h with h'; injection h' with _ h2; subst h2; rfl

theorem nextTok_pos_lt {src : String} {len : Nat} {st st' : ParseState} {tok : TokSlice}
    (hpk : PeekValid len st) (h : nextTok src len st = .ok (tok, st')) :
    len - st'.pos < len - st.pos := by
  unfold nextTok at h
  cases hp : st.peeked <;> rw [hp] at h <;> dsimp only at h
  · cases hs : scanNext src len st.pos <;> rw [hs] at h
    · cases h
    · rename_i opt; cases opt with
      | none => cases h
      | some t =>
        injection h with h'; injection h' with _ h2; subst h2
        have := scanNext_pos_lt hs; dsimp; omega
  · rename_i t
    injection h with h'; injection h' with _ h2; subst h2
    have := hpk t hp; dsimp; omega

private theorem skipBalancedGo_pos_le {src : String} {len depth : Nat} {st st' : ParseState}
    (hpk : PeekValid len st) (h : skipBalancedGo src len depth st hpk = .ok ((), st')) :
    len - st'.pos ≤ len - st.pos := by
  suffices ∀ n depth st (hpk : PeekValid len st), len - st.pos ≤ n →
      skipBalancedGo src len depth st hpk = .ok ((), st') →
      len - st'.pos ≤ len - st.pos from
    this (len - st.pos) depth st hpk (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro depth st hpk hle h; rw [skipBalancedGo] at h
    split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact Nat.le_refl _
    · split at h; · cases h
      rename_i _ st1 hn; have := nextTok_pos_lt hpk hn; omega
  | succ n ih =>
    intro depth st hpk hle h; rw [skipBalancedGo] at h
    split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact Nat.le_refl _
    · split at h; · cases h
      rename_i _ st1 hn
      have hlt := nextTok_pos_lt hpk hn
      have hle2 := ih _ st1 _ (by omega) h
      omega

private theorem skipBalanced_pos_lt {src : String} {len : Nat} {st st' : ParseState}
    (hpk : PeekValid len st) (h : FunctionalSyntaxFast.skipBalanced src len st hpk = .ok ((), st')) :
    len - st'.pos < len - st.pos := by
  unfold FunctionalSyntaxFast.skipBalanced at h
  split at h; · cases h
  rename_i st1 hlp
  have hlt1 : len - st1.pos < len - st.pos := by
    unfold expectLParen at hlp
    cases hn : nextTok src len st <;> rw [hn] at hlp <;> dsimp only at hlp
    · cases hlp
    · split at hlp
      · injection hlp with h'; injection h' with _ h2; subst h2
        exact nextTok_pos_lt hpk hn
      · cases hlp
  have hle2 := skipBalancedGo_pos_le _ h
  omega

theorem stringToKwTag_kwTagToString (tag : KwTag) (str : String)
    (h : kwTagToString tag = some str) : stringToKwTag str = tag := by
  cases tag with
  | none => cases h
  | _ =>
    simp only [kwTagToString, Option.some.injEq] at h
    subst h
    rfl

theorem kwTagToString_inj {t1 t2 : KwTag} {str : String}
    (h1 : kwTagToString t1 = some str) (h2 : kwTagToString t2 = some str) : t1 = t2 := by
  rw [← stringToKwTag_kwTagToString t1 str h1, stringToKwTag_kwTagToString t2 str h2]

/-- Map each reference `Token` constructor to its corresponding `TokKind`. -/
def tokenToKind : Token → TokKind
  | .lparen => .lparen
  | .rparen => .rparen
  | .eq => .eq
  | .caret2 => .caret2
  | .fullIRI _ => .iri
  | .quotedStr _ => .str
  | .langTag _ => .langTag
  | .keyword _ => .keyword
  | .nat _ => .nat
  | .prefixName _ => .prefixName
  | .abbrevIRI _ _ => .abbrevIRI
  | .nodeID _ => .nodeID

theorem tokKind_of_tokToRef {s : String} {len : Nat} {tok : TokSlice}
    (hwf : TokSliceWF s len tok) {t : Token} (h : tokToRef s tok = t) :
    tok.kind = tokenToKind t := by
  subst h
  unfold tokToRef
  cases hk : tok.kind
  all_goals try rfl
  obtain ⟨pfx, loc, _, _, hsp⟩ := hwf.abbrevIRI_eq hk
  rw [hsp]; rfl

theorem tok_kw_eq_iff {s : String} {len : Nat} {tok : TokSlice}
    (hwf : TokSliceWF s len tok) (tag : KwTag) (kwStr : String)
    (hstr : kwTagToString tag = some kwStr) :
    (tok.kw == tag) = true ↔ tokToRef s tok = .keyword kwStr := by
  have htag_ne : tag ≠ .none := by intro h; subst h; cases hstr
  constructor
  · intro h
    have heq : tok.kw = tag := beq_iff_eq.mp h
    have hkind : tok.kind = .keyword := Decidable.byContradiction fun hne => by
      have := hwf.kw_none hne; rw [heq] at this; exact htag_ne this
    have hkw := hwf.kw_eq hkind
    rw [heq, hstr] at hkw
    injection hkw with hraw
    unfold tokToRef; rw [hkind, hraw]
  · intro href
    have hk : tok.kind = .keyword := tokKind_of_tokToRef hwf href
    unfold tokToRef at href; rw [hk] at href
    injection href with hraw
    have hkw := hwf.kw_eq hk
    rw [← hraw] at hstr
    exact beq_iff_eq.mpr (kwTagToString_inj hkw hstr)

theorem tok_kw_eq_of_ref {s : String} {len : Nat} {tok : TokSlice}
    (hwf : TokSliceWF s len tok) {kwStr : String}
    (href : tokToRef s tok = .keyword kwStr) :
    kwTagToString tok.kw = some kwStr := by
  have hk : tok.kind = .keyword := tokKind_of_tokToRef hwf href
  unfold tokToRef at href; rw [hk] at href
  injection href with hraw
  have hkw := hwf.kw_eq hk
  rw [hraw] at hkw
  exact hkw

/-- Stream & state simulation relation between `FunctionalSyntaxFast.ParseState` at a slice
    `[stF.pos, len)` (holding characters `cs`) and `FunctionalSyntax.ExpandState`. -/
structure StreamStateRel (src : String) (len : Nat) (stF : ParseState)
    (cs : List Char) (stR : ExpandState) : Prop where
  atSlice : AtSlice src stF.pos len cs
  peekValid : PeekValid len stF
  peek_spec : ∀ tok, stF.peeked = some tok →
    ∃ rest, refScanNext cs = .ok (some (tokToRef src tok, rest)) ∧
      AtSlice src tok.nextPos len rest ∧ TokSliceWF src len tok
  cacheWF : CacheWF src stF
  expandRel : ExpandStateRel stF stR

theorem tokenizeCharsGo_eq_nil_iff {cs : List Char} :
    tokenizeCharsGo cs [] = .ok [] ↔ refScanNext cs = .ok none := by
  rw [tokenizeCharsGo_eq_refScanNext]
  cases hr : refScanNext cs with
  | error _ => simp
  | ok opt =>
    cases opt with
    | none => simp
    | some pr =>
      rcases pr with ⟨t, rest⟩
      dsimp only
      rw [tokenizeCharsGo_acc]
      cases tokenizeCharsGo rest [] <;> simp [Except.map]

theorem tokenizeCharsGo_eq_cons_iff {cs : List Char} {t : Token} {restToks : List Token} :
    tokenizeCharsGo cs [] = .ok (t :: restToks) ↔
      ∃ restCs, refScanNext cs = .ok (some (t, restCs)) ∧ tokenizeCharsGo restCs [] = .ok restToks := by
  rw [tokenizeCharsGo_eq_refScanNext]
  cases hr : refScanNext cs with
  | error _ => simp
  | ok opt =>
    cases opt with
    | none => simp
    | some pr =>
      rcases pr with ⟨t', restCs⟩
      dsimp only
      rw [tokenizeCharsGo_acc]
      cases hrt : tokenizeCharsGo restCs [] with
      | error _ => simp [Except.map, hrt]
      | ok rts =>
        simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
                   List.singleton_append, Except.ok.injEq, List.cons.injEq, Option.some.injEq,
                   Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨restCs, ⟨rfl, rfl⟩, hrt⟩
        · rintro ⟨restCs', ⟨rfl, rfl⟩, h⟩
          rw [hrt] at h; injection h with h'; exact ⟨rfl, h'⟩

theorem tokenize_of_refScanNext_some {cs restCs : List Char} {t : Token}
    {remTs : List Token} (hstep : refScanNext cs = .ok (some (t, restCs)))
    (hrem : tokenizeCharsGo restCs [] = .ok remTs) :
    tokenizeCharsGo cs [] = .ok (t :: remTs) :=
  tokenizeCharsGo_eq_cons_iff.mpr ⟨restCs, hstep, hrem⟩

set_option maxRecDepth 2000 in
private theorem iriExpansionError_byte0 :
    iriExpansionError.toByteArray.data[0]? = some 0x49 := by decide

/-- Helper showing that a fixed non-budget error string is never equal to `iriExpansionError`. -/
theorem ne_iriExpansionError_of_char0 {e : String}
    (h : e.toByteArray.data[0]? ≠ some 0x49) : e ≠ iriExpansionError := by
  intro heq; rw [heq, iriExpansionError_byte0] at h; exact h rfl

theorem ne_iriExpansionError_of_prefix {p rest : String}
    (h : p.toByteArray.data[0]? ≠ some 0x49 ∧ p.toByteArray.size > 0) :
    p ++ rest ≠ iriExpansionError := by
  intro heq
  have h1 := congrArg (fun s => s.toByteArray.data[0]?) heq
  rw [iriExpansionError_byte0, String.toByteArray_append] at h1
  have hlt : 0 < p.toByteArray.data.size := h.2
  have hget : (p.toByteArray ++ rest.toByteArray).data[0]? = p.toByteArray.data[0]? := by
    simp only [ByteArray.data_append, Array.getElem?_append, hlt, ↓reduceIte]
  rw [hget] at h1
  exact h.1 h1

/-! ### 2. Composable Bidirectional Simulation Predicate (`SimStep`) -/

/-- Exact bidirectional simulation between a fast parser result `resF` (at `stF` / `cs`) and a
    reference parser `resR` (at `stR`).
    - Part (A) propagates tokenization backwards from the post-state `remCs` to `cs`, guaranteeing
      that whenever the fast parser succeeds up to EOF, the full input tokenizes cleanly and the
      reference parser produces the identical value and post-state.
    - Part (B) runs forward whenever `cs` tokenizes cleanly, guaranteeing identical `.ok` values
      and post-states, and preserving `iriExpansionError` on failure. -/
def SimStep {α : Type} (src : String) (len : Nat) (docId : String)
    (cs : List Char) (_stR : ExpandState)
    (resF : Except String (α × ParseState))
    (resR : List Token → Except String (α × List Token × ExpandState)) : Prop :=
  (∀ val stF', resF = .ok (val, stF') →
    ∃ remCs stR', StreamStateRel src len stF' remCs stR' ∧ stF'.docId = docId ∧
      ∀ remTs, tokenizeCharsGo remCs [] = .ok remTs →
        ∃ ts, tokenizeCharsGo cs [] = .ok ts ∧ resR ts = .ok (val, remTs, stR')) ∧
  (∀ ts, tokenizeCharsGo cs [] = .ok ts →
    (∀ val remTs stR', resR ts = .ok (val, remTs, stR') →
      ∃ stF' remCs, resF = .ok (val, stF') ∧ StreamStateRel src len stF' remCs stR' ∧
        tokenizeCharsGo remCs [] = .ok remTs ∧ stF'.docId = docId) ∧
    (∀ eR, resR ts = .error eR →
      ∃ eF, resF = .error eF ∧ (eR = iriExpansionError → eF = iriExpansionError)))

theorem simStep_pure {α : Type} {src : String} {len : Nat} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (a : α) :
    SimStep src len stF.docId cs stR (.ok (a, stF)) (fun ts => .ok (a, ts, stR)) := by
  refine ⟨fun val stF' h => ?_, fun ts htok => ?_⟩
  · injection h with h'; injection h' with h1 h2; subst h1; subst h2
    exact ⟨cs, stR, hrel, rfl, fun remTs hrem => ⟨remTs, hrem, rfl⟩⟩
  · refine ⟨fun val remTs stR' h => ?_, fun _ h => (by cases h)⟩
    injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
    subst h1; subst h2; subst h3
    exact ⟨stF, cs, rfl, hrel, htok, rfl⟩

theorem simStep_error {α : Type} {src : String} {len : Nat} {docId : String}
    {cs : List Char} {_stR : ExpandState} {eF eR : String}
    (himp : eR = iriExpansionError → eF = iriExpansionError) :
    SimStep (α := α) src len docId cs _stR (.error eF) (fun _ => .error eR) :=
  ⟨fun _ _ h => (by cases h),
   fun _ _ => ⟨fun _ _ _ h => (by cases h),
     fun e h => by injection h with he; subst he; exact ⟨eF, rfl, himp⟩⟩⟩

theorem simStep_bind {α β : Type} {src : String} {len : Nat} {docId : String}
    {cs : List Char} {stR : ExpandState}
    {resF1 : Except String (α × ParseState)}
    {resR1 : List Token → Except String (α × List Token × ExpandState)}
    {fF : α → ParseState → Except String (β × ParseState)}
    {fR : α → List Token → ExpandState → Except String (β × List Token × ExpandState)}
    (h1 : SimStep src len docId cs stR resF1 resR1)
    (h2 : ∀ a stF1 cs1 stR1, StreamStateRel src len stF1 cs1 stR1 → stF1.docId = docId →
      SimStep src len docId cs1 stR1 (fF a stF1) (fun ts => fR a ts stR1)) :
    SimStep src len docId cs stR
      (resF1 >>= fun (a, st1) => fF a st1)
      (fun ts => resR1 ts >>= fun (a, rem, st1) => fR a rem st1) := by
  refine ⟨fun b stF2 hok => ?_, fun ts htok => ?_⟩
  · obtain ⟨⟨a, stF1⟩, hok1, hok2⟩ := except_bind_ok hok
    obtain ⟨cs1, stR1, hrel1, hdoc1, hback1⟩ := h1.1 a stF1 hok1
    obtain ⟨cs2, stR2, hrel2, hdoc2, hback2⟩ := (h2 a stF1 cs1 stR1 hrel1 hdoc1).1 b stF2 hok2
    refine ⟨cs2, stR2, hrel2, hdoc2, fun remTs hrem2 => ?_⟩
    obtain ⟨ts1, htok1, hr2⟩ := hback2 remTs hrem2
    obtain ⟨ts0, htok0, hr1⟩ := hback1 ts1 htok1
    exact ⟨ts0, htok0, by simp [bind, Except.bind, hr1, hr2]⟩
  · have ⟨hf1, he1⟩ := h1.2 ts htok
    constructor
    · intro b remTs stR2 hok
      obtain ⟨⟨a, ts1, stR1⟩, hok1, hok2⟩ := except_bind_ok hok
      obtain ⟨stF1, cs1, hres1, hrel1, htok1, hdoc1⟩ := hf1 a ts1 stR1 hok1
      obtain ⟨stF2, cs2, hres2, hrel2, htok2, hdoc2⟩ :=
        ((h2 a stF1 cs1 stR1 hrel1 hdoc1).2 ts1 htok1).1 b remTs stR2 hok2
      exact ⟨stF2, cs2, by simp [bind, Except.bind, hres1, hres2], hrel2, htok2, hdoc2⟩
    · intro eR herr
      cases hr1 : resR1 ts with
      | error e1 =>
        simp only [bind, Except.bind, hr1, Except.error.injEq] at herr
        subst herr
        obtain ⟨eF, hf, himp⟩ := he1 e1 hr1
        exact ⟨eF, by simp [bind, Except.bind, hf], himp⟩
      | ok pr =>
        rcases pr with ⟨a, ts1, stR1⟩
        simp only [bind, Except.bind, hr1] at herr
        obtain ⟨stF1, cs1, hres1, hrel1, htok1, hdoc1⟩ := hf1 a ts1 stR1 hr1
        obtain ⟨eF, hf, himp⟩ :=
          ((h2 a stF1 cs1 stR1 hrel1 hdoc1).2 ts1 htok1).2 eR herr
        exact ⟨eF, by simp [bind, Except.bind, hres1, hf], himp⟩

theorem simStep_map {α β : Type} {src : String} {len : Nat} {docId : String}
    {cs : List Char} {stR : ExpandState}
    {resF : Except String (α × ParseState)}
    {resR : List Token → Except String (α × List Token × ExpandState)}
    (f : α → β) (h : SimStep src len docId cs stR resF resR) :
    SimStep src len docId cs stR
      (resF >>= fun (a, st1) => .ok (f a, st1))
      (fun ts => resR ts >>= fun (a, rem, st1) => .ok (f a, rem, st1)) :=
  simStep_bind h (fun a stF1 _ _ hrel hdoc => by
    rw [← hdoc]; exact simStep_pure hrel (f a))

theorem simStep_congr_ref {α : Type} {src : String} {len : Nat} {docId : String}
    {cs : List Char} {stR : ExpandState}
    {resF : Except String (α × ParseState)}
    {resR1 resR2 : List Token → Except String (α × List Token × ExpandState)}
    (h : SimStep src len docId cs stR resF resR1)
    (heq : ∀ ts, resR1 ts = resR2 ts) :
    SimStep src len docId cs stR resF resR2 := by
  refine ⟨fun val stF' hok => ?_, fun ts htok => ?_⟩
  · obtain ⟨remCs, stR', hrel, hdoc, hback⟩ := h.1 val stF' hok
    exact ⟨remCs, stR', hrel, hdoc, fun remTs hrem => by
      obtain ⟨ts, ht, hr⟩ := hback remTs hrem
      exact ⟨ts, ht, by rw [← heq ts]; exact hr⟩⟩
  · rw [← heq ts]; exact h.2 ts htok

theorem simStep_congr_fast {α : Type} {src : String} {len : Nat} {docId : String}
    {cs : List Char} {stR : ExpandState}
    {resF1 resF2 : Except String (α × ParseState)}
    {resR : List Token → Except String (α × List Token × ExpandState)}
    (h : SimStep src len docId cs stR resF1 resR) (heq : resF1 = resF2) :
    SimStep src len docId cs stR resF2 resR := by
  subst heq; exact h

/-! ### 3. Low-Level Token Stream Primitives (`peek`, `nextTok`, `expect*`) -/

/-- Exact behavior of `peek` under `StreamStateRel`. -/
theorem peek_rel {src : String} {len : Nat} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) :
    (∀ opt stF1, peek src len stF = .ok (opt, stF1) →
      StreamStateRel src len stF1 cs stR ∧ stF1.docId = stF.docId ∧
      (opt = none → refScanNext cs = .ok none) ∧
      (∀ tok, opt = some tok →
        stF1.peeked = some tok ∧
        ∃ rest, refScanNext cs = .ok (some (tokToRef src tok, rest)) ∧
          AtSlice src tok.nextPos len rest ∧ TokSliceWF src len tok)) ∧
    (∀ ts, tokenizeCharsGo cs [] = .ok ts →
      (ts = [] → ∃ stF1, peek src len stF = .ok (none, stF1) ∧
        StreamStateRel src len stF1 cs stR ∧ stF1.docId = stF.docId) ∧
      (∀ t remTs, ts = t :: remTs →
        ∃ tok stF1 restCs, peek src len stF = .ok (some tok, stF1) ∧
          tokToRef src tok = t ∧ stF1.peeked = some tok ∧
          refScanNext cs = .ok (some (t, restCs)) ∧
          TokSliceWF src len tok ∧ AtSlice src tok.nextPos len restCs ∧
          tokenizeCharsGo restCs [] = .ok remTs ∧
          StreamStateRel src len stF1 cs stR ∧ stF1.docId = stF.docId)) := by
  unfold peek
  cases hp : stF.peeked with
  | some tok =>
    obtain ⟨rest, href, hrest, htwf⟩ := hrel.peek_spec tok hp
    constructor
    · intro opt stF1 hok
      injection hok with h'; injection h' with h1 h2; subst h1; subst h2
      refine ⟨hrel, rfl, fun h => (by cases h), fun tok' ht => ?_⟩
      injection ht with h'; subst h'
      exact ⟨hp, rest, href, hrest, htwf⟩
    · intro ts htok
      constructor
      · intro hnil; subst hnil
        have hnone := tokenizeCharsGo_eq_nil_iff.mp htok
        rw [href] at hnone; cases hnone
      · intro t remTs hcons; subst hcons
        obtain ⟨restCs, href2, hrem⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
        rw [href] at href2
        injection href2 with h'; injection h' with h''; injection h'' with ht hrc
        subst ht; subst hrc
        exact ⟨tok, stF, rest, rfl, rfl, hp, href, htwf, hrest, hrem, hrel, rfl⟩
  | none =>
    have hstep := scanNext_equiv hrel.atSlice
    constructor
    · intro opt stF1 hok
      cases hs : scanNext src len stF.pos with
      | error _ => rw [hs] at hok; cases hok
      | ok opt' =>
        rw [hs] at hok hstep
        cases opt' with
        | none =>
          injection hok with h'; injection h' with h1 h2; subst h1; subst h2
          cases hr : refScanNext cs with
          | error _ => rw [hr] at hstep; exact False.elim hstep
          | ok ropt =>
            rw [hr] at hstep
            cases ropt with
            | none => exact ⟨hrel, rfl, fun _ => rfl, fun _ h => (by cases h)⟩
            | some _ => exact False.elim hstep
        | some tok =>
          injection hok with h'; injection h' with h1 h2; subst h1; subst h2
          cases hr : refScanNext cs with
          | error _ => rw [hr] at hstep; exact False.elim hstep
          | ok ropt =>
            rw [hr] at hstep
            cases ropt with
            | none => exact False.elim hstep
            | some pr =>
              rcases pr with ⟨t, rest⟩
              rcases hstep with ⟨hteq, hrest, htwf⟩
              have hlt := scanNext_pos_lt hs
              have hrel1 : StreamStateRel src len { stF with peeked := some tok } cs stR :=
                ⟨hrel.atSlice,
                 fun t' ht' => (by simp only at ht'; injection ht' with ht''; subst ht''; exact hlt),
                 fun t' ht' => (by
                   simp only at ht'; injection ht' with ht''; subst ht''
                   exact ⟨rest, by rw [hteq]; exact hr, hrest, htwf⟩),
                 cacheWF_withPosPeeked hrel.cacheWF _ _,
                 expandStateRel_withPosPeeked hrel.expandRel _ _⟩
              exact ⟨hrel1, rfl, fun h => (by cases h), fun tok' ht => (by
                injection ht with h'; subst h'
                exact ⟨rfl, rest, by rw [hteq], hrest, htwf⟩)⟩
    · intro ts htok
      constructor
      · intro hnil; subst hnil
        have hr := tokenizeCharsGo_eq_nil_iff.mp htok
        rw [hr] at hstep
        cases hs : scanNext src len stF.pos with
        | error _ => rw [hs] at hstep; exact False.elim hstep
        | ok opt =>
          rw [hs] at hstep
          cases opt with
          | none => exact ⟨stF, rfl, hrel, rfl⟩
          | some _ => exact False.elim hstep
      · intro t remTs hcons; subst hcons
        obtain ⟨restCs, hr, hrem⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
        rw [hr] at hstep
        cases hs : scanNext src len stF.pos with
        | error _ => rw [hs] at hstep; exact False.elim hstep
        | ok opt =>
          rw [hs] at hstep
          cases opt with
          | none => exact False.elim hstep
          | some tok =>
            rcases hstep with ⟨hteq, hrest, htwf⟩
            have hlt := scanNext_pos_lt hs
            have hrel1 : StreamStateRel src len { stF with peeked := some tok } cs stR :=
              ⟨hrel.atSlice,
               fun t' ht' => (by simp only at ht'; injection ht' with ht''; subst ht''; exact hlt),
               fun t' ht' => (by
                 simp only at ht'; injection ht' with ht''; subst ht''
                 exact ⟨restCs, by rw [hteq]; exact hr, hrest, htwf⟩),
               cacheWF_withPosPeeked hrel.cacheWF _ _,
               expandStateRel_withPosPeeked hrel.expandRel _ _⟩
            exact ⟨tok, { stF with peeked := some tok }, restCs, rfl, hteq, rfl, hr, htwf, hrest,
                   hrem, hrel1, rfl⟩

/-- Exact behavior of `nextTok` under `StreamStateRel`. -/
theorem nextTok_rel {src : String} {len : Nat} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) :
    (∀ tok stF1, nextTok src len stF = .ok (tok, stF1) →
      ∃ restCs, refScanNext cs = .ok (some (tokToRef src tok, restCs)) ∧
        TokSliceWF src len tok ∧
        StreamStateRel src len stF1 restCs stR ∧ stF1.docId = stF.docId) ∧
    (∀ ts, tokenizeCharsGo cs [] = .ok ts →
      (ts = [] → ∃ eF, nextTok src len stF = .error eF ∧ eF ≠ iriExpansionError) ∧
      (∀ t remTs, ts = t :: remTs →
        ∃ tok stF1 restCs, nextTok src len stF = .ok (tok, stF1) ∧
          tokToRef src tok = t ∧ TokSliceWF src len tok ∧
          tokenizeCharsGo restCs [] = .ok remTs ∧
          StreamStateRel src len stF1 restCs stR ∧ stF1.docId = stF.docId)) := by
  unfold nextTok
  cases hp : stF.peeked with
  | some tok =>
    obtain ⟨restCs, href, hrest, htwf⟩ := hrel.peek_spec tok hp
    have hrel1 : StreamStateRel src len { stF with pos := tok.nextPos, peeked := none } restCs stR :=
      ⟨hrest, fun _ h => (by cases h), fun _ h => (by cases h),
       cacheWF_withPosPeeked hrel.cacheWF _ _, expandStateRel_withPosPeeked hrel.expandRel _ _⟩
    constructor
    · intro tok' stF1 hok
      injection hok with h'; injection h' with h1 h2; subst h1; subst h2
      exact ⟨restCs, href, htwf, hrel1, rfl⟩
    · intro ts htok
      constructor
      · intro hnil; subst hnil
        have hnone := tokenizeCharsGo_eq_nil_iff.mp htok
        rw [href] at hnone; cases hnone
      · intro t remTs hcons; subst hcons
        obtain ⟨restCs', href2, hrem⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
        rw [href] at href2
        injection href2 with h'; injection h' with h''; injection h'' with ht hrc
        subst ht; subst hrc
        exact ⟨tok, _, restCs, rfl, rfl, htwf, hrem, hrel1, rfl⟩
  | none =>
    have hstep := scanNext_equiv hrel.atSlice
    constructor
    · intro tok stF1 hok
      cases hs : scanNext src len stF.pos with
      | error _ => rw [hs] at hok; cases hok
      | ok opt =>
        rw [hs] at hok hstep
        cases opt with
        | none => cases hok
        | some tok' =>
          injection hok with h'; injection h' with h1 h2; subst h1; subst h2
          cases hr : refScanNext cs with
          | error _ => rw [hr] at hstep; exact False.elim hstep
          | ok ropt =>
            rw [hr] at hstep
            cases ropt with
            | none => exact False.elim hstep
            | some pr =>
              rcases pr with ⟨t, restCs⟩
              rcases hstep with ⟨hteq, hrest, htwf⟩
              have hrel1 : StreamStateRel src len { stF with pos := tok'.nextPos, peeked := none } restCs stR :=
                ⟨hrest, fun _ h => (by cases h), fun _ h => (by cases h),
                 cacheWF_withPosPeeked hrel.cacheWF _ _, expandStateRel_withPosPeeked hrel.expandRel _ _⟩
              exact ⟨restCs, by rw [hteq], htwf, hrel1, rfl⟩
    · intro ts htok
      constructor
      · intro hnil; subst hnil
        have hr := tokenizeCharsGo_eq_nil_iff.mp htok
        rw [hr] at hstep
        cases hs : scanNext src len stF.pos with
        | error _ => rw [hs] at hstep; exact False.elim hstep
        | ok opt =>
          rw [hs] at hstep
          cases opt with
          | none => exact ⟨_, rfl, ne_iriExpansionError_of_char0 (by decide)⟩
          | some _ => exact False.elim hstep
      · intro t remTs hcons; subst hcons
        obtain ⟨restCs, hr, hrem⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
        rw [hr] at hstep
        cases hs : scanNext src len stF.pos with
        | error _ => rw [hs] at hstep; exact False.elim hstep
        | ok opt =>
          rw [hs] at hstep
          cases opt with
          | none => exact False.elim hstep
          | some tok =>
            rcases hstep with ⟨hteq, hrest, htwf⟩
            have hrel1 : StreamStateRel src len { stF with pos := tok.nextPos, peeked := none } restCs stR :=
              ⟨hrest, fun _ h => (by cases h), fun _ h => (by cases h),
               cacheWF_withPosPeeked hrel.cacheWF _ _, expandStateRel_withPosPeeked hrel.expandRel _ _⟩
            exact ⟨tok, { stF with pos := tok.nextPos, peeked := none }, restCs, rfl, hteq, htwf,
                   hrem, hrel1, rfl⟩

/-- Helper when `stF.peeked = some tok` and fast consumes it via
    `{ stF with pos := tok.nextPos, peeked := none }`. -/
theorem consumePeeked_rel {src : String} {len : Nat} {stF : ParseState}
    {cs : List Char} {stR : ExpandState} {tok : TokSlice}
    (hrel : StreamStateRel src len stF cs stR) (hp : stF.peeked = some tok) :
    ∃ restCs, refScanNext cs = .ok (some (tokToRef src tok, restCs)) ∧
      TokSliceWF src len tok ∧
      StreamStateRel src len { stF with pos := tok.nextPos, peeked := none } restCs stR := by
  obtain ⟨restCs, href, hrest, htwf⟩ := hrel.peek_spec tok hp
  exact ⟨restCs, href, htwf,
    ⟨hrest, fun _ h => (by cases h), fun _ h => (by cases h),
     cacheWF_withPosPeeked hrel.cacheWF _ _, expandStateRel_withPosPeeked hrel.expandRel _ _⟩⟩

theorem expectLParen_sim {src : String} {len : Nat} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) :
    SimStep src len stF.docId cs stR
      (expectLParen src len stF)
      (fun ts => match ts with
        | .lparen :: rest => .ok ((), rest, stR)
        | _ => .error "expected '('") := by
  have ⟨hn_ok, hn_fwd⟩ := nextTok_rel hrel
  refine ⟨fun u stF1 hok => ?_, fun ts htok => ?_⟩
  · unfold expectLParen at hok
    cases hn : nextTok src len stF with
    | error _ => rw [hn] at hok; cases hok
    | ok pr =>
      rcases pr with ⟨tok, st1⟩
      rw [hn] at hok; dsimp only at hok
      by_cases hlp : (tok.kind == .lparen) = true
      · rw [ite_eq_left hlp] at hok
        injection hok with h'; injection h' with h1 h2; subst h1; subst h2
        obtain ⟨restCs, href, _, hrel1, hdoc1⟩ := hn_ok tok st1 hn
        have hk : tok.kind = .lparen := beq_iff_eq.mp hlp
        have htref : tokToRef src tok = .lparen := by unfold tokToRef; rw [hk]
        rw [htref] at href
        exact ⟨restCs, stR, hrel1, hdoc1, fun remTs hrem =>
          ⟨.lparen :: remTs, tokenize_of_refScanNext_some href hrem, rfl⟩⟩
      · rw [ite_eq_right (fun hc => False.elim (hlp hc))] at hok; cases hok
  · have ⟨hf_nil, hf_cons⟩ := hn_fwd ts htok
    cases ts with
    | nil =>
      obtain ⟨eF, hn, hne⟩ := hf_nil rfl
      refine ⟨fun _ _ _ h => (by cases h), fun eR herr => ?_⟩
      injection herr with he; subst he
      exact ⟨eF, by unfold expectLParen; rw [hn], fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩
    | cons t rest =>
      obtain ⟨tok, st1, restCs, hn, htref, htwf, hrem, hrel1, hdoc1⟩ := hf_cons t rest rfl
      have htk := tokKind_of_tokToRef htwf htref
      cases t with
      | lparen =>
        have hokF : expectLParen src len stF = .ok ((), st1) := by
          unfold expectLParen; rw [hn]; dsimp only; rw [htk]; rfl
        refine ⟨fun u remTs stR' h => ?_, fun _ h => (by cases h)⟩
        injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
        subst h1; subst h2; subst h3
        exact ⟨st1, restCs, hokF, hrel1, hrem, hdoc1⟩
      | _ =>
        have hnk : (tok.kind == .lparen) = false := by rw [htk]; rfl
        have herrF : expectLParen src len stF = .error s!"expected '(', got {tokRepr src tok}" := by
          unfold expectLParen; rw [hn]; simp [hnk]
        refine ⟨fun _ _ _ h => (by cases h), fun eR herr => ?_⟩
        injection herr with he; subst he
        exact ⟨_, herrF, fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩

theorem expectRParen_sim {src : String} {len : Nat} {stF : ParseState}
    {cs : List Char} {stR : ExpandState} {ctx : String}
    (hrel : StreamStateRel src len stF cs stR) :
    SimStep src len stF.docId cs stR
      (expectRParen src len stF)
      (fun ts => match expectRParenTok ctx ts with
        | .error e => .error e
        | .ok rest => .ok ((), rest, stR)) := by
  have ⟨hn_ok, hn_fwd⟩ := nextTok_rel hrel
  refine ⟨fun u stF1 hok => ?_, fun ts htok => ?_⟩
  · unfold expectRParen at hok
    cases hn : nextTok src len stF with
    | error _ => rw [hn] at hok; cases hok
    | ok pr =>
      rcases pr with ⟨tok, st1⟩
      rw [hn] at hok; dsimp only at hok
      by_cases hrp : (tok.kind == .rparen) = true
      · rw [ite_eq_left hrp] at hok
        injection hok with h'; injection h' with h1 h2; subst h1; subst h2
        obtain ⟨restCs, href, _, hrel1, hdoc1⟩ := hn_ok tok st1 hn
        have hk : tok.kind = .rparen := beq_iff_eq.mp hrp
        have htref : tokToRef src tok = .rparen := by unfold tokToRef; rw [hk]
        rw [htref] at href
        exact ⟨restCs, stR, hrel1, hdoc1, fun remTs hrem =>
          ⟨.rparen :: remTs, tokenize_of_refScanNext_some href hrem, rfl⟩⟩
      · rw [ite_eq_right (fun hc => False.elim (hrp hc))] at hok; cases hok
  · have ⟨hf_nil, hf_cons⟩ := hn_fwd ts htok
    cases ts with
    | nil =>
      obtain ⟨eF, hn, _⟩ := hf_nil rfl
      refine ⟨fun _ _ _ h => (by cases h), fun eR herr => ?_⟩
      simp only [expectRParenTok] at herr
      injection herr with he; subst he
      exact ⟨eF, by unfold expectRParen; rw [hn], fun h => by
        exfalso
        exact ne_iriExpansionError_of_prefix (p := "unexpected end of input (expected ')' after ")
          ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h)⟩
    | cons t rest =>
      obtain ⟨tok, st1, restCs, hn, htref, htwf, hrem, hrel1, hdoc1⟩ := hf_cons t rest rfl
      have htk := tokKind_of_tokToRef htwf htref
      cases t with
      | rparen =>
        have hokF : expectRParen src len stF = .ok ((), st1) := by
          unfold expectRParen; rw [hn]; dsimp only; rw [htk]; rfl
        refine ⟨fun u remTs stR' h => ?_, fun _ h => (by cases h)⟩
        simp only [expectRParenTok] at h
        injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
        subst h1; subst h2; subst h3
        exact ⟨st1, restCs, hokF, hrel1, hrem, hdoc1⟩
      | _ =>
        have hnk : (tok.kind == .rparen) = false := by rw [htk]; rfl
        have herrF : expectRParen src len stF = .error s!"expected ')', got {tokRepr src tok}" := by
          unfold expectRParen; rw [hn]; simp [hnk]
        refine ⟨fun _ _ _ h => (by cases h), fun eR herr => ?_⟩
        simp only [expectRParenTok] at herr
        injection herr with he; subst he
        exact ⟨_, herrF, fun h => by
          exfalso
          exact ne_iriExpansionError_of_prefix (p := "expected ')' after ")
            ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h)⟩

/-! ### 4. Atomic Parsers (`parseIRI`, `parseIndividual`, `parseNat`, `parseLiteral`, `parseObjProp`) -/

theorem parseIRI_sim {src : String} {len : Nat} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) :
    SimStep src len stF.docId cs stR
      (FunctionalSyntaxFast.parseIRI src len stF)
      (fun ts => FunctionalSyntax.parseIRI ts stR) := by
  have ⟨hn_ok, hn_fwd⟩ := nextTok_rel hrel
  refine ⟨fun iri stF' hok => ?_, fun ts htok => ?_⟩
  · unfold FunctionalSyntaxFast.parseIRI at hok
    cases hn : nextTok src len stF with
    | error _ => rw [hn] at hok; cases hok
    | ok pr =>
      rcases pr with ⟨tok, st1⟩
      rw [hn] at hok; dsimp only at hok
      obtain ⟨restCs, href, htwf, hrel1, hdoc1⟩ := hn_ok tok st1 hn
      cases hk : tok.kind with
      | iri =>
        rw [hk] at hok; dsimp only at hok
        obtain ⟨st2, hint, hwf2, hpos2, hpk2, hpfx2, hpidx2, hexp2, hbud2, hdoc2⟩ :=
          internSlice_equiv hrel1.cacheWF htwf hk
        rw [hint] at hok
        injection hok with h'; injection h' with h1 h2; subst h1; subst h2
        have htref : tokToRef src tok = .fullIRI (rawExtract src tok.start tok.stop) := by
          unfold tokToRef; rw [hk]
        rw [htref] at href
        have hrel2 : StreamStateRel src len st2 restCs stR :=
          ⟨by rw [hpos2]; exact hrel1.atSlice,
           fun t ht => by rw [hpos2]; rw [hpk2] at ht; exact hrel1.peekValid t ht,
           fun t ht => by rw [hpk2] at ht; exact hrel1.peek_spec t ht,
           hwf2,
           ⟨by rw [hpfx2]; exact hrel1.expandRel.prefixes_eq, hrel1.expandRel.prefixIdxR,
            fun k => by rw [hexp2]; exact hrel1.expandRel.expanded_eq k,
            by rw [hbud2]; exact hrel1.expandRel.budget_eq⟩⟩
        exact ⟨restCs, stR, hrel2, by rw [hdoc2, hdoc1], fun remTs hrem =>
          ⟨.fullIRI (rawExtract src tok.start tok.stop) :: remTs,
           tokenize_of_refScanNext_some href hrem, rfl⟩⟩
      | abbrevIRI =>
        rw [hk] at hok; dsimp only at hok
        obtain ⟨pfx, loc, htref, _, _⟩ := htwf.abbrevIRI_eq hk
        have ⟨hexp_ok, hexp_err⟩ := expandIRITok_equiv hrel1.cacheWF hrel1.expandRel htwf
          (Or.inl ⟨hk, htref⟩)
        cases hr : expandIRI pfx loc stR with
        | error eR =>
          obtain ⟨eF, hf, _⟩ := hexp_err eR hr
          rw [hf] at hok; cases hok
        | ok qr =>
          rcases qr with ⟨iriR, stR'⟩
          obtain ⟨st2, hf, hwf2, herel2, hpos2, hpk2, hdoc2⟩ := hexp_ok iriR stR' hr
          rw [hf] at hok
          injection hok with h'; injection h' with h1 h2; subst h1; subst h2
          rw [htref] at href
          have hrel2 : StreamStateRel src len st2 restCs stR' :=
            ⟨by rw [hpos2]; exact hrel1.atSlice,
             fun t ht => by rw [hpos2]; rw [hpk2] at ht; exact hrel1.peekValid t ht,
             fun t ht => by rw [hpk2] at ht; exact hrel1.peek_spec t ht,
             hwf2, herel2⟩
          exact ⟨restCs, stR', hrel2, by rw [hdoc2, hdoc1], fun remTs hrem =>
            ⟨.abbrevIRI pfx loc :: remTs, tokenize_of_refScanNext_some href hrem,
             by simp [FunctionalSyntax.parseIRI, bind, Except.bind, hr]⟩⟩
      | prefixName =>
        rw [hk] at hok; dsimp only at hok
        obtain ⟨pfx, htref, _, _, _⟩ := htwf.prefixName_eq hk
        have ⟨hexp_ok, hexp_err⟩ := expandIRITok_equiv hrel1.cacheWF hrel1.expandRel htwf
          (Or.inr ⟨hk, htref, rfl⟩)
        cases hr : expandIRI pfx "" stR with
        | error eR =>
          obtain ⟨eF, hf, _⟩ := hexp_err eR hr
          rw [hf] at hok; cases hok
        | ok qr =>
          rcases qr with ⟨iriR, stR'⟩
          obtain ⟨st2, hf, hwf2, herel2, hpos2, hpk2, hdoc2⟩ := hexp_ok iriR stR' hr
          rw [hf] at hok
          injection hok with h'; injection h' with h1 h2; subst h1; subst h2
          rw [htref] at href
          have hrel2 : StreamStateRel src len st2 restCs stR' :=
            ⟨by rw [hpos2]; exact hrel1.atSlice,
             fun t ht => by rw [hpos2]; rw [hpk2] at ht; exact hrel1.peekValid t ht,
             fun t ht => by rw [hpk2] at ht; exact hrel1.peek_spec t ht,
             hwf2, herel2⟩
          exact ⟨restCs, stR', hrel2, by rw [hdoc2, hdoc1], fun remTs hrem =>
            ⟨.prefixName pfx :: remTs, tokenize_of_refScanNext_some href hrem,
             by simp [FunctionalSyntax.parseIRI, bind, Except.bind, hr]⟩⟩
      | _ => rw [hk] at hok; cases hok
  · have ⟨hf_nil, hf_cons⟩ := hn_fwd ts htok
    cases ts with
    | nil =>
      obtain ⟨eF, hn, _⟩ := hf_nil rfl
      refine ⟨fun _ _ _ h => (by cases h), fun eR herr => ?_⟩
      simp only [FunctionalSyntax.parseIRI] at herr
      injection herr with he; subst he
      exact ⟨eF, by unfold FunctionalSyntaxFast.parseIRI; rw [hn],
        fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩
    | cons t rest =>
      obtain ⟨tok, st1, restCs, hn, htref, htwf, hrem, hrel1, hdoc1⟩ := hf_cons t rest rfl
      have htk := tokKind_of_tokToRef htwf htref
      cases t with
      | fullIRI iri =>
        have hk : tok.kind = .iri := htk
        have hraw : rawExtract src tok.start tok.stop = iri := by
          unfold tokToRef at htref; rw [hk] at htref; injection htref
        obtain ⟨st2, hint, hwf2, hpos2, hpk2, hpfx2, hpidx2, hexp2, hbud2, hdoc2⟩ :=
          internSlice_equiv hrel1.cacheWF htwf hk
        have hrel2 : StreamStateRel src len st2 restCs stR :=
          ⟨by rw [hpos2]; exact hrel1.atSlice,
           fun t ht => by rw [hpos2]; rw [hpk2] at ht; exact hrel1.peekValid t ht,
           fun t ht => by rw [hpk2] at ht; exact hrel1.peek_spec t ht,
           hwf2,
           ⟨by rw [hpfx2]; exact hrel1.expandRel.prefixes_eq, hrel1.expandRel.prefixIdxR,
            fun k => by rw [hexp2]; exact hrel1.expandRel.expanded_eq k,
            by rw [hbud2]; exact hrel1.expandRel.budget_eq⟩⟩
        refine ⟨fun iri' remTs stR' h => ?_, fun _ h => (by cases h)⟩
        simp only [FunctionalSyntax.parseIRI] at h
        injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
        subst h1; subst h2; subst h3
        exact ⟨st2, restCs, by unfold FunctionalSyntaxFast.parseIRI; rw [hn]; dsimp only; rw [hk, hint, hraw],
               hrel2, hrem, by rw [hdoc2, hdoc1]⟩
      | abbrevIRI pfx loc =>
        have hk : tok.kind = .abbrevIRI := htk
        have ⟨hexp_ok, hexp_err⟩ := expandIRITok_equiv hrel1.cacheWF hrel1.expandRel htwf
          (Or.inl ⟨hk, htref⟩)
        constructor
        · intro iri remTs stR' h
          simp only [FunctionalSyntax.parseIRI] at h
          obtain ⟨⟨iri', stR1⟩, hr, h⟩ := except_bind_ok h
          injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
          subst h1; subst h2; subst h3
          obtain ⟨st2, hf, hwf2, herel2, hpos2, hpk2, hdoc2⟩ := hexp_ok iri' stR1 hr
          have hrel2 : StreamStateRel src len st2 restCs stR1 :=
            ⟨by rw [hpos2]; exact hrel1.atSlice,
             fun t ht => by rw [hpos2]; rw [hpk2] at ht; exact hrel1.peekValid t ht,
             fun t ht => by rw [hpk2] at ht; exact hrel1.peek_spec t ht,
             hwf2, herel2⟩
          exact ⟨st2, restCs, by unfold FunctionalSyntaxFast.parseIRI; rw [hn]; dsimp only; rw [hk, hf],
                 hrel2, hrem, by rw [hdoc2, hdoc1]⟩
        · intro eR herr
          simp only [FunctionalSyntax.parseIRI] at herr
          cases hr : expandIRI pfx loc stR with
          | ok qr => simp [bind, Except.bind, hr] at herr
          | error e1 =>
            simp only [bind, Except.bind, hr, Except.error.injEq] at herr; subst herr
            obtain ⟨eF, hf, himp⟩ := hexp_err e1 hr
            exact ⟨eF, by unfold FunctionalSyntaxFast.parseIRI; rw [hn]; dsimp only; rw [hk, hf], himp.mp⟩
      | prefixName pfx =>
        have hk : tok.kind = .prefixName := htk
        have ⟨hexp_ok, hexp_err⟩ := expandIRITok_equiv hrel1.cacheWF hrel1.expandRel htwf
          (Or.inr ⟨hk, htref, rfl⟩)
        constructor
        · intro iri remTs stR' h
          simp only [FunctionalSyntax.parseIRI] at h
          obtain ⟨⟨iri', stR1⟩, hr, h⟩ := except_bind_ok h
          injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
          subst h1; subst h2; subst h3
          obtain ⟨st2, hf, hwf2, herel2, hpos2, hpk2, hdoc2⟩ := hexp_ok iri' stR1 hr
          have hrel2 : StreamStateRel src len st2 restCs stR1 :=
            ⟨by rw [hpos2]; exact hrel1.atSlice,
             fun t ht => by rw [hpos2]; rw [hpk2] at ht; exact hrel1.peekValid t ht,
             fun t ht => by rw [hpk2] at ht; exact hrel1.peek_spec t ht,
             hwf2, herel2⟩
          exact ⟨st2, restCs, by unfold FunctionalSyntaxFast.parseIRI; rw [hn]; dsimp only; rw [hk, hf],
                 hrel2, hrem, by rw [hdoc2, hdoc1]⟩
        · intro eR herr
          simp only [FunctionalSyntax.parseIRI] at herr
          cases hr : expandIRI pfx "" stR with
          | ok qr => simp [bind, Except.bind, hr] at herr
          | error e1 =>
            simp only [bind, Except.bind, hr, Except.error.injEq] at herr; subst herr
            obtain ⟨eF, hf, himp⟩ := hexp_err e1 hr
            exact ⟨eF, by unfold FunctionalSyntaxFast.parseIRI; rw [hn]; dsimp only; rw [hk, hf], himp.mp⟩
      | _ =>
        have herrF : ∃ eF, FunctionalSyntaxFast.parseIRI src len stF = .error eF := by
          unfold FunctionalSyntaxFast.parseIRI; rw [hn]; dsimp only; rw [htk]
          exact ⟨_, rfl⟩
        refine ⟨fun _ _ _ h => (by simp [FunctionalSyntax.parseIRI] at h), fun eR herr => ?_⟩
        simp only [FunctionalSyntax.parseIRI] at herr
        injection herr with he; subst he
        obtain ⟨eF, hf⟩ := herrF
        exact ⟨eF, hf, fun h => by
          exfalso
          exact ne_iriExpansionError_of_prefix (p := "expected IRI, got ")
            ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h)⟩

theorem parseIndividual_sim {src : String} {len : Nat} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) :
    SimStep src len stF.docId cs stR
      (FunctionalSyntaxFast.parseIndividual src len stF)
      (fun ts => FunctionalSyntax.parseIndividual stF.docId ts stR) := by
  have ⟨hn_ok, hn_fwd⟩ := nextTok_rel hrel
  have hiri := parseIRI_sim hrel
  refine ⟨fun ind stF' hok => ?_, fun ts htok => ?_⟩
  · unfold FunctionalSyntaxFast.parseIndividual at hok
    cases hn : nextTok src len stF with
    | error _ => rw [hn] at hok; cases hok
    | ok pr =>
      rcases pr with ⟨tok, st1⟩
      rw [hn] at hok; dsimp only at hok
      obtain ⟨restCs, href, htwf, hrel1, hdoc1⟩ := hn_ok tok st1 hn
      cases hk : tok.kind with
      | iri =>
        rw [hk] at hok; dsimp only at hok
        cases hi : internSlice tok src len st1 with
        | error _ => rw [hi] at hok; cases hok
        | ok qr =>
          rcases qr with ⟨iri, st2⟩; rw [hi] at hok; dsimp only at hok
          injection hok with h'; injection h' with h1 h2; subst h1; subst h2
          have hokI : FunctionalSyntaxFast.parseIRI src len stF = .ok (iri, st2) := by
            unfold FunctionalSyntaxFast.parseIRI; rw [hn]; dsimp only; rw [hk, hi]
          obtain ⟨remCs, stR', hrel2, hdoc2, hback⟩ := hiri.1 iri st2 hokI
          refine ⟨remCs, stR', hrel2, hdoc2, fun remTs hrem => ?_⟩
          obtain ⟨ts0, htok0, hr0⟩ := hback remTs hrem
          cases ts0 with
          | nil => simp [FunctionalSyntax.parseIRI] at hr0
          | cons t0 r0 =>
            cases t0 with
            | nodeID _ => simp [FunctionalSyntax.parseIRI] at hr0
            | _ => exact ⟨_, htok0, by simp [FunctionalSyntax.parseIndividual, bind, Except.bind, hr0]⟩
      | abbrevIRI =>
        rw [hk] at hok; dsimp only at hok
        cases hi : expandIRITok tok src len st1 with
        | error _ => rw [hi] at hok; cases hok
        | ok qr =>
          rcases qr with ⟨iri, st2⟩; rw [hi] at hok; dsimp only at hok
          injection hok with h'; injection h' with h1 h2; subst h1; subst h2
          have hokI : FunctionalSyntaxFast.parseIRI src len stF = .ok (iri, st2) := by
            unfold FunctionalSyntaxFast.parseIRI; rw [hn]; dsimp only; rw [hk, hi]
          obtain ⟨remCs, stR', hrel2, hdoc2, hback⟩ := hiri.1 iri st2 hokI
          refine ⟨remCs, stR', hrel2, hdoc2, fun remTs hrem => ?_⟩
          obtain ⟨ts0, htok0, hr0⟩ := hback remTs hrem
          cases ts0 with
          | nil => simp [FunctionalSyntax.parseIRI] at hr0
          | cons t0 r0 =>
            cases t0 with
            | nodeID _ => simp [FunctionalSyntax.parseIRI] at hr0
            | _ => exact ⟨_, htok0, by simp [FunctionalSyntax.parseIndividual, bind, Except.bind, hr0]⟩
      | prefixName =>
        rw [hk] at hok; dsimp only at hok
        cases hi : expandIRITok tok src len st1 with
        | error _ => rw [hi] at hok; cases hok
        | ok qr =>
          rcases qr with ⟨iri, st2⟩; rw [hi] at hok; dsimp only at hok
          injection hok with h'; injection h' with h1 h2; subst h1; subst h2
          have hokI : FunctionalSyntaxFast.parseIRI src len stF = .ok (iri, st2) := by
            unfold FunctionalSyntaxFast.parseIRI; rw [hn]; dsimp only; rw [hk, hi]
          obtain ⟨remCs, stR', hrel2, hdoc2, hback⟩ := hiri.1 iri st2 hokI
          refine ⟨remCs, stR', hrel2, hdoc2, fun remTs hrem => ?_⟩
          obtain ⟨ts0, htok0, hr0⟩ := hback remTs hrem
          cases ts0 with
          | nil => simp [FunctionalSyntax.parseIRI] at hr0
          | cons t0 r0 =>
            cases t0 with
            | nodeID _ => simp [FunctionalSyntax.parseIRI] at hr0
            | _ => exact ⟨_, htok0, by simp [FunctionalSyntax.parseIndividual, bind, Except.bind, hr0]⟩
      | nodeID =>
        rw [hk] at hok; dsimp only at hok
        injection hok with h'; injection h' with h1 h2; subst h1; subst h2
        obtain ⟨lid, htref, hraw⟩ := htwf.nodeID_eq hk
        rw [htref] at href
        exact ⟨restCs, stR, hrel1, hdoc1, fun remTs hrem =>
          ⟨.nodeID lid :: remTs, tokenize_of_refScanNext_some href hrem,
           by simp [FunctionalSyntax.parseIndividual, hdoc1, hraw]⟩⟩
      | _ => rw [hk] at hok; cases hok
  · have ⟨hf_nil, hf_cons⟩ := hn_fwd ts htok
    cases ts with
    | nil =>
      obtain ⟨eF, hn, _⟩ := hf_nil rfl
      refine ⟨fun _ _ _ h => (by simp [FunctionalSyntax.parseIndividual, FunctionalSyntax.parseIRI, bind, Except.bind] at h),
              fun eR herr => ?_⟩
      simp only [FunctionalSyntax.parseIndividual, FunctionalSyntax.parseIRI, bind, Except.bind] at herr
      injection herr with he; subst he
      exact ⟨eF, by unfold FunctionalSyntaxFast.parseIndividual; rw [hn],
        fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩
    | cons t rest =>
      obtain ⟨tok, st1, restCs, hn, htref, htwf, hrem, hrel1, hdoc1⟩ := hf_cons t rest rfl
      have htk := tokKind_of_tokToRef htwf htref
      cases t with
      | nodeID lid =>
        obtain ⟨lid', htref', hraw⟩ := htwf.nodeID_eq htk
        rw [htref] at htref'; injection htref' with hl; subst hl
        refine ⟨fun ind remTs stR' h => ?_, fun _ h => (by cases h)⟩
        simp only [FunctionalSyntax.parseIndividual] at h
        injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
        subst h1; subst h2; subst h3
        exact ⟨st1, restCs,
          by unfold FunctionalSyntaxFast.parseIndividual
             rw [hn]; dsimp only; rw [htk]; dsimp only [tokenToKind]; rw [hdoc1, hraw],
          hrel1, hrem, hdoc1⟩
      | fullIRI iri =>
        have hEqF : FunctionalSyntaxFast.parseIndividual src len stF =
            (FunctionalSyntaxFast.parseIRI src len stF >>= fun (i, st) => .ok (.named i, st)) := by
          unfold FunctionalSyntaxFast.parseIndividual FunctionalSyntaxFast.parseIRI
          rw [hn]; dsimp only; rw [htk]; cases internSlice tok src len st1 <;> rfl
        rw [hEqF]; exact (simStep_map Individual.named hiri).2 (.fullIRI iri :: rest) htok
      | abbrevIRI pfx loc =>
        have hEqF : FunctionalSyntaxFast.parseIndividual src len stF =
            (FunctionalSyntaxFast.parseIRI src len stF >>= fun (i, st) => .ok (.named i, st)) := by
          unfold FunctionalSyntaxFast.parseIndividual FunctionalSyntaxFast.parseIRI
          rw [hn]; dsimp only; rw [htk]; cases expandIRITok tok src len st1 <;> rfl
        rw [hEqF]; exact (simStep_map Individual.named hiri).2 (.abbrevIRI pfx loc :: rest) htok
      | prefixName pfx =>
        have hEqF : FunctionalSyntaxFast.parseIndividual src len stF =
            (FunctionalSyntaxFast.parseIRI src len stF >>= fun (i, st) => .ok (.named i, st)) := by
          unfold FunctionalSyntaxFast.parseIndividual FunctionalSyntaxFast.parseIRI
          rw [hn]; dsimp only; rw [htk]; cases expandIRITok tok src len st1 <;> rfl
        rw [hEqF]; exact (simStep_map Individual.named hiri).2 (.prefixName pfx :: rest) htok
      | _ =>
        have herrF : ∃ eF, FunctionalSyntaxFast.parseIndividual src len stF = .error eF := by
          unfold FunctionalSyntaxFast.parseIndividual; rw [hn]; dsimp only; rw [htk]; exact ⟨_, rfl⟩
        refine ⟨fun _ _ _ h => (by simp [FunctionalSyntax.parseIndividual, FunctionalSyntax.parseIRI, bind, Except.bind] at h),
                fun eR herr => ?_⟩
        simp only [FunctionalSyntax.parseIndividual, FunctionalSyntax.parseIRI, bind, Except.bind] at herr
        injection herr with he; subst he
        obtain ⟨eF, hf⟩ := herrF
        exact ⟨eF, hf, fun h => by
          exfalso
          exact ne_iriExpansionError_of_prefix (p := "expected IRI, got ")
            ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h)⟩

theorem parseNat_sim {src : String} {len : Nat} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) :
    SimStep src len stF.docId cs stR
      (parseNat src len stF)
      (fun ts => match ts with
        | .nat n :: rest => .ok (n, rest, stR)
        | _ => .error "expected nat") := by
  have ⟨hn_ok, hn_fwd⟩ := nextTok_rel hrel
  refine ⟨fun n stF1 hok => ?_, fun ts htok => ?_⟩
  · unfold parseNat at hok
    cases hn : nextTok src len stF with
    | error _ => rw [hn] at hok; cases hok
    | ok pr =>
      rcases pr with ⟨tok, st1⟩; rw [hn] at hok; dsimp only at hok
      by_cases hnat : (tok.kind == .nat) = true
      · rw [ite_eq_left hnat] at hok
        injection hok with h'; injection h' with h1 h2; subst h1; subst h2
        obtain ⟨restCs, href, _, hrel1, hdoc1⟩ := hn_ok tok st1 hn
        have hk : tok.kind = .nat := beq_iff_eq.mp hnat
        have htref : tokToRef src tok = .nat (parseNatRange src tok.start tok.stop) := by
          unfold tokToRef; rw [hk]
        rw [htref] at href
        exact ⟨restCs, stR, hrel1, hdoc1, fun remTs hrem =>
          ⟨.nat (parseNatRange src tok.start tok.stop) :: remTs,
           tokenize_of_refScanNext_some href hrem, rfl⟩⟩
      · rw [ite_eq_right (fun hc => False.elim (hnat hc))] at hok; cases hok
  · have ⟨hf_nil, hf_cons⟩ := hn_fwd ts htok
    cases ts with
    | nil =>
      obtain ⟨eF, hn, _⟩ := hf_nil rfl
      refine ⟨fun _ _ _ h => (by cases h), fun eR herr => ?_⟩
      injection herr with he; subst he
      exact ⟨eF, by unfold parseNat; rw [hn],
        fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩
    | cons t rest =>
      obtain ⟨tok, st1, restCs, hn, htref, htwf, hrem, hrel1, hdoc1⟩ := hf_cons t rest rfl
      have htk := tokKind_of_tokToRef htwf htref
      cases t with
      | nat n =>
        have hn_eq : parseNatRange src tok.start tok.stop = n := by
          unfold tokToRef at htref; rw [htk] at htref; injection htref
        refine ⟨fun n' remTs stR' h => ?_, fun _ h => (by cases h)⟩
        injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
        subst h1; subst h2; subst h3
        exact ⟨st1, restCs,
          by unfold parseNat; rw [hn]; dsimp only; rw [htk, hn_eq]; rfl,
          hrel1, hrem, hdoc1⟩
      | _ =>
        have hnk : (tok.kind == .nat) = false := by rw [htk]; rfl
        refine ⟨fun _ _ _ h => (by cases h), fun eR herr => ?_⟩
        injection herr with he; subst he
        exact ⟨s!"expected nonnegative integer, got {tokRepr src tok}",
          by unfold parseNat; rw [hn]; dsimp only; rw [hnk]; rfl,
          fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩

theorem parseLiteral_sim {src : String} {len : Nat} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) :
    SimStep src len stF.docId cs stR
      (FunctionalSyntaxFast.parseLiteral src len stF)
      (fun ts => FunctionalSyntax.parseLiteral ts stR) := by
  have ⟨hn_ok, hn_fwd⟩ := nextTok_rel hrel
  refine ⟨fun lit stF' hok => ?_, fun ts htok => ?_⟩
  · unfold FunctionalSyntaxFast.parseLiteral at hok
    obtain ⟨⟨tok, st1⟩, hn, hok⟩ := except_bind_ok hok
    obtain ⟨restCs, href, _, hrel1, hdoc1⟩ := hn_ok tok st1 hn
    dsimp only at hok
    cases hk : tok.kind <;> rw [hk] at hok <;> dsimp only at hok
    all_goals try cases hok
    have htref : tokToRef src tok = .quotedStr (decodeStr src tok) := by
      unfold tokToRef; rw [hk]
    rw [htref] at href
    obtain ⟨⟨ptok?, st2⟩, hp, hok⟩ := except_bind_ok hok
    obtain ⟨hrel2, hdoc2, hp_none, hp_some⟩ := (peek_rel hrel1).1 ptok? st2 hp
    dsimp only at hok
    cases ptok? with
    | none =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      have hnone := hp_none rfl
      refine ⟨restCs, stR, hrel2, by rw [hdoc2, hdoc1], fun remTs hrem => ?_⟩
      have hrem_nil : remTs = [] := by
        have := tokenizeCharsGo_eq_nil_iff.mpr hnone
        rw [this] at hrem; injection hrem with h'; exact h'.symm
      subst hrem_nil
      exact ⟨[.quotedStr (decodeStr src tok)], tokenize_of_refScanNext_some href hrem, rfl⟩
    | some ptok =>
      obtain ⟨hpk2, restCs2, href2, _, htwf2⟩ := hp_some ptok rfl
      dsimp only at hok
      by_cases hc2 : (ptok.kind == .caret2) = true
      · rw [ite_eq_left hc2] at hok
        obtain ⟨⟨tok2, st3⟩, hn2, hok⟩ := except_bind_ok hok
        obtain ⟨restCs2', href2', _, hrel3, hdoc3⟩ := (nextTok_rel hrel2).1 tok2 st3 hn2
        have htok2 : tok2 = ptok := by
          unfold nextTok at hn2; rw [hpk2] at hn2
          injection hn2 with h'; injection h' with h1 _; exact h1.symm
        subst htok2
        have hpk_c2 : tokToRef src tok2 = .caret2 := by
          unfold tokToRef; rw [beq_iff_eq.mp hc2]
        rw [hpk_c2] at href2'
        obtain ⟨⟨dt, st4⟩, hi, hok⟩ := except_bind_ok hok
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        obtain ⟨remCs, stR', hrel4, hdoc4, hback⟩ := (parseIRI_sim hrel3).1 dt st4 hi
        refine ⟨remCs, stR', hrel4, by rw [hdoc4, hdoc3, hdoc2, hdoc1], fun remTs hrem => ?_⟩
        obtain ⟨ts3, htok3, hr3⟩ := hback remTs hrem
        have htok2 := tokenize_of_refScanNext_some href2' htok3
        have htok1 := tokenize_of_refScanNext_some href htok2
        exact ⟨.quotedStr (decodeStr src tok) :: .caret2 :: ts3, htok1,
          by simp [FunctionalSyntax.parseLiteral, bind, Except.bind, hr3]⟩
      · rw [ite_eq_right (fun hc => False.elim (hc2 hc))] at hok
        by_cases hlt : (ptok.kind == .langTag) = true
        · rw [ite_eq_left hlt] at hok
          obtain ⟨⟨tok2, st3⟩, hn2, hok⟩ := except_bind_ok hok
          obtain ⟨restCs2', href2', _, hrel3, hdoc3⟩ := (nextTok_rel hrel2).1 tok2 st3 hn2
          have htok2 : tok2 = ptok := by
            unfold nextTok at hn2; rw [hpk2] at hn2
            injection hn2 with h'; injection h' with h1 _; exact h1.symm
          subst htok2
          have hpk_lt : tokToRef src tok2 = .langTag (rawExtract src tok2.start tok2.stop) := by
            unfold tokToRef; rw [beq_iff_eq.mp hlt]
          rw [hpk_lt] at href2'
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, rfl⟩
          refine ⟨restCs2', stR, hrel3, by rw [hdoc3, hdoc2, hdoc1], fun remTs hrem => ?_⟩
          have htok2 := tokenize_of_refScanNext_some href2' hrem
          have htok1 := tokenize_of_refScanNext_some href htok2
          refine ⟨.quotedStr (decodeStr src tok) :: .langTag (rawExtract src tok2.start tok2.stop) :: remTs,
                  htok1, ?_⟩
          simp [FunctionalSyntax.parseLiteral, rdfPlainLiteralIRI, toString, String.append_assoc]
        · rw [ite_eq_right (fun hc => False.elim (hlt hc))] at hok
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, rfl⟩
          refine ⟨restCs, stR, hrel2, by rw [hdoc2, hdoc1], fun remTs hrem => ?_⟩
          cases remTs with
          | nil =>
            have hnone := tokenizeCharsGo_eq_nil_iff.mp hrem
            rw [href2] at hnone; cases hnone
          | cons t2 r2 =>
            obtain ⟨_, href_hd2, _⟩ := tokenizeCharsGo_eq_cons_iff.mp hrem
            rw [href2] at href_hd2
            injection href_hd2 with h'; injection h' with h''; injection h'' with ht2 _
            have hnc2 : t2 ≠ .caret2 := by
              intro h; rw [h] at ht2
              have htk := tokKind_of_tokToRef htwf2 ht2
              exact hc2 (by rw [htk]; rfl)
            have hnlt : ∀ tag, t2 ≠ .langTag tag := by
              intro tag h; rw [h] at ht2
              have htk := tokKind_of_tokToRef htwf2 ht2
              exact hlt (by rw [htk]; rfl)
            have htok1 := tokenize_of_refScanNext_some href hrem
            refine ⟨.quotedStr (decodeStr src tok) :: t2 :: r2, htok1, ?_⟩
            cases t2 with
            | caret2 => exact False.elim (hnc2 rfl)
            | langTag tag => exact False.elim (hnlt tag rfl)
            | _ => rfl
  · have ⟨hf_nil, hf_cons⟩ := hn_fwd ts htok
    cases ts with
    | nil =>
      obtain ⟨eF, hn, _⟩ := hf_nil rfl
      refine ⟨fun _ _ _ h => (by cases h), fun eR herr => ?_⟩
      simp only [FunctionalSyntax.parseLiteral] at herr
      injection herr with he; subst he
      exact ⟨eF, by unfold FunctionalSyntaxFast.parseLiteral; simp [bind, Except.bind, hn],
        fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩
    | cons t rest =>
      obtain ⟨tok, st1, restCs, hn, htref, htwf, hrem, hrel1, hdoc1⟩ := hf_cons t rest rfl
      have htk := tokKind_of_tokToRef htwf htref
      cases t with
      | quotedStr raw =>
        have hraw : decodeStr src tok = raw := by
          unfold tokToRef at htref; rw [htk] at htref; injection htref
        have ⟨hp_nil, hp_cons⟩ := (peek_rel hrel1).2 rest hrem
        cases rest with
        | nil =>
          obtain ⟨st2, hp, hrel2, hdoc2⟩ := hp_nil rfl
          refine ⟨fun lit remTs stR' h => ?_, fun _ h => (by cases h)⟩
          simp only [FunctionalSyntax.parseLiteral] at h
          injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
          subst h1; subst h2; subst h3
          exact ⟨st2, restCs,
            by unfold FunctionalSyntaxFast.parseLiteral
               simp [bind, Except.bind, pure, Except.pure, hn, htk, tokenToKind, hp, hraw, xsdStringIRI],
            hrel2, hrem, by rw [hdoc2, hdoc1]⟩
        | cons t2 rest2 =>
          obtain ⟨ptok, st2, restCs2, hp, htref2, _, _, htwf2, _, hrem2, hrel2, hdoc2⟩ := hp_cons t2 rest2 rfl
          have htk2 := tokKind_of_tokToRef htwf2 htref2
          cases t2 with
          | caret2 =>
            obtain ⟨tok2, st3, restCs2', hn2, _, _, hrem2', hrel3, hdoc3⟩ :=
              ((nextTok_rel hrel2).2 (.caret2 :: rest2) hrem).2 .caret2 rest2 rfl
            have ⟨hi_ok, hi_err⟩ := (parseIRI_sim hrel3).2 rest2 hrem2'
            constructor
            · intro lit remTs stR' h
              simp only [FunctionalSyntax.parseLiteral] at h
              obtain ⟨⟨dt, rem', stR1⟩, hiR, h⟩ := except_bind_ok h
              injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
              subst h1; subst h2; subst h3
              obtain ⟨st4, remCs, hiF, hrel4, hrem4, hdoc4⟩ := hi_ok dt rem' stR1 hiR
              exact ⟨st4, remCs,
                by unfold FunctionalSyntaxFast.parseLiteral
                   simp [bind, Except.bind, pure, Except.pure, hn, htk, tokenToKind, hp, htk2, hn2, hiF, hraw],
                hrel4, hrem4, by rw [hdoc4, hdoc3, hdoc2, hdoc1]⟩
            · intro eR herr
              simp only [FunctionalSyntax.parseLiteral] at herr
              cases hiR : FunctionalSyntax.parseIRI rest2 stR with
              | ok qr => simp [bind, Except.bind, hiR] at herr
              | error e1 =>
                simp only [bind, Except.bind, hiR, Except.error.injEq] at herr; subst herr
                obtain ⟨eF, hiF, himp⟩ := hi_err e1 hiR
                exact ⟨eF,
                  by unfold FunctionalSyntaxFast.parseLiteral
                     simp [bind, Except.bind, hn, htk, tokenToKind, hp, htk2, hn2, hiF],
                  himp⟩
          | langTag tag =>
            have htag : rawExtract src ptok.start ptok.stop = tag := by
              unfold tokToRef at htref2; rw [htk2] at htref2; injection htref2
            obtain ⟨tok2, st3, restCs2', hn2, _, _, hrem2', hrel3, hdoc3⟩ :=
              ((nextTok_rel hrel2).2 (.langTag tag :: rest2) hrem).2 (.langTag tag) rest2 rfl
            refine ⟨fun lit remTs stR' h => ?_, fun _ h => (by cases h)⟩
            simp only [FunctionalSyntax.parseLiteral] at h
            injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
            subst h1; subst h2; subst h3
            exact ⟨st3, restCs2',
              by unfold FunctionalSyntaxFast.parseLiteral
                 simp [bind, Except.bind, pure, Except.pure, hn, htk, tokenToKind, hp, htk2, hn2,
                       hraw, htag, rdfPlainLiteralIRI, toString, String.append_assoc],
              hrel3, hrem2', by rw [hdoc3, hdoc2, hdoc1]⟩
          | _ =>
            have hnc2 : (ptok.kind == .caret2) = false := by rw [htk2]; rfl
            have hnlt : (ptok.kind == .langTag) = false := by rw [htk2]; rfl
            refine ⟨fun lit remTs stR' h => ?_, fun _ h => (by cases h)⟩
            simp only [FunctionalSyntax.parseLiteral] at h
            injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
            subst h1; subst h2; subst h3
            exact ⟨st2, restCs,
              by unfold FunctionalSyntaxFast.parseLiteral
                 simp [bind, Except.bind, pure, Except.pure, hn, htk, tokenToKind, hp, hnc2, hnlt,
                       hraw, xsdStringIRI],
              hrel2, hrem, by rw [hdoc2, hdoc1]⟩
      | _ =>
        have herrF : ∃ eF, FunctionalSyntaxFast.parseLiteral src len stF = .error eF := by
          unfold FunctionalSyntaxFast.parseLiteral
          simp only [bind, Except.bind, hn]; rw [htk]; exact ⟨_, rfl⟩
        refine ⟨fun _ _ _ h => (by simp [FunctionalSyntax.parseLiteral] at h), fun eR herr => ?_⟩
        simp only [FunctionalSyntax.parseLiteral] at herr
        injection herr with he; subst he
        obtain ⟨eF, hf⟩ := herrF
        exact ⟨eF, hf, fun h => by
          exfalso
          exact ne_iriExpansionError_of_prefix (p := "expected string literal, got ")
            ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h)⟩

theorem parseObjProp_sim {src : String} {len : Nat} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) :
    SimStep src len stF.docId cs stR
      (FunctionalSyntaxFast.parseObjProp src len stF)
      (fun ts => FunctionalSyntax.parseObjProp ts stR) := by
  have ⟨hp_ok, hp_fwd⟩ := peek_rel hrel
  refine ⟨fun r stF' hok => ?_, fun ts htok => ?_⟩
  · unfold FunctionalSyntaxFast.parseObjProp at hok
    obtain ⟨⟨tok?, st1⟩, hp, hok⟩ := except_bind_ok hok
    obtain ⟨hrel1, hdoc1, hp_none, hp_some⟩ := hp_ok tok? st1 hp
    cases tok? with
    | none =>
      dsimp only at hok
      obtain ⟨⟨iri, st2⟩, hi, hok⟩ := except_bind_ok hok
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      obtain ⟨remCs, stR', hrel2, hdoc2, hback⟩ := (parseIRI_sim hrel1).1 iri st2 hi
      refine ⟨remCs, stR', hrel2, by rw [hdoc2, hdoc1], fun remTs hrem => ?_⟩
      obtain ⟨ts0, htok0, hr0⟩ := hback remTs hrem
      have hnil := tokenizeCharsGo_eq_nil_iff.mpr (hp_none rfl)
      rw [hnil] at htok0; injection htok0 with h'; subst h'
      simp [FunctionalSyntax.parseIRI] at hr0
    | some tok =>
      obtain ⟨hpk1, restCs1, href1, _, htwf1⟩ := hp_some tok rfl
      dsimp only at hok
      by_cases hinv : (tok.kw == .kwObjectInverseOf) = true
      · rw [ite_eq_left hinv] at hok
        have hkw := (tok_kw_eq_iff htwf1 .kwObjectInverseOf "ObjectInverseOf" rfl).mp hinv
        rw [hkw] at href1
        obtain ⟨⟨tok', st2⟩, hn, hok⟩ := except_bind_ok hok
        obtain ⟨restCs1', href1', _, hrel2, hdoc2⟩ := (nextTok_rel hrel1).1 tok' st2 hn
        have htok' : tok' = tok := by
          unfold nextTok at hn; rw [hpk1] at hn
          injection hn with h'; injection h' with h1 _; exact h1.symm
        subst htok'
        rw [hkw] at href1'
        obtain ⟨⟨_, st3⟩, hlp, hok⟩ := except_bind_ok hok
        obtain ⟨cs3, stR3, hrel3, hdoc3, hback3⟩ := (expectLParen_sim hrel2).1 () st3 hlp
        obtain ⟨⟨iri, st4⟩, hi, hok⟩ := except_bind_ok hok
        obtain ⟨cs4, stR4, hrel4, hdoc4, hback4⟩ := (parseIRI_sim hrel3).1 iri st4 hi
        obtain ⟨⟨_, st5⟩, hrp, hok⟩ := except_bind_ok hok
        obtain ⟨cs5, stR5, hrel5, hdoc5, hback5⟩ :=
          (expectRParen_sim (ctx := "ObjectInverseOf") hrel4).1 () st5 hrp
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        refine ⟨cs5, stR5, hrel5, by rw [hdoc5, hdoc4, hdoc3, hdoc2, hdoc1], fun remTs hrem => ?_⟩
        obtain ⟨ts4, htok4, hr5⟩ := hback5 remTs hrem
        obtain ⟨ts3, htok3, hr4⟩ := hback4 ts4 htok4
        obtain ⟨ts2, htok2, hr3⟩ := hback3 ts3 htok3
        cases ts2 with
        | nil => cases hr3
        | cons t2 r2 =>
          cases t2 with
          | lparen =>
            injection hr3 with h'; injection h' with _ h''; injection h'' with h2 h3
            subst h2; subst h3
            cases ts4 with
            | nil => simp [expectRParenTok] at hr5
            | cons t4 r4 =>
              cases t4 with
              | rparen =>
                simp only [expectRParenTok, Except.ok.injEq, Prod.mk.injEq] at hr5
                rcases hr5 with ⟨_, rfl, rfl⟩
                exact ⟨.keyword "ObjectInverseOf" :: .lparen :: r2,
                  tokenize_of_refScanNext_some href1' htok2,
                  by simp [FunctionalSyntax.parseObjProp, bind, Except.bind, hr4]⟩
              | _ => simp [expectRParenTok] at hr5
          | _ => cases hr3
      · rw [ite_eq_right (fun hc => False.elim (hinv hc))] at hok
        obtain ⟨⟨iri, st2⟩, hi, hok⟩ := except_bind_ok hok
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        obtain ⟨remCs, stR', hrel2, hdoc2, hback⟩ := (parseIRI_sim hrel1).1 iri st2 hi
        refine ⟨remCs, stR', hrel2, by rw [hdoc2, hdoc1], fun remTs hrem => ?_⟩
        obtain ⟨ts0, htok0, hr0⟩ := hback remTs hrem
        have hne : tokToRef src tok ≠ .keyword "ObjectInverseOf" :=
          fun h => hinv ((tok_kw_eq_iff htwf1 .kwObjectInverseOf "ObjectInverseOf" rfl).mpr h)
        cases ts0 with
        | nil => simp [FunctionalSyntax.parseIRI] at hr0
        | cons t0 r0 =>
          obtain ⟨_, href_hd, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok0
          rw [href1] at href_hd
          injection href_hd with h'; injection h' with h''; injection h'' with ht0 _
          subst ht0
          cases htr : tokToRef src tok with
          | keyword _ =>
            rw [htr] at hr0; simp [FunctionalSyntax.parseIRI] at hr0
          | _ =>
            rw [htr] at hr0 htok0
            exact ⟨_, htok0, by simp [FunctionalSyntax.parseObjProp, bind, Except.bind, hr0]⟩
  · have ⟨hf_nil, hf_cons⟩ := hp_fwd ts htok
    cases ts with
    | nil =>
      obtain ⟨st1, hp, hrel1, hdoc1⟩ := hf_nil rfl
      have ⟨hok_i, herr_i⟩ := (simStep_map ObjectProperty.named (parseIRI_sim hrel1)).2 [] htok
      have hEqF : FunctionalSyntaxFast.parseObjProp src len stF =
          (FunctionalSyntaxFast.parseIRI src len st1 >>= fun (r, st) => .ok (.named r, st)) := by
        unfold FunctionalSyntaxFast.parseObjProp; simp [bind, Except.bind, pure, Except.pure, hp]
      rw [hEqF]
      exact ⟨fun r remTs stR' h => by
        obtain ⟨stF', remCs, hf, hrel', hrem', hdoc'⟩ := hok_i r remTs stR' h
        exact ⟨stF', remCs, hf, hrel', hrem', by rw [hdoc', hdoc1]⟩, herr_i⟩
    | cons t rest =>
      obtain ⟨tok, st1, restCs, hp, htref, hpk1, _, htwf1, hrest1, hrem1, hrel1, hdoc1⟩ :=
        hf_cons t rest rfl
      by_cases hkw : t = .keyword "ObjectInverseOf"
      · subst hkw
        have hinv : (tok.kw == .kwObjectInverseOf) = true :=
          (tok_kw_eq_iff htwf1 .kwObjectInverseOf "ObjectInverseOf" rfl).mpr htref
        obtain ⟨tok', st2, restCs', hn, _, _, hrem2, hrel2, hdoc2⟩ :=
          ((nextTok_rel hrel1).2 (.keyword "ObjectInverseOf" :: rest) htok).2
            (.keyword "ObjectInverseOf") rest rfl
        have hEqF : FunctionalSyntaxFast.parseObjProp src len stF =
            (expectLParen src len st2 >>= fun ((), st3) =>
             FunctionalSyntaxFast.parseIRI src len st3 >>= fun (r, st4) =>
             expectRParen src len st4 >>= fun ((), st5) => .ok (ObjectProperty.inverse r, st5)) := by
          unfold FunctionalSyntaxFast.parseObjProp
          simp only [bind, Except.bind, pure, Except.pure, hp, hinv, ↓reduceIte, hn]
        have hchain : SimStep src len st2.docId restCs' stR
            (expectLParen src len st2 >>= fun ((), st3) =>
             FunctionalSyntaxFast.parseIRI src len st3 >>= fun (r, st4) =>
             expectRParen src len st4 >>= fun ((), st5) => .ok (ObjectProperty.inverse r, st5))
            (fun ts' =>
             (match ts' with | .lparen :: r' => .ok ((), r', stR) | _ => .error "expected '('") >>=
               fun ((), r1, st1') =>
               FunctionalSyntax.parseIRI r1 st1' >>= fun (r, r2, st2') =>
               (match expectRParenTok "ObjectInverseOf" r2 with
                | .error e => .error e
                | .ok r3 => .ok ((), r3, st2')) >>= fun ((), r3, st3') =>
               .ok (ObjectProperty.inverse r, r3, st3')) :=
          simStep_bind (expectLParen_sim hrel2) fun _ st3 cs3 stR3 hrel3 hdoc3 =>
          simStep_bind (by rw [← hdoc3]; exact parseIRI_sim hrel3) fun r st4 cs4 stR4 hrel4 hdoc4 =>
          simStep_bind (by rw [← hdoc4]; exact expectRParen_sim (ctx := "ObjectInverseOf") hrel4)
            fun _ st5 cs5 stR5 hrel5 hdoc5 => by
              rw [← hdoc5]; exact simStep_pure hrel5 (ObjectProperty.inverse r)
        have ⟨hok_c, herr_c⟩ := hchain.2 rest hrem2
        rw [hEqF]
        cases rest with
        | nil =>
          obtain ⟨eF, hf, _⟩ := herr_c "expected '('" rfl
          refine ⟨fun _ _ _ h => (by simp [FunctionalSyntax.parseObjProp] at h), fun eR herr => ?_⟩
          simp only [FunctionalSyntax.parseObjProp] at herr
          injection herr with he; subst he
          exact ⟨eF, hf, fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩
        | cons t1 r1 =>
          cases t1 with
          | lparen =>
            have hEqR : FunctionalSyntax.parseObjProp (.keyword "ObjectInverseOf" :: .lparen :: r1) stR =
                ((match Token.lparen :: r1 with
                  | .lparen :: r' => .ok ((), r', stR) | _ => .error "expected '('") >>=
                  fun ((), r1', st1') =>
                  FunctionalSyntax.parseIRI r1' st1' >>= fun (r, r2, st2') =>
                  (match expectRParenTok "ObjectInverseOf" r2 with
                   | .error e => .error e
                   | .ok r3 => .ok ((), r3, st2')) >>= fun ((), r3, st3') =>
                  .ok (ObjectProperty.inverse r, r3, st3')) := by
              simp only [FunctionalSyntax.parseObjProp, bind, Except.bind]
              cases FunctionalSyntax.parseIRI r1 stR with
              | error _ => rfl
              | ok pr =>
                rcases pr with ⟨iri, rem1, st1'⟩
                cases rem1 with
                | nil => rfl
                | cons t2 r2 => cases t2 <;> rfl
            dsimp only; rw [hEqR]
            exact ⟨fun r remTs stR' h => by
              obtain ⟨stF', remCs, hf, hrel', hrem', hdoc'⟩ := hok_c r remTs stR' h
              exact ⟨stF', remCs, hf, hrel', hrem', by rw [hdoc', hdoc2, hdoc1]⟩, herr_c⟩
          | _ =>
            obtain ⟨eF, hf, _⟩ := herr_c "expected '('" rfl
            refine ⟨fun _ _ _ h => (by simp [FunctionalSyntax.parseObjProp] at h), fun eR herr => ?_⟩
            simp only [FunctionalSyntax.parseObjProp] at herr
            injection herr with he; subst he
            exact ⟨eF, hf, fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩
      · have hinvf : (tok.kw == .kwObjectInverseOf) = false :=
          Bool.eq_false_iff.mpr fun h =>
            hkw (htref.symm.trans ((tok_kw_eq_iff htwf1 .kwObjectInverseOf "ObjectInverseOf" rfl).mp h))
        have hEqF : FunctionalSyntaxFast.parseObjProp src len stF =
            (FunctionalSyntaxFast.parseIRI src len st1 >>= fun (r, st) => .ok (.named r, st)) := by
          unfold FunctionalSyntaxFast.parseObjProp
          simp [bind, Except.bind, pure, Except.pure, hp, hinvf]
        have hEqR : FunctionalSyntax.parseObjProp (t :: rest) stR =
            (FunctionalSyntax.parseIRI (t :: rest) stR >>= fun (r, rem, st) => .ok (.named r, rem, st)) := by
          cases t with
          | keyword k =>
            have hne : k ≠ "ObjectInverseOf" := fun h => hkw (by subst h; rfl)
            cases rest with
            | nil => simp [FunctionalSyntax.parseObjProp, hne]
            | cons t1 r1 =>
              cases t1 <;> simp [FunctionalSyntax.parseObjProp, hne]
          | _ => rfl
        dsimp only; rw [hEqF, hEqR]
        have ⟨hok_m, herr_m⟩ := (simStep_map ObjectProperty.named (parseIRI_sim hrel1)).2 (t :: rest) htok
        exact ⟨fun r remTs stR' h => by
          obtain ⟨stF', remCs, hf, hrel', hrem', hdoc'⟩ := hok_m r remTs stR' h
          exact ⟨stF', remCs, hf, hrel', hrem', by rw [hdoc', hdoc1]⟩, herr_m⟩

/-! ### 5. Annotations (`skipBalanced`, `skipAnnotations`) and Generic List Combinators -/

private theorem succ_beq_zero (d : Nat) : (d + 1 == 0) = false := rfl

private theorem skipBalancedGo_sim {src : String} {len : Nat} :
    ∀ {n depth : Nat} {stF : ParseState} {cs : List Char} {stR : ExpandState}
      (hrel : StreamStateRel src len stF cs stR),
      len - stF.pos ≤ n →
      SimStep src len stF.docId cs stR
        (skipBalancedGo src len (depth + 1) stF hrel.peekValid)
        (fun ts => match skipBalancedLoop depth ts with
          | .ok (.rparen :: rem) => .ok ((), rem, stR)
          | _ => .error "unterminated Annotation(...)") := by
  intro n; induction n with
  | zero =>
    intro depth stF cs stR hrel hle
    have ⟨hn_ok, hn_fwd⟩ := nextTok_rel hrel
    have hnone_ok : ∀ tok st1, nextTok src len stF ≠ .ok (tok, st1) := fun tok st1 h => by
      have hlt := nextTok_pos_lt hrel.peekValid h; omega
    refine ⟨fun u stF' hok => ?_, fun ts htok => ?_⟩
    · rw [skipBalancedGo] at hok
      simp only [succ_beq_zero, Bool.false_eq_true, ↓reduceIte] at hok
      split at hok
      · cases hok
      · rename_i tok st1 hn; exact False.elim (hnone_ok tok st1 hn)
    · have ⟨hf_nil, hf_cons⟩ := hn_fwd ts htok
      cases ts with
      | nil =>
        obtain ⟨eF, hn, _⟩ := hf_nil rfl
        refine ⟨fun _ _ _ h => (by simp [skipBalancedLoop] at h), fun eR herr => ?_⟩
        simp only [skipBalancedLoop] at herr
        injection herr with he; subst he
        have herrF : skipBalancedGo src len (depth + 1) stF hrel.peekValid = .error eF := by
          rw [skipBalancedGo]; simp only [succ_beq_zero, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i e' he'; rw [hn] at he'; injection he' with h; subst h; rfl
          · rename_i _ _ h'; rw [hn] at h'; cases h'
        exact ⟨eF, herrF, fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩
      | cons t rest =>
        obtain ⟨tok, st1, _, hn, _⟩ := hf_cons t rest rfl
        exact False.elim (hnone_ok tok st1 hn)
  | succ n ih =>
    intro depth stF cs stR hrel hle
    have ⟨hn_ok, hn_fwd⟩ := nextTok_rel hrel
    refine ⟨fun u stF' hok => ?_, fun ts htok => ?_⟩
    · rw [skipBalancedGo] at hok
      simp only [succ_beq_zero, Bool.false_eq_true, ↓reduceIte] at hok
      split at hok
      · cases hok
      · rename_i tok st1 hn
        obtain ⟨restCs, href, htwf, hrel1, hdoc1⟩ := hn_ok tok st1 hn
        have hlt1 := nextTok_pos_lt hrel.peekValid hn
        cases hk : tok.kind with
        | lparen =>
          simp only [hk, beq_self_eq_true, ↓reduceIte] at hok
          have htref : tokToRef src tok = .lparen := by unfold tokToRef; rw [hk]
          rw [htref] at href
          obtain ⟨remCs, stR', hrel', hdoc', hback⟩ :=
            (ih (depth := depth + 1) hrel1 (by omega)).1 u stF' hok
          refine ⟨remCs, stR', hrel', by rw [hdoc', hdoc1], fun remTs hrem => ?_⟩
          obtain ⟨ts1, htok1, hr1⟩ := hback remTs hrem
          exact ⟨.lparen :: ts1, tokenize_of_refScanNext_some href htok1, by
            simpa [skipBalancedLoop] using hr1⟩
        | rparen =>
          simp only [hk, show (TokKind.rparen == .lparen) = false by decide,
                     beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
          have htref : tokToRef src tok = .rparen := by unfold tokToRef; rw [hk]
          rw [htref] at href
          cases depth with
          | zero =>
            rw [skipBalancedGo] at hok
            simp only [Nat.add_sub_cancel, beq_self_eq_true, ↓reduceIte,
                       Except.ok.injEq, Prod.mk.injEq] at hok
            cases u
            rcases hok with ⟨_, rfl⟩
            exact ⟨restCs, stR, hrel1, hdoc1, fun remTs hrem =>
              ⟨.rparen :: remTs, tokenize_of_refScanNext_some href hrem,
               by simp [skipBalancedLoop]⟩⟩
          | succ d' =>
            have hsub : d' + 1 + 1 - 1 = d' + 1 := by omega
            simp only [hsub] at hok
            obtain ⟨remCs, stR', hrel', hdoc', hback⟩ :=
              (ih (depth := d') hrel1 (by omega)).1 u stF' hok
            refine ⟨remCs, stR', hrel', by rw [hdoc', hdoc1], fun remTs hrem => ?_⟩
            obtain ⟨ts1, htok1, hr1⟩ := hback remTs hrem
            exact ⟨.rparen :: ts1, tokenize_of_refScanNext_some href htok1, by
              simpa [skipBalancedLoop] using hr1⟩
        | _ =>
          have hnlp : (tok.kind == .lparen) = false := by rw [hk]; rfl
          have hnrp : (tok.kind == .rparen) = false := by rw [hk]; rfl
          simp only [hnlp, hnrp, Bool.false_eq_true, ↓reduceIte] at hok
          have hnotpr : tokToRef src tok ≠ .lparen ∧ tokToRef src tok ≠ .rparen :=
            ⟨(fun h => by have := tokKind_of_tokToRef htwf h; rw [hk] at this; cases this),
             (fun h => by have := tokKind_of_tokToRef htwf h; rw [hk] at this; cases this)⟩
          obtain ⟨remCs, stR', hrel', hdoc', hback⟩ :=
            (ih (depth := depth) hrel1 (by omega)).1 u stF' hok
          refine ⟨remCs, stR', hrel', by rw [hdoc', hdoc1], fun remTs hrem => ?_⟩
          obtain ⟨ts1, htok1, hr1⟩ := hback remTs hrem
          refine ⟨tokToRef src tok :: ts1, tokenize_of_refScanNext_some href htok1, ?_⟩
          cases htr : tokToRef src tok with
          | lparen => exact False.elim (hnotpr.1 htr)
          | rparen => exact False.elim (hnotpr.2 htr)
          | _ => simpa [skipBalancedLoop] using hr1
    · have ⟨hf_nil, hf_cons⟩ := hn_fwd ts htok
      cases ts with
      | nil =>
        obtain ⟨eF, hn, _⟩ := hf_nil rfl
        refine ⟨fun _ _ _ h => (by simp [skipBalancedLoop] at h), fun eR herr => ?_⟩
        simp only [skipBalancedLoop] at herr
        injection herr with he; subst he
        have herrF : skipBalancedGo src len (depth + 1) stF hrel.peekValid = .error eF := by
          rw [skipBalancedGo]; simp only [succ_beq_zero, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i e' he'; rw [hn] at he'; injection he' with h; subst h; rfl
          · rename_i _ _ h'; rw [hn] at h'; cases h'
        exact ⟨eF, herrF, fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩
      | cons t rest =>
        obtain ⟨tok, st1, restCs, hn, htref, htwf, hrem, hrel1, hdoc1⟩ := hf_cons t rest rfl
        have htk := tokKind_of_tokToRef htwf htref
        have hlt1 := nextTok_pos_lt hrel.peekValid hn
        have hstep : skipBalancedGo src len (depth + 1) stF hrel.peekValid =
            skipBalancedGo src len
              (if tok.kind == .lparen then depth + 1 + 1
               else if tok.kind == .rparen then depth + 1 - 1
               else depth + 1) st1 hrel1.peekValid := by
          conv => lhs; rw [skipBalancedGo]
          simp only [succ_beq_zero, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i tok' st1' h'
            rw [hn] at h'; injection h' with h''; injection h'' with ht1 hs1
            subst ht1; subst hs1; rfl
        rw [hstep]
        cases t with
        | lparen =>
          simp only [htk, tokenToKind, beq_self_eq_true, ↓reduceIte, skipBalancedLoop]
          have ⟨hok', herr'⟩ := (ih (depth := depth + 1) hrel1 (by omega)).2 rest hrem
          exact ⟨fun u remTs stR' h => by
            obtain ⟨stF', remCs, hf, hrel', hrem', hdoc'⟩ := hok' u remTs stR' h
            exact ⟨stF', remCs, hf, hrel', hrem', by rw [hdoc', hdoc1]⟩, herr'⟩
        | rparen =>
          simp only [htk, tokenToKind, show (TokKind.rparen == .lparen) = false by decide,
                     beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          cases depth with
          | zero =>
            rw [skipBalancedGo]
            simp only [Nat.add_sub_cancel, beq_self_eq_true, ↓reduceIte, skipBalancedLoop]
            refine ⟨fun u remTs stR' h => ?_, fun _ h => (by cases h)⟩
            injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
            subst h1; subst h2; subst h3
            exact ⟨st1, restCs, rfl, hrel1, hrem, hdoc1⟩
          | succ d' =>
            simp only [show d' + 1 + 1 - 1 = d' + 1 by omega, skipBalancedLoop,
                       succ_beq_zero, Bool.false_eq_true, ↓reduceIte]
            have ⟨hok', herr'⟩ := (ih (depth := d') hrel1 (by omega)).2 rest hrem
            exact ⟨fun u remTs stR' h => by
              obtain ⟨stF', remCs, hf, hrel', hrem', hdoc'⟩ := hok' u remTs stR' h
              exact ⟨stF', remCs, hf, hrel', hrem', by rw [hdoc', hdoc1]⟩, herr'⟩
        | _ =>
          have hnlp : (tok.kind == .lparen) = false := by rw [htk]; rfl
          have hnrp : (tok.kind == .rparen) = false := by rw [htk]; rfl
          simp only [hnlp, hnrp, Bool.false_eq_true, ↓reduceIte, skipBalancedLoop]
          have ⟨hok', herr'⟩ := (ih (depth := depth) hrel1 (by omega)).2 rest hrem
          exact ⟨fun u remTs stR' h => by
            obtain ⟨stF', remCs, hf, hrel', hrem', hdoc'⟩ := hok' u remTs stR' h
            exact ⟨stF', remCs, hf, hrel', hrem', by rw [hdoc', hdoc1]⟩, herr'⟩

theorem skipBalanced_sim {src : String} {len : Nat} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) :
    SimStep src len stF.docId cs stR
      (FunctionalSyntaxFast.skipBalanced src len stF hrel.peekValid)
      (fun ts => match FunctionalSyntax.skipBalanced ts with
        | .error e => .error e
        | .ok rem => .ok ((), rem, stR)) := by
  refine ⟨fun u stF' hok => ?_, fun ts htok => ?_⟩
  · unfold FunctionalSyntaxFast.skipBalanced at hok
    split at hok; · cases hok
    rename_i st1 hlp
    obtain ⟨cs1, stR1, hrel1, hdoc1, hback1⟩ := (expectLParen_sim hrel).1 () st1 hlp
    obtain ⟨cs2, stR2, hrel2, hdoc2, hback2⟩ :=
      (skipBalancedGo_sim (depth := 0) hrel1 (Nat.le_refl _)).1 u stF' hok
    refine ⟨cs2, stR2, hrel2, by rw [hdoc2, hdoc1], fun remTs hrem => ?_⟩
    obtain ⟨ts1, htok1, hr2⟩ := hback2 remTs hrem
    obtain ⟨ts0, htok0, hr1⟩ := hback1 ts1 htok1
    cases ts0 with
    | nil => cases hr1
    | cons t0 r0 =>
      cases t0 with
      | lparen =>
        injection hr1 with h'; injection h' with _ h''; injection h'' with h2 h3
        subst h2; subst h3
        refine ⟨.lparen :: r0, htok0, ?_⟩
        dsimp only at hr2
        unfold FunctionalSyntax.skipBalanced
        cases hs : skipBalancedLoop 0 r0 with
        | error _ => rw [hs] at hr2; cases hr2
        | ok r =>
          rw [hs] at hr2
          cases r with
          | nil => cases hr2
          | cons tr rr =>
            cases tr with
            | rparen => simpa [hs] using hr2
            | _ => cases hr2
      | _ => cases hr1
  · cases ts with
    | nil =>
      obtain ⟨eF, hlp, _⟩ := ((expectLParen_sim hrel).2 [] htok).2 "expected '('" rfl
      refine ⟨fun _ _ _ h => (by simp [FunctionalSyntax.skipBalanced] at h), fun eR herr => ?_⟩
      simp only [FunctionalSyntax.skipBalanced] at herr
      injection herr with he; subst he
      have herrF : FunctionalSyntaxFast.skipBalanced src len stF hrel.peekValid = .error eF := by
        unfold FunctionalSyntaxFast.skipBalanced
        split
        · rename_i e' he'; rw [hlp] at he'; exact he'.symm
        · rename_i _ h'; rw [hlp] at h'; cases h'
      exact ⟨eF, herrF, fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩
    | cons t rest =>
      cases t with
      | lparen =>
        obtain ⟨st1, cs1, hlp, hrel1, hrem1, hdoc1⟩ :=
          ((expectLParen_sim hrel).2 (.lparen :: rest) htok).1 () rest stR rfl
        have ⟨hok2, herr2⟩ := (skipBalancedGo_sim (depth := 0) hrel1 (Nat.le_refl _)).2 rest hrem1
        have hEqF : FunctionalSyntaxFast.skipBalanced src len stF hrel.peekValid =
            skipBalancedGo src len 1 st1 hrel1.peekValid := by
          unfold FunctionalSyntaxFast.skipBalanced
          split
          · rename_i _ h'; rw [hlp] at h'; cases h'
          · rename_i st1' h'
            rw [hlp] at h'; injection h' with h''; injection h'' with _ hs1; subst hs1; rfl
        rw [hEqF]
        simp only [FunctionalSyntax.skipBalanced]
        cases hs : skipBalancedLoop 0 rest with
        | error e1 =>
          obtain ⟨eF, hf, _⟩ := herr2 "unterminated Annotation(...)" (by simp [hs])
          exact ⟨fun _ _ _ h => (by cases h), fun eR herr => by
            injection herr with he; subst he
            exact ⟨eF, hf, fun h => by
              have hne : e1 ≠ iriExpansionError := by
                have : ∀ d ts' e, skipBalancedLoop d ts' = .error e → e = "unterminated Annotation(...)" := by
                  intro d ts'; induction ts' generalizing d with
                  | nil => intro e h'; simp [skipBalancedLoop] at h'; exact h'.symm
                  | cons c tl ih' =>
                    intro e h'; cases c <;> simp only [skipBalancedLoop] at h'
                    · exact ih' (d + 1) e h'
                    · split at h'; · cases h'
                      · exact ih' (d - 1) e h'
                    all_goals exact ih' d e h'
                rw [this 0 rest e1 hs]; exact ne_iriExpansionError_of_char0 (by decide)
              exact False.elim (hne h)⟩⟩
        | ok r =>
          cases r with
          | nil =>
            obtain ⟨eF, hf, _⟩ := herr2 "unterminated Annotation(...)" (by simp [hs])
            exact ⟨fun _ _ _ h => (by cases h), fun eR herr => by
              injection herr with he; subst he
              exact ⟨eF, hf, fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩⟩
          | cons tr rr =>
            cases tr with
            | rparen =>
              refine ⟨fun u remTs stR' h => ?_, fun _ h => (by cases h)⟩
              obtain ⟨stF', remCs, hf, hrel', hrem', hdoc'⟩ := hok2 u remTs stR' (by simpa [hs] using h)
              exact ⟨stF', remCs, hf, hrel', hrem', by rw [hdoc', hdoc1]⟩
            | _ =>
              obtain ⟨eF, hf, _⟩ := herr2 "unterminated Annotation(...)" (by simp [hs])
              exact ⟨fun _ _ _ h => (by cases h), fun eR herr => by
                injection herr with he; subst he
                exact ⟨eF, hf, fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩⟩
      | _ =>
        obtain ⟨eF, hlp, _⟩ := ((expectLParen_sim hrel).2 (_ :: rest) htok).2 "expected '('" rfl
        refine ⟨fun _ _ _ h => (by simp [FunctionalSyntax.skipBalanced] at h), fun eR herr => ?_⟩
        simp only [FunctionalSyntax.skipBalanced] at herr
        injection herr with he; subst he
        have herrF : FunctionalSyntaxFast.skipBalanced src len stF hrel.peekValid = .error eF := by
          unfold FunctionalSyntaxFast.skipBalanced
          split
          · rename_i e' he'; rw [hlp] at he'; exact he'.symm
          · rename_i _ h'; rw [hlp] at h'; cases h'
        exact ⟨eF, herrF, fun h => by
          exfalso
          exact ne_iriExpansionError_of_prefix (p := "expected '(' after Annotation, got ")
            ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h)⟩

private theorem ref_skipAnnotations_nil :
    FunctionalSyntax.skipAnnotations [] = .ok [] := by
  rw [FunctionalSyntax.skipAnnotations.eq_def]

private theorem ref_skipAnnotations_ann (rest : List Token) :
    FunctionalSyntax.skipAnnotations (.keyword "Annotation" :: rest) =
      match FunctionalSyntax.skipBalanced rest with
      | .error e => .error e
      | .ok rem => FunctionalSyntax.skipAnnotations rem := by
  rw [FunctionalSyntax.skipAnnotations.eq_def]
  split
  · rename_i rest' h; injection h with _ hr; subst hr
    split
    · rename_i e hs; conv => rhs; rw [hs]
    · rename_i rem hs; conv => rhs; rw [hs]
  · rename_i hne; exact False.elim (hne rest rfl)

private theorem ref_skipAnnotations_other {t : Token} (h : t ≠ .keyword "Annotation")
    (rest : List Token) :
    FunctionalSyntax.skipAnnotations (t :: rest) = .ok (t :: rest) := by
  rw [FunctionalSyntax.skipAnnotations.eq_def]; dsimp only
  cases t with
  | keyword k =>
    have hnk : k ≠ "Annotation" := fun hk => h (by rw [hk])
    simp [hnk]
  | _ => rfl

private theorem skipAnnotationsLoop_sim {src : String} {len : Nat} :
    ∀ {n : Nat} {stF : ParseState} {cs : List Char} {stR : ExpandState}
      (hrel : StreamStateRel src len stF cs stR),
      len - stF.pos ≤ n →
      SimStep src len stF.docId cs stR
        (skipAnnotationsLoop src len stF hrel.peekValid)
        (fun ts => match FunctionalSyntax.skipAnnotations ts with
          | .error e => .error e
          | .ok rem => .ok ((), rem, stR)) := by
  intro n; induction n with
  | zero =>
    intro stF cs stR hrel hle
    have ⟨hp_ok, hp_fwd⟩ := peek_rel hrel
    refine ⟨fun u stF' hok => ?_, fun ts htok => ?_⟩
    · rw [skipAnnotationsLoop] at hok
      split at hok; · cases hok
      · rename_i tok st1 hp
        obtain ⟨hrel1, _, _, hp_some⟩ := hp_ok (some tok) st1 hp
        obtain ⟨hpk1, _, _, _, _⟩ := hp_some tok rfl
        have hlt := hrel1.peekValid tok hpk1
        have hpeq := peek_pos_eq hp
        omega
      · rename_i st1 hp
        injection hok with h'; injection h' with h1 h2; subst h1; subst h2
        obtain ⟨hrel1, hdoc1, hp_none, _⟩ := hp_ok none st1 hp
        have hnil := tokenizeCharsGo_eq_nil_iff.mpr (hp_none rfl)
        exact ⟨cs, stR, hrel1, hdoc1, fun remTs hrem => by
          rw [hnil] at hrem; injection hrem with h'; subst h'
          exact ⟨[], hnil, by simp [ref_skipAnnotations_nil]⟩⟩
    · have ⟨hf_nil, hf_cons⟩ := hp_fwd ts htok
      cases ts with
      | nil =>
        obtain ⟨st1, hp, hrel1, hdoc1⟩ := hf_nil rfl
        have hEqF : skipAnnotationsLoop src len stF hrel.peekValid = .ok ((), st1) := by
          rw [skipAnnotationsLoop]
          split
          · rename_i _ h'; rw [hp] at h'; cases h'
          · rename_i _ _ h'; rw [hp] at h'; cases h'
          · rename_i st1' h'; rw [hp] at h'; injection h' with h''; injection h'' with _ hs; subst hs; rfl
        rw [hEqF]; dsimp only; rw [ref_skipAnnotations_nil]
        refine ⟨fun u remTs stR' h => ?_, fun _ h => (by cases h)⟩
        injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
        subst h1; subst h2; subst h3
        exact ⟨st1, cs, rfl, hrel1, htok, hdoc1⟩
      | cons t rest =>
        obtain ⟨tok, st1, _, hp, _, hpk1, _, _, _, _, hrel1, _⟩ := hf_cons t rest rfl
        have hlt := hrel1.peekValid tok hpk1
        have hpeq := peek_pos_eq hp
        omega
  | succ n ih =>
    intro stF cs stR hrel hle
    have ⟨hp_ok, hp_fwd⟩ := peek_rel hrel
    refine ⟨fun u stF' hok => ?_, fun ts htok => ?_⟩
    · rw [skipAnnotationsLoop] at hok
      split at hok; · cases hok
      · rename_i tok st1 hp
        obtain ⟨hrel1, hdoc1, _, hp_some⟩ := hp_ok (some tok) st1 hp
        obtain ⟨hpk1, restCs1, href1, _, htwf1⟩ := hp_some tok rfl
        have hpeq := peek_pos_eq hp
        by_cases ha : (tok.kw == .kwAnnotation) = true
        · rw [ite_eq_left ha] at hok
          have hkw := (tok_kw_eq_iff htwf1 .kwAnnotation "Annotation" rfl).mp ha
          split at hok; · cases hok
          rename_i tok' st2 hn
          obtain ⟨restCs1', href1', _, hrel2, hdoc2⟩ := (nextTok_rel hrel1).1 tok' st2 hn
          have htok' : tok' = tok := by
            unfold nextTok at hn; rw [hpk1] at hn
            injection hn with h'; injection h' with h1 _; exact h1.symm
          subst htok'; rw [hkw] at href1'
          have hlt2 := nextTok_pos_lt hrel1.peekValid hn
          dsimp only at hok
          split at hok; · cases hok
          rename_i st3 hb
          obtain ⟨cs3, stR3, hrel3, hdoc3, hback3⟩ := (skipBalanced_sim hrel2).1 () st3 hb
          have hlt3 := skipBalanced_pos_lt hrel2.peekValid hb
          obtain ⟨cs4, stR4, hrel4, hdoc4, hback4⟩ := (ih hrel3 (by omega)).1 u stF' hok
          refine ⟨cs4, stR4, hrel4, by rw [hdoc4, hdoc3, hdoc2, hdoc1], fun remTs hrem => ?_⟩
          obtain ⟨ts3, htok3, hr4⟩ := hback4 remTs hrem
          obtain ⟨ts2, htok2, hr3⟩ := hback3 ts3 htok3
          dsimp only at hr3
          cases hsb : FunctionalSyntax.skipBalanced ts2 with
          | error _ => rw [hsb] at hr3; cases hr3
          | ok rem2 =>
            rw [hsb] at hr3
            injection hr3 with h'; injection h' with _ h''; injection h'' with h2 h3
            subst h2; subst h3
            refine ⟨.keyword "Annotation" :: ts2, tokenize_of_refScanNext_some href1' htok2, ?_⟩
            dsimp only; rw [ref_skipAnnotations_ann, hsb]; exact hr4
        · rw [ite_eq_right (fun hc => False.elim (ha hc))] at hok
          injection hok with h'; injection h' with h1 h2; subst h1; subst h2
          have hne : tokToRef src tok ≠ .keyword "Annotation" :=
            fun h => ha ((tok_kw_eq_iff htwf1 .kwAnnotation "Annotation" rfl).mpr h)
          refine ⟨cs, stR, hrel1, hdoc1, fun remTs hrem => ?_⟩
          cases remTs with
          | nil =>
            have hnone := tokenizeCharsGo_eq_nil_iff.mp hrem
            rw [href1] at hnone; cases hnone
          | cons t0 r0 =>
            obtain ⟨_, href_hd, _⟩ := tokenizeCharsGo_eq_cons_iff.mp hrem
            rw [href1] at href_hd
            injection href_hd with h'; injection h' with h''; injection h'' with ht0 _
            subst ht0
            refine ⟨tokToRef src tok :: r0, hrem, ?_⟩
            dsimp only; rw [ref_skipAnnotations_other hne]
      · rename_i st1 hp
        injection hok with h'; injection h' with h1 h2; subst h1; subst h2
        obtain ⟨hrel1, hdoc1, hp_none, _⟩ := hp_ok none st1 hp
        have hnil := tokenizeCharsGo_eq_nil_iff.mpr (hp_none rfl)
        exact ⟨cs, stR, hrel1, hdoc1, fun remTs hrem => by
          rw [hnil] at hrem; injection hrem with h'; subst h'
          exact ⟨[], hnil, by simp [ref_skipAnnotations_nil]⟩⟩
    · have ⟨hf_nil, hf_cons⟩ := hp_fwd ts htok
      cases ts with
      | nil =>
        obtain ⟨st1, hp, hrel1, hdoc1⟩ := hf_nil rfl
        have hEqF : skipAnnotationsLoop src len stF hrel.peekValid = .ok ((), st1) := by
          rw [skipAnnotationsLoop]
          split
          · rename_i _ h'; rw [hp] at h'; cases h'
          · rename_i _ _ h'; rw [hp] at h'; cases h'
          · rename_i st1' h'; rw [hp] at h'; injection h' with h''; injection h'' with _ hs; subst hs; rfl
        rw [hEqF]; dsimp only; rw [ref_skipAnnotations_nil]
        refine ⟨fun u remTs stR' h => ?_, fun _ h => (by cases h)⟩
        injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
        subst h1; subst h2; subst h3
        exact ⟨st1, cs, rfl, hrel1, htok, hdoc1⟩
      | cons t rest =>
        obtain ⟨tok, st1, restCs, hp, htref, hpk1, _, htwf1, _, _, hrel1, hdoc1⟩ := hf_cons t rest rfl
        have hpeq := peek_pos_eq hp
        by_cases hkw : t = .keyword "Annotation"
        · subst hkw
          have ha : (tok.kw == .kwAnnotation) = true :=
            (tok_kw_eq_iff htwf1 .kwAnnotation "Annotation" rfl).mpr htref
          obtain ⟨tok', st2, restCs', hn, _, _, hrem2, hrel2, hdoc2⟩ :=
            ((nextTok_rel hrel1).2 (.keyword "Annotation" :: rest) htok).2
              (.keyword "Annotation") rest rfl
          have hlt2 := nextTok_pos_lt hrel1.peekValid hn
          have ⟨hb_ok, hb_err⟩ := (skipBalanced_sim hrel2).2 rest hrem2
          dsimp only; rw [ref_skipAnnotations_ann]
          cases hsb : FunctionalSyntax.skipBalanced rest with
          | error e1 =>
            obtain ⟨eF, hbF, himp⟩ := hb_err e1 (by simp [hsb])
            have hEqF : skipAnnotationsLoop src len stF hrel.peekValid = .error eF := by
              rw [skipAnnotationsLoop]
              split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i tok0 st1' h'
                rw [hp] at h'; injection h' with h''; injection h'' with ht0 hs1
                injection ht0 with ht0'; subst ht0'; subst hs1
                simp only [ha, ↓reduceIte]
                split
                · rename_i _ h2; rw [hn] at h2; cases h2
                · rename_i _ st2' h2
                  rw [hn] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                  split
                  · rename_i e' h3; rw [hbF] at h3; exact h3.symm
                  · rename_i _ h3; rw [hbF] at h3; cases h3
              · rename_i _ h'; rw [hp] at h'; cases h'
            rw [hEqF]
            exact ⟨fun _ _ _ h => (by cases h), fun eR herr => by
              injection herr with he; subst he; exact ⟨eF, rfl, himp⟩⟩
          | ok rem1 =>
            obtain ⟨st3, cs3, hbF, hrel3, hrem3, hdoc3⟩ := hb_ok () rem1 stR (by simp [hsb])
            have hlt3 := skipBalanced_pos_lt hrel2.peekValid hbF
            have hEqF : skipAnnotationsLoop src len stF hrel.peekValid =
                skipAnnotationsLoop src len st3 hrel3.peekValid := by
              rw [skipAnnotationsLoop]
              split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i tok0 st1' h'
                rw [hp] at h'; injection h' with h''; injection h'' with ht0 hs1
                injection ht0 with ht0'; subst ht0'; subst hs1
                simp only [ha, ↓reduceIte]
                split
                · rename_i _ h2; rw [hn] at h2; cases h2
                · rename_i _ st2' h2
                  rw [hn] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                  split
                  · rename_i _ h3; rw [hbF] at h3; cases h3
                  · rename_i st3' h3
                    rw [hbF] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3; rfl
              · rename_i _ h'; rw [hp] at h'; cases h'
            rw [hEqF]
            have ⟨hok4, herr4⟩ := (ih hrel3 (by omega)).2 rem1 hrem3
            exact ⟨fun u remTs stR' h => by
              obtain ⟨stF', remCs, hf, hrel', hrem', hdoc'⟩ := hok4 u remTs stR' h
              exact ⟨stF', remCs, hf, hrel', hrem', by rw [hdoc', hdoc3, hdoc2, hdoc1]⟩, herr4⟩
        · have haf : (tok.kw == .kwAnnotation) = false :=
            Bool.eq_false_iff.mpr fun h =>
              hkw (htref.symm.trans ((tok_kw_eq_iff htwf1 .kwAnnotation "Annotation" rfl).mp h))
          have hEqF : skipAnnotationsLoop src len stF hrel.peekValid = .ok ((), st1) := by
            rw [skipAnnotationsLoop]
            split
            · rename_i _ h'; rw [hp] at h'; cases h'
            · rename_i tok0 st1' h'
              rw [hp] at h'; injection h' with h''; injection h'' with ht0 hs1
              injection ht0 with ht0'; subst ht0'; subst hs1
              simp [haf]
            · rename_i _ h'; rw [hp] at h'; cases h'
          rw [hEqF]; dsimp only; rw [ref_skipAnnotations_other hkw]
          refine ⟨fun u remTs stR' h => ?_, fun _ h => (by cases h)⟩
          injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
          subst h1; subst h2; subst h3
          exact ⟨st1, cs, rfl, hrel1, htok, hdoc1⟩

theorem skipAnnotations_sim {src : String} {len : Nat} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) :
    SimStep src len stF.docId cs stR
      (FunctionalSyntaxFast.skipAnnotations src len stF hrel.peekValid)
      (fun ts => match FunctionalSyntax.skipAnnotations ts with
        | .error e => .error e
        | .ok rem => .ok ((), rem, stR)) := by
  rw [skipAnnotations_eq_loop]
  exact skipAnnotationsLoop_sim hrel (Nat.le_refl _)

private theorem parseAxiomOpen_of_lparen_err {src : String} {len : Nat} {st : ParseState}
    {hpk : PeekValid len st} {e : String} (h : expectLParen src len st = .error e) :
    parseAxiomOpen src len st hpk = .error e := by
  unfold parseAxiomOpen; split
  · rename_i e' h'; rw [h] at h'; injection h' with he; subst he; rfl
  · rename_i _ h'; rw [h] at h'; cases h'

private theorem parseAxiomOpen_of_lparen_ok {src : String} {len : Nat} {st st1 : ParseState}
    {hpk : PeekValid len st} {hpk1 : PeekValid len st1}
    (h : expectLParen src len st = .ok ((), st1)) :
    (match parseAxiomOpen src len st hpk with
     | Except.error e => Except.error e
     | Except.ok ⟨st', _, _⟩ => Except.ok ((), st')) =
      FunctionalSyntaxFast.skipAnnotations src len st1 hpk1 := by
  unfold parseAxiomOpen
  split
  · rename_i e' h'
    split at h'
    · rename_i _ h1; rw [h] at h1; cases h1
    · rename_i st1' h1
      rw [h] at h1; injection h1 with h1'; injection h1' with _ hs1; subst hs1
      dsimp only at h'
      split at h'
      · rename_i e2 h2; rw [h2]; injection h' with he; subst he; rfl
      · cases h'
  · rename_i ns h'
    split at h'
    · rename_i _ h1; rw [h] at h1; cases h1
    · rename_i st1' h1
      rw [h] at h1; injection h1 with h1'; injection h1' with _ hs1; subst hs1
      dsimp only at h'
      split at h'
      · cases h'
      · rename_i st2' h2
        rw [h2]; injection h' with hns; cases hns; rfl

theorem parseAxiomOpen_sim {src : String} {len : Nat} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) :
    SimStep src len stF.docId cs stR
      (match parseAxiomOpen src len stF hrel.peekValid with
       | .error e => .error e
       | .ok ⟨st', _, _⟩ => .ok ((), st'))
      (fun ts => match ts with
        | .lparen :: rest =>
          match FunctionalSyntax.skipAnnotations rest with
          | .error e => .error e
          | .ok rem => .ok ((), rem, stR)
        | _ => .error "expected '('") := by
  refine ⟨fun u stF' hok => ?_, fun ts htok => ?_⟩
  · unfold parseAxiomOpen at hok
    split at hok; · cases hok
    rename_i ns hns
    split at hns; · cases hns
    rename_i st1 hlp
    dsimp only at hns
    split at hns; · cases hns
    rename_i st2 ha
    injection hns with hns'; cases hns'
    injection hok with h'; injection h' with h1' h2'; subst h1'; subst h2'
    obtain ⟨cs1, stR1, hrel1, hdoc1, hback1⟩ := (expectLParen_sim hrel).1 () st1 hlp
    obtain ⟨cs2, stR2, hrel2, hdoc2, hback2⟩ := (skipAnnotations_sim hrel1).1 () _ ha
    refine ⟨cs2, stR2, hrel2, by rw [hdoc2, hdoc1], fun remTs hrem => ?_⟩
    obtain ⟨ts1, htok1, hr2⟩ := hback2 remTs hrem
    obtain ⟨ts0, htok0, hr1⟩ := hback1 ts1 htok1
    cases ts0 with
    | nil => cases hr1
    | cons t0 r0 =>
      cases t0 with
      | lparen =>
        injection hr1 with h'; injection h' with _ h''; injection h'' with h2 h3
        subst h2; subst h3
        exact ⟨.lparen :: r0, htok0, hr2⟩
      | _ => cases hr1
  · cases ts with
    | nil =>
      obtain ⟨eF, hlp, _⟩ := ((expectLParen_sim hrel).2 [] htok).2 "expected '('" rfl
      refine ⟨fun _ _ _ h => (by cases h), fun eR herr => ?_⟩
      injection herr with he; subst he
      exact ⟨eF, by rw [parseAxiomOpen_of_lparen_err hlp],
        fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩
    | cons t rest =>
      cases t with
      | lparen =>
        obtain ⟨st1, cs1, hlp, hrel1, hrem1, hdoc1⟩ :=
          ((expectLParen_sim hrel).2 (.lparen :: rest) htok).1 () rest stR rfl
        have ⟨hok2, herr2⟩ := (skipAnnotations_sim hrel1).2 rest hrem1
        rw [parseAxiomOpen_of_lparen_ok (hpk1 := hrel1.peekValid) hlp]
        exact ⟨fun u remTs stR' h => by
          obtain ⟨stF', remCs, hf, hrel', hrem', hdoc'⟩ := hok2 u remTs stR' h
          exact ⟨stF', remCs, hf, hrel', hrem', by rw [hdoc', hdoc1]⟩, herr2⟩
      | _ =>
        obtain ⟨eF, hlp, _⟩ := ((expectLParen_sim hrel).2 (_ :: rest) htok).2 "expected '('" rfl
        refine ⟨fun _ _ _ h => (by cases h), fun eR herr => ?_⟩
        injection herr with he; subst he
        exact ⟨eF, by rw [parseAxiomOpen_of_lparen_err hlp],
          fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩

private theorem ref_parseManyUntilRParen_rparen {α : Type}
    (pR : List Token → ExpandState → Except String (α × List Token × ExpandState))
    (hdec : ∀ ts st a rem st', pR ts st = .ok (a, rem, st') → rem.length < ts.length)
    (acc : List α) (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseManyUntilRParen pR hdec acc (.rparen :: rest) st =
      .ok (acc.reverse, rest, st) := by
  rw [FunctionalSyntax.parseManyUntilRParen.eq_def]

private theorem ref_parseManyUntilRParen_other {α : Type}
    (pR : List Token → ExpandState → Except String (α × List Token × ExpandState))
    (hdec : ∀ ts st a rem st', pR ts st = .ok (a, rem, st') → rem.length < ts.length)
    (acc : List α) (ts : List Token) (st : ExpandState)
    (hne : ∀ r, ts ≠ .rparen :: r) :
    FunctionalSyntax.parseManyUntilRParen pR hdec acc ts st =
      match pR ts st with
      | .error e => .error e
      | .ok (x, rem, st') =>
        FunctionalSyntax.parseManyUntilRParen pR hdec (x :: acc) rem st' := by
  rw [FunctionalSyntax.parseManyUntilRParen.eq_def]
  cases ts with
  | nil =>
    dsimp only; split
    · rename_i e hp; rw [hp]
    · rename_i x rem st' hp; rw [hp]
  | cons t r =>
    cases t with
    | rparen => exact False.elim (hne r rfl)
    | _ =>
      dsimp only; split
      · rename_i e hp; rw [hp]
      · rename_i x rem st' hp; rw [hp]

theorem parseManyUntilRParen_acc {α : Type}
    (pR : List Token → ExpandState → Except String (α × List Token × ExpandState))
    (hdec : ∀ ts st a rem st', pR ts st = .ok (a, rem, st') → rem.length < ts.length)
    (acc : List α) (ts : List Token) (st : ExpandState) :
    FunctionalSyntax.parseManyUntilRParen pR hdec acc ts st =
      (FunctionalSyntax.parseManyUntilRParen pR hdec [] ts st).map
        (fun (xs, rem, st') => (acc.reverse ++ xs, rem, st')) := by
  suffices ∀ n acc ts st, ts.length ≤ n →
      FunctionalSyntax.parseManyUntilRParen pR hdec acc ts st =
        (FunctionalSyntax.parseManyUntilRParen pR hdec [] ts st).map
          (fun (xs, rem, st') => (acc.reverse ++ xs, rem, st')) from
    this ts.length acc ts st (Nat.le_refl _)
  intro n; induction n with
  | zero =>
    intro acc ts st hlen
    cases ts with
    | nil =>
      rw [ref_parseManyUntilRParen_other pR hdec acc [] st (by simp),
          ref_parseManyUntilRParen_other pR hdec [] [] st (by simp)]
      cases hp : pR [] st with
      | error e => rfl
      | ok qr => rcases qr with ⟨x, rem, st'⟩; have := hdec [] st x rem st' hp; simp at this
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro acc ts st hlen
    cases ts with
    | nil =>
      rw [ref_parseManyUntilRParen_other pR hdec acc [] st (by simp),
          ref_parseManyUntilRParen_other pR hdec [] [] st (by simp)]
      cases hp : pR [] st with
      | error e => rfl
      | ok qr => rcases qr with ⟨x, rem, st'⟩; have := hdec [] st x rem st' hp; simp at this
    | cons t rest =>
      by_cases hrp : t = .rparen
      · subst hrp
        rw [ref_parseManyUntilRParen_rparen, ref_parseManyUntilRParen_rparen]
        simp [Except.map]
      · have hne : ∀ r, t :: rest ≠ Token.rparen :: r := fun r h => hrp (by injection h)
        rw [ref_parseManyUntilRParen_other pR hdec acc (t :: rest) st hne,
            ref_parseManyUntilRParen_other pR hdec [] (t :: rest) st hne]
        cases hp : pR (t :: rest) st with
        | error e => rfl
        | ok qr =>
          rcases qr with ⟨x, rem, st'⟩
          have hlt := hdec _ st x rem st' hp
          have h1 := ih (x :: acc) rem st' (by omega)
          have h2 := ih [x] rem st' (by omega)
          dsimp only
          rw [h1, h2]
          cases FunctionalSyntax.parseManyUntilRParen pR hdec [] rem st' <;>
            simp [Except.map, List.append_assoc]

/-- Exact simulation of `parseManyUntilRParenGo` against `FunctionalSyntax.parseManyUntilRParen`. -/
theorem parseManyUntilRParenGo_sim {α : Type} {src : String} {len : Nat} {docId : String}
    {pF : Parser α}
    {hpF : ∀ st x st', PeekValid len st → pF src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st'}
    {pR : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdecR : ∀ ts st a rem st', pR ts st = .ok (a, rem, st') → rem.length < ts.length}
    (hnilR : ∀ st, pR [] st ≠ .error iriExpansionError)
    (hpSim : ∀ stF cs stR, StreamStateRel src len stF cs stR → stF.docId = docId →
      SimStep src len docId cs stR (pF src len stF) (fun ts => pR ts stR)) :
    ∀ {n : Nat} {stF : ParseState} {cs : List Char} {stR : ExpandState}
      (hrel : StreamStateRel src len stF cs stR),
      stF.docId = docId → len - stF.pos ≤ n →
      ∀ (acc : Array α),
        SimStep src len docId cs stR
          (parseManyUntilRParenGo pF src len hpF stF hrel.peekValid acc)
          (fun ts => FunctionalSyntax.parseManyUntilRParen pR hdecR acc.toList.reverse ts stR) := by
  intro n; induction n with
  | zero =>
    intro stF cs stR hrel hdoc hle acc
    have ⟨hp_ok, hp_fwd⟩ := peek_rel hrel
    refine ⟨fun xs stF' hok => ?_, fun ts htok => ?_⟩
    · rw [parseManyUntilRParenGo] at hok
      split at hok; · cases hok
      · rename_i tok st1 hp
        obtain ⟨hrel1, _, _, hp_some⟩ := hp_ok (some tok) st1 hp
        obtain ⟨hpk1, _, _, _, _⟩ := hp_some tok rfl
        have hlt := hrel1.peekValid tok hpk1
        have hpeq := peek_pos_eq hp
        omega
      · cases hok
    · have ⟨hf_nil, hf_cons⟩ := hp_fwd ts htok
      cases ts with
      | nil =>
        obtain ⟨st1, hp, _, _⟩ := hf_nil rfl
        have hEqF : parseManyUntilRParenGo pF src len hpF stF hrel.peekValid acc =
            .error "unexpected end of Functional Syntax input" := by
          rw [parseManyUntilRParenGo]
          split
          · rename_i _ h'; rw [hp] at h'; cases h'
          · rename_i _ _ h'; rw [hp] at h'; cases h'
          · rfl
        rw [hEqF]; dsimp only
        rw [ref_parseManyUntilRParen_other pR hdecR _ [] stR (by simp)]
        cases hpr : pR [] stR with
        | ok qr =>
          rcases qr with ⟨x, rem, st1'⟩
          have := hdecR [] stR x rem st1' hpr; simp at this
        | error eR =>
          refine ⟨fun _ _ _ h => (by cases h), fun e herr => ?_⟩
          injection herr with he; subst he
          exact ⟨_, rfl, fun h => False.elim (hnilR stR (by rw [hpr, h]))⟩
      | cons t rest =>
        obtain ⟨tok, st1, _, hp, _, hpk1, _, _, _, _, hrel1, _⟩ := hf_cons t rest rfl
        have hlt := hrel1.peekValid tok hpk1
        have hpeq := peek_pos_eq hp
        omega
  | succ n ih =>
    intro stF cs stR hrel hdoc hle acc
    have ⟨hp_ok, hp_fwd⟩ := peek_rel hrel
    refine ⟨fun xs stF' hok => ?_, fun ts htok => ?_⟩
    · rw [parseManyUntilRParenGo] at hok
      split at hok; · cases hok
      · rename_i tok st1 hp
        obtain ⟨hrel1, hdoc1, _, hp_some⟩ := hp_ok (some tok) st1 hp
        obtain ⟨hpk1, restCs1, href1, _, htwf1⟩ := hp_some tok rfl
        have hpeq := peek_pos_eq hp
        by_cases hrp : (tok.kind == .rparen) = true
        · rw [ite_eq_left hrp] at hok
          injection hok with h'; injection h' with h1 h2; subst h1; subst h2
          obtain ⟨restCs1', href1', _, hrel2⟩ := consumePeeked_rel hrel1 hpk1
          have htref : tokToRef src tok = .rparen := by
            unfold tokToRef; rw [beq_iff_eq.mp hrp]
          rw [htref] at href1'
          refine ⟨restCs1', stR, hrel2, by rw [hdoc1, hdoc], fun remTs hrem => ?_⟩
          refine ⟨.rparen :: remTs, tokenize_of_refScanNext_some href1' hrem, ?_⟩
          dsimp only; rw [ref_parseManyUntilRParen_rparen]; simp
        · rw [ite_eq_right (fun hc => False.elim (hrp hc))] at hok
          dsimp only at hok
          split at hok; · cases hok
          rename_i x st2 hres
          have hdoc1' : st1.docId = docId := by rw [hdoc1, hdoc]
          have ⟨hlt2, _⟩ := hpF st1 x st2 hrel1.peekValid hres
          obtain ⟨cs2, stR2, hrel2, hdoc2, hback2⟩ := (hpSim st1 cs stR hrel1 hdoc1').1 x st2 hres
          have hacc_eq : (acc.push x).toList.reverse = x :: acc.toList.reverse := by
            simp [Array.toList_push]
          obtain ⟨cs3, stR3, hrel3, hdoc3, hback3⟩ :=
            (ih hrel2 hdoc2 (by omega) (acc.push x)).1 xs stF' hok
          refine ⟨cs3, stR3, hrel3, hdoc3, fun remTs hrem => ?_⟩
          obtain ⟨ts2, htok2, hr3⟩ := hback3 remTs hrem
          obtain ⟨ts1, htok1, hr2⟩ := hback2 ts2 htok2
          cases ts1 with
          | nil =>
            have := hdecR [] stR x ts2 stR2 hr2; simp at this
          | cons t1 r1 =>
            obtain ⟨_, href_hd, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok1
            rw [href1] at href_hd
            injection href_hd with h'; injection h' with h''; injection h'' with ht1 _
            have hnrp : t1 ≠ .rparen := by
              intro h; rw [h] at ht1
              have htk := tokKind_of_tokToRef htwf1 ht1
              exact hrp (by rw [htk]; rfl)
            refine ⟨t1 :: r1, htok1, ?_⟩
            dsimp only
            rw [ref_parseManyUntilRParen_other pR hdecR _ (t1 :: r1) stR
                  (fun r h => hnrp (by injection h))]
            simp only [hr2]
            rw [← hacc_eq]
            exact hr3
      · cases hok
    · have ⟨hf_nil, hf_cons⟩ := hp_fwd ts htok
      cases ts with
      | nil =>
        obtain ⟨st1, hp, _, _⟩ := hf_nil rfl
        have hEqF : parseManyUntilRParenGo pF src len hpF stF hrel.peekValid acc =
            .error "unexpected end of Functional Syntax input" := by
          rw [parseManyUntilRParenGo]
          split
          · rename_i _ h'; rw [hp] at h'; cases h'
          · rename_i _ _ h'; rw [hp] at h'; cases h'
          · rfl
        rw [hEqF]; dsimp only
        rw [ref_parseManyUntilRParen_other pR hdecR _ [] stR (by simp)]
        cases hpr : pR [] stR with
        | ok qr =>
          rcases qr with ⟨x, rem, st1'⟩
          have := hdecR [] stR x rem st1' hpr; simp at this
        | error eR =>
          refine ⟨fun _ _ _ h => (by cases h), fun e herr => ?_⟩
          injection herr with he; subst he
          exact ⟨_, rfl, fun h => False.elim (hnilR stR (by rw [hpr, h]))⟩
      | cons t rest =>
        obtain ⟨tok, st1, restCs, hp, htref, hpk1, href1, htwf1, hrest1, hrem1, hrel1, hdoc1⟩ :=
          hf_cons t rest rfl
        have htk := tokKind_of_tokToRef htwf1 htref
        have hpeq := peek_pos_eq hp
        have hdoc1' : st1.docId = docId := by rw [hdoc1, hdoc]
        by_cases hrp : t = .rparen
        · subst hrp
          obtain ⟨restCs', href', _, hrel2⟩ := consumePeeked_rel hrel1 hpk1
          have hcs_eq : restCs' = restCs := by
            rw [htref] at href'; rw [href1] at href'
            injection href' with h1'; injection h1' with h2'; injection h2' with _ h3'; exact h3'.symm
          have hEqF : parseManyUntilRParenGo pF src len hpF stF hrel.peekValid acc =
              .ok (acc.toList, { st1 with pos := tok.nextPos, peeked := none }) := by
            rw [parseManyUntilRParenGo]
            split
            · rename_i _ h'; rw [hp] at h'; cases h'
            · rename_i tok0 st1' h'
              rw [hp] at h'; injection h' with h''; injection h'' with ht0 hs1
              injection ht0 with ht0'; subst ht0'; subst hs1
              simp [htk, tokenToKind]
            · rename_i _ h'; rw [hp] at h'; cases h'
          rw [hEqF]; dsimp only
          rw [ref_parseManyUntilRParen_rparen]
          simp only [List.reverse_reverse]
          refine ⟨fun xs remTs stR' h => ?_, fun _ h => (by cases h)⟩
          injection h with h'; injection h' with h1 h''; injection h'' with h2 h3
          subst h1; subst h2; subst h3
          exact ⟨_, restCs', rfl, hrel2, by rw [hcs_eq]; exact hrem1, hdoc1'⟩
        · have hnrp : (tok.kind == .rparen) = false := by
            rw [htk]; cases t <;> first | rfl | exact False.elim (hrp rfl)
          have ⟨hok1, herr1⟩ := (hpSim st1 cs stR hrel1 hdoc1').2 (t :: rest) htok
          dsimp only
          rw [ref_parseManyUntilRParen_other pR hdecR _ (t :: rest) stR
                (fun _ h => hrp (by injection h))]
          cases hpr : pR (t :: rest) stR with
          | error eR =>
            obtain ⟨eF, hf, himp⟩ := herr1 eR hpr
            have hEqF : parseManyUntilRParenGo pF src len hpF stF hrel.peekValid acc = .error eF := by
              rw [parseManyUntilRParenGo]
              split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i tok0 st1' h'
                rw [hp] at h'; injection h' with h''; injection h'' with ht0 hs1
                injection ht0 with ht0'; subst ht0'; subst hs1
                simp only [hnrp, Bool.false_eq_true, ↓reduceIte]
                split
                · rename_i e' h2; rw [hf] at h2; injection h2 with he'; subst he'; rfl
                · rename_i _ _ h2; rw [hf] at h2; cases h2
              · rename_i _ h'; rw [hp] at h'; cases h'
            rw [hEqF]
            refine ⟨fun _ _ _ h => (by cases h), fun e herr => ?_⟩
            injection herr with he; subst he
            exact ⟨eF, rfl, himp⟩
          | ok qr =>
            rcases qr with ⟨x, rem1, stR1⟩
            obtain ⟨st2, cs2, hf, hrel2, hrem2, hdoc2⟩ := hok1 x rem1 stR1 hpr
            have ⟨hlt2, _⟩ := hpF st1 x st2 hrel1.peekValid hf
            have hEqF : parseManyUntilRParenGo pF src len hpF stF hrel.peekValid acc =
                parseManyUntilRParenGo pF src len hpF st2 hrel2.peekValid (acc.push x) := by
              rw [parseManyUntilRParenGo]
              split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i tok0 st1' h'
                rw [hp] at h'; injection h' with h''; injection h'' with ht0 hs1
                injection ht0 with ht0'; subst ht0'; subst hs1
                simp only [hnrp, Bool.false_eq_true, ↓reduceIte]
                split
                · rename_i _ h2; rw [hf] at h2; cases h2
                · rename_i x' st2' h2
                  rw [hf] at h2; injection h2 with h2'; injection h2' with hx hs2
                  subst hx; subst hs2; rfl
              · rename_i _ h'; rw [hp] at h'; cases h'
            rw [hEqF]; dsimp only
            have hacc_eq : (acc.push x).toList.reverse = x :: acc.toList.reverse := by
              simp [Array.toList_push]
            rw [← hacc_eq]
            exact (ih hrel2 hdoc2 (by omega) (acc.push x)).2 rem1 hrem2

end Sabrina.OWL2.FunctionalSyntaxFast.Proofs
