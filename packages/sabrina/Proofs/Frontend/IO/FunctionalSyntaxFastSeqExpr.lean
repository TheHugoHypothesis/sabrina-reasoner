/-
Copyright (c) 2026 SABRINA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Sequential equivalence (Part 2 of Step B3c): expressions, entity declarations, and SWRL rules.
Relates `parseAtLeastOne`, `parseAtLeastTwo`, `parseFacetPair`, `parseDataRange`, `parseClassExpr`,
`parseAnnotationSubject`, `parseAnnotationValue`, `parseEntityDecl`, `parseSWRLIArg`,
`parseSWRLDArg`, `parseSWRLAtom`, `parseSWRLAtomsGo`, and `parseSWRLRule` in
`FunctionalSyntaxFast` to their reference counterparts in `FunctionalSyntax`.
-/
import Proofs.Frontend.IO.FunctionalSyntaxFastSeq

namespace Sabrina.OWL2.FunctionalSyntaxFast.Proofs

open scoped Sabrina.OWL2.FunctionalSyntaxFast.Proofs
open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax (Token ExpandState expandIRI iriExpansionError
  tokenizeCharsGo expectRParenTok entityKindOfKeyword expectKwLParen
  foldDataIntersection foldDataUnion foldClassIntersection foldClassUnion)
open Sabrina.OWL2.FunctionalSyntaxFast
open Sabrina.OWL2.ByteScan (rawExtract)

/-! ### 1. Reusable Combinators for Dependent Matches, Peek Dispatch, and Arities -/

/-- Transfer `SimStep` between two reference parsers that agree on `.ok` and preserve
    failure + `iriExpansionError`. -/
theorem simStep_swap_ref {α : Type} {src : String} {len : Nat} {docId : String}
    {cs : List Char} {stR : ExpandState}
    {resF : Except String (α × ParseState)}
    {resR1 resR2 : List Token → Except String (α × List Token × ExpandState)}
    (h : SimStep src len docId cs stR resF resR1)
    (hok : ∀ ts v rem st', resR1 ts = .ok (v, rem, st') ↔ resR2 ts = .ok (v, rem, st'))
    (herr : ∀ ts e2, resR2 ts = .error e2 →
      ∃ e1, resR1 ts = .error e1 ∧ (e2 = iriExpansionError → e1 = iriExpansionError)) :
    SimStep src len docId cs stR resF resR2 := by
  refine ⟨fun val stF' hf => ?_, fun ts htok => ?_⟩
  · obtain ⟨remCs, stR', hrel, hdoc, hback⟩ := h.1 val stF' hf
    exact ⟨remCs, stR', hrel, hdoc, fun remTs hrem => by
      obtain ⟨ts, ht, hr1⟩ := hback remTs hrem
      exact ⟨ts, ht, (hok ts val remTs stR').mp hr1⟩⟩
  · have ⟨hf_ok, hf_err⟩ := h.2 ts htok
    refine ⟨fun val remTs stR' hr2 => hf_ok val remTs stR' ((hok ts val remTs stR').mpr hr2),
            fun e2 hr2 => ?_⟩
    obtain ⟨e1, hr1, himp12⟩ := herr ts e2 hr2
    obtain ⟨eF, hf, himpF⟩ := hf_err e1 hr1
    exact ⟨eF, hf, fun h2 => himpF (himp12 h2)⟩

/-- Compose a dependent `match h : resF1 with | .error e => .error e | .ok (a, st1) => ...`
    with a reference monadic step via `SimStep`. -/
theorem simStep_dep_bind {α β : Type} {src : String} {len : Nat} {docId : String}
    {cs : List Char} {stR : ExpandState}
    {resF1 : Except String (α × ParseState)}
    {resR1 : List Token → Except String (α × List Token × ExpandState)}
    {resF : Except String (β × ParseState)}
    {fR : α → List Token → ExpandState → Except String (β × List Token × ExpandState)}
    (h1 : SimStep src len docId cs stR resF1 resR1)
    (herr : ∀ e, resF1 = .error e → resF = .error e)
    (hok : ∀ a stF1 cs1 stR1, resF1 = .ok (a, stF1) →
      StreamStateRel src len stF1 cs1 stR1 → stF1.docId = docId →
      SimStep src len docId cs1 stR1 resF (fun ts => fR a ts stR1)) :
    SimStep src len docId cs stR resF
      (fun ts => match resR1 ts with
        | .error e => .error e
        | .ok (a, rem, st1) => fR a rem st1) := by
  refine ⟨fun b stF2 hres => ?_, fun ts htok => ?_⟩
  · cases hr1 : resF1 with
    | error e => rw [herr e hr1] at hres; cases hres
    | ok pr =>
      rcases pr with ⟨a, stF1⟩
      obtain ⟨cs1, stR1, hrel1, hdoc1, hback1⟩ := h1.1 a stF1 hr1
      obtain ⟨cs2, stR2, hrel2, hdoc2, hback2⟩ := (hok a stF1 cs1 stR1 hr1 hrel1 hdoc1).1 b stF2 hres
      refine ⟨cs2, stR2, hrel2, hdoc2, fun remTs hrem2 => ?_⟩
      obtain ⟨ts1, htok1, hrr2⟩ := hback2 remTs hrem2
      obtain ⟨ts0, htok0, hrr1⟩ := hback1 ts1 htok1
      exact ⟨ts0, htok0, by simp only [hrr1]; exact hrr2⟩
  · have ⟨hf1, he1⟩ := h1.2 ts htok
    constructor
    · intro b remTs stR2 hres
      cases hrr1 : resR1 ts with
      | error _ => simp [hrr1] at hres
      | ok qr =>
        rcases qr with ⟨a, ts1, stR1⟩
        simp only [hrr1] at hres
        obtain ⟨stF1, cs1, hr1, hrel1, htok1, hdoc1⟩ := hf1 a ts1 stR1 hrr1
        exact ((hok a stF1 cs1 stR1 hr1 hrel1 hdoc1).2 ts1 htok1).1 b remTs stR2 hres
    · intro eR hres
      cases hrr1 : resR1 ts with
      | error e1 =>
        simp only [hrr1, Except.error.injEq] at hres; subst hres
        obtain ⟨eF, hr1, himp⟩ := he1 e1 hrr1
        exact ⟨eF, herr eF hr1, himp⟩
      | ok qr =>
        rcases qr with ⟨a, ts1, stR1⟩
        simp only [hrr1] at hres
        obtain ⟨stF1, cs1, hr1, hrel1, htok1, hdoc1⟩ := hf1 a ts1 stR1 hrr1
        exact ((hok a stF1 cs1 stR1 hr1 hrel1 hdoc1).2 ts1 htok1).2 eR hres

/-- Strip the erased `NextState` subtype proof from a fast parser result. -/
def stripNext {α : Type} {len pos : Nat} :
    Except String (α × NextState len pos) → Except String (α × ParseState)
  | .error e => .error e
  | .ok (a, ⟨st', _, _⟩) => .ok (a, st')

theorem stripNext_eq_error {α : Type} {len pos : Nat}
    {x : Except String (α × NextState len pos)} {e : String}
    (h : x = .error e) : stripNext x = .error e := by
  rw [h]; rfl

theorem stripNext_eq_ok {α : Type} {len pos : Nat}
    {x : Except String (α × NextState len pos)} {a : α} {ns : NextState len pos}
    (h : x = .ok (a, ns)) : stripNext x = .ok (a, ns.1) := by
  rw [h]; cases ns; rfl

theorem stripNext_is_ok {α : Type} {len pos : Nat}
    {x : Except String (α × NextState len pos)} {a : α} {st' : ParseState}
    (h : stripNext x = .ok (a, st')) :
    ∃ hlt hpk, x = .ok (a, ⟨st', hlt, hpk⟩) := by
  cases x with
  | error _ => cases h
  | ok pr =>
    rcases pr with ⟨a', ⟨st1, hlt, hpk⟩⟩
    injection h with h'; injection h' with ha hs; subst ha; subst hs
    exact ⟨hlt, hpk, rfl⟩

theorem stripNext_is_error {α : Type} {len pos : Nat}
    {x : Except String (α × NextState len pos)} {e : String}
    (h : stripNext x = .error e) : x = .error e := by
  cases x with
  | error e' => injection h with he; subst he; rfl
  | ok pr => rcases pr with ⟨_, ⟨_, _, _⟩⟩; cases h

/-- Strip the erased remaining-length subtype proof from a bounded reference loop result. -/
def stripRefBound {α : Type} {bound : Nat} :
    Except String (α × { rem : List Token // rem.length < bound } × ExpandState) →
    Except String (α × List Token × ExpandState)
  | .error e => .error e
  | .ok (a, ⟨rem, _⟩, st') => .ok (a, rem, st')

/-- If `peek` errors, no token list can be produced from `cs`, so any `.error e` simulates
    any reference parser vacuously. -/
theorem simStep_of_peek_error {α : Type} {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR)
    {e : String} (hp : peek src len stF = .error e)
    {resR : List Token → Except String (α × List Token × ExpandState)} :
    SimStep src len docId cs stR (.error e) resR := by
  refine ⟨fun _ _ h => (by cases h), fun ts htok => ?_⟩
  have ⟨hf_nil, hf_cons⟩ := (peek_rel hrel).2 ts htok
  cases ts with
  | nil => obtain ⟨_, hp', _, _⟩ := hf_nil rfl; rw [hp] at hp'; cases hp'
  | cons t r => obtain ⟨_, _, _, hp', _⟩ := hf_cons t r rfl; rw [hp] at hp'; cases hp'

/-- If `peek` returns `none`, `cs` tokenizes only to `[]`, so any error simulates a non-budget
    reference error on `[]`. -/
theorem simStep_of_peek_none_error {α : Type} {src : String} {len : Nat} {docId : String}
    {stF st1 : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR)
    (hp : peek src len stF = .ok (none, st1))
    {eF : String} {resR : List Token → Except String (α × List Token × ExpandState)}
    {eR : String} (hr : resR [] = .error eR) (hne : eR ≠ iriExpansionError) :
    SimStep src len docId cs stR (.error eF) resR := by
  have hnone := ((peek_rel hrel).1 none st1 hp).2.2.1 rfl
  refine ⟨fun _ _ h => (by cases h), fun ts htok => ?_⟩
  have hnil : ts = [] := by
    have h1 := tokenizeCharsGo_eq_nil_iff.mpr hnone
    rw [h1] at htok; injection htok with h'; exact h'.symm
  subst hnil
  refine ⟨fun _ _ _ h => (by rw [hr] at h; cases h), fun e herr => ?_⟩
  rw [hr] at herr; injection herr with he; subst he
  exact ⟨eF, rfl, fun h => False.elim (hne h)⟩

/-- Lift a `SimStep` starting AFTER a peeked token `tok` (from `restCs`) back to `cs`. -/
theorem simStep_after_peek {α : Type} {src : String} {len : Nat} {docId : String}
    {cs restCs : List Char} {stR : ExpandState} {t : Token}
    (href : refScanNext cs = .ok (some (t, restCs)))
    {resF : Except String (α × ParseState)}
    {bodyR refFull : List Token → Except String (α × List Token × ExpandState)}
    (hbody : SimStep src len docId restCs stR resF bodyR)
    (hmatch : ∀ rem, refFull (t :: rem) = bodyR rem) :
    SimStep src len docId cs stR resF refFull := by
  refine ⟨fun v stF' hf => ?_, fun ts htok => ?_⟩
  · obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := hbody.1 v stF' hf
    refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
    obtain ⟨ts2, htok2, hr2⟩ := hback remTs hrem
    exact ⟨t :: ts2, tokenize_of_refScanNext_some href htok2, by rw [hmatch ts2]; exact hr2⟩
  · cases ts with
    | nil =>
      have hnone := tokenizeCharsGo_eq_nil_iff.mp htok
      rw [href] at hnone; cases hnone
    | cons t0 rem =>
      obtain ⟨restCs', href', hrem⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
      rw [href] at href'
      injection href' with h1; injection h1 with h2; injection h2 with ht hrc
      subst ht; subst hrc
      rw [hmatch rem]
      exact hbody.2 rem hrem

/-- If `peek` found `some tok`, and `resF` fails, and `refFull (tokToRef src tok :: rem)` always
    returns a non-budget error, then `SimStep` holds. -/
theorem simStep_after_peek_err {α : Type} {src : String} {len : Nat} {docId : String}
    {cs restCs : List Char} {stR : ExpandState} {t : Token}
    (href : refScanNext cs = .ok (some (t, restCs)))
    {eF : String} {refFull : List Token → Except String (α × List Token × ExpandState)}
    (herr : ∀ rem, ∃ eR, refFull (t :: rem) = .error eR ∧ eR ≠ iriExpansionError) :
    SimStep src len docId cs stR (.error eF) refFull := by
  refine ⟨fun _ _ h => (by cases h), fun ts htok => ?_⟩
  cases ts with
  | nil =>
    have hnone := tokenizeCharsGo_eq_nil_iff.mp htok
    rw [href] at hnone; cases hnone
  | cons t0 rem =>
    obtain ⟨restCs', href', _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
    rw [href] at href'
    injection href' with h1; injection h1 with h2; injection h2 with ht _
    subst ht
    obtain ⟨eR, hr, hne⟩ := herr rem
    refine ⟨fun _ _ _ h => (by rw [hr] at h; cases h), fun e h => ?_⟩
    rw [hr] at h; injection h with he; subst he
    exact ⟨eF, rfl, fun h' => False.elim (hne h')⟩

theorem expectLParen_sim_doc {src : String} {len : Nat} {docId : String} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (expectLParen src len stF)
      (fun ts => match ts with | .lparen :: rest => .ok ((), rest, stR) | _ => .error "expected '('") := by
  rw [← hdoc]; exact expectLParen_sim hrel

theorem expectRParen_sim_doc {src : String} {len : Nat} {docId : String} {stF : ParseState}
    {cs : List Char} {stR : ExpandState} {ctx : String}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (expectRParen src len stF)
      (fun ts => match expectRParenTok ctx ts with
        | .error e => .error e | .ok rest => .ok ((), rest, stR)) := by
  rw [← hdoc]; exact expectRParen_sim hrel

theorem parseIRI_sim_doc {src : String} {len : Nat} {docId : String} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (FunctionalSyntaxFast.parseIRI src len stF)
      (fun ts => FunctionalSyntax.parseIRI ts stR) := by
  rw [← hdoc]; exact parseIRI_sim hrel

theorem parseIndividual_sim_doc {src : String} {len : Nat} {docId : String} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (FunctionalSyntaxFast.parseIndividual src len stF)
      (fun ts => FunctionalSyntax.parseIndividual docId ts stR) := by
  rw [← hdoc]; exact parseIndividual_sim hrel

theorem parseNat_sim_doc {src : String} {len : Nat} {docId : String} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (parseNat src len stF)
      (fun ts => match ts with | .nat n :: rest => .ok (n, rest, stR) | _ => .error "expected nat") := by
  rw [← hdoc]; exact parseNat_sim hrel

theorem parseLiteral_sim_doc {src : String} {len : Nat} {docId : String} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (FunctionalSyntaxFast.parseLiteral src len stF)
      (fun ts => FunctionalSyntax.parseLiteral ts stR) := by
  rw [← hdoc]; exact parseLiteral_sim hrel

theorem parseObjProp_sim_doc {src : String} {len : Nat} {docId : String} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (FunctionalSyntaxFast.parseObjProp src len stF)
      (fun ts => FunctionalSyntax.parseObjProp ts stR) := by
  rw [← hdoc]; exact parseObjProp_sim hrel

theorem skipAnnotations_sim_doc {src : String} {len : Nat} {docId : String} {stF : ParseState}
    {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (FunctionalSyntaxFast.skipAnnotations src len stF hrel.peekValid)
      (fun ts => match FunctionalSyntax.skipAnnotations ts with
        | .error e => .error e | .ok rem => .ok ((), rem, stR)) := by
  rw [← hdoc]; exact skipAnnotations_sim hrel

/-- Helper: match `expectLParen` + body against `| .lparen :: rest => bodyR rest | _ => .error errNoLParen`. -/
theorem simStep_lparen_dep {α : Type} {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId)
    {resF : Except String (α × ParseState)}
    {bodyR : List Token → Except String (α × List Token × ExpandState)}
    {errNoLParen : String} (hne : errNoLParen ≠ iriExpansionError)
    (herr : ∀ e, expectLParen src len stF = .error e → resF = .error e)
    (hok : ∀ st1 cs1, expectLParen src len stF = .ok ((), st1) →
      StreamStateRel src len st1 cs1 stR → st1.docId = docId →
      SimStep src len docId cs1 stR resF bodyR) :
    SimStep src len docId cs stR resF
      (fun ts => match ts with | .lparen :: rest => bodyR rest | _ => .error errNoLParen) := by
  have hlp := expectLParen_sim_doc hrel hdoc
  have hrel_lp : ∀ st1, expectLParen src len stF = .ok ((), st1) →
      ∃ cs1, refScanNext cs = .ok (some (.lparen, cs1)) ∧
        StreamStateRel src len st1 cs1 stR ∧ st1.docId = docId := by
    intro st1 h
    unfold expectLParen at h
    cases hn : nextTok src len stF with
    | error _ => rw [hn] at h; cases h
    | ok pr =>
      rcases pr with ⟨tok, st1'⟩; rw [hn] at h; dsimp only at h
      by_cases hk : (tok.kind == .lparen) = true
      · simp only [hk, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        obtain ⟨cs1, href, _, hrel1, hdoc1⟩ := (nextTok_rel hrel).1 tok st1' hn
        have htr : tokToRef src tok = .lparen := by unfold tokToRef; rw [tokKind_eq_of_beq hk]
        rw [htr] at href
        exact ⟨cs1, href, hrel1, by rw [hdoc1, hdoc]⟩
      · simp only [hk] at h; cases h
  refine ⟨fun a stF' hres => ?_, fun ts htok => ?_⟩
  · cases h : expectLParen src len stF with
    | error e => rw [herr e h] at hres; cases hres
    | ok pr =>
      rcases pr with ⟨⟨⟩, st1⟩
      obtain ⟨cs1, href, hrel1, hdoc1⟩ := hrel_lp st1 h
      obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := (hok st1 cs1 h hrel1 hdoc1).1 a stF' hres
      refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
      obtain ⟨ts1, htok1, hr1⟩ := hback remTs hrem
      exact ⟨.lparen :: ts1, tokenize_of_refScanNext_some href htok1, hr1⟩
  · cases ts with
    | nil =>
      obtain ⟨eF, hF, _⟩ := (hlp.2 [] htok).2 "expected '('" rfl
      refine ⟨fun _ _ _ h => (by cases h), fun eR h2 => ?_⟩
      injection h2 with he; subst he
      exact ⟨eF, herr eF hF, fun h => False.elim (hne h)⟩
    | cons t rest =>
      cases t with
      | lparen =>
        obtain ⟨st1, cs1, hF, hrel1, hrem1, hdoc1⟩ := (hlp.2 (.lparen :: rest) htok).1 () rest stR rfl
        exact (hok st1 cs1 hF hrel1 hdoc1).2 rest hrem1
      | _ =>
        obtain ⟨eF, hF, _⟩ := (hlp.2 (_ :: rest) htok).2 "expected '('" rfl
        refine ⟨fun _ _ _ h => (by cases h), fun eR h2 => ?_⟩
        injection h2 with he; subst he
        exact ⟨eF, herr eF hF, fun h => False.elim (hne h)⟩

/-- Helper: match `expectLParen` + `parseNat` + body against
    `| .lparen :: .nat n :: rest => bodyR n rest | _ => .error errMsg`. -/
theorem simStep_lparen_nat_dep {α : Type} {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId)
    {resF : Except String (α × ParseState)}
    {bodyR : Nat → List Token → Except String (α × List Token × ExpandState)}
    {errMsg : String} (hne : errMsg ≠ iriExpansionError)
    (herrLP : ∀ e, expectLParen src len stF = .error e → resF = .error e)
    (herrNat : ∀ st1 e, expectLParen src len stF = .ok ((), st1) →
      parseNat src len st1 = .error e → resF = .error e)
    (hok : ∀ st1 n st2 cs2, expectLParen src len stF = .ok ((), st1) →
      parseNat src len st1 = .ok (n, st2) →
      StreamStateRel src len st2 cs2 stR → st2.docId = docId →
      SimStep src len docId cs2 stR resF (bodyR n)) :
    SimStep src len docId cs stR resF
      (fun ts => match ts with
        | .lparen :: .nat n :: rest => bodyR n rest
        | _ => .error errMsg) := by
  have h1 := simStep_lparen_dep (errNoLParen := errMsg)
    (bodyR := fun ts => match ts with | .nat n :: rest => bodyR n rest | _ => .error errMsg)
    hrel hdoc hne herrLP
    (fun st1 cs1 hlp hrel1 hdoc1 => by
      have hnat := parseNat_sim_doc hrel1 hdoc1
      have hrel_nat : ∀ n st2, parseNat src len st1 = .ok (n, st2) →
          ∃ cs2, refScanNext cs1 = .ok (some (.nat n, cs2)) ∧
            StreamStateRel src len st2 cs2 stR ∧ st2.docId = docId := by
        intro n st2 h
        unfold parseNat at h
        cases hn : nextTok src len st1 with
        | error _ => rw [hn] at h; cases h
        | ok pr =>
          rcases pr with ⟨tok, st2'⟩; rw [hn] at h; dsimp only at h
          by_cases hk : (tok.kind == .nat) = true
          · simp only [hk, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨cs2, href, _, hrel2, hdoc2⟩ := (nextTok_rel hrel1).1 tok st2' hn
            have htr : tokToRef src tok = .nat (parseNatRange src tok.start tok.stop) := by
              unfold tokToRef; rw [tokKind_eq_of_beq hk]
            rw [htr] at href
            exact ⟨cs2, href, hrel2, by rw [hdoc2, hdoc1]⟩
          · simp only [hk] at h; cases h
      refine ⟨fun a stF' hres => ?_, fun ts htok => ?_⟩
      · cases h : parseNat src len st1 with
        | error e => rw [herrNat st1 e hlp h] at hres; cases hres
        | ok pr =>
          rcases pr with ⟨n, st2⟩
          obtain ⟨cs2, href, hrel2, hdoc2⟩ := hrel_nat n st2 h
          obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := (hok st1 n st2 cs2 hlp h hrel2 hdoc2).1 a stF' hres
          refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
          obtain ⟨ts2, htok2, hr2⟩ := hback remTs hrem
          exact ⟨.nat n :: ts2, tokenize_of_refScanNext_some href htok2, hr2⟩
      · cases ts with
        | nil =>
          obtain ⟨eF, hF, _⟩ := (hnat.2 [] htok).2 "expected nat" rfl
          refine ⟨fun _ _ _ h => (by cases h), fun eR h2 => ?_⟩
          injection h2 with he; subst he
          exact ⟨eF, herrNat st1 eF hlp hF, fun h => False.elim (hne h)⟩
        | cons t rest =>
          cases t with
          | nat n =>
            obtain ⟨st2, cs2, hF, hrel2, hrem2, hdoc2⟩ := (hnat.2 (.nat n :: rest) htok).1 n rest stR rfl
            exact (hok st1 n st2 cs2 hlp hF hrel2 hdoc2).2 rest hrem2
          | _ =>
            obtain ⟨eF, hF, _⟩ := (hnat.2 (_ :: rest) htok).2 "expected nat" rfl
            refine ⟨fun _ _ _ h => (by cases h), fun eR h2 => ?_⟩
            injection h2 with he; subst he
            exact ⟨eF, herrNat st1 eF hlp hF, fun h => False.elim (hne h)⟩)
  refine simStep_congr_ref h1 fun ts => ?_
  cases ts with
  | nil => rfl
  | cons t1 r1 =>
    cases t1 with
    | lparen => cases r1 with | nil => rfl | cons t2 r2 => cases t2 <;> rfl
    | _ => rfl

/-- Close a parsed value `v` by expecting `')'`, matching `expectRParenTok ctx`. -/
theorem simStep_close_rparen {α : Type} {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState} {ctx : String}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) (v : α) :
    SimStep src len docId cs stR
      (match expectRParen src len stF with
       | .error e => .error e
       | .ok ((), st') => .ok (v, st'))
      (fun ts => match expectRParenTok ctx ts with
        | .error e => .error e
        | .ok rest => .ok (v, rest, stR)) := by
  have h := simStep_bind (expectRParen_sim_doc (ctx := ctx) hrel hdoc)
    (fun _ st1 _ _ hrel1 hdoc1 => by rw [← hdoc1]; exact simStep_pure hrel1 v)
  refine simStep_congr_fast (simStep_congr_ref h fun ts => ?_) ?_
  · cases expectRParenTok ctx ts <;> rfl
  · cases expectRParen src len stF with
    | error _ => rfl
    | ok pr => rcases pr with ⟨⟨⟩, _⟩; rfl

/-- Variant of `simStep_close_rparen` for inline `match rem with | .rparen :: ...` with non-budget errors. -/
theorem simStep_close_rparen_inline {α : Type} {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId)
    (v : α) (errTok : Token → String) (errEof : String)
    (hTok : ∀ t, errTok t ≠ iriExpansionError) (hEof : errEof ≠ iriExpansionError) :
    SimStep src len docId cs stR
      (match expectRParen src len stF with
       | .error e => .error e
       | .ok ((), st') => .ok (v, st'))
      (fun ts => match ts with
        | .rparen :: rest => .ok (v, rest, stR)
        | t :: _ => .error (errTok t)
        | [] => .error errEof) := by
  refine simStep_swap_ref (simStep_close_rparen (ctx := "c") hrel hdoc v) ?_ ?_
  · intro ts w rem st'
    cases ts with
    | nil => simp [expectRParenTok]
    | cons t r => cases t <;> simp [expectRParenTok]
  · intro ts e2 herr
    cases ts with
    | nil =>
      injection herr with he; subst he
      exact ⟨_, rfl, fun h => False.elim (hEof h)⟩
    | cons t r =>
      cases t with
      | rparen => cases herr
      | _ =>
        injection herr with he; subst he
        exact ⟨_, rfl, fun h => False.elim (hTok _ h)⟩

theorem peek_pos_valid {src : String} {len : Nat} {st st' : ParseState} {r : Option TokSlice}
    (hpk : PeekValid len st) (h : peek src len st = .ok (r, st')) :
    st'.pos = st.pos ∧ PeekValid len st' ∧ (∀ tok, r = some tok → st'.peeked = some tok) := by
  unfold peek at h
  cases hp : st.peeked with
  | some tok =>
    simp only [hp, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, hpk, fun _ ht => by injection ht with h'; subst h'; exact hp⟩
  | none =>
    simp only [hp] at h
    cases hs : scanNext src len st.pos with
    | error _ => simp [hs] at h
    | ok opt =>
      cases opt with
      | none =>
        simp only [hs, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hpk, fun _ ht => by cases ht⟩
      | some tok =>
        simp only [hs, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        have hlt := scanNext_pos_lt hs
        exact ⟨rfl, fun t ht => by simp only at ht; injection ht with ht'; subst ht'; exact hlt,
               fun _ ht => by injection ht with h'; subst h'; rfl⟩

theorem nextTok_pos_valid {src : String} {len : Nat} {st st' : ParseState} {tok : TokSlice}
    (hpk : PeekValid len st) (h : nextTok src len st = .ok (tok, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold nextTok at h
  cases hp : st.peeked with
  | some t =>
    simp only [hp, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    have := hpk t hp; exact ⟨by dsimp; omega, fun _ ht => by cases ht⟩
  | none =>
    simp only [hp] at h
    cases hs : scanNext src len st.pos with
    | error _ => simp [hs] at h
    | ok opt =>
      cases opt with
      | none => simp [hs] at h
      | some t =>
        simp only [hs, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        have := scanNext_pos_lt hs; exact ⟨by dsimp; omega, fun _ ht => by cases ht⟩

theorem expectLParen_pos_valid {src : String} {len : Nat} {st st' : ParseState}
    (hpk : PeekValid len st) (h : expectLParen src len st = .ok ((), st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold expectLParen at h
  cases hn : nextTok src len st with
  | error _ => simp [hn] at h
  | ok p =>
    simp only [hn] at h; split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact nextTok_pos_valid hpk hn
    · cases h

theorem expectRParen_pos_valid {src : String} {len : Nat} {st st' : ParseState}
    (hpk : PeekValid len st) (h : expectRParen src len st = .ok ((), st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold expectRParen at h
  cases hn : nextTok src len st with
  | error _ => simp [hn] at h
  | ok p =>
    simp only [hn] at h; split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact nextTok_pos_valid hpk hn
    · cases h

theorem parseNat_pos_valid {src : String} {len : Nat} {st st' : ParseState} {n : Nat}
    (hpk : PeekValid len st) (h : parseNat src len st = .ok (n, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseNat at h
  cases hn : nextTok src len st with
  | error _ => simp [hn] at h
  | ok p =>
    simp only [hn] at h; split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact nextTok_pos_valid hpk hn
    · cases h

/-- Named helper for optional-filler cardinality parsing (avoids duplicate matchers in proofs). -/
def optFillerStep {α β : Type} (src : String) (len : Nat) (stF : ParseState)
    (hpk : PeekValid len stF) (dflt : β) (mk : α → β)
    (pF : (st : ParseState) → PeekValid len st → Except String (α × ParseState)) :
    Except String (β × ParseState) :=
  match hp : peek src len stF with
  | .error e => .error e
  | .ok (some ptok, st6) =>
    if ptok.kind == .rparen then
      .ok (dflt, { st6 with pos := ptok.nextPos, peeked := none })
    else
      match pF st6 (peek_pos_valid hpk hp).2.1 with
      | .error e => .error e
      | .ok (x, st7) =>
        match expectRParen src len st7 with
        | .error e => .error e
        | .ok ((), st8) => .ok (mk x, st8)
  | .ok (none, _) => .error "unexpected end of Functional Syntax input"

theorem optFillerStep_err {α β : Type} {src : String} {len : Nat} {stF : ParseState}
    {hpk : PeekValid len stF} {dflt : β} {mk : α → β}
    {pF : (st : ParseState) → PeekValid len st → Except String (α × ParseState)}
    {e : String} (h : peek src len stF = .error e) :
    optFillerStep src len stF hpk dflt mk pF = .error e := by
  unfold optFillerStep; split
  · rename_i e' h'; rw [h] at h'; injection h' with he; subst he; rfl
  · rename_i _ _ h'; rw [h] at h'; cases h'
  · rename_i _ h'; rw [h] at h'; cases h'

theorem optFillerStep_some {α β : Type} {src : String} {len : Nat} {stF : ParseState}
    {hpk : PeekValid len stF} {dflt : β} {mk : α → β}
    {pF : (st : ParseState) → PeekValid len st → Except String (α × ParseState)}
    {ptok : TokSlice} {st6 : ParseState} (h : peek src len stF = .ok (some ptok, st6)) :
    optFillerStep src len stF hpk dflt mk pF =
      if ptok.kind == .rparen then
        .ok (dflt, { st6 with pos := ptok.nextPos, peeked := none })
      else
        match pF st6 (peek_pos_valid hpk h).2.1 with
        | .error e => .error e
        | .ok (x, st7) =>
          match expectRParen src len st7 with
          | .error e => .error e
          | .ok ((), st8) => .ok (mk x, st8) := by
  unfold optFillerStep; split
  · rename_i _ h'; rw [h] at h'; cases h'
  · rename_i p' s' h'; rw [h] at h'; injection h' with h''; injection h'' with hp hs
    injection hp with hp'; subst hp'; subst hs; rfl
  · rename_i _ h'; rw [h] at h'; cases h'

theorem optFillerStep_none {α β : Type} {src : String} {len : Nat} {stF : ParseState}
    {hpk : PeekValid len stF} {dflt : β} {mk : α → β}
    {pF : (st : ParseState) → PeekValid len st → Except String (α × ParseState)}
    {st6 : ParseState} (h : peek src len stF = .ok (none, st6)) :
    optFillerStep src len stF hpk dflt mk pF = .error "unexpected end of Functional Syntax input" := by
  unfold optFillerStep; split
  · rename_i _ h'; rw [h] at h'; cases h'
  · rename_i _ _ h'; rw [h] at h'; cases h'
  · rfl

/-- Helper for cardinality expressions with an optional filler before `')'`:
    peeks for `')'`, otherwise parses an argument `pF` / `pR` followed by `')'`. -/
theorem simStep_opt_filler_rparen {α β : Type} {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId)
    (dflt : β) (mk : α → β)
    {pF : (st : ParseState) → PeekValid len st → Except String (α × ParseState)}
    {pR : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    (hpSim : ∀ tok st1, peek src len stF = .ok (some tok, st1) →
      (hrel1 : StreamStateRel src len st1 cs stR) → st1.docId = docId →
      SimStep src len docId cs stR (pF st1 hrel1.peekValid) (fun ts => pR ts stR))
    (hpNil : pR [] stR ≠ .error iriExpansionError ∧ ∀ a rem st', pR [] stR ≠ .ok (a, rem, st'))
    (errTok : Token → String) (errEof : String)
    (hTok : ∀ t, errTok t ≠ iriExpansionError) (hEof : errEof ≠ iriExpansionError) :
    SimStep src len docId cs stR
      (optFillerStep src len stF hrel.peekValid dflt mk pF)
      (fun ts => match ts with
        | .rparen :: rem2 => .ok (dflt, rem2, stR)
        | rem1 =>
          match pR rem1 stR with
          | .error e => .error e
          | .ok (x, rem2, st2) =>
            match rem2 with
            | .rparen :: rem3 => .ok (mk x, rem3, st2)
            | t :: _ => .error (errTok t)
            | [] => .error errEof) := by
  unfold optFillerStep
  have ⟨hp_ok, _⟩ := peek_rel hrel
  split
  · rename_i e hp; exact simStep_of_peek_error hrel hp
  · rename_i ptok st6 hp
    obtain ⟨hrel6, hdoc6, _, hp_some⟩ := hp_ok (some ptok) st6 hp
    have hdoc6' : st6.docId = docId := by rw [hdoc6, hdoc]
    obtain ⟨hpk6, restCs, href, _, htwf⟩ := hp_some ptok rfl
    by_cases hrp : (ptok.kind == .rparen) = true
    · simp only [hrp, ↓reduceIte]
      have htk : ptok.kind = .rparen := tokKind_eq_of_beq hrp
      have htref : tokToRef src ptok = .rparen := by unfold tokToRef; rw [htk]
      obtain ⟨restCs', href', _, hrel7⟩ := consumePeeked_rel hrel6 hpk6
      rw [htref] at href'
      have hdoc7 : ({ st6 with pos := ptok.nextPos, peeked := none } : ParseState).docId = docId := hdoc6'
      have hpure : SimStep src len docId restCs' stR
          (.ok (dflt, { st6 with pos := ptok.nextPos, peeked := none }))
          (fun rem => .ok (dflt, rem, stR)) := by
        rw [← hdoc7]; exact simStep_pure hrel7 dflt
      exact simStep_after_peek href' hpure (fun _ => rfl)
    · have hrpf : (ptok.kind == .rparen) = false := Bool.eq_false_iff.mpr hrp
      simp only [hrpf, Bool.false_eq_true, ↓reduceIte]
      have hnrp : tokToRef src ptok ≠ .rparen := fun h =>
        hrp (by rw [tokKind_of_tokToRef htwf h]; rfl)
      have hsub : SimStep src len docId cs stR
          (match pF st6 hrel6.peekValid with
           | .error e => .error e
           | .ok (x, st7) =>
             match expectRParen src len st7 with
             | .error e => .error e
             | .ok ((), st8) => .ok (mk x, st8))
          (fun ts =>
            match pR ts stR with
            | .error e => .error e
            | .ok (x, rem2, st2) =>
              match rem2 with
              | .rparen :: rem3 => .ok (mk x, rem3, st2)
              | t :: _ => .error (errTok t)
              | [] => .error errEof) :=
        simStep_dep_bind (hpSim ptok st6 hp hrel6 hdoc6') (fun e h => by rw [h])
          (fun x st7 cs7 stR7 h hrel7 hdoc7 => by
            rw [h]; exact simStep_close_rparen_inline hrel7 hdoc7 (mk x) errTok errEof hTok hEof)
      refine ⟨fun v stF' hf => ?_, fun ts htok => ?_⟩
      · obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := hsub.1 v stF' hf
        refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
        obtain ⟨ts, htok, hr⟩ := hback remTs hrem
        cases ts with
        | nil =>
          have hnone := tokenizeCharsGo_eq_nil_iff.mp htok
          rw [href] at hnone; cases hnone
        | cons t0 r0 =>
          obtain ⟨_, href', _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
          rw [href] at href'
          injection href' with h1; injection h1 with h2; injection h2 with ht _
          subst ht
          refine ⟨tokToRef src ptok :: r0, htok, ?_⟩
          cases htr : tokToRef src ptok with
          | rparen => exact False.elim (hnrp htr)
          | _ => rw [htr] at hr; exact hr
      · cases ts with
        | nil =>
          have hnone := tokenizeCharsGo_eq_nil_iff.mp htok
          rw [href] at hnone; cases hnone
        | cons t0 r0 =>
          obtain ⟨_, href', _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
          rw [href] at href'
          injection href' with h1; injection h1 with h2; injection h2 with ht _
          subst ht
          have hstep := hsub.2 (tokToRef src ptok :: r0) htok
          cases htr : tokToRef src ptok with
          | rparen => exact False.elim (hnrp htr)
          | _ => rw [htr] at hstep; exact hstep
  · rename_i st6 hp
    cases hpr : pR [] stR with
    | ok qr => rcases qr with ⟨a, rem, st'⟩; exact False.elim (hpNil.2 a rem st' hpr)
    | error eR =>
      exact simStep_of_peek_none_error (eR := eR) hrel hp (by simp [hpr])
        (fun h => hpNil.1 (by rw [hpr, h]))

/-- Exact simulation of `parseAtLeastOne` against `pR` + `parseManyUntilRParen`. -/
theorem parseAtLeastOne_sim {α : Type} {src : String} {len : Nat} {docId : String}
    {what : String} {pF : Parser α}
    {hpF : ∀ st x st', PeekValid len st → pF src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st'}
    {pR : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdecR : ∀ ts st a rem st', pR ts st = .ok (a, rem, st') → rem.length < ts.length}
    (hnilR : ∀ st, pR [] st ≠ .error iriExpansionError)
    (hrpR : ∀ r st, pR (.rparen :: r) st ≠ .error iriExpansionError ∧
      ∀ v rem st', pR (.rparen :: r) st ≠ .ok (v, rem, st'))
    (hpSim : ∀ stF cs stR, StreamStateRel src len stF cs stR → stF.docId = docId →
      SimStep src len docId cs stR (pF src len stF) (fun ts => pR ts stR))
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (parseAtLeastOne what pF src len hpF stF hrel.peekValid)
      (fun ts => match pR ts stR with
        | .error e => .error e
        | .ok (x1, rem1, st1) =>
          match FunctionalSyntax.parseManyUntilRParen pR hdecR [] rem1 st1 with
          | .error e => .error e
          | .ok (xs, rem2, st2) => .ok (x1 :: xs, rem2, st2)) := by
  have hm := parseManyUntilRParenGo_sim (pF := pF) (hpF := hpF) (pR := pR) (hdecR := hdecR)
    hnilR hpSim hrel hdoc (Nat.le_refl _) #[]
  refine ⟨fun xs stF' hok => ?_, fun ts htok => ?_⟩
  · unfold parseAtLeastOne parseManyUntilRParen at hok
    cases hgo : parseManyUntilRParenGo pF src len hpF stF hrel.peekValid #[] with
    | error _ => rw [hgo] at hok; cases hok
    | ok pr =>
      rcases pr with ⟨xs0, st1⟩; rw [hgo] at hok; dsimp only at hok
      by_cases hemp : xs0.isEmpty = true
      · rw [ite_eq_left hemp] at hok; cases hok
      · rw [ite_eq_right (fun hc => False.elim (hemp hc))] at hok
        injection hok with h'; injection h' with h1 h2; subst h1; subst h2
        obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := hm.1 xs0 st1 hgo
        refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
        obtain ⟨ts, htok, hrm⟩ := hback remTs hrem
        dsimp only at hrm
        cases ts with
        | nil =>
          rw [FunctionalSyntax.parseManyUntilRParen.eq_def] at hrm; dsimp only at hrm
          split at hrm; · cases hrm
          rename_i x rem1 st1' hp; have := hdecR [] stR x rem1 st1' hp; simp at this
        | cons t rest =>
          cases t with
          | rparen =>
            rw [FunctionalSyntax.parseManyUntilRParen.eq_def] at hrm
            simp only [List.reverse_nil, Except.ok.injEq, Prod.mk.injEq] at hrm
            rcases hrm with ⟨hxs, _, _⟩; subst hxs; simp at hemp
          | _ =>
            rw [FunctionalSyntax.parseManyUntilRParen.eq_def] at hrm; dsimp only at hrm
            split at hrm; · cases hrm
            rename_i x1 rem1 st1' hp1
            simp only [List.reverse_nil] at hrm
            rw [parseManyUntilRParen_acc pR hdecR [x1] rem1 st1'] at hrm
            cases hrest : FunctionalSyntax.parseManyUntilRParen pR hdecR [] rem1 st1' with
            | error _ => rw [hrest] at hrm; cases hrm
            | ok qr =>
              rcases qr with ⟨xs', rem2, st2⟩; rw [hrest] at hrm
              simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
                         List.singleton_append, Except.ok.injEq, Prod.mk.injEq] at hrm
              rcases hrm with ⟨rfl, rfl, rfl⟩
              exact ⟨_ :: rest, htok, by simp only [hp1, hrest]⟩
  · have ⟨hm_ok, hm_err⟩ := hm.2 ts htok
    cases ts with
    | nil =>
      cases hpr : pR [] stR with
      | ok qr => rcases qr with ⟨x, rem, st1⟩; have := hdecR [] stR x rem st1 hpr; simp at this
      | error eR =>
        have hrm_err : FunctionalSyntax.parseManyUntilRParen pR hdecR (#[] : Array α).toList.reverse [] stR = .error eR := by
          rw [FunctionalSyntax.parseManyUntilRParen.eq_def]; dsimp only; rw [hpr]
        obtain ⟨eF, hgo, himp⟩ := hm_err eR hrm_err
        refine ⟨fun _ _ _ h => (by simp [hpr] at h), fun e herr => ?_⟩
        simp only [hpr, Except.error.injEq] at herr; subst herr
        exact ⟨eF, by unfold parseAtLeastOne parseManyUntilRParen; rw [hgo], himp⟩
    | cons t rest =>
      by_cases hrp : t = .rparen
      · subst hrp
        have hrm_ok : FunctionalSyntax.parseManyUntilRParen pR hdecR (#[] : Array α).toList.reverse (.rparen :: rest) stR =
            .ok ([], rest, stR) := by
          rw [FunctionalSyntax.parseManyUntilRParen.eq_def]; simp
        obtain ⟨st1, _, hgo, _, _, _⟩ := hm_ok [] rest stR hrm_ok
        have herrF : parseAtLeastOne what pF src len hpF stF hrel.peekValid =
            .error s!"{what} requires at least 1 argument" := by
          unfold parseAtLeastOne parseManyUntilRParen; rw [hgo]; rfl
        cases hpr : pR (.rparen :: rest) stR with
        | ok qr => rcases qr with ⟨v, rem, st'⟩; exact False.elim ((hrpR rest stR).2 v rem st' hpr)
        | error eR =>
          refine ⟨fun _ _ _ h => (by simp [hpr] at h), fun e herr => ?_⟩
          simp only [hpr, Except.error.injEq] at herr; subst herr
          exact ⟨_, herrF, fun h => False.elim ((hrpR rest stR).1 (by rw [hpr, h]))⟩
      · have hstep : FunctionalSyntax.parseManyUntilRParen pR hdecR (#[] : Array α).toList.reverse (t :: rest) stR =
            match pR (t :: rest) stR with
            | .error e => .error e
            | .ok (x1, rem1, st1) =>
              (FunctionalSyntax.parseManyUntilRParen pR hdecR [] rem1 st1).map
                (fun (xs, rem2, st2) => (x1 :: xs, rem2, st2)) := by
          rw [FunctionalSyntax.parseManyUntilRParen.eq_def]
          cases t with
          | rparen => exact False.elim (hrp rfl)
          | _ =>
            dsimp only; split
            · rename_i e hp; rw [hp]
            · rename_i x1 rem1 st1 hp
              rw [hp]; simp only [List.reverse_nil]
              rw [parseManyUntilRParen_acc pR hdecR [x1] rem1 st1]; simp
        cases hpr : pR (t :: rest) stR with
        | error eR =>
          rw [hpr] at hstep
          obtain ⟨eF, hgo, himp⟩ := hm_err eR hstep
          refine ⟨fun _ _ _ h => (by simp [hpr] at h), fun e herr => ?_⟩
          simp only [hpr, Except.error.injEq] at herr; subst herr
          exact ⟨eF, by unfold parseAtLeastOne parseManyUntilRParen; rw [hgo], himp⟩
        | ok qr =>
          rcases qr with ⟨x1, rem1, st1⟩; rw [hpr] at hstep; dsimp only at hstep
          cases hrest : FunctionalSyntax.parseManyUntilRParen pR hdecR [] rem1 st1 with
          | error eR =>
            rw [hrest] at hstep
            obtain ⟨eF, hgo, himp⟩ := hm_err eR hstep
            refine ⟨fun _ _ _ h => (by simp [hpr, hrest] at h), fun e herr => ?_⟩
            simp only [hpr, hrest, Except.error.injEq] at herr; subst herr
            exact ⟨eF, by unfold parseAtLeastOne parseManyUntilRParen; rw [hgo], himp⟩
          | ok qr2 =>
            rcases qr2 with ⟨xs, rem2, st2⟩; rw [hrest] at hstep; dsimp only [Except.map] at hstep
            obtain ⟨stF', remCs, hgo, hrel', hrem', hdoc'⟩ := hm_ok (x1 :: xs) rem2 st2 hstep
            refine ⟨fun val remTs stR' h => ?_, fun _ h => (by simp [hpr, hrest] at h)⟩
            simp only [hpr, hrest, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            exact ⟨stF', remCs,
              by unfold parseAtLeastOne parseManyUntilRParen; rw [hgo]; rfl,
              hrel', hrem', hdoc'⟩

/-- Exact simulation of `parseAtLeastTwo` against `FunctionalSyntax.parseAtLeastTwo`. -/
theorem parseAtLeastTwo_sim {α : Type} {src : String} {len : Nat} {docId : String}
    {what ctx : String} {pF : Parser α}
    {hpF : ∀ st x st', PeekValid len st → pF src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st'}
    {pR : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdecR : ∀ ts st a rem st', pR ts st = .ok (a, rem, st') → rem.length < ts.length}
    (hnilR : ∀ st, pR [] st ≠ .error iriExpansionError)
    (hpSim : ∀ stF cs stR, StreamStateRel src len stF cs stR → stF.docId = docId →
      SimStep src len docId cs stR (pF src len stF) (fun ts => pR ts stR))
    (hctx_ne : ctx ++ " requires at least 2 arguments" ≠ iriExpansionError)
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (FunctionalSyntaxFast.parseAtLeastTwo what pF src len hpF stF hrel.peekValid)
      (fun ts => FunctionalSyntax.parseAtLeastTwo ctx pR hdecR ts stR) := by
  have hm := parseManyUntilRParenGo_sim (pF := pF) (hpF := hpF) (pR := pR) (hdecR := hdecR)
    hnilR hpSim hrel hdoc (Nat.le_refl _) #[]
  refine ⟨fun xs stF' hok => ?_, fun ts htok => ?_⟩
  · unfold FunctionalSyntaxFast.parseAtLeastTwo parseManyUntilRParen at hok
    cases hgo : parseManyUntilRParenGo pF src len hpF stF hrel.peekValid #[] with
    | error _ => rw [hgo] at hok; cases hok
    | ok pr =>
      rcases pr with ⟨xs0, st1⟩; rw [hgo] at hok; dsimp only at hok
      by_cases hlt2 : xs0.length < 2
      · simp only [hlt2, ↓reduceIte] at hok; cases hok
      · simp only [hlt2, ↓reduceIte] at hok
        injection hok with h'; injection h' with h1 h2; subst h1; subst h2
        obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := hm.1 xs0 st1 hgo
        refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
        obtain ⟨ts, htok, hrm⟩ := hback remTs hrem
        dsimp only at hrm
        cases ts with
        | nil =>
          rw [FunctionalSyntax.parseManyUntilRParen.eq_def] at hrm; dsimp only at hrm
          split at hrm; · cases hrm
          rename_i x rem1 st1' hp; have := hdecR [] stR x rem1 st1' hp; simp at this
        | cons t rest =>
          cases t with
          | rparen =>
            rw [FunctionalSyntax.parseManyUntilRParen.eq_def] at hrm
            simp only [List.reverse_nil, Except.ok.injEq, Prod.mk.injEq] at hrm
            rcases hrm with ⟨rfl, _, _⟩; simp at hlt2
          | _ =>
            rw [FunctionalSyntax.parseManyUntilRParen.eq_def] at hrm; dsimp only at hrm
            split at hrm; · cases hrm
            rename_i x1 rem1 st1' hp1
            simp only [List.reverse_nil] at hrm
            cases rem1 with
            | nil =>
              rw [FunctionalSyntax.parseManyUntilRParen.eq_def] at hrm; dsimp only at hrm
              split at hrm; · cases hrm
              rename_i x2 rem2 st2' hp2; have := hdecR [] st1' x2 rem2 st2' hp2; simp at this
            | cons t1 rest1 =>
              cases t1 with
              | rparen =>
                rw [FunctionalSyntax.parseManyUntilRParen.eq_def] at hrm
                simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                           Except.ok.injEq, Prod.mk.injEq] at hrm
                rcases hrm with ⟨rfl, _, _⟩; simp at hlt2
              | _ =>
                rw [FunctionalSyntax.parseManyUntilRParen.eq_def] at hrm; dsimp only at hrm
                split at hrm; · cases hrm
                rename_i x2 rem2 st2' hp2
                rw [parseManyUntilRParen_acc pR hdecR [x2, x1] rem2 st2'] at hrm
                cases hrest : FunctionalSyntax.parseManyUntilRParen pR hdecR [] rem2 st2' with
                | error _ => rw [hrest] at hrm; cases hrm
                | ok qr =>
                  rcases qr with ⟨xs', rem3, st3⟩; rw [hrest] at hrm
                  simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
                             List.singleton_append, Except.ok.injEq, Prod.mk.injEq] at hrm
                  rcases hrm with ⟨rfl, rfl, rfl⟩
                  refine ⟨_ :: rest, htok, ?_⟩
                  unfold FunctionalSyntax.parseAtLeastTwo
                  simp [bind, Except.bind, hp1, hp2, hrest]
  · have ⟨hm_ok, hm_err⟩ := hm.2 ts htok
    cases ts with
    | nil =>
      cases hpr : pR [] stR with
      | ok qr => rcases qr with ⟨x, rem, st1⟩; have := hdecR [] stR x rem st1 hpr; simp at this
      | error eR =>
        have hrm_err : FunctionalSyntax.parseManyUntilRParen pR hdecR (#[] : Array α).toList.reverse [] stR = .error eR := by
          rw [FunctionalSyntax.parseManyUntilRParen.eq_def]; dsimp only; rw [hpr]
        obtain ⟨eF, hgo, himp⟩ := hm_err eR hrm_err
        refine ⟨fun _ _ _ h => (by simp [FunctionalSyntax.parseAtLeastTwo, bind, Except.bind, hpr] at h),
                fun e herr => ?_⟩
        simp only [FunctionalSyntax.parseAtLeastTwo, bind, Except.bind, hpr, Except.error.injEq] at herr
        subst herr
        exact ⟨eF, by unfold FunctionalSyntaxFast.parseAtLeastTwo parseManyUntilRParen; rw [hgo], himp⟩
    | cons t rest =>
      by_cases hrp : t = .rparen
      · subst hrp
        have hrm_ok : FunctionalSyntax.parseManyUntilRParen pR hdecR (#[] : Array α).toList.reverse (.rparen :: rest) stR =
            .ok ([], rest, stR) := by
          rw [FunctionalSyntax.parseManyUntilRParen.eq_def]; simp
        obtain ⟨st1, _, hgo, _, _, _⟩ := hm_ok [] rest stR hrm_ok
        have herrF : FunctionalSyntaxFast.parseAtLeastTwo what pF src len hpF stF hrel.peekValid =
            .error s!"{what} requires at least 2 arguments" := by
          unfold FunctionalSyntaxFast.parseAtLeastTwo parseManyUntilRParen; rw [hgo]; rfl
        refine ⟨fun _ _ _ h => (by simp [FunctionalSyntax.parseAtLeastTwo] at h), fun e herr => ?_⟩
        simp only [FunctionalSyntax.parseAtLeastTwo, Except.error.injEq] at herr; subst herr
        exact ⟨_, herrF, fun h => False.elim (hctx_ne (by simpa [toString] using h))⟩
      · have hstep1 : FunctionalSyntax.parseManyUntilRParen pR hdecR (#[] : Array α).toList.reverse (t :: rest) stR =
            match pR (t :: rest) stR with
            | .error e => .error e
            | .ok (x1, rem1, st1) =>
              FunctionalSyntax.parseManyUntilRParen pR hdecR [x1] rem1 st1 := by
          rw [FunctionalSyntax.parseManyUntilRParen.eq_def]; cases t with
          | rparen => exact False.elim (hrp rfl)
          | _ =>
            dsimp only; split
            · rename_i e hp; rw [hp]
            · rename_i x1 rem1 st1 hp; rw [hp]; simp only [List.reverse_nil]
        have href1 : FunctionalSyntax.parseAtLeastTwo ctx pR hdecR (t :: rest) stR =
            match pR (t :: rest) stR with
            | .error e => .error e
            | .ok (x1, rem1, st1) =>
              match rem1 with
              | .rparen :: _ => .error s!"{ctx} requires at least 2 arguments"
              | _ =>
                match pR rem1 st1 with
                | .error e => .error e
                | .ok (x2, rem2, st2) =>
                  match FunctionalSyntax.parseManyUntilRParen pR hdecR [] rem2 st2 with
                  | .error e => .error e
                  | .ok (xs, rem3, st3) => .ok (x1 :: x2 :: xs, rem3, st3) := by
          unfold FunctionalSyntax.parseAtLeastTwo
          cases t with
          | rparen => exact False.elim (hrp rfl)
          | _ =>
            simp only [bind, Except.bind]
            cases pR (_ :: rest) stR with
            | error _ => rfl
            | ok qr =>
              rcases qr with ⟨x1, rem1, st1⟩; dsimp only
              cases rem1 with
              | nil => cases pR [] st1 with | error _ => rfl | ok qr2 => rcases qr2 with ⟨_, _, _⟩; dsimp only; cases FunctionalSyntax.parseManyUntilRParen pR hdecR [] _ _ <;> rfl
              | cons t1 r1 =>
                cases t1 with
                | rparen => rfl
                | _ =>
                  cases pR (_ :: r1) st1 with
                  | error _ => rfl
                  | ok qr2 =>
                    rcases qr2 with ⟨x2, rem2, st2⟩; dsimp only
                    cases FunctionalSyntax.parseManyUntilRParen pR hdecR [] rem2 st2 with
                    | error _ => rfl
                    | ok qr3 => rcases qr3 with ⟨_, _, _⟩; rfl
        dsimp only; rw [href1]
        cases hpr1 : pR (t :: rest) stR with
        | error eR =>
          rw [hpr1] at hstep1
          obtain ⟨eF, hgo, himp⟩ := hm_err eR hstep1
          refine ⟨fun _ _ _ h => (by cases h), fun e herr => ?_⟩
          injection herr with he; subst he
          exact ⟨eF, by unfold FunctionalSyntaxFast.parseAtLeastTwo parseManyUntilRParen; rw [hgo], himp⟩
        | ok qr1 =>
          rcases qr1 with ⟨x1, rem1, st1⟩; rw [hpr1] at hstep1; dsimp only at hstep1
          cases rem1 with
          | nil =>
            cases hpr2 : pR [] st1 with
            | ok qr2 => rcases qr2 with ⟨x2, rem2, st2⟩; have := hdecR [] st1 x2 rem2 st2 hpr2; simp at this
            | error eR =>
              have hrm_err : FunctionalSyntax.parseManyUntilRParen pR hdecR (#[] : Array α).toList.reverse (t :: rest) stR = .error eR := by
                rw [hstep1, FunctionalSyntax.parseManyUntilRParen.eq_def]; dsimp only; rw [hpr2]
              obtain ⟨eF, hgo, himp⟩ := hm_err eR hrm_err
              refine ⟨fun _ _ _ h => (by simp [hpr2] at h), fun e herr => ?_⟩
              simp only [hpr2, Except.error.injEq] at herr; subst herr
              exact ⟨eF, by unfold FunctionalSyntaxFast.parseAtLeastTwo parseManyUntilRParen; rw [hgo], himp⟩
          | cons t1 rest1 =>
            by_cases hrp1 : t1 = .rparen
            · subst hrp1
              have hrm_ok : FunctionalSyntax.parseManyUntilRParen pR hdecR (#[] : Array α).toList.reverse (t :: rest) stR =
                  .ok ([x1], rest1, st1) := by
                rw [hstep1, FunctionalSyntax.parseManyUntilRParen.eq_def]; simp
              obtain ⟨stF1, _, hgo, _, _, _⟩ := hm_ok [x1] rest1 st1 hrm_ok
              have herrF : FunctionalSyntaxFast.parseAtLeastTwo what pF src len hpF stF hrel.peekValid =
                  .error s!"{what} requires at least 2 arguments" := by
                unfold FunctionalSyntaxFast.parseAtLeastTwo parseManyUntilRParen; rw [hgo]; rfl
              refine ⟨fun _ _ _ h => (by cases h), fun e herr => ?_⟩
              injection herr with he; subst he
              exact ⟨_, herrF, fun h => False.elim (hctx_ne (by simpa [toString] using h))⟩
            · have hstep2 : FunctionalSyntax.parseManyUntilRParen pR hdecR (#[] : Array α).toList.reverse (t :: rest) stR =
                  match pR (t1 :: rest1) st1 with
                  | .error e => .error e
                  | .ok (x2, rem2, st2) =>
                    (FunctionalSyntax.parseManyUntilRParen pR hdecR [] rem2 st2).map
                      (fun (xs, rem3, st3) => (x1 :: x2 :: xs, rem3, st3)) := by
                rw [hstep1, FunctionalSyntax.parseManyUntilRParen.eq_def]
                cases t1 with
                | rparen => exact False.elim (hrp1 rfl)
                | _ =>
                  dsimp only; split
                  · rename_i e hp; rw [hp]
                  · rename_i x2 rem2 st2 hp
                    rw [hp, parseManyUntilRParen_acc pR hdecR [x2, x1] rem2 st2]; simp
              have hmatch1 : (match t1 :: rest1 with
                  | .rparen :: _ => Except.error s!"{ctx} requires at least 2 arguments"
                  | _ =>
                    match pR (t1 :: rest1) st1 with
                    | .error e => .error e
                    | .ok (x2, rem2, st2) =>
                      match FunctionalSyntax.parseManyUntilRParen pR hdecR [] rem2 st2 with
                      | .error e => .error e
                      | .ok (xs, rem3, st3) => .ok (x1 :: x2 :: xs, rem3, st3)) =
                  (match pR (t1 :: rest1) st1 with
                   | .error e => .error e
                   | .ok (x2, rem2, st2) =>
                     match FunctionalSyntax.parseManyUntilRParen pR hdecR [] rem2 st2 with
                     | .error e => .error e
                     | .ok (xs, rem3, st3) => .ok (x1 :: x2 :: xs, rem3, st3)) := by
                cases t1 with | rparen => exact False.elim (hrp1 rfl) | _ => rfl
              dsimp only; rw [hmatch1]
              cases hpr2 : pR (t1 :: rest1) st1 with
              | error eR =>
                rw [hpr2] at hstep2
                obtain ⟨eF, hgo, himp⟩ := hm_err eR hstep2
                refine ⟨fun _ _ _ h => (by cases h), fun e herr => ?_⟩
                injection herr with he; subst he
                exact ⟨eF, by unfold FunctionalSyntaxFast.parseAtLeastTwo parseManyUntilRParen; rw [hgo], himp⟩
              | ok qr2 =>
                rcases qr2 with ⟨x2, rem2, st2⟩; rw [hpr2] at hstep2; dsimp only at hstep2
                cases hrest : FunctionalSyntax.parseManyUntilRParen pR hdecR [] rem2 st2 with
                | error eR =>
                  rw [hrest] at hstep2
                  obtain ⟨eF, hgo, himp⟩ := hm_err eR hstep2
                  refine ⟨fun _ _ _ h => (by simp [hrest] at h), fun e herr => ?_⟩
                  simp only [hrest, Except.error.injEq] at herr; subst herr
                  exact ⟨eF, by unfold FunctionalSyntaxFast.parseAtLeastTwo parseManyUntilRParen; rw [hgo], himp⟩
                | ok qr3 =>
                  rcases qr3 with ⟨xs, rem3, st3⟩; rw [hrest] at hstep2; dsimp only [Except.map] at hstep2
                  obtain ⟨stF', remCs, hgo, hrel', hrem', hdoc'⟩ :=
                    hm_ok (x1 :: x2 :: xs) rem3 st3 hstep2
                  refine ⟨fun val remTs stR' h => ?_, fun _ h => (by simp [hrest] at h)⟩
                  simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  exact ⟨stF', remCs,
                    by unfold FunctionalSyntaxFast.parseAtLeastTwo parseManyUntilRParen
                       rw [hgo]; simp,
                    hrel', hrem', hdoc'⟩

/-! ### 2. `parseFacetPair` and Folding Equivalences -/

theorem parseFacetPair_sim {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (FunctionalSyntaxFast.parseFacetPair src len stF)
      (fun ts => FunctionalSyntax.parseFacetPair ts stR) := by
  have h := simStep_bind (parseIRI_sim_doc hrel hdoc) fun f st1 cs1 stR1 hrel1 hdoc1 =>
    simStep_bind (parseLiteral_sim_doc hrel1 hdoc1) fun b st2 cs2 stR2 hrel2 hdoc2 => by
      rw [← hdoc2]; exact simStep_pure hrel2 (Facet.mk f b)
  refine simStep_congr_fast (simStep_congr_ref h fun ts => ?_) ?_
  · unfold FunctionalSyntax.parseFacetPair
    cases FunctionalSyntax.parseIRI ts stR with
    | error _ => rfl
    | ok qr =>
      rcases qr with ⟨f, rem1, st1⟩
      cases FunctionalSyntax.parseLiteral rem1 st1 <;> rfl
  · unfold FunctionalSyntaxFast.parseFacetPair
    simp only [bind, Except.bind]
    cases FunctionalSyntaxFast.parseIRI src len stF with
    | error _ => rfl
    | ok pr =>
      rcases pr with ⟨f, st1⟩; dsimp only
      cases FunctionalSyntaxFast.parseLiteral src len st1 with
      | error _ => rfl
      | ok q => rcases q with ⟨_, _⟩; rfl

theorem foldDataIntersect_eq (d1 d2 : DataRange) (ds : List DataRange) :
    foldDataIntersect (d1 :: d2 :: ds) = foldDataIntersection d1 d2 ds := by
  induction ds generalizing d1 d2 with
  | nil => rfl
  | cons d3 rest ih => rw [foldDataIntersect, foldDataIntersection, ih d2 d3]; simp

theorem foldDataUnite_eq (d1 d2 : DataRange) (ds : List DataRange) :
    foldDataUnite (d1 :: d2 :: ds) = foldDataUnion d1 d2 ds := by
  induction ds generalizing d1 d2 with
  | nil => rfl
  | cons d3 rest ih => rw [foldDataUnite, foldDataUnion, ih d2 d3]; simp

theorem foldClassIntersect_eq (c1 c2 : ClassExpr) (cs : List ClassExpr) :
    foldClassIntersect (c1 :: c2 :: cs) = foldClassIntersection c1 c2 cs := by
  induction cs generalizing c1 c2 with
  | nil => rfl
  | cons c3 rest ih => rw [foldClassIntersect, foldClassIntersection, ih c2 c3]; simp

theorem foldClassUnite_eq (c1 c2 : ClassExpr) (cs : List ClassExpr) :
    foldClassUnite (c1 :: c2 :: cs) = foldClassUnion c1 c2 cs := by
  induction cs generalizing c1 c2 with
  | nil => rfl
  | cons c3 rest ih => rw [foldClassUnite, foldClassUnion, ih c2 c3]; simp

/-! ### 3. `DataRange` Simulation (`parseDataRangeCore`, `parseDataRangeListCore`, `parseDataRange`) -/

private theorem parseDataRangesLoop_acc (bound : Nat) :
    ∀ {n : Nat} (acc : List DataRange) (ts : List Token) (hb : ts.length ≤ bound) (st : ExpandState),
      ts.length ≤ n →
      stripRefBound (FunctionalSyntax.parseDataRangesLoop bound acc ts hb st) =
        (stripRefBound (FunctionalSyntax.parseDataRangesLoop bound [] ts hb st)).map
          (fun (xs, rem, st') => (acc.reverse ++ xs, rem, st')) := by
  intro n; induction n with
  | zero =>
    intro acc ts hb st hlen
    cases ts with
    | nil =>
      rw [FunctionalSyntax.parseDataRangesLoop.eq_def, FunctionalSyntax.parseDataRangesLoop.eq_def]
      dsimp only
      cases hc : FunctionalSyntax.parseDataRangeCore [] st with
      | error _ => rfl
      | ok qr => rcases qr with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro acc ts hb st hlen
    cases ts with
    | nil =>
      rw [FunctionalSyntax.parseDataRangesLoop.eq_def, FunctionalSyntax.parseDataRangesLoop.eq_def]
      dsimp only
      cases hc : FunctionalSyntax.parseDataRangeCore [] st with
      | error _ => rfl
      | ok qr => rcases qr with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
    | cons t rest =>
      by_cases hrp : t = .rparen
      · subst hrp
        rw [FunctionalSyntax.parseDataRangesLoop.eq_def, FunctionalSyntax.parseDataRangesLoop.eq_def]
        simp [stripRefBound, Except.map]
      · rw [FunctionalSyntax.parseDataRangesLoop.eq_def]
        conv => rhs; arg 2; rw [FunctionalSyntax.parseDataRangesLoop.eq_def]
        cases t with
        | rparen => exact False.elim (hrp rfl)
        | _ =>
          dsimp only
          cases hc : FunctionalSyntax.parseDataRangeCore (_ :: rest) st with
          | error _ => rfl
          | ok qr =>
            rcases qr with ⟨d, ⟨rem, hlt⟩, st'⟩
            have h1 := ih (d :: acc) rem (by omega) st' (by omega)
            have h2 := ih [d] rem (by omega) st' (by omega)
            rw [h1, h2]
            cases stripRefBound (FunctionalSyntax.parseDataRangesLoop bound [] rem (by omega) st') <;>
              simp [Except.map, List.append_assoc]

private theorem parseDataRangesLoop_bound_indep {b1 b2 : Nat} :
    ∀ {n : Nat} (acc : List DataRange) (ts : List Token)
      (h1 : ts.length ≤ b1) (h2 : ts.length ≤ b2) (st : ExpandState),
      ts.length ≤ n →
      stripRefBound (FunctionalSyntax.parseDataRangesLoop b1 acc ts h1 st) =
        stripRefBound (FunctionalSyntax.parseDataRangesLoop b2 acc ts h2 st) := by
  intro n; induction n with
  | zero =>
    intro acc ts h1 h2 st hlen
    cases ts with
    | nil =>
      rw [FunctionalSyntax.parseDataRangesLoop.eq_def, FunctionalSyntax.parseDataRangesLoop.eq_def]
      dsimp only
      cases hc : FunctionalSyntax.parseDataRangeCore [] st with
      | error _ => rfl
      | ok qr => rcases qr with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro acc ts h1 h2 st hlen
    cases ts with
    | nil =>
      rw [FunctionalSyntax.parseDataRangesLoop.eq_def, FunctionalSyntax.parseDataRangesLoop.eq_def]
      dsimp only
      cases hc : FunctionalSyntax.parseDataRangeCore [] st with
      | error _ => rfl
      | ok qr => rcases qr with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
    | cons t rest =>
      by_cases hrp : t = .rparen
      · subst hrp
        rw [FunctionalSyntax.parseDataRangesLoop.eq_def, FunctionalSyntax.parseDataRangesLoop.eq_def]
        rfl
      · rw [FunctionalSyntax.parseDataRangesLoop.eq_def]
        conv => rhs; rw [FunctionalSyntax.parseDataRangesLoop.eq_def]
        cases t with
        | rparen => exact False.elim (hrp rfl)
        | _ =>
          dsimp only
          cases hc : FunctionalSyntax.parseDataRangeCore (_ :: rest) st with
          | error _ => rfl
          | ok qr =>
            rcases qr with ⟨d, ⟨rem, hlt⟩, st'⟩
            exact ih (d :: acc) rem (by omega) (by omega) st' (by omega)

/-- Unbounded reference wrapper for `parseDataRangesLoop`, independent of `bound`. -/
def refDataRangesLoop (acc : List DataRange) (ts : List Token) (st : ExpandState) :
    Except String (List DataRange × List Token × ExpandState) :=
  stripRefBound (FunctionalSyntax.parseDataRangesLoop ts.length acc ts (Nat.le_refl _) st)

theorem refDataRangesLoop_eq_strip (bound : Nat) (acc : List DataRange) (ts : List Token)
    (hb : ts.length ≤ bound) (st : ExpandState) :
    stripRefBound (FunctionalSyntax.parseDataRangesLoop bound acc ts hb st) =
      refDataRangesLoop acc ts st :=
  parseDataRangesLoop_bound_indep acc ts hb (Nat.le_refl _) st (Nat.le_refl _)

theorem refDataRangesLoop_rparen (acc : List DataRange) (rest : List Token) (st : ExpandState) :
    refDataRangesLoop acc (.rparen :: rest) st = .ok (acc.reverse, rest, st) := by
  unfold refDataRangesLoop
  rw [FunctionalSyntax.parseDataRangesLoop.eq_def]; rfl

theorem refDataRangesLoop_other (acc : List DataRange) (ts : List Token) (st : ExpandState)
    (hne : ∀ r, ts ≠ .rparen :: r) :
    refDataRangesLoop acc ts st =
      match FunctionalSyntax.parseDataRange ts st with
      | .error e => .error e
      | .ok (d, rem, st') => refDataRangesLoop (d :: acc) rem st' := by
  unfold refDataRangesLoop FunctionalSyntax.parseDataRange
  rw [FunctionalSyntax.parseDataRangesLoop.eq_def]
  cases ts with
  | nil =>
    dsimp only
    cases hc : FunctionalSyntax.parseDataRangeCore [] st with
    | error _ => rfl
    | ok qr => rcases qr with ⟨d, ⟨rem, hlt⟩, st'⟩; simp at hlt
  | cons t r =>
    cases t with
    | rparen => exact False.elim (hne r rfl)
    | _ =>
      dsimp only
      cases hc : FunctionalSyntax.parseDataRangeCore (_ :: r) st with
      | error _ => rfl
      | ok qr =>
        rcases qr with ⟨d, ⟨rem, hlt⟩, st'⟩
        exact parseDataRangesLoop_bound_indep (d :: acc) rem (by omega) (Nat.le_refl _) st' (Nat.le_refl _)

theorem refDataRangesLoop_acc (acc : List DataRange) (ts : List Token) (st : ExpandState) :
    refDataRangesLoop acc ts st =
      (refDataRangesLoop [] ts st).map (fun (xs, rem, st') => (acc.reverse ++ xs, rem, st')) :=
  parseDataRangesLoop_acc ts.length acc ts (Nat.le_refl _) st (Nat.le_refl _)

private theorem simStep_dataRangeNary {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR)
    {foldF : List DataRange → DataRange}
    {foldR : DataRange → DataRange → List DataRange → DataRange}
    (hfold : ∀ d1 d2 ds, foldF (d1 :: d2 :: ds) = foldR d1 d2 ds)
    {errMsg : String}
    (hlist : SimStep src len docId cs stR
      (stripNext (parseDataRangeListCore src len stF hrel.peekValid #[]))
      (fun ts => refDataRangesLoop [] ts stR)) :
    SimStep src len docId cs stR
      (match parseDataRangeListCore src len stF hrel.peekValid #[] with
       | .error e => .error e
       | .ok (ds, ⟨st4, _, _⟩) =>
         if ds.length < 2 then .error errMsg else .ok (foldF ds, st4))
      (fun ts =>
        match FunctionalSyntax.parseDataRange ts stR with
        | .error e => .error e
        | .ok (d1, rem1, st1) =>
          match FunctionalSyntax.parseDataRange rem1 st1 with
          | .error e => .error e
          | .ok (d2, rem2, st2) =>
            match refDataRangesLoop [] rem2 st2 with
            | .error e => .error e
            | .ok (ds, rem3, st3) => .ok (foldR d1 d2 ds, rem3, st3)) := by
  have hrpR : ∀ r st, FunctionalSyntax.parseDataRange (.rparen :: r) st ≠ .error iriExpansionError ∧
      ∀ d rem st', FunctionalSyntax.parseDataRange (.rparen :: r) st ≠ .ok (d, rem, st') := fun r st => by
    unfold FunctionalSyntax.parseDataRange; rw [FunctionalSyntax.parseDataRangeCore.eq_def]
    simp only [FunctionalSyntax.parseIRI]
    exact ⟨fun h => ne_iriExpansionError_of_prefix (p := "expected IRI, got ") ⟨by decide, by decide⟩
             (by simpa [toString, String.append_assoc] using h),
           fun _ _ _ h => by cases h⟩
  refine ⟨fun dr stF' hok => ?_, fun ts htok => ?_⟩
  · cases hl : parseDataRangeListCore src len stF hrel.peekValid #[] with
    | error _ => rw [hl] at hok; cases hok
    | ok pr =>
      rcases pr with ⟨ds, ⟨st4, hlt4, hpk4⟩⟩; rw [hl] at hok; dsimp only at hok
      by_cases hlt2 : ds.length < 2
      · simp only [hlt2, ↓reduceIte] at hok; cases hok
      · simp only [hlt2, ↓reduceIte] at hok
        injection hok with h'; injection h' with h1 h2; subst h1; subst h2
        obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := hlist.1 ds st4 (stripNext_eq_ok hl)
        refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
        obtain ⟨ts, htok, hrl⟩ := hback remTs hrem
        dsimp only at hrl
        cases ts with
        | nil =>
          rw [refDataRangesLoop_other [] [] stR (by simp)] at hrl
          cases hp1 : FunctionalSyntax.parseDataRange [] stR with
          | error _ => rw [hp1] at hrl; cases hrl
          | ok _ =>
            unfold FunctionalSyntax.parseDataRange at hp1
            cases hc : FunctionalSyntax.parseDataRangeCore [] stR with
            | error _ => rw [hc] at hp1; cases hp1
            | ok q => rcases q with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
        | cons t rest =>
          cases t with
          | rparen =>
            rw [refDataRangesLoop_rparen] at hrl
            injection hrl with h'; injection h' with hds _; subst hds; simp at hlt2
          | _ =>
            rw [refDataRangesLoop_other [] (_ :: rest) stR (by simp)] at hrl
            cases hp1 : FunctionalSyntax.parseDataRange (_ :: rest) stR with
            | error _ => rw [hp1] at hrl; cases hrl
            | ok qr1 =>
              rcases qr1 with ⟨d1, rem1, st1⟩; rw [hp1] at hrl; dsimp only at hrl
              cases rem1 with
              | nil =>
                rw [refDataRangesLoop_other [d1] [] st1 (by simp)] at hrl
                cases hp2 : FunctionalSyntax.parseDataRange [] st1 with
                | error _ => rw [hp2] at hrl; cases hrl
                | ok _ =>
                  unfold FunctionalSyntax.parseDataRange at hp2
                  cases hc : FunctionalSyntax.parseDataRangeCore [] st1 with
                  | error _ => rw [hc] at hp2; cases hp2
                  | ok q2 => rcases q2 with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
              | cons t1 rest1 =>
                cases t1 with
                | rparen =>
                  rw [refDataRangesLoop_rparen] at hrl
                  injection hrl with h'; injection h' with hds _; subst hds; simp at hlt2
                | _ =>
                  rw [refDataRangesLoop_other [d1] (_ :: rest1) st1 (by simp)] at hrl
                  cases hp2 : FunctionalSyntax.parseDataRange (_ :: rest1) st1 with
                  | error _ => rw [hp2] at hrl; cases hrl
                  | ok qr2 =>
                    rcases qr2 with ⟨d2, rem2, st2⟩; rw [hp2] at hrl; dsimp only at hrl
                    rw [refDataRangesLoop_acc [d2, d1] rem2 st2] at hrl
                    cases hrest : refDataRangesLoop [] rem2 st2 with
                    | error _ => rw [hrest] at hrl; cases hrl
                    | ok qr3 =>
                      rcases qr3 with ⟨ds', rem3, st3⟩; rw [hrest] at hrl
                      simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
                                 List.singleton_append, Except.ok.injEq, Prod.mk.injEq] at hrl
                      rcases hrl with ⟨rfl, rfl, rfl⟩
                      exact ⟨_ :: rest, htok, by simp only [hp1, hp2, hrest, List.cons_append, List.nil_append, hfold]⟩
  · have ⟨hl_ok, hl_err⟩ := hlist.2 ts htok
    cases ts with
    | nil =>
      cases hp1 : FunctionalSyntax.parseDataRange [] stR with
      | ok _ =>
        unfold FunctionalSyntax.parseDataRange at hp1
        cases hc : FunctionalSyntax.parseDataRangeCore [] stR with
        | error _ => rw [hc] at hp1; cases hp1
        | ok q2 => rcases q2 with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
      | error eR =>
        have hrl : refDataRangesLoop [] [] stR = .error eR := by
          rw [refDataRangesLoop_other [] [] stR (by simp), hp1]
        obtain ⟨eF, hs, himp⟩ := hl_err eR hrl
        have hle := stripNext_is_error hs
        refine ⟨fun _ _ _ h => (by simp [hp1] at h), fun e herr => ?_⟩
        simp only [hp1, Except.error.injEq] at herr; subst herr
        exact ⟨eF, by rw [hle], himp⟩
    | cons t rest =>
      by_cases hrp : t = .rparen
      · subst hrp
        obtain ⟨st4, _, hs, _, _, _⟩ := hl_ok [] rest stR (refDataRangesLoop_rparen [] rest stR)
        obtain ⟨hlt4, hpk4, hl⟩ := stripNext_is_ok hs
        cases hp1 : FunctionalSyntax.parseDataRange (.rparen :: rest) stR with
        | ok qr => rcases qr with ⟨d, rem, st1⟩; exact False.elim ((hrpR rest stR).2 d rem st1 hp1)
        | error eR =>
          refine ⟨fun _ _ _ h => (by simp [hp1] at h), fun e herr => ?_⟩
          simp only [hp1, Except.error.injEq] at herr; subst herr
          exact ⟨errMsg, by rw [hl]; rfl, fun h => False.elim ((hrpR rest stR).1 (by rw [hp1, h]))⟩
      · have hrl1 := refDataRangesLoop_other [] (t :: rest) stR (fun _ h => hrp (by injection h))
        cases hp1 : FunctionalSyntax.parseDataRange (t :: rest) stR with
        | error eR =>
          rw [hp1] at hrl1
          obtain ⟨eF, hs, himp⟩ := hl_err eR hrl1
          have hle := stripNext_is_error hs
          refine ⟨fun _ _ _ h => (by simp [hp1] at h), fun e herr => ?_⟩
          simp only [hp1, Except.error.injEq] at herr; subst herr
          exact ⟨eF, by rw [hle], himp⟩
        | ok qr1 =>
          rcases qr1 with ⟨d1, rem1, st1⟩; rw [hp1] at hrl1; dsimp only at hrl1
          cases rem1 with
          | nil =>
            cases hp2 : FunctionalSyntax.parseDataRange [] st1 with
            | ok _ =>
              unfold FunctionalSyntax.parseDataRange at hp2
              cases hc : FunctionalSyntax.parseDataRangeCore [] st1 with
              | error _ => rw [hc] at hp2; cases hp2
              | ok q2 => rcases q2 with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
            | error eR =>
              rw [refDataRangesLoop_other [d1] [] st1 (by simp), hp2] at hrl1
              obtain ⟨eF, hs, himp⟩ := hl_err eR hrl1
              have hle := stripNext_is_error hs
              refine ⟨fun _ _ _ h => (by simp [hp1, hp2] at h), fun e herr => ?_⟩
              simp only [hp1, hp2, Except.error.injEq] at herr; subst herr
              exact ⟨eF, by rw [hle], himp⟩
          | cons t1 rest1 =>
            by_cases hrp1 : t1 = .rparen
            · subst hrp1
              rw [refDataRangesLoop_rparen] at hrl1
              obtain ⟨st4, _, hs, _, _, _⟩ := hl_ok [d1] rest1 st1 hrl1
              obtain ⟨hlt4, hpk4, hl⟩ := stripNext_is_ok hs
              cases hp2 : FunctionalSyntax.parseDataRange (.rparen :: rest1) st1 with
              | ok qr => rcases qr with ⟨d, rem, st2⟩; exact False.elim ((hrpR rest1 st1).2 d rem st2 hp2)
              | error eR =>
                refine ⟨fun _ _ _ h => (by simp [hp1, hp2] at h), fun e herr => ?_⟩
                simp only [hp1, hp2, Except.error.injEq] at herr; subst herr
                exact ⟨errMsg, by rw [hl]; rfl, fun h => False.elim ((hrpR rest1 st1).1 (by rw [hp2, h]))⟩
            · rw [refDataRangesLoop_other [d1] (t1 :: rest1) st1 (fun _ h => hrp1 (by injection h))] at hrl1
              cases hp2 : FunctionalSyntax.parseDataRange (t1 :: rest1) st1 with
              | error eR =>
                rw [hp2] at hrl1
                obtain ⟨eF, hs, himp⟩ := hl_err eR hrl1
                have hle := stripNext_is_error hs
                refine ⟨fun _ _ _ h => (by simp [hp1, hp2] at h), fun e herr => ?_⟩
                simp only [hp1, hp2, Except.error.injEq] at herr; subst herr
                exact ⟨eF, by rw [hle], himp⟩
              | ok qr2 =>
                rcases qr2 with ⟨d2, rem2, st2⟩; rw [hp2] at hrl1; dsimp only at hrl1
                rw [refDataRangesLoop_acc [d2, d1] rem2 st2] at hrl1
                cases hrest : refDataRangesLoop [] rem2 st2 with
                | error eR =>
                  rw [hrest] at hrl1
                  obtain ⟨eF, hs, himp⟩ := hl_err eR hrl1
                  have hle := stripNext_is_error hs
                  refine ⟨fun _ _ _ h => (by simp [hp1, hp2, hrest] at h), fun e herr => ?_⟩
                  simp only [hp1, hp2, hrest, Except.error.injEq] at herr; subst herr
                  exact ⟨eF, by rw [hle], himp⟩
                | ok qr3 =>
                  rcases qr3 with ⟨ds, rem3, st3⟩; rw [hrest] at hrl1
                  dsimp only [Except.map] at hrl1
                  obtain ⟨st4, remCs, hs, hrel', hrem', hdoc'⟩ :=
                    hl_ok (d1 :: d2 :: ds) rem3 st3 (by simpa using hrl1)
                  obtain ⟨hlt4, hpk4, hl⟩ := stripNext_is_ok hs
                  refine ⟨fun val remTs stR' h => ?_, fun _ h => (by simp [hp1, hp2, hrest] at h)⟩
                  simp only [hp1, hp2, hrest, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  exact ⟨st4, remCs, by rw [hl]; simp [hfold], hrel', hrem', hdoc'⟩

/-! ### 3a. Local Progress Lemmas (matching private `_spec` lemmas by proof irrelevance) -/

private theorem internSlice_pos_valid {tok : TokSlice} {src : String} {len : Nat}
    {st st' : ParseState} {iri : IRI} (hpk : PeekValid len st)
    (h : internSlice tok src len st = .ok (iri, st')) :
    st'.pos = st.pos ∧ PeekValid len st' := by
  unfold internSlice at h; split at h
  · split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
    · dsimp only at h; injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
  · dsimp only at h; split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
    · injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩

private theorem expandIRITok_pos_valid {tok : TokSlice} {src : String} {len : Nat}
    {st st' : ParseState} {iri : IRI} (hpk : PeekValid len st)
    (h : expandIRITok tok src len st = .ok (iri, st')) :
    st'.pos = st.pos ∧ PeekValid len st' := by
  unfold expandIRITok at h
  split at h
  · split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
    · dsimp only at h; split at h
      · injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
      · split at h
        · split at h
          · split at h; · cases h
            injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
          · cases h
        · cases h
  · dsimp only at h; split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
    · split at h
      · split at h
        · split at h; · cases h
          injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
        · cases h
      · cases h

theorem parseIRI_pos_valid {src : String} {len : Nat} {st st' : ParseState} {iri : IRI}
    (hpk : PeekValid len st) (h : FunctionalSyntaxFast.parseIRI src len st = .ok (iri, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold FunctionalSyntaxFast.parseIRI at h
  cases hn : nextTok src len st with
  | error _ => simp [hn] at h
  | ok p =>
    obtain ⟨tok, st1⟩ := p; simp only [hn] at h
    have ⟨hlt1, hpk1⟩ := nextTok_pos_valid hpk hn
    cases hk : tok.kind <;> rw [hk] at h <;> dsimp only at h
    all_goals try cases h
    · have ⟨heq2, hpk2⟩ := internSlice_pos_valid hpk1 h; exact ⟨by omega, hpk2⟩
    · have ⟨heq2, hpk2⟩ := expandIRITok_pos_valid hpk1 h; exact ⟨by omega, hpk2⟩
    · have ⟨heq2, hpk2⟩ := expandIRITok_pos_valid hpk1 h; exact ⟨by omega, hpk2⟩

theorem parseIndividual_pos_valid {src : String} {len : Nat} {st st' : ParseState} {ind : Individual}
    (hpk : PeekValid len st) (h : FunctionalSyntaxFast.parseIndividual src len st = .ok (ind, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold FunctionalSyntaxFast.parseIndividual at h
  cases hn : nextTok src len st with
  | error _ => simp [hn] at h
  | ok p =>
    obtain ⟨tok, st1⟩ := p; simp only [hn] at h
    have ⟨hlt1, hpk1⟩ := nextTok_pos_valid hpk hn
    cases hk : tok.kind with
    | iri =>
      rw [hk] at h; dsimp only at h
      cases hi : internSlice tok src len st1 with
      | error _ => simp [hi] at h
      | ok q =>
        obtain ⟨_, st2⟩ := q; simp only [hi, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        have ⟨heq2, hpk2⟩ := internSlice_pos_valid hpk1 hi; exact ⟨by omega, hpk2⟩
    | abbrevIRI =>
      rw [hk] at h; dsimp only at h
      cases hi : expandIRITok tok src len st1 with
      | error _ => simp [hi] at h
      | ok q =>
        obtain ⟨_, st2⟩ := q; simp only [hi, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        have ⟨heq2, hpk2⟩ := expandIRITok_pos_valid hpk1 hi; exact ⟨by omega, hpk2⟩
    | prefixName =>
      rw [hk] at h; dsimp only at h
      cases hi : expandIRITok tok src len st1 with
      | error _ => simp [hi] at h
      | ok q =>
        obtain ⟨_, st2⟩ := q; simp only [hi, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        have ⟨heq2, hpk2⟩ := expandIRITok_pos_valid hpk1 hi; exact ⟨by omega, hpk2⟩
    | nodeID =>
      rw [hk] at h; dsimp only at h
      injection h with h'; injection h' with _ h2; subst h2; exact ⟨hlt1, hpk1⟩
    | _ => rw [hk] at h; cases h

theorem parseLiteral_pos_valid {src : String} {len : Nat} {st st' : ParseState} {lit : Literal}
    (hpk : PeekValid len st) (h : FunctionalSyntaxFast.parseLiteral src len st = .ok (lit, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold FunctionalSyntaxFast.parseLiteral at h
  obtain ⟨⟨tok, st1⟩, hn, h⟩ := except_bind_ok h
  have ⟨hlt1, hpk1⟩ := nextTok_pos_valid hpk hn
  dsimp only at h
  cases hk : tok.kind <;> rw [hk] at h <;> dsimp only at h
  all_goals try cases h
  obtain ⟨⟨tok?, st2⟩, hp, h⟩ := except_bind_ok h
  have ⟨heq2, hpk2, _⟩ := peek_pos_valid hpk1 hp
  cases tok? with
  | none =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩
  | some ptok =>
    simp only at h; split at h
    · obtain ⟨⟨_, st3⟩, hn2, h⟩ := except_bind_ok h
      have ⟨hlt3, hpk3⟩ := nextTok_pos_valid hpk2 hn2
      obtain ⟨⟨_, st4⟩, hi, h⟩ := except_bind_ok h
      have ⟨hlt4, hpk4⟩ := parseIRI_pos_valid hpk3 hi
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk4⟩
    · split at h
      · obtain ⟨⟨_, st3⟩, hn2, h⟩ := except_bind_ok h
        have ⟨hlt3, hpk3⟩ := nextTok_pos_valid hpk2 hn2
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk3⟩
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩

theorem parseObjProp_pos_valid {src : String} {len : Nat} {st st' : ParseState} {r : ObjectProperty}
    (hpk : PeekValid len st) (h : FunctionalSyntaxFast.parseObjProp src len st = .ok (r, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold FunctionalSyntaxFast.parseObjProp at h
  obtain ⟨⟨tok?, st1⟩, hp, h⟩ := except_bind_ok h
  have ⟨heq1, hpk1, _⟩ := peek_pos_valid hpk hp
  cases tok? with
  | none =>
    obtain ⟨⟨_, st2⟩, hi, h⟩ := except_bind_ok h
    have ⟨hlt2, hpk2⟩ := parseIRI_pos_valid hpk1 hi
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩
  | some tok =>
    simp only at h; split at h
    · obtain ⟨⟨_, st2⟩, hn, h⟩ := except_bind_ok h
      have ⟨hlt2, hpk2⟩ := nextTok_pos_valid hpk1 hn
      obtain ⟨⟨_, st3⟩, hlp, h⟩ := except_bind_ok h
      have ⟨hlt3, hpk3⟩ := expectLParen_pos_valid hpk2 hlp
      obtain ⟨⟨_, st4⟩, hi, h⟩ := except_bind_ok h
      have ⟨hlt4, hpk4⟩ := parseIRI_pos_valid hpk3 hi
      obtain ⟨⟨_, st5⟩, hrp, h⟩ := except_bind_ok h
      have ⟨hlt5, hpk5⟩ := expectRParen_pos_valid hpk4 hrp
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk5⟩
    · obtain ⟨⟨_, st2⟩, hi, h⟩ := except_bind_ok h
      have ⟨hlt2, hpk2⟩ := parseIRI_pos_valid hpk1 hi
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩

theorem parseFacetPair_pos_valid {src : String} {len : Nat} {st st' : ParseState} {fr : Facet}
    (hpk : PeekValid len st) (h : FunctionalSyntaxFast.parseFacetPair src len st = .ok (fr, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold FunctionalSyntaxFast.parseFacetPair at h
  cases hi : FunctionalSyntaxFast.parseIRI src len st with
  | error _ => simp [hi] at h
  | ok p =>
    obtain ⟨_, st1⟩ := p; simp only [hi] at h
    have ⟨hlt1, hpk1⟩ := parseIRI_pos_valid hpk hi
    cases hl : FunctionalSyntaxFast.parseLiteral src len st1 with
    | error _ => simp [hl] at h
    | ok q =>
      obtain ⟨_, st2⟩ := q; simp only [hl, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      have ⟨hlt2, hpk2⟩ := parseLiteral_pos_valid hpk1 hl
      exact ⟨by omega, hpk2⟩

theorem parseDataRange_pos_valid {src : String} {len : Nat} {st st' : ParseState} {d : DataRange}
    (hpk : PeekValid len st) (h : FunctionalSyntaxFast.parseDataRange src len st hpk = .ok (d, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold FunctionalSyntaxFast.parseDataRange at h
  cases hc : parseDataRangeCore src len st hpk with
  | error _ => simp [hc] at h
  | ok pr =>
    rcases pr with ⟨_, ⟨st1, hlt, hpk1⟩⟩
    simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨hlt, hpk1⟩

theorem parseClassExpr_pos_valid {src : String} {len : Nat} {st st' : ParseState} {c : ClassExpr}
    (hpk : PeekValid len st) (h : FunctionalSyntaxFast.parseClassExpr src len st hpk = .ok (c, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold FunctionalSyntaxFast.parseClassExpr at h
  cases hc : parseClassExprCore src len st hpk with
  | error _ => simp [hc] at h
  | ok pr =>
    rcases pr with ⟨_, ⟨st1, hlt, hpk1⟩⟩
    simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨hlt, hpk1⟩

/-! ### 3b. Local Reference Length-Decrease Lemmas (matching private lemmas by proof irrelevance) -/

theorem ref_parseIRI_len_lt {ts rem : List Token} {st st' : ExpandState} {iri : IRI}
    (h : FunctionalSyntax.parseIRI ts st = .ok (iri, rem, st')) : rem.length < ts.length := by
  cases ts with
  | nil => simp [FunctionalSyntax.parseIRI] at h
  | cons t r =>
    cases t with
    | fullIRI _ =>
      simp only [FunctionalSyntax.parseIRI] at h
      injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
    | abbrevIRI _ _ =>
      simp only [FunctionalSyntax.parseIRI] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok h
      injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
    | prefixName _ =>
      simp only [FunctionalSyntax.parseIRI] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok h
      injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
    | _ => simp [FunctionalSyntax.parseIRI] at h

theorem ref_parseIndividual_len_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {ind : Individual}
    (h : FunctionalSyntax.parseIndividual docId ts st = .ok (ind, rem, st')) :
    rem.length < ts.length := by
  unfold FunctionalSyntax.parseIndividual at h
  split at h
  · injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    exact ref_parseIRI_len_lt hp

theorem ref_parseLiteral_len_lt {ts rem : List Token} {st st' : ExpandState} {l : Literal}
    (h : FunctionalSyntax.parseLiteral ts st = .ok (l, rem, st')) : rem.length < ts.length := by
  unfold FunctionalSyntax.parseLiteral at h
  split at h
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    have := ref_parseIRI_len_lt hp; simp only [List.length_cons]; omega
  · injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    simp only [List.length_cons]; omega
  · injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
  · cases h
  · cases h

theorem ref_parseFacetPair_len_lt {ts rem : List Token} {st st' : ExpandState} {f : Facet}
    (h : FunctionalSyntax.parseFacetPair ts st = .ok (f, rem, st')) : rem.length < ts.length := by
  unfold FunctionalSyntax.parseFacetPair at h
  obtain ⟨⟨_, rem1, st1⟩, h1, h⟩ := except_bind_ok h
  obtain ⟨⟨_, rem2, st2⟩, h2, h⟩ := except_bind_ok h
  injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
  exact Nat.lt_trans (ref_parseLiteral_len_lt h2) (ref_parseIRI_len_lt h1)

theorem ref_parseObjProp_len_lt {ts rem : List Token} {st st' : ExpandState} {r : ObjectProperty}
    (h : FunctionalSyntax.parseObjProp ts st = .ok (r, rem, st')) : rem.length < ts.length := by
  unfold FunctionalSyntax.parseObjProp at h
  split at h
  · obtain ⟨⟨_, rem1, _⟩, hp, h⟩ := except_bind_ok h
    cases rem1 with
    | nil => cases h
    | cons t rem' =>
      cases t <;> simp only at h
      all_goals try cases h
      have hlt := ref_parseIRI_len_lt hp
      simp only [List.length_cons] at hlt ⊢; omega
  · cases h
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    exact ref_parseIRI_len_lt hp

theorem ref_parseDataRange_len_lt {ts rem : List Token} {st st' : ExpandState} {d : DataRange}
    (h : FunctionalSyntax.parseDataRange ts st = .ok (d, rem, st')) : rem.length < ts.length := by
  unfold FunctionalSyntax.parseDataRange at h
  cases hc : FunctionalSyntax.parseDataRangeCore ts st with
  | error _ => rw [hc] at h; cases h
  | ok pr =>
    rcases pr with ⟨_, ⟨rem', hlt⟩, _⟩; rw [hc] at h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; exact hlt

theorem ref_parseClassExpr_len_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {c : ClassExpr}
    (h : FunctionalSyntax.parseClassExpr docId ts st = .ok (c, rem, st')) :
    rem.length < ts.length := by
  unfold FunctionalSyntax.parseClassExpr at h
  cases hc : FunctionalSyntax.parseClassExprCore docId ts st with
  | error _ => rw [hc] at h; cases h
  | ok pr =>
    rcases pr with ⟨_, ⟨rem', hlt⟩, _⟩; rw [hc] at h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; exact hlt

theorem ref_parseSWRLIArg_len_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {a : SWRL.IArg}
    (h : FunctionalSyntax.parseSWRLIArg docId ts st = .ok (a, rem, st')) :
    rem.length < ts.length := by
  unfold FunctionalSyntax.parseSWRLIArg at h
  split at h
  · obtain ⟨⟨_, rem1, _⟩, hp, h⟩ := except_bind_ok h
    cases rem1 with
    | nil => cases h
    | cons t rem2 =>
      cases t <;> simp only at h
      all_goals try cases h
      have hlt := ref_parseIRI_len_lt hp; simp only [List.length_cons] at hlt ⊢; omega
  · cases h
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    exact ref_parseIndividual_len_lt hp

theorem ref_parseSWRLDArg_len_lt {ts rem : List Token} {st st' : ExpandState} {a : SWRL.DArg}
    (h : FunctionalSyntax.parseSWRLDArg ts st = .ok (a, rem, st')) : rem.length < ts.length := by
  unfold FunctionalSyntax.parseSWRLDArg at h
  split at h
  · obtain ⟨⟨_, rem1, _⟩, hp, h⟩ := except_bind_ok h
    cases rem1 with
    | nil => cases h
    | cons t rem2 =>
      cases t <;> simp only at h
      all_goals try cases h
      have hlt := ref_parseIRI_len_lt hp; simp only [List.length_cons] at hlt ⊢; omega
  · cases h
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    exact ref_parseLiteral_len_lt hp

theorem ref_expectRParenTok_len_lt {ctx : String} {ts rem : List Token}
    (h : expectRParenTok ctx ts = .ok rem) : rem.length < ts.length := by
  cases ts with
  | nil => simp [expectRParenTok] at h
  | cons t r => cases t <;> simp [expectRParenTok] at h; subst h; simp

theorem ref_parseSWRLAtom_len_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {a : SWRL.SWRLAtom}
    (h : FunctionalSyntax.parseSWRLAtom docId ts st = .ok (a, rem, st')) :
    rem.length < ts.length := by
  unfold FunctionalSyntax.parseSWRLAtom at h
  split at h
  all_goals try cases h
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
    obtain ⟨_, h3, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    have := ref_parseClassExpr_len_lt h1; have := ref_parseSWRLIArg_len_lt h2
    have := ref_expectRParenTok_len_lt h3; simp only [List.length_cons]; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
    obtain ⟨_, h3, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    have := ref_parseDataRange_len_lt h1; have := ref_parseSWRLDArg_len_lt h2
    have := ref_expectRParenTok_len_lt h3; simp only [List.length_cons]; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
    obtain ⟨⟨_, _, _⟩, h3, h⟩ := except_bind_ok h; obtain ⟨_, h4, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    have := ref_parseObjProp_len_lt h1; have := ref_parseSWRLIArg_len_lt h2
    have := ref_parseSWRLIArg_len_lt h3; have := ref_expectRParenTok_len_lt h4
    simp only [List.length_cons]; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
    obtain ⟨⟨_, _, _⟩, h3, h⟩ := except_bind_ok h; obtain ⟨_, h4, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    have := ref_parseIRI_len_lt h1; have := ref_parseSWRLIArg_len_lt h2
    have := ref_parseSWRLDArg_len_lt h3; have := ref_expectRParenTok_len_lt h4
    simp only [List.length_cons]; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
    obtain ⟨_, h3, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    have := ref_parseSWRLIArg_len_lt h1; have := ref_parseSWRLIArg_len_lt h2
    have := ref_expectRParenTok_len_lt h3; simp only [List.length_cons]; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
    obtain ⟨_, h3, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    have := ref_parseSWRLIArg_len_lt h1; have := ref_parseSWRLIArg_len_lt h2
    have := ref_expectRParenTok_len_lt h3; simp only [List.length_cons]; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    have hlt1 := ref_parseIRI_len_lt h1
    have hlt2 : ∀ (n : Nat) acc ts1 st1 xs rem1 st2, ts1.length ≤ n →
        FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseSWRLDArg
          (fun _ _ _ _ _ => ref_parseSWRLDArg_len_lt) acc ts1 st1 = .ok (xs, rem1, st2) →
        rem1.length < ts1.length := by
      intro n; induction n with
      | zero =>
        intro acc ts1 st1 xs rem1 st2 hle hm
        cases ts1 with
        | nil =>
          rw [FunctionalSyntax.parseManyUntilRParen.eq_def] at hm; dsimp only at hm
          split at hm; · cases hm
          rename_i a r1 s1 hp; have := ref_parseSWRLDArg_len_lt hp; simp at this
        | cons _ _ => simp at hle
      | succ n ih =>
        intro acc ts1 st1 xs rem1 st2 hle hm
        rw [FunctionalSyntax.parseManyUntilRParen.eq_def] at hm
        split at hm
        · injection hm with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
        · split at hm; · cases hm
          rename_i a r1 s1 hp
          have ha := ref_parseSWRLDArg_len_lt hp
          exact Nat.lt_trans (ih _ _ _ _ _ _ (by omega) hm) ha
    have := hlt2 _ _ _ _ _ _ _ (Nat.le_refl _) h2
    simp only [List.length_cons]; omega

private theorem ref_parseDataRange_inter (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseDataRange (.keyword "DataIntersectionOf" :: rest) st =
      match rest with
      | .lparen :: r =>
        match FunctionalSyntax.parseDataRange r st with
        | .error e => .error e
        | .ok (d1, rem1, st1) =>
          match FunctionalSyntax.parseDataRange rem1 st1 with
          | .error e => .error e
          | .ok (d2, rem2, st2) =>
            match refDataRangesLoop [] rem2 st2 with
            | .error e => .error e
            | .ok (ds, rem3, st3) => .ok (foldDataIntersection d1 d2 ds, rem3, st3)
      | _ => .error "expected '(' after DataIntersectionOf" := by
  unfold FunctionalSyntax.parseDataRange
  rw [FunctionalSyntax.parseDataRangeCore.eq_def]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen =>
      simp only
      cases hc1 : FunctionalSyntax.parseDataRangeCore r st with
      | error _ => rfl
      | ok q1 =>
        rcases q1 with ⟨d1, ⟨rem1, h1⟩, st1⟩; simp only
        cases hc2 : FunctionalSyntax.parseDataRangeCore rem1 st1 with
        | error _ => rfl
        | ok q2 =>
          rcases q2 with ⟨d2, ⟨rem2, h2⟩, st2⟩; simp only
          have hloop := refDataRangesLoop_eq_strip (r.length + 2) [] rem2 (by omega) st2
          cases hl : FunctionalSyntax.parseDataRangesLoop (r.length + 2) [] rem2 (by omega) st2 with
          | error e => rw [hl] at hloop; rw [← hloop]; rfl
          | ok q3 =>
            rcases q3 with ⟨ds, ⟨rem3, h3⟩, st3⟩
            rw [hl] at hloop; rw [← hloop]; rfl
    | _ => rfl

private theorem ref_parseDataRange_union (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseDataRange (.keyword "DataUnionOf" :: rest) st =
      match rest with
      | .lparen :: r =>
        match FunctionalSyntax.parseDataRange r st with
        | .error e => .error e
        | .ok (d1, rem1, st1) =>
          match FunctionalSyntax.parseDataRange rem1 st1 with
          | .error e => .error e
          | .ok (d2, rem2, st2) =>
            match refDataRangesLoop [] rem2 st2 with
            | .error e => .error e
            | .ok (ds, rem3, st3) => .ok (foldDataUnion d1 d2 ds, rem3, st3)
      | _ => .error "expected '(' after DataUnionOf" := by
  unfold FunctionalSyntax.parseDataRange
  rw [FunctionalSyntax.parseDataRangeCore.eq_def]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen =>
      simp only
      cases hc1 : FunctionalSyntax.parseDataRangeCore r st with
      | error _ => rfl
      | ok q1 =>
        rcases q1 with ⟨d1, ⟨rem1, h1⟩, st1⟩; simp only
        cases hc2 : FunctionalSyntax.parseDataRangeCore rem1 st1 with
        | error _ => rfl
        | ok q2 =>
          rcases q2 with ⟨d2, ⟨rem2, h2⟩, st2⟩; simp only
          have hloop := refDataRangesLoop_eq_strip (r.length + 2) [] rem2 (by omega) st2
          cases hl : FunctionalSyntax.parseDataRangesLoop (r.length + 2) [] rem2 (by omega) st2 with
          | error e => rw [hl] at hloop; rw [← hloop]; rfl
          | ok q3 =>
            rcases q3 with ⟨ds, ⟨rem3, h3⟩, st3⟩
            rw [hl] at hloop; rw [← hloop]; rfl
    | _ => rfl

private theorem ref_parseDataRange_comp (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseDataRange (.keyword "DataComplementOf" :: rest) st =
      match rest with
      | .lparen :: r =>
        match FunctionalSyntax.parseDataRange r st with
        | .error e => .error e
        | .ok (d, rem1, st1) =>
          match rem1 with
          | .rparen :: rem2 => .ok (.complement d, rem2, st1)
          | t :: _ => .error s!"expected ')' after DataComplementOf, got {repr t}"
          | [] => .error "unexpected end of input (expected ')' after DataComplementOf)"
      | _ => .error "expected '(' after DataComplementOf" := by
  unfold FunctionalSyntax.parseDataRange
  rw [FunctionalSyntax.parseDataRangeCore.eq_def]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen =>
      simp only
      cases hc : FunctionalSyntax.parseDataRangeCore r st with
      | error _ => rfl
      | ok q =>
        rcases q with ⟨d, ⟨rem1, h1⟩, st1⟩; simp only
        cases rem1 with
        | nil => rfl
        | cons t2 r2 => cases t2 <;> rfl
    | _ => rfl

private theorem ref_parseDataRange_oneOf (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseDataRange (.keyword "DataOneOf" :: rest) st =
      match rest with
      | .lparen :: r =>
        match FunctionalSyntax.parseLiteral r st with
        | .error e => .error e
        | .ok (l1, rem1, st1) =>
          match FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseLiteral
              (fun _ _ _ _ _ => ref_parseLiteral_len_lt) [] rem1 st1 with
          | .error e => .error e
          | .ok (ls, rem2, st2) => .ok (.oneOf (l1 :: ls), rem2, st2)
      | _ => .error "expected '(' after DataOneOf" := by
  unfold FunctionalSyntax.parseDataRange
  rw [FunctionalSyntax.parseDataRangeCore.eq_def]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen =>
      simp only
      split
      · rename_i e h
        split at h
        · rename_i e' hl; rw [hl]; injection h with he; subst he; rfl
        · rename_i l1 rem1 st1 hl; rw [hl]; dsimp only
          split at h
          · rename_i e' hm; rw [hm]; injection h with he; subst he; rfl
          · cases h
      · rename_i d rem st' h
        split at h; · cases h
        rename_i l1 rem1 st1 hl; rw [hl]; dsimp only
        split at h; · cases h
        rename_i ls rem2 st2 hm; rw [hm]
        injection h with h'; cases h'; rfl
    | _ => rfl

private theorem ref_parseDataRange_restr (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseDataRange (.keyword "DatatypeRestriction" :: rest) st =
      match rest with
      | .lparen :: r =>
        match FunctionalSyntax.parseIRI r st with
        | .error e => .error e
        | .ok (dt, rem1, st1) =>
          match FunctionalSyntax.parseFacetPair rem1 st1 with
          | .error e => .error e
          | .ok (f1, rem2, st2) =>
            match FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseFacetPair
                (fun _ _ _ _ _ => ref_parseFacetPair_len_lt) [] rem2 st2 with
            | .error e => .error e
            | .ok (fs, rem3, st3) => .ok (.restriction dt (f1 :: fs), rem3, st3)
      | _ => .error "expected '(' after DatatypeRestriction" := by
  unfold FunctionalSyntax.parseDataRange
  rw [FunctionalSyntax.parseDataRangeCore.eq_def]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen =>
      simp only
      split
      · rename_i e h
        split at h
        · rename_i e' hi; rw [hi]; injection h with he; subst he; rfl
        · rename_i dt rem1 st1 hi; rw [hi]; dsimp only
          split at h
          · rename_i e' hf; rw [hf]; injection h with he; subst he; rfl
          · rename_i f1 rem2 st2 hf; rw [hf]; dsimp only
            split at h
            · rename_i e' hm; rw [hm]; injection h with he; subst he; rfl
            · cases h
      · rename_i d rem st' h
        split at h; · cases h
        rename_i dt rem1 st1 hi; rw [hi]; dsimp only
        split at h; · cases h
        rename_i f1 rem2 st2 hf; rw [hf]; dsimp only
        split at h; · cases h
        rename_i fs rem3 st3 hm; rw [hm]
        injection h with h'; cases h'; rfl
    | _ => rfl

private theorem ref_parseDataRange_other {ts : List Token} (st : ExpandState)
    (h1 : ∀ r, ts ≠ .keyword "DataIntersectionOf" :: r)
    (h2 : ∀ r, ts ≠ .keyword "DataUnionOf" :: r)
    (h3 : ∀ r, ts ≠ .keyword "DataComplementOf" :: r)
    (h4 : ∀ r, ts ≠ .keyword "DataOneOf" :: r)
    (h5 : ∀ r, ts ≠ .keyword "DatatypeRestriction" :: r) :
    FunctionalSyntax.parseDataRange ts st =
      (FunctionalSyntax.parseIRI ts st >>= fun (dt, rem, st') => .ok (.datatype dt, rem, st')) := by
  have hcore_eq : FunctionalSyntax.parseDataRangeCore ts st =
      match hi : FunctionalSyntax.parseIRI ts st with
      | .error e => .error e
      | .ok (dt, rem, st') => .ok (.datatype dt, ⟨rem, ref_parseIRI_len_lt hi⟩, st') := by
    rw [FunctionalSyntax.parseDataRangeCore.eq_def]
    split
    all_goals first
      | exact False.elim (h1 _ rfl)
      | exact False.elim (h2 _ rfl)
      | exact False.elim (h3 _ rfl)
      | exact False.elim (h4 _ rfl)
      | exact False.elim (h5 _ rfl)
      | rfl
  unfold FunctionalSyntax.parseDataRange
  rw [hcore_eq]
  simp only [bind, Except.bind]
  split
  · rename_i e h
    split at h
    · rename_i e' hi; rw [hi]; injection h with he; subst he; rfl
    · cases h
  · rename_i d rem st' h
    split at h; · cases h
    rename_i dt rem1 st1 hi; rw [hi]
    injection h with h'; cases h'; rfl

/-- Mutual strong-induction simulation of `parseDataRangeCore` and `parseDataRangeListCore`. -/
private theorem parseDataRange_mutual_sim {src : String} {len : Nat} :
    ∀ (n : Nat),
      (∀ {stF : ParseState} {cs : List Char} {stR : ExpandState}
        (hrel : StreamStateRel src len stF cs stR),
        len - stF.pos ≤ n →
        SimStep src len stF.docId cs stR
          (stripNext (parseDataRangeCore src len stF hrel.peekValid))
          (fun ts => FunctionalSyntax.parseDataRange ts stR)) ∧
      (∀ {stF : ParseState} {cs : List Char} {stR : ExpandState}
        (hrel : StreamStateRel src len stF cs stR) (acc : Array DataRange),
        len - stF.pos ≤ n →
        SimStep src len stF.docId cs stR
          (stripNext (parseDataRangeListCore src len stF hrel.peekValid acc))
          (fun ts => refDataRangesLoop acc.toList.reverse ts stR)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hcore : ∀ {stF : ParseState} {cs : List Char} {stR : ExpandState}
        (hrel : StreamStateRel src len stF cs stR),
        len - stF.pos ≤ n →
        SimStep src len stF.docId cs stR
          (stripNext (parseDataRangeCore src len stF hrel.peekValid))
          (fun ts => FunctionalSyntax.parseDataRange ts stR) := by
      intro stF cs stR hrel hle
      have ⟨hp_ok, _⟩ := peek_rel hrel
      cases hp : peek src len stF with
      | error e =>
        have hEqF : stripNext (parseDataRangeCore src len stF hrel.peekValid) = .error e := by
          rw [parseDataRangeCore.eq_def]
          split
          · rename_i e' h'; rw [hp] at h'; injection h' with he; subst he; rfl
          · rename_i _ _ h'; rw [hp] at h'; cases h'
          · rename_i _ h'; rw [hp] at h'; cases h'
        rw [hEqF]; exact simStep_of_peek_error hrel hp
      | ok pr =>
        rcases pr with ⟨opt, st1⟩
        obtain ⟨hrel1, hdoc1, hp_none, hp_some⟩ := hp_ok opt st1 hp
        have hpeq1 := peek_pos_eq hp
        cases opt with
        | none =>
          have hnone := hp_none rfl
          have hnil := tokenizeCharsGo_eq_nil_iff.mpr hnone
          have ⟨eF, hnF, _⟩ := ((nextTok_rel hrel1).2 [] hnil).1 rfl
          have hEqF : stripNext (parseDataRangeCore src len stF hrel.peekValid) = .error eF := by
            rw [parseDataRangeCore.eq_def]
            split
            · rename_i _ h'; rw [hp] at h'; cases h'
            · rename_i _ _ h'; rw [hp] at h'; cases h'
            · rename_i st1' h'
              rw [hp] at h'; injection h' with h''; injection h'' with _ hs; subst hs
              dsimp only; split
              · rename_i e' hi
                unfold FunctionalSyntaxFast.parseIRI at hi; rw [hnF] at hi
                injection hi with he; subst he; rfl
              · rename_i _ _ hi
                unfold FunctionalSyntaxFast.parseIRI at hi; rw [hnF] at hi; cases hi
          rw [hEqF]
          have hr_nil : FunctionalSyntax.parseDataRange [] stR =
              .error "unexpected end of Functional Syntax input (expected IRI)" := by
            unfold FunctionalSyntax.parseDataRange; rw [FunctionalSyntax.parseDataRangeCore.eq_def]; rfl
          exact simStep_of_peek_none_error hrel hp hr_nil (ne_iriExpansionError_of_char0 (by decide))
        | some tok =>
          obtain ⟨hpk1, restCs, href, _, htwf⟩ := hp_some tok rfl
          obtain ⟨restCs', href', _, hrel2⟩ := consumePeeked_rel hrel1 hpk1
          have hst2_next : nextTok src len st1 = .ok (tok, { st1 with pos := tok.nextPos, peeked := none }) := by
            unfold nextTok; rw [hpk1]
          have hlt2 : len - ({ st1 with pos := tok.nextPos, peeked := none } : ParseState).pos < len - stF.pos := by
            have := nextTok_pos_lt hrel1.peekValid hst2_next; omega
          have hdoc2 : ({ st1 with pos := tok.nextPos, peeked := none } : ParseState).docId = stF.docId := hdoc1
          -- Helper for reducing `parseDataRangeCore` on a known keyword branch once `expectLParen` is split
          if hkw : tok.kw = .kwDataIntersectionOf then
            have htref := (tok_kw_eq_iff htwf .kwDataIntersectionOf "DataIntersectionOf" rfl).mp
              (beq_iff_eq.mpr hkw)
            rw [htref] at href'
            refine simStep_after_peek href' ?_ (fun rem => ref_parseDataRange_inter rem stR)
            refine simStep_lparen_dep (errNoLParen := "expected '(' after DataIntersectionOf")
              hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
              (fun e hlp => ?_) (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
            · rw [parseDataRangeCore.eq_def]; split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i tok' st1' h'
                rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                injection ht with ht'; subst ht'; subst hs
                dsimp only; rw [hkw]; dsimp only
                split
                · rename_i _ h2; rw [hst2_next] at h2; cases h2
                · rename_i _ st2' h2
                  rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                  split
                  · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                  · rename_i _ h3; rw [hlp] at h3; cases h3
              · rename_i _ h'; rw [hp] at h'; cases h'
            · have hlt3 := (expectLParen_pos_valid hrel2.peekValid hlp).1
              have hEqF : stripNext (parseDataRangeCore src len stF hrel.peekValid) =
                  match parseDataRangeListCore src len st3 hrel3.peekValid #[] with
                  | .error e => .error e
                  | .ok (ds, ⟨st4, _, _⟩) =>
                    if ds.length < 2 then .error "DataIntersectionOf requires at least 2 arguments"
                    else .ok (foldDataIntersect ds, st4) := by
                rw [parseDataRangeCore.eq_def]; split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i tok' st1' h'
                  rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                  injection ht with ht'; subst ht'; subst hs
                  dsimp only; rw [hkw]; dsimp only
                  split
                  · rename_i _ h2; rw [hst2_next] at h2; cases h2
                  · rename_i _ st2' h2
                    rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                    split
                    · rename_i _ h3; rw [hlp] at h3; cases h3
                    · rename_i st3' h3
                      rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                      cases parseDataRangeListCore src len st3 hrel3.peekValid #[] with
                      | error _ => rfl
                      | ok qr =>
                        rcases qr with ⟨ds, ⟨st4, _, _⟩⟩
                        by_cases h2' : ds.length < 2 <;> simp [h2', stripNext]
                · rename_i _ h'; rw [hp] at h'; cases h'
              rw [hEqF]
              have hlist := (ih (len - st3.pos) (by omega)).2 hrel3 #[] (Nat.le_refl _)
              rw [hdoc3] at hlist
              exact simStep_dataRangeNary hrel3 foldDataIntersect_eq hlist
          else if hkw2 : tok.kw = .kwDataUnionOf then
            have htref := (tok_kw_eq_iff htwf .kwDataUnionOf "DataUnionOf" rfl).mp
              (beq_iff_eq.mpr hkw2)
            rw [htref] at href'
            refine simStep_after_peek href' ?_ (fun rem => ref_parseDataRange_union rem stR)
            refine simStep_lparen_dep (errNoLParen := "expected '(' after DataUnionOf")
              hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
              (fun e hlp => ?_) (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
            · rw [parseDataRangeCore.eq_def]; split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i tok' st1' h'
                rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                injection ht with ht'; subst ht'; subst hs
                dsimp only; rw [hkw2]; dsimp only
                split
                · rename_i _ h2; rw [hst2_next] at h2; cases h2
                · rename_i _ st2' h2
                  rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                  split
                  · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                  · rename_i _ h3; rw [hlp] at h3; cases h3
              · rename_i _ h'; rw [hp] at h'; cases h'
            · have hlt3 := (expectLParen_pos_valid hrel2.peekValid hlp).1
              have hEqF : stripNext (parseDataRangeCore src len stF hrel.peekValid) =
                  match parseDataRangeListCore src len st3 hrel3.peekValid #[] with
                  | .error e => .error e
                  | .ok (ds, ⟨st4, _, _⟩) =>
                    if ds.length < 2 then .error "DataUnionOf requires at least 2 arguments"
                    else .ok (foldDataUnite ds, st4) := by
                rw [parseDataRangeCore.eq_def]; split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i tok' st1' h'
                  rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                  injection ht with ht'; subst ht'; subst hs
                  dsimp only; rw [hkw2]; dsimp only
                  split
                  · rename_i _ h2; rw [hst2_next] at h2; cases h2
                  · rename_i _ st2' h2
                    rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                    split
                    · rename_i _ h3; rw [hlp] at h3; cases h3
                    · rename_i st3' h3
                      rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                      cases parseDataRangeListCore src len st3 hrel3.peekValid #[] with
                      | error _ => rfl
                      | ok qr =>
                        rcases qr with ⟨ds, ⟨st4, _, _⟩⟩
                        by_cases h2' : ds.length < 2 <;> simp [h2', stripNext]
                · rename_i _ h'; rw [hp] at h'; cases h'
              rw [hEqF]
              have hlist := (ih (len - st3.pos) (by omega)).2 hrel3 #[] (Nat.le_refl _)
              rw [hdoc3] at hlist
              exact simStep_dataRangeNary hrel3 foldDataUnite_eq hlist
          else if hkw3 : tok.kw = .kwDataComplementOf then
            have htref := (tok_kw_eq_iff htwf .kwDataComplementOf "DataComplementOf" rfl).mp
              (beq_iff_eq.mpr hkw3)
            rw [htref] at href'
            refine simStep_after_peek href' ?_ (fun rem => ref_parseDataRange_comp rem stR)
            refine simStep_lparen_dep (errNoLParen := "expected '(' after DataComplementOf")
              hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
              (fun e hlp => ?_) (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
            · rw [parseDataRangeCore.eq_def]; split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i tok' st1' h'
                rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                injection ht with ht'; subst ht'; subst hs
                dsimp only; rw [hkw3]; dsimp only
                split
                · rename_i _ h2; rw [hst2_next] at h2; cases h2
                · rename_i _ st2' h2
                  rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                  split
                  · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                  · rename_i _ h3; rw [hlp] at h3; cases h3
              · rename_i _ h'; rw [hp] at h'; cases h'
            · have hlt3 := (expectLParen_pos_valid hrel2.peekValid hlp).1
              have hEqF : stripNext (parseDataRangeCore src len stF hrel.peekValid) =
                  match stripNext (parseDataRangeCore src len st3 hrel3.peekValid) with
                  | .error e => .error e
                  | .ok (d, st4) =>
                    match expectRParen src len st4 with
                    | .error e => .error e
                    | .ok ((), st5) => .ok (.complement d, st5) := by
                rw [parseDataRangeCore.eq_def]; split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i tok' st1' h'
                  rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                  injection ht with ht'; subst ht'; subst hs
                  dsimp only; rw [hkw3]; dsimp only
                  split
                  · rename_i _ h2; rw [hst2_next] at h2; cases h2
                  · rename_i _ st2' h2
                    rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                    split
                    · rename_i _ h3; rw [hlp] at h3; cases h3
                    · rename_i st3' h3
                      rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                      cases parseDataRangeCore src len st3 hrel3.peekValid with
                      | error _ => rfl
                      | ok qr =>
                        rcases qr with ⟨d, ⟨st4, _, _⟩⟩
                        dsimp only
                        unfold stripNext
                        split
                        · rename_i e h
                          split at h
                          · rename_i e' hrp; simp only [hrp]; injection h with he; subst he; rfl
                          · cases h
                        · rename_i d' st5' h
                          split at h; · cases h
                          rename_i st5 hrp; simp only [hrp]; injection h with h'; cases h'; rfl
                · rename_i _ h'; rw [hp] at h'; cases h'
              rw [hEqF]
              have hd := (ih (len - st3.pos) (by omega)).1 hrel3 (Nat.le_refl _)
              rw [hdoc3] at hd
              have hcomp := simStep_dep_bind
                (resF := match stripNext (parseDataRangeCore src len st3 hrel3.peekValid) with
                  | .error e => .error e
                  | .ok (d, st4) =>
                    match expectRParen src len st4 with
                    | .error e => .error e
                    | .ok ((), st5) => .ok (DataRange.complement d, st5))
                (fR := fun d rem1 st1 => match rem1 with
                  | .rparen :: rem2 => .ok (DataRange.complement d, rem2, st1)
                  | t :: _ => .error s!"expected ')' after DataComplementOf, got {repr t}"
                  | [] => .error "unexpected end of input (expected ')' after DataComplementOf)")
                hd (fun e h => by rw [h]) (fun d st4 cs4 stR4 h hrel4 hdoc4 => by
                  rw [h]
                  exact simStep_close_rparen_inline hrel4 hdoc4 (DataRange.complement d)
                    (fun t => s!"expected ')' after DataComplementOf, got {repr t}")
                    "unexpected end of input (expected ')' after DataComplementOf)"
                    (fun t h' => ne_iriExpansionError_of_prefix (p := "expected ')' after DataComplementOf, got ")
                      ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h'))
                    (ne_iriExpansionError_of_char0 (by decide)))
              refine simStep_congr_ref hcomp fun ts => ?_
              cases FunctionalSyntax.parseDataRange ts stR with
              | error _ => rfl
              | ok q => rcases q with ⟨_, _, _⟩; rfl
          else if hkw4 : tok.kw = .kwDataOneOf then
            have htref := (tok_kw_eq_iff htwf .kwDataOneOf "DataOneOf" rfl).mp
              (beq_iff_eq.mpr hkw4)
            rw [htref] at href'
            refine simStep_after_peek href' ?_ (fun rem => ref_parseDataRange_oneOf rem stR)
            refine simStep_lparen_dep (errNoLParen := "expected '(' after DataOneOf")
              hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
              (fun e hlp => ?_) (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
            · rw [parseDataRangeCore.eq_def]; split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i tok' st1' h'
                rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                injection ht with ht'; subst ht'; subst hs
                dsimp only; rw [hkw4]; dsimp only
                split
                · rename_i _ h2; rw [hst2_next] at h2; cases h2
                · rename_i _ st2' h2
                  rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                  split
                  · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                  · rename_i _ h3; rw [hlp] at h3; cases h3
              · rename_i _ h'; rw [hp] at h'; cases h'
            · have hEqF : stripNext (parseDataRangeCore src len stF hrel.peekValid) =
                  (parseAtLeastOne "DataOneOf" FunctionalSyntaxFast.parseLiteral src len
                    (fun _ _ _ hpk' h => parseLiteral_pos_valid hpk' h) st3 hrel3.peekValid >>=
                    fun (ls, st4) => .ok (.oneOf ls, st4)) := by
                rw [parseDataRangeCore.eq_def]; split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i tok' st1' h'
                  rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                  injection ht with ht'; subst ht'; subst hs
                  dsimp only; rw [hkw4]; dsimp only
                  split
                  · rename_i _ h2; rw [hst2_next] at h2; cases h2
                  · rename_i _ st2' h2
                    rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                    split
                    · rename_i _ h3; rw [hlp] at h3; cases h3
                    · rename_i st3' h3
                      rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                      split
                      · rename_i e hm; (conv => rhs; rw [hm]); rfl
                      · rename_i ls st4 hm; (conv => rhs; rw [hm]); rfl
                · rename_i _ h'; rw [hp] at h'; cases h'
              rw [hEqF]
              have h1 := parseAtLeastOne_sim (what := "DataOneOf")
                (pF := FunctionalSyntaxFast.parseLiteral)
                (hpF := fun _ _ _ hpk' h => parseLiteral_pos_valid hpk' h)
                (pR := FunctionalSyntax.parseLiteral)
                (hdecR := fun _ _ _ _ _ => ref_parseLiteral_len_lt)
                (fun st => by simp [FunctionalSyntax.parseLiteral]; exact ne_iriExpansionError_of_char0 (by decide))
                (fun r st => ⟨fun h => ne_iriExpansionError_of_prefix (p := "expected string literal, got ")
                    ⟨by decide, by decide⟩ (by simpa [FunctionalSyntax.parseLiteral, toString, String.append_assoc] using h),
                  fun _ _ _ h => by simp [FunctionalSyntax.parseLiteral] at h⟩)
                (fun st' cs' stR' hrel' hdoc' => parseLiteral_sim_doc hrel' hdoc')
                hrel3 hdoc3
              refine simStep_congr_ref (simStep_map DataRange.oneOf h1) fun ts => ?_
              simp only [bind, Except.bind]
              cases FunctionalSyntax.parseLiteral ts stR with
              | error _ => rfl
              | ok q1 =>
                rcases q1 with ⟨l1, rem1, st1'⟩; dsimp only
                cases FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseLiteral
                  (fun _ _ _ _ _ => ref_parseLiteral_len_lt) [] rem1 st1' with
                | error _ => rfl
                | ok q2 => rcases q2 with ⟨_, _, _⟩; rfl
          else if hkw5 : tok.kw = .kwDatatypeRestriction then
            have htref := (tok_kw_eq_iff htwf .kwDatatypeRestriction "DatatypeRestriction" rfl).mp
              (beq_iff_eq.mpr hkw5)
            rw [htref] at href'
            refine simStep_after_peek href' ?_ (fun rem => ref_parseDataRange_restr rem stR)
            refine simStep_lparen_dep (errNoLParen := "expected '(' after DatatypeRestriction")
              hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
              (fun e hlp => ?_) (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
            · rw [parseDataRangeCore.eq_def]; split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i tok' st1' h'
                rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                injection ht with ht'; subst ht'; subst hs
                dsimp only; rw [hkw5]; dsimp only
                split
                · rename_i _ h2; rw [hst2_next] at h2; cases h2
                · rename_i _ st2' h2
                  rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                  split
                  · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                  · rename_i _ h3; rw [hlp] at h3; cases h3
              · rename_i _ h'; rw [hp] at h'; cases h'
            · have hrest_step := simStep_dep_bind
                (resF := stripNext (parseDataRangeCore src len stF hrel.peekValid))
                (fR := fun dt rem1 st1 =>
                  match FunctionalSyntax.parseFacetPair rem1 st1 with
                  | .error e => .error e
                  | .ok (f1, rem2, st2) =>
                    match FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseFacetPair
                        (fun _ _ _ _ _ => ref_parseFacetPair_len_lt) [] rem2 st2 with
                    | .error e => .error e
                    | .ok (fs, rem3, st3) => .ok (.restriction dt (f1 :: fs), rem3, st3))
                (parseIRI_sim_doc hrel3 hdoc3) (fun e hdt => ?_)
                (fun dt st4 cs4 stR4 hdt hrel4 hdoc4 => ?_)
              · refine simStep_congr_ref hrest_step fun ts => ?_
                cases FunctionalSyntax.parseIRI ts stR with
                | error _ => rfl
                | ok q => rcases q with ⟨_, _, _⟩; rfl
              · rw [parseDataRangeCore.eq_def]; split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i tok' st1' h'
                  rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                  injection ht with ht'; subst ht'; subst hs
                  dsimp only; rw [hkw5]; dsimp only
                  split
                  · rename_i _ h2; rw [hst2_next] at h2; cases h2
                  · rename_i _ st2' h2
                    rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                    split
                    · rename_i _ h3; rw [hlp] at h3; cases h3
                    · rename_i st3' h3
                      rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                      split
                      · rename_i e' h4; rw [hdt] at h4; injection h4 with he; subst he; rfl
                      · rename_i _ _ h4; rw [hdt] at h4; cases h4
                · rename_i _ h'; rw [hp] at h'; cases h'
              · have hEqF : stripNext (parseDataRangeCore src len stF hrel.peekValid) =
                    (parseAtLeastOne "DatatypeRestriction" FunctionalSyntaxFast.parseFacetPair src len
                      (fun _ _ _ hpk' h => parseFacetPair_pos_valid hpk' h) st4 hrel4.peekValid >>=
                      fun (fs, st5) => .ok (.restriction dt fs, st5)) := by
                  rw [parseDataRangeCore.eq_def]; split
                  · rename_i _ h'; rw [hp] at h'; cases h'
                  · rename_i tok' st1' h'
                    rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                    injection ht with ht'; subst ht'; subst hs
                    dsimp only; rw [hkw5]; dsimp only
                    split
                    · rename_i _ h2; rw [hst2_next] at h2; cases h2
                    · rename_i _ st2' h2
                      rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                      split
                      · rename_i _ h3; rw [hlp] at h3; cases h3
                      · rename_i st3' h3
                        rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                        split
                        · rename_i _ h4; rw [hdt] at h4; cases h4
                        · rename_i dt' st4' h4
                          rw [hdt] at h4; injection h4 with h4'; injection h4' with hdt' hs4
                          subst hdt'; subst hs4
                          split
                          · rename_i e hm; (conv => rhs; rw [hm]); rfl
                          · rename_i fs st5 hm; (conv => rhs; rw [hm]); rfl
                  · rename_i _ h'; rw [hp] at h'; cases h'
                rw [hEqF]
                have h1 := parseAtLeastOne_sim (what := "DatatypeRestriction")
                  (pF := FunctionalSyntaxFast.parseFacetPair)
                  (hpF := fun _ _ _ hpk' h => parseFacetPair_pos_valid hpk' h)
                  (pR := FunctionalSyntax.parseFacetPair)
                  (hdecR := fun _ _ _ _ _ => ref_parseFacetPair_len_lt)
                  (fun st => by simp [FunctionalSyntax.parseFacetPair, FunctionalSyntax.parseIRI, bind, Except.bind]
                                exact ne_iriExpansionError_of_char0 (by decide))
                  (fun r st => ⟨fun h => ne_iriExpansionError_of_prefix (p := "expected IRI, got ")
                      ⟨by decide, by decide⟩ (by simpa [FunctionalSyntax.parseFacetPair, FunctionalSyntax.parseIRI, bind, Except.bind, toString, String.append_assoc] using h),
                    fun _ _ _ h => by simp [FunctionalSyntax.parseFacetPair, FunctionalSyntax.parseIRI, bind, Except.bind] at h⟩)
                  (fun st' cs' stR' hrel' hdoc' => parseFacetPair_sim hrel' hdoc')
                  hrel4 hdoc4
                refine simStep_congr_ref (simStep_map (DataRange.restriction dt) h1) fun ts => ?_
                simp only [bind, Except.bind]
                cases FunctionalSyntax.parseFacetPair ts stR4 with
                | error _ => rfl
                | ok q1 =>
                  rcases q1 with ⟨f1, rem1, st1'⟩; dsimp only
                  cases FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseFacetPair
                    (fun _ _ _ _ _ => ref_parseFacetPair_len_lt) [] rem1 st1' with
                  | error _ => rfl
                  | ok q2 => rcases q2 with ⟨_, _, _⟩; rfl
          else
            have hne_kw : tokToRef src tok ≠ .keyword "DataIntersectionOf" ∧
                tokToRef src tok ≠ .keyword "DataUnionOf" ∧
                tokToRef src tok ≠ .keyword "DataComplementOf" ∧
                tokToRef src tok ≠ .keyword "DataOneOf" ∧
                tokToRef src tok ≠ .keyword "DatatypeRestriction" :=
              ⟨fun h => hkw (kwTag_eq_of_beq ((tok_kw_eq_iff htwf .kwDataIntersectionOf "DataIntersectionOf" rfl).mpr h)),
               fun h => hkw2 (kwTag_eq_of_beq ((tok_kw_eq_iff htwf .kwDataUnionOf "DataUnionOf" rfl).mpr h)),
               fun h => hkw3 (kwTag_eq_of_beq ((tok_kw_eq_iff htwf .kwDataComplementOf "DataComplementOf" rfl).mpr h)),
               fun h => hkw4 (kwTag_eq_of_beq ((tok_kw_eq_iff htwf .kwDataOneOf "DataOneOf" rfl).mpr h)),
               fun h => hkw5 (kwTag_eq_of_beq ((tok_kw_eq_iff htwf .kwDatatypeRestriction "DatatypeRestriction" rfl).mpr h))⟩
            have hEqF : stripNext (parseDataRangeCore src len stF hrel.peekValid) =
                (FunctionalSyntaxFast.parseIRI src len st1 >>= fun (iri, st2) => .ok (.datatype iri, st2)) := by
              rw [parseDataRangeCore.eq_def]; split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i tok' st1' h'
                rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                injection ht with ht'; subst ht'; subst hs
                dsimp only
                split
                · rename_i heq; exact False.elim (hkw heq)
                · rename_i heq; exact False.elim (hkw2 heq)
                · rename_i heq; exact False.elim (hkw3 heq)
                · rename_i heq; exact False.elim (hkw4 heq)
                · rename_i heq; exact False.elim (hkw5 heq)
                · split
                  · rename_i e hi; (conv => rhs; rw [hi]); rfl
                  · rename_i iri st2 hi; (conv => rhs; rw [hi]); simp [bind, Except.bind, stripNext]
              · rename_i _ h'; rw [hp] at h'; cases h'
            rw [hEqF]
            have him := simStep_map DataRange.datatype (parseIRI_sim_doc hrel1 hdoc1)
            refine ⟨fun v stF' hf => ?_, fun ts htok => ?_⟩
            · obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := him.1 v stF' hf
              refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
              obtain ⟨ts, htok, hr⟩ := hback remTs hrem
              cases ts with
              | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href] at hnone; cases hnone
              | cons t0 r0 =>
                obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
                rw [href] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
                subst ht
                refine ⟨tokToRef src tok :: r0, htok, ?_⟩
                dsimp only
                rw [ref_parseDataRange_other stR
                  (fun _ h => hne_kw.1 (by injection h))
                  (fun _ h => hne_kw.2.1 (by injection h))
                  (fun _ h => hne_kw.2.2.1 (by injection h))
                  (fun _ h => hne_kw.2.2.2.1 (by injection h))
                  (fun _ h => hne_kw.2.2.2.2 (by injection h))]
                exact hr
            · cases ts with
              | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href] at hnone; cases hnone
              | cons t0 r0 =>
                obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
                rw [href] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
                subst ht
                dsimp only
                rw [ref_parseDataRange_other stR
                  (fun _ h => hne_kw.1 (by injection h))
                  (fun _ h => hne_kw.2.1 (by injection h))
                  (fun _ h => hne_kw.2.2.1 (by injection h))
                  (fun _ h => hne_kw.2.2.2.1 (by injection h))
                  (fun _ h => hne_kw.2.2.2.2 (by injection h))]
                exact him.2 (tokToRef src tok :: r0) htok
    refine ⟨hcore, ?_⟩
    intro stF cs stR hrel acc hle
    have ⟨hp_ok, _⟩ := peek_rel hrel
    cases hp : peek src len stF with
    | error e =>
      have hEqF : stripNext (parseDataRangeListCore src len stF hrel.peekValid acc) = .error e := by
        rw [parseDataRangeListCore.eq_def]; split
        · rename_i e' h'; rw [hp] at h'; injection h' with he; subst he; rfl
        · rename_i _ _ h'; rw [hp] at h'; cases h'
        · rename_i _ h'; rw [hp] at h'; cases h'
      rw [hEqF]; exact simStep_of_peek_error hrel hp
    | ok pr =>
      rcases pr with ⟨opt, st1⟩
      obtain ⟨hrel1, hdoc1, hp_none, hp_some⟩ := hp_ok opt st1 hp
      have hpeq1 := peek_pos_eq hp
      cases opt with
      | none =>
        have hEqF : stripNext (parseDataRangeListCore src len stF hrel.peekValid acc) =
            .error "unexpected end of Functional Syntax input" := by
          rw [parseDataRangeListCore.eq_def]; split
          · rename_i _ h'; rw [hp] at h'; cases h'
          · rename_i _ _ h'; rw [hp] at h'; cases h'
          · rfl
        rw [hEqF]
        have hr_nil : refDataRangesLoop acc.toList.reverse [] stR =
            .error "unexpected end of Functional Syntax input (expected IRI)" := by
          rw [refDataRangesLoop_other _ [] stR (by simp)]
          unfold FunctionalSyntax.parseDataRange; rw [FunctionalSyntax.parseDataRangeCore.eq_def]; rfl
        exact simStep_of_peek_none_error hrel hp hr_nil (ne_iriExpansionError_of_char0 (by decide))
      | some tok =>
        obtain ⟨hpk1, restCs, href, _, htwf⟩ := hp_some tok rfl
        by_cases hrp : (tok.kind == .rparen) = true
        · have htref : tokToRef src tok = .rparen := by unfold tokToRef; rw [beq_iff_eq.mp hrp]
          obtain ⟨restCs', href', _, hrel2⟩ := consumePeeked_rel hrel1 hpk1
          rw [htref] at href'
          have hEqF : stripNext (parseDataRangeListCore src len stF hrel.peekValid acc) =
              .ok (acc.toList, { st1 with pos := tok.nextPos, peeked := none }) := by
            rw [parseDataRangeListCore.eq_def]; split
            · rename_i _ h'; rw [hp] at h'; cases h'
            · rename_i tok' st1' h'
              rw [hp] at h'; injection h' with h''; injection h'' with ht hs
              injection ht with ht'; subst ht'; subst hs
              simp [hrp, stripNext]
            · rename_i _ h'; rw [hp] at h'; cases h'
          rw [hEqF]
          have hpure : SimStep src len stF.docId restCs' stR
              (.ok (acc.toList, { st1 with pos := tok.nextPos, peeked := none }))
              (fun rem => .ok (acc.toList, rem, stR)) := by
            have hdoc2 : ({ st1 with pos := tok.nextPos, peeked := none } : ParseState).docId = stF.docId := hdoc1
            rw [← hdoc2]; exact simStep_pure hrel2 acc.toList
          exact simStep_after_peek href' hpure fun rem => by
            rw [refDataRangesLoop_rparen]; simp
        · have hrpf : (tok.kind == .rparen) = false := Bool.eq_false_iff.mpr hrp
          have hnrp : tokToRef src tok ≠ .rparen := fun h =>
            hrp (by rw [tokKind_of_tokToRef htwf h]; rfl)
          have hEqF : stripNext (parseDataRangeListCore src len stF hrel.peekValid acc) =
              match parseDataRangeCore src len st1 hrel1.peekValid with
              | .error e => .error e
              | .ok (d, ⟨st2, _, hpk2⟩) =>
                stripNext (parseDataRangeListCore src len st2 hpk2 (acc.push d)) := by
            rw [parseDataRangeListCore.eq_def]; split
            · rename_i _ h'; rw [hp] at h'; cases h'
            · rename_i tok' st1' h'
              rw [hp] at h'; injection h' with h''; injection h'' with ht hs
              injection ht with ht'; subst ht'; subst hs
              simp only [hrpf, Bool.false_eq_true, ↓reduceIte]
              cases hc : parseDataRangeCore src len st1 hrel1.peekValid with
              | error _ => rfl
              | ok qr =>
                rcases qr with ⟨d, ⟨st2, hlt2, hpk2⟩⟩; dsimp only
                cases parseDataRangeListCore src len st2 hpk2 (acc.push d) with
                | error _ => rfl
                | ok qr2 => rcases qr2 with ⟨ds, ⟨st3, _, _⟩⟩; rfl
            · rename_i _ h'; rw [hp] at h'; cases h'
          have hstep1 : SimStep src len stF.docId cs stR
              (stripNext (parseDataRangeCore src len st1 hrel1.peekValid))
              (fun ts => FunctionalSyntax.parseDataRange ts stR) := by
            have h := hcore hrel1 (by omega)
            rw [hdoc1] at h; exact h
          have hbind := simStep_dep_bind (resF := stripNext (parseDataRangeListCore src len stF hrel.peekValid acc))
            hstep1
            (fun e hc => by rw [hEqF, stripNext_is_error hc])
            (fun d st2 cs2 stR2 hc hrel2 hdoc2 => by
              obtain ⟨hlt2, hpk2, hc'⟩ := stripNext_is_ok hc
              rw [hEqF, hc']
              have hrec := (ih (len - st2.pos) (by omega)).2 hrel2 (acc.push d) (Nat.le_refl _)
              rw [hdoc2] at hrec
              have hacc : (acc.push d).toList.reverse = d :: acc.toList.reverse := by
                simp [Array.toList_push]
              rw [hacc] at hrec; exact hrec)
          refine ⟨fun v stF' hf => ?_, fun ts htok => ?_⟩
          · obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := hbind.1 v stF' hf
            refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
            obtain ⟨ts, htok, hr⟩ := hback remTs hrem
            cases ts with
            | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href] at hnone; cases hnone
            | cons t0 r0 =>
              obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
              rw [href] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
              subst ht
              refine ⟨tokToRef src tok :: r0, htok, ?_⟩
              dsimp only
              rw [refDataRangesLoop_other _ (tokToRef src tok :: r0) stR (fun _ h => hnrp (by injection h))]
              cases hdr : FunctionalSyntax.parseDataRange (tokToRef src tok :: r0) stR with
              | error e => simp [hdr] at hr
              | ok q => rcases q with ⟨_, _, _⟩; simpa [hdr] using hr
          · cases ts with
            | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href] at hnone; cases hnone
            | cons t0 r0 =>
              obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
              rw [href] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
              subst ht
              dsimp only
              rw [refDataRangesLoop_other _ (tokToRef src tok :: r0) stR (fun _ h => hnrp (by injection h))]
              have hb2 := hbind.2 (tokToRef src tok :: r0) htok
              cases hdr : FunctionalSyntax.parseDataRange (tokToRef src tok :: r0) stR with
              | error e => simpa [hdr] using hb2
              | ok q => rcases q with ⟨_, _, _⟩; simpa [hdr] using hb2

theorem parseDataRange_sim {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (FunctionalSyntaxFast.parseDataRange src len stF hrel.peekValid)
      (fun ts => FunctionalSyntax.parseDataRange ts stR) := by
  have h := (parseDataRange_mutual_sim (len - stF.pos)).1 hrel (Nat.le_refl _)
  rw [hdoc] at h
  refine simStep_congr_fast h ?_
  unfold FunctionalSyntaxFast.parseDataRange stripNext
  cases parseDataRangeCore src len stF hrel.peekValid with
  | error _ => rfl
  | ok pr => rcases pr with ⟨_, ⟨_, _, _⟩⟩; rfl

end Sabrina.OWL2.FunctionalSyntaxFast.Proofs