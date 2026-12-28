/-
Copyright (c) 2026 SABRINA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Proofs.Frontend.IO.FunctionalSyntaxFastSeqClass

/-!
# FunctionalSyntaxFast Sequential Equivalence — Items, Header, Body, Document (Step B3c-4)

Completes Step B3c by proving exact simulation for:
- `parseItem` / `parseItemCore` (all 39 top-level item keywords, excluding `Import`),
- `parsePrefixDecls`, `parseOptionalHeaderIRI`, and `parseHeader`,
- `parseBodySeqLoop` against `FunctionalSyntax.parseBodyItems`, and
- `parseDocumentWithIdWith docId input 1 minBytes minChunkBytes` against
  `FunctionalSyntax.parseDocumentWithId docId input` (exact `ParsedDocument` equality and exact
  `iriExpansionError` agreement).
-/

namespace Sabrina.OWL2.FunctionalSyntaxFast.Proofs

open Sabrina.OWL2
open Sabrina.OWL2.ByteScan (rawExtract)
open Sabrina.OWL2.FunctionalSyntax
  (Token ExpandState ParsedBodyItem ParsedDocument EntityDecl AnnotationAxiom expectRParenTok
   iriExpansionError defaultPrefixes iriExpansionBudget)
open Sabrina.OWL2.FunctionalSyntaxFast

/-! ### 1. Item Translation & Axiom-Shape Combinators -/

/-- Exact injection from `FunctionalSyntaxFast.ParsedItem` to `FunctionalSyntax.ParsedBodyItem`
    (all top-level body items except `Import`, which is handled directly in the body loops). -/
def parsedItemToRef : ParsedItem → ParsedBodyItem
  | .logical ax => .logical ax
  | .decl d => .decl d
  | .annot a => .annot a
  | .rule r => .rule r
  | .ontAnnot => .ontAnnot

theorem stepNext_error {α : Type} {p : Parser α}
    {hp : ∀ src len st x st', PeekValid len st → p src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st'}
    {src : String} {len : Nat} {st : ParseState} {hpk : PeekValid len st} {e : String}
    (h : p src len st = .error e) :
    stepNext p hp src len st hpk = .error e := by
  unfold stepNext; split
  · rename_i e' h'; rw [h] at h'; injection h' with he; subst he; rfl
  · rename_i _ _ h'; rw [h] at h'; cases h'

theorem stepNext_ok {α : Type} {p : Parser α}
    {hp : ∀ src len st x st', PeekValid len st → p src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st'}
    {src : String} {len : Nat} {st : ParseState} {hpk : PeekValid len st} {x : α} {st' : ParseState}
    (h : p src len st = .ok (x, st')) :
    stepNext p hp src len st hpk =
      .ok (x, ⟨st', (hp src len st x st' hpk h).1, (hp src len st x st' hpk h).2⟩) := by
  unfold stepNext; split
  · rename_i _ h'; rw [h] at h'; cases h'
  · rename_i x' st'' h'; rw [h] at h'; injection h' with h1; injection h1 with hx hs
    subst hx; subst hs; rfl

theorem stripNext_stepNext {α : Type} {p : Parser α}
    {hp : ∀ src len st x st', PeekValid len st → p src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st'}
    {src : String} {len : Nat} {st : ParseState} {hpk : PeekValid len st} :
    stripNext (stepNext p hp src len st hpk) = p src len st := by
  cases h : p src len st with
  | error e => rw [stepNext_error h]; rfl
  | ok q => rcases q with ⟨x, st'⟩; rw [stepNext_ok h]; rfl

theorem stripNext_parseClassExprCore {src : String} {len : Nat} {st : ParseState}
    {hpk : PeekValid len st} :
    stripNext (parseClassExprCore src len st hpk) =
      FunctionalSyntaxFast.parseClassExpr src len st hpk := by
  unfold FunctionalSyntaxFast.parseClassExpr stripNext
  cases parseClassExprCore src len st hpk with
  | error _ => rfl
  | ok pr => rcases pr with ⟨_, ⟨_, _, _⟩⟩; rfl

theorem stripNext_parseDataRangeCore {src : String} {len : Nat} {st : ParseState}
    {hpk : PeekValid len st} :
    stripNext (parseDataRangeCore src len st hpk) =
      FunctionalSyntaxFast.parseDataRange src len st hpk := by
  unfold FunctionalSyntaxFast.parseDataRange stripNext
  cases parseDataRangeCore src len st hpk with
  | error _ => rfl
  | ok pr => rcases pr with ⟨_, ⟨_, _, _⟩⟩; rfl

theorem parseItem_eq_stripNext {src : String} {len : Nat} {st : ParseState}
    {hpk : PeekValid len st} :
    parseItem src len st hpk = stripNext (parseItemCore src len st hpk) := by
  unfold parseItem stripNext
  cases parseItemCore src len st hpk with
  | error _ => rfl
  | ok pr => rcases pr with ⟨_, ⟨_, _, _⟩⟩; rfl

theorem parseItem_pos_valid {src : String} {len : Nat} {st st' : ParseState} {it : ParsedItem}
    (hpk : PeekValid len st) (h : parseItem src len st hpk = .ok (it, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseItem at h
  cases hc : parseItemCore src len st hpk with
  | error _ => simp [hc] at h
  | ok pr =>
    rcases pr with ⟨_, ⟨st1, hlt, hpk1⟩⟩
    simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨hlt, hpk1⟩

/-- Monadic bind combinator for `NextState`-returning fast steps (`stepNext`, `parseClassExprCore`,
    `parseDataRangeCore`, etc.). -/
theorem simStep_next_bind {α β : Type} {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    {pF1 : Except String (α × NextState len stF.pos)}
    {resR1 : List Token → Except String (α × List Token × ExpandState)}
    {fF : α → (st1 : ParseState) → len - st1.pos < len - stF.pos → PeekValid len st1 →
      Except String (β × ParseState)}
    {fR : α → List Token → ExpandState → Except String (β × List Token × ExpandState)}
    (h1 : SimStep src len docId cs stR (stripNext pF1) resR1)
    (h2 : ∀ a st1 hlt1 hpk1 cs1 stR1,
      pF1 = .ok (a, ⟨st1, hlt1, hpk1⟩) →
      StreamStateRel src len st1 cs1 stR1 → st1.docId = docId →
      SimStep src len docId cs1 stR1 (fF a st1 hlt1 hpk1) (fun rem => fR a rem stR1)) :
    SimStep src len docId cs stR
      (match pF1 with
       | .error e => .error e
       | .ok (a, ⟨st1, hlt1, hpk1⟩) => fF a st1 hlt1 hpk1)
      (fun ts => match resR1 ts with
        | .error e => .error e
        | .ok (a, rem, st1) => fR a rem st1) := by
  refine simStep_dep_bind h1
    (fun e he => by rw [stripNext_is_error he])
    (fun a st1 cs1 stR1 hok hrel1 hdoc1 => by
      obtain ⟨hlt1, hpk1, hp⟩ := stripNext_is_ok hok
      rw [hp]; exact h2 a st1 hlt1 hpk1 cs1 stR1 hp hrel1 hdoc1)

/-- Simulation of `parseAxiomOpen` followed by a continuation against
    `match ts with | .lparen :: rest => skipAnnotations rest >>= bodyR | _ => .error ...`. -/
theorem simStep_parseAxiomOpen {α : Type} {src : String} {len : Nat} {docId : String}
    {st1 : ParseState} {cs1 : List Char} {stR : ExpandState}
    (hrel1 : StreamStateRel src len st1 cs1 stR) (hdoc1 : st1.docId = docId)
    {kw : String}
    {resF : Except String (α × ParseState)}
    {bodyR : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    (hopenErr : ∀ e, parseAxiomOpen src len st1 hrel1.peekValid = .error e → resF = .error e)
    (hcont : ∀ st3 hlt3 hpk3 cs3 stR3,
      parseAxiomOpen src len st1 hrel1.peekValid = .ok ⟨st3, hlt3, hpk3⟩ →
      StreamStateRel src len st3 cs3 stR3 → st3.docId = docId →
      SimStep src len docId cs3 stR3 resF (fun ts => bodyR ts stR3)) :
    SimStep src len docId cs1 stR resF
      (fun ts => match ts with
        | .lparen :: rest =>
          match FunctionalSyntax.skipAnnotations rest with
          | .error e => .error e
          | .ok rem0 => bodyR rem0 stR
        | _ => .error s!"expected '(' after {kw}") := by
  have hne_lp : s!"expected '(' after {kw}" ≠ iriExpansionError := fun h =>
    ne_iriExpansionError_of_prefix (p := "expected '(' after ") ⟨by decide, by decide⟩
      (by simpa [toString, String.append_assoc] using h)
  have hop0 := parseAxiomOpen_sim hrel1
  rw [hdoc1] at hop0
  have hop : SimStep src len docId cs1 stR
      (match parseAxiomOpen src len st1 hrel1.peekValid with
       | .error e => .error e
       | .ok ⟨st2, _, _⟩ => .ok ((), st2))
      (fun ts => match ts with
        | .lparen :: rest =>
          match FunctionalSyntax.skipAnnotations rest with
          | .error e => .error e
          | .ok rem => .ok ((), rem, stR)
        | _ => .error s!"expected '(' after {kw}") := by
    refine simStep_swap_ref hop0 ?_ ?_
    · intro ts u rem st'
      cases ts with
      | nil => simp
      | cons t r => cases t with
        | lparen => exact Iff.rfl
        | _ => simp
    · intro ts e2 herr
      cases ts with
      | nil =>
        injection herr with he; subst he
        exact ⟨"expected '('", rfl, fun h => False.elim (hne_lp h)⟩
      | cons t r =>
        cases t with
        | lparen => exact ⟨e2, herr, id⟩
        | _ =>
          injection herr with he; subst he
          exact ⟨"expected '('", rfl, fun h => False.elim (hne_lp h)⟩
  have hdep := simStep_dep_bind (resF := resF) (fR := fun _ rem0 st0 => bodyR rem0 st0) hop
    (fun e he => by
      cases hpo : parseAxiomOpen src len st1 hrel1.peekValid with
      | error e' =>
        rw [hpo] at he; injection he with h'; subst h'; exact hopenErr e' hpo
      | ok ns => rcases ns with ⟨_, _, _⟩; rw [hpo] at he; cases he)
    (fun _ st3 cs3 stR3 hok hrel3 hdoc3 => by
      cases hpo : parseAxiomOpen src len st1 hrel1.peekValid with
      | error _ => rw [hpo] at hok; cases hok
      | ok ns =>
        rcases ns with ⟨st3', hlt3, hpk3⟩; rw [hpo] at hok
        injection hok with h1; injection h1 with _ h2; subst h2
        exact hcont st3' hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3)
  refine simStep_congr_ref hdep fun ts => ?_
  cases ts with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen => dsimp only; cases FunctionalSyntax.skipAnnotations r <;> rfl
    | _ => rfl

/-- Combined `simStep_after_peek` + `simStep_parseAxiomOpen` where `kw` is fixed by `href`. -/
theorem simStep_after_peek_axiomOpen {α : Type} {src : String} {len : Nat} {docId kw : String}
    {st1 : ParseState} {cs restCs : List Char} {stR : ExpandState}
    (href : refScanNext cs = .ok (some (.keyword kw, restCs)))
    (hrel1 : StreamStateRel src len st1 restCs stR) (hdoc1 : st1.docId = docId)
    {resF : Except String (α × ParseState)}
    {resR : List Token → Except String (α × List Token × ExpandState)}
    {bodyR : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    (hopenErr : ∀ e, parseAxiomOpen src len st1 hrel1.peekValid = .error e → resF = .error e)
    (hcont : ∀ st3 hlt3 hpk3 cs3 stR3,
      parseAxiomOpen src len st1 hrel1.peekValid = .ok ⟨st3, hlt3, hpk3⟩ →
      StreamStateRel src len st3 cs3 stR3 → st3.docId = docId →
      SimStep src len docId cs3 stR3 resF (fun ts => bodyR ts stR3))
    (hrefEq : ∀ rem, resR (.keyword kw :: rem) =
      match rem with
      | .lparen :: rest =>
        match FunctionalSyntax.skipAnnotations rest with
        | .error e => .error e
        | .ok rem0 => bodyR rem0 stR
      | _ => .error s!"expected '(' after {kw}") :
    SimStep src len docId cs stR resF resR :=
  simStep_after_peek href (simStep_parseAxiomOpen hrel1 hdoc1 (kw := kw) hopenErr hcont) hrefEq

/-- Generic 1-argument axiom body simulation (`p1`, then `expectRParen`). -/
theorem simStep_arg1_rparen {α : Type} {src : String} {len : Nat} {docId : String}
    {st3 : ParseState} {cs3 : List Char} {stR3 : ExpandState}
    (hrel3 : StreamStateRel src len st3 cs3 stR3) (hdoc3 : st3.docId = docId)
    {p1F : (st : ParseState) → PeekValid len st → Except String (α × NextState len st.pos)}
    {p1R : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    (hp1 : ∀ st cs stR, (hr : StreamStateRel src len st cs stR) → st.docId = docId →
      SimStep src len docId cs stR (stripNext (p1F st hr.peekValid)) (fun ts => p1R ts stR))
    (ctx : String) (mkF : α → ParsedItem) (mkR : α → ParsedBodyItem)
    (hmk : ∀ a, parsedItemToRef (mkF a) = mkR a)
    {basePos : Nat} (hpos : len - st3.pos < len - basePos) :
    SimStep src len docId cs3 stR3
      ((stripNext (p1F st3 hrel3.peekValid >>= fun (a, ⟨st4, h4, hpk4⟩) =>
        stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st4 hpk4 >>=
          fun ((), ⟨st5, h5, hpk5⟩) =>
        .ok (mkF a, (⟨st5, by omega, hpk5⟩ : NextState len basePos)))) >>=
        fun (it, st') => .ok (parsedItemToRef it, st'))
      (fun ts =>
        p1R ts stR3 >>= fun (a, rem1, st1) =>
        expectRParenTok ctx rem1 >>= fun rem2 =>
        .ok (mkR a, rem2, st1)) := by
  have h1 := simStep_next_bind (hp1 st3 cs3 stR3 hrel3 hdoc3)
    (fF := fun a st4 _ hpk4 =>
      match expectRParen src len st4 with
      | .error e => .error e
      | .ok ((), st5) => .ok (mkR a, st5))
    (fR := fun a rem1 st1 =>
      match expectRParenTok ctx rem1 with
      | .error e => .error e
      | .ok rem2 => .ok (mkR a, rem2, st1))
    (fun a st4 _ _ cs4 stR4 _ hrel4 hdoc4 => simStep_close_rparen (ctx := ctx) hrel4 hdoc4 (mkR a))
  refine simStep_congr_fast (simStep_congr_ref h1 fun ts => ?_) ?_
  · simp only [bind, Except.bind]
    cases p1R ts stR3 with
    | error _ => rfl
    | ok q => rcases q with ⟨a, rem1, st1⟩; dsimp only; cases expectRParenTok ctx rem1 <;> rfl
  · simp only [bind, Except.bind]
    cases p1F st3 hrel3.peekValid with
    | error _ => rfl
    | ok q =>
      rcases q with ⟨a, ⟨st4, h4, hpk4⟩⟩; dsimp only
      cases hrp : expectRParen src len st4 with
      | error e => rw [stepNext_error hrp]; rfl
      | ok q2 => rcases q2 with ⟨⟨⟩, st5⟩; rw [stepNext_ok hrp]; simp [stripNext, hmk]

/-- Generic 2-argument axiom body simulation (`p1`, `p2`, then `expectRParen`). -/
theorem simStep_arg2_rparen {α β : Type} {src : String} {len : Nat} {docId : String}
    {st3 : ParseState} {cs3 : List Char} {stR3 : ExpandState}
    (hrel3 : StreamStateRel src len st3 cs3 stR3) (hdoc3 : st3.docId = docId)
    {p1F : (st : ParseState) → PeekValid len st → Except String (α × NextState len st.pos)}
    {p1R : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    (hp1 : ∀ st cs stR, (hr : StreamStateRel src len st cs stR) → st.docId = docId →
      SimStep src len docId cs stR (stripNext (p1F st hr.peekValid)) (fun ts => p1R ts stR))
    {p2F : (st : ParseState) → PeekValid len st → Except String (β × NextState len st.pos)}
    {p2R : List Token → ExpandState → Except String (β × List Token × ExpandState)}
    (hp2 : ∀ st cs stR, (hr : StreamStateRel src len st cs stR) → st.docId = docId →
      SimStep src len docId cs stR (stripNext (p2F st hr.peekValid)) (fun ts => p2R ts stR))
    (ctx : String) (mkF : α → β → ParsedItem) (mkR : α → β → ParsedBodyItem)
    (hmk : ∀ a b, parsedItemToRef (mkF a b) = mkR a b)
    {basePos : Nat} (hpos : len - st3.pos < len - basePos) :
    SimStep src len docId cs3 stR3
      ((stripNext (p1F st3 hrel3.peekValid >>= fun (a, ⟨st4, h4, hpk4⟩) =>
        p2F st4 hpk4 >>= fun (b, ⟨st5, h5, hpk5⟩) =>
        stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 >>=
          fun ((), ⟨st6, h6, hpk6⟩) =>
        .ok (mkF a b, (⟨st6, by omega, hpk6⟩ : NextState len basePos)))) >>=
        fun (it, st') => .ok (parsedItemToRef it, st'))
      (fun ts =>
        p1R ts stR3 >>= fun (a, rem1, st1) =>
        p2R rem1 st1 >>= fun (b, rem2, st2) =>
        expectRParenTok ctx rem2 >>= fun rem3 =>
        .ok (mkR a b, rem3, st2)) := by
  have h1 := simStep_next_bind (hp1 st3 cs3 stR3 hrel3 hdoc3)
    (fF := fun a st4 _ hpk4 =>
      match p2F st4 hpk4 with
      | .error e => .error e
      | .ok (b, ⟨st5, _, _⟩) =>
        match expectRParen src len st5 with
        | .error e => .error e
        | .ok ((), st6) => .ok (mkR a b, st6))
    (fR := fun a rem1 st1 =>
      match p2R rem1 st1 with
      | .error e => .error e
      | .ok (b, rem2, st2) =>
        match expectRParenTok ctx rem2 with
        | .error e => .error e
        | .ok rem3 => .ok (mkR a b, rem3, st2))
    (fun a st4 _ _ cs4 stR4 _ hrel4 hdoc4 =>
      simStep_next_bind (hp2 st4 cs4 stR4 hrel4 hdoc4)
        (fF := fun b st5 _ _ =>
          match expectRParen src len st5 with
          | .error e => .error e
          | .ok ((), st6) => .ok (mkR a b, st6))
        (fR := fun b rem2 st2 =>
          match expectRParenTok ctx rem2 with
          | .error e => .error e
          | .ok rem3 => .ok (mkR a b, rem3, st2))
        (fun b st5 _ _ cs5 stR5 _ hrel5 hdoc5 =>
          simStep_close_rparen (ctx := ctx) hrel5 hdoc5 (mkR a b)))
  refine simStep_congr_fast (simStep_congr_ref h1 fun ts => ?_) ?_
  · simp only [bind, Except.bind]
    cases p1R ts stR3 with
    | error _ => rfl
    | ok q1 =>
      rcases q1 with ⟨a, rem1, st1⟩; dsimp only
      cases p2R rem1 st1 with
      | error _ => rfl
      | ok q2 => rcases q2 with ⟨b, rem2, st2⟩; dsimp only; cases expectRParenTok ctx rem2 <;> rfl
  · simp only [bind, Except.bind]
    cases p1F st3 hrel3.peekValid with
    | error _ => rfl
    | ok q1 =>
      rcases q1 with ⟨a, ⟨st4, h4, hpk4⟩⟩; dsimp only
      cases p2F st4 hpk4 with
      | error _ => rfl
      | ok q2 =>
        rcases q2 with ⟨b, ⟨st5, h5, hpk5⟩⟩; dsimp only
        cases hrp : expectRParen src len st5 with
        | error e => rw [stepNext_error hrp]; rfl
        | ok q3 => rcases q3 with ⟨⟨⟩, st6⟩; rw [stepNext_ok hrp]; simp [stripNext, hmk]

/-- Generic 3-argument axiom body simulation (`p1`, `p2`, `p3`, then `expectRParen`). -/
theorem simStep_arg3_rparen {α β γ : Type} {src : String} {len : Nat} {docId : String}
    {st3 : ParseState} {cs3 : List Char} {stR3 : ExpandState}
    (hrel3 : StreamStateRel src len st3 cs3 stR3) (hdoc3 : st3.docId = docId)
    {p1F : (st : ParseState) → PeekValid len st → Except String (α × NextState len st.pos)}
    {p1R : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    (hp1 : ∀ st cs stR, (hr : StreamStateRel src len st cs stR) → st.docId = docId →
      SimStep src len docId cs stR (stripNext (p1F st hr.peekValid)) (fun ts => p1R ts stR))
    {p2F : (st : ParseState) → PeekValid len st → Except String (β × NextState len st.pos)}
    {p2R : List Token → ExpandState → Except String (β × List Token × ExpandState)}
    (hp2 : ∀ st cs stR, (hr : StreamStateRel src len st cs stR) → st.docId = docId →
      SimStep src len docId cs stR (stripNext (p2F st hr.peekValid)) (fun ts => p2R ts stR))
    {p3F : (st : ParseState) → PeekValid len st → Except String (γ × NextState len st.pos)}
    {p3R : List Token → ExpandState → Except String (γ × List Token × ExpandState)}
    (hp3 : ∀ st cs stR, (hr : StreamStateRel src len st cs stR) → st.docId = docId →
      SimStep src len docId cs stR (stripNext (p3F st hr.peekValid)) (fun ts => p3R ts stR))
    (ctx : String) (mkF : α → β → γ → ParsedItem) (mkR : α → β → γ → ParsedBodyItem)
    (hmk : ∀ a b c, parsedItemToRef (mkF a b c) = mkR a b c)
    {basePos : Nat} (hpos : len - st3.pos < len - basePos) :
    SimStep src len docId cs3 stR3
      ((stripNext (p1F st3 hrel3.peekValid >>= fun (a, ⟨st4, h4, hpk4⟩) =>
        p2F st4 hpk4 >>= fun (b, ⟨st5, h5, hpk5⟩) =>
        p3F st5 hpk5 >>= fun (c, ⟨st6, h6, hpk6⟩) =>
        stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st6 hpk6 >>=
          fun ((), ⟨st7, h7, hpk7⟩) =>
        .ok (mkF a b c, (⟨st7, by omega, hpk7⟩ : NextState len basePos)))) >>=
        fun (it, st') => .ok (parsedItemToRef it, st'))
      (fun ts =>
        p1R ts stR3 >>= fun (a, rem1, st1) =>
        p2R rem1 st1 >>= fun (b, rem2, st2) =>
        p3R rem2 st2 >>= fun (c, rem3, st3') =>
        expectRParenTok ctx rem3 >>= fun rem4 =>
        .ok (mkR a b c, rem4, st3')) := by
  have h1 := simStep_next_bind (hp1 st3 cs3 stR3 hrel3 hdoc3)
    (fF := fun a st4 _ hpk4 =>
      match p2F st4 hpk4 with
      | .error e => .error e
      | .ok (b, ⟨st5, _, hpk5⟩) =>
        match p3F st5 hpk5 with
        | .error e => .error e
        | .ok (c, ⟨st6, _, _⟩) =>
          match expectRParen src len st6 with
          | .error e => .error e
          | .ok ((), st7) => .ok (mkR a b c, st7))
    (fR := fun a rem1 st1 =>
      match p2R rem1 st1 with
      | .error e => .error e
      | .ok (b, rem2, st2) =>
        match p3R rem2 st2 with
        | .error e => .error e
        | .ok (c, rem3, st3') =>
          match expectRParenTok ctx rem3 with
          | .error e => .error e
          | .ok rem4 => .ok (mkR a b c, rem4, st3'))
    (fun a st4 _ _ cs4 stR4 _ hrel4 hdoc4 =>
      simStep_next_bind (hp2 st4 cs4 stR4 hrel4 hdoc4)
        (fF := fun b st5 _ hpk5 =>
          match p3F st5 hpk5 with
          | .error e => .error e
          | .ok (c, ⟨st6, _, _⟩) =>
            match expectRParen src len st6 with
            | .error e => .error e
            | .ok ((), st7) => .ok (mkR a b c, st7))
        (fR := fun b rem2 st2 =>
          match p3R rem2 st2 with
          | .error e => .error e
          | .ok (c, rem3, st3') =>
            match expectRParenTok ctx rem3 with
            | .error e => .error e
            | .ok rem4 => .ok (mkR a b c, rem4, st3'))
        (fun b st5 _ _ cs5 stR5 _ hrel5 hdoc5 =>
          simStep_next_bind (hp3 st5 cs5 stR5 hrel5 hdoc5)
            (fF := fun c st6 _ _ =>
              match expectRParen src len st6 with
              | .error e => .error e
              | .ok ((), st7) => .ok (mkR a b c, st7))
            (fR := fun c rem3 st3' =>
              match expectRParenTok ctx rem3 with
              | .error e => .error e
              | .ok rem4 => .ok (mkR a b c, rem4, st3'))
            (fun c st6 _ _ cs6 stR6 _ hrel6 hdoc6 =>
              simStep_close_rparen (ctx := ctx) hrel6 hdoc6 (mkR a b c))))
  refine simStep_congr_fast (simStep_congr_ref h1 fun ts => ?_) ?_
  · simp only [bind, Except.bind]
    cases p1R ts stR3 with
    | error _ => rfl
    | ok q1 =>
      rcases q1 with ⟨a, rem1, st1⟩; dsimp only
      cases p2R rem1 st1 with
      | error _ => rfl
      | ok q2 =>
        rcases q2 with ⟨b, rem2, st2⟩; dsimp only
        cases p3R rem2 st2 with
        | error _ => rfl
        | ok q3 => rcases q3 with ⟨c, rem3, st3'⟩; dsimp only; cases expectRParenTok ctx rem3 <;> rfl
  · simp only [bind, Except.bind]
    cases p1F st3 hrel3.peekValid with
    | error _ => rfl
    | ok q1 =>
      rcases q1 with ⟨a, ⟨st4, h4, hpk4⟩⟩; dsimp only
      cases p2F st4 hpk4 with
      | error _ => rfl
      | ok q2 =>
        rcases q2 with ⟨b, ⟨st5, h5, hpk5⟩⟩; dsimp only
        cases p3F st5 hpk5 with
        | error _ => rfl
        | ok q3 =>
          rcases q3 with ⟨c, ⟨st6, h6, hpk6⟩⟩; dsimp only
          cases hrp : expectRParen src len st6 with
          | error e => rw [stepNext_error hrp]; rfl
          | ok q4 => rcases q4 with ⟨⟨⟩, st7⟩; rw [stepNext_ok hrp]; simp [stripNext, hmk]

/-- `FunctionalSyntax.skipBalancedLoop` never produces `iriExpansionError`. -/
private theorem ref_skipBalancedLoop_ne_budget :
    ∀ (depth : Nat) (ts : List Token),
      FunctionalSyntax.skipBalancedLoop depth ts ≠ .error iriExpansionError := by
  intro depth ts
  induction ts generalizing depth with
  | nil =>
    unfold FunctionalSyntax.skipBalancedLoop
    intro h; injection h with he; exact ne_iriExpansionError_of_char0 (by decide) he
  | cons t r ih =>
    cases t <;> unfold FunctionalSyntax.skipBalancedLoop
    all_goals try exact ih _
    split
    · intro h; cases h
    · exact ih _

private theorem ref_skipBalancedLoop_len_le :
    ∀ (depth : Nat) (ts rem : List Token),
      FunctionalSyntax.skipBalancedLoop depth ts = .ok rem → rem.length ≤ ts.length := by
  intro depth ts; induction ts generalizing depth with
  | nil => intro _ h; unfold FunctionalSyntax.skipBalancedLoop at h; cases h
  | cons t r ih =>
    intro rem h; cases t <;> simp only [FunctionalSyntax.skipBalancedLoop] at h
    all_goals try (have := ih _ rem h; simp; omega)
    split at h
    · injection h with h'; subst h'; exact Nat.le_refl _
    · have := ih _ rem h; simp; omega

/-- `FunctionalSyntax.skipAnnotations` never produces `iriExpansionError`. -/
private theorem ref_skipAnnotations_ne_budget :
    ∀ {n : Nat} (ts : List Token), ts.length ≤ n →
      FunctionalSyntax.skipAnnotations ts ≠ .error iriExpansionError := by
  intro n; induction n with
  | zero =>
    intro ts hle
    cases ts with
    | nil => unfold FunctionalSyntax.skipAnnotations; intro h; cases h
    | cons _ _ => simp at hle
  | succ n ih =>
    intro ts hle
    cases ts with
    | nil => unfold FunctionalSyntax.skipAnnotations; intro h; cases h
    | cons t rest =>
      cases t with
      | keyword k =>
        by_cases hk : k = "Annotation"
        · subst hk
          rw [FunctionalSyntax.skipAnnotations]
          split
          · rename_i e hs
            intro h; injection h with he; subst he
            unfold FunctionalSyntax.skipBalanced at hs
            cases rest with
            | nil => injection hs with he; exact ne_iriExpansionError_of_char0 (by decide) he
            | cons t2 r2 =>
              cases t2 with
              | lparen =>
                cases hl : FunctionalSyntax.skipBalancedLoop 0 r2 with
                | error e2 =>
                  simp only [hl] at hs; injection hs with he; subst he
                  exact ref_skipBalancedLoop_ne_budget 0 r2 hl
                | ok rem =>
                  simp only [hl] at hs
                  cases rem with
                  | nil => injection hs with he; exact ne_iriExpansionError_of_char0 (by decide) he
                  | cons t3 r3 => cases t3 with
                    | rparen => cases hs
                    | _ => injection hs with he; exact ne_iriExpansionError_of_char0 (by decide) he
              | _ =>
                injection hs with he
                exact ne_iriExpansionError_of_prefix (p := "expected '(' after Annotation, got ")
                  ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using he)
          · rename_i rem hs
            have hlt : rem.length < rest.length := by
              unfold FunctionalSyntax.skipBalanced at hs
              cases rest with
              | nil => cases hs
              | cons t2 r2 =>
                cases t2 with
                | lparen =>
                  cases hl : FunctionalSyntax.skipBalancedLoop 0 r2 with
                  | error _ => simp only [hl] at hs; cases hs
                  | ok r3 =>
                    simp only [hl] at hs
                    cases r3 with
                    | nil => cases hs
                    | cons t3 r4 => cases t3 with
                      | rparen =>
                        injection hs with h'; subst h'
                        have := ref_skipBalancedLoop_len_le 0 r2 (.rparen :: r4) hl
                        simp at this ⊢; omega
                      | _ => cases hs
                | _ => cases hs
            exact ih rem (by simp at hle; omega)
        · unfold FunctionalSyntax.skipAnnotations; simp [hk]
      | _ => unfold FunctionalSyntax.skipAnnotations; intro h; cases h

/-- `parseBodyItem` reduction for any `parseAxiomOpen`-style keyword (`k ≠ "Annotation"`,
    `k ≠ "Import"`, `k ≠ "DLSafeRule"`). -/
private theorem ref_parseBodyItem_open (docId k : String)
    (h1 : k ≠ "Annotation") (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseBodyItem docId (.keyword k :: rest) st =
      match rest with
      | .lparen :: r => FunctionalSyntax.parseBodyItemParen docId k r st
      | _ => .error s!"expected '(' after {k}" := by
  cases rest with
  | nil => unfold FunctionalSyntax.parseBodyItem; simp
  | cons t r =>
    cases t with
    | lparen => unfold FunctionalSyntax.parseBodyItem; simp
    | _ => unfold FunctionalSyntax.parseBodyItem; simp

/-! ### 2. `parseItem` Simulation (All 39 Item Keywords) -/

private theorem parseBodyItem_of_open_eq {docId k : String} (rest : List Token) (st : ExpandState) :
    k ≠ "Annotation" → k ≠ "Import" → k ≠ "DLSafeRule" →
    FunctionalSyntax.parseBodyItem docId (.keyword k :: rest) st =
      match rest with
      | .lparen :: r =>
        FunctionalSyntax.skipAnnotations r >>= fun rem0 =>
          match k with
          | "Declaration" =>
            FunctionalSyntax.parseEntity rem0 st >>= fun (d, rem1, st1) =>
            expectRParenTok "Declaration" rem1 >>= fun rem2 => .ok (.decl d, rem2, st1)
          | "AnnotationAssertion" =>
            FunctionalSyntax.parseIRI rem0 st >>= fun (prop, rem1, st1) =>
            FunctionalSyntax.parseAnnotationSubject docId rem1 st1 >>= fun (subj, rem2, st2) =>
            FunctionalSyntax.parseAnnotationValue docId rem2 st2 >>= fun (val, rem3, st3) =>
            expectRParenTok "AnnotationAssertion" rem3 >>= fun rem4 => .ok (.annot (.assertion prop subj val), rem4, st3)
          | "SubAnnotationPropertyOf" =>
            FunctionalSyntax.parseIRI rem0 st >>= fun (sub, rem1, st1) =>
            FunctionalSyntax.parseIRI rem1 st1 >>= fun (sup, rem2, st2) =>
            expectRParenTok "SubAnnotationPropertyOf" rem2 >>= fun rem3 => .ok (.annot (.subProperty sub sup), rem3, st2)
          | "AnnotationPropertyDomain" =>
            FunctionalSyntax.parseIRI rem0 st >>= fun (prop, rem1, st1) =>
            FunctionalSyntax.parseIRI rem1 st1 >>= fun (dom, rem2, st2) =>
            expectRParenTok "AnnotationPropertyDomain" rem2 >>= fun rem3 => .ok (.annot (.domain prop dom), rem3, st2)
          | "AnnotationPropertyRange" =>
            FunctionalSyntax.parseIRI rem0 st >>= fun (prop, rem1, st1) =>
            FunctionalSyntax.parseIRI rem1 st1 >>= fun (rng, rem2, st2) =>
            expectRParenTok "AnnotationPropertyRange" rem2 >>= fun rem3 => .ok (.annot (.range prop rng), rem3, st2)
          | "SubClassOf" =>
            FunctionalSyntax.parseClassExpr docId rem0 st >>= fun (a, rem1, st1) =>
            FunctionalSyntax.parseClassExpr docId rem1 st1 >>= fun (b, rem2, st2) =>
            expectRParenTok "SubClassOf" rem2 >>= fun rem3 => .ok (.logical (.subClassOf a b), rem3, st2)
          | "EquivalentClasses" =>
            FunctionalSyntax.parseAtLeastTwo "EquivalentClasses" (FunctionalSyntax.parseClassExpr docId)
              (fun _ _ _ _ _ => ref_parseClassExpr_len_lt) rem0 st >>= fun (cs, rem1, st1) =>
            .ok (.logical (.equivalentClasses cs), rem1, st1)
          | "DisjointClasses" =>
            FunctionalSyntax.parseAtLeastTwo "DisjointClasses" (FunctionalSyntax.parseClassExpr docId)
              (fun _ _ _ _ _ => ref_parseClassExpr_len_lt) rem0 st >>= fun (cs, rem1, st1) =>
            .ok (.logical (.disjointClasses cs), rem1, st1)
          | "DisjointUnion" =>
            FunctionalSyntax.parseIRI rem0 st >>= fun (h, rem1, st1) =>
            FunctionalSyntax.parseAtLeastTwo "DisjointUnion" (FunctionalSyntax.parseClassExpr docId)
              (fun _ _ _ _ _ => ref_parseClassExpr_len_lt) rem1 st1 >>= fun (cs, rem2, st2) =>
            .ok (.logical (.disjointUnion h cs), rem2, st2)
          | "SubObjectPropertyOf" =>
            match rem0 with
            | .keyword "ObjectPropertyChain" :: .lparen :: rem1 =>
              FunctionalSyntax.parseAtLeastTwo "ObjectPropertyChain" FunctionalSyntax.parseObjProp
                (fun _ _ _ _ _ => ref_parseObjProp_len_lt) rem1 st >>= fun (rs, rem2, st1) =>
              FunctionalSyntax.parseObjProp rem2 st1 >>= fun (sup, rem3, st2) =>
              expectRParenTok "SubObjectPropertyOf" rem3 >>= fun rem4 =>
              .ok (.logical (.subObjectPropertyChain rs sup), rem4, st2)
            | .keyword "ObjectPropertyChain" :: _ => .error "expected '(' after ObjectPropertyChain"
            | _ =>
              FunctionalSyntax.parseObjProp rem0 st >>= fun (r, rem1, st1) =>
              FunctionalSyntax.parseObjProp rem1 st1 >>= fun (s, rem2, st2) =>
              expectRParenTok "SubObjectPropertyOf" rem2 >>= fun rem3 =>
              .ok (.logical (.subObjectProperty r s), rem3, st2)
          | "EquivalentObjectProperties" =>
            FunctionalSyntax.parseAtLeastTwo "EquivalentObjectProperties" FunctionalSyntax.parseObjProp
              (fun _ _ _ _ _ => ref_parseObjProp_len_lt) rem0 st >>= fun (rs, rem1, st1) =>
            .ok (.logical (.equivalentObjectProperties rs), rem1, st1)
          | "DisjointObjectProperties" =>
            FunctionalSyntax.parseAtLeastTwo "DisjointObjectProperties" FunctionalSyntax.parseObjProp
              (fun _ _ _ _ _ => ref_parseObjProp_len_lt) rem0 st >>= fun (rs, rem1, st1) =>
            .ok (.logical (.disjointObjectProperties rs), rem1, st1)
          | "InverseObjectProperties" =>
            FunctionalSyntax.parseObjProp rem0 st >>= fun (r, rem1, st1) =>
            FunctionalSyntax.parseObjProp rem1 st1 >>= fun (s, rem2, st2) =>
            expectRParenTok "InverseObjectProperties" rem2 >>= fun rem3 =>
            .ok (.logical (.inverseObjectProperties r s), rem3, st2)
          | "ObjectPropertyDomain" =>
            FunctionalSyntax.parseObjProp rem0 st >>= fun (r, rem1, st1) =>
            FunctionalSyntax.parseClassExpr docId rem1 st1 >>= fun (c, rem2, st2) =>
            expectRParenTok "ObjectPropertyDomain" rem2 >>= fun rem3 =>
            .ok (.logical (.objectPropertyDomain r c), rem3, st2)
          | "ObjectPropertyRange" =>
            FunctionalSyntax.parseObjProp rem0 st >>= fun (r, rem1, st1) =>
            FunctionalSyntax.parseClassExpr docId rem1 st1 >>= fun (c, rem2, st2) =>
            expectRParenTok "ObjectPropertyRange" rem2 >>= fun rem3 =>
            .ok (.logical (.objectPropertyRange r c), rem3, st2)
          | "FunctionalObjectProperty" =>
            FunctionalSyntax.parseObjProp rem0 st >>= fun (r, rem1, st1) =>
            expectRParenTok "FunctionalObjectProperty" rem1 >>= fun rem2 =>
            .ok (.logical (.functionalObjectProperty r), rem2, st1)
          | "InverseFunctionalObjectProperty" =>
            FunctionalSyntax.parseObjProp rem0 st >>= fun (r, rem1, st1) =>
            expectRParenTok "InverseFunctionalObjectProperty" rem1 >>= fun rem2 =>
            .ok (.logical (.inverseFunctionalObjectProperty r), rem2, st1)
          | "ReflexiveObjectProperty" =>
            FunctionalSyntax.parseObjProp rem0 st >>= fun (r, rem1, st1) =>
            expectRParenTok "ReflexiveObjectProperty" rem1 >>= fun rem2 =>
            .ok (.logical (.reflexiveObjectProperty r), rem2, st1)
          | "IrreflexiveObjectProperty" =>
            FunctionalSyntax.parseObjProp rem0 st >>= fun (r, rem1, st1) =>
            expectRParenTok "IrreflexiveObjectProperty" rem1 >>= fun rem2 =>
            .ok (.logical (.irreflexiveObjectProperty r), rem2, st1)
          | "SymmetricObjectProperty" =>
            FunctionalSyntax.parseObjProp rem0 st >>= fun (r, rem1, st1) =>
            expectRParenTok "SymmetricObjectProperty" rem1 >>= fun rem2 =>
            .ok (.logical (.symmetricObjectProperty r), rem2, st1)
          | "AsymmetricObjectProperty" =>
            FunctionalSyntax.parseObjProp rem0 st >>= fun (r, rem1, st1) =>
            expectRParenTok "AsymmetricObjectProperty" rem1 >>= fun rem2 =>
            .ok (.logical (.asymmetricObjectProperty r), rem2, st1)
          | "TransitiveObjectProperty" =>
            FunctionalSyntax.parseObjProp rem0 st >>= fun (r, rem1, st1) =>
            expectRParenTok "TransitiveObjectProperty" rem1 >>= fun rem2 =>
            .ok (.logical (.transitiveObjectProperty r), rem2, st1)
          | "SubDataPropertyOf" =>
            FunctionalSyntax.parseIRI rem0 st >>= fun (r, rem1, st1) =>
            FunctionalSyntax.parseIRI rem1 st1 >>= fun (s, rem2, st2) =>
            expectRParenTok "SubDataPropertyOf" rem2 >>= fun rem3 =>
            .ok (.logical (.subDataProperty r s), rem3, st2)
          | "EquivalentDataProperties" =>
            FunctionalSyntax.parseAtLeastTwo "EquivalentDataProperties" FunctionalSyntax.parseIRI
              (fun _ _ _ _ _ => ref_parseIRI_len_lt) rem0 st >>= fun (ds, rem1, st1) =>
            .ok (.logical (.equivalentDataProperties ds), rem1, st1)
          | "DisjointDataProperties" =>
            FunctionalSyntax.parseAtLeastTwo "DisjointDataProperties" FunctionalSyntax.parseIRI
              (fun _ _ _ _ _ => ref_parseIRI_len_lt) rem0 st >>= fun (ds, rem1, st1) =>
            .ok (.logical (.disjointDataProperties ds), rem1, st1)
          | "DataPropertyDomain" =>
            FunctionalSyntax.parseIRI rem0 st >>= fun (dp, rem1, st1) =>
            FunctionalSyntax.parseClassExpr docId rem1 st1 >>= fun (c, rem2, st2) =>
            expectRParenTok "DataPropertyDomain" rem2 >>= fun rem3 =>
            .ok (.logical (.dataPropertyDomain dp c), rem3, st2)
          | "DataPropertyRange" =>
            FunctionalSyntax.parseIRI rem0 st >>= fun (dp, rem1, st1) =>
            FunctionalSyntax.parseDataRange rem1 st1 >>= fun (d, rem2, st2) =>
            expectRParenTok "DataPropertyRange" rem2 >>= fun rem3 =>
            .ok (.logical (.dataPropertyRange dp d), rem3, st2)
          | "FunctionalDataProperty" =>
            FunctionalSyntax.parseIRI rem0 st >>= fun (dp, rem1, st1) =>
            expectRParenTok "FunctionalDataProperty" rem1 >>= fun rem2 =>
            .ok (.logical (.functionalDataProperty dp), rem2, st1)
          | "DatatypeDefinition" =>
            FunctionalSyntax.parseIRI rem0 st >>= fun (dt, rem1, st1) =>
            FunctionalSyntax.parseDataRange rem1 st1 >>= fun (d, rem2, st2) =>
            expectRParenTok "DatatypeDefinition" rem2 >>= fun rem3 =>
            .ok (.logical (.datatypeDefinition dt d), rem3, st2)
          | "HasKey" =>
            FunctionalSyntax.parseClassExpr docId rem0 st >>= fun (c, rem1, st1) =>
            match rem1 with
            | .lparen :: rem2 =>
              FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseObjProp
                (fun _ _ _ _ _ => ref_parseObjProp_len_lt) [] rem2 st1 >>= fun (os, rem3, st2) =>
              match rem3 with
              | .lparen :: rem4 =>
                FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseIRI
                  (fun _ _ _ _ _ => ref_parseIRI_len_lt) [] rem4 st2 >>= fun (ds, rem5, st3) =>
                expectRParenTok "HasKey" rem5 >>= fun rem6 =>
                .ok (.logical (.hasKey c os ds), rem6, st3)
              | _ => .error "expected '(' for data property list in HasKey"
            | _ => .error "expected '(' for object property list in HasKey"
          | "SameIndividual" =>
            FunctionalSyntax.parseAtLeastTwo "SameIndividual" (FunctionalSyntax.parseIndividual docId)
              (fun _ _ _ _ _ => ref_parseIndividual_len_lt) rem0 st >>= fun (inds, rem1, st1) =>
            .ok (.logical (.sameIndividuals inds), rem1, st1)
          | "DifferentIndividuals" =>
            FunctionalSyntax.parseAtLeastTwo "DifferentIndividuals" (FunctionalSyntax.parseIndividual docId)
              (fun _ _ _ _ _ => ref_parseIndividual_len_lt) rem0 st >>= fun (inds, rem1, st1) =>
            .ok (.logical (.differentIndividuals inds), rem1, st1)
          | "ClassAssertion" =>
            FunctionalSyntax.parseClassExpr docId rem0 st >>= fun (c, rem1, st1) =>
            FunctionalSyntax.parseIndividual docId rem1 st1 >>= fun (a, rem2, st2) =>
            expectRParenTok "ClassAssertion" rem2 >>= fun rem3 =>
            .ok (.logical (.classAssertion c a), rem3, st2)
          | "ObjectPropertyAssertion" =>
            FunctionalSyntax.parseObjProp rem0 st >>= fun (r, rem1, st1) =>
            FunctionalSyntax.parseIndividual docId rem1 st1 >>= fun (a, rem2, st2) =>
            FunctionalSyntax.parseIndividual docId rem2 st2 >>= fun (b, rem3, st3) =>
            expectRParenTok "ObjectPropertyAssertion" rem3 >>= fun rem4 =>
            .ok (.logical (.objectAssertion r a b), rem4, st3)
          | "NegativeObjectPropertyAssertion" =>
            FunctionalSyntax.parseObjProp rem0 st >>= fun (r, rem1, st1) =>
            FunctionalSyntax.parseIndividual docId rem1 st1 >>= fun (a, rem2, st2) =>
            FunctionalSyntax.parseIndividual docId rem2 st2 >>= fun (b, rem3, st3) =>
            expectRParenTok "NegativeObjectPropertyAssertion" rem3 >>= fun rem4 =>
            .ok (.logical (.negativeObjectAssertion r a b), rem4, st3)
          | "DataPropertyAssertion" =>
            FunctionalSyntax.parseIRI rem0 st >>= fun (dp, rem1, st1) =>
            FunctionalSyntax.parseIndividual docId rem1 st1 >>= fun (a, rem2, st2) =>
            FunctionalSyntax.parseLiteral rem2 st2 >>= fun (l, rem3, st3) =>
            expectRParenTok "DataPropertyAssertion" rem3 >>= fun rem4 =>
            .ok (.logical (.dataAssertion dp a l), rem4, st3)
          | "NegativeDataPropertyAssertion" =>
            FunctionalSyntax.parseIRI rem0 st >>= fun (dp, rem1, st1) =>
            FunctionalSyntax.parseIndividual docId rem1 st1 >>= fun (a, rem2, st2) =>
            FunctionalSyntax.parseLiteral rem2 st2 >>= fun (l, rem3, st3) =>
            expectRParenTok "NegativeDataPropertyAssertion" rem3 >>= fun rem4 =>
            .ok (.logical (.negativeDataAssertion dp a l), rem4, st3)
          | kw => .error s!"unsupported Functional Syntax axiom: {kw}"
      | _ => .error s!"expected '(' after {k}" := by
  intro h1 h2 h3
  rw [ref_parseBodyItem_open docId k h1 rest st]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen =>
      unfold FunctionalSyntax.parseBodyItemParen
      have h2b : (k == "Import") = false := beq_false_of_ne h2
      have h3b : (k == "DLSafeRule") = false := beq_false_of_ne h3
      simp only [h2b, h3b, Bool.false_eq_true, ↓reduceIte]
      rfl
    | _ => rfl

/-- Helper for all 7 unary `parseObjProp` axioms in `parseItemCore`. -/
private theorem parseItem_unary_objProp_sim {src : String} {len : Nat} {docId : String}
    {stF st1 : ParseState} {cs restCs : List Char} {stR : ExpandState} {tok : TokSlice}
    (hrel : StreamStateRel src len stF cs stR)
    (hn : nextTok src len stF = .ok (tok, st1))
    (href : refScanNext cs = .ok (some (tokToRef src tok, restCs)))
    (htwf : TokSliceWF src len tok)
    (hrel1 : StreamStateRel src len st1 restCs stR) (hdoc1 : st1.docId = docId)
    (hkw : tok.kw = .kwFunctionalObjectProperty ∨ tok.kw = .kwInverseFunctionalObjectProperty ∨
           tok.kw = .kwReflexiveObjectProperty ∨ tok.kw = .kwIrreflexiveObjectProperty ∨
           tok.kw = .kwSymmetricObjectProperty ∨ tok.kw = .kwAsymmetricObjectProperty ∨
           tok.kw = .kwTransitiveObjectProperty) :
    SimStep src len docId cs stR
      (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st'))
      (fun ts => FunctionalSyntax.parseBodyItem docId ts stR) := by
  have hlt1 := (nextTok_pos_valid hrel.peekValid hn).1
  have h1 : ∀ (kwStr : String) (ctor : ObjectProperty → Axiom),
      tokToRef src tok = .keyword kwStr →
      kwStr ≠ "Annotation" → kwStr ≠ "Import" → kwStr ≠ "DLSafeRule" →
      (∀ e, parseAxiomOpen src len st1 hrel1.peekValid = .error e →
        (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) = .error e) →
      (∀ st3 hlt3 hpk3,
        parseAxiomOpen src len st1 hrel1.peekValid = .ok ⟨st3, hlt3, hpk3⟩ →
        (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
        (stripNext (stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hpk3 >>=
          fun (r, ⟨st4, h4, hpk4⟩) =>
          stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st4 hpk4 >>=
          fun ((), ⟨st5, h5, hpk5⟩) =>
          .ok (ParsedItem.logical (ctor r), (⟨st5, by omega, hpk5⟩ : NextState len stF.pos))) >>=
          fun (it, st') => .ok (parsedItemToRef it, st'))) →
      (∀ rem, FunctionalSyntax.parseBodyItem docId (.keyword kwStr :: rem) stR =
        match rem with
        | .lparen :: r =>
          match FunctionalSyntax.skipAnnotations r with
          | .error e => .error e
          | .ok rem0 =>
            FunctionalSyntax.parseObjProp rem0 stR >>= fun (p, rem1, st1') =>
            expectRParenTok kwStr rem1 >>= fun rem2 =>
            .ok (.logical (ctor p), rem2, st1')
        | _ => .error s!"expected '(' after {kwStr}") →
      SimStep src len docId cs stR
        (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st'))
        (fun ts => FunctionalSyntax.parseBodyItem docId ts stR) := by
    intro kwStr ctor htref hne1 hne2 hne3 herrF hokF hrefEq
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1 (kw := kwStr) herrF
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      rw [hokF st3 hlt3 hpk3 hpo]
      exact simStep_arg1_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseObjProp)
        (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseObjProp_sim_doc hr hd)
        kwStr (fun r => .logical (ctor r)) (fun r => .logical (ctor r)) (fun _ => rfl) (by omega)
    · exact hrefEq
  rcases hkw with hkw | hkw | hkw | hkw | hkw | hkw | hkw
  · exact h1 "FunctionalObjectProperty" .functionalObjectProperty
      ((tok_kw_eq_iff htwf .kwFunctionalObjectProperty "FunctionalObjectProperty" rfl).mp (beq_iff_eq.mpr hkw))
      (by decide) (by decide) (by decide)
      (fun e hpo => by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
      (fun st3 hlt3 hpk3 hpo => by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hpk3 with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨r, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st4 hpk4 with
            | error _ => rfl | ok q2 => rcases q2 with ⟨⟨⟩, ⟨st5, h5, hpk5⟩⟩; rfl)
      (fun rem => by
        rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
        cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl)
  · exact h1 "InverseFunctionalObjectProperty" .inverseFunctionalObjectProperty
      ((tok_kw_eq_iff htwf .kwInverseFunctionalObjectProperty "InverseFunctionalObjectProperty" rfl).mp (beq_iff_eq.mpr hkw))
      (by decide) (by decide) (by decide)
      (fun e hpo => by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
      (fun st3 hlt3 hpk3 hpo => by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hpk3 with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨r, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st4 hpk4 with
            | error _ => rfl | ok q2 => rcases q2 with ⟨⟨⟩, ⟨st5, h5, hpk5⟩⟩; rfl)
      (fun rem => by
        rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
        cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl)
  · exact h1 "ReflexiveObjectProperty" .reflexiveObjectProperty
      ((tok_kw_eq_iff htwf .kwReflexiveObjectProperty "ReflexiveObjectProperty" rfl).mp (beq_iff_eq.mpr hkw))
      (by decide) (by decide) (by decide)
      (fun e hpo => by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
      (fun st3 hlt3 hpk3 hpo => by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hpk3 with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨r, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st4 hpk4 with
            | error _ => rfl | ok q2 => rcases q2 with ⟨⟨⟩, ⟨st5, h5, hpk5⟩⟩; rfl)
      (fun rem => by
        rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
        cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl)
  · exact h1 "IrreflexiveObjectProperty" .irreflexiveObjectProperty
      ((tok_kw_eq_iff htwf .kwIrreflexiveObjectProperty "IrreflexiveObjectProperty" rfl).mp (beq_iff_eq.mpr hkw))
      (by decide) (by decide) (by decide)
      (fun e hpo => by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
      (fun st3 hlt3 hpk3 hpo => by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hpk3 with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨r, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st4 hpk4 with
            | error _ => rfl | ok q2 => rcases q2 with ⟨⟨⟩, ⟨st5, h5, hpk5⟩⟩; rfl)
      (fun rem => by
        rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
        cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl)
  · exact h1 "SymmetricObjectProperty" .symmetricObjectProperty
      ((tok_kw_eq_iff htwf .kwSymmetricObjectProperty "SymmetricObjectProperty" rfl).mp (beq_iff_eq.mpr hkw))
      (by decide) (by decide) (by decide)
      (fun e hpo => by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
      (fun st3 hlt3 hpk3 hpo => by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hpk3 with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨r, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st4 hpk4 with
            | error _ => rfl | ok q2 => rcases q2 with ⟨⟨⟩, ⟨st5, h5, hpk5⟩⟩; rfl)
      (fun rem => by
        rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
        cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl)
  · exact h1 "AsymmetricObjectProperty" .asymmetricObjectProperty
      ((tok_kw_eq_iff htwf .kwAsymmetricObjectProperty "AsymmetricObjectProperty" rfl).mp (beq_iff_eq.mpr hkw))
      (by decide) (by decide) (by decide)
      (fun e hpo => by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
      (fun st3 hlt3 hpk3 hpo => by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hpk3 with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨r, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st4 hpk4 with
            | error _ => rfl | ok q2 => rcases q2 with ⟨⟨⟩, ⟨st5, h5, hpk5⟩⟩; rfl)
      (fun rem => by
        rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
        cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl)
  · exact h1 "TransitiveObjectProperty" .transitiveObjectProperty
      ((tok_kw_eq_iff htwf .kwTransitiveObjectProperty "TransitiveObjectProperty" rfl).mp (beq_iff_eq.mpr hkw))
      (by decide) (by decide) (by decide)
      (fun e hpo => by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
      (fun st3 hlt3 hpk3 hpo => by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hpk3 with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨r, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st4 hpk4 with
            | error _ => rfl | ok q2 => rcases q2 with ⟨⟨⟩, ⟨st5, h5, hpk5⟩⟩; rfl)
      (fun rem => by
        rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
        cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl)

/-- Helper for binary `(p1, p2, expectRParen)` items in `parseItemCore`. -/
private theorem parseItem_binary_sim {src : String} {len : Nat} {docId : String}
    {stF st1 : ParseState} {cs restCs : List Char} {stR : ExpandState} {tok : TokSlice}
    (hrel : StreamStateRel src len stF cs stR)
    (hn : nextTok src len stF = .ok (tok, st1))
    (href : refScanNext cs = .ok (some (tokToRef src tok, restCs)))
    (htwf : TokSliceWF src len tok)
    (hrel1 : StreamStateRel src len st1 restCs stR) (hdoc1 : st1.docId = docId)
    (hkw : tok.kw = .kwSubClassOf ∨ tok.kw = .kwClassAssertion ∨
           tok.kw = .kwObjectPropertyDomain ∨ tok.kw = .kwObjectPropertyRange ∨
           tok.kw = .kwSubAnnotationPropertyOf ∨ tok.kw = .kwAnnotationPropertyDomain ∨
           tok.kw = .kwAnnotationPropertyRange ∨ tok.kw = .kwInverseObjectProperties ∨
           tok.kw = .kwSubDataPropertyOf ∨ tok.kw = .kwDataPropertyDomain ∨
           tok.kw = .kwDataPropertyRange ∨ tok.kw = .kwDatatypeDefinition ∨
           tok.kw = .kwFunctionalDataProperty) :
    SimStep src len docId cs stR
      (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st'))
      (fun ts => FunctionalSyntax.parseBodyItem docId ts stR) := by
  have hlt1 := (nextTok_pos_valid hrel.peekValid hn).1
  rcases hkw with hkw | hkw | hkw | hkw | hkw | hkw | hkw | hkw | hkw | hkw | hkw | hkw | hkw
  · -- SubClassOf
    have htref := (tok_kw_eq_iff htwf .kwSubClassOf "SubClassOf" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (parseClassExprCore src len st3 hrel3.peekValid >>= fun (a, ⟨st4, h4, hpk4⟩) =>
            parseClassExprCore src len st4 hpk4 >>= fun (b, ⟨st5, h5, hpk5⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 >>=
            fun ((), ⟨st6, h6, hpk6⟩) => .ok (.logical (.subClassOf a b), (⟨st6, by omega, hpk6⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases parseClassExprCore src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨a, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases parseClassExprCore src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨b, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 with
              | error _ => rfl | ok q3 => rcases q3 with ⟨⟨⟩, ⟨st6, h6, hpk6⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg2_rparen hrel3 hdoc3
        (p1F := fun st hpk => parseClassExprCore src len st hpk) (p1R := FunctionalSyntax.parseClassExpr docId)
        (fun st cs stR hr hd => by rw [stripNext_parseClassExprCore]; exact parseClassExpr_sim hr hd)
        (p2F := fun st hpk => parseClassExprCore src len st hpk) (p2R := FunctionalSyntax.parseClassExpr docId)
        (fun st cs stR hr hd => by rw [stripNext_parseClassExprCore]; exact parseClassExpr_sim hr hd)
        "SubClassOf" (fun a b => .logical (.subClassOf a b)) (fun a b => .logical (.subClassOf a b))
        (fun _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- ClassAssertion
    have htref := (tok_kw_eq_iff htwf .kwClassAssertion "ClassAssertion" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (parseClassExprCore src len st3 hrel3.peekValid >>= fun (c, ⟨st4, h4, hpk4⟩) =>
            stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st4 hpk4 >>= fun (a, ⟨st5, h5, hpk5⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 >>=
            fun ((), ⟨st6, h6, hpk6⟩) => .ok (.logical (.classAssertion c a), (⟨st6, by omega, hpk6⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases parseClassExprCore src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨c, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨a, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 with
              | error _ => rfl | ok q3 => rcases q3 with ⟨⟨⟩, ⟨st6, h6, hpk6⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg2_rparen hrel3 hdoc3
        (p1F := fun st hpk => parseClassExprCore src len st hpk) (p1R := FunctionalSyntax.parseClassExpr docId)
        (fun st cs stR hr hd => by rw [stripNext_parseClassExprCore]; exact parseClassExpr_sim hr hd)
        (p2F := fun st hpk => stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st hpk)
        (p2R := FunctionalSyntax.parseIndividual docId)
        (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIndividual_sim_doc hr hd)
        "ClassAssertion" (fun c a => .logical (.classAssertion c a)) (fun c a => .logical (.classAssertion c a))
        (fun _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- ObjectPropertyDomain
    have htref := (tok_kw_eq_iff htwf .kwObjectPropertyDomain "ObjectPropertyDomain" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hrel3.peekValid >>= fun (r, ⟨st4, h4, hpk4⟩) =>
            parseClassExprCore src len st4 hpk4 >>= fun (c, ⟨st5, h5, hpk5⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 >>=
            fun ((), ⟨st6, h6, hpk6⟩) => .ok (.logical (.objectPropertyDomain r c), (⟨st6, by omega, hpk6⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨r, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases parseClassExprCore src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨c, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 with
              | error _ => rfl | ok q3 => rcases q3 with ⟨⟨⟩, ⟨st6, h6, hpk6⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg2_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseObjProp)
        (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseObjProp_sim_doc hr hd)
        (p2F := fun st hpk => parseClassExprCore src len st hpk) (p2R := FunctionalSyntax.parseClassExpr docId)
        (fun st cs stR hr hd => by rw [stripNext_parseClassExprCore]; exact parseClassExpr_sim hr hd)
        "ObjectPropertyDomain" (fun r c => .logical (.objectPropertyDomain r c)) (fun r c => .logical (.objectPropertyDomain r c))
        (fun _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- ObjectPropertyRange
    have htref := (tok_kw_eq_iff htwf .kwObjectPropertyRange "ObjectPropertyRange" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hrel3.peekValid >>= fun (r, ⟨st4, h4, hpk4⟩) =>
            parseClassExprCore src len st4 hpk4 >>= fun (c, ⟨st5, h5, hpk5⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 >>=
            fun ((), ⟨st6, h6, hpk6⟩) => .ok (.logical (.objectPropertyRange r c), (⟨st6, by omega, hpk6⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨r, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases parseClassExprCore src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨c, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 with
              | error _ => rfl | ok q3 => rcases q3 with ⟨⟨⟩, ⟨st6, h6, hpk6⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg2_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseObjProp)
        (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseObjProp_sim_doc hr hd)
        (p2F := fun st hpk => parseClassExprCore src len st hpk) (p2R := FunctionalSyntax.parseClassExpr docId)
        (fun st cs stR hr hd => by rw [stripNext_parseClassExprCore]; exact parseClassExpr_sim hr hd)
        "ObjectPropertyRange" (fun r c => .logical (.objectPropertyRange r c)) (fun r c => .logical (.objectPropertyRange r c))
        (fun _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- SubAnnotationPropertyOf
    have htref := (tok_kw_eq_iff htwf .kwSubAnnotationPropertyOf "SubAnnotationPropertyOf" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid >>= fun (a, ⟨st4, h4, hpk4⟩) =>
            stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st4 hpk4 >>= fun (b, ⟨st5, h5, hpk5⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 >>=
            fun ((), ⟨st6, h6, hpk6⟩) => .ok (.annot (.subProperty a b), (⟨st6, by omega, hpk6⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨a, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨b, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 with
              | error _ => rfl | ok q3 => rcases q3 with ⟨⟨⟩, ⟨st6, h6, hpk6⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg2_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseIRI) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIRI_sim_doc hr hd)
        (p2F := fun st hpk => stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st hpk)
        (p2R := FunctionalSyntax.parseIRI) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIRI_sim_doc hr hd)
        "SubAnnotationPropertyOf" (fun a b => .annot (.subProperty a b)) (fun a b => .annot (.subProperty a b))
        (fun _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- AnnotationPropertyDomain
    have htref := (tok_kw_eq_iff htwf .kwAnnotationPropertyDomain "AnnotationPropertyDomain" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid >>= fun (a, ⟨st4, h4, hpk4⟩) =>
            stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st4 hpk4 >>= fun (b, ⟨st5, h5, hpk5⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 >>=
            fun ((), ⟨st6, h6, hpk6⟩) => .ok (.annot (.domain a b), (⟨st6, by omega, hpk6⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨a, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨b, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 with
              | error _ => rfl | ok q3 => rcases q3 with ⟨⟨⟩, ⟨st6, h6, hpk6⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg2_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseIRI) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIRI_sim_doc hr hd)
        (p2F := fun st hpk => stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st hpk)
        (p2R := FunctionalSyntax.parseIRI) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIRI_sim_doc hr hd)
        "AnnotationPropertyDomain" (fun a b => .annot (.domain a b)) (fun a b => .annot (.domain a b))
        (fun _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- AnnotationPropertyRange
    have htref := (tok_kw_eq_iff htwf .kwAnnotationPropertyRange "AnnotationPropertyRange" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid >>= fun (a, ⟨st4, h4, hpk4⟩) =>
            stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st4 hpk4 >>= fun (b, ⟨st5, h5, hpk5⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 >>=
            fun ((), ⟨st6, h6, hpk6⟩) => .ok (.annot (.range a b), (⟨st6, by omega, hpk6⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨a, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨b, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 with
              | error _ => rfl | ok q3 => rcases q3 with ⟨⟨⟩, ⟨st6, h6, hpk6⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg2_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseIRI) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIRI_sim_doc hr hd)
        (p2F := fun st hpk => stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st hpk)
        (p2R := FunctionalSyntax.parseIRI) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIRI_sim_doc hr hd)
        "AnnotationPropertyRange" (fun a b => .annot (.range a b)) (fun a b => .annot (.range a b))
        (fun _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- InverseObjectProperties
    have htref := (tok_kw_eq_iff htwf .kwInverseObjectProperties "InverseObjectProperties" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hrel3.peekValid >>= fun (r, ⟨st4, h4, hpk4⟩) =>
            stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st4 hpk4 >>= fun (s, ⟨st5, h5, hpk5⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 >>=
            fun ((), ⟨st6, h6, hpk6⟩) => .ok (.logical (.inverseObjectProperties r s), (⟨st6, by omega, hpk6⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨r, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨s, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 with
              | error _ => rfl | ok q3 => rcases q3 with ⟨⟨⟩, ⟨st6, h6, hpk6⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg2_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseObjProp) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseObjProp_sim_doc hr hd)
        (p2F := fun st hpk => stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st hpk)
        (p2R := FunctionalSyntax.parseObjProp) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseObjProp_sim_doc hr hd)
        "InverseObjectProperties" (fun r s => .logical (.inverseObjectProperties r s)) (fun r s => .logical (.inverseObjectProperties r s))
        (fun _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- SubDataPropertyOf
    have htref := (tok_kw_eq_iff htwf .kwSubDataPropertyOf "SubDataPropertyOf" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid >>= fun (r, ⟨st4, h4, hpk4⟩) =>
            stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st4 hpk4 >>= fun (s, ⟨st5, h5, hpk5⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 >>=
            fun ((), ⟨st6, h6, hpk6⟩) => .ok (.logical (.subDataProperty r s), (⟨st6, by omega, hpk6⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨r, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨s, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 with
              | error _ => rfl | ok q3 => rcases q3 with ⟨⟨⟩, ⟨st6, h6, hpk6⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg2_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseIRI) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIRI_sim_doc hr hd)
        (p2F := fun st hpk => stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st hpk)
        (p2R := FunctionalSyntax.parseIRI) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIRI_sim_doc hr hd)
        "SubDataPropertyOf" (fun r s => .logical (.subDataProperty r s)) (fun r s => .logical (.subDataProperty r s))
        (fun _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- DataPropertyDomain
    have htref := (tok_kw_eq_iff htwf .kwDataPropertyDomain "DataPropertyDomain" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid >>= fun (dp, ⟨st4, h4, hpk4⟩) =>
            parseClassExprCore src len st4 hpk4 >>= fun (c, ⟨st5, h5, hpk5⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 >>=
            fun ((), ⟨st6, h6, hpk6⟩) => .ok (.logical (.dataPropertyDomain dp c), (⟨st6, by omega, hpk6⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨dp, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases parseClassExprCore src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨c, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 with
              | error _ => rfl | ok q3 => rcases q3 with ⟨⟨⟩, ⟨st6, h6, hpk6⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg2_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseIRI) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIRI_sim_doc hr hd)
        (p2F := fun st hpk => parseClassExprCore src len st hpk) (p2R := FunctionalSyntax.parseClassExpr docId)
        (fun st cs stR hr hd => by rw [stripNext_parseClassExprCore]; exact parseClassExpr_sim hr hd)
        "DataPropertyDomain" (fun dp c => .logical (.dataPropertyDomain dp c)) (fun dp c => .logical (.dataPropertyDomain dp c))
        (fun _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- DataPropertyRange
    have htref := (tok_kw_eq_iff htwf .kwDataPropertyRange "DataPropertyRange" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid >>= fun (dp, ⟨st4, h4, hpk4⟩) =>
            parseDataRangeCore src len st4 hpk4 >>= fun (d, ⟨st5, h5, hpk5⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 >>=
            fun ((), ⟨st6, h6, hpk6⟩) => .ok (.logical (.dataPropertyRange dp d), (⟨st6, by omega, hpk6⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨dp, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases parseDataRangeCore src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨d, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 with
              | error _ => rfl | ok q3 => rcases q3 with ⟨⟨⟩, ⟨st6, h6, hpk6⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg2_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseIRI) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIRI_sim_doc hr hd)
        (p2F := fun st hpk => parseDataRangeCore src len st hpk) (p2R := FunctionalSyntax.parseDataRange)
        (fun st cs stR hr hd => by rw [stripNext_parseDataRangeCore]; exact parseDataRange_sim hr hd)
        "DataPropertyRange" (fun dp d => .logical (.dataPropertyRange dp d)) (fun dp d => .logical (.dataPropertyRange dp d))
        (fun _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- DatatypeDefinition
    have htref := (tok_kw_eq_iff htwf .kwDatatypeDefinition "DatatypeDefinition" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid >>= fun (dt, ⟨st4, h4, hpk4⟩) =>
            parseDataRangeCore src len st4 hpk4 >>= fun (d, ⟨st5, h5, hpk5⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 >>=
            fun ((), ⟨st6, h6, hpk6⟩) => .ok (.logical (.datatypeDefinition dt d), (⟨st6, by omega, hpk6⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨dt, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases parseDataRangeCore src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨d, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st5 hpk5 with
              | error _ => rfl | ok q3 => rcases q3 with ⟨⟨⟩, ⟨st6, h6, hpk6⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg2_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseIRI) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIRI_sim_doc hr hd)
        (p2F := fun st hpk => parseDataRangeCore src len st hpk) (p2R := FunctionalSyntax.parseDataRange)
        (fun st cs stR hr hd => by rw [stripNext_parseDataRangeCore]; exact parseDataRange_sim hr hd)
        "DatatypeDefinition" (fun dt d => .logical (.datatypeDefinition dt d)) (fun dt d => .logical (.datatypeDefinition dt d))
        (fun _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- FunctionalDataProperty
    have htref := (tok_kw_eq_iff htwf .kwFunctionalDataProperty "FunctionalDataProperty" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid >>= fun (dp, ⟨st4, h4, hpk4⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st4 hpk4 >>=
            fun ((), ⟨st5, h5, hpk5⟩) => .ok (.logical (.functionalDataProperty dp), (⟨st5, by omega, hpk5⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨dp, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st4 hpk4 with
            | error _ => rfl | ok q2 => rcases q2 with ⟨⟨⟩, ⟨st5, h5, hpk5⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg1_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseIRI) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIRI_sim_doc hr hd)
        "FunctionalDataProperty" (fun dp => .logical (.functionalDataProperty dp)) (fun dp => .logical (.functionalDataProperty dp))
        (fun _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl

private theorem internSlice_pos_valid {tok : TokSlice} {src : String} {len : Nat}
    {st st' : ParseState} {iri : IRI}
    (hpk : PeekValid len st) (hi : internSlice tok src len st = .ok (iri, st')) :
    st'.pos = st.pos ∧ PeekValid len st' := by
  unfold internSlice at hi
  split at hi
  · split at hi
    · injection hi with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
    · cases st; dsimp only at hi; injection hi with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
  · dsimp only at hi; split at hi
    · injection hi with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
    · cases st; dsimp only at hi; injection hi with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩

private theorem expandIRITok_pos_valid {tok : TokSlice} {src : String} {len : Nat}
    {st st' : ParseState} {iri : IRI}
    (hpk : PeekValid len st) (hi : expandIRITok tok src len st = .ok (iri, st')) :
    st'.pos = st.pos ∧ PeekValid len st' := by
  unfold expandIRITok at hi
  split at hi
  · split at hi
    · injection hi with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
    · dsimp only at hi; split at hi
      · cases st; dsimp only at hi; injection hi with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
      · split at hi
        · split at hi
          · split at hi
            · cases hi
            · cases st; dsimp only at hi; injection hi with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
          · cases hi
        · cases hi
  · dsimp only at hi; split at hi
    · injection hi with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
    · split at hi
      · split at hi
        · split at hi
          · cases hi
          · cases st; dsimp only at hi; injection hi with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
        · cases hi
      · cases hi

/-- Helper for all 5 ternary axioms in `parseItemCore`. -/
private theorem parseItem_ternary_sim {src : String} {len : Nat} {docId : String}
    {stF st1 : ParseState} {cs restCs : List Char} {stR : ExpandState} {tok : TokSlice}
    (hrel : StreamStateRel src len stF cs stR)
    (hn : nextTok src len stF = .ok (tok, st1))
    (href : refScanNext cs = .ok (some (tokToRef src tok, restCs)))
    (htwf : TokSliceWF src len tok)
    (hrel1 : StreamStateRel src len st1 restCs stR) (hdoc1 : st1.docId = docId)
    (hkw : tok.kw = .kwAnnotationAssertion ∨ tok.kw = .kwObjectPropertyAssertion ∨
           tok.kw = .kwNegativeObjectPropertyAssertion ∨ tok.kw = .kwDataPropertyAssertion ∨
           tok.kw = .kwNegativeDataPropertyAssertion) :
    SimStep src len docId cs stR
      (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st'))
      (fun ts => FunctionalSyntax.parseBodyItem docId ts stR) := by
  have hlt1 := (nextTok_pos_valid hrel.peekValid hn).1
  have hps_pv : ∀ src len st x st', PeekValid len st →
      FunctionalSyntaxFast.parseAnnotationSubject src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st' := by
    intro src len st x st' hpk h; unfold FunctionalSyntaxFast.parseAnnotationSubject at h
    obtain ⟨⟨t, s1⟩, hn', h'⟩ := except_bind_ok h; have ⟨hl1, hp1⟩ := nextTok_pos_valid hpk hn'
    dsimp only at h'; cases hk : t.kind <;> rw [hk] at h' <;> dsimp only at h'
    all_goals try cases h'
    · obtain ⟨⟨_, s2⟩, hi, h''⟩ := except_bind_ok h'
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h''; rcases h'' with ⟨_, rfl⟩
      have hpos := internSlice_pos_valid hp1 hi; exact ⟨by omega, hpos.2⟩
    · obtain ⟨⟨_, s2⟩, hi, h''⟩ := except_bind_ok h'
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h''; rcases h'' with ⟨_, rfl⟩
      have hpos := expandIRITok_pos_valid hp1 hi; exact ⟨by omega, hpos.2⟩
    · obtain ⟨⟨_, s2⟩, hi, h''⟩ := except_bind_ok h'
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h''; rcases h'' with ⟨_, rfl⟩
      have hpos := expandIRITok_pos_valid hp1 hi; exact ⟨by omega, hpos.2⟩
    · exact ⟨hl1, hp1⟩
  have hpv_pv : ∀ src len st x st', PeekValid len st →
      FunctionalSyntaxFast.parseAnnotationValue src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st' := by
    intro src len st x st' hpk h; unfold FunctionalSyntaxFast.parseAnnotationValue at h
    obtain ⟨⟨t?, s1⟩, hp', h'⟩ := except_bind_ok h; have ⟨heq1, hp1, _⟩ := peek_pos_valid hpk hp'
    cases t? with
    | none => cases h'
    | some t =>
      dsimp only at h'; split at h'
      · obtain ⟨⟨_, s2⟩, hl, h''⟩ := except_bind_ok h'; have ⟨hl2, hp2⟩ := parseLiteral_pos_valid hp1 hl
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h''; rcases h'' with ⟨_, rfl⟩; exact ⟨by omega, hp2⟩
      · obtain ⟨⟨t2, s2⟩, hn', h''⟩ := except_bind_ok h'; have ⟨hl2, hp2⟩ := nextTok_pos_valid hp1 hn'
        dsimp only at h''; cases hk : t2.kind <;> rw [hk] at h'' <;> dsimp only at h''
        all_goals try cases h''
        · obtain ⟨⟨_, s3⟩, hi, h3⟩ := except_bind_ok h''
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨_, rfl⟩
          have hpos := internSlice_pos_valid hp2 hi; exact ⟨by omega, hpos.2⟩
        · obtain ⟨⟨_, s3⟩, hi, h3⟩ := except_bind_ok h''
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨_, rfl⟩
          have hpos := expandIRITok_pos_valid hp2 hi; exact ⟨by omega, hpos.2⟩
        · obtain ⟨⟨_, s3⟩, hi, h3⟩ := except_bind_ok h''
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨_, rfl⟩
          have hpos := expandIRITok_pos_valid hp2 hi; exact ⟨by omega, hpos.2⟩
        · exact ⟨by omega, hp2⟩
  rcases hkw with hkw | hkw | hkw | hkw | hkw
  · -- AnnotationAssertion
    have htref := (tok_kw_eq_iff htwf .kwAnnotationAssertion "AnnotationAssertion" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid >>= fun (a, ⟨st4, h4, hpk4⟩) =>
            stepNext FunctionalSyntaxFast.parseAnnotationSubject hps_pv src len st4 hpk4 >>= fun (b, ⟨st5, h5, hpk5⟩) =>
            stepNext FunctionalSyntaxFast.parseAnnotationValue hpv_pv src len st5 hpk5 >>= fun (c, ⟨st6, h6, hpk6⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st6 hpk6 >>=
            fun ((), ⟨st7, h7, hpk7⟩) => .ok (.annot (.assertion a b c), (⟨st7, by omega, hpk7⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨a, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseAnnotationSubject hps_pv src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨b, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseAnnotationValue hpv_pv src len st5 hpk5 with
              | error _ => rfl
              | ok q3 => rcases q3 with ⟨c, ⟨st6, h6, hpk6⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st6 hpk6 with
                | error _ => rfl | ok q4 => rcases q4 with ⟨⟨⟩, ⟨st7, h7, hpk7⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg3_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseIRI) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIRI_sim_doc hr hd)
        (p2F := fun st hpk => stepNext FunctionalSyntaxFast.parseAnnotationSubject hps_pv src len st hpk)
        (p2R := FunctionalSyntax.parseAnnotationSubject docId) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseAnnotationSubject_sim hr hd)
        (p3F := fun st hpk => stepNext FunctionalSyntaxFast.parseAnnotationValue hpv_pv src len st hpk)
        (p3R := FunctionalSyntax.parseAnnotationValue docId) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseAnnotationValue_sim hr hd)
        "AnnotationAssertion" (fun a b c => .annot (.assertion a b c)) (fun a b c => .annot (.assertion a b c))
        (fun _ _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- ObjectPropertyAssertion
    have htref := (tok_kw_eq_iff htwf .kwObjectPropertyAssertion "ObjectPropertyAssertion" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hrel3.peekValid >>= fun (a, ⟨st4, h4, hpk4⟩) =>
            stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st4 hpk4 >>= fun (b, ⟨st5, h5, hpk5⟩) =>
            stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st5 hpk5 >>= fun (c, ⟨st6, h6, hpk6⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st6 hpk6 >>=
            fun ((), ⟨st7, h7, hpk7⟩) => .ok (.logical (.objectAssertion a b c), (⟨st7, by omega, hpk7⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨a, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨b, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st5 hpk5 with
              | error _ => rfl
              | ok q3 => rcases q3 with ⟨c, ⟨st6, h6, hpk6⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st6 hpk6 with
                | error _ => rfl | ok q4 => rcases q4 with ⟨⟨⟩, ⟨st7, h7, hpk7⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg3_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseObjProp) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseObjProp_sim_doc hr hd)
        (p2F := fun st hpk => stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st hpk)
        (p2R := FunctionalSyntax.parseIndividual docId) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIndividual_sim_doc hr hd)
        (p3F := fun st hpk => stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st hpk)
        (p3R := FunctionalSyntax.parseIndividual docId) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIndividual_sim_doc hr hd)
        "ObjectPropertyAssertion" (fun a b c => .logical (.objectAssertion a b c)) (fun a b c => .logical (.objectAssertion a b c))
        (fun _ _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- NegativeObjectPropertyAssertion
    have htref := (tok_kw_eq_iff htwf .kwNegativeObjectPropertyAssertion "NegativeObjectPropertyAssertion" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hrel3.peekValid >>= fun (a, ⟨st4, h4, hpk4⟩) =>
            stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st4 hpk4 >>= fun (b, ⟨st5, h5, hpk5⟩) =>
            stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st5 hpk5 >>= fun (c, ⟨st6, h6, hpk6⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st6 hpk6 >>=
            fun ((), ⟨st7, h7, hpk7⟩) => .ok (.logical (.negativeObjectAssertion a b c), (⟨st7, by omega, hpk7⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨a, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨b, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st5 hpk5 with
              | error _ => rfl
              | ok q3 => rcases q3 with ⟨c, ⟨st6, h6, hpk6⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st6 hpk6 with
                | error _ => rfl | ok q4 => rcases q4 with ⟨⟨⟩, ⟨st7, h7, hpk7⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg3_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseObjProp) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseObjProp_sim_doc hr hd)
        (p2F := fun st hpk => stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st hpk)
        (p2R := FunctionalSyntax.parseIndividual docId) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIndividual_sim_doc hr hd)
        (p3F := fun st hpk => stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st hpk)
        (p3R := FunctionalSyntax.parseIndividual docId) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIndividual_sim_doc hr hd)
        "NegativeObjectPropertyAssertion" (fun a b c => .logical (.negativeObjectAssertion a b c)) (fun a b c => .logical (.negativeObjectAssertion a b c))
        (fun _ _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- DataPropertyAssertion
    have htref := (tok_kw_eq_iff htwf .kwDataPropertyAssertion "DataPropertyAssertion" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid >>= fun (a, ⟨st4, h4, hpk4⟩) =>
            stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st4 hpk4 >>= fun (b, ⟨st5, h5, hpk5⟩) =>
            stepNext FunctionalSyntaxFast.parseLiteral (fun _ _ _ _ _ => parseLiteral_pos_valid) src len st5 hpk5 >>= fun (c, ⟨st6, h6, hpk6⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st6 hpk6 >>=
            fun ((), ⟨st7, h7, hpk7⟩) => .ok (.logical (.dataAssertion a b c), (⟨st7, by omega, hpk7⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨a, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨b, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseLiteral (fun _ _ _ _ _ => parseLiteral_pos_valid) src len st5 hpk5 with
              | error _ => rfl
              | ok q3 => rcases q3 with ⟨c, ⟨st6, h6, hpk6⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st6 hpk6 with
                | error _ => rfl | ok q4 => rcases q4 with ⟨⟨⟩, ⟨st7, h7, hpk7⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg3_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseIRI) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIRI_sim_doc hr hd)
        (p2F := fun st hpk => stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st hpk)
        (p2R := FunctionalSyntax.parseIndividual docId) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIndividual_sim_doc hr hd)
        (p3F := fun st hpk => stepNext FunctionalSyntaxFast.parseLiteral (fun _ _ _ _ _ => parseLiteral_pos_valid) src len st hpk)
        (p3R := FunctionalSyntax.parseLiteral) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseLiteral_sim_doc hr hd)
        "DataPropertyAssertion" (fun a b c => .logical (.dataAssertion a b c)) (fun a b c => .logical (.dataAssertion a b c))
        (fun _ _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- NegativeDataPropertyAssertion
    have htref := (tok_kw_eq_iff htwf .kwNegativeDataPropertyAssertion "NegativeDataPropertyAssertion" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext (stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid >>= fun (a, ⟨st4, h4, hpk4⟩) =>
            stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st4 hpk4 >>= fun (b, ⟨st5, h5, hpk5⟩) =>
            stepNext FunctionalSyntaxFast.parseLiteral (fun _ _ _ _ _ => parseLiteral_pos_valid) src len st5 hpk5 >>= fun (c, ⟨st6, h6, hpk6⟩) =>
            stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st6 hpk6 >>=
            fun ((), ⟨st7, h7, hpk7⟩) => .ok (.logical (.negativeDataAssertion a b c), (⟨st7, by omega, hpk7⟩ : NextState len stF.pos))) >>=
            fun (it, st') => .ok (parsedItemToRef it, st')) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid with
          | error _ => rfl
          | ok q1 => rcases q1 with ⟨a, ⟨st4, h4, hpk4⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st4 hpk4 with
            | error _ => rfl
            | ok q2 => rcases q2 with ⟨b, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseLiteral (fun _ _ _ _ _ => parseLiteral_pos_valid) src len st5 hpk5 with
              | error _ => rfl
              | ok q3 => rcases q3 with ⟨c, ⟨st6, h6, hpk6⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st6 hpk6 with
                | error _ => rfl | ok q4 => rcases q4 with ⟨⟨⟩, ⟨st7, h7, hpk7⟩⟩; rfl
      rw [hEqF]
      exact simStep_arg3_rparen hrel3 hdoc3
        (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st hpk)
        (p1R := FunctionalSyntax.parseIRI) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIRI_sim_doc hr hd)
        (p2F := fun st hpk => stepNext FunctionalSyntaxFast.parseIndividual (fun _ _ _ _ _ => parseIndividual_pos_valid) src len st hpk)
        (p2R := FunctionalSyntax.parseIndividual docId) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseIndividual_sim_doc hr hd)
        (p3F := fun st hpk => stepNext FunctionalSyntaxFast.parseLiteral (fun _ _ _ _ _ => parseLiteral_pos_valid) src len st hpk)
        (p3R := FunctionalSyntax.parseLiteral) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseLiteral_sim_doc hr hd)
        "NegativeDataPropertyAssertion" (fun a b c => .logical (.negativeDataAssertion a b c)) (fun a b c => .logical (.negativeDataAssertion a b c))
        (fun _ _ _ => rfl) (by omega)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl

/-- Helper for all 8 list/n-ary axioms (`EquivalentClasses`, `DisjointClasses`, `DisjointUnion`,
    `EquivalentObjectProperties`, `DisjointObjectProperties`, `EquivalentDataProperties`,
    `DisjointDataProperties`, `SameIndividual`, `DifferentIndividuals`). -/
private theorem peek_some_peeked {src : String} {len : Nat} {st st1 : ParseState} {tok : TokSlice}
    (h : peek src len st = .ok (some tok, st1)) : st1.peeked = some tok := by
  unfold peek at h
  cases hp : st.peeked with
  | some t =>
    rw [hp] at h; injection h with h1; injection h1 with h2 h3
    injection h2 with ht; subst ht; subst h3; exact hp
  | none =>
    rw [hp] at h; dsimp only at h
    cases hs : scanNext src len st.pos with
    | error _ => rw [hs] at h; cases h
    | ok o =>
      rw [hs] at h
      cases o with
      | none => cases h
      | some t =>
        injection h with h1; injection h1 with h2 h3
        injection h2 with ht; subst ht; subst h3; rfl

private theorem peek_valid {src : String} {len : Nat} {st st1 : ParseState} {r : Option TokSlice}
    (hpk : PeekValid len st) (h : peek src len st = .ok (r, st1)) : PeekValid len st1 := by
  unfold peek at h
  cases hp : st.peeked with
  | some t =>
    rw [hp] at h; injection h with h1; injection h1 with _ hs; subst hs; exact hpk
  | none =>
    rw [hp] at h; dsimp only at h
    cases hs : scanNext src len st.pos with
    | error _ => rw [hs] at h; cases h
    | ok o =>
      rw [hs] at h
      cases o with
      | none =>
        injection h with h1; injection h1 with _ hs2; subst hs2; exact hpk
      | some t =>
        injection h with h1; injection h1 with _ hs2; subst hs2
        intro t' ht'; injection ht' with heq; subst heq
        exact scanNext_pos_lt hs

/-- Position monotonicity and `PeekValid` preservation for `parseManyUntilRParenGo`. -/
private theorem parseManyUntilRParenGo_pos_valid {α : Type} {p : Parser α} {src : String} {len : Nat}
    {hp : ∀ st x st', PeekValid len st → p src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st'} :
    ∀ {n : Nat} {st st' : ParseState} {xs : List α} {acc : Array α} (hpk : PeekValid len st),
      len - st.pos ≤ n →
      parseManyUntilRParenGo p src len hp st hpk acc = .ok (xs, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st'
  | 0, st, st', xs, acc, hpk, hle, h => by
    rw [parseManyUntilRParenGo] at h
    split at h
    · cases h
    · rename_i tok st1 hp1
      have hpos1 := peek_pos_eq hp1
      have hpk1 := peek_valid hpk hp1
      have hpkd := peek_some_peeked hp1
      have hbounds := hpk1 tok hpkd
      split at h
      · injection h with h1; injection h1 with _ hs; subst hs; dsimp only; omega
      · split at h
        · cases h
        · rename_i x st2 hx
          have := (hp st1 x st2 hpk1 hx).1
          omega
    · cases h
  | n + 1, st, st', xs, acc, hpk, hle, h => by
    rw [parseManyUntilRParenGo] at h
    split at h
    · cases h
    · rename_i tok st1 hp1
      have hpos1 := peek_pos_eq hp1
      have hpk1 := peek_valid hpk hp1
      have hpkd := peek_some_peeked hp1
      have hbounds := hpk1 tok hpkd
      split at h
      · injection h with h1; injection h1 with _ hs; subst hs
        exact ⟨by dsimp only; omega, fun _ h' => by cases h'⟩
      · split at h
        · cases h
        · rename_i x st2 hx
          have hstep := hp st1 x st2 hpk1 hx
          have hih := parseManyUntilRParenGo_pos_valid (n := n) hstep.2 (by omega) h
          exact ⟨by omega, hih.2⟩
    · cases h

private theorem parseAtLeastTwo_pos_valid {α : Type} {what : String} {p : Parser α} {src : String}
    {len : Nat}
    {hp : ∀ st x st', PeekValid len st → p src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st'}
    {st st' : ParseState} {xs : List α} (hpk : PeekValid len st)
    (h : FunctionalSyntaxFast.parseAtLeastTwo what p src len hp st hpk = .ok (xs, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold FunctionalSyntaxFast.parseAtLeastTwo parseManyUntilRParen at h
  cases hm : parseManyUntilRParenGo p src len hp st hpk #[] with
  | error _ => rw [hm] at h; cases h
  | ok q =>
    rcases q with ⟨xs', st1⟩; rw [hm] at h; dsimp only at h
    split at h
    · cases h
    · injection h with h1; injection h1 with _ hs; subst hs
      exact parseManyUntilRParenGo_pos_valid hpk (Nat.le_refl _) hm

private theorem parseItem_nary_sim {src : String} {len : Nat} {docId : String}
    {stF st1 : ParseState} {cs restCs : List Char} {stR : ExpandState} {tok : TokSlice}
    (hrel : StreamStateRel src len stF cs stR)
    (hn : nextTok src len stF = .ok (tok, st1))
    (href : refScanNext cs = .ok (some (tokToRef src tok, restCs)))
    (htwf : TokSliceWF src len tok)
    (hrel1 : StreamStateRel src len st1 restCs stR) (hdoc1 : st1.docId = docId)
    (hkw : tok.kw = .kwEquivalentClasses ∨ tok.kw = .kwDisjointClasses ∨ tok.kw = .kwDisjointUnion ∨
           tok.kw = .kwEquivalentObjectProperties ∨ tok.kw = .kwDisjointObjectProperties ∨
           tok.kw = .kwEquivalentDataProperties ∨ tok.kw = .kwDisjointDataProperties ∨
           tok.kw = .kwSameIndividual ∨ tok.kw = .kwDifferentIndividuals) :
    SimStep src len docId cs stR
      (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st'))
      (fun ts => FunctionalSyntax.parseBodyItem docId ts stR) := by
  have hlt1 := (nextTok_pos_valid hrel.peekValid hn).1
  rcases hkw with hkw | hkw | hkw | hkw | hkw | hkw | hkw | hkw | hkw
  · -- EquivalentClasses
    have htref := (tok_kw_eq_iff htwf .kwEquivalentClasses "EquivalentClasses" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          ((match parseClassExprListCore src len st3 hrel3.peekValid #[] with
            | .error e => .error e
            | .ok (xs, ⟨st4, _, _⟩) =>
              if xs.length < 2 then .error "EquivalentClasses requires at least 2 arguments" else .ok (xs, st4)) >>=
            fun (cs, st4) => .ok (.logical (.equivalentClasses cs), st4)) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases parseClassExprListCore src len st3 hrel3.peekValid #[] with
          | error _ => rfl
          | ok q => rcases q with ⟨xs, ⟨st4, _, _⟩⟩; dsimp only; by_cases hlt2 : xs.length < 2 <;> simp [hlt2, stripNext, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, parsedItemToRef]
      rw [hEqF]
      exact simStep_map (fun cs => ParsedBodyItem.logical (.equivalentClasses cs))
        (parseClassExprList_atLeastTwo_sim hrel3 hdoc3 "EquivalentClasses"
          "EquivalentClasses requires at least 2 arguments" (ne_iriExpansionError_of_char0 (by decide)))
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- DisjointClasses
    have htref := (tok_kw_eq_iff htwf .kwDisjointClasses "DisjointClasses" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          ((match parseClassExprListCore src len st3 hrel3.peekValid #[] with
            | .error e => .error e
            | .ok (xs, ⟨st4, _, _⟩) =>
              if xs.length < 2 then .error "DisjointClasses requires at least 2 arguments" else .ok (xs, st4)) >>=
            fun (cs, st4) => .ok (.logical (.disjointClasses cs), st4)) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
          cases parseClassExprListCore src len st3 hrel3.peekValid #[] with
          | error _ => rfl
          | ok q => rcases q with ⟨xs, ⟨st4, _, _⟩⟩; dsimp only; by_cases hlt2 : xs.length < 2 <;> simp [hlt2, stripNext, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, parsedItemToRef]
      rw [hEqF]
      exact simStep_map (fun cs => ParsedBodyItem.logical (.disjointClasses cs))
        (parseClassExprList_atLeastTwo_sim hrel3 hdoc3 "DisjointClasses"
          "DisjointClasses requires at least 2 arguments" (ne_iriExpansionError_of_char0 (by decide)))
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- DisjointUnion
    have htref := (tok_kw_eq_iff htwf .kwDisjointUnion "DisjointUnion" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (bodyR := fun rem0 st0 =>
          FunctionalSyntax.parseIRI rem0 st0 >>= fun (h, rem1, st1) =>
          FunctionalSyntax.parseAtLeastTwo "DisjointUnion" (FunctionalSyntax.parseClassExpr docId)
            (fun _ _ _ _ _ => ref_parseClassExpr_len_lt) rem1 st1 >>= fun (cs, rem2, st2) =>
          .ok (.logical (.disjointUnion h cs), rem2, st2))
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hstep := simStep_next_bind
        (pF1 := stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid)
        (by rw [stripNext_stepNext]; exact parseIRI_sim_doc hrel3 hdoc3)
        (fF := fun h st4 _ hpk4 =>
          (match parseClassExprListCore src len st4 hpk4 #[] with
           | .error e => .error e
           | .ok (xs, ⟨st5, _, _⟩) =>
             if xs.length < 2 then .error "DisjointUnion requires at least 2 arguments" else .ok (xs, st5)) >>=
          fun (cs, st5) => .ok (ParsedBodyItem.logical (.disjointUnion h cs), st5))
        (fR := fun h rem1 st1 =>
          FunctionalSyntax.parseAtLeastTwo "DisjointUnion" (FunctionalSyntax.parseClassExpr docId)
            (fun _ _ _ _ _ => ref_parseClassExpr_len_lt) rem1 st1 >>= fun (cs, rem2, st2) =>
          .ok (.logical (.disjointUnion h cs), rem2, st2))
        (fun h st4 _ _ cs4 stR4 _ hrel4 hdoc4 =>
          simStep_map (fun cs => ParsedBodyItem.logical (.disjointUnion h cs))
            (parseClassExprList_atLeastTwo_sim hrel4 hdoc4 "DisjointUnion"
              "DisjointUnion requires at least 2 arguments" (ne_iriExpansionError_of_char0 (by decide))))
      refine simStep_congr_fast (simStep_congr_ref hstep fun ts => ?_) ?_
      · simp only [bind, Except.bind]
        cases FunctionalSyntax.parseIRI ts stR3 with
        | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
      · have hc : parseItemCore src len stF hrel.peekValid =
            (stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid >>= fun (h, ⟨st4, h4, hpk4⟩) =>
             parseClassExprListCore src len st4 hpk4 #[] >>= fun (cs, ⟨st5, h5, hpk5⟩) =>
             if cs.length < 2 then throw "DisjointUnion requires at least 2 arguments"
             else pure (.logical (.disjointUnion h cs), (⟨st5, by omega, hpk5⟩ : NextState len stF.pos))) := by
          unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
        rw [parseItem_eq_stripNext, hc]
        cases stepNext FunctionalSyntaxFast.parseIRI (fun _ _ _ _ _ => parseIRI_pos_valid) src len st3 hrel3.peekValid with
        | error _ => rfl
        | ok q1 =>
          rcases q1 with ⟨h, ⟨st4, h4, hpk4⟩⟩; dsimp only [bind, Except.bind]
          cases parseClassExprListCore src len st4 hpk4 #[] with
          | error _ => rfl
          | ok q2 =>
            rcases q2 with ⟨xs, ⟨st5, h5, hpk5⟩⟩; dsimp only
            by_cases hlt2 : xs.length < 2 <;>
              simp [hlt2, stripNext, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, parsedItemToRef]
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- EquivalentObjectProperties
    have htref := (tok_kw_eq_iff htwf .kwEquivalentObjectProperties "EquivalentObjectProperties" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (FunctionalSyntaxFast.parseAtLeastTwo "EquivalentObjectProperties" FunctionalSyntaxFast.parseObjProp
            src len (fun _ _ _ hpk' h => parseObjProp_pos_valid hpk' h) st3 hrel3.peekValid >>=
            fun (rs, st4) => .ok (.logical (.equivalentObjectProperties rs), st4)) := by
        have hc : parseItemCore src len stF hrel.peekValid =
            (match hm : FunctionalSyntaxFast.parseAtLeastTwo "EquivalentObjectProperties" FunctionalSyntaxFast.parseObjProp
                src len (fun _ _ _ hpk' h => parseObjProp_pos_valid hpk' h) st3 hrel3.peekValid with
             | .error e => .error e
             | .ok (rs, st4) => .ok (.logical (.equivalentObjectProperties rs),
               (⟨st4, by have := (parseAtLeastTwo_pos_valid hrel3.peekValid hm).1; omega,
                 (parseAtLeastTwo_pos_valid hrel3.peekValid hm).2⟩ : NextState len stF.pos))) := by
          unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]; rfl
        rw [parseItem_eq_stripNext, hc]; split
        · rename_i e hm; rw [hm]; rfl
        · rename_i rs st4 hm; conv => rhs; rw [hm]
          rfl
      rw [hEqF]
      exact simStep_map (fun rs => ParsedBodyItem.logical (.equivalentObjectProperties rs))
        (parseAtLeastTwo_sim (what := "EquivalentObjectProperties") (ctx := "EquivalentObjectProperties")
          (pF := FunctionalSyntaxFast.parseObjProp)
          (hpF := fun _ _ _ hpk' h => parseObjProp_pos_valid hpk' h)
          (pR := FunctionalSyntax.parseObjProp) (hdecR := fun _ _ _ _ _ => ref_parseObjProp_len_lt)
          (fun st => by simp [FunctionalSyntax.parseObjProp, FunctionalSyntax.parseIRI, bind, Except.bind]; exact ne_iriExpansionError_of_char0 (by decide))
          (fun _ _ _ hr hd => parseObjProp_sim_doc hr hd) (ne_iriExpansionError_of_char0 (by decide)) hrel3 hdoc3)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- DisjointObjectProperties
    have htref := (tok_kw_eq_iff htwf .kwDisjointObjectProperties "DisjointObjectProperties" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (FunctionalSyntaxFast.parseAtLeastTwo "DisjointObjectProperties" FunctionalSyntaxFast.parseObjProp
            src len (fun _ _ _ hpk' h => parseObjProp_pos_valid hpk' h) st3 hrel3.peekValid >>=
            fun (rs, st4) => .ok (.logical (.disjointObjectProperties rs), st4)) := by
        have hc : parseItemCore src len stF hrel.peekValid =
            (match hm : FunctionalSyntaxFast.parseAtLeastTwo "DisjointObjectProperties" FunctionalSyntaxFast.parseObjProp
                src len (fun _ _ _ hpk' h => parseObjProp_pos_valid hpk' h) st3 hrel3.peekValid with
             | .error e => .error e
             | .ok (rs, st4) => .ok (.logical (.disjointObjectProperties rs),
               (⟨st4, by have := (parseAtLeastTwo_pos_valid hrel3.peekValid hm).1; omega,
                 (parseAtLeastTwo_pos_valid hrel3.peekValid hm).2⟩ : NextState len stF.pos))) := by
          unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]; rfl
        rw [parseItem_eq_stripNext, hc]; split
        · rename_i e hm; rw [hm]; rfl
        · rename_i rs st4 hm; conv => rhs; rw [hm]
          rfl
      rw [hEqF]
      exact simStep_map (fun rs => ParsedBodyItem.logical (.disjointObjectProperties rs))
        (parseAtLeastTwo_sim (what := "DisjointObjectProperties") (ctx := "DisjointObjectProperties")
          (pF := FunctionalSyntaxFast.parseObjProp)
          (hpF := fun _ _ _ hpk' h => parseObjProp_pos_valid hpk' h)
          (pR := FunctionalSyntax.parseObjProp) (hdecR := fun _ _ _ _ _ => ref_parseObjProp_len_lt)
          (fun st => by simp [FunctionalSyntax.parseObjProp, FunctionalSyntax.parseIRI, bind, Except.bind]; exact ne_iriExpansionError_of_char0 (by decide))
          (fun _ _ _ hr hd => parseObjProp_sim_doc hr hd) (ne_iriExpansionError_of_char0 (by decide)) hrel3 hdoc3)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- EquivalentDataProperties
    have htref := (tok_kw_eq_iff htwf .kwEquivalentDataProperties "EquivalentDataProperties" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (FunctionalSyntaxFast.parseAtLeastTwo "EquivalentDataProperties" FunctionalSyntaxFast.parseIRI
            src len (fun _ _ _ hpk' h => parseIRI_pos_valid hpk' h) st3 hrel3.peekValid >>=
            fun (ds, st4) => .ok (.logical (.equivalentDataProperties ds), st4)) := by
        have hc : parseItemCore src len stF hrel.peekValid =
            (match hm : FunctionalSyntaxFast.parseAtLeastTwo "EquivalentDataProperties" FunctionalSyntaxFast.parseIRI
                src len (fun _ _ _ hpk' h => parseIRI_pos_valid hpk' h) st3 hrel3.peekValid with
             | .error e => .error e
             | .ok (ds, st4) => .ok (.logical (.equivalentDataProperties ds),
               (⟨st4, by have := (parseAtLeastTwo_pos_valid hrel3.peekValid hm).1; omega,
                 (parseAtLeastTwo_pos_valid hrel3.peekValid hm).2⟩ : NextState len stF.pos))) := by
          unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]; rfl
        rw [parseItem_eq_stripNext, hc]; split
        · rename_i e hm; rw [hm]; rfl
        · rename_i ds st4 hm; conv => rhs; rw [hm]
          rfl
      rw [hEqF]
      exact simStep_map (fun ds => ParsedBodyItem.logical (.equivalentDataProperties ds))
        (parseAtLeastTwo_sim (what := "EquivalentDataProperties") (ctx := "EquivalentDataProperties")
          (pF := FunctionalSyntaxFast.parseIRI)
          (hpF := fun _ _ _ hpk' h => parseIRI_pos_valid hpk' h)
          (pR := FunctionalSyntax.parseIRI) (hdecR := fun _ _ _ _ _ => ref_parseIRI_len_lt)
          (fun st => by simp [FunctionalSyntax.parseIRI]; exact ne_iriExpansionError_of_char0 (by decide))
          (fun _ _ _ hr hd => parseIRI_sim_doc hr hd) (ne_iriExpansionError_of_char0 (by decide)) hrel3 hdoc3)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- DisjointDataProperties
    have htref := (tok_kw_eq_iff htwf .kwDisjointDataProperties "DisjointDataProperties" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (FunctionalSyntaxFast.parseAtLeastTwo "DisjointDataProperties" FunctionalSyntaxFast.parseIRI
            src len (fun _ _ _ hpk' h => parseIRI_pos_valid hpk' h) st3 hrel3.peekValid >>=
            fun (ds, st4) => .ok (.logical (.disjointDataProperties ds), st4)) := by
        have hc : parseItemCore src len stF hrel.peekValid =
            (match hm : FunctionalSyntaxFast.parseAtLeastTwo "DisjointDataProperties" FunctionalSyntaxFast.parseIRI
                src len (fun _ _ _ hpk' h => parseIRI_pos_valid hpk' h) st3 hrel3.peekValid with
             | .error e => .error e
             | .ok (ds, st4) => .ok (.logical (.disjointDataProperties ds),
               (⟨st4, by have := (parseAtLeastTwo_pos_valid hrel3.peekValid hm).1; omega,
                 (parseAtLeastTwo_pos_valid hrel3.peekValid hm).2⟩ : NextState len stF.pos))) := by
          unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]; rfl
        rw [parseItem_eq_stripNext, hc]; split
        · rename_i e hm; rw [hm]; rfl
        · rename_i ds st4 hm; conv => rhs; rw [hm]
          rfl
      rw [hEqF]
      exact simStep_map (fun ds => ParsedBodyItem.logical (.disjointDataProperties ds))
        (parseAtLeastTwo_sim (what := "DisjointDataProperties") (ctx := "DisjointDataProperties")
          (pF := FunctionalSyntaxFast.parseIRI)
          (hpF := fun _ _ _ hpk' h => parseIRI_pos_valid hpk' h)
          (pR := FunctionalSyntax.parseIRI) (hdecR := fun _ _ _ _ _ => ref_parseIRI_len_lt)
          (fun st => by simp [FunctionalSyntax.parseIRI]; exact ne_iriExpansionError_of_char0 (by decide))
          (fun _ _ _ hr hd => parseIRI_sim_doc hr hd) (ne_iriExpansionError_of_char0 (by decide)) hrel3 hdoc3)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- SameIndividual
    have htref := (tok_kw_eq_iff htwf .kwSameIndividual "SameIndividual" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (FunctionalSyntaxFast.parseAtLeastTwo "SameIndividual" FunctionalSyntaxFast.parseIndividual
            src len (fun _ _ _ hpk' h => parseIndividual_pos_valid hpk' h) st3 hrel3.peekValid >>=
            fun (inds, st4) => .ok (.logical (.sameIndividuals inds), st4)) := by
        have hc : parseItemCore src len stF hrel.peekValid =
            (match hm : FunctionalSyntaxFast.parseAtLeastTwo "SameIndividual" FunctionalSyntaxFast.parseIndividual
                src len (fun _ _ _ hpk' h => parseIndividual_pos_valid hpk' h) st3 hrel3.peekValid with
             | .error e => .error e
             | .ok (inds, st4) => .ok (.logical (.sameIndividuals inds),
               (⟨st4, by have := (parseAtLeastTwo_pos_valid hrel3.peekValid hm).1; omega,
                 (parseAtLeastTwo_pos_valid hrel3.peekValid hm).2⟩ : NextState len stF.pos))) := by
          unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]; rfl
        rw [parseItem_eq_stripNext, hc]; split
        · rename_i e hm; rw [hm]; rfl
        · rename_i inds st4 hm; conv => rhs; rw [hm]
          rfl
      rw [hEqF]
      exact simStep_map (fun inds => ParsedBodyItem.logical (.sameIndividuals inds))
        (parseAtLeastTwo_sim (what := "SameIndividual") (ctx := "SameIndividual")
          (pF := FunctionalSyntaxFast.parseIndividual)
          (hpF := fun _ _ _ hpk' h => parseIndividual_pos_valid hpk' h)
          (pR := FunctionalSyntax.parseIndividual docId) (hdecR := fun _ _ _ _ _ => ref_parseIndividual_len_lt)
          (fun st => by simp [FunctionalSyntax.parseIndividual, FunctionalSyntax.parseIRI, bind, Except.bind]; exact ne_iriExpansionError_of_char0 (by decide))
          (fun _ _ _ hr hd => parseIndividual_sim_doc hr hd) (ne_iriExpansionError_of_char0 (by decide)) hrel3 hdoc3)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- DifferentIndividuals
    have htref := (tok_kw_eq_iff htwf .kwDifferentIndividuals "DifferentIndividuals" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (FunctionalSyntaxFast.parseAtLeastTwo "DifferentIndividuals" FunctionalSyntaxFast.parseIndividual
            src len (fun _ _ _ hpk' h => parseIndividual_pos_valid hpk' h) st3 hrel3.peekValid >>=
            fun (inds, st4) => .ok (.logical (.differentIndividuals inds), st4)) := by
        have hc : parseItemCore src len stF hrel.peekValid =
            (match hm : FunctionalSyntaxFast.parseAtLeastTwo "DifferentIndividuals" FunctionalSyntaxFast.parseIndividual
                src len (fun _ _ _ hpk' h => parseIndividual_pos_valid hpk' h) st3 hrel3.peekValid with
             | .error e => .error e
             | .ok (inds, st4) => .ok (.logical (.differentIndividuals inds),
               (⟨st4, by have := (parseAtLeastTwo_pos_valid hrel3.peekValid hm).1; omega,
                 (parseAtLeastTwo_pos_valid hrel3.peekValid hm).2⟩ : NextState len stF.pos))) := by
          unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]; rfl
        rw [parseItem_eq_stripNext, hc]; split
        · rename_i e hm; rw [hm]; rfl
        · rename_i inds st4 hm; conv => rhs; rw [hm]
          rfl
      rw [hEqF]
      exact simStep_map (fun inds => ParsedBodyItem.logical (.differentIndividuals inds))
        (parseAtLeastTwo_sim (what := "DifferentIndividuals") (ctx := "DifferentIndividuals")
          (pF := FunctionalSyntaxFast.parseIndividual)
          (hpF := fun _ _ _ hpk' h => parseIndividual_pos_valid hpk' h)
          (pR := FunctionalSyntax.parseIndividual docId) (hdecR := fun _ _ _ _ _ => ref_parseIndividual_len_lt)
          (fun st => by simp [FunctionalSyntax.parseIndividual, FunctionalSyntax.parseIRI, bind, Except.bind]; exact ne_iriExpansionError_of_char0 (by decide))
          (fun _ _ _ hr hd => parseIndividual_sim_doc hr hd) (ne_iriExpansionError_of_char0 (by decide)) hrel3 hdoc3)
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl

/-- Helper for `SubObjectPropertyOf` (chain vs plain inclusion) and `HasKey`. -/
private theorem parseItem_subObjProp_hasKey_sim {src : String} {len : Nat} {docId : String}
    {stF st1 : ParseState} {cs restCs : List Char} {stR : ExpandState} {tok : TokSlice}
    (hrel : StreamStateRel src len stF cs stR)
    (hn : nextTok src len stF = .ok (tok, st1))
    (href : refScanNext cs = .ok (some (tokToRef src tok, restCs)))
    (htwf : TokSliceWF src len tok)
    (hrel1 : StreamStateRel src len st1 restCs stR) (hdoc1 : st1.docId = docId)
    (hkw : tok.kw = .kwSubObjectPropertyOf ∨ tok.kw = .kwHasKey) :
    SimStep src len docId cs stR
      (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st'))
      (fun ts => FunctionalSyntax.parseBodyItem docId ts stR) := by
  have hlt1 := (nextTok_pos_valid hrel.peekValid hn).1
  rcases hkw with hkw | hkw
  · -- SubObjectPropertyOf
    have htref := (tok_kw_eq_iff htwf .kwSubObjectPropertyOf "SubObjectPropertyOf" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (bodyR := fun rem0 st0 =>
          match rem0 with
          | .keyword "ObjectPropertyChain" :: .lparen :: rem1 =>
            FunctionalSyntax.parseAtLeastTwo "ObjectPropertyChain" FunctionalSyntax.parseObjProp
              (fun _ _ _ _ _ => ref_parseObjProp_len_lt) rem1 st0 >>= fun (rs, rem2, st1') =>
            FunctionalSyntax.parseObjProp rem2 st1' >>= fun (sup, rem3, st2') =>
            expectRParenTok "SubObjectPropertyOf" rem3 >>= fun rem4 =>
            .ok (.logical (.subObjectPropertyChain rs sup), rem4, st2')
          | .keyword "ObjectPropertyChain" :: _ => .error "expected '(' after ObjectPropertyChain"
          | _ =>
            FunctionalSyntax.parseObjProp rem0 st0 >>= fun (r, rem1, st1') =>
            FunctionalSyntax.parseObjProp rem1 st1' >>= fun (s, rem2, st2') =>
            expectRParenTok "SubObjectPropertyOf" rem2 >>= fun rem3 =>
            .ok (.logical (.subObjectProperty r s), rem3, st2'))
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have ⟨hp_ok, _⟩ := peek_rel hrel3
      cases hp : peek src len st3 with
      | error e =>
        have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) = .error e := by
          have hc : parseItemCore src len stF hrel.peekValid = .error e := by
            unfold parseItemCore; split
            · rename_i _ h'; rw [hn] at h'; cases h'
            · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
              subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
              split
              · rename_i e' h'; rw [hp] at h'; injection h' with he; subst he; rfl
              · rename_i _ _ h'; rw [hp] at h'; cases h'
          rw [parseItem_eq_stripNext, hc]; rfl
        rw [hEqF]; exact simStep_of_peek_error hrel3 hp
      | ok pr =>
        rcases pr with ⟨opt, st4⟩
        obtain ⟨hrel4, hdoc4, hp_none, hp_some⟩ := hp_ok opt st4 hp
        have hdoc4' : st4.docId = docId := by rw [hdoc4, hdoc3]
        have hpeq4 := peek_pos_eq hp
        cases opt with
        | none =>
          have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
              (stripNext (stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st4 hrel4.peekValid >>= fun (r, ⟨st5, h5, hpk5⟩) =>
                stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st5 hpk5 >>= fun (s', ⟨st6, h6, hpk6⟩) =>
                stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st6 hpk6 >>=
                fun ((), ⟨st7, h7, hpk7⟩) => .ok (.logical (.subObjectProperty r s'), (⟨st7, by have := hpeq4; omega, hpk7⟩ : NextState len stF.pos))) >>=
                fun (it, st') => .ok (parsedItemToRef it, st')) := by
            rw [parseItem_eq_stripNext]; congr 1; congr 1
            unfold parseItemCore; split
            · rename_i _ h'; rw [hn] at h'; cases h'
            · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
              subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
              split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i o' s4' h'; rw [hp] at h'; injection h' with h''; injection h'' with ho hs4
                subst o'; subst hs4; simp only [Option.map_none]
                cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st4 hrel4.peekValid with
                | error _ => rfl
                | ok q1 => rcases q1 with ⟨r, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st5 hpk5 with
                  | error _ => rfl
                  | ok q2 => rcases q2 with ⟨s', ⟨st6, h6, hpk6⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st6 hpk6 with
                    | error _ => rfl | ok q3 => rcases q3 with ⟨⟨⟩, ⟨st7, h7, hpk7⟩⟩; rfl
          rw [hEqF]
          have hsub := simStep_arg2_rparen (basePos := stF.pos) hrel4 hdoc4'
            (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st hpk)
            (p1R := FunctionalSyntax.parseObjProp) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseObjProp_sim_doc hr hd)
            (p2F := fun st hpk => stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st hpk)
            (p2R := FunctionalSyntax.parseObjProp) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseObjProp_sim_doc hr hd)
            "SubObjectPropertyOf" (fun r s => .logical (.subObjectProperty r s)) (fun r s => .logical (.subObjectProperty r s))
            (fun _ _ => rfl) (by have := hpeq4; omega)
          have hnil := hp_none rfl
          refine ⟨fun v stF' hf => ?_, fun ts htok => ?_⟩
          · obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := hsub.1 v stF' hf
            refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
            obtain ⟨ts, htok, hr⟩ := hback remTs hrem
            cases ts with
            | nil => exact ⟨[], htok, hr⟩
            | cons _ _ => obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok; rw [hnil] at href0; cases href0
          · cases ts with
            | nil => exact hsub.2 [] htok
            | cons _ _ => obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok; rw [hnil] at href0; cases href0
        | some ctok =>
          obtain ⟨hpk4, restCs4, href4, _, htwf4⟩ := hp_some ctok rfl
          by_cases hch : (ctok.kw == .kwObjectPropertyChain) = true
          · have htref4 := (tok_kw_eq_iff htwf4 .kwObjectPropertyChain "ObjectPropertyChain" rfl).mp hch
            obtain ⟨restCs4', href4', _, hrel5⟩ := consumePeeked_rel hrel4 hpk4
            rw [htref4] at href4'
            have hst5_next : nextTok src len st4 = .ok (ctok, { st4 with pos := ctok.nextPos, peeked := none }) := by
              unfold nextTok; rw [hpk4]
            have hdoc5 : ({ st4 with pos := ctok.nextPos, peeked := none } : ParseState).docId = docId := hdoc4'
            have hlt5 := (nextTok_pos_valid hrel4.peekValid hst5_next).1
            have hch_opt : ((some ctok).map (·.kw) == some .kwObjectPropertyChain) = true := by
              simp [kwTag_eq_of_beq hch]
            apply simStep_after_peek href4'
            · refine simStep_lparen_dep (errNoLParen := "expected '(' after ObjectPropertyChain")
                (bodyR := fun rem1 =>
                  FunctionalSyntax.parseAtLeastTwo "ObjectPropertyChain" FunctionalSyntax.parseObjProp
                    (fun _ _ _ _ _ => ref_parseObjProp_len_lt) rem1 stR3 >>= fun (rs, rem2, st1') =>
                  FunctionalSyntax.parseObjProp rem2 st1' >>= fun (sup, rem3, st2') =>
                  expectRParenTok "SubObjectPropertyOf" rem3 >>= fun rem4 =>
                  .ok (.logical (.subObjectPropertyChain rs sup), rem4, st2'))
                hrel5 hdoc5 (ne_iriExpansionError_of_char0 (by decide))
                (fun e hlp => by
                  have hc : parseItemCore src len stF hrel.peekValid = .error e := by
                    unfold parseItemCore; split
                    · rename_i _ h'; rw [hn] at h'; cases h'
                    · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
                      subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
                      split
                      · rename_i _ h'; rw [hp] at h'; cases h'
                      · rename_i o' s4' h'; rw [hp] at h'; injection h' with h''; injection h'' with ho hs4
                        subst o'; subst hs4; simp only [hch_opt, ↓reduceIte]
                        rw [stepNext_ok hst5_next]; dsimp only
                        rw [stepNext_error hlp]
                  rw [parseItem_eq_stripNext, hc]; rfl)
                (fun st6 cs6 hlp hrel6 hdoc6 => ?_)
              have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
                  (FunctionalSyntaxFast.parseAtLeastTwo "ObjectPropertyChain" FunctionalSyntaxFast.parseObjProp
                    src len (fun _ _ _ hpk' h => parseObjProp_pos_valid hpk' h) st6 hrel6.peekValid >>= fun (rs, st7) =>
                   FunctionalSyntaxFast.parseObjProp src len st7 >>= fun (sup, st8) =>
                   expectRParen src len st8 >>= fun ((), st9) => .ok (.logical (.subObjectPropertyChain rs sup), st9)) := by
                have hc : parseItemCore src len stF hrel.peekValid =
                    (match hm : FunctionalSyntaxFast.parseAtLeastTwo "ObjectPropertyChain" FunctionalSyntaxFast.parseObjProp
                        src len (fun _ _ _ hpk' h => parseObjProp_pos_valid hpk' h) st6 hrel6.peekValid with
                     | .error e => .error e
                     | .ok (rs, st7) =>
                       have hsp7 : len - st7.pos < len - st6.pos ∧ PeekValid len st7 := by
                         unfold FunctionalSyntaxFast.parseAtLeastTwo parseManyUntilRParen at hm
                         cases hm' : parseManyUntilRParenGo FunctionalSyntaxFast.parseObjProp src len
                             (fun _ _ _ hpk' h => parseObjProp_pos_valid hpk' h) st6 hrel6.peekValid #[] with
                         | error _ => rw [hm'] at hm; cases hm
                         | ok q =>
                           rcases q with ⟨xs, st7'⟩; rw [hm'] at hm; dsimp only at hm
                           split at hm
                           · cases hm
                           · injection hm with h1; injection h1 with _ hs; subst hs
                             exact parseManyUntilRParenGo_pos_valid hrel6.peekValid (Nat.le_refl _) hm'
                       stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st7 hsp7.2 >>= fun (sup, ⟨st8, h8, hpk8⟩) =>
                       stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st8 hpk8 >>= fun ((), ⟨st9, h9, hpk9⟩) =>
                       .ok (.logical (.subObjectPropertyChain rs sup), (⟨st9, by have := hpeq4; have := hsp7.1; have := (expectLParen_pos_valid hrel5.peekValid hlp).1; omega, hpk9⟩ : NextState len stF.pos))) := by
                  unfold parseItemCore; split
                  · rename_i _ h'; rw [hn] at h'; cases h'
                  · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
                    subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
                    split
                    · rename_i _ h'; rw [hp] at h'; cases h'
                    · rename_i o' s4' h'; rw [hp] at h'; injection h' with h''; injection h'' with ho hs4
                      subst o'; subst hs4; simp only [hch_opt, ↓reduceIte]
                      rw [stepNext_ok hst5_next]; dsimp only
                      rw [stepNext_ok hlp]; dsimp only; rfl
                rw [parseItem_eq_stripNext, hc]
                split
                · rename_i e hm
                  conv => rhs; rw [hm]
                  rfl
                · rename_i rs st7 hm
                  conv => rhs; rw [hm]
                  dsimp only [bind, Except.bind]
                  cases hsup : FunctionalSyntaxFast.parseObjProp src len st7 with
                  | error e => rw [stepNext_error hsup]; rfl
                  | ok q =>
                    rcases q with ⟨sup, st8⟩; rw [stepNext_ok hsup]; dsimp only
                    cases hrp : expectRParen src len st8 with
                    | error e => rw [stepNext_error hrp]; rfl
                    | ok q2 => rcases q2 with ⟨⟨⟩, st9⟩; rw [stepNext_ok hrp]; rfl
              rw [hEqF]
              have hchain := simStep_bind
                (parseAtLeastTwo_sim (what := "ObjectPropertyChain") (ctx := "ObjectPropertyChain")
                  (pF := FunctionalSyntaxFast.parseObjProp)
                  (hpF := fun _ _ _ hpk' h => parseObjProp_pos_valid hpk' h)
                  (pR := FunctionalSyntax.parseObjProp) (hdecR := fun _ _ _ _ _ => ref_parseObjProp_len_lt)
                  (fun st => by simp [FunctionalSyntax.parseObjProp, FunctionalSyntax.parseIRI, bind, Except.bind]; exact ne_iriExpansionError_of_char0 (by decide))
                  (fun _ _ _ hr hd => parseObjProp_sim_doc hr hd) (ne_iriExpansionError_of_char0 (by decide)) hrel6 hdoc6)
                fun rs st7 cs7 stR7 hrel7 hdoc7 =>
                  simStep_bind (parseObjProp_sim_doc hrel7 hdoc7) fun sup st8 cs8 stR8 hrel8 hdoc8 =>
                    simStep_congr_fast
                      (resF2 := expectRParen src len st8 >>= fun ((), st9) => .ok (ParsedBodyItem.logical (.subObjectPropertyChain rs sup), st9))
                      (simStep_close_rparen (ctx := "SubObjectPropertyOf") hrel8 hdoc8 (ParsedBodyItem.logical (.subObjectPropertyChain rs sup)))
                      (by simp only [bind, Except.bind]; cases expectRParen src len st8 with | error _ => rfl | ok q => rcases q with ⟨⟨⟩, _⟩; rfl)
              refine simStep_congr_ref hchain fun ts => ?_
              simp only [bind, Except.bind]
              cases FunctionalSyntax.parseAtLeastTwo "ObjectPropertyChain" FunctionalSyntax.parseObjProp
                (fun _ _ _ _ _ => ref_parseObjProp_len_lt) ts stR3 with
              | error _ => rfl
              | ok q1 => rcases q1 with ⟨rs, rem2, st1'⟩; dsimp only; cases FunctionalSyntax.parseObjProp rem2 st1' with
                | error _ => rfl | ok q2 => rcases q2 with ⟨sup, rem3, st2'⟩; dsimp only; cases expectRParenTok "SubObjectPropertyOf" rem3 <;> rfl
            · intro rem; cases rem with | nil => rfl | cons t r => cases t <;> rfl
          · have hchf : ((some ctok).map (·.kw) == some .kwObjectPropertyChain) = false := by
              simp only [Option.map_some, beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
              intro heq; exact hch (beq_iff_eq.mpr heq)
            have hnot_ch : tokToRef src ctok ≠ .keyword "ObjectPropertyChain" := fun h =>
              hch ((tok_kw_eq_iff htwf4 .kwObjectPropertyChain "ObjectPropertyChain" rfl).mpr h)
            have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
                (stripNext (stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st4 hrel4.peekValid >>= fun (r, ⟨st5, h5, hpk5⟩) =>
                  stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st5 hpk5 >>= fun (s', ⟨st6, h6, hpk6⟩) =>
                  stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st6 hpk6 >>=
                  fun ((), ⟨st7, h7, hpk7⟩) => .ok (.logical (.subObjectProperty r s'), (⟨st7, by have := hpeq4; omega, hpk7⟩ : NextState len stF.pos))) >>=
                  fun (it, st') => .ok (parsedItemToRef it, st')) := by
              rw [parseItem_eq_stripNext]; congr 1; congr 1
              unfold parseItemCore; split
              · rename_i _ h'; rw [hn] at h'; cases h'
              · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
                subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]
                split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i o' s4' h'; rw [hp] at h'; injection h' with h''; injection h'' with ho hs4
                  subst o'; subst hs4; simp only [hchf, Bool.false_eq_true, ↓reduceIte]
                  cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st4 hrel4.peekValid with
                  | error _ => rfl
                  | ok q1 => rcases q1 with ⟨r, ⟨st5, h5, hpk5⟩⟩; dsimp only; cases stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st5 hpk5 with
                    | error _ => rfl
                    | ok q2 => rcases q2 with ⟨s', ⟨st6, h6, hpk6⟩⟩; dsimp only; cases stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st6 hpk6 with
                      | error _ => rfl | ok q3 => rcases q3 with ⟨⟨⟩, ⟨st7, h7, hpk7⟩⟩; rfl
            rw [hEqF]
            have hsub := simStep_arg2_rparen (basePos := stF.pos) hrel4 hdoc4'
              (p1F := fun st hpk => stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st hpk)
              (p1R := FunctionalSyntax.parseObjProp) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseObjProp_sim_doc hr hd)
              (p2F := fun st hpk => stepNext FunctionalSyntaxFast.parseObjProp (fun _ _ _ _ _ => parseObjProp_pos_valid) src len st hpk)
              (p2R := FunctionalSyntax.parseObjProp) (fun st cs stR hr hd => by rw [stripNext_stepNext]; exact parseObjProp_sim_doc hr hd)
              "SubObjectPropertyOf" (fun r s => .logical (.subObjectProperty r s)) (fun r s => .logical (.subObjectProperty r s))
              (fun _ _ => rfl) (by have := hpeq4; have := hlt1; have := hlt3; omega)
            have href_eq : ∀ r0, (match tokToRef src ctok :: r0 with
                | .keyword "ObjectPropertyChain" :: .lparen :: rem1 =>
                  FunctionalSyntax.parseAtLeastTwo "ObjectPropertyChain" FunctionalSyntax.parseObjProp
                    (fun _ _ _ _ _ => ref_parseObjProp_len_lt) rem1 stR3 >>= fun (rs, rem2, st1') =>
                  FunctionalSyntax.parseObjProp rem2 st1' >>= fun (sup, rem3, st2') =>
                  expectRParenTok "SubObjectPropertyOf" rem3 >>= fun rem4 =>
                  .ok (ParsedBodyItem.logical (.subObjectPropertyChain rs sup), rem4, st2')
                | .keyword "ObjectPropertyChain" :: _ => .error "expected '(' after ObjectPropertyChain"
                | _ =>
                  FunctionalSyntax.parseObjProp (tokToRef src ctok :: r0) stR3 >>= fun (r, rem1, st1') =>
                  FunctionalSyntax.parseObjProp rem1 st1' >>= fun (s, rem2, st2') =>
                  expectRParenTok "SubObjectPropertyOf" rem2 >>= fun rem3 =>
                  .ok (ParsedBodyItem.logical (.subObjectProperty r s), rem3, st2')) =
                (FunctionalSyntax.parseObjProp (tokToRef src ctok :: r0) stR3 >>= fun (r, rem1, st1') =>
                 FunctionalSyntax.parseObjProp rem1 st1' >>= fun (s, rem2, st2') =>
                 expectRParenTok "SubObjectPropertyOf" rem2 >>= fun rem3 =>
                 .ok (ParsedBodyItem.logical (.subObjectProperty r s), rem3, st2')) := fun r0 => by
              cases htr : tokToRef src ctok with
              | keyword k =>
                by_cases hk : k = "ObjectPropertyChain"
                · subst hk; exact False.elim (hnot_ch htr)
                · cases r0 with | nil => simp [hk] | cons t1 r1 => cases t1 <;> simp [hk]
              | _ => rfl
            refine ⟨fun v stF' hf => ?_, fun ts htok => ?_⟩
            · obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := hsub.1 v stF' hf
              refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
              obtain ⟨ts, htok, hr⟩ := hback remTs hrem
              cases ts with
              | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href4] at hnone; cases hnone
              | cons t0 r0 =>
                obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
                rw [href4] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
                subst ht; refine ⟨tokToRef src ctok :: r0, htok, ?_⟩; dsimp only; rw [href_eq]; exact hr
            · cases ts with
              | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href4] at hnone; cases hnone
              | cons t0 r0 =>
                obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
                rw [href4] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
                subst ht; dsimp only; rw [href_eq]; exact hsub.2 (tokToRef src ctok :: r0) htok
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with | nil => rfl | cons t r => cases t with | lparen => simp only [bind, Except.bind]; cases FunctionalSyntax.skipAnnotations r <;> rfl | _ => rfl
  · -- HasKey
    have htref := (tok_kw_eq_iff htwf .kwHasKey "HasKey" rfl).mp (beq_iff_eq.mpr hkw)
    rw [htref] at href
    apply simStep_after_peek_axiomOpen href hrel1 hdoc1
        (fun e hpo => by
          rw [parseItem_eq_stripNext]; unfold parseItemCore; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
            subst t'; subst s'; dsimp only; rw [hkw]; simp [bind, Except.bind, hpo, stripNext])
    · intro st3 hlt3 hpk3 cs3 stR3 hpo hrel3 hdoc3
      have hfast_base : ∀ (r : Except String (ParsedItem × NextState len stF.pos)),
          (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (stripNext r >>= fun (it, st') => .ok (parsedItemToRef it, st')) →
          ∀ e, r = .error e →
          (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) = .error e := by
        intro r hr e he; rw [hr, he]; rfl
      have hhk_core : parseItemCore src len stF hrel.peekValid =
          (parseClassExprCore src len st3 hrel3.peekValid >>= fun (c, ⟨st4, h4, hpk4⟩) =>
            stepNext expectLParen (fun _ _ _ _ _ => expectLParen_pos_valid) src len st4 hpk4 >>= fun ((), ⟨st5, h5, hpk5⟩) =>
            match hos : parseManyUntilRParen FunctionalSyntaxFast.parseObjProp src len
                (fun _ _ _ hpk' h => parseObjProp_pos_valid hpk' h) st5 hpk5 with
            | .error e => .error e
            | .ok (os, st6) =>
              have hsp6 := parseManyUntilRParenGo_pos_valid hpk5 (Nat.le_refl _) hos
              stepNext expectLParen (fun _ _ _ _ _ => expectLParen_pos_valid) src len st6 hsp6.2 >>= fun ((), ⟨st7, h7, hpk7⟩) =>
              match hds : parseManyUntilRParen FunctionalSyntaxFast.parseIRI src len
                  (fun _ _ _ hpk' h => parseIRI_pos_valid hpk' h) st7 hpk7 with
              | .error e => .error e
              | .ok (ds, st8) =>
                have hsp8 := parseManyUntilRParenGo_pos_valid hpk7 (Nat.le_refl _) hds
                stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st8 hsp8.2 >>= fun ((), ⟨st9, h9, hpk9⟩) =>
                .ok (.logical (.hasKey c os ds), (⟨st9, by have := hsp6.1; have := hsp8.1; omega, hpk9⟩ : NextState len stF.pos))) := by
        unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [hkw]; simp only [bind, Except.bind, hpo]; rfl
      refine simStep_dep_bind
        (resF := parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st'))
        (fR := fun c rem1 st1' =>
          match rem1 with
          | .lparen :: rem2 =>
            FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseObjProp
              (fun _ _ _ _ _ => ref_parseObjProp_len_lt) [] rem2 st1' >>= fun (os, rem3, st2') =>
            match rem3 with
            | .lparen :: rem4 =>
              FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseIRI
                (fun _ _ _ _ _ => ref_parseIRI_len_lt) [] rem4 st2' >>= fun (ds, rem5, st3') =>
              expectRParenTok "HasKey" rem5 >>= fun rem6 => .ok (ParsedBodyItem.logical (.hasKey c os ds), rem6, st3')
            | _ => .error "expected '(' for data property list in HasKey"
          | _ => .error "expected '(' for object property list in HasKey")
        (parseClassExpr_sim hrel3 hdoc3)
        (fun e he => by
          rw [← stripNext_parseClassExprCore] at he
          rw [parseItem_eq_stripNext, hhk_core, stripNext_is_error he]; rfl)
        (fun c st4 cs4 stR4 hce hrel4 hdoc4 => ?_)
      rw [← stripNext_parseClassExprCore] at hce
      obtain ⟨h4, hpk4, hce'⟩ := stripNext_is_ok hce
      refine simStep_lparen_dep
        (resF := parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st'))
        (errNoLParen := "expected '(' for object property list in HasKey")
        (bodyR := fun rem2 =>
          FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseObjProp
            (fun _ _ _ _ _ => ref_parseObjProp_len_lt) [] rem2 stR4 >>= fun (os, rem3, st2') =>
          match rem3 with
          | .lparen :: rem4 =>
            FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseIRI
              (fun _ _ _ _ _ => ref_parseIRI_len_lt) [] rem4 st2' >>= fun (ds, rem5, st3') =>
            expectRParenTok "HasKey" rem5 >>= fun rem6 => .ok (ParsedBodyItem.logical (.hasKey c os ds), rem6, st3')
          | _ => .error "expected '(' for data property list in HasKey")
        hrel4 hdoc4 (ne_iriExpansionError_of_char0 (by decide))
        (fun e hlp4 => by
          have hslp : stepNext expectLParen (fun _ _ _ _ _ => expectLParen_pos_valid) src len st4 hpk4 = .error e :=
            stepNext_error hlp4
          rw [parseItem_eq_stripNext, hhk_core, hce']; simp only [bind, Except.bind, hslp]; rfl)
        (fun st5 cs5 hlp4 hrel5 hdoc5 => ?_)
      have hslp4 : stepNext expectLParen (fun _ _ _ _ _ => expectLParen_pos_valid) src len st4 hpk4 =
          .ok ((), ⟨st5, (expectLParen_pos_valid hpk4 hlp4).1, hrel5.peekValid⟩) :=
        stepNext_ok hlp4
      have hhk_lp4 : parseItemCore src len stF hrel.peekValid =
          (match hos : parseManyUntilRParen FunctionalSyntaxFast.parseObjProp src len
              (fun _ _ _ hpk' h => parseObjProp_pos_valid hpk' h) st5 hrel5.peekValid with
           | .error e => .error e
           | .ok (os, st6) =>
             have hsp6 := parseManyUntilRParenGo_pos_valid hrel5.peekValid (Nat.le_refl _) hos
             stepNext expectLParen (fun _ _ _ _ _ => expectLParen_pos_valid) src len st6 hsp6.2 >>= fun ((), ⟨st7, h7, hpk7⟩) =>
             match hds : parseManyUntilRParen FunctionalSyntaxFast.parseIRI src len
                 (fun _ _ _ hpk' h => parseIRI_pos_valid hpk' h) st7 hpk7 with
             | .error e => .error e
             | .ok (ds, st8) =>
               have hsp8 := parseManyUntilRParenGo_pos_valid hpk7 (Nat.le_refl _) hds
               stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st8 hsp8.2 >>= fun ((), ⟨st9, h9, hpk9⟩) =>
               .ok (.logical (.hasKey c os ds), (⟨st9, by have := h4; have := (expectLParen_pos_valid hpk4 hlp4).1; have := hsp6.1; have := hsp8.1; omega, hpk9⟩ : NextState len stF.pos))) := by
        rw [hhk_core, hce']; dsimp only [bind, Except.bind]; rw [hslp4]
      have hm1 := parseManyUntilRParenGo_sim (pF := FunctionalSyntaxFast.parseObjProp)
        (hpF := fun _ _ _ hpk' h => parseObjProp_pos_valid hpk' h)
        (pR := FunctionalSyntax.parseObjProp) (hdecR := fun _ _ _ _ _ => ref_parseObjProp_len_lt)
        (fun st => by simp [FunctionalSyntax.parseObjProp, FunctionalSyntax.parseIRI, bind, Except.bind]; exact ne_iriExpansionError_of_char0 (by decide))
        (fun _ _ _ hr hd => parseObjProp_sim_doc hr hd)
        hrel5 hdoc5 (Nat.le_refl _) #[]
      refine simStep_congr_ref
        (simStep_dep_bind
          (resF := parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st'))
          (fR := fun os rem3 st2' =>
            match rem3 with
            | .lparen :: rem4 =>
              FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseIRI
                (fun _ _ _ _ _ => ref_parseIRI_len_lt) [] rem4 st2' >>= fun (ds, rem5, st3') =>
              expectRParenTok "HasKey" rem5 >>= fun rem6 => .ok (ParsedBodyItem.logical (.hasKey c os ds), rem6, st3')
            | _ => .error "expected '(' for data property list in HasKey")
          hm1
          (fun e hos => by
            have hos' : parseManyUntilRParen FunctionalSyntaxFast.parseObjProp src len
                (fun _ _ _ hpk' h => parseObjProp_pos_valid hpk' h) st5 hrel5.peekValid = .error e := hos
            rw [parseItem_eq_stripNext, hhk_lp4]; split
            · rename_i e' h'; rw [hos'] at h'; injection h' with he; subst he; rfl
            · rename_i _ _ h'; rw [hos'] at h'; cases h')
          (fun os st6 cs6 stR6 hos hrel6 hdoc6 => ?_))
        (fun ts => by
          simp only [bind, Except.bind, List.reverse_nil]
          cases FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseObjProp
            (fun _ _ _ _ _ => ref_parseObjProp_len_lt) [] ts stR4 with
          | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl)
      have hos' : parseManyUntilRParen FunctionalSyntaxFast.parseObjProp src len
          (fun _ _ _ hpk' h => parseObjProp_pos_valid hpk' h) st5 hrel5.peekValid = .ok (os, st6) := hos
      have hhk_os : parseItemCore src len stF hrel.peekValid =
          (stepNext expectLParen (fun _ _ _ _ _ => expectLParen_pos_valid) src len st6 hrel6.peekValid >>= fun ((), ⟨st7, h7, hpk7⟩) =>
           match hds : parseManyUntilRParen FunctionalSyntaxFast.parseIRI src len
               (fun _ _ _ hpk' h => parseIRI_pos_valid hpk' h) st7 hpk7 with
           | .error e => .error e
           | .ok (ds, st8) =>
             have hsp8 := parseManyUntilRParenGo_pos_valid hpk7 (Nat.le_refl _) hds
             stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st8 hsp8.2 >>= fun ((), ⟨st9, h9, hpk9⟩) =>
             .ok (.logical (.hasKey c os ds), (⟨st9, by have := h4; have := (expectLParen_pos_valid hpk4 hlp4).1; have := (parseManyUntilRParenGo_pos_valid hrel5.peekValid (Nat.le_refl _) hos).1; have := hsp8.1; omega, hpk9⟩ : NextState len stF.pos))) := by
        rw [hhk_lp4]; split
        · rename_i _ h'; rw [hos'] at h'; cases h'
        · rename_i os' st6' h'; rw [hos'] at h'; injection h' with h''; injection h'' with h1 h2
          subst h1; subst h2; rfl
      refine simStep_lparen_dep
        (resF := parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st'))
        (errNoLParen := "expected '(' for data property list in HasKey")
        (bodyR := fun rem4 =>
          FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseIRI
            (fun _ _ _ _ _ => ref_parseIRI_len_lt) [] rem4 stR6 >>= fun (ds, rem5, st3') =>
          expectRParenTok "HasKey" rem5 >>= fun rem6 => .ok (ParsedBodyItem.logical (.hasKey c os ds), rem6, st3'))
        hrel6 hdoc6 (ne_iriExpansionError_of_char0 (by decide))
        (fun e hlp6 => by
          have hslp : stepNext expectLParen (fun _ _ _ _ _ => expectLParen_pos_valid) src len st6 hrel6.peekValid = .error e :=
            stepNext_error hlp6
          rw [parseItem_eq_stripNext, hhk_os, hslp]; rfl)
        (fun st7 cs7 hlp6 hrel7 hdoc7 => ?_)
      have hslp6 : stepNext expectLParen (fun _ _ _ _ _ => expectLParen_pos_valid) src len st6 hrel6.peekValid =
          .ok ((), ⟨st7, (expectLParen_pos_valid hrel6.peekValid hlp6).1, hrel7.peekValid⟩) :=
        stepNext_ok hlp6
      have hhk_lp6 : parseItemCore src len stF hrel.peekValid =
          (match hds : parseManyUntilRParen FunctionalSyntaxFast.parseIRI src len
              (fun _ _ _ hpk' h => parseIRI_pos_valid hpk' h) st7 hrel7.peekValid with
           | .error e => .error e
           | .ok (ds, st8) =>
             have hsp8 := parseManyUntilRParenGo_pos_valid hrel7.peekValid (Nat.le_refl _) hds
             stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st8 hsp8.2 >>= fun ((), ⟨st9, h9, hpk9⟩) =>
             .ok (.logical (.hasKey c os ds), (⟨st9, by have := h4; have := (expectLParen_pos_valid hpk4 hlp4).1; have := (parseManyUntilRParenGo_pos_valid hrel5.peekValid (Nat.le_refl _) hos).1; have := (expectLParen_pos_valid hrel6.peekValid hlp6).1; have := hsp8.1; omega, hpk9⟩ : NextState len stF.pos))) := by
        rw [hhk_os, hslp6]; rfl
      have hm2 := parseManyUntilRParenGo_sim (pF := FunctionalSyntaxFast.parseIRI)
        (hpF := fun _ _ _ hpk' h => parseIRI_pos_valid hpk' h)
        (pR := FunctionalSyntax.parseIRI) (hdecR := fun _ _ _ _ _ => ref_parseIRI_len_lt)
        (fun st => by simp [FunctionalSyntax.parseIRI]; exact ne_iriExpansionError_of_char0 (by decide))
        (fun _ _ _ hr hd => parseIRI_sim_doc hr hd)
        hrel7 hdoc7 (Nat.le_refl _) #[]
      refine simStep_congr_ref
        (simStep_dep_bind
          (resF := parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st'))
          (fR := fun ds rem5 st3' =>
            expectRParenTok "HasKey" rem5 >>= fun rem6 => .ok (ParsedBodyItem.logical (.hasKey c os ds), rem6, st3'))
          hm2
          (fun e hds => by
            have hds' : parseManyUntilRParen FunctionalSyntaxFast.parseIRI src len
                (fun _ _ _ hpk' h => parseIRI_pos_valid hpk' h) st7 hrel7.peekValid = .error e := hds
            rw [parseItem_eq_stripNext, hhk_lp6]; split
            · rename_i e' h2'; rw [hds'] at h2'; injection h2' with he; subst he; rfl
            · rename_i _ _ h2'; rw [hds'] at h2'; cases h2')
          (fun ds st8 cs8 stR8 hds hrel8 hdoc8 => ?_))
        (fun ts => by
          simp only [bind, Except.bind, List.reverse_nil]
          cases FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseIRI
            (fun _ _ _ _ _ => ref_parseIRI_len_lt) [] ts stR6 with
          | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl)
      have hds' : parseManyUntilRParen FunctionalSyntaxFast.parseIRI src len
          (fun _ _ _ hpk' h => parseIRI_pos_valid hpk' h) st7 hrel7.peekValid = .ok (ds, st8) := hds
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (match expectRParen src len st8 with
           | .error e => .error e
           | .ok ((), st9) => .ok (ParsedBodyItem.logical (.hasKey c os ds), st9)) := by
        have hhk_ds : parseItemCore src len stF hrel.peekValid =
            (stepNext expectRParen (fun _ _ _ _ _ => expectRParen_pos_valid) src len st8 hrel8.peekValid >>= fun ((), ⟨st9, h9, hpk9⟩) =>
             .ok (.logical (.hasKey c os ds), (⟨st9, by have := h4; have := (expectLParen_pos_valid hpk4 hlp4).1; have := (parseManyUntilRParenGo_pos_valid hrel5.peekValid (Nat.le_refl _) hos).1; have := (expectLParen_pos_valid hrel6.peekValid hlp6).1; have := (parseManyUntilRParenGo_pos_valid hrel7.peekValid (Nat.le_refl _) hds).1; omega, hpk9⟩ : NextState len stF.pos))) := by
          rw [hhk_lp6]; split
          · rename_i _ h2'; rw [hds'] at h2'; cases h2'
          · rename_i ds' st8' h2'; rw [hds'] at h2'; injection h2' with h2''; injection h2'' with h3 h4'
            subst h3; subst h4'; rfl
        rw [parseItem_eq_stripNext, hhk_ds]
        cases hrp : expectRParen src len st8 with
        | error e => rw [stepNext_error hrp]; rfl
        | ok q => rcases q with ⟨⟨⟩, st9⟩; rw [stepNext_ok hrp]; rfl
      rw [hEqF]
      refine simStep_congr_ref (simStep_close_rparen (ctx := "HasKey") hrel8 hdoc8 (ParsedBodyItem.logical (.hasKey c os ds))) fun ts => ?_
      simp only [bind, Except.bind]; cases expectRParenTok "HasKey" ts <;> rfl
    · intro rem; rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
      cases rem with
      | nil => rfl
      | cons t r =>
        cases t with
        | lparen =>
          simp only [bind, Except.bind]
          cases FunctionalSyntax.skipAnnotations r with
          | error _ => rfl
          | ok rem0 =>
            dsimp only
            cases FunctionalSyntax.parseClassExpr docId rem0 stR with
            | error _ => rfl
            | ok q => rcases q with ⟨_, _, _⟩; rfl
        | _ => rfl

/-- Exact simulation of `parseItem` against `FunctionalSyntax.parseBodyItem` whenever the next
    token is not `Import`. -/
theorem parseItem_sim {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId)
    (hnotImp : ∀ tok st1, nextTok src len stF = .ok (tok, st1) → tok.kw ≠ .kwImport) :
    SimStep src len docId cs stR
      (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st'))
      (fun ts => FunctionalSyntax.parseBodyItem docId ts stR) := by
  have ⟨hn_ok, _⟩ := nextTok_rel hrel
  cases hn : nextTok src len stF with
  | error e =>
    have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) = .error e := by
      rw [parseItem_eq_stripNext]; unfold parseItemCore; split
      · rename_i e' h'; rw [hn] at h'; injection h' with he; subst he; rfl
      · rename_i _ _ h'; rw [hn] at h'; cases h'
    rw [hEqF]
    have ⟨hp_ok, _⟩ := peek_rel hrel
    cases hp : peek src len stF with
    | error e' =>
      have heeq : e' = e := by
        unfold nextTok at hn; unfold peek at hp
        cases hpk : stF.peeked with
        | some _ => simp [hpk] at hp
        | none =>
          simp only [hpk] at hp hn
          cases hs : scanNext src len stF.pos with
          | error e2 => rw [hs] at hp hn; injection hp with h1; injection hn with h2; rw [← h1, ← h2]
          | ok opt => cases opt <;> simp [hs] at hp
      subst heeq; exact simStep_of_peek_error hrel hp
    | ok pr =>
      rcases pr with ⟨opt, stp⟩
      cases opt with
      | none =>
        exact simStep_of_peek_none_error hrel hp (by unfold FunctionalSyntax.parseBodyItem; rfl)
          (ne_iriExpansionError_of_char0 (by decide))
      | some tok =>
        exfalso; obtain ⟨_, _, _, hp_some⟩ := hp_ok (some tok) stp hp
        obtain ⟨_, _, _, _, _⟩ := hp_some tok rfl
        unfold nextTok at hn; unfold peek at hp
        cases hpk : stF.peeked with
        | some _ => simp [hpk] at hn
        | none =>
          simp only [hpk] at hp hn
          cases hs : scanNext src len stF.pos with
          | error _ => simp [hs] at hp
          | ok opt => cases opt <;> simp [hs] at hp hn
  | ok pr =>
    rcases pr with ⟨tok, st1⟩
    obtain ⟨restCs, href, htwf, hrel1, hdoc1⟩ := hn_ok tok st1 hn
    have hdoc1' : st1.docId = docId := by rw [hdoc1, hdoc]
    have hneImp := hnotImp tok st1 hn
    if h1 : tok.kw = .kwFunctionalObjectProperty ∨ tok.kw = .kwInverseFunctionalObjectProperty ∨
            tok.kw = .kwReflexiveObjectProperty ∨ tok.kw = .kwIrreflexiveObjectProperty ∨
            tok.kw = .kwSymmetricObjectProperty ∨ tok.kw = .kwAsymmetricObjectProperty ∨
            tok.kw = .kwTransitiveObjectProperty then
      exact parseItem_unary_objProp_sim hrel hn href htwf hrel1 hdoc1' h1
    else if h2 : tok.kw = .kwSubClassOf ∨ tok.kw = .kwClassAssertion ∨
                 tok.kw = .kwObjectPropertyDomain ∨ tok.kw = .kwObjectPropertyRange ∨
                 tok.kw = .kwSubAnnotationPropertyOf ∨ tok.kw = .kwAnnotationPropertyDomain ∨
                 tok.kw = .kwAnnotationPropertyRange ∨ tok.kw = .kwInverseObjectProperties ∨
                 tok.kw = .kwSubDataPropertyOf ∨ tok.kw = .kwDataPropertyDomain ∨
                 tok.kw = .kwDataPropertyRange ∨ tok.kw = .kwDatatypeDefinition ∨
                 tok.kw = .kwFunctionalDataProperty then
      exact parseItem_binary_sim hrel hn href htwf hrel1 hdoc1' h2
    else if h3 : tok.kw = .kwAnnotationAssertion ∨ tok.kw = .kwObjectPropertyAssertion ∨
                 tok.kw = .kwNegativeObjectPropertyAssertion ∨ tok.kw = .kwDataPropertyAssertion ∨
                 tok.kw = .kwNegativeDataPropertyAssertion then
      exact parseItem_ternary_sim hrel hn href htwf hrel1 hdoc1' h3
    else if h4 : tok.kw = .kwEquivalentClasses ∨ tok.kw = .kwDisjointClasses ∨ tok.kw = .kwDisjointUnion ∨
                 tok.kw = .kwEquivalentObjectProperties ∨ tok.kw = .kwDisjointObjectProperties ∨
                 tok.kw = .kwEquivalentDataProperties ∨ tok.kw = .kwDisjointDataProperties ∨
                 tok.kw = .kwSameIndividual ∨ tok.kw = .kwDifferentIndividuals then
      exact parseItem_nary_sim hrel hn href htwf hrel1 hdoc1' h4
    else if h5 : tok.kw = .kwSubObjectPropertyOf ∨ tok.kw = .kwHasKey then
      exact parseItem_subObjProp_hasKey_sim hrel hn href htwf hrel1 hdoc1' h5
    else if h6 : tok.kw = .kwDeclaration then
      have htref := (tok_kw_eq_iff htwf .kwDeclaration "Declaration" rfl).mp (beq_iff_eq.mpr h6)
      rw [htref] at href
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (parseEntityDecl src len st1 hrel1.peekValid >>= fun (d, st2) => .ok (.decl d, st2)) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [h6]; dsimp only
          split
          · rename_i e hd
            conv => rhs; rw [hd]
            rfl
          · rename_i d st2 hd
            conv => rhs; rw [hd]
            rfl
      rw [hEqF]
      apply simStep_after_peek href
      · exact simStep_map ParsedBodyItem.decl (parseEntityDecl_sim hrel1 hdoc1')
      · intro rem
        rw [parseBodyItem_of_open_eq rem stR (by decide) (by decide) (by decide)]
        cases rem with
        | nil => rfl
        | cons t r =>
          cases t with
          | lparen =>
            simp only [bind, Except.bind]
            cases FunctionalSyntax.skipAnnotations r with
            | error _ => rfl
            | ok rem0 =>
              dsimp only
              cases FunctionalSyntax.parseEntity rem0 stR with
              | error _ => rfl
              | ok q => rcases q with ⟨_, rem1, _⟩; dsimp only; cases expectRParenTok "Declaration" rem1 <;> rfl
          | _ => rfl
    else if h7 : tok.kw = .kwAnnotation then
      have htref := (tok_kw_eq_iff htwf .kwAnnotation "Annotation" rfl).mp (beq_iff_eq.mpr h7)
      rw [htref] at href
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (skipBalanced src len st1 hrel1.peekValid >>= fun (_, st2) => .ok (.ontAnnot, st2)) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [h7]; dsimp only
          split
          · rename_i e hb
            conv => rhs; rw [hb]
            rfl
          · rename_i st2 hb
            conv => rhs; rw [hb]
            rfl
      rw [hEqF]
      apply simStep_after_peek href
      · have hsb := skipBalanced_sim hrel1; rw [hdoc1'] at hsb
        exact simStep_map (fun _ => ParsedBodyItem.ontAnnot) hsb
      · intro rem
        unfold FunctionalSyntax.parseBodyItem; simp only [bind, Except.bind]
        cases FunctionalSyntax.skipBalanced rem <;> rfl
    else if h8 : tok.kw = .kwDLSafeRule then
      have htref := (tok_kw_eq_iff htwf .kwDLSafeRule "DLSafeRule" rfl).mp (beq_iff_eq.mpr h8)
      rw [htref] at href
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          (parseSWRLRule src len st1 hrel1.peekValid >>= fun (r, st2) => .ok (.rule r, st2)) := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; rw [h8]; dsimp only
          split
          · rename_i e hr
            conv => rhs; rw [hr]
            rfl
          · rename_i r st2 hr
            conv => rhs; rw [hr]
            rfl
      rw [hEqF]
      apply simStep_after_peek href
      · exact simStep_map ParsedBodyItem.rule (parseSWRLRule_sim hrel1 hdoc1')
      · intro rem
        rw [ref_parseBodyItem_open docId "DLSafeRule" (by decide) rem stR]
        cases rem with
        | nil => rfl
        | cons t r =>
          cases t with
          | lparen =>
            unfold FunctionalSyntax.parseBodyItemParen
            simp only [show ("DLSafeRule" == "Import") = false by decide,
              show ("DLSafeRule" == "DLSafeRule") = true by decide,
              Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
          | _ => rfl
    else
      -- Non-item token: both fast and ref fail with non-budget error
      have hEqF : (parseItem src len stF hrel.peekValid >>= fun (it, st') => .ok (parsedItemToRef it, st')) =
          .error s!"expected axiom keyword, got {tokRepr src tok}" := by
        rw [parseItem_eq_stripNext]; unfold parseItemCore; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs
          subst t'; subst s'; dsimp only; split
          all_goals first | rfl | (rename_i heq; exfalso; simp [heq] at *)
      rw [hEqF]
      refine simStep_after_peek_err href fun rem => ?_
      cases htr : tokToRef src tok with
      | keyword k =>
        have hks := tok_kw_eq_of_ref htwf htr
        have htag : tok.kw = stringToKwTag k := (stringToKwTag_kwTagToString tok.kw k hks).symm
        have hnotImpK : k ≠ "Import" := fun hk => by subst hk; simp [stringToKwTag] at htag; exact hneImp htag
        have hnotAnnK : k ≠ "Annotation" := fun hk => by subst hk; simp [stringToKwTag] at htag; exact h7 htag
        have hnotRuleK : k ≠ "DLSafeRule" := fun hk => by subst hk; simp [stringToKwTag] at htag; exact h8 htag
        rw [parseBodyItem_of_open_eq rem stR hnotAnnK hnotImpK hnotRuleK]
        cases rem with
        | nil =>
          exact ⟨_, rfl, fun h => ne_iriExpansionError_of_prefix (p := "expected '(' after ")
            ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h)⟩
        | cons t r =>
          cases t with
          | lparen =>
            simp only [bind, Except.bind]
            cases hsa : FunctionalSyntax.skipAnnotations r with
            | error e =>
              exact ⟨e, rfl, fun he => ref_skipAnnotations_ne_budget r (Nat.le_refl _) (by rw [hsa, he])⟩
            | ok rem0 =>
              dsimp only; split
              all_goals first
                | exact ⟨_, rfl, fun h => ne_iriExpansionError_of_prefix (p := "unsupported Functional Syntax axiom: ")
                    ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h)⟩
                | (exfalso; rw [htag] at h1 h2 h3 h4 h5 h6 h7 h8
                   first | exact h1 (by decide) | exact h2 (by decide) | exact h3 (by decide) | exact h4 (by decide)
                         | exact h5 (by decide) | exact h6 (by decide) | exact h7 (by decide) | exact h8 (by decide))
          | _ =>
            exact ⟨_, rfl, fun h => ne_iriExpansionError_of_prefix (p := "expected '(' after ")
              ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h)⟩
      | _ =>
        unfold FunctionalSyntax.parseBodyItem
        exact ⟨_, rfl, fun h => ne_iriExpansionError_of_prefix (p := "expected axiom keyword, got ")
          ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h)⟩

/-! ### 3. Header Simulation (`parsePrefixDecls`, `parseOptionalHeaderIRI`, `parseHeader`) -/

private theorem ref_parsePrefixDecls_other {ts : List Token} {st : ExpandState}
    (hnot : ∀ rest, ts ≠ .keyword "Prefix" :: rest) :
    FunctionalSyntax.parsePrefixDecls ts st = .ok (ts, st) := by
  unfold FunctionalSyntax.parsePrefixDecls
  cases ts with
  | nil => rfl
  | cons t r =>
    cases t with
    | keyword k =>
      by_cases hk : k = "Prefix"
      · subst hk; exact False.elim (hnot r rfl)
      · simp [hk]
    | _ => rfl

/-- Exact simulation of `parsePrefixDecls` against `FunctionalSyntax.parsePrefixDecls`. -/
theorem parsePrefixDecls_sim {src : String} {len : Nat} {docId : String} :
    ∀ {n : Nat} {stF : ParseState} {cs : List Char} {stR : ExpandState}
      (hrel : StreamStateRel src len stF cs stR),
      stF.docId = docId → len - stF.pos ≤ n →
      SimStep src len docId cs stR
        (FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid)
        (fun ts => FunctionalSyntax.parsePrefixDecls ts stR >>= fun (rem, st') => .ok ((), rem, st')) := by
  intro n; induction n with
  | zero =>
    intro stF cs stR hrel hdoc hle
    have ⟨hp_ok, _⟩ := peek_rel hrel
    cases hp : peek src len stF with
    | error e =>
      have hEqF : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid = .error e := by
        rw [FunctionalSyntaxFast.parsePrefixDecls]; split
        · rename_i e' h'; rw [hp] at h'; injection h' with he; subst he; rfl
        · rename_i _ _ h'; rw [hp] at h'; cases h'
        · rename_i _ h'; rw [hp] at h'; cases h'
      rw [hEqF]; exact simStep_of_peek_error hrel hp
    | ok pr =>
      rcases pr with ⟨opt, st1⟩
      obtain ⟨hrel1, hdoc1, hp_none, hp_some⟩ := hp_ok opt st1 hp
      have hpeq := peek_pos_eq hp
      cases opt with
      | none =>
        have hEqF : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid = .ok ((), st1) := by
          rw [FunctionalSyntaxFast.parsePrefixDecls]; split
          · rename_i _ h'; rw [hp] at h'; cases h'
          · rename_i _ _ h'; rw [hp] at h'; cases h'
          · rename_i s1' h'; rw [hp] at h'; injection h' with h''; injection h'' with _ hs; subst hs; rfl
        rw [hEqF]
        have hnil := hp_none rfl
        refine ⟨fun u stF' hf => ?_, fun ts htok => ?_⟩
        · injection hf with h'; injection h' with hu hs; subst hu; subst hs
          exact ⟨cs, stR, hrel1, by rw [hdoc1, hdoc], fun remTs hrem => by
            have hrem_nil : remTs = [] := by
              cases remTs with
              | nil => rfl
              | cons _ _ => obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp hrem; rw [hnil] at href0; cases href0
            subst hrem_nil; exact ⟨[], hrem, rfl⟩⟩
        · cases ts with
          | nil => exact ⟨fun u rem st' hr => by
              simp [FunctionalSyntax.parsePrefixDecls, bind, Except.bind] at hr
              rcases hr with ⟨rfl, rfl, rfl⟩
              exact ⟨st1, cs, rfl, hrel1, htok, by rw [hdoc1, hdoc]⟩,
              fun _ hr => by simp [FunctionalSyntax.parsePrefixDecls, bind, Except.bind] at hr⟩
          | cons _ _ => obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok; rw [hnil] at href0; cases href0
      | some tok =>
        obtain ⟨hpk1, _, _, _, _⟩ := hp_some tok rfl
        have hlt := hrel1.peekValid tok hpk1; omega
  | succ n ih =>
    intro stF cs stR hrel hdoc hle
    have ⟨hp_ok, _⟩ := peek_rel hrel
    cases hp : peek src len stF with
    | error e =>
      have hEqF : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid = .error e := by
        rw [FunctionalSyntaxFast.parsePrefixDecls]; split
        · rename_i e' h'; rw [hp] at h'; injection h' with he; subst he; rfl
        · rename_i _ _ h'; rw [hp] at h'; cases h'
        · rename_i _ h'; rw [hp] at h'; cases h'
      rw [hEqF]; exact simStep_of_peek_error hrel hp
    | ok pr =>
      rcases pr with ⟨opt, st1⟩
      obtain ⟨hrel1, hdoc1, hp_none, hp_some⟩ := hp_ok opt st1 hp
      have hpeq := peek_pos_eq hp
      have hdoc1' : st1.docId = docId := by rw [hdoc1, hdoc]
      cases opt with
      | none =>
        have hEqF : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid = .ok ((), st1) := by
          rw [FunctionalSyntaxFast.parsePrefixDecls]; split
          · rename_i _ h'; rw [hp] at h'; cases h'
          · rename_i _ _ h'; rw [hp] at h'; cases h'
          · rename_i s1' h'; rw [hp] at h'; injection h' with h''; injection h'' with _ hs; subst hs; rfl
        rw [hEqF]
        have hnil := hp_none rfl
        refine ⟨fun u stF' hf => ?_, fun ts htok => ?_⟩
        · injection hf with h'; injection h' with hu hs; subst hu; subst hs
          exact ⟨cs, stR, hrel1, hdoc1', fun remTs hrem => by
            have hrem_nil : remTs = [] := by
              cases remTs with
              | nil => rfl
              | cons _ _ => obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp hrem; rw [hnil] at href0; cases href0
            subst hrem_nil; exact ⟨[], hrem, rfl⟩⟩
        · cases ts with
          | nil => exact ⟨fun u rem st' hr => by
              simp [FunctionalSyntax.parsePrefixDecls, bind, Except.bind] at hr
              rcases hr with ⟨rfl, rfl, rfl⟩; exact ⟨st1, cs, rfl, hrel1, htok, hdoc1'⟩,
              fun _ hr => by simp [FunctionalSyntax.parsePrefixDecls, bind, Except.bind] at hr⟩
          | cons _ _ => obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok; rw [hnil] at href0; cases href0
      | some tok =>
        obtain ⟨hpk1, restCs1, href1, _, htwf1⟩ := hp_some tok rfl
        by_cases hpf : (tok.kw != .kwPrefix) = true
        · have hne : tokToRef src tok ≠ .keyword "Prefix" := fun h => by
            have hbeq := (tok_kw_eq_iff htwf1 .kwPrefix "Prefix" rfl).mpr h
            simp [bne, hbeq] at hpf
          have hEqF : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid = .ok ((), st1) := by
            rw [FunctionalSyntaxFast.parsePrefixDecls]; split
            · rename_i _ h'; rw [hp] at h'; cases h'
            · rename_i tok' s1' h'; rw [hp] at h'; injection h' with h''; injection h'' with ht hs
              injection ht with ht'; subst ht'; subst hs; simp [hpf]
            · rename_i _ h'; rw [hp] at h'; cases h'
          rw [hEqF]
          refine ⟨fun u stF' hf => ?_, fun ts htok => ?_⟩
          · injection hf with h'; injection h' with hu hs; subst hu; subst hs
            refine ⟨cs, stR, hrel1, hdoc1', fun remTs hrem => ?_⟩
            cases remTs with
            | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp hrem; rw [href1] at hnone; cases hnone
            | cons t0 r0 =>
              obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp hrem
              rw [href1] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
              subst ht
              refine ⟨tokToRef src tok :: r0, hrem, ?_⟩
              dsimp only; rw [ref_parsePrefixDecls_other (fun _ h => hne (by injection h))]; rfl
          · cases ts with
            | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href1] at hnone; cases hnone
            | cons t0 r0 =>
              obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
              rw [href1] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
              subst ht
              dsimp only; rw [ref_parsePrefixDecls_other (fun _ h => hne (by injection h))]
              simp only [bind, Except.bind]
              refine ⟨fun u rem st' hr => ?_, fun _ hr => by cases hr⟩
              injection hr with h1'; injection h1' with hu h2'; injection h2' with hrem hst
              subst hu; subst hrem; subst hst
              exact ⟨st1, cs, rfl, hrel1, htok, hdoc1'⟩
        · have hpfF : (tok.kw != .kwPrefix) = false := Bool.eq_false_iff.mpr hpf
          have hkw_eq : tok.kw = .kwPrefix := by
            have : (tok.kw == .kwPrefix) = true := by
              cases hb : (tok.kw == .kwPrefix)
              · simp [bne, hb] at hpfF
              · rfl
            exact kwTag_eq_of_beq this
          have htref1 := (tok_kw_eq_iff htwf1 .kwPrefix "Prefix" rfl).mp (beq_iff_eq.mpr hkw_eq)
          obtain ⟨restCs1', href1', _, hrel2⟩ := consumePeeked_rel hrel1 hpk1
          rw [htref1] at href1'
          have hst2_next : nextTok src len st1 = .ok (tok, { st1 with pos := tok.nextPos, peeked := none }) := by
            unfold nextTok; rw [hpk1]
          let st2 : ParseState := { st1 with pos := tok.nextPos, peeked := none }
          have hdoc2 : st2.docId = docId := hdoc1'
          have hlt2 := (nextTok_pos_valid hrel1.peekValid hst2_next).1
          have hmal_ne : "malformed Prefix declaration (expected Prefix(prefixName = <absoluteIRI>))" ≠ iriExpansionError :=
            ne_iriExpansionError_of_char0 (by decide)
          have hUnfold : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid =
              (match hlp : expectLParen src len st2 with
               | .error e => .error e
               | .ok ((), st3) =>
                 have hpk3 := (expectLParen_pos_valid hrel2.peekValid hlp).2
                 match hpfx : nextTok src len st3 with
                 | .error e => .error e
                 | .ok (pfxTok, st4) =>
                   if pfxTok.kind != .prefixName then
                     .error s!"expected prefix name ending with ':', got {tokRepr src pfxTok}"
                   else
                     have hpk4 := (nextTok_pos_valid hpk3 hpfx).2
                     let pfx := rawExtract src pfxTok.start (pfxTok.stop - 1)
                     match heq : nextTok src len st4 with
                     | .error e => .error e
                     | .ok (eqTok, st5) =>
                       if eqTok.kind != .eq then
                         .error s!"expected '=' in Prefix declaration, got {tokRepr src eqTok}"
                       else
                         have hpk5 := (nextTok_pos_valid hpk4 heq).2
                         match hiri : nextTok src len st5 with
                         | .error e => .error e
                         | .ok (iriTok, st6) =>
                           if iriTok.kind != .iri then
                             .error s!"expected <IRI> in Prefix declaration, got {tokRepr src iriTok}"
                           else
                             have hpk6 := (nextTok_pos_valid hpk5 hiri).2
                             match hint : internSlice iriTok src len st6 with
                             | .error e => .error e
                             | .ok (iri, st7) =>
                               have hpk7 := (internSlice_pos_valid hpk6 hint).2
                               match hrp : expectRParen src len st7 with
                               | .error e => .error e
                               | .ok ((), st8) =>
                                 have hpk8 := (expectRParen_pos_valid hpk7 hrp).2
                                 match hadd : addPrefix pfx iri src len st8 with
                                 | .error e => .error e
                                 | .ok ((), st9) =>
                                   have hpk9 : PeekValid len st9 := by
                                     unfold addPrefix at hadd
                                     injection hadd with h1; injection h1 with _ h2; subst h2; exact hpk8
                                   FunctionalSyntaxFast.parsePrefixDecls src len st9 hpk9) := by
            rw [FunctionalSyntaxFast.parsePrefixDecls]; split
            · rename_i _ h'; rw [hp] at h'; cases h'
            · rename_i tok' s1' h'; rw [hp] at h'; injection h' with h''; injection h'' with ht hs
              injection ht with ht'; subst ht'; subst hs; simp only [hpfF, Bool.false_eq_true, ↓reduceIte]
              split
              · rename_i _ h'; rw [hst2_next] at h'; cases h'
              · rename_i _ s2' h'; rw [hst2_next] at h'; injection h' with h''; injection h'' with _ hs2
                subst hs2; rfl
            · rename_i _ h'; rw [hp] at h'; cases h'
          apply simStep_after_peek href1'
          · -- 1. expectLParen
            refine simStep_lparen_dep (errNoLParen := "malformed Prefix declaration (expected Prefix(prefixName = <absoluteIRI>))")
              (bodyR := fun r2 =>
                match r2 with
                | .prefixName pfx :: .eq :: .fullIRI iri :: .rparen :: rest =>
                  FunctionalSyntax.parsePrefixDecls rest (stR.addPrefix pfx iri) >>= fun (rem, st') => .ok ((), rem, st')
                | _ => .error "malformed Prefix declaration (expected Prefix(prefixName = <absoluteIRI>))")
              hrel2 hdoc2 hmal_ne
              (fun e hlp => by
                rw [hUnfold]; split
                · rename_i e' h'; rw [hlp] at h'; injection h' with he; subst he; rfl
                · rename_i _ h'; rw [hlp] at h'; cases h')
              (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
            have hlt3 := (expectLParen_pos_valid hrel2.peekValid hlp).1
            have hUnf3 : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid =
                (match hpfx : nextTok src len st3 with
                 | .error e => .error e
                 | .ok (pfxTok, st4) =>
                   if pfxTok.kind != .prefixName then
                     .error s!"expected prefix name ending with ':', got {tokRepr src pfxTok}"
                   else
                     have hpk4 := (nextTok_pos_valid hrel3.peekValid hpfx).2
                     let pfx := rawExtract src pfxTok.start (pfxTok.stop - 1)
                     match heq : nextTok src len st4 with
                     | .error e => .error e
                     | .ok (eqTok, st5) =>
                       if eqTok.kind != .eq then
                         .error s!"expected '=' in Prefix declaration, got {tokRepr src eqTok}"
                       else
                         have hpk5 := (nextTok_pos_valid hpk4 heq).2
                         match hiri : nextTok src len st5 with
                         | .error e => .error e
                         | .ok (iriTok, st6) =>
                           if iriTok.kind != .iri then
                             .error s!"expected <IRI> in Prefix declaration, got {tokRepr src iriTok}"
                           else
                             have hpk6 := (nextTok_pos_valid hpk5 hiri).2
                             match hint : internSlice iriTok src len st6 with
                             | .error e => .error e
                             | .ok (iri, st7) =>
                               have hpk7 := (internSlice_pos_valid hpk6 hint).2
                               match hrp : expectRParen src len st7 with
                               | .error e => .error e
                               | .ok ((), st8) =>
                                 have hpk8 := (expectRParen_pos_valid hpk7 hrp).2
                                 match hadd : addPrefix pfx iri src len st8 with
                                 | .error e => .error e
                                 | .ok ((), st9) =>
                                   have hpk9 : PeekValid len st9 := by
                                     unfold addPrefix at hadd
                                     injection hadd with h1; injection h1 with _ h2; subst h2; exact hpk8
                                   FunctionalSyntaxFast.parsePrefixDecls src len st9 hpk9) := by
              rw [hUnfold]; split
              · rename_i _ h'; rw [hlp] at h'; cases h'
              · rename_i s3' h'; rw [hlp] at h'; injection h' with h1; injection h1 with _ hs; subst s3'; rfl
            -- 2. nextTok for prefixName
            have ⟨hn3_ok, hn3_fwd⟩ := nextTok_rel hrel3
            cases hpfx : nextTok src len st3 with
            | error e =>
              have hEqF : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid = .error e := by
                rw [hUnf3]; split
                · rename_i e' h'; rw [hpfx] at h'; injection h' with he; subst he; rfl
                · rename_i _ _ h'; rw [hpfx] at h'; cases h'
              rw [hEqF]
              refine ⟨fun _ _ h => (by cases h), fun ts htok => ?_⟩
              cases ts with
              | nil => exact ⟨fun _ _ _ h => (by cases h), fun _ herr => by injection herr with he; subst he; exact ⟨e, rfl, fun h => False.elim (hmal_ne h)⟩⟩
              | cons t r => obtain ⟨_, _, _, hok, _, _, _, _, _⟩ := (hn3_fwd (t :: r) htok).2 t r rfl; rw [hpfx] at hok; cases hok
            | ok q4 =>
              rcases q4 with ⟨pfxTok, st4⟩
              obtain ⟨cs4, href4, htwf4, hrel4, hdoc4⟩ := hn3_ok pfxTok st4 hpfx
              have hdoc4' : st4.docId = docId := by rw [hdoc4, hdoc3]
              have hlt4 := (nextTok_pos_valid hrel3.peekValid hpfx).1
              by_cases hpfxk : (pfxTok.kind != .prefixName) = true
              · have hne4 : ∀ p, tokToRef src pfxTok ≠ .prefixName p := fun p h => by
                  have hk := tokKind_of_tokToRef htwf4 h; simp [bne, hk, tokenToKind] at hpfxk
                have hEqF : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid =
                    .error s!"expected prefix name ending with ':', got {tokRepr src pfxTok}" := by
                  rw [hUnf3]; split
                  · rename_i _ h'; rw [hpfx] at h'; cases h'
                  · rename_i t' s' h'; rw [hpfx] at h'; injection h' with h1; injection h1 with ht hs
                    subst t'; subst s'; simp [hpfxk]
                rw [hEqF]
                refine simStep_after_peek_err href4 fun r => ?_
                cases htr : tokToRef src pfxTok with
                | prefixName p => exact False.elim (hne4 p htr)
                | _ => exact ⟨_, rfl, fun h => False.elim (hmal_ne h)⟩
              · have hpfxkF : (pfxTok.kind != .prefixName) = false := Bool.eq_false_iff.mpr hpfxk
                have hk4 : pfxTok.kind = .prefixName := by
                  cases hb : (pfxTok.kind == .prefixName)
                  · simp [bne, hb] at hpfxkF
                  · exact tokKind_eq_of_beq hb
                have htref4 : tokToRef src pfxTok = .prefixName (rawExtract src pfxTok.start (pfxTok.stop - 1)) := by
                  unfold tokToRef; rw [hk4]
                rw [htref4] at href4
                have hUnf4 : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid =
                    (match heq : nextTok src len st4 with
                     | .error e => .error e
                     | .ok (eqTok, st5) =>
                       if eqTok.kind != .eq then
                         .error s!"expected '=' in Prefix declaration, got {tokRepr src eqTok}"
                       else
                         have hpk5 := (nextTok_pos_valid hrel4.peekValid heq).2
                         match hiri : nextTok src len st5 with
                         | .error e => .error e
                         | .ok (iriTok, st6) =>
                           if iriTok.kind != .iri then
                             .error s!"expected <IRI> in Prefix declaration, got {tokRepr src iriTok}"
                           else
                             have hpk6 := (nextTok_pos_valid hpk5 hiri).2
                             match hint : internSlice iriTok src len st6 with
                             | .error e => .error e
                             | .ok (iri, st7) =>
                               have hpk7 := (internSlice_pos_valid hpk6 hint).2
                               match hrp : expectRParen src len st7 with
                               | .error e => .error e
                               | .ok ((), st8) =>
                                 have hpk8 := (expectRParen_pos_valid hpk7 hrp).2
                                 match hadd : addPrefix (rawExtract src pfxTok.start (pfxTok.stop - 1)) iri src len st8 with
                                 | .error e => .error e
                                 | .ok ((), st9) =>
                                   have hpk9 : PeekValid len st9 := by
                                     unfold addPrefix at hadd
                                     injection hadd with h1; injection h1 with _ h2; subst h2; exact hpk8
                                   FunctionalSyntaxFast.parsePrefixDecls src len st9 hpk9) := by
                  rw [hUnf3]; split
                  · rename_i _ h'; rw [hpfx] at h'; cases h'
                  · rename_i t' s' h'; rw [hpfx] at h'; injection h' with h1; injection h1 with ht hs
                    subst t'; subst s'; simp only [hpfxkF, Bool.false_eq_true, ↓reduceIte]
                let pfx := rawExtract src pfxTok.start (pfxTok.stop - 1)
                apply simStep_after_peek href4
                  (bodyR := fun r => match r with
                    | .eq :: .fullIRI iri :: .rparen :: rest =>
                      FunctionalSyntax.parsePrefixDecls rest (stR.addPrefix pfx iri) >>= fun (rem, st') => .ok ((), rem, st')
                    | _ => .error "malformed Prefix declaration (expected Prefix(prefixName = <absoluteIRI>))")
                · -- 3. nextTok for '='
                  have ⟨hn4_ok, hn4_fwd⟩ := nextTok_rel hrel4
                  cases heq : nextTok src len st4 with
                  | error e =>
                    have hEqF : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid = .error e := by
                      rw [hUnf4]; split
                      · rename_i e' h'; rw [heq] at h'; injection h' with he; subst he; rfl
                      · rename_i _ _ h'; rw [heq] at h'; cases h'
                    rw [hEqF]
                    refine ⟨fun _ _ h => (by cases h), fun ts htok => ?_⟩
                    cases ts with
                    | nil => exact ⟨fun _ _ _ h => (by cases h), fun _ herr => by injection herr with he; subst he; exact ⟨e, rfl, fun h => False.elim (hmal_ne h)⟩⟩
                    | cons t r => obtain ⟨_, _, _, hok, _, _, _, _, _⟩ := (hn4_fwd (t :: r) htok).2 t r rfl; rw [heq] at hok; cases hok
                  | ok q5 =>
                    rcases q5 with ⟨eqTok, st5⟩
                    obtain ⟨cs5, href5, htwf5, hrel5, hdoc5⟩ := hn4_ok eqTok st5 heq
                    have hdoc5' : st5.docId = docId := by rw [hdoc5, hdoc4']
                    have hlt5 := (nextTok_pos_valid hrel4.peekValid heq).1
                    by_cases heqk : (eqTok.kind != .eq) = true
                    · have hne5 : tokToRef src eqTok ≠ .eq := fun h => by
                        have hk := tokKind_of_tokToRef htwf5 h; simp [bne, hk, tokenToKind] at heqk
                      have hEqF : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid =
                          .error s!"expected '=' in Prefix declaration, got {tokRepr src eqTok}" := by
                        rw [hUnf4]; split
                        · rename_i _ h'; rw [heq] at h'; cases h'
                        · rename_i t' s' h'; rw [heq] at h'; injection h' with h1; injection h1 with ht hs
                          subst t'; subst s'; simp [heqk]
                      rw [hEqF]
                      refine simStep_after_peek_err href5 fun r => ?_
                      cases htr : tokToRef src eqTok with
                      | eq => exact False.elim (hne5 htr)
                      | _ => exact ⟨_, rfl, fun h => False.elim (hmal_ne h)⟩
                    · have heqkF : (eqTok.kind != .eq) = false := Bool.eq_false_iff.mpr heqk
                      have hk5 : eqTok.kind = .eq := by
                        cases hb : (eqTok.kind == .eq)
                        · simp [bne, hb] at heqkF
                        · exact tokKind_eq_of_beq hb
                      have htref5 : tokToRef src eqTok = .eq := by unfold tokToRef; rw [hk5]
                      rw [htref5] at href5
                      have hUnf5 : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid =
                          (match hiri : nextTok src len st5 with
                           | .error e => .error e
                           | .ok (iriTok, st6) =>
                             if iriTok.kind != .iri then
                               .error s!"expected <IRI> in Prefix declaration, got {tokRepr src iriTok}"
                             else
                               have hpk6 := (nextTok_pos_valid hrel5.peekValid hiri).2
                               match hint : internSlice iriTok src len st6 with
                               | .error e => .error e
                               | .ok (iri, st7) =>
                                 have hpk7 := (internSlice_pos_valid hpk6 hint).2
                                 match hrp : expectRParen src len st7 with
                                 | .error e => .error e
                                 | .ok ((), st8) =>
                                   have hpk8 := (expectRParen_pos_valid hpk7 hrp).2
                                   match hadd : addPrefix pfx iri src len st8 with
                                   | .error e => .error e
                                   | .ok ((), st9) =>
                                     have hpk9 : PeekValid len st9 := by
                                       unfold addPrefix at hadd
                                       injection hadd with h1; injection h1 with _ h2; subst h2; exact hpk8
                                     FunctionalSyntaxFast.parsePrefixDecls src len st9 hpk9) := by
                        rw [hUnf4]; split
                        · rename_i _ h'; rw [heq] at h'; cases h'
                        · rename_i t' s' h'; rw [heq] at h'; injection h' with h1; injection h1 with ht hs
                          subst t'; subst s'; simp only [heqkF, Bool.false_eq_true, ↓reduceIte]; rfl
                      apply simStep_after_peek href5
                        (bodyR := fun r => match r with
                          | .fullIRI iri :: .rparen :: rest =>
                            FunctionalSyntax.parsePrefixDecls rest (stR.addPrefix pfx iri) >>= fun (rem, st') => .ok ((), rem, st')
                          | _ => .error "malformed Prefix declaration (expected Prefix(prefixName = <absoluteIRI>))")
                      · -- 4. nextTok for <IRI>
                        have ⟨hn5_ok, hn5_fwd⟩ := nextTok_rel hrel5
                        cases hiri : nextTok src len st5 with
                        | error e =>
                          have hEqF : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid = .error e := by
                            rw [hUnf5]; split
                            · rename_i e' h'; rw [hiri] at h'; injection h' with he; subst he; rfl
                            · rename_i _ _ h'; rw [hiri] at h'; cases h'
                          rw [hEqF]
                          refine ⟨fun _ _ h => (by cases h), fun ts htok => ?_⟩
                          cases ts with
                          | nil => exact ⟨fun _ _ _ h => (by cases h), fun _ herr => by injection herr with he; subst he; exact ⟨e, rfl, fun h => False.elim (hmal_ne h)⟩⟩
                          | cons t r => obtain ⟨_, _, _, hok, _, _, _, _, _⟩ := (hn5_fwd (t :: r) htok).2 t r rfl; rw [hiri] at hok; cases hok
                        | ok q6 =>
                          rcases q6 with ⟨iriTok, st6⟩
                          obtain ⟨cs6, href6, htwf6, hrel6, hdoc6⟩ := hn5_ok iriTok st6 hiri
                          have hdoc6' : st6.docId = docId := by rw [hdoc6, hdoc5']
                          have hlt6 := (nextTok_pos_valid hrel5.peekValid hiri).1
                          by_cases hirik : (iriTok.kind != .iri) = true
                          · have hne6 : ∀ s, tokToRef src iriTok ≠ .fullIRI s := fun s h => by
                              have hk := tokKind_of_tokToRef htwf6 h; simp [bne, hk, tokenToKind] at hirik
                            have hEqF : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid =
                                .error s!"expected <IRI> in Prefix declaration, got {tokRepr src iriTok}" := by
                              rw [hUnf5]; split
                              · rename_i _ h'; rw [hiri] at h'; cases h'
                              · rename_i t' s' h'; rw [hiri] at h'; injection h' with h1; injection h1 with ht hs
                                subst t'; subst s'; simp [hirik]
                            rw [hEqF]
                            refine simStep_after_peek_err href6 fun r => ?_
                            cases htr : tokToRef src iriTok with
                            | fullIRI s => exact False.elim (hne6 s htr)
                            | _ => exact ⟨_, rfl, fun h => False.elim (hmal_ne h)⟩
                          · have hirikF : (iriTok.kind != .iri) = false := Bool.eq_false_iff.mpr hirik
                            have hk6 : iriTok.kind = .iri := by
                              cases hb : (iriTok.kind == .iri)
                              · simp [bne, hb] at hirikF
                              · exact tokKind_eq_of_beq hb
                            have htref6 : tokToRef src iriTok = .fullIRI (rawExtract src iriTok.start iriTok.stop) := by
                              unfold tokToRef; rw [hk6]
                            rw [htref6] at href6
                            obtain ⟨st7, hint, hwf7, hpos7, hpk7, hpfx7, hidx7, hexp7, hbud7, hdoc7⟩ :=
                              internSlice_equiv hrel6.cacheWF htwf6 hk6
                            have hrel7 : StreamStateRel src len st7 cs6 stR :=
                              ⟨by rw [hpos7]; exact hrel6.atSlice,
                               fun t ht => by rw [hpk7] at ht; rw [hpos7]; exact hrel6.peekValid t ht,
                               fun t ht => by rw [hpk7] at ht; exact hrel6.peek_spec t ht,
                               hwf7,
                               ⟨by rw [hpfx7]; exact hrel6.expandRel.prefixes_eq,
                                hrel6.expandRel.prefixIdxR,
                                fun k => by rw [hexp7]; exact hrel6.expandRel.expanded_eq k,
                                by rw [hbud7]; exact hrel6.expandRel.budget_eq⟩⟩
                            have hdoc7' : st7.docId = docId := by rw [hdoc7, hdoc6']
                            have hUnf7 : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid =
                                (match hrp : expectRParen src len st7 with
                                 | .error e => .error e
                                 | .ok ((), st8) =>
                                   have hpk8 := (expectRParen_pos_valid hrel7.peekValid hrp).2
                                   match hadd : addPrefix pfx (rawExtract src iriTok.start iriTok.stop) src len st8 with
                                   | .error e => .error e
                                   | .ok ((), st9) =>
                                     have hpk9 : PeekValid len st9 := by
                                       unfold addPrefix at hadd
                                       injection hadd with h1; injection h1 with _ h2; subst h2; exact hpk8
                                     FunctionalSyntaxFast.parsePrefixDecls src len st9 hpk9) := by
                              rw [hUnf5]; split
                              · rename_i _ h'; rw [hiri] at h'; cases h'
                              · rename_i t' s' h'; rw [hiri] at h'; injection h' with h1; injection h1 with ht hs
                                subst t'; subst s'; simp only [hirikF, Bool.false_eq_true, ↓reduceIte]
                                split
                                · rename_i _ h2; rw [hint] at h2; cases h2
                                · rename_i i' s7' h2; rw [hint] at h2; injection h2 with h2'; injection h2' with hi hs7
                                  subst i'; subst s7'; rfl
                            let iri := rawExtract src iriTok.start iriTok.stop
                            apply simStep_after_peek href6
                              (bodyR := fun r => match r with
                                | .rparen :: rest =>
                                  FunctionalSyntax.parsePrefixDecls rest (stR.addPrefix pfx iri) >>= fun (rem, st') => .ok ((), rem, st')
                                | _ => .error "malformed Prefix declaration (expected Prefix(prefixName = <absoluteIRI>))")
                            · -- 5. expectRParen + addPrefix + recursive call
                              refine simStep_congr_ref
                                (simStep_dep_bind
                                  (resF := FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid)
                                  (fR := fun _ rest st' => FunctionalSyntax.parsePrefixDecls rest (st'.addPrefix pfx iri) >>= fun (rem, st'') => .ok ((), rem, st''))
                                  (by
                                    refine simStep_swap_ref
                                      (resR2 := fun ts => match ts with | .rparen :: rest => .ok ((), rest, stR) | _ => .error "malformed Prefix declaration (expected Prefix(prefixName = <absoluteIRI>))")
                                      (expectRParen_sim_doc (ctx := "Prefix") hrel7 hdoc7') ?_ ?_
                                    · intro ts u rem st'; cases ts with | nil => simp [expectRParenTok] | cons t r => cases t <;> simp [expectRParenTok]
                                    · intro ts e2 herr
                                      cases ts with
                                      | nil => exact ⟨_, rfl, fun h => False.elim (hmal_ne (by cases herr; exact h))⟩
                                      | cons t r => cases t with
                                        | rparen => cases herr
                                        | _ => exact ⟨_, rfl, fun h => False.elim (hmal_ne (by cases herr; exact h))⟩)
                                  (fun e hrp => by
                                    rw [hUnf7]; split
                                    · rename_i e' h'; rw [hrp] at h'; injection h' with he; subst he; rfl
                                    · rename_i _ h'; rw [hrp] at h'; cases h')
                                  (fun _ st8 cs8 stR8 hrp hrel8 hdoc8 => ?_))
                                (fun ts => by cases ts with | nil => rfl | cons t r => cases t <;> rfl)
                              have hlt8 := (expectRParen_pos_valid hrel7.peekValid hrp).1
                              obtain ⟨st9, hadd, hwf9, hexp9, hpos9, hpk9, hdoc9⟩ :=
                                addPrefix_equiv hrel8.cacheWF hrel8.expandRel pfx iri
                              have hrel9 : StreamStateRel src len st9 cs8 (stR8.addPrefix pfx iri) :=
                                ⟨by rw [hpos9]; exact hrel8.atSlice,
                                 fun t ht => by rw [hpk9] at ht; rw [hpos9]; exact hrel8.peekValid t ht,
                                 fun t ht => by rw [hpk9] at ht; exact hrel8.peek_spec t ht,
                                 hwf9, hexp9⟩
                              have hdoc9' : st9.docId = docId := by rw [hdoc9, hdoc8]
                              have hEqF : FunctionalSyntaxFast.parsePrefixDecls src len stF hrel.peekValid =
                                  FunctionalSyntaxFast.parsePrefixDecls src len st9 hrel9.peekValid := by
                                rw [hUnf7]; split
                                · rename_i _ h'; rw [hrp] at h'; cases h'
                                · rename_i s8' h'; rw [hrp] at h'; injection h' with h1; injection h1 with _ hs8; subst s8'
                                  split
                                  · rename_i _ h2; rw [hadd] at h2; cases h2
                                  · rename_i s9' h2; rw [hadd] at h2; injection h2 with h2'; injection h2' with _ hs9; subst s9'; rfl
                              rw [hEqF]
                              exact ih hrel9 hdoc9' (by omega)
                            · intro rem
                              cases rem with
                              | nil => rfl
                              | cons t r => cases t <;> rfl
                      · intro rem
                        cases rem with
                        | nil => rfl
                        | cons t r => cases t with
                          | fullIRI _ => cases r with | nil => rfl | cons t2 r2 => cases t2 <;> rfl
                          | _ => rfl
                · intro rem
                  cases rem with
                  | nil => rfl
                  | cons t r => cases t with
                    | eq => cases r with
                      | nil => rfl
                      | cons t2 r2 => cases t2 with
                        | fullIRI _ => cases r2 with | nil => rfl | cons t3 r3 => cases t3 <;> rfl
                        | _ => rfl
                    | _ => rfl
          · intro rem
            cases rem with
            | nil => simp [FunctionalSyntax.parsePrefixDecls, bind, Except.bind]
            | cons t1 r1 => cases t1 with
              | lparen =>
                cases r1 with
                | nil => simp [FunctionalSyntax.parsePrefixDecls, bind, Except.bind]
                | cons t2 r2 => cases t2 with
                  | prefixName p =>
                    cases r2 with
                    | nil => simp [FunctionalSyntax.parsePrefixDecls, bind, Except.bind]
                    | cons t3 r3 => cases t3 with
                      | eq =>
                        cases r3 with
                        | nil => simp [FunctionalSyntax.parsePrefixDecls, bind, Except.bind]
                        | cons t4 r4 => cases t4 with
                          | fullIRI iri =>
                            cases r4 with
                            | nil => simp [FunctionalSyntax.parsePrefixDecls, bind, Except.bind]
                            | cons t5 r5 => cases t5 with
                              | rparen => simp [FunctionalSyntax.parsePrefixDecls, bind, Except.bind]
                              | _ => simp [FunctionalSyntax.parsePrefixDecls, bind, Except.bind]
                          | _ => simp [FunctionalSyntax.parsePrefixDecls, bind, Except.bind]
                      | _ => simp [FunctionalSyntax.parsePrefixDecls, bind, Except.bind]
                  | _ => simp [FunctionalSyntax.parsePrefixDecls, bind, Except.bind]
              | _ => simp [FunctionalSyntax.parsePrefixDecls, bind, Except.bind]

/-- Exact simulation of `parseOptionalHeaderIRI` against `FunctionalSyntax.parseOptionalHeaderIRI`. -/
theorem parseOptionalHeaderIRI_sim {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (FunctionalSyntaxFast.parseOptionalHeaderIRI src len stF)
      (fun ts => FunctionalSyntax.parseOptionalHeaderIRI ts stR) := by
  have ⟨hp_ok, _⟩ := peek_rel hrel
  cases hp : peek src len stF with
  | error e =>
    have hEqF : FunctionalSyntaxFast.parseOptionalHeaderIRI src len stF = .error e := by
      unfold FunctionalSyntaxFast.parseOptionalHeaderIRI; simp [bind, Except.bind, hp]
    rw [hEqF]; exact simStep_of_peek_error hrel hp
  | ok pr =>
    rcases pr with ⟨opt, st1⟩
    obtain ⟨hrel1, hdoc1, hp_none, hp_some⟩ := hp_ok opt st1 hp
    have hdoc1' : st1.docId = docId := by rw [hdoc1, hdoc]
    cases opt with
    | none =>
      have hEqF : FunctionalSyntaxFast.parseOptionalHeaderIRI src len stF = .ok (none, st1) := by
        unfold FunctionalSyntaxFast.parseOptionalHeaderIRI; simp [bind, Except.bind, pure, Except.pure, hp]
      rw [hEqF]; have hnil := hp_none rfl
      refine ⟨fun v stF' hf => ?_, fun ts htok => ?_⟩
      · injection hf with h'; injection h' with hv hs; subst hv; subst hs
        exact ⟨cs, stR, hrel1, hdoc1', fun remTs hrem => by
          cases remTs with
          | nil => exact ⟨[], hrem, rfl⟩
          | cons _ _ => obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp hrem; rw [hnil] at href0; cases href0⟩
      · cases ts with
        | nil => exact ⟨fun v rem st' hr => by
            unfold FunctionalSyntax.parseOptionalHeaderIRI at hr
            injection hr with h1; injection h1 with hv h2; injection h2 with hrem hst
            subst hv; subst hrem; subst hst; exact ⟨st1, cs, rfl, hrel1, htok, hdoc1'⟩,
            fun _ hr => by unfold FunctionalSyntax.parseOptionalHeaderIRI at hr; cases hr⟩
        | cons _ _ => obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok; rw [hnil] at href0; cases href0
    | some tok =>
      obtain ⟨hpk1, restCs1, href1, _, htwf1⟩ := hp_some tok rfl
      obtain ⟨restCs1', href1', _, hrel2⟩ := consumePeeked_rel hrel1 hpk1
      have hst2_next : nextTok src len st1 = .ok (tok, { st1 with pos := tok.nextPos, peeked := none }) := by
        unfold nextTok; rw [hpk1]
      let st2 : ParseState := { st1 with pos := tok.nextPos, peeked := none }
      have hdoc2 : st2.docId = docId := hdoc1'
      cases hk : tok.kind with
      | iri =>
        have htref : tokToRef src tok = .fullIRI (rawExtract src tok.start tok.stop) := by unfold tokToRef; rw [hk]
        rw [htref] at href1'
        obtain ⟨st3, hint, hwf3, hpos3, hpk3, hpfx3, hidx3, hexp3, hbud3, hdoc3⟩ :=
          internSlice_equiv hrel2.cacheWF htwf1 hk
        have hrel3 : StreamStateRel src len st3 restCs1' stR :=
          ⟨by rw [hpos3]; exact hrel2.atSlice,
           fun t ht => by rw [hpk3] at ht; rw [hpos3]; exact hrel2.peekValid t ht,
           fun t ht => by rw [hpk3] at ht; exact hrel2.peek_spec t ht,
           hwf3,
           ⟨by rw [hpfx3]; exact hrel2.expandRel.prefixes_eq, hrel2.expandRel.prefixIdxR,
            fun k => by rw [hexp3]; exact hrel2.expandRel.expanded_eq k,
            by rw [hbud3]; exact hrel2.expandRel.budget_eq⟩⟩
        have hEqF : FunctionalSyntaxFast.parseOptionalHeaderIRI src len stF =
            .ok (some (rawExtract src tok.start tok.stop), st3) := by
          unfold FunctionalSyntaxFast.parseOptionalHeaderIRI
          simp [bind, Except.bind, pure, Except.pure, hp, hk, hst2_next, hint]
        rw [hEqF]
        apply simStep_after_peek href1'
        · refine ⟨fun v stF' hf => ?_, fun remTs hrem => ?_⟩
          · injection hf with h'; injection h' with hv hs; subst hv; subst hs
            exact ⟨restCs1', stR, hrel3, by rw [hdoc3, hdoc2], fun r hr => ⟨r, hr, rfl⟩⟩
          · exact ⟨fun v r st' hr => by
              injection hr with h1; injection h1 with hv h2; injection h2 with hrem' hst
              subst hv; subst hrem'; subst hst; exact ⟨st3, restCs1', rfl, hrel3, hrem, by rw [hdoc3, hdoc2]⟩,
              fun _ hr => by cases hr⟩
        · intro rem; rfl
      | abbrevIRI =>
        have hEqF : FunctionalSyntaxFast.parseOptionalHeaderIRI src len stF =
            (expandIRITok tok src len st2 >>= fun (iri, st3) => .ok (some iri, st3)) := by
          unfold FunctionalSyntaxFast.parseOptionalHeaderIRI
          simp only [bind, Except.bind, pure, Except.pure, hp, hk, hst2_next]
          cases expandIRITok tok src len st2 with
          | error _ => rfl | ok q => rcases q with ⟨_, _⟩; rfl
        rw [hEqF]
        obtain ⟨pfx, loc, htref⟩ : ∃ pfx loc, tokToRef src tok = .abbrevIRI pfx loc := by
          unfold tokToRef; rw [hk]
          cases splitPrefixFast (rawExtract src tok.start tok.stop) with
          | none => exact ⟨"", "", rfl⟩ | some p => exact ⟨p.1, p.2, rfl⟩
        obtain ⟨hres_ok, hres_err⟩ := expandIRITok_equiv hrel2.cacheWF hrel2.expandRel htwf1 (Or.inl ⟨hk, htref⟩)
        rw [htref] at href1'
        apply simStep_after_peek href1'
          (bodyR := fun r => FunctionalSyntax.expandIRI pfx loc stR >>= fun (iri, st') => .ok (some iri, r, st'))
        · refine ⟨fun v stF' hf => ?_, fun remTs hrem => ?_⟩
          · obtain ⟨⟨iri, st3⟩, hexp, hret⟩ := except_bind_ok hf
            injection hret with h'; injection h' with hv hs; subst hv; subst hs
            cases hr : FunctionalSyntax.expandIRI pfx loc stR with
            | error eR => obtain ⟨eF, hf', _⟩ := hres_err eR hr; rw [hf'] at hexp; cases hexp
            | ok qr =>
              rcases qr with ⟨iri', stR'⟩
              obtain ⟨st3', hf', hwf3, hexp3, hpos3, hpk3, hdoc3⟩ := hres_ok iri' stR' hr
              rw [hf'] at hexp; injection hexp with h1; injection h1 with hi hs; subst hi; subst hs
              refine ⟨restCs1', stR',
                ⟨by rw [hpos3]; exact hrel2.atSlice,
                 fun t ht => by rw [hpk3] at ht; rw [hpos3]; exact hrel2.peekValid t ht,
                 fun t ht => by rw [hpk3] at ht; exact hrel2.peek_spec t ht, hwf3, hexp3⟩,
                by rw [hdoc3, hdoc2], fun r hrr => ⟨r, hrr, by simp [bind, Except.bind]⟩⟩
          · refine ⟨fun v r stR' hr => ?_, fun eR hr => ?_⟩
            · obtain ⟨⟨iri, stR1⟩, hexp, hret⟩ := except_bind_ok hr
              injection hret with h1; injection h1 with hv h2; injection h2 with hrem' hst
              subst hv; subst hrem'; subst hst
              obtain ⟨st3, hf, hwf3, hexp3, hpos3, hpk3, hdoc3⟩ := hres_ok iri stR1 hexp
              exact ⟨st3, restCs1', by dsimp only [st2]; simp [bind, Except.bind, hf],
                ⟨by rw [hpos3]; exact hrel2.atSlice,
                 fun t ht => by rw [hpk3] at ht; rw [hpos3]; exact hrel2.peekValid t ht,
                 fun t ht => by rw [hpk3] at ht; exact hrel2.peek_spec t ht, hwf3, hexp3⟩,
                hrem, by rw [hdoc3, hdoc2]⟩
            · cases hexp : FunctionalSyntax.expandIRI pfx loc stR with
              | ok q => rcases q with ⟨_, _⟩; simp [bind, Except.bind, hexp] at hr
              | error e =>
                simp only [bind, Except.bind, hexp] at hr; injection hr with he; subst he
                obtain ⟨eF, hf, himp⟩ := hres_err e hexp
                exact ⟨eF, by dsimp only [st2]; simp [bind, Except.bind, hf], himp.mp⟩
        · intro rem; rfl
      | prefixName =>
        have hEqF : FunctionalSyntaxFast.parseOptionalHeaderIRI src len stF =
            (expandIRITok tok src len st2 >>= fun (iri, st3) => .ok (some iri, st3)) := by
          unfold FunctionalSyntaxFast.parseOptionalHeaderIRI
          simp only [bind, Except.bind, pure, Except.pure, hp, hk, hst2_next]
          cases expandIRITok tok src len st2 with
          | error _ => rfl | ok q => rcases q with ⟨_, _⟩; rfl
        rw [hEqF]
        let pfx := rawExtract src tok.start (tok.stop - 1)
        have htref : tokToRef src tok = .prefixName pfx := by unfold tokToRef; rw [hk]
        obtain ⟨hres_ok, hres_err⟩ := expandIRITok_equiv hrel2.cacheWF hrel2.expandRel htwf1 (Or.inr ⟨hk, htref, rfl⟩)
        rw [htref] at href1'
        apply simStep_after_peek href1'
          (bodyR := fun r => FunctionalSyntax.expandIRI pfx "" stR >>= fun (iri, st') => .ok (some iri, r, st'))
        · refine ⟨fun v stF' hf => ?_, fun remTs hrem => ?_⟩
          · obtain ⟨⟨iri, st3⟩, hexp, hret⟩ := except_bind_ok hf
            injection hret with h'; injection h' with hv hs; subst hv; subst hs
            cases hr : FunctionalSyntax.expandIRI pfx "" stR with
            | error eR => obtain ⟨eF, hf', _⟩ := hres_err eR hr; rw [hf'] at hexp; cases hexp
            | ok qr =>
              rcases qr with ⟨iri', stR'⟩
              obtain ⟨st3', hf', hwf3, hexp3, hpos3, hpk3, hdoc3⟩ := hres_ok iri' stR' hr
              rw [hf'] at hexp; injection hexp with h1; injection h1 with hi hs; subst hi; subst hs
              refine ⟨restCs1', stR',
                ⟨by rw [hpos3]; exact hrel2.atSlice,
                 fun t ht => by rw [hpk3] at ht; rw [hpos3]; exact hrel2.peekValid t ht,
                 fun t ht => by rw [hpk3] at ht; exact hrel2.peek_spec t ht, hwf3, hexp3⟩,
                by rw [hdoc3, hdoc2], fun r hrr => ⟨r, hrr, by simp [bind, Except.bind]⟩⟩
          · refine ⟨fun v r stR' hr => ?_, fun eR hr => ?_⟩
            · obtain ⟨⟨iri, stR1⟩, hexp, hret⟩ := except_bind_ok hr
              injection hret with h1; injection h1 with hv h2; injection h2 with hrem' hst
              subst hv; subst hrem'; subst hst
              obtain ⟨st3, hf, hwf3, hexp3, hpos3, hpk3, hdoc3⟩ := hres_ok iri stR1 hexp
              exact ⟨st3, restCs1', by dsimp only [st2]; simp [bind, Except.bind, hf],
                ⟨by rw [hpos3]; exact hrel2.atSlice,
                 fun t ht => by rw [hpk3] at ht; rw [hpos3]; exact hrel2.peekValid t ht,
                 fun t ht => by rw [hpk3] at ht; exact hrel2.peek_spec t ht, hwf3, hexp3⟩,
                hrem, by rw [hdoc3, hdoc2]⟩
            · cases hexp : FunctionalSyntax.expandIRI pfx "" stR with
              | ok q => rcases q with ⟨_, _⟩; simp [bind, Except.bind, hexp] at hr
              | error e =>
                simp only [bind, Except.bind, hexp] at hr; injection hr with he; subst he
                obtain ⟨eF, hf, himp⟩ := hres_err e hexp
                exact ⟨eF, by dsimp only [st2]; simp [bind, Except.bind, hf], himp.mp⟩
        · intro rem; rfl
      | _ =>
        have hEqF : FunctionalSyntaxFast.parseOptionalHeaderIRI src len stF = .ok (none, st1) := by
          unfold FunctionalSyntaxFast.parseOptionalHeaderIRI
          simp [bind, Except.bind, pure, Except.pure, hp, hk]
        rw [hEqF]
        have hnotIRI : ∀ r, FunctionalSyntax.parseOptionalHeaderIRI (tokToRef src tok :: r) stR =
            .ok (none, tokToRef src tok :: r, stR) := fun r => by
          simp [FunctionalSyntax.parseOptionalHeaderIRI, tokToRef, hk]
        refine ⟨fun v stF' hf => ?_, fun ts htok => ?_⟩
        · injection hf with h'; injection h' with hv hs; subst hv; subst hs
          refine ⟨cs, stR, hrel1, hdoc1', fun remTs hrem => ?_⟩
          cases remTs with
          | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp hrem; rw [href1] at hnone; cases hnone
          | cons t0 r0 =>
            obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp hrem
            rw [href1] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
            subst ht; exact ⟨tokToRef src tok :: r0, hrem, hnotIRI r0⟩
        · cases ts with
          | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href1] at hnone; cases hnone
          | cons t0 r0 =>
            obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
            rw [href1] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
            subst ht; dsimp only; rw [hnotIRI r0]
            refine ⟨fun v r st' hr => ?_, fun _ hr => by cases hr⟩
            injection hr with h1; injection h1 with hv h2; injection h2 with hrem' hst
            subst hv; subst hrem'; subst hst
            exact ⟨st1, cs, rfl, hrel1, htok, hdoc1'⟩

/-- Reference header parsing (the prefix + `Ontology(` + optional IRIs portion of
    `FunctionalSyntax.parseDocumentTokens`). -/
def refParseHeader (ts : List Token) (st : ExpandState) :
    Except String ((Option IRI × Option IRI) × List Token × ExpandState) := do
  let (rem0, st0) ← FunctionalSyntax.parsePrefixDecls ts st
  match rem0 with
  | .keyword "Ontology" :: .lparen :: rem1 =>
    let (ontIRI, rem2, st1) ← FunctionalSyntax.parseOptionalHeaderIRI rem1 st0
    let (verIRI, rem3, st2) ←
      if ontIRI.isSome then FunctionalSyntax.parseOptionalHeaderIRI rem2 st1 else .ok (none, rem2, st1)
    .ok ((ontIRI, verIRI), rem3, st2)
  | t :: _ => .error s!"expected 'Ontology(', got {repr t}"
  | [] => .error "expected 'Ontology(', got end of input"

/-- Exact simulation of `parseHeader` against `refParseHeader`. -/
theorem parseHeader_sim {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (parseHeader src len stF hrel.peekValid)
      (fun ts => refParseHeader ts stR) := by
  refine simStep_congr_ref
    (simStep_dep_bind
      (resF := parseHeader src len stF hrel.peekValid)
      (fR := fun _ rem0 st0 =>
        match rem0 with
        | .keyword "Ontology" :: .lparen :: rem1 =>
          FunctionalSyntax.parseOptionalHeaderIRI rem1 st0 >>= fun (ontIRI, rem2, st1) =>
          (if ontIRI.isSome then FunctionalSyntax.parseOptionalHeaderIRI rem2 st1 else .ok (none, rem2, st1)) >>=
            fun (verIRI, rem3, st2) => .ok ((ontIRI, verIRI), rem3, st2)
        | t :: _ => .error s!"expected 'Ontology(', got {repr t}"
        | [] => .error "expected 'Ontology(', got end of input")
      (parsePrefixDecls_sim hrel hdoc (Nat.le_refl _))
      (fun e hpd => by unfold parseHeader; rw [hpd])
      (fun () st1 cs1 stR1 hpd hrel1 hdoc1 => ?_))
    (fun ts => by
      unfold refParseHeader; simp only [bind, Except.bind]
      cases FunctionalSyntax.parsePrefixDecls ts stR with
      | error _ => rfl
      | ok q =>
        rcases q with ⟨rem0, st0⟩; dsimp only
        cases rem0 with
        | nil => rfl
        | cons t0 r0 =>
          cases t0 with
          | keyword k =>
            by_cases hk : k = "Ontology"
            · subst hk
              cases r0 with
              | nil => rfl
              | cons t1 r1 =>
                cases t1 with
                | lparen =>
                  simp only
                  cases FunctionalSyntax.parseOptionalHeaderIRI r1 st0 with
                  | error _ => rfl
                  | ok q1 =>
                    rcases q1 with ⟨ontIRI, rem2, st1⟩; dsimp only
                    by_cases hs : ontIRI.isSome = true
                    · simp only [hs, ↓reduceIte]
                    · have hsf : ontIRI.isSome = false := Bool.eq_false_iff.mpr hs
                      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
                | _ => simp
            · cases r0 with | nil => simp | cons t1 r1 => cases t1 with | lparen => simp [hk] | _ => simp
          | _ => rfl)
  have ⟨hn1_ok, hn1_fwd⟩ := nextTok_rel hrel1
  cases hn : nextTok src len st1 with
  | error e =>
    have hEqF : parseHeader src len stF hrel.peekValid = .error e := by
      unfold parseHeader; rw [hpd]; dsimp only; rw [hn]
    rw [hEqF]
    refine ⟨fun _ _ h => (by cases h), fun ts htok => ?_⟩
    cases ts with
    | nil =>
      exact ⟨fun _ _ _ h => (by cases h), fun eR herr => by
        injection herr with he; subst he
        exact ⟨e, rfl, fun h => False.elim (ne_iriExpansionError_of_char0 (by decide) h)⟩⟩
    | cons t r =>
      obtain ⟨_, _, _, hok, _, _, _, _, _⟩ := (hn1_fwd (t :: r) htok).2 t r rfl
      rw [hn] at hok; cases hok
  | ok q2 =>
    rcases q2 with ⟨hdr, st2⟩
    obtain ⟨cs2, href2, htwf2, hrel2, hdoc2⟩ := hn1_ok hdr st2 hn
    have hdoc2' : st2.docId = docId := by rw [hdoc2, hdoc1]
    by_cases hont : (hdr.kw != .kwOntology) = true
    · have hne : tokToRef src hdr ≠ .keyword "Ontology" := fun h => by
        have hbeq := (tok_kw_eq_iff htwf2 .kwOntology "Ontology" rfl).mpr h
        simp [bne, hbeq] at hont
      have hEqF : parseHeader src len stF hrel.peekValid = .error s!"expected 'Ontology', got {tokRepr src hdr}" := by
        unfold parseHeader; rw [hpd]; dsimp only; rw [hn]; simp [hont]
      rw [hEqF]
      refine simStep_after_peek_err href2 fun r => ?_
      cases htr : tokToRef src hdr with
      | keyword k =>
        by_cases hk : k = "Ontology"
        · subst hk; exact False.elim (hne htr)
        · split
          · rename_i h; injection h with h1; injection h1 with h2; exact False.elim (hk h2)
          · exact ⟨_, rfl, fun h => False.elim (ne_iriExpansionError_of_prefix (p := "expected 'Ontology(', got ")
              ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h))⟩
          · rename_i h; cases h
      | _ =>
        exact ⟨_, rfl, fun h => False.elim (ne_iriExpansionError_of_prefix (p := "expected 'Ontology(', got ")
          ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h))⟩
    · have hontF : (hdr.kw != .kwOntology) = false := Bool.eq_false_iff.mpr hont
      have hkw_eq : hdr.kw = .kwOntology := by
        cases hb : (hdr.kw == .kwOntology)
        · simp [bne, hb] at hontF
        · exact kwTag_eq_of_beq hb
      have htref2 := (tok_kw_eq_iff htwf2 .kwOntology "Ontology" rfl).mp (beq_iff_eq.mpr hkw_eq)
      rw [htref2] at href2
      let kwOnt := "Ontology"
      apply simStep_after_peek href2
      · refine simStep_lparen_dep (errNoLParen := s!"expected 'Ontology(', got {repr (Token.keyword kwOnt)}")
          (bodyR := fun rem1 =>
            FunctionalSyntax.parseOptionalHeaderIRI rem1 stR1 >>= fun (ontIRI, rem2, st1') =>
            (if ontIRI.isSome then FunctionalSyntax.parseOptionalHeaderIRI rem2 st1' else .ok (none, rem2, st1')) >>=
              fun (verIRI, rem3, st2') => .ok ((ontIRI, verIRI), rem3, st2'))
          hrel2 hdoc2'
          (fun h => ne_iriExpansionError_of_prefix (p := "expected 'Ontology(', got ")
            ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h))
          (fun e hlp => by unfold parseHeader; rw [hpd]; dsimp only; rw [hn]; simp [hontF, hlp])
          (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
        have hEqF : parseHeader src len stF hrel.peekValid =
            (FunctionalSyntaxFast.parseOptionalHeaderIRI src len st3 >>= fun (ontIRI, st4) =>
             (if ontIRI.isSome then FunctionalSyntaxFast.parseOptionalHeaderIRI src len st4 else .ok (none, st4)) >>=
               fun (verIRI, st5) => .ok ((ontIRI, verIRI), st5)) := by
          unfold parseHeader; rw [hpd]; dsimp only; rw [hn]
          simp only [hontF, Bool.false_eq_true, ↓reduceIte, hlp, bind, Except.bind]
          cases FunctionalSyntaxFast.parseOptionalHeaderIRI src len st3 with
          | error _ => rfl
          | ok q =>
            rcases q with ⟨ontIRI, st4⟩; dsimp only
            split
            · cases FunctionalSyntaxFast.parseOptionalHeaderIRI src len st4 with
              | error _ => rfl | ok q2 => rcases q2 with ⟨_, _⟩; rfl
            · rfl
        rw [hEqF]
        refine simStep_bind
          (fF := fun ontIRI st4 =>
            (if ontIRI.isSome then FunctionalSyntaxFast.parseOptionalHeaderIRI src len st4 else .ok (none, st4)) >>=
              fun (verIRI, st5) => .ok ((ontIRI, verIRI), st5))
          (fR := fun ontIRI rem2 st1' =>
            (if ontIRI.isSome then FunctionalSyntax.parseOptionalHeaderIRI rem2 st1' else .ok (none, rem2, st1')) >>=
              fun (verIRI, rem3, st2') => .ok ((ontIRI, verIRI), rem3, st2'))
          (parseOptionalHeaderIRI_sim hrel3 hdoc3) fun ontIRI st4 cs4 stR4 hrel4 hdoc4 => ?_
        by_cases hs : ontIRI.isSome = true
        · simp only [hs, ↓reduceIte]
          exact simStep_map (fun verIRI => (ontIRI, verIRI)) (parseOptionalHeaderIRI_sim hrel4 hdoc4)
        · have hsf : ontIRI.isSome = false := Bool.eq_false_iff.mpr hs
          simp only [hsf, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
          refine ⟨fun v stF' hf => ?_, fun ts htok => ?_⟩
          · injection hf with h'; injection h' with hv hs'; subst hv; subst hs'
            exact ⟨cs4, stR4, hrel4, hdoc4, fun r hr => ⟨r, hr, rfl⟩⟩
          · exact ⟨fun v r st' hr => by
              injection hr with h1; injection h1 with hv h2; injection h2 with hrem' hst
              subst hv; subst hrem'; subst hst; exact ⟨st4, cs4, rfl, hrel4, htok, hdoc4⟩,
              fun _ hr => by cases hr⟩
      · intro rem; cases rem with
        | nil => rfl
        | cons t r => cases t <;> rfl

/-! ### 4. Sequential Body Loop and Top-Level Sequential Equivalence -/

private theorem ref_parseBodyItems_rparen (docId : String) (rest : List Token) (st : ExpandState)
    (imps : List IRI) (decls : List EntityDecl) (annots : List AnnotationAxiom)
    (axioms : List Axiom) (rules : List SWRL.SWRLRule) :
    FunctionalSyntax.parseBodyItems docId (.rparen :: rest) st imps decls annots axioms rules =
      .ok (imps.reverse, decls.reverse, annots.reverse, axioms.reverse, rules.reverse, rest, st) := by
  rw [FunctionalSyntax.parseBodyItems]

private theorem ref_parseBodyItems_other (docId : String) (ts : List Token) (st : ExpandState)
    (imps : List IRI) (decls : List EntityDecl) (annots : List AnnotationAxiom)
    (axioms : List Axiom) (rules : List SWRL.SWRLRule)
    (hne : ∀ r, ts ≠ .rparen :: r) :
    FunctionalSyntax.parseBodyItems docId ts st imps decls annots axioms rules =
      match FunctionalSyntax.parseBodyItem docId ts st with
      | .error e => .error e
      | .ok (item, rem, st') =>
        match item with
        | .imp iri => FunctionalSyntax.parseBodyItems docId rem st' (iri :: imps) decls annots axioms rules
        | .ontAnnot => FunctionalSyntax.parseBodyItems docId rem st' imps decls annots axioms rules
        | .decl d => FunctionalSyntax.parseBodyItems docId rem st' imps (d :: decls) annots axioms rules
        | .annot a => FunctionalSyntax.parseBodyItems docId rem st' imps decls (a :: annots) axioms rules
        | .logical ax => FunctionalSyntax.parseBodyItems docId rem st' imps decls annots (ax :: axioms) rules
        | .rule r => FunctionalSyntax.parseBodyItems docId rem st' imps decls annots axioms (r :: rules) := by
  rw [FunctionalSyntax.parseBodyItems]
  · split
    · rename_i e h
      conv => rhs; rw [h]
    · rename_i item rem st' h
      conv => rhs; rw [h]
      cases item <;> rfl
  · exact hne

/-- Exact simulation of `parseBodySeqLoop` against `FunctionalSyntax.parseBodyItems`. -/
theorem parseBodySeqLoop_sim {src : String} {len : Nat} {docId : String} :
    ∀ {n : Nat} {stF : ParseState} {cs : List Char} {stR : ExpandState}
      (hrel : StreamStateRel src len stF cs stR),
      stF.docId = docId → len - stF.pos ≤ n →
      ∀ (impsF : Array IRI) (declsF : Array EntityDecl) (annotsF : Array AnnotationAxiom)
        (axiomsF : Array Axiom) (rulesF : Array SWRL.SWRLRule)
        (impsR : List IRI) (declsR : List EntityDecl) (annotsR : List AnnotationAxiom)
        (axiomsR : List Axiom) (rulesR : List SWRL.SWRLRule),
        impsF.toList = impsR.reverse → declsF.toList = declsR.reverse →
        annotsF.toList = annotsR.reverse → axiomsF.toList = axiomsR.reverse →
        rulesF.toList = rulesR.reverse →
        SimStep src len docId cs stR
          (parseBodySeqLoop src len stF hrel.peekValid impsF declsF annotsF axiomsF rulesF)
          (fun ts => FunctionalSyntax.parseBodyItems docId ts stR impsR declsR annotsR axiomsR rulesR >>=
            fun (i, d, a, x, r, rem, st') => .ok ((i, d, a, x, r), rem, st')) := by
  intro n; induction n with
  | zero =>
    intro stF cs stR hrel hdoc hle impsF declsF annotsF axiomsF rulesF impsR declsR annotsR axiomsR rulesR _ _ _ _ _
    have ⟨hp_ok, _⟩ := peek_rel hrel
    cases hp : peek src len stF with
    | error e =>
      have hEqF : parseBodySeqLoop src len stF hrel.peekValid impsF declsF annotsF axiomsF rulesF = .error e := by
        rw [parseBodySeqLoop]; split
        · rename_i e' h'; rw [hp] at h'; injection h' with he; subst he; rfl
        · rename_i _ h'; rw [hp] at h'; cases h'
        · rename_i _ _ h'; rw [hp] at h'; cases h'
      rw [hEqF]; exact simStep_of_peek_error hrel hp
    | ok pr =>
      rcases pr with ⟨opt, st1⟩
      obtain ⟨hrel1, _, hp_none, hp_some⟩ := hp_ok opt st1 hp
      have hpeq := peek_pos_eq hp
      cases opt with
      | none =>
        have hEqF : parseBodySeqLoop src len stF hrel.peekValid impsF declsF annotsF axiomsF rulesF =
            .error "unexpected end of Functional Syntax input" := by
          rw [parseBodySeqLoop]; split
          · rename_i _ h'; rw [hp] at h'; cases h'
          · rfl
          · rename_i _ _ h'; rw [hp] at h'; cases h'
        rw [hEqF]
        exact simStep_of_peek_none_error hrel hp
          (by rw [ref_parseBodyItems_other _ _ _ _ _ _ _ _ (fun _ h => by cases h)]; unfold FunctionalSyntax.parseBodyItem; rfl)
          (ne_iriExpansionError_of_char0 (by decide))
      | some tok =>
        obtain ⟨hpk1, _, _, _, _⟩ := hp_some tok rfl
        have hlt := hrel1.peekValid tok hpk1; omega
  | succ n ih =>
    intro stF cs stR hrel hdoc hle impsF declsF annotsF axiomsF rulesF impsR declsR annotsR axiomsR rulesR
      hI hD hA hX hR
    have ⟨hp_ok, _⟩ := peek_rel hrel
    cases hp : peek src len stF with
    | error e =>
      have hEqF : parseBodySeqLoop src len stF hrel.peekValid impsF declsF annotsF axiomsF rulesF = .error e := by
        rw [parseBodySeqLoop]; split
        · rename_i e' h'; rw [hp] at h'; injection h' with he; subst he; rfl
        · rename_i _ h'; rw [hp] at h'; cases h'
        · rename_i _ _ h'; rw [hp] at h'; cases h'
      rw [hEqF]; exact simStep_of_peek_error hrel hp
    | ok pr =>
      rcases pr with ⟨opt, st1⟩
      obtain ⟨hrel1, hdoc1, hp_none, hp_some⟩ := hp_ok opt st1 hp
      have hpeq := peek_pos_eq hp
      have hdoc1' : st1.docId = docId := by rw [hdoc1, hdoc]
      cases opt with
      | none =>
        have hEqF : parseBodySeqLoop src len stF hrel.peekValid impsF declsF annotsF axiomsF rulesF =
            .error "unexpected end of Functional Syntax input" := by
          rw [parseBodySeqLoop]; split
          · rename_i _ h'; rw [hp] at h'; cases h'
          · rfl
          · rename_i _ _ h'; rw [hp] at h'; cases h'
        rw [hEqF]
        exact simStep_of_peek_none_error hrel hp
          (by rw [ref_parseBodyItems_other _ _ _ _ _ _ _ _ (fun _ h => by cases h)]; unfold FunctionalSyntax.parseBodyItem; rfl)
          (ne_iriExpansionError_of_char0 (by decide))
      | some tok =>
        obtain ⟨hpk1, restCs1, href1, _, htwf1⟩ := hp_some tok rfl
        by_cases hrp : (tok.kind == .rparen) = true
        · have hk : tok.kind = .rparen := tokKind_eq_of_beq hrp
          have htref : tokToRef src tok = .rparen := by unfold tokToRef; rw [hk]
          obtain ⟨restCs1', href1', _, hrel2⟩ := consumePeeked_rel hrel1 hpk1
          rw [htref] at href1'
          have hEqF : parseBodySeqLoop src len stF hrel.peekValid impsF declsF annotsF axiomsF rulesF =
              .ok ((impsF.toList, declsF.toList, annotsF.toList, axiomsF.toList, rulesF.toList),
                   { st1 with pos := tok.nextPos, peeked := none }) := by
            rw [parseBodySeqLoop]; split
            · rename_i _ h'; rw [hp] at h'; cases h'
            · rename_i _ h'; rw [hp] at h'; cases h'
            · rename_i tok' s1' h'; rw [hp] at h'; injection h' with h''; injection h'' with ht hs
              injection ht with ht'; subst ht'; subst hs; simp [hrp]
          rw [hEqF]
          apply simStep_after_peek href1'
            (bodyR := fun rem => .ok ((impsR.reverse, declsR.reverse, annotsR.reverse, axiomsR.reverse, rulesR.reverse), rem, stR))
          · refine ⟨fun v stF' hf => ?_, fun remTs hrem => ?_⟩
            · injection hf with h'; injection h' with hv hs; subst hv; subst hs
              exact ⟨restCs1', stR, hrel2, hdoc1', fun r hr =>
                ⟨r, hr, by simp [hI, hD, hA, hX, hR]⟩⟩
            · exact ⟨fun v r st' hr => by
                injection hr with h1; injection h1 with hv h2; injection h2 with hrem' hst
                subst hv; subst hrem'; subst hst
                exact ⟨_, restCs1', by simp [hI, hD, hA, hX, hR], hrel2, hrem, hdoc1'⟩,
                fun _ hr => by cases hr⟩
          · intro rem; rw [ref_parseBodyItems_rparen]; rfl
        · have hrpF : (tok.kind == .rparen) = false := Bool.eq_false_iff.mpr hrp
          have hne_rp : tokToRef src tok ≠ .rparen := fun h => by
            have hk := tokKind_of_tokToRef htwf1 h; simp [hk, tokenToKind] at hrpF
          by_cases himp : (tok.kw == .kwImport) = true
          · have hkw_eq : tok.kw = .kwImport := kwTag_eq_of_beq himp
            have htref := (tok_kw_eq_iff htwf1 .kwImport "Import" rfl).mp himp
            obtain ⟨restCs1', href1', _, hrel2⟩ := consumePeeked_rel hrel1 hpk1
            rw [htref] at href1'
            have hst2_next : nextTok src len st1 = .ok (tok, { st1 with pos := tok.nextPos, peeked := none }) := by
              unfold nextTok; rw [hpk1]
            let st2 : ParseState := { st1 with pos := tok.nextPos, peeked := none }
            have hdoc2 : st2.docId = docId := hdoc1'
            have hlt2 := (nextTok_pos_valid hrel1.peekValid hst2_next).1
            have hUnfold : parseBodySeqLoop src len stF hrel.peekValid impsF declsF annotsF axiomsF rulesF =
                (match hlp : expectLParen src len st2 with
                 | .error e => .error e
                 | .ok ((), st3) =>
                   have hpk3 := (expectLParen_pos_valid hrel2.peekValid hlp).2
                   match hi : FunctionalSyntaxFast.parseIRI src len st3 with
                   | .error e => .error e
                   | .ok (target, st4) =>
                     have hpk4 := (parseIRI_pos_valid hpk3 hi).2
                     match hrp' : expectRParen src len st4 with
                     | .error e => .error e
                     | .ok ((), st5) =>
                       have hpk5 := (expectRParen_pos_valid hpk4 hrp').2
                       parseBodySeqLoop src len st5 hpk5 (impsF.push target) declsF annotsF axiomsF rulesF) := by
              rw [parseBodySeqLoop]; split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i tok' s1' h'; rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                injection ht with ht'; subst ht'; subst hs
                simp only [hrpF, Bool.false_eq_true, ↓reduceIte, himp]
                split
                · rename_i _ h'; rw [hst2_next] at h'; cases h'
                · rename_i _ s2' h'; rw [hst2_next] at h'; injection h' with h''; injection h'' with _ hs2
                  subst hs2; rfl
            apply simStep_after_peek href1'
            · refine simStep_lparen_dep (errNoLParen := "expected '(' after Import")
                (bodyR := fun rem1 =>
                  FunctionalSyntax.parseIRI rem1 stR >>= fun (target, rem2, st1') =>
                  expectRParenTok "Import" rem2 >>= fun rem3 =>
                  FunctionalSyntax.parseBodyItems docId rem3 st1' (target :: impsR) declsR annotsR axiomsR rulesR >>=
                    fun (i, d, a, x, r, rem, st') => .ok ((i, d, a, x, r), rem, st'))
                hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
                (fun e hlp => by
                  rw [hUnfold]; split
                  · rename_i e' h'; rw [hlp] at h'; injection h' with he; subst he; rfl
                  · rename_i _ h'; rw [hlp] at h'; cases h')
                (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
              have hlt3 := (expectLParen_pos_valid hrel2.peekValid hlp).1
              have hUnf3 : parseBodySeqLoop src len stF hrel.peekValid impsF declsF annotsF axiomsF rulesF =
                  (match hi : FunctionalSyntaxFast.parseIRI src len st3 with
                   | .error e => .error e
                   | .ok (target, st4) =>
                     have hpk4 := (parseIRI_pos_valid hrel3.peekValid hi).2
                     match hrp' : expectRParen src len st4 with
                     | .error e => .error e
                     | .ok ((), st5) =>
                       have hpk5 := (expectRParen_pos_valid hpk4 hrp').2
                       parseBodySeqLoop src len st5 hpk5 (impsF.push target) declsF annotsF axiomsF rulesF) := by
                rw [hUnfold]; split
                · rename_i _ h'; rw [hlp] at h'; cases h'
                · rename_i s3' h'; rw [hlp] at h'; injection h' with h1; injection h1 with _ hs; subst s3'; rfl
              refine simStep_congr_ref
                (simStep_dep_bind
                  (resF := parseBodySeqLoop src len stF hrel.peekValid impsF declsF annotsF axiomsF rulesF)
                  (fR := fun target rem2 st1' =>
                    expectRParenTok "Import" rem2 >>= fun rem3 =>
                    FunctionalSyntax.parseBodyItems docId rem3 st1' (target :: impsR) declsR annotsR axiomsR rulesR >>=
                      fun (i, d, a, x, r, rem, st') => .ok ((i, d, a, x, r), rem, st'))
                  (parseIRI_sim_doc hrel3 hdoc3)
                  (fun e hi => by
                    rw [hUnf3]; split
                    · rename_i e' h'; rw [hi] at h'; injection h' with he; subst he; rfl
                    · rename_i _ _ h'; rw [hi] at h'; cases h')
                  (fun target st4 cs4 stR4 hi hrel4 hdoc4 => ?_))
                (fun ts => by
                  simp only [bind, Except.bind]
                  cases FunctionalSyntax.parseIRI ts stR with
                  | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl)
              have hlt4 := (parseIRI_pos_valid hrel3.peekValid hi).1
              have hUnf4 : parseBodySeqLoop src len stF hrel.peekValid impsF declsF annotsF axiomsF rulesF =
                  (match hrp' : expectRParen src len st4 with
                   | .error e => .error e
                   | .ok ((), st5) =>
                     have hpk5 := (expectRParen_pos_valid hrel4.peekValid hrp').2
                     parseBodySeqLoop src len st5 hpk5 (impsF.push target) declsF annotsF axiomsF rulesF) := by
                rw [hUnf3]; split
                · rename_i _ h'; rw [hi] at h'; cases h'
                · rename_i t' s4' h'; rw [hi] at h'; injection h' with h1; injection h1 with ht hs; subst t'; subst s4'; rfl
              refine simStep_congr_ref
                (simStep_dep_bind
                  (resF := parseBodySeqLoop src len stF hrel.peekValid impsF declsF annotsF axiomsF rulesF)
                  (fR := fun _ rem3 st1' =>
                    FunctionalSyntax.parseBodyItems docId rem3 st1' (target :: impsR) declsR annotsR axiomsR rulesR >>=
                      fun (i, d, a, x, r, rem, st') => .ok ((i, d, a, x, r), rem, st'))
                  (expectRParen_sim_doc (ctx := "Import") hrel4 hdoc4)
                  (fun e hrp' => by
                    rw [hUnf4]; split
                    · rename_i e' h'; rw [hrp'] at h'; injection h' with he; subst he; rfl
                    · rename_i _ h'; rw [hrp'] at h'; cases h')
                  (fun _ st5 cs5 stR5 hrp' hrel5 hdoc5 => ?_))
                (fun ts => by
                  simp only [bind, Except.bind]
                  cases expectRParenTok "Import" ts <;> rfl)
              have hlt5 := (expectRParen_pos_valid hrel4.peekValid hrp').1
              have hEqF : parseBodySeqLoop src len stF hrel.peekValid impsF declsF annotsF axiomsF rulesF =
                  parseBodySeqLoop src len st5 hrel5.peekValid (impsF.push target) declsF annotsF axiomsF rulesF := by
                rw [hUnf4]; split
                · rename_i _ h'; rw [hrp'] at h'; cases h'
                · rename_i s5' h'; rw [hrp'] at h'; injection h' with h1; injection h1 with _ hs; subst s5'; rfl
              rw [hEqF]
              exact ih hrel5 hdoc5 (by omega) _ _ _ _ _ _ _ _ _ _
                (by simp [Array.toList_push, hI]) hD hA hX hR
            · intro rem
              rw [ref_parseBodyItems_other _ _ _ _ _ _ _ _ (fun _ h => by cases h)]
              rw [ref_parseBodyItem_open docId "Import" (by decide) rem stR]
              cases rem with
              | nil => rfl
              | cons t r =>
                cases t with
                | lparen =>
                  unfold FunctionalSyntax.parseBodyItemParen
                  simp only [beq_self_eq_true, ↓reduceIte, bind, Except.bind]
                  cases FunctionalSyntax.parseIRI r stR with
                  | error _ => rfl
                  | ok q =>
                    rcases q with ⟨iri, rem1, st1'⟩; dsimp only
                    cases expectRParenTok "Import" rem1 with
                    | error _ => rfl
                    | ok rem2 => rfl
                | _ => rfl
          · have himpF : (tok.kw == .kwImport) = false := Bool.eq_false_iff.mpr himp
            have hnotImp : ∀ t' s', nextTok src len st1 = .ok (t', s') → t'.kw ≠ .kwImport := fun t' s' hnt => by
              unfold nextTok at hnt; rw [hpk1] at hnt
              injection hnt with h1; injection h1 with ht _; subst ht
              intro heq; simp [heq] at himpF
            have hEqF_err : ∀ e, parseItem src len st1 hrel1.peekValid = .error e →
                parseBodySeqLoop src len stF hrel.peekValid impsF declsF annotsF axiomsF rulesF = .error e := by
              intro e hit
              rw [parseBodySeqLoop]; split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i tok' s1' h'; rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                injection ht with ht'; subst ht'; subst hs
                simp only [hrpF, himpF, Bool.false_eq_true, ↓reduceIte]
                split
                · rename_i e2 h2; rw [hit] at h2; injection h2 with he2; subst he2; rfl
                · rename_i _ _ h2; rw [hit] at h2; cases h2
            have hEqF_ok : ∀ item st2 (hit : parseItem src len st1 hrel1.peekValid = .ok (item, st2)),
                have hpk2 := (parseItem_pos_valid hrel1.peekValid hit).2
                parseBodySeqLoop src len stF hrel.peekValid impsF declsF annotsF axiomsF rulesF =
                  match item with
                  | .logical ax => parseBodySeqLoop src len st2 hpk2 impsF declsF annotsF (axiomsF.push ax) rulesF
                  | .decl d => parseBodySeqLoop src len st2 hpk2 impsF (declsF.push d) annotsF axiomsF rulesF
                  | .annot a => parseBodySeqLoop src len st2 hpk2 impsF declsF (annotsF.push a) axiomsF rulesF
                  | .rule r => parseBodySeqLoop src len st2 hpk2 impsF declsF annotsF axiomsF (rulesF.push r)
                  | .ontAnnot => parseBodySeqLoop src len st2 hpk2 impsF declsF annotsF axiomsF rulesF := by
              intro item st2 hit
              rw [parseBodySeqLoop]; split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i tok' s1' h'; rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                injection ht with ht'; subst ht'; subst hs
                simp only [hrpF, himpF, Bool.false_eq_true, ↓reduceIte]
                split
                · rename_i _ h2; rw [hit] at h2; cases h2
                · rename_i item' st2' h2; rw [hit] at h2; injection h2 with h2'; injection h2' with h3 h4
                  subst item'; subst st2'; cases item <;> rfl
            have hstep := simStep_dep_bind
              (resF := parseBodySeqLoop src len stF hrel.peekValid impsF declsF annotsF axiomsF rulesF)
              (fR := fun item rem st' =>
                (match item with
                 | .imp iri => FunctionalSyntax.parseBodyItems docId rem st' (iri :: impsR) declsR annotsR axiomsR rulesR
                 | .ontAnnot => FunctionalSyntax.parseBodyItems docId rem st' impsR declsR annotsR axiomsR rulesR
                 | .decl d => FunctionalSyntax.parseBodyItems docId rem st' impsR (d :: declsR) annotsR axiomsR rulesR
                 | .annot a => FunctionalSyntax.parseBodyItems docId rem st' impsR declsR (a :: annotsR) axiomsR rulesR
                 | .logical ax => FunctionalSyntax.parseBodyItems docId rem st' impsR declsR annotsR (ax :: axiomsR) rulesR
                 | .rule r => FunctionalSyntax.parseBodyItems docId rem st' impsR declsR annotsR axiomsR (r :: rulesR)) >>=
                fun (i, d, a, x, r, rem', st'') => .ok ((i, d, a, x, r), rem', st''))
              (parseItem_sim hrel1 hdoc1' hnotImp)
              (fun e he => by
                cases hit : parseItem src len st1 hrel1.peekValid with
                | error e' =>
                  rw [hit] at he; simp only [bind, Except.bind] at he
                  injection he with h'; subst h'; exact hEqF_err e' hit
                | ok q => rcases q with ⟨_, _⟩; rw [hit] at he; cases he)
              (fun refItem st2 cs2 stR2 hok hrel2 hdoc2 => by
                obtain ⟨⟨item, st2'⟩, hit, hret⟩ := except_bind_ok hok
                injection hret with h1; injection h1 with hitem hst2; subst hitem; subst hst2
                have hlt2 := (parseItem_pos_valid hrel1.peekValid hit).1
                rw [hEqF_ok item st2' hit]
                cases item with
                | logical ax =>
                  exact ih hrel2 hdoc2 (by omega) _ _ _ _ _ _ _ _ _ _ hI hD hA (by simp [Array.toList_push, hX]) hR
                | decl d =>
                  exact ih hrel2 hdoc2 (by omega) _ _ _ _ _ _ _ _ _ _ hI (by simp [Array.toList_push, hD]) hA hX hR
                | annot a =>
                  exact ih hrel2 hdoc2 (by omega) _ _ _ _ _ _ _ _ _ _ hI hD (by simp [Array.toList_push, hA]) hX hR
                | rule r =>
                  exact ih hrel2 hdoc2 (by omega) _ _ _ _ _ _ _ _ _ _ hI hD hA hX (by simp [Array.toList_push, hR])
                | ontAnnot =>
                  exact ih hrel2 hdoc2 (by omega) _ _ _ _ _ _ _ _ _ _ hI hD hA hX hR)
            -- Lift from `hstep` (which expects `parseBodyItem`) to `parseBodyItems` since first token ≠ `.rparen`
            refine ⟨fun v stF' hf => ?_, fun ts htok => ?_⟩
            · obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := hstep.1 v stF' hf
              refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
              obtain ⟨ts, htok, hr⟩ := hback remTs hrem
              cases ts with
              | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href1] at hnone; cases hnone
              | cons t0 r0 =>
                obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
                rw [href1] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
                subst ht
                refine ⟨tokToRef src tok :: r0, htok, ?_⟩
                dsimp only; rw [ref_parseBodyItems_other _ _ _ _ _ _ _ _ (fun _ h => hne_rp (by injection h))]
                simp only [bind, Except.bind] at hr ⊢
                cases hbi : FunctionalSyntax.parseBodyItem docId (tokToRef src tok :: r0) stR with
                | error _ => rw [hbi] at hr; cases hr
                | ok q => rw [hbi] at hr; exact hr
            · cases ts with
              | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href1] at hnone; cases hnone
              | cons t0 r0 =>
                obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
                rw [href1] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
                subst ht
                dsimp only; rw [ref_parseBodyItems_other _ _ _ _ _ _ _ _ (fun _ h => hne_rp (by injection h))]
                have h2 := hstep.2 (tokToRef src tok :: r0) htok
                cases hbi : FunctionalSyntax.parseBodyItem docId (tokToRef src tok :: r0) stR with
                | error e =>
                  simp only [hbi, bind, Except.bind] at h2 ⊢; exact h2
                | ok q =>
                  rcases q with ⟨_, _, _⟩; simp only [hbi, bind, Except.bind] at h2 ⊢; exact h2

private theorem streamStateRel_init (docId input : String) :
    StreamStateRel input input.utf8ByteSize
      { docId := docId
        prefixIndex := Std.HashMap.ofList defaultPrefixes.reverse
        iriBudget := iriExpansionBudget input.utf8ByteSize }
      input.toList
      (ExpandState.ofPrefixes FunctionalSyntax.defaultPrefixes (some (iriExpansionBudget input.utf8ByteSize))) :=
  ⟨atSlice_full input,
   fun _ h => (by cases h),
   fun _ h => (by cases h),
   cacheWF_init input docId (iriExpansionBudget input.utf8ByteSize),
   expandStateRel_init docId (iriExpansionBudget input.utf8ByteSize)⟩

private theorem parseDocumentTokens_eq_header_body (docId : String) (toks : List Token)
    (budget : Option Nat) :
    FunctionalSyntax.parseDocumentTokens docId toks budget =
      (refParseHeader toks (ExpandState.ofPrefixes FunctionalSyntax.defaultPrefixes budget) >>=
        fun ((ontIRI, verIRI), rem3, st2) =>
        FunctionalSyntax.parseBodyItems docId rem3 st2 [] [] [] [] [] >>=
          fun (imps, decls, annots, axioms, rules, rem4, st3) =>
          if !rem4.isEmpty then .error "trailing tokens after Ontology(...)"
          else .ok {
            prefixes := st3.prefixes
            ontologyIRI := ontIRI
            versionIRI := verIRI
            imports := imps
            declarations := decls
            annotationAxioms := annots
            ontology := axioms
            rules := rules
            unmappedTriples := 0
          }) := by
  unfold FunctionalSyntax.parseDocumentTokens refParseHeader
  simp only [bind, Except.bind]
  cases FunctionalSyntax.parsePrefixDecls toks (ExpandState.ofPrefixes FunctionalSyntax.defaultPrefixes budget) with
  | error e => rfl
  | ok q0 =>
    rcases q0 with ⟨rem0, st0⟩; dsimp only
    cases rem0 with
    | nil => rfl
    | cons t0 r0 =>
      cases t0 with
      | keyword k =>
        by_cases hk : k = "Ontology"
        · subst hk
          cases r0 with
          | nil => rfl
          | cons t1 r1 =>
            cases t1 with
            | lparen =>
              simp only
              cases FunctionalSyntax.parseOptionalHeaderIRI r1 st0 with
              | error e => rfl
              | ok q1 =>
                rcases q1 with ⟨ontIRI, rem2, st1⟩
                by_cases hs : ontIRI.isSome = true
                · simp only [hs, ↓reduceIte]
                  cases FunctionalSyntax.parseOptionalHeaderIRI rem2 st1 with
                  | error e => rfl
                  | ok q2 => rcases q2 with ⟨_, _, _⟩; rfl
                · have hsf : ontIRI.isSome = false := Bool.eq_false_iff.mpr hs
                  simp only [hsf, Bool.false_eq_true, ↓reduceIte]
            | _ => rfl
        · cases r0 with
          | nil => simp
          | cons t1 r1 =>
            cases t1 with
            | lparen => simp [hk]
            | _ => simp
      | _ => rfl

/-- Sequential path of `parseDocumentWithIdWith` (when `numWorkers = 1`, `parResult? = none`)
    returns `.ok doc` if and only if `FunctionalSyntax.parseDocumentWithId` returns `.ok doc`. -/
theorem parseDocumentWithIdWith_seq_ok_iff (docId input : String)
    (minBytes minChunkBytes : Nat) (doc : ParsedDocument) :
    parseDocumentWithIdWith docId input 1 minBytes minChunkBytes = .ok doc ↔
    FunctionalSyntax.parseDocumentWithId docId input = .ok doc := by
  have hrel0 := streamStateRel_init docId input
  have hhdr_sim := parseHeader_sim hrel0 rfl
  have hpar : decide (min 1 maxParallelChunks ≥ 2) = false := by decide
  unfold FunctionalSyntax.parseDocumentWithId
  constructor
  · intro hf
    unfold parseDocumentWithIdWith at hf; dsimp only at hf
    split at hf
    · cases hf
    · rename_i ontIRI verIRI stHdr hhdr
      simp only [hpar, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hf
      obtain ⟨csHdr, stRHdr, hrelHdr, hdocHdr, hbackHdr⟩ := hhdr_sim.1 (ontIRI, verIRI) stHdr hhdr
      have hbody_sim := parseBodySeqLoop_sim hrelHdr hdocHdr (Nat.le_refl _)
        #[] #[] #[] #[] #[] [] [] [] [] [] rfl rfl rfl rfl rfl
      cases hbd : parseBodySeqLoop input input.utf8ByteSize stHdr hrelHdr.peekValid #[] #[] #[] #[] #[] with
      | error _ => rw [hbd] at hf; cases hf
      | ok qb =>
        rcases qb with ⟨⟨imps, decls, annots, ont, rules⟩, stEnd⟩
        obtain ⟨csEnd, stREnd, hrelEnd, _, hbackBody⟩ := hbody_sim.1 (imps, decls, annots, ont, rules) stEnd hbd
        rw [hbd] at hf; dsimp only at hf
        cases hsn : scanNext input input.utf8ByteSize stEnd.pos with
        | error _ => rw [hsn] at hf; cases hf
        | ok opt =>
          cases opt with
          | some _ => rw [hsn] at hf; cases hf
          | none =>
            rw [hsn] at hf; injection hf with hdoc_eq; subst hdoc_eq
            have hstep := scanNext_equiv hrelEnd.atSlice
            rw [hsn] at hstep
            have href_none : refScanNext csEnd = .ok none := by
              cases hr : refScanNext csEnd with
              | error _ => rw [hr] at hstep; exact False.elim hstep
              | ok o => rw [hr] at hstep; cases o with | none => rfl | some _ => exact False.elim hstep
            have htok_end : FunctionalSyntax.tokenizeCharsGo csEnd [] = .ok [] := tokenizeCharsGo_eq_nil_iff.mpr href_none
            obtain ⟨tsHdr, htokHdr, hbodyR⟩ := hbackBody [] htok_end
            obtain ⟨toks, htokAll, hhdrR⟩ := hbackHdr tsHdr htokHdr
            have htok_ref : FunctionalSyntax.tokenize input = .ok toks := htokAll
            simp only [bind, Except.bind, htok_ref]
            rw [parseDocumentTokens_eq_header_body]
            dsimp only at hhdrR hbodyR
            simp only [bind, Except.bind, hhdrR]
            cases hbi : FunctionalSyntax.parseBodyItems docId tsHdr stRHdr [] [] [] [] [] with
            | error _ => rw [hbi] at hbodyR; cases hbodyR
            | ok qbi =>
              rcases qbi with ⟨i', d', a', x', r', rem4, st3'⟩
              rw [hbi] at hbodyR; simp only [bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at hbodyR
              rcases hbodyR with ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
              simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
              rw [hrelEnd.expandRel.prefixes_eq]
  · intro hr
    obtain ⟨toks, htok_ref, hdocR⟩ := except_bind_ok hr
    rw [parseDocumentTokens_eq_header_body] at hdocR
    obtain ⟨⟨⟨ontIRI, verIRI⟩, rem3, st2⟩, hhdrR, hdocR⟩ := except_bind_ok hdocR
    obtain ⟨⟨imps, decls, annots, axioms, rules, rem4, st3⟩, hbodyR, hdocR⟩ := except_bind_ok hdocR
    have hrem4 : rem4 = [] := by
      cases rem4 with
      | nil => rfl
      | cons _ _ => simp at hdocR
    subst hrem4
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hdocR
    subst hdocR
    have htok_go : FunctionalSyntax.tokenizeCharsGo input.toList [] = .ok toks := htok_ref
    obtain ⟨stHdr, csHdr, hhdrF, hrelHdr, htokHdr, hdocHdr⟩ :=
      (hhdr_sim.2 toks htok_go).1 (ontIRI, verIRI) rem3 st2 hhdrR
    unfold parseDocumentWithIdWith; dsimp only
    split
    · rename_i _ h'; rw [hhdrF] at h'; cases h'
    · rename_i o' v' s' h'
      rw [hhdrF] at h'; injection h' with h1; injection h1 with h2 hs
      injection h2 with ho hv; subst ho; subst hv; subst hs
      simp only [hpar, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hbody_sim := parseBodySeqLoop_sim hrelHdr hdocHdr (Nat.le_refl _)
        #[] #[] #[] #[] #[] [] [] [] [] [] rfl rfl rfl rfl rfl
      obtain ⟨stEnd, csEnd, hbodyF, hrelEnd, htokEnd, _⟩ :=
        (hbody_sim.2 rem3 htokHdr).1 (imps, decls, annots, axioms, rules) [] st3
          (by simp [bind, Except.bind, hbodyR])
      rw [hbodyF]; dsimp only
      have href_none : refScanNext csEnd = .ok none := tokenizeCharsGo_eq_nil_iff.mp htokEnd
      have hstep := scanNext_equiv hrelEnd.atSlice
      rw [href_none] at hstep
      have hsn : scanNext input input.utf8ByteSize stEnd.pos = .ok none := by
        cases hs : scanNext input input.utf8ByteSize stEnd.pos with
        | error _ => rw [hs] at hstep; exact False.elim hstep
        | ok o => rw [hs] at hstep; cases o with | none => rfl | some _ => exact False.elim hstep
      rw [hsn]; dsimp only
      rw [hrelEnd.expandRel.prefixes_eq]

/-- On any tokenizable input, if `FunctionalSyntax.parseDocumentWithId` fails with
    `iriExpansionError`, then the sequential path of `parseDocumentWithIdWith` also fails with
    `iriExpansionError`. -/
theorem parseDocumentWithIdWith_seq_budget_err (docId input : String)
    (minBytes minChunkBytes : Nat) (toks : List Token)
    (htok : FunctionalSyntax.tokenize input = .ok toks)
    (herr : FunctionalSyntax.parseDocumentWithId docId input = .error iriExpansionError) :
    parseDocumentWithIdWith docId input 1 minBytes minChunkBytes = .error iriExpansionError := by
  have hrel0 := streamStateRel_init docId input
  have hhdr_sim := parseHeader_sim hrel0 rfl
  have hpar : decide (min 1 maxParallelChunks ≥ 2) = false := by decide
  unfold FunctionalSyntax.parseDocumentWithId at herr
  simp only [bind, Except.bind, htok] at herr
  rw [parseDocumentTokens_eq_header_body] at herr
  simp only [bind, Except.bind] at herr
  have htok_go : FunctionalSyntax.tokenizeCharsGo input.toList [] = .ok toks := htok
  unfold parseDocumentWithIdWith; dsimp only
  cases hhdrR : refParseHeader toks
      (ExpandState.ofPrefixes FunctionalSyntax.defaultPrefixes (some (iriExpansionBudget input.utf8ByteSize))) with
  | error eR =>
    rw [hhdrR] at herr; injection herr with he; subst he
    obtain ⟨eF, hhdrF, himp⟩ := (hhdr_sim.2 toks htok_go).2 iriExpansionError hhdrR
    split
    · rename_i e' h'; rw [hhdrF, himp rfl] at h'; injection h' with he; subst he; rfl
    · rename_i _ _ _ h'; rw [hhdrF] at h'; cases h'
  | ok qh =>
    rcases qh with ⟨⟨ontIRI, verIRI⟩, rem3, st2⟩
    rw [hhdrR] at herr; dsimp only at herr
    obtain ⟨stHdr, csHdr, hhdrF, hrelHdr, htokHdr, hdocHdr⟩ :=
      (hhdr_sim.2 toks htok_go).1 (ontIRI, verIRI) rem3 st2 hhdrR
    have hbody_sim := parseBodySeqLoop_sim hrelHdr hdocHdr (Nat.le_refl _)
      #[] #[] #[] #[] #[] [] [] [] [] [] rfl rfl rfl rfl rfl
    cases hbodyR : FunctionalSyntax.parseBodyItems docId rem3 st2 [] [] [] [] [] with
    | error eR =>
      rw [hbodyR] at herr; injection herr with he; subst he
      obtain ⟨eF, hbodyF, himp⟩ := (hbody_sim.2 rem3 htokHdr).2 iriExpansionError
        (by simp [bind, Except.bind, hbodyR])
      rw [himp rfl] at hbodyF
      split
      · rename_i _ h'; rw [hhdrF] at h'; cases h'
      · rename_i o' v' s' h'
        rw [hhdrF] at h'; injection h' with h1; injection h1 with h2 hs; subst hs
        simp only [hpar, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [hbodyF]
    | ok qb =>
      rcases qb with ⟨_, _, _, _, _, rem4, _⟩
      rw [hbodyR] at herr; dsimp only at herr
      split at herr
      · injection herr with he; exact False.elim (ne_iriExpansionError_of_char0 (by decide) he)
      · cases herr

end Sabrina.OWL2.FunctionalSyntaxFast.Proofs
