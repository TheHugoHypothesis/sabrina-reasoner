/-
Copyright (c) 2026 SABRINA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Sequential equivalence (Part 3 of Step B3c): class expressions, annotation subjects/values,
entity declarations, and SWRL rules (`parseClassExpr`, `parseAnnotationSubject`,
`parseAnnotationValue`, `parseEntityDecl`, `parseSWRLIArg`, `parseSWRLDArg`, `parseSWRLAtom`,
`parseSWRLAtomsGo`, `parseSWRLRule`).
-/
import Proofs.Frontend.IO.FunctionalSyntaxFastSeqExpr

namespace Sabrina.OWL2.FunctionalSyntaxFast.Proofs

open scoped Sabrina.OWL2.FunctionalSyntaxFast.Proofs
open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax (Token ExpandState expandIRI iriExpansionError
  tokenizeCharsGo expectRParenTok entityKindOfKeyword expectKwLParen
  foldClassIntersection foldClassUnion)
open Sabrina.OWL2.FunctionalSyntaxFast
open Sabrina.OWL2.ByteScan (rawExtract)

/-! ### 1. `ClassExpr` Loop Unwinding & N-ary Combinator -/

private theorem parseClassExprsLoop_acc (docId : String) (bound : Nat) :
    ∀ {n : Nat} (acc : List ClassExpr) (ts : List Token) (hb : ts.length ≤ bound) (st : ExpandState),
      ts.length ≤ n →
      stripRefBound (FunctionalSyntax.parseClassExprsLoop docId bound acc ts hb st) =
        (stripRefBound (FunctionalSyntax.parseClassExprsLoop docId bound [] ts hb st)).map
          (fun (xs, rem, st') => (acc.reverse ++ xs, rem, st')) := by
  intro n; induction n with
  | zero =>
    intro acc ts hb st hlen
    cases ts with
    | nil =>
      rw [FunctionalSyntax.parseClassExprsLoop.eq_def, FunctionalSyntax.parseClassExprsLoop.eq_def]
      dsimp only
      cases hc : FunctionalSyntax.parseClassExprCore docId [] st with
      | error _ => rfl
      | ok qr => rcases qr with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro acc ts hb st hlen
    cases ts with
    | nil =>
      rw [FunctionalSyntax.parseClassExprsLoop.eq_def, FunctionalSyntax.parseClassExprsLoop.eq_def]
      dsimp only
      cases hc : FunctionalSyntax.parseClassExprCore docId [] st with
      | error _ => rfl
      | ok qr => rcases qr with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
    | cons t rest =>
      by_cases hrp : t = .rparen
      · subst hrp
        rw [FunctionalSyntax.parseClassExprsLoop.eq_def, FunctionalSyntax.parseClassExprsLoop.eq_def]
        simp [stripRefBound, Except.map]
      · rw [FunctionalSyntax.parseClassExprsLoop.eq_def]
        conv => rhs; arg 2; rw [FunctionalSyntax.parseClassExprsLoop.eq_def]
        cases t with
        | rparen => exact False.elim (hrp rfl)
        | _ =>
          dsimp only
          cases hc : FunctionalSyntax.parseClassExprCore docId (_ :: rest) st with
          | error _ => rfl
          | ok qr =>
            rcases qr with ⟨c, ⟨rem, hlt⟩, st'⟩
            have h1 := ih (c :: acc) rem (by omega) st' (by omega)
            have h2 := ih [c] rem (by omega) st' (by omega)
            rw [h1, h2]
            cases stripRefBound (FunctionalSyntax.parseClassExprsLoop docId bound [] rem (by omega) st') <;>
              simp [Except.map, List.append_assoc]

private theorem parseClassExprsLoop_bound_indep (docId : String) {b1 b2 : Nat} :
    ∀ {n : Nat} (acc : List ClassExpr) (ts : List Token)
      (h1 : ts.length ≤ b1) (h2 : ts.length ≤ b2) (st : ExpandState),
      ts.length ≤ n →
      stripRefBound (FunctionalSyntax.parseClassExprsLoop docId b1 acc ts h1 st) =
        stripRefBound (FunctionalSyntax.parseClassExprsLoop docId b2 acc ts h2 st) := by
  intro n; induction n with
  | zero =>
    intro acc ts h1 h2 st hlen
    cases ts with
    | nil =>
      rw [FunctionalSyntax.parseClassExprsLoop.eq_def, FunctionalSyntax.parseClassExprsLoop.eq_def]
      dsimp only
      cases hc : FunctionalSyntax.parseClassExprCore docId [] st with
      | error _ => rfl
      | ok qr => rcases qr with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro acc ts h1 h2 st hlen
    cases ts with
    | nil =>
      rw [FunctionalSyntax.parseClassExprsLoop.eq_def, FunctionalSyntax.parseClassExprsLoop.eq_def]
      dsimp only
      cases hc : FunctionalSyntax.parseClassExprCore docId [] st with
      | error _ => rfl
      | ok qr => rcases qr with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
    | cons t rest =>
      by_cases hrp : t = .rparen
      · subst hrp
        rw [FunctionalSyntax.parseClassExprsLoop.eq_def, FunctionalSyntax.parseClassExprsLoop.eq_def]
        rfl
      · rw [FunctionalSyntax.parseClassExprsLoop.eq_def]
        conv => rhs; rw [FunctionalSyntax.parseClassExprsLoop.eq_def]
        cases t with
        | rparen => exact False.elim (hrp rfl)
        | _ =>
          dsimp only
          cases hc : FunctionalSyntax.parseClassExprCore docId (_ :: rest) st with
          | error _ => rfl
          | ok qr =>
            rcases qr with ⟨c, ⟨rem, hlt⟩, st'⟩
            exact ih (c :: acc) rem (by omega) (by omega) st' (by omega)

def refClassExprsLoop (docId : String) (acc : List ClassExpr) (ts : List Token) (st : ExpandState) :
    Except String (List ClassExpr × List Token × ExpandState) :=
  stripRefBound (FunctionalSyntax.parseClassExprsLoop docId ts.length acc ts (Nat.le_refl _) st)

theorem refClassExprsLoop_eq_strip (docId : String) (bound : Nat) (acc : List ClassExpr)
    (ts : List Token) (hb : ts.length ≤ bound) (st : ExpandState) :
    stripRefBound (FunctionalSyntax.parseClassExprsLoop docId bound acc ts hb st) =
      refClassExprsLoop docId acc ts st :=
  parseClassExprsLoop_bound_indep docId acc ts hb (Nat.le_refl _) st (Nat.le_refl _)

theorem refClassExprsLoop_rparen (docId : String) (acc : List ClassExpr) (rest : List Token)
    (st : ExpandState) :
    refClassExprsLoop docId acc (.rparen :: rest) st = .ok (acc.reverse, rest, st) := by
  unfold refClassExprsLoop; rw [FunctionalSyntax.parseClassExprsLoop.eq_def]; rfl

theorem refClassExprsLoop_other (docId : String) (acc : List ClassExpr) (ts : List Token)
    (st : ExpandState) (hne : ∀ r, ts ≠ .rparen :: r) :
    refClassExprsLoop docId acc ts st =
      match FunctionalSyntax.parseClassExpr docId ts st with
      | .error e => .error e
      | .ok (c, rem, st') => refClassExprsLoop docId (c :: acc) rem st' := by
  unfold refClassExprsLoop FunctionalSyntax.parseClassExpr
  rw [FunctionalSyntax.parseClassExprsLoop.eq_def]
  cases ts with
  | nil =>
    dsimp only
    cases hc : FunctionalSyntax.parseClassExprCore docId [] st with
    | error _ => rfl
    | ok qr => rcases qr with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
  | cons t r =>
    cases t with
    | rparen => exact False.elim (hne r rfl)
    | _ =>
      dsimp only
      cases hc : FunctionalSyntax.parseClassExprCore docId (_ :: r) st with
      | error _ => rfl
      | ok qr =>
        rcases qr with ⟨c, ⟨rem, hlt⟩, st'⟩
        exact parseClassExprsLoop_bound_indep docId (c :: acc) rem (by omega) (Nat.le_refl _) st' (Nat.le_refl _)

theorem refClassExprsLoop_acc (docId : String) (acc : List ClassExpr) (ts : List Token)
    (st : ExpandState) :
    refClassExprsLoop docId acc ts st =
      (refClassExprsLoop docId [] ts st).map (fun (xs, rem, st') => (acc.reverse ++ xs, rem, st')) :=
  parseClassExprsLoop_acc docId ts.length acc ts (Nat.le_refl _) st (Nat.le_refl _)

theorem simStep_classExprNary {β : Type} {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR)
    {foldF : List ClassExpr → β}
    {foldR : ClassExpr → ClassExpr → List ClassExpr → β}
    (hfold : ∀ c1 c2 xs, foldF (c1 :: c2 :: xs) = foldR c1 c2 xs)
    {errMsg : String}
    (hlist : SimStep src len docId cs stR
      (stripNext (parseClassExprListCore src len stF hrel.peekValid #[]))
      (fun ts => refClassExprsLoop docId [] ts stR)) :
    SimStep src len docId cs stR
      (match parseClassExprListCore src len stF hrel.peekValid #[] with
       | .error e => .error e
       | .ok (xs, ⟨st4, _, _⟩) =>
         if xs.length < 2 then .error errMsg else .ok (foldF xs, st4))
      (fun ts =>
        match FunctionalSyntax.parseClassExpr docId ts stR with
        | .error e => .error e
        | .ok (c1, rem1, st1) =>
          match FunctionalSyntax.parseClassExpr docId rem1 st1 with
          | .error e => .error e
          | .ok (c2, rem2, st2) =>
            match refClassExprsLoop docId [] rem2 st2 with
            | .error e => .error e
            | .ok (xs, rem3, st3) => .ok (foldR c1 c2 xs, rem3, st3)) := by
  have hrpR : ∀ r st, FunctionalSyntax.parseClassExpr docId (.rparen :: r) st ≠ .error iriExpansionError ∧
      ∀ c rem st', FunctionalSyntax.parseClassExpr docId (.rparen :: r) st ≠ .ok (c, rem, st') := fun r st => by
    unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]
    simp only [FunctionalSyntax.parseIRI]
    exact ⟨fun h => ne_iriExpansionError_of_prefix (p := "expected IRI, got ") ⟨by decide, by decide⟩
             (by simpa [toString, String.append_assoc] using h),
           fun _ _ _ h => by cases h⟩
  refine ⟨fun ce stF' hok => ?_, fun ts htok => ?_⟩
  · cases hl : parseClassExprListCore src len stF hrel.peekValid #[] with
    | error _ => rw [hl] at hok; cases hok
    | ok pr =>
      rcases pr with ⟨xs, ⟨st4, hlt4, hpk4⟩⟩; rw [hl] at hok; dsimp only at hok
      by_cases hlt2 : xs.length < 2
      · simp only [hlt2, ↓reduceIte] at hok; cases hok
      · simp only [hlt2, ↓reduceIte] at hok
        injection hok with h'; injection h' with h1 h2; subst h1; subst h2
        obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := hlist.1 xs st4 (stripNext_eq_ok hl)
        refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
        obtain ⟨ts, htok, hrl⟩ := hback remTs hrem
        dsimp only at hrl
        cases ts with
        | nil =>
          rw [refClassExprsLoop_other docId [] [] stR (by simp)] at hrl
          cases hp1 : FunctionalSyntax.parseClassExpr docId [] stR with
          | error _ => rw [hp1] at hrl; cases hrl
          | ok _ =>
            unfold FunctionalSyntax.parseClassExpr at hp1
            cases hc : FunctionalSyntax.parseClassExprCore docId [] stR with
            | error _ => rw [hc] at hp1; cases hp1
            | ok q => rcases q with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
        | cons t rest =>
          cases t with
          | rparen =>
            rw [refClassExprsLoop_rparen] at hrl
            injection hrl with h'; injection h' with hxs _; subst hxs; simp at hlt2
          | _ =>
            rw [refClassExprsLoop_other docId [] (_ :: rest) stR (by simp)] at hrl
            cases hp1 : FunctionalSyntax.parseClassExpr docId (_ :: rest) stR with
            | error _ => rw [hp1] at hrl; cases hrl
            | ok qr1 =>
              rcases qr1 with ⟨c1, rem1, st1⟩; rw [hp1] at hrl; dsimp only at hrl
              cases rem1 with
              | nil =>
                rw [refClassExprsLoop_other docId [c1] [] st1 (by simp)] at hrl
                cases hp2 : FunctionalSyntax.parseClassExpr docId [] st1 with
                | error _ => rw [hp2] at hrl; cases hrl
                | ok _ =>
                  unfold FunctionalSyntax.parseClassExpr at hp2
                  cases hc : FunctionalSyntax.parseClassExprCore docId [] st1 with
                  | error _ => rw [hc] at hp2; cases hp2
                  | ok q2 => rcases q2 with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
              | cons t1 rest1 =>
                cases t1 with
                | rparen =>
                  rw [refClassExprsLoop_rparen] at hrl
                  injection hrl with h'; injection h' with hxs _; subst hxs; simp at hlt2
                | _ =>
                  rw [refClassExprsLoop_other docId [c1] (_ :: rest1) st1 (by simp)] at hrl
                  cases hp2 : FunctionalSyntax.parseClassExpr docId (_ :: rest1) st1 with
                  | error _ => rw [hp2] at hrl; cases hrl
                  | ok qr2 =>
                    rcases qr2 with ⟨c2, rem2, st2⟩; rw [hp2] at hrl; dsimp only at hrl
                    rw [refClassExprsLoop_acc docId [c2, c1] rem2 st2] at hrl
                    cases hrest : refClassExprsLoop docId [] rem2 st2 with
                    | error _ => rw [hrest] at hrl; cases hrl
                    | ok qr3 =>
                      rcases qr3 with ⟨xs', rem3, st3⟩; rw [hrest] at hrl
                      simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
                                 List.singleton_append, Except.ok.injEq, Prod.mk.injEq] at hrl
                      rcases hrl with ⟨rfl, rfl, rfl⟩
                      exact ⟨_ :: rest, htok, by simp only [hp1, hp2, hrest, List.cons_append, List.nil_append, hfold]⟩
  · have ⟨hl_ok, hl_err⟩ := hlist.2 ts htok
    cases ts with
    | nil =>
      cases hp1 : FunctionalSyntax.parseClassExpr docId [] stR with
      | ok _ =>
        unfold FunctionalSyntax.parseClassExpr at hp1
        cases hc : FunctionalSyntax.parseClassExprCore docId [] stR with
        | error _ => rw [hc] at hp1; cases hp1
        | ok q2 => rcases q2 with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
      | error eR =>
        have hrl : refClassExprsLoop docId [] [] stR = .error eR := by
          rw [refClassExprsLoop_other docId [] [] stR (by simp), hp1]
        obtain ⟨eF, hs, himp⟩ := hl_err eR hrl
        have hle := stripNext_is_error hs
        refine ⟨fun _ _ _ h => (by simp [hp1] at h), fun e herr => ?_⟩
        simp only [hp1, Except.error.injEq] at herr; subst herr
        exact ⟨eF, by rw [hle], himp⟩
    | cons t rest =>
      by_cases hrp : t = .rparen
      · subst hrp
        obtain ⟨st4, _, hs, _, _, _⟩ := hl_ok [] rest stR (refClassExprsLoop_rparen docId [] rest stR)
        obtain ⟨hlt4, hpk4, hl⟩ := stripNext_is_ok hs
        cases hp1 : FunctionalSyntax.parseClassExpr docId (.rparen :: rest) stR with
        | ok qr => rcases qr with ⟨c, rem, st1⟩; exact False.elim ((hrpR rest stR).2 c rem st1 hp1)
        | error eR =>
          refine ⟨fun _ _ _ h => (by simp [hp1] at h), fun e herr => ?_⟩
          simp only [hp1, Except.error.injEq] at herr; subst herr
          exact ⟨errMsg, by rw [hl]; rfl, fun h => False.elim ((hrpR rest stR).1 (by rw [hp1, h]))⟩
      · have hrl1 := refClassExprsLoop_other docId [] (t :: rest) stR (fun _ h => hrp (by injection h))
        cases hp1 : FunctionalSyntax.parseClassExpr docId (t :: rest) stR with
        | error eR =>
          rw [hp1] at hrl1
          obtain ⟨eF, hs, himp⟩ := hl_err eR hrl1
          have hle := stripNext_is_error hs
          refine ⟨fun _ _ _ h => (by simp [hp1] at h), fun e herr => ?_⟩
          simp only [hp1, Except.error.injEq] at herr; subst herr
          exact ⟨eF, by rw [hle], himp⟩
        | ok qr1 =>
          rcases qr1 with ⟨c1, rem1, st1⟩; rw [hp1] at hrl1; dsimp only at hrl1
          cases rem1 with
          | nil =>
            cases hp2 : FunctionalSyntax.parseClassExpr docId [] st1 with
            | ok _ =>
              unfold FunctionalSyntax.parseClassExpr at hp2
              cases hc : FunctionalSyntax.parseClassExprCore docId [] st1 with
              | error _ => rw [hc] at hp2; cases hp2
              | ok q2 => rcases q2 with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
            | error eR =>
              rw [refClassExprsLoop_other docId [c1] [] st1 (by simp), hp2] at hrl1
              obtain ⟨eF, hs, himp⟩ := hl_err eR hrl1
              have hle := stripNext_is_error hs
              refine ⟨fun _ _ _ h => (by simp [hp1, hp2] at h), fun e herr => ?_⟩
              simp only [hp1, hp2, Except.error.injEq] at herr; subst herr
              exact ⟨eF, by rw [hle], himp⟩
          | cons t1 rest1 =>
            by_cases hrp1 : t1 = .rparen
            · subst hrp1
              rw [refClassExprsLoop_rparen] at hrl1
              obtain ⟨st4, _, hs, _, _, _⟩ := hl_ok [c1] rest1 st1 hrl1
              obtain ⟨hlt4, hpk4, hl⟩ := stripNext_is_ok hs
              cases hp2 : FunctionalSyntax.parseClassExpr docId (.rparen :: rest1) st1 with
              | ok qr => rcases qr with ⟨c, rem, st2⟩; exact False.elim ((hrpR rest1 st1).2 c rem st2 hp2)
              | error eR =>
                refine ⟨fun _ _ _ h => (by simp [hp1, hp2] at h), fun e herr => ?_⟩
                simp only [hp1, hp2, Except.error.injEq] at herr; subst herr
                exact ⟨errMsg, by rw [hl]; rfl, fun h => False.elim ((hrpR rest1 st1).1 (by rw [hp2, h]))⟩
            · rw [refClassExprsLoop_other docId [c1] (t1 :: rest1) st1 (fun _ h => hrp1 (by injection h))] at hrl1
              cases hp2 : FunctionalSyntax.parseClassExpr docId (t1 :: rest1) st1 with
              | error eR =>
                rw [hp2] at hrl1
                obtain ⟨eF, hs, himp⟩ := hl_err eR hrl1
                have hle := stripNext_is_error hs
                refine ⟨fun _ _ _ h => (by simp [hp1, hp2] at h), fun e herr => ?_⟩
                simp only [hp1, hp2, Except.error.injEq] at herr; subst herr
                exact ⟨eF, by rw [hle], himp⟩
              | ok qr2 =>
                rcases qr2 with ⟨c2, rem2, st2⟩; rw [hp2] at hrl1; dsimp only at hrl1
                rw [refClassExprsLoop_acc docId [c2, c1] rem2 st2] at hrl1
                cases hrest : refClassExprsLoop docId [] rem2 st2 with
                | error eR =>
                  rw [hrest] at hrl1
                  obtain ⟨eF, hs, himp⟩ := hl_err eR hrl1
                  have hle := stripNext_is_error hs
                  refine ⟨fun _ _ _ h => (by simp [hp1, hp2, hrest] at h), fun e herr => ?_⟩
                  simp only [hp1, hp2, hrest, Except.error.injEq] at herr; subst herr
                  exact ⟨eF, by rw [hle], himp⟩
                | ok qr3 =>
                  rcases qr3 with ⟨xs, rem3, st3⟩; rw [hrest] at hrl1
                  dsimp only [Except.map] at hrl1
                  obtain ⟨st4, remCs, hs, hrel', hrem', hdoc'⟩ :=
                    hl_ok (c1 :: c2 :: xs) rem3 st3 (by simpa using hrl1)
                  obtain ⟨hlt4, hpk4, hl⟩ := stripNext_is_ok hs
                  refine ⟨fun val remTs stR' h => ?_, fun _ h => (by simp [hp1, hp2, hrest] at h)⟩
                  simp only [hp1, hp2, hrest, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  exact ⟨st4, remCs, by rw [hl]; simp [hfold], hrel', hrem', hdoc'⟩

/-! ### 2. Reference `parseClassExpr` Branch Reductions -/

private theorem ref_ce_inter (docId : String) (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseClassExpr docId (.keyword "ObjectIntersectionOf" :: rest) st =
      match rest with
      | .lparen :: r =>
        match FunctionalSyntax.parseClassExpr docId r st with
        | .error e => .error e
        | .ok (c1, rem1, st1) =>
          match FunctionalSyntax.parseClassExpr docId rem1 st1 with
          | .error e => .error e
          | .ok (c2, rem2, st2) =>
            match refClassExprsLoop docId [] rem2 st2 with
            | .error e => .error e
            | .ok (cs, rem3, st3) => .ok (foldClassIntersection c1 c2 cs, rem3, st3)
      | _ => .error "expected '(' after ObjectIntersectionOf" := by
  unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen =>
      simp only
      cases hc1 : FunctionalSyntax.parseClassExprCore docId r st with
      | error _ => rfl
      | ok q1 =>
        rcases q1 with ⟨c1, ⟨rem1, h1⟩, st1⟩; simp only
        cases hc2 : FunctionalSyntax.parseClassExprCore docId rem1 st1 with
        | error _ => rfl
        | ok q2 =>
          rcases q2 with ⟨c2, ⟨rem2, h2⟩, st2⟩; simp only
          have hloop := refClassExprsLoop_eq_strip docId (r.length + 2) [] rem2 (by omega) st2
          cases hl : FunctionalSyntax.parseClassExprsLoop docId (r.length + 2) [] rem2 (by omega) st2 with
          | error _ => rw [hl] at hloop; rw [← hloop]; rfl
          | ok q3 => rcases q3 with ⟨cs, ⟨rem3, h3⟩, st3⟩; rw [hl] at hloop; rw [← hloop]; rfl
    | _ => rfl

private theorem ref_ce_union (docId : String) (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseClassExpr docId (.keyword "ObjectUnionOf" :: rest) st =
      match rest with
      | .lparen :: r =>
        match FunctionalSyntax.parseClassExpr docId r st with
        | .error e => .error e
        | .ok (c1, rem1, st1) =>
          match FunctionalSyntax.parseClassExpr docId rem1 st1 with
          | .error e => .error e
          | .ok (c2, rem2, st2) =>
            match refClassExprsLoop docId [] rem2 st2 with
            | .error e => .error e
            | .ok (cs, rem3, st3) => .ok (foldClassUnion c1 c2 cs, rem3, st3)
      | _ => .error "expected '(' after ObjectUnionOf" := by
  unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen =>
      simp only
      cases hc1 : FunctionalSyntax.parseClassExprCore docId r st with
      | error _ => rfl
      | ok q1 =>
        rcases q1 with ⟨c1, ⟨rem1, h1⟩, st1⟩; simp only
        cases hc2 : FunctionalSyntax.parseClassExprCore docId rem1 st1 with
        | error _ => rfl
        | ok q2 =>
          rcases q2 with ⟨c2, ⟨rem2, h2⟩, st2⟩; simp only
          have hloop := refClassExprsLoop_eq_strip docId (r.length + 2) [] rem2 (by omega) st2
          cases hl : FunctionalSyntax.parseClassExprsLoop docId (r.length + 2) [] rem2 (by omega) st2 with
          | error _ => rw [hl] at hloop; rw [← hloop]; rfl
          | ok q3 => rcases q3 with ⟨cs, ⟨rem3, h3⟩, st3⟩; rw [hl] at hloop; rw [← hloop]; rfl
    | _ => rfl

private theorem ref_ce_comp (docId : String) (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseClassExpr docId (.keyword "ObjectComplementOf" :: rest) st =
      match rest with
      | .lparen :: r =>
        match FunctionalSyntax.parseClassExpr docId r st with
        | .error e => .error e
        | .ok (c, rem1, st1) =>
          match rem1 with
          | .rparen :: rem2 => .ok (.complement c, rem2, st1)
          | t :: _ => .error s!"expected ')' after ObjectComplementOf, got {repr t}"
          | [] => .error "unexpected end of input (expected ')' after ObjectComplementOf)"
      | _ => .error "expected '(' after ObjectComplementOf" := by
  unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen =>
      simp only
      cases hc : FunctionalSyntax.parseClassExprCore docId r st with
      | error _ => rfl
      | ok q =>
        rcases q with ⟨c, ⟨rem1, h1⟩, st1⟩; simp only
        cases rem1 with | nil => rfl | cons t2 r2 => cases t2 <;> rfl
    | _ => rfl

private theorem ref_ce_oneOf (docId : String) (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseClassExpr docId (.keyword "ObjectOneOf" :: rest) st =
      match rest with
      | .lparen :: r =>
        match FunctionalSyntax.parseIndividual docId r st with
        | .error e => .error e
        | .ok (a1, rem1, st1) =>
          match FunctionalSyntax.parseManyUntilRParen (FunctionalSyntax.parseIndividual docId)
              (fun _ _ _ _ _ => ref_parseIndividual_len_lt) [] rem1 st1 with
          | .error e => .error e
          | .ok (inds, rem2, st2) => .ok (.oneOf (a1 :: inds), rem2, st2)
      | _ => .error "expected '(' after ObjectOneOf" := by
  unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen =>
      simp only; split
      · rename_i e h
        split at h
        · rename_i e' ha; rw [ha]; injection h with he; subst he; rfl
        · rename_i a1 rem1 st1 ha; rw [ha]; dsimp only
          split at h
          · rename_i e' hm; rw [hm]; injection h with he; subst he; rfl
          · cases h
      · rename_i c rem st' h
        split at h; · cases h
        rename_i a1 rem1 st1 ha; rw [ha]; dsimp only
        split at h; · cases h
        rename_i inds rem2 st2 hm; rw [hm]
        injection h with h'; cases h'; rfl
    | _ => rfl

private theorem ref_ce_objSome (docId : String) (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseClassExpr docId (.keyword "ObjectSomeValuesFrom" :: rest) st =
      match rest with
      | .lparen :: r =>
        match FunctionalSyntax.parseObjProp r st with
        | .error e => .error e
        | .ok (p, rem1, st1) =>
          match FunctionalSyntax.parseClassExpr docId rem1 st1 with
          | .error e => .error e
          | .ok (c, rem2, st2) =>
            match rem2 with
            | .rparen :: rem3 => .ok (.objectSome p c, rem3, st2)
            | t :: _ => .error s!"expected ')' after ObjectSomeValuesFrom, got {repr t}"
            | [] => .error "unexpected end of input (expected ')' after ObjectSomeValuesFrom)"
      | _ => .error "expected '(' after ObjectSomeValuesFrom" := by
  unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen =>
      simp only; split
      · rename_i e h
        split at h
        · rename_i e' hr; rw [hr]; injection h with he; subst he; rfl
        · rename_i p rem1 st1 hr; rw [hr]; dsimp only
          cases hc : FunctionalSyntax.parseClassExprCore docId rem1 st1 with
          | error e' => simp [hc] at h; subst h; rfl
          | ok q =>
            rcases q with ⟨c, ⟨rem2, h2⟩, st2⟩; simp only [hc] at h ⊢
            cases rem2 with
            | nil => injection h with he; subst he; rfl
            | cons t2 r2 => cases t2 with | rparen => cases h | _ => injection h with he; subst he; rfl
      · rename_i c rem st' h
        split at h; · cases h
        rename_i p rem1 st1 hr; rw [hr]; dsimp only
        cases hc : FunctionalSyntax.parseClassExprCore docId rem1 st1 with
        | error _ => simp [hc] at h
        | ok q =>
          rcases q with ⟨c', ⟨rem2, h2⟩, st2⟩; simp only [hc] at h ⊢
          cases rem2 with
          | nil => cases h
          | cons t2 r2 => cases t2 with | rparen => injection h with h'; cases h'; rfl | _ => cases h
    | _ => rfl

private theorem ref_ce_objAll (docId : String) (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseClassExpr docId (.keyword "ObjectAllValuesFrom" :: rest) st =
      match rest with
      | .lparen :: r =>
        match FunctionalSyntax.parseObjProp r st with
        | .error e => .error e
        | .ok (p, rem1, st1) =>
          match FunctionalSyntax.parseClassExpr docId rem1 st1 with
          | .error e => .error e
          | .ok (c, rem2, st2) =>
            match rem2 with
            | .rparen :: rem3 => .ok (.objectAll p c, rem3, st2)
            | t :: _ => .error s!"expected ')' after ObjectAllValuesFrom, got {repr t}"
            | [] => .error "unexpected end of input (expected ')' after ObjectAllValuesFrom)"
      | _ => .error "expected '(' after ObjectAllValuesFrom" := by
  unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen =>
      simp only; split
      · rename_i e h
        split at h
        · rename_i e' hr; rw [hr]; injection h with he; subst he; rfl
        · rename_i p rem1 st1 hr; rw [hr]; dsimp only
          cases hc : FunctionalSyntax.parseClassExprCore docId rem1 st1 with
          | error e' => simp [hc] at h; subst h; rfl
          | ok q =>
            rcases q with ⟨c, ⟨rem2, h2⟩, st2⟩; simp only [hc] at h ⊢
            cases rem2 with
            | nil => injection h with he; subst he; rfl
            | cons t2 r2 => cases t2 with | rparen => cases h | _ => injection h with he; subst he; rfl
      · rename_i c rem st' h
        split at h; · cases h
        rename_i p rem1 st1 hr; rw [hr]; dsimp only
        cases hc : FunctionalSyntax.parseClassExprCore docId rem1 st1 with
        | error _ => simp [hc] at h
        | ok q =>
          rcases q with ⟨c', ⟨rem2, h2⟩, st2⟩; simp only [hc] at h ⊢
          cases rem2 with
          | nil => cases h
          | cons t2 r2 => cases t2 with | rparen => injection h with h'; cases h'; rfl | _ => cases h
    | _ => rfl

private theorem ref_ce_objVal (docId : String) (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseClassExpr docId (.keyword "ObjectHasValue" :: rest) st =
      match rest with
      | .lparen :: r =>
        match FunctionalSyntax.parseObjProp r st with
        | .error e => .error e
        | .ok (p, rem1, st1) =>
          match FunctionalSyntax.parseIndividual docId rem1 st1 with
          | .error e => .error e
          | .ok (a, rem2, st2) =>
            match rem2 with
            | .rparen :: rem3 => .ok (.objectValue p a, rem3, st2)
            | t :: _ => .error s!"expected ')' after ObjectHasValue, got {repr t}"
            | [] => .error "unexpected end of input (expected ')' after ObjectHasValue)"
      | _ => .error "expected '(' after ObjectHasValue" := by
  unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen =>
      simp only; split
      · rename_i e h
        split at h
        · rename_i e' hr; rw [hr]; injection h with he; subst he; rfl
        · rename_i p rem1 st1 hr; rw [hr]; dsimp only
          split at h
          · rename_i e' ha; rw [ha]; injection h with he; subst he; rfl
          · rename_i a rem2 st2 ha; rw [ha]; dsimp only
            cases rem2 with
            | nil => injection h with he; subst he; rfl
            | cons t2 r2 => cases t2 with | rparen => cases h | _ => injection h with he; subst he; rfl
      · rename_i c rem st' h
        split at h; · cases h
        rename_i p rem1 st1 hr; rw [hr]; dsimp only
        split at h; · cases h
        rename_i a rem2 st2 ha; rw [ha]; dsimp only
        cases rem2 with
        | nil => cases h
        | cons t2 r2 => cases t2 with | rparen => injection h with h'; cases h'; rfl | _ => cases h
    | _ => rfl

private theorem ref_ce_objSelf (docId : String) (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseClassExpr docId (.keyword "ObjectHasSelf" :: rest) st =
      match rest with
      | .lparen :: r =>
        match FunctionalSyntax.parseObjProp r st with
        | .error e => .error e
        | .ok (p, rem1, st1) =>
          match rem1 with
          | .rparen :: rem2 => .ok (.objectSelf p, rem2, st1)
          | t :: _ => .error s!"expected ')' after ObjectHasSelf, got {repr t}"
          | [] => .error "unexpected end of input (expected ')' after ObjectHasSelf)"
      | _ => .error "expected '(' after ObjectHasSelf" := by
  unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen =>
      simp only; split
      · rename_i e h
        split at h
        · rename_i e' hr; rw [hr]; injection h with he; subst he; rfl
        · rename_i p rem1 st1 hr; rw [hr]; dsimp only
          cases rem1 with
          | nil => injection h with he; subst he; rfl
          | cons t2 r2 => cases t2 with | rparen => cases h | _ => injection h with he; subst he; rfl
      · rename_i c rem st' h
        split at h; · cases h
        rename_i p rem1 st1 hr; rw [hr]; dsimp only
        cases rem1 with
        | nil => cases h
        | cons t2 r2 => cases t2 with | rparen => injection h with h'; cases h'; rfl | _ => cases h
    | _ => rfl

private theorem ref_ce_objCard (docId : String) (kw : String)
    (mk : Nat → ObjectProperty → ClassExpr → ClassExpr)
    (hkw : (kw = "ObjectMinCardinality" ∧ mk = ClassExpr.objectMin) ∨
           (kw = "ObjectMaxCardinality" ∧ mk = ClassExpr.objectMax) ∨
           (kw = "ObjectExactCardinality" ∧ mk = ClassExpr.objectExact))
    (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseClassExpr docId (.keyword kw :: rest) st =
      match rest with
      | .lparen :: .nat n :: r =>
        match FunctionalSyntax.parseObjProp r st with
        | .error e => .error e
        | .ok (p, rem1, st1) =>
          match rem1 with
          | .rparen :: rem2 => .ok (mk n p (.named thing), rem2, st1)
          | _ =>
            match FunctionalSyntax.parseClassExpr docId rem1 st1 with
            | .error e => .error e
            | .ok (c, rem2, st2) =>
              match rem2 with
              | .rparen :: rem3 => .ok (mk n p c, rem3, st2)
              | t :: _ => .error s!"expected ')' after {kw}, got {repr t}"
              | [] => .error s!"unexpected end of input (expected ')' after {kw})"
      | _ => .error s!"expected '( <nonNegativeInteger>' after {kw}" := by
  rcases hkw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]
    cases rest with
    | nil => rfl
    | cons t1 r1 =>
      cases t1 with
      | lparen =>
        cases r1 with
        | nil => rfl
        | cons t2 r =>
          cases t2 with
          | nat n =>
            simp only; split
            · rename_i e h
              split at h
              · rename_i e' hr; rw [hr]; injection h with he; subst he; rfl
              · rename_i p rem1 st1 hr; rw [hr]; dsimp only
                cases rem1 with
                | nil =>
                  cases hc : FunctionalSyntax.parseClassExprCore docId [] st1 with
                  | error e' => simp [hc] at h; subst h; rfl
                  | ok q => rcases q with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
                | cons tx rx =>
                  cases tx with
                  | rparen => cases h
                  | _ =>
                    cases hc : FunctionalSyntax.parseClassExprCore docId (_ :: rx) st1 with
                    | error e' => simp [hc] at h; subst h; rfl
                    | ok q =>
                      rcases q with ⟨c, ⟨rem2, h2⟩, st2⟩; simp only [hc] at h ⊢
                      cases rem2 with
                      | nil => injection h with he; subst he; rfl
                      | cons ty ry => cases ty with | rparen => cases h | _ => injection h with he; subst he; rfl
            · rename_i c rem st' h
              split at h; · cases h
              rename_i p rem1 st1 hr; rw [hr]; dsimp only
              cases rem1 with
              | nil =>
                cases hc : FunctionalSyntax.parseClassExprCore docId [] st1 with
                | error _ => simp [hc] at h
                | ok q => rcases q with ⟨_, ⟨_, hlt⟩, _⟩; simp at hlt
              | cons tx rx =>
                cases tx with
                | rparen => injection h with h'; cases h'; rfl
                | _ =>
                  cases hc : FunctionalSyntax.parseClassExprCore docId (_ :: rx) st1 with
                  | error _ => simp [hc] at h
                  | ok q =>
                    rcases q with ⟨c', ⟨rem2, h2⟩, st2⟩; simp only [hc] at h ⊢
                    cases rem2 with
                    | nil => cases h
                    | cons ty ry => cases ty with | rparen => injection h with h'; cases h'; rfl | _ => cases h
          | _ => rfl
      | _ => rfl

private theorem ref_ce_dataQuant (docId : String) (kw : String)
    (mk : IRI → DataRange → ClassExpr)
    (hkw : (kw = "DataSomeValuesFrom" ∧ mk = ClassExpr.dataSome) ∨
           (kw = "DataAllValuesFrom" ∧ mk = ClassExpr.dataAll))
    (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseClassExpr docId (.keyword kw :: rest) st =
      match rest with
      | .lparen :: r =>
        match FunctionalSyntax.parseIRI r st with
        | .error e => .error e
        | .ok (dp, rem1, st1) =>
          match FunctionalSyntax.parseDataRange rem1 st1 with
          | .error e => .error e
          | .ok (d, rem2, st2) =>
            match rem2 with
            | .rparen :: rem3 => .ok (mk dp d, rem3, st2)
            | t :: _ => .error s!"expected ')' after {kw}, got {repr t}"
            | [] => .error s!"unexpected end of input (expected ')' after {kw})"
      | _ => .error s!"expected '(' after {kw}" := by
  rcases hkw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]
    cases rest with
    | nil => rfl
    | cons t r =>
      cases t with
      | lparen =>
        simp only; split
        · rename_i e h
          split at h
          · rename_i e' hp; rw [hp]; injection h with he; subst he; rfl
          · rename_i dp rem1 st1 hp; rw [hp]; dsimp only
            split at h
            · rename_i e' hd; rw [hd]; injection h with he; subst he; rfl
            · rename_i d rem2 st2 hd; rw [hd]; dsimp only
              cases rem2 with
              | nil => injection h with he; subst he; rfl
              | cons ty ry => cases ty with | rparen => cases h | _ => injection h with he; subst he; rfl
        · rename_i c rem st' h
          split at h; · cases h
          rename_i dp rem1 st1 hp; rw [hp]; dsimp only
          split at h; · cases h
          rename_i d rem2 st2 hd; rw [hd]; dsimp only
          cases rem2 with
          | nil => cases h
          | cons ty ry => cases ty with | rparen => injection h with h'; cases h'; rfl | _ => cases h
      | _ => rfl

private theorem ref_ce_dataVal (docId : String) (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseClassExpr docId (.keyword "DataHasValue" :: rest) st =
      match rest with
      | .lparen :: r =>
        match FunctionalSyntax.parseIRI r st with
        | .error e => .error e
        | .ok (dp, rem1, st1) =>
          match FunctionalSyntax.parseLiteral rem1 st1 with
          | .error e => .error e
          | .ok (l, rem2, st2) =>
            match rem2 with
            | .rparen :: rem3 => .ok (.dataValue dp l, rem3, st2)
            | t :: _ => .error s!"expected ')' after DataHasValue, got {repr t}"
            | [] => .error "unexpected end of input (expected ')' after DataHasValue)"
      | _ => .error "expected '(' after DataHasValue" := by
  unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | lparen =>
      simp only; split
      · rename_i e h
        split at h
        · rename_i e' hp; rw [hp]; injection h with he; subst he; rfl
        · rename_i dp rem1 st1 hp; rw [hp]; dsimp only
          split at h
          · rename_i e' hl; rw [hl]; injection h with he; subst he; rfl
          · rename_i l rem2 st2 hl; rw [hl]; dsimp only
            cases rem2 with
            | nil => injection h with he; subst he; rfl
            | cons ty ry => cases ty with | rparen => cases h | _ => injection h with he; subst he; rfl
      · rename_i c rem st' h
        split at h; · cases h
        rename_i dp rem1 st1 hp; rw [hp]; dsimp only
        split at h; · cases h
        rename_i l rem2 st2 hl; rw [hl]; dsimp only
        cases rem2 with
        | nil => cases h
        | cons ty ry => cases ty with | rparen => injection h with h'; cases h'; rfl | _ => cases h
    | _ => rfl

private theorem ref_ce_dataCard (docId : String) (kw : String)
    (mk : Nat → IRI → DataRange → ClassExpr)
    (hkw : (kw = "DataMinCardinality" ∧ mk = ClassExpr.dataMin) ∨
           (kw = "DataMaxCardinality" ∧ mk = ClassExpr.dataMax) ∨
           (kw = "DataExactCardinality" ∧ mk = ClassExpr.dataExact))
    (rest : List Token) (st : ExpandState) :
    FunctionalSyntax.parseClassExpr docId (.keyword kw :: rest) st =
      match rest with
      | .lparen :: .nat n :: r =>
        match FunctionalSyntax.parseIRI r st with
        | .error e => .error e
        | .ok (dp, rem1, st1) =>
          match rem1 with
          | .rparen :: rem2 => .ok (mk n dp (.datatype literalDatatype), rem2, st1)
          | _ =>
            match FunctionalSyntax.parseDataRange rem1 st1 with
            | .error e => .error e
            | .ok (d, rem2, st2) =>
              match rem2 with
              | .rparen :: rem3 => .ok (mk n dp d, rem3, st2)
              | t :: _ => .error s!"expected ')' after {kw}, got {repr t}"
              | [] => .error s!"unexpected end of input (expected ')' after {kw})"
      | _ => .error s!"expected '( <nonNegativeInteger>' after {kw}" := by
  rcases hkw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]
    cases rest with
    | nil => rfl
    | cons t1 r1 =>
      cases t1 with
      | lparen =>
        cases r1 with
        | nil => rfl
        | cons t2 r =>
          cases t2 with
          | nat n =>
            simp only; split
            · rename_i e h
              split at h
              · rename_i e' hp; rw [hp]; injection h with he; subst he; rfl
              · rename_i dp rem1 st1 hp; rw [hp]; dsimp only
                split at h
                · cases h
                · rename_i hne
                  cases rem1 with
                  | nil =>
                    dsimp only at h ⊢
                    split at h
                    · rename_i e' hd; rw [hd]; injection h with he; subst he; rfl
                    · rename_i d rem2 st2 hd; have := ref_parseDataRange_len_lt hd; simp at this
                  | cons tx rx =>
                    cases tx with
                    | rparen => exact False.elim (hne rx (ref_parseIRI_len_lt hp) hp rfl HEq.rfl HEq.rfl)
                    | _ =>
                      dsimp only at h ⊢
                      split at h
                      · rename_i e' hd; rw [hd]; injection h with he; subst he; rfl
                      · rename_i d rem2 st2 hd; rw [hd]; dsimp only
                        cases rem2 with
                        | nil => injection h with he; subst he; rfl
                        | cons ty ry => cases ty with | rparen => cases h | _ => injection h with he; subst he; rfl
            · rename_i c rem st' h
              split at h; · cases h
              rename_i dp rem1 st1 hp; rw [hp]; dsimp only
              split at h
              · injection h with h'; cases h'; rfl
              · rename_i hne
                cases rem1 with
                | nil =>
                  dsimp only at h ⊢
                  split at h; · cases h
                  rename_i d rem2 st2 hd; have := ref_parseDataRange_len_lt hd; simp at this
                | cons tx rx =>
                  cases tx with
                  | rparen => exact False.elim (hne rx (ref_parseIRI_len_lt hp) hp rfl HEq.rfl HEq.rfl)
                  | _ =>
                    dsimp only at h ⊢
                    split at h; · cases h
                    rename_i d rem2 st2 hd; rw [hd]; dsimp only
                    cases rem2 with
                    | nil => cases h
                    | cons ty ry => cases ty with | rparen => injection h with h'; cases h'; rfl | _ => cases h
          | _ => rfl
      | _ => rfl

private def isClassExprKw : String → Bool
  | "ObjectIntersectionOf" | "ObjectUnionOf" | "ObjectComplementOf" | "ObjectOneOf"
  | "ObjectSomeValuesFrom" | "ObjectAllValuesFrom" | "ObjectHasValue" | "ObjectHasSelf"
  | "ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality"
  | "DataSomeValuesFrom" | "DataAllValuesFrom" | "DataHasValue"
  | "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality" => true
  | _ => false

private theorem ref_ce_other (docId : String) {ts : List Token} (st : ExpandState)
    (hne : ∀ k r, ts = .keyword k :: r → isClassExprKw k = false) :
    FunctionalSyntax.parseClassExpr docId ts st =
      (FunctionalSyntax.parseIRI ts st >>= fun (c, rem, st') => .ok (.named c, rem, st')) := by
  have hcore_eq : FunctionalSyntax.parseClassExprCore docId ts st =
      match hi : FunctionalSyntax.parseIRI ts st with
      | .error e => .error e
      | .ok (c, rem, st') => .ok (.named c, ⟨rem, ref_parseIRI_len_lt hi⟩, st') := by
    rw [FunctionalSyntax.parseClassExprCore.eq_def]
    split
    all_goals first
      | (have := hne _ _ rfl; cases this)
      | rfl
  unfold FunctionalSyntax.parseClassExpr; rw [hcore_eq]
  simp only [bind, Except.bind]
  split
  · rename_i e h
    split at h
    · rename_i e' hi; rw [hi]; injection h with he; subst he; rfl
    · cases h
  · rename_i c rem st' h
    split at h; · cases h
    rename_i iri rem1 st1 hi; rw [hi]
    injection h with h'; cases h'; rfl

/-! ### 3. `ClassExpr` Mutual Simulation (`parseClassExprCore`, `parseClassExprListCore`, `parseClassExpr`) -/

set_option maxHeartbeats 800000 in
private theorem parseClassExpr_mutual_sim {src : String} {len : Nat} :
    ∀ (n : Nat),
      (∀ {stF : ParseState} {cs : List Char} {stR : ExpandState}
        (hrel : StreamStateRel src len stF cs stR),
        len - stF.pos ≤ n →
        SimStep src len stF.docId cs stR
          (stripNext (parseClassExprCore src len stF hrel.peekValid))
          (fun ts => FunctionalSyntax.parseClassExpr stF.docId ts stR)) ∧
      (∀ {stF : ParseState} {cs : List Char} {stR : ExpandState}
        (hrel : StreamStateRel src len stF cs stR) (acc : Array ClassExpr),
        len - stF.pos ≤ n →
        SimStep src len stF.docId cs stR
          (stripNext (parseClassExprListCore src len stF hrel.peekValid acc))
          (fun ts => refClassExprsLoop stF.docId acc.toList.reverse ts stR)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hcore : ∀ {stF : ParseState} {cs : List Char} {stR : ExpandState}
        (hrel : StreamStateRel src len stF cs stR),
        len - stF.pos ≤ n →
        SimStep src len stF.docId cs stR
          (stripNext (parseClassExprCore src len stF hrel.peekValid))
          (fun ts => FunctionalSyntax.parseClassExpr stF.docId ts stR) := by
      intro stF cs stR hrel hle
      have ⟨hp_ok, _⟩ := peek_rel hrel
      cases hp : peek src len stF with
      | error e =>
        have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) = .error e := by
          rw [parseClassExprCore.eq_def]; split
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
          have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
              .error "unexpected end of Functional Syntax input" := by
            rw [parseClassExprCore.eq_def]; split
            · rename_i _ h'; rw [hp] at h'; cases h'
            · rename_i _ _ h'; rw [hp] at h'; cases h'
            · rfl
          rw [hEqF]
          have hr_nil : FunctionalSyntax.parseClassExpr stF.docId [] stR =
              .error "unexpected end of Functional Syntax input (expected IRI)" := by
            unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]; rfl
          exact simStep_of_peek_none_error hrel hp hr_nil (ne_iriExpansionError_of_char0 (by decide))
        | some tok =>
          obtain ⟨hpk1, restCs, href, _, htwf⟩ := hp_some tok rfl
          obtain ⟨restCs', href', _, hrel2⟩ := consumePeeked_rel hrel1 hpk1
          have hst2_next : nextTok src len st1 = .ok (tok, { st1 with pos := tok.nextPos, peeked := none }) := by
            unfold nextTok; rw [hpk1]
          have hlt2 : len - ({ st1 with pos := tok.nextPos, peeked := none } : ParseState).pos < len - stF.pos := by
            have := nextTok_pos_lt hrel1.peekValid hst2_next; omega
          have hdoc2 : ({ st1 with pos := tok.nextPos, peeked := none } : ParseState).docId = stF.docId := hdoc1
          if hk_iri : tok.kind = .iri ∨ tok.kind = .abbrevIRI ∨ tok.kind = .prefixName then
            have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
                (FunctionalSyntaxFast.parseIRI src len st1 >>= fun (iri, st3) => .ok (.named iri, st3)) := by
              rw [parseClassExprCore.eq_def]; split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i tok' st1' h'
                rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                injection ht with ht'; subst ht'; subst hs
                rcases hk_iri with hk | hk | hk
                all_goals
                  dsimp only; rw [hk]
                  unfold FunctionalSyntaxFast.parseIRI
                  simp only [hst2_next, hk, bind, Except.bind]
                  split
                  · rename_i _ h2; rw [hst2_next] at h2; cases h2
                  · rename_i _ st2' h2
                    rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                    split
                    · rename_i e hi; (conv => rhs; rw [hi]); rfl
                    · rename_i iri st3 hi; (conv => rhs; rw [hi]); simp [stripNext]
              · rename_i _ h'; rw [hp] at h'; cases h'
            have hnotkw : ∀ k, tokToRef src tok ≠ .keyword k := fun k h => by
              have := tokKind_of_tokToRef htwf h
              rcases hk_iri with hk | hk | hk <;> (rw [hk] at this; cases this)
            rw [hEqF]
            have him := simStep_map ClassExpr.named (parseIRI_sim_doc hrel1 hdoc1)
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
                rw [ref_ce_other stF.docId stR (fun k _ h => False.elim (hnotkw k (by injection h)))]
                exact hr
            · cases ts with
              | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href] at hnone; cases hnone
              | cons t0 r0 =>
                obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
                rw [href] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
                subst ht
                dsimp only
                rw [ref_ce_other stF.docId stR (fun k _ h => False.elim (hnotkw k (by injection h)))]
                exact him.2 (tokToRef src tok :: r0) htok
          else if hk_kw : tok.kind = .keyword then
            -- Dispatch over the 17 ClassExpr keywords
            if hkw : tok.kw = .kwObjectIntersectionOf then
              have htref := (tok_kw_eq_iff htwf .kwObjectIntersectionOf "ObjectIntersectionOf" rfl).mp
                (beq_iff_eq.mpr hkw)
              rw [htref] at href'
              refine simStep_after_peek href' ?_ (fun rem => ref_ce_inter stF.docId rem stR)
              refine simStep_lparen_dep (errNoLParen := "expected '(' after ObjectIntersectionOf")
                hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
                (fun e hlp => ?_) (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
              · rw [parseClassExprCore.eq_def]; split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i tok' st1' h'
                  rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                  injection ht with ht'; subst ht'; subst hs
                  dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                  split
                  · rename_i _ h2; rw [hst2_next] at h2; cases h2
                  · rename_i _ st2' h2
                    rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                    split
                    · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                    · rename_i _ h3; rw [hlp] at h3; cases h3
                · rename_i _ h'; rw [hp] at h'; cases h'
              · have hlt3 := (expectLParen_pos_valid hrel2.peekValid hlp).1
                have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
                    match parseClassExprListCore src len st3 hrel3.peekValid #[] with
                    | .error e => .error e
                    | .ok (xs, ⟨st4, _, _⟩) =>
                      if xs.length < 2 then .error "ObjectIntersectionOf requires at least 2 arguments"
                      else .ok (foldClassIntersect xs, st4) := by
                  rw [parseClassExprCore.eq_def]; split
                  · rename_i _ h'; rw [hp] at h'; cases h'
                  · rename_i tok' st1' h'
                    rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                    injection ht with ht'; subst ht'; subst hs
                    dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                    split
                    · rename_i _ h2; rw [hst2_next] at h2; cases h2
                    · rename_i _ st2' h2
                      rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                      split
                      · rename_i _ h3; rw [hlp] at h3; cases h3
                      · rename_i st3' h3
                        rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                        cases parseClassExprListCore src len st3 hrel3.peekValid #[] with
                        | error _ => rfl
                        | ok qr =>
                          rcases qr with ⟨xs, ⟨st4, _, _⟩⟩
                          by_cases h2' : xs.length < 2 <;> simp [h2', stripNext]
                  · rename_i _ h'; rw [hp] at h'; cases h'
                rw [hEqF]
                have hlist := (ih (len - st3.pos) (by omega)).2 hrel3 #[] (Nat.le_refl _)
                rw [hdoc3] at hlist
                exact simStep_classExprNary hrel3 foldClassIntersect_eq hlist
            else if hkw : tok.kw = .kwObjectUnionOf then
              have htref := (tok_kw_eq_iff htwf .kwObjectUnionOf "ObjectUnionOf" rfl).mp
                (beq_iff_eq.mpr hkw)
              rw [htref] at href'
              refine simStep_after_peek href' ?_ (fun rem => ref_ce_union stF.docId rem stR)
              refine simStep_lparen_dep (errNoLParen := "expected '(' after ObjectUnionOf")
                hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
                (fun e hlp => ?_) (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
              · rw [parseClassExprCore.eq_def]; split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i tok' st1' h'
                  rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                  injection ht with ht'; subst ht'; subst hs
                  dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                  split
                  · rename_i _ h2; rw [hst2_next] at h2; cases h2
                  · rename_i _ st2' h2
                    rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                    split
                    · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                    · rename_i _ h3; rw [hlp] at h3; cases h3
                · rename_i _ h'; rw [hp] at h'; cases h'
              · have hlt3 := (expectLParen_pos_valid hrel2.peekValid hlp).1
                have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
                    match parseClassExprListCore src len st3 hrel3.peekValid #[] with
                    | .error e => .error e
                    | .ok (xs, ⟨st4, _, _⟩) =>
                      if xs.length < 2 then .error "ObjectUnionOf requires at least 2 arguments"
                      else .ok (foldClassUnite xs, st4) := by
                  rw [parseClassExprCore.eq_def]; split
                  · rename_i _ h'; rw [hp] at h'; cases h'
                  · rename_i tok' st1' h'
                    rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                    injection ht with ht'; subst ht'; subst hs
                    dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                    split
                    · rename_i _ h2; rw [hst2_next] at h2; cases h2
                    · rename_i _ st2' h2
                      rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                      split
                      · rename_i _ h3; rw [hlp] at h3; cases h3
                      · rename_i st3' h3
                        rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                        cases parseClassExprListCore src len st3 hrel3.peekValid #[] with
                        | error _ => rfl
                        | ok qr =>
                          rcases qr with ⟨xs, ⟨st4, _, _⟩⟩
                          by_cases h2' : xs.length < 2 <;> simp [h2', stripNext]
                  · rename_i _ h'; rw [hp] at h'; cases h'
                rw [hEqF]
                have hlist := (ih (len - st3.pos) (by omega)).2 hrel3 #[] (Nat.le_refl _)
                rw [hdoc3] at hlist
                exact simStep_classExprNary hrel3 foldClassUnite_eq hlist
            else if hkw : tok.kw = .kwObjectComplementOf then
              have htref := (tok_kw_eq_iff htwf .kwObjectComplementOf "ObjectComplementOf" rfl).mp
                (beq_iff_eq.mpr hkw)
              rw [htref] at href'
              refine simStep_after_peek href' ?_ (fun rem => ref_ce_comp stF.docId rem stR)
              refine simStep_lparen_dep (errNoLParen := "expected '(' after ObjectComplementOf")
                hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
                (fun e hlp => ?_) (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
              · rw [parseClassExprCore.eq_def]; split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i tok' st1' h'
                  rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                  injection ht with ht'; subst ht'; subst hs
                  dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                  split
                  · rename_i _ h2; rw [hst2_next] at h2; cases h2
                  · rename_i _ st2' h2
                    rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                    split
                    · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                    · rename_i _ h3; rw [hlp] at h3; cases h3
                · rename_i _ h'; rw [hp] at h'; cases h'
              · have hlt3 := (expectLParen_pos_valid hrel2.peekValid hlp).1
                have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
                    match stripNext (parseClassExprCore src len st3 hrel3.peekValid) with
                    | .error e => .error e
                    | .ok (c, st4) =>
                      match expectRParen src len st4 with
                      | .error e => .error e
                      | .ok ((), st5) => .ok (ClassExpr.complement c, st5) := by
                  rw [parseClassExprCore.eq_def]; split
                  · rename_i _ h'; rw [hp] at h'; cases h'
                  · rename_i tok' st1' h'
                    rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                    injection ht with ht'; subst ht'; subst hs
                    dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                    split
                    · rename_i _ h2; rw [hst2_next] at h2; cases h2
                    · rename_i _ st2' h2
                      rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                      split
                      · rename_i _ h3; rw [hlp] at h3; cases h3
                      · rename_i st3' h3
                        rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                        cases parseClassExprCore src len st3 hrel3.peekValid with
                        | error _ => rfl
                        | ok qr =>
                          rcases qr with ⟨c, ⟨st4, _, _⟩⟩; dsimp only; unfold stripNext; split
                          · rename_i e h; split at h
                            · rename_i e' hrp; simp only [hrp]; injection h with he; subst he; rfl
                            · cases h
                          · rename_i c' st5' h; split at h; · cases h
                            rename_i st5 hrp; simp only [hrp]; injection h with h'; cases h'; rfl
                  · rename_i _ h'; rw [hp] at h'; cases h'
                rw [hEqF]
                have hc := (ih (len - st3.pos) (by omega)).1 hrel3 (Nat.le_refl _)
                rw [hdoc3] at hc
                have hcomp := simStep_dep_bind
                  (resF := match stripNext (parseClassExprCore src len st3 hrel3.peekValid) with
                    | .error e => .error e
                    | .ok (c, st4) =>
                      match expectRParen src len st4 with
                      | .error e => .error e
                      | .ok ((), st5) => .ok (ClassExpr.complement c, st5))
                  (fR := fun c rem1 st1 => match rem1 with
                    | .rparen :: rem2 => .ok (ClassExpr.complement c, rem2, st1)
                    | t :: _ => .error s!"expected ')' after ObjectComplementOf, got {repr t}"
                    | [] => .error "unexpected end of input (expected ')' after ObjectComplementOf)")
                  hc (fun e h => by rw [h]) (fun c st4 cs4 stR4 h hrel4 hdoc4 => by
                    rw [h]
                    exact simStep_close_rparen_inline hrel4 hdoc4 (ClassExpr.complement c)
                      (fun t => s!"expected ')' after ObjectComplementOf, got {repr t}")
                      "unexpected end of input (expected ')' after ObjectComplementOf)"
                      (fun t h' => ne_iriExpansionError_of_prefix (p := "expected ')' after ObjectComplementOf, got ")
                        ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h'))
                      (ne_iriExpansionError_of_char0 (by decide)))
                refine simStep_congr_ref hcomp fun ts => ?_
                cases FunctionalSyntax.parseClassExpr stF.docId ts stR with
                | error _ => rfl
                | ok q => rcases q with ⟨_, _, _⟩; rfl
            else if hkw : tok.kw = .kwObjectOneOf then
              have htref := (tok_kw_eq_iff htwf .kwObjectOneOf "ObjectOneOf" rfl).mp
                (beq_iff_eq.mpr hkw)
              rw [htref] at href'
              refine simStep_after_peek href' ?_ (fun rem => ref_ce_oneOf stF.docId rem stR)
              refine simStep_lparen_dep (errNoLParen := "expected '(' after ObjectOneOf")
                hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
                (fun e hlp => ?_) (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
              · rw [parseClassExprCore.eq_def]; split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i tok' st1' h'
                  rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                  injection ht with ht'; subst ht'; subst hs
                  dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                  split
                  · rename_i _ h2; rw [hst2_next] at h2; cases h2
                  · rename_i _ st2' h2
                    rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                    split
                    · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                    · rename_i _ h3; rw [hlp] at h3; cases h3
                · rename_i _ h'; rw [hp] at h'; cases h'
              · have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
                    (parseAtLeastOne "ObjectOneOf" FunctionalSyntaxFast.parseIndividual src len
                      (fun _ _ _ hpk' h => parseIndividual_pos_valid hpk' h) st3 hrel3.peekValid >>=
                      fun (inds, st4) => .ok (.oneOf inds, st4)) := by
                  rw [parseClassExprCore.eq_def]; split
                  · rename_i _ h'; rw [hp] at h'; cases h'
                  · rename_i tok' st1' h'
                    rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                    injection ht with ht'; subst ht'; subst hs
                    dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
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
                        · rename_i inds st4 hm; (conv => rhs; rw [hm]); rfl
                  · rename_i _ h'; rw [hp] at h'; cases h'
                rw [hEqF]
                have h1 := parseAtLeastOne_sim (what := "ObjectOneOf")
                  (pF := FunctionalSyntaxFast.parseIndividual)
                  (hpF := fun _ _ _ hpk' h => parseIndividual_pos_valid hpk' h)
                  (pR := FunctionalSyntax.parseIndividual stF.docId)
                  (hdecR := fun _ _ _ _ _ => ref_parseIndividual_len_lt)
                  (fun st => by simp [FunctionalSyntax.parseIndividual, FunctionalSyntax.parseIRI, bind, Except.bind]
                                exact ne_iriExpansionError_of_char0 (by decide))
                  (fun r st => ⟨fun h => ne_iriExpansionError_of_prefix (p := "expected IRI, got ")
                      ⟨by decide, by decide⟩ (by simpa [FunctionalSyntax.parseIndividual, FunctionalSyntax.parseIRI, bind, Except.bind, toString, String.append_assoc] using h),
                    fun _ _ _ h => by simp [FunctionalSyntax.parseIndividual, FunctionalSyntax.parseIRI, bind, Except.bind] at h⟩)
                  (fun st' cs' stR' hrel' hdoc' => parseIndividual_sim_doc hrel' hdoc')
                  hrel3 hdoc3
                refine simStep_congr_ref (simStep_map ClassExpr.oneOf h1) fun ts => ?_
                simp only [bind, Except.bind]
                cases FunctionalSyntax.parseIndividual stF.docId ts stR with
                | error _ => rfl
                | ok q1 =>
                  rcases q1 with ⟨a1, rem1, st1'⟩; dsimp only
                  cases FunctionalSyntax.parseManyUntilRParen (FunctionalSyntax.parseIndividual stF.docId)
                    (fun _ _ _ _ _ => ref_parseIndividual_len_lt) [] rem1 st1' with
                  | error _ => rfl
                  | ok q2 => rcases q2 with ⟨_, _, _⟩; rfl
            else if hkw : tok.kw = .kwObjectSomeValuesFrom then
              have htref := (tok_kw_eq_iff htwf .kwObjectSomeValuesFrom "ObjectSomeValuesFrom" rfl).mp
                (beq_iff_eq.mpr hkw)
              rw [htref] at href'
              refine simStep_after_peek href' ?_ (fun rem => ref_ce_objSome stF.docId rem stR)
              refine simStep_lparen_dep (errNoLParen := "expected '(' after ObjectSomeValuesFrom")
                hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
                (fun e hlp => ?_) (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
              · rw [parseClassExprCore.eq_def]; split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i tok' st1' h'
                  rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                  injection ht with ht'; subst ht'; subst hs
                  dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                  split
                  · rename_i _ h2; rw [hst2_next] at h2; cases h2
                  · rename_i _ st2' h2
                    rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                    split
                    · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                    · rename_i _ h3; rw [hlp] at h3; cases h3
                · rename_i _ h'; rw [hp] at h'; cases h'
              · have hlt3 := (expectLParen_pos_valid hrel2.peekValid hlp).1
                have hstep := simStep_dep_bind
                  (resF := stripNext (parseClassExprCore src len stF hrel.peekValid))
                  (fR := fun p rem1 st1 =>
                    match FunctionalSyntax.parseClassExpr stF.docId rem1 st1 with
                    | .error e => .error e
                    | .ok (c, rem2, st2) =>
                      match rem2 with
                      | .rparen :: rem3 => .ok (ClassExpr.objectSome p c, rem3, st2)
                      | t :: _ => .error s!"expected ')' after ObjectSomeValuesFrom, got {repr t}"
                      | [] => .error "unexpected end of input (expected ')' after ObjectSomeValuesFrom)")
                  (parseObjProp_sim_doc hrel3 hdoc3) (fun e hr => ?_) (fun p st4 cs4 stR4 hr hrel4 hdoc4 => ?_)
                · refine simStep_congr_ref hstep fun ts => ?_
                  cases FunctionalSyntax.parseObjProp ts stR with
                  | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
                · rw [parseClassExprCore.eq_def]; split
                  · rename_i _ h'; rw [hp] at h'; cases h'
                  · rename_i tok' st1' h'
                    rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                    injection ht with ht'; subst ht'; subst hs
                    dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                    split
                    · rename_i _ h2; rw [hst2_next] at h2; cases h2
                    · rename_i _ st2' h2
                      rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                      split
                      · rename_i _ h3; rw [hlp] at h3; cases h3
                      · rename_i st3' h3
                        rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                        split
                        · rename_i e' h4; rw [hr] at h4; injection h4 with he; subst he; rfl
                        · rename_i _ _ h4; rw [hr] at h4; cases h4
                  · rename_i _ h'; rw [hp] at h'; cases h'
                · have hlt4 := (parseObjProp_pos_valid hrel3.peekValid hr).1
                  have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
                      match stripNext (parseClassExprCore src len st4 hrel4.peekValid) with
                      | .error e => .error e
                      | .ok (c, st5) =>
                        match expectRParen src len st5 with
                        | .error e => .error e
                        | .ok ((), st6) => .ok (ClassExpr.objectSome p c, st6) := by
                    rw [parseClassExprCore.eq_def]; split
                    · rename_i _ h'; rw [hp] at h'; cases h'
                    · rename_i tok' st1' h'
                      rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                      injection ht with ht'; subst ht'; subst hs
                      dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                      split
                      · rename_i _ h2; rw [hst2_next] at h2; cases h2
                      · rename_i _ st2' h2
                        rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                        split
                        · rename_i _ h3; rw [hlp] at h3; cases h3
                        · rename_i st3' h3
                          rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                          split
                          · rename_i _ h4; rw [hr] at h4; cases h4
                          · rename_i p' st4' h4
                            rw [hr] at h4; injection h4 with h4'; injection h4' with hp' hs4
                            subst hp'; subst hs4
                            cases parseClassExprCore src len st4 hrel4.peekValid with
                            | error _ => rfl
                            | ok qr =>
                              rcases qr with ⟨c, ⟨st5, _, _⟩⟩; dsimp only; unfold stripNext; split
                              · rename_i e h; split at h
                                · rename_i e' hrp; simp only [hrp]; injection h with he; subst he; rfl
                                · cases h
                              · rename_i c' st6' h; split at h; · cases h
                                rename_i st6 hrp; simp only [hrp]; injection h with h'; cases h'; rfl
                    · rename_i _ h'; rw [hp] at h'; cases h'
                  rw [hEqF]
                  have hc := (ih (len - st4.pos) (by omega)).1 hrel4 (Nat.le_refl _)
                  rw [hdoc4] at hc
                  have hinner := simStep_dep_bind
                    (resF := match stripNext (parseClassExprCore src len st4 hrel4.peekValid) with
                      | .error e => .error e
                      | .ok (c, st5) =>
                        match expectRParen src len st5 with
                        | .error e => .error e
                        | .ok ((), st6) => .ok (ClassExpr.objectSome p c, st6))
                    (fR := fun c rem2 st2 => match rem2 with
                      | .rparen :: rem3 => .ok (ClassExpr.objectSome p c, rem3, st2)
                      | t :: _ => .error s!"expected ')' after ObjectSomeValuesFrom, got {repr t}"
                      | [] => .error "unexpected end of input (expected ')' after ObjectSomeValuesFrom)")
                    hc (fun e h => by rw [h]) (fun c st5 cs5 stR5 h hrel5 hdoc5 => by
                      rw [h]
                      exact simStep_close_rparen_inline hrel5 hdoc5 (ClassExpr.objectSome p c)
                        (fun t => s!"expected ')' after ObjectSomeValuesFrom, got {repr t}")
                        "unexpected end of input (expected ')' after ObjectSomeValuesFrom)"
                        (fun t h' => ne_iriExpansionError_of_prefix (p := "expected ')' after ObjectSomeValuesFrom, got ")
                          ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h'))
                        (ne_iriExpansionError_of_char0 (by decide)))
                  refine simStep_congr_ref hinner fun ts => ?_
                  cases FunctionalSyntax.parseClassExpr stF.docId ts stR4 with
                  | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
            else if hkw : tok.kw = .kwObjectAllValuesFrom then
              have htref := (tok_kw_eq_iff htwf .kwObjectAllValuesFrom "ObjectAllValuesFrom" rfl).mp
                (beq_iff_eq.mpr hkw)
              rw [htref] at href'
              refine simStep_after_peek href' ?_ (fun rem => ref_ce_objAll stF.docId rem stR)
              refine simStep_lparen_dep (errNoLParen := "expected '(' after ObjectAllValuesFrom")
                hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
                (fun e hlp => ?_) (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
              · rw [parseClassExprCore.eq_def]; split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i tok' st1' h'
                  rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                  injection ht with ht'; subst ht'; subst hs
                  dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                  split
                  · rename_i _ h2; rw [hst2_next] at h2; cases h2
                  · rename_i _ st2' h2
                    rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                    split
                    · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                    · rename_i _ h3; rw [hlp] at h3; cases h3
                · rename_i _ h'; rw [hp] at h'; cases h'
              · have hlt3 := (expectLParen_pos_valid hrel2.peekValid hlp).1
                have hstep := simStep_dep_bind
                  (resF := stripNext (parseClassExprCore src len stF hrel.peekValid))
                  (fR := fun p rem1 st1 =>
                    match FunctionalSyntax.parseClassExpr stF.docId rem1 st1 with
                    | .error e => .error e
                    | .ok (c, rem2, st2) =>
                      match rem2 with
                      | .rparen :: rem3 => .ok (ClassExpr.objectAll p c, rem3, st2)
                      | t :: _ => .error s!"expected ')' after ObjectAllValuesFrom, got {repr t}"
                      | [] => .error "unexpected end of input (expected ')' after ObjectAllValuesFrom)")
                  (parseObjProp_sim_doc hrel3 hdoc3) (fun e hr => ?_) (fun p st4 cs4 stR4 hr hrel4 hdoc4 => ?_)
                · refine simStep_congr_ref hstep fun ts => ?_
                  cases FunctionalSyntax.parseObjProp ts stR with
                  | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
                · rw [parseClassExprCore.eq_def]; split
                  · rename_i _ h'; rw [hp] at h'; cases h'
                  · rename_i tok' st1' h'
                    rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                    injection ht with ht'; subst ht'; subst hs
                    dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                    split
                    · rename_i _ h2; rw [hst2_next] at h2; cases h2
                    · rename_i _ st2' h2
                      rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                      split
                      · rename_i _ h3; rw [hlp] at h3; cases h3
                      · rename_i st3' h3
                        rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                        split
                        · rename_i e' h4; rw [hr] at h4; injection h4 with he; subst he; rfl
                        · rename_i _ _ h4; rw [hr] at h4; cases h4
                  · rename_i _ h'; rw [hp] at h'; cases h'
                · have hlt4 := (parseObjProp_pos_valid hrel3.peekValid hr).1
                  have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
                      match stripNext (parseClassExprCore src len st4 hrel4.peekValid) with
                      | .error e => .error e
                      | .ok (c, st5) =>
                        match expectRParen src len st5 with
                        | .error e => .error e
                        | .ok ((), st6) => .ok (ClassExpr.objectAll p c, st6) := by
                    rw [parseClassExprCore.eq_def]; split
                    · rename_i _ h'; rw [hp] at h'; cases h'
                    · rename_i tok' st1' h'
                      rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                      injection ht with ht'; subst ht'; subst hs
                      dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                      split
                      · rename_i _ h2; rw [hst2_next] at h2; cases h2
                      · rename_i _ st2' h2
                        rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                        split
                        · rename_i _ h3; rw [hlp] at h3; cases h3
                        · rename_i st3' h3
                          rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                          split
                          · rename_i _ h4; rw [hr] at h4; cases h4
                          · rename_i p' st4' h4
                            rw [hr] at h4; injection h4 with h4'; injection h4' with hp' hs4
                            subst hp'; subst hs4
                            cases parseClassExprCore src len st4 hrel4.peekValid with
                            | error _ => rfl
                            | ok qr =>
                              rcases qr with ⟨c, ⟨st5, _, _⟩⟩; dsimp only; unfold stripNext; split
                              · rename_i e h; split at h
                                · rename_i e' hrp; simp only [hrp]; injection h with he; subst he; rfl
                                · cases h
                              · rename_i c' st6' h; split at h; · cases h
                                rename_i st6 hrp; simp only [hrp]; injection h with h'; cases h'; rfl
                    · rename_i _ h'; rw [hp] at h'; cases h'
                  rw [hEqF]
                  have hc := (ih (len - st4.pos) (by omega)).1 hrel4 (Nat.le_refl _)
                  rw [hdoc4] at hc
                  have hinner := simStep_dep_bind
                    (resF := match stripNext (parseClassExprCore src len st4 hrel4.peekValid) with
                      | .error e => .error e
                      | .ok (c, st5) =>
                        match expectRParen src len st5 with
                        | .error e => .error e
                        | .ok ((), st6) => .ok (ClassExpr.objectAll p c, st6))
                    (fR := fun c rem2 st2 => match rem2 with
                      | .rparen :: rem3 => .ok (ClassExpr.objectAll p c, rem3, st2)
                      | t :: _ => .error s!"expected ')' after ObjectAllValuesFrom, got {repr t}"
                      | [] => .error "unexpected end of input (expected ')' after ObjectAllValuesFrom)")
                    hc (fun e h => by rw [h]) (fun c st5 cs5 stR5 h hrel5 hdoc5 => by
                      rw [h]
                      exact simStep_close_rparen_inline hrel5 hdoc5 (ClassExpr.objectAll p c)
                        (fun t => s!"expected ')' after ObjectAllValuesFrom, got {repr t}")
                        "unexpected end of input (expected ')' after ObjectAllValuesFrom)"
                        (fun t h' => ne_iriExpansionError_of_prefix (p := "expected ')' after ObjectAllValuesFrom, got ")
                          ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h'))
                        (ne_iriExpansionError_of_char0 (by decide)))
                  refine simStep_congr_ref hinner fun ts => ?_
                  cases FunctionalSyntax.parseClassExpr stF.docId ts stR4 with
                  | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
            else if hkw : tok.kw = .kwObjectHasValue then
              have htref := (tok_kw_eq_iff htwf .kwObjectHasValue "ObjectHasValue" rfl).mp
                (beq_iff_eq.mpr hkw)
              rw [htref] at href'
              refine simStep_after_peek href' ?_ (fun rem => ref_ce_objVal stF.docId rem stR)
              refine simStep_lparen_dep (errNoLParen := "expected '(' after ObjectHasValue")
                hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
                (fun e hlp => ?_) (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
              · rw [parseClassExprCore.eq_def]; split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i tok' st1' h'
                  rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                  injection ht with ht'; subst ht'; subst hs
                  dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                  split
                  · rename_i _ h2; rw [hst2_next] at h2; cases h2
                  · rename_i _ st2' h2
                    rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                    split
                    · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                    · rename_i _ h3; rw [hlp] at h3; cases h3
                · rename_i _ h'; rw [hp] at h'; cases h'
              · have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
                    (FunctionalSyntaxFast.parseObjProp src len st3 >>= fun (p, st4) =>
                     FunctionalSyntaxFast.parseIndividual src len st4 >>= fun (a, st5) =>
                     expectRParen src len st5 >>= fun ((), st6) => .ok (.objectValue p a, st6)) := by
                  rw [parseClassExprCore.eq_def]; split
                  · rename_i _ h'; rw [hp] at h'; cases h'
                  · rename_i tok' st1' h'
                    rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                    injection ht with ht'; subst ht'; subst hs
                    dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                    split
                    · rename_i _ h2; rw [hst2_next] at h2; cases h2
                    · rename_i _ st2' h2
                      rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                      split
                      · rename_i _ h3; rw [hlp] at h3; cases h3
                      · rename_i st3' h3
                        rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                        split
                        · rename_i e hr; (conv => rhs; rw [hr]); rfl
                        · rename_i p st4 hr; (conv => rhs; rw [hr]); simp only [bind, Except.bind]
                          split
                          · rename_i e ha; (conv => rhs; rw [ha]); rfl
                          · rename_i a st5 ha; (conv => rhs; rw [ha]); dsimp only
                            split
                            · rename_i e hrp; (conv => rhs; rw [hrp]); rfl
                            · rename_i st6 hrp; (conv => rhs; rw [hrp]); simp [stripNext]
                  · rename_i _ h'; rw [hp] at h'; cases h'
                rw [hEqF]
                have hchain := simStep_bind (parseObjProp_sim_doc hrel3 hdoc3) fun p st4 cs4 stR4 hrel4 hdoc4 =>
                  simStep_bind (parseIndividual_sim_doc hrel4 hdoc4) fun a st5 cs5 stR5 hrel5 hdoc5 =>
                    simStep_congr_fast
                      (resF2 := expectRParen src len st5 >>= fun ((), st6) => .ok (ClassExpr.objectValue p a, st6))
                      (simStep_close_rparen_inline hrel5 hdoc5 (ClassExpr.objectValue p a)
                        (fun t => s!"expected ')' after ObjectHasValue, got {repr t}")
                        "unexpected end of input (expected ')' after ObjectHasValue)"
                        (fun t h' => ne_iriExpansionError_of_prefix (p := "expected ')' after ObjectHasValue, got ")
                          ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h'))
                        (ne_iriExpansionError_of_char0 (by decide)))
                      (by simp only [bind, Except.bind]; cases expectRParen src len st5 with | error _ => rfl | ok q => rcases q with ⟨⟨⟩, _⟩; rfl)
                refine simStep_congr_ref hchain fun ts => ?_
                simp only [bind, Except.bind]
                cases FunctionalSyntax.parseObjProp ts stR with
                | error _ => rfl
                | ok q1 =>
                  rcases q1 with ⟨p, rem1, st1'⟩; dsimp only
                  cases FunctionalSyntax.parseIndividual stF.docId rem1 st1' with
                  | error _ => rfl | ok q2 => rcases q2 with ⟨a, rem2, st2'⟩; rfl
            else if hkw : tok.kw = .kwObjectHasSelf then
              have htref := (tok_kw_eq_iff htwf .kwObjectHasSelf "ObjectHasSelf" rfl).mp
                (beq_iff_eq.mpr hkw)
              rw [htref] at href'
              refine simStep_after_peek href' ?_ (fun rem => ref_ce_objSelf stF.docId rem stR)
              refine simStep_lparen_dep (errNoLParen := "expected '(' after ObjectHasSelf")
                hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
                (fun e hlp => ?_) (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
              · rw [parseClassExprCore.eq_def]; split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i tok' st1' h'
                  rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                  injection ht with ht'; subst ht'; subst hs
                  dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                  split
                  · rename_i _ h2; rw [hst2_next] at h2; cases h2
                  · rename_i _ st2' h2
                    rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                    split
                    · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                    · rename_i _ h3; rw [hlp] at h3; cases h3
                · rename_i _ h'; rw [hp] at h'; cases h'
              · have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
                    (FunctionalSyntaxFast.parseObjProp src len st3 >>= fun (p, st4) =>
                     expectRParen src len st4 >>= fun ((), st5) => .ok (.objectSelf p, st5)) := by
                  rw [parseClassExprCore.eq_def]; split
                  · rename_i _ h'; rw [hp] at h'; cases h'
                  · rename_i tok' st1' h'
                    rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                    injection ht with ht'; subst ht'; subst hs
                    dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                    split
                    · rename_i _ h2; rw [hst2_next] at h2; cases h2
                    · rename_i _ st2' h2
                      rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                      split
                      · rename_i _ h3; rw [hlp] at h3; cases h3
                      · rename_i st3' h3
                        rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                        split
                        · rename_i e hr; (conv => rhs; rw [hr]); rfl
                        · rename_i p st4 hr; (conv => rhs; rw [hr]); simp only [bind, Except.bind]
                          split
                          · rename_i e hrp; (conv => rhs; rw [hrp]); rfl
                          · rename_i st5 hrp; (conv => rhs; rw [hrp]); simp [stripNext]
                  · rename_i _ h'; rw [hp] at h'; cases h'
                rw [hEqF]
                have hchain := simStep_bind (parseObjProp_sim_doc hrel3 hdoc3) fun p st4 cs4 stR4 hrel4 hdoc4 =>
                  simStep_congr_fast
                    (resF2 := expectRParen src len st4 >>= fun ((), st5) => .ok (ClassExpr.objectSelf p, st5))
                    (simStep_close_rparen_inline hrel4 hdoc4 (ClassExpr.objectSelf p)
                      (fun t => s!"expected ')' after ObjectHasSelf, got {repr t}")
                      "unexpected end of input (expected ')' after ObjectHasSelf)"
                      (fun t h' => ne_iriExpansionError_of_prefix (p := "expected ')' after ObjectHasSelf, got ")
                        ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h'))
                      (ne_iriExpansionError_of_char0 (by decide)))
                    (by simp only [bind, Except.bind]; cases expectRParen src len st4 with | error _ => rfl | ok q => rcases q with ⟨⟨⟩, _⟩; rfl)
                refine simStep_congr_ref hchain fun ts => ?_
                simp only [bind, Except.bind]
                cases FunctionalSyntax.parseObjProp ts stR with
                | error _ => rfl | ok q1 => rcases q1 with ⟨p, rem1, st1'⟩; rfl
            else if hkw : tok.kw = .kwObjectMinCardinality ∨ tok.kw = .kwObjectMaxCardinality ∨
                tok.kw = .kwObjectExactCardinality then
              let kwStr := if tok.kw = .kwObjectMinCardinality then "ObjectMinCardinality"
                else if tok.kw = .kwObjectMaxCardinality then "ObjectMaxCardinality"
                else "ObjectExactCardinality"
              let mk : Nat → ObjectProperty → ClassExpr → ClassExpr :=
                if tok.kw = .kwObjectMinCardinality then ClassExpr.objectMin
                else if tok.kw = .kwObjectMaxCardinality then ClassExpr.objectMax
                else ClassExpr.objectExact
              have hspec : (tok.kw = .kwObjectMinCardinality ∧ kwStr = "ObjectMinCardinality" ∧ mk = ClassExpr.objectMin) ∨
                  (tok.kw = .kwObjectMaxCardinality ∧ kwStr = "ObjectMaxCardinality" ∧ mk = ClassExpr.objectMax) ∨
                  (tok.kw = .kwObjectExactCardinality ∧ kwStr = "ObjectExactCardinality" ∧ mk = ClassExpr.objectExact) := by
                rcases hkw with h | h | h
                · exact Or.inl ⟨h, by simp [kwStr, h], by simp [mk, h]⟩
                · exact Or.inr (Or.inl ⟨h, by simp [kwStr, h], by simp [mk, h]⟩)
                · exact Or.inr (Or.inr ⟨h, by simp [kwStr, h], by simp [mk, h]⟩)
              have htref : tokToRef src tok = .keyword kwStr := by
                rcases hspec with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h2]
                · exact (tok_kw_eq_iff htwf .kwObjectMinCardinality _ rfl).mp (beq_iff_eq.mpr h1)
                · exact (tok_kw_eq_iff htwf .kwObjectMaxCardinality _ rfl).mp (beq_iff_eq.mpr h1)
                · exact (tok_kw_eq_iff htwf .kwObjectExactCardinality _ rfl).mp (beq_iff_eq.mpr h1)
              have hkw_ref : (kwStr = "ObjectMinCardinality" ∧ mk = ClassExpr.objectMin) ∨
                  (kwStr = "ObjectMaxCardinality" ∧ mk = ClassExpr.objectMax) ∨
                  (kwStr = "ObjectExactCardinality" ∧ mk = ClassExpr.objectExact) := by
                rcases hspec with ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩
                · exact Or.inl ⟨h2, h3⟩
                · exact Or.inr (Or.inl ⟨h2, h3⟩)
                · exact Or.inr (Or.inr ⟨h2, h3⟩)
              rw [htref] at href'
              refine simStep_after_peek href' ?_ (fun rem => ref_ce_objCard stF.docId kwStr mk hkw_ref rem stR)
              have hne_err : s!"expected '( <nonNegativeInteger>' after {kwStr}" ≠ iriExpansionError :=
                ne_iriExpansionError_of_prefix (p := "expected '( <nonNegativeInteger>' after ") ⟨by decide, by decide⟩
              refine simStep_lparen_nat_dep (errMsg := s!"expected '( <nonNegativeInteger>' after {kwStr}")
                hrel2 hdoc2 hne_err (fun e hlp => ?_) (fun st3 e hlp hnat => ?_)
                (fun st3 k st4 cs4 hlp hnat hrel4 hdoc4 => ?_)
              · rcases hspec with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
                all_goals
                  rw [parseClassExprCore.eq_def]; split
                  · rename_i _ h'; rw [hp] at h'; cases h'
                  · rename_i tok' st1' h'
                    rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                    injection ht with ht'; subst ht'; subst hs
                    dsimp only; rw [hk_kw]; dsimp only; rw [h1]; dsimp only
                    split
                    · rename_i _ h2; rw [hst2_next] at h2; cases h2
                    · rename_i _ st2' h2
                      rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                      split
                      · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                      · rename_i _ h3; rw [hlp] at h3; cases h3
                  · rename_i _ h'; rw [hp] at h'; cases h'
              · rcases hspec with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
                all_goals
                  rw [parseClassExprCore.eq_def]; split
                  · rename_i _ h'; rw [hp] at h'; cases h'
                  · rename_i tok' st1' h'
                    rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                    injection ht with ht'; subst ht'; subst hs
                    dsimp only; rw [hk_kw]; dsimp only; rw [h1]; dsimp only
                    split
                    · rename_i _ h2; rw [hst2_next] at h2; cases h2
                    · rename_i _ st2' h2
                      rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                      split
                      · rename_i _ h3; rw [hlp] at h3; cases h3
                      · rename_i st3' h3
                        rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                        split
                        · rename_i e' h4; rw [hnat] at h4; injection h4 with he; subst he; rfl
                        · rename_i _ _ h4; rw [hnat] at h4; cases h4
                  · rename_i _ h'; rw [hp] at h'; cases h'
              · have hlt3 := (expectLParen_pos_valid hrel2.peekValid hlp).1
                have hlt4 := (parseNat_pos_valid (expectLParen_pos_valid hrel2.peekValid hlp).2 hnat).1
                have hstep := simStep_dep_bind
                  (resF := stripNext (parseClassExprCore src len stF hrel.peekValid))
                  (fR := fun p rem1 st1 =>
                    match rem1 with
                    | .rparen :: rem2 => .ok (mk k p (.named thing), rem2, st1)
                    | _ =>
                      match FunctionalSyntax.parseClassExpr stF.docId rem1 st1 with
                      | .error e => .error e
                      | .ok (c, rem2, st2) =>
                        match rem2 with
                        | .rparen :: rem3 => .ok (mk k p c, rem3, st2)
                        | t :: _ => .error s!"expected ')' after {kwStr}, got {repr t}"
                        | [] => .error s!"unexpected end of input (expected ')' after {kwStr})")
                  (parseObjProp_sim_doc hrel4 hdoc4) (fun e hr => ?_) (fun p st5 cs5 stR5 hr hrel5 hdoc5 => ?_)
                · refine simStep_congr_ref hstep fun ts => ?_
                  cases FunctionalSyntax.parseObjProp ts stR with
                  | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
                · rcases hspec with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
                  all_goals
                    rw [parseClassExprCore.eq_def]; split
                    · rename_i _ h'; rw [hp] at h'; cases h'
                    · rename_i tok' st1' h'
                      rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                      injection ht with ht'; subst ht'; subst hs
                      dsimp only; rw [hk_kw]; dsimp only; rw [h1]; dsimp only
                      split
                      · rename_i _ h2; rw [hst2_next] at h2; cases h2
                      · rename_i _ st2' h2
                        rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                        split
                        · rename_i _ h3; rw [hlp] at h3; cases h3
                        · rename_i st3' h3
                          rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                          split
                          · rename_i _ h4; rw [hnat] at h4; cases h4
                          · rename_i k' st4' h4
                            rw [hnat] at h4; injection h4 with h4'; injection h4' with hk' hs4
                            subst hk'; subst hs4
                            split
                            · rename_i e' h5; rw [hr] at h5; injection h5 with he; subst he; rfl
                            · rename_i _ _ h5; rw [hr] at h5; cases h5
                    · rename_i _ h'; rw [hp] at h'; cases h'
                · have hlt5 := (parseObjProp_pos_valid hrel4.peekValid hr).1
                  have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
                      optFillerStep src len st5 hrel5.peekValid (mk k p (.named thing)) (mk k p)
                        (fun st6 hpk6 => stripNext (parseClassExprCore src len st6 hpk6)) := by
                    rcases hspec with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
                    all_goals
                      rw [h3]; rw [parseClassExprCore.eq_def]; split
                      · rename_i _ h'; rw [hp] at h'; cases h'
                      · rename_i tok' st1' h'
                        rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                        injection ht with ht'; subst ht'; subst hs
                        dsimp only; rw [hk_kw]; dsimp only; rw [h1]; dsimp only
                        split
                        · rename_i _ h2; rw [hst2_next] at h2; cases h2
                        · rename_i _ st2' h2
                          rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                          split
                          · rename_i _ h3'; rw [hlp] at h3'; cases h3'
                          · rename_i st3' h3'
                            rw [hlp] at h3'; injection h3' with h3''; injection h3'' with _ hs3; subst hs3
                            split
                            · rename_i _ h4; rw [hnat] at h4; cases h4
                            · rename_i k' st4' h4
                              rw [hnat] at h4; injection h4 with h4'; injection h4' with hk' hs4
                              subst hk'; subst hs4
                              split
                              · rename_i _ h5; rw [hr] at h5; cases h5
                              · rename_i p' st5' h5
                                rw [hr] at h5; injection h5 with h5'; injection h5' with hp' hs5
                                subst hp'; subst hs5
                                split
                                · rename_i e h6
                                  rw [optFillerStep_err h6]; rfl
                                · rename_i ptok st6 h6
                                  rw [optFillerStep_some h6]
                                  by_cases hrp : (ptok.kind == .rparen) = true
                                  · simp [hrp, stripNext]
                                  · simp only [Bool.eq_false_iff.mpr hrp, Bool.false_eq_true, ↓reduceIte]
                                    cases parseClassExprCore src len st6 (peek_pos_valid hrel5.peekValid h6).2.1 with
                                    | error _ => rfl
                                    | ok qr =>
                                      rcases qr with ⟨c, ⟨st7, _, _⟩⟩; dsimp only; unfold stripNext; split
                                      · rename_i e h; split at h
                                        · rename_i e' hrp'; simp only [hrp']; injection h with he; subst he; rfl
                                        · cases h
                                      · rename_i c' st8' h; split at h; · cases h
                                        rename_i st8 hrp'; simp only [hrp']; injection h with h'; cases h'; rfl
                                · rename_i st6 h6
                                  rw [optFillerStep_none h6]; rfl
                      · rename_i _ h'; rw [hp] at h'; cases h'
                  rw [hEqF]
                  refine simStep_congr_ref
                    (simStep_opt_filler_rparen hrel5 hdoc5 (mk k p (.named thing)) (mk k p)
                      (pF := fun st6 hpk6 => stripNext (parseClassExprCore src len st6 hpk6))
                      (pR := FunctionalSyntax.parseClassExpr stF.docId)
                      (fun _ st6 hp6 hrel6 hdoc6 => by
                        have hpeq6 := peek_pos_eq hp6
                        have hc := (ih (len - st6.pos) (by omega)).1 hrel6 (Nat.le_refl _)
                        rw [hdoc6] at hc; exact hc)
                      ⟨by unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]
                          simp [FunctionalSyntax.parseIRI]; exact ne_iriExpansionError_of_char0 (by decide),
                       fun _ _ _ h => by
                         unfold FunctionalSyntax.parseClassExpr at h; rw [FunctionalSyntax.parseClassExprCore.eq_def] at h
                         simp [FunctionalSyntax.parseIRI] at h⟩
                      (fun t => s!"expected ')' after {kwStr}, got {repr t}")
                      s!"unexpected end of input (expected ')' after {kwStr})"
                      (fun t h' => ne_iriExpansionError_of_prefix (p := "expected ')' after ")
                        ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h'))
                      (fun h => ne_iriExpansionError_of_prefix (p := "unexpected end of input (expected ')' after ")
                        ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h)))
                    fun ts => by
                      cases ts with
                      | nil =>
                        dsimp only
                        cases FunctionalSyntax.parseClassExpr stF.docId [] stR5 with
                        | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
                      | cons t r =>
                        cases t with
                        | rparen => rfl
                        | _ =>
                          dsimp only
                          cases FunctionalSyntax.parseClassExpr stF.docId (_ :: r) stR5 with
                          | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
            else if hkw : tok.kw = .kwDataSomeValuesFrom ∨ tok.kw = .kwDataAllValuesFrom then
              let kwStr := if tok.kw = .kwDataSomeValuesFrom then "DataSomeValuesFrom" else "DataAllValuesFrom"
              let mk : IRI → DataRange → ClassExpr :=
                if tok.kw = .kwDataSomeValuesFrom then ClassExpr.dataSome else ClassExpr.dataAll
              have hspec : (tok.kw = .kwDataSomeValuesFrom ∧ kwStr = "DataSomeValuesFrom" ∧ mk = ClassExpr.dataSome) ∨
                  (tok.kw = .kwDataAllValuesFrom ∧ kwStr = "DataAllValuesFrom" ∧ mk = ClassExpr.dataAll) := by
                rcases hkw with h | h
                · exact Or.inl ⟨h, by simp [kwStr, h], by simp [mk, h]⟩
                · exact Or.inr ⟨h, by simp [kwStr, h], by simp [mk, h]⟩
              have htref : tokToRef src tok = .keyword kwStr := by
                rcases hspec with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h2]
                · exact (tok_kw_eq_iff htwf .kwDataSomeValuesFrom _ rfl).mp (beq_iff_eq.mpr h1)
                · exact (tok_kw_eq_iff htwf .kwDataAllValuesFrom _ rfl).mp (beq_iff_eq.mpr h1)
              have hkw_ref : (kwStr = "DataSomeValuesFrom" ∧ mk = ClassExpr.dataSome) ∨
                  (kwStr = "DataAllValuesFrom" ∧ mk = ClassExpr.dataAll) := by
                rcases hspec with ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩
                · exact Or.inl ⟨h2, h3⟩
                · exact Or.inr ⟨h2, h3⟩
              rw [htref] at href'
              refine simStep_after_peek href' ?_ (fun rem => ref_ce_dataQuant stF.docId kwStr mk hkw_ref rem stR)
              have hne_lp : s!"expected '(' after {kwStr}" ≠ iriExpansionError :=
                ne_iriExpansionError_of_prefix (p := "expected '(' after ") ⟨by decide, by decide⟩
              refine simStep_lparen_dep (errNoLParen := s!"expected '(' after {kwStr}")
                hrel2 hdoc2 hne_lp (fun e hlp => ?_) (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
              · rcases hspec with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
                all_goals
                  rw [parseClassExprCore.eq_def]; split
                  · rename_i _ h'; rw [hp] at h'; cases h'
                  · rename_i tok' st1' h'
                    rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                    injection ht with ht'; subst ht'; subst hs
                    dsimp only; rw [hk_kw]; dsimp only; rw [h1]; dsimp only
                    split
                    · rename_i _ h2; rw [hst2_next] at h2; cases h2
                    · rename_i _ st2' h2
                      rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                      split
                      · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                      · rename_i _ h3; rw [hlp] at h3; cases h3
                  · rename_i _ h'; rw [hp] at h'; cases h'
              · have hstep := simStep_dep_bind
                  (resF := stripNext (parseClassExprCore src len stF hrel.peekValid))
                  (fR := fun dp rem1 st1 =>
                    match FunctionalSyntax.parseDataRange rem1 st1 with
                    | .error e => .error e
                    | .ok (d, rem2, st2) =>
                      match rem2 with
                      | .rparen :: rem3 => .ok (mk dp d, rem3, st2)
                      | t :: _ => .error s!"expected ')' after {kwStr}, got {repr t}"
                      | [] => .error s!"unexpected end of input (expected ')' after {kwStr})")
                  (parseIRI_sim_doc hrel3 hdoc3) (fun e hdp => ?_) (fun dp st4 cs4 stR4 hdp hrel4 hdoc4 => ?_)
                · refine simStep_congr_ref hstep fun ts => ?_
                  cases FunctionalSyntax.parseIRI ts stR with
                  | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
                · rcases hspec with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
                  all_goals
                    rw [parseClassExprCore.eq_def]; split
                    · rename_i _ h'; rw [hp] at h'; cases h'
                    · rename_i tok' st1' h'
                      rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                      injection ht with ht'; subst ht'; subst hs
                      dsimp only; rw [hk_kw]; dsimp only; rw [h1]; dsimp only
                      split
                      · rename_i _ h2; rw [hst2_next] at h2; cases h2
                      · rename_i _ st2' h2
                        rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                        split
                        · rename_i _ h3; rw [hlp] at h3; cases h3
                        · rename_i st3' h3
                          rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                          split
                          · rename_i e' h4; rw [hdp] at h4; injection h4 with he; subst he; rfl
                          · rename_i _ _ h4; rw [hdp] at h4; cases h4
                    · rename_i _ h'; rw [hp] at h'; cases h'
                · have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
                      (FunctionalSyntaxFast.parseDataRange src len st4 hrel4.peekValid >>= fun (d, st5) =>
                       expectRParen src len st5 >>= fun ((), st6) => .ok (mk dp d, st6)) := by
                    rcases hspec with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
                    all_goals
                      rw [h3]; rw [parseClassExprCore.eq_def]; split
                      · rename_i _ h'; rw [hp] at h'; cases h'
                      · rename_i tok' st1' h'
                        rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                        injection ht with ht'; subst ht'; subst hs
                        dsimp only; rw [hk_kw]; dsimp only; rw [h1]; dsimp only
                        split
                        · rename_i _ h2; rw [hst2_next] at h2; cases h2
                        · rename_i _ st2' h2
                          rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                          split
                          · rename_i _ h3'; rw [hlp] at h3'; cases h3'
                          · rename_i st3' h3'
                            rw [hlp] at h3'; injection h3' with h3''; injection h3'' with _ hs3; subst hs3
                            split
                            · rename_i _ h4; rw [hdp] at h4; cases h4
                            · rename_i dp' st4' h4
                              rw [hdp] at h4; injection h4 with h4'; injection h4' with hdp' hs4
                              subst hdp'; subst hs4
                              split
                              · rename_i e hd; (conv => rhs; rw [hd]); rfl
                              · rename_i d st5 hd; (conv => rhs; rw [hd]); simp only [bind, Except.bind]
                                split
                                · rename_i e hrp; (conv => rhs; rw [hrp]); rfl
                                · rename_i st6 hrp; (conv => rhs; rw [hrp]); simp [stripNext]
                      · rename_i _ h'; rw [hp] at h'; cases h'
                  rw [hEqF]
                  have hchain := simStep_bind (parseDataRange_sim hrel4 hdoc4) fun d st5 cs5 stR5 hrel5 hdoc5 =>
                    simStep_congr_fast
                      (resF2 := expectRParen src len st5 >>= fun ((), st6) => .ok (mk dp d, st6))
                      (simStep_close_rparen_inline hrel5 hdoc5 (mk dp d)
                        (fun t => s!"expected ')' after {kwStr}, got {repr t}")
                        s!"unexpected end of input (expected ')' after {kwStr})"
                        (fun t h' => ne_iriExpansionError_of_prefix (p := "expected ')' after ")
                          ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h'))
                        (fun h => ne_iriExpansionError_of_prefix (p := "unexpected end of input (expected ')' after ")
                          ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h)))
                      (by simp only [bind, Except.bind]; cases expectRParen src len st5 with | error _ => rfl | ok q => rcases q with ⟨⟨⟩, _⟩; rfl)
                  refine simStep_congr_ref hchain fun ts => ?_
                  simp only [bind, Except.bind]
                  cases FunctionalSyntax.parseDataRange ts stR4 with
                  | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
            else if hkw : tok.kw = .kwDataHasValue then
              have htref := (tok_kw_eq_iff htwf .kwDataHasValue "DataHasValue" rfl).mp
                (beq_iff_eq.mpr hkw)
              rw [htref] at href'
              refine simStep_after_peek href' ?_ (fun rem => ref_ce_dataVal stF.docId rem stR)
              refine simStep_lparen_dep (errNoLParen := "expected '(' after DataHasValue")
                hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
                (fun e hlp => ?_) (fun st3 cs3 hlp hrel3 hdoc3 => ?_)
              · rw [parseClassExprCore.eq_def]; split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i tok' st1' h'
                  rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                  injection ht with ht'; subst ht'; subst hs
                  dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                  split
                  · rename_i _ h2; rw [hst2_next] at h2; cases h2
                  · rename_i _ st2' h2
                    rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                    split
                    · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                    · rename_i _ h3; rw [hlp] at h3; cases h3
                · rename_i _ h'; rw [hp] at h'; cases h'
              · have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
                    (FunctionalSyntaxFast.parseIRI src len st3 >>= fun (dp, st4) =>
                     FunctionalSyntaxFast.parseLiteral src len st4 >>= fun (l, st5) =>
                     expectRParen src len st5 >>= fun ((), st6) => .ok (.dataValue dp l, st6)) := by
                  rw [parseClassExprCore.eq_def]; split
                  · rename_i _ h'; rw [hp] at h'; cases h'
                  · rename_i tok' st1' h'
                    rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                    injection ht with ht'; subst ht'; subst hs
                    dsimp only; rw [hk_kw]; dsimp only; rw [hkw]; dsimp only
                    split
                    · rename_i _ h2; rw [hst2_next] at h2; cases h2
                    · rename_i _ st2' h2
                      rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                      split
                      · rename_i _ h3; rw [hlp] at h3; cases h3
                      · rename_i st3' h3
                        rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                        split
                        · rename_i e hdp; (conv => rhs; rw [hdp]); rfl
                        · rename_i dp st4 hdp; (conv => rhs; rw [hdp]); simp only [bind, Except.bind]
                          split
                          · rename_i e hl; (conv => rhs; rw [hl]); rfl
                          · rename_i l st5 hl; (conv => rhs; rw [hl]); dsimp only
                            split
                            · rename_i e hrp; (conv => rhs; rw [hrp]); rfl
                            · rename_i st6 hrp; (conv => rhs; rw [hrp]); simp [stripNext]
                  · rename_i _ h'; rw [hp] at h'; cases h'
                rw [hEqF]
                have hchain := simStep_bind (parseIRI_sim_doc hrel3 hdoc3) fun dp st4 cs4 stR4 hrel4 hdoc4 =>
                  simStep_bind (parseLiteral_sim_doc hrel4 hdoc4) fun l st5 cs5 stR5 hrel5 hdoc5 =>
                    simStep_congr_fast
                      (resF2 := expectRParen src len st5 >>= fun ((), st6) => .ok (ClassExpr.dataValue dp l, st6))
                      (simStep_close_rparen_inline hrel5 hdoc5 (ClassExpr.dataValue dp l)
                        (fun t => s!"expected ')' after DataHasValue, got {repr t}")
                        "unexpected end of input (expected ')' after DataHasValue)"
                        (fun t h' => ne_iriExpansionError_of_prefix (p := "expected ')' after DataHasValue, got ")
                          ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h'))
                        (ne_iriExpansionError_of_char0 (by decide)))
                      (by simp only [bind, Except.bind]; cases expectRParen src len st5 with | error _ => rfl | ok q => rcases q with ⟨⟨⟩, _⟩; rfl)
                refine simStep_congr_ref hchain fun ts => ?_
                simp only [bind, Except.bind]
                cases FunctionalSyntax.parseIRI ts stR with
                | error _ => rfl
                | ok q1 =>
                  rcases q1 with ⟨dp, rem1, st1'⟩; dsimp only
                  cases FunctionalSyntax.parseLiteral rem1 st1' with
                  | error _ => rfl | ok q2 => rcases q2 with ⟨l, rem2, st2'⟩; rfl
            else if hkw : tok.kw = .kwDataMinCardinality ∨ tok.kw = .kwDataMaxCardinality ∨
                tok.kw = .kwDataExactCardinality then
              let kwStr := if tok.kw = .kwDataMinCardinality then "DataMinCardinality"
                else if tok.kw = .kwDataMaxCardinality then "DataMaxCardinality"
                else "DataExactCardinality"
              let mk : Nat → IRI → DataRange → ClassExpr :=
                if tok.kw = .kwDataMinCardinality then ClassExpr.dataMin
                else if tok.kw = .kwDataMaxCardinality then ClassExpr.dataMax
                else ClassExpr.dataExact
              have hspec : (tok.kw = .kwDataMinCardinality ∧ kwStr = "DataMinCardinality" ∧ mk = ClassExpr.dataMin) ∨
                  (tok.kw = .kwDataMaxCardinality ∧ kwStr = "DataMaxCardinality" ∧ mk = ClassExpr.dataMax) ∨
                  (tok.kw = .kwDataExactCardinality ∧ kwStr = "DataExactCardinality" ∧ mk = ClassExpr.dataExact) := by
                rcases hkw with h | h | h
                · exact Or.inl ⟨h, by simp [kwStr, h], by simp [mk, h]⟩
                · exact Or.inr (Or.inl ⟨h, by simp [kwStr, h], by simp [mk, h]⟩)
                · exact Or.inr (Or.inr ⟨h, by simp [kwStr, h], by simp [mk, h]⟩)
              have htref : tokToRef src tok = .keyword kwStr := by
                rcases hspec with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h2]
                · exact (tok_kw_eq_iff htwf .kwDataMinCardinality _ rfl).mp (beq_iff_eq.mpr h1)
                · exact (tok_kw_eq_iff htwf .kwDataMaxCardinality _ rfl).mp (beq_iff_eq.mpr h1)
                · exact (tok_kw_eq_iff htwf .kwDataExactCardinality _ rfl).mp (beq_iff_eq.mpr h1)
              have hkw_ref : (kwStr = "DataMinCardinality" ∧ mk = ClassExpr.dataMin) ∨
                  (kwStr = "DataMaxCardinality" ∧ mk = ClassExpr.dataMax) ∨
                  (kwStr = "DataExactCardinality" ∧ mk = ClassExpr.dataExact) := by
                rcases hspec with ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩
                · exact Or.inl ⟨h2, h3⟩
                · exact Or.inr (Or.inl ⟨h2, h3⟩)
                · exact Or.inr (Or.inr ⟨h2, h3⟩)
              rw [htref] at href'
              refine simStep_after_peek href' ?_ (fun rem => ref_ce_dataCard stF.docId kwStr mk hkw_ref rem stR)
              have hne_err : s!"expected '( <nonNegativeInteger>' after {kwStr}" ≠ iriExpansionError :=
                ne_iriExpansionError_of_prefix (p := "expected '( <nonNegativeInteger>' after ") ⟨by decide, by decide⟩
              refine simStep_lparen_nat_dep (errMsg := s!"expected '( <nonNegativeInteger>' after {kwStr}")
                hrel2 hdoc2 hne_err (fun e hlp => ?_) (fun st3 e hlp hnat => ?_)
                (fun st3 k st4 cs4 hlp hnat hrel4 hdoc4 => ?_)
              · rcases hspec with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
                all_goals
                  rw [parseClassExprCore.eq_def]; split
                  · rename_i _ h'; rw [hp] at h'; cases h'
                  · rename_i tok' st1' h'
                    rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                    injection ht with ht'; subst ht'; subst hs
                    dsimp only; rw [hk_kw]; dsimp only; rw [h1]; dsimp only
                    split
                    · rename_i _ h2; rw [hst2_next] at h2; cases h2
                    · rename_i _ st2' h2
                      rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                      split
                      · rename_i e' h3; rw [hlp] at h3; injection h3 with he; subst he; rfl
                      · rename_i _ h3; rw [hlp] at h3; cases h3
                  · rename_i _ h'; rw [hp] at h'; cases h'
              · rcases hspec with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
                all_goals
                  rw [parseClassExprCore.eq_def]; split
                  · rename_i _ h'; rw [hp] at h'; cases h'
                  · rename_i tok' st1' h'
                    rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                    injection ht with ht'; subst ht'; subst hs
                    dsimp only; rw [hk_kw]; dsimp only; rw [h1]; dsimp only
                    split
                    · rename_i _ h2; rw [hst2_next] at h2; cases h2
                    · rename_i _ st2' h2
                      rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                      split
                      · rename_i _ h3; rw [hlp] at h3; cases h3
                      · rename_i st3' h3
                        rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                        split
                        · rename_i e' h4; rw [hnat] at h4; injection h4 with he; subst he; rfl
                        · rename_i _ _ h4; rw [hnat] at h4; cases h4
                  · rename_i _ h'; rw [hp] at h'; cases h'
              · have hstep := simStep_dep_bind
                  (resF := stripNext (parseClassExprCore src len stF hrel.peekValid))
                  (fR := fun dp rem1 st1 =>
                    match rem1 with
                    | .rparen :: rem2 => .ok (mk k dp (.datatype literalDatatype), rem2, st1)
                    | _ =>
                      match FunctionalSyntax.parseDataRange rem1 st1 with
                      | .error e => .error e
                      | .ok (d, rem2, st2) =>
                        match rem2 with
                        | .rparen :: rem3 => .ok (mk k dp d, rem3, st2)
                        | t :: _ => .error s!"expected ')' after {kwStr}, got {repr t}"
                        | [] => .error s!"unexpected end of input (expected ')' after {kwStr})")
                  (parseIRI_sim_doc hrel4 hdoc4) (fun e hdp => ?_) (fun dp st5 cs5 stR5 hdp hrel5 hdoc5 => ?_)
                · refine simStep_congr_ref hstep fun ts => ?_
                  cases FunctionalSyntax.parseIRI ts stR with
                  | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
                · rcases hspec with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
                  all_goals
                    rw [parseClassExprCore.eq_def]; split
                    · rename_i _ h'; rw [hp] at h'; cases h'
                    · rename_i tok' st1' h'
                      rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                      injection ht with ht'; subst ht'; subst hs
                      dsimp only; rw [hk_kw]; dsimp only; rw [h1]; dsimp only
                      split
                      · rename_i _ h2; rw [hst2_next] at h2; cases h2
                      · rename_i _ st2' h2
                        rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                        split
                        · rename_i _ h3; rw [hlp] at h3; cases h3
                        · rename_i st3' h3
                          rw [hlp] at h3; injection h3 with h3'; injection h3' with _ hs3; subst hs3
                          split
                          · rename_i _ h4; rw [hnat] at h4; cases h4
                          · rename_i k' st4' h4
                            rw [hnat] at h4; injection h4 with h4'; injection h4' with hk' hs4
                            subst hk'; subst hs4
                            split
                            · rename_i e' h5; rw [hdp] at h5; injection h5 with he; subst he; rfl
                            · rename_i _ _ h5; rw [hdp] at h5; cases h5
                    · rename_i _ h'; rw [hp] at h'; cases h'
                · have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
                      optFillerStep src len st5 hrel5.peekValid (mk k dp (.datatype literalDatatype)) (mk k dp)
                        (fun st6 hpk6 => FunctionalSyntaxFast.parseDataRange src len st6 hpk6) := by
                    rcases hspec with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
                    all_goals
                      rw [h3]; rw [parseClassExprCore.eq_def]; split
                      · rename_i _ h'; rw [hp] at h'; cases h'
                      · rename_i tok' st1' h'
                        rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                        injection ht with ht'; subst ht'; subst hs
                        dsimp only; rw [hk_kw]; dsimp only; rw [h1]; dsimp only
                        split
                        · rename_i _ h2; rw [hst2_next] at h2; cases h2
                        · rename_i _ st2' h2
                          rw [hst2_next] at h2; injection h2 with h2'; injection h2' with _ hs2; subst hs2
                          split
                          · rename_i _ h3'; rw [hlp] at h3'; cases h3'
                          · rename_i st3' h3'
                            rw [hlp] at h3'; injection h3' with h3''; injection h3'' with _ hs3; subst hs3
                            split
                            · rename_i _ h4; rw [hnat] at h4; cases h4
                            · rename_i k' st4' h4
                              rw [hnat] at h4; injection h4 with h4'; injection h4' with hk' hs4
                              subst hk'; subst hs4
                              split
                              · rename_i _ h5; rw [hdp] at h5; cases h5
                              · rename_i dp' st5' h5
                                rw [hdp] at h5; injection h5 with h5'; injection h5' with hdp' hs5
                                subst hdp'; subst hs5
                                split
                                · rename_i e h6
                                  rw [optFillerStep_err h6]; rfl
                                · rename_i ptok st6 h6
                                  rw [optFillerStep_some h6]
                                  by_cases hrp : (ptok.kind == .rparen) = true
                                  · simp [hrp, stripNext]
                                  · simp only [Bool.eq_false_iff.mpr hrp, Bool.false_eq_true, ↓reduceIte]
                                    split
                                    · rename_i e hd; (conv => rhs; rw [hd]); rfl
                                    · rename_i d st7 hd; (conv => rhs; rw [hd]); dsimp only
                                      split
                                      · rename_i e hrp'; (conv => rhs; rw [hrp']); rfl
                                      · rename_i st8 hrp'; (conv => rhs; rw [hrp']); simp [stripNext]
                                · rename_i st6 h6
                                  rw [optFillerStep_none h6]; rfl
                      · rename_i _ h'; rw [hp] at h'; cases h'
                  rw [hEqF]
                  refine simStep_congr_ref
                    (simStep_opt_filler_rparen hrel5 hdoc5 (mk k dp (.datatype literalDatatype)) (mk k dp)
                      (pF := fun st6 hpk6 => FunctionalSyntaxFast.parseDataRange src len st6 hpk6)
                      (pR := FunctionalSyntax.parseDataRange)
                      (fun _ st6 _ hrel6 hdoc6 => parseDataRange_sim hrel6 hdoc6)
                      ⟨by unfold FunctionalSyntax.parseDataRange; rw [FunctionalSyntax.parseDataRangeCore.eq_def]
                          simp [FunctionalSyntax.parseIRI]; exact ne_iriExpansionError_of_char0 (by decide),
                       fun _ _ _ h => by
                         unfold FunctionalSyntax.parseDataRange at h; rw [FunctionalSyntax.parseDataRangeCore.eq_def] at h
                         simp [FunctionalSyntax.parseIRI] at h⟩
                      (fun t => s!"expected ')' after {kwStr}, got {repr t}")
                      s!"unexpected end of input (expected ')' after {kwStr})"
                      (fun t h' => ne_iriExpansionError_of_prefix (p := "expected ')' after ")
                        ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h'))
                      (fun h => ne_iriExpansionError_of_prefix (p := "unexpected end of input (expected ')' after ")
                        ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h)))
                    fun ts => by
                      cases ts with
                      | nil =>
                        dsimp only
                        cases FunctionalSyntax.parseDataRange [] stR5 with
                        | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
                      | cons t r =>
                        cases t with
                        | rparen => rfl
                        | _ =>
                          dsimp only
                          cases FunctionalSyntax.parseDataRange (_ :: r) stR5 with
                          | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
            else
              -- Non-ClassExpr keyword: both fast and ref fail with non-budget error
              have hnot_ce : ∀ k, tokToRef src tok = .keyword k → isClassExprKw k = false := by
                intro k htr
                have hks := tok_kw_eq_of_ref htwf htr
                have htag : tok.kw = stringToKwTag k := (stringToKwTag_kwTagToString tok.kw k hks).symm
                unfold isClassExprKw
                split
                all_goals
                  first
                  | rfl
                  | (simp [stringToKwTag] at htag; exfalso; simp [htag] at *)
              have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
                  .error s!"expected class expression, got {tokRepr src tok}" := by
                rw [parseClassExprCore.eq_def]; split
                · rename_i _ h'; rw [hp] at h'; cases h'
                · rename_i tok' st1' h'
                  rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                  injection ht with ht'; subst ht'; subst hs
                  dsimp only; rw [hk_kw]; dsimp only
                  split
                  all_goals first
                    | (simp [stripNext]; done)
                    | (rename_i heq; exfalso; simp [heq] at *)
                · rename_i _ h'; rw [hp] at h'; cases h'
              rw [hEqF]
              refine simStep_after_peek_err href fun rem => ?_
              rw [ref_ce_other stF.docId stR (fun k _ h => hnot_ce k (by injection h))]
              have ht_kw : ∃ k, tokToRef src tok = .keyword k :=
                ⟨rawExtract src tok.start tok.stop, by unfold tokToRef; rw [hk_kw]⟩
              obtain ⟨k, hk_eq⟩ := ht_kw
              rw [hk_eq]
              exact ⟨_, rfl, ne_iriExpansionError_of_prefix (p := "expected IRI, got ") ⟨by decide, by decide⟩⟩
          else
            -- Non-IRI, non-keyword token: both fast and ref fail with non-budget error
            have hnot_ce : ∀ k, tokToRef src tok ≠ .keyword k := fun k h =>
              hk_kw (tokKind_of_tokToRef htwf h)
            have hEqF : stripNext (parseClassExprCore src len stF hrel.peekValid) =
                .error s!"expected class expression, got {tokRepr src tok}" := by
              rw [parseClassExprCore.eq_def]; split
              · rename_i _ h'; rw [hp] at h'; cases h'
              · rename_i tok' st1' h'
                rw [hp] at h'; injection h' with h''; injection h'' with ht hs
                injection ht with ht'; subst ht'; subst hs
                dsimp only
                split
                · rename_i h; exact False.elim (hk_iri (Or.inl h))
                · rename_i h; exact False.elim (hk_iri (Or.inr (Or.inl h)))
                · rename_i h; exact False.elim (hk_iri (Or.inr (Or.inr h)))
                · rename_i h; exact False.elim (hk_kw h)
                · rfl
              · rename_i _ h'; rw [hp] at h'; cases h'
            rw [hEqF]
            refine simStep_after_peek_err href fun rem => ?_
            rw [ref_ce_other stF.docId stR (fun k _ h => False.elim (hnot_ce k (by injection h)))]
            cases htr : tokToRef src tok with
            | fullIRI _ => exact False.elim (hk_iri (Or.inl (tokKind_of_tokToRef htwf htr)))
            | abbrevIRI _ _ => exact False.elim (hk_iri (Or.inr (Or.inl (tokKind_of_tokToRef htwf htr))))
            | prefixName _ => exact False.elim (hk_iri (Or.inr (Or.inr (tokKind_of_tokToRef htwf htr))))
            | _ => exact ⟨_, rfl, ne_iriExpansionError_of_prefix (p := "expected IRI, got ") ⟨by decide, by decide⟩⟩
    refine ⟨hcore, ?_⟩
    intro stF cs stR hrel acc hle
    have ⟨hp_ok, _⟩ := peek_rel hrel
    cases hp : peek src len stF with
    | error e =>
      have hEqF : stripNext (parseClassExprListCore src len stF hrel.peekValid acc) = .error e := by
        rw [parseClassExprListCore.eq_def]; split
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
        have hEqF : stripNext (parseClassExprListCore src len stF hrel.peekValid acc) =
            .error "unexpected end of Functional Syntax input" := by
          rw [parseClassExprListCore.eq_def]; split
          · rename_i _ h'; rw [hp] at h'; cases h'
          · rename_i _ _ h'; rw [hp] at h'; cases h'
          · rfl
        rw [hEqF]
        have hr_nil : refClassExprsLoop stF.docId acc.toList.reverse [] stR =
            .error "unexpected end of Functional Syntax input (expected IRI)" := by
          rw [refClassExprsLoop_other _ _ [] stR (by simp)]
          unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]; rfl
        exact simStep_of_peek_none_error hrel hp hr_nil (ne_iriExpansionError_of_char0 (by decide))
      | some tok =>
        obtain ⟨hpk1, restCs, href, _, htwf⟩ := hp_some tok rfl
        by_cases hrp : (tok.kind == .rparen) = true
        · have htref : tokToRef src tok = .rparen := by unfold tokToRef; rw [tokKind_eq_of_beq hrp]
          obtain ⟨restCs', href', _, hrel2⟩ := consumePeeked_rel hrel1 hpk1
          rw [htref] at href'
          have hEqF : stripNext (parseClassExprListCore src len stF hrel.peekValid acc) =
              .ok (acc.toList, { st1 with pos := tok.nextPos, peeked := none }) := by
            rw [parseClassExprListCore.eq_def]; split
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
            rw [refClassExprsLoop_rparen]; simp
        · have hrpf : (tok.kind == .rparen) = false := Bool.eq_false_iff.mpr hrp
          have hnrp : tokToRef src tok ≠ .rparen := fun h =>
            hrp (by rw [tokKind_of_tokToRef htwf h]; rfl)
          have hEqF : stripNext (parseClassExprListCore src len stF hrel.peekValid acc) =
              match parseClassExprCore src len st1 hrel1.peekValid with
              | .error e => .error e
              | .ok (c, ⟨st2, _, hpk2⟩) =>
                stripNext (parseClassExprListCore src len st2 hpk2 (acc.push c)) := by
            rw [parseClassExprListCore.eq_def]; split
            · rename_i _ h'; rw [hp] at h'; cases h'
            · rename_i tok' st1' h'
              rw [hp] at h'; injection h' with h''; injection h'' with ht hs
              injection ht with ht'; subst ht'; subst hs
              simp only [hrpf, Bool.false_eq_true, ↓reduceIte]
              cases hc : parseClassExprCore src len st1 hrel1.peekValid with
              | error _ => rfl
              | ok qr =>
                rcases qr with ⟨c, ⟨st2, hlt2, hpk2⟩⟩; dsimp only
                cases parseClassExprListCore src len st2 hpk2 (acc.push c) with
                | error _ => rfl
                | ok qr2 => rcases qr2 with ⟨cs', ⟨st3, _, _⟩⟩; rfl
            · rename_i _ h'; rw [hp] at h'; cases h'
          have hstep1 : SimStep src len stF.docId cs stR
              (stripNext (parseClassExprCore src len st1 hrel1.peekValid))
              (fun ts => FunctionalSyntax.parseClassExpr stF.docId ts stR) := by
            have h := hcore hrel1 (by omega)
            rw [hdoc1] at h; exact h
          have hbind := simStep_dep_bind
            (resF := stripNext (parseClassExprListCore src len stF hrel.peekValid acc))
            hstep1
            (fun e hc => by rw [hEqF, stripNext_is_error hc])
            (fun c st2 cs2 stR2 hc hrel2 hdoc2 => by
              obtain ⟨hlt2, hpk2, hc'⟩ := stripNext_is_ok hc
              rw [hEqF, hc']
              have hrec := (ih (len - st2.pos) (by omega)).2 hrel2 (acc.push c) (Nat.le_refl _)
              rw [hdoc2] at hrec
              have hacc : (acc.push c).toList.reverse = c :: acc.toList.reverse := by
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
              rw [refClassExprsLoop_other _ _ (tokToRef src tok :: r0) stR (fun _ h => hnrp (by injection h))]
              cases hce : FunctionalSyntax.parseClassExpr stF.docId (tokToRef src tok :: r0) stR with
              | error _ => simp [hce] at hr
              | ok q => rcases q with ⟨_, _, _⟩; simpa [hce] using hr
          · cases ts with
            | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href] at hnone; cases hnone
            | cons t0 r0 =>
              obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
              rw [href] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
              subst ht
              dsimp only
              rw [refClassExprsLoop_other _ _ (tokToRef src tok :: r0) stR (fun _ h => hnrp (by injection h))]
              have hb2 := hbind.2 (tokToRef src tok :: r0) htok
              cases hce : FunctionalSyntax.parseClassExpr stF.docId (tokToRef src tok :: r0) stR with
              | error _ => simpa [hce] using hb2
              | ok q => rcases q with ⟨_, _, _⟩; simpa [hce] using hb2

theorem parseClassExpr_sim {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (FunctionalSyntaxFast.parseClassExpr src len stF hrel.peekValid)
      (fun ts => FunctionalSyntax.parseClassExpr docId ts stR) := by
  have h := (parseClassExpr_mutual_sim (len - stF.pos)).1 hrel (Nat.le_refl _)
  rw [hdoc] at h
  refine simStep_congr_fast h ?_
  unfold FunctionalSyntaxFast.parseClassExpr stripNext
  cases parseClassExprCore src len stF hrel.peekValid with
  | error _ => rfl
  | ok pr => rcases pr with ⟨_, ⟨_, _, _⟩⟩; rfl

theorem parseClassExprListCore_sim {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (stripNext (parseClassExprListCore src len stF hrel.peekValid #[]))
      (fun ts => refClassExprsLoop docId [] ts stR) := by
  have h := (parseClassExpr_mutual_sim (len - stF.pos)).2 hrel #[] (Nat.le_refl _)
  rw [hdoc] at h; simpa using h

theorem refClassExprsLoop_eq_parseManyUntilRParen (docId : String) :
    ∀ {n : Nat} (acc : List ClassExpr) (ts : List Token) (st : ExpandState),
      ts.length ≤ n →
      refClassExprsLoop docId acc ts st =
        FunctionalSyntax.parseManyUntilRParen (FunctionalSyntax.parseClassExpr docId)
          (fun _ _ _ _ _ => ref_parseClassExpr_len_lt) acc ts st := by
  intro n; induction n with
  | zero =>
    intro acc ts st hle
    cases ts with
    | nil =>
      rw [refClassExprsLoop_other docId acc [] st (by simp),
          FunctionalSyntax.parseManyUntilRParen.eq_def]
      dsimp only
      cases hc : FunctionalSyntax.parseClassExpr docId [] st with
      | error _ => rfl
      | ok q => rcases q with ⟨_, _, _⟩; have := ref_parseClassExpr_len_lt hc; simp at this
    | cons _ _ => simp at hle
  | succ n ih =>
    intro acc ts st hle
    cases ts with
    | nil =>
      rw [refClassExprsLoop_other docId acc [] st (by simp),
          FunctionalSyntax.parseManyUntilRParen.eq_def]
      dsimp only
      cases hc : FunctionalSyntax.parseClassExpr docId [] st with
      | error _ => rfl
      | ok q => rcases q with ⟨_, _, _⟩; have := ref_parseClassExpr_len_lt hc; simp at this
    | cons t r =>
      cases t with
      | rparen => rw [refClassExprsLoop_rparen, FunctionalSyntax.parseManyUntilRParen.eq_def]
      | _ =>
        rw [refClassExprsLoop_other docId acc (_ :: r) st (by simp),
            FunctionalSyntax.parseManyUntilRParen.eq_def]
        dsimp only
        cases hc : FunctionalSyntax.parseClassExpr docId (_ :: r) st with
        | error _ => rfl
        | ok q =>
          rcases q with ⟨c, rem, st1⟩
          have hlt := ref_parseClassExpr_len_lt hc
          exact ih (c :: acc) rem st1 (by omega)

theorem parseClassExprList_atLeastTwo_sim {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId)
    (ctx errMsg : String)
    (hctx_ne : ctx ++ " requires at least 2 arguments" ≠ iriExpansionError) :
    SimStep src len docId cs stR
      (match parseClassExprListCore src len stF hrel.peekValid #[] with
       | .error e => .error e
       | .ok (xs, ⟨st4, _, _⟩) =>
         if xs.length < 2 then .error errMsg else .ok (xs, st4))
      (fun ts => FunctionalSyntax.parseAtLeastTwo ctx (FunctionalSyntax.parseClassExpr docId)
        (fun _ _ _ _ _ => ref_parseClassExpr_len_lt) ts stR) := by
  have hnary := simStep_classExprNary (β := List ClassExpr) hrel
    (foldF := id) (foldR := fun c1 c2 xs => c1 :: c2 :: xs) (fun _ _ _ => rfl) (errMsg := errMsg)
    (parseClassExprListCore_sim hrel hdoc)
  have hrpR : ∀ r st, FunctionalSyntax.parseClassExpr docId (.rparen :: r) st ≠ .error iriExpansionError ∧
      ∀ c rem st', FunctionalSyntax.parseClassExpr docId (.rparen :: r) st ≠ .ok (c, rem, st') := fun r st => by
    unfold FunctionalSyntax.parseClassExpr; rw [FunctionalSyntax.parseClassExprCore.eq_def]
    simp only [FunctionalSyntax.parseIRI]
    exact ⟨fun h => ne_iriExpansionError_of_prefix (p := "expected IRI, got ") ⟨by decide, by decide⟩
             (by simpa [toString, String.append_assoc] using h),
           fun _ _ _ h => by cases h⟩
  refine simStep_swap_ref hnary ?_ ?_
  · intro ts v rem st'
    unfold FunctionalSyntax.parseAtLeastTwo
    cases ts with
    | nil =>
      simp only [bind, Except.bind]
      cases hc1 : FunctionalSyntax.parseClassExpr docId [] stR with
      | error _ => simp
      | ok q => rcases q with ⟨_, _, _⟩; have := ref_parseClassExpr_len_lt hc1; simp at this
    | cons t r =>
      cases t with
      | rparen =>
        cases hc1 : FunctionalSyntax.parseClassExpr docId (.rparen :: r) stR with
        | error _ => simp
        | ok q => rcases q with ⟨c, rm, s⟩; exact False.elim ((hrpR r stR).2 c rm s hc1)
      | _ =>
        simp only [bind, Except.bind]
        cases FunctionalSyntax.parseClassExpr docId (_ :: r) stR with
        | error _ => simp
        | ok q1 =>
          rcases q1 with ⟨c1, rem1, st1⟩; dsimp only
          cases rem1 with
          | nil =>
            cases hc2 : FunctionalSyntax.parseClassExpr docId [] st1 with
            | error _ => simp
            | ok q => rcases q with ⟨_, _, _⟩; have := ref_parseClassExpr_len_lt hc2; simp at this
          | cons t1 r1 =>
            cases t1 with
            | rparen =>
              cases hc2 : FunctionalSyntax.parseClassExpr docId (.rparen :: r1) st1 with
              | error _ => simp
              | ok q => rcases q with ⟨c, rm, s⟩; exact False.elim ((hrpR r1 st1).2 c rm s hc2)
            | _ =>
              cases FunctionalSyntax.parseClassExpr docId (_ :: r1) st1 with
              | error _ => simp
              | ok q2 =>
                rcases q2 with ⟨c2, rem2, st2⟩; dsimp only
                rw [refClassExprsLoop_eq_parseManyUntilRParen docId [] rem2 st2 (Nat.le_refl _)]
                cases FunctionalSyntax.parseManyUntilRParen (FunctionalSyntax.parseClassExpr docId)
                  (fun _ _ _ _ _ => ref_parseClassExpr_len_lt) [] rem2 st2 <;> simp
  · intro ts e2 herr
    unfold FunctionalSyntax.parseAtLeastTwo at herr
    cases ts with
    | nil =>
      simp only [bind, Except.bind] at herr
      cases hc1 : FunctionalSyntax.parseClassExpr docId [] stR with
      | error e => rw [hc1] at herr; injection herr with he; subst he; exact ⟨e, rfl, id⟩
      | ok q => rcases q with ⟨_, _, _⟩; have := ref_parseClassExpr_len_lt hc1; simp at this
    | cons t r =>
      cases t with
      | rparen =>
        injection herr with he; subst he
        cases hc1 : FunctionalSyntax.parseClassExpr docId (.rparen :: r) stR with
        | error e => exact ⟨e, rfl, fun h => False.elim (hctx_ne (by simpa [toString] using h))⟩
        | ok q => rcases q with ⟨c, rm, s⟩; exact False.elim ((hrpR r stR).2 c rm s hc1)
      | _ =>
        simp only [bind, Except.bind] at herr
        cases hc1 : FunctionalSyntax.parseClassExpr docId (_ :: r) stR with
        | error e => rw [hc1] at herr; injection herr with he; subst he; exact ⟨e, rfl, id⟩
        | ok q1 =>
          rcases q1 with ⟨c1, rem1, st1⟩; rw [hc1] at herr; dsimp only at herr ⊢
          cases rem1 with
          | nil =>
            cases hc2 : FunctionalSyntax.parseClassExpr docId [] st1 with
            | error e => rw [hc2] at herr; injection herr with he; subst he; exact ⟨e, rfl, id⟩
            | ok q => rcases q with ⟨_, _, _⟩; have := ref_parseClassExpr_len_lt hc2; simp at this
          | cons t1 r1 =>
            cases t1 with
            | rparen =>
              injection herr with he; subst he
              cases hc2 : FunctionalSyntax.parseClassExpr docId (.rparen :: r1) st1 with
              | error e => exact ⟨e, rfl, fun h => False.elim (hctx_ne (by simpa [toString] using h))⟩
              | ok q => rcases q with ⟨c, rm, s⟩; exact False.elim ((hrpR r1 st1).2 c rm s hc2)
            | _ =>
              cases hc2 : FunctionalSyntax.parseClassExpr docId (_ :: r1) st1 with
              | error e => rw [hc2] at herr; injection herr with he; subst he; exact ⟨e, rfl, id⟩
              | ok q2 =>
                rcases q2 with ⟨c2, rem2, st2⟩; rw [hc2] at herr; dsimp only at herr ⊢
                rw [refClassExprsLoop_eq_parseManyUntilRParen docId [] rem2 st2 (Nat.le_refl _)]
                cases hl : FunctionalSyntax.parseManyUntilRParen (FunctionalSyntax.parseClassExpr docId)
                  (fun _ _ _ _ _ => ref_parseClassExpr_len_lt) [] rem2 st2 with
                | error e => rw [hl] at herr; injection herr with he; subst he; exact ⟨e, rfl, id⟩
                | ok q3 => rw [hl] at herr; cases herr

/-! ### 4. Annotation Subject/Value, Entity Declaration, and SWRL Simulation -/

open Sabrina.OWL2.FunctionalSyntax (AnnotationSubject AnnotationValue EntityKind EntityDecl entityKindOfKeyword)

theorem parseSWRLIArg_pos_valid {src : String} {len : Nat} {st st' : ParseState} {a : SWRL.IArg}
    (hpk : PeekValid len st) (h : FunctionalSyntaxFast.parseSWRLIArg src len st = .ok (a, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold FunctionalSyntaxFast.parseSWRLIArg at h
  obtain ⟨⟨isVar, st1⟩, hpk1', h⟩ := except_bind_ok h
  have ⟨heq1, hpk1⟩ : st1.pos = st.pos ∧ PeekValid len st1 := by
    unfold peekIsKwTag at hpk1'
    cases hp : peek src len st with
    | error _ => simp [hp] at hpk1'
    | ok p =>
      rcases p with ⟨opt, stp⟩; simp only [hp] at hpk1'
      have ⟨heq, hpk', _⟩ := peek_pos_valid hpk hp
      cases opt <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hpk1'; rcases hpk1' with ⟨_, rfl⟩; exact ⟨heq, hpk'⟩)
  dsimp only at h; split at h
  · obtain ⟨⟨_, st2⟩, hn, h⟩ := except_bind_ok h; have ⟨hlt2, hpk2⟩ := nextTok_pos_valid hpk1 hn
    obtain ⟨⟨_, st3⟩, hlp, h⟩ := except_bind_ok h; have ⟨hlt3, hpk3⟩ := expectLParen_pos_valid hpk2 hlp
    obtain ⟨⟨_, st4⟩, hi, h⟩ := except_bind_ok h; have ⟨hlt4, hpk4⟩ := parseIRI_pos_valid hpk3 hi
    obtain ⟨⟨_, st5⟩, hrp, h⟩ := except_bind_ok h; have ⟨hlt5, hpk5⟩ := expectRParen_pos_valid hpk4 hrp
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk5⟩
  · obtain ⟨⟨_, st2⟩, hi, h⟩ := except_bind_ok h; have ⟨hlt2, hpk2⟩ := parseIndividual_pos_valid hpk1 hi
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩

theorem parseSWRLDArg_pos_valid {src : String} {len : Nat} {st st' : ParseState} {a : SWRL.DArg}
    (hpk : PeekValid len st) (h : FunctionalSyntaxFast.parseSWRLDArg src len st = .ok (a, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold FunctionalSyntaxFast.parseSWRLDArg at h
  obtain ⟨⟨isVar, st1⟩, hpk1', h⟩ := except_bind_ok h
  have ⟨heq1, hpk1⟩ : st1.pos = st.pos ∧ PeekValid len st1 := by
    unfold peekIsKwTag at hpk1'
    cases hp : peek src len st with
    | error _ => simp [hp] at hpk1'
    | ok p =>
      rcases p with ⟨opt, stp⟩; simp only [hp] at hpk1'
      have ⟨heq, hpk', _⟩ := peek_pos_valid hpk hp
      cases opt <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hpk1'; rcases hpk1' with ⟨_, rfl⟩; exact ⟨heq, hpk'⟩)
  dsimp only at h; split at h
  · obtain ⟨⟨_, st2⟩, hn, h⟩ := except_bind_ok h; have ⟨hlt2, hpk2⟩ := nextTok_pos_valid hpk1 hn
    obtain ⟨⟨_, st3⟩, hlp, h⟩ := except_bind_ok h; have ⟨hlt3, hpk3⟩ := expectLParen_pos_valid hpk2 hlp
    obtain ⟨⟨_, st4⟩, hi, h⟩ := except_bind_ok h; have ⟨hlt4, hpk4⟩ := parseIRI_pos_valid hpk3 hi
    obtain ⟨⟨_, st5⟩, hrp, h⟩ := except_bind_ok h; have ⟨hlt5, hpk5⟩ := expectRParen_pos_valid hpk4 hrp
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk5⟩
  · obtain ⟨⟨_, st2⟩, hl, h⟩ := except_bind_ok h; have ⟨hlt2, hpk2⟩ := parseLiteral_pos_valid hpk1 hl
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩

theorem simStep_swap_fast {α : Type} {src : String} {len : Nat} {docId : String}
    {cs : List Char} {stR : ExpandState}
    {resF1 resF2 : Except String (α × ParseState)}
    {resR : List Token → Except String (α × List Token × ExpandState)}
    (h : SimStep src len docId cs stR resF1 resR)
    (hok : ∀ v st', resF2 = .ok (v, st') ↔ resF1 = .ok (v, st'))
    (herr : ∀ e1, resF1 = .error e1 → ∃ e2, resF2 = .error e2 ∧
      (e1 = iriExpansionError → e2 = iriExpansionError)) :
    SimStep src len docId cs stR resF2 resR := by
  refine ⟨fun v st' hf => h.1 v st' ((hok v st').mp hf), fun ts htok => ?_⟩
  have ⟨h1, h2⟩ := h.2 ts htok
  refine ⟨fun v remTs stR' hr => ?_, fun eR hr => ?_⟩
  · obtain ⟨stF', remCs, hf1, hrel', hrem', hdoc'⟩ := h1 v remTs stR' hr
    exact ⟨stF', remCs, (hok v stF').mpr hf1, hrel', hrem', hdoc'⟩
  · obtain ⟨eF1, hf1, himp1⟩ := h2 eR hr
    obtain ⟨eF2, hf2, himp2⟩ := herr eF1 hf1
    exact ⟨eF2, hf2, fun he => himp2 (himp1 he)⟩

theorem parseAnnotationSubject_sim {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (FunctionalSyntaxFast.parseAnnotationSubject src len stF)
      (fun ts => FunctionalSyntax.parseAnnotationSubject docId ts stR) := by
  let mapInd : Individual → AnnotationSubject
    | .named v => .iri v
    | .anonymous d l => .anonymous d l
  have hm := simStep_map mapInd (parseIndividual_sim_doc hrel hdoc)
  refine simStep_swap_fast (simStep_congr_ref hm fun ts => ?_) ?_ ?_
  · unfold FunctionalSyntax.parseAnnotationSubject FunctionalSyntax.parseIndividual
    cases ts with
    | nil => simp only [bind, Except.bind, FunctionalSyntax.parseIRI]
    | cons t r =>
      cases t with
      | nodeID lid => rfl
      | _ =>
        simp only [bind, Except.bind]
        cases FunctionalSyntax.parseIRI (_ :: r) stR with
        | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
  · intro v st'
    unfold FunctionalSyntaxFast.parseAnnotationSubject FunctionalSyntaxFast.parseIndividual
    simp only [bind, Except.bind, pure, Except.pure]
    cases nextTok src len stF with
    | error _ => simp
    | ok pr =>
      rcases pr with ⟨tok, st1⟩; dsimp only
      cases tok.kind with
      | iri => cases internSlice tok src len st1 with | error _ => simp | ok q => rcases q with ⟨_, _⟩; simp [mapInd]
      | abbrevIRI => cases expandIRITok tok src len st1 with | error _ => simp | ok q => rcases q with ⟨_, _⟩; simp [mapInd]
      | prefixName => cases expandIRITok tok src len st1 with | error _ => simp | ok q => rcases q with ⟨_, _⟩; simp [mapInd]
      | nodeID => simp [mapInd]
      | _ => simp
  · intro e1 he1
    unfold FunctionalSyntaxFast.parseAnnotationSubject
    unfold FunctionalSyntaxFast.parseIndividual at he1
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at he1 ⊢
    cases hn : nextTok src len stF with
    | error e => rw [hn] at he1; injection he1 with he; subst he; exact ⟨e, rfl, id⟩
    | ok pr =>
      rcases pr with ⟨tok, st1⟩; rw [hn] at he1; dsimp only at he1 ⊢
      cases hk : tok.kind with
      | iri =>
        rw [hk] at he1; dsimp only at he1
        cases hi : internSlice tok src len st1 with
        | error e => rw [hi] at he1; injection he1 with he; subst he; exact ⟨e, rfl, id⟩
        | ok q => rw [hi] at he1; cases he1
      | abbrevIRI =>
        rw [hk] at he1; dsimp only at he1
        cases hi : expandIRITok tok src len st1 with
        | error e => rw [hi] at he1; injection he1 with he; subst he; exact ⟨e, rfl, id⟩
        | ok q => rw [hi] at he1; cases he1
      | prefixName =>
        rw [hk] at he1; dsimp only at he1
        cases hi : expandIRITok tok src len st1 with
        | error e => rw [hi] at he1; injection he1 with he; subst he; exact ⟨e, rfl, id⟩
        | ok q => rw [hi] at he1; cases he1
      | nodeID => rw [hk] at he1; cases he1
      | _ =>
        rw [hk] at he1; injection he1 with he; subst he
        exact ⟨_, rfl, fun h => False.elim (ne_iriExpansionError_of_prefix
          (p := "expected individual, got ") ⟨by decide, by decide⟩
          (by simpa [toString, String.append_assoc] using h))⟩

theorem parseAnnotationValue_sim {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (FunctionalSyntaxFast.parseAnnotationValue src len stF)
      (fun ts => FunctionalSyntax.parseAnnotationValue docId ts stR) := by
  have ⟨hp_ok, _⟩ := peek_rel hrel
  cases hp : peek src len stF with
  | error e =>
    have hEqF : FunctionalSyntaxFast.parseAnnotationValue src len stF = .error e := by
      unfold FunctionalSyntaxFast.parseAnnotationValue; simp [bind, Except.bind, hp]
    rw [hEqF]; exact simStep_of_peek_error hrel hp
  | ok pr =>
    rcases pr with ⟨opt, st1⟩
    obtain ⟨hrel1, hdoc1, _, hp_some⟩ := hp_ok opt st1 hp
    have hdoc1' : st1.docId = docId := by rw [hdoc1, hdoc]
    cases opt with
    | none =>
      have hEqF : FunctionalSyntaxFast.parseAnnotationValue src len stF =
          .error "unexpected end of Functional Syntax input" := by
        unfold FunctionalSyntaxFast.parseAnnotationValue
        simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, hp]
      rw [hEqF]
      have hr_nil : FunctionalSyntax.parseAnnotationValue docId [] stR =
          .error "unexpected end of Functional Syntax input (expected IRI)" := by
        unfold FunctionalSyntax.parseAnnotationValue; simp [bind, Except.bind, FunctionalSyntax.parseIRI]
      exact simStep_of_peek_none_error hrel hp hr_nil (ne_iriExpansionError_of_char0 (by decide))
    | some tok =>
      obtain ⟨_, restCs, href, _, htwf⟩ := hp_some tok rfl
      by_cases hstr : (tok.kind == .str) = true
      · have htk : tok.kind = .str := tokKind_eq_of_beq hstr
        have hEqF : FunctionalSyntaxFast.parseAnnotationValue src len stF =
            (FunctionalSyntaxFast.parseLiteral src len st1 >>= fun (l, st') => .ok (.literal l, st')) := by
          unfold FunctionalSyntaxFast.parseAnnotationValue
          simp [bind, Except.bind, pure, Except.pure, hp, hstr]
        rw [hEqF]
        have hm := simStep_map AnnotationValue.literal (parseLiteral_sim_doc hrel1 hdoc1')
        refine ⟨fun v stF' hf => ?_, fun ts htok => ?_⟩
        · obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := hm.1 v stF' hf
          refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
          obtain ⟨ts, htok, hr⟩ := hback remTs hrem
          cases ts with
          | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href] at hnone; cases hnone
          | cons t0 r0 =>
            obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
            rw [href] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
            subst ht
            refine ⟨tokToRef src tok :: r0, htok, ?_⟩
            unfold FunctionalSyntax.parseAnnotationValue
            have hq : ∃ s, tokToRef src tok = .quotedStr s := by
              unfold tokToRef; rw [htk]; exact ⟨_, rfl⟩
            obtain ⟨s, hs⟩ := hq; rw [hs]; rw [hs] at hr; exact hr
        · cases ts with
          | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href] at hnone; cases hnone
          | cons t0 r0 =>
            obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
            rw [href] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
            subst ht
            have hq : ∃ s, tokToRef src tok = .quotedStr s := by
              unfold tokToRef; rw [htk]; exact ⟨_, rfl⟩
            obtain ⟨s, hs⟩ := hq
            unfold FunctionalSyntax.parseAnnotationValue
            rw [hs]; have h2 := hm.2 (tokToRef src tok :: r0) htok; rw [hs] at h2; exact h2
      · have hstrf : (tok.kind == .str) = false := Bool.eq_false_iff.mpr hstr
        have hnotq : ∀ s, tokToRef src tok ≠ .quotedStr s := fun s h =>
          hstr (by rw [tokKind_of_tokToRef htwf h]; rfl)
        let mapSubj : AnnotationSubject → AnnotationValue
          | .iri v => .iri v
          | .anonymous d l => .anonymous d l
        have hm := simStep_map mapSubj (parseAnnotationSubject_sim hrel1 hdoc1')
        have hsub : SimStep src len docId cs stR
            (FunctionalSyntaxFast.parseAnnotationValue src len stF)
            (fun ts => FunctionalSyntax.parseAnnotationSubject docId ts stR >>=
              fun (s, rem, st') => .ok (mapSubj s, rem, st')) := by
          refine simStep_swap_fast hm ?_ ?_
          · intro v st'
            unfold FunctionalSyntaxFast.parseAnnotationValue FunctionalSyntaxFast.parseAnnotationSubject
            simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
              hp, hstrf, Bool.false_eq_true, ↓reduceIte]
            cases nextTok src len st1 with
            | error _ => simp
            | ok q =>
              rcases q with ⟨t2, st2⟩; dsimp only
              cases t2.kind with
              | iri => cases internSlice t2 src len st2 with | error _ => simp | ok q' => rcases q' with ⟨_, _⟩; simp [mapSubj]
              | abbrevIRI => cases expandIRITok t2 src len st2 with | error _ => simp | ok q' => rcases q' with ⟨_, _⟩; simp [mapSubj]
              | prefixName => cases expandIRITok t2 src len st2 with | error _ => simp | ok q' => rcases q' with ⟨_, _⟩; simp [mapSubj]
              | nodeID => simp [mapSubj]
              | _ => simp
          · intro e1 he1
            unfold FunctionalSyntaxFast.parseAnnotationValue
            unfold FunctionalSyntaxFast.parseAnnotationSubject at he1
            simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
              hp, hstrf, Bool.false_eq_true, ↓reduceIte] at he1 ⊢
            cases hn : nextTok src len st1 with
            | error e => rw [hn] at he1; injection he1 with he; subst he; exact ⟨e, rfl, id⟩
            | ok q =>
              rcases q with ⟨t2, st2⟩; rw [hn] at he1; dsimp only at he1 ⊢
              cases hk : t2.kind with
              | iri =>
                rw [hk] at he1; dsimp only at he1
                cases hi : internSlice t2 src len st2 with
                | error e => rw [hi] at he1; injection he1 with he; subst he; exact ⟨e, rfl, id⟩
                | ok q' => rw [hi] at he1; cases he1
              | abbrevIRI =>
                rw [hk] at he1; dsimp only at he1
                cases hi : expandIRITok t2 src len st2 with
                | error e => rw [hi] at he1; injection he1 with he; subst he; exact ⟨e, rfl, id⟩
                | ok q' => rw [hi] at he1; cases he1
              | prefixName =>
                rw [hk] at he1; dsimp only at he1
                cases hi : expandIRITok t2 src len st2 with
                | error e => rw [hi] at he1; injection he1 with he; subst he; exact ⟨e, rfl, id⟩
                | ok q' => rw [hi] at he1; cases he1
              | nodeID => rw [hk] at he1; cases he1
              | _ =>
                rw [hk] at he1; injection he1 with he; subst he
                exact ⟨_, rfl, fun h => False.elim (ne_iriExpansionError_of_prefix
                  (p := "expected annotation subject (IRI or anonymous individual), got ") ⟨by decide, by decide⟩
                  (by simpa [toString, String.append_assoc] using h))⟩
        have href_eq : ∀ r0, FunctionalSyntax.parseAnnotationValue docId (tokToRef src tok :: r0) stR =
            (FunctionalSyntax.parseAnnotationSubject docId (tokToRef src tok :: r0) stR >>=
             fun (s, rem, st') => .ok (mapSubj s, rem, st')) := fun r0 => by
          unfold FunctionalSyntax.parseAnnotationValue FunctionalSyntax.parseAnnotationSubject
          cases htr : tokToRef src tok with
          | quotedStr s => exact False.elim (hnotq s htr)
          | nodeID _ => rfl
          | _ =>
            simp only [bind, Except.bind]
            cases FunctionalSyntax.parseIRI (_ :: r0) stR with
            | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
        refine ⟨fun v stF' hf => ?_, fun ts htok => ?_⟩
        · obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := hsub.1 v stF' hf
          refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
          obtain ⟨ts, htok, hr⟩ := hback remTs hrem
          cases ts with
          | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href] at hnone; cases hnone
          | cons t0 r0 =>
            obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
            rw [href] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
            subst ht
            refine ⟨tokToRef src tok :: r0, htok, ?_⟩
            dsimp only; rw [href_eq]; exact hr
        · cases ts with
          | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href] at hnone; cases hnone
          | cons t0 r0 =>
            obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
            rw [href] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
            subst ht
            dsimp only; rw [href_eq]
            exact hsub.2 (tokToRef src tok :: r0) htok

private def entityKindOfKwTag (tag : KwTag) : Option EntityKind :=
  match tag with
  | .kwClass => some .cls
  | .kwObjectProperty => some .objectProperty
  | .kwNamedIndividual => some .namedIndividual
  | .kwAnnotationProperty => some .annotationProperty
  | .kwDataProperty => some .dataProperty
  | .kwDatatype => some .datatype
  | _ => none

private theorem entityKindOfKwTag_eq_ref {src : String} {len : Nat} {tok : TokSlice}
    (htwf : TokSliceWF src len tok) :
    (∀ kind, entityKindOfKwTag tok.kw = some kind →
      ∃ k, tokToRef src tok = .keyword k ∧ entityKindOfKeyword k = some kind) ∧
    (entityKindOfKwTag tok.kw = none →
      ∀ k, tokToRef src tok = .keyword k → entityKindOfKeyword k = none) := by
  refine ⟨fun kind h => ?_, fun h k htr => ?_⟩
  · if h1 : tok.kw = .kwClass then
      rw [h1] at h; injection h with hk; subst hk
      exact ⟨"Class", (tok_kw_eq_iff htwf .kwClass "Class" rfl).mp (beq_iff_eq.mpr h1), rfl⟩
    else if h2 : tok.kw = .kwObjectProperty then
      rw [h2] at h; injection h with hk; subst hk
      exact ⟨"ObjectProperty", (tok_kw_eq_iff htwf .kwObjectProperty "ObjectProperty" rfl).mp (beq_iff_eq.mpr h2), rfl⟩
    else if h3 : tok.kw = .kwNamedIndividual then
      rw [h3] at h; injection h with hk; subst hk
      exact ⟨"NamedIndividual", (tok_kw_eq_iff htwf .kwNamedIndividual "NamedIndividual" rfl).mp (beq_iff_eq.mpr h3), rfl⟩
    else if h4 : tok.kw = .kwAnnotationProperty then
      rw [h4] at h; injection h with hk; subst hk
      exact ⟨"AnnotationProperty", (tok_kw_eq_iff htwf .kwAnnotationProperty "AnnotationProperty" rfl).mp (beq_iff_eq.mpr h4), rfl⟩
    else if h5 : tok.kw = .kwDataProperty then
      rw [h5] at h; injection h with hk; subst hk
      exact ⟨"DataProperty", (tok_kw_eq_iff htwf .kwDataProperty "DataProperty" rfl).mp (beq_iff_eq.mpr h5), rfl⟩
    else if h6 : tok.kw = .kwDatatype then
      rw [h6] at h; injection h with hk; subst hk
      exact ⟨"Datatype", (tok_kw_eq_iff htwf .kwDatatype "Datatype" rfl).mp (beq_iff_eq.mpr h6), rfl⟩
    else
      unfold entityKindOfKwTag at h
      split at h
      all_goals first | contradiction | cases h
  · have hks := tok_kw_eq_of_ref htwf htr
    have htag : tok.kw = stringToKwTag k := (stringToKwTag_kwTagToString tok.kw k hks).symm
    unfold entityKindOfKeyword
    split
    all_goals first
      | (simp [stringToKwTag] at htag; rw [htag] at h; cases h)
      | rfl

theorem parseEntityDecl_sim {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (parseEntityDecl src len stF hrel.peekValid)
      (fun ts => match ts with
        | .lparen :: rest =>
          match FunctionalSyntax.skipAnnotations rest with
          | .error e => .error e
          | .ok rem0 =>
            match FunctionalSyntax.parseEntity rem0 stR with
            | .error e => .error e
            | .ok (d, rem1, st1) =>
              match expectRParenTok "Declaration" rem1 with
              | .error e => .error e
              | .ok rem2 => .ok (d, rem2, st1)
        | _ => .error "expected '(' after Declaration") := by
  refine simStep_lparen_dep (errNoLParen := "expected '(' after Declaration")
    hrel hdoc (ne_iriExpansionError_of_char0 (by decide))
    (fun e hlp => by
      unfold parseEntityDecl; split
      · rename_i e' h'; rw [hlp] at h'; injection h' with he; subst he; rfl
      · rename_i _ h'; rw [hlp] at h'; cases h')
    (fun st1 cs1 hlp hrel1 hdoc1 => ?_)
  have hsa := skipAnnotations_sim hrel1
  rw [hdoc1] at hsa
  have hstep := simStep_dep_bind
    (resF := parseEntityDecl src len stF hrel.peekValid)
    (fR := fun _ rem0 st0 =>
      (match FunctionalSyntax.parseEntity rem0 st0 with
       | .error e => .error e
       | .ok (d, rem1, st1) =>
         match expectRParenTok "Declaration" rem1 with
         | .error e => .error e
         | .ok rem2 => .ok (d, rem2, st1) : Except String (EntityDecl × List Token × ExpandState)))
    hsa
    (fun e ha => by
      unfold parseEntityDecl; split
      · rename_i _ h'; rw [hlp] at h'; cases h'
      · rename_i st1' h'; rw [hlp] at h'; injection h' with h''; injection h'' with _ hs1; subst st1'
        dsimp only; split
        · rename_i e' ha'; rw [ha] at ha'; injection ha' with he; subst he; rfl
        · rename_i _ ha'; rw [ha] at ha'; cases ha')
    (fun _ st2 cs2 stR2 ha hrel2 hdoc2 => ?_)
  · refine simStep_congr_ref hstep fun ts => ?_
    cases FunctionalSyntax.skipAnnotations ts <;> rfl
  · have ⟨hn_ok, _⟩ := nextTok_rel hrel2
    cases hn : nextTok src len st2 with
    | error e =>
      have hEqF : parseEntityDecl src len stF hrel.peekValid = .error e := by
        unfold parseEntityDecl; split
        · rename_i _ h'; rw [hlp] at h'; cases h'
        · rename_i st1' h'; rw [hlp] at h'; injection h' with h''; injection h'' with _ hs1; subst st1'
          dsimp only; split
          · rename_i _ ha'; rw [ha] at ha'; cases ha'
          · rename_i st2' ha'; rw [ha] at ha'; injection ha' with h''; injection h'' with _ hs2; subst st2'
            rw [hn]
      rw [hEqF]
      have ⟨hp_ok, _⟩ := peek_rel hrel2
      cases hp : peek src len st2 with
      | error e' =>
        have heeq : e' = e := by
          unfold nextTok at hn; unfold peek at hp
          cases hpk : st2.peeked with
          | some _ => simp [hpk] at hp
          | none =>
            simp only [hpk] at hp hn
            cases hs : scanNext src len st2.pos with
            | error e2 => rw [hs] at hp hn; injection hp with h1; injection hn with h2; rw [← h1, ← h2]
            | ok opt => cases opt <;> simp [hs] at hp
        subst heeq; exact simStep_of_peek_error hrel2 hp
      | ok pr =>
        rcases pr with ⟨opt, stp⟩
        cases opt with
        | none =>
          have hr_nil : (match FunctionalSyntax.parseEntity [] stR2 with
              | .error e => Except.error e
              | .ok (d, rem1, st1) =>
                match expectRParenTok "Declaration" rem1 with
                | .error e => Except.error e
                | .ok rem2 => Except.ok (d, rem2, st1)) =
              Except.error "unexpected end of input (expected entity declaration kind)" := rfl
          exact simStep_of_peek_none_error hrel2 hp hr_nil (ne_iriExpansionError_of_char0 (by decide))
        | some tok =>
          exfalso; obtain ⟨_, _, _, hp_some⟩ := hp_ok (some tok) stp hp
          obtain ⟨hpkp, _, _, _, _⟩ := hp_some tok rfl
          unfold nextTok at hn; unfold peek at hp
          cases hpk : st2.peeked with
          | some _ => simp [hpk] at hn
          | none =>
            simp only [hpk] at hp hn
            cases hs : scanNext src len st2.pos with
            | error _ => simp [hs] at hp
            | ok opt => cases opt <;> simp [hs] at hp hn
    | ok pr =>
      rcases pr with ⟨tok, st3⟩
      obtain ⟨restCs, href, htwf, hrel3, hdoc3⟩ := hn_ok tok st3 hn
      have hdoc3' : st3.docId = docId := by rw [hdoc3, hdoc2]
      cases hk? : entityKindOfKwTag tok.kw with
      | none =>
        have hEqF : parseEntityDecl src len stF hrel.peekValid =
            .error s!"expected entity declaration kind (Class, Datatype, ObjectProperty, DataProperty, AnnotationProperty, NamedIndividual), got {tokRepr src tok}" := by
          unfold parseEntityDecl; split
          · rename_i _ h'; rw [hlp] at h'; cases h'
          · rename_i st1' h'; rw [hlp] at h'; injection h' with h''; injection h'' with _ hs1; subst st1'
            dsimp only; split
            · rename_i _ ha'; rw [ha] at ha'; cases ha'
            · rename_i st2' ha'; rw [ha] at ha'; injection ha' with h''; injection h'' with _ hs2; subst st2'
              rw [hn]; dsimp only
              change (match entityKindOfKwTag tok.kw with | none => _ | some _ => _) = _
              rw [hk?]
        rw [hEqF]
        refine simStep_after_peek_err href fun rem => ?_
        unfold FunctionalSyntax.parseEntity
        cases htr : tokToRef src tok with
        | keyword k =>
          cases rem with
          | nil =>
            exact ⟨_, rfl, ne_iriExpansionError_of_prefix (p := "expected entity declaration kind, got ") ⟨by decide, by decide⟩⟩
          | cons t2 r2 =>
            cases t2 with
            | lparen =>
              dsimp only; rw [(entityKindOfKwTag_eq_ref htwf).2 hk? k htr]
              exact ⟨_, rfl, fun h => ne_iriExpansionError_of_prefix
                (p := "expected entity kind in Declaration, got '") ⟨by decide, by decide⟩
                (by simpa [toString, String.append_assoc] using h)⟩
            | _ =>
              exact ⟨_, rfl, ne_iriExpansionError_of_prefix (p := "expected entity declaration kind, got ") ⟨by decide, by decide⟩⟩
        | _ =>
          exact ⟨_, rfl, ne_iriExpansionError_of_prefix (p := "expected entity declaration kind, got ") ⟨by decide, by decide⟩⟩
      | some kind =>
        obtain ⟨k, htr, hkind⟩ := (entityKindOfKwTag_eq_ref htwf).1 kind hk?
        rw [htr] at href
        apply simStep_after_peek href
        · refine simStep_lparen_dep (errNoLParen := s!"expected entity declaration kind, got {repr (Token.keyword k)}")
            (bodyR := fun rest =>
              match (do
                let (iri, rem1, st1) ← FunctionalSyntax.parseIRI rest stR2
                match rem1 with
                | .rparen :: rem2 => Except.ok (EntityDecl.mk kind iri, rem2, st1)
                | t :: _ => Except.error s!"expected ')' after {k}(...), got {repr t}"
                | [] => Except.error s!"unexpected end of input (expected ')' after {k})") with
              | .error e => Except.error e
              | .ok (d, rem1, st1) =>
                match expectRParenTok "Declaration" rem1 with
                | .error e => Except.error e
                | .ok rem2 => Except.ok (d, rem2, st1))
            hrel3 hdoc3' (ne_iriExpansionError_of_prefix (p := "expected entity declaration kind, got ") ⟨by decide, by decide⟩)
            (fun e hlp2 => by
              unfold parseEntityDecl; split
              · rename_i _ h'; rw [hlp] at h'; cases h'
              · rename_i st1' h'; rw [hlp] at h'; injection h' with h''; injection h'' with _ hs1; subst st1'
                dsimp only; split
                · rename_i _ ha'; rw [ha] at ha'; cases ha'
                · rename_i st2' ha'; rw [ha] at ha'; injection ha' with h''; injection h'' with _ hs2; subst st2'
                  rw [hn]; dsimp only
                  change (match entityKindOfKwTag tok.kw with | none => _ | some kind => _) = _
                  rw [hk?]; simp [bind, Except.bind, hlp2])
            (fun st4 cs4 hlp2 hrel4 hdoc4 => ?_)
          have hEqF : parseEntityDecl src len stF hrel.peekValid =
              (FunctionalSyntaxFast.parseIRI src len st4 >>= fun (iri, st5) =>
               expectRParen src len st5 >>= fun ((), st6) =>
               expectRParen src len st6 >>= fun ((), st7) => .ok (⟨kind, iri⟩, st7)) := by
            unfold parseEntityDecl; split
            · rename_i _ h'; rw [hlp] at h'; cases h'
            · rename_i st1' h'; rw [hlp] at h'; injection h' with h''; injection h'' with _ hs1; subst st1'
              dsimp only; split
              · rename_i _ ha'; rw [ha] at ha'; cases ha'
              · rename_i st2' ha'; rw [ha] at ha'; injection ha' with h''; injection h'' with _ hs2; subst st2'
                rw [hn]; dsimp only
                change (match entityKindOfKwTag tok.kw with | none => _ | some kind => _) = _
                rw [hk?]; simp [bind, Except.bind, pure, Except.pure, hlp2]
          rw [hEqF]
          have hchain := simStep_bind (parseIRI_sim_doc hrel4 hdoc4) fun iri st5 cs5 stR5 hrel5 hdoc5 =>
            simStep_bind (expectRParen_sim_doc (ctx := k ++ "(...)") hrel5 hdoc5) fun _ st6 cs6 stR6 hrel6 hdoc6 =>
              simStep_congr_fast
                (resF2 := expectRParen src len st6 >>= fun ((), st7) => .ok (EntityDecl.mk kind iri, st7))
                (simStep_close_rparen (ctx := "Declaration") hrel6 hdoc6 (EntityDecl.mk kind iri))
                (by simp only [bind, Except.bind]; cases expectRParen src len st6 with | error _ => rfl | ok q => rcases q with ⟨⟨⟩, _⟩; rfl)
          refine simStep_swap_ref hchain ?_ ?_
          · intro ts v rem st'
            simp only [bind, Except.bind]
            cases FunctionalSyntax.parseIRI ts stR2 with
            | error _ => simp
            | ok q1 =>
              rcases q1 with ⟨iri, rem1, st1'⟩; dsimp only
              cases rem1 with
              | nil => simp [expectRParenTok]
              | cons t1 r1 =>
                cases t1 with
                | rparen =>
                  change (match expectRParenTok "Declaration" r1 with
                    | Except.error e => Except.error e
                    | Except.ok rest => Except.ok (EntityDecl.mk kind iri, rest, st1')) = _ ↔ _
                  cases hdec : expectRParenTok "Declaration" r1 <;> simp [hdec]
                | _ => simp [expectRParenTok]
          · intro ts e2 herr
            simp only [bind, Except.bind] at herr ⊢
            cases hi : FunctionalSyntax.parseIRI ts stR2 with
            | error e => rw [hi] at herr; injection herr with he; subst he; exact ⟨e, rfl, id⟩
            | ok q1 =>
              rcases q1 with ⟨iri, rem1, st1'⟩; rw [hi] at herr; dsimp only at herr ⊢
              cases rem1 with
              | nil =>
                injection herr with he; subst he
                exact ⟨_, rfl, fun h => False.elim (ne_iriExpansionError_of_prefix
                  (p := "unexpected end of input (expected ')' after ") ⟨by decide, by decide⟩
                  (by simpa [toString, String.append_assoc] using h))⟩
              | cons t1 r1 =>
                cases t1 with
                | rparen =>
                  cases hrp : expectRParenTok "Declaration" r1 with
                  | error e =>
                    simp only [hrp] at herr; injection herr with he; subst he
                    refine ⟨e, ?_, id⟩
                    change (match expectRParenTok "Declaration" r1 with
                      | Except.error e => Except.error e
                      | Except.ok rest => Except.ok (EntityDecl.mk kind iri, rest, st1')) = Except.error e
                    rw [hrp]
                  | ok _ => simp only [hrp] at herr; cases herr
                | _ =>
                  injection herr with he; subst he
                  exact ⟨_, rfl, fun h => False.elim (ne_iriExpansionError_of_prefix
                    (p := "expected ')' after ") ⟨by decide, by decide⟩
                    (by simpa [toString, String.append_assoc] using h))⟩
        · intro rem
          unfold FunctionalSyntax.parseEntity
          cases rem with
          | nil => rfl
          | cons t2 r2 =>
            cases t2 with
            | lparen => dsimp only; rw [hkind]; rfl
            | _ => rfl

private theorem simStep_swrlVar_or {α : Type} {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId)
    (mkVar : IRI → α) (mkOther : β → α)
    {pF : Parser β} {pR : List Token → ExpandState → Except String (β × List Token × ExpandState)}
    (hpSim : ∀ st1, StreamStateRel src len st1 cs stR → st1.docId = docId →
      SimStep src len docId cs stR (pF src len st1) (fun ts => pR ts stR)) :
    SimStep src len docId cs stR
      (peekIsKwTag .kwVariable src len stF >>= fun (isVar, st1) =>
       if isVar then
         nextTok src len st1 >>= fun (_, st2) =>
         expectLParen src len st2 >>= fun (_, st3) =>
         FunctionalSyntaxFast.parseIRI src len st3 >>= fun (v, st4) =>
         expectRParen src len st4 >>= fun (_, st5) => .ok (mkVar v, st5)
       else
         pF src len st1 >>= fun (x, st2) => .ok (mkOther x, st2))
      (fun ts => match ts with
        | .keyword "Variable" :: .lparen :: rest =>
          FunctionalSyntax.parseIRI rest stR >>= fun (v, rem1, st1) =>
          match rem1 with
          | .rparen :: rem2 => .ok (mkVar v, rem2, st1)
          | t :: _ => .error s!"expected ')' after Variable, got {repr t}"
          | [] => .error "unexpected end of input (expected ')' after Variable)"
        | .keyword "Variable" :: _ => .error "expected '(' after Variable"
        | _ => pR ts stR >>= fun (x, rem, st') => .ok (mkOther x, rem, st')) := by
  have ⟨hp_ok, _⟩ := peek_rel hrel
  cases hp : peek src len stF with
  | error e =>
    have hEqF : (peekIsKwTag .kwVariable src len stF >>= fun (isVar, st1) =>
        if isVar then
          nextTok src len st1 >>= fun (_, st2) =>
          expectLParen src len st2 >>= fun (_, st3) =>
          FunctionalSyntaxFast.parseIRI src len st3 >>= fun (v, st4) =>
          expectRParen src len st4 >>= fun (_, st5) => .ok (mkVar v, st5)
        else
          pF src len st1 >>= fun (x, st2) => .ok (mkOther x, st2)) = .error e := by
      unfold peekIsKwTag; simp [bind, Except.bind, hp]
    rw [hEqF]; exact simStep_of_peek_error hrel hp
  | ok pr =>
    rcases pr with ⟨opt, st1⟩
    obtain ⟨hrel1, hdoc1, hp_none, hp_some⟩ := hp_ok opt st1 hp
    have hdoc1' : st1.docId = docId := by rw [hdoc1, hdoc]
    cases opt with
    | none =>
      have hEqF : (peekIsKwTag .kwVariable src len stF >>= fun (isVar, st1) =>
          if isVar then
            nextTok src len st1 >>= fun (_, st2) =>
            expectLParen src len st2 >>= fun (_, st3) =>
            FunctionalSyntaxFast.parseIRI src len st3 >>= fun (v, st4) =>
            expectRParen src len st4 >>= fun (_, st5) => .ok (mkVar v, st5)
          else
            pF src len st1 >>= fun (x, st2) => .ok (mkOther x, st2)) =
          (pF src len st1 >>= fun (x, st2) => .ok (mkOther x, st2)) := by
        unfold peekIsKwTag; simp [bind, Except.bind, hp]
      rw [hEqF]
      have hm := simStep_map mkOther (hpSim st1 hrel1 hdoc1')
      have hnil := hp_none rfl
      refine ⟨fun v stF' hf => ?_, fun ts htok => ?_⟩
      · obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := hm.1 v stF' hf
        refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
        obtain ⟨ts, htok, hr⟩ := hback remTs hrem
        cases ts with
        | nil => exact ⟨[], htok, hr⟩
        | cons _ _ => obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok; rw [hnil] at href0; cases href0
      · cases ts with
        | nil => exact hm.2 [] htok
        | cons _ _ => obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok; rw [hnil] at href0; cases href0
    | some tok =>
      obtain ⟨hpk1, restCs, href, _, htwf⟩ := hp_some tok rfl
      by_cases hvar : (tok.kw == .kwVariable) = true
      · have htref := (tok_kw_eq_iff htwf .kwVariable "Variable" rfl).mp hvar
        obtain ⟨restCs', href', _, hrel2⟩ := consumePeeked_rel hrel1 hpk1
        rw [htref] at href'
        have hst2_next : nextTok src len st1 = .ok (tok, { st1 with pos := tok.nextPos, peeked := none }) := by
          unfold nextTok; rw [hpk1]
        have hdoc2 : ({ st1 with pos := tok.nextPos, peeked := none } : ParseState).docId = docId := hdoc1'
        have hEqF : (peekIsKwTag .kwVariable src len stF >>= fun (isVar, st1) =>
            if isVar then
              nextTok src len st1 >>= fun (_, st2) =>
              expectLParen src len st2 >>= fun (_, st3) =>
              FunctionalSyntaxFast.parseIRI src len st3 >>= fun (v, st4) =>
              expectRParen src len st4 >>= fun (_, st5) => .ok (mkVar v, st5)
            else
              pF src len st1 >>= fun (x, st2) => .ok (mkOther x, st2)) =
            (expectLParen src len { st1 with pos := tok.nextPos, peeked := none } >>= fun (_, st3) =>
             FunctionalSyntaxFast.parseIRI src len st3 >>= fun (v, st4) =>
             expectRParen src len st4 >>= fun (_, st5) => .ok (mkVar v, st5)) := by
          unfold peekIsKwTag; simp [bind, Except.bind, hp, hvar, hst2_next]
        rw [hEqF]
        refine simStep_after_peek href'
          (simStep_lparen_dep (errNoLParen := "expected '(' after Variable")
            (bodyR := fun rest =>
              FunctionalSyntax.parseIRI rest stR >>= fun (v, rem1, st1) =>
              match rem1 with
              | .rparen :: rem2 => .ok (mkVar v, rem2, st1)
              | t :: _ => .error s!"expected ')' after Variable, got {repr t}"
              | [] => .error "unexpected end of input (expected ')' after Variable)")
            hrel2 hdoc2 (ne_iriExpansionError_of_char0 (by decide))
            (fun e hlp => by simp [bind, Except.bind, hlp])
            (fun st3 cs3 hlp hrel3 hdoc3 => by
              simp only [bind, Except.bind, hlp]
              have hchain := simStep_bind (parseIRI_sim_doc hrel3 hdoc3) fun v st4 cs4 stR4 hrel4 hdoc4 =>
                simStep_congr_fast
                  (resF2 := expectRParen src len st4 >>= fun (_, st5) => .ok (mkVar v, st5))
                  (simStep_close_rparen_inline hrel4 hdoc4 (mkVar v)
                    (fun t => s!"expected ')' after Variable, got {repr t}")
                    "unexpected end of input (expected ')' after Variable)"
                    (fun t h' => ne_iriExpansionError_of_prefix (p := "expected ')' after Variable, got ")
                      ⟨by decide, by decide⟩ (by simpa [toString, String.append_assoc] using h'))
                    (ne_iriExpansionError_of_char0 (by decide)))
                  (by simp only [bind, Except.bind]; cases expectRParen src len st4 with | error _ => rfl | ok q => rcases q with ⟨⟨⟩, _⟩; rfl)
              refine simStep_congr_ref hchain fun ts => ?_
              simp only [bind, Except.bind]
              cases FunctionalSyntax.parseIRI ts stR with
              | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl))
          fun rem => by cases rem with | nil => rfl | cons t r => cases t <;> rfl
      · have hvarf : (tok.kw == .kwVariable) = false := Bool.eq_false_iff.mpr hvar
        have hnotvar : tokToRef src tok ≠ .keyword "Variable" := fun h =>
          hvar ((tok_kw_eq_iff htwf .kwVariable "Variable" rfl).mpr h)
        have hEqF : (peekIsKwTag .kwVariable src len stF >>= fun (isVar, st1) =>
            if isVar then
              nextTok src len st1 >>= fun (_, st2) =>
              expectLParen src len st2 >>= fun (_, st3) =>
              FunctionalSyntaxFast.parseIRI src len st3 >>= fun (v, st4) =>
              expectRParen src len st4 >>= fun (_, st5) => .ok (mkVar v, st5)
            else
              pF src len st1 >>= fun (x, st2) => .ok (mkOther x, st2)) =
            (pF src len st1 >>= fun (x, st2) => .ok (mkOther x, st2)) := by
          unfold peekIsKwTag; simp [bind, Except.bind, hp, hvarf]
        rw [hEqF]
        have hm := simStep_map mkOther (hpSim st1 hrel1 hdoc1')
        refine ⟨fun v stF' hf => ?_, fun ts htok => ?_⟩
        · obtain ⟨remCs, stR', hrel', hdoc', hback⟩ := hm.1 v stF' hf
          refine ⟨remCs, stR', hrel', hdoc', fun remTs hrem => ?_⟩
          obtain ⟨ts, htok, hr⟩ := hback remTs hrem
          cases ts with
          | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href] at hnone; cases hnone
          | cons t0 r0 =>
            obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
            rw [href] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
            subst ht
            refine ⟨tokToRef src tok :: r0, htok, ?_⟩
            cases htr : tokToRef src tok with
            | keyword k =>
              by_cases hk : k = "Variable"
              · subst hk; exact False.elim (hnotvar htr)
              · rw [htr] at hr; cases r0 with
                | nil => simpa [hk] using hr
                | cons t1 r1 => cases t1 <;> simpa [hk] using hr
            | _ => rw [htr] at hr; exact hr
        · cases ts with
          | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href] at hnone; cases hnone
          | cons t0 r0 =>
            obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
            rw [href] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
            subst ht
            have h2 := hm.2 (tokToRef src tok :: r0) htok
            cases htr : tokToRef src tok with
            | keyword k =>
              by_cases hk : k = "Variable"
              · subst hk; exact False.elim (hnotvar htr)
              · rw [htr] at h2; cases r0 with
                | nil => simpa [hk] using h2
                | cons t1 r1 => cases t1 <;> simpa [hk] using h2
            | _ => rw [htr] at h2; exact h2

theorem parseSWRLIArg_sim {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (FunctionalSyntaxFast.parseSWRLIArg src len stF)
      (fun ts => FunctionalSyntax.parseSWRLIArg docId ts stR) :=
  simStep_swrlVar_or hrel hdoc SWRL.IArg.var SWRL.IArg.ind
    (fun _ hrel1 hdoc1 => parseIndividual_sim_doc hrel1 hdoc1)

theorem parseSWRLDArg_sim {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (FunctionalSyntaxFast.parseSWRLDArg src len stF)
      (fun ts => FunctionalSyntax.parseSWRLDArg ts stR) :=
  simStep_swrlVar_or hrel hdoc SWRL.DArg.var SWRL.DArg.lit
    (fun _ hrel1 hdoc1 => parseLiteral_sim_doc hrel1 hdoc1)

theorem parseSWRLAtom_sim {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (FunctionalSyntaxFast.parseSWRLAtom src len stF hrel.peekValid)
      (fun ts => FunctionalSyntax.parseSWRLAtom docId ts stR) := by
  have ⟨hn_ok, _⟩ := nextTok_rel hrel
  cases hn : nextTok src len stF with
  | error e =>
    have hEqF : FunctionalSyntaxFast.parseSWRLAtom src len stF hrel.peekValid = .error e := by
      unfold FunctionalSyntaxFast.parseSWRLAtom; split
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
        exact simStep_of_peek_none_error hrel hp
          (by unfold FunctionalSyntax.parseSWRLAtom; rfl) (ne_iriExpansionError_of_char0 (by decide))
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
    if hkw : tok.kw = .kwClassAtom then
      have htref := (tok_kw_eq_iff htwf .kwClassAtom "ClassAtom" rfl).mp (beq_iff_eq.mpr hkw)
      rw [htref] at href
      apply simStep_after_peek href
      · refine simStep_lparen_dep (errNoLParen := "unsupported SWRL atom keyword: ClassAtom")
          (bodyR := fun rest => do
            let (c, rem1, st1) ← FunctionalSyntax.parseClassExpr docId rest stR
            let (a, rem2, st2) ← FunctionalSyntax.parseSWRLIArg docId rem1 st1
            let rem3 ← expectRParenTok "ClassAtom" rem2
            .ok (.classAtom c a, rem3, st2))
          hrel1 hdoc1' (ne_iriExpansionError_of_char0 (by decide))
          (fun e hlp => by
            unfold FunctionalSyntaxFast.parseSWRLAtom; split
            · rename_i _ h'; rw [hn] at h'; cases h'
            · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs; subst t'; subst s'
              dsimp only; rw [hkw]; dsimp only; split
              · rename_i e' h2; rw [hlp] at h2; injection h2 with he; subst he; rfl
              · rename_i _ h2; rw [hlp] at h2; cases h2)
          (fun st2 cs2 hlp hrel2 hdoc2 => ?_)
        have hEqF : FunctionalSyntaxFast.parseSWRLAtom src len stF hrel.peekValid =
            (FunctionalSyntaxFast.parseClassExpr src len st2 hrel2.peekValid >>= fun (c, st3) =>
             FunctionalSyntaxFast.parseSWRLIArg src len st3 >>= fun (a, st4) =>
             expectRParen src len st4 >>= fun (_, st5) => .ok (.classAtom c a, st5)) := by
          unfold FunctionalSyntaxFast.parseSWRLAtom; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs; subst t'; subst s'
            dsimp only; rw [hkw]; dsimp only; split
            · rename_i _ h2; rw [hlp] at h2; cases h2
            · rename_i s2 h2; rw [hlp] at h2; injection h2 with h2'; injection h2' with _ hs2; subst s2
              simp only [bind, Except.bind]
              cases FunctionalSyntaxFast.parseClassExpr src len st2 hrel2.peekValid with
              | error _ => rfl | ok q => rcases q with ⟨_, _⟩; rfl
        rw [hEqF]
        have hchain := simStep_bind (parseClassExpr_sim hrel2 hdoc2) fun c st3 cs3 stR3 hrel3 hdoc3 =>
          simStep_bind (parseSWRLIArg_sim hrel3 hdoc3) fun a st4 cs4 stR4 hrel4 hdoc4 =>
            simStep_congr_fast
              (resF2 := expectRParen src len st4 >>= fun (_, st5) => .ok (SWRL.SWRLAtom.classAtom c a, st5))
              (simStep_close_rparen (ctx := "ClassAtom") hrel4 hdoc4 (SWRL.SWRLAtom.classAtom c a))
              (by simp only [bind, Except.bind]; cases expectRParen src len st4 with | error _ => rfl | ok q => rcases q with ⟨⟨⟩, _⟩; rfl)
        refine simStep_congr_ref hchain fun ts => ?_
        simp only [bind, Except.bind]
        cases FunctionalSyntax.parseClassExpr docId ts stR with
        | error _ => rfl
        | ok q1 => rcases q1 with ⟨_, rem1, st1'⟩; dsimp only; cases FunctionalSyntax.parseSWRLIArg docId rem1 st1' with
          | error _ => rfl | ok q2 => rcases q2 with ⟨_, rem2, _⟩; dsimp only; cases expectRParenTok "ClassAtom" rem2 <;> rfl
      · intro rem; unfold FunctionalSyntax.parseSWRLAtom; cases rem with | nil => rfl | cons t r => cases t <;> rfl
    else if hkw : tok.kw = .kwDataRangeAtom then
      have htref := (tok_kw_eq_iff htwf .kwDataRangeAtom "DataRangeAtom" rfl).mp (beq_iff_eq.mpr hkw)
      rw [htref] at href
      apply simStep_after_peek href
      · refine simStep_lparen_dep (errNoLParen := "unsupported SWRL atom keyword: DataRangeAtom")
          (bodyR := fun rest => do
            let (dr, rem1, st1) ← FunctionalSyntax.parseDataRange rest stR
            let (a, rem2, st2) ← FunctionalSyntax.parseSWRLDArg rem1 st1
            let rem3 ← expectRParenTok "DataRangeAtom" rem2
            .ok (.dataRangeAtom dr a, rem3, st2))
          hrel1 hdoc1' (ne_iriExpansionError_of_char0 (by decide))
          (fun e hlp => by
            unfold FunctionalSyntaxFast.parseSWRLAtom; split
            · rename_i _ h'; rw [hn] at h'; cases h'
            · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs; subst t'; subst s'
              dsimp only; rw [hkw]; dsimp only; split
              · rename_i e' h2; rw [hlp] at h2; injection h2 with he; subst he; rfl
              · rename_i _ h2; rw [hlp] at h2; cases h2)
          (fun st2 cs2 hlp hrel2 hdoc2 => ?_)
        have hEqF : FunctionalSyntaxFast.parseSWRLAtom src len stF hrel.peekValid =
            (FunctionalSyntaxFast.parseDataRange src len st2 hrel2.peekValid >>= fun (dr, st3) =>
             FunctionalSyntaxFast.parseSWRLDArg src len st3 >>= fun (a, st4) =>
             expectRParen src len st4 >>= fun (_, st5) => .ok (.dataRangeAtom dr a, st5)) := by
          unfold FunctionalSyntaxFast.parseSWRLAtom; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs; subst t'; subst s'
            dsimp only; rw [hkw]; dsimp only; split
            · rename_i _ h2; rw [hlp] at h2; cases h2
            · rename_i s2 h2; rw [hlp] at h2; injection h2 with h2'; injection h2' with _ hs2; subst s2
              simp only [bind, Except.bind]
              cases FunctionalSyntaxFast.parseDataRange src len st2 hrel2.peekValid with
              | error _ => rfl | ok q => rcases q with ⟨_, _⟩; rfl
        rw [hEqF]
        have hchain := simStep_bind (parseDataRange_sim hrel2 hdoc2) fun dr st3 cs3 stR3 hrel3 hdoc3 =>
          simStep_bind (parseSWRLDArg_sim hrel3 hdoc3) fun a st4 cs4 stR4 hrel4 hdoc4 =>
            simStep_congr_fast
              (resF2 := expectRParen src len st4 >>= fun (_, st5) => .ok (SWRL.SWRLAtom.dataRangeAtom dr a, st5))
              (simStep_close_rparen (ctx := "DataRangeAtom") hrel4 hdoc4 (SWRL.SWRLAtom.dataRangeAtom dr a))
              (by simp only [bind, Except.bind]; cases expectRParen src len st4 with | error _ => rfl | ok q => rcases q with ⟨⟨⟩, _⟩; rfl)
        refine simStep_congr_ref hchain fun ts => ?_
        simp only [bind, Except.bind]
        cases FunctionalSyntax.parseDataRange ts stR with
        | error _ => rfl
        | ok q1 => rcases q1 with ⟨_, rem1, st1'⟩; dsimp only; cases FunctionalSyntax.parseSWRLDArg rem1 st1' with
          | error _ => rfl | ok q2 => rcases q2 with ⟨_, rem2, _⟩; dsimp only; cases expectRParenTok "DataRangeAtom" rem2 <;> rfl
      · intro rem; unfold FunctionalSyntax.parseSWRLAtom; cases rem with | nil => rfl | cons t r => cases t <;> rfl
    else if hkw : tok.kw = .kwObjectPropertyAtom then
      have htref := (tok_kw_eq_iff htwf .kwObjectPropertyAtom "ObjectPropertyAtom" rfl).mp (beq_iff_eq.mpr hkw)
      rw [htref] at href
      apply simStep_after_peek href
      · refine simStep_lparen_dep (errNoLParen := "unsupported SWRL atom keyword: ObjectPropertyAtom")
          (bodyR := fun rest => do
            let (r, rem1, st1) ← FunctionalSyntax.parseObjProp rest stR
            let (a1, rem2, st2) ← FunctionalSyntax.parseSWRLIArg docId rem1 st1
            let (a2, rem3, st3) ← FunctionalSyntax.parseSWRLIArg docId rem2 st2
            let rem4 ← expectRParenTok "ObjectPropertyAtom" rem3
            .ok (.objectPropertyAtom r a1 a2, rem4, st3))
          hrel1 hdoc1' (ne_iriExpansionError_of_char0 (by decide))
          (fun e hlp => by
            unfold FunctionalSyntaxFast.parseSWRLAtom; split
            · rename_i _ h'; rw [hn] at h'; cases h'
            · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs; subst t'; subst s'
              dsimp only; rw [hkw]; simp [bind, Except.bind, hlp])
          (fun st2 cs2 hlp hrel2 hdoc2 => ?_)
        have hEqF : FunctionalSyntaxFast.parseSWRLAtom src len stF hrel.peekValid =
            (FunctionalSyntaxFast.parseObjProp src len st2 >>= fun (r, st3) =>
             FunctionalSyntaxFast.parseSWRLIArg src len st3 >>= fun (a1, st4) =>
             FunctionalSyntaxFast.parseSWRLIArg src len st4 >>= fun (a2, st5) =>
             expectRParen src len st5 >>= fun (_, st6) => .ok (.objectPropertyAtom r a1 a2, st6)) := by
          unfold FunctionalSyntaxFast.parseSWRLAtom; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs; subst t'; subst s'
            dsimp only; rw [hkw]; simp [bind, Except.bind, pure, Except.pure, hlp]
        rw [hEqF]
        have hchain := simStep_bind (parseObjProp_sim_doc hrel2 hdoc2) fun r st3 cs3 stR3 hrel3 hdoc3 =>
          simStep_bind (parseSWRLIArg_sim hrel3 hdoc3) fun a1 st4 cs4 stR4 hrel4 hdoc4 =>
            simStep_bind (parseSWRLIArg_sim hrel4 hdoc4) fun a2 st5 cs5 stR5 hrel5 hdoc5 =>
              simStep_congr_fast
                (resF2 := expectRParen src len st5 >>= fun (_, st6) => .ok (SWRL.SWRLAtom.objectPropertyAtom r a1 a2, st6))
                (simStep_close_rparen (ctx := "ObjectPropertyAtom") hrel5 hdoc5 (SWRL.SWRLAtom.objectPropertyAtom r a1 a2))
                (by simp only [bind, Except.bind]; cases expectRParen src len st5 with | error _ => rfl | ok q => rcases q with ⟨⟨⟩, _⟩; rfl)
        refine simStep_congr_ref hchain fun ts => ?_
        simp only [bind, Except.bind]
        cases FunctionalSyntax.parseObjProp ts stR with
        | error _ => rfl
        | ok q1 => rcases q1 with ⟨_, rem1, st1'⟩; dsimp only; cases FunctionalSyntax.parseSWRLIArg docId rem1 st1' with
          | error _ => rfl
          | ok q2 => rcases q2 with ⟨_, rem2, st2'⟩; dsimp only; cases FunctionalSyntax.parseSWRLIArg docId rem2 st2' with
            | error _ => rfl | ok q3 => rcases q3 with ⟨_, rem3, _⟩; dsimp only; cases expectRParenTok "ObjectPropertyAtom" rem3 <;> rfl
      · intro rem; unfold FunctionalSyntax.parseSWRLAtom; cases rem with | nil => rfl | cons t r => cases t <;> rfl
    else if hkw : tok.kw = .kwDataPropertyAtom then
      have htref := (tok_kw_eq_iff htwf .kwDataPropertyAtom "DataPropertyAtom" rfl).mp (beq_iff_eq.mpr hkw)
      rw [htref] at href
      apply simStep_after_peek href
      · refine simStep_lparen_dep (errNoLParen := "unsupported SWRL atom keyword: DataPropertyAtom")
          (bodyR := fun rest => do
            let (p, rem1, st1) ← FunctionalSyntax.parseIRI rest stR
            let (a1, rem2, st2) ← FunctionalSyntax.parseSWRLIArg docId rem1 st1
            let (a2, rem3, st3) ← FunctionalSyntax.parseSWRLDArg rem2 st2
            let rem4 ← expectRParenTok "DataPropertyAtom" rem3
            .ok (.dataPropertyAtom p a1 a2, rem4, st3))
          hrel1 hdoc1' (ne_iriExpansionError_of_char0 (by decide))
          (fun e hlp => by
            unfold FunctionalSyntaxFast.parseSWRLAtom; split
            · rename_i _ h'; rw [hn] at h'; cases h'
            · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs; subst t'; subst s'
              dsimp only; rw [hkw]; simp [bind, Except.bind, hlp])
          (fun st2 cs2 hlp hrel2 hdoc2 => ?_)
        have hEqF : FunctionalSyntaxFast.parseSWRLAtom src len stF hrel.peekValid =
            (FunctionalSyntaxFast.parseIRI src len st2 >>= fun (p, st3) =>
             FunctionalSyntaxFast.parseSWRLIArg src len st3 >>= fun (a1, st4) =>
             FunctionalSyntaxFast.parseSWRLDArg src len st4 >>= fun (a2, st5) =>
             expectRParen src len st5 >>= fun (_, st6) => .ok (.dataPropertyAtom p a1 a2, st6)) := by
          unfold FunctionalSyntaxFast.parseSWRLAtom; split
          · rename_i _ h'; rw [hn] at h'; cases h'
          · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs; subst t'; subst s'
            dsimp only; rw [hkw]; simp [bind, Except.bind, pure, Except.pure, hlp]
        rw [hEqF]
        have hchain := simStep_bind (parseIRI_sim_doc hrel2 hdoc2) fun p st3 cs3 stR3 hrel3 hdoc3 =>
          simStep_bind (parseSWRLIArg_sim hrel3 hdoc3) fun a1 st4 cs4 stR4 hrel4 hdoc4 =>
            simStep_bind (parseSWRLDArg_sim hrel4 hdoc4) fun a2 st5 cs5 stR5 hrel5 hdoc5 =>
              simStep_congr_fast
                (resF2 := expectRParen src len st5 >>= fun (_, st6) => .ok (SWRL.SWRLAtom.dataPropertyAtom p a1 a2, st6))
                (simStep_close_rparen (ctx := "DataPropertyAtom") hrel5 hdoc5 (SWRL.SWRLAtom.dataPropertyAtom p a1 a2))
                (by simp only [bind, Except.bind]; cases expectRParen src len st5 with | error _ => rfl | ok q => rcases q with ⟨⟨⟩, _⟩; rfl)
        refine simStep_congr_ref hchain fun ts => ?_
        simp only [bind, Except.bind]
        cases FunctionalSyntax.parseIRI ts stR with
        | error _ => rfl
        | ok q1 => rcases q1 with ⟨_, rem1, st1'⟩; dsimp only; cases FunctionalSyntax.parseSWRLIArg docId rem1 st1' with
          | error _ => rfl
          | ok q2 => rcases q2 with ⟨_, rem2, st2'⟩; dsimp only; cases FunctionalSyntax.parseSWRLDArg rem2 st2' with
            | error _ => rfl | ok q3 => rcases q3 with ⟨_, rem3, _⟩; dsimp only; cases expectRParenTok "DataPropertyAtom" rem3 <;> rfl
      · intro rem; unfold FunctionalSyntax.parseSWRLAtom; cases rem with | nil => rfl | cons t r => cases t <;> rfl
    else if hkw : tok.kw = .kwSameIndividualAtom ∨ tok.kw = .kwDifferentIndividualsAtom then
      let kwStr := if tok.kw = .kwSameIndividualAtom then "SameIndividualAtom" else "DifferentIndividualsAtom"
      let mk : SWRL.IArg → SWRL.IArg → SWRL.SWRLAtom :=
        if tok.kw = .kwSameIndividualAtom then SWRL.SWRLAtom.sameIndividualAtom
        else SWRL.SWRLAtom.differentIndividualsAtom
      have hspec : (tok.kw = .kwSameIndividualAtom ∧ kwStr = "SameIndividualAtom" ∧ mk = SWRL.SWRLAtom.sameIndividualAtom) ∨
          (tok.kw = .kwDifferentIndividualsAtom ∧ kwStr = "DifferentIndividualsAtom" ∧ mk = SWRL.SWRLAtom.differentIndividualsAtom) := by
        rcases hkw with h | h
        · exact Or.inl ⟨h, by simp [kwStr, h], by simp [mk, h]⟩
        · exact Or.inr ⟨h, by simp [kwStr, h], by simp [mk, h]⟩
      have htref : tokToRef src tok = .keyword kwStr := by
        rcases hspec with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h2]
        · exact (tok_kw_eq_iff htwf .kwSameIndividualAtom _ rfl).mp (beq_iff_eq.mpr h1)
        · exact (tok_kw_eq_iff htwf .kwDifferentIndividualsAtom _ rfl).mp (beq_iff_eq.mpr h1)
      rw [htref] at href
      apply simStep_after_peek href
      · have hne_err : s!"unsupported SWRL atom keyword: {kwStr}" ≠ iriExpansionError :=
          fun h => ne_iriExpansionError_of_prefix (p := "unsupported SWRL atom keyword: ") ⟨by decide, by decide⟩
            (by simpa [toString, String.append_assoc] using h)
        refine simStep_lparen_dep (errNoLParen := s!"unsupported SWRL atom keyword: {kwStr}")
          (bodyR := fun rest => do
            let (a1, rem1, st1) ← FunctionalSyntax.parseSWRLIArg docId rest stR
            let (a2, rem2, st2) ← FunctionalSyntax.parseSWRLIArg docId rem1 st1
            let rem3 ← expectRParenTok kwStr rem2
            .ok (mk a1 a2, rem3, st2))
          hrel1 hdoc1' hne_err
          (fun e hlp => by
            rcases hspec with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
            all_goals
              unfold FunctionalSyntaxFast.parseSWRLAtom; split
              · rename_i _ h'; rw [hn] at h'; cases h'
              · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs; subst t'; subst s'
                dsimp only; rw [h1]; simp [bind, Except.bind, hlp])
          (fun st2 cs2 hlp hrel2 hdoc2 => ?_)
        have hEqF : FunctionalSyntaxFast.parseSWRLAtom src len stF hrel.peekValid =
            (FunctionalSyntaxFast.parseSWRLIArg src len st2 >>= fun (a1, st3) =>
             FunctionalSyntaxFast.parseSWRLIArg src len st3 >>= fun (a2, st4) =>
             expectRParen src len st4 >>= fun (_, st5) => .ok (mk a1 a2, st5)) := by
          rcases hspec with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
          all_goals
            rw [h3]; unfold FunctionalSyntaxFast.parseSWRLAtom; split
            · rename_i _ h'; rw [hn] at h'; cases h'
            · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs; subst t'; subst s'
              dsimp only; rw [h1]; simp [bind, Except.bind, pure, Except.pure, hlp]
        rw [hEqF]
        have hchain := simStep_bind (parseSWRLIArg_sim hrel2 hdoc2) fun a1 st3 cs3 stR3 hrel3 hdoc3 =>
          simStep_bind (parseSWRLIArg_sim hrel3 hdoc3) fun a2 st4 cs4 stR4 hrel4 hdoc4 =>
            simStep_congr_fast
              (resF2 := expectRParen src len st4 >>= fun (_, st5) => .ok (mk a1 a2, st5))
              (simStep_close_rparen (ctx := kwStr) hrel4 hdoc4 (mk a1 a2))
              (by simp only [bind, Except.bind]; cases expectRParen src len st4 with | error _ => rfl | ok q => rcases q with ⟨⟨⟩, _⟩; rfl)
        refine simStep_congr_ref hchain fun ts => ?_
        simp only [bind, Except.bind]
        cases FunctionalSyntax.parseSWRLIArg docId ts stR with
        | error _ => rfl
        | ok q1 => rcases q1 with ⟨_, rem1, st1'⟩; dsimp only; cases FunctionalSyntax.parseSWRLIArg docId rem1 st1' with
          | error _ => rfl | ok q2 => rcases q2 with ⟨_, rem2, _⟩; dsimp only; cases expectRParenTok kwStr rem2 <;> rfl
      · intro rem
        rcases hspec with ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩ <;> rw [h2, h3] <;>
        (unfold FunctionalSyntax.parseSWRLAtom; cases rem with | nil => rfl | cons t r => cases t <;> rfl)
    else if hkw : tok.kw = .kwBuiltInAtom then
      have htref := (tok_kw_eq_iff htwf .kwBuiltInAtom "BuiltInAtom" rfl).mp (beq_iff_eq.mpr hkw)
      rw [htref] at href
      apply simStep_after_peek href
      · refine simStep_lparen_dep (errNoLParen := "unsupported SWRL atom keyword: BuiltInAtom")
          (bodyR := fun rest => do
            let (b, rem1, st1) ← FunctionalSyntax.parseIRI rest stR
            let (args, rem2, st2) ← FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseSWRLDArg
              (fun _ _ _ _ _ => ref_parseSWRLDArg_len_lt) [] rem1 st1
            .ok (.builtinAtom b args, rem2, st2))
          hrel1 hdoc1' (ne_iriExpansionError_of_char0 (by decide))
          (fun e hlp => by
            unfold FunctionalSyntaxFast.parseSWRLAtom; split
            · rename_i _ h'; rw [hn] at h'; cases h'
            · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs; subst t'; subst s'
              dsimp only; rw [hkw]; dsimp only; split
              · rename_i e' h2; rw [hlp] at h2; injection h2 with he; subst he; rfl
              · rename_i _ h2; rw [hlp] at h2; cases h2)
          (fun st2 cs2 hlp hrel2 hdoc2 => ?_)
        have hstep := simStep_dep_bind
          (resF := FunctionalSyntaxFast.parseSWRLAtom src len stF hrel.peekValid)
          (fR := fun b rem1 st1 =>
            FunctionalSyntax.parseManyUntilRParen FunctionalSyntax.parseSWRLDArg
              (fun _ _ _ _ _ => ref_parseSWRLDArg_len_lt) [] rem1 st1 >>=
            fun (args, rem2, st2) => .ok (.builtinAtom b args, rem2, st2))
          (parseIRI_sim_doc hrel2 hdoc2)
          (fun e hb => by
            unfold FunctionalSyntaxFast.parseSWRLAtom; split
            · rename_i _ h'; rw [hn] at h'; cases h'
            · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs; subst t'; subst s'
              dsimp only; rw [hkw]; dsimp only; split
              · rename_i _ h2; rw [hlp] at h2; cases h2
              · rename_i s2 h2; rw [hlp] at h2; injection h2 with h2'; injection h2' with _ hs2; subst s2
                split
                · rename_i e' h3; rw [hb] at h3; injection h3 with he; subst he; rfl
                · rename_i _ _ h3; rw [hb] at h3; cases h3)
          (fun b st3 cs3 stR3 hb hrel3 hdoc3 => by
            have hEqF : FunctionalSyntaxFast.parseSWRLAtom src len stF hrel.peekValid =
                (parseManyUntilRParenGo FunctionalSyntaxFast.parseSWRLDArg src len
                  (fun _ _ _ hpk' h => parseSWRLDArg_pos_valid hpk' h) st3 hrel3.peekValid #[] >>=
                  fun (args, st4) => .ok (.builtinAtom b args, st4)) := by
              unfold FunctionalSyntaxFast.parseSWRLAtom; split
              · rename_i _ h'; rw [hn] at h'; cases h'
              · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs; subst t'; subst s'
                dsimp only; rw [hkw]; dsimp only; split
                · rename_i _ h2; rw [hlp] at h2; cases h2
                · rename_i s2 h2; rw [hlp] at h2; injection h2 with h2'; injection h2' with _ hs2; subst s2
                  split
                  · rename_i _ h3; rw [hb] at h3; cases h3
                  · rename_i b' s3 h3; rw [hb] at h3; injection h3 with h3'; injection h3' with hb' hs3
                    subst b'; subst s3
                    unfold parseManyUntilRParen; simp only [bind, Except.bind]
                    cases parseManyUntilRParenGo FunctionalSyntaxFast.parseSWRLDArg src len
                      (fun _ _ _ hpk' h => parseSWRLDArg_pos_valid hpk' h) st3 hrel3.peekValid #[] with
                    | error _ => rfl | ok q => rcases q with ⟨_, _⟩; rfl
            rw [hEqF]
            exact simStep_map (SWRL.SWRLAtom.builtinAtom b)
              (parseManyUntilRParenGo_sim
                (pF := FunctionalSyntaxFast.parseSWRLDArg)
                (hpF := fun _ _ _ hpk' h => parseSWRLDArg_pos_valid hpk' h)
                (pR := FunctionalSyntax.parseSWRLDArg)
                (hdecR := fun _ _ _ _ _ => ref_parseSWRLDArg_len_lt)
                (fun st => by
                  unfold FunctionalSyntax.parseSWRLDArg; simp [bind, Except.bind, FunctionalSyntax.parseLiteral]
                  exact ne_iriExpansionError_of_char0 (by decide))
                (fun _ _ _ hrel' hdoc' => parseSWRLDArg_sim hrel' hdoc')
                hrel3 hdoc3 (Nat.le_refl _) #[]))
        refine simStep_congr_ref hstep fun ts => ?_
        simp only [bind, Except.bind]
        cases FunctionalSyntax.parseIRI ts stR with
        | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
      · intro rem; unfold FunctionalSyntax.parseSWRLAtom; cases rem with | nil => rfl | cons t r => cases t <;> rfl
    else
      -- Non-SWRL-atom token: both fast and ref fail with non-budget error
      have hEqF : FunctionalSyntaxFast.parseSWRLAtom src len stF hrel.peekValid =
          .error s!"expected SWRL atom keyword, got {tokRepr src tok}" := by
        unfold FunctionalSyntaxFast.parseSWRLAtom; split
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i t' s' h'; rw [hn] at h'; injection h' with h''; injection h'' with ht hs; subst t'; subst s'
          dsimp only; split
          all_goals first | rfl | (rename_i heq; exfalso; simp [heq] at *)
      rw [hEqF]
      refine simStep_after_peek_err href fun rem => ?_
      unfold FunctionalSyntax.parseSWRLAtom
      cases htr : tokToRef src tok with
      | keyword k =>
        have hks := tok_kw_eq_of_ref htwf htr
        have htag : tok.kw = stringToKwTag k := (stringToKwTag_kwTagToString tok.kw k hks).symm
        split
        all_goals first
          | exact ⟨_, rfl, ne_iriExpansionError_of_prefix (p := "unsupported SWRL atom keyword: ") ⟨by decide, by decide⟩⟩
          | (rename_i heq; injection heq with hk _; injection hk with hk'; rw [hk'] at htag; simp [stringToKwTag] at htag; exfalso; simp [htag] at *)
          | exact ⟨_, rfl, ne_iriExpansionError_of_prefix (p := "expected SWRL atom keyword, got ") ⟨by decide, by decide⟩⟩
          | (rename_i heq; cases heq)
      | _ =>
        exact ⟨_, rfl, ne_iriExpansionError_of_prefix (p := "expected SWRL atom keyword, got ") ⟨by decide, by decide⟩⟩

theorem parseSWRLAtom_pos_valid {src : String} {len : Nat} {st st' : ParseState} {a : SWRL.SWRLAtom}
    (hpk : PeekValid len st) (h : FunctionalSyntaxFast.parseSWRLAtom src len st hpk = .ok (a, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold FunctionalSyntaxFast.parseSWRLAtom at h
  split at h; · cases h
  rename_i tok st1 hn; have ⟨hlt1, hpk1⟩ := nextTok_pos_valid hpk hn; dsimp only at h
  if h1 : tok.kw = .kwClassAtom then
    rw [h1] at h; dsimp only at h; split at h; · cases h
    rename_i st2 hlp; have ⟨hlt2, hpk2⟩ := expectLParen_pos_valid hpk1 hlp
    split at h; · cases h
    rename_i c st3 hc; have ⟨hlt3, hpk3⟩ := parseClassExpr_pos_valid hpk2 hc
    obtain ⟨⟨_, st4⟩, ha, h⟩ := except_bind_ok h; have ⟨hlt4, hpk4⟩ := parseSWRLIArg_pos_valid hpk3 ha
    obtain ⟨⟨_, st5⟩, hrp, h⟩ := except_bind_ok h; have ⟨hlt5, hpk5⟩ := expectRParen_pos_valid hpk4 hrp
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk5⟩
  else if h2 : tok.kw = .kwDataRangeAtom then
    rw [h2] at h; dsimp only at h; split at h; · cases h
    rename_i st2 hlp; have ⟨hlt2, hpk2⟩ := expectLParen_pos_valid hpk1 hlp
    split at h; · cases h
    rename_i dr st3 hdr; have ⟨hlt3, hpk3⟩ := parseDataRange_pos_valid hpk2 hdr
    obtain ⟨⟨_, st4⟩, ha, h⟩ := except_bind_ok h; have ⟨hlt4, hpk4⟩ := parseSWRLDArg_pos_valid hpk3 ha
    obtain ⟨⟨_, st5⟩, hrp, h⟩ := except_bind_ok h; have ⟨hlt5, hpk5⟩ := expectRParen_pos_valid hpk4 hrp
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk5⟩
  else if h3 : tok.kw = .kwObjectPropertyAtom then
    rw [h3] at h; dsimp only at h
    obtain ⟨⟨_, st2⟩, hlp, h⟩ := except_bind_ok h; have ⟨hlt2, hpk2⟩ := expectLParen_pos_valid hpk1 hlp
    obtain ⟨⟨_, st3⟩, hr, h⟩ := except_bind_ok h; have ⟨hlt3, hpk3⟩ := parseObjProp_pos_valid hpk2 hr
    obtain ⟨⟨_, st4⟩, ha1, h⟩ := except_bind_ok h; have ⟨hlt4, hpk4⟩ := parseSWRLIArg_pos_valid hpk3 ha1
    obtain ⟨⟨_, st5⟩, ha2, h⟩ := except_bind_ok h; have ⟨hlt5, hpk5⟩ := parseSWRLIArg_pos_valid hpk4 ha2
    obtain ⟨⟨_, st6⟩, hrp, h⟩ := except_bind_ok h; have ⟨hlt6, hpk6⟩ := expectRParen_pos_valid hpk5 hrp
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk6⟩
  else if h4 : tok.kw = .kwDataPropertyAtom then
    rw [h4] at h; dsimp only at h
    obtain ⟨⟨_, st2⟩, hlp, h⟩ := except_bind_ok h; have ⟨hlt2, hpk2⟩ := expectLParen_pos_valid hpk1 hlp
    obtain ⟨⟨_, st3⟩, hp, h⟩ := except_bind_ok h; have ⟨hlt3, hpk3⟩ := parseIRI_pos_valid hpk2 hp
    obtain ⟨⟨_, st4⟩, ha1, h⟩ := except_bind_ok h; have ⟨hlt4, hpk4⟩ := parseSWRLIArg_pos_valid hpk3 ha1
    obtain ⟨⟨_, st5⟩, ha2, h⟩ := except_bind_ok h; have ⟨hlt5, hpk5⟩ := parseSWRLDArg_pos_valid hpk4 ha2
    obtain ⟨⟨_, st6⟩, hrp, h⟩ := except_bind_ok h; have ⟨hlt6, hpk6⟩ := expectRParen_pos_valid hpk5 hrp
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk6⟩
  else if h5 : tok.kw = .kwSameIndividualAtom ∨ tok.kw = .kwDifferentIndividualsAtom then
    rcases h5 with h5 | h5 <;> (rw [h5] at h; dsimp only at h)
    all_goals
      obtain ⟨⟨_, st2⟩, hlp, h⟩ := except_bind_ok h; have ⟨hlt2, hpk2⟩ := expectLParen_pos_valid hpk1 hlp
      obtain ⟨⟨_, st3⟩, ha1, h⟩ := except_bind_ok h; have ⟨hlt3, hpk3⟩ := parseSWRLIArg_pos_valid hpk2 ha1
      obtain ⟨⟨_, st4⟩, ha2, h⟩ := except_bind_ok h; have ⟨hlt4, hpk4⟩ := parseSWRLIArg_pos_valid hpk3 ha2
      obtain ⟨⟨_, st5⟩, hrp, h⟩ := except_bind_ok h; have ⟨hlt5, hpk5⟩ := expectRParen_pos_valid hpk4 hrp
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk5⟩
  else if h6 : tok.kw = .kwBuiltInAtom then
    rw [h6] at h; dsimp only at h; split at h; · cases h
    rename_i st2 hlp; have ⟨hlt2, hpk2⟩ := expectLParen_pos_valid hpk1 hlp
    split at h; · cases h
    rename_i b st3 hb; have ⟨hlt3, hpk3⟩ := parseIRI_pos_valid hpk2 hb
    split at h; · cases h
    rename_i args st4 hm
    injection h with h'; injection h' with _ h2; subst h2
    -- Need progress of `parseManyUntilRParenGo`
    have hprog : ∀ {n : Nat} {sx sy : ParseState} {acc : Array SWRL.DArg} {xs : List SWRL.DArg}
        (hpkx : PeekValid len sx), len - sx.pos ≤ n →
        parseManyUntilRParenGo FunctionalSyntaxFast.parseSWRLDArg src len
          (fun _ _ _ hpk' h => parseSWRLDArg_pos_valid hpk' h) sx hpkx acc = .ok (xs, sy) →
        len - sy.pos < len - sx.pos ∧ PeekValid len sy := by
      intro n; induction n with
      | zero =>
        intro sx sy acc xs hpkx hle hm'; rw [parseManyUntilRParenGo] at hm'
        split at hm'; · cases hm'
        · rename_i t1 s1 hp1; have ⟨heq1, hpk1', htok1⟩ := peek_pos_valid hpkx hp1
          dsimp only at hm'; split at hm'
          · have := hpk1' t1 (htok1 t1 rfl); omega
          · split at hm'; · cases hm'
            rename_i x s2 hx; have ⟨hlt2, _⟩ := parseSWRLDArg_pos_valid hpk1' hx; omega
        · cases hm'
      | succ n ih =>
        intro sx sy acc xs hpkx hle hm'; rw [parseManyUntilRParenGo] at hm'
        split at hm'; · cases hm'
        · rename_i t1 s1 hp1; have ⟨heq1, hpk1', htok1⟩ := peek_pos_valid hpkx hp1
          dsimp only at hm'; split at hm'
          · injection hm' with hm1; injection hm1 with _ h2; subst h2
            have := hpk1' t1 (htok1 t1 rfl); exact ⟨by dsimp; omega, fun _ ht => by cases ht⟩
          · split at hm'; · cases hm'
            rename_i x s2 hx; have ⟨hlt2, hpk2'⟩ := parseSWRLDArg_pos_valid hpk1' hx
            have ⟨hlt3, hpk3'⟩ := ih hpk2' (by omega) hm'; exact ⟨by omega, hpk3'⟩
        · cases hm'
    have ⟨hlt4, hpk4⟩ := hprog hpk3 (Nat.le_refl _) hm
    exact ⟨by omega, hpk4⟩
  else
    split at h
    all_goals first | (rename_i hm; exact False.elim (by simp [hm] at *)) | cases h

theorem parseSWRLAtomsGo_sim {src : String} {len : Nat} {docId : String} :
    ∀ {n : Nat} {stF : ParseState} {cs : List Char} {stR : ExpandState}
      (hrel : StreamStateRel src len stF cs stR), stF.docId = docId →
      len - stF.pos ≤ n → (acc : Array SWRL.SWRLAtom) →
      SimStep src len docId cs stR
        (parseSWRLAtomsGo src len stF hrel.peekValid acc)
        (fun ts => FunctionalSyntax.parseManyUntilRParen (FunctionalSyntax.parseSWRLAtom docId)
          (fun _ _ _ _ _ => ref_parseSWRLAtom_len_lt) acc.toList.reverse ts stR) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro stF cs stR hrel hdoc hle acc
    have ⟨hp_ok, _⟩ := peek_rel hrel
    cases hp : peek src len stF with
    | error e =>
      have hEqF : parseSWRLAtomsGo src len stF hrel.peekValid acc = .error e := by
        rw [parseSWRLAtomsGo.eq_def]; split
        · rename_i e' h'; rw [hp] at h'; injection h' with he; subst he; rfl
        · rename_i _ _ h'; rw [hp] at h'; cases h'
        · rename_i _ h'; rw [hp] at h'; cases h'
      rw [hEqF]; exact simStep_of_peek_error hrel hp
    | ok pr =>
      rcases pr with ⟨opt, st1⟩
      obtain ⟨hrel1, hdoc1, _, hp_some⟩ := hp_ok opt st1 hp
      have hdoc1' : st1.docId = docId := by rw [hdoc1, hdoc]
      have hpeq1 := peek_pos_eq hp
      cases opt with
      | none =>
        have hEqF : parseSWRLAtomsGo src len stF hrel.peekValid acc =
            .error "unexpected end of Functional Syntax input" := by
          rw [parseSWRLAtomsGo.eq_def]; split
          · rename_i _ h'; rw [hp] at h'; cases h'
          · rename_i _ _ h'; rw [hp] at h'; cases h'
          · rfl
        rw [hEqF]
        have hr_nil : FunctionalSyntax.parseManyUntilRParen (FunctionalSyntax.parseSWRLAtom docId)
            (fun _ _ _ _ _ => ref_parseSWRLAtom_len_lt) acc.toList.reverse [] stR =
            .error "unexpected end of input (expected SWRL atom)" := by
          rw [FunctionalSyntax.parseManyUntilRParen.eq_def]; rfl
        exact simStep_of_peek_none_error hrel hp hr_nil (ne_iriExpansionError_of_char0 (by decide))
      | some tok =>
        obtain ⟨hpk1, restCs, href, _, htwf⟩ := hp_some tok rfl
        by_cases hrp : (tok.kind == .rparen) = true
        · have htref : tokToRef src tok = .rparen := by unfold tokToRef; rw [tokKind_eq_of_beq hrp]
          obtain ⟨restCs', href', _, hrel2⟩ := consumePeeked_rel hrel1 hpk1
          rw [htref] at href'
          have hEqF : parseSWRLAtomsGo src len stF hrel.peekValid acc =
              .ok (acc.toList, { st1 with pos := tok.nextPos, peeked := none }) := by
            rw [parseSWRLAtomsGo.eq_def]; split
            · rename_i _ h'; rw [hp] at h'; cases h'
            · rename_i t' s' h'; rw [hp] at h'; injection h' with h''; injection h'' with ht hs
              injection ht with ht'; subst ht'; subst hs; simp [hrp]
            · rename_i _ h'; rw [hp] at h'; cases h'
          rw [hEqF]
          have hdoc2 : ({ st1 with pos := tok.nextPos, peeked := none } : ParseState).docId = docId := hdoc1'
          have hpure : SimStep src len docId restCs' stR
              (.ok (acc.toList, { st1 with pos := tok.nextPos, peeked := none }))
              (fun rem => .ok (acc.toList, rem, stR)) := by
            rw [← hdoc2]; exact simStep_pure hrel2 acc.toList
          exact simStep_after_peek href' hpure fun rem => by
            rw [FunctionalSyntax.parseManyUntilRParen.eq_def]; simp
        · have hrpf : (tok.kind == .rparen) = false := Bool.eq_false_iff.mpr hrp
          have hnrp : tokToRef src tok ≠ .rparen := fun h =>
            hrp (by rw [tokKind_of_tokToRef htwf h]; rfl)
          have hEqF : parseSWRLAtomsGo src len stF hrel.peekValid acc =
              match ha : FunctionalSyntaxFast.parseSWRLAtom src len st1 hrel1.peekValid with
              | .error e => .error e
              | .ok (a, st2) =>
                parseSWRLAtomsGo src len st2 (parseSWRLAtom_pos_valid hrel1.peekValid ha).2 (acc.push a) := by
            rw [parseSWRLAtomsGo.eq_def]; split
            · rename_i _ h'; rw [hp] at h'; cases h'
            · rename_i t' s' h'; rw [hp] at h'; injection h' with h''; injection h'' with ht hs
              injection ht with ht'; subst ht'; subst hs
              simp only [hrpf, Bool.false_eq_true, ↓reduceIte]
              split
              · rename_i e ha; split
                · rename_i e' ha'; rw [ha] at ha'; injection ha' with he; subst he; rfl
                · rename_i _ _ ha'; rw [ha] at ha'; cases ha'
              · rename_i a s2 ha; split
                · rename_i _ ha'; rw [ha] at ha'; cases ha'
                · rename_i a' s2' ha'; rw [ha] at ha'; injection ha' with h''; injection h'' with ha'' hs2
                  subst ha''; subst hs2; rfl
            · rename_i _ h'; rw [hp] at h'; cases h'
          have hbind := simStep_dep_bind
            (resF := parseSWRLAtomsGo src len stF hrel.peekValid acc)
            (parseSWRLAtom_sim hrel1 hdoc1')
            (fun e ha => by
              rw [hEqF]; split
              · rename_i e' ha'; rw [ha] at ha'; injection ha' with he; subst he; rfl
              · rename_i _ _ ha'; rw [ha] at ha'; cases ha')
            (fun a st2 cs2 stR2 ha hrel2 hdoc2 => by
              have hlt2 := (parseSWRLAtom_pos_valid hrel1.peekValid ha).1
              have hstepEq : parseSWRLAtomsGo src len stF hrel.peekValid acc =
                  parseSWRLAtomsGo src len st2 hrel2.peekValid (acc.push a) := by
                rw [hEqF]; split
                · rename_i _ ha'; rw [ha] at ha'; cases ha'
                · rename_i a' s2' ha'; rw [ha] at ha'; injection ha' with h''; injection h'' with ha'' hs2
                  subst ha''; subst hs2; rfl
              rw [hstepEq]
              have hrec := ih (len - st2.pos) (by omega) hrel2 hdoc2 (Nat.le_refl _) (acc.push a)
              have hacc : (acc.push a).toList.reverse = a :: acc.toList.reverse := by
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
              dsimp only; rw [FunctionalSyntax.parseManyUntilRParen.eq_def]
              cases htr : tokToRef src tok with
              | rparen => exact False.elim (hnrp htr)
              | _ =>
                rw [htr] at hr; dsimp only at hr ⊢
                cases ha : FunctionalSyntax.parseSWRLAtom docId (_ :: r0) stR with
                | error _ => rw [ha] at hr; cases hr
                | ok q => rcases q with ⟨_, _, _⟩; simpa [ha] using hr
          · cases ts with
            | nil => have hnone := tokenizeCharsGo_eq_nil_iff.mp htok; rw [href] at hnone; cases hnone
            | cons t0 r0 =>
              obtain ⟨_, href0, _⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
              rw [href] at href0; injection href0 with h1; injection h1 with h2; injection h2 with ht _
              subst ht
              have h2 := hbind.2 (tokToRef src tok :: r0) htok
              dsimp only; rw [FunctionalSyntax.parseManyUntilRParen.eq_def]
              cases htr : tokToRef src tok with
              | rparen => exact False.elim (hnrp htr)
              | _ =>
                rw [htr] at h2; dsimp only at h2 ⊢
                cases ha : FunctionalSyntax.parseSWRLAtom docId (_ :: r0) stR with
                | error _ => simpa [ha] using h2
                | ok q => rcases q with ⟨_, _, _⟩; simpa [ha] using h2

private theorem simStep_expectKwLParen {α : Type} {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId)
    {tag : KwTag} {kwStr : String} (htag : kwTagToString tag = some kwStr)
    {resF : Except String (α × ParseState)}
    {fR : List Token → Except String (α × List Token × ExpandState)}
    (hnextErr : ∀ e, nextTok src len stF = .error e → resF = .error e)
    (hkwNe : ∀ tok st1, nextTok src len stF = .ok (tok, st1) → tok.kw ≠ tag →
      ∃ eF, resF = .error eF)
    (hlpErr : ∀ tok st1 e, nextTok src len stF = .ok (tok, st1) → tok.kw = tag →
      expectLParen src len st1 = .error e → resF = .error e)
    (hcont : ∀ tok st1 st2 cs2, nextTok src len stF = .ok (tok, st1) → tok.kw = tag →
      expectLParen src len st1 = .ok ((), st2) →
      StreamStateRel src len st2 cs2 stR → st2.docId = docId →
      SimStep src len docId cs2 stR resF fR) :
    SimStep src len docId cs stR resF
      (fun ts => expectKwLParen kwStr ts >>= fR) := by
  have hne_err : s!"expected '{kwStr}(' in Functional Syntax" ≠ iriExpansionError :=
    fun h => ne_iriExpansionError_of_prefix (p := "expected '") ⟨by decide, by decide⟩
      (by simpa [toString, String.append_assoc] using h)
  have ⟨hn_ok, _⟩ := nextTok_rel hrel
  cases hn : nextTok src len stF with
  | error e =>
    rw [hnextErr e hn]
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
        exact simStep_of_peek_none_error hrel hp (by simp [expectKwLParen, bind, Except.bind]) hne_err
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
    by_cases hkw : tok.kw = tag
    · have htref := (tok_kw_eq_iff htwf tag kwStr htag).mp (beq_iff_eq.mpr hkw)
      rw [htref] at href
      refine simStep_after_peek href
        (simStep_lparen_dep (errNoLParen := s!"expected '{kwStr}(' in Functional Syntax")
          hrel1 hdoc1' hne_err
          (fun e hlp => hlpErr tok st1 e hn hkw hlp)
          (fun st2 cs2 hlp hrel2 hdoc2 => hcont tok st1 st2 cs2 hn hkw hlp hrel2 hdoc2))
        fun rem => by
          cases rem with
          | nil => simp [expectKwLParen, bind, Except.bind]
          | cons t r => cases t <;> simp [expectKwLParen, bind, Except.bind]
    · obtain ⟨eF, heF⟩ := hkwNe tok st1 hn hkw
      rw [heF]
      have hnotkw : tokToRef src tok ≠ .keyword kwStr := fun h =>
        hkw (kwTag_eq_of_beq ((tok_kw_eq_iff htwf tag kwStr htag).mpr h))
      refine simStep_after_peek_err href fun rem => ?_
      cases htr : tokToRef src tok with
      | keyword k =>
        cases rem with
        | nil => exact ⟨_, by simp [expectKwLParen, bind, Except.bind], hne_err⟩
        | cons t r =>
          cases t with
          | lparen =>
            have hk : (k == kwStr) = false := beq_false_of_ne (fun heq => hnotkw (by rw [htr, heq]))
            exact ⟨_, by simp [expectKwLParen, bind, Except.bind, hk], hne_err⟩
          | _ => exact ⟨_, by simp [expectKwLParen, bind, Except.bind], hne_err⟩
      | _ => exact ⟨_, by simp [expectKwLParen, bind, Except.bind], hne_err⟩

theorem parseSWRLRule_sim {src : String} {len : Nat} {docId : String}
    {stF : ParseState} {cs : List Char} {stR : ExpandState}
    (hrel : StreamStateRel src len stF cs stR) (hdoc : stF.docId = docId) :
    SimStep src len docId cs stR
      (parseSWRLRule src len stF hrel.peekValid)
      (fun ts => match ts with
        | .lparen :: rest => FunctionalSyntax.parseSWRLRuleBody docId rest stR
        | _ => .error "expected '(' after DLSafeRule") := by
  refine simStep_lparen_dep (errNoLParen := "expected '(' after DLSafeRule")
    hrel hdoc (ne_iriExpansionError_of_char0 (by decide))
    (fun e hlp1 => by
      unfold parseSWRLRule; split
      · rename_i e' h'; rw [hlp1] at h'; injection h' with he; subst he; rfl
      · rename_i _ h'; rw [hlp1] at h'; cases h')
    (fun st1 cs1 hlp1 hrel1 hdoc1 => ?_)
  have hsa := skipAnnotations_sim hrel1
  rw [hdoc1] at hsa
  have hstep := simStep_dep_bind
    (resF := parseSWRLRule src len stF hrel.peekValid)
    (fR := fun _ rem0 st0 =>
      expectKwLParen "Body" rem0 >>= fun rem1 =>
      FunctionalSyntax.parseManyUntilRParen (FunctionalSyntax.parseSWRLAtom docId)
        (fun _ _ _ _ _ => ref_parseSWRLAtom_len_lt) [] rem1 st0 >>= fun (body, rem2, st1) =>
      expectKwLParen "Head" rem2 >>= fun rem3 =>
      FunctionalSyntax.parseManyUntilRParen (FunctionalSyntax.parseSWRLAtom docId)
        (fun _ _ _ _ _ => ref_parseSWRLAtom_len_lt) [] rem3 st1 >>= fun (head, rem4, st2) =>
      expectRParenTok "DLSafeRule" rem4 >>= fun rem5 =>
      .ok ({ body, head }, rem5, st2))
    hsa
    (fun e ha => by
      unfold parseSWRLRule; split
      · rename_i _ h'; rw [hlp1] at h'; cases h'
      · rename_i s1 h'; rw [hlp1] at h'; injection h' with h''; injection h'' with _ hs1; subst s1
        dsimp only; split
        · rename_i e' ha'; rw [ha] at ha'; injection ha' with he; subst he; rfl
        · rename_i _ ha'; rw [ha] at ha'; cases ha')
    (fun _ st2 cs2 stR2 ha hrel2 hdoc2 => ?_)
  · refine simStep_congr_ref hstep fun ts => ?_
    unfold FunctionalSyntax.parseSWRLRuleBody; simp only [bind, Except.bind]
    cases FunctionalSyntax.skipAnnotations ts with
    | error _ => rfl | ok rem0 => rfl
  · refine simStep_expectKwLParen hrel2 hdoc2 (tag := .kwBody) (kwStr := "Body") rfl
      (fun e hbn => by
        unfold parseSWRLRule; split
        · rename_i _ h'; rw [hlp1] at h'; cases h'
        · rename_i s1 h'; rw [hlp1] at h'; injection h' with h''; injection h'' with _ hs1; subst hs1
          dsimp only; split
          · rename_i _ ha'; rw [ha] at ha'; cases ha'
          · rename_i s2 ha'; rw [ha] at ha'; injection ha' with h''; injection h'' with _ hs2; subst hs2
            split
            · rename_i e' hbn'; rw [hbn] at hbn'; injection hbn' with he; subst he; rfl
            · rename_i _ _ hbn'; rw [hbn] at hbn'; cases hbn')
      (fun btok st3 hbn hne => by
        refine ⟨s!"expected 'Body' in DLSafeRule, got {tokRepr src btok}", ?_⟩
        unfold parseSWRLRule; split
        · rename_i _ h'; rw [hlp1] at h'; cases h'
        · rename_i s1 h'; rw [hlp1] at h'; injection h' with h''; injection h'' with _ hs1; subst hs1
          dsimp only; split
          · rename_i _ ha'; rw [ha] at ha'; cases ha'
          · rename_i s2 ha'; rw [ha] at ha'; injection ha' with h''; injection h'' with _ hs2; subst hs2
            split
            · rename_i _ hbn'; rw [hbn] at hbn'; cases hbn'
            · rename_i b' s3 hbn'; rw [hbn] at hbn'; injection hbn' with h''; injection h'' with hb hs3
              subst hb; subst hs3
              have hne' : (btok.kw != .kwBody) = true := bne_iff_ne.mpr hne
              simp [hne'])
      (fun btok st3 e hbn hkw hlp2 => by
        unfold parseSWRLRule; split
        · rename_i _ h'; rw [hlp1] at h'; cases h'
        · rename_i s1 h'; rw [hlp1] at h'; injection h' with h''; injection h'' with _ hs1; subst hs1
          dsimp only; split
          · rename_i _ ha'; rw [ha] at ha'; cases ha'
          · rename_i s2 ha'; rw [ha] at ha'; injection ha' with h''; injection h'' with _ hs2; subst hs2
            split
            · rename_i _ hbn'; rw [hbn] at hbn'; cases hbn'
            · rename_i b' s3 hbn'; rw [hbn] at hbn'; injection hbn' with h''; injection h'' with hb hs3
              subst hb; subst hs3; simp only [hkw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              split
              · rename_i e' h2; rw [hlp2] at h2; injection h2 with he; subst he; rfl
              · rename_i _ h2; rw [hlp2] at h2; cases h2)
      (fun btok st3 st4 cs4 hbn hkw hlp2 hrel4 hdoc4 => ?_)
    have hstepB := simStep_dep_bind
      (resF := parseSWRLRule src len stF hrel.peekValid)
      (fR := fun body rem2 st1 =>
        expectKwLParen "Head" rem2 >>= fun rem3 =>
        FunctionalSyntax.parseManyUntilRParen (FunctionalSyntax.parseSWRLAtom docId)
          (fun _ _ _ _ _ => ref_parseSWRLAtom_len_lt) [] rem3 st1 >>= fun (head, rem4, st2) =>
        expectRParenTok "DLSafeRule" rem4 >>= fun rem5 =>
        .ok ({ body, head }, rem5, st2))
      (parseSWRLAtomsGo_sim hrel4 hdoc4 (Nat.le_refl _) #[])
      (fun e hb => by
        unfold parseSWRLRule; split
        · rename_i _ h'; rw [hlp1] at h'; cases h'
        · rename_i s1 h'; rw [hlp1] at h'; injection h' with h''; injection h'' with _ hs1; subst hs1
          dsimp only; split
          · rename_i _ ha'; rw [ha] at ha'; cases ha'
          · rename_i s2 ha'; rw [ha] at ha'; injection ha' with h''; injection h'' with _ hs2; subst hs2
            split
            · rename_i _ hbn'; rw [hbn] at hbn'; cases hbn'
            · rename_i b' s3 hbn'; rw [hbn] at hbn'; injection hbn' with h''; injection h'' with hb hs3
              subst hb; subst hs3; simp only [hkw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              split
              · rename_i _ h2; rw [hlp2] at h2; cases h2
              · rename_i s4 h2; rw [hlp2] at h2; injection h2 with h2'; injection h2' with _ hs4; subst hs4
                split
                · rename_i e' hb'; rw [hb] at hb'; injection hb' with he; subst he; rfl
                · rename_i _ _ hb'; rw [hb] at hb'; cases hb')
      (fun body st5 cs5 stR5 hb hrel5 hdoc5 => ?_)
    · refine simStep_congr_ref hstepB fun ts => ?_
      simp only [bind, Except.bind, List.reverse_nil]
      cases FunctionalSyntax.parseManyUntilRParen (FunctionalSyntax.parseSWRLAtom docId)
        (fun _ _ _ _ _ => ref_parseSWRLAtom_len_lt) [] ts stR2 with
      | error _ => rfl | ok q => rcases q with ⟨_, _, _⟩; rfl
    · refine simStep_expectKwLParen hrel5 hdoc5 (tag := .kwHead) (kwStr := "Head") rfl
        (fun e hhn => by
          unfold parseSWRLRule; split
          · rename_i _ h'; rw [hlp1] at h'; cases h'
          · rename_i s1 h'; rw [hlp1] at h'; injection h' with h''; injection h'' with _ hs1; subst hs1
            dsimp only; split
            · rename_i _ ha'; rw [ha] at ha'; cases ha'
            · rename_i s2 ha'; rw [ha] at ha'; injection ha' with h''; injection h'' with _ hs2; subst hs2
              split
              · rename_i _ hbn'; rw [hbn] at hbn'; cases hbn'
              · rename_i b' s3 hbn'; rw [hbn] at hbn'; injection hbn' with h''; injection h'' with hb hs3
                subst hb; subst hs3; simp only [hkw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                split
                · rename_i _ h2; rw [hlp2] at h2; cases h2
                · rename_i s4 h2; rw [hlp2] at h2; injection h2 with h2'; injection h2' with _ hs4; subst hs4
                  split
                  · rename_i _ hb'; rw [hb] at hb'; cases hb'
                  · rename_i bd' s5 hb'; rw [hb] at hb'; injection hb' with h3; injection h3 with hbd hs5
                    subst hbd; subst hs5; split
                    · rename_i e' hhn'; rw [hhn] at hhn'; injection hhn' with he; subst he; rfl
                    · rename_i _ _ hhn'; rw [hhn] at hhn'; cases hhn')
        (fun htok st6 hhn hne => by
          refine ⟨s!"expected 'Head' in DLSafeRule, got {tokRepr src htok}", ?_⟩
          unfold parseSWRLRule; split
          · rename_i _ h'; rw [hlp1] at h'; cases h'
          · rename_i s1 h'; rw [hlp1] at h'; injection h' with h''; injection h'' with _ hs1; subst hs1
            dsimp only; split
            · rename_i _ ha'; rw [ha] at ha'; cases ha'
            · rename_i s2 ha'; rw [ha] at ha'; injection ha' with h''; injection h'' with _ hs2; subst hs2
              split
              · rename_i _ hbn'; rw [hbn] at hbn'; cases hbn'
              · rename_i b' s3 hbn'; rw [hbn] at hbn'; injection hbn' with h''; injection h'' with hb hs3
                subst hb; subst hs3; simp only [hkw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                split
                · rename_i _ h2; rw [hlp2] at h2; cases h2
                · rename_i s4 h2; rw [hlp2] at h2; injection h2 with h2'; injection h2' with _ hs4; subst hs4
                  split
                  · rename_i _ hb'; rw [hb] at hb'; cases hb'
                  · rename_i bd' s5 hb'; rw [hb] at hb'; injection hb' with h3; injection h3 with hbd hs5
                    subst hbd; subst hs5; split
                    · rename_i _ hhn'; rw [hhn] at hhn'; cases hhn'
                    · rename_i h' s6 hhn'; rw [hhn] at hhn'; injection hhn' with h4; injection h4 with hh hs6
                      subst hh; subst hs6
                      have hne' : (htok.kw != .kwHead) = true := bne_iff_ne.mpr hne
                      simp [hne'])
        (fun htok st6 e hhn hkwH hlp3 => by
          unfold parseSWRLRule; split
          · rename_i _ h'; rw [hlp1] at h'; cases h'
          · rename_i s1 h'; rw [hlp1] at h'; injection h' with h''; injection h'' with _ hs1; subst hs1
            dsimp only; split
            · rename_i _ ha'; rw [ha] at ha'; cases ha'
            · rename_i s2 ha'; rw [ha] at ha'; injection ha' with h''; injection h'' with _ hs2; subst hs2
              split
              · rename_i _ hbn'; rw [hbn] at hbn'; cases hbn'
              · rename_i b' s3 hbn'; rw [hbn] at hbn'; injection hbn' with h''; injection h'' with hb hs3
                subst hb; subst hs3; simp only [hkw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                split
                · rename_i _ h2; rw [hlp2] at h2; cases h2
                · rename_i s4 h2; rw [hlp2] at h2; injection h2 with h2'; injection h2' with _ hs4; subst hs4
                  split
                  · rename_i _ hb'; rw [hb] at hb'; cases hb'
                  · rename_i bd' s5 hb'; rw [hb] at hb'; injection hb' with h3; injection h3 with hbd hs5
                    subst hbd; subst hs5; split
                    · rename_i _ hhn'; rw [hhn] at hhn'; cases hhn'
                    · rename_i h' s6 hhn'; rw [hhn] at hhn'; injection hhn' with h4; injection h4 with hh hs6
                      subst hh; subst hs6; simp only [hkwH, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                      split
                      · rename_i e' h3'; rw [hlp3] at h3'; injection h3' with he; subst he; rfl
                      · rename_i _ h3'; rw [hlp3] at h3'; cases h3')
        (fun htok st6 st7 cs7 hhn hkwH hlp3 hrel7 hdoc7 => ?_)
      have hEqF : parseSWRLRule src len stF hrel.peekValid =
          (parseSWRLAtomsGo src len st7 hrel7.peekValid #[] >>= fun (head, st8) =>
           match expectRParen src len st8 with
           | .error e => .error e
           | .ok ((), st9) => .ok ({ body, head }, st9)) := by
        unfold parseSWRLRule; split
        · rename_i _ h'; rw [hlp1] at h'; cases h'
        · rename_i s1 h'; rw [hlp1] at h'; injection h' with h''; injection h'' with _ hs1; subst hs1
          dsimp only; split
          · rename_i _ ha'; rw [ha] at ha'; cases ha'
          · rename_i s2 ha'; rw [ha] at ha'; injection ha' with h''; injection h'' with _ hs2; subst hs2
            split
            · rename_i _ hbn'; rw [hbn] at hbn'; cases hbn'
            · rename_i b' s3 hbn'; rw [hbn] at hbn'; injection hbn' with h''; injection h'' with hb hs3
              subst hb; subst hs3; simp only [hkw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              split
              · rename_i _ h2; rw [hlp2] at h2; cases h2
              · rename_i s4 h2; rw [hlp2] at h2; injection h2 with h2'; injection h2' with _ hs4; subst hs4
                split
                · rename_i _ hb'; rw [hb] at hb'; cases hb'
                · rename_i bd' s5 hb'; rw [hb] at hb'; injection hb' with h3; injection h3 with hbd hs5
                  subst hbd; subst hs5; split
                  · rename_i _ hhn'; rw [hhn] at hhn'; cases hhn'
                  · rename_i h' s6 hhn'; rw [hhn] at hhn'; injection hhn' with h4; injection h4 with hh hs6
                    subst hh; subst hs6; simp only [hkwH, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                    split
                    · rename_i _ h3'; rw [hlp3] at h3'; cases h3'
                    · rename_i s7 h3'; rw [hlp3] at h3'; injection h3' with h4'; injection h4' with _ hs7; subst hs7
                      simp only [bind, Except.bind]
                      cases parseSWRLAtomsGo src len st7 hrel7.peekValid #[] with
                      | error _ => rfl | ok q => rcases q with ⟨_, _⟩; rfl
      rw [hEqF]
      have hchain := simStep_bind (parseSWRLAtomsGo_sim hrel7 hdoc7 (Nat.le_refl _) #[])
        fun head st8 cs8 stR8 hrel8 hdoc8 =>
          simStep_close_rparen (ctx := "DLSafeRule") hrel8 hdoc8 ({ body, head } : SWRL.SWRLRule)
      refine simStep_congr_ref hchain fun ts => ?_
      simp only [bind, Except.bind, List.reverse_nil]
      cases FunctionalSyntax.parseManyUntilRParen (FunctionalSyntax.parseSWRLAtom docId)
        (fun _ _ _ _ _ => ref_parseSWRLAtom_len_lt) [] ts stR5 with
      | error _ => rfl
      | ok q => rcases q with ⟨_, rem4, _⟩; dsimp only; cases expectRParenTok "DLSafeRule" rem4 <;> rfl

end Sabrina.OWL2.FunctionalSyntaxFast.Proofs