/-
Copyright (c) 2026 SABRINA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Proofs.Frontend.IO.FunctionalSyntaxFastSplitMono
import Proofs.Frontend.IO.FunctionalSyntaxComplete

/-!
# FunctionalSyntaxFast Chunk Splitting & Parallel Equivalence (Step B3d)

Proves that `scanChunkBoundaries`, `buildChunkRanges`, `parseBodyChunk`, `collectChunkResultsGo`,
and `concatChunksToList` agree with the sequential path (and therefore with
`FunctionalSyntax.parseDocumentWithId`) for every input string, worker count, and chunk threshold:
- `ChunkClean`: lexical unit decomposition matching `scanChunkBoundariesGo`, with
  `tokenizeCharsGo_append_of_chunkClean` and `tokenizeCharsGo_concat_chunks`.
- `scanChunkBoundaries_spec`: every returned `(splits, bodyEnd)` partitions the body into
  UTF-8-aligned `ChunkClean` slices where all interior chunks end at top-level `)` and `bodyEnd`
  is the closing `)` of `Ontology(...)`.
- `parseBodyChunk_sound`: whenever `parseBodyChunk` succeeds on a slice, the slice tokenizes and
  satisfies `RefBodyItems` with exact output lists and `iriBudget` tracking.
- `parseDocumentWithIdWith_ok_iff` and `parseDocumentWithIdWith_budget_err`: exact equivalence of
  `FunctionalSyntaxFast.parseDocumentWithIdWith` with `FunctionalSyntax.parseDocumentWithId` for
  all `numWorkers`, `minBytes`, and `minChunkBytes`.
-/

namespace Sabrina.OWL2.FunctionalSyntaxFast.Proofs

open Sabrina.OWL2
open Sabrina.OWL2.ByteScan (rawExtract byteAt isAsciiWS)
open Sabrina.OWL2.FunctionalSyntax
  (Token PrefixMap ExpandState ParsedBodyItem ParsedDocument EntityDecl AnnotationAxiom expectRParenTok
   iriExpansionError defaultPrefixes iriExpansionBudget)
open Sabrina.OWL2.FunctionalSyntaxFast

/-! ### 1. `ChunkClean` and Token Concatenation Across Chunk Boundaries -/

/-- Valid string-literal body (between opening `"` and closing `"`) matching `scanChunkSkipStr`:
    only `\"` and `\\` escapes, and no unescaped `"` or `\`. -/
inductive ChunkStrInner : List Char → Prop where
  | nil : ChunkStrInner []
  | esc {c : Char} {r : List Char} (hc : c = '"' ∨ c = '\\') (hr : ChunkStrInner r) :
      ChunkStrInner ('\\' :: c :: r)
  | char {c : Char} {r : List Char} (h1 : c ≠ '"') (h2 : c ≠ '\\') (hr : ChunkStrInner r) :
      ChunkStrInner (c :: r)

/-- Word-character predicate matching `wordByteClass != 0` in `scanChunkBoundariesGo` /
    `scanChunkSkipWord`: every non-ASCII code point plus every ASCII E2 local character. -/
def isChunkWordChar (c : Char) : Bool :=
  decide (0x80 ≤ c.toNat) || FunctionalSyntax.isE2LocalChar c

/-- Character slice composed of complete lexical units as scanned by `scanChunkBoundariesGo`. -/
inductive ChunkClean : List Char → Prop where
  | nil : ChunkClean []
  | ws {c : Char} {r : List Char}
      (hws : FunctionalSyntax.isWSChar c = true) (hr : ChunkClean r) :
      ChunkClean (c :: r)
  | iri {inner r : List Char}
      (hno : ∀ c ∈ inner, c ≠ '>') (hr : ChunkClean r) :
      ChunkClean ('<' :: (inner ++ '>' :: r))
  | str {inner r : List Char}
      (hstr : ChunkStrInner inner) (hr : ChunkClean r) :
      ChunkClean ('"' :: (inner ++ '"' :: r))
  | comment {body r : List Char} {nl : Char}
      (hnl : nl = '\n' ∨ nl = '\r') (hno : ∀ c ∈ body, c ≠ '\n' ∧ c ≠ '\r') (hr : ChunkClean r) :
      ChunkClean ('#' :: (body ++ nl :: r))
  | word {w r : List Char}
      (hne : w ≠ []) (hw : ∀ c ∈ w, isChunkWordChar c = true)
      (hbd : match r with | [] => True | d :: _ => isChunkWordChar d = false)
      (hr : ChunkClean r) :
      ChunkClean (w ++ r)
  | punct {c : Char} {r : List Char}
      (h1 : c ≠ '<') (h2 : c ≠ '"') (h3 : c ≠ '#')
      (h4 : FunctionalSyntax.isWSChar c = false)
      (h5 : isChunkWordChar c = false)
      (hr : ChunkClean r) :
      ChunkClean (c :: r)

private theorem char_eq_of_toNat_eq {a b : Char} (h : a.toNat = b.toNat) : a = b := by
  rw [← Char.ofNat_toNat a, ← Char.ofNat_toNat b, h]

private theorem getLast_append_singleton {α : Type} (l : List α) (a : α) :
    (l ++ [a]).getLast (by simp) = a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append]
    rw [List.getLast_cons (by simp)]; exact ih

private theorem dropWhileWS_len_le' (l : List Char) :
    (FunctionalSyntax.dropWhileWS l).length ≤ l.length := by
  induction l with
  | nil => simp [FunctionalSyntax.dropWhileWS]
  | cons c r ih =>
    unfold FunctionalSyntax.dropWhileWS; split
    · simp only [List.length_cons]; omega
    · exact Nat.le_refl _

private theorem skipCommentChars_len_le' {l r : List Char}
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

private theorem isE2LocalChar_of_langTagChar_ascii :
    ∀ n : Fin 128,
      FunctionalSyntax.isLangTagChar (Char.ofNat n.val) = true →
      FunctionalSyntax.isE2LocalChar (Char.ofNat n.val) = true := by
  decide

private theorem isE2LocalChar_of_langTagChar {c : Char}
    (h : FunctionalSyntax.isLangTagChar c = true) :
    FunctionalSyntax.isE2LocalChar c = true := by
  by_cases ha : c.toNat < 0x80
  · have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
    rw [← hc] at h ⊢
    exact isE2LocalChar_of_langTagChar_ascii ⟨c.toNat, ha⟩ h
  · exfalso
    by_cases h1 : c ≤ 'z'
    · have hle : c.toNat ≤ 'z'.toNat := h1
      have hz : 'z'.toNat = 122 := rfl
      omega
    · have h1' : decide (c ≤ 'z') = false := decide_eq_false h1
      have h2' : decide (c ≤ 'Z') = false := decide_eq_false (fun hle => h1 (Nat.le_trans hle (by decide)))
      have h3' : decide (c ≤ '9') = false := decide_eq_false (fun hle => h1 (Nat.le_trans hle (by decide)))
      have h4' : (c == '-') = false := beq_eq_false_iff_ne.mpr (fun heq => by subst heq; exact ha (by decide))
      simp [FunctionalSyntax.isLangTagChar, FunctionalSyntax.isAsciiAlphanum,
        FunctionalSyntax.isAsciiAlpha, FunctionalSyntax.isAsciiDigit, h1', h2', h3', h4'] at h

private theorem isChunkWordChar_nonAscii {c : Char} (hna : 0x80 ≤ c.toNat) :
    isChunkWordChar c = true := by
  simp [isChunkWordChar, hna]

private theorem isChunkWordChar_eq_isE2LocalChar_ascii {c : Char} (ha : c.toNat < 0x80) :
    isChunkWordChar c = FunctionalSyntax.isE2LocalChar c := by
  have hlt : ¬ (0x80 ≤ c.toNat) := by omega
  simp [isChunkWordChar, hlt]

private theorem isE2LocalChar_false_of_isChunkWordChar_false {c : Char}
    (h : isChunkWordChar c = false) : FunctionalSyntax.isE2LocalChar c = false := by
  unfold isChunkWordChar at h; simp only [Bool.or_eq_false_iff] at h; exact h.2

private theorem isChunkWordChar_of_langTagChar {c : Char}
    (h : FunctionalSyntax.isLangTagChar c = true) : isChunkWordChar c = true := by
  unfold isChunkWordChar; simp [isE2LocalChar_of_langTagChar h]

private theorem isBoundaryHead_false_of_isE2LocalChar_ascii :
    ∀ n : Fin 128,
      FunctionalSyntax.isE2LocalChar (Char.ofNat n.val) = true →
      FunctionalSyntax.isBoundaryHead [Char.ofNat n.val] = false := by
  decide

private theorem isBoundaryHead_false_of_isE2LocalChar {c : Char} {r : List Char}
    (h : FunctionalSyntax.isE2LocalChar c = true) :
    FunctionalSyntax.isBoundaryHead (c :: r) = false := by
  by_cases ha : c.toNat < 0x80
  · have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
    have h1 := isBoundaryHead_false_of_isE2LocalChar_ascii ⟨c.toNat, ha⟩ (by rwa [hc])
    rw [hc] at h1
    simpa [FunctionalSyntax.isBoundaryHead] using h1
  · exact isBoundaryHead_nonAscii (c := c) (by omega)

private theorem isBoundaryHead_false_of_isChunkWordChar {c : Char} {r : List Char}
    (h : isChunkWordChar c = true) :
    FunctionalSyntax.isBoundaryHead (c :: r) = false := by
  by_cases ha : c.toNat < 0x80
  · rw [isChunkWordChar_eq_isE2LocalChar_ascii ha] at h
    exact isBoundaryHead_false_of_isE2LocalChar h
  · exact isBoundaryHead_nonAscii (c := c) (by omega)

private theorem dropWhileWS_append_eq (a b : List Char) :
    FunctionalSyntax.dropWhileWS (a ++ b) =
      if FunctionalSyntax.dropWhileWS a = [] then FunctionalSyntax.dropWhileWS b
      else FunctionalSyntax.dropWhileWS a ++ b := by
  induction a with
  | nil => simp [FunctionalSyntax.dropWhileWS]
  | cons c r ih =>
    by_cases hws : FunctionalSyntax.isWSChar c = true
    · simp only [List.cons_append]
      conv => lhs; unfold FunctionalSyntax.dropWhileWS
      conv => rhs; arg 1; unfold FunctionalSyntax.dropWhileWS
      conv => rhs; arg 3; arg 1; unfold FunctionalSyntax.dropWhileWS
      simp only [hws, ↓reduceIte]; exact ih
    · simp only [List.cons_append]
      conv => lhs; unfold FunctionalSyntax.dropWhileWS
      conv => rhs; arg 1; unfold FunctionalSyntax.dropWhileWS
      conv => rhs; arg 3; arg 1; unfold FunctionalSyntax.dropWhileWS
      simp [Bool.eq_false_iff.mpr hws]

private theorem refSkipWSAndComments_dropWhileWS (cs : List Char) :
    refSkipWSAndComments (FunctionalSyntax.dropWhileWS cs) = refSkipWSAndComments cs := by
  induction cs with
  | nil => rfl
  | cons c r ih =>
    unfold FunctionalSyntax.dropWhileWS
    by_cases hws : FunctionalSyntax.isWSChar c = true
    · simp only [hws, ↓reduceIte]
      conv => rhs; unfold refSkipWSAndComments
      simp only [hws, ↓reduceIte]
    · simp [Bool.eq_false_iff.mpr hws]

private theorem skipCommentChars_append_of_noNL {body r suf : List Char} {nl : Char} {rem : List Char}
    (hnl : nl = '\n' ∨ nl = '\r') (hno : ∀ c ∈ body, c ≠ '\n' ∧ c ≠ '\r')
    (h : FunctionalSyntax.skipCommentChars (body ++ nl :: r) = .ok rem) :
    rem = nl :: r ∧ FunctionalSyntax.skipCommentChars (body ++ nl :: (r ++ suf)) = .ok (nl :: (r ++ suf)) := by
  induction body with
  | nil =>
    simp only [List.nil_append] at h ⊢
    unfold FunctionalSyntax.skipCommentChars at h ⊢
    rcases hnl with rfl | rfl <;>
      (simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte, Except.ok.injEq] at h ⊢
       exact ⟨h.symm, trivial⟩)
  | cons c tl ih =>
    simp only [List.cons_append] at h ⊢
    have ⟨hn1, hn2⟩ := hno c (List.mem_cons_self ..)
    have hnotnl : ((c == '\n') || (c == '\r')) = false := by
      simp [beq_eq_false_iff_ne, hn1, hn2]
    unfold FunctionalSyntax.skipCommentChars at h ⊢
    simp only [hnotnl, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h
    · rename_i hxml
      simp only [hxml, ↓reduceIte]
      exact ih (fun x hx => hno x (List.mem_cons_of_mem _ hx)) h
    · cases h

private theorem scanIRIChars_append_of_noGT {acc inner r suf out rem : List Char}
    (hno : ∀ c ∈ inner, c ≠ '>')
    (h : FunctionalSyntax.scanIRIChars acc (inner ++ '>' :: r) = .ok (out, rem)) :
    rem = r ∧ FunctionalSyntax.scanIRIChars acc (inner ++ '>' :: (r ++ suf)) = .ok (out, r ++ suf) := by
  induction inner generalizing acc with
  | nil =>
    simp only [List.nil_append] at h ⊢
    unfold FunctionalSyntax.scanIRIChars at h ⊢
    simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
    injection h with h1; injection h1 with ho hr; subst ho; exact ⟨hr.symm, rfl⟩
  | cons c tl ih =>
    simp only [List.cons_append] at h ⊢
    have hne : c ≠ '>' := hno c (List.mem_cons_self ..)
    have hbf : (c == '>') = false := beq_eq_false_iff_ne.mpr hne
    unfold FunctionalSyntax.scanIRIChars at h ⊢
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact ih (fun x hx => hno x (List.mem_cons_of_mem _ hx)) h

private theorem scanQuotedChars_append_of_strInner {acc inner r suf out rem : List Char}
    (hstr : ChunkStrInner inner)
    (h : FunctionalSyntax.scanQuotedChars acc (inner ++ '"' :: r) = .ok (out, rem)) :
    rem = r ∧ FunctionalSyntax.scanQuotedChars acc (inner ++ '"' :: (r ++ suf)) = .ok (out, r ++ suf) := by
  induction hstr generalizing acc with
  | nil =>
    simp only [List.nil_append] at h ⊢
    unfold FunctionalSyntax.scanQuotedChars at h ⊢
    simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
    injection h with h1; injection h1 with ho hr; subst ho; exact ⟨hr.symm, rfl⟩
  | @esc c tl hc htl ih =>
    simp only [List.cons_append] at h ⊢
    unfold FunctionalSyntax.scanQuotedChars at h ⊢
    rcases hc with rfl | rfl
    · simp only [show ('\\' == '"') = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih h
    · simp only [show ('\\' == '"') = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih h
  | @char c tl h1 h2 htl ih =>
    simp only [List.cons_append] at h ⊢
    have hb1 : (c == '"') = false := beq_eq_false_iff_ne.mpr h1
    have hb2 : (c == '\\') = false := beq_eq_false_iff_ne.mpr h2
    unfold FunctionalSyntax.scanQuotedChars at h ⊢
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h
    · rename_i hxml
      simp only [hxml, ↓reduceIte]
      exact ih h
    · cases h

private theorem spanE2Chars_of_word_boundary {acc w r suf out rem : List Char}
    (hw : ∀ c ∈ w, isChunkWordChar c = true)
    (hbd : match r with | [] => True | d :: _ => isChunkWordChar d = false)
    (hsp : FunctionalSyntax.spanE2Chars acc (w ++ r) = (out, rem))
    (hbh : FunctionalSyntax.isBoundaryHead rem = true)
    (hsuf : r ≠ [] ∨ ∀ d r', suf = d :: r' → FunctionalSyntax.isE2LocalChar d = false) :
    rem = r ∧ FunctionalSyntax.spanE2Chars acc (w ++ (r ++ suf)) = (out, r ++ suf) := by
  induction w generalizing acc with
  | nil =>
    simp only [List.nil_append] at hsp ⊢
    cases r with
    | nil =>
      simp only [FunctionalSyntax.spanE2Chars, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, rfl⟩
      rcases hsuf with hne | hs
      · exact False.elim (hne rfl)
      · refine ⟨rfl, ?_⟩
        cases suf with
        | nil => rfl
        | cons d r2 => unfold FunctionalSyntax.spanE2Chars; simp [hs d r2 rfl]
    | cons d r2 =>
      dsimp only at hbd
      have hne2 := isE2LocalChar_false_of_isChunkWordChar_false hbd
      simp only [List.cons_append]
      unfold FunctionalSyntax.spanE2Chars at hsp ⊢
      simp only [hne2, Bool.false_eq_true, ↓reduceIte] at hsp ⊢
      injection hsp with h1 h2; subst h1; subst h2; exact ⟨rfl, rfl⟩
  | cons c tl ih =>
    simp only [List.cons_append] at hsp ⊢
    by_cases he2 : FunctionalSyntax.isE2LocalChar c = true
    · unfold FunctionalSyntax.spanE2Chars at hsp ⊢
      simp only [he2, ↓reduceIte] at hsp ⊢
      exact ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hsp
    · have he2f : FunctionalSyntax.isE2LocalChar c = false := Bool.eq_false_iff.mpr he2
      unfold FunctionalSyntax.spanE2Chars at hsp
      simp only [he2f, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsp
      rcases hsp with ⟨_, rfl⟩
      have hbad := isBoundaryHead_false_of_isChunkWordChar (r := tl ++ r) (hw c (List.mem_cons_self ..))
      rw [hbad] at hbh; cases hbh

private theorem spanLangChars_of_word_boundary {acc w r suf out rem : List Char}
    (hw : ∀ c ∈ w, isChunkWordChar c = true)
    (hbd : match r with | [] => True | d :: _ => isChunkWordChar d = false)
    (hsp : FunctionalSyntax.spanLangChars acc (w ++ r) = (out, rem))
    (hbh : FunctionalSyntax.isBoundaryHead rem = true)
    (hsuf : r ≠ [] ∨ ∀ d r', suf = d :: r' → FunctionalSyntax.isLangTagChar d = false) :
    rem = r ∧ FunctionalSyntax.spanLangChars acc (w ++ (r ++ suf)) = (out, r ++ suf) := by
  induction w generalizing acc with
  | nil =>
    simp only [List.nil_append] at hsp ⊢
    cases r with
    | nil =>
      simp only [FunctionalSyntax.spanLangChars, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, rfl⟩
      rcases hsuf with hne | hs
      · exact False.elim (hne rfl)
      · refine ⟨rfl, ?_⟩
        cases suf with
        | nil => rfl
        | cons d r2 => unfold FunctionalSyntax.spanLangChars; simp [hs d r2 rfl]
    | cons d r2 =>
      dsimp only at hbd
      have hnl : FunctionalSyntax.isLangTagChar d = false := by
        cases h : FunctionalSyntax.isLangTagChar d with
        | false => rfl
        | true => have := isChunkWordChar_of_langTagChar h; rw [this] at hbd; cases hbd
      simp only [List.cons_append]
      unfold FunctionalSyntax.spanLangChars at hsp ⊢
      simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hsp ⊢
      injection hsp with h1 h2; subst h1; subst h2; exact ⟨rfl, rfl⟩
  | cons c tl ih =>
    simp only [List.cons_append] at hsp ⊢
    by_cases hl : FunctionalSyntax.isLangTagChar c = true
    · unfold FunctionalSyntax.spanLangChars at hsp ⊢
      simp only [hl, ↓reduceIte] at hsp ⊢
      exact ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hsp
    · have hlf : FunctionalSyntax.isLangTagChar c = false := Bool.eq_false_iff.mpr hl
      unfold FunctionalSyntax.spanLangChars at hsp
      simp only [hlf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsp
      rcases hsp with ⟨_, rfl⟩
      have hbad := isBoundaryHead_false_of_isChunkWordChar (r := tl ++ r) (hw c (List.mem_cons_self ..))
      rw [hbad] at hbh; cases hbh

private theorem spanLangChars_append_of_chunkClean {cs suf out rem : List Char}
    (hcl : ChunkClean cs)
    (hsp : FunctionalSyntax.spanLangChars [] cs = (out, rem))
    (hbh : FunctionalSyntax.isBoundaryHead rem = true)
    (hsuf : rem ≠ [] ∨ ∀ d r', suf = d :: r' → FunctionalSyntax.isLangTagChar d = false) :
    ChunkClean rem ∧ FunctionalSyntax.spanLangChars [] (cs ++ suf) = (out, rem ++ suf) := by
  cases hcl with
  | nil =>
    simp only [FunctionalSyntax.spanLangChars, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, rfl⟩
    rcases hsuf with hne | hs
    · exact False.elim (hne rfl)
    · refine ⟨.nil, ?_⟩
      cases suf with
      | nil => rfl
      | cons d r2 => unfold FunctionalSyntax.spanLangChars; simp [hs d r2 rfl]
  | @word w r hne hw hbd hr =>
    -- Prove `rem = r` directly from `spanLangChars_of_word_boundary`
    have hrem_eq : rem = r := by
      have ⟨heq, _⟩ := spanLangChars_of_word_boundary (suf := []) hw hbd hsp hbh
        (Or.inr (fun _ _ h => by cases h))
      exact heq
    subst hrem_eq
    have ⟨_, hsp2⟩ := spanLangChars_of_word_boundary (suf := suf) hw hbd hsp hbh hsuf
    rw [List.append_assoc]; exact ⟨hr, hsp2⟩
  | @ws c r hws hr =>
    have hnl : FunctionalSyntax.isLangTagChar c = false := by
      cases h : FunctionalSyntax.isLangTagChar c with
      | false => rfl
      | true =>
        have he2 := isE2LocalChar_of_langTagChar h
        have hbad := isBoundaryHead_false_of_isE2LocalChar (r := r) he2
        unfold FunctionalSyntax.isBoundaryHead at hbad
        simp [hws] at hbad
    unfold FunctionalSyntax.spanLangChars at hsp ⊢
    simp only [List.cons_append, hnl, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsp ⊢
    rcases hsp with ⟨rfl, rfl⟩; exact ⟨.ws hws hr, rfl, rfl⟩
  | @iri inner r hno hr =>
    unfold FunctionalSyntax.spanLangChars at hsp ⊢
    simp only [List.cons_append, show FunctionalSyntax.isLangTagChar '<' = false by decide,
      Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsp ⊢
    rcases hsp with ⟨rfl, rfl⟩; exact ⟨.iri hno hr, rfl, rfl⟩
  | @str inner r hstr hr =>
    unfold FunctionalSyntax.spanLangChars at hsp ⊢
    simp only [List.cons_append, show FunctionalSyntax.isLangTagChar '"' = false by decide,
      Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsp ⊢
    rcases hsp with ⟨rfl, rfl⟩; exact ⟨.str hstr hr, rfl, rfl⟩
  | @comment body r nl hnl hno hr =>
    unfold FunctionalSyntax.spanLangChars at hsp ⊢
    simp only [List.cons_append, show FunctionalSyntax.isLangTagChar '#' = false by decide,
      Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsp ⊢
    rcases hsp with ⟨rfl, rfl⟩; exact ⟨.comment hnl hno hr, rfl, rfl⟩
  | @punct c r h1 h2 h3 h4 h5 hr =>
    have hnl : FunctionalSyntax.isLangTagChar c = false := by
      cases h : FunctionalSyntax.isLangTagChar c with
      | false => rfl
      | true => have := isChunkWordChar_of_langTagChar h; rw [this] at h5; cases h5
    unfold FunctionalSyntax.spanLangChars at hsp ⊢
    simp only [List.cons_append, hnl, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsp ⊢
    rcases hsp with ⟨rfl, rfl⟩; exact ⟨.punct h1 h2 h3 h4 h5 hr, rfl, rfl⟩

private theorem refSkipWSAndComments_append_of_chunkClean {cs1 cs1' cs2 : List Char}
    (hcl : ChunkClean cs1) (h : refSkipWSAndComments cs1 = .ok cs1') :
    ChunkClean cs1' ∧
    match cs1' with
    | [] => refSkipWSAndComments (cs1 ++ cs2) = refSkipWSAndComments cs2
    | c :: r => refSkipWSAndComments (cs1 ++ cs2) = .ok (c :: (r ++ cs2)) := by
  induction hcl with
  | nil =>
    simp only [refSkipWSAndComments, Except.ok.injEq] at h
    subst h; exact ⟨.nil, rfl⟩
  | @ws c r hws hr ih =>
    unfold refSkipWSAndComments at h
    simp only [hws, ↓reduceIte, refSkipWSAndComments_dropWhileWS] at h
    obtain ⟨hcl', hres⟩ := ih h
    refine ⟨hcl', ?_⟩
    cases cs1' with
    | nil =>
      simp only [List.cons_append]
      conv => lhs; unfold refSkipWSAndComments
      simp only [hws, ↓reduceIte, refSkipWSAndComments_dropWhileWS]; exact hres
    | cons c' r' =>
      simp only [List.cons_append]
      conv => lhs; unfold refSkipWSAndComments
      simp only [hws, ↓reduceIte, refSkipWSAndComments_dropWhileWS]; exact hres
  | @comment body r nl hnl hno hr ih =>
    have hws_nl : FunctionalSyntax.isWSChar nl = true := by rcases hnl with rfl | rfl <;> decide
    conv at h => lhs; unfold refSkipWSAndComments
    simp only [show FunctionalSyntax.isWSChar '#' = false by decide, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte] at h
    cases hsc : FunctionalSyntax.skipCommentChars (body ++ nl :: r) with
    | error _ => rw [hsc] at h; cases h
    | ok rem =>
      rw [hsc] at h
      have ⟨hrem, hsc2⟩ := skipCommentChars_append_of_noNL (suf := cs2) hnl hno hsc
      subst hrem
      conv at h => lhs; unfold refSkipWSAndComments
      simp only [hws_nl, ↓reduceIte, refSkipWSAndComments_dropWhileWS] at h
      obtain ⟨hcl', hres⟩ := ih h
      refine ⟨hcl', ?_⟩
      have hstep : refSkipWSAndComments (('#' :: (body ++ nl :: r)) ++ cs2) = refSkipWSAndComments (r ++ cs2) := by
        rw [List.cons_append, List.append_assoc, List.cons_append]
        conv => lhs; unfold refSkipWSAndComments
        simp only [show FunctionalSyntax.isWSChar '#' = false by decide, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i _ h'; rw [hsc2] at h'; cases h'
        · rename_i rem2 h'; rw [hsc2] at h'; injection h' with h'; subst h'
          conv => lhs; unfold refSkipWSAndComments
          simp only [hws_nl, ↓reduceIte, refSkipWSAndComments_dropWhileWS]
      cases cs1' with
      | nil => rw [hstep]; exact hres
      | cons c' r' => rw [hstep]; exact hres
  | @iri inner r hno hr _ =>
    unfold refSkipWSAndComments at h
    simp only [show FunctionalSyntax.isWSChar '<' = false by decide,
      show ('<' == '#') = false by decide, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
    subst h
    refine ⟨.iri hno hr, ?_⟩
    simp only [List.cons_append, List.append_assoc]
    conv => lhs; unfold refSkipWSAndComments
    simp [show FunctionalSyntax.isWSChar '<' = false by decide, show ('<' == '#') = false by decide]
  | @str inner r hstr hr _ =>
    unfold refSkipWSAndComments at h
    simp only [show FunctionalSyntax.isWSChar '"' = false by decide,
      show ('"' == '#') = false by decide, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
    subst h
    refine ⟨.str hstr hr, ?_⟩
    simp only [List.cons_append, List.append_assoc]
    conv => lhs; unfold refSkipWSAndComments
    simp [show FunctionalSyntax.isWSChar '"' = false by decide, show ('"' == '#') = false by decide]
  | @word w r hne hw hbd hr _ =>
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons c tl =>
      have hc := hw c (List.mem_cons_self ..)
      have hnotws : FunctionalSyntax.isWSChar c = false := by
        cases hw0 : FunctionalSyntax.isWSChar c with
        | false => rfl
        | true =>
          have hbad := isBoundaryHead_false_of_isChunkWordChar (r := tl ++ r) hc
          unfold FunctionalSyntax.isBoundaryHead at hbad; simp [hw0] at hbad
      have hnothash : (c == '#') = false := by
        cases hh0 : (c == '#') with
        | false => rfl
        | true =>
          have := beq_iff_eq.mp hh0; subst this; exact absurd hc (by decide)
      simp only [List.cons_append] at h
      unfold refSkipWSAndComments at h
      simp only [hnotws, hnothash, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      refine ⟨.word hne hw hbd hr, ?_⟩
      simp only [List.cons_append, List.append_assoc]
      conv => lhs; unfold refSkipWSAndComments
      simp [hnotws, hnothash]
  | @punct c r h1 h2 h3 h4 h5 hr _ =>
    have hnothash : (c == '#') = false := beq_eq_false_iff_ne.mpr h3
    unfold refSkipWSAndComments at h
    simp only [h4, hnothash, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
    subst h
    refine ⟨.punct h1 h2 h3 h4 h5 hr, ?_⟩
    simp only [List.cons_append]
    conv => lhs; unfold refSkipWSAndComments
    simp [h4, hnothash]

private theorem append_singleton_eq_cons_append {α : Type} {a : α} {xs ys : List α} {x : α}
    (h : xs ++ [a] = x :: ys) (hne : a ≠ x ∨ ys ≠ []) :
    ∃ pre, ys = pre ++ [a] := by
  cases xs with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rcases hne with h1 | h2
    · exact False.elim (h1 rfl)
    · exact False.elim (h2 rfl)
  | cons c tl =>
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨tl, rfl⟩

private theorem list_eq_dropLast_append_last {α : Type} :
    ∀ (l : List α) (hne : l ≠ []), l = l.dropLast ++ [l.getLast hne]
  | [], hne => False.elim (hne rfl)
  | [_], _ => rfl
  | x :: y :: rest, _ => by
    have ih := list_eq_dropLast_append_last (y :: rest) (List.cons_ne_nil _ _)
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y rest),
      List.getLast_cons (List.cons_ne_nil y rest), List.cons_append]
    exact congrArg (x :: ·) ih

private theorem append_singleton_eq_append {α : Type} {a : α} {xs u ys : List α}
    (h : xs ++ [a] = u ++ ys) (hlast : ∀ pre, u ≠ pre ++ [a]) :
    ∃ pre, ys = pre ++ [a] := by
  cases ys with
  | nil =>
    simp only [List.append_nil] at h
    exact False.elim (hlast xs h.symm)
  | cons y yr =>
    have hlen : (xs ++ [a]).getLast (by simp) = (u ++ (y :: yr)).getLast (by simp) := by
      simp [h]
    rw [getLast_append_singleton, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlen
    have hne : y :: yr ≠ [] := List.cons_ne_nil _ _
    exact ⟨(y :: yr).dropLast, by rw [hlen]; exact list_eq_dropLast_append_last (y :: yr) hne⟩

private theorem chunkClean_cons_punct {c : Char} {r : List Char}
    (h1 : c ≠ '<') (h2 : c ≠ '"') (h3 : c ≠ '#')
    (h4 : FunctionalSyntax.isWSChar c = false)
    (h5 : isChunkWordChar c = false)
    (hcl : ChunkClean (c :: r)) : ChunkClean r := by
  generalize hl : c :: r = l at hcl
  cases hcl with
  | nil => cases hl
  | ws hws' _ => injection hl with hc _; subst hc; rw [h4] at hws'; cases hws'
  | iri _ _ => injection hl with hc _; exact False.elim (h1 hc)
  | str _ _ => injection hl with hc _; exact False.elim (h2 hc)
  | comment _ _ _ => injection hl with hc _; exact False.elim (h3 hc)
  | @word w _ hne hw' _ _ =>
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons ch _ =>
      simp only [List.cons_append, List.cons.injEq] at hl
      rcases hl with ⟨rfl, _⟩
      have := hw' c (List.mem_cons_self ..); rw [h5] at this; cases this
  | punct _ _ _ _ _ hr2 => injection hl with _ hr'; subst hr'; exact hr2

/-- Core single-token append lemma under `ChunkClean`. -/
private theorem refScanNext_append_of_chunkClean {cs1 rest1 cs2 : List Char} {t : Token}
    (hcl : ChunkClean cs1)
    (h : refScanNext cs1 = .ok (some (t, rest1)))
    (hcond : (∃ pre, cs1 = pre ++ [')']) ∨ (∃ after, cs2 = ')' :: after)) :
    ChunkClean rest1 ∧
    (rest1 = [] ∨ (∃ pre, rest1 = pre ++ [')']) ∨ (∃ after, cs2 = ')' :: after)) ∧
    refScanNext (cs1 ++ cs2) = .ok (some (t, rest1 ++ cs2)) := by
  unfold refScanNext at h ⊢
  cases hsk : refSkipWSAndComments cs1 with
  | error _ => rw [hsk] at h; cases h
  | ok cs1' =>
    rw [hsk] at h; dsimp only at h
    obtain ⟨hcl', hsk2⟩ := refSkipWSAndComments_append_of_chunkClean (cs2 := cs2) hcl hsk
    -- If `cs1` ends with `')'`, then `cs1'` also ends with `')'` (since `refSkipWSAndComments`
    -- only strips WS and `#...(\n|\r)` comments).
    have hcond' : (∃ pre, cs1' = pre ++ [')']) ∨ (∃ after, cs2 = ')' :: after) := by
      rcases hcond with ⟨pre, hpre⟩ | ha
      · left
        clear hsk2 h hcl'
        induction hcl generalizing pre with
        | nil => cases pre <;> simp at hpre
        | @ws c r hws hr ih =>
          unfold refSkipWSAndComments at hsk
          simp only [hws, ↓reduceIte, refSkipWSAndComments_dropWhileWS] at hsk
          have hne : ')' ≠ c ∨ r ≠ [] := Or.inl (fun heq => by subst heq; simp [FunctionalSyntax.isWSChar] at hws)
          obtain ⟨pre', hr'⟩ := append_singleton_eq_cons_append hpre.symm hne
          exact ih hsk pre' hr'
        | @comment body r nl hnl hno hr ih =>
          have hws_nl : FunctionalSyntax.isWSChar nl = true := by rcases hnl with rfl | rfl <;> decide
          conv at hsk => lhs; unfold refSkipWSAndComments
          simp only [show FunctionalSyntax.isWSChar '#' = false by decide, beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte] at hsk
          cases hsc : FunctionalSyntax.skipCommentChars (body ++ nl :: r) with
          | error _ => rw [hsc] at hsk; cases hsk
          | ok rem =>
            rw [hsc] at hsk
            have ⟨hrem, _⟩ := skipCommentChars_append_of_noNL (suf := []) hnl hno hsc
            subst hrem
            conv at hsk => lhs; unfold refSkipWSAndComments
            simp only [hws_nl, ↓reduceIte, refSkipWSAndComments_dropWhileWS] at hsk
            have hpre' : pre ++ [')'] = ('#' :: (body ++ [nl])) ++ r := by
              simpa [List.cons_append, List.append_assoc] using hpre.symm
            obtain ⟨pre2, hr'⟩ := append_singleton_eq_append hpre' (fun p hp => by
              have hgl : ('#' :: (body ++ [nl])).getLast (by simp) = (p ++ [')']).getLast (by simp) := by
                simp [hp]
              rw [List.getLast_cons (by simp), getLast_append_singleton,
                getLast_append_singleton] at hgl
              rcases hnl with rfl | rfl <;> cases hgl)
            exact ih hsk pre2 hr'
        | @iri inner r hno hr _ =>
          unfold refSkipWSAndComments at hsk
          simp only [show FunctionalSyntax.isWSChar '<' = false by decide,
            show ('<' == '#') = false by decide, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hsk
          subst hsk; exact ⟨pre, hpre⟩
        | @str inner r hstr hr _ =>
          unfold refSkipWSAndComments at hsk
          simp only [show FunctionalSyntax.isWSChar '"' = false by decide,
            show ('"' == '#') = false by decide, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hsk
          subst hsk; exact ⟨pre, hpre⟩
        | @word w r hne hw hbd hr _ =>
          cases w with
          | nil => exact False.elim (hne rfl)
          | cons c tl =>
            have hc := hw c (List.mem_cons_self ..)
            have hnotws : FunctionalSyntax.isWSChar c = false := by
              cases hw0 : FunctionalSyntax.isWSChar c with
              | false => rfl
              | true =>
                have hbad := isBoundaryHead_false_of_isChunkWordChar (r := tl ++ r) hc
                unfold FunctionalSyntax.isBoundaryHead at hbad; simp [hw0] at hbad
            have hnothash : (c == '#') = false := by
              cases hh0 : (c == '#') with
              | false => rfl
              | true => have := beq_iff_eq.mp hh0; subst this; exact absurd hc (by decide)
            simp only [List.cons_append] at hsk
            unfold refSkipWSAndComments at hsk
            simp only [hnotws, hnothash, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hsk
            subst hsk; exact ⟨pre, hpre⟩
        | @punct c r h1 h2 h3 h4 h5 hr _ =>
          have hnothash : (c == '#') = false := beq_eq_false_iff_ne.mpr h3
          unfold refSkipWSAndComments at hsk
          simp only [h4, hnothash, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hsk
          subst hsk; exact ⟨pre, hpre⟩
      · exact Or.inr ha
    cases hcl' with
    | nil => simp [refScanNextAt] at h
    | @ws c r hws hr =>
      rw [hsk2]; dsimp only
      exfalso
      have hhead : ∀ {a c' r'}, refSkipWSAndComments a = .ok (c' :: r') →
          FunctionalSyntax.isWSChar c' = false := by
        intro a
        suffices ∀ n {a c' r'}, a.length ≤ n → refSkipWSAndComments a = .ok (c' :: r') →
            FunctionalSyntax.isWSChar c' = false from
          fun {c' r'} h0 => this a.length (Nat.le_refl _) h0
        intro n; induction n with
        | zero => intro a _ _ hl h0; cases a with | nil => simp [refSkipWSAndComments] at h0 | cons _ _ => simp at hl
        | succ n ih =>
          intro a c' r' hl h0
          cases a with
          | nil => simp [refSkipWSAndComments] at h0
          | cons ch tl =>
            unfold refSkipWSAndComments at h0
            by_cases h1 : FunctionalSyntax.isWSChar ch = true
            · simp only [h1, ↓reduceIte] at h0
              have := dropWhileWS_len_le' tl
              exact ih (by simp only [List.length_cons] at hl; omega) h0
            · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at h0
              by_cases h2 : (ch == '#') = true
              · simp only [h2, ↓reduceIte] at h0
                split at h0
                · cases h0
                · rename_i r2 hsc; have := skipCommentChars_len_le' hsc
                  exact ih (by simp only [List.length_cons] at hl; omega) h0
              · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte,
                  Except.ok.injEq, List.cons.injEq] at h0
                rcases h0 with ⟨rfl, _⟩; exact Bool.eq_false_iff.mpr h1
      have := hhead hsk; rw [hws] at this; cases this
    | @comment body r nl hnl hno hr =>
      rw [hsk2]; dsimp only
      exfalso
      have hhead : ∀ {a c' r'}, refSkipWSAndComments a = .ok (c' :: r') → c' ≠ '#' := by
        intro a
        suffices ∀ n {a c' r'}, a.length ≤ n → refSkipWSAndComments a = .ok (c' :: r') →
            c' ≠ '#' from
          fun {c' r'} h0 => this a.length (Nat.le_refl _) h0
        intro n; induction n with
        | zero => intro a _ _ hl h0; cases a with | nil => simp [refSkipWSAndComments] at h0 | cons _ _ => simp at hl
        | succ n ih =>
          intro a c' r' hl h0
          cases a with
          | nil => simp [refSkipWSAndComments] at h0
          | cons ch tl =>
            unfold refSkipWSAndComments at h0
            by_cases h1 : FunctionalSyntax.isWSChar ch = true
            · simp only [h1, ↓reduceIte] at h0
              have := dropWhileWS_len_le' tl
              exact ih (by simp only [List.length_cons] at hl; omega) h0
            · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at h0
              by_cases h2 : (ch == '#') = true
              · simp only [h2, ↓reduceIte] at h0
                split at h0
                · cases h0
                · rename_i r2 hsc; have := skipCommentChars_len_le' hsc
                  exact ih (by simp only [List.length_cons] at hl; omega) h0
              · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte,
                  Except.ok.injEq, List.cons.injEq] at h0
                rcases h0 with ⟨rfl, _⟩; exact fun heq => h2 (beq_iff_eq.mpr heq)
      exact hhead hsk rfl
    | @iri inner r hno hr =>
      rw [hsk2]; dsimp only
      unfold refScanNextAt at h ⊢
      simp only [show ('<' == '(') = false by decide, show ('<' == ')') = false by decide,
        show ('<' == '=') = false by decide, show ('<' == '^') = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hiri : FunctionalSyntax.scanIRIChars [] (inner ++ '>' :: r) with
      | error _ => rw [hiri] at h; cases h
      | ok q =>
        rcases q with ⟨iriCs, rem⟩; rw [hiri] at h; dsimp only at h
        have ⟨hrem, hiri2⟩ := scanIRIChars_append_of_noGT (suf := cs2) hno hiri
        subst hrem
        split at h
        · rename_i habs
          injection h with h1; injection h1 with h2; injection h2 with ht hre
          subst ht; subst rest1
          refine ⟨hr, ?_, ?_⟩
          · rcases hcond' with ⟨pre, hpre⟩ | ha
            · right; left
              have hpre' : pre ++ [')'] = ('<' :: (inner ++ ['>'])) ++ rem := by
                simpa [List.cons_append, List.append_assoc] using hpre.symm
              exact append_singleton_eq_append hpre' (fun p hp => by
                have hgl : ('<' :: (inner ++ ['>'])).getLast (by simp) = (p ++ [')']).getLast (by simp) := by simp [hp]
                rw [List.getLast_cons (by simp), getLast_append_singleton,
                  getLast_append_singleton] at hgl
                cases hgl)
            · exact Or.inr (Or.inr ha)
          · simp only [List.append_assoc, List.cons_append, hiri2, habs, ↓reduceIte]
        · cases h
    | @str inner r hstr hr =>
      rw [hsk2]; dsimp only
      unfold refScanNextAt at h ⊢
      simp only [show ('"' == '(') = false by decide, show ('"' == ')') = false by decide,
        show ('"' == '=') = false by decide, show ('"' == '^') = false by decide,
        show ('"' == '<') = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hq : FunctionalSyntax.scanQuotedChars [] (inner ++ '"' :: r) with
      | error _ => rw [hq] at h; cases h
      | ok q =>
        rcases q with ⟨valCs, rem⟩; rw [hq] at h; dsimp only at h
        have ⟨hrem, hq2⟩ := scanQuotedChars_append_of_strInner (suf := cs2) hstr hq
        subst hrem
        split at h
        · rename_i hbh
          injection h with h1; injection h1 with h2; injection h2 with ht hre
          subst ht; subst rest1
          have hcond_r : (∃ pre, rem = pre ++ [')']) ∨ (∃ after, cs2 = ')' :: after) := by
            rcases hcond' with ⟨pre, hpre⟩ | ha
            · left
              have hpre' : pre ++ [')'] = ('"' :: (inner ++ ['"'])) ++ rem := by
                simpa [List.cons_append, List.append_assoc] using hpre.symm
              exact append_singleton_eq_append hpre' (fun p hp => by
                have hgl : ('"' :: (inner ++ ['"'])).getLast (by simp) = (p ++ [')']).getLast (by simp) := by simp [hp]
                rw [List.getLast_cons (by simp), getLast_append_singleton,
                  getLast_append_singleton] at hgl
                cases hgl)
            · exact Or.inr ha
          have hbh2 : FunctionalSyntax.isBoundaryHead (rem ++ cs2) = true := by
            cases rem with
            | nil =>
              rcases hcond_r with ⟨pre, hpre⟩ | ⟨after, hcs2⟩
              · cases pre <;> simp at hpre
              · rw [hcs2]; rfl
            | cons d r2 => simpa [List.cons_append, FunctionalSyntax.isBoundaryHead] using hbh
          refine ⟨hr, Or.inr hcond_r, ?_⟩
          simp only [List.append_assoc, List.cons_append, hq2, hbh2, ↓reduceIte]
        · cases h
    | @word w r hne hw hbd hr =>
      cases w with
      | nil => exact False.elim (hne rfl)
      | cons c tl =>
        simp only [List.cons_append] at h hsk2 hcond' ⊢
        rw [hsk2]; dsimp only
        have hc := hw c (List.mem_cons_self ..)
        have hnot_del : (c == '(') = false ∧ (c == ')') = false ∧ (c == '=') = false ∧
            (c == '^') = false ∧ (c == '<') = false ∧ (c == '"') = false ∧ (c == '@') = false := by
          have hbad := isBoundaryHead_false_of_isChunkWordChar (r := []) hc
          unfold FunctionalSyntax.isBoundaryHead FunctionalSyntax.isDelimiterChar at hbad
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbad
          have hnq : c ≠ '"' := fun heq => by subst heq; exact absurd hc (by decide)
          refine ⟨beq_eq_false_iff_ne.mpr ?_, beq_eq_false_iff_ne.mpr ?_, beq_eq_false_iff_ne.mpr ?_,
            beq_eq_false_iff_ne.mpr ?_, beq_eq_false_iff_ne.mpr ?_, beq_eq_false_iff_ne.mpr hnq,
            beq_eq_false_iff_ne.mpr ?_⟩
          all_goals simp_all
        have hcond_r : (∃ pre, r = pre ++ [')']) ∨ (∃ after, cs2 = ')' :: after) := by
          rcases hcond' with ⟨pre, hpre⟩ | ha
          · left
            have hpre' : pre ++ [')'] = (c :: tl) ++ r := by simpa [List.cons_append] using hpre.symm
            exact append_singleton_eq_append hpre' (fun p hp => by
              have hmem : ')' ∈ c :: tl := by rw [hp]; simp
              exact absurd (hw ')' hmem) (by decide))
          · exact Or.inr ha
        have hsuf_e2 : r ≠ [] ∨ ∀ d r', cs2 = d :: r' → FunctionalSyntax.isE2LocalChar d = false := by
          rcases hcond_r with ⟨pre, hpre⟩ | ⟨after, hcs2⟩
          · left; rw [hpre]; simp
          · right; intro d r' heq; rw [hcs2] at heq; injection heq with hd _; subst hd; decide
        unfold refScanNextAt at h ⊢
        simp only [hnot_del.1, hnot_del.2.1, hnot_del.2.2.1, hnot_del.2.2.2.1, hnot_del.2.2.2.2.1,
          hnot_del.2.2.2.2.2.1, hnot_del.2.2.2.2.2.2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hc_e2 : FunctionalSyntax.isE2LocalChar c = true
        · simp only [hc_e2, ↓reduceIte] at h ⊢
          cases hsp : FunctionalSyntax.spanE2Chars [c] (tl ++ r) with
          | mk wordCs rem =>
            rw [hsp] at h; dsimp only at h
            have hbh : FunctionalSyntax.isBoundaryHead rem = true := by
              cases h0 : FunctionalSyntax.isBoundaryHead rem with
              | true => rfl | false => simp [h0] at h
            have ⟨hrem_eq, hsp2⟩ := spanE2Chars_of_word_boundary
              (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hbd hsp hbh hsuf_e2
            subst hrem_eq
            have hbh2 : FunctionalSyntax.isBoundaryHead (rem ++ cs2) = true := by
              cases rem with
              | nil =>
                rcases hcond_r with ⟨pre, hpre⟩ | ⟨after, hcs2⟩
                · cases pre <;> simp at hpre
                · rw [hcs2]; rfl
              | cons d r2 => simpa [List.cons_append, FunctionalSyntax.isBoundaryHead] using hbh
            simp only [hbh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hclw : FunctionalSyntax.classifyWord wordCs with
            | error _ => rw [hclw] at h; cases h
            | ok tok =>
              rw [hclw] at h; injection h with h1; injection h1 with h2; injection h2 with ht hre
              subst ht; subst rest1
              refine ⟨hr, Or.inr hcond_r, ?_⟩
              rw [List.append_assoc, hsp2]; dsimp only
              simp only [hbh2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hclw]
        · simp [Bool.eq_false_iff.mpr hc_e2] at h
    | @punct c r h1 h2 h3 h4 h5 hr =>
      rw [hsk2]; dsimp only
      unfold refScanNextAt at h ⊢
      by_cases hlp : (c == '(') = true
      · have hc : c = '(' := beq_iff_eq.mp hlp; subst hc
        simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, rfl⟩
        refine ⟨hr, ?_, rfl, rfl⟩
        rcases hcond' with ⟨pre, hpre⟩ | ha
        · right; left; exact append_singleton_eq_cons_append hpre.symm (Or.inl (by decide))
        · exact Or.inr (Or.inr ha)
      simp only [Bool.eq_false_iff.mpr hlp, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hrp : (c == ')') = true
      · have hc : c = ')' := beq_iff_eq.mp hrp; subst hc
        simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, rfl⟩
        refine ⟨hr, ?_, rfl, rfl⟩
        cases r with
        | nil => exact Or.inl rfl
        | cons d r2 =>
          rcases hcond' with ⟨pre, hpre⟩ | ha
          · right; left; exact append_singleton_eq_cons_append hpre.symm (Or.inr (List.cons_ne_nil _ _))
          · exact Or.inr (Or.inr ha)
      simp only [Bool.eq_false_iff.mpr hrp, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases heq : (c == '=') = true
      · have hc : c = '=' := beq_iff_eq.mp heq; subst hc
        simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, rfl⟩
        refine ⟨hr, ?_, rfl, rfl⟩
        rcases hcond' with ⟨pre, hpre⟩ | ha
        · right; left; exact append_singleton_eq_cons_append hpre.symm (Or.inl (by decide))
        · exact Or.inr (Or.inr ha)
      simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hcar : (c == '^') = true
      · have hc : c = '^' := beq_iff_eq.mp hcar; subst hc
        simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
        cases r with
        | nil => cases h
        | cons c2 r2 =>
          by_cases hc2 : c2 = '^'
          · subst hc2
            simp only [List.cons_append, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h ⊢
            rcases h with ⟨rfl, rfl⟩
            have hcl_r2 : ChunkClean r2 :=
              chunkClean_cons_punct (by decide) (by decide) (by decide) (by decide) (by decide) hr
            refine ⟨hcl_r2, ?_, rfl, rfl⟩
            rcases hcond' with ⟨pre, hpre⟩ | ha
            · right; left
              obtain ⟨pre1, h1'⟩ := append_singleton_eq_cons_append hpre.symm (Or.inl (by decide))
              exact append_singleton_eq_cons_append h1'.symm (Or.inl (by decide))
            · exact Or.inr (Or.inr ha)
          · split at h
            · rename_i r2' heq2; injection heq2 with hc2' _; exact False.elim (hc2 hc2')
            · cases h
      simp only [Bool.eq_false_iff.mpr hcar, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hltf : (c == '<') = false := beq_eq_false_iff_ne.mpr h1
      have hqf : (c == '"') = false := beq_eq_false_iff_ne.mpr h2
      simp only [hltf, hqf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hat : (c == '@') = true
      · have hc : c = '@' := beq_iff_eq.mp hat; subst hc
        simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
        cases hsp : FunctionalSyntax.spanLangChars [] r with
        | mk tag rem =>
          rw [hsp] at h; dsimp only at h
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · rename_i hne_tag hvalid hbh_neg
                have hbh : FunctionalSyntax.isBoundaryHead rem = true := by
                  cases hb : FunctionalSyntax.isBoundaryHead rem with
                  | true => rfl | false => simp [hb] at hbh_neg
                injection h with h1'; injection h1' with h2'; injection h2' with ht hre
                subst ht; subst rest1
                have hcond_rem : (∃ pre, rem = pre ++ [')']) ∨ (∃ after, cs2 = ')' :: after) := by
                  rcases hcond' with ⟨pre, hpre⟩ | ha
                  · left
                    obtain ⟨pre1, hr1⟩ := append_singleton_eq_cons_append hpre.symm (Or.inl (by decide))
                    -- `spanLangChars [] r = (tag, rem)` means `r = tag ++ rem` and all chars in `tag` are lang chars ≠ ')'
                    have hsplit : ∀ acc l a b, FunctionalSyntax.spanLangChars acc l = (a, b) →
                        acc.reverse ++ l = a ++ b ∧ (∀ x ∈ a, x ∈ acc ∨ FunctionalSyntax.isLangTagChar x = true) := by
                      intro acc l; induction l generalizing acc with
                      | nil =>
                        intro a b h0; simp only [FunctionalSyntax.spanLangChars, Prod.mk.injEq] at h0
                        rcases h0 with ⟨rfl, rfl⟩
                        exact ⟨by simp, fun x hx => Or.inl (List.mem_reverse.mp hx)⟩
                      | cons ch tl ihl =>
                        intro a b h0; unfold FunctionalSyntax.spanLangChars at h0
                        split at h0
                        · rename_i hlc
                          obtain ⟨heq1, hall⟩ := ihl (ch :: acc) a b h0
                          refine ⟨by simpa [List.reverse_cons, List.append_assoc] using heq1, fun x hx => ?_⟩
                          rcases hall x hx with hm | hm
                          · rcases List.mem_cons.mp hm with rfl | ht
                            · exact Or.inr hlc
                            · exact Or.inl ht
                          · exact Or.inr hm
                        · simp only [Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                          exact ⟨rfl, fun x hx => Or.inl (List.mem_reverse.mp hx)⟩
                    obtain ⟨heq_r, hall⟩ := hsplit [] r tag rem hsp
                    simp only [List.reverse_nil, List.nil_append] at heq_r
                    rw [hr1] at heq_r
                    exact append_singleton_eq_append heq_r (fun p hp => by
                      have hm : ')' ∈ tag := by rw [hp]; simp
                      rcases hall ')' hm with h0 | h0
                      · simp at h0
                      · exact absurd h0 (by decide))
                  · exact Or.inr ha
                have hsuf_l : rem ≠ [] ∨ ∀ d r', cs2 = d :: r' → FunctionalSyntax.isLangTagChar d = false := by
                  rcases hcond_rem with ⟨pre, hpre⟩ | ⟨after, hcs2⟩
                  · left; rw [hpre]; simp
                  · right; intro d r' heq; rw [hcs2] at heq; injection heq with hd _; subst hd; decide
                obtain ⟨hcl_rem, hsp2⟩ := spanLangChars_append_of_chunkClean (suf := cs2) hr hsp hbh hsuf_l
                have hbh2 : FunctionalSyntax.isBoundaryHead (rem ++ cs2) = true := by
                  cases rem with
                  | nil =>
                    rcases hcond_rem with ⟨pre, hpre⟩ | ⟨after, hcs2⟩
                    · cases pre <;> simp at hpre
                    · rw [hcs2]; rfl
                  | cons d r2 => simpa [List.cons_append, FunctionalSyntax.isBoundaryHead] using hbh
                refine ⟨hcl_rem, Or.inr hcond_rem, ?_⟩
                rw [hsp2]; dsimp only
                simp only [hne_tag, hvalid, hbh2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h5e2 := isE2LocalChar_false_of_isChunkWordChar_false h5
      simp only [Bool.eq_false_iff.mpr hat, Bool.false_eq_true, ↓reduceIte, h5e2] at h; cases h

private theorem refScanNextAt_ne_none {c : Char} {r : List Char}
    (h : refScanNextAt (c :: r) = .ok none) : False := by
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
    cases hi : FunctionalSyntax.scanIRIChars [] r with
    | error _ => rw [hi] at h; cases h
    | ok q => rw [hi] at h; dsimp only at h; split at h <;> cases h
  simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h6 : (c == '"') = true
  · simp only [h6, ↓reduceIte] at h
    cases hq : FunctionalSyntax.scanQuotedChars [] r with
    | error _ => rw [hq] at h; cases h
    | ok q => rw [hq] at h; dsimp only at h; split at h <;> cases h
  simp only [Bool.eq_false_iff.mpr h6, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h7 : (c == '@') = true
  · simp only [h7, ↓reduceIte] at h
    split at h; · cases h
    split at h; · cases h
    split at h <;> cases h
  simp only [Bool.eq_false_iff.mpr h7, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h8 : FunctionalSyntax.isE2LocalChar c = true
  · simp only [h8, ↓reduceIte] at h
    split at h; · cases h
    cases hc : FunctionalSyntax.classifyWord (FunctionalSyntax.spanE2Chars [c] r).1 with
    | error _ => rw [hc] at h; cases h
    | ok _ => rw [hc] at h; cases h
  · simp [Bool.eq_false_iff.mpr h8] at h

/-- Tokenization of a `ChunkClean` prefix `cs1` concatenates cleanly with `cs2` whenever
    either `cs1` is empty, `cs1` ends with `')'`, or `cs2` starts with `')'`. -/
theorem tokenizeCharsGo_append_of_chunkClean {cs1 cs2 : List Char} {toks1 : List Token}
    (hcl : ChunkClean cs1)
    (htok : FunctionalSyntax.tokenizeCharsGo cs1 [] = .ok toks1)
    (hcond : cs1 = [] ∨ (∃ pre, cs1 = pre ++ [')']) ∨ (∃ after, cs2 = ')' :: after)) :
    FunctionalSyntax.tokenizeCharsGo (cs1 ++ cs2) [] =
      (FunctionalSyntax.tokenizeCharsGo cs2 [] >>= fun toks2 => .ok (toks1 ++ toks2)) := by
  induction toks1 generalizing cs1 with
  | nil =>
    have href : refScanNext cs1 = .ok none := tokenizeCharsGo_eq_nil_iff.mp htok
    unfold refScanNext at href
    cases hsk : refSkipWSAndComments cs1 with
    | error _ => rw [hsk] at href; cases href
    | ok cs1' =>
      rw [hsk] at href; dsimp only at href
      cases cs1' with
      | nil =>
        have ⟨_, hsk2⟩ := refSkipWSAndComments_append_of_chunkClean (cs2 := cs2) hcl hsk
        have hstep : refScanNext (cs1 ++ cs2) = refScanNext cs2 := by
          unfold refScanNext; rw [hsk2]
        rw [tokenizeCharsGo_eq_refScanNext (cs1 ++ cs2) [], hstep, ← tokenizeCharsGo_eq_refScanNext cs2 []]
        cases FunctionalSyntax.tokenizeCharsGo cs2 [] <;> rfl
      | cons c r => exact False.elim (refScanNextAt_ne_none href)
  | cons t restToks ih =>
    obtain ⟨rest1, href1, htok1⟩ := tokenizeCharsGo_eq_cons_iff.mp htok
    have hcond_ne : (∃ pre, cs1 = pre ++ [')']) ∨ (∃ after, cs2 = ')' :: after) := by
      rcases hcond with rfl | h1 | h2
      · simp [refScanNext, refSkipWSAndComments, refScanNextAt] at href1
      · exact Or.inl h1
      · exact Or.inr h2
    obtain ⟨hcl1, hcond1, href2⟩ := refScanNext_append_of_chunkClean hcl href1 hcond_ne
    have hih := ih hcl1 htok1 hcond1
    rw [tokenizeCharsGo_eq_refScanNext (cs1 ++ cs2) [], href2]
    dsimp only; rw [tokenizeCharsGo_acc, hih]
    cases FunctionalSyntax.tokenizeCharsGo cs2 [] <;> simp [bind, Except.bind, Except.map]

/-- Concatenating tokenized chunks `[(cs_0, toks_0), ..., (cs_{k-1}, toks_{k-1})]` followed by
    `')' :: afterCs` gives `toks_0 ++ ... ++ toks_{k-1} ++ .rparen :: afterToks` (or the same
    error if `afterCs` fails to tokenize). -/
theorem tokenizeCharsGo_concat_chunks :
    ∀ (chunks : List (List Char × List Token)) (afterCs : List Char),
      (∀ p ∈ chunks, ChunkClean p.1 ∧ FunctionalSyntax.tokenizeCharsGo p.1 [] = .ok p.2) →
      (∀ i (hi : i + 1 < chunks.length), ∃ pre, chunks[i].1 = pre ++ [')']) →
      FunctionalSyntax.tokenizeCharsGo ((chunks.map (·.1)).flatten ++ ')' :: afterCs) [] =
        (FunctionalSyntax.tokenizeCharsGo afterCs [] >>=
          fun afterToks => .ok ((chunks.map (·.2)).flatten ++ .rparen :: afterToks)) := by
  intro chunks
  induction chunks with
  | nil =>
    intro afterCs _ _
    simp only [List.map_nil, List.flatten_nil, List.nil_append]
    have href : refScanNext (')' :: afterCs) = .ok (some (.rparen, afterCs)) := by
      unfold refScanNext refSkipWSAndComments refScanNextAt; rfl
    rw [tokenizeCharsGo_eq_refScanNext (')' :: afterCs) [], href]
    dsimp only; rw [tokenizeCharsGo_acc]
    cases FunctionalSyntax.tokenizeCharsGo afterCs [] <;> simp [bind, Except.bind, Except.map]
  | cons hd tl ih =>
    intro afterCs hall hends
    rcases hd with ⟨cs0, toks0⟩
    have ⟨hcl0, htok0⟩ := hall (cs0, toks0) (List.mem_cons_self ..)
    have htl_all : ∀ p ∈ tl, ChunkClean p.1 ∧ FunctionalSyntax.tokenizeCharsGo p.1 [] = .ok p.2 :=
      fun p hp => hall p (List.mem_cons_of_mem _ hp)
    have htl_ends : ∀ i (hi : i + 1 < tl.length), ∃ pre, tl[i].1 = pre ++ [')'] :=
      fun i hi => hends (i + 1) (by simp only [List.length_cons]; omega)
    have hih := ih afterCs htl_all htl_ends
    have hcond0 : cs0 = [] ∨ (∃ pre, cs0 = pre ++ [')']) ∨
        (∃ after, ((tl.map (·.1)).flatten ++ ')' :: afterCs) = ')' :: after) := by
      cases tl with
      | nil => exact Or.inr (Or.inr ⟨afterCs, rfl⟩)
      | cons _ _ =>
        exact Or.inr (Or.inl (hends 0 (by simp)))
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [tokenizeCharsGo_append_of_chunkClean hcl0 htok0 hcond0, hih]
    cases FunctionalSyntax.tokenizeCharsGo afterCs [] <;> simp [bind, Except.bind]

/-! ### 2. `scanChunkBoundaries` & `buildChunkRanges` Soundness -/

private theorem atSlice_nonAscii_skip_bytes {s : String} {p len : Nat} {c : Char} {rest : List Char}
    (hat : AtSlice s p len (c :: rest)) (hna : 0x80 ≤ c.toNat)
    {k : Nat} (hk : k < c.utf8Size) :
    ∃ hlt : p + k < len,
      0x80 ≤ (s.getUTF8Byte ⟨p + k⟩ (Nat.lt_of_lt_of_le hlt (atSlice_le_byteSize hat))).toNat := by
  have hlt_len : p + k < len := by
    have hb := atSlice_bounds hat
    rw [charsBytes_cons] at hb; omega
  refine ⟨hlt_len, ?_⟩
  have hlt_bs : p + k < s.utf8ByteSize := Nat.lt_of_lt_of_le hlt_len (atSlice_le_byteSize hat)
  rcases hat with ⟨pref, suf, hs, hpref, _⟩
  rw [String.getUTF8Byte_eq_getElem]
  have hba : s.toByteArray = pref.utf8Encode ++ ([c].utf8Encode ++ (rest ++ suf).utf8Encode) := by
    have hof := congrArg String.toByteArray (String.ofList_toList (s := s))
    rw [String.toByteArray_ofList, hs, List.append_assoc, List.cons_append] at hof
    rw [← hof, List.utf8Encode_append, List.utf8Encode_cons]
  have hps : pref.utf8Encode.size = p := by
    rw [← charsBytes_eq_utf8Encode_size, hpref]
  have hcsz : k < [c].utf8Encode.size := by
    rw [List.utf8Encode_singleton, List.size_toByteArray, String.length_utf8EncodeChar]
    exact hk
  have hget : ∀ (a b : ByteArray) (heq : a = b) (i : Nat) (h1 : i < a.size) (h2 : i < b.size),
      a[i]'h1 = b[i]'h2 := fun _ _ heq _ _ _ => by cases heq; rfl
  rw [hget _ _ hba (p + k) (by rw [String.size_toByteArray]; exact hlt_bs)
      (by rw [← hba, String.size_toByteArray]; exact hlt_bs)]
  rw [ByteArray.getElem_append_right (by omega)]
  have hsub : p + k - pref.utf8Encode.size = k := by omega
  simp only [hsub]
  rw [ByteArray.getElem_append_left hcsz]
  have hmem : (String.utf8EncodeChar c)[k]'(by rw [String.length_utf8EncodeChar]; exact hk) ∈
      String.utf8EncodeChar c := List.getElem_mem _
  have hge := utf8EncodeChar_all_ge_128 hna _ hmem
  simpa [List.utf8Encode_singleton] using hge

private theorem atSlice_append_of_step {s : String} {p1 p2 p3 : Nat} {u v : List Char}
    (h1 : AtSlice s p1 p2 u) (h2 : AtSlice s p2 p3 v) :
    AtSlice s p1 p3 (u ++ v) := by
  rcases h1 with ⟨pre1, suf1, hto1, hcb1, hlen1⟩
  rcases h2 with ⟨pre2, suf2, hto2, hcb2, hlen2⟩
  have hpre_eq : pre2 = pre1 ++ u := by
    have heq : (pre1 ++ u) ++ suf1 = pre2 ++ (v ++ suf2) := by
      rw [← hto1, hto2, List.append_assoc]
    have hcb_u : charsBytes (pre1 ++ u) = charsBytes pre2 := hlen1.trans hcb2.symm
    clear hto1 hto2 hlen1 hlen2 hcb2
    generalize pre1 ++ u = lhs at heq hcb_u
    induction lhs generalizing pre2 with
    | nil =>
      cases pre2 with
      | nil => rfl
      | cons ch tl =>
        have hpos : 0 < charsBytes (ch :: tl) := by
          rw [charsBytes_cons]; have := Char.utf8Size_pos ch; omega
        have h0 : charsBytes ([] : List Char) = 0 := by simp [charsBytes]
        rw [h0] at hcb_u; omega
    | cons ch1 tl1 ih =>
      cases pre2 with
      | nil =>
        have hpos : 0 < charsBytes (ch1 :: tl1) := by
          rw [charsBytes_cons]; have := Char.utf8Size_pos ch1; omega
        have h0 : charsBytes ([] : List Char) = 0 := by simp [charsBytes]
        rw [h0] at hcb_u; omega
      | cons ch2 tl2 =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htl⟩
        rw [charsBytes_cons, charsBytes_cons] at hcb_u
        exact congrArg (ch1 :: ·) (ih (pre2 := tl2) htl (by omega))
  subst hpre_eq
  refine ⟨pre1, suf2, by simpa [List.append_assoc] using hto2, hcb1, by simpa [List.append_assoc] using hlen2⟩

/-- Skipping a single non-ASCII character byte-by-byte in `scanChunkSkipIRI`. -/
private theorem scanChunkSkipIRI_nonAscii_step {s : String} {len p : Nat}
    {hstop : len ≤ s.utf8ByteSize} {c : Char} {rest : List Char}
    (hat : AtSlice s p len (c :: rest)) (hna : 0x80 ≤ c.toNat) :
    ∀ k ≤ c.utf8Size,
      scanChunkSkipIRI s len (p + (c.utf8Size - k)) hstop =
        scanChunkSkipIRI s len (p + c.utf8Size) hstop := by
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hklt : c.utf8Size - (k + 1) < c.utf8Size := by omega
    have ⟨hlt, hge⟩ := atSlice_nonAscii_skip_bytes hat hna hklt
    rw [scanChunkSkipIRI]
    simp only [hlt, ↓reduceDIte]
    have hne : (s.getUTF8Byte ⟨p + (c.utf8Size - (k + 1))⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x3E) = false := by
      cases hb : (s.getUTF8Byte ⟨p + (c.utf8Size - (k + 1))⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x3E) with
      | false => rfl
      | true => have := beq_iff_eq.mp hb; rw [this] at hge; simp at hge
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hidx : p + (c.utf8Size - (k + 1)) + 1 = p + (c.utf8Size - k) := by omega
    rw [hidx]; exact ih (by omega)

private theorem scanChunkSkipIRI_spec {s : String} {len p : Nat} {hstop : len ≤ s.utf8ByteSize}
    {cs : List Char} (hat : AtSlice s p len cs) :
    let p' := scanChunkSkipIRI s len p hstop
    (p' = len ∧ ∀ j, p ≤ j → j < len → byteAt s j ≠ 0x3E) ∨
    (∃ inner tail, cs = inner ++ '>' :: tail ∧ (∀ c ∈ inner, c ≠ '>') ∧
      AtSlice s p' len tail ∧ p < p' ∧ p' ≤ len) := by
  induction cs generalizing p with
  | nil =>
    have hpeq : p = len := (atSlice_nil_iff hat).mp rfl
    subst hpeq
    left; refine ⟨?_, fun j h1 h2 => by omega⟩
    rw [scanChunkSkipIRI]; simp
  | cons c rest ih =>
    by_cases ha : c.toNat < 0x80
    · have hlt := atSlice_cons_lt hat
      obtain ⟨hba, hsz, hnext⟩ := atSlice_cons_byte_ascii hat (Nat.lt_of_lt_of_le hlt hstop) ha
      dsimp only
      rw [scanChunkSkipIRI]; simp only [hlt, ↓reduceDIte, hba]
      by_cases hgt : c = '>'
      · subst hgt
        simp only [show UInt8.ofNat '>'.toNat == 0x3E from by decide, ↓reduceIte]
        right; exact ⟨[], rest, rfl, (fun _ h => by cases h), hnext, by omega, by omega⟩
      · have hne : (UInt8.ofNat c.toNat == 0x3E) = false := by
          cases hb : (UInt8.ofNat c.toNat == 0x3E) with
          | false => rfl
          | true =>
            have h1 : c.toNat = 0x3E := by simpa [ascii_byte_toNat ha] using congrArg UInt8.toNat (beq_iff_eq.mp hb)
            exact False.elim (hgt (char_eq_of_toNat_eq (by rw [h1]; decide)))
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rcases ih hnext with ⟨heq, hall⟩ | ⟨inner, tail, hcs, hno, hat', hlt', hle'⟩
        · left; refine ⟨heq, fun j hj1 hj2 => ?_⟩
          by_cases hjp : j = p
          · subst hjp
            rw [(atSlice_cons_byteAt_ascii hat ha).1]
            intro heq'; rw [heq'] at hne; simp at hne
          · exact hall j (by omega) hj2
        · right; refine ⟨c :: inner, tail, by simp [hcs], fun x hx => ?_, hat', by omega, hle'⟩
          rcases List.mem_cons.mp hx with rfl | ht; exact hgt; exact hno x ht
    · have hna : 0x80 ≤ c.toNat := by omega
      have hstep := scanChunkSkipIRI_nonAscii_step (hstop := hstop) hat hna c.utf8Size (Nat.le_refl _)
      simp only [Nat.sub_self, Nat.add_zero] at hstep
      have hnext := (atSlice_cons_next hat).2
      have hsz_pos := Char.utf8Size_pos c
      dsimp only; rw [hstep]
      have hne_gt : c ≠ '>' := fun heq => by subst heq; simp at hna
      rcases ih hnext with ⟨heq, hall⟩ | ⟨inner, tail, hcs, hno, hat', hlt', hle'⟩
      · left; refine ⟨heq, fun j hj1 hj2 => ?_⟩
        by_cases hjlt : j < p + c.utf8Size
        · have ⟨hlt_j, hge_j⟩ := atSlice_nonAscii_skip_bytes hat hna (k := j - p) (by omega)
          have hidx : p + (j - p) = j := by omega
          unfold byteAt
          have hj_bs : j < s.utf8ByteSize := Nat.lt_of_lt_of_le hj2 hstop
          simp only [hj_bs, ↓reduceDIte]
          intro h3e
          have : (s.getUTF8Byte ⟨p + (j - p)⟩ (Nat.lt_of_lt_of_le hlt_j hstop)).toNat = 0x3E := by
            simpa [hidx] using congrArg UInt8.toNat h3e
          omega
        · exact hall j (by omega) hj2
      · right; refine ⟨c :: inner, tail, by simp [hcs], fun x hx => ?_, hat', by omega, hle'⟩
        rcases List.mem_cons.mp hx with rfl | ht; exact hne_gt; exact hno x ht

private theorem scanChunkSkipStr_nonAscii_step {s : String} {len p : Nat}
    {hstop : len ≤ s.utf8ByteSize} {c : Char} {rest : List Char}
    (hat : AtSlice s p len (c :: rest)) (hna : 0x80 ≤ c.toNat) :
    ∀ k ≤ c.utf8Size,
      scanChunkSkipStr s len (p + (c.utf8Size - k)) hstop =
        scanChunkSkipStr s len (p + c.utf8Size) hstop := by
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hklt : c.utf8Size - (k + 1) < c.utf8Size := by omega
    have ⟨hlt, hge⟩ := atSlice_nonAscii_skip_bytes hat hna hklt
    rw [scanChunkSkipStr]; simp only [hlt, ↓reduceDIte]
    have hne1 : (s.getUTF8Byte ⟨p + (c.utf8Size - (k + 1))⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x22) = false := by
      cases hb : (s.getUTF8Byte ⟨p + (c.utf8Size - (k + 1))⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x22) with
      | false => rfl | true => have := beq_iff_eq.mp hb; rw [this] at hge; simp at hge
    have hne2 : (s.getUTF8Byte ⟨p + (c.utf8Size - (k + 1))⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x5C) = false := by
      cases hb : (s.getUTF8Byte ⟨p + (c.utf8Size - (k + 1))⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x5C) with
      | false => rfl | true => have := beq_iff_eq.mp hb; rw [this] at hge; simp at hge
    simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
    have hidx : p + (c.utf8Size - (k + 1)) + 1 = p + (c.utf8Size - k) := by omega
    rw [hidx]; exact ih (by omega)

private theorem scanChunkSkipStr_spec {s : String} {len p p' : Nat} {hstop : len ≤ s.utf8ByteSize}
    {cs : List Char} (hat : AtSlice s p len cs)
    (h : scanChunkSkipStr s len p hstop = some p') :
    ∃ inner tail, cs = inner ++ '"' :: tail ∧ ChunkStrInner inner ∧
      AtSlice s p' len tail ∧ p' ≤ len := by
  suffices ∀ n {p : Nat} {cs : List Char}, cs.length ≤ n → AtSlice s p len cs →
      scanChunkSkipStr s len p hstop = some p' →
      ∃ inner tail, cs = inner ++ '"' :: tail ∧ ChunkStrInner inner ∧
        AtSlice s p' len tail ∧ p' ≤ len from
    this cs.length (Nat.le_refl _) hat h
  intro n; induction n with
  | zero =>
    intro p cs hlen hat h
    cases cs with
    | nil =>
      have hpeq := (atSlice_nil_iff hat).mp rfl
      subst hpeq; rw [scanChunkSkipStr] at h; simp at h
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro p cs hlen hat h
    cases cs with
    | nil =>
      have hpeq := (atSlice_nil_iff hat).mp rfl
      subst hpeq; rw [scanChunkSkipStr] at h; simp at h
    | cons c rest =>
      by_cases ha : c.toNat < 0x80
      · have hlt := atSlice_cons_lt hat
        obtain ⟨hba, hsz, hnext⟩ := atSlice_cons_byte_ascii hat (Nat.lt_of_lt_of_le hlt hstop) ha
        rw [scanChunkSkipStr] at h; simp only [hlt, ↓reduceDIte, hba] at h
        by_cases hq : c = '"'
        · subst hq
          simp only [show UInt8.ofNat '"'.toNat == 0x22 from by decide, ↓reduceIte, Option.some.injEq] at h
          subst h; exact ⟨[], rest, rfl, .nil, hnext, by omega⟩
        · have hne1 : (UInt8.ofNat c.toNat == 0x22) = false := by
            cases hb : (UInt8.ofNat c.toNat == 0x22) with
            | false => rfl
            | true =>
              have h1 : c.toNat = 0x22 := by simpa [ascii_byte_toNat ha] using congrArg UInt8.toNat (beq_iff_eq.mp hb)
              exact False.elim (hq (char_eq_of_toNat_eq (by rw [h1]; decide)))
          simp only [hne1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hbs : c = '\\'
          · subst hbs
            simp only [show UInt8.ofNat '\\'.toNat == 0x5C from by decide, ↓reduceIte] at h
            cases rest with
            | nil =>
              have hpeq := (atSlice_nil_iff hnext).mp rfl
              simp [hpeq] at h
            | cons c2 r2 =>
              have hlt2 := atSlice_cons_lt hnext
              simp only [hlt2, ↓reduceDIte] at h
              by_cases ha2 : c2.toNat < 0x80
              · obtain ⟨hba2, hsz2, hnext2⟩ := atSlice_cons_byte_ascii hnext (Nat.lt_of_lt_of_le hlt2 hstop) ha2
                rw [hba2] at h
                by_cases hesc : c2 = '"' ∨ c2 = '\\'
                · have hcond : (UInt8.ofNat c2.toNat == 0x22 || UInt8.ofNat c2.toNat == 0x5C) = true := by
                    rcases hesc with rfl | rfl <;> decide
                  simp only [hcond, ↓reduceIte] at h
                  have hidx : p + 1 + 1 = p + 2 := by omega
                  rw [hidx] at hnext2
                  obtain ⟨inner, tail, hcs, hstr, hat', hle'⟩ :=
                    ih (by simp only [List.length_cons] at hlen; omega) hnext2 h
                  exact ⟨'\\' :: c2 :: inner, tail, by simp [hcs], .esc hesc hstr, hat', hle'⟩
                · have hne2 : (UInt8.ofNat c2.toNat == 0x22 || UInt8.ofNat c2.toNat == 0x5C) = false := by
                    cases hb : (UInt8.ofNat c2.toNat == 0x22 || UInt8.ofNat c2.toNat == 0x5C) with
                    | false => rfl
                    | true =>
                      simp only [Bool.or_eq_true, beq_iff_eq] at hb
                      rcases hb with h1 | h1
                      · have h2 : c2.toNat = 0x22 := by simpa [ascii_byte_toNat ha2] using congrArg UInt8.toNat h1
                        exact False.elim (hesc (Or.inl (char_eq_of_toNat_eq (by rw [h2]; decide))))
                      · have h2 : c2.toNat = 0x5C := by simpa [ascii_byte_toNat ha2] using congrArg UInt8.toNat h1
                        exact False.elim (hesc (Or.inr (char_eq_of_toNat_eq (by rw [h2]; decide))))
                  simp [hne2] at h
              · have hge2 := atSlice_cons_byte_nonAscii hnext (Nat.lt_of_lt_of_le hlt2 hstop) (by omega)
                have hne2 : (s.getUTF8Byte ⟨p + 1⟩ (Nat.lt_of_lt_of_le hlt2 hstop) == 0x22 ||
                    s.getUTF8Byte ⟨p + 1⟩ (Nat.lt_of_lt_of_le hlt2 hstop) == 0x5C) = false := by
                  cases hb : (s.getUTF8Byte ⟨p + 1⟩ (Nat.lt_of_lt_of_le hlt2 hstop) == 0x22 ||
                      s.getUTF8Byte ⟨p + 1⟩ (Nat.lt_of_lt_of_le hlt2 hstop) == 0x5C) with
                  | false => rfl
                  | true =>
                    simp only [Bool.or_eq_true, beq_iff_eq] at hb
                    rcases hb with h1 | h1 <;> (rw [h1] at hge2; simp at hge2)
                simp [hne2] at h
          · have hne2 : (UInt8.ofNat c.toNat == 0x5C) = false := by
              cases hb : (UInt8.ofNat c.toNat == 0x5C) with
              | false => rfl
              | true =>
                have h1 : c.toNat = 0x5C := by simpa [ascii_byte_toNat ha] using congrArg UInt8.toNat (beq_iff_eq.mp hb)
                exact False.elim (hbs (char_eq_of_toNat_eq (by rw [h1]; decide)))
            simp only [hne2, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨inner, tail, hcs, hstr, hat', hle'⟩ :=
              ih (by simp only [List.length_cons] at hlen; omega) hnext h
            exact ⟨c :: inner, tail, by simp [hcs], .char hq hbs hstr, hat', hle'⟩
      · have hna : 0x80 ≤ c.toNat := by omega
        have hstep := scanChunkSkipStr_nonAscii_step (hstop := hstop) hat hna c.utf8Size (Nat.le_refl _)
        simp only [Nat.sub_self, Nat.add_zero] at hstep
        rw [hstep] at h
        have hnext := (atSlice_cons_next hat).2
        obtain ⟨inner, tail, hcs, hstr, hat', hle'⟩ :=
          ih (by simp only [List.length_cons] at hlen; omega) hnext h
        have hq : c ≠ '"' := fun heq => by subst heq; simp at hna
        have hbs : c ≠ '\\' := fun heq => by subst heq; simp at hna
        exact ⟨c :: inner, tail, by simp [hcs], .char hq hbs hstr, hat', hle'⟩

private theorem scanChunkSkipComment_nonAscii_step {s : String} {len p : Nat}
    {hstop : len ≤ s.utf8ByteSize} {c : Char} {rest : List Char}
    (hat : AtSlice s p len (c :: rest)) (hna : 0x80 ≤ c.toNat) :
    ∀ k ≤ c.utf8Size,
      scanChunkSkipComment s len (p + (c.utf8Size - k)) hstop =
        scanChunkSkipComment s len (p + c.utf8Size) hstop := by
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hklt : c.utf8Size - (k + 1) < c.utf8Size := by omega
    have ⟨hlt, hge⟩ := atSlice_nonAscii_skip_bytes hat hna hklt
    rw [scanChunkSkipComment]; simp only [hlt, ↓reduceDIte]
    have hne : (s.getUTF8Byte ⟨p + (c.utf8Size - (k + 1))⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x0A ||
        s.getUTF8Byte ⟨p + (c.utf8Size - (k + 1))⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x0D) = false := by
      cases hb : (s.getUTF8Byte ⟨p + (c.utf8Size - (k + 1))⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x0A ||
          s.getUTF8Byte ⟨p + (c.utf8Size - (k + 1))⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x0D) with
      | false => rfl
      | true =>
        simp only [Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb with h1 | h1 <;> (rw [h1] at hge; simp at hge)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hidx : p + (c.utf8Size - (k + 1)) + 1 = p + (c.utf8Size - k) := by omega
    rw [hidx]; exact ih (by omega)

private theorem scanChunkSkipComment_spec {s : String} {len p : Nat} {hstop : len ≤ s.utf8ByteSize}
    {cs : List Char} (hat : AtSlice s p len cs) :
    let p' := scanChunkSkipComment s len p hstop
    p' = len ∨
    (∃ body nl tail, cs = body ++ nl :: tail ∧ (nl = '\n' ∨ nl = '\r') ∧
      (∀ c ∈ body, c ≠ '\n' ∧ c ≠ '\r') ∧ AtSlice s p' len tail ∧ p' ≤ len) := by
  induction cs generalizing p with
  | nil =>
    have hpeq := (atSlice_nil_iff hat).mp rfl; subst hpeq
    left; rw [scanChunkSkipComment]; simp
  | cons c rest ih =>
    by_cases ha : c.toNat < 0x80
    · have hlt := atSlice_cons_lt hat
      obtain ⟨hba, hsz, hnext⟩ := atSlice_cons_byte_ascii hat (Nat.lt_of_lt_of_le hlt hstop) ha
      dsimp only; rw [scanChunkSkipComment]; simp only [hlt, ↓reduceDIte, hba]
      by_cases hnl : c = '\n' ∨ c = '\r'
      · have hcond : (UInt8.ofNat c.toNat == 0x0A || UInt8.ofNat c.toNat == 0x0D) = true := by
          rcases hnl with rfl | rfl <;> decide
        simp only [hcond, ↓reduceIte]
        right; exact ⟨[], c, rest, rfl, hnl, (fun _ h => by cases h), hnext, by omega⟩
      · have hne : (UInt8.ofNat c.toNat == 0x0A || UInt8.ofNat c.toNat == 0x0D) = false := by
          cases hb : (UInt8.ofNat c.toNat == 0x0A || UInt8.ofNat c.toNat == 0x0D) with
          | false => rfl
          | true =>
            simp only [Bool.or_eq_true, beq_iff_eq] at hb
            rcases hb with h1 | h1
            · have h2 : c.toNat = 0x0A := by simpa [ascii_byte_toNat ha] using congrArg UInt8.toNat h1
              exact False.elim (hnl (Or.inl (char_eq_of_toNat_eq (by rw [h2]; decide))))
            · have h2 : c.toNat = 0x0D := by simpa [ascii_byte_toNat ha] using congrArg UInt8.toNat h1
              exact False.elim (hnl (Or.inr (char_eq_of_toNat_eq (by rw [h2]; decide))))
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rcases ih hnext with heq | ⟨body, nl, tail, hcs, hnl', hno, hat', hle'⟩
        · exact Or.inl heq
        · right; refine ⟨c :: body, nl, tail, by simp [hcs], hnl', fun x hx => ?_, hat', hle'⟩
          rcases List.mem_cons.mp hx with rfl | ht
          · exact ⟨fun h1 => hnl (Or.inl h1), fun h2 => hnl (Or.inr h2)⟩
          · exact hno x ht
    · have hna : 0x80 ≤ c.toNat := by omega
      have hstep := scanChunkSkipComment_nonAscii_step (hstop := hstop) hat hna c.utf8Size (Nat.le_refl _)
      simp only [Nat.sub_self, Nat.add_zero] at hstep
      have hnext := (atSlice_cons_next hat).2
      dsimp only; rw [hstep]
      have hne1 : c ≠ '\n' := fun heq => by subst heq; simp at hna
      have hne2 : c ≠ '\r' := fun heq => by subst heq; simp at hna
      rcases ih hnext with heq | ⟨body, nl, tail, hcs, hnl', hno, hat', hle'⟩
      · exact Or.inl heq
      · right; refine ⟨c :: body, nl, tail, by simp [hcs], hnl', fun x hx => ?_, hat', hle'⟩
        rcases List.mem_cons.mp hx with rfl | ht
        · exact ⟨hne1, hne2⟩
        · exact hno x ht

private theorem wordByteClass_ne_zero_iff_ascii {c : Char} (ha : c.toNat < 0x80) :
    (wordByteClass (UInt8.ofNat c.toNat) != 0) = FunctionalSyntax.isE2LocalChar c := by
  rw [wordByteClass_eq]
  have hlt : ¬ (UInt8.ofNat c.toNat ≥ 0x80) := by
    intro hge; have := ascii_byte_toNat ha; change 0x80 ≤ (UInt8.ofNat c.toNat).toNat at hge; omega
  simp only [hlt, ↓reduceIte]
  by_cases hcol : (UInt8.ofNat c.toNat == 0x3A) = true
  · have hc : c = ':' := by
      have h1 : c.toNat = 0x3A := by simpa [ascii_byte_toNat ha] using congrArg UInt8.toNat (beq_iff_eq.mp hcol)
      exact char_eq_of_toNat_eq (by rw [h1]; decide)
    subst hc; decide
  · simp only [Bool.eq_false_iff.mpr hcol, Bool.false_eq_true, ↓reduceIte,
      isAsciiE2LocalByte_eq_isE2LocalChar ha]
    cases FunctionalSyntax.isE2LocalChar c <;> decide

private theorem scanChunkSkipWord_nonAscii_step {s : String} {len p : Nat}
    {hstop : len ≤ s.utf8ByteSize} {c : Char} {rest : List Char}
    (hat : AtSlice s p len (c :: rest)) (hna : 0x80 ≤ c.toNat) :
    ∀ k ≤ c.utf8Size,
      scanChunkSkipWord s len (p + (c.utf8Size - k)) hstop =
        scanChunkSkipWord s len (p + c.utf8Size) hstop := by
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hklt : c.utf8Size - (k + 1) < c.utf8Size := by omega
    have ⟨hlt, hge⟩ := atSlice_nonAscii_skip_bytes hat hna hklt
    rw [scanChunkSkipWord]; simp only [hlt, ↓reduceDIte]
    have hwc : (wordByteClass (s.getUTF8Byte ⟨p + (c.utf8Size - (k + 1))⟩ (Nat.lt_of_lt_of_le hlt hstop)) != 0) = true := by
      rw [wordByteClass_eq]
      have hge' : s.getUTF8Byte ⟨p + (c.utf8Size - (k + 1))⟩ (Nat.lt_of_lt_of_le hlt hstop) ≥ 0x80 := hge
      simp [hge']
    simp only [hwc, ↓reduceIte]
    have hidx : p + (c.utf8Size - (k + 1)) + 1 = p + (c.utf8Size - k) := by omega
    rw [hidx]; exact ih (by omega)

private theorem scanChunkSkipWord_spec {s : String} {len p : Nat} {hstop : len ≤ s.utf8ByteSize}
    {cs : List Char} (hat : AtSlice s p len cs) :
    let p' := scanChunkSkipWord s len p hstop
    ∃ w tail, cs = w ++ tail ∧
      (∀ c ∈ w, isChunkWordChar c = true) ∧
      (match tail with | [] => True | d :: _ => isChunkWordChar d = false) ∧
      AtSlice s p' len tail := by
  induction cs generalizing p with
  | nil =>
    have hpeq := (atSlice_nil_iff hat).mp rfl; subst hpeq
    dsimp only; rw [scanChunkSkipWord]; simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨[], [], rfl, (fun _ h => by cases h), trivial, hat⟩
  | cons c rest ih =>
    by_cases ha : c.toNat < 0x80
    · have hlt := atSlice_cons_lt hat
      obtain ⟨hba, hsz, hnext⟩ := atSlice_cons_byte_ascii hat (Nat.lt_of_lt_of_le hlt hstop) ha
      dsimp only; rw [scanChunkSkipWord]; simp only [hlt, ↓reduceDIte, hba, wordByteClass_ne_zero_iff_ascii ha]
      by_cases he2 : FunctionalSyntax.isE2LocalChar c = true
      · simp only [he2, ↓reduceIte]
        obtain ⟨w, tail, hcs, hw, hbd, hat'⟩ := ih hnext
        refine ⟨c :: w, tail, by simp [hcs], fun x hx => ?_, hbd, hat'⟩
        rcases List.mem_cons.mp hx with rfl | ht
        · rw [isChunkWordChar_eq_isE2LocalChar_ascii ha]; exact he2
        · exact hw x ht
      · have he2f : FunctionalSyntax.isE2LocalChar c = false := Bool.eq_false_iff.mpr he2
        simp only [he2f, Bool.false_eq_true, ↓reduceIte]
        exact ⟨[], c :: rest, rfl, (fun _ h => by cases h),
          by dsimp only; rw [isChunkWordChar_eq_isE2LocalChar_ascii ha]; exact he2f, hat⟩
    · have hna : 0x80 ≤ c.toNat := by omega
      have hstep := scanChunkSkipWord_nonAscii_step (hstop := hstop) hat hna c.utf8Size (Nat.le_refl _)
      simp only [Nat.sub_self, Nat.add_zero] at hstep
      have hnext := (atSlice_cons_next hat).2
      dsimp only; rw [hstep]
      obtain ⟨w, tail, hcs, hw, hbd, hat'⟩ := ih hnext
      refine ⟨c :: w, tail, by simp [hcs], fun x hx => ?_, hbd, hat'⟩
      rcases List.mem_cons.mp hx with rfl | ht
      · exact isChunkWordChar_nonAscii hna
      · exact hw x ht

/-- Partition invariant linking a starting offset `p`, closing `bodyEnd`, emitted `newSplits`,
    and the non-empty list of `(lo, hi, chunkCs)` segments covering `[p, bodyEnd)`. -/
private inductive SegsPartition (s : String) :
    Nat → Nat → List Nat → List (Nat × Nat × List Char) → Prop where
  | single {lo hi : Nat} {cs : List Char}
      (hle : lo ≤ hi) (hat : AtSlice s lo hi cs) (hcl : ChunkClean cs) :
      SegsPartition s lo hi [] [(lo, hi, cs)]
  | cons {lo sp hi : Nat} {cs : List Char} {sps : List Nat} {rest : List (Nat × Nat × List Char)}
      (hlt : lo < sp) (hat : AtSlice s lo sp cs) (hcl : ChunkClean cs)
      (hend : ∃ pre, cs = pre ++ [')'])
      (hrest : SegsPartition s sp hi sps rest) :
      SegsPartition s lo hi (sp :: sps) ((lo, sp, cs) :: rest)

private theorem segsPartition_prepend {s : String} {p1 p2 bodyEnd : Nat}
    {sps : List Nat} {segs : List (Nat × Nat × List Char)} {u : List Char}
    (hlt : p1 < p2) (hatU : AtSlice s p1 p2 u)
    (hpart : SegsPartition s p2 bodyEnd sps segs)
    (hclean : ∀ cs0, ChunkClean cs0 → ChunkClean (u ++ cs0)) :
    ∃ segs', SegsPartition s p1 bodyEnd sps segs' ∧
      (segs'.map (·.2.2)).flatten = u ++ (segs.map (·.2.2)).flatten := by
  cases hpart with
  | @single _ _ cs0 hle hat0 hcl0 =>
    refine ⟨[(p1, bodyEnd, u ++ cs0)], .single (by omega) (atSlice_append_of_step hatU hat0) (hclean cs0 hcl0), ?_⟩
    simp
  | @cons _ sp _ cs0 sps' rest hlt0 hat0 hcl0 hend0 hrest =>
    obtain ⟨pre, rfl⟩ := hend0
    refine ⟨(p1, sp, u ++ (pre ++ [')'])) :: rest,
      .cons (by omega) (atSlice_append_of_step hatU hat0) (hclean _ hcl0)
        ⟨u ++ pre, by simp [List.append_assoc]⟩ hrest, ?_⟩
    simp [List.append_assoc]

private theorem segsPartition_first_head {s : String} {p bodyEnd : Nat}
    {sps : List Nat} {segs : List (Nat × Nat × List Char)} {afterCs restCs : List Char}
    (hpart : SegsPartition s p bodyEnd sps segs)
    (hcs : restCs = (segs.map (·.2.2)).flatten ++ ')' :: afterCs)
    (hhead : ∀ d r', restCs = d :: r' → isChunkWordChar d = false) :
    match segs with
    | [] => True
    | (_, _, cs0) :: _ =>
      match cs0 with | [] => True | d :: _ => isChunkWordChar d = false := by
  cases hpart with
  | @single _ _ cs0 _ _ _ =>
    cases cs0 with
    | nil => trivial
    | cons d r0 =>
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.cons_append] at hcs
      exact hhead d _ hcs
  | @cons _ sp _ cs0 _ rest _ _ _ _ _ =>
    cases cs0 with
    | nil => trivial
    | cons d r0 =>
      simp only [List.map_cons, List.flatten_cons, List.cons_append] at hcs
      exact hhead d _ hcs

private theorem segsPartition_prepend_word {s : String} {p1 p2 bodyEnd : Nat}
    {sps : List Nat} {segs : List (Nat × Nat × List Char)} {w afterCs restCs : List Char}
    (hlt : p1 < p2) (hne : w ≠ []) (hw : ∀ c ∈ w, isChunkWordChar c = true)
    (hatW : AtSlice s p1 p2 w)
    (hpart : SegsPartition s p2 bodyEnd sps segs)
    (hcs : restCs = (segs.map (·.2.2)).flatten ++ ')' :: afterCs)
    (hhead : ∀ d r', restCs = d :: r' → isChunkWordChar d = false) :
    ∃ segs', SegsPartition s p1 bodyEnd sps segs' ∧
      (segs'.map (·.2.2)).flatten = w ++ (segs.map (·.2.2)).flatten := by
  have hbd := segsPartition_first_head hpart hcs hhead
  cases hpart with
  | @single _ _ cs0 hle hat0 hcl0 =>
    dsimp only at hbd
    refine ⟨[(p1, bodyEnd, w ++ cs0)], .single (by omega) (atSlice_append_of_step hatW hat0)
      (.word hne hw hbd hcl0), ?_⟩
    simp
  | @cons _ sp _ cs0 sps' rest hlt0 hat0 hcl0 hend0 hrest =>
    dsimp only at hbd
    obtain ⟨pre, hpre⟩ := hend0
    refine ⟨(p1, sp, w ++ cs0) :: rest,
      .cons (by omega) (atSlice_append_of_step hatW hat0) (.word hne hw hbd hcl0)
        ⟨w ++ pre, by rw [hpre, List.append_assoc]⟩ hrest, ?_⟩
    simp [List.append_assoc]

private theorem atSlice_prefix_from_split {s : String} {p1 p2 len : Nat} {u tail : List Char}
    (hat1 : AtSlice s p1 len (u ++ tail)) (hat2 : AtSlice s p2 len tail) :
    AtSlice s p1 p2 u := by
  rcases hat1 with ⟨pre1, suf1, hto1, hcb1, hlen1⟩
  rcases hat2 with ⟨pre2, suf2, hto2, hcb2, hlen2⟩
  have hcb_u : charsBytes (pre1 ++ u) = p2 := by
    rw [charsBytes_append, charsBytes_append] at hlen1
    rw [charsBytes_append] at hlen2
    rw [charsBytes_append]; omega
  exact ⟨pre1, tail ++ suf1, by simpa [List.append_assoc] using hto1, hcb1, hcb_u⟩

/-- Main soundness theorem for `scanChunkBoundariesGo`: whenever it returns `some (splitsOut, bodyEnd)`,
    the emitted new splits partition `[p, bodyEnd)` into `SegsPartition` segments followed by `')' :: afterCs`. -/
private theorem scanChunkBoundariesGo_spec :
    ∀ (n : Nat) {s : String} {len chunkBytes p depth nextTarget : Nat}
      {hstop : len ≤ s.utf8ByteSize} {splits splitsOut : Array Nat} {bodyEnd : Nat}
      {cs : List Char},
      len - p ≤ n →
      AtSlice s p len cs →
      scanChunkBoundariesGo s len chunkBytes p depth nextTarget hstop splits = some (splitsOut, bodyEnd) →
      ∃ (newSplits : List Nat) (segs : List (Nat × Nat × List Char)) (afterCs : List Char),
        splitsOut.toList = splits.toList ++ newSplits ∧
        p ≤ bodyEnd ∧ bodyEnd < len ∧
        SegsPartition s p bodyEnd newSplits segs ∧
        AtSlice s (bodyEnd + 1) len afterCs ∧
        cs = (segs.map (·.2.2)).flatten ++ ')' :: afterCs := by
  intro n; induction n with
  | zero =>
    intro s len chunkBytes p depth nextTarget hstop splits splitsOut bodyEnd cs hlen _ hgo
    rw [scanChunkBoundariesGo] at hgo
    simp [show ¬ p < len by omega] at hgo
  | succ n ih =>
    intro s len chunkBytes p depth nextTarget hstop splits splitsOut bodyEnd cs hlen hat hgo
    cases cs with
    | nil =>
      have hpeq := (atSlice_nil_iff hat).mp rfl; subst hpeq
      rw [scanChunkBoundariesGo] at hgo; simp at hgo
    | cons c rest =>
      have hlt := atSlice_cons_lt hat
      have hnext_raw := (atSlice_cons_next hat).2
      rw [scanChunkBoundariesGo] at hgo
      simp only [hlt, ↓reduceDIte] at hgo
      by_cases ha : c.toNat < 0x80
      · obtain ⟨hba, hsz, hnext⟩ := atSlice_cons_byte_ascii hat (Nat.lt_of_lt_of_le hlt hstop) ha
        rw [hba] at hgo
        -- Branch 1: '<' (0x3C)
        by_cases hltc : c = '<'
        · subst hltc
          simp only [show UInt8.ofNat '<'.toNat == 0x3C from by decide, ↓reduceIte] at hgo
          have hiri := scanChunkSkipIRI_spec (hstop := hstop) hnext
          dsimp only at hiri
          rcases hiri with ⟨hp'_len, hall⟩ | ⟨inner, tail, hrest, hno, hat', hlt', hle'⟩
          · -- No '>' found: `scanChunkBoundariesGo` returns `none`!
            have hcond : (decide (scanChunkSkipIRI s len (p + 1) hstop ≥ len) &&
                (scanChunkSkipIRI s len (p + 1) hstop == 0 ||
                 byteAt s (scanChunkSkipIRI s len (p + 1) hstop - 1) != 0x3E)) = true := by
              rw [hp'_len]
              have hlen_ge : decide (len ≥ len) = true := by simp
              have hne_end : (len == 0 || byteAt s (len - 1) != 0x3E) = true := by
                by_cases hlen1 : p + 1 = len
                · have hsub : len - 1 = p := by omega
                  rw [hsub, (atSlice_cons_byteAt_ascii hat (by decide)).1]
                  simp
                · have h3e := hall (len - 1) (by omega) (by omega)
                  simp [bne_iff_ne, h3e]
              simp [hne_end]
            simp [hcond] at hgo
          · split at hgo
            · cases hgo
            · obtain ⟨ns, segs, afterCs, hsp, hle_be, hlt_be, hpart, hat_af, htail⟩ :=
                ih (by omega) hat' hgo
              have hatU : AtSlice s p (scanChunkSkipIRI s len (p + 1) hstop) ('<' :: (inner ++ ['>'])) :=
                atSlice_prefix_from_split (by simpa [hrest, List.append_assoc] using hat) hat'
              obtain ⟨segs', hpart', hflat'⟩ :=
                segsPartition_prepend (by omega) hatU hpart (fun cs0 hcl0 => by
                  simpa [List.cons_append, List.append_assoc] using ChunkClean.iri hno hcl0)
              refine ⟨ns, segs', afterCs, hsp, by omega, hlt_be, hpart', hat_af, ?_⟩
              rw [hrest, htail, hflat']; simp [List.cons_append, List.append_assoc]
        have hne_lt : (UInt8.ofNat c.toNat == 0x3C) = false := by
          cases hb : (UInt8.ofNat c.toNat == 0x3C) with
          | false => rfl
          | true =>
            have h1 : c.toNat = 0x3C := by simpa [ascii_byte_toNat ha] using congrArg UInt8.toNat (beq_iff_eq.mp hb)
            exact False.elim (hltc (char_eq_of_toNat_eq h1))
        simp only [hne_lt, Bool.false_eq_true, ↓reduceIte] at hgo
        -- Branch 2: '(' (0x28)
        by_cases hlpc : c = '('
        · subst hlpc
          simp only [show UInt8.ofNat '('.toNat == 0x28 from by decide, ↓reduceIte] at hgo
          obtain ⟨ns, segs, afterCs, hsp, hle_be, hlt_be, hpart, hat_af, hrest⟩ :=
            ih (by omega) hnext hgo
          have hatU : AtSlice s p (p + 1) ['('] := atSlice_prefix_from_split (by simpa using hat) hnext
          obtain ⟨segs', hpart', hflat'⟩ :=
            segsPartition_prepend (by omega) hatU hpart (fun cs0 hcl0 =>
              ChunkClean.punct (by decide) (by decide) (by decide) (by decide) (by decide) hcl0)
          refine ⟨ns, segs', afterCs, hsp, by omega, hlt_be, hpart', hat_af, ?_⟩
          rw [hrest, hflat']; simp
        have hne_lp : (UInt8.ofNat c.toNat == 0x28) = false := by
          cases hb : (UInt8.ofNat c.toNat == 0x28) with
          | false => rfl
          | true =>
            have h1 : c.toNat = 0x28 := by simpa [ascii_byte_toNat ha] using congrArg UInt8.toNat (beq_iff_eq.mp hb)
            exact False.elim (hlpc (char_eq_of_toNat_eq h1))
        simp only [hne_lp, Bool.false_eq_true, ↓reduceIte] at hgo
        -- Branch 3: ')' (0x29)
        by_cases hrpc : c = ')'
        · subst hrpc
          simp only [show UInt8.ofNat ')'.toNat == 0x29 from by decide, ↓reduceIte] at hgo
          by_cases hd0 : (depth == 0) = true
          · simp only [hd0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hgo
            rcases hgo with ⟨rfl, rfl⟩
            refine ⟨[], [(p, p, [])], rest, by simp, Nat.le_refl _, hlt,
              .single (Nat.le_refl _) (atSlice_prefix_from_split (by simpa using hat) hat) .nil,
              hnext, by simp⟩
          · simp only [Bool.eq_false_iff.mpr hd0, Bool.false_eq_true, ↓reduceIte] at hgo
            have hatU : AtSlice s p (p + 1) [')'] := atSlice_prefix_from_split (by simpa using hat) hnext
            split at hgo
            · -- Emit a split at `p + 1`!
              obtain ⟨ns, segs, afterCs, hsp, hle_be, hlt_be, hpart, hat_af, hrest⟩ :=
                ih (by omega) hnext hgo
              simp only [Array.toList_push, List.append_assoc, List.singleton_append] at hsp
              refine ⟨(p + 1) :: ns, (p, p + 1, [')']) :: segs, afterCs, hsp, by omega, hlt_be,
                .cons (by omega) hatU
                  (.punct (by decide) (by decide) (by decide) (by decide) (by decide) .nil)
                  ⟨[], rfl⟩ hpart, hat_af, ?_⟩
              rw [hrest]; simp
            · -- No split emitted; prepend `')'` onto the first segment
              obtain ⟨ns, segs, afterCs, hsp, hle_be, hlt_be, hpart, hat_af, hrest⟩ :=
                ih (by omega) hnext hgo
              obtain ⟨segs', hpart', hflat'⟩ :=
                segsPartition_prepend (by omega) hatU hpart (fun cs0 hcl0 =>
                  ChunkClean.punct (by decide) (by decide) (by decide) (by decide) (by decide) hcl0)
              refine ⟨ns, segs', afterCs, hsp, by omega, hlt_be, hpart', hat_af, ?_⟩
              rw [hrest, hflat']; simp
        have hne_rp : (UInt8.ofNat c.toNat == 0x29) = false := by
          cases hb : (UInt8.ofNat c.toNat == 0x29) with
          | false => rfl
          | true =>
            have h1 : c.toNat = 0x29 := by simpa [ascii_byte_toNat ha] using congrArg UInt8.toNat (beq_iff_eq.mp hb)
            exact False.elim (hrpc (char_eq_of_toNat_eq h1))
        simp only [hne_rp, Bool.false_eq_true, ↓reduceIte] at hgo
        -- Branch 4: ASCII whitespace
        rw [isAsciiWS_eq_isWSChar ha] at hgo
        by_cases hws : FunctionalSyntax.isWSChar c = true
        · simp only [hws, ↓reduceIte] at hgo
          obtain ⟨ns, segs, afterCs, hsp, hle_be, hlt_be, hpart, hat_af, hrest⟩ :=
            ih (by omega) hnext hgo
          have hatU : AtSlice s p (p + 1) [c] := atSlice_prefix_from_split (by simpa using hat) hnext
          obtain ⟨segs', hpart', hflat'⟩ :=
            segsPartition_prepend (by omega) hatU hpart (fun cs0 hcl0 => ChunkClean.ws hws hcl0)
          refine ⟨ns, segs', afterCs, hsp, by omega, hlt_be, hpart', hat_af, ?_⟩
          rw [hrest, hflat']; simp
        have hwsf : FunctionalSyntax.isWSChar c = false := Bool.eq_false_iff.mpr hws
        simp only [hwsf, Bool.false_eq_true, ↓reduceIte] at hgo
        -- Branch 5: '"' (0x22)
        by_cases hqc : c = '"'
        · subst hqc
          simp only [show UInt8.ofNat '"'.toNat == 0x22 from by decide, ↓reduceIte] at hgo
          split at hgo
          · rename_i p' hstr
            obtain ⟨inner, tail, hrest, hsi, hat', hle'⟩ := scanChunkSkipStr_spec hnext hstr
            have hgt : p + 1 < p' := by
              have h1 := atSlice_bounds hat'; have h2 := atSlice_bounds hnext
              rw [hrest, charsBytes_append, charsBytes_cons] at h2
              have := Char.utf8Size_pos '"'; omega
            obtain ⟨ns, segs, afterCs, hsp, hle_be, hlt_be, hpart, hat_af, htail⟩ :=
              ih (by omega) hat' hgo
            have hatU : AtSlice s p p' ('"' :: (inner ++ ['"'])) :=
              atSlice_prefix_from_split (by simpa [hrest, List.append_assoc] using hat) hat'
            obtain ⟨segs', hpart', hflat'⟩ :=
              segsPartition_prepend (by omega) hatU hpart (fun cs0 hcl0 => by
                simpa [List.cons_append, List.append_assoc] using ChunkClean.str hsi hcl0)
            refine ⟨ns, segs', afterCs, hsp, by omega, hlt_be, hpart', hat_af, ?_⟩
            rw [hrest, htail, hflat']; simp [List.cons_append, List.append_assoc]
          · cases hgo
        have hne_q : (UInt8.ofNat c.toNat == 0x22) = false := by
          cases hb : (UInt8.ofNat c.toNat == 0x22) with
          | false => rfl
          | true =>
            have h1 : c.toNat = 0x22 := by simpa [ascii_byte_toNat ha] using congrArg UInt8.toNat (beq_iff_eq.mp hb)
            exact False.elim (hqc (char_eq_of_toNat_eq h1))
        simp only [hne_q, Bool.false_eq_true, ↓reduceIte] at hgo
        -- Branch 6: '#' (0x23)
        by_cases hhc : c = '#'
        · subst hhc
          simp only [show UInt8.ofNat '#'.toNat == 0x23 from by decide, ↓reduceIte] at hgo
          have hcom := scanChunkSkipComment_spec (hstop := hstop) hnext
          dsimp only at hcom
          rcases hcom with hp'_len | ⟨body, nl, tail, hrest, hnl, hno, hat', hle'⟩
          · rw [hp'_len] at hgo; rw [scanChunkBoundariesGo] at hgo; simp at hgo
          · have hge_c : p + 1 ≤ scanChunkSkipComment s len (p + 1) hstop := by
              have h1 := atSlice_bounds hat'; have h2 := atSlice_bounds hnext
              rw [hrest, charsBytes_append, charsBytes_cons] at h2; omega
            obtain ⟨ns, segs, afterCs, hsp, hle_be, hlt_be, hpart, hat_af, htail⟩ :=
              ih (by omega) hat' hgo
            have hatU : AtSlice s p (scanChunkSkipComment s len (p + 1) hstop) ('#' :: (body ++ [nl])) :=
              atSlice_prefix_from_split (by simpa [hrest, List.append_assoc] using hat) hat'
            obtain ⟨segs', hpart', hflat'⟩ :=
              segsPartition_prepend (by omega) hatU hpart (fun cs0 hcl0 => by
                simpa [List.cons_append, List.append_assoc] using ChunkClean.comment hnl hno hcl0)
            refine ⟨ns, segs', afterCs, hsp, by omega, hlt_be, hpart', hat_af, ?_⟩
            rw [hrest, htail, hflat']; simp [List.cons_append, List.append_assoc]
        have hne_h : (UInt8.ofNat c.toNat == 0x23) = false := by
          cases hb : (UInt8.ofNat c.toNat == 0x23) with
          | false => rfl
          | true =>
            have h1 : c.toNat = 0x23 := by simpa [ascii_byte_toNat ha] using congrArg UInt8.toNat (beq_iff_eq.mp hb)
            exact False.elim (hhc (char_eq_of_toNat_eq h1))
        simp only [hne_h, Bool.false_eq_true, ↓reduceIte] at hgo
        -- Branch 7: wordByteClass != 0 (E2 local char)
        rw [wordByteClass_ne_zero_iff_ascii ha] at hgo
        by_cases he2 : FunctionalSyntax.isE2LocalChar c = true
        · simp only [he2, ↓reduceIte] at hgo
          obtain ⟨w, tail, hrest, hw, hbd, hat'⟩ := scanChunkSkipWord_spec (hstop := hstop) hnext
          have hge_w : p + 1 ≤ scanChunkSkipWord s len (p + 1) hstop := by
            have h1 := atSlice_bounds hat'; have h2 := atSlice_bounds hnext
            rw [hrest, charsBytes_append] at h2; omega
          obtain ⟨ns, segs, afterCs, hsp, hle_be, hlt_be, hpart, hat_af, htail⟩ :=
            ih (by omega) hat' hgo
          have hatW : AtSlice s p (scanChunkSkipWord s len (p + 1) hstop) (c :: w) :=
            atSlice_prefix_from_split (by simpa [hrest, List.cons_append] using hat) hat'
          have hw' : ∀ x ∈ c :: w, isChunkWordChar x = true := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | ht
            · rw [isChunkWordChar_eq_isE2LocalChar_ascii ha]; exact he2
            · exact hw x ht
          have hbd_fn : ∀ d r', tail = d :: r' → isChunkWordChar d = false := by
            intro d r' heq; subst heq; exact hbd
          obtain ⟨segs', hpart', hflat'⟩ :=
            segsPartition_prepend_word (by omega) (List.cons_ne_nil _ _) hw' hatW hpart htail hbd_fn
          refine ⟨ns, segs', afterCs, hsp, by omega, hlt_be, hpart', hat_af, ?_⟩
          rw [hrest, htail, hflat']; simp [List.cons_append, List.append_assoc]
        · -- Branch 8: other ASCII punctuation
          have he2f : FunctionalSyntax.isE2LocalChar c = false := Bool.eq_false_iff.mpr he2
          have hcw_f : isChunkWordChar c = false := by
            rw [isChunkWordChar_eq_isE2LocalChar_ascii ha]; exact he2f
          simp only [he2f, Bool.false_eq_true, ↓reduceIte] at hgo
          obtain ⟨ns, segs, afterCs, hsp, hle_be, hlt_be, hpart, hat_af, hrest⟩ :=
            ih (by omega) hnext hgo
          have hatU : AtSlice s p (p + 1) [c] := atSlice_prefix_from_split (by simpa using hat) hnext
          obtain ⟨segs', hpart', hflat'⟩ :=
            segsPartition_prepend (by omega) hatU hpart (fun cs0 hcl0 =>
              ChunkClean.punct hltc hqc hhc hwsf hcw_f hcl0)
          refine ⟨ns, segs', afterCs, hsp, by omega, hlt_be, hpart', hat_af, ?_⟩
          rw [hrest, hflat']; simp
      · -- Non-ASCII character: byte 0 is >= 0x80, so it takes the `wordByteClass != 0` branch!
        have hna : 0x80 ≤ c.toNat := by omega
        have hge := atSlice_cons_byte_nonAscii hat (Nat.lt_of_lt_of_le hlt hstop) hna
        have hne_lt : (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x3C) = false := by
          cases hb : (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x3C) with
          | false => rfl | true => rw [beq_iff_eq.mp hb] at hge; simp at hge
        have hne_lp : (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x28) = false := by
          cases hb : (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x28) with
          | false => rfl | true => rw [beq_iff_eq.mp hb] at hge; simp at hge
        have hne_rp : (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x29) = false := by
          cases hb : (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x29) with
          | false => rfl | true => rw [beq_iff_eq.mp hb] at hge; simp at hge
        have hne_ws : ByteScan.isAsciiWS (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)) = false := by
          unfold ByteScan.isAsciiWS
          cases hb : (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x20 ||
              s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x09 ||
              s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x0A ||
              s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x0D) with
          | false => rfl
          | true =>
            simp only [Bool.or_eq_true, beq_iff_eq] at hb
            rcases hb with ((h1 | h1) | h1) | h1 <;> (rw [h1] at hge; simp at hge)
        have hne_q : (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x22) = false := by
          cases hb : (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x22) with
          | false => rfl | true => rw [beq_iff_eq.mp hb] at hge; simp at hge
        have hne_h : (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x23) = false := by
          cases hb : (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x23) with
          | false => rfl | true => rw [beq_iff_eq.mp hb] at hge; simp at hge
        have hwc : (wordByteClass (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)) != 0) = true := by
          rw [wordByteClass_eq]; have hge' : s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) ≥ 0x80 := hge
          simp [hge']
        simp only [hne_lt, hne_lp, hne_rp, hne_ws, hne_q, hne_h, hwc, Bool.false_eq_true, ↓reduceIte] at hgo
        -- Remaining `c.utf8Size - 1` bytes of `c` are all >= 0x80, so `scanChunkSkipWord` skips right to `p + c.utf8Size`!
        have hsz_pos : 1 ≤ c.utf8Size := Char.utf8Size_pos c
        have hskip_c := scanChunkSkipWord_nonAscii_step (hstop := hstop) hat hna (c.utf8Size - 1) (by omega)
        have hidx : p + (c.utf8Size - (c.utf8Size - 1)) = p + 1 := by omega
        rw [hidx] at hskip_c
        rw [hskip_c] at hgo
        obtain ⟨w, tail, hrest, hw, hbd, hat'⟩ := scanChunkSkipWord_spec (hstop := hstop) hnext_raw
        have hge_w : p + c.utf8Size ≤ scanChunkSkipWord s len (p + c.utf8Size) hstop := by
          have h1 := atSlice_bounds hat'; have h2 := atSlice_bounds hnext_raw
          rw [hrest, charsBytes_append] at h2; omega
        obtain ⟨ns, segs, afterCs, hsp, hle_be, hlt_be, hpart, hat_af, htail⟩ :=
          ih (by omega) hat' hgo
        have hatW : AtSlice s p (scanChunkSkipWord s len (p + c.utf8Size) hstop) (c :: w) :=
          atSlice_prefix_from_split (by simpa [hrest, List.cons_append] using hat) hat'
        have hw' : ∀ x ∈ c :: w, isChunkWordChar x = true := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | ht
          · exact isChunkWordChar_nonAscii hna
          · exact hw x ht
        have hbd_fn : ∀ d r', tail = d :: r' → isChunkWordChar d = false := by
          intro d r' heq; subst heq; exact hbd
        obtain ⟨segs', hpart', hflat'⟩ :=
          segsPartition_prepend_word (by omega) (List.cons_ne_nil _ _) hw' hatW hpart htail hbd_fn
        refine ⟨ns, segs', afterCs, hsp, by omega, hlt_be, hpart', hat_af, ?_⟩
        rw [hrest, htail, hflat']; simp [List.cons_append, List.append_assoc]

/-- `buildChunkRangesGo` matches a `SegsPartition` starting at `splits[i..]`. -/
private theorem buildChunkRangesGo_spec {s : String} {splits : Array Nat} :
    ∀ {k i cur bodyEnd : Nat} {sps : List Nat} {segs : List (Nat × Nat × List Char)}
      {acc : Array (Nat × Nat)},
      splits.size - i ≤ k →
      splits.toList.drop i = sps →
      SegsPartition s cur bodyEnd sps segs →
      let (curEnd, ranges) := buildChunkRangesGo splits i cur acc
      ∃ (lastCs : List Char) (initSegs : List (Nat × Nat × List Char)),
        ranges.toList = acc.toList ++ initSegs.map (fun q => (q.1, q.2.1)) ∧
        curEnd ≤ bodyEnd ∧
        AtSlice s curEnd bodyEnd lastCs ∧ ChunkClean lastCs ∧
        (∀ q ∈ initSegs, AtSlice s q.1 q.2.1 q.2.2 ∧ ChunkClean q.2.2 ∧ ∃ pre, q.2.2 = pre ++ [')']) ∧
        (segs.map (·.2.2)).flatten = (initSegs.map (·.2.2)).flatten ++ lastCs := by
  intro k; induction k with
  | zero =>
    intro i cur bodyEnd sps segs acc hlen hdrop hpart
    have hge : ¬ i < splits.size := by omega
    have hnil : sps = [] := by
      rw [← hdrop]; exact List.drop_eq_nil_of_le (by simp; omega)
    subst hnil
    cases hpart with
    | @single _ _ cs hle hat hcl =>
      dsimp only; rw [buildChunkRangesGo]; simp only [hge, ↓reduceDIte]
      exact ⟨cs, [], by simp, hle, hat, hcl, (fun _ h => by cases h), by simp⟩
  | succ k ih =>
    intro i cur bodyEnd sps segs acc hlen hdrop hpart
    by_cases hi : i < splits.size
    · have hdrop_cons : splits.toList.drop i = splits[i] :: splits.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hi])]; rfl
      rw [hdrop_cons] at hdrop
      subst hdrop
      cases hpart with
      | @cons _ sp _ cs sps' rest hlt hat hcl hend hrest =>
        dsimp only; rw [buildChunkRangesGo]; simp only [hi, ↓reduceDIte]
        simp only [gt_iff_lt, hlt, ↓reduceIte]
        have hih := ih (i := i + 1) (cur := splits[i]) (bodyEnd := bodyEnd)
          (acc := acc.push (cur, splits[i])) (by omega) rfl hrest
        obtain ⟨lastCs, initSegs, hrng, hcur, hatL, hclL, hall, hflat⟩ := hih
        refine ⟨lastCs, (cur, splits[i], cs) :: initSegs, ?_, hcur, hatL, hclL, ?_, ?_⟩
        · simpa [Array.toList_push, List.append_assoc] using hrng
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | ht
          · exact ⟨hat, hcl, hend⟩
          · exact hall q ht
        · simp [hflat, List.append_assoc]
    · have hnil : sps = [] := by
        rw [← hdrop]; exact List.drop_eq_nil_of_le (by simp; omega)
      subst hnil
      cases hpart with
      | @single _ _ cs hle hat hcl =>
        dsimp only; rw [buildChunkRangesGo]; simp only [hi, ↓reduceDIte]
        exact ⟨cs, [], by simp, hle, hat, hcl, (fun _ h => by cases h), by simp⟩

/-- Complete soundness of `scanChunkBoundaries` + `buildChunkRanges`:
    the resulting `ranges` correspond 1-to-1 with `ChunkClean` character slices `chunkCss`
    whose interior entries end with `')'`, followed by `')' :: afterCs` at `bodyEnd + 1`. -/
theorem scanChunkBoundaries_ranges_spec {s : String} {len bodyStart chunkBytes bodyEnd : Nat}
    {splits : Array Nat} {bodyCs : List Char}
    (hat : AtSlice s bodyStart len bodyCs)
    (hscan : scanChunkBoundaries s len bodyStart chunkBytes = some (splits, bodyEnd)) :
    let ranges := buildChunkRanges splits bodyStart bodyEnd
    ∃ (chunkCss : List (List Char)) (afterCs : List Char),
      chunkCss.length = ranges.size ∧
      (∀ i (hi : i < ranges.size) (hi' : i < chunkCss.length),
        AtSlice s ranges[i].1 ranges[i].2 (chunkCss[i]'hi') ∧
        ChunkClean (chunkCss[i]'hi')) ∧
      (∀ i (hi : i + 1 < chunkCss.length), ∃ pre, chunkCss[i] = pre ++ [')']) ∧
      AtSlice s (bodyEnd + 1) len afterCs ∧
      bodyCs = chunkCss.flatten ++ ')' :: afterCs := by
  unfold scanChunkBoundaries at hscan
  split at hscan
  · rename_i hstop
    obtain ⟨ns, segs, afterCs, hsp, hle_be, hlt_be, hpart, hat_af, hbody⟩ :=
      scanChunkBoundariesGo_spec (len - bodyStart) (Nat.le_refl _) hat hscan
    simp only [List.nil_append] at hsp
    have hgo := buildChunkRangesGo_spec (s := s) (splits := splits)
      (k := splits.size) (i := 0) (cur := bodyStart) (bodyEnd := bodyEnd)
      (acc := Array.mkEmpty (splits.size + 1)) (by omega) (by simpa using hsp) hpart
    dsimp only; unfold buildChunkRanges
    obtain ⟨curEnd, rng0, hbg⟩ : ∃ curEnd rng0,
        buildChunkRangesGo splits 0 bodyStart (Array.mkEmpty (splits.size + 1)) = (curEnd, rng0) :=
      ⟨_, _, rfl⟩
    rw [hbg] at hgo ⊢; dsimp only at hgo ⊢
    obtain ⟨lastCs, initSegs, hrng, hcur, hatL, hclL, hall, hflat⟩ := hgo
    have hme : (Array.mkEmpty (splits.size + 1) : Array (Nat × Nat)).toList = [] := rfl
    rw [hme, List.nil_append] at hrng
    by_cases hgt : bodyEnd > curEnd
    · simp only [hgt, ↓reduceIte]
      refine ⟨initSegs.map (·.2.2) ++ [lastCs], afterCs, ?_, ?_, ?_, hat_af, ?_⟩
      · have hsz : rng0.size = initSegs.length := by
          have := congrArg List.length hrng; simpa using this
        simp [hsz]
      · intro i hi hi'
        have hsz : rng0.size = initSegs.length := by
          have := congrArg List.length hrng; simpa using this
        by_cases hlt_i : i < rng0.size
        · have hgi : (rng0.push (curEnd, bodyEnd))[i] = rng0[i] := Array.getElem_push_lt hlt_i
          have hli : (initSegs.map (·.2.2) ++ [lastCs])[i]'hi' =
              (initSegs[i]'(by omega)).2.2 := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_map]
          have hr_eq : rng0[i] = ((initSegs[i]'(by omega)).1, (initSegs[i]'(by omega)).2.1) := by
            have h1 : rng0.toList[i]'(by simpa using hlt_i) =
                (initSegs.map (fun q => (q.1, q.2.1)))[i]'(by simp; omega) := by
              simp only [hrng]
            simpa [List.getElem_map] using h1
          have hq := hall (initSegs[i]'(by omega)) (List.getElem_mem _)
          rw [hgi, hr_eq, hli]; exact ⟨hq.1, hq.2.1⟩
        · have hieq : i = rng0.size := by simp at hi; omega
          subst hieq
          have hgi : (rng0.push (curEnd, bodyEnd))[rng0.size] = (curEnd, bodyEnd) := by
            simp
          have hli : (initSegs.map (·.2.2) ++ [lastCs])[rng0.size]'hi' = lastCs := by
            rw [List.getElem_append_right (by simp [hsz])]; simp [hsz]
          rw [hgi, hli]; exact ⟨hatL, hclL⟩
      · intro i hi
        have hlt_i : i < initSegs.length := by simp at hi; omega
        have hli : (initSegs.map (·.2.2) ++ [lastCs])[i] = (initSegs[i]'hlt_i).2.2 := by
          rw [List.getElem_append_left (by simp [hlt_i]), List.getElem_map]
        rw [hli]; exact (hall (initSegs[i]'hlt_i) (List.getElem_mem _)).2.2
      · rw [hbody, hflat]; simp
    · have hcur_eq : curEnd = bodyEnd := by omega
      subst hcur_eq
      have hlast_nil : lastCs = [] := (atSlice_nil_iff hatL).mpr rfl
      subst hlast_nil
      simp only [hgt, ↓reduceIte]
      refine ⟨initSegs.map (·.2.2), afterCs, ?_, ?_, ?_, hat_af, ?_⟩
      · have hsz : rng0.size = initSegs.length := by
          have := congrArg List.length hrng; simpa using this
        simp [hsz]
      · intro i hi hi'
        have hsz : rng0.size = initSegs.length := by
          have := congrArg List.length hrng; simpa using this
        have hli : (initSegs.map (·.2.2))[i]'hi' = (initSegs[i]'(by omega)).2.2 := by
          rw [List.getElem_map]
        have hr_eq : rng0[i] = ((initSegs[i]'(by omega)).1, (initSegs[i]'(by omega)).2.1) := by
          have h1 : rng0.toList[i]'(by simpa using hi) =
              (initSegs.map (fun q => (q.1, q.2.1)))[i]'(by simp; omega) := by
            simp only [hrng]
          simpa [List.getElem_map] using h1
        have hq := hall (initSegs[i]'(by omega)) (List.getElem_mem _)
        rw [hr_eq, hli]; exact ⟨hq.1, hq.2.1⟩
      · intro i hi
        have hlt_i : i < initSegs.length := by simp at hi; omega
        rw [List.getElem_map]; exact (hall (initSegs[i]'hlt_i) (List.getElem_mem _)).2.2
      · rw [hbody, hflat]; simp
  · cases hscan

/-! ### 3. `parseBodyChunkLoop` and `parseBodyChunk` Soundness -/

/-- Whenever `parseBodyChunkLoop` succeeds on `[stF.pos, hi)`, the slice tokenizes to `chunkToks`
    satisfying `RefBodyItems`, with exact output lists and final `iriBudget`. -/
theorem parseBodyChunkLoop_sound {src : String} {hi : Nat} {docId : String} :
    ∀ (n : Nat) {stF : ParseState} {cs : List Char} {stR : ExpandState}
      (hrel : StreamStateRel src hi stF cs stR) (_hdoc : stF.docId = docId)
      (_hlen : hi - stF.pos ≤ n)
      (impsF : Array IRI) (declsF : Array EntityDecl) (annotsF : Array AnnotationAxiom)
      (axiomsF : Array Axiom) (rulesF : Array SWRL.SWRLRule) {res : ChunkResult},
      parseBodyChunkLoop src hi stF hrel.peekValid impsF declsF annotsF axiomsF rulesF = .ok res →
      ∃ chunkToks stR_end impsNew declsNew annotsNew axiomsNew rulesNew,
        FunctionalSyntax.tokenizeCharsGo cs [] = .ok chunkToks ∧
        RefBodyItems docId chunkToks stR impsNew declsNew annotsNew axiomsNew rulesNew stR_end ∧
        res.imps.toList = impsF.toList ++ impsNew ∧
        res.decls.toList = declsF.toList ++ declsNew ∧
        res.annots.toList = annotsF.toList ++ annotsNew ∧
        res.axioms.toList = axiomsF.toList ++ axiomsNew ∧
        res.rules.toList = rulesF.toList ++ rulesNew ∧
        stR_end.iriBudget = some res.iriLeft := by
  intro n; induction n with
  | zero =>
    intro stF cs stR hrel _ hlen impsF declsF annotsF axiomsF rulesF res h
    have ⟨hp_ok, _⟩ := peek_rel hrel
    rw [parseBodyChunkLoop] at h
    split at h
    · cases h
    · rename_i st1 hp
      obtain ⟨hrel1, _, hp_none, _⟩ := hp_ok none st1 hp
      have href_none := hp_none rfl
      injection h with hres; subst hres
      exact ⟨[], stR, [], [], [], [], [],
        tokenizeCharsGo_eq_nil_iff.mpr href_none, .nil stR,
        by simp, by simp, by simp, by simp, by simp, hrel1.expandRel.budget_eq⟩
    · rename_i tok st1 hp
      obtain ⟨hrel1, _, _, hp_some⟩ := hp_ok (some tok) st1 hp
      obtain ⟨hpk1, _, _, _, _⟩ := hp_some tok rfl
      have hpos1 := peek_pos_eq hp
      have := hrel1.peekValid tok hpk1
      omega
  | succ n ih =>
    intro stF cs stR hrel hdoc hlen impsF declsF annotsF axiomsF rulesF res h
    have ⟨hp_ok, _⟩ := peek_rel hrel
    rw [parseBodyChunkLoop] at h
    split at h
    · cases h
    · rename_i st1 hp
      obtain ⟨hrel1, _, hp_none, _⟩ := hp_ok none st1 hp
      have href_none := hp_none rfl
      injection h with hres; subst hres
      exact ⟨[], stR, [], [], [], [], [],
        tokenizeCharsGo_eq_nil_iff.mpr href_none, .nil stR,
        by simp, by simp, by simp, by simp, by simp, hrel1.expandRel.budget_eq⟩
    · rename_i tok st1 hp
      obtain ⟨hrel1, hdoc1, _, hp_some⟩ := hp_ok (some tok) st1 hp
      obtain ⟨hpk1, restCs1, href1, _, htwf1⟩ := hp_some tok rfl
      have hpos1 := peek_pos_eq hp
      have hdoc1' : st1.docId = docId := hdoc1.trans hdoc
      by_cases himp : (tok.kw == .kwImport) = true
      · simp only [himp, ↓reduceIte] at h
        have htok_imp : tokToRef src tok = .keyword "Import" :=
          (tok_kw_eq_iff htwf1 .kwImport "Import" rfl).mp himp
        obtain ⟨restCs1', href1', _, hrel2⟩ := consumePeeked_rel hrel1 hpk1
        split at h; · cases h
        rename_i _ st2 hn
        have hlt2 := (nextTok_pos_valid hrel1.peekValid hn).1
        have hst2_eq : st2 = { st1 with pos := tok.nextPos, peeked := none } := by
          unfold nextTok at hn; rw [hpk1] at hn
          injection hn with h1; injection h1 with _ hs; exact hs.symm
        subst hst2_eq
        split at h; · cases h
        rename_i st3 hlp
        have hlt3 := (expectLParen_pos_valid (nextTok_pos_valid hrel1.peekValid hn).2 hlp).1
        split at h; · cases h
        rename_i target st4 hi'
        have hlt4 := (parseIRI_pos_valid (expectLParen_pos_valid (nextTok_pos_valid hrel1.peekValid hn).2 hlp).2 hi').1
        split at h; · cases h
        rename_i st5 hrp
        have hlt5 := (expectRParen_pos_valid (parseIRI_pos_valid (expectLParen_pos_valid (nextTok_pos_valid hrel1.peekValid hn).2 hlp).2 hi').2 hrp).1
        have hstep2 := expectLParen_sim hrel2
        obtain ⟨cs3, stR3, hrel3, hdoc3, hback3⟩ := hstep2.1 () st3 hlp
        have hstep3 := parseIRI_sim hrel3
        obtain ⟨cs4, stR4, hrel4, hdoc4, hback4⟩ := hstep3.1 target st4 hi'
        have hstep4 := expectRParen_sim (ctx := "Import") hrel4
        obtain ⟨cs5, stR5, hrel5, hdoc5, hback5⟩ := hstep4.1 () st5 hrp
        have hdoc5' : st5.docId = docId := hdoc5.trans (hdoc4.trans (hdoc3.trans hdoc1'))
        obtain ⟨remToks, stR_end, impsNew, declsNew, annotsNew, axiomsNew, rulesNew,
          htok5, hbi5, hI, hD, hA, hX, hR, hbud⟩ :=
          ih hrel5 hdoc5' (by omega) (impsF.push target) declsF annotsF axiomsF rulesF h
        obtain ⟨ts4, htok4, hrpR⟩ := hback5 remToks htok5
        obtain ⟨ts3, htok3, hiriR⟩ := hback4 ts4 htok4
        obtain ⟨ts2, htok2, hlpR⟩ := hback3 ts3 htok3
        have htok1 : FunctionalSyntax.tokenizeCharsGo cs [] = .ok (tokToRef src tok :: ts2) :=
          tokenizeCharsGo_eq_cons_iff.mpr ⟨restCs1', href1', htok2⟩
        cases ts2 with
        | nil => simp at hlpR
        | cons t1 r1 =>
          cases t1 with
          | lparen =>
            injection hlpR with h1; injection h1 with _ h2; injection h2 with hr1 hs3
            subst r1; subst hs3
            have hne_rp : ∀ r, tokToRef src tok :: .lparen :: ts3 ≠ .rparen :: r := by
              intro r heq; injection heq with ht; rw [htok_imp] at ht; cases ht
            have hitemR : FunctionalSyntax.parseBodyItem docId (tokToRef src tok :: .lparen :: ts3) stR =
                .ok (.imp target, remToks, stR5) := by
              dsimp only at hrpR
              cases hrp_eq : expectRParenTok "Import" ts4 with
              | error _ => rw [hrp_eq] at hrpR; cases hrpR
              | ok rem' =>
                rw [hrp_eq] at hrpR
                simp only [Except.ok.injEq, Prod.mk.injEq] at hrpR
                rcases hrpR with ⟨_, rfl, rfl⟩
                rw [htok_imp]
                change FunctionalSyntax.parseBodyItemParen docId "Import" ts3 stR =
                  .ok (.imp target, rem', stR4)
                unfold FunctionalSyntax.parseBodyItemParen
                simp only [beq_self_eq_true, ↓reduceIte, bind, Except.bind, hiriR, hrp_eq]
            refine ⟨tokToRef src tok :: .lparen :: ts3, stR_end,
              target :: impsNew, declsNew, annotsNew, axiomsNew, rulesNew,
              htok1, ?_, ?_, hD, hA, hX, hR, hbud⟩
            · exact RefBodyItems.cons hne_rp hitemR hbi5
            · rw [hI]; simp [Array.toList_push, List.append_assoc]
          | _ => simp at hlpR
      · have himpF : (tok.kw == .kwImport) = false := Bool.eq_false_iff.mpr himp
        simp only [himpF, Bool.false_eq_true, ↓reduceIte] at h
        split at h; · cases h
        rename_i item st2 hit
        have hlt2 := (parseItem_pos_valid hrel1.peekValid hit).1
        have hnotImp : ∀ t' s', nextTok src hi st1 = .ok (t', s') → t'.kw ≠ .kwImport := fun t' s' hnt => by
          unfold nextTok at hnt; rw [hpk1] at hnt
          injection hnt with h1; injection h1 with ht _; subst ht
          intro heq; simp [heq] at himpF
        have hstep := parseItem_sim hrel1 hdoc1' hnotImp
        obtain ⟨cs2, stR2, hrel2, hdoc2, hback2⟩ :=
          hstep.1 (parsedItemToRef item) st2 (by simp [bind, Except.bind, hit])
        cases item with
        | logical ax =>
          obtain ⟨remToks, stR_end, impsNew, declsNew, annotsNew, axiomsNew, rulesNew,
            htok2, hbi2, hI, hD, hA, hX, hR, hbud⟩ :=
            ih hrel2 hdoc2 (by omega) impsF declsF annotsF (axiomsF.push ax) rulesF h
          obtain ⟨ts1, htok1, hitemR⟩ := hback2 remToks htok2
          have hne_rp : ∀ r, ts1 ≠ .rparen :: r := fun r heq => by
            subst heq; simp [FunctionalSyntax.parseBodyItem] at hitemR
          refine ⟨ts1, stR_end, impsNew, declsNew, annotsNew, ax :: axiomsNew, rulesNew,
            htok1, RefBodyItems.cons hne_rp hitemR hbi2, hI, hD, hA, ?_, hR, hbud⟩
          rw [hX]; simp [Array.toList_push, List.append_assoc]
        | decl d =>
          obtain ⟨remToks, stR_end, impsNew, declsNew, annotsNew, axiomsNew, rulesNew,
            htok2, hbi2, hI, hD, hA, hX, hR, hbud⟩ :=
            ih hrel2 hdoc2 (by omega) impsF (declsF.push d) annotsF axiomsF rulesF h
          obtain ⟨ts1, htok1, hitemR⟩ := hback2 remToks htok2
          have hne_rp : ∀ r, ts1 ≠ .rparen :: r := fun r heq => by
            subst heq; simp [FunctionalSyntax.parseBodyItem] at hitemR
          refine ⟨ts1, stR_end, impsNew, d :: declsNew, annotsNew, axiomsNew, rulesNew,
            htok1, RefBodyItems.cons hne_rp hitemR hbi2, hI, ?_, hA, hX, hR, hbud⟩
          rw [hD]; simp [Array.toList_push, List.append_assoc]
        | annot a =>
          obtain ⟨remToks, stR_end, impsNew, declsNew, annotsNew, axiomsNew, rulesNew,
            htok2, hbi2, hI, hD, hA, hX, hR, hbud⟩ :=
            ih hrel2 hdoc2 (by omega) impsF declsF (annotsF.push a) axiomsF rulesF h
          obtain ⟨ts1, htok1, hitemR⟩ := hback2 remToks htok2
          have hne_rp : ∀ r, ts1 ≠ .rparen :: r := fun r heq => by
            subst heq; simp [FunctionalSyntax.parseBodyItem] at hitemR
          refine ⟨ts1, stR_end, impsNew, declsNew, a :: annotsNew, axiomsNew, rulesNew,
            htok1, RefBodyItems.cons hne_rp hitemR hbi2, hI, hD, ?_, hX, hR, hbud⟩
          rw [hA]; simp [Array.toList_push, List.append_assoc]
        | rule r =>
          obtain ⟨remToks, stR_end, impsNew, declsNew, annotsNew, axiomsNew, rulesNew,
            htok2, hbi2, hI, hD, hA, hX, hR, hbud⟩ :=
            ih hrel2 hdoc2 (by omega) impsF declsF annotsF axiomsF (rulesF.push r) h
          obtain ⟨ts1, htok1, hitemR⟩ := hback2 remToks htok2
          have hne_rp : ∀ r', ts1 ≠ .rparen :: r' := fun r' heq => by
            subst heq; simp [FunctionalSyntax.parseBodyItem] at hitemR
          refine ⟨ts1, stR_end, impsNew, declsNew, annotsNew, axiomsNew, r :: rulesNew,
            htok1, RefBodyItems.cons hne_rp hitemR hbi2, hI, hD, hA, hX, ?_, hbud⟩
          rw [hR]; simp [Array.toList_push, List.append_assoc]
        | ontAnnot =>
          obtain ⟨remToks, stR_end, impsNew, declsNew, annotsNew, axiomsNew, rulesNew,
            htok2, hbi2, hI, hD, hA, hX, hR, hbud⟩ :=
            ih hrel2 hdoc2 (by omega) impsF declsF annotsF axiomsF rulesF h
          obtain ⟨ts1, htok1, hitemR⟩ := hback2 remToks htok2
          have hne_rp : ∀ r', ts1 ≠ .rparen :: r' := fun r' heq => by
            subst heq; simp [FunctionalSyntax.parseBodyItem] at hitemR
          exact ⟨ts1, stR_end, impsNew, declsNew, annotsNew, axiomsNew, rulesNew,
            htok1, RefBodyItems.cons hne_rp hitemR hbi2, hI, hD, hA, hX, hR, hbud⟩

/-- Soundness of `parseBodyChunk` on a UTF-8-aligned slice `[lo, hi)`. -/
theorem parseBodyChunk_sound {input docId : String} {prefixes : PrefixMap}
    {prefixIndex : Std.HashMap String IRI} {B lo hi : Nat} {chunkCs : List Char} {res : ChunkResult}
    (hat : AtSlice input lo hi chunkCs)
    (hidx : PrefixIndexWF prefixes prefixIndex)
    (h : parseBodyChunk input docId prefixes prefixIndex B lo hi = .ok res) :
    ∃ chunkToks stR_end,
      FunctionalSyntax.tokenizeCharsGo chunkCs [] = .ok chunkToks ∧
      RefBodyItems docId chunkToks (ExpandState.ofPrefixes prefixes (some B))
        res.imps.toList res.decls.toList res.annots.toList res.axioms.toList res.rules.toList stR_end ∧
      stR_end.iriBudget = some res.iriLeft := by
  have hrel0 : StreamStateRel input hi
      { pos := lo, prefixes := prefixes, prefixIndex := prefixIndex, iriBudget := B, docId := docId }
      chunkCs (ExpandState.ofPrefixes prefixes (some B)) :=
    ⟨hat, (fun _ h => by cases h), (fun _ h => by cases h),
     cacheWF_chunkInit input docId prefixes prefixIndex B lo hidx,
     ⟨rfl, prefixIndexWF_ofList_reverse prefixes, fun _ => rfl, rfl⟩⟩
  unfold parseBodyChunk at h
  obtain ⟨toks, stR_end, impsN, declsN, annotsN, axiomsN, rulesN, htok, hbi, hI, hD, hA, hX, hR, hbud⟩ :=
    parseBodyChunkLoop_sound (hi - lo) hrel0 rfl (Nat.le_refl _) #[] #[] #[] #[] #[] h
  simp only [List.nil_append] at hI hD hA hX hR
  rw [← hI, ← hD, ← hA, ← hX, ← hR] at hbi
  exact ⟨toks, stR_end, htok, hbi, hbud⟩

/-! ### 4. `concatChunksToList`, `collectChunkResultsGo`, and Parallel Equivalence -/

theorem concatChunksToList_eq {α : Type} (chunks : Array ChunkResult)
    (proj : ChunkResult → Array α) :
    concatChunksToList chunks proj = (chunks.toList.map (fun c => (proj c).toList)).flatten := by
  unfold concatChunksToList
  rw [← Array.foldr_toList]
  have hinner : ∀ (arr : Array α) (acc : List α), arr.foldr List.cons acc = arr.toList ++ acc := by
    intro arr acc
    rw [← Array.foldr_toList]
    induction arr.toList with
    | nil => rfl
    | cons x xs ih => simp [ih]
  generalize chunks.toList = cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldr_cons, List.map_cons, List.flatten_cons]
    rw [hinner, ih]

private theorem collectChunkResultsGo_spec {input docId : String} {prefixes : PrefixMap}
    {prefixIndex : Std.HashMap String IRI} {B : Nat} {ranges : Array (Nat × Nat)} :
    let tasks := ranges.map fun (lo, hi) =>
      Task.spawn fun () => parseBodyChunk input docId prefixes prefixIndex B lo hi
    ∀ (k : Nat) {i used : Nat} {acc results : Array ChunkResult},
      tasks.size - i ≤ k →
      used ≤ B →
      collectChunkResultsGo tasks i B used acc = some results →
      ∃ (tail : List ChunkResult) (htlen : tail.length = ranges.size - i),
        results.toList = acc.toList ++ tail ∧
        (∀ j (hj : j < tail.length),
          parseBodyChunk input docId prefixes prefixIndex B
            (ranges[i + j]'(by omega)).1 (ranges[i + j]'(by omega)).2 = .ok (tail[j]'hj)) ∧
        used + (tail.map (fun r => B - r.iriLeft)).sum ≤ B := by
  intro tasks k; induction k with
  | zero =>
    intro i used acc results hlen hle h
    have hge : ¬ i < tasks.size := by omega
    rw [collectChunkResultsGo] at h
    simp only [hge, ↓reduceDIte, Option.some.injEq] at h
    subst h
    have hisz : ranges.size ≤ i := by simp [tasks] at hge; omega
    exact ⟨[], by simp; omega, by simp, fun j hj => by simp at hj, by simp [hle]⟩
  | succ k ih =>
    intro i used acc results hlen hle h
    rw [collectChunkResultsGo] at h
    by_cases hi : i < tasks.size
    · simp only [hi, ↓reduceDIte] at h
      have hi_r : i < ranges.size := by simpa [tasks] using hi
      have hget : (tasks[i]'hi).get =
          parseBodyChunk input docId prefixes prefixIndex B (ranges[i]'hi_r).1 (ranges[i]'hi_r).2 := by
        simp only [tasks, Array.getElem_map]
        rfl
      rw [hget] at h
      cases hc : parseBodyChunk input docId prefixes prefixIndex B (ranges[i]'hi_r).1 (ranges[i]'hi_r).2 with
      | error _ => rw [hc] at h; cases h
      | ok r =>
        rw [hc] at h
        by_cases hov : used + (B - r.iriLeft) > B
        · simp [hov] at h
        · simp only [hov, ↓reduceIte] at h
          obtain ⟨tail, htlen, hres, hok, hsum⟩ :=
            ih (i := i + 1) (used := used + (B - r.iriLeft)) (acc := acc.push r)
              (by omega) (by omega) h
          refine ⟨r :: tail, by simp [List.length_cons]; omega, ?_, ?_, ?_⟩
          · simpa [Array.toList_push, List.append_assoc] using hres
          · intro j hj
            cases j with
            | zero => simpa using hc
            | succ j' =>
              have hj' : j' < tail.length := by simp only [List.length_cons] at hj; omega
              have hstep := hok j' hj'
              have hidx : i + 1 + j' = i + (j' + 1) := by omega
              simpa [hidx] using hstep
          · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [hi, ↓reduceDIte, Option.some.injEq] at h
      subst h
      have hisz : ranges.size ≤ i := by simp [tasks] at hi; omega
      exact ⟨[], by simp; omega, by simp, fun j hj => by simp at hj, by simp [hle]⟩

private theorem refBodyItems_preserves_prefixes {docId : String} {ts : List Token}
    {st st' : ExpandState} {imps : List IRI} {decls : List EntityDecl}
    {annots : List AnnotationAxiom} {axioms : List Axiom} {rules : List SWRL.SWRLRule}
    (hwf : FunctionalSyntaxComplete.StateWF st) (hnc : FunctionalSyntaxComplete.NoColonPrefixes ts)
    (h : RefBodyItems docId ts st imps decls annots axioms rules st') :
    st'.prefixes = st.prefixes := by
  induction h with
  | nil _ => rfl
  | cons _ hitem _ ih =>
    obtain ⟨hwf1, hpfx1, hnc1⟩ := FunctionalSyntaxComplete.parseBodyItem_preserves_prefixes hwf hnc hitem
    exact (ih hwf1 hnc1).trans hpfx1

private theorem noColonPrefixes_of_tokenizeCharsGo {cs : List Char} {toks : List Token}
    (h : FunctionalSyntax.tokenizeCharsGo cs [] = .ok toks) :
    FunctionalSyntaxComplete.NoColonPrefixes toks := by
  have htok : FunctionalSyntax.tokenize (String.ofList cs) = .ok toks := by
    unfold FunctionalSyntax.tokenize; simpa [String.toList_ofList] using h
  have hlex := FunctionalSyntaxComplete.tokenize_sound htok
  have hnc := FunctionalSyntaxComplete.noColonPrefixes_of_tokenizesR hlex
  -- `toks = (toks.map toTerminal).map ofTerminal`
  have hmap : (toks.map FunctionalSyntaxComplete.toTerminal).map FunctionalSyntaxComplete.ofTerminal = toks := by
    clear h htok hlex hnc
    induction toks with
    | nil => rfl
    | cons t r ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      cases t <;> rfl
  rwa [hmap] at hnc

/-- Composes `RefBodyItems.to_parseBodyItems` across a list of independently parsed chunks
    whose total spent budget fits in `st2`'s remaining budget `b2`. -/
private theorem refBodyItems_list_to_parseBodyItems {docId : String} {prefixes : PrefixMap}
    {B : Nat} (hnc_p : ∀ kv ∈ prefixes, ':' ∉ kv.1.toList) :
    ∀ (items : List (List Token × ChunkResult × ExpandState))
      (suf : List Token) (st2 : ExpandState) (b2 : Nat)
      (impsAcc : List IRI) (declsAcc : List EntityDecl) (annotsAcc : List AnnotationAxiom)
      (axiomsAcc : List Axiom) (rulesAcc : List SWRL.SWRLRule),
      (∀ q ∈ items,
        FunctionalSyntaxComplete.NoColonPrefixes q.1 ∧
        RefBodyItems docId q.1 (ExpandState.ofPrefixes prefixes (some B))
          q.2.1.imps.toList q.2.1.decls.toList q.2.1.annots.toList
          q.2.1.axioms.toList q.2.1.rules.toList q.2.2 ∧
        q.2.2.iriBudget = some q.2.1.iriLeft) →
      ExpandStateWF st2 →
      st2.prefixes = prefixes →
      st2.iriBudget = some b2 →
      (items.map (fun q => B - q.2.1.iriLeft)).sum ≤ b2 →
      ∃ st2' b2',
        ExpandStateWF st2' ∧ st2'.prefixes = prefixes ∧ st2'.iriBudget = some b2' ∧
        FunctionalSyntax.parseBodyItems docId
            ((items.map (·.1)).flatten ++ suf) st2 impsAcc declsAcc annotsAcc axiomsAcc rulesAcc =
          FunctionalSyntax.parseBodyItems docId suf st2'
            (((items.map (fun q => q.2.1.imps.toList)).flatten).reverse ++ impsAcc)
            (((items.map (fun q => q.2.1.decls.toList)).flatten).reverse ++ declsAcc)
            (((items.map (fun q => q.2.1.annots.toList)).flatten).reverse ++ annotsAcc)
            (((items.map (fun q => q.2.1.axioms.toList)).flatten).reverse ++ axiomsAcc)
            (((items.map (fun q => q.2.1.rules.toList)).flatten).reverse ++ rulesAcc) := by
  intro items
  induction items with
  | nil =>
    intro suf st2 b2 impsAcc declsAcc annotsAcc axiomsAcc rulesAcc _ hwf hpfx hb2 _
    exact ⟨st2, b2, hwf, hpfx, hb2, by simp⟩
  | cons hd tl ih =>
    intro suf st2 b2 impsAcc declsAcc annotsAcc axiomsAcc rulesAcc hall hwf hpfx hb2 hsum
    rcases hd with ⟨toks0, res0, st1_end⟩
    have ⟨hnc0, hbi0, hbud0⟩ := hall (toks0, res0, st1_end) (List.mem_cons_self ..)
    dsimp only at hnc0 hbi0 hbud0
    have hsub0 : ExpandStateSub (ExpandState.ofPrefixes prefixes (some B)) st2 := by
      rw [← hpfx]; exact expandStateSub_of_wf hwf (some B)
    simp only [List.map_cons, List.sum_cons] at hsum
    have hbud_step : B - res0.iriLeft ≤ b2 := by
      change (B - res0.iriLeft) + (tl.map (fun q => B - q.2.1.iriLeft)).sum ≤ b2 at hsum
      omega
    obtain ⟨st2a, b2a, hsub2a, hb2a, hle2a, hsp2a, heq0⟩ :=
      hbi0.to_parseBodyItems (suf := (tl.map (·.1)).flatten ++ suf)
        (impsAcc := impsAcc) (declsAcc := declsAcc) (annotsAcc := annotsAcc)
        (axiomsAcc := axiomsAcc) (rulesAcc := rulesAcc)
        rfl hbud0 hsub0 hb2 hbud_step
    have hpfx2a : st2a.prefixes = prefixes := by
      have h1 := hsub2a.prefixes_eq
      have hpres := refBodyItems_preserves_prefixes
        (FunctionalSyntaxComplete.stateWF_ofPrefixes hnc_p (some B)) hnc0 hbi0
      rw [h1, hpres]; rfl
    have hwf2a : ExpandStateWF st2a := ⟨hsub2a.prefixIdx_wf2, hsub2a.valid_expanded2, hsub2a.no_colon⟩
    obtain ⟨st2', b2', hwf', hpfx', hb2', heq_tl⟩ :=
      ih suf st2a b2a
        (res0.imps.toList.reverse ++ impsAcc) (res0.decls.toList.reverse ++ declsAcc)
        (res0.annots.toList.reverse ++ annotsAcc) (res0.axioms.toList.reverse ++ axiomsAcc)
        (res0.rules.toList.reverse ++ rulesAcc)
        (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hwf2a hpfx2a hb2a (by omega)
    refine ⟨st2', b2', hwf', hpfx', hb2', ?_⟩
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [heq0, heq_tl]
    simp [List.reverse_append, List.append_assoc]

/-- Helper: build the zipped `(chunkCs, chunkToks, chunkResult, stR_end)` list from index-wise proofs. -/
private theorem build_chunk_witnesses {input docId : String} {prefixes : PrefixMap}
    {prefixIndex : Std.HashMap String IRI} {B : Nat}
    {ranges : Array (Nat × Nat)} {chunkCss : List (List Char)} {results : List ChunkResult}
    (hlen1 : chunkCss.length = ranges.size) (hlen2 : results.length = ranges.size)
    (hidx : PrefixIndexWF prefixes prefixIndex)
    (hat : ∀ i (hi : i < ranges.size),
      AtSlice input ranges[i].1 ranges[i].2 (chunkCss[i]'(by omega)) ∧
      ChunkClean (chunkCss[i]'(by omega)))
    (hok : ∀ i (hi : i < ranges.size),
      parseBodyChunk input docId prefixes prefixIndex B ranges[i].1 ranges[i].2 =
        .ok (results[i]'(by omega))) :
    ∃ (ws : List (List Char × List Token × ChunkResult × ExpandState)),
      ws.map (·.1) = chunkCss ∧
      ws.map (·.2.2.1) = results ∧
      (∀ q ∈ ws,
        ChunkClean q.1 ∧
        FunctionalSyntax.tokenizeCharsGo q.1 [] = .ok q.2.1 ∧
        FunctionalSyntaxComplete.NoColonPrefixes q.2.1 ∧
        RefBodyItems docId q.2.1 (ExpandState.ofPrefixes prefixes (some B))
          q.2.2.1.imps.toList q.2.2.1.decls.toList q.2.2.1.annots.toList
          q.2.2.1.axioms.toList q.2.2.1.rules.toList q.2.2.2 ∧
        q.2.2.2.iriBudget = some q.2.2.1.iriLeft) := by
  suffices ∀ (k : Nat) (hk : k ≤ ranges.size),
      ∃ (ws : List (List Char × List Token × ChunkResult × ExpandState)),
        ws.map (·.1) = chunkCss.take k ∧
        ws.map (·.2.2.1) = results.take k ∧
        (∀ q ∈ ws,
          ChunkClean q.1 ∧
          FunctionalSyntax.tokenizeCharsGo q.1 [] = .ok q.2.1 ∧
          FunctionalSyntaxComplete.NoColonPrefixes q.2.1 ∧
          RefBodyItems docId q.2.1 (ExpandState.ofPrefixes prefixes (some B))
            q.2.2.1.imps.toList q.2.2.1.decls.toList q.2.2.1.annots.toList
            q.2.2.1.axioms.toList q.2.2.1.rules.toList q.2.2.2 ∧
          q.2.2.2.iriBudget = some q.2.2.1.iriLeft) by
    obtain ⟨ws, h1, h2, h3⟩ := this ranges.size (Nat.le_refl _)
    rw [List.take_of_length_le (by omega)] at h1 h2
    exact ⟨ws, h1, h2, h3⟩
  intro k; induction k with
  | zero => intro _; exact ⟨[], by simp, by simp, (fun _ h => by cases h)⟩
  | succ k ih =>
    intro hk
    obtain ⟨ws, h1, h2, h3⟩ := ih (by omega)
    have hlt : k < ranges.size := by omega
    have ⟨hat_k, hcl_k⟩ := hat k hlt
    have hok_k := hok k hlt
    obtain ⟨toks_k, stR_k, htok_k, hbi_k, hbud_k⟩ := parseBodyChunk_sound hat_k hidx hok_k
    have hnc_k := noColonPrefixes_of_tokenizeCharsGo htok_k
    refine ⟨ws ++ [(chunkCss[k]'(by omega), toks_k, results[k]'(by omega), stR_k)], ?_, ?_, ?_⟩
    · rw [List.map_append, h1, List.map_singleton, List.take_succ_eq_append_getElem (by omega)]
    · rw [List.map_append, h2, List.map_singleton, List.take_succ_eq_append_getElem (by omega)]
    · intro q hq
      rcases List.mem_append.mp hq with hmem | hmem
      · exact h3 q hmem
      · simp only [List.mem_singleton] at hmem; subst hmem
        exact ⟨hcl_k, htok_k, hnc_k, hbi_k, hbud_k⟩

private theorem atSlice_unique_chars {s : String} {p len : Nat} {cs1 cs2 : List Char}
    (h1 : AtSlice s p len cs1) (h2 : AtSlice s p len cs2) : cs1 = cs2 := by
  have h1' := atSlice_rawExtract_self h1
  have h2' := atSlice_rawExtract_self h2
  have heq : String.ofList cs1 = String.ofList cs2 := h1'.symm.trans h2'
  simpa [String.toList_ofList] using congrArg String.toList heq

/-- If `parseHeader` succeeds reaching `stHdr` (`AtSlice input stHdr.pos len csHdr`) and the full
    `input` tokenizes, then the remaining body slice `csHdr` also tokenizes. -/
private theorem tokenize_body_of_parseHeader_ok {docId input : String}
    {ontIRI verIRI : Option IRI} {stHdr : ParseState} {csHdr : List Char} {toks : List Token}
    (hhdr : parseHeader input input.utf8ByteSize
      { docId := docId
        prefixIndex := Std.HashMap.ofList defaultPrefixes.reverse
        iriBudget := iriExpansionBudget input.utf8ByteSize }
      (fun _ h => by cases h) = .ok ((ontIRI, verIRI), stHdr))
    (hatHdr : AtSlice input stHdr.pos input.utf8ByteSize csHdr)
    (htok : FunctionalSyntax.tokenize input = .ok toks) :
    ∃ rem, FunctionalSyntax.tokenizeCharsGo csHdr [] = .ok rem := by
  have hrel0 : StreamStateRel input input.utf8ByteSize
      { docId := docId
        prefixIndex := Std.HashMap.ofList defaultPrefixes.reverse
        iriBudget := iriExpansionBudget input.utf8ByteSize }
      input.toList
      (ExpandState.ofPrefixes FunctionalSyntax.defaultPrefixes
        (some (iriExpansionBudget input.utf8ByteSize))) :=
    ⟨atSlice_full input, (fun _ h => by cases h), (fun _ h => by cases h),
     cacheWF_init input docId (iriExpansionBudget input.utf8ByteSize),
     expandStateRel_init docId (iriExpansionBudget input.utf8ByteSize)⟩
  have hhdr_sim := parseHeader_sim hrel0 rfl
  have htok_go : FunctionalSyntax.tokenizeCharsGo input.toList [] = .ok toks := htok
  cases hr : refParseHeader toks
      (ExpandState.ofPrefixes FunctionalSyntax.defaultPrefixes
        (some (iriExpansionBudget input.utf8ByteSize))) with
  | error eR =>
    obtain ⟨eF, hhdrF, _⟩ := (hhdr_sim.2 toks htok_go).2 eR hr
    rw [hhdr] at hhdrF; cases hhdrF
  | ok q =>
    rcases q with ⟨⟨o', v'⟩, rem', st2'⟩
    obtain ⟨stHdr', csHdr', hhdrF, hrelHdr', htokHdr', _⟩ := (hhdr_sim.2 toks htok_go).1 (o', v') rem' st2' hr
    rw [hhdr] at hhdrF; injection hhdrF with h1; injection h1 with _ hs; subst hs
    have hcs_eq := atSlice_unique_chars hrelHdr'.atSlice hatHdr
    subst hcs_eq; exact ⟨rem', htokHdr'⟩

/-- Soundness of the parallel branch of `parseDocumentWithIdWith`:
    whenever `parResult? = some (.ok doc)`, `FunctionalSyntax.parseDocumentWithId` returns `.ok doc`;
    whenever `parResult? = some (.error e)`, `FunctionalSyntax.parseDocumentWithId` neither returns
    `.ok doc` (for any `doc`) nor `.error iriExpansionError` (for any tokenizable input). -/
private theorem parResult_sound {docId input : String} {ontIRI verIRI : Option IRI}
    {stHdr : ParseState} {csHdr : List Char} {stRHdr : ExpandState}
    (hhdr : parseHeader input input.utf8ByteSize
      { docId := docId
        prefixIndex := Std.HashMap.ofList defaultPrefixes.reverse
        iriBudget := iriExpansionBudget input.utf8ByteSize }
      (fun _ h => by cases h) = .ok ((ontIRI, verIRI), stHdr))
    (hrelHdr : StreamStateRel input input.utf8ByteSize stHdr csHdr stRHdr)
    (hbackHdr : ∀ remTs, FunctionalSyntax.tokenizeCharsGo csHdr [] = .ok remTs →
      ∃ toks, FunctionalSyntax.tokenizeCharsGo input.toList [] = .ok toks ∧
        refParseHeader toks (ExpandState.ofPrefixes FunctionalSyntax.defaultPrefixes
          (some (iriExpansionBudget input.utf8ByteSize))) = .ok ((ontIRI, verIRI), remTs, stRHdr))
    {splits : Array Nat} {bodyEnd chunkBytes : Nat}
    (hscan : scanChunkBoundaries input input.utf8ByteSize stHdr.pos chunkBytes = some (splits, bodyEnd))
    {chunkResults : Array ChunkResult}
    (hcol : collectChunkResultsGo
      ((buildChunkRanges splits stHdr.pos bodyEnd).map fun (lo, hi) =>
        Task.spawn fun () =>
          parseBodyChunk input docId stHdr.prefixes stHdr.prefixIndex stHdr.iriBudget lo hi)
      0 stHdr.iriBudget 0 (Array.mkEmpty (buildChunkRanges splits stHdr.pos bodyEnd).size) =
      some chunkResults) :
    match scanNext input input.utf8ByteSize (bodyEnd + 1) with
    | .ok none =>
      FunctionalSyntax.parseDocumentWithId docId input = .ok {
        prefixes := stHdr.prefixes
        ontologyIRI := ontIRI
        versionIRI := verIRI
        imports := concatChunksToList chunkResults (·.imps)
        declarations := concatChunksToList chunkResults (·.decls)
        annotationAxioms := concatChunksToList chunkResults (·.annots)
        ontology := concatChunksToList chunkResults (·.axioms)
        rules := concatChunksToList chunkResults (·.rules)
      }
    | _ =>
      (∀ doc, FunctionalSyntax.parseDocumentWithId docId input ≠ .ok doc) ∧
      (∀ toks, FunctionalSyntax.tokenize input = .ok toks →
        FunctionalSyntax.parseDocumentWithId docId input ≠ .error iriExpansionError) := by
  let ranges := buildChunkRanges splits stHdr.pos bodyEnd
  obtain ⟨chunkCss, afterCs, hlen_css, hat_css, hends_css, hat_after, hbody_eq⟩ :=
    scanChunkBoundaries_ranges_spec hrelHdr.atSlice hscan
  obtain ⟨resTail, hlen_res, hres_eq, hok_res, hsum_res⟩ :=
    collectChunkResultsGo_spec ranges.size (i := 0) (used := 0) (acc := Array.mkEmpty ranges.size)
      (by simp [ranges]) (Nat.zero_le _) hcol
  simp only [Nat.sub_zero, Nat.zero_add] at hres_eq hlen_res hok_res hsum_res
  have hme_res : (Array.mkEmpty ranges.size : Array ChunkResult).toList = [] := rfl
  rw [hme_res, List.nil_append] at hres_eq
  obtain ⟨ws, hws_cs, hws_res, hws_all⟩ :=
    build_chunk_witnesses hlen_css hlen_res hrelHdr.cacheWF.prefixIdx
      (fun i hi => hat_css i hi (by omega))
      (fun i hi => hok_res i (by omega))
  -- Concatenate chunk tokens + `')' :: afterCs`
  have hpairs_all : ∀ p ∈ ws.map (fun q => (q.1, q.2.1)),
      ChunkClean p.1 ∧ FunctionalSyntax.tokenizeCharsGo p.1 [] = .ok p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have h := hws_all q hq; exact ⟨h.1, h.2.1⟩
  have hpairs_ends : ∀ i (hi : i + 1 < (ws.map (fun q => (q.1, q.2.1))).length),
      ∃ pre, ((ws.map (fun q => (q.1, q.2.1)))[i]'(by omega)).1 = pre ++ [')'] := by
    intro i hi
    have hli : i + 1 < chunkCss.length := by
      have := congrArg List.length hws_cs; simp at hi this ⊢; omega
    have heq_i : ((ws.map (fun q => (q.1, q.2.1)))[i]'(by omega)).1 = chunkCss[i]'(by omega) := by
      have h1 : (ws.map (·.1))[i]'(by simp at hi ⊢; omega) = chunkCss[i]'(by omega) := by simp [hws_cs]
      simpa using h1
    rw [heq_i]; exact hends_css i hli
  have hconcat := tokenizeCharsGo_concat_chunks (ws.map (fun q => (q.1, q.2.1))) afterCs hpairs_all hpairs_ends
  have hmap1 : ((ws.map (fun q => (q.1, q.2.1))).map (·.1)) = chunkCss := by
    simpa [List.map_map, Function.comp_def] using hws_cs
  rw [hmap1, ← hbody_eq] at hconcat
  -- Helper: given `tokenizeCharsGo afterCs [] = .ok afterToks`, compute `FunctionalSyntax.parseDocumentWithId`
  have hrun_ref : ∀ afterToks, FunctionalSyntax.tokenizeCharsGo afterCs [] = .ok afterToks →
      FunctionalSyntax.parseDocumentWithId docId input =
        if !afterToks.isEmpty then .error "trailing tokens after Ontology(...)"
        else .ok {
          prefixes := stHdr.prefixes
          ontologyIRI := ontIRI
          versionIRI := verIRI
          imports := concatChunksToList chunkResults (·.imps)
          declarations := concatChunksToList chunkResults (·.decls)
          annotationAxioms := concatChunksToList chunkResults (·.annots)
          ontology := concatChunksToList chunkResults (·.axioms)
          rules := concatChunksToList chunkResults (·.rules)
          unmappedTriples := 0
        } := by
    intro afterToks htok_after
    rw [htok_after] at hconcat; simp only [bind, Except.bind] at hconcat
    obtain ⟨toks, htok_all, hhdrR⟩ := hbackHdr _ hconcat
    have hnc_toks := tokenizeCharsGo_prefixName_no_colon htok_all
    have hwfHdr := expandStateWF_refParseHeader hnc_toks hhdrR
    have hnc_pfx : ∀ kv ∈ stHdr.prefixes, ':' ∉ kv.1.toList := by
      rw [hrelHdr.expandRel.prefixes_eq]; exact hwfHdr.no_colon
    let items := ws.map (fun q => (q.2.1, q.2.2.1, q.2.2.2))
    have hitems_all : ∀ q ∈ items,
        FunctionalSyntaxComplete.NoColonPrefixes q.1 ∧
        RefBodyItems docId q.1 (ExpandState.ofPrefixes stHdr.prefixes (some stHdr.iriBudget))
          q.2.1.imps.toList q.2.1.decls.toList q.2.1.annots.toList
          q.2.1.axioms.toList q.2.1.rules.toList q.2.2 ∧
        q.2.2.iriBudget = some q.2.1.iriLeft := by
      intro q hq
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
      have h := hws_all w hw; exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    have hsum_items : (items.map (fun q => stHdr.iriBudget - q.2.1.iriLeft)).sum ≤ stHdr.iriBudget := by
      have heq_m : items.map (fun q => stHdr.iriBudget - q.2.1.iriLeft) =
          resTail.map (fun r => stHdr.iriBudget - r.iriLeft) := by
        rw [← hws_res]; simp [items, List.map_map]
      rw [heq_m]; exact hsum_res
    obtain ⟨st2', b2', _, hpfx2', _, hbi_eq⟩ :=
      refBodyItems_list_to_parseBodyItems hnc_pfx items (.rparen :: afterToks) stRHdr stHdr.iriBudget
        [] [] [] [] [] hitems_all hwfHdr hrelHdr.expandRel.prefixes_eq.symm
        hrelHdr.expandRel.budget_eq hsum_items
    have htok_map : (items.map (·.1)) = (ws.map (fun q => (q.1, q.2.1))).map (·.2) := by
      simp [items, List.map_map]
    rw [htok_map] at hbi_eq
    have hbi_end : FunctionalSyntax.parseBodyItems docId (.rparen :: afterToks) st2'
        (((items.map (fun q => q.2.1.imps.toList)).flatten).reverse ++ [])
        (((items.map (fun q => q.2.1.decls.toList)).flatten).reverse ++ [])
        (((items.map (fun q => q.2.1.annots.toList)).flatten).reverse ++ [])
        (((items.map (fun q => q.2.1.axioms.toList)).flatten).reverse ++ [])
        (((items.map (fun q => q.2.1.rules.toList)).flatten).reverse ++ []) =
        .ok ((items.map (fun q => q.2.1.imps.toList)).flatten,
             (items.map (fun q => q.2.1.decls.toList)).flatten,
             (items.map (fun q => q.2.1.annots.toList)).flatten,
             (items.map (fun q => q.2.1.axioms.toList)).flatten,
             (items.map (fun q => q.2.1.rules.toList)).flatten,
             afterToks, st2') := by
      rw [FunctionalSyntax.parseBodyItems]
      simp [List.append_nil, List.reverse_reverse]
    rw [hbi_end] at hbi_eq
    have htok_ref : FunctionalSyntax.tokenize input = .ok toks := htok_all
    have hsplit_doc : FunctionalSyntax.parseDocumentTokens docId toks
        (some (iriExpansionBudget input.utf8ByteSize)) =
        (refParseHeader toks (ExpandState.ofPrefixes FunctionalSyntax.defaultPrefixes
            (some (iriExpansionBudget input.utf8ByteSize))) >>=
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
      cases FunctionalSyntax.parsePrefixDecls toks
          (ExpandState.ofPrefixes FunctionalSyntax.defaultPrefixes
            (some (iriExpansionBudget input.utf8ByteSize))) with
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
                    rcases q1 with ⟨ontI, rem2, st1⟩
                    by_cases hs : ontI.isSome = true
                    · simp only [hs, ↓reduceIte]
                      cases FunctionalSyntax.parseOptionalHeaderIRI rem2 st1 with
                      | error e => rfl
                      | ok q2 => rcases q2 with ⟨_, _, _⟩; rfl
                    · have hsf : ontI.isSome = false := Bool.eq_false_iff.mpr hs
                      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
                | _ => rfl
            · cases r0 with
              | nil => simp
              | cons t1 r1 =>
                cases t1 with
                | lparen => simp [hk]
                | _ => simp
          | _ => rfl
    unfold FunctionalSyntax.parseDocumentWithId
    simp only [bind, Except.bind, htok_ref]
    rw [hsplit_doc]
    simp only [bind, Except.bind, hhdrR, hbi_eq, hpfx2']
    have hproj_eq : ∀ {α : Type} (proj : ChunkResult → Array α),
        (items.map (fun q => (proj q.2.1).toList)).flatten = concatChunksToList chunkResults proj := by
      intro α proj
      rw [concatChunksToList_eq, hres_eq, ← hws_res]
      simp [items, List.map_map, Function.comp_def]
    rw [hproj_eq (·.imps), hproj_eq (·.decls), hproj_eq (·.annots), hproj_eq (·.axioms), hproj_eq (·.rules)]
  -- Dispatch on `scanNext input input.utf8ByteSize (bodyEnd + 1)`
  have hstep_af := scanNext_equiv hat_after
  cases hsn : scanNext input input.utf8ByteSize (bodyEnd + 1) with
  | ok opt =>
    cases opt with
    | none =>
      rw [hsn] at hstep_af
      have href_none : refScanNext afterCs = .ok none := by
        cases hr : refScanNext afterCs with
        | error _ => rw [hr] at hstep_af; exact False.elim hstep_af
        | ok o => rw [hr] at hstep_af; cases o with | none => rfl | some _ => exact False.elim hstep_af
      have htok_af := tokenizeCharsGo_eq_nil_iff.mpr href_none
      have hr := hrun_ref [] htok_af
      simpa using hr
    | some tok =>
      rw [hsn] at hstep_af
      have href_some : ∃ t r, refScanNext afterCs = .ok (some (t, r)) := by
        cases hr : refScanNext afterCs with
        | error _ => rw [hr] at hstep_af; exact False.elim hstep_af
        | ok o =>
          rw [hr] at hstep_af
          cases o with
          | none => exact False.elim hstep_af
          | some p => exact ⟨p.1, p.2, rfl⟩
      obtain ⟨t_af, r_af, href_af⟩ := href_some
      cases htok_af : FunctionalSyntax.tokenizeCharsGo afterCs [] with
      | ok afterToks =>
        have hne_af : afterToks ≠ [] := by
          intro hnil; subst hnil
          have := tokenizeCharsGo_eq_nil_iff.mp htok_af
          rw [href_af] at this; cases this
        have hne_b : (!afterToks.isEmpty) = true := by cases afterToks with | nil => exact False.elim (hne_af rfl) | cons _ _ => rfl
        have hr := hrun_ref afterToks htok_af
        rw [hne_b] at hr; simp only [↓reduceIte] at hr
        refine ⟨(fun doc hdoc => by rw [hr] at hdoc; cases hdoc),
          (fun _ _ herr => by rw [hr] at herr; injection herr with he; exact ne_iriExpansionError_of_char0 (by decide) he)⟩
      | error e_af =>
        rw [htok_af] at hconcat; simp only [bind, Except.bind] at hconcat
        have htok_fail : ∀ toks, FunctionalSyntax.tokenize input = .ok toks → False := by
          intro toks htok_in
          obtain ⟨rem, hrem⟩ := tokenize_body_of_parseHeader_ok hhdr hrelHdr.atSlice htok_in
          rw [hconcat] at hrem; cases hrem
        refine ⟨fun doc hdoc => ?_, fun toks htok_in _ => htok_fail toks htok_in⟩
        obtain ⟨toks, htok_in, _⟩ := except_bind_ok hdoc
        exact htok_fail toks htok_in
  | error e_sn =>
    rw [hsn] at hstep_af
    have href_err : ∃ e', refScanNext afterCs = .error e' := by
      cases hr : refScanNext afterCs with
      | ok _ => rw [hr] at hstep_af; exact False.elim hstep_af
      | error e' => exact ⟨e', rfl⟩
    obtain ⟨e', href_af⟩ := href_err
    have htok_af : FunctionalSyntax.tokenizeCharsGo afterCs [] = .error e' := by
      rw [tokenizeCharsGo_eq_refScanNext, href_af]
    rw [htok_af] at hconcat; simp only [bind, Except.bind] at hconcat
    have htok_fail : ∀ toks, FunctionalSyntax.tokenize input = .ok toks → False := by
      intro toks htok_in
      obtain ⟨rem, hrem⟩ := tokenize_body_of_parseHeader_ok hhdr hrelHdr.atSlice htok_in
      rw [hconcat] at hrem; cases hrem
    refine ⟨fun doc hdoc => ?_, fun toks htok_in _ => htok_fail toks htok_in⟩
    obtain ⟨toks, htok_in, _⟩ := except_bind_ok hdoc
    exact htok_fail toks htok_in

private theorem parseDocumentWithIdWith_eq_of_hdr_err {docId input : String}
    {numWorkers minBytes minChunkBytes : Nat} {e : String}
    (hhdr : parseHeader input input.utf8ByteSize
      { docId := docId
        prefixIndex := Std.HashMap.ofList defaultPrefixes.reverse
        iriBudget := iriExpansionBudget input.utf8ByteSize }
      (fun _ h => by cases h) = .error e) :
    parseDocumentWithIdWith docId input numWorkers minBytes minChunkBytes = .error e := by
  unfold parseDocumentWithIdWith; dsimp only; split
  · rename_i e' h'; rw [hhdr] at h'; injection h' with he; subst he; rfl
  · rename_i _ _ _ h'; rw [hhdr] at h'; cases h'

private theorem parseDocumentWithIdWith_eq_of_hdr_ok {docId input : String}
    {numWorkers minBytes minChunkBytes : Nat} {ontIRI verIRI : Option IRI} {stHdr : ParseState}
    (hhdr : parseHeader input input.utf8ByteSize
      { docId := docId
        prefixIndex := Std.HashMap.ofList defaultPrefixes.reverse
        iriBudget := iriExpansionBudget input.utf8ByteSize }
      (fun _ h => by cases h) = .ok ((ontIRI, verIRI), stHdr)) :
    let bodyLen := input.utf8ByteSize - stHdr.pos
    let workers := min numWorkers maxParallelChunks
    let parResult? : Option (Except String ParsedDocument) :=
      if workers ≥ 2 && bodyLen ≥ minBytes then
        let maxUseful := bodyLen / max 1 minChunkBytes
        let effectiveChunks := max 1 (min workers maxUseful)
        let chunkBytes := max 1 (bodyLen / effectiveChunks)
        match scanChunkBoundaries input input.utf8ByteSize stHdr.pos chunkBytes with
        | some (splits, bodyEnd) =>
          if !splits.isEmpty then
            let ranges := buildChunkRanges splits stHdr.pos bodyEnd
            if ranges.size ≥ 2 then
              let tasks := ranges.map fun (lo, hi) =>
                Task.spawn fun () =>
                  parseBodyChunk input docId stHdr.prefixes stHdr.prefixIndex stHdr.iriBudget lo hi
              match collectChunkResultsGo tasks 0 stHdr.iriBudget 0 (Array.mkEmpty tasks.size) with
              | some chunkResults =>
                some (match scanNext input input.utf8ByteSize (bodyEnd + 1) with
                  | .error e => .error e
                  | .ok (some _) => .error "trailing tokens after Ontology(...)"
                  | .ok none =>
                    .ok {
                      prefixes := stHdr.prefixes
                      ontologyIRI := ontIRI
                      versionIRI := verIRI
                      imports := concatChunksToList chunkResults (·.imps)
                      declarations := concatChunksToList chunkResults (·.decls)
                      annotationAxioms := concatChunksToList chunkResults (·.annots)
                      ontology := concatChunksToList chunkResults (·.axioms)
                      rules := concatChunksToList chunkResults (·.rules)
                    })
              | none => none
            else none
          else none
        | none => none
      else none
    parseDocumentWithIdWith docId input numWorkers minBytes minChunkBytes =
      match parResult? with
      | some res => res
      | none => parseDocumentWithIdWith docId input 1 minBytes minChunkBytes := by
  intro bodyLen workers parResult?
  conv => lhs; unfold parseDocumentWithIdWith; dsimp only
  split
  · rename_i _ h'; rw [hhdr] at h'; cases h'
  · rename_i o' v' s' h'
    rw [hhdr] at h'; injection h' with h1'; injection h1' with hov hs
    injection hov with ho hv; subst ho; subst hv; subst hs
    change (match parResult? with | some res => res | none => _) =
           (match parResult? with | some res => res | none => _)
    cases parResult? with
    | some _ => rfl
    | none =>
      symm; unfold parseDocumentWithIdWith; dsimp only; split
      · rename_i _ h''; rw [hhdr] at h''; cases h''
      · rename_i o'' v'' s'' h''
        rw [hhdr] at h''; injection h'' with h1''; injection h1'' with hov' hs'
        injection hov' with ho' hv'; subst ho'; subst hv'; subst hs'
        have hpar1 : decide (min 1 maxParallelChunks ≥ 2) = false := by decide
        simp only [hpar1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Helper relating any worker count's `parseDocumentWithIdWith` to either the parallel branch
    or the sequential (`numWorkers = 1`) branch. -/
private theorem parseDocumentWithIdWith_cases (docId input : String)
    (numWorkers minBytes minChunkBytes : Nat) :
    parseDocumentWithIdWith docId input numWorkers minBytes minChunkBytes =
      parseDocumentWithIdWith docId input 1 minBytes minChunkBytes ∨
    (∃ doc, parseDocumentWithIdWith docId input numWorkers minBytes minChunkBytes = .ok doc ∧
      FunctionalSyntax.parseDocumentWithId docId input = .ok doc) ∨
    (∃ e, parseDocumentWithIdWith docId input numWorkers minBytes minChunkBytes = .error e ∧
      (∀ doc, FunctionalSyntax.parseDocumentWithId docId input ≠ .ok doc) ∧
      (∀ toks, FunctionalSyntax.tokenize input = .ok toks →
        FunctionalSyntax.parseDocumentWithId docId input ≠ .error iriExpansionError)) := by
  have hrel0 : StreamStateRel input input.utf8ByteSize
      { docId := docId
        prefixIndex := Std.HashMap.ofList defaultPrefixes.reverse
        iriBudget := iriExpansionBudget input.utf8ByteSize }
      input.toList
      (ExpandState.ofPrefixes FunctionalSyntax.defaultPrefixes
        (some (iriExpansionBudget input.utf8ByteSize))) :=
    ⟨atSlice_full input, (fun _ h => by cases h), (fun _ h => by cases h),
     cacheWF_init input docId (iriExpansionBudget input.utf8ByteSize),
     expandStateRel_init docId (iriExpansionBudget input.utf8ByteSize)⟩
  have hhdr_sim := parseHeader_sim hrel0 rfl
  cases hhdr : parseHeader input input.utf8ByteSize
      { docId := docId
        prefixIndex := Std.HashMap.ofList defaultPrefixes.reverse
        iriBudget := iriExpansionBudget input.utf8ByteSize }
      (fun _ h => by cases h) with
  | error e =>
    left
    rw [parseDocumentWithIdWith_eq_of_hdr_err hhdr, parseDocumentWithIdWith_eq_of_hdr_err hhdr]
  | ok qh =>
    rcases qh with ⟨⟨ontIRI, verIRI⟩, stHdr⟩
    have heq := parseDocumentWithIdWith_eq_of_hdr_ok (numWorkers := numWorkers)
      (minBytes := minBytes) (minChunkBytes := minChunkBytes) hhdr
    dsimp only at heq
    rw [heq]
    by_cases hcond : (decide (min numWorkers maxParallelChunks ≥ 2) &&
        decide (input.utf8ByteSize - stHdr.pos ≥ minBytes)) = true
    · simp only [hcond, ↓reduceIte]
      let chunkBytes := max 1 ((input.utf8ByteSize - stHdr.pos) /
        max 1 (min (min numWorkers maxParallelChunks) ((input.utf8ByteSize - stHdr.pos) / max 1 minChunkBytes)))
      cases hscan : scanChunkBoundaries input input.utf8ByteSize stHdr.pos chunkBytes with
      | none => left; rfl
      | some sp =>
        rcases sp with ⟨splits, bodyEnd⟩; dsimp only
        by_cases hne : (!splits.isEmpty) = true
        · simp only [hne, ↓reduceIte]
          by_cases hsz : (buildChunkRanges splits stHdr.pos bodyEnd).size ≥ 2
          · simp only [hsz, ↓reduceIte]
            have hsz_tasks : ((buildChunkRanges splits stHdr.pos bodyEnd).map fun (lo, hi) =>
                Task.spawn fun () =>
                  parseBodyChunk input docId stHdr.prefixes stHdr.prefixIndex stHdr.iriBudget lo hi).size =
                (buildChunkRanges splits stHdr.pos bodyEnd).size := by simp
            rw [hsz_tasks]
            cases hcol : collectChunkResultsGo
                ((buildChunkRanges splits stHdr.pos bodyEnd).map fun (lo, hi) =>
                  Task.spawn fun () =>
                    parseBodyChunk input docId stHdr.prefixes stHdr.prefixIndex stHdr.iriBudget lo hi)
                0 stHdr.iriBudget 0 (Array.mkEmpty (buildChunkRanges splits stHdr.pos bodyEnd).size) with
            | none => left; rfl
            | some chunkResults =>
              obtain ⟨csHdr, stRHdr, hrelHdr, _, hbackHdr⟩ := hhdr_sim.1 (ontIRI, verIRI) stHdr hhdr
              have hps := parResult_sound hhdr hrelHdr hbackHdr hscan hcol
              cases hsn : scanNext input input.utf8ByteSize (bodyEnd + 1) with
              | error e =>
                rw [hsn] at hps; right; right; exact ⟨e, rfl, hps⟩
              | ok opt =>
                cases opt with
                | some _ =>
                  rw [hsn] at hps; right; right; exact ⟨"trailing tokens after Ontology(...)", rfl, hps⟩
                | none =>
                  rw [hsn] at hps; right; left; exact ⟨_, rfl, hps⟩
          · left; simp only [hsz, ↓reduceIte]
        · left; simp only [Bool.eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte]
    · left; simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]

/-- **Exact equivalence of `FunctionalSyntaxFast.parseDocumentWithIdWith` and
    `FunctionalSyntax.parseDocumentWithId` for every input, worker count, and split thresholds**. -/
theorem parseDocumentWithIdWith_ok_iff (docId input : String)
    (numWorkers minBytes minChunkBytes : Nat) (doc : ParsedDocument) :
    parseDocumentWithIdWith docId input numWorkers minBytes minChunkBytes = .ok doc ↔
    FunctionalSyntax.parseDocumentWithId docId input = .ok doc := by
  rcases parseDocumentWithIdWith_cases docId input numWorkers minBytes minChunkBytes with
    hseq | ⟨doc', hf, hr⟩ | ⟨e, hf, hno, _⟩
  · rw [hseq]; exact parseDocumentWithIdWith_seq_ok_iff docId input minBytes minChunkBytes doc
  · rw [hf, hr]
  · rw [hf]; constructor
    · intro h; cases h
    · intro h; exact False.elim (hno doc h)

/-- **Exact `iriExpansionError` agreement for every worker count and split thresholds**:
    if the input tokenizes and `FunctionalSyntax.parseDocumentWithId` fails with
    `iriExpansionError`, then `parseDocumentWithIdWith` also fails with `iriExpansionError`. -/
theorem parseDocumentWithIdWith_budget_err (docId input : String)
    (numWorkers minBytes minChunkBytes : Nat) (toks : List Token)
    (htok : FunctionalSyntax.tokenize input = .ok toks)
    (herr : FunctionalSyntax.parseDocumentWithId docId input = .error iriExpansionError) :
    parseDocumentWithIdWith docId input numWorkers minBytes minChunkBytes =
      .error iriExpansionError := by
  rcases parseDocumentWithIdWith_cases docId input numWorkers minBytes minChunkBytes with
    hseq | ⟨doc', _, hr⟩ | ⟨_, _, _, hno_bud⟩
  · rw [hseq]; exact parseDocumentWithIdWith_seq_budget_err docId input minBytes minChunkBytes toks htok herr
  · rw [hr] at herr; cases herr
  · exact False.elim (hno_bud toks htok herr)

end Sabrina.OWL2.FunctionalSyntaxFast.Proofs



