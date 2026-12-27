import Sabrina.Frontend.IO.FunctionalSyntaxSpec

/-! # Uniqueness and Sanity Tests for `FunctionalSyntaxSpec.Denotes`

Proves:
1. **Uniqueness** (`Denotes_unique`): every string has at most one meaning under
   `Denotes docId`: `Denotes docId s a → Denotes docId s b → a = b`.
2. **Positive tests**: valid W3C OWL 2 Functional-Style Syntax documents (including
   prefixes, header IRIs, imports, nested annotations, declarations, annotation axioms,
   comments with `\n` and `\r`, quoted-string escapes, plain/language/typed literals,
   anonymous individuals, n-ary intersections folded right, cardinalities, property chains,
   datatype restrictions, keys, `DLSafeRule`, and W3C §2.2 lexical edge cases) satisfy
   `Denotes`.
3. **Negative tests**: documents violating W3C §§2.2–2.4, §3.7, §10.1, or §13.2 do not
   satisfy `∃ doc, Denotes docId s doc`. -/

namespace Sabrina.OWL2.FunctionalSyntaxSpec

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
  (PrefixMap EntityKind EntityDecl AnnotationSubject AnnotationValue AnnotationAxiom
   ParsedDocument)

/-! ### 1. Character-Class & Lexical Uniqueness Lemmas -/

theorem not_isWS_of_ne {c : Char}
    (h1 : c ≠ ' ') (h2 : c ≠ '\t') (h3 : c ≠ '\n') (h4 : c ≠ '\r') : ¬ IsWS c := by
  rintro (rfl | rfl | rfl | rfl) <;> contradiction

theorem isAsciiAlpha_bounds {c : Char} (h : IsAsciiAlpha c) :
    (0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A) ∨ (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x7A) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨UInt32.le_iff_toNat_le.mp h1, UInt32.le_iff_toNat_le.mp h2⟩
  · exact Or.inr ⟨UInt32.le_iff_toNat_le.mp h1, UInt32.le_iff_toNat_le.mp h2⟩

theorem isAsciiDigit_bounds {c : Char} (h : IsAsciiDigit c) :
    0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 :=
  ⟨UInt32.le_iff_toNat_le.mp h.1, UInt32.le_iff_toNat_le.mp h.2⟩

theorem isAsciiDigit_ne_char {c d : Char} (h : IsAsciiDigit c)
    (hd : ¬ ('0' ≤ d ∧ d ≤ '9')) : c ≠ d := by
  rintro rfl; exact hd h

theorem isAsciiAlpha_ne_char {c d : Char} (h : IsAsciiAlpha c)
    (h1 : ¬ ('A' ≤ d ∧ d ≤ 'Z')) (h2 : ¬ ('a' ≤ d ∧ d ≤ 'z')) : c ≠ d := by
  rintro rfl; rcases h with h | h <;> contradiction

theorem isAsciiAlpha_not_digit {c : Char} (ha : IsAsciiAlpha c) (hd : IsAsciiDigit c) :
    False := by
  have ⟨d1, d2⟩ := isAsciiDigit_bounds hd
  rcases isAsciiAlpha_bounds ha with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> omega

theorem isWS_not_alpha {c : Char} (hw : IsWS c) (ha : IsAsciiAlpha c) : False := by
  rcases hw with rfl | rfl | rfl | rfl <;>
    exact isAsciiAlpha_ne_char ha (by decide) (by decide) rfl

theorem isWS_not_digit {c : Char} (hw : IsWS c) (hd : IsAsciiDigit c) : False := by
  rcases hw with rfl | rfl | rfl | rfl <;>
    exact isAsciiDigit_ne_char hd (by decide) rfl

theorem isPNCharsBase_ne_of_toNat {c : Char} (h : IsPNCharsBase c)
    (hlt : c.toNat < 0xC0) (hna : ¬ IsAsciiAlpha c) : False := by
  rcases h with ha | h | h | h | h | h | h | h | h | h | h | h | h
  · exact hna ha
  all_goals omega

theorem isPNCharsBase_ne_colon {c : Char} (h : IsPNCharsBase c) : c ≠ ':' := by
  rintro rfl; exact isPNCharsBase_ne_of_toNat h (by decide)
    (fun ha => isAsciiAlpha_ne_char ha (by decide) (by decide) rfl)

theorem isPNCharsBase_ne_under {c : Char} (h : IsPNCharsBase c) : c ≠ '_' := by
  rintro rfl; exact isPNCharsBase_ne_of_toNat h (by decide)
    (fun ha => isAsciiAlpha_ne_char ha (by decide) (by decide) rfl)

theorem isPNCharsBase_not_ws {c : Char} (hb : IsPNCharsBase c) (hw : IsWS c) : False := by
  rcases hw with rfl | rfl | rfl | rfl <;>
    exact isPNCharsBase_ne_of_toNat hb (by decide)
      (fun ha => isAsciiAlpha_ne_char ha (by decide) (by decide) rfl)

theorem isPNCharsBase_not_digit {c : Char} (hb : IsPNCharsBase c)
    (hd : IsAsciiDigit c) : False := by
  have ⟨_, d2⟩ := isAsciiDigit_bounds hd
  exact isPNCharsBase_ne_of_toNat hb (by omega) (fun ha => isAsciiAlpha_not_digit ha hd)

theorem isPNCharsBase_ne_punct {c : Char} (h : IsPNCharsBase c) :
    c ≠ '#' ∧ c ≠ '(' ∧ c ≠ ')' ∧ c ≠ '=' ∧ c ≠ '^' ∧ c ≠ '<' ∧ c ≠ '"' ∧ c ≠ '@' := by
  have go : ∀ d : Char, d.toNat < 0xC0 → ¬ ('A' ≤ d ∧ d ≤ 'Z') → ¬ ('a' ≤ d ∧ d ≤ 'z') → c ≠ d :=
    fun d hlt h1 h2 heq =>
      isPNCharsBase_ne_of_toNat (heq ▸ h) hlt (fun ha => isAsciiAlpha_ne_char ha h1 h2 rfl)
  exact ⟨go '#' (by decide) (by decide) (by decide),
    go '(' (by decide) (by decide) (by decide),
    go ')' (by decide) (by decide) (by decide),
    go '=' (by decide) (by decide) (by decide),
    go '^' (by decide) (by decide) (by decide),
    go '<' (by decide) (by decide) (by decide),
    go '"' (by decide) (by decide) (by decide),
    go '@' (by decide) (by decide) (by decide)⟩

theorem isPNChars_ne_colon {c : Char} (h : IsPNChars c) : c ≠ ':' := by
  rcases h with (hb | rfl) | rfl | hd | h | h | h
  · exact isPNCharsBase_ne_colon hb
  · decide
  · decide
  · exact isAsciiDigit_ne_char hd (by decide)
  · rintro rfl; exact absurd h (by decide)
  · rintro rfl; exact absurd h (by decide)
  · rintro rfl; exact absurd h (by decide)

theorem isPNPrefix_head {cs : List Char} (h : IsPNPrefix cs) :
    ∃ c0 rest, cs = c0 :: rest ∧ IsPNCharsBase c0 := by
  obtain ⟨c0, rest, hcs, hb, _⟩ := h
  exact ⟨c0, rest, hcs, hb⟩

theorem isPNPrefix_no_colon {cs : List Char} (h : IsPNPrefix cs) : ':' ∉ cs := by
  obtain ⟨c0, rest, rfl, hb, hrest⟩ := h
  intro hmem
  rcases List.mem_cons.mp hmem with h0 | hm
  · exact isPNCharsBase_ne_colon hb h0.symm
  · rcases hrest with rfl | ⟨mid, last, rfl, hmid, hlast⟩
    · cases hm
    · rcases List.mem_append.mp hm with hm1 | hm2
      · rcases hmid ':' hm1 with hc | hdot
        · exact isPNChars_ne_colon hc rfl
        · cases hdot
      · rw [List.mem_singleton] at hm2
        exact isPNChars_ne_colon hlast hm2.symm

theorem isPNLocal_no_colon {cs : List Char} (h : IsPNLocal cs) : ':' ∉ cs := by
  obtain ⟨c0, rest, rfl, h0, hrest⟩ := h
  intro hmem
  rcases List.mem_cons.mp hmem with hc | hm
  · subst hc
    rcases h0 with (hb | hu) | hd
    · exact isPNCharsBase_ne_colon hb rfl
    · cases hu
    · exact isAsciiDigit_ne_char hd (by decide) rfl
  · rcases hrest with rfl | ⟨mid, last, rfl, hmid, hlast⟩
    · cases hm
    · rcases List.mem_append.mp hm with hm1 | hm2
      · rcases hmid ':' hm1 with hc | hdot
        · exact isPNChars_ne_colon hc rfl
        · cases hdot
      · rw [List.mem_singleton] at hm2
        exact isPNChars_ne_colon hlast hm2.symm

theorem isPNLocal_nonempty {cs : List Char} (h : IsPNLocal cs) : cs ≠ [] := by
  obtain ⟨_, _, rfl, _, _⟩ := h; intro h; cases h

theorem list_split_colon_unique {a1 b1 a2 b2 : List Char}
    (ha1 : ':' ∉ a1) (ha2 : ':' ∉ a2)
    (heq : a1 ++ ':' :: b1 = a2 ++ ':' :: b2) : a1 = a2 ∧ b1 = b2 := by
  induction a1 generalizing a2 with
  | nil =>
    cases a2 with
    | nil => exact ⟨rfl, List.cons.inj heq |>.2⟩
    | cons x xs =>
      have hx : ':' = x := (List.cons.inj heq).1
      exact (ha2 (hx ▸ List.mem_cons_self ..)).elim
  | cons x xs ih =>
    cases a2 with
    | nil =>
      have hx : x = ':' := (List.cons.inj heq).1
      exact (ha1 (hx ▸ List.mem_cons_self ..)).elim
    | cons y ys =>
      have ⟨hxy, htail⟩ := List.cons.inj heq
      subst hxy
      have ⟨hxs, hb⟩ := ih
        (fun hm => ha1 (List.mem_cons_of_mem _ hm))
        (fun hm => ha2 (List.mem_cons_of_mem _ hm)) htail
      exact ⟨congrArg (x :: ·) hxs, hb⟩

theorem mem_allKeywords_props {k : String} (hk : k ∈ allKeywords) :
    k.toList ≠ [] ∧ ∀ c ∈ k.toList, IsAsciiAlpha c := by
  have hall : allKeywords.all (fun s =>
      !s.toList.isEmpty &&
      s.toList.all (fun c => ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z'))) = true := by
    decide
  have h1 := List.all_eq_true.mp hall k hk
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, fun c hc => h1.2 c hc⟩

theorem digitsVal_nonempty {w : List Char} {n : Nat} (h : DigitsVal w n) : w ≠ [] := by
  cases w with
  | nil => cases h
  | cons _ _ => intro h'; cases h'

theorem digitsVal_all_digit {w : List Char} {n : Nat} (h : DigitsVal w n) :
    ∀ c ∈ w, IsAsciiDigit c := by
  match w with
  | [] => cases h
  | [c] =>
    intro x hx; rw [List.mem_singleton] at hx; subst hx; exact h.1
  | c :: d :: rest =>
    obtain ⟨hc, m, hm, _⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hc
    · exact digitsVal_all_digit hm x hx'

theorem digitsVal_unique {w : List Char} {n1 n2 : Nat}
    (h1 : DigitsVal w n1) (h2 : DigitsVal w n2) : n1 = n2 := by
  match w with
  | [] => cases h1
  | [_] => exact h1.2.trans h2.2.symm
  | _ :: _ :: _ =>
    obtain ⟨_, m1, hm1, hn1⟩ := h1
    obtain ⟨_, m2, hm2, hn2⟩ := h2
    rw [hn1, hn2, digitsVal_unique hm1 hm2]

theorem quotedStringBody_unique {raw v1 v2 : List Char}
    (h1 : QuotedStringBody raw v1) (h2 : QuotedStringBody raw v2) : v1 = v2 := by
  induction h1 generalizing v2 with
  | nil => cases h2; rfl
  | plain _ hq hbs _ ih =>
    cases h2 with
    | plain _ _ _ h2' => exact congrArg (_ :: ·) (ih h2')
    | escQuote _ => exact (hbs rfl).elim
    | escBackslash _ => exact (hbs rfl).elim
  | escQuote _ ih =>
    cases h2 with
    | plain _ _ hbs _ => exact (hbs rfl).elim
    | escQuote h2' => exact congrArg ('"' :: ·) (ih h2')
  | escBackslash _ ih =>
    cases h2 with
    | plain _ _ hbs _ => exact (hbs rfl).elim
    | escBackslash h2' => exact congrArg ('\\' :: ·) (ih h2')

theorem quotedStringBody_delim_unique {raw1 raw2 v1 v2 rest1 rest2 : List Char}
    (h1 : QuotedStringBody raw1 v1) (h2 : QuotedStringBody raw2 v2)
    (heq : raw1 ++ '"' :: rest1 = raw2 ++ '"' :: rest2) :
    raw1 = raw2 ∧ rest1 = rest2 := by
  induction h1 generalizing raw2 v2 with
  | nil =>
    cases h2 with
    | nil => exact ⟨rfl, (List.cons.inj heq).2⟩
    | plain _ hq _ _ => exact (hq (List.cons.inj heq).1.symm).elim
    | escQuote _ => exact absurd (List.cons.inj heq).1 (by decide)
    | escBackslash _ => exact absurd (List.cons.inj heq).1 (by decide)
  | plain _ hq hbs _ ih =>
    cases h2 with
    | nil => exact (hq (List.cons.inj heq).1).elim
    | plain _ _ _ h2' =>
      have ⟨hc, htail⟩ := List.cons.inj heq
      subst hc
      have ⟨hr, hrest⟩ := ih h2' htail
      exact ⟨congrArg (_ :: ·) hr, hrest⟩
    | escQuote _ => exact (hbs (List.cons.inj heq).1).elim
    | escBackslash _ => exact (hbs (List.cons.inj heq).1).elim
  | escQuote _ ih =>
    cases h2 with
    | nil => exact absurd (List.cons.inj heq).1 (by decide)
    | plain _ _ hbs _ => exact (hbs (List.cons.inj heq).1.symm).elim
    | escQuote h2' =>
      have htail := (List.cons.inj (List.cons.inj heq).2).2
      have ⟨hr, hrest⟩ := ih h2' htail
      exact ⟨congrArg (fun x => '\\' :: '"' :: x) hr, hrest⟩
    | escBackslash _ => exact absurd (List.cons.inj (List.cons.inj heq).2).1 (by decide)
  | escBackslash _ ih =>
    cases h2 with
    | nil => exact absurd (List.cons.inj heq).1 (by decide)
    | plain _ _ hbs _ => exact (hbs (List.cons.inj heq).1.symm).elim
    | escQuote _ => exact absurd (List.cons.inj (List.cons.inj heq).2).1 (by decide)
    | escBackslash h2' =>
      have htail := (List.cons.inj (List.cons.inj heq).2).2
      have ⟨hr, hrest⟩ := ih h2' htail
      exact ⟨congrArg (fun x => '\\' :: '\\' :: x) hr, hrest⟩

theorem string_toList_inj {a b : String} (h : a.toList = b.toList) : a = b := by
  have := congrArg String.ofList h
  simpa using this

theorem matchItem_nonempty {it : LexItem} {w : List Char} (h : MatchItem it w) :
    w ≠ [] := by
  cases it with
  | ws => exact h.1
  | comment => obtain ⟨_, rfl, _⟩ := h; intro hc; cases hc
  | tok t =>
    cases t with
    | lparen | rparen | eq | caret2 => rw [h]; intro hc; cases hc
    | keyword k => rw [h.2]; exact (mem_allKeywords_props h.1).1
    | nat n => exact digitsVal_nonempty h
    | fullIRI _ => rw [h.1]; intro hc; cases hc
    | prefixName pfx =>
      rw [h.1]; intro hc; simp at hc
    | abbrevIRI pfx loc =>
      rw [h.1]; intro hc; simp at hc
    | nodeID _ => rw [h.1]; intro hc; cases hc
    | quotedStr _ => obtain ⟨_, rfl, _⟩ := h; intro hc; cases hc
    | langTag _ => rw [h.1]; intro hc; cases hc

/-- Helper classifying the first character of any matched lexeme. -/
theorem getLast?_append_cons {α : Type} (a : List α) (c : α) (b : List α) :
    (a ++ c :: b).getLast? = (c :: b).getLast? := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.getLast?_cons, ih]
    cases b <;> rfl

theorem matchItem_head_info {it : LexItem} {c : Char} {rest : List Char}
    (h : MatchItem it (c :: rest)) :
    (it = .ws ∧ IsWS c) ∨
    (it = .comment ∧ c = '#') ∨
    (it = .tok .lparen ∧ c = '(') ∨
    (it = .tok .rparen ∧ c = ')') ∨
    (it = .tok .eq ∧ c = '=') ∨
    (it = .tok .caret2 ∧ c = '^') ∨
    (∃ k, it = .tok (.keyword k) ∧ IsAsciiAlpha c ∧ ':' ∉ (c :: rest)) ∨
    (∃ n, it = .tok (.nat n) ∧ IsAsciiDigit c) ∨
    (∃ iri, it = .tok (.fullIRI iri) ∧ c = '<') ∨
    (∃ pfx, it = .tok (.prefixName pfx) ∧ (c = ':' ∨ IsPNCharsBase c) ∧
      (c :: rest).getLast? = some ':') ∨
    (∃ pfx loc, it = .tok (.abbrevIRI pfx loc) ∧ (c = ':' ∨ IsPNCharsBase c) ∧
      ':' ∈ (c :: rest) ∧ (c :: rest).getLast? ≠ some ':') ∨
    (∃ lid, it = .tok (.nodeID lid) ∧ c = '_') ∨
    (∃ val, it = .tok (.quotedStr val) ∧ c = '"') ∨
    (∃ tag, it = .tok (.langTag tag) ∧ c = '@') := by
  cases it with
  | ws => exact Or.inl ⟨rfl, h.2 c (List.mem_cons_self ..)⟩
  | comment =>
    obtain ⟨_, heq, _⟩ := h
    exact Or.inr (Or.inl ⟨rfl, (List.cons.inj heq).1⟩)
  | tok t =>
    cases t with
    | lparen => exact Or.inr (Or.inr (Or.inl ⟨rfl, (List.cons.inj h).1⟩))
    | rparen => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (List.cons.inj h).1⟩)))
    | eq => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (List.cons.inj h).1⟩))))
    | caret2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (List.cons.inj h).1⟩)))))
    | keyword k =>
      obtain ⟨hk, heq⟩ := h
      have hα := (mem_allKeywords_props hk).2
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨k, rfl, hα c (heq ▸ List.mem_cons_self ..), ?_⟩))))))
      intro hcol
      have ha := hα ':' (heq ▸ hcol)
      exact isAsciiAlpha_ne_char ha (by decide) (by decide) rfl
    | nat n =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨n, rfl, digitsVal_all_digit h c (List.mem_cons_self ..)⟩)))))))
    | fullIRI iri =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨iri, rfl, (List.cons.inj h.1).1⟩))))))))
    | prefixName pfx =>
      obtain ⟨heq, hpfx⟩ := h
      have hc : c = ':' ∨ IsPNCharsBase c := by
        rcases hpfx with rfl | hp
        · exact Or.inl (List.cons.inj heq).1
        · obtain ⟨c0, _, hc0, hb⟩ := isPNPrefix_head hp
          rw [hc0] at heq
          exact Or.inr ((List.cons.inj heq).1 ▸ hb)
      have hlast : (c :: rest).getLast? = some ':' := by rw [heq]; simp
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pfx, rfl, hc, hlast⟩)))))))))
    | abbrevIRI pfx loc =>
      obtain ⟨heq, hpfx, hloc⟩ := h
      have hc : c = ':' ∨ IsPNCharsBase c := by
        rcases hpfx with rfl | hp
        · exact Or.inl (List.cons.inj heq).1
        · obtain ⟨c0, _, hc0, hb⟩ := isPNPrefix_head hp
          rw [hc0] at heq
          exact Or.inr ((List.cons.inj heq).1 ▸ hb)
      have hmem : ':' ∈ c :: rest := by rw [heq]; simp
      have hlast : (c :: rest).getLast? ≠ some ':' := by
        intro hl
        rw [heq] at hl
        have hne := isPNLocal_nonempty hloc
        have hcol : ':' ∈ loc.toList := by
          have : (pfx.toList ++ ':' :: loc.toList).getLast? = loc.toList.getLast? := by
            rw [getLast?_append_cons]
            cases hl0 : loc.toList with
            | nil => exact (hne hl0).elim
            | cons _ _ => rfl
          rw [this] at hl
          exact List.mem_of_getLast? hl
        exact isPNLocal_no_colon hloc hcol
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨pfx, loc, rfl, hc, hmem, hlast⟩))))))))))
    | nodeID lid =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨lid, rfl, (List.cons.inj h.1).1⟩)))))))))))
    | quotedStr val =>
      obtain ⟨_, heq, _⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨val, rfl, (List.cons.inj heq).1⟩))))))))))))
    | langTag tag =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨tag, rfl, (List.cons.inj h.1).1⟩))))))))))))

/-- W3C §2.2 Step 3: "there are no ties (i.e., it is not possible for two regular
    expressions to match a portion of the input of the same length)". -/
theorem matchItem_unique {it1 it2 : LexItem} {w : List Char}
    (h1 : MatchItem it1 w) (h2 : MatchItem it2 w) : it1 = it2 := by
  cases w with
  | nil => exact (matchItem_nonempty h1 rfl).elim
  | cons c rest =>
    -- First rule out same-constructor value differences, then cross-constructor clashes.
    have hi1 := matchItem_head_info h1
    have hi2 := matchItem_head_info h2
    rcases hi1 with ⟨rfl, hw1⟩ | ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ |
      ⟨rfl, hc1⟩ | ⟨k1, rfl, ha1, hnc1⟩ | ⟨n1, rfl, hd1⟩ | ⟨iri1, rfl, hc1⟩ |
      ⟨p1, rfl, hcb1, hl1⟩ | ⟨p1, l1, rfl, hcb1, hm1, hnl1⟩ | ⟨lid1, rfl, hc1⟩ |
      ⟨v1, rfl, hc1⟩ | ⟨t1, rfl, hc1⟩
    all_goals rcases hi2 with ⟨rfl, hw2⟩ | ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩ |
      ⟨rfl, hc2⟩ | ⟨k2, rfl, ha2, hnc2⟩ | ⟨n2, rfl, hd2⟩ | ⟨iri2, rfl, hc2⟩ |
      ⟨p2, rfl, hcb2, hl2⟩ | ⟨p2, l2, rfl, hcb2, hm2, hnl2⟩ | ⟨lid2, rfl, hc2⟩ |
      ⟨v2, rfl, hc2⟩ | ⟨t2, rfl, hc2⟩
    -- Trivial equalities / immediate contradictions via first-char & colon properties:
    all_goals try rfl
    all_goals try (subst hc1; cases hc2)
    all_goals try (subst hc2; cases hc1)
    all_goals try (rcases hw1 with rfl | rfl | rfl | rfl <;> cases hc2)
    all_goals try (rcases hw2 with rfl | rfl | rfl | rfl <;> cases hc1)
    all_goals try exact (isWS_not_alpha hw1 ha2).elim
    all_goals try exact (isWS_not_alpha hw2 ha1).elim
    all_goals try exact (isWS_not_digit hw1 hd2).elim
    all_goals try exact (isWS_not_digit hw2 hd1).elim
    all_goals try exact (isAsciiAlpha_not_digit ha1 hd2).elim
    all_goals try exact (isAsciiAlpha_not_digit ha2 hd1).elim
    all_goals try (subst hc1; exact (isAsciiAlpha_ne_char ha2 (by decide) (by decide) rfl).elim)
    all_goals try (subst hc2; exact (isAsciiAlpha_ne_char ha1 (by decide) (by decide) rfl).elim)
    all_goals try (subst hc1; exact (isAsciiDigit_ne_char hd2 (by decide) rfl).elim)
    all_goals try (subst hc2; exact (isAsciiDigit_ne_char hd1 (by decide) rfl).elim)
    all_goals try (rcases hcb2 with rfl | hb
      <;> first | exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw1).elim
                | exact (isPNCharsBase_not_ws hb hw1).elim)
    all_goals try (rcases hcb1 with rfl | hb
      <;> first | exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw2).elim
                | exact (isPNCharsBase_not_ws hb hw2).elim)
    all_goals try (subst hc1; rcases hcb2 with hc | hb
      <;> first | cases hc
                | (have hp := isPNCharsBase_ne_punct hb
                   first | exact (hp.1 rfl).elim | exact (hp.2.1 rfl).elim
                         | exact (hp.2.2.1 rfl).elim | exact (hp.2.2.2.1 rfl).elim
                         | exact (hp.2.2.2.2.1 rfl).elim | exact (hp.2.2.2.2.2.1 rfl).elim
                         | exact (hp.2.2.2.2.2.2.1 rfl).elim | exact (hp.2.2.2.2.2.2.2 rfl).elim
                         | exact (isPNCharsBase_ne_under hb rfl).elim))
    all_goals try (subst hc2; rcases hcb1 with hc | hb
      <;> first | cases hc
                | (have hp := isPNCharsBase_ne_punct hb
                   first | exact (hp.1 rfl).elim | exact (hp.2.1 rfl).elim
                         | exact (hp.2.2.1 rfl).elim | exact (hp.2.2.2.1 rfl).elim
                         | exact (hp.2.2.2.2.1 rfl).elim | exact (hp.2.2.2.2.2.1 rfl).elim
                         | exact (hp.2.2.2.2.2.2.1 rfl).elim | exact (hp.2.2.2.2.2.2.2 rfl).elim
                         | exact (isPNCharsBase_ne_under hb rfl).elim))
    all_goals try (rcases hcb2 with rfl | hb
      <;> first | exact (isAsciiDigit_ne_char hd1 (by decide) rfl).elim
                | exact (isPNCharsBase_not_digit hb hd1).elim)
    all_goals try (rcases hcb1 with rfl | hb
      <;> first | exact (isAsciiDigit_ne_char hd2 (by decide) rfl).elim
                | exact (isPNCharsBase_not_digit hb hd2).elim)
    all_goals try exact (hnc1 (List.mem_of_getLast? hl2)).elim
    all_goals try exact (hnc2 (List.mem_of_getLast? hl1)).elim
    all_goals try exact (hnc1 hm2).elim
    all_goals try exact (hnc2 hm1).elim
    all_goals try exact (hnl1 hl2).elim
    all_goals try exact (hnl2 hl1).elim
    -- Remaining 7 diagonal cases (same constructor):
    · -- keyword
      have heq : k1.toList = k2.toList := h1.2.symm.trans h2.2
      rw [string_toList_inj heq]
    · -- nat
      rw [digitsVal_unique h1 h2]
    · -- fullIRI
      have heq : iri1.toList ++ ['>'] = iri2.toList ++ ['>'] :=
        (List.cons.inj (h1.1.symm.trans h2.1)).2
      rw [string_toList_inj (List.append_cancel_right heq)]
    · -- prefixName
      have heq : p1.toList ++ [':'] = p2.toList ++ [':'] := h1.1.symm.trans h2.1
      rw [string_toList_inj (List.append_cancel_right heq)]
    · -- abbrevIRI
      have hp1 : ':' ∉ p1.toList := by
        rcases h1.2.1 with rfl | hp
        · simp
        · exact isPNPrefix_no_colon hp
      have hp2 : ':' ∉ p2.toList := by
        rcases h2.2.1 with rfl | hp
        · simp
        · exact isPNPrefix_no_colon hp
      have ⟨hp, hl⟩ := list_split_colon_unique hp1 hp2 (h1.1.symm.trans h2.1)
      rw [string_toList_inj hp, string_toList_inj hl]
    · -- nodeID
      have heq : lid1.toList = lid2.toList :=
        (List.cons.inj (List.cons.inj (h1.1.symm.trans h2.1)).2).2
      rw [string_toList_inj heq]
    · -- quotedStr
      obtain ⟨raw1, hraw1, hb1⟩ := h1
      obtain ⟨raw2, hraw2, hb2⟩ := h2
      have heq : raw1 ++ ['"'] = raw2 ++ ['"'] := (List.cons.inj (hraw1.symm.trans hraw2)).2
      have hraw : raw1 = raw2 := List.append_cancel_right heq
      subst hraw
      rw [string_toList_inj (quotedStringBody_unique hb1 hb2)]
    · -- langTag
      have heq : t1.toList = t2.toList := (List.cons.inj (h1.1.symm.trans h2.1)).2
      rw [string_toList_inj heq]

/-- W3C §2.2 greedy longest match is deterministic. -/
theorem greedyMatch_unique {cs : List Char} {it1 it2 : LexItem} {w1 w2 r1 r2 : List Char}
    (h1 : GreedyMatch cs it1 w1 r1) (h2 : GreedyMatch cs it2 w2 r2) :
    it1 = it2 ∧ w1 = w2 ∧ r1 = r2 := by
  have hle1 : w2.length ≤ w1.length := h1.2.2 it2 w2 r2 h2.1 h2.2.1
  have hle2 : w1.length ≤ w2.length := h2.2.2 it1 w1 r1 h1.1 h1.2.1
  have hlen : w1.length = w2.length := Nat.le_antisymm hle2 hle1
  have ⟨hw, hr⟩ := List.append_inj (h1.1.symm.trans h2.1) hlen
  subst hw
  exact ⟨matchItem_unique h1.2.1 h2.2.1, rfl, hr⟩

/-- W3C §2.2 tokenization is deterministic: any character stream produces at most one
    terminal sequence. -/
theorem tokenizes_unique {cs : List Char} {ts1 ts2 : List Terminal}
    (h1 : Tokenizes cs ts1) (h2 : Tokenizes cs ts2) : ts1 = ts2 := by
  induction h1 generalizing ts2 with
  | nil =>
    cases h2 with
    | nil => rfl
    | skipWS hg _ | skipComment hg _ | emitNoSep hg _ _ | emitWithSep hg _ _ _ _ _ _ =>
      have ⟨hw, _⟩ := List.append_eq_nil_iff.mp hg.1.symm
      exact (matchItem_nonempty hg.2.1 hw).elim
  | skipWS hg1 _ ih =>
    cases h2 with
    | nil =>
      have ⟨hw, _⟩ := List.append_eq_nil_iff.mp hg1.1.symm
      exact (matchItem_nonempty hg1.2.1 hw).elim
    | skipWS hg2 h2' =>
      obtain ⟨_, _, rfl⟩ := greedyMatch_unique hg1 hg2
      exact ih h2'
    | skipComment hg2 _ | emitNoSep hg2 _ _ | emitWithSep hg2 _ _ _ _ _ _ =>
      obtain ⟨hi, _, _⟩ := greedyMatch_unique hg1 hg2
      cases hi
  | skipComment hg1 _ ih =>
    cases h2 with
    | nil =>
      have ⟨hw, _⟩ := List.append_eq_nil_iff.mp hg1.1.symm
      exact (matchItem_nonempty hg1.2.1 hw).elim
    | skipComment hg2 h2' =>
      obtain ⟨_, _, rfl⟩ := greedyMatch_unique hg1 hg2
      exact ih h2'
    | skipWS hg2 _ | emitNoSep hg2 _ _ | emitWithSep hg2 _ _ _ _ _ _ =>
      obtain ⟨hi, _, _⟩ := greedyMatch_unique hg1 hg2
      cases hi
  | emitNoSep hg1 hsep1 _ ih =>
    cases h2 with
    | nil =>
      have ⟨hw, _⟩ := List.append_eq_nil_iff.mp hg1.1.symm
      exact (matchItem_nonempty hg1.2.1 hw).elim
    | skipWS hg2 _ | skipComment hg2 _ =>
      obtain ⟨hi, _, _⟩ := greedyMatch_unique hg1 hg2
      cases hi
    | emitNoSep hg2 _ h2' =>
      obtain ⟨hi, _, rfl⟩ := greedyMatch_unique hg1 hg2
      injection hi with ht; subst ht
      exact congrArg (_ :: ·) (ih h2')
    | emitWithSep hg2 hne hnn hns _ _ _ =>
      obtain ⟨_, rfl, rfl⟩ := greedyMatch_unique hg1 hg2
      rcases hsep1 with h | h | h
      · exact (hne h).elim
      · exact (hnn h).elim
      · exact (hns h).elim
  | emitWithSep hg1 hne1 hnn1 hns1 _ hgs1 _ ih =>
    cases h2 with
    | nil =>
      have ⟨hw, _⟩ := List.append_eq_nil_iff.mp hg1.1.symm
      exact (matchItem_nonempty hg1.2.1 hw).elim
    | skipWS hg2 _ | skipComment hg2 _ =>
      obtain ⟨hi, _, _⟩ := greedyMatch_unique hg1 hg2
      cases hi
    | emitNoSep hg2 hsep2 _ =>
      obtain ⟨_, rfl, rfl⟩ := greedyMatch_unique hg1 hg2
      rcases hsep2 with h | h | h
      · exact (hne1 h).elim
      · exact (hnn1 h).elim
      · exact (hns1 h).elim
    | emitWithSep hg2 _ _ _ _ hgs2 h2' =>
      obtain ⟨hi, _, rfl⟩ := greedyMatch_unique hg1 hg2
      injection hi with ht; subst ht
      obtain ⟨_, _, rfl⟩ := greedyMatch_unique hgs1 hgs2
      exact congrArg (_ :: ·) (ih h2')

/-! ### 2. Phrase-Structure Uniqueness (`DocumentP_unique` & `Denotes_unique`) -/

theorem manyP_unique {α : Type} {P : List Terminal → List Terminal → α → Prop}
    {Stop : List Terminal → Prop}
    (hdisj : ∀ ts rem x, P ts rem x → ¬ Stop ts)
    (hdet : ∀ ts r1 r2 x1 x2, P ts r1 x1 → P ts r2 x2 → r1 = r2 ∧ x1 = x2)
    {ts r1 r2 : List Terminal} {xs1 xs2 : List α}
    (h1 : ManyP P Stop ts r1 xs1) (h2 : ManyP P Stop ts r2 xs2) :
    r1 = r2 ∧ xs1 = xs2 := by
  induction h1 generalizing r2 xs2 with
  | nil hs1 =>
    cases h2 with
    | nil _ => exact ⟨rfl, rfl⟩
    | cons hp _ => exact (hdisj _ _ _ hp hs1).elim
  | cons hp1 _ ih =>
    cases h2 with
    | nil hs2 => exact (hdisj _ _ _ hp1 hs2).elim
    | cons hp2 hm2 =>
      obtain ⟨rfl, rfl⟩ := hdet _ _ _ _ _ hp1 hp2
      obtain ⟨rfl, rfl⟩ := ih hm2
      exact ⟨rfl, rfl⟩

/-- Determinism and head-token disjointness properties of an IRI relation `I`. -/
structure DetIRI (I : IRIRel) : Prop where
  unique : ∀ {pm ts r1 r2 i1 i2}, I pm ts r1 i1 → I pm ts r2 i2 → r1 = r2 ∧ i1 = i2
  not_rparen : ∀ {pm ts rem i}, I pm ts rem i → ts.head? ≠ some .rparen
  not_nodeID : ∀ {pm lid rest rem i}, ¬ I pm (.nodeID lid :: rest) rem i
  not_quotedStr : ∀ {pm s rest rem i}, ¬ I pm (.quotedStr s :: rest) rem i
  not_keyword : ∀ {pm k rest rem i}, ¬ I pm (.keyword k :: rest) rem i

/-- Determinism of an annotation-list relation `A`. -/
structure DetAnnots (A : AnnotsRel) : Prop where
  unique : ∀ {docId pm ts r1 r2}, A docId pm ts r1 → A docId pm ts r2 → r1 = r2

theorem iriP_det : DetIRI IRIP where
  unique h1 h2 := by
    cases h1 with
    | full => cases h2; exact ⟨rfl, rfl⟩
    | «abbrev» hl1 _ =>
      cases h2 with
      | «abbrev» hl2 _ =>
        rw [hl1] at hl2
        injection hl2 with hb; subst hb
        exact ⟨rfl, rfl⟩
  not_rparen h := by cases h <;> simp
  not_nodeID h := by cases h
  not_quotedStr h := by cases h
  not_keyword h := by
    generalize hts : (Terminal.keyword _ :: _) = ts at h
    cases h <;> cases hts

theorem individualG_not_head_rparen {I : IRIRel} (hI : DetIRI I) {docId pm ts rem a}
    (h : IndividualG I docId pm ts rem a) : ts.head? ≠ some .rparen := by
  cases h with
  | named hi => exact hI.not_rparen hi
  | anon => simp

theorem individualG_unique {I : IRIRel} (hI : DetIRI I) {docId pm ts r1 r2 a1 a2}
    (h1 : IndividualG I docId pm ts r1 a1) (h2 : IndividualG I docId pm ts r2 a2) :
    r1 = r2 ∧ a1 = a2 := by
  cases h1 with
  | named hi1 =>
    cases h2 with
    | named hi2 =>
      obtain ⟨rfl, rfl⟩ := hI.unique hi1 hi2
      exact ⟨rfl, rfl⟩
    | anon => exact (hI.not_nodeID hi1).elim
  | anon =>
    cases h2 with
    | named hi2 => exact (hI.not_nodeID hi2).elim
    | anon => exact ⟨rfl, rfl⟩

theorem literalG_not_head_rparen {I : IRIRel} {pm ts rem l} (h : LiteralG I pm ts rem l) :
    ts.head? ≠ some .rparen := by
  cases h <;> simp

theorem literalG_unique {I : IRIRel} (hI : DetIRI I) {pm ts r1 r2 l1 l2}
    (h1 : LiteralG I pm ts r1 l1) (h2 : LiteralG I pm ts r2 l2) : r1 = r2 ∧ l1 = l2 := by
  cases h1 with
  | typedLit hi1 =>
    cases h2 with
    | typedLit hi2 =>
      obtain ⟨rfl, rfl⟩ := hI.unique hi1 hi2
      exact ⟨rfl, rfl⟩
    | plainLit hnc _ => exact (hnc rfl).elim
  | langLit =>
    cases h2 with
    | langLit => exact ⟨rfl, rfl⟩
    | plainLit _ hnl => exact (hnl _ rfl).elim
  | plainLit hnc hnl =>
    cases h2 with
    | typedLit _ => exact (hnc rfl).elim
    | langLit => exact (hnl _ rfl).elim
    | plainLit _ _ => exact ⟨rfl, rfl⟩

theorem objPropG_not_head_rparen {I : IRIRel} (hI : DetIRI I) {pm ts rem r}
    (h : ObjPropG I pm ts rem r) : ts.head? ≠ some .rparen := by
  cases h with
  | named hi => exact hI.not_rparen hi
  | inverse _ => simp

theorem objPropG_unique {I : IRIRel} (hI : DetIRI I) {pm ts r1 r2 p1 p2}
    (h1 : ObjPropG I pm ts r1 p1) (h2 : ObjPropG I pm ts r2 p2) : r1 = r2 ∧ p1 = p2 := by
  cases h1 with
  | named hi1 =>
    cases h2 with
    | named hi2 =>
      obtain ⟨rfl, rfl⟩ := hI.unique hi1 hi2
      exact ⟨rfl, rfl⟩
    | inverse _ => exact (hI.not_keyword hi1).elim
  | inverse hi1 =>
    cases h2 with
    | named hi2 => exact (hI.not_keyword hi2).elim
    | inverse hi2 =>
      obtain ⟨hrem, rfl⟩ := hI.unique hi1 hi2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩

theorem annotationSubjectG_unique {I : IRIRel} (hI : DetIRI I) {docId pm ts r1 r2 s1 s2}
    (h1 : AnnotationSubjectG I docId pm ts r1 s1)
    (h2 : AnnotationSubjectG I docId pm ts r2 s2) : r1 = r2 ∧ s1 = s2 := by
  cases h1 with
  | iri hi1 =>
    cases h2 with
    | iri hi2 => obtain ⟨rfl, rfl⟩ := hI.unique hi1 hi2; exact ⟨rfl, rfl⟩
    | anon => exact (hI.not_nodeID hi1).elim
  | anon =>
    cases h2 with
    | iri hi2 => exact (hI.not_nodeID hi2).elim
    | anon => exact ⟨rfl, rfl⟩

theorem annotationValueG_unique {I : IRIRel} (hI : DetIRI I) {docId pm ts r1 r2 v1 v2}
    (h1 : AnnotationValueG I docId pm ts r1 v1)
    (h2 : AnnotationValueG I docId pm ts r2 v2) : r1 = r2 ∧ v1 = v2 := by
  cases h1 with
  | anon =>
    cases h2 with
    | anon => exact ⟨rfl, rfl⟩
    | iri hi2 => exact (hI.not_nodeID hi2).elim
    | lit hl2 => cases hl2
  | iri hi1 =>
    cases h2 with
    | anon => exact (hI.not_nodeID hi1).elim
    | iri hi2 => obtain ⟨rfl, rfl⟩ := hI.unique hi1 hi2; exact ⟨rfl, rfl⟩
    | lit hl2 => cases hl2 <;> exact (hI.not_quotedStr hi1).elim
  | lit hl1 =>
    cases h2 with
    | anon => cases hl1
    | iri hi2 => cases hl1 <;> exact (hI.not_quotedStr hi2).elim
    | lit hl2 => obtain ⟨rfl, rfl⟩ := literalG_unique hI hl1 hl2; exact ⟨rfl, rfl⟩

private theorem annotationsP_unique {docId pm ts r1 r2}
    (h1 : AnnotationsP docId pm ts r1) (h2 : AnnotationsP docId pm ts r2) : r1 = r2 :=
  AnnotationsP.rec
    (motive_1 := fun ts r1 _ => ∀ r2, AnnotationP docId pm ts r2 → r1 = r2)
    (motive_2 := fun ts r1 _ => ∀ r2, AnnotationsP docId pm ts r2 → r1 = r2)
    (fun _ hi1 hv1 iha r2 h2 => by
      cases h2 with
      | mk ha2 hi2 hv2 =>
        obtain rfl := iha _ ha2
        obtain ⟨rfl, _⟩ := iriP_det.unique hi1 hi2
        obtain ⟨hrem, _⟩ := annotationValueG_unique iriP_det hv1 hv2
        injection hrem)
    (fun hne r2 h2 => by
      cases h2 with
      | nil _ => rfl
      | cons ha _ => cases ha; exact (hne rfl).elim)
    (fun ha1 _ iha ihs r2 h2 => by
      cases h2 with
      | nil hne => cases ha1; exact (hne rfl).elim
      | cons ha2 has2 =>
        obtain rfl := iha _ ha2
        exact ihs _ has2)
    h1 r2 h2

theorem annotationsP_det : DetAnnots AnnotationsP :=
  ⟨fun h1 h2 => annotationsP_unique h1 h2⟩

theorem facetPairG_not_head_rparen {I : IRIRel} (hI : DetIRI I) {pm ts rem f}
    (h : FacetPairG I pm ts rem f) : ts.head? ≠ some .rparen := by
  obtain ⟨_, hi, _⟩ := h; exact hI.not_rparen hi

theorem facetPairG_unique {I : IRIRel} (hI : DetIRI I) {pm ts r1 r2 f1 f2}
    (h1 : FacetPairG I pm ts r1 f1) (h2 : FacetPairG I pm ts r2 f2) : r1 = r2 ∧ f1 = f2 := by
  obtain ⟨ts1, hi1, hl1⟩ := h1
  obtain ⟨ts2, hi2, hl2⟩ := h2
  obtain ⟨rfl, hn⟩ := hI.unique hi1 hi2
  obtain ⟨rfl, hb⟩ := literalG_unique hI hl1 hl2
  cases f1; cases f2; simp only at hn hb; subst hn; subst hb
  exact ⟨rfl, rfl⟩

theorem dataRangeG_not_head_rparen {I : IRIRel} (hI : DetIRI I) {pm ts rem d}
    (h : DataRangeG I pm ts rem d) : ts.head? ≠ some .rparen := by
  cases h with
  | datatype hi => exact hI.not_rparen hi
  | _ => simp

theorem by_eq {α : Type} {P : α → Prop} {Q : Prop} {x : α} (h : P x)
    (k : ∀ y, x = y → P y → Q) : Q := k x rfl h

local macro "elim_kw" hts:ident : tactic =>
  `(tactic| (
    injection $hts with _hk _ht
    first
      | (simp at _hk; done)
      | (injection _ht with _hl _hr
         clear _hk _hl
         subst _hr)))

theorem dataRangeG_unique {I : IRIRel} (hI : DetIRI I) {pm ts r1 r2 d1 d2}
    (h1 : DataRangeG I pm ts r1 d1) (h2 : DataRangeG I pm ts r2 d2) : r1 = r2 ∧ d1 = d2 :=
  DataRangeG.rec
    (motive_1 := fun ts r1 d1 _ => ∀ r2 d2, DataRangeG I pm ts r2 d2 → r1 = r2 ∧ d1 = d2)
    (motive_2 := fun ts r1 ds1 _ => ∀ r2 ds2, DataRangesG I pm ts r2 ds2 → r1 = r2 ∧ ds1 = ds2)
    (fun hi1 r2 d2 h2 => by
      refine by_eq (P := fun t => DataRangeG I pm t r2 d2) h2 fun ts' hts h2 => ?_
      cases h2 with
      | datatype hi2 => subst hts; obtain ⟨rfl, rfl⟩ := hI.unique hi1 hi2; exact ⟨rfl, rfl⟩
      | _ => subst hts; exact (hI.not_keyword hi1).elim)
    (fun _ _ _ ih1 ih2 ihs r2 d2 h2 => by
      refine by_eq (P := fun t => DataRangeG I pm t r2 d2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨rfl, rfl⟩ := ih1 _ _ ‹_›
      obtain ⟨rfl, rfl⟩ := ih2 _ _ ‹_›
      obtain ⟨hrem, rfl⟩ := ihs _ _ ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun _ _ _ ih1 ih2 ihs r2 d2 h2 => by
      refine by_eq (P := fun t => DataRangeG I pm t r2 d2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨rfl, rfl⟩ := ih1 _ _ ‹_›
      obtain ⟨rfl, rfl⟩ := ih2 _ _ ‹_›
      obtain ⟨hrem, rfl⟩ := ihs _ _ ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun _ ih r2 d2 h2 => by
      refine by_eq (P := fun t => DataRangeG I pm t r2 d2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨hrem, rfl⟩ := ih _ _ ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun hl1 hm1 r2 d2 h2 => by
      refine by_eq (P := fun t => DataRangeG I pm t r2 d2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨rfl, rfl⟩ := literalG_unique hI hl1 ‹_›
      obtain ⟨hrem, rfl⟩ := manyP_unique (fun _ _ _ h => literalG_not_head_rparen h)
        (fun _ _ _ _ _ => literalG_unique hI) hm1 ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun hi1 hf1 hm1 r2 d2 h2 => by
      refine by_eq (P := fun t => DataRangeG I pm t r2 d2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨rfl, rfl⟩ := hI.unique hi1 ‹_›
      obtain ⟨rfl, rfl⟩ := facetPairG_unique hI hf1 ‹_›
      obtain ⟨hrem, rfl⟩ := manyP_unique (fun _ _ _ h => facetPairG_not_head_rparen hI h)
        (fun _ _ _ _ _ => facetPairG_unique hI) hm1 ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun hr r2 ds2 h2 => by
      cases h2 with
      | nil _ => exact ⟨rfl, rfl⟩
      | cons hd _ => exact (dataRangeG_not_head_rparen hI hd hr).elim)
    (fun hd1 _ ihd ihs r2 ds2 h2 => by
      cases h2 with
      | nil hr => exact (dataRangeG_not_head_rparen hI hd1 hr).elim
      | cons hd2 hs2 =>
        obtain ⟨rfl, rfl⟩ := ihd _ _ hd2
        obtain ⟨rfl, rfl⟩ := ihs _ _ hs2
        exact ⟨rfl, rfl⟩)
    h1 r2 d2 h2

theorem classExprG_not_head_rparen {I : IRIRel} (hI : DetIRI I) {docId pm ts rem c}
    (h : ClassExprG I docId pm ts rem c) : ts.head? ≠ some .rparen := by
  cases h with
  | named hi => exact hI.not_rparen hi
  | _ => simp

local macro "elim_kw_nat" hts:ident : tactic =>
  `(tactic| (
    injection $hts with _hk _ht
    first
      | (simp at _hk; done)
      | (injection _ht with _hl _ht2
         injection _ht2 with _hn _hr
         injection _hn with _hn'
         clear _hk _hl
         subst _hn'
         subst _hr)))

theorem classExprG_unique {I : IRIRel} (hI : DetIRI I) {docId pm ts r1 r2 c1 c2}
    (h1 : ClassExprG I docId pm ts r1 c1) (h2 : ClassExprG I docId pm ts r2 c2) :
    r1 = r2 ∧ c1 = c2 :=
  ClassExprG.rec
    (motive_1 := fun ts r1 c1 _ => ∀ r2 c2, ClassExprG I docId pm ts r2 c2 → r1 = r2 ∧ c1 = c2)
    (motive_2 := fun ts r1 cs1 _ =>
      ∀ r2 cs2, ClassExprsG I docId pm ts r2 cs2 → r1 = r2 ∧ cs1 = cs2)
    (fun hi1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 with
      | named hi2 => subst hts; obtain ⟨rfl, rfl⟩ := hI.unique hi1 hi2; exact ⟨rfl, rfl⟩
      | _ => subst hts; exact (hI.not_keyword hi1).elim)
    (fun _ _ _ ih1 ih2 ihs r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨rfl, rfl⟩ := ih1 _ _ ‹_›
      obtain ⟨rfl, rfl⟩ := ih2 _ _ ‹_›
      obtain ⟨hrem, rfl⟩ := ihs _ _ ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun _ _ _ ih1 ih2 ihs r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨rfl, rfl⟩ := ih1 _ _ ‹_›
      obtain ⟨rfl, rfl⟩ := ih2 _ _ ‹_›
      obtain ⟨hrem, rfl⟩ := ihs _ _ ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun _ ih r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨hrem, rfl⟩ := ih _ _ ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun ha1 hm1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨rfl, rfl⟩ := individualG_unique hI ha1 ‹_›
      obtain ⟨hrem, rfl⟩ := manyP_unique (fun _ _ _ h => individualG_not_head_rparen hI h)
        (fun _ _ _ _ _ => individualG_unique hI) hm1 ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun hr1 _ ihc r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI hr1 ‹_›
      obtain ⟨hrem, rfl⟩ := ihc _ _ ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun hr1 _ ihc r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI hr1 ‹_›
      obtain ⟨hrem, rfl⟩ := ihc _ _ ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun hr1 ha1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI hr1 ‹_›
      obtain ⟨hrem, rfl⟩ := individualG_unique hI ha1 ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun hr1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨hrem, rfl⟩ := objPropG_unique hI hr1 ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun hr1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2' => ?_
      cases h2' with
      | named hi2 => subst hts; exact (hI.not_keyword hi2).elim
      | objectMinUnqual hr2 =>
        elim_kw_nat hts
        obtain ⟨hrem, rfl⟩ := objPropG_unique hI hr1 hr2
        injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
      | objectMinQual hr2 hc2 =>
        elim_kw_nat hts
        obtain ⟨hrem, _⟩ := objPropG_unique hI hr1 hr2
        exact (classExprG_not_head_rparen hI hc2 (by rw [← hrem]; rfl)).elim
      | _ => elim_kw hts)
    (fun hr1 hc1 ihc r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2' => ?_
      cases h2' with
      | named hi2 => subst hts; exact (hI.not_keyword hi2).elim
      | objectMinUnqual hr2 =>
        elim_kw_nat hts
        obtain ⟨hrem, _⟩ := objPropG_unique hI hr1 hr2
        exact (classExprG_not_head_rparen hI hc1 (by rw [hrem]; rfl)).elim
      | objectMinQual hr2 hc2 =>
        elim_kw_nat hts
        obtain ⟨rfl, rfl⟩ := objPropG_unique hI hr1 hr2
        obtain ⟨hrem, rfl⟩ := ihc _ _ hc2
        injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
      | _ => elim_kw hts)
    (fun hr1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2' => ?_
      cases h2' with
      | named hi2 => subst hts; exact (hI.not_keyword hi2).elim
      | objectMaxUnqual hr2 =>
        elim_kw_nat hts
        obtain ⟨hrem, rfl⟩ := objPropG_unique hI hr1 hr2
        injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
      | objectMaxQual hr2 hc2 =>
        elim_kw_nat hts
        obtain ⟨hrem, _⟩ := objPropG_unique hI hr1 hr2
        exact (classExprG_not_head_rparen hI hc2 (by rw [← hrem]; rfl)).elim
      | _ => elim_kw hts)
    (fun hr1 hc1 ihc r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2' => ?_
      cases h2' with
      | named hi2 => subst hts; exact (hI.not_keyword hi2).elim
      | objectMaxUnqual hr2 =>
        elim_kw_nat hts
        obtain ⟨hrem, _⟩ := objPropG_unique hI hr1 hr2
        exact (classExprG_not_head_rparen hI hc1 (by rw [hrem]; rfl)).elim
      | objectMaxQual hr2 hc2 =>
        elim_kw_nat hts
        obtain ⟨rfl, rfl⟩ := objPropG_unique hI hr1 hr2
        obtain ⟨hrem, rfl⟩ := ihc _ _ hc2
        injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
      | _ => elim_kw hts)
    (fun hr1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2' => ?_
      cases h2' with
      | named hi2 => subst hts; exact (hI.not_keyword hi2).elim
      | objectExactUnqual hr2 =>
        elim_kw_nat hts
        obtain ⟨hrem, rfl⟩ := objPropG_unique hI hr1 hr2
        injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
      | objectExactQual hr2 hc2 =>
        elim_kw_nat hts
        obtain ⟨hrem, _⟩ := objPropG_unique hI hr1 hr2
        exact (classExprG_not_head_rparen hI hc2 (by rw [← hrem]; rfl)).elim
      | _ => elim_kw hts)
    (fun hr1 hc1 ihc r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2' => ?_
      cases h2' with
      | named hi2 => subst hts; exact (hI.not_keyword hi2).elim
      | objectExactUnqual hr2 =>
        elim_kw_nat hts
        obtain ⟨hrem, _⟩ := objPropG_unique hI hr1 hr2
        exact (classExprG_not_head_rparen hI hc1 (by rw [hrem]; rfl)).elim
      | objectExactQual hr2 hc2 =>
        elim_kw_nat hts
        obtain ⟨rfl, rfl⟩ := objPropG_unique hI hr1 hr2
        obtain ⟨hrem, rfl⟩ := ihc _ _ hc2
        injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
      | _ => elim_kw hts)
    (fun hi1 hd1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨rfl, rfl⟩ := hI.unique hi1 ‹_›
      obtain ⟨hrem, rfl⟩ := dataRangeG_unique hI hd1 ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun hi1 hd1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨rfl, rfl⟩ := hI.unique hi1 ‹_›
      obtain ⟨hrem, rfl⟩ := dataRangeG_unique hI hd1 ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun hi1 hl1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw hts
      obtain ⟨rfl, rfl⟩ := hI.unique hi1 ‹_›
      obtain ⟨hrem, rfl⟩ := literalG_unique hI hl1 ‹_›
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun hi1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw_nat hts
      · obtain ⟨hrem, rfl⟩ := hI.unique hi1 ‹_›
        injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
      · obtain ⟨hrem, _⟩ := hI.unique hi1 ‹_›
        exact (dataRangeG_not_head_rparen hI ‹_› (by rw [← hrem]; rfl)).elim)
    (fun hi1 hd1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw_nat hts
      · obtain ⟨hrem, _⟩ := hI.unique hi1 ‹_›
        exact (dataRangeG_not_head_rparen hI hd1 (by rw [hrem]; rfl)).elim
      · obtain ⟨rfl, rfl⟩ := hI.unique hi1 ‹_›
        obtain ⟨hrem, rfl⟩ := dataRangeG_unique hI hd1 ‹_›
        injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun hi1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw_nat hts
      · obtain ⟨hrem, rfl⟩ := hI.unique hi1 ‹_›
        injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
      · obtain ⟨hrem, _⟩ := hI.unique hi1 ‹_›
        exact (dataRangeG_not_head_rparen hI ‹_› (by rw [← hrem]; rfl)).elim)
    (fun hi1 hd1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw_nat hts
      · obtain ⟨hrem, _⟩ := hI.unique hi1 ‹_›
        exact (dataRangeG_not_head_rparen hI hd1 (by rw [hrem]; rfl)).elim
      · obtain ⟨rfl, rfl⟩ := hI.unique hi1 ‹_›
        obtain ⟨hrem, rfl⟩ := dataRangeG_unique hI hd1 ‹_›
        injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun hi1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw_nat hts
      · obtain ⟨hrem, rfl⟩ := hI.unique hi1 ‹_›
        injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
      · obtain ⟨hrem, _⟩ := hI.unique hi1 ‹_›
        exact (dataRangeG_not_head_rparen hI ‹_› (by rw [← hrem]; rfl)).elim)
    (fun hi1 hd1 r2 c2 h2 => by
      refine by_eq (P := fun t => ClassExprG I docId pm t r2 c2) h2 fun ts' hts h2 => ?_
      cases h2 <;> try (subst hts; exact (hI.not_keyword ‹_›).elim)
      all_goals elim_kw_nat hts
      · obtain ⟨hrem, _⟩ := hI.unique hi1 ‹_›
        exact (dataRangeG_not_head_rparen hI hd1 (by rw [hrem]; rfl)).elim
      · obtain ⟨rfl, rfl⟩ := hI.unique hi1 ‹_›
        obtain ⟨hrem, rfl⟩ := dataRangeG_unique hI hd1 ‹_›
        injection hrem with _ hrem'; exact ⟨hrem', rfl⟩)
    (fun hr r2 cs2 h2 => by
      cases h2 with
      | nil _ => exact ⟨rfl, rfl⟩
      | cons hc _ => exact (classExprG_not_head_rparen hI hc hr).elim)
    (fun hc1 _ ihc ihs r2 cs2 h2 => by
      cases h2 with
      | nil hr => exact (classExprG_not_head_rparen hI hc1 hr).elim
      | cons hc2 hs2 =>
        obtain ⟨rfl, rfl⟩ := ihc _ _ hc2
        obtain ⟨rfl, rfl⟩ := ihs _ _ hs2
        exact ⟨rfl, rfl⟩)
    h1 r2 c2 h2

theorem swrlIArgG_unique {I : IRIRel} (hI : DetIRI I) {docId pm ts r1 r2 a1 a2}
    (h1 : SWRLIArgG I docId pm ts r1 a1) (h2 : SWRLIArgG I docId pm ts r2 a2) :
    r1 = r2 ∧ a1 = a2 := by
  cases h1 with
  | var hi1 =>
    cases h2 with
    | var hi2 =>
      obtain ⟨hrem, rfl⟩ := hI.unique hi1 hi2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | ind ha2 => cases ha2 with | named hi => exact (hI.not_keyword hi).elim
  | ind ha1 =>
    cases h2 with
    | var _ => cases ha1 with | named hi => exact (hI.not_keyword hi).elim
    | ind ha2 => obtain ⟨rfl, rfl⟩ := individualG_unique hI ha1 ha2; exact ⟨rfl, rfl⟩

theorem swrlDArgG_not_head_rparen {I : IRIRel} {pm ts rem a} (h : SWRLDArgG I pm ts rem a) :
    ts.head? ≠ some .rparen := by
  cases h with
  | var _ => simp
  | lit hl => exact literalG_not_head_rparen hl

theorem swrlDArgG_unique {I : IRIRel} (hI : DetIRI I) {pm ts r1 r2 a1 a2}
    (h1 : SWRLDArgG I pm ts r1 a1) (h2 : SWRLDArgG I pm ts r2 a2) :
    r1 = r2 ∧ a1 = a2 := by
  cases h1 with
  | var hi1 =>
    cases h2 with
    | var hi2 =>
      obtain ⟨hrem, rfl⟩ := hI.unique hi1 hi2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | lit hl2 => cases hl2
  | lit hl1 =>
    cases h2 with
    | var _ => cases hl1
    | lit hl2 => obtain ⟨rfl, rfl⟩ := literalG_unique hI hl1 hl2; exact ⟨rfl, rfl⟩

theorem swrlAtomG_not_head_rparen {I : IRIRel} {docId pm ts rem a}
    (h : SWRLAtomG I docId pm ts rem a) : ts.head? ≠ some .rparen := by
  cases h <;> simp

theorem swrlAtomG_unique {I : IRIRel} (hI : DetIRI I) {docId pm ts r1 r2 a1 a2}
    (h1 : SWRLAtomG I docId pm ts r1 a1) (h2 : SWRLAtomG I docId pm ts r2 a2) :
    r1 = r2 ∧ a1 = a2 := by
  cases h1
  all_goals refine by_eq (P := fun t => SWRLAtomG I docId pm t r2 a2) h2 fun ts' hts h2' => ?_
  case classAtom hc1 ha1 =>
    cases h2' with
    | classAtom hc2 ha2 =>
      elim_kw hts
      obtain ⟨rfl, rfl⟩ := classExprG_unique hI hc1 hc2
      obtain ⟨hrem, rfl⟩ := swrlIArgG_unique hI ha1 ha2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | _ => elim_kw hts
  case dataRangeAtom hd1 ha1 =>
    cases h2' with
    | dataRangeAtom hd2 ha2 =>
      elim_kw hts
      obtain ⟨rfl, rfl⟩ := dataRangeG_unique hI hd1 hd2
      obtain ⟨hrem, rfl⟩ := swrlDArgG_unique hI ha1 ha2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | _ => elim_kw hts
  case objectPropertyAtom hr1 ha1 hb1 =>
    cases h2' with
    | objectPropertyAtom hr2 ha2 hb2 =>
      elim_kw hts
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI hr1 hr2
      obtain ⟨rfl, rfl⟩ := swrlIArgG_unique hI ha1 ha2
      obtain ⟨hrem, rfl⟩ := swrlIArgG_unique hI hb1 hb2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | _ => elim_kw hts
  case dataPropertyAtom hp1 ha1 hb1 =>
    cases h2' with
    | dataPropertyAtom hp2 ha2 hb2 =>
      elim_kw hts
      obtain ⟨rfl, rfl⟩ := hI.unique hp1 hp2
      obtain ⟨rfl, rfl⟩ := swrlIArgG_unique hI ha1 ha2
      obtain ⟨hrem, rfl⟩ := swrlDArgG_unique hI hb1 hb2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | _ => elim_kw hts
  case sameIndividualAtom ha1 hb1 =>
    cases h2' with
    | sameIndividualAtom ha2 hb2 =>
      elim_kw hts
      obtain ⟨rfl, rfl⟩ := swrlIArgG_unique hI ha1 ha2
      obtain ⟨hrem, rfl⟩ := swrlIArgG_unique hI hb1 hb2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | _ => elim_kw hts
  case differentIndividualsAtom ha1 hb1 =>
    cases h2' with
    | differentIndividualsAtom ha2 hb2 =>
      elim_kw hts
      obtain ⟨rfl, rfl⟩ := swrlIArgG_unique hI ha1 ha2
      obtain ⟨hrem, rfl⟩ := swrlIArgG_unique hI hb1 hb2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | _ => elim_kw hts
  case builtinAtom hb1 hm1 =>
    cases h2' with
    | builtinAtom hb2 hm2 =>
      elim_kw hts
      obtain ⟨rfl, rfl⟩ := hI.unique hb1 hb2
      obtain ⟨hrem, rfl⟩ := manyP_unique (fun _ _ _ h => swrlDArgG_not_head_rparen h)
        (fun _ _ _ _ _ => swrlDArgG_unique hI) hm1 hm2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | _ => elim_kw hts

theorem swrlRuleG_unique {I : IRIRel} {A : AnnotsRel} (hI : DetIRI I) (hA : DetAnnots A)
    {docId pm ts r1 r2 u1 u2}
    (h1 : SWRLRuleG I A docId pm ts r1 u1) (h2 : SWRLRuleG I A docId pm ts r2 u2) :
    r1 = r2 ∧ u1 = u2 := by
  cases h1 with
  | mk ha1 hb1 hh1 =>
    cases h2 with
    | mk ha2 hb2 hh2 =>
      have hts1 := hA.unique ha1 ha2
      injection hts1 with _ hts1'
      injection hts1' with _ hts1''
      subst hts1''
      obtain ⟨hts2, rfl⟩ := manyP_unique (fun _ _ _ h => swrlAtomG_not_head_rparen h)
        (fun _ _ _ _ _ => swrlAtomG_unique hI) hb1 hb2
      injection hts2 with _ hts2'
      injection hts2' with _ hts2''
      injection hts2'' with _ hts2'''
      subst hts2'''
      obtain ⟨hrem, rfl⟩ := manyP_unique (fun _ _ _ h => swrlAtomG_not_head_rparen h)
        (fun _ _ _ _ _ => swrlAtomG_unique hI) hh1 hh2
      injection hrem with _ hrem'
      injection hrem' with _ hrem''
      exact ⟨hrem'', rfl⟩

theorem entityG_unique {I : IRIRel} (hI : DetIRI I) {pm ts r1 r2 d1 d2}
    (h1 : EntityG I pm ts r1 d1) (h2 : EntityG I pm ts r2 d2) : r1 = r2 ∧ d1 = d2 := by
  cases h1
  all_goals refine by_eq (P := fun t => EntityG I pm t r2 d2) h2 fun ts' hts h2' => ?_
  case cls hi1 =>
    cases h2' with
    | cls hi2 =>
      elim_kw hts; obtain ⟨hrem, rfl⟩ := hI.unique hi1 hi2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | _ => elim_kw hts
  case datatype hi1 =>
    cases h2' with
    | datatype hi2 =>
      elim_kw hts; obtain ⟨hrem, rfl⟩ := hI.unique hi1 hi2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | _ => elim_kw hts
  case objectProperty hi1 =>
    cases h2' with
    | objectProperty hi2 =>
      elim_kw hts; obtain ⟨hrem, rfl⟩ := hI.unique hi1 hi2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | _ => elim_kw hts
  case dataProperty hi1 =>
    cases h2' with
    | dataProperty hi2 =>
      elim_kw hts; obtain ⟨hrem, rfl⟩ := hI.unique hi1 hi2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | _ => elim_kw hts
  case annotationProperty hi1 =>
    cases h2' with
    | annotationProperty hi2 =>
      elim_kw hts; obtain ⟨hrem, rfl⟩ := hI.unique hi1 hi2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | _ => elim_kw hts
  case namedIndividual hi1 =>
    cases h2' with
    | namedIndividual hi2 =>
      elim_kw hts; obtain ⟨hrem, rfl⟩ := hI.unique hi1 hi2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | _ => elim_kw hts

theorem objPropG_not_chain {I : IRIRel} (hI : DetIRI I) {pm ts rem r}
    (h : ObjPropG I pm (.keyword "ObjectPropertyChain" :: ts) rem r) : False := by
  refine by_eq (P := fun t => ObjPropG I pm t rem r) h fun ts' hts h' => ?_
  cases h' with
  | named hi => subst hts; exact hI.not_keyword hi
  | inverse _ => injection hts with hk _; simp at hk

theorem axiomItemG_not_head_rparen {I : IRIRel} {A : AnnotsRel} {docId pm ts rem it}
    (h : AxiomItemG I A docId pm ts rem it) : ts.head? ≠ some .rparen := by
  cases h with
  | dlSafeRule hr => cases hr; simp
  | _ => simp

theorem axiomItemG_unique {I : IRIRel} {A : AnnotsRel} (hI : DetIRI I) (hA : DetAnnots A)
    {docId pm ts r1 r2 i1 i2}
    (h1 : AxiomItemG I A docId pm ts r1 i1) (h2 : AxiomItemG I A docId pm ts r2 i2) :
    r1 = r2 ∧ i1 = i2 := by
  cases h1
  all_goals refine by_eq (P := fun t => AxiomItemG I A docId pm t r2 i2) h2 fun ts' hts h2' => ?_
  case dlSafeRule hr1 =>
    cases hr1 with
    | mk ha1 hb1 hh1 =>
      cases h2' with
      | dlSafeRule hr2 =>
        subst hts
        obtain ⟨rfl, rfl⟩ := swrlRuleG_unique hI hA (SWRLRuleG.mk ha1 hb1 hh1) hr2
        exact ⟨rfl, rfl⟩
      | _ => elim_kw hts
  case declaration ha1 he1 =>
    cases h2' with
    | declaration ha2 he2 =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨hrem, rfl⟩ := entityG_unique hI he1 he2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case annotAssertion ha1 hp1 hs1 hv1 =>
    cases h2' with
    | annotAssertion ha2 hp2 hs2 hv2 =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := hI.unique hp1 hp2
      obtain ⟨rfl, rfl⟩ := annotationSubjectG_unique hI hs1 hs2
      obtain ⟨hrem, rfl⟩ := annotationValueG_unique hI hv1 hv2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case subAnnotProp ha1 h1a h1b =>
    cases h2' with
    | subAnnotProp ha2 h2a h2b =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := hI.unique h1a h2a
      obtain ⟨hrem, rfl⟩ := hI.unique h1b h2b
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case annotDomain ha1 h1a h1b =>
    cases h2' with
    | annotDomain ha2 h2a h2b =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := hI.unique h1a h2a
      obtain ⟨hrem, rfl⟩ := hI.unique h1b h2b
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case annotRange ha1 h1a h1b =>
    cases h2' with
    | annotRange ha2 h2a h2b =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := hI.unique h1a h2a
      obtain ⟨hrem, rfl⟩ := hI.unique h1b h2b
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case subClassOf ha1 h1a h1b =>
    cases h2' with
    | subClassOf ha2 h2a h2b =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := classExprG_unique hI h1a h2a
      obtain ⟨hrem, rfl⟩ := classExprG_unique hI h1b h2b
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case equivalentClasses ha1 h1a h1b hm1 =>
    cases h2' with
    | equivalentClasses ha2 h2a h2b hm2 =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := classExprG_unique hI h1a h2a
      obtain ⟨rfl, rfl⟩ := classExprG_unique hI h1b h2b
      obtain ⟨hrem, rfl⟩ := manyP_unique (fun _ _ _ h => classExprG_not_head_rparen hI h)
        (fun _ _ _ _ _ => classExprG_unique hI) hm1 hm2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case disjointClasses ha1 h1a h1b hm1 =>
    cases h2' with
    | disjointClasses ha2 h2a h2b hm2 =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := classExprG_unique hI h1a h2a
      obtain ⟨rfl, rfl⟩ := classExprG_unique hI h1b h2b
      obtain ⟨hrem, rfl⟩ := manyP_unique (fun _ _ _ h => classExprG_not_head_rparen hI h)
        (fun _ _ _ _ _ => classExprG_unique hI) hm1 hm2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case disjointUnion ha1 hh1 h1a h1b hm1 =>
    cases h2' with
    | disjointUnion ha2 hh2 h2a h2b hm2 =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := hI.unique hh1 hh2
      obtain ⟨rfl, rfl⟩ := classExprG_unique hI h1a h2a
      obtain ⟨rfl, rfl⟩ := classExprG_unique hI h1b h2b
      obtain ⟨hrem, rfl⟩ := manyP_unique (fun _ _ _ h => classExprG_not_head_rparen hI h)
        (fun _ _ _ _ _ => classExprG_unique hI) hm1 hm2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case subObjectProperty ha1 h1a h1b =>
    cases h2' with
    | subObjectProperty ha2 h2a h2b =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI h1a h2a
      obtain ⟨hrem, rfl⟩ := objPropG_unique hI h1b h2b
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | subObjectPropertyChain ha2 _ _ _ _ =>
      elim_kw hts
      have heq := hA.unique ha1 ha2
      rw [heq] at h1a
      exact (objPropG_not_chain hI h1a).elim
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case subObjectPropertyChain ha1 h1a h1b hm1 hs1 =>
    cases h2' with
    | subObjectProperty ha2 h2a _ =>
      elim_kw hts
      have heq := hA.unique ha1 ha2
      rw [← heq] at h2a
      exact (objPropG_not_chain hI h2a).elim
    | subObjectPropertyChain ha2 h2a h2b hm2 hs2 =>
      elim_kw hts
      have heq := hA.unique ha1 ha2
      injection heq with _ heq'
      injection heq' with _ heq''
      subst heq''
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI h1a h2a
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI h1b h2b
      obtain ⟨hts4, rfl⟩ := manyP_unique (fun _ _ _ h => objPropG_not_head_rparen hI h)
        (fun _ _ _ _ _ => objPropG_unique hI) hm1 hm2
      injection hts4 with _ hts4'; subst hts4'
      obtain ⟨hrem, rfl⟩ := objPropG_unique hI hs1 hs2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case equivalentObjectProperties ha1 h1a h1b hm1 =>
    cases h2' with
    | equivalentObjectProperties ha2 h2a h2b hm2 =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI h1a h2a
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI h1b h2b
      obtain ⟨hrem, rfl⟩ := manyP_unique (fun _ _ _ h => objPropG_not_head_rparen hI h)
        (fun _ _ _ _ _ => objPropG_unique hI) hm1 hm2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case disjointObjectProperties ha1 h1a h1b hm1 =>
    cases h2' with
    | disjointObjectProperties ha2 h2a h2b hm2 =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI h1a h2a
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI h1b h2b
      obtain ⟨hrem, rfl⟩ := manyP_unique (fun _ _ _ h => objPropG_not_head_rparen hI h)
        (fun _ _ _ _ _ => objPropG_unique hI) hm1 hm2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case inverseObjectProperties ha1 h1a h1b =>
    cases h2' with
    | inverseObjectProperties ha2 h2a h2b =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI h1a h2a
      obtain ⟨hrem, rfl⟩ := objPropG_unique hI h1b h2b
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case objectPropertyDomain ha1 h1a h1b =>
    cases h2' with
    | objectPropertyDomain ha2 h2a h2b =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI h1a h2a
      obtain ⟨hrem, rfl⟩ := classExprG_unique hI h1b h2b
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case objectPropertyRange ha1 h1a h1b =>
    cases h2' with
    | objectPropertyRange ha2 h2a h2b =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI h1a h2a
      obtain ⟨hrem, rfl⟩ := classExprG_unique hI h1b h2b
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case functionalObjectProperty ha1 h1a =>
    cases h2' with
    | functionalObjectProperty ha2 h2a =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨hrem, rfl⟩ := objPropG_unique hI h1a h2a
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case inverseFunctionalObjectProperty ha1 h1a =>
    cases h2' with
    | inverseFunctionalObjectProperty ha2 h2a =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨hrem, rfl⟩ := objPropG_unique hI h1a h2a
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case reflexiveObjectProperty ha1 h1a =>
    cases h2' with
    | reflexiveObjectProperty ha2 h2a =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨hrem, rfl⟩ := objPropG_unique hI h1a h2a
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case irreflexiveObjectProperty ha1 h1a =>
    cases h2' with
    | irreflexiveObjectProperty ha2 h2a =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨hrem, rfl⟩ := objPropG_unique hI h1a h2a
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case symmetricObjectProperty ha1 h1a =>
    cases h2' with
    | symmetricObjectProperty ha2 h2a =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨hrem, rfl⟩ := objPropG_unique hI h1a h2a
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case asymmetricObjectProperty ha1 h1a =>
    cases h2' with
    | asymmetricObjectProperty ha2 h2a =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨hrem, rfl⟩ := objPropG_unique hI h1a h2a
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case transitiveObjectProperty ha1 h1a =>
    cases h2' with
    | transitiveObjectProperty ha2 h2a =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨hrem, rfl⟩ := objPropG_unique hI h1a h2a
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case subDataProperty ha1 h1a h1b =>
    cases h2' with
    | subDataProperty ha2 h2a h2b =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := hI.unique h1a h2a
      obtain ⟨hrem, rfl⟩ := hI.unique h1b h2b
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case equivalentDataProperties ha1 h1a h1b hm1 =>
    cases h2' with
    | equivalentDataProperties ha2 h2a h2b hm2 =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := hI.unique h1a h2a
      obtain ⟨rfl, rfl⟩ := hI.unique h1b h2b
      obtain ⟨hrem, rfl⟩ := manyP_unique (fun _ _ _ h => hI.not_rparen h)
        (fun _ _ _ _ _ => hI.unique) hm1 hm2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case disjointDataProperties ha1 h1a h1b hm1 =>
    cases h2' with
    | disjointDataProperties ha2 h2a h2b hm2 =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := hI.unique h1a h2a
      obtain ⟨rfl, rfl⟩ := hI.unique h1b h2b
      obtain ⟨hrem, rfl⟩ := manyP_unique (fun _ _ _ h => hI.not_rparen h)
        (fun _ _ _ _ _ => hI.unique) hm1 hm2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case dataPropertyDomain ha1 h1a h1b =>
    cases h2' with
    | dataPropertyDomain ha2 h2a h2b =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := hI.unique h1a h2a
      obtain ⟨hrem, rfl⟩ := classExprG_unique hI h1b h2b
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case dataPropertyRange ha1 h1a h1b =>
    cases h2' with
    | dataPropertyRange ha2 h2a h2b =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := hI.unique h1a h2a
      obtain ⟨hrem, rfl⟩ := dataRangeG_unique hI h1b h2b
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case functionalDataProperty ha1 h1a =>
    cases h2' with
    | functionalDataProperty ha2 h2a =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨hrem, rfl⟩ := hI.unique h1a h2a
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case datatypeDefinition ha1 h1a h1b =>
    cases h2' with
    | datatypeDefinition ha2 h2a h2b =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := hI.unique h1a h2a
      obtain ⟨hrem, rfl⟩ := dataRangeG_unique hI h1b h2b
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case hasKey ha1 hc1 hos1 hds1 =>
    cases h2' with
    | hasKey ha2 hc2 hos2 hds2 =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨hts2, rfl⟩ := classExprG_unique hI hc1 hc2
      injection hts2 with _ hts2'; subst hts2'
      obtain ⟨hts3, rfl⟩ := manyP_unique (fun _ _ _ h => objPropG_not_head_rparen hI h)
        (fun _ _ _ _ _ => objPropG_unique hI) hos1 hos2
      injection hts3 with _ hts3'
      injection hts3' with _ hts3''; subst hts3''
      obtain ⟨hrem, rfl⟩ := manyP_unique (fun _ _ _ h => hI.not_rparen h)
        (fun _ _ _ _ _ => hI.unique) hds1 hds2
      injection hrem with _ hrem'
      injection hrem' with _ hrem''; exact ⟨hrem'', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case sameIndividual ha1 h1a h1b hm1 =>
    cases h2' with
    | sameIndividual ha2 h2a h2b hm2 =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := individualG_unique hI h1a h2a
      obtain ⟨rfl, rfl⟩ := individualG_unique hI h1b h2b
      obtain ⟨hrem, rfl⟩ := manyP_unique (fun _ _ _ h => individualG_not_head_rparen hI h)
        (fun _ _ _ _ _ => individualG_unique hI) hm1 hm2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case differentIndividuals ha1 h1a h1b hm1 =>
    cases h2' with
    | differentIndividuals ha2 h2a h2b hm2 =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := individualG_unique hI h1a h2a
      obtain ⟨rfl, rfl⟩ := individualG_unique hI h1b h2b
      obtain ⟨hrem, rfl⟩ := manyP_unique (fun _ _ _ h => individualG_not_head_rparen hI h)
        (fun _ _ _ _ _ => individualG_unique hI) hm1 hm2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case classAssertion ha1 h1a h1b =>
    cases h2' with
    | classAssertion ha2 h2a h2b =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := classExprG_unique hI h1a h2a
      obtain ⟨hrem, rfl⟩ := individualG_unique hI h1b h2b
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case objectAssertion ha1 h1a h1b h1c =>
    cases h2' with
    | objectAssertion ha2 h2a h2b h2c =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI h1a h2a
      obtain ⟨rfl, rfl⟩ := individualG_unique hI h1b h2b
      obtain ⟨hrem, rfl⟩ := individualG_unique hI h1c h2c
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case negativeObjectAssertion ha1 h1a h1b h1c =>
    cases h2' with
    | negativeObjectAssertion ha2 h2a h2b h2c =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := objPropG_unique hI h1a h2a
      obtain ⟨rfl, rfl⟩ := individualG_unique hI h1b h2b
      obtain ⟨hrem, rfl⟩ := individualG_unique hI h1c h2c
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case dataAssertion ha1 h1a h1b h1c =>
    cases h2' with
    | dataAssertion ha2 h2a h2b h2c =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := hI.unique h1a h2a
      obtain ⟨rfl, rfl⟩ := individualG_unique hI h1b h2b
      obtain ⟨hrem, rfl⟩ := literalG_unique hI h1c h2c
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts
  case negativeDataAssertion ha1 h1a h1b h1c =>
    cases h2' with
    | negativeDataAssertion ha2 h2a h2b h2c =>
      elim_kw hts
      obtain rfl := hA.unique ha1 ha2
      obtain ⟨rfl, rfl⟩ := hI.unique h1a h2a
      obtain ⟨rfl, rfl⟩ := individualG_unique hI h1b h2b
      obtain ⟨hrem, rfl⟩ := literalG_unique hI h1c h2c
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩
    | dlSafeRule hr => cases hr; elim_kw hts
    | _ => elim_kw hts

private theorem prefixDeclsP_unique {pm ts r1 r2 pm1 pm2}
    (h1 : PrefixDeclsP pm ts r1 pm1) (h2 : PrefixDeclsP pm ts r2 pm2) :
    r1 = r2 ∧ pm1 = pm2 := by
  induction h1 generalizing r2 pm2 with
  | nil hne =>
    cases h2 with
    | nil _ => exact ⟨rfl, rfl⟩
    | cons _ _ _ => exact (hne rfl).elim
  | cons _ _ _ ih =>
    cases h2 with
    | nil hne => exact (hne rfl).elim
    | cons _ _ h2' => exact ih h2'

private theorem iriP_not_notIRIStart {pm ts rem iri} (h : IRIP pm ts rem iri) :
    ¬ NotIRIStart ts := by
  intro ⟨h1, h2⟩
  cases h with
  | full => exact h1 _ rfl
  | «abbrev» _ _ => exact h2 _ _ rfl

theorem optHeaderIRIsG_unique {I : IRIRel} {Stop : List Terminal → Prop}
    (hI : DetIRI I) (hStop : ∀ {pm ts rem i}, I pm ts rem i → ¬ Stop ts)
    {pm ts r1 r2 h1v h2v}
    (h1 : OptHeaderIRIsG I Stop pm ts r1 h1v)
    (h2 : OptHeaderIRIsG I Stop pm ts r2 h2v) :
    r1 = r2 ∧ h1v = h2v := by
  cases h1 with
  | none hn1 =>
    cases h2 with
    | none _ => exact ⟨rfl, rfl⟩
    | ontOnly hi _ | ontAndVer hi _ => exact (hStop hi hn1).elim
  | ontOnly hi1 hn1 =>
    cases h2 with
    | none hn2 => exact (hStop hi1 hn2).elim
    | ontOnly hi2 _ =>
      obtain ⟨rfl, rfl⟩ := hI.unique hi1 hi2; exact ⟨rfl, rfl⟩
    | ontAndVer hi2 hv2 =>
      obtain ⟨rfl, _⟩ := hI.unique hi1 hi2
      exact (hStop hv2 hn1).elim
  | ontAndVer hi1 hv1 =>
    cases h2 with
    | none hn2 => exact (hStop hi1 hn2).elim
    | ontOnly hi2 hn2 =>
      obtain ⟨rfl, _⟩ := hI.unique hi1 hi2
      exact (hStop hv1 hn2).elim
    | ontAndVer hi2 hv2 =>
      obtain ⟨rfl, rfl⟩ := hI.unique hi1 hi2
      obtain ⟨rfl, rfl⟩ := hI.unique hv1 hv2
      exact ⟨rfl, rfl⟩

theorem importG_unique {I : IRIRel} (hI : DetIRI I) {pm ts r1 r2 i1 i2}
    (h1 : ImportG I pm ts r1 i1) (h2 : ImportG I pm ts r2 i2) : r1 = r2 ∧ i1 = i2 := by
  cases h1 with
  | mk hi1 =>
    cases h2 with
    | mk hi2 =>
      obtain ⟨hrem, rfl⟩ := hI.unique hi1 hi2
      injection hrem with _ hrem'; exact ⟨hrem', rfl⟩

private theorem importP_head_is_import {pm ts rem i} (h : ImportP pm ts rem i) :
    ¬ (ts.head? ≠ some (.keyword "Import")) := by
  cases h; exact fun hne => hne rfl

/-- Phrase-structure uniqueness: a terminal sequence denotes at most one `ParsedDocument`. -/
theorem documentP_unique {docId : String} {ts : List Terminal} {d1 d2 : ParsedDocument}
    (h1 : DocumentP docId ts d1) (h2 : DocumentP docId ts d2) : d1 = d2 := by
  cases h1 with
  | mk hp1 hh1 hi1 ha1 hx1 =>
    cases h2 with
    | mk hp2 hh2 hi2 ha2 hx2 =>
      obtain ⟨hts1, rfl⟩ := prefixDeclsP_unique hp1 hp2
      injection hts1 with _ hts1'
      injection hts1' with _ hts1''
      subst hts1''
      obtain ⟨rfl, hhdr⟩ := optHeaderIRIsG_unique iriP_det (fun h => iriP_not_notIRIStart h) hh1 hh2
      injection hhdr with hont hver; subst hont; subst hver
      obtain ⟨rfl, rfl⟩ := manyP_unique
        (fun _ _ _ h => importP_head_is_import h)
        (fun _ _ _ _ _ => importG_unique iriP_det) hi1 hi2
      obtain rfl := annotationsP_unique ha1 ha2
      obtain ⟨_, rfl⟩ := manyP_unique (fun _ _ _ h => axiomItemG_not_head_rparen h)
        (fun _ _ _ _ _ => axiomItemG_unique iriP_det annotationsP_det) hx1 hx2
      rfl

/-- **Main uniqueness theorem**: a functional-syntax text denotes at most one
    `ParsedDocument` for a given document ID. -/
theorem Denotes_unique {docId : String} {s : String} {a b : ParsedDocument}
    (ha : Denotes docId s a) (hb : Denotes docId s b) : a = b := by
  obtain ⟨ts1, ht1, hd1⟩ := ha
  obtain ⟨ts2, ht2, hd2⟩ := hb
  obtain rfl := tokenizes_unique ht1 ht2
  exact documentP_unique hd1 hd2

/-! ### 3. Reusable Lexer Helpers for Positive & Negative Tests -/

private theorem head?_append_of_ne_nil {α : Type} {xs ys : List α} (hne : xs ≠ []) :
    (xs ++ ys).head? = xs.head? := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons _ _ => rfl

private theorem greedy_lparen (rest : List Char) :
    GreedyMatch ('(' :: rest) (.tok .lparen) ['('] rest := by
  refine ⟨rfl, rfl, fun it' w' rest' heq hm' => ?_⟩
  cases w' with
  | nil => exact (matchItem_nonempty hm' rfl).elim
  | cons c' ws' =>
    have hc : c' = '(' := (List.cons.inj heq).1.symm; subst hc
    rcases matchItem_head_info hm' with ⟨rfl, hw⟩ | ⟨rfl, hc⟩ | ⟨rfl, _⟩ | ⟨rfl, hc⟩ |
      ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨_, rfl, ha, _⟩ | ⟨_, rfl, hd⟩ | ⟨_, rfl, hc⟩ |
      ⟨_, rfl, hcb, _⟩ | ⟨_, _, rfl, hcb, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩
    · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw).elim
    · cases hc
    · rw [hm']; decide
    · cases hc
    · cases hc
    · cases hc
    · exact (isAsciiAlpha_ne_char ha (by decide) (by decide) rfl).elim
    · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
    · cases hc
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.1 rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.1 rfl).elim
    · cases hc
    · cases hc
    · cases hc

private theorem greedy_rparen (rest : List Char) :
    GreedyMatch (')' :: rest) (.tok .rparen) [')'] rest := by
  refine ⟨rfl, rfl, fun it' w' rest' heq hm' => ?_⟩
  cases w' with
  | nil => exact (matchItem_nonempty hm' rfl).elim
  | cons c' ws' =>
    have hc : c' = ')' := (List.cons.inj heq).1.symm; subst hc
    rcases matchItem_head_info hm' with ⟨rfl, hw⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, _⟩ |
      ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨_, rfl, ha, _⟩ | ⟨_, rfl, hd⟩ | ⟨_, rfl, hc⟩ |
      ⟨_, rfl, hcb, _⟩ | ⟨_, _, rfl, hcb, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩
    · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw).elim
    · cases hc
    · cases hc
    · rw [hm']; decide
    · cases hc
    · cases hc
    · exact (isAsciiAlpha_ne_char ha (by decide) (by decide) rfl).elim
    · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
    · cases hc
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.1 rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.1 rfl).elim
    · cases hc
    · cases hc
    · cases hc

private theorem greedy_eq (rest : List Char) :
    GreedyMatch ('=' :: rest) (.tok .eq) ['='] rest := by
  refine ⟨rfl, rfl, fun it' w' rest' heq hm' => ?_⟩
  cases w' with
  | nil => exact (matchItem_nonempty hm' rfl).elim
  | cons c' ws' =>
    have hc : c' = '=' := (List.cons.inj heq).1.symm; subst hc
    rcases matchItem_head_info hm' with ⟨rfl, hw⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
      ⟨rfl, _⟩ | ⟨rfl, hc⟩ | ⟨_, rfl, ha, _⟩ | ⟨_, rfl, hd⟩ | ⟨_, rfl, hc⟩ |
      ⟨_, rfl, hcb, _⟩ | ⟨_, _, rfl, hcb, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩
    · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw).elim
    · cases hc
    · cases hc
    · cases hc
    · rw [hm']; decide
    · cases hc
    · exact (isAsciiAlpha_ne_char ha (by decide) (by decide) rfl).elim
    · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
    · cases hc
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.2.1 rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.2.1 rfl).elim
    · cases hc
    · cases hc
    · cases hc

private theorem greedy_caret2 (rest : List Char) :
    GreedyMatch ('^' :: '^' :: rest) (.tok .caret2) ['^', '^'] rest := by
  refine ⟨rfl, rfl, fun it' w' rest' heq hm' => ?_⟩
  cases w' with
  | nil => exact (matchItem_nonempty hm' rfl).elim
  | cons c' ws' =>
    have hc : c' = '^' := (List.cons.inj heq).1.symm; subst hc
    rcases matchItem_head_info hm' with ⟨rfl, hw⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
      ⟨rfl, hc⟩ | ⟨rfl, _⟩ | ⟨_, rfl, ha, _⟩ | ⟨_, rfl, hd⟩ | ⟨_, rfl, hc⟩ |
      ⟨_, rfl, hcb, _⟩ | ⟨_, _, rfl, hcb, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩
    · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw).elim
    · cases hc
    · cases hc
    · cases hc
    · cases hc
    · rw [hm']; decide
    · exact (isAsciiAlpha_ne_char ha (by decide) (by decide) rfl).elim
    · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
    · cases hc
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.2.2.1 rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.2.2.1 rfl).elim
    · cases hc
    · cases hc
    · cases hc

private theorem list_len_le_of_forbidden_head {P : Char → Prop} {w w' rest rest' : List Char}
    (heq : w ++ rest = w' ++ rest')
    (hall : ∀ c ∈ w', P c)
    (hstop : ∀ c, rest.head? = some c → ¬ P c) :
    w'.length ≤ w.length := by
  by_cases hle : w'.length ≤ w.length
  · exact hle
  · exfalso
    have hlt : w.length < w'.length := Nat.lt_of_not_ge hle
    have hw : w' = w ++ (w'.drop w.length) := by
      have h1 := congrArg (List.take w.length) heq
      rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hlt)] at h1
      calc w' = w'.take w.length ++ w'.drop w.length := (List.take_append_drop _ _).symm
        _ = w ++ w'.drop w.length := congrArg (· ++ _) h1.symm
    cases hd : w'.drop w.length with
    | nil =>
      have : w'.length ≤ w.length := List.drop_eq_nil_iff.mp hd
      omega
    | cons c tail =>
      rw [hw, hd, List.append_assoc] at heq
      have hrest : rest = c :: (tail ++ rest') := List.append_cancel_left heq
      have hcMem : c ∈ w' := by rw [hw, hd]; simp
      exact hstop c (by rw [hrest]; rfl) (hall c hcMem)

private theorem greedy_ws {w rest : List Char} (hne : w ≠ []) (hws : ∀ c ∈ w, IsWS c)
    (hstop : ∀ c, rest.head? = some c → ¬ IsWS c) :
    GreedyMatch (w ++ rest) .ws w rest := by
  refine ⟨rfl, ⟨hne, hws⟩, fun it' w' rest' heq hm' => ?_⟩
  cases w with
  | nil => exact (hne rfl).elim
  | cons c0 w0 =>
    cases w' with
    | nil => exact (matchItem_nonempty hm' rfl).elim
    | cons c' w0' =>
      have hc : c' = c0 := (List.cons.inj heq).1.symm; subst hc
      have hw0 : IsWS c' := hws c' (List.mem_cons_self ..)
      rcases matchItem_head_info hm' with ⟨rfl, _⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
        ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨_, rfl, ha, _⟩ | ⟨_, rfl, hd⟩ | ⟨_, rfl, hc⟩ |
        ⟨_, rfl, hcb, _⟩ | ⟨_, _, rfl, hcb, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩
      · exact list_len_le_of_forbidden_head heq hm'.2 hstop
      all_goals try (
        subst hc
        exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw0).elim)
      · exact (isWS_not_alpha hw0 ha).elim
      · exact (isWS_not_digit hw0 hd).elim
      · rcases hcb with rfl | hb
        · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw0).elim
        · exact (isPNCharsBase_not_ws hb hw0).elim
      · rcases hcb with rfl | hb
        · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw0).elim
        · exact (isPNCharsBase_not_ws hb hw0).elim

private theorem greedy_comment {body rest : List Char}
    (hbody : ∀ c ∈ body, IsXMLChar c ∧ c ≠ '\n' ∧ c ≠ '\r')
    (hstop : rest = [] ∨ rest.head? = some '\n' ∨ rest.head? = some '\r') :
    GreedyMatch (('#' :: body) ++ rest) .comment ('#' :: body) rest := by
  refine ⟨rfl, ⟨body, rfl, hbody⟩, fun it' w' rest' heq hm' => ?_⟩
  cases w' with
  | nil => exact (matchItem_nonempty hm' rfl).elim
  | cons c' w0' =>
    have hc : c' = '#' := (List.cons.inj heq).1.symm; subst hc
    rcases matchItem_head_info hm' with ⟨rfl, hw⟩ | ⟨rfl, _⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
      ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨_, rfl, ha, _⟩ | ⟨_, rfl, hd⟩ | ⟨_, rfl, hc⟩ |
      ⟨_, rfl, hcb, _⟩ | ⟨_, _, rfl, hcb, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩
    · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw).elim
    · obtain ⟨b', hb', hbc⟩ := hm'
      injection hb' with _ hb''; subst hb''
      have htail : body ++ rest = w0' ++ rest' := (List.cons.inj heq).2
      have hle := list_len_le_of_forbidden_head (P := fun c => c ≠ '\n' ∧ c ≠ '\r') htail
        (fun c hc => (hbc c hc).2) (fun c hhd => by
          rcases hstop with rfl | hn | hr
          · cases hhd
          · rw [hn] at hhd; injection hhd with h; subst h; exact fun p => p.1 rfl
          · rw [hr] at hhd; injection hhd with h; subst h; exact fun p => p.2 rfl)
      simp only [List.length_cons]; omega
    all_goals try cases hc
    · exact (isAsciiAlpha_ne_char ha (by decide) (by decide) rfl).elim
    · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).1 rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).1 rfl).elim

private theorem isAbsoluteIRI_no_gt {cs : List Char} (h : IsAbsoluteIRI cs) : '>' ∉ cs := by
  obtain ⟨c0, sRest, tail, rfl, ha, hs, ht⟩ := h
  intro hm
  rcases List.mem_cons.mp hm with h0 | hm1
  · exact isAsciiAlpha_ne_char ha (by decide) (by decide) h0.symm
  · rcases List.mem_append.mp hm1 with hm2 | hm3
    · rcases hs '>' hm2 with (ha' | hd') | h1 | h2 | h3
      · exact isAsciiAlpha_ne_char ha' (by decide) (by decide) rfl
      · exact (isAsciiDigit_ne_char hd' (by decide) rfl).elim
      · cases h1
      · cases h2
      · cases h3
    · rcases List.mem_cons.mp hm3 with hc | hm4
      · cases hc
      · exact (ht '>' hm4).2.2.2.1 rfl

private theorem greedy_fullIRI {iri : IRI} {rest : List Char}
    (habs : IsAbsoluteIRI iri.toList) :
    GreedyMatch (('<' :: iri.toList ++ ['>']) ++ rest)
      (.tok (.fullIRI iri)) ('<' :: iri.toList ++ ['>']) rest := by
  refine ⟨rfl, ⟨rfl, habs⟩, fun it' w' rest' heq hm' => ?_⟩
  cases w' with
  | nil => exact (matchItem_nonempty hm' rfl).elim
  | cons c' w0' =>
    have hc : c' = '<' := (List.cons.inj heq).1.symm; subst hc
    rcases matchItem_head_info hm' with ⟨rfl, hw⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
      ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨_, rfl, ha, _⟩ | ⟨_, rfl, hd⟩ | ⟨iri', rfl, _⟩ |
      ⟨_, rfl, hcb, _⟩ | ⟨_, _, rfl, hcb, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩
    · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw).elim
    all_goals try cases hc
    · exact (isAsciiAlpha_ne_char ha (by decide) (by decide) rfl).elim
    · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
    · obtain ⟨hw', habs'⟩ := hm'
      rw [hw'] at heq
      have htail : iri.toList ++ '>' :: rest = iri'.toList ++ '>' :: rest' := by
        have := (List.cons.inj heq).2
        simpa [List.append_assoc] using this
      have hle := list_len_le_of_forbidden_head (P := fun c => c ≠ '>') htail
        (fun c hc he => isAbsoluteIRI_no_gt habs' (he ▸ hc))
        (fun c hhd => by simp at hhd; subst hhd; exact fun h => h rfl)
      rw [hw']; simp only [List.length_cons, List.length_append]; omega
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.2.2.2.1 rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.2.2.2.1 rfl).elim

private theorem greedy_quotedStr {raw : List Char} {val : String} {rest : List Char}
    (hb : QuotedStringBody raw val.toList) :
    GreedyMatch (('"' :: raw ++ ['"']) ++ rest)
      (.tok (.quotedStr val)) ('"' :: raw ++ ['"']) rest := by
  refine ⟨rfl, ⟨raw, rfl, hb⟩, fun it' w' rest' heq hm' => ?_⟩
  cases w' with
  | nil => exact (matchItem_nonempty hm' rfl).elim
  | cons c' w0' =>
    have hc : c' = '"' := (List.cons.inj heq).1.symm; subst hc
    rcases matchItem_head_info hm' with ⟨rfl, hw⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
      ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨_, rfl, ha, _⟩ | ⟨_, rfl, hd⟩ | ⟨_, rfl, hc⟩ |
      ⟨_, rfl, hcb, _⟩ | ⟨_, _, rfl, hcb, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨val', rfl, _⟩ | ⟨_, rfl, hc⟩
    · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw).elim
    all_goals try cases hc
    · exact (isAsciiAlpha_ne_char ha (by decide) (by decide) rfl).elim
    · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
    · rcases hcb with hc | hb'
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb').2.2.2.2.2.2.1 rfl).elim
    · rcases hcb with hc | hb'
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb').2.2.2.2.2.2.1 rfl).elim
    · obtain ⟨raw', hw', hb'⟩ := hm'
      rw [hw'] at heq
      have htail : raw ++ '"' :: rest = raw' ++ '"' :: rest' := by
        have := (List.cons.inj heq).2
        simpa [List.append_assoc] using this
      obtain ⟨rfl, _⟩ := quotedStringBody_delim_unique hb hb' htail
      rw [hw']; exact Nat.le_refl _

private theorem isBCP47_chars {tag : List Char} (h : IsBCP47LangTag tag) :
    ∀ c ∈ tag, IsAsciiAlphanum c ∨ c = '-' := by
  have hjoin : ∀ (ps : List (List Char)),
      (∀ p ∈ ps, ∀ c ∈ p, IsAsciiAlphanum c) →
      ∀ c ∈ JoinHyphen ps, IsAsciiAlphanum c ∨ c = '-' := by
    intro ps hp
    induction ps with
    | nil => intro _ hc; cases hc
    | cons p rest ih =>
      cases rest with
      | nil =>
        intro c hc; exact Or.inl (hp p (List.mem_cons_self ..) c hc)
      | cons q qs =>
        intro c hc
        simp only [JoinHyphen, List.mem_append, List.mem_cons] at hc
        rcases hc with h1 | rfl | h2
        · exact Or.inl (hp p (List.mem_cons_self ..) c h1)
        · exact Or.inr rfl
        · exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) c h2
  obtain ⟨lang, script, region, variants, exts, priv, hL, hS, hR, hV, hE, hP, rfl⟩ := h
  refine hjoin _ (fun p hp c hc => ?_)
  simp only [List.mem_append] at hp
  rcases hp with ((((h1 | h2) | h3) | h4) | h5) | h6
  · rcases hL with ⟨pri, ext, rfl, hpri, hext⟩ | ⟨pri, rfl, hpri⟩
    · rcases List.mem_cons.mp h1 with rfl | hm
      · exact Or.inl (hpri.2.2 c hc)
      · rcases hext with rfl | he
        · cases hm
        · exact Or.inl ((he.2.2 p hm).2.2 c hc)
    · rw [List.mem_singleton] at h1; subst h1; exact Or.inl (hpri.2.2 c hc)
  · rcases hS with rfl | ⟨s, rfl, hs⟩
    · cases h2
    · rw [List.mem_singleton] at h2; subst h2; exact Or.inl (hs.2.2 c hc)
  · rcases hR with rfl | ⟨r, rfl, hr⟩
    · cases h3
    · rw [List.mem_singleton] at h3; subst h3
      rcases hr with ha | hd
      · exact Or.inl (ha.2.2 c hc)
      · exact Or.inr (hd.2.2 c hc)
  · rcases hV p h4 with hs | ⟨d, a, b, x, rfl, hd, ha, hb, hx⟩
    · exact hs.2.2 c hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inr hd
      · exact ha
      · exact hb
      · exact hx
  · rw [List.mem_flatten] at h5
    obtain ⟨e, heMem, hpMem⟩ := h5
    obtain ⟨sig, rest, rfl, ⟨sc, rfl, ha, _, _⟩, _, hrest⟩ := hE e heMem
    rcases List.mem_cons.mp hpMem with rfl | hm
    · rw [List.mem_singleton] at hc; subst hc; exact ha
    · exact (hrest p hm).2.2 c hc
  · rcases hP with rfl | ⟨x, rest, rfl, hx, _, hrest⟩
    · cases h6
    · rcases List.mem_cons.mp h6 with rfl | hm
      · rcases hx with rfl | rfl
        · rw [List.mem_singleton] at hc; subst hc
          exact Or.inl (Or.inr ⟨by decide, by decide⟩)
        · rw [List.mem_singleton] at hc; subst hc
          exact Or.inl (Or.inl ⟨by decide, by decide⟩)
      · exact (hrest p hm).2.2 c hc

private theorem greedy_langTag {tag : String} {rest : List Char}
    (hbt : IsBCP47LangTag tag.toList)
    (hstop : ∀ c, rest.head? = some c → ¬ (IsAsciiAlphanum c ∨ c = '-')) :
    GreedyMatch (('@' :: tag.toList) ++ rest) (.tok (.langTag tag)) ('@' :: tag.toList) rest := by
  refine ⟨rfl, ⟨rfl, hbt⟩, fun it' w' rest' heq hm' => ?_⟩
  cases w' with
  | nil => exact (matchItem_nonempty hm' rfl).elim
  | cons c' w0' =>
    have hc : c' = '@' := (List.cons.inj heq).1.symm; subst hc
    rcases matchItem_head_info hm' with ⟨rfl, hw⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
      ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨_, rfl, ha, _⟩ | ⟨_, rfl, hd⟩ | ⟨_, rfl, hc⟩ |
      ⟨_, rfl, hcb, _⟩ | ⟨_, _, rfl, hcb, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩ | ⟨tag', rfl, _⟩
    · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw).elim
    all_goals try cases hc
    · exact (isAsciiAlpha_ne_char ha (by decide) (by decide) rfl).elim
    · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.2.2.2.2.2 rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.2.2.2.2.2 rfl).elim
    · obtain ⟨hw', hbt'⟩ := hm'
      rw [hw'] at heq
      have htail : tag.toList ++ rest = tag'.toList ++ rest' := (List.cons.inj heq).2
      have hle := list_len_le_of_forbidden_head htail (isBCP47_chars hbt') hstop
      rw [hw']; simp only [List.length_cons]; omega

private theorem greedy_nat {w rest : List Char} {n : Nat}
    (hd : DigitsVal w n)
    (hstop : ∀ c, rest.head? = some c → ¬ IsAsciiDigit c) :
    GreedyMatch (w ++ rest) (.tok (.nat n)) w rest := by
  refine ⟨rfl, hd, fun it' w' rest' heq hm' => ?_⟩
  cases w with
  | nil => exact (digitsVal_nonempty hd rfl).elim
  | cons c0 w0 =>
    cases w' with
    | nil => exact (matchItem_nonempty hm' rfl).elim
    | cons c' w0' =>
      have hc : c' = c0 := (List.cons.inj heq).1.symm; subst hc
      have hd0 : IsAsciiDigit c' := digitsVal_all_digit hd c' (List.mem_cons_self ..)
      rcases matchItem_head_info hm' with ⟨rfl, hw⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
        ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨_, rfl, ha, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, hc⟩ |
        ⟨_, rfl, hcb, _⟩ | ⟨_, _, rfl, hcb, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩
      · exact (isWS_not_digit hw hd0).elim
      all_goals try (subst hc; exact (isAsciiDigit_ne_char hd0 (by decide) rfl).elim)
      · exact (isAsciiAlpha_not_digit ha hd0).elim
      · exact list_len_le_of_forbidden_head heq (digitsVal_all_digit hm') hstop
      · rcases hcb with rfl | hb
        · exact (isAsciiDigit_ne_char hd0 (by decide) rfl).elim
        · exact (isPNCharsBase_not_digit hb hd0).elim
      · rcases hcb with rfl | hb
        · exact (isAsciiDigit_ne_char hd0 (by decide) rfl).elim
        · exact (isPNCharsBase_not_digit hb hd0).elim

theorem isPNChars_of_prefix {cs : List Char} (h : IsPNPrefix cs) :
    ∀ c ∈ cs, IsPNChars c ∨ c = '.' := by
  obtain ⟨c0, rest, rfl, hb, hrest⟩ := h
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hm
  · exact Or.inl (Or.inl (Or.inl hb))
  · rcases hrest with rfl | ⟨mid, last, rfl, hmid, hlast⟩
    · cases hm
    · rcases List.mem_append.mp hm with hm1 | hm2
      · exact hmid c hm1
      · rw [List.mem_singleton] at hm2; subst hm2; exact Or.inl hlast

theorem isPNChars_of_local {cs : List Char} (h : IsPNLocal cs) :
    ∀ c ∈ cs, IsPNChars c ∨ c = '.' := by
  obtain ⟨c0, rest, rfl, h0, hrest⟩ := h
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hm
  · rcases h0 with hu | hd
    · exact Or.inl (Or.inl hu)
    · exact Or.inl (Or.inr (Or.inr (Or.inl hd)))
  · rcases hrest with rfl | ⟨mid, last, rfl, hmid, hlast⟩
    · cases hm
    · rcases List.mem_append.mp hm with hm1 | hm2
      · exact hmid c hm1
      · rw [List.mem_singleton] at hm2; subst hm2; exact Or.inl hlast

private theorem greedy_nodeID {lid : String} {rest : List Char}
    (hloc : IsPNLocal lid.toList)
    (hstop : ∀ c, rest.head? = some c → ¬ (IsPNChars c ∨ c = '.')) :
    GreedyMatch (('_' :: ':' :: lid.toList) ++ rest)
      (.tok (.nodeID lid)) ('_' :: ':' :: lid.toList) rest := by
  refine ⟨rfl, ⟨rfl, hloc⟩, fun it' w' rest' heq hm' => ?_⟩
  cases w' with
  | nil => exact (matchItem_nonempty hm' rfl).elim
  | cons c' w0' =>
    have hc : c' = '_' := (List.cons.inj heq).1.symm; subst hc
    rcases matchItem_head_info hm' with ⟨rfl, hw⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
      ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨_, rfl, ha, _⟩ | ⟨_, rfl, hd⟩ | ⟨_, rfl, hc⟩ |
      ⟨_, rfl, hcb, _⟩ | ⟨_, _, rfl, hcb, _, _⟩ | ⟨lid', rfl, _⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩
    · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw).elim
    all_goals try cases hc
    · exact (isAsciiAlpha_ne_char ha (by decide) (by decide) rfl).elim
    · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact (isPNCharsBase_ne_under hb rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact (isPNCharsBase_ne_under hb rfl).elim
    · obtain ⟨hw', hloc'⟩ := hm'
      rw [hw'] at heq
      have htail : lid.toList ++ rest = lid'.toList ++ rest' :=
        (List.cons.inj (List.cons.inj heq).2).2
      have hle := list_len_le_of_forbidden_head htail (isPNChars_of_local hloc') hstop
      rw [hw']; simp only [List.length_cons]; omega

private theorem greedy_keyword {k : String} {rest : List Char}
    (hk : k ∈ allKeywords)
    (hstop : ∀ c, rest.head? = some c → ¬ (IsPNChars c ∨ c = '.' ∨ c = ':')) :
    GreedyMatch (k.toList ++ rest) (.tok (.keyword k)) k.toList rest := by
  refine ⟨rfl, ⟨hk, rfl⟩, fun it' w' rest' heq hm' => ?_⟩
  cases hk0 : k.toList with
  | nil => exact ((mem_allKeywords_props hk).1 hk0).elim
  | cons c0 w0 =>
    rw [hk0] at heq
    cases w' with
    | nil => exact (matchItem_nonempty hm' rfl).elim
    | cons c' w0' =>
      have hc : c' = c0 := (List.cons.inj heq).1.symm; subst hc
      have ha0 : IsAsciiAlpha c' := (mem_allKeywords_props hk).2 c' (hk0 ▸ List.mem_cons_self ..)
      have hgo : (∀ c ∈ c' :: w0', IsPNChars c ∨ c = '.' ∨ c = ':') →
          (c' :: w0').length ≤ (c' :: w0).length :=
        fun hp => list_len_le_of_forbidden_head heq hp hstop
      rcases matchItem_head_info hm' with ⟨rfl, hw⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
        ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨k', rfl, _, _⟩ | ⟨_, rfl, hd⟩ | ⟨_, rfl, hc⟩ |
        ⟨pfx, rfl, _, _⟩ | ⟨pfx, loc, rfl, _, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩
      · exact (isWS_not_alpha hw ha0).elim
      all_goals try (subst hc; exact (isAsciiAlpha_ne_char ha0 (by decide) (by decide) rfl).elim)
      · exact hgo (fun c hc => Or.inl (Or.inl (Or.inl (Or.inl
          ((mem_allKeywords_props hm'.1).2 c (hm'.2 ▸ hc))))))
      · exact (isAsciiAlpha_not_digit ha0 hd).elim
      · refine hgo (fun c hc => ?_)
        rw [hm'.1] at hc
        rcases List.mem_append.mp hc with h1 | h2
        · rcases hm'.2 with rfl | hp
          · cases h1
          · rcases isPNChars_of_prefix hp c h1 with a | b
            · exact Or.inl a
            · exact Or.inr (Or.inl b)
        · rw [List.mem_singleton] at h2; subst h2; exact Or.inr (Or.inr rfl)
      · refine hgo (fun c hc => ?_)
        rw [hm'.1] at hc
        rcases List.mem_append.mp hc with h1 | h2
        · rcases hm'.2.1 with rfl | hp
          · cases h1
          · rcases isPNChars_of_prefix hp c h1 with a | b
            · exact Or.inl a
            · exact Or.inr (Or.inl b)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact Or.inr (Or.inr rfl)
          · rcases isPNChars_of_local hm'.2.2 c h3 with a | b
            · exact Or.inl a
            · exact Or.inr (Or.inl b)

private theorem greedy_prefixName {pfx : String} {rest : List Char}
    (hpfx : pfx = "" ∨ IsPNPrefix pfx.toList)
    (hstop : ∀ c, rest.head? = some c → ¬ (IsPNChars c ∨ c = '.' ∨ c = ':')) :
    GreedyMatch ((pfx.toList ++ [':']) ++ rest)
      (.tok (.prefixName pfx)) (pfx.toList ++ [':']) rest := by
  refine ⟨rfl, ⟨rfl, hpfx⟩, fun it' w' rest' heq hm' => ?_⟩
  have hgo : (∀ c ∈ w', IsPNChars c ∨ c = '.' ∨ c = ':') →
      w'.length ≤ (pfx.toList ++ [':']).length :=
    fun hp => list_len_le_of_forbidden_head heq hp hstop
  have hhead : ∃ c0, (pfx.toList ++ [':']).head? = some c0 ∧ (c0 = ':' ∨ IsPNCharsBase c0) := by
    rcases hpfx with rfl | hp
    · exact ⟨':', rfl, Or.inl rfl⟩
    · obtain ⟨c0, _, hc0, hb⟩ := isPNPrefix_head hp
      exact ⟨c0, by rw [hc0]; rfl, Or.inr hb⟩
  obtain ⟨c0, hh0, hcb0⟩ := hhead
  cases w' with
  | nil => exact (matchItem_nonempty hm' rfl).elim
  | cons c' w0' =>
    have hc : c' = c0 := by
      have := congrArg List.head? heq
      rw [head?_append_of_ne_nil (by simp), hh0] at this
      injection this with h; exact h.symm
    subst hc
    rcases matchItem_head_info hm' with ⟨rfl, hw⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
      ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨k', rfl, _, _⟩ | ⟨_, rfl, hd⟩ | ⟨_, rfl, hc⟩ |
      ⟨p', rfl, _, _⟩ | ⟨p', l', rfl, _, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩
    · rcases hcb0 with rfl | hb
      · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw).elim
      · exact (isPNCharsBase_not_ws hb hw).elim
    all_goals try (subst hc; rcases hcb0 with hc' | hb
      <;> first | cases hc'
                | (have hp := isPNCharsBase_ne_punct hb
                   first | exact (hp.1 rfl).elim | exact (hp.2.1 rfl).elim
                         | exact (hp.2.2.1 rfl).elim | exact (hp.2.2.2.1 rfl).elim
                         | exact (hp.2.2.2.2.1 rfl).elim | exact (hp.2.2.2.2.2.1 rfl).elim
                         | exact (hp.2.2.2.2.2.2.1 rfl).elim | exact (hp.2.2.2.2.2.2.2 rfl).elim
                         | exact (isPNCharsBase_ne_under hb rfl).elim))
    · exact hgo (fun c hc => Or.inl (Or.inl (Or.inl (Or.inl
        ((mem_allKeywords_props hm'.1).2 c (hm'.2 ▸ hc))))))
    · rcases hcb0 with rfl | hb
      · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
      · exact (isPNCharsBase_not_digit hb hd).elim
    · refine hgo (fun c hc => ?_)
      rw [hm'.1] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · rcases hm'.2 with rfl | hp
        · cases h1
        · rcases isPNChars_of_prefix hp c h1 with a | b
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
      · rw [List.mem_singleton] at h2; subst h2; exact Or.inr (Or.inr rfl)
    · refine hgo (fun c hc => ?_)
      rw [hm'.1] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · rcases hm'.2.1 with rfl | hp
        · cases h1
        · rcases isPNChars_of_prefix hp c h1 with a | b
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inr (Or.inr rfl)
        · rcases isPNChars_of_local hm'.2.2 c h3 with a | b
          · exact Or.inl a
          · exact Or.inr (Or.inl b)

private theorem greedy_abbrevIRI {pfx loc : String} {rest : List Char}
    (hpfx : pfx = "" ∨ IsPNPrefix pfx.toList)
    (hloc : IsPNLocal loc.toList)
    (hstop : ∀ c, rest.head? = some c → ¬ (IsPNChars c ∨ c = '.' ∨ c = ':')) :
    GreedyMatch ((pfx.toList ++ ':' :: loc.toList) ++ rest)
      (.tok (.abbrevIRI pfx loc)) (pfx.toList ++ ':' :: loc.toList) rest := by
  refine ⟨rfl, ⟨rfl, hpfx, hloc⟩, fun it' w' rest' heq hm' => ?_⟩
  have hgo : (∀ c ∈ w', IsPNChars c ∨ c = '.' ∨ c = ':') →
      w'.length ≤ (pfx.toList ++ ':' :: loc.toList).length :=
    fun hp => list_len_le_of_forbidden_head heq hp hstop
  have hhead : ∃ c0, (pfx.toList ++ ':' :: loc.toList).head? = some c0 ∧
      (c0 = ':' ∨ IsPNCharsBase c0) := by
    rcases hpfx with rfl | hp
    · exact ⟨':', rfl, Or.inl rfl⟩
    · obtain ⟨c0, _, hc0, hb⟩ := isPNPrefix_head hp
      exact ⟨c0, by rw [hc0]; rfl, Or.inr hb⟩
  obtain ⟨c0, hh0, hcb0⟩ := hhead
  cases w' with
  | nil => exact (matchItem_nonempty hm' rfl).elim
  | cons c' w0' =>
    have hc : c' = c0 := by
      have := congrArg List.head? heq
      rw [head?_append_of_ne_nil (by simp), hh0] at this
      injection this with h; exact h.symm
    subst hc
    rcases matchItem_head_info hm' with ⟨rfl, hw⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
      ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨k', rfl, _, _⟩ | ⟨_, rfl, hd⟩ | ⟨_, rfl, hc⟩ |
      ⟨p', rfl, _, _⟩ | ⟨p', l', rfl, _, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩
    · rcases hcb0 with rfl | hb
      · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw).elim
      · exact (isPNCharsBase_not_ws hb hw).elim
    all_goals try (subst hc; rcases hcb0 with hc' | hb
      <;> first | cases hc'
                | (have hp := isPNCharsBase_ne_punct hb
                   first | exact (hp.1 rfl).elim | exact (hp.2.1 rfl).elim
                         | exact (hp.2.2.1 rfl).elim | exact (hp.2.2.2.1 rfl).elim
                         | exact (hp.2.2.2.2.1 rfl).elim | exact (hp.2.2.2.2.2.1 rfl).elim
                         | exact (hp.2.2.2.2.2.2.1 rfl).elim | exact (hp.2.2.2.2.2.2.2 rfl).elim
                         | exact (isPNCharsBase_ne_under hb rfl).elim))
    · exact hgo (fun c hc => Or.inl (Or.inl (Or.inl (Or.inl
        ((mem_allKeywords_props hm'.1).2 c (hm'.2 ▸ hc))))))
    · rcases hcb0 with rfl | hb
      · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
      · exact (isPNCharsBase_not_digit hb hd).elim
    · refine hgo (fun c hc => ?_)
      rw [hm'.1] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · rcases hm'.2 with rfl | hp
        · cases h1
        · rcases isPNChars_of_prefix hp c h1 with a | b
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
      · rw [List.mem_singleton] at h2; subst h2; exact Or.inr (Or.inr rfl)
    · refine hgo (fun c hc => ?_)
      rw [hm'.1] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · rcases hm'.2.1 with rfl | hp
        · cases h1
        · rcases isPNChars_of_prefix hp c h1 with a | b
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inr (Or.inr rfl)
        · rcases isPNChars_of_local hm'.2.2 c h3 with a | b
          · exact Or.inl a
          · exact Or.inr (Or.inl b)

private theorem not_pn_or_colon_of_delim {c : Char}
    (h : IsDelimiter c ∨ IsWS c ∨ c = '#' ∨ c = '"') :
    ¬ (IsPNChars c ∨ c = '.' ∨ c = ':') := by
  have h1 : ∀ d : Char, (d = '=' ∨ d = '(' ∨ d = ')' ∨ d = '<' ∨ d = '>' ∨ d = '@' ∨ d = '^' ∨
      d = ' ' ∨ d = '\t' ∨ d = '\n' ∨ d = '\r' ∨ d = '#' ∨ d = '"') →
      ¬ (IsPNChars d ∨ d = '.' ∨ d = ':') := by
    intro d hd hbad
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases hbad with (((hb | hu) | hdash | hdig | h1 | h2 | h3) | hdot | hcol)
      all_goals try cases hu
      all_goals try cases hdash
      all_goals try cases hdot
      all_goals try cases hcol
      all_goals try exact isAsciiDigit_ne_char hdig (by decide) rfl
      all_goals try exact absurd (by assumption) (by decide)
      all_goals exact (isPNCharsBase_ne_of_toNat hb (by decide)
        (fun ha => isAsciiAlpha_ne_char ha (by decide) (by decide) rfl))
  rcases h with (h | h | h | h | h | h | h) | (h | h | h | h) | h | h
  · exact h1 c (Or.inl h)
  · exact h1 c (Or.inr (Or.inl h))
  · exact h1 c (Or.inr (Or.inr (Or.inl h)))
  · exact h1 c (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact h1 c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact h1 c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact h1 c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact h1 c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact h1 c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact h1 c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact h1 c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact h1 c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact h1 c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))

theorem isAbsoluteIRI_urn (tail : List Char)
    (ht : ∀ c ∈ tail, IsIRIChar c) : IsAbsoluteIRI ('u' :: 'r' :: 'n' :: ':' :: tail) :=
  ⟨'u', ['r', 'n'], tail, rfl, Or.inr ⟨by decide, by decide⟩,
    fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact Or.inl (Or.inl (Or.inr ⟨by decide, by decide⟩)),
    ht⟩

theorem isAbsoluteIRI_http (tail : List Char)
    (ht : ∀ c ∈ tail, IsIRIChar c) : IsAbsoluteIRI ('h' :: 't' :: 't' :: 'p' :: ':' :: tail) :=
  ⟨'h', ['t', 't', 'p'], tail, rfl, Or.inr ⟨by decide, by decide⟩,
    fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> exact Or.inl (Or.inl (Or.inr ⟨by decide, by decide⟩)),
    ht⟩

theorem isIRIChar_of_check {c : Char}
    (h : (0x20 < c.toNat && c.toNat ≤ 0xD7FF &&
      c != '<' && c != '>' && c != '"' && c != '{' && c != '}' &&
      c != '|' && c != '\\' && c != '^' && c != '`') = true) : IsIRIChar c := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h2⟩))), h1,
    h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem isPNChars_of_ascii {c : Char}
    (h : (('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') ||
          c == '_' || c == '-') = true) : IsPNChars c := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (((hA | ha) | hd) | rfl) | rfl
  · exact Or.inl (Or.inl (Or.inl (Or.inl hA)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
  · exact Or.inr (Or.inr (Or.inl hd))
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

theorem isPNLocal_of_ascii {s : String}
    (h : (match s.toList with
          | [] => false
          | c0 :: rest =>
            (('A' ≤ c0 && c0 ≤ 'Z') || ('a' ≤ c0 && c0 ≤ 'z') ||
             ('0' ≤ c0 && c0 ≤ '9') || c0 == '_') &&
            rest.all (fun c => ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') ||
              ('0' ≤ c && c ≤ '9') || c == '_' || c == '-')) = true) :
    IsPNLocal s.toList := by
  cases hs : s.toList with
  | nil => simp [hs] at h
  | cons c0 rest =>
    rw [hs] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨c0, rest, rfl, ?_, ?_⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h.1 with ((hA | ha) | hd) | rfl
      · exact Or.inl (Or.inl (Or.inl (Or.inl hA)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
      · exact Or.inr hd
      · exact Or.inl (Or.inr rfl)
    · cases hrev : rest.reverse with
      | nil => exact Or.inl (List.reverse_eq_nil_iff.mp hrev)
      | cons last midRev =>
        have hrestEq : rest = midRev.reverse ++ [last] := by
          have := congrArg List.reverse hrev
          simpa using this
        refine Or.inr ⟨midRev.reverse, last, hrestEq, ?_, ?_⟩
        · intro c hc
          exact Or.inl (isPNChars_of_ascii (h.2 c (hrestEq ▸ List.mem_append_left _ hc)))
        · exact isPNChars_of_ascii
            (h.2 last (hrestEq ▸ List.mem_append_right _ (List.mem_singleton_self _)))

theorem isPNPrefix_of_ascii {s : String}
    (h : (match s.toList with
          | [] => false
          | c0 :: rest =>
            (('A' ≤ c0 && c0 ≤ 'Z') || ('a' ≤ c0 && c0 ≤ 'z')) &&
            rest.all (fun c => ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') ||
              ('0' ≤ c && c ≤ '9') || c == '_' || c == '-')) = true) :
    IsPNPrefix s.toList := by
  cases hs : s.toList with
  | nil => simp [hs] at h
  | cons c0 rest =>
    rw [hs] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨c0, rest, rfl, ?_, ?_⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact Or.inl h.1
    · cases hrev : rest.reverse with
      | nil => exact Or.inl (List.reverse_eq_nil_iff.mp hrev)
      | cons last midRev =>
        have hrestEq : rest = midRev.reverse ++ [last] := by
          have := congrArg List.reverse hrev
          simpa using this
        refine Or.inr ⟨midRev.reverse, last, hrestEq, ?_, ?_⟩
        · intro c hc
          exact Or.inl (isPNChars_of_ascii (h.2 c (hrestEq ▸ List.mem_append_left _ hc)))
        · exact isPNChars_of_ascii
            (h.2 last (hrestEq ▸ List.mem_append_right _ (List.mem_singleton_self _)))

theorem isBCP47_en : IsBCP47LangTag "en".toList :=
  ⟨[['e', 'n']], [], [], [], [], [],
    Or.inl ⟨['e', 'n'], [], rfl,
      ⟨by decide, by decide, fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact Or.inr ⟨by decide, by decide⟩⟩,
      Or.inl rfl⟩,
    Or.inl rfl, Or.inl rfl,
    (fun _ h => by cases h),
    (fun _ h => by cases h),
    Or.inl rfl, rfl⟩

private def concatStr : List String → String
  | [] => ""
  | s :: ss => s ++ concatStr ss

theorem toList_concatStr (ss : List String) :
    (concatStr ss).toList = (ss.map String.toList).flatten := by
  induction ss with
  | nil => decide
  | cons s ss ih => simp [concatStr, String.toList_append, ih]

theorem toList_lparen : "(".toList = ['('] := by decide
theorem toList_rparen : ")".toList = [')'] := by decide
theorem toList_eq : "=".toList = ['='] := by decide
theorem toList_sp : " ".toList = [' '] := by decide
theorem toList_lt : "<".toList = ['<'] := by decide
theorem toList_gt : ">".toList = ['>'] := by decide
theorem toList_colon : ":".toList = [':'] := by decide
theorem toList_at : "@".toList = ['@'] := by decide
theorem toList_caret2 : "^^".toList = ['^', '^'] := by decide
theorem toList_quote : "\"".toList = ['"'] := by decide
theorem toList_empty : "".toList = [] := by decide
private theorem toList_n : "n".toList = ['n'] := by decide
private theorem toList_o : "o".toList = ['o'] := by decide
private theorem toList_hi : "hi".toList = ['h', 'i'] := by decide
private theorem toList_1 : "1".toList = ['1'] := by decide
private theorem toList_2 : "2".toList = ['2'] := by decide
private theorem toList_a : "a".toList = ['a'] := by decide
private theorem toList_x : "x".toList = ['x'] := by decide
private theorem toList_esc : "\\\"\\\\".toList = ['\\', '"', '\\', '\\'] := by decide
private theorem toList_10 : "10".toList = ['1', '0'] := by decide

theorem toList_wrap_iri (s : String) :
    ("<" ++ s ++ ">").toList = '<' :: s.toList ++ ['>'] := by
  simp [String.toList_append, toList_lt, toList_gt]

theorem toList_prefix_tok (p : String) :
    (p ++ ":").toList = p.toList ++ [':'] := by
  simp [String.toList_append, toList_colon]

theorem toList_abbrev_tok (p l : String) :
    (p ++ ":" ++ l).toList = p.toList ++ ':' :: l.toList := by
  simp [String.toList_append, toList_colon]

theorem toList_lang_tok (t : String) :
    ("@" ++ t).toList = '@' :: t.toList := by
  simp [String.toList_append, toList_at]

theorem toList_quoted_tok (raw : String) :
    ("\"" ++ raw ++ "\"").toList = '"' :: raw.toList ++ ['"'] := by
  simp [String.toList_append, toList_quote]

/-! ### 4. Positive Tests -/

/-- Empty ontology `"Ontology()"`. -/
theorem pos_empty_ontology :
    Denotes "doc:0" "Ontology()"
      { prefixes := standardPrefixes, ontology := [] } := by
  refine ⟨[.keyword "Ontology", .lparen, .rparen], ?_, ?_⟩
  · refine Tokenizes.emitNoSep (greedy_keyword (k := "Ontology") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen [')'])
      (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen []) (Or.inr (Or.inl rfl)) Tokenizes.nil
  · exact DocumentP.mk
      (PrefixDeclsP.nil (by simp))
      (OptHeaderIRIsG.none ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩)
      (ManyP.nil (by simp))
      (AnnotationsP.nil (by simp))
      (ManyP.nil rfl)

/-- W3C §2.2: comment terminated by carriage return `\r` (U+000D) alone (`"#c\rOntology()"`). -/
theorem pos_cr_terminated_comment :
    Denotes "doc:0" "#c\rOntology()"
      { prefixes := standardPrefixes, ontology := [] } := by
  refine ⟨[.keyword "Ontology", .lparen, .rparen], ?_, ?_⟩
  · refine Tokenizes.skipComment (greedy_comment (body := ['c']) (rest := "\rOntology()".toList)
      (fun c hc => by
        rw [List.mem_singleton] at hc; subst hc
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))), by decide, by decide⟩)
      (Or.inr (Or.inr rfl))) ?_
    refine Tokenizes.skipWS (greedy_ws (w := ['\r']) (rest := "Ontology()".toList) (by simp)
      (fun c hc => by
        rw [List.mem_singleton] at hc; subst hc; exact Or.inr (Or.inr (Or.inr rfl)))
      (fun c hc => by
        simp at hc; subst hc
        exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide))) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Ontology") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen [')'])
      (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen []) (Or.inr (Or.inl rfl)) Tokenizes.nil
  · exact DocumentP.mk
      (PrefixDeclsP.nil (by simp))
      (OptHeaderIRIsG.none ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩)
      (ManyP.nil (by simp))
      (AnnotationsP.nil (by simp))
      (ManyP.nil rfl)

/-- W3C §2.2: comment directly separating a keyword from `(` (`"Ontology#c\n()"`). -/
theorem pos_comment_after_keyword :
    Denotes "doc:0" "Ontology#c\n()"
      { prefixes := standardPrefixes, ontology := [] } := by
  refine ⟨[.keyword "Ontology", .lparen, .rparen], ?_, ?_⟩
  · refine Tokenizes.emitWithSep
      (greedy_keyword (k := "Ontology") (rest := "#c\n()".toList) (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inr (Or.inr (Or.inl rfl)))))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          rcases hd with h | h | h | h | h | h | h <;> cases h)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          rcases hd with h | h | h | h | h | h | h <;> cases h)
      (Or.inr rfl)
      (greedy_comment (body := ['c']) (rest := "\n()".toList)
        (fun c hc => by
          rw [List.mem_singleton] at hc; subst hc
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))), by decide, by decide⟩)
        (Or.inr (Or.inl rfl))) ?_
    refine Tokenizes.skipWS (greedy_ws (w := ['\n']) (rest := "()".toList) (by simp)
      (fun c hc => by
        rw [List.mem_singleton] at hc; subst hc; exact Or.inr (Or.inr (Or.inl rfl)))
      (fun c hc => by
        simp at hc; subst hc
        exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide))) ?_
    refine Tokenizes.emitNoSep (greedy_lparen [')'])
      (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen []) (Or.inr (Or.inl rfl)) Tokenizes.nil
  · exact DocumentP.mk
      (PrefixDeclsP.nil (by simp))
      (OptHeaderIRIsG.none ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩)
      (ManyP.nil (by simp))
      (AnnotationsP.nil (by simp))
      (ManyP.nil rfl)

/-- W3C §2.2 greedy lexing: `SubClassOf:A` is an abbreviated IRI (not keyword `SubClassOf`). -/
theorem pos_greedy_keyword_prefix :
    let pm : PrefixMap := ("SubClassOf", "http://e.org/#") :: standardPrefixes
    Denotes "doc:0"
      "Prefix(SubClassOf:=<http://e.org/#>)Ontology(ClassAssertion(SubClassOf:A _:b1))"
      { prefixes := pm
        ontology := [.classAssertion (.named "http://e.org/#A") (.anonymous "doc:0" "b1")] } := by
  intro pm
  have hir : IsAbsoluteIRI "http://e.org/#".toList :=
    isAbsoluteIRI_http "//e.org/#".toList (fun c hc => by
      have hall : "//e.org/#".toList.all (fun ch =>
        0x20 < ch.toNat && ch.toNat ≤ 0xD7FF &&
        ch != '<' && ch != '>' && ch != '"' && ch != '{' && ch != '}' &&
        ch != '|' && ch != '\\' && ch != '^' && ch != '`') = true := by decide
      exact isIRIChar_of_check (List.all_eq_true.mp hall c hc))
  have hirA : IsAbsoluteIRI "http://e.org/#A".toList :=
    isAbsoluteIRI_http "//e.org/#A".toList (fun c hc => by
      have hall : "//e.org/#A".toList.all (fun ch =>
        0x20 < ch.toNat && ch.toNat ≤ 0xD7FF &&
        ch != '<' && ch != '>' && ch != '"' && ch != '{' && ch != '}' &&
        ch != '|' && ch != '\\' && ch != '^' && ch != '`') = true := by decide
      exact isIRIChar_of_check (List.all_eq_true.mp hall c hc))
  have hpfx : IsPNPrefix "SubClassOf".toList := isPNPrefix_of_ascii (by decide)
  have hlocA : IsPNLocal "A".toList := isPNLocal_of_ascii (by decide)
  have hlocB : IsPNLocal "b1".toList := isPNLocal_of_ascii (by decide)
  refine ⟨[.keyword "Prefix", .lparen, .prefixName "SubClassOf", .eq,
           .fullIRI "http://e.org/#", .rparen,
           .keyword "Ontology", .lparen,
           .keyword "ClassAssertion", .lparen,
           .abbrevIRI "SubClassOf" "A", .nodeID "b1",
           .rparen, .rparen], ?_, ?_⟩
  · refine Tokenizes.emitNoSep (greedy_keyword (k := "Prefix") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep
      (greedy_prefixName (pfx := "SubClassOf") (Or.inr hpfx) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inl rfl))))
      (Or.inr (Or.inr ⟨'=', rfl, Or.inl rfl⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_eq _) (Or.inl ⟨'=', rfl, Or.inl rfl⟩) ?_
    refine Tokenizes.emitNoSep (greedy_fullIRI (iri := "http://e.org/#") hir)
      (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Ontology") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "ClassAssertion") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitWithSep
      (greedy_abbrevIRI (pfx := "SubClassOf") (loc := "A") (Or.inr hpfx) hlocA (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inr (Or.inl (Or.inl rfl)))))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          rcases hd with h | h | h | h | h | h | h <;> cases h)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          rcases hd with h | h | h | h | h | h | h <;> cases h)
      (Or.inl rfl)
      (greedy_ws (w := [' ']) (by simp)
        (fun c hc => by rw [List.mem_singleton] at hc; subst hc; exact Or.inl rfl)
        (fun c hc => by
          simp at hc; subst hc
          exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide))) ?_
    refine Tokenizes.emitNoSep (greedy_nodeID (lid := "b1") hlocB (by
        intro c hc hbad; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
          (by rcases hbad with h | h; exact Or.inl h; exact Or.inr (Or.inl h))))
      (Or.inr (Or.inr ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _) (Or.inr (Or.inl rfl)) Tokenizes.nil
  · exact DocumentP.mk
      (PrefixDeclsP.cons (by simp [IsStandardPrefixName]) rfl (PrefixDeclsP.nil (by simp)))
      (OptHeaderIRIsG.none ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩)
      (ManyP.nil (by simp))
      (AnnotationsP.nil (by simp))
      (ManyP.cons
        (AxiomItemG.classAssertion (AnnotationsP.nil (by simp))
          (ClassExprG.named (IRIP.abbrev (pfx := "SubClassOf") (loc := "A")
            (base := "http://e.org/#") rfl hirA))
          IndividualG.anon)
        (ManyP.nil rfl))

theorem isIRIChar_of_all {s : String}
    (h : (s.toList.all (fun ch =>
      0x20 < ch.toNat && ch.toNat ≤ 0xD7FF &&
      ch != '<' && ch != '>' && ch != '"' && ch != '{' && ch != '}' &&
      ch != '|' && ch != '\\' && ch != '^' && ch != '`')) = true) :
    ∀ c ∈ s.toList, IsIRIChar c :=
  fun c hc => isIRIChar_of_check (List.all_eq_true.mp h c hc)

theorem notDelim_of_ne {c : Char} (h1 : c ≠ '=') (h2 : c ≠ '(') (h3 : c ≠ ')')
    (h4 : c ≠ '<') (h5 : c ≠ '>') (h6 : c ≠ '@') (h7 : c ≠ '^') : ¬ IsDelimiter c := by
  intro hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

private theorem greedy_sp1 {rest : List Char}
    (hstop : ∀ c, rest.head? = some c → ¬ IsWS c) :
    GreedyMatch (' ' :: rest) .ws [' '] rest :=
  greedy_ws (w := [' ']) (rest := rest) (by simp)
    (fun c hc => by rw [List.mem_singleton] at hc; subst hc; exact Or.inl rfl) hstop

/-- Positive test: `Prefix`, ontology + version IRIs, `Import`, nested `Annotation` (discarded),
    `Declaration`, and `AnnotationAssertion` with language tag preceded by whitespace (`"hi" @en`,
    W3C §2.2). -/
theorem pos_header_imports_annotations :
    let doc : ParsedDocument :=
      { prefixes := ("", "http://e.org/#") :: standardPrefixes
        ontologyIRI := some "urn:o"
        versionIRI := some "urn:v"
        imports := ["urn:i"]
        declarations := [⟨.cls, "http://e.org/#A"⟩]
        annotationAxioms :=
          [.assertion "http://www.w3.org/2000/01/rdf-schema#label" (.iri "http://e.org/#A")
            (.literal ⟨"hi@en", plainLiteralDatatype⟩)]
        ontology := [] }
    Denotes "doc:0"
      ("Prefix(:=<http://e.org/#>)Ontology(<urn:o><urn:v>Import(<urn:i>)" ++
       "Annotation(Annotation(rdfs:comment \"n\")rdfs:label \"o\")" ++
       "Declaration(Class(:A))AnnotationAssertion(rdfs:label :A \"hi\" @en))")
      doc := by
  intro doc
  have hirBase : IsAbsoluteIRI "http://e.org/#".toList :=
    isAbsoluteIRI_http "//e.org/#".toList (isIRIChar_of_all (by decide))
  have hirO : IsAbsoluteIRI "urn:o".toList :=
    isAbsoluteIRI_urn "o".toList (isIRIChar_of_all (by decide))
  have hirV : IsAbsoluteIRI "urn:v".toList :=
    isAbsoluteIRI_urn "v".toList (isIRIChar_of_all (by decide))
  have hirI : IsAbsoluteIRI "urn:i".toList :=
    isAbsoluteIRI_urn "i".toList (isIRIChar_of_all (by decide))
  have hirA : IsAbsoluteIRI "http://e.org/#A".toList :=
    isAbsoluteIRI_http "//e.org/#A".toList (isIRIChar_of_all (by decide))
  have hirLbl : IsAbsoluteIRI "http://www.w3.org/2000/01/rdf-schema#label".toList :=
    isAbsoluteIRI_http "//www.w3.org/2000/01/rdf-schema#label".toList
      (isIRIChar_of_all (by decide))
  have hirCmt : IsAbsoluteIRI "http://www.w3.org/2000/01/rdf-schema#comment".toList :=
    isAbsoluteIRI_http "//www.w3.org/2000/01/rdf-schema#comment".toList
      (isIRIChar_of_all (by decide))
  refine ⟨[
    .keyword "Prefix", .lparen, .prefixName "", .eq, .fullIRI "http://e.org/#", .rparen,
    .keyword "Ontology", .lparen, .fullIRI "urn:o", .fullIRI "urn:v",
    .keyword "Import", .lparen, .fullIRI "urn:i", .rparen,
    .keyword "Annotation", .lparen, .keyword "Annotation", .lparen,
      .abbrevIRI "rdfs" "comment", .quotedStr "n", .rparen,
      .abbrevIRI "rdfs" "label", .quotedStr "o", .rparen,
    .keyword "Declaration", .lparen, .keyword "Class", .lparen, .abbrevIRI "" "A", .rparen, .rparen,
    .keyword "AnnotationAssertion", .lparen, .abbrevIRI "rdfs" "label", .abbrevIRI "" "A",
      .quotedStr "hi", .langTag "en", .rparen,
    .rparen], ?_, ?_⟩
  · have hstr1 :
        "Prefix(:=<http://e.org/#>)Ontology(<urn:o><urn:v>Import(<urn:i>)" =
        concatStr ["Prefix", "(", "" ++ ":", "=", "<" ++ "http://e.org/#" ++ ">", ")",
          "Ontology", "(", "<" ++ "urn:o" ++ ">", "<" ++ "urn:v" ++ ">",
          "Import", "(", "<" ++ "urn:i" ++ ">", ")"] := by decide
    have hstr2 :
        "Annotation(Annotation(rdfs:comment \"n\")rdfs:label \"o\")" =
        concatStr ["Annotation", "(", "Annotation", "(",
          "rdfs" ++ ":" ++ "comment", " ", "\"" ++ "n" ++ "\"", ")",
          "rdfs" ++ ":" ++ "label", " ", "\"" ++ "o" ++ "\"", ")"] := by decide
    have hstr3 :
        "Declaration(Class(:A))AnnotationAssertion(rdfs:label :A \"hi\" @en))" =
        concatStr ["Declaration", "(", "Class", "(", "" ++ ":" ++ "A", ")", ")",
          "AnnotationAssertion", "(", "rdfs" ++ ":" ++ "label", " ", "" ++ ":" ++ "A",
            " ", "\"" ++ "hi" ++ "\"", " ", "@" ++ "en", ")", ")"] := by decide
    rw [hstr1, hstr2, hstr3, String.toList_append, String.toList_append,
      toList_concatStr, toList_concatStr, toList_concatStr]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc, toList_lparen, toList_rparen, toList_eq, toList_sp, toList_wrap_iri,
      toList_prefix_tok, toList_abbrev_tok, toList_lang_tok, toList_quoted_tok,
      toList_n, toList_o, toList_hi, List.cons_append, List.nil_append]
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Prefix") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_prefixName (pfx := "") (Or.inl rfl) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inl rfl))))
      (Or.inr (Or.inr ⟨'=', rfl, Or.inl rfl⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_eq _) (Or.inl ⟨'=', rfl, Or.inl rfl⟩) ?_
    refine Tokenizes.emitNoSep (greedy_fullIRI (iri := "http://e.org/#") hirBase)
      (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Ontology") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_fullIRI (iri := "urn:o") hirO)
      (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_fullIRI (iri := "urn:v") hirV)
      (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Import") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_fullIRI (iri := "urn:i") hirI)
      (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Annotation") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Annotation") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitWithSep
      (greedy_abbrevIRI (pfx := "rdfs") (loc := "comment")
        (Or.inr (isPNPrefix_of_ascii (by decide))) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inr (Or.inl (Or.inl rfl)))))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (Or.inl rfl)
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitNoSep
      (greedy_quotedStr (raw := ['n']) (val := "n")
        (.plain (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))))
          (by decide) (by decide) .nil))
      (Or.inr (Or.inr ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitWithSep
      (greedy_abbrevIRI (pfx := "rdfs") (loc := "label")
        (Or.inr (isPNPrefix_of_ascii (by decide))) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inr (Or.inl (Or.inl rfl)))))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (Or.inl rfl)
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitNoSep
      (greedy_quotedStr (raw := ['o']) (val := "o")
        (.plain (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))))
          (by decide) (by decide) .nil))
      (Or.inr (Or.inr ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Declaration") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Class") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep
      (greedy_abbrevIRI (pfx := "") (loc := "A") (Or.inl rfl) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
      (Or.inr (Or.inr ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "AnnotationAssertion") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitWithSep
      (greedy_abbrevIRI (pfx := "rdfs") (loc := "label")
        (Or.inr (isPNPrefix_of_ascii (by decide))) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inr (Or.inl (Or.inl rfl)))))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (Or.inl rfl)
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitWithSep
      (greedy_abbrevIRI (pfx := "") (loc := "A") (Or.inl rfl) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inr (Or.inl (Or.inl rfl)))))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (Or.inl rfl)
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitWithSep
      (greedy_quotedStr (raw := ['h', 'i']) (val := "hi")
        (.plain (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))) (by decide) (by decide)
          (.plain (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))))
            (by decide) (by decide) .nil)))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (Or.inl rfl)
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitNoSep (greedy_langTag (tag := "en") isBCP47_en (by
        intro c hc; simp at hc; subst hc
        rintro ((hA | hd) | hd2)
        · exact isAsciiAlpha_ne_char hA (by decide) (by decide) rfl
        · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
        · cases hd2))
      (Or.inr (Or.inr ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _) (Or.inr (Or.inl rfl)) Tokenizes.nil
  · refine DocumentP.mk
      (PrefixDeclsP.cons (by simp [IsStandardPrefixName]) rfl (PrefixDeclsP.nil (by simp)))
      (OptHeaderIRIsG.ontAndVer IRIP.full IRIP.full)
      (ManyP.cons (ImportG.mk IRIP.full) (ManyP.nil (by simp)))
      (AnnotationsP.cons
        (AnnotationP.mk
          (AnnotationsP.cons
            (AnnotationP.mk (AnnotationsP.nil (by simp))
              (IRIP.abbrev (pfx := "rdfs") (loc := "comment")
                (base := "http://www.w3.org/2000/01/rdf-schema#") rfl hirCmt)
              (AnnotationValueG.lit (LiteralG.plainLit (by simp) (fun _ h => by simp at h))))
            (AnnotationsP.nil (by simp)))
          (IRIP.abbrev (pfx := "rdfs") (loc := "label")
            (base := "http://www.w3.org/2000/01/rdf-schema#") rfl hirLbl)
          (AnnotationValueG.lit (LiteralG.plainLit (by simp) (fun _ h => by simp at h))))
        (AnnotationsP.nil (by simp)))
      (ManyP.cons
        (AxiomItemG.declaration (AnnotationsP.nil (by simp))
          (EntityG.cls (IRIP.abbrev (pfx := "") (loc := "A")
            (base := "http://e.org/#") rfl hirA)))
        (ManyP.cons
          (AxiomItemG.annotAssertion (AnnotationsP.nil (by simp))
            (IRIP.abbrev (pfx := "rdfs") (loc := "label")
              (base := "http://www.w3.org/2000/01/rdf-schema#") rfl hirLbl)
            (AnnotationSubjectG.iri (IRIP.abbrev (pfx := "") (loc := "A")
              (base := "http://e.org/#") rfl hirA))
            (AnnotationValueG.lit LiteralG.langLit))
          (ManyP.nil rfl)))

/-- Positive test: string escapes `\"` & `\\`, plain literal (`xsd:string` AST convention),
    and typed literal with spaces around `^^` (`"1" ^^ xsd:integer`, W3C §2.2). -/
theorem pos_literals_and_escapes :
    let doc : ParsedDocument :=
      { prefixes := ("", "http://e.org/#") :: standardPrefixes
        ontology :=
          [ .dataAssertion "http://e.org/#d" (.named "http://e.org/#a")
              ⟨"\"\\", xsdStringDatatype⟩,
            .dataAssertion "http://e.org/#d" (.named "http://e.org/#a")
              ⟨"1", "http://www.w3.org/2001/XMLSchema#integer"⟩ ] }
    Denotes "doc:0"
      ("Prefix(:=<http://e.org/#>)Ontology(" ++
       "DataPropertyAssertion(:d :a \"\\\"\\\\\")" ++
       "DataPropertyAssertion(:d :a \"1\" ^^ xsd:integer))")
      doc := by
  intro doc
  have hirBase : IsAbsoluteIRI "http://e.org/#".toList :=
    isAbsoluteIRI_http "//e.org/#".toList (isIRIChar_of_all (by decide))
  have hirD : IsAbsoluteIRI "http://e.org/#d".toList :=
    isAbsoluteIRI_http "//e.org/#d".toList (isIRIChar_of_all (by decide))
  have hira : IsAbsoluteIRI "http://e.org/#a".toList :=
    isAbsoluteIRI_http "//e.org/#a".toList (isIRIChar_of_all (by decide))
  have hirInt : IsAbsoluteIRI "http://www.w3.org/2001/XMLSchema#integer".toList :=
    isAbsoluteIRI_http "//www.w3.org/2001/XMLSchema#integer".toList
      (isIRIChar_of_all (by decide))
  refine ⟨[
    .keyword "Prefix", .lparen, .prefixName "", .eq, .fullIRI "http://e.org/#", .rparen,
    .keyword "Ontology", .lparen,
    .keyword "DataPropertyAssertion", .lparen, .abbrevIRI "" "d", .abbrevIRI "" "a",
      .quotedStr "\"\\", .rparen,
    .keyword "DataPropertyAssertion", .lparen, .abbrevIRI "" "d", .abbrevIRI "" "a",
      .quotedStr "1", .caret2, .abbrevIRI "xsd" "integer", .rparen,
    .rparen], ?_, ?_⟩
  · have hstr :
        ("Prefix(:=<http://e.org/#>)Ontology(" ++
         "DataPropertyAssertion(:d :a \"\\\"\\\\\")" ++
         "DataPropertyAssertion(:d :a \"1\" ^^ xsd:integer))") =
        concatStr ["Prefix", "(", "" ++ ":", "=", "<" ++ "http://e.org/#" ++ ">", ")",
          "Ontology", "(",
          "DataPropertyAssertion", "(", "" ++ ":" ++ "d", " ", "" ++ ":" ++ "a", " ",
            "\"" ++ "\\\"\\\\" ++ "\"", ")",
          "DataPropertyAssertion", "(", "" ++ ":" ++ "d", " ", "" ++ ":" ++ "a", " ",
            "\"" ++ "1" ++ "\"", " ", "^^", " ", "xsd" ++ ":" ++ "integer", ")", ")"] := by decide
    rw [hstr, toList_concatStr]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      toList_lparen, toList_rparen, toList_eq, toList_sp, toList_caret2, toList_wrap_iri,
      toList_prefix_tok, toList_abbrev_tok, toList_quoted_tok, toList_esc, toList_1,
      List.cons_append, List.nil_append]
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Prefix") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_prefixName (pfx := "") (Or.inl rfl) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inl rfl))))
      (Or.inr (Or.inr ⟨'=', rfl, Or.inl rfl⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_eq _) (Or.inl ⟨'=', rfl, Or.inl rfl⟩) ?_
    refine Tokenizes.emitNoSep (greedy_fullIRI (iri := "http://e.org/#") hirBase)
      (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Ontology") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "DataPropertyAssertion") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitWithSep
      (greedy_abbrevIRI (pfx := "") (loc := "d") (Or.inl rfl) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inr (Or.inl (Or.inl rfl)))))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (Or.inl rfl)
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitWithSep
      (greedy_abbrevIRI (pfx := "") (loc := "a") (Or.inl rfl) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inr (Or.inl (Or.inl rfl)))))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (Or.inl rfl)
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitNoSep
      (greedy_quotedStr (raw := ['\\', '"', '\\', '\\']) (val := "\"\\")
        (.escQuote (.escBackslash .nil)))
      (Or.inr (Or.inr ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "DataPropertyAssertion") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitWithSep
      (greedy_abbrevIRI (pfx := "") (loc := "d") (Or.inl rfl) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inr (Or.inl (Or.inl rfl)))))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (Or.inl rfl)
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitWithSep
      (greedy_abbrevIRI (pfx := "") (loc := "a") (Or.inl rfl) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inr (Or.inl (Or.inl rfl)))))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (Or.inl rfl)
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitWithSep
      (greedy_quotedStr (raw := ['1']) (val := "1")
        (.plain (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))))
          (by decide) (by decide) .nil))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (Or.inl rfl)
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitNoSep (greedy_caret2 _)
      (Or.inl ⟨'^', rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩) ?_
    refine Tokenizes.skipWS
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitNoSep
      (greedy_abbrevIRI (pfx := "xsd") (loc := "integer")
        (Or.inr (isPNPrefix_of_ascii (by decide))) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
      (Or.inr (Or.inr ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _) (Or.inr (Or.inl rfl)) Tokenizes.nil
  · refine DocumentP.mk
      (PrefixDeclsP.cons (by simp [IsStandardPrefixName]) rfl (PrefixDeclsP.nil (by simp)))
      (OptHeaderIRIsG.none ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩)
      (ManyP.nil (by simp))
      (AnnotationsP.nil (by simp))
      (ManyP.cons
        (AxiomItemG.dataAssertion (AnnotationsP.nil (by simp))
          (IRIP.abbrev (pfx := "") (loc := "d") (base := "http://e.org/#") rfl hirD)
          (IndividualG.named
            (IRIP.abbrev (pfx := "") (loc := "a") (base := "http://e.org/#") rfl hira))
          (LiteralG.plainLit (by simp) (fun _ h => by simp at h)))
        (ManyP.cons
          (AxiomItemG.dataAssertion (AnnotationsP.nil (by simp))
            (IRIP.abbrev (pfx := "") (loc := "d") (base := "http://e.org/#") rfl hirD)
            (IndividualG.named
              (IRIP.abbrev (pfx := "") (loc := "a") (base := "http://e.org/#") rfl hira))
            (LiteralG.typedLit
              (IRIP.abbrev (pfx := "xsd") (loc := "integer")
                (base := "http://www.w3.org/2001/XMLSchema#") rfl hirInt)))
          (ManyP.nil rfl)))

/-- Positive test: n-ary `ObjectIntersectionOf` (3 operands, right-folded), unqualified
    `ObjectMinCardinality`, and `DLSafeRule` (non-W3C SWRL extension). -/
theorem pos_nary_card_and_swrl :
    let doc : ParsedDocument :=
      { prefixes := ("", "http://e.org/#") :: standardPrefixes
        ontology :=
          [ .subClassOf
              (.intersection (.named "http://e.org/#A")
                (.intersection (.named "http://e.org/#B") (.named "http://e.org/#C")))
              (.objectMin 2 (.named "http://e.org/#p") (.named thing)) ]
        rules :=
          [{ body := [.classAtom (.named "http://e.org/#A") (.var "http://e.org/#x")]
             head := [.classAtom (.named "http://e.org/#B") (.var "http://e.org/#x")] }] }
    Denotes "doc:0"
      ("Prefix(:=<http://e.org/#>)Ontology(" ++
       "SubClassOf(ObjectIntersectionOf(:A :B :C)ObjectMinCardinality(2 :p))" ++
       "DLSafeRule(Body(ClassAtom(:A Variable(:x)))Head(ClassAtom(:B Variable(:x)))))")
      doc := by
  intro doc
  have hirBase : IsAbsoluteIRI "http://e.org/#".toList :=
    isAbsoluteIRI_http "//e.org/#".toList (isIRIChar_of_all (by decide))
  have hirA : IsAbsoluteIRI "http://e.org/#A".toList :=
    isAbsoluteIRI_http "//e.org/#A".toList (isIRIChar_of_all (by decide))
  have hirB : IsAbsoluteIRI "http://e.org/#B".toList :=
    isAbsoluteIRI_http "//e.org/#B".toList (isIRIChar_of_all (by decide))
  have hirC : IsAbsoluteIRI "http://e.org/#C".toList :=
    isAbsoluteIRI_http "//e.org/#C".toList (isIRIChar_of_all (by decide))
  have hirP : IsAbsoluteIRI "http://e.org/#p".toList :=
    isAbsoluteIRI_http "//e.org/#p".toList (isIRIChar_of_all (by decide))
  have hirX : IsAbsoluteIRI "http://e.org/#x".toList :=
    isAbsoluteIRI_http "//e.org/#x".toList (isIRIChar_of_all (by decide))
  refine ⟨[
    .keyword "Prefix", .lparen, .prefixName "", .eq, .fullIRI "http://e.org/#", .rparen,
    .keyword "Ontology", .lparen,
    .keyword "SubClassOf", .lparen,
      .keyword "ObjectIntersectionOf", .lparen, .abbrevIRI "" "A", .abbrevIRI "" "B",
        .abbrevIRI "" "C", .rparen,
      .keyword "ObjectMinCardinality", .lparen, .nat 2, .abbrevIRI "" "p", .rparen, .rparen,
    .keyword "DLSafeRule", .lparen,
      .keyword "Body", .lparen, .keyword "ClassAtom", .lparen, .abbrevIRI "" "A",
        .keyword "Variable", .lparen, .abbrevIRI "" "x", .rparen, .rparen, .rparen,
      .keyword "Head", .lparen, .keyword "ClassAtom", .lparen, .abbrevIRI "" "B",
        .keyword "Variable", .lparen, .abbrevIRI "" "x", .rparen, .rparen, .rparen, .rparen,
    .rparen], ?_, ?_⟩
  · have hstr1 :
        "Prefix(:=<http://e.org/#>)Ontology(" =
        concatStr ["Prefix", "(", "" ++ ":", "=", "<" ++ "http://e.org/#" ++ ">", ")",
          "Ontology", "("] := by decide
    have hstr2 :
        "SubClassOf(ObjectIntersectionOf(:A :B :C)ObjectMinCardinality(2 :p))" =
        concatStr ["SubClassOf", "(",
          "ObjectIntersectionOf", "(", "" ++ ":" ++ "A", " ", "" ++ ":" ++ "B", " ",
            "" ++ ":" ++ "C", ")",
          "ObjectMinCardinality", "(", "2", " ", "" ++ ":" ++ "p", ")", ")"] := by decide
    have hstr3 :
        "DLSafeRule(Body(ClassAtom(:A Variable(:x)))Head(ClassAtom(:B Variable(:x)))))" =
        concatStr ["DLSafeRule", "(",
          "Body", "(", "ClassAtom", "(", "" ++ ":" ++ "A", " ",
            "Variable", "(", "" ++ ":" ++ "x", ")", ")", ")",
          "Head", "(", "ClassAtom", "(", "" ++ ":" ++ "B", " ",
            "Variable", "(", "" ++ ":" ++ "x", ")", ")", ")", ")", ")"] := by decide
    rw [hstr1, hstr2, hstr3, String.toList_append, String.toList_append,
      toList_concatStr, toList_concatStr, toList_concatStr]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc, toList_lparen, toList_rparen, toList_eq, toList_sp, toList_wrap_iri,
      toList_prefix_tok, toList_abbrev_tok, toList_2, List.cons_append, List.nil_append]
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Prefix") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_prefixName (pfx := "") (Or.inl rfl) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inl rfl))))
      (Or.inr (Or.inr ⟨'=', rfl, Or.inl rfl⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_eq _) (Or.inl ⟨'=', rfl, Or.inl rfl⟩) ?_
    refine Tokenizes.emitNoSep (greedy_fullIRI (iri := "http://e.org/#") hirBase)
      (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Ontology") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "SubClassOf") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "ObjectIntersectionOf") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitWithSep
      (greedy_abbrevIRI (pfx := "") (loc := "A") (Or.inl rfl) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inr (Or.inl (Or.inl rfl)))))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (Or.inl rfl)
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitWithSep
      (greedy_abbrevIRI (pfx := "") (loc := "B") (Or.inl rfl) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inr (Or.inl (Or.inl rfl)))))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (Or.inl rfl)
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitNoSep
      (greedy_abbrevIRI (pfx := "") (loc := "C") (Or.inl rfl) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
      (Or.inr (Or.inr ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "ObjectMinCardinality") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitWithSep
      (greedy_nat (w := ['2']) (n := 2) ⟨⟨by decide, by decide⟩, by decide⟩ (by
        intro c hc; simp at hc; subst hc; exact fun hd => isAsciiDigit_ne_char hd (by decide) rfl))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (Or.inl rfl)
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitNoSep
      (greedy_abbrevIRI (pfx := "") (loc := "p") (Or.inl rfl) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
      (Or.inr (Or.inr ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "DLSafeRule") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Body") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "ClassAtom") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitWithSep
      (greedy_abbrevIRI (pfx := "") (loc := "A") (Or.inl rfl) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inr (Or.inl (Or.inl rfl)))))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (Or.inl rfl)
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Variable") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep
      (greedy_abbrevIRI (pfx := "") (loc := "x") (Or.inl rfl) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
      (Or.inr (Or.inr ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Head") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "ClassAtom") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitWithSep
      (greedy_abbrevIRI (pfx := "") (loc := "B") (Or.inl rfl) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inr (Or.inl (Or.inl rfl)))))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh
          exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hd)
      (Or.inl rfl)
      (greedy_sp1 (fun c hc => by
        simp at hc; subst hc; exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)))
      ?_
    refine Tokenizes.emitNoSep (greedy_keyword (k := "Variable") (by decide) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine Tokenizes.emitNoSep
      (greedy_abbrevIRI (pfx := "") (loc := "x") (Or.inl rfl) (isPNLocal_of_ascii (by decide)) (by
        intro c hc; simp at hc; subst hc
        exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
      (Or.inr (Or.inr ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _)
      (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine Tokenizes.emitNoSep (greedy_rparen _) (Or.inr (Or.inl rfl)) Tokenizes.nil
  · refine DocumentP.mk
      (PrefixDeclsP.cons (by simp [IsStandardPrefixName]) rfl (PrefixDeclsP.nil (by simp)))
      (OptHeaderIRIsG.none ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩)
      (ManyP.nil (by simp))
      (AnnotationsP.nil (by simp))
      (ManyP.cons
        (AxiomItemG.subClassOf (AnnotationsP.nil (by simp))
          (ClassExprG.intersection
            (ClassExprG.named
              (IRIP.abbrev (pfx := "") (loc := "A") (base := "http://e.org/#") rfl hirA))
            (ClassExprG.named
              (IRIP.abbrev (pfx := "") (loc := "B") (base := "http://e.org/#") rfl hirB))
            (ClassExprsG.cons
              (ClassExprG.named
                (IRIP.abbrev (pfx := "") (loc := "C") (base := "http://e.org/#") rfl hirC))
              (ClassExprsG.nil rfl)))
          (ClassExprG.objectMinUnqual
            (ObjPropG.named
              (IRIP.abbrev (pfx := "") (loc := "p") (base := "http://e.org/#") rfl hirP))))
        (ManyP.cons
          (AxiomItemG.dlSafeRule
            (SWRLRuleG.mk (AnnotationsP.nil (by simp))
              (ManyP.cons
                (SWRLAtomG.classAtom
                  (ClassExprG.named
                    (IRIP.abbrev (pfx := "") (loc := "A") (base := "http://e.org/#") rfl hirA))
                  (SWRLIArgG.var
                    (IRIP.abbrev (pfx := "") (loc := "x") (base := "http://e.org/#") rfl hirX)))
                (ManyP.nil rfl))
              (ManyP.cons
                (SWRLAtomG.classAtom
                  (ClassExprG.named
                    (IRIP.abbrev (pfx := "") (loc := "B") (base := "http://e.org/#") rfl hirB))
                  (SWRLIArgG.var
                    (IRIP.abbrev (pfx := "") (loc := "x") (base := "http://e.org/#") rfl hirX)))
                (ManyP.nil rfl))))
          (ManyP.nil rfl)))

/-! ### 5. Negative Tests (Violations of W3C §§2.2–2.4, §3.7, §10.1, §13.2) -/

/-- Helper: if `Tokenizes cs ts` and we know `cs` starts with a known greedy prefix,
    we can step past it cleanly in negative proofs. -/
private theorem tokenizes_step_noSep {cs w rest : List Char} {t : Terminal} {ts : List Terminal}
    (hg : GreedyMatch cs (.tok t) w rest)
    (hsep : EndsWithDelimiter w ∨ rest = [] ∨ StartsWithDelimiter rest)
    (ht : Tokenizes cs ts) : ∃ ts', ts = t :: ts' ∧ Tokenizes rest ts' := by
  cases ht with
  | nil =>
    have ⟨hw, _⟩ := List.append_eq_nil_iff.mp hg.1.symm
    exact (matchItem_nonempty hg.2.1 hw).elim
  | skipWS hg' _ | skipComment hg' _ =>
    obtain ⟨hi, _, _⟩ := greedyMatch_unique hg hg'; cases hi
  | emitNoSep hg' _ ht' =>
    obtain ⟨hi, _, rfl⟩ := greedyMatch_unique hg hg'
    injection hi with hteq; subst hteq
    exact ⟨_, rfl, ht'⟩
  | emitWithSep hg' hne hnn hns _ _ _ =>
    obtain ⟨_, rfl, rfl⟩ := greedyMatch_unique hg hg'
    rcases hsep with h | h | h
    · exact (hne h).elim
    · exact (hnn h).elim
    · exact (hns h).elim

private theorem tokenizes_step_withSep {cs w rest wSep rest' : List Char}
    {t : Terminal} {sep : LexItem} {ts : List Terminal}
    (hg : GreedyMatch cs (.tok t) w rest)
    (hne : ¬ EndsWithDelimiter w) (hnn : rest ≠ []) (hns : ¬ StartsWithDelimiter rest)
    (hgs : GreedyMatch rest sep wSep rest')
    (ht : Tokenizes cs ts) : ∃ ts', ts = t :: ts' ∧ Tokenizes rest' ts' := by
  cases ht with
  | nil =>
    have ⟨hw, _⟩ := List.append_eq_nil_iff.mp hg.1.symm
    exact (matchItem_nonempty hg.2.1 hw).elim
  | skipWS hg' _ | skipComment hg' _ =>
    obtain ⟨hi, _, _⟩ := greedyMatch_unique hg hg'; cases hi
  | emitNoSep hg' hsep _ =>
    obtain ⟨_, rfl, rfl⟩ := greedyMatch_unique hg hg'
    rcases hsep with h | h | h
    · exact (hne h).elim
    · exact (hnn h).elim
    · exact (hns h).elim
  | emitWithSep hg' _ _ _ _ hgs' ht' =>
    obtain ⟨hi, _, rfl⟩ := greedyMatch_unique hg hg'
    injection hi with hteq; subst hteq
    obtain ⟨_, _, rfl⟩ := greedyMatch_unique hgs hgs'
    exact ⟨_, rfl, ht'⟩

private theorem greedy_ws_head_isWS {c : Char} {rest w rest' : List Char}
    (h : GreedyMatch (c :: rest) .ws w rest') : IsWS c := by
  obtain ⟨heq, ⟨hne, hws⟩, _⟩ := h
  cases w with
  | nil => exact (hne rfl).elim
  | cons c0 _ =>
    have hc : c0 = c := (List.cons.inj heq).1.symm; subst hc
    exact hws c0 (List.mem_cons_self ..)

private theorem tokenizes_cons_exists {c : Char} {rest : List Char} {ts : List Terminal}
    (ht : Tokenizes (c :: rest) ts) :
    ∃ item w rest', c :: rest = w ++ rest' ∧ MatchItem item w := by
  cases ht with
  | skipWS hg _ | skipComment hg _ | emitNoSep hg _ _ | emitWithSep hg _ _ _ _ _ _ =>
    exact ⟨_, _, _, hg.1, hg.2.1⟩

private theorem prefixDeclsP_of_ne {pm ts rem pm'} (h : PrefixDeclsP pm ts rem pm')
    (hne : ts.head? ≠ some (.keyword "Prefix")) : rem = ts ∧ pm' = pm := by
  cases h with
  | nil _ => exact ⟨rfl, rfl⟩
  | cons _ _ _ => exact (hne rfl).elim

private theorem prefixDeclsP_cons_inv {pm pfx iri rest rem pm'}
    (h : PrefixDeclsP pm
      (.keyword "Prefix" :: .lparen :: .prefixName pfx :: .eq :: .fullIRI iri :: .rparen :: rest)
      rem pm') :
    ¬ IsStandardPrefixName pfx ∧ pm.lookup pfx = none ∧
      PrefixDeclsP ((pfx, iri) :: pm) rest rem pm' := by
  refine by_eq (P := fun t => PrefixDeclsP pm t rem pm') h fun ts' hts h' => ?_
  cases h' with
  | nil hne => subst hts; exact (hne rfl).elim
  | cons hns hnone hrest =>
    injection hts with _ h1
    injection h1 with _ h2
    injection h2 with hp h3
    injection hp with hp'; subst hp'
    injection h3 with _ h4
    injection h4 with hi h5
    injection hi with hi'; subst hi'
    injection h5 with _ h6; subst h6
    exact ⟨hns, hnone, hrest⟩

private theorem annotationsP_of_ne {docId pm ts rem} (h : AnnotationsP docId pm ts rem)
    (hne : ts.head? ≠ some (.keyword "Annotation")) : rem = ts := by
  cases h with
  | nil _ => rfl
  | cons ha _ => cases ha; exact (hne rfl).elim

private theorem manyP_imports_of_ne {pm ts rem imps}
    (h : ManyP (ImportP pm) (fun ts => ts.head? ≠ some (.keyword "Import")) ts rem imps)
    (hne : ts.head? ≠ some (.keyword "Import")) : rem = ts ∧ imps = [] := by
  cases h with
  | nil _ => exact ⟨rfl, rfl⟩
  | cons hi _ => cases hi; exact (hne rfl).elim

private theorem optHeaderIRIsP_of_notIRI {pm ts rem hdr}
    (h : OptHeaderIRIsP pm ts rem hdr) (hn : NotIRIStart ts) : rem = ts ∧ hdr = (none, none) := by
  cases h with
  | none _ => exact ⟨rfl, rfl⟩
  | ontOnly hi _ | ontAndVer hi _ => exact (iriP_not_notIRIStart hi hn).elim

private theorem doc_kw_body_axioms {docId k rest doc}
    (hd : DocumentP docId (.keyword "Ontology" :: .lparen :: .keyword k :: rest) doc)
    (hkImp : k ≠ "Import") (hkAnn : k ≠ "Annotation") :
    ∃ items, ManyP (AxiomItemP docId standardPrefixes) (fun ts => ts.head? = some .rparen)
      (.keyword k :: rest) [.rparen] items := by
  cases hd with
  | mk hp hh hi ha hx =>
    obtain ⟨hrem, rfl⟩ := prefixDeclsP_of_ne hp (by simp)
    injection hrem with _ h1
    injection h1 with _ h2; subst h2
    obtain ⟨rfl, _⟩ := optHeaderIRIsP_of_notIRI hh
      ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
    obtain ⟨rfl, _⟩ := manyP_imports_of_ne hi (by simp [hkImp])
    obtain rfl := annotationsP_of_ne ha (by simp [hkAnn])
    exact ⟨_, hx⟩

private theorem axiomItemP_not_import {docId pm rest rem it}
    (h : AxiomItemP docId pm (.keyword "Import" :: rest) rem it) : False := by
  refine by_eq (P := fun t => AxiomItemP docId pm t rem it) h fun ts' hts h' => ?_
  cases h' with
  | dlSafeRule hr => cases hr; injection hts with hk _; simp at hk
  | _ => injection hts with hk _; simp at hk

private theorem axiomItemP_subClassOf_inv {docId pm rest rem it}
    (h : AxiomItemP docId pm (.keyword "SubClassOf" :: .lparen :: rest) rem it) :
    ∃ ts1 ts2 c1 c2, AnnotationsP docId pm rest ts1 ∧
      ClassExprP docId pm ts1 ts2 c1 ∧ ClassExprP docId pm ts2 (.rparen :: rem) c2 := by
  refine by_eq (P := fun t => AxiomItemP docId pm t rem it) h fun ts' hts h' => ?_
  cases h' with
  | subClassOf ha hc1 hc2 => elim_kw hts; exact ⟨_, _, _, _, ha, hc1, hc2⟩
  | dlSafeRule hr => cases hr; elim_kw hts
  | _ => elim_kw hts

private theorem axiomItemP_equivClasses_inv {docId pm rest rem it}
    (h : AxiomItemP docId pm (.keyword "EquivalentClasses" :: .lparen :: rest) rem it) :
    ∃ ts1 ts2 c1, AnnotationsP docId pm rest ts1 ∧ ClassExprP docId pm ts1 ts2 c1 := by
  refine by_eq (P := fun t => AxiomItemP docId pm t rem it) h fun ts' hts h' => ?_
  cases h' with
  | equivalentClasses ha hc1 _ _ => elim_kw hts; exact ⟨_, _, _, ha, hc1⟩
  | dlSafeRule hr => cases hr; elim_kw hts
  | _ => elim_kw hts

private theorem classExprP_intersection_inv {docId pm rest rem c}
    (h : ClassExprP docId pm (.keyword "ObjectIntersectionOf" :: .lparen :: rest) rem c) :
    ∃ ts1 ts2 c1 c2, ClassExprP docId pm rest ts1 c1 ∧ ClassExprP docId pm ts1 ts2 c2 := by
  refine by_eq (P := fun t => ClassExprP docId pm t rem c) h fun ts' hts h' => ?_
  cases h' with
  | named hi => subst hts; exact (iriP_det.not_keyword hi).elim
  | intersection hc1 hc2 _ => elim_kw hts; exact ⟨_, _, _, _, hc1, hc2⟩
  | _ => elim_kw hts

private theorem classExprP_fullIRI_inv {docId pm iri rest rem c}
    (h : ClassExprP docId pm (.fullIRI iri :: rest) rem c) : rem = rest := by
  refine by_eq (P := fun t => ClassExprP docId pm t rem c) h fun ts' hts h' => ?_
  cases h' with
  | named hi =>
    cases hi with
    | full => injection hts with _ h; exact h.symm
    | «abbrev» _ _ => cases hts
  | _ => cases hts

local macro "step_tok" ht:ident "," hg:term "," hsep:term : tactic =>
  `(tactic| (
    obtain ⟨_ts, _heq, _ht⟩ := tokenizes_step_noSep $hg $hsep $ht
    clear $ht
    subst _heq
    have $ht := _ht
    clear _ht))

/-- Negative test (W3C §2.2 printed example): `"abc"@ en` must be rejected because
    `@` followed by space does not match `languageTag`. -/
theorem neg_w3c_langtag_space :
    ¬ ∃ doc, Denotes "doc:0" "Ontology(DataPropertyAssertion(<urn:p><urn:a>\"x\"@ en))" doc := by
  rintro ⟨doc, ts, ht, _⟩
  have hstr : "Ontology(DataPropertyAssertion(<urn:p><urn:a>\"x\"@ en))" =
      concatStr ["Ontology", "(", "DataPropertyAssertion", "(",
        "<" ++ "urn:p" ++ ">", "<" ++ "urn:a" ++ ">", "\"" ++ "x" ++ "\"", "@", " ", "en", ")",
        ")"] := by decide
  rw [hstr, toList_concatStr] at ht
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    toList_lparen, toList_rparen, toList_sp, toList_at, toList_wrap_iri, toList_quoted_tok,
    toList_x, List.cons_append, List.nil_append] at ht
  step_tok ht,
    (greedy_keyword (k := "Ontology") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_keyword (k := "DataPropertyAssertion") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_fullIRI (iri := "urn:p") (isAbsoluteIRI_urn "p".toList (isIRIChar_of_all (by decide)))),
    (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  step_tok ht,
    (greedy_fullIRI (iri := "urn:a") (isAbsoluteIRI_urn "a".toList (isIRIChar_of_all (by decide)))),
    (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  step_tok ht,
    (greedy_quotedStr (raw := ['x']) (val := "x")
      (.plain (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))))
        (by decide) (by decide) .nil)),
    (Or.inr (Or.inr ⟨'@', rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩))
  obtain ⟨item, w, rest', heq, hm⟩ := tokenizes_cons_exists ht
  cases w with
  | nil => exact (matchItem_nonempty hm rfl).elim
  | cons c0 w0 =>
    have hc : c0 = '@' := (List.cons.inj heq).1.symm; subst hc
    rcases matchItem_head_info hm with ⟨rfl, hw⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
      ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨_, rfl, ha, _⟩ | ⟨_, rfl, hd⟩ | ⟨_, rfl, hc⟩ |
      ⟨_, rfl, hcb, _⟩ | ⟨_, _, rfl, hcb, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩ | ⟨tag, rfl, _⟩
    · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw).elim
    all_goals try cases hc
    · exact (isAsciiAlpha_ne_char ha (by decide) (by decide) rfl).elim
    · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.2.2.2.2.2 rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.2.2.2.2.2 rfl).elim
    · obtain ⟨hw', hbt⟩ := hm
      have htl : tag.toList = w0 := (List.cons.inj hw').2.symm
      cases htag : tag.toList with
      | nil =>
        obtain ⟨lang, sc, rg, vr, ex, pv, hL, _, _, _, _, _, hje⟩ := hbt
        rw [htag] at hje
        have hjn : ∀ {a : Char} {as : List Char} {rest : List (List Char)},
            JoinHyphen ((a :: as) :: rest) ≠ [] := by
          intro a as rest h; cases rest <;> simp [JoinHyphen] at h
        rcases hL with ⟨pri, ext, rfl, hpri, _⟩ | ⟨pri, rfl, hpri⟩
        · cases hpri0 : pri with
          | nil => have := hpri.1; simp [hpri0] at this
          | cons a as =>
            simp only [hpri0, List.cons_append] at hje
            exact hjn hje.symm
        · cases hpri0 : pri with
          | nil => have := hpri.1; simp [hpri0] at this
          | cons a as =>
            simp only [hpri0, List.cons_append] at hje
            exact hjn hje.symm
      | cons t0 ts0 =>
        rw [htag] at htl; subst htl
        have hsp : t0 = ' ' := (List.cons.inj (List.cons.inj heq).2).1.symm
        subst hsp
        have hch := isBCP47_chars hbt ' ' (by rw [htag]; exact List.mem_cons_self ..)
        rcases hch with (ha | hd) | hdash
        · exact isAsciiAlpha_ne_char ha (by decide) (by decide) rfl
        · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
        · cases hdash

/-- Negative test (W3C §2.2 printed example): `10abc` must be rejected because `10` is not
    separated from `abc` by whitespace, comment, or delimiter. -/
theorem neg_w3c_10abc :
    ¬ ∃ doc, Denotes "doc:0"
      "Ontology(SubClassOf(<urn:A>ObjectMinCardinality(10abc<urn:p>)))" doc := by
  rintro ⟨doc, ts, ht, _⟩
  have hstr : "Ontology(SubClassOf(<urn:A>ObjectMinCardinality(10abc<urn:p>)))" =
      concatStr ["Ontology", "(", "SubClassOf", "(", "<" ++ "urn:A" ++ ">",
        "ObjectMinCardinality", "(", "10", "a", "bc<urn:p>)))"] := by decide
  rw [hstr, toList_concatStr] at ht
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    toList_lparen, toList_wrap_iri, toList_10, toList_a,
    List.cons_append, List.nil_append] at ht
  step_tok ht,
    (greedy_keyword (k := "Ontology") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_keyword (k := "SubClassOf") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_fullIRI (iri := "urn:A") (isAbsoluteIRI_urn "A".toList (isIRIChar_of_all (by decide)))),
    (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  step_tok ht,
    (greedy_keyword (k := "ObjectMinCardinality") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  have hg10 : GreedyMatch ('1' :: '0' :: 'a' :: "bc<urn:p>)))".toList) (.tok (.nat 10))
      ['1', '0'] ('a' :: "bc<urn:p>)))".toList) :=
    greedy_nat (w := ['1', '0']) (n := 10)
      ⟨⟨by decide, by decide⟩, 0, ⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩
      (fun c hc => by simp at hc; subst hc; exact fun hd => isAsciiDigit_ne_char hd (by decide) rfl)
  cases ht with
  | skipWS hg' _ | skipComment hg' _ =>
    obtain ⟨hi, _, _⟩ := greedyMatch_unique hg10 hg'; cases hi
  | emitNoSep hg' hsep _ =>
    obtain ⟨_, rfl, rfl⟩ := greedyMatch_unique hg10 hg'
    rcases hsep with ⟨c, hl, hd⟩ | hnil | ⟨c, hh, hd⟩
    · simp at hl; subst hl
      exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hd
    · cases hnil
    · simp at hh; subst hh
      exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hd
  | emitWithSep hg' _ _ _ hsep hgs _ =>
    obtain ⟨_, _, rfl⟩ := greedyMatch_unique hg10 hg'
    rcases hsep with rfl | rfl
    · exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)
        (greedy_ws_head_isWS hgs)
    · obtain ⟨heq, ⟨_, hb, _⟩, _⟩ := hgs
      rw [hb] at heq; exact absurd (List.cons.inj heq).1 (by decide)

/-- Negative test (W3C §2.2 Step 6): adjacent quoted strings `"a""b"` with no separator. -/
theorem neg_adjacent_strings :
    ¬ ∃ doc, Denotes "doc:0" "Ontology(DataPropertyRange(<urn:p>DataOneOf(\"a\"\"b\")))" doc := by
  rintro ⟨doc, ts, ht, _⟩
  have hstr : "Ontology(DataPropertyRange(<urn:p>DataOneOf(\"a\"\"b\")))" =
      concatStr ["Ontology", "(", "DataPropertyRange", "(", "<" ++ "urn:p" ++ ">",
        "DataOneOf", "(", "\"" ++ "a" ++ "\"", "\"", "b\")))"] := by decide
  rw [hstr, toList_concatStr] at ht
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    toList_lparen, toList_quote, toList_wrap_iri, toList_quoted_tok, toList_a,
    List.cons_append, List.nil_append] at ht
  step_tok ht,
    (greedy_keyword (k := "Ontology") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_keyword (k := "DataPropertyRange") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_fullIRI (iri := "urn:p") (isAbsoluteIRI_urn "p".toList (isIRIChar_of_all (by decide)))),
    (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  step_tok ht,
    (greedy_keyword (k := "DataOneOf") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  have hga : GreedyMatch ('"' :: 'a' :: '"' :: '"' :: "b\")))".toList) (.tok (.quotedStr "a"))
      ['"', 'a', '"'] ('"' :: "b\")))".toList) :=
    greedy_quotedStr (raw := ['a']) (val := "a")
      (.plain (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))))
        (by decide) (by decide) .nil)
  cases ht with
  | skipWS hg' _ | skipComment hg' _ =>
    obtain ⟨hi, _, _⟩ := greedyMatch_unique hga hg'; cases hi
  | emitNoSep hg' hsep _ =>
    obtain ⟨_, rfl, rfl⟩ := greedyMatch_unique hga hg'
    rcases hsep with ⟨c, hl, hd⟩ | hnil | ⟨c, hh, hd⟩
    · simp at hl; subst hl
      exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hd
    · cases hnil
    · simp at hh; subst hh
      exact notDelim_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hd
  | emitWithSep hg' _ _ _ hsep hgs _ =>
    obtain ⟨_, _, rfl⟩ := greedyMatch_unique hga hg'
    rcases hsep with rfl | rfl
    · exact not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)
        (greedy_ws_head_isWS hgs)
    · obtain ⟨heq, ⟨_, hb, _⟩, _⟩ := hgs
      rw [hb] at heq; exact absurd (List.cons.inj heq).1 (by decide)

/-- Negative test (W3C §2.3): invalid string escape `"\a"` (only `\"` and `\\` allowed). -/
theorem neg_invalid_string_escape :
    ¬ ∃ doc, Denotes "doc:0" "Ontology(DataPropertyAssertion(<urn:p><urn:a>\"\\a\"))" doc := by
  rintro ⟨doc, ts, ht, _⟩
  have hstr : "Ontology(DataPropertyAssertion(<urn:p><urn:a>\"\\a\"))" =
      concatStr ["Ontology", "(", "DataPropertyAssertion", "(",
        "<" ++ "urn:p" ++ ">", "<" ++ "urn:a" ++ ">", "\"", "\\", "a", "\"", ")", ")"] := by decide
  rw [hstr, toList_concatStr] at ht
  have hbs : "\\".toList = ['\\'] := by decide
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    toList_lparen, toList_rparen, toList_quote, hbs, toList_a, toList_wrap_iri,
    List.cons_append, List.nil_append] at ht
  step_tok ht,
    (greedy_keyword (k := "Ontology") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_keyword (k := "DataPropertyAssertion") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_fullIRI (iri := "urn:p") (isAbsoluteIRI_urn "p".toList (isIRIChar_of_all (by decide)))),
    (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  step_tok ht,
    (greedy_fullIRI (iri := "urn:a") (isAbsoluteIRI_urn "a".toList (isIRIChar_of_all (by decide)))),
    (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  obtain ⟨item, w, rest', heq, hm⟩ := tokenizes_cons_exists ht
  cases w with
  | nil => exact (matchItem_nonempty hm rfl).elim
  | cons c0 w0 =>
    have hc : c0 = '"' := (List.cons.inj heq).1.symm; subst hc
    rcases matchItem_head_info hm with ⟨rfl, hw⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
      ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨_, rfl, ha, _⟩ | ⟨_, rfl, hd⟩ | ⟨_, rfl, hc⟩ |
      ⟨_, rfl, hcb, _⟩ | ⟨_, _, rfl, hcb, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨val, rfl, _⟩ | ⟨_, rfl, hc⟩
    · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw).elim
    all_goals try cases hc
    · exact (isAsciiAlpha_ne_char ha (by decide) (by decide) rfl).elim
    · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.2.2.2.2.1 rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.2.2.2.2.1 rfl).elim
    · obtain ⟨raw, hraw, hqb⟩ := hm
      rw [hraw] at heq
      have htl := (List.cons.inj heq).2
      generalize val.toList = vl at hqb
      cases hqb with
      | nil => exact absurd (List.cons.inj htl).1 (by decide)
      | plain _ _ hbs _ => exact hbs (List.cons.inj htl).1.symm
      | escQuote _ => exact absurd (List.cons.inj (List.cons.inj htl).2).1 (by decide)
      | escBackslash _ => exact absurd (List.cons.inj (List.cons.inj htl).2).1 (by decide)

/-- Negative test (W3C §2.4): relative IRI `<foo>` is rejected. -/
theorem neg_relative_iri :
    ¬ ∃ doc, Denotes "doc:0" "Ontology(<foo>)" doc := by
  rintro ⟨doc, ts, ht, _⟩
  have hstr : "Ontology(<foo>)" = concatStr ["Ontology", "(", "<", "foo>)"] := by decide
  rw [hstr, toList_concatStr] at ht
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    toList_lparen, toList_lt, List.cons_append, List.nil_append] at ht
  step_tok ht,
    (greedy_keyword (k := "Ontology") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  obtain ⟨item, w, rest', heq, hm⟩ := tokenizes_cons_exists ht
  cases w with
  | nil => exact (matchItem_nonempty hm rfl).elim
  | cons c0 w0 =>
    have hc : c0 = '<' := (List.cons.inj heq).1.symm; subst hc
    rcases matchItem_head_info hm with ⟨rfl, hw⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
      ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨_, rfl, ha, _⟩ | ⟨_, rfl, hd⟩ | ⟨iri, rfl, _⟩ |
      ⟨_, rfl, hcb, _⟩ | ⟨_, _, rfl, hcb, _, _⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩ | ⟨_, rfl, hc⟩
    · exact (not_isWS_of_ne (by decide) (by decide) (by decide) (by decide) hw).elim
    all_goals try cases hc
    · exact (isAsciiAlpha_ne_char ha (by decide) (by decide) rfl).elim
    · exact (isAsciiDigit_ne_char hd (by decide) rfl).elim
    · obtain ⟨hw', habs⟩ := hm
      rw [hw'] at heq
      have htail : "foo>)".toList = iri.toList ++ '>' :: rest' := by
        have := (List.cons.inj heq).2
        simpa [List.append_assoc] using this
      have hcol : ':' ∈ iri.toList := by
        obtain ⟨c1, sr, tl, heq', _, _, _⟩ := habs
        rw [heq']; simp
      have hcol' : ':' ∈ "foo>)".toList := by
        rw [htail]; exact List.mem_append_left _ hcol
      have hno : ':' ∉ "foo>)".toList := by decide
      exact hno hcol'
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.2.2.2.1 rfl).elim
    · rcases hcb with hc | hb
      · cases hc
      · exact ((isPNCharsBase_ne_punct hb).2.2.2.2.2.1 rfl).elim

/-- Negative test (W3C §3.7): declaring a standard Table 2 prefix (`Prefix(owl:=...)`) is
    forbidden. -/
theorem neg_redeclare_standard_prefix :
    ¬ ∃ doc, Denotes "doc:0" "Prefix(owl:=<http://e.org/>)Ontology()" doc := by
  rintro ⟨doc, ts, ht, hd⟩
  have hstr : "Prefix(owl:=<http://e.org/>)Ontology()" =
      concatStr ["Prefix", "(", "owl" ++ ":", "=", "<" ++ "http://e.org/" ++ ">", ")",
        "Ontology", "(", ")"] := by decide
  rw [hstr, toList_concatStr] at ht
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    toList_lparen, toList_rparen, toList_eq, toList_wrap_iri, toList_prefix_tok,
    List.cons_append, List.nil_append] at ht
  have hir : IsAbsoluteIRI "http://e.org/".toList :=
    isAbsoluteIRI_http "//e.org/".toList (isIRIChar_of_all (by decide))
  step_tok ht,
    (greedy_keyword (k := "Prefix") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_prefixName (pfx := "owl") (Or.inr (isPNPrefix_of_ascii (by decide))) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inl rfl)))),
    (Or.inr (Or.inr ⟨'=', rfl, Or.inl rfl⟩))
  step_tok ht, (greedy_eq _), (Or.inl ⟨'=', rfl, Or.inl rfl⟩)
  step_tok ht, (greedy_fullIRI (iri := "http://e.org/") hir),
    (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  step_tok ht, (greedy_rparen _), (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
  cases hd with
  | mk hp _ _ _ _ =>
    obtain ⟨hns, _, _⟩ := prefixDeclsP_cons_inv hp
    exact hns (Or.inr (Or.inr (Or.inr rfl)))

/-- Negative test (W3C §3.7): duplicate prefix declaration (`Prefix(a:=...) Prefix(a:=...)`)
    is forbidden. -/
theorem neg_duplicate_prefix :
    ¬ ∃ doc, Denotes "doc:0"
      "Prefix(a:=<urn:1>)Prefix(a:=<urn:2>)Ontology()" doc := by
  rintro ⟨doc, ts, ht, hd⟩
  have hstr : "Prefix(a:=<urn:1>)Prefix(a:=<urn:2>)Ontology()" =
      concatStr ["Prefix", "(", "a" ++ ":", "=", "<" ++ "urn:1" ++ ">", ")",
        "Prefix", "(", "a" ++ ":", "=", "<" ++ "urn:2" ++ ">", ")",
        "Ontology", "(", ")"] := by decide
  rw [hstr, toList_concatStr] at ht
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    toList_lparen, toList_rparen, toList_eq, toList_wrap_iri, toList_prefix_tok,
    List.cons_append, List.nil_append] at ht
  have hir1 : IsAbsoluteIRI "urn:1".toList :=
    isAbsoluteIRI_urn "1".toList (isIRIChar_of_all (by decide))
  have hir2 : IsAbsoluteIRI "urn:2".toList :=
    isAbsoluteIRI_urn "2".toList (isIRIChar_of_all (by decide))
  step_tok ht,
    (greedy_keyword (k := "Prefix") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_prefixName (pfx := "a") (Or.inr (isPNPrefix_of_ascii (by decide))) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inl rfl)))),
    (Or.inr (Or.inr ⟨'=', rfl, Or.inl rfl⟩))
  step_tok ht, (greedy_eq _), (Or.inl ⟨'=', rfl, Or.inl rfl⟩)
  step_tok ht, (greedy_fullIRI (iri := "urn:1") hir1),
    (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  step_tok ht, (greedy_rparen _), (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
  step_tok ht,
    (greedy_keyword (k := "Prefix") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_prefixName (pfx := "a") (Or.inr (isPNPrefix_of_ascii (by decide))) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inl rfl)))),
    (Or.inr (Or.inr ⟨'=', rfl, Or.inl rfl⟩))
  step_tok ht, (greedy_eq _), (Or.inl ⟨'=', rfl, Or.inl rfl⟩)
  step_tok ht, (greedy_fullIRI (iri := "urn:2") hir2),
    (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  step_tok ht, (greedy_rparen _), (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
  cases hd with
  | mk hp _ _ _ _ =>
    obtain ⟨_, _, hp2⟩ := prefixDeclsP_cons_inv hp
    obtain ⟨_, hnone, _⟩ := prefixDeclsP_cons_inv hp2
    simp at hnone

/-- Negative test (W3C §3.7 / §13.1): `Import(...)` after an axiom violates the fixed
    `Ontology` section order. -/
theorem neg_interleaved_import :
    ¬ ∃ doc, Denotes "doc:0"
      "Ontology(SubClassOf(<urn:A><urn:B>)Import(<urn:i>))" doc := by
  rintro ⟨doc, ts, ht, hd⟩
  have hstr : "Ontology(SubClassOf(<urn:A><urn:B>)Import(<urn:i>))" =
      concatStr ["Ontology", "(", "SubClassOf", "(", "<" ++ "urn:A" ++ ">", "<" ++ "urn:B" ++ ">",
        ")", "Import", "(", "<" ++ "urn:i" ++ ">", ")", ")"] := by decide
  rw [hstr, toList_concatStr] at ht
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    toList_lparen, toList_rparen, toList_wrap_iri, List.cons_append, List.nil_append] at ht
  step_tok ht,
    (greedy_keyword (k := "Ontology") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_keyword (k := "SubClassOf") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_fullIRI (iri := "urn:A") (isAbsoluteIRI_urn "A".toList (isIRIChar_of_all (by decide)))),
    (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  step_tok ht,
    (greedy_fullIRI (iri := "urn:B") (isAbsoluteIRI_urn "B".toList (isIRIChar_of_all (by decide)))),
    (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  step_tok ht, (greedy_rparen _), (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
  step_tok ht,
    (greedy_keyword (k := "Import") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  obtain ⟨_, hx⟩ := doc_kw_body_axioms hd (by decide) (by decide)
  cases hx with
  | cons hax hx2 =>
    obtain ⟨_, _, _, _, ha0, hc1, hc2⟩ := axiomItemP_subClassOf_inv hax
    obtain rfl := annotationsP_of_ne ha0 (by simp)
    obtain rfl := classExprP_fullIRI_inv hc1
    have hrem := classExprP_fullIRI_inv hc2
    injection hrem with _ hrem'; subst hrem'
    cases hx2 with
    | cons hax2 _ => exact axiomItemP_not_import hax2

/-- Negative test (W3C §10.1): empty `Annotation()` is invalid. -/
theorem neg_empty_annotation :
    ¬ ∃ doc, Denotes "doc:0" "Ontology(Annotation())" doc := by
  rintro ⟨doc, ts, ht, hd⟩
  have hstr : "Ontology(Annotation())" =
      concatStr ["Ontology", "(", "Annotation", "(", ")", ")"] := by decide
  rw [hstr, toList_concatStr] at ht
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    toList_lparen, toList_rparen, List.cons_append, List.nil_append] at ht
  step_tok ht,
    (greedy_keyword (k := "Ontology") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_keyword (k := "Annotation") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht, (greedy_rparen _), (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
  step_tok ht, (greedy_rparen _), (Or.inr (Or.inl rfl))
  cases hd with
  | mk hp hh hi ha _ =>
    obtain ⟨hrem, rfl⟩ := prefixDeclsP_of_ne hp (by simp)
    injection hrem with _ h1
    injection h1 with _ h2; subst h2
    obtain ⟨rfl, _⟩ := optHeaderIRIsP_of_notIRI hh
      ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
    obtain ⟨rfl, _⟩ := manyP_imports_of_ne hi (by simp)
    cases ha with
    | nil hne => exact hne rfl
    | cons ha1 _ =>
      cases ha1 with
      | mk ha0 hi0 _ =>
        obtain rfl := annotationsP_of_ne ha0 (by simp)
        exact iriP_det.not_rparen hi0 rfl

/-- Negative test (W3C §13.2): 0-ary `EquivalentClasses()` violates arity ≥ 2. -/
theorem neg_zero_arity_equiv_classes :
    ¬ ∃ doc, Denotes "doc:0" "Ontology(EquivalentClasses())" doc := by
  rintro ⟨doc, ts, ht, hd⟩
  have hstr : "Ontology(EquivalentClasses())" =
      concatStr ["Ontology", "(", "EquivalentClasses", "(", ")", ")"] := by decide
  rw [hstr, toList_concatStr] at ht
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    toList_lparen, toList_rparen, List.cons_append, List.nil_append] at ht
  step_tok ht,
    (greedy_keyword (k := "Ontology") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_keyword (k := "EquivalentClasses") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht, (greedy_rparen _), (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
  step_tok ht, (greedy_rparen _), (Or.inr (Or.inl rfl))
  obtain ⟨_, hx⟩ := doc_kw_body_axioms hd (by decide) (by decide)
  cases hx with
  | cons hax _ =>
    obtain ⟨_, _, _, ha0, hc1⟩ := axiomItemP_equivClasses_inv hax
    obtain rfl := annotationsP_of_ne ha0 (by simp)
    exact classExprG_not_head_rparen iriP_det hc1 rfl

/-- Negative test (W3C §13.2): 1-ary `ObjectIntersectionOf(<urn:A>)` violates arity ≥ 2. -/
theorem neg_unary_object_intersection :
    ¬ ∃ doc, Denotes "doc:0"
      "Ontology(SubClassOf(ObjectIntersectionOf(<urn:A>)<urn:B>))" doc := by
  rintro ⟨doc, ts, ht, hd⟩
  have hstr : "Ontology(SubClassOf(ObjectIntersectionOf(<urn:A>)<urn:B>))" =
      concatStr ["Ontology", "(", "SubClassOf", "(", "ObjectIntersectionOf", "(",
        "<" ++ "urn:A" ++ ">", ")", "<" ++ "urn:B" ++ ">", ")", ")"] := by decide
  rw [hstr, toList_concatStr] at ht
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    toList_lparen, toList_rparen, toList_wrap_iri, List.cons_append, List.nil_append] at ht
  step_tok ht,
    (greedy_keyword (k := "Ontology") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_keyword (k := "SubClassOf") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_keyword (k := "ObjectIntersectionOf") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht,
    (greedy_fullIRI (iri := "urn:A") (isAbsoluteIRI_urn "A".toList (isIRIChar_of_all (by decide)))),
    (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  step_tok ht, (greedy_rparen _), (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
  obtain ⟨_, hx⟩ := doc_kw_body_axioms hd (by decide) (by decide)
  cases hx with
  | cons hax _ =>
    obtain ⟨_, _, _, _, ha0, hc1, _⟩ := axiomItemP_subClassOf_inv hax
    obtain rfl := annotationsP_of_ne ha0 (by simp)
    obtain ⟨_, _, _, _, ha1, ha2⟩ := classExprP_intersection_inv hc1
    obtain rfl := classExprP_fullIRI_inv ha1
    exact classExprG_not_head_rparen iriP_det ha2 rfl

/-- Negative test: trailing tokens after `Ontology()` are rejected. -/
theorem neg_trailing_tokens :
    ¬ ∃ doc, Denotes "doc:0" "Ontology()Ontology()" doc := by
  rintro ⟨doc, ts, ht, hd⟩
  have hstr : "Ontology()Ontology()" =
      concatStr ["Ontology", "(", ")", "Ontology", "(", ")"] := by decide
  rw [hstr, toList_concatStr] at ht
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    toList_lparen, toList_rparen, List.cons_append, List.nil_append] at ht
  step_tok ht,
    (greedy_keyword (k := "Ontology") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  step_tok ht, (greedy_lparen _), (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  step_tok ht, (greedy_rparen _), (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
  step_tok ht,
    (greedy_keyword (k := "Ontology") (by decide) (by
      intro c hc; simp at hc; subst hc
      exact not_pn_or_colon_of_delim (Or.inl (Or.inr (Or.inl rfl))))),
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  cases hd with
  | mk hp hh hi ha hx =>
    obtain ⟨hrem, rfl⟩ := prefixDeclsP_of_ne hp (by simp)
    injection hrem with _ h1
    injection h1 with _ h2; subst h2
    obtain ⟨rfl, _⟩ := optHeaderIRIsP_of_notIRI hh
      ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
    obtain ⟨rfl, _⟩ := manyP_imports_of_ne hi (by simp)
    obtain rfl := annotationsP_of_ne ha (by simp)
    cases hx with
    | cons hax _ => exact axiomItemG_not_head_rparen hax rfl

end Sabrina.OWL2.FunctionalSyntaxSpec
