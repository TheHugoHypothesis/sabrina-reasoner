import Sabrina.Frontend.IO.FunctionalSyntax
import Sabrina.Frontend.IO.FunctionalSyntaxSpec
import Proofs.Frontend.IO.FunctionalSyntaxReads

/-! # Lexer Soundness and Completeness for `FunctionalSyntax.tokenize`

Proves the exact equivalence between the total reference lexer `FunctionalSyntax.tokenize`
and the independent W3C §2.2 + E2 tokenizer relation `FunctionalSyntaxSpec.TokenizesR`:

    `tokenize s = .ok ts ↔ TokenizesR s.toList (ts.map Token.toTerminal)`

All proofs are constructive over `List Char` with no `sorry` and no custom axioms. -/

namespace Sabrina.OWL2.FunctionalSyntaxComplete

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.FunctionalSyntaxSpec

/-! ### 1. Bijection Between `Token` and `Terminal` -/

/-- Map a reference-parser `Token` to the specification `Terminal`. -/
def toTerminal : Token → Terminal
  | .lparen => .lparen
  | .rparen => .rparen
  | .eq => .eq
  | .caret2 => .caret2
  | .keyword k => .keyword k
  | .nat n => .nat n
  | .fullIRI iri => .fullIRI iri
  | .prefixName pfx => .prefixName pfx
  | .abbrevIRI pfx loc => .abbrevIRI pfx loc
  | .nodeID lid => .nodeID lid
  | .quotedStr val => .quotedStr val
  | .langTag tag => .langTag tag

/-- Inverse map from specification `Terminal` to `Token`. -/
def ofTerminal : Terminal → Token
  | .lparen => .lparen
  | .rparen => .rparen
  | .eq => .eq
  | .caret2 => .caret2
  | .keyword k => .keyword k
  | .nat n => .nat n
  | .fullIRI iri => .fullIRI iri
  | .prefixName pfx => .prefixName pfx
  | .abbrevIRI pfx loc => .abbrevIRI pfx loc
  | .nodeID lid => .nodeID lid
  | .quotedStr val => .quotedStr val
  | .langTag tag => .langTag tag

theorem ofTerminal_toTerminal (t : Token) : ofTerminal (toTerminal t) = t := by
  cases t <;> rfl

theorem toTerminal_ofTerminal (t : Terminal) : toTerminal (ofTerminal t) = t := by
  cases t <;> rfl

theorem toTerminal_injective : Function.Injective toTerminal := by
  intro a b h
  have := congrArg ofTerminal h
  simpa [ofTerminal_toTerminal] using this

theorem map_toTerminal_ofTerminal (ts : List Terminal) :
    (ts.map ofTerminal).map toTerminal = ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih => simp [toTerminal_ofTerminal, ih]

theorem map_ofTerminal_toTerminal (ts : List Token) :
    (ts.map toTerminal).map ofTerminal = ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih => simp [ofTerminal_toTerminal, ih]

theorem map_toTerminal_injective {a b : List Token}
    (h : a.map toTerminal = b.map toTerminal) : a = b := by
  have h1 := congrArg (List.map ofTerminal) h
  rw [map_ofTerminal_toTerminal, map_ofTerminal_toTerminal] at h1
  exact h1

/-! ### 2. Character-Class Validator Equivalences -/

theorem isWSChar_iff (c : Char) : isWSChar c = true ↔ IsWS c := by
  simp [isWSChar, IsWS, or_assoc]

theorem isDelimiterChar_iff (c : Char) : isDelimiterChar c = true ↔ IsDelimiter c := by
  simp [isDelimiterChar, IsDelimiter, or_assoc]

theorem isXMLChar_iff (c : Char) : isXMLChar c = true ↔ IsXMLChar c := by
  simp [isXMLChar, IsXMLChar, or_assoc]

theorem isAsciiAlpha_iff (c : Char) : isAsciiAlpha c = true ↔ IsAsciiAlpha c := by
  simp [isAsciiAlpha, IsAsciiAlpha]

theorem isAsciiDigit_iff (c : Char) : isAsciiDigit c = true ↔ IsAsciiDigit c := by
  simp [isAsciiDigit, IsAsciiDigit]

theorem isAsciiAlphanum_iff (c : Char) : isAsciiAlphanum c = true ↔ IsAsciiAlphanum c := by
  simp [isAsciiAlphanum, IsAsciiAlphanum, isAsciiAlpha_iff, isAsciiDigit_iff]

theorem isSchemeContChar_iff (c : Char) : isSchemeContChar c = true ↔ IsSchemeContChar c := by
  simp [isSchemeContChar, IsSchemeContChar, isAsciiAlphanum_iff, or_assoc]

theorem isIRIChar_iff (c : Char) : isIRIChar c = true ↔ IsIRIChar c := by
  simp [isIRIChar, IsIRIChar, isXMLChar_iff, and_assoc]

theorem isPNCharsBase_iff (c : Char) : isPNCharsBase c = true ↔ IsPNCharsBase c := by
  simp [isPNCharsBase, IsPNCharsBase, isAsciiAlpha_iff, or_assoc]

theorem isPNCharsU_iff (c : Char) : isPNCharsU c = true ↔ IsPNCharsU c := by
  simp [isPNCharsU, IsPNCharsU, isPNCharsBase_iff]

theorem isPNChars_iff (c : Char) : isPNChars c = true ↔ IsPNChars c := by
  simp [isPNChars, IsPNChars, isPNCharsU_iff, isAsciiDigit_iff, or_assoc]

theorem isE2LocalChar_iff (c : Char) : isE2LocalChar c = true ↔ IsE2LocalChar c := by
  simp [isE2LocalChar, IsE2LocalChar, isXMLChar_iff, Bool.eq_false_iff,
    isWSChar_iff, isDelimiterChar_iff, and_assoc]

theorem isKeyword_iff (s : String) : isKeyword s = true ↔ s ∈ allKeywords := by
  constructor
  · intro h
    unfold isKeyword at h
    split at h
    all_goals first | exact False.elim (Bool.false_ne_true h) | simp [allKeywords, owl2Keywords, swrlKeywords]
  · intro h
    simp only [allKeywords, owl2Keywords, swrlKeywords, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with h | h
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> rfl
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ### 3. Composite Validator Equivalences (Absolute IRI, `PN_PREFIX`, Digits, BCP 47) -/

private theorem not_isSchemeContChar_colon : ¬ IsSchemeContChar ':' := by
  intro h
  rcases h with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h | h | h
  all_goals simp [Char.le_def] at *

private theorem isAbsoluteIRIScheme_cons_ne {c : Char} (h : c ≠ ':') (rest : List Char) :
    isAbsoluteIRIScheme (c :: rest) = (isSchemeContChar c && isAbsoluteIRIScheme rest) := by
  conv => lhs; unfold isAbsoluteIRIScheme
  split
  · rename_i heq; cases heq
  · rename_i _ heq; injection heq with hc _; exact False.elim (h hc)
  · rename_i _ _ _ heq; injection heq with hc hr; subst hc; subst hr; rfl

theorem isAbsoluteIRIScheme_iff (cs : List Char) :
    isAbsoluteIRIScheme cs = true ↔
      ∃ sRest tail, cs = sRest ++ ':' :: tail ∧
        (∀ c ∈ sRest, IsSchemeContChar c) ∧ (∀ c ∈ tail, IsIRIChar c) := by
  induction cs with
  | nil =>
    simp only [isAbsoluteIRIScheme, Bool.false_eq_true, false_iff, not_exists]
    intro sRest tail ⟨h, _⟩
    cases sRest <;> simp at h
  | cons c rest ih =>
    by_cases hcol : c = ':'
    · subst hcol
      simp only [isAbsoluteIRIScheme, List.all_eq_true, isIRIChar_iff]
      constructor
      · intro hall
        exact ⟨[], rest, rfl, by simp, hall⟩
      · rintro ⟨sRest, tail, heq, hs, ht⟩
        cases sRest with
        | nil =>
          injection heq with _ htl; subst htl; exact ht
        | cons s0 s1 =>
          injection heq with h0 _
          subst h0
          exact False.elim (not_isSchemeContChar_colon (hs ':' (List.mem_cons_self ..)))
    · rw [isAbsoluteIRIScheme_cons_ne hcol, Bool.and_eq_true, isSchemeContChar_iff, ih]
      constructor
      · rintro ⟨hc, sRest, tail, rfl, hs, ht⟩
        refine ⟨c :: sRest, tail, rfl, ?_, ht⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact hs x hx
      · rintro ⟨sRest, tail, heq, hs, ht⟩
        cases sRest with
        | nil =>
          injection heq with h0 _
          exact False.elim (hcol h0)
        | cons s0 s1 =>
          injection heq with h0 htl
          subst h0; subst htl
          exact ⟨hs c (List.mem_cons_self ..), s1, tail, rfl,
            fun x hx => hs x (List.mem_cons_of_mem _ hx), ht⟩

theorem isAbsoluteIRIChars_iff (cs : List Char) :
    isAbsoluteIRIChars cs = true ↔ IsAbsoluteIRI cs := by
  cases cs with
  | nil =>
    simp [isAbsoluteIRIChars, IsAbsoluteIRI]
  | cons c0 rest =>
    simp only [isAbsoluteIRIChars, Bool.and_eq_true, isAsciiAlpha_iff, isAbsoluteIRIScheme_iff,
      IsAbsoluteIRI]
    constructor
    · rintro ⟨h0, sRest, tail, rfl, hs, ht⟩
      exact ⟨c0, sRest, tail, rfl, h0, hs, ht⟩
    · rintro ⟨c0', sRest, tail, heq, h0, hs, ht⟩
      injection heq with h1 h2
      subst h1
      exact ⟨h0, sRest, tail, h2, hs, ht⟩

theorem isPNPrefixTail_iff (cs : List Char) :
    isPNPrefixTail cs = true ↔
      (cs = [] ∨ ∃ mid last, cs = mid ++ [last] ∧
        (∀ c ∈ mid, IsPNChars c ∨ c = '.') ∧ IsPNChars last) := by
  induction cs with
  | nil => simp [isPNPrefixTail]
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [isPNPrefixTail, isPNChars_iff, List.cons_ne_nil, false_or]
      constructor
      · intro h; exact ⟨[], c, rfl, by simp, h⟩
      · rintro ⟨mid, last, heq, _, hlast⟩
        cases mid with
        | nil => injection heq with h0 _; subst h0; exact hlast
        | cons m0 m1 =>
          simp only [List.cons_append] at heq
          injection heq with _ htl
          cases m1 <;> simp at htl
    | cons d rest' =>
      simp only [isPNPrefixTail, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        isPNChars_iff, ih, List.cons_ne_nil, false_or]
      constructor
      · rintro ⟨hc, ⟨mid, last, heq, hmid, hlast⟩⟩
        refine ⟨c :: mid, last, by rw [heq]; rfl, ?_, hlast⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact hmid x hx
      · rintro ⟨mid, last, heq, hmid, hlast⟩
        cases mid with
        | nil => simp at heq
        | cons m0 m1 =>
          simp only [List.cons_append] at heq
          injection heq with h0 htl
          subst h0
          refine ⟨hmid c (List.mem_cons_self ..), ⟨m1, last, htl, ?_, hlast⟩⟩
          intro x hx; exact hmid x (List.mem_cons_of_mem _ hx)

theorem isPNPrefixChars_iff (cs : List Char) :
    isPNPrefixChars cs = true ↔ IsPNPrefix cs := by
  cases cs with
  | nil => simp [isPNPrefixChars, IsPNPrefix]
  | cons c0 rest =>
    simp only [isPNPrefixChars, Bool.and_eq_true, isPNCharsBase_iff, isPNPrefixTail_iff, IsPNPrefix]
    constructor
    · rintro ⟨h0, htail⟩
      exact ⟨c0, rest, rfl, h0, htail⟩
    · rintro ⟨c0', rest', heq, h0, htail⟩
      injection heq with h1 h2; subst h1; subst h2
      exact ⟨h0, htail⟩

theorem digitsToNatGo_eq (acc : Nat) (cs : List Char) :
    digitsToNatGo acc cs = acc * 10 ^ cs.length + digitsToNatGo 0 cs := by
  induction cs generalizing acc with
  | nil =>
    change acc = acc * 10 ^ 0 + 0
    omega
  | cons c rest ih =>
    let d := c.toNat - '0'.toNat
    change digitsToNatGo (acc * 10 + d) rest =
      acc * 10 ^ (rest.length + 1) + digitsToNatGo (0 * 10 + d) rest
    rw [ih (acc * 10 + d), ih (0 * 10 + d), Nat.zero_mul, Nat.zero_add,
      Nat.add_mul, Nat.pow_succ, Nat.mul_comm (10 ^ rest.length) 10, ← Nat.mul_assoc, Nat.add_assoc]

theorem digitsVal_of_all_digits {cs : List Char} (hne : cs ≠ [])
    (hall : ∀ c ∈ cs, IsAsciiDigit c) : DigitsVal cs (digitsToNat cs) := by
  induction cs with
  | nil => exact False.elim (hne rfl)
  | cons c rest ih =>
    cases rest with
    | nil =>
      refine ⟨hall c (List.mem_cons_self ..), ?_⟩
      change 0 * 10 + (c.toNat - '0'.toNat) = c.toNat - '0'.toNat
      omega
    | cons d rest' =>
      have hd : DigitsVal (d :: rest') (digitsToNat (d :: rest')) :=
        ih (List.cons_ne_nil _ _) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      refine ⟨hall c (List.mem_cons_self ..), digitsToNat (d :: rest'), hd, ?_⟩
      change digitsToNatGo (0 * 10 + (c.toNat - '0'.toNat)) (d :: rest') =
        (c.toNat - '0'.toNat) * 10 ^ (d :: rest').length + digitsToNatGo 0 (d :: rest')
      rw [Nat.zero_mul, Nat.zero_add]
      exact digitsToNatGo_eq (c.toNat - '0'.toNat) (d :: rest')

theorem all_digits_and_eq_of_digitsVal {cs : List Char} {n : Nat}
    (h : DigitsVal cs n) :
    cs ≠ [] ∧ (∀ c ∈ cs, IsAsciiDigit c) ∧ digitsToNat cs = n := by
  induction cs generalizing n with
  | nil => simp [DigitsVal] at h
  | cons c rest ih =>
    cases rest with
    | nil =>
      rcases h with ⟨hc, rfl⟩
      refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
      · intro x hx; simp at hx; subst hx; exact hc
      · change 0 * 10 + (c.toNat - '0'.toNat) = c.toNat - '0'.toNat
        omega
    | cons d rest' =>
      rcases h with ⟨hc, m, hm, rfl⟩
      obtain ⟨_, hall, rfl⟩ := ih hm
      refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact hall x hx
      · change digitsToNatGo (0 * 10 + (c.toNat - '0'.toNat)) (d :: rest') =
          (c.toNat - '0'.toNat) * 10 ^ (d :: rest').length + digitsToNatGo 0 (d :: rest')
        rw [Nat.zero_mul, Nat.zero_add]
        exact digitsToNatGo_eq (c.toNat - '0'.toNat) (d :: rest')

/-! #### 3.1 BCP 47 `langtag` Validator Equivalence -/

private theorem isSubtag_iff {p : Char → Bool} {P : Char → Prop}
    (hp : ∀ c, p c = true ↔ P c) (lo hi : Nat) (cs : List Char) :
    isSubtag p lo hi cs = true ↔ Subtag P lo hi cs := by
  simp [isSubtag, Subtag, hp, and_assoc]

private theorem isBCP47Script_iff (s : List Char) :
    isBCP47Script s = true ↔ IsBCP47Script s :=
  isSubtag_iff isAsciiAlpha_iff 4 4 s

private theorem isBCP47Region_iff (s : List Char) :
    isBCP47Region s = true ↔ IsBCP47Region s := by
  simp [isBCP47Region, IsBCP47Region, isSubtag_iff isAsciiAlpha_iff, isSubtag_iff isAsciiDigit_iff]

private theorem isBCP47Variant_iff (s : List Char) :
    isBCP47Variant s = true ↔ IsBCP47Variant s := by
  cases s with
  | nil => simp [isBCP47Variant, IsBCP47Variant, isSubtag, Subtag]
  | cons d r1 =>
    cases r1 with
    | nil => simp [isBCP47Variant, IsBCP47Variant, isSubtag, Subtag]
    | cons a r2 =>
      cases r2 with
      | nil => simp [isBCP47Variant, IsBCP47Variant, isSubtag, Subtag]
      | cons b r3 =>
        cases r3 with
        | nil => simp [isBCP47Variant, IsBCP47Variant, isSubtag, Subtag]
        | cons c r4 =>
          cases r4 with
          | nil =>
            simp only [isBCP47Variant, IsBCP47Variant, Bool.and_eq_true, isAsciiDigit_iff,
              isAsciiAlphanum_iff, Subtag, List.length_cons, List.length_nil]
            constructor
            · rintro ⟨⟨⟨hd, ha⟩, hb⟩, hc⟩
              exact Or.inr ⟨d, a, b, c, rfl, hd, ha, hb, hc⟩
            · rintro (⟨hlo, _, _⟩ | ⟨d', a', b', c', heq, hd, ha, hb, hc⟩)
              · omega
              · injection heq with h1 h2; injection h2 with h2 h3
                injection h3 with h3 h4; injection h4 with h4 _
                subst h1; subst h2; subst h3; subst h4
                exact ⟨⟨⟨hd, ha⟩, hb⟩, hc⟩
          | cons e r5 =>
            simp only [isBCP47Variant, IsBCP47Variant, isSubtag_iff isAsciiAlphanum_iff]
            constructor
            · intro h; exact Or.inl h
            · rintro (h | ⟨_, _, _, _, heq, _⟩)
              · exact h
              · simp at heq

private theorem isBCP47Singleton_iff (s : List Char) :
    isBCP47Singleton s = true ↔ IsBCP47Singleton s := by
  cases s with
  | nil => simp [isBCP47Singleton, IsBCP47Singleton]
  | cons c rest =>
    cases rest with
    | nil =>
      simp only [isBCP47Singleton, IsBCP47Singleton, Bool.and_eq_true, bne_iff_ne,
        isAsciiAlphanum_iff]
      constructor
      · intro ⟨⟨ha, hx⟩, hX⟩; exact ⟨c, rfl, ha, hx, hX⟩
      · rintro ⟨c', heq, ha, hx, hX⟩
        injection heq with h1; subst h1
        exact ⟨⟨ha, hx⟩, hX⟩
    | cons _ _ => simp [isBCP47Singleton, IsBCP47Singleton]

private theorem splitHyphen_cons_ne {c : Char} (h : c ≠ '-') (rest : List Char) :
    splitHyphen (c :: rest) =
      match splitHyphen rest with
      | [] => [[c]]
      | p :: ps => (c :: p) :: ps := by
  conv => lhs; unfold splitHyphen
  split
  · rename_i heq; cases heq
  · rename_i _ heq; injection heq with hc _; exact False.elim (h hc)
  · rename_i _ _ _ heq; injection heq with hc hr; subst hc; subst hr; rfl

private theorem splitHyphen_ne_nil (cs : List Char) : splitHyphen cs ≠ [] := by
  cases cs with
  | nil => simp [splitHyphen]
  | cons c rest =>
    by_cases h : c = '-'
    · subst h; simp [splitHyphen]
    · rw [splitHyphen_cons_ne h]
      cases splitHyphen rest <;> simp

theorem joinHyphen_splitHyphen (cs : List Char) :
    JoinHyphen (splitHyphen cs) = cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    by_cases h : c = '-'
    · subst h
      simp only [splitHyphen]
      cases hs : splitHyphen rest with
      | nil => exact False.elim (splitHyphen_ne_nil rest hs)
      | cons p ps =>
        rw [hs] at ih
        simp only [JoinHyphen, List.nil_append]
        exact congrArg ('-' :: ·) ih
    · rw [splitHyphen_cons_ne h]
      cases hs : splitHyphen rest with
      | nil => exact False.elim (splitHyphen_ne_nil rest hs)
      | cons p ps =>
        rw [hs] at ih
        cases ps with
        | nil =>
          simp only [JoinHyphen] at ih ⊢
          exact congrArg (c :: ·) ih
        | cons q qs =>
          simp only [JoinHyphen, List.cons_append] at ih ⊢
          exact congrArg (c :: ·) ih

private theorem splitHyphen_append_hyphen (p : List Char) (rest : List Char)
    (hno : '-' ∉ p) :
    splitHyphen (p ++ '-' :: rest) = p :: splitHyphen rest := by
  induction p with
  | nil => simp [splitHyphen]
  | cons c cs ih =>
    have hne : c ≠ '-' := fun heq => hno (heq ▸ List.mem_cons_self ..)
    have hno' : '-' ∉ cs := fun hm => hno (List.mem_cons_of_mem _ hm)
    simp only [List.cons_append]
    rw [splitHyphen_cons_ne hne, ih hno']

private theorem splitHyphen_no_hyphen (p : List Char) (hno : '-' ∉ p) :
    splitHyphen p = [p] := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    have hne : c ≠ '-' := fun heq => hno (heq ▸ List.mem_cons_self ..)
    have hno' : '-' ∉ cs := fun hm => hno (List.mem_cons_of_mem _ hm)
    rw [splitHyphen_cons_ne hne, ih hno']

theorem splitHyphen_joinHyphen {parts : List (List Char)}
    (hne : parts ≠ []) (hno : ∀ p ∈ parts, '-' ∉ p) :
    splitHyphen (JoinHyphen parts) = parts := by
  induction parts with
  | nil => exact False.elim (hne rfl)
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [JoinHyphen]
      exact splitHyphen_no_hyphen p (hno p (List.mem_cons_self ..))
    | cons q qs =>
      simp only [JoinHyphen]
      rw [splitHyphen_append_hyphen p (JoinHyphen (q :: qs)) (hno p (List.mem_cons_self ..))]
      rw [ih (List.cons_ne_nil _ _) (fun x hx => hno x (List.mem_cons_of_mem _ hx))]

private theorem not_hyphen_of_alphanum {c : Char} (h : IsAsciiAlphanum c) : c ≠ '-' := by
  intro heq; subst heq
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  all_goals simp [Char.le_def] at *

private theorem not_hyphen_of_subtag_alpha {lo hi : Nat} {s : List Char}
    (h : Subtag IsAsciiAlpha lo hi s) : '-' ∉ s :=
  fun hm => not_hyphen_of_alphanum (Or.inl (h.2.2 '-' hm)) rfl

private theorem not_hyphen_of_subtag_alphanum {lo hi : Nat} {s : List Char}
    (h : Subtag IsAsciiAlphanum lo hi s) : '-' ∉ s :=
  fun hm => not_hyphen_of_alphanum (h.2.2 '-' hm) rfl

private theorem not_hyphen_of_subtag_digit {lo hi : Nat} {s : List Char}
    (h : Subtag IsAsciiDigit lo hi s) : '-' ∉ s :=
  fun hm => not_hyphen_of_alphanum (Or.inr (h.2.2 '-' hm)) rfl

private theorem parseBCP47Extlangs_sound (n : Nat) (ps : List (List Char)) :
    ∃ ext, ps = ext ++ parseBCP47Extlangs n ps ∧ ext.length ≤ n ∧
      ∀ s ∈ ext, Subtag IsAsciiAlpha 3 3 s := by
  induction n generalizing ps with
  | zero => exact ⟨[], rfl, Nat.le_refl 0, by simp⟩
  | succ n ih =>
    cases ps with
    | nil => exact ⟨[], rfl, Nat.zero_le _, by simp⟩
    | cons p rest =>
      simp only [parseBCP47Extlangs]
      by_cases hp : isSubtag isAsciiAlpha 3 3 p = true
      · rw [ite_eq_left hp]
        obtain ⟨ext, heq, hlen, hall⟩ := ih rest
        refine ⟨p :: ext, by simp only [List.cons_append, ← heq], Nat.succ_le_succ hlen, ?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact (isSubtag_iff isAsciiAlpha_iff 3 3 s).mp hp
        · exact hall s hs
      · rw [ite_eq_right hp]
        exact ⟨[], rfl, Nat.zero_le _, by simp⟩

private theorem parseBCP47Variants_sound (ps : List (List Char)) :
    ∃ vs, ps = vs ++ parseBCP47Variants ps ∧ ∀ v ∈ vs, IsBCP47Variant v := by
  induction ps with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons p rest ih =>
    simp only [parseBCP47Variants]
    by_cases hv : isBCP47Variant p = true
    · rw [ite_eq_left hv]
      obtain ⟨vs, heq, hall⟩ := ih
      refine ⟨p :: vs, by simp only [List.cons_append, ← heq], ?_⟩
      intro v hv'
      rcases List.mem_cons.mp hv' with rfl | hv'
      · exact (isBCP47Variant_iff v).mp hv
      · exact hall v hv'
    · rw [ite_eq_right hv]
      exact ⟨[], rfl, by simp⟩

private theorem parseBCP47ExtBody_sound (ps : List (List Char)) :
    ∃ body, ps = body ++ parseBCP47ExtBody ps ∧
      ∀ s ∈ body, Subtag IsAsciiAlphanum 2 8 s := by
  induction ps with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons p rest ih =>
    simp only [parseBCP47ExtBody]
    by_cases hp : isSubtag isAsciiAlphanum 2 8 p = true
    · rw [ite_eq_left hp]
      obtain ⟨body, heq, hall⟩ := ih
      refine ⟨p :: body, by simp only [List.cons_append, ← heq], ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact (isSubtag_iff isAsciiAlphanum_iff 2 8 s).mp hp
      · exact hall s hs
    · rw [ite_eq_right hp]
      exact ⟨[], rfl, by simp⟩

private theorem parseBCP47Extensions_sound_aux (n : Nat) :
    ∀ {ps rem : List (List Char)}, ps.length ≤ n →
      parseBCP47Extensions ps = some rem →
      ∃ exts : List (List (List Char)),
        ps = exts.flatten ++ rem ∧ ∀ e ∈ exts, IsBCP47Extension e := by
  induction n with
  | zero =>
    intro ps rem hlen h
    cases ps with
    | nil => simp [parseBCP47Extensions] at h; subst h; exact ⟨[], rfl, by simp⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ps rem hlen h
    cases ps with
    | nil => simp [parseBCP47Extensions] at h; subst h; exact ⟨[], rfl, by simp⟩
    | cons p rest =>
      unfold parseBCP47Extensions at h
      by_cases hsig : isBCP47Singleton p = true
      · rw [ite_eq_left hsig] at h
        cases rest with
        | nil => simp at h
        | cons q rest' =>
          dsimp only at h
          by_cases hq : isSubtag isAsciiAlphanum 2 8 q = true
          · rw [ite_eq_left hq] at h
            obtain ⟨body, hbody, hbodyOk⟩ := parseBCP47ExtBody_sound rest'
            have hle : (parseBCP47ExtBody rest').length ≤ rest'.length := by
              have hlenb := congrArg List.length hbody
              rw [List.length_append] at hlenb; omega
            have hlen' : (parseBCP47ExtBody rest').length ≤ n := by
              simp only [List.length_cons] at hlen; omega
            obtain ⟨exts, heq, hall⟩ := ih hlen' h
            refine ⟨(p :: q :: body) :: exts, ?_, ?_⟩
            · simp only [List.flatten_cons, List.cons_append, List.append_assoc]
              rw [← heq, ← hbody]
            · intro e he
              rcases List.mem_cons.mp he with rfl | he
              · refine ⟨p, q :: body, rfl, (isBCP47Singleton_iff p).mp hsig,
                  List.cons_ne_nil _ _, ?_⟩
                intro s hs
                rcases List.mem_cons.mp hs with rfl | hs
                · exact (isSubtag_iff isAsciiAlphanum_iff 2 8 s).mp hq
                · exact hbodyOk s hs
              · exact hall e he
          · rw [ite_eq_right hq] at h; cases h
      · rw [ite_eq_right hsig] at h
        injection h with hr; subst hr
        exact ⟨[], rfl, by simp⟩

private theorem isBCP47PrivateUse_iff (ps : List (List Char)) :
    isBCP47PrivateUse ps = true ↔ (ps = [] ∨ IsBCP47PrivateUse ps) := by
  cases ps with
  | nil => simp [isBCP47PrivateUse]
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [isBCP47PrivateUse, IsBCP47PrivateUse, List.cons_ne_nil, false_or]
      constructor
      · intro h; cases h
      · rintro ⟨x', r', heq, _, hne, _⟩
        injection heq with _ htl; exact False.elim (hne htl.symm)
    | cons q rest' =>
      simp only [isBCP47PrivateUse, IsBCP47PrivateUse, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, List.all_eq_true, isSubtag_iff isAsciiAlphanum_iff,
        List.cons_ne_nil, false_or]
      constructor
      · rintro ⟨⟨hx, hq⟩, hrest⟩
        refine ⟨x, q :: rest', rfl, hx, List.cons_ne_nil _ _, ?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hq
        · exact hrest s hs
      · rintro ⟨x', r', heq, hx, _, hall⟩
        injection heq with h1 h2; subst h1; subst h2
        exact ⟨⟨hx, hall q (List.mem_cons_self ..)⟩,
          fun s hs => hall s (List.mem_cons_of_mem _ hs)⟩

-- Disjointness lemmas for the completeness (`←`) direction of BCP 47
private theorem not_extlang_of_script {s : List Char} (h : IsBCP47Script s) :
    isSubtag isAsciiAlpha 3 3 s = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isSubtag_iff isAsciiAlpha_iff 3 3 s).mp h'
  have := h.1; have := h1.2.1; omega

private theorem not_extlang_of_region {s : List Char} (h : IsBCP47Region s) :
    isSubtag isAsciiAlpha 3 3 s = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isSubtag_iff isAsciiAlpha_iff 3 3 s).mp h'
  rcases h with h | h
  · have := h.2.1; have := h1.1; omega
  · cases s with
    | nil => have := h.1; simp at this
    | cons c _ =>
      have hd := h.2.2 c (List.mem_cons_self ..)
      have ha := h1.2.2 c (List.mem_cons_self ..)
      rcases ha with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hd with ⟨d1, d2⟩
      all_goals simp [Char.le_def, UInt32.le_iff_toNat_le] at a1 a2 d1 d2; omega

private theorem not_extlang_of_variant {s : List Char} (h : IsBCP47Variant s) :
    isSubtag isAsciiAlpha 3 3 s = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isSubtag_iff isAsciiAlpha_iff 3 3 s).mp h'
  rcases h with h | ⟨d, a, b, c, rfl, _⟩
  · have := h.1; have := h1.2.1; omega
  · have := h1.2.1; simp at this

private theorem not_extlang_of_singleton {s : List Char} (h : IsBCP47Singleton s) :
    isSubtag isAsciiAlpha 3 3 s = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isSubtag_iff isAsciiAlpha_iff 3 3 s).mp h'
  rcases h with ⟨c, rfl, _⟩; have := h1.1; simp at this

private theorem not_extlang_of_privHead {x : List Char} (h : x = ['x'] ∨ x = ['X']) :
    isSubtag isAsciiAlpha 3 3 x = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isSubtag_iff isAsciiAlpha_iff 3 3 x).mp h'
  rcases h with rfl | rfl <;> (have := h1.1; simp at this)

private theorem not_script_of_region {s : List Char} (h : IsBCP47Region s) :
    isBCP47Script s = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isBCP47Script_iff s).mp h'
  rcases h with h | h <;> (have := h.2.1; have := h1.1; omega)

private theorem not_script_of_variant {s : List Char} (h : IsBCP47Variant s) :
    isBCP47Script s = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isBCP47Script_iff s).mp h'
  rcases h with h | ⟨d, a, b, c, rfl, hd, _⟩
  · have := h.1; have := h1.2.1; omega
  · have ha := h1.2.2 d (List.mem_cons_self ..)
    rcases ha with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hd with ⟨d1, d2⟩
    all_goals simp [Char.le_def, UInt32.le_iff_toNat_le] at a1 a2 d1 d2; omega

private theorem not_script_of_singleton {s : List Char} (h : IsBCP47Singleton s) :
    isBCP47Script s = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isBCP47Script_iff s).mp h'
  rcases h with ⟨c, rfl, _⟩; have := h1.1; simp at this

private theorem not_script_of_privHead {x : List Char} (h : x = ['x'] ∨ x = ['X']) :
    isBCP47Script x = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isBCP47Script_iff x).mp h'
  rcases h with rfl | rfl <;> (have := h1.1; simp at this)

private theorem not_region_of_variant {s : List Char} (h : IsBCP47Variant s) :
    isBCP47Region s = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isBCP47Region_iff s).mp h'
  rcases h with h | ⟨d, a, b, c, rfl, _⟩
  · rcases h1 with h1 | h1 <;> (have := h.1; have := h1.2.1; omega)
  · rcases h1 with h1 | h1 <;> (have := h1.2.1; simp at this)

private theorem not_region_of_singleton {s : List Char} (h : IsBCP47Singleton s) :
    isBCP47Region s = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isBCP47Region_iff s).mp h'
  rcases h with ⟨c, rfl, _⟩
  rcases h1 with h1 | h1 <;> (have := h1.1; simp at this)

private theorem not_region_of_privHead {x : List Char} (h : x = ['x'] ∨ x = ['X']) :
    isBCP47Region x = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isBCP47Region_iff x).mp h'
  rcases h with rfl | rfl <;> (rcases h1 with h1 | h1 <;> (have := h1.1; simp at this))

private theorem not_variant_of_singleton {s : List Char} (h : IsBCP47Singleton s) :
    isBCP47Variant s = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isBCP47Variant_iff s).mp h'
  rcases h with ⟨c, rfl, _⟩
  rcases h1 with h1 | ⟨_, _, _, _, heq, _⟩
  · have := h1.1; simp at this
  · simp at heq

private theorem not_variant_of_privHead {x : List Char} (h : x = ['x'] ∨ x = ['X']) :
    isBCP47Variant x = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isBCP47Variant_iff x).mp h'
  rcases h with rfl | rfl
  · rcases h1 with h1 | ⟨_, _, _, _, heq, _⟩
    · have := h1.1; simp at this
    · simp at heq
  · rcases h1 with h1 | ⟨_, _, _, _, heq, _⟩
    · have := h1.1; simp at this
    · simp at heq

private theorem not_extBody_of_singleton {s : List Char} (h : IsBCP47Singleton s) :
    isSubtag isAsciiAlphanum 2 8 s = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isSubtag_iff isAsciiAlphanum_iff 2 8 s).mp h'
  rcases h with ⟨c, rfl, _⟩; have := h1.1; simp at this

private theorem not_extBody_of_privHead {x : List Char} (h : x = ['x'] ∨ x = ['X']) :
    isSubtag isAsciiAlphanum 2 8 x = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isSubtag_iff isAsciiAlphanum_iff 2 8 x).mp h'
  rcases h with rfl | rfl <;> (have := h1.1; simp at this)

private theorem not_singleton_of_privHead {x : List Char} (h : x = ['x'] ∨ x = ['X']) :
    isBCP47Singleton x = false := by
  rw [Bool.eq_false_iff]; intro h'; have h1 := (isBCP47Singleton_iff x).mp h'
  rcases h1 with ⟨c, heq, _, hx, hX⟩
  rcases h with rfl | rfl
  · injection heq with hc; exact hx hc.symm
  · injection heq with hc; exact hX hc.symm

private theorem parseBCP47Extlangs_append {n : Nat} {ext rest : List (List Char)}
    (hlen : ext.length ≤ n) (hall : ∀ s ∈ ext, Subtag IsAsciiAlpha 3 3 s)
    (hstop : ∀ p, rest.head? = some p → isSubtag isAsciiAlpha 3 3 p = false) :
    parseBCP47Extlangs n (ext ++ rest) = rest := by
  induction ext generalizing n with
  | nil =>
    cases n with
    | zero => rfl
    | succ n =>
      cases rest with
      | nil => rfl
      | cons p ps =>
        simp [parseBCP47Extlangs, hstop p rfl]
  | cons e es ih =>
    cases n with
    | zero => simp at hlen
    | succ n =>
      simp only [List.cons_append, parseBCP47Extlangs]
      have he : isSubtag isAsciiAlpha 3 3 e = true :=
        (isSubtag_iff isAsciiAlpha_iff 3 3 e).mpr (hall e (List.mem_cons_self ..))
      rw [ite_eq_left he]
      exact ih (Nat.le_of_succ_le_succ hlen) (fun s hs => hall s (List.mem_cons_of_mem _ hs))

private theorem parseBCP47Variants_append {vs rest : List (List Char)}
    (hall : ∀ v ∈ vs, IsBCP47Variant v)
    (hstop : ∀ p, rest.head? = some p → isBCP47Variant p = false) :
    parseBCP47Variants (vs ++ rest) = rest := by
  induction vs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons p ps => simp [parseBCP47Variants, hstop p rfl]
  | cons v vs' ih =>
    simp only [List.cons_append, parseBCP47Variants]
    rw [ite_eq_left ((isBCP47Variant_iff v).mpr (hall v (List.mem_cons_self ..)))]
    exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem parseBCP47ExtBody_append {body rest : List (List Char)}
    (hall : ∀ s ∈ body, Subtag IsAsciiAlphanum 2 8 s)
    (hstop : ∀ p, rest.head? = some p → isSubtag isAsciiAlphanum 2 8 p = false) :
    parseBCP47ExtBody (body ++ rest) = rest := by
  induction body with
  | nil =>
    cases rest with
    | nil => rfl
    | cons p ps => simp [parseBCP47ExtBody, hstop p rfl]
  | cons b bs ih =>
    simp only [List.cons_append, parseBCP47ExtBody]
    rw [ite_eq_left ((isSubtag_iff isAsciiAlphanum_iff 2 8 b).mpr (hall b (List.mem_cons_self ..)))]
    exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem parseBCP47Extensions_append {exts : List (List (List Char))}
    {priv : List (List Char)}
    (hall : ∀ e ∈ exts, IsBCP47Extension e)
    (hpriv : priv = [] ∨ IsBCP47PrivateUse priv) :
    parseBCP47Extensions (exts.flatten ++ priv) = some priv := by
  induction exts with
  | nil =>
    simp only [List.flatten_nil, List.nil_append]
    rcases hpriv with rfl | ⟨x, r, rfl, hx, _, _⟩
    · simp [parseBCP47Extensions]
    · unfold parseBCP47Extensions
      rw [ite_eq_right (by rw [not_singleton_of_privHead hx]; decide)]
  | cons e es ih =>
    rcases hall e (List.mem_cons_self ..) with ⟨sig, rest, rfl, hsig, hne, hbody⟩
    cases rest with
    | nil => exact False.elim (hne rfl)
    | cons q qs =>
      simp only [List.flatten_cons, List.cons_append, List.append_assoc]
      unfold parseBCP47Extensions
      rw [ite_eq_left ((isBCP47Singleton_iff sig).mpr hsig)]
      dsimp only
      rw [ite_eq_left ((isSubtag_iff isAsciiAlphanum_iff 2 8 q).mpr (hbody q (List.mem_cons_self ..)))]
      have hstop : ∀ p, (es.flatten ++ priv).head? = some p →
          isSubtag isAsciiAlphanum 2 8 p = false := by
        intro p hp
        cases es with
        | nil =>
          simp only [List.flatten_nil, List.nil_append] at hp
          rcases hpriv with rfl | ⟨x, _, rfl, hx, _, _⟩
          · simp at hp
          · simp at hp; subst hp; exact not_extBody_of_privHead hx
        | cons e2 es2 =>
          rcases hall e2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with
            ⟨sig2, r2, rfl, hsig2, _, _⟩
          simp at hp; subst hp; exact not_extBody_of_singleton hsig2
      rw [parseBCP47ExtBody_append (fun s hs => hbody s (List.mem_cons_of_mem _ hs)) hstop]
      exact ih (fun e' he' => hall e' (List.mem_cons_of_mem _ he'))

theorem isBCP47LangTagChars_iff (cs : List Char) :
    isBCP47LangTagChars cs = true ↔ IsBCP47LangTag cs := by
  constructor
  · intro h
    unfold isBCP47LangTagChars at h
    cases hs : splitHyphen cs with
    | nil => rw [hs] at h; cases h
    | cons primary rest =>
      rw [hs] at h
      dsimp only at h
      have hjoin : cs = JoinHyphen (primary :: rest) := by
        rw [← hs]; exact (joinHyphen_splitHyphen cs).symm
      -- Extract `lang` and `r1`
      have hlang : ∃ lang r1, primary :: rest = lang ++ r1 ∧ IsBCP47Language lang ∧
          (let r2 := match r1 with
            | p :: rest' => if isBCP47Script p then rest' else r1
            | [] => []
           let r3 := match r2 with
            | p :: rest' => if isBCP47Region p then rest' else r2
            | [] => []
           let r4 := parseBCP47Variants r3
           match parseBCP47Extensions r4 with
           | none => false
           | some r5 => isBCP47PrivateUse r5) = true := by
        by_cases h23 : isSubtag isAsciiAlpha 2 3 primary = true
        · rw [ite_eq_left h23] at h
          obtain ⟨ext, hext, hlen, hall⟩ := parseBCP47Extlangs_sound 3 rest
          refine ⟨primary :: ext, parseBCP47Extlangs 3 rest,
            by simp only [List.cons_append, ← hext], ?_, h⟩
          left
          refine ⟨primary, ext, rfl, (isSubtag_iff isAsciiAlpha_iff 2 3 primary).mp h23, ?_⟩
          cases ext with
          | nil => left; rfl
          | cons e es =>
            right
            exact ⟨Nat.succ_le_succ (Nat.zero_le _), hlen, hall⟩
        · rw [ite_eq_right h23] at h
          by_cases h48 : isSubtag isAsciiAlpha 4 8 primary = true
          · rw [ite_eq_left h48] at h
            refine ⟨[primary], rest, rfl, ?_, h⟩
            right
            exact ⟨primary, rfl, (isSubtag_iff isAsciiAlpha_iff 4 8 primary).mp h48⟩
          · rw [ite_eq_right h48] at h; cases h
      obtain ⟨lang, r1, hr1, hlangOk, h⟩ := hlang
      -- Extract `script` and `r2`
      have hscript : ∃ script r2, r1 = script ++ r2 ∧
          (script = [] ∨ ∃ s, script = [s] ∧ IsBCP47Script s) ∧
          (let r3 := match r2 with
            | p :: rest' => if isBCP47Region p then rest' else r2
            | [] => []
           let r4 := parseBCP47Variants r3
           match parseBCP47Extensions r4 with
           | none => false
           | some r5 => isBCP47PrivateUse r5) = true := by
        cases r1 with
        | nil => exact ⟨[], [], rfl, Or.inl rfl, h⟩
        | cons p rest' =>
          dsimp only at h
          by_cases hsc : isBCP47Script p = true
          · rw [ite_eq_left hsc] at h
            exact ⟨[p], rest', rfl, Or.inr ⟨p, rfl, (isBCP47Script_iff p).mp hsc⟩, h⟩
          · rw [ite_eq_right hsc] at h
            exact ⟨[], p :: rest', rfl, Or.inl rfl, h⟩
      obtain ⟨script, r2, hr2, hscriptOk, h⟩ := hscript
      -- Extract `region` and `r3`
      have hregion : ∃ region r3, r2 = region ++ r3 ∧
          (region = [] ∨ ∃ r, region = [r] ∧ IsBCP47Region r) ∧
          (let r4 := parseBCP47Variants r3
           match parseBCP47Extensions r4 with
           | none => false
           | some r5 => isBCP47PrivateUse r5) = true := by
        cases r2 with
        | nil => exact ⟨[], [], rfl, Or.inl rfl, h⟩
        | cons p rest' =>
          dsimp only at h
          by_cases hrg : isBCP47Region p = true
          · rw [ite_eq_left hrg] at h
            exact ⟨[p], rest', rfl, Or.inr ⟨p, rfl, (isBCP47Region_iff p).mp hrg⟩, h⟩
          · rw [ite_eq_right hrg] at h
            exact ⟨[], p :: rest', rfl, Or.inl rfl, h⟩
      obtain ⟨region, r3, hr3, hregionOk, h⟩ := hregion
      obtain ⟨variants, hr4, hvarOk⟩ := parseBCP47Variants_sound r3
      dsimp only at h
      cases hext : parseBCP47Extensions (parseBCP47Variants r3) with
      | none => rw [hext] at h; cases h
      | some priv =>
        rw [hext] at h
        obtain ⟨exts, hr5, hextOk⟩ := parseBCP47Extensions_sound_aux _ (Nat.le_refl _) hext
        have hprivOk := (isBCP47PrivateUse_iff priv).mp h
        refine ⟨lang, script, region, variants, exts, priv,
          hlangOk, hscriptOk, hregionOk, hvarOk, hextOk, hprivOk, ?_⟩
        rw [hjoin, hr1, hr2, hr3, hr4, hr5]
        simp [List.append_assoc]
  · rintro ⟨lang, script, region, variants, exts, priv,
      hlang, hscript, hregion, hvars, hexts, hpriv, rfl⟩
    let allParts := lang ++ script ++ region ++ variants ++ exts.flatten ++ priv
    have hne : allParts ≠ [] := by
      rcases hlang with ⟨p, ext, rfl, _, _⟩ | ⟨p, rfl, _⟩ <;> simp [allParts]
    have hno : ∀ s ∈ allParts, '-' ∉ s := by
      intro s hs
      simp only [allParts, List.mem_append, List.mem_flatten] at hs
      rcases hs with (((((hs | hs) | hs) | hs) | ⟨e, he, hs⟩) | hs)
      · rcases hlang with ⟨p, ext, rfl, hp, hext⟩ | ⟨p, rfl, hp⟩
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact not_hyphen_of_subtag_alpha hp
          · rcases hext with rfl | ⟨_, _, hall⟩
            · simp at hs
            · exact not_hyphen_of_subtag_alpha (hall s hs)
        · simp at hs; subst hs; exact not_hyphen_of_subtag_alpha hp
      · rcases hscript with rfl | ⟨sc, rfl, hsc⟩
        · simp at hs
        · simp at hs; subst hs; exact not_hyphen_of_subtag_alpha hsc
      · rcases hregion with rfl | ⟨rg, rfl, hrg⟩
        · simp at hs
        · simp at hs; subst hs
          rcases hrg with hrg | hrg
          · exact not_hyphen_of_subtag_alpha hrg
          · exact not_hyphen_of_subtag_digit hrg
      · rcases hvars s hs with hv | ⟨d, a, b, c, rfl, hd, ha, hb, hc⟩
        · exact not_hyphen_of_subtag_alphanum hv
        · intro hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact not_hyphen_of_alphanum (Or.inr hd) rfl
          · exact not_hyphen_of_alphanum ha rfl
          · exact not_hyphen_of_alphanum hb rfl
          · exact not_hyphen_of_alphanum hc rfl
      · rcases hexts e he with ⟨sig, rest, rfl, ⟨c, rfl, hc, _, _⟩, _, hrest⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · intro hm; simp at hm; exact not_hyphen_of_alphanum hc hm.symm
        · exact not_hyphen_of_subtag_alphanum (hrest s hs)
      · rcases hpriv with rfl | ⟨x, rest, rfl, hx, _, hrest⟩
        · simp at hs
        · rcases List.mem_cons.mp hs with rfl | hs
          · rcases hx with rfl | rfl <;> decide
          · exact not_hyphen_of_subtag_alphanum (hrest s hs)
    unfold isBCP47LangTagChars
    rw [splitHyphen_joinHyphen hne hno]
    -- Helper: head of `tail = script ++ region ++ variants ++ exts.flatten ++ priv`
    have head_after_lang : ∀ p,
        (script ++ region ++ variants ++ exts.flatten ++ priv).head? = some p →
        isSubtag isAsciiAlpha 3 3 p = false := by
      intro p hp
      rcases hscript with rfl | ⟨sc, rfl, hsc⟩
      · rcases hregion with rfl | ⟨rg, rfl, hrg⟩
        · cases variants with
          | cons v vs => simp at hp; subst hp; exact not_extlang_of_variant (hvars v (List.mem_cons_self ..))
          | nil =>
            cases exts with
            | cons e es =>
              rcases hexts e (List.mem_cons_self ..) with ⟨sig, _, rfl, hsig, _, _⟩
              simp at hp; subst hp; exact not_extlang_of_singleton hsig
            | nil =>
              rcases hpriv with rfl | ⟨x, _, rfl, hx, _, _⟩
              · simp at hp
              · simp at hp; subst hp; exact not_extlang_of_privHead hx
        · simp at hp; subst hp; exact not_extlang_of_region hrg
      · simp at hp; subst hp; exact not_extlang_of_script hsc
    have head_after_script : ∀ p,
        (region ++ variants ++ exts.flatten ++ priv).head? = some p →
        isBCP47Script p = false := by
      intro p hp
      rcases hregion with rfl | ⟨rg, rfl, hrg⟩
      · cases variants with
        | cons v vs => simp at hp; subst hp; exact not_script_of_variant (hvars v (List.mem_cons_self ..))
        | nil =>
          cases exts with
          | cons e es =>
            rcases hexts e (List.mem_cons_self ..) with ⟨sig, _, rfl, hsig, _, _⟩
            simp at hp; subst hp; exact not_script_of_singleton hsig
          | nil =>
            rcases hpriv with rfl | ⟨x, _, rfl, hx, _, _⟩
            · simp at hp
            · simp at hp; subst hp; exact not_script_of_privHead hx
      · simp at hp; subst hp; exact not_script_of_region hrg
    have head_after_region : ∀ p,
        (variants ++ exts.flatten ++ priv).head? = some p →
        isBCP47Region p = false := by
      intro p hp
      cases variants with
      | cons v vs => simp at hp; subst hp; exact not_region_of_variant (hvars v (List.mem_cons_self ..))
      | nil =>
        cases exts with
        | cons e es =>
          rcases hexts e (List.mem_cons_self ..) with ⟨sig, _, rfl, hsig, _, _⟩
          simp at hp; subst hp; exact not_region_of_singleton hsig
        | nil =>
          rcases hpriv with rfl | ⟨x, _, rfl, hx, _, _⟩
          · simp at hp
          · simp at hp; subst hp; exact not_region_of_privHead hx
    have head_after_variants : ∀ p,
        (exts.flatten ++ priv).head? = some p →
        isBCP47Variant p = false := by
      intro p hp
      cases exts with
      | cons e es =>
        rcases hexts e (List.mem_cons_self ..) with ⟨sig, _, rfl, hsig, _, _⟩
        simp at hp; subst hp; exact not_variant_of_singleton hsig
      | nil =>
        rcases hpriv with rfl | ⟨x, _, rfl, hx, _, _⟩
        · simp at hp
        · simp at hp; subst hp; exact not_variant_of_privHead hx
    -- Now step through each component cleanly
    have hrest_step :
        (let r1 := script ++ region ++ variants ++ exts.flatten ++ priv
         let r2 := match r1 with | p :: rest' => if isBCP47Script p then rest' else r1 | [] => []
         let r3 := match r2 with | p :: rest' => if isBCP47Region p then rest' else r2 | [] => []
         let r4 := parseBCP47Variants r3
         match parseBCP47Extensions r4 with
         | none => false
         | some r5 => isBCP47PrivateUse r5) = true := by
      let r1 := script ++ region ++ variants ++ exts.flatten ++ priv
      have hr2 : (match r1 with
          | p :: rest' => if isBCP47Script p then rest' else r1
          | [] => []) = region ++ variants ++ exts.flatten ++ priv := by
        dsimp only [r1]
        rcases hscript with rfl | ⟨sc, rfl, hsc⟩
        · simp only [List.nil_append]
          cases h : region ++ variants ++ exts.flatten ++ priv with
          | nil => rfl
          | cons p ps =>
            dsimp only
            rw [ite_eq_right (by rw [head_after_script p (by rw [h]; rfl)]; decide)]
        · simp only [List.cons_append, List.nil_append]
          rw [ite_eq_left ((isBCP47Script_iff sc).mpr hsc)]
      let r2' := region ++ variants ++ exts.flatten ++ priv
      have hr3 : (match r2' with
          | p :: rest' => if isBCP47Region p then rest' else r2'
          | [] => []) = variants ++ exts.flatten ++ priv := by
        dsimp only [r2']
        rcases hregion with rfl | ⟨rg, rfl, hrg⟩
        · simp only [List.nil_append]
          cases h : variants ++ exts.flatten ++ priv with
          | nil => rfl
          | cons p ps =>
            dsimp only
            rw [ite_eq_right (by rw [head_after_region p (by rw [h]; rfl)]; decide)]
        · simp only [List.cons_append, List.nil_append]
          rw [ite_eq_left ((isBCP47Region_iff rg).mpr hrg)]
      have hr4 : parseBCP47Variants (variants ++ exts.flatten ++ priv) = exts.flatten ++ priv := by
        rw [List.append_assoc]
        exact parseBCP47Variants_append hvars head_after_variants
      dsimp only
      rw [show (match script ++ region ++ variants ++ exts.flatten ++ priv with
            | p :: rest' => if isBCP47Script p then rest' else script ++ region ++ variants ++ exts.flatten ++ priv
            | [] => []) = region ++ variants ++ exts.flatten ++ priv from hr2]
      rw [show (match region ++ variants ++ exts.flatten ++ priv with
            | p :: rest' => if isBCP47Region p then rest' else region ++ variants ++ exts.flatten ++ priv
            | [] => []) = variants ++ exts.flatten ++ priv from hr3]
      rw [hr4, parseBCP47Extensions_append hexts hpriv]
      exact (isBCP47PrivateUse_iff priv).mpr hpriv
    rcases hlang with ⟨primary, ext, rfl, hprim, hext⟩ | ⟨primary, rfl, hprim⟩
    · simp only [allParts, List.cons_append, List.append_assoc]
      have h23 : isSubtag isAsciiAlpha 2 3 primary = true :=
        (isSubtag_iff isAsciiAlpha_iff 2 3 primary).mpr hprim
      rw [ite_eq_left h23]
      have hext_eq : parseBCP47Extlangs 3
          (ext ++ (script ++ (region ++ (variants ++ (exts.flatten ++ priv))))) =
          script ++ region ++ variants ++ exts.flatten ++ priv := by
        have hstop' : ∀ p, (script ++ (region ++ (variants ++ (exts.flatten ++ priv)))).head? = some p →
            isSubtag isAsciiAlpha 3 3 p = false := by
          intro p hp
          apply head_after_lang p
          simpa [List.append_assoc] using hp
        have hleExt : ext.length ≤ 3 := by
          rcases hext with rfl | ⟨_, hle, _⟩
          · simp
          · exact hle
        have hallExt : ∀ s ∈ ext, Subtag IsAsciiAlpha 3 3 s := by
          rcases hext with rfl | ⟨_, _, ha⟩
          · simp
          · exact ha
        rw [parseBCP47Extlangs_append hleExt hallExt hstop']
        simp [List.append_assoc]
      dsimp only
      rw [hext_eq]
      exact hrest_step
    · simp only [allParts, List.cons_append, List.nil_append, List.append_assoc]
      have h23 : isSubtag isAsciiAlpha 2 3 primary = false := by
        rw [Bool.eq_false_iff]; intro h'
        have := ((isSubtag_iff isAsciiAlpha_iff 2 3 primary).mp h').2.1
        have := hprim.1; omega
      have h48 : isSubtag isAsciiAlpha 4 8 primary = true :=
        (isSubtag_iff isAsciiAlpha_iff 4 8 primary).mpr hprim
      rw [ite_eq_right (by rw [h23]; decide), ite_eq_left h48]
      dsimp only
      have happ : script ++ (region ++ (variants ++ (exts.flatten ++ priv))) =
          script ++ region ++ variants ++ exts.flatten ++ priv := by
        simp [List.append_assoc]
      rw [happ]
      exact hrest_step

private theorem toAsciiLowerChar_eq (c : Char) :
    FunctionalSyntax.toAsciiLowerChar c = FunctionalSyntaxSpec.toAsciiLowerChar c := by
  simp [FunctionalSyntax.toAsciiLowerChar, FunctionalSyntaxSpec.toAsciiLowerChar]

private theorem bcp47Grandfathered_eq :
    FunctionalSyntax.bcp47Grandfathered = FunctionalSyntaxSpec.bcp47Grandfathered := rfl

theorem isBCP47GrandfatheredChars_iff (cs : List Char) :
    isBCP47GrandfatheredChars cs = true ↔ IsBCP47Grandfathered cs := by
  unfold isBCP47GrandfatheredChars IsBCP47Grandfathered
  rw [List.any_eq_true, bcp47Grandfathered_eq]
  constructor
  · rintro ⟨g, hg, heq⟩
    refine ⟨g, hg, ?_⟩
    have hmap : cs.map FunctionalSyntaxSpec.toAsciiLowerChar =
        cs.map FunctionalSyntax.toAsciiLowerChar := by
      congr 1; funext c; exact (toAsciiLowerChar_eq c).symm
    rw [hmap]
    exact beq_iff_eq.mp heq
  · rintro ⟨g, hg, heq⟩
    refine ⟨g, hg, beq_iff_eq.mpr ?_⟩
    have hmap : cs.map FunctionalSyntax.toAsciiLowerChar =
        cs.map FunctionalSyntaxSpec.toAsciiLowerChar := by
      congr 1; funext c; exact toAsciiLowerChar_eq c
    rw [hmap]; exact heq

theorem isBCP47StandalonePrivateUse_iff (cs : List Char) :
    isBCP47StandalonePrivateUse cs = true ↔
      ∃ priv, IsBCP47PrivateUse priv ∧ cs = JoinHyphen priv := by
  unfold isBCP47StandalonePrivateUse
  constructor
  · intro h
    cases hsp : splitHyphen cs with
    | nil => rw [hsp] at h; simp at h
    | cons x tl =>
      cases tl with
      | nil => rw [hsp] at h; simp at h
      | cons q rest =>
        rw [hsp] at h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h
        obtain ⟨⟨hx, hq⟩, hrest⟩ := h
        have hjoin : cs = JoinHyphen (x :: q :: rest) := by
          have := joinHyphen_splitHyphen cs; rw [hsp] at this; exact this.symm
        refine ⟨x :: q :: rest, ⟨x, q :: rest, rfl, hx, List.cons_ne_nil _ _, ?_⟩, hjoin⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact (isSubtag_iff isAsciiAlphanum_iff 1 8 s).mp hq
        · exact (isSubtag_iff isAsciiAlphanum_iff 1 8 s).mp (hrest s hs)
  · rintro ⟨priv, ⟨x, rest, rfl, hx, hne, hall⟩, rfl⟩
    have hparts_ne : ∀ p ∈ x :: rest, '-' ∉ p := by
      intro p hp hmem
      rcases List.mem_cons.mp hp with rfl | hp
      · rcases hx with rfl | rfl <;> simp at hmem
      · rcases (hall p hp).2.2 '-' hmem with (h1 | h1) | h1
        · exact absurd h1.1 (by decide)
        · exact absurd h1.1 (by decide)
        · exact absurd h1.1 (by decide)
    have hsp : splitHyphen (JoinHyphen (x :: rest)) = x :: rest :=
      splitHyphen_joinHyphen (List.cons_ne_nil _ _) hparts_ne
    rw [hsp]
    cases rest with
    | nil => exact False.elim (hne rfl)
    | cons q qs =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true]
      exact ⟨⟨hx, (isSubtag_iff isAsciiAlphanum_iff 1 8 q).mpr (hall q (List.mem_cons_self ..))⟩,
        fun s hs => (isSubtag_iff isAsciiAlphanum_iff 1 8 s).mpr (hall s (List.mem_cons_of_mem _ hs))⟩

theorem isBCP47LanguageTagChars_iff (cs : List Char) :
    isBCP47LanguageTagChars cs = true ↔ IsBCP47LanguageTag cs := by
  unfold isBCP47LanguageTagChars IsBCP47LanguageTag
  simp only [Bool.or_eq_true, isBCP47LangTagChars_iff, isBCP47StandalonePrivateUse_iff,
    isBCP47GrandfatheredChars_iff, or_assoc]

/-! ### 4. Scanner Helper Specifications -/

theorem dropWhileWS_spec (cs : List Char) :
    ∃ w, cs = w ++ dropWhileWS cs ∧
      (∀ c ∈ w, IsWS c) ∧
      (∀ c, (dropWhileWS cs).head? = some c → ¬ IsWS c) := by
  induction cs with
  | nil => exact ⟨[], rfl, by simp, by simp [dropWhileWS]⟩
  | cons c rest ih =>
    simp only [dropWhileWS]
    by_cases hc : isWSChar c = true
    · rw [ite_eq_left hc]
      obtain ⟨w, heq, hall, hstop⟩ := ih
      refine ⟨c :: w, by simp only [List.cons_append, ← heq], ?_, hstop⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (isWSChar_iff x).mp hc
      · exact hall x hx
    · rw [ite_eq_right hc]
      refine ⟨[], rfl, by simp, ?_⟩
      intro x hx; simp at hx; subst hx
      intro hws; exact hc ((isWSChar_iff c).mpr hws)

theorem skipCommentChars_iff (cs rem : List Char) :
    skipCommentChars cs = .ok rem ↔
      ∃ body, cs = body ++ rem ∧
        (∀ c ∈ body, IsXMLChar c ∧ c ≠ '\n' ∧ c ≠ '\r') ∧
        (∀ c, rem.head? = some c → c = '\n' ∨ c = '\r') := by
  induction cs with
  | nil =>
    simp only [skipCommentChars, Except.ok.injEq]
    constructor
    · rintro rfl; exact ⟨[], rfl, by simp, by simp⟩
    · rintro ⟨body, heq, _, _⟩
      cases body with
      | nil => simpa using heq.symm
      | cons _ _ => simp at heq
  | cons c rest ih =>
    simp only [skipCommentChars]
    by_cases hnl : c = '\n' ∨ c = '\r'
    · have hcond : (c == '\n' || c == '\r') = true := by
        rcases hnl with rfl | rfl <;> decide
      rw [ite_eq_left hcond]
      simp only [Except.ok.injEq]
      constructor
      · rintro rfl; exact ⟨[], rfl, by simp, fun x hx => by simp at hx; subst hx; exact hnl⟩
      · rintro ⟨body, heq, hbody, _⟩
        cases body with
        | nil =>
          simp only [List.nil_append] at heq
          exact heq
        | cons b bs =>
          injection heq with h0 _; subst h0
          have ⟨_, h1, h2⟩ := hbody c (List.mem_cons_self ..)
          rcases hnl with rfl | rfl
          · exact False.elim (h1 rfl)
          · exact False.elim (h2 rfl)
    · have hcond : (c == '\n' || c == '\r') = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun h => hnl (Or.inl h), fun h => hnl (Or.inr h)⟩
      rw [ite_eq_right (by rw [hcond]; decide)]
      by_cases hxml : isXMLChar c = true
      · rw [ite_eq_left hxml, ih]
        constructor
        · rintro ⟨body, heq, hbody, hstop⟩
          refine ⟨c :: body, by rw [heq]; rfl, ?_, hstop⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨(isXMLChar_iff x).mp hxml,
              fun h => hnl (Or.inl h), fun h => hnl (Or.inr h)⟩
          · exact hbody x hx
        · rintro ⟨body, heq, hbody, hstop⟩
          cases body with
          | nil =>
            simp at heq; subst heq
            exact False.elim (hnl (hstop c rfl))
          | cons b bs =>
            injection heq with h0 htl; subst h0
            exact ⟨bs, htl, fun x hx => hbody x (List.mem_cons_of_mem _ hx), hstop⟩
      · rw [ite_eq_right hxml]
        constructor
        · intro h; cases h
        · rintro ⟨body, heq, hbody, hstop⟩
          cases body with
          | nil =>
            simp at heq; subst heq
            exact False.elim (hnl (hstop c rfl))
          | cons b bs =>
            injection heq with h0 _; subst h0
            exact False.elim (hxml ((isXMLChar_iff c).mpr (hbody c (List.mem_cons_self ..)).1))

theorem scanIRIChars_iff (acc cs iri rem : List Char) :
    scanIRIChars acc cs = .ok (iri, rem) ↔
      ∃ body, cs = body ++ '>' :: rem ∧ (∀ c ∈ body, c ≠ '>') ∧ iri = acc.reverse ++ body := by
  induction cs generalizing acc with
  | nil =>
    simp only [scanIRIChars]
    constructor
    · intro h; cases h
    · rintro ⟨body, heq, _, _⟩
      cases body <;> simp at heq
  | cons c rest ih =>
    simp only [scanIRIChars]
    by_cases hgt : c = '>'
    · subst hgt
      simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨[], rfl, by simp, by simp⟩
      · rintro ⟨body, heq, hno, hiri⟩
        cases body with
        | nil =>
          injection heq with _ htl; subst htl
          exact ⟨by simpa using hiri.symm, rfl⟩
        | cons b bs =>
          injection heq with h0 _; subst h0
          exact False.elim (hno '>' (List.mem_cons_self ..) rfl)
    · rw [ite_eq_right (by simp [hgt]), ih]
      constructor
      · rintro ⟨body, heq, hno, hiri⟩
        refine ⟨c :: body, by rw [heq]; rfl, ?_,
          by simpa [List.reverse_cons, List.append_assoc] using hiri⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hgt
        · exact hno x hx
      · rintro ⟨body, heq, hno, hiri⟩
        cases body with
        | nil =>
          injection heq with h0 _; exact False.elim (hgt h0)
        | cons b bs =>
          injection heq with h0 htl; subst h0
          refine ⟨bs, htl, fun x hx => hno x (List.mem_cons_of_mem _ hx), ?_⟩
          simpa [List.reverse_cons, List.append_assoc] using hiri

theorem scanQuotedChars_iff_aux (n : Nat) :
    ∀ {acc cs val rem : List Char}, cs.length ≤ n →
      (scanQuotedChars acc cs = .ok (val, rem) ↔
        ∃ raw valBody, cs = raw ++ '"' :: rem ∧ QuotedStringBody raw valBody ∧
          val = acc.reverse ++ valBody) := by
  induction n with
  | zero =>
    intro acc cs val rem hlen
    cases cs with
    | nil =>
      simp only [scanQuotedChars]
      constructor
      · intro h; cases h
      · rintro ⟨raw, _, heq, _, _⟩; cases raw <;> simp at heq
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro acc cs val rem hlen
    cases cs with
    | nil =>
      simp only [scanQuotedChars]
      constructor
      · intro h; cases h
      · rintro ⟨raw, _, heq, _, _⟩; cases raw <;> simp at heq
    | cons c rest =>
      unfold scanQuotedChars
      by_cases hq : c = '"'
      · subst hq
        simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨[], [], rfl, .nil, by simp⟩
        · rintro ⟨raw, valBody, heq, hbody, hval⟩
          cases hbody with
          | nil =>
            injection heq with _ htl; subst htl
            exact ⟨by simpa using hval.symm, rfl⟩
          | plain _ hneq _ _ => injection heq with h0 _; exact False.elim (hneq h0.symm)
          | escQuote _ => injection heq with h0 _; cases h0
          | escBackslash _ => injection heq with h0 _; cases h0
      · rw [ite_eq_right (by simp [hq])]
        by_cases hbs : c = '\\'
        · subst hbs
          simp only [beq_self_eq_true, ↓reduceIte]
          cases rest with
          | nil =>
            simp only
            constructor
            · intro h; cases h
            · rintro ⟨raw, _, heq, hbody, _⟩
              cases hbody with
              | nil => cases heq
              | plain _ _ hneq _ => injection heq with h0 _; exact False.elim (hneq h0.symm)
              | escQuote _ => simp at heq
              | escBackslash _ => simp at heq
          | cons d rest' =>
            dsimp only
            by_cases hdq : d = '"'
            · subst hdq
              have ih' := ih (acc := '"' :: acc) (cs := rest') (val := val) (rem := rem)
                (by simp only [List.length_cons] at hlen; omega)
              simp only [beq_self_eq_true, ↓reduceIte]
              rw [ih']
              constructor
              · rintro ⟨raw, valBody, heq, hbody, hval⟩
                exact ⟨'\\' :: '"' :: raw, '"' :: valBody, by rw [heq]; rfl, .escQuote hbody,
                  by simpa [List.reverse_cons, List.append_assoc] using hval⟩
              · rintro ⟨raw, valBody, heq, hbody, hval⟩
                cases hbody with
                | nil => cases heq
                | plain _ _ hneq _ => injection heq with h0 _; exact False.elim (hneq h0.symm)
                | escQuote hbody' =>
                  injection heq with _ h2; injection h2 with _ htl
                  exact ⟨_, _, htl, hbody',
                    by simpa [List.reverse_cons, List.append_assoc] using hval⟩
                | escBackslash _ => injection heq with _ h2; cases h2
            · rw [ite_eq_right (by simp [hdq])]
              by_cases hdbs : d = '\\'
              · subst hdbs
                have ih' := ih (acc := '\\' :: acc) (cs := rest') (val := val) (rem := rem)
                  (by simp only [List.length_cons] at hlen; omega)
                simp only [beq_self_eq_true, ↓reduceIte]
                rw [ih']
                constructor
                · rintro ⟨raw, valBody, heq, hbody, hval⟩
                  exact ⟨'\\' :: '\\' :: raw, '\\' :: valBody, by rw [heq]; rfl, .escBackslash hbody,
                    by simpa [List.reverse_cons, List.append_assoc] using hval⟩
                · rintro ⟨raw, valBody, heq, hbody, hval⟩
                  cases hbody with
                  | nil => cases heq
                  | plain _ _ hneq _ => injection heq with h0 _; exact False.elim (hneq h0.symm)
                  | escQuote _ => injection heq with _ h2; cases h2
                  | escBackslash hbody' =>
                    injection heq with _ h2; injection h2 with _ htl
                    exact ⟨_, _, htl, hbody',
                      by simpa [List.reverse_cons, List.append_assoc] using hval⟩
              · rw [ite_eq_right (by simp [hdbs])]
                constructor
                · intro h; cases h
                · rintro ⟨raw, _, heq, hbody, _⟩
                  cases hbody with
                  | nil => cases heq
                  | plain _ _ hneq _ => injection heq with h0 _; exact False.elim (hneq h0.symm)
                  | escQuote _ => injection heq with _ h2; injection h2 with h3 _; exact False.elim (hdq h3)
                  | escBackslash _ => injection heq with _ h2; injection h2 with h3 _; exact False.elim (hdbs h3)
        · rw [ite_eq_right (by simp [hbs])]
          by_cases hxml : isXMLChar c = true
          · have ih' := ih (acc := c :: acc) (cs := rest) (val := val) (rem := rem)
              (by simp only [List.length_cons] at hlen; omega)
            rw [ite_eq_left hxml, ih']
            constructor
            · rintro ⟨raw, valBody, heq, hbody, hval⟩
              exact ⟨c :: raw, c :: valBody, by rw [heq]; rfl,
                .plain ((isXMLChar_iff c).mp hxml) hq hbs hbody,
                by simpa [List.reverse_cons, List.append_assoc] using hval⟩
            · rintro ⟨raw, valBody, heq, hbody, hval⟩
              cases hbody with
              | nil => injection heq with h0 _; exact False.elim (hq h0)
              | plain _ _ _ hbody' =>
                injection heq with h0 htl; subst h0
                exact ⟨_, _, htl, hbody',
                  by simpa [List.reverse_cons, List.append_assoc] using hval⟩
              | escQuote _ => injection heq with h0 _; exact False.elim (hbs h0)
              | escBackslash _ => injection heq with h0 _; exact False.elim (hbs h0)
          · rw [ite_eq_right hxml]
            constructor
            · intro h; cases h
            · rintro ⟨raw, _, heq, hbody, _⟩
              cases hbody with
              | nil => injection heq with h0 _; exact False.elim (hq h0)
              | plain hxc _ _ _ =>
                injection heq with h0 _; subst h0
                exact False.elim (hxml ((isXMLChar_iff c).mpr hxc))
              | escQuote _ => injection heq with h0 _; exact False.elim (hbs h0)
              | escBackslash _ => injection heq with h0 _; exact False.elim (hbs h0)

theorem scanQuotedChars_iff (acc cs val rem : List Char) :
    scanQuotedChars acc cs = .ok (val, rem) ↔
      ∃ raw valBody, cs = raw ++ '"' :: rem ∧ QuotedStringBody raw valBody ∧
        val = acc.reverse ++ valBody :=
  scanQuotedChars_iff_aux cs.length (Nat.le_refl _)

theorem spanLangChars_spec (acc cs : List Char) :
    ∃ mid, cs = mid ++ (spanLangChars acc cs).2 ∧
      (spanLangChars acc cs).1 = acc.reverse ++ mid ∧
      (∀ c ∈ mid, isLangTagChar c = true) ∧
      (∀ c, (spanLangChars acc cs).2.head? = some c → isLangTagChar c = false) := by
  induction cs generalizing acc with
  | nil => exact ⟨[], rfl, by simp [spanLangChars], by simp, by simp [spanLangChars]⟩
  | cons c rest ih =>
    simp only [spanLangChars]
    by_cases hc : isLangTagChar c = true
    · rw [ite_eq_left hc]
      obtain ⟨mid, heq, h1, hall, hstop⟩ := ih (c :: acc)
      refine ⟨c :: mid, by simp only [List.cons_append, ← heq],
        by simpa [List.reverse_cons, List.append_assoc] using h1, ?_, hstop⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact hall x hx
    · rw [ite_eq_right hc]
      refine ⟨[], rfl, by simp, by simp, ?_⟩
      intro x hx; simp at hx; subst hx
      exact Bool.eq_false_iff.mpr hc

theorem spanE2Chars_spec (acc cs : List Char) :
    ∃ mid, cs = mid ++ (spanE2Chars acc cs).2 ∧
      (spanE2Chars acc cs).1 = acc.reverse ++ mid ∧
      (∀ c ∈ mid, IsE2LocalChar c) ∧
      (∀ c, (spanE2Chars acc cs).2.head? = some c → ¬ IsE2LocalChar c) := by
  induction cs generalizing acc with
  | nil => exact ⟨[], rfl, by simp [spanE2Chars], by simp, by simp [spanE2Chars]⟩
  | cons c rest ih =>
    simp only [spanE2Chars]
    by_cases hc : isE2LocalChar c = true
    · rw [ite_eq_left hc]
      obtain ⟨mid, heq, h1, hall, hstop⟩ := ih (c :: acc)
      refine ⟨c :: mid, by simp only [List.cons_append, ← heq],
        by simpa [List.reverse_cons, List.append_assoc] using h1, ?_, hstop⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (isE2LocalChar_iff x).mp hc
      · exact hall x hx
    · rw [ite_eq_right hc]
      refine ⟨[], rfl, by simp, by simp, ?_⟩
      intro x hx; simp at hx; subst hx
      intro he2; exact hc ((isE2LocalChar_iff c).mpr he2)

theorem isBoundaryHead_iff (cs : List Char) :
    isBoundaryHead cs = true ↔
      (cs = [] ∨ StartsWithDelimiter cs ∨
        ∃ c, cs.head? = some c ∧ (IsWS c ∨ c = '#')) := by
  cases cs with
  | nil => simp [isBoundaryHead]
  | cons c rest =>
    simp only [isBoundaryHead, Bool.or_eq_true, isDelimiterChar_iff, isWSChar_iff, beq_iff_eq,
      List.cons_ne_nil, false_or, StartsWithDelimiter, List.head?_cons, Option.some.injEq,
      exists_eq_left', or_assoc]

private theorem splitFirstColon_cons_ne {c : Char} (h : c ≠ ':') (acc rest : List Char) :
    splitFirstColon acc (c :: rest) = splitFirstColon (c :: acc) rest := by
  conv => lhs; unfold splitFirstColon
  split
  · rename_i heq; cases heq
  · rename_i _ heq; injection heq with hc _; exact False.elim (h hc)
  · rename_i _ _ _ heq; injection heq with hc hr; subst hc; subst hr; rfl

theorem splitFirstColon_some_iff (acc w b a : List Char) :
    splitFirstColon acc w = some (b, a) ↔
      ∃ pre, w = pre ++ ':' :: a ∧ (∀ c ∈ pre, c ≠ ':') ∧ b = acc.reverse ++ pre := by
  induction w generalizing acc with
  | nil =>
    simp only [splitFirstColon]
    constructor
    · intro h; cases h
    · rintro ⟨pre, heq, _, _⟩; cases pre <;> simp at heq
  | cons c rest ih =>
    by_cases hcol : c = ':'
    · subst hcol
      simp only [splitFirstColon, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨[], rfl, by simp, by simp⟩
      · rintro ⟨pre, heq, hno, hb⟩
        cases pre with
        | nil =>
          injection heq with _ htl; subst htl
          exact ⟨by simpa using hb.symm, rfl⟩
        | cons p0 p1 =>
          injection heq with h0 _; subst h0
          exact False.elim (hno ':' (List.mem_cons_self ..) rfl)
    · rw [splitFirstColon_cons_ne hcol, ih]
      constructor
      · rintro ⟨pre, heq, hno, hb⟩
        refine ⟨c :: pre, by rw [heq]; rfl, ?_,
          by simpa [List.reverse_cons, List.append_assoc] using hb⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hcol
        · exact hno x hx
      · rintro ⟨pre, heq, hno, hb⟩
        cases pre with
        | nil => injection heq with h0 _; exact False.elim (hcol h0)
        | cons p0 p1 =>
          injection heq with h0 htl; subst h0
          exact ⟨p1, htl, fun x hx => hno x (List.mem_cons_of_mem _ hx),
            by simpa [List.reverse_cons, List.append_assoc] using hb⟩

theorem splitFirstColon_none_iff (acc w : List Char) :
    splitFirstColon acc w = none ↔ ∀ c ∈ w, c ≠ ':' := by
  induction w generalizing acc with
  | nil => simp [splitFirstColon]
  | cons c rest ih =>
    by_cases hcol : c = ':'
    · subst hcol
      simp only [splitFirstColon, reduceCtorEq, false_iff]
      intro h; exact h ':' (List.mem_cons_self ..) rfl
    · rw [splitFirstColon_cons_ne hcol, ih]
      constructor
      · intro h x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hcol
        · exact h x hx
      · intro h x hx; exact h x (List.mem_cons_of_mem _ hx)

/-! ### 5. Structural Properties of `MatchItemR` and `classifyWord` -/

private theorem keyword_all_alpha :
    allKeywords.all (fun k => !k.isEmpty && k.toList.all isAsciiAlpha) = true := by
  decide

private theorem keyword_nonempty {k : String} (hk : k ∈ allKeywords) : k ≠ "" := by
  have h := List.all_eq_true.mp keyword_all_alpha k hk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  intro heq; subst heq; simp at h

private theorem keyword_mem_alpha {k : String} (hk : k ∈ allKeywords) :
    ∀ c ∈ k.toList, IsAsciiAlpha c := by
  have h := List.all_eq_true.mp keyword_all_alpha k hk
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  intro c hc; exact (isAsciiAlpha_iff c).mp (h.2 c hc)

private theorem not_colon_of_keyword {k : String} (hk : k ∈ allKeywords) :
    ∀ c ∈ k.toList, c ≠ ':' := by
  intro c hc hcol; subst hcol
  have ha := keyword_mem_alpha hk ':' hc
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals simp [Char.le_def, UInt32.le_iff_toNat_le] at h1 h2

private theorem not_colon_of_digit {c : Char} (h : IsAsciiDigit c) : c ≠ ':' := by
  intro heq; subst heq; rcases h with ⟨h1, h2⟩
  simp [Char.le_def, UInt32.le_iff_toNat_le] at h1 h2

private theorem not_colon_of_pnPrefix {cs : List Char} (h : IsPNPrefix cs) :
    ∀ c ∈ cs, c ≠ ':' := by
  rcases h with ⟨c0, rest, rfl, h0, htail⟩
  have hnotBase : ∀ c, IsPNCharsBase c → c ≠ ':' := by
    intro c hb heq; subst heq
    rcases hb with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    all_goals simp [Char.le_def, UInt32.le_iff_toNat_le, Char.toNat] at *
  have hnotPN : ∀ c, IsPNChars c → c ≠ ':' := by
    intro c hp heq; subst heq
    rcases hp with ((hb | h_) | hdash | hd | h1 | h2 | h3)
    · exact hnotBase ':' hb rfl
    · cases h_
    · cases hdash
    · exact not_colon_of_digit hd rfl
    · simp [Char.toNat] at h1
    · simp [Char.toNat] at h2
    · simp [Char.toNat] at h3
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hnotBase c h0
  · rcases htail with rfl | ⟨mid, last, rfl, hmid, hlast⟩
    · simp at hc
    · rcases List.mem_append.mp hc with hm | hl
      · rcases hmid c hm with hpn | rfl
        · exact hnotPN c hpn
        · decide
      · simp at hl; subst hl; exact hnotPN c hlast

private theorem not_isPNPrefix_underscore : ¬ IsPNPrefix ['_'] := by
  rintro ⟨c0, rest, heq, h0, _⟩
  injection heq with h1 _; subst h1
  rcases h0 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  all_goals simp [Char.le_def, UInt32.le_iff_toNat_le, Char.toNat] at *

private theorem isE2LocalChar_of_toNat_range {c : Char}
    (hxml : IsXMLChar c)
    (hnotAscii : c.toNat ≠ 0x20 ∧ c.toNat ≠ 0x9 ∧ c.toNat ≠ 0xA ∧ c.toNat ≠ 0xD ∧
      c.toNat ≠ 0x3D ∧ c.toNat ≠ 0x28 ∧ c.toNat ≠ 0x29 ∧ c.toNat ≠ 0x3C ∧
      c.toNat ≠ 0x3E ∧ c.toNat ≠ 0x40 ∧ c.toNat ≠ 0x5E ∧
      c.toNat ≠ 0x22 ∧ c.toNat ≠ 0x23) : IsE2LocalChar c := by
  refine ⟨hxml, ?_, ?_, ?_, ?_⟩
  · intro hw; rcases hw with rfl | rfl | rfl | rfl <;> simp [Char.toNat] at hnotAscii
  · intro hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Char.toNat] at hnotAscii
  · intro he; subst he; simp [Char.toNat] at hnotAscii
  · intro he; subst he; simp [Char.toNat] at hnotAscii

private theorem isE2LocalChar_of_digit {c : Char} (h : IsAsciiDigit c) : IsE2LocalChar c := by
  rcases h with ⟨h1, h2⟩
  have hn1 : 48 ≤ c.toNat := UInt32.le_iff_toNat_le.mp h1
  have hn2 : c.toNat ≤ 57 := UInt32.le_iff_toNat_le.mp h2
  exact isE2LocalChar_of_toNat_range (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
     by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem isE2LocalChar_of_alpha {c : Char} (h : IsAsciiAlpha c) : IsE2LocalChar c := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hn1 : 65 ≤ c.toNat := UInt32.le_iff_toNat_le.mp h1
    have hn2 : c.toNat ≤ 90 := UInt32.le_iff_toNat_le.mp h2
    exact isE2LocalChar_of_toNat_range (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
       by omega, by omega, by omega, by omega, by omega, by omega⟩
  · have hn1 : 97 ≤ c.toNat := UInt32.le_iff_toNat_le.mp h1
    have hn2 : c.toNat ≤ 122 := UInt32.le_iff_toNat_le.mp h2
    exact isE2LocalChar_of_toNat_range (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
       by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem isE2LocalChar_of_ge_128 {c : Char} (hxml : IsXMLChar c) (hge : 128 ≤ c.toNat) :
    IsE2LocalChar c :=
  isE2LocalChar_of_toNat_range hxml
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
     by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem isE2LocalChar_of_pnCharsBase {c : Char} (h : IsPNCharsBase c) : IsE2LocalChar c := by
  rcases h with ha | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact isE2LocalChar_of_alpha ha
  · exact isE2LocalChar_of_ge_128 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega)
  · exact isE2LocalChar_of_ge_128 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega)
  · exact isE2LocalChar_of_ge_128 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega)
  · exact isE2LocalChar_of_ge_128 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega)
  · exact isE2LocalChar_of_ge_128 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega)
  · exact isE2LocalChar_of_ge_128 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega)
  · exact isE2LocalChar_of_ge_128 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega)
  · exact isE2LocalChar_of_ge_128 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega)
  · exact isE2LocalChar_of_ge_128 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega)
  · exact isE2LocalChar_of_ge_128 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))) (by omega)
  · exact isE2LocalChar_of_ge_128 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))) (by omega)
  · exact isE2LocalChar_of_ge_128 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))) (by omega)

private theorem isE2LocalChar_of_pnChars {c : Char} (h : IsPNChars c) : IsE2LocalChar c := by
  rcases h with ((hb | rfl) | rfl | hd | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact isE2LocalChar_of_pnCharsBase hb
  · exact (isE2LocalChar_iff '_').mp rfl
  · exact (isE2LocalChar_iff '-').mp rfl
  · exact isE2LocalChar_of_digit hd
  · exact isE2LocalChar_of_ge_128 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega)
  · exact isE2LocalChar_of_ge_128 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega)
  · exact isE2LocalChar_of_ge_128 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega)

private theorem isE2LocalChar_of_pnPrefix {cs : List Char} (h : IsPNPrefix cs) :
    ∀ c ∈ cs, IsE2LocalChar c := by
  rcases h with ⟨c0, rest, rfl, h0, htail⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact isE2LocalChar_of_pnCharsBase h0
  · rcases htail with rfl | ⟨mid, last, rfl, hmid, hlast⟩
    · simp at hc
    · rcases List.mem_append.mp hc with hm | hl
      · rcases hmid c hm with hpn | rfl
        · exact isE2LocalChar_of_pnChars hpn
        · exact (isE2LocalChar_iff '.').mp rfl
      · simp at hl; subst hl; exact isE2LocalChar_of_pnChars hlast

private theorem isE2LocalChar_colon : IsE2LocalChar ':' := (isE2LocalChar_iff ':').mp rfl
private theorem isE2LocalChar_underscore : IsE2LocalChar '_' := (isE2LocalChar_iff '_').mp rfl

theorem classifyWord_iff {w : List Char} (hne : w ≠ []) (hall : ∀ c ∈ w, IsE2LocalChar c)
    (tok : Token) :
    classifyWord w = .ok tok ↔ MatchItemR (.tok (toTerminal tok)) w := by
  constructor
  · intro h
    unfold classifyWord at h
    cases hs : splitFirstColon [] w with
    | some pair =>
      obtain ⟨before, after⟩ := pair
      rw [hs] at h; dsimp only at h
      obtain ⟨pre, hw, _, hpre⟩ := (splitFirstColon_some_iff [] w before after).mp hs
      simp only [List.reverse_nil, List.nil_append] at hpre; subst hpre
      by_cases hunder : before = ['_']
      · subst hunder
        simp only [beq_self_eq_true, ↓reduceIte] at h
        cases after with
        | nil => simp at h
        | cons a0 as =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
          subst h
          refine ⟨by simp [hw], by intro he; have := congrArg String.toList he; simp at this, ?_⟩
          intro c hc
          rw [String.toList_ofList] at hc
          exact hall c (by rw [hw]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
      · rw [ite_eq_right (by simp [hunder])] at h
        by_cases hpfx : (before.isEmpty || isPNPrefixChars before) = true
        · rw [ite_eq_left hpfx] at h
          have hpfxProp : String.ofList before = "" ∨ IsPNPrefix (String.ofList before).toList := by
            rw [Bool.or_eq_true] at hpfx
            rcases hpfx with hemp | hpn
            · cases before with
              | nil => left; rfl
              | cons _ _ => simp at hemp
            · right; rw [String.toList_ofList]; exact (isPNPrefixChars_iff before).mp hpn
          cases after with
          | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte, Except.ok.injEq] at h
            subst h
            exact ⟨by simp [hw], hpfxProp⟩
          | cons a0 as =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
            subst h
            refine ⟨by simp [hw], hpfxProp,
              by intro he; have := congrArg String.toList he; simp at this, ?_⟩
            intro c hc
            rw [String.toList_ofList] at hc
            exact hall c (by rw [hw]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hc))
        · rw [ite_eq_right hpfx] at h; cases h
    | none =>
      rw [hs] at h; dsimp only at h
      by_cases hdig : w.all isAsciiDigit = true
      · rw [ite_eq_left hdig] at h
        injection h with htok; subst htok
        simp only [toTerminal, MatchItemR, MatchItem]
        exact digitsVal_of_all_digits hne (fun c hc =>
          (isAsciiDigit_iff c).mp (List.all_eq_true.mp hdig c hc))
      · rw [ite_eq_right hdig] at h
        by_cases hkw : isKeyword (String.ofList w) = true
        · rw [ite_eq_left hkw] at h
          injection h with htok; subst htok
          exact ⟨(isKeyword_iff _).mp hkw, by simp⟩
        · rw [ite_eq_right hkw] at h; cases h
  · intro hm
    cases tok with
    | lparen =>
      simp only [toTerminal, MatchItemR, MatchItem] at hm
      have := hall '(' (by rw [hm]; exact List.mem_cons_self ..)
      exact False.elim (this.2.2.1 (Or.inr (Or.inl rfl)))
    | rparen =>
      simp only [toTerminal, MatchItemR, MatchItem] at hm
      have := hall ')' (by rw [hm]; exact List.mem_cons_self ..)
      exact False.elim (this.2.2.1 (Or.inr (Or.inr (Or.inl rfl))))
    | eq =>
      simp only [toTerminal, MatchItemR, MatchItem] at hm
      have := hall '=' (by rw [hm]; exact List.mem_cons_self ..)
      exact False.elim (this.2.2.1 (Or.inl rfl))
    | caret2 =>
      simp only [toTerminal, MatchItemR, MatchItem] at hm
      have := hall '^' (by rw [hm]; exact List.mem_cons_self ..)
      exact False.elim (this.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    | fullIRI iri =>
      rcases hm with ⟨hw, _⟩
      have := hall '<' (by rw [hw]; exact List.mem_cons_self ..)
      exact False.elim (this.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | quotedStr val =>
      rcases hm with ⟨_, hw, _⟩
      have := hall '"' (by rw [hw]; exact List.mem_cons_self ..)
      exact False.elim (this.2.2.2.1 rfl)
    | langTag tag =>
      rcases hm with ⟨hw, _⟩
      have := hall '@' (by rw [hw]; exact List.mem_cons_self ..)
      exact False.elim (this.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    | keyword k =>
      rcases hm with ⟨hk, rfl⟩
      unfold classifyWord
      have hnone : splitFirstColon [] k.toList = none :=
        (splitFirstColon_none_iff [] k.toList).mpr (not_colon_of_keyword hk)
      rw [hnone]
      have hnotdig : k.toList.all isAsciiDigit = false := by
        cases hkl : k.toList with
        | nil =>
          have := keyword_nonempty hk
          exact False.elim (this (by rw [← String.ofList_toList (s := k), hkl]))
        | cons c0 cs =>
          simp only [List.all_cons, Bool.and_eq_false_iff]
          left
          rw [Bool.eq_false_iff]; intro hd
          have ha := keyword_mem_alpha hk c0 (by rw [hkl]; exact List.mem_cons_self ..)
          have hd' := (isAsciiDigit_iff c0).mp hd
          rcases hd' with ⟨d1, d2⟩
          have hn1 : 48 ≤ c0.toNat := UInt32.le_iff_toNat_le.mp d1
          have hn2 : c0.toNat ≤ 57 := UInt32.le_iff_toNat_le.mp d2
          rcases ha with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · have : 65 ≤ c0.toNat := UInt32.le_iff_toNat_le.mp a1; omega
          · have : 97 ≤ c0.toNat := UInt32.le_iff_toNat_le.mp a1; omega
      rw [ite_eq_right (by rw [hnotdig]; decide)]
      dsimp only
      rw [String.ofList_toList, ite_eq_left ((isKeyword_iff k).mpr hk)]
    | nat n =>
      obtain ⟨_, halld, rfl⟩ := all_digits_and_eq_of_digitsVal hm
      unfold classifyWord
      have hnone : splitFirstColon [] w = none :=
        (splitFirstColon_none_iff [] w).mpr (fun c hc => not_colon_of_digit (halld c hc))
      rw [hnone, ite_eq_left (List.all_eq_true.mpr (fun c hc => (isAsciiDigit_iff c).mpr (halld c hc)))]
    | prefixName pfx =>
      rcases hm with ⟨hw, hpfx⟩
      unfold classifyWord
      have hnoCol : ∀ c ∈ pfx.toList, c ≠ ':' := by
        rcases hpfx with rfl | hpn
        · simp
        · exact not_colon_of_pnPrefix hpn
      have hsp : splitFirstColon [] w = some (pfx.toList, []) :=
        (splitFirstColon_some_iff [] w pfx.toList []).mpr ⟨pfx.toList, hw, hnoCol, rfl⟩
      rw [hsp]; dsimp only
      have hne_u : pfx.toList ≠ ['_'] := by
        intro heq
        rcases hpfx with rfl | hpn
        · simp at heq
        · rw [heq] at hpn; exact not_isPNPrefix_underscore hpn
      rw [ite_eq_right (by simp [hne_u])]
      have hcond : (pfx.toList.isEmpty || isPNPrefixChars pfx.toList) = true := by
        rw [Bool.or_eq_true]
        rcases hpfx with rfl | hpn
        · left; rfl
        · right; exact (isPNPrefixChars_iff _).mpr hpn
      rw [ite_eq_left hcond, ite_eq_left (by rfl : [].isEmpty = true), String.ofList_toList]
    | abbrevIRI pfx loc =>
      rcases hm with ⟨hw, hpfx, hlocNe, _⟩
      unfold classifyWord
      have hnoCol : ∀ c ∈ pfx.toList, c ≠ ':' := by
        rcases hpfx with rfl | hpn
        · simp
        · exact not_colon_of_pnPrefix hpn
      have hsp : splitFirstColon [] w = some (pfx.toList, loc.toList) :=
        (splitFirstColon_some_iff [] w pfx.toList loc.toList).mpr ⟨pfx.toList, hw, hnoCol, rfl⟩
      rw [hsp]; dsimp only
      have hne_u : pfx.toList ≠ ['_'] := by
        intro heq
        rcases hpfx with rfl | hpn
        · simp at heq
        · rw [heq] at hpn; exact not_isPNPrefix_underscore hpn
      rw [ite_eq_right (by simp [hne_u])]
      have hcond : (pfx.toList.isEmpty || isPNPrefixChars pfx.toList) = true := by
        rw [Bool.or_eq_true]
        rcases hpfx with rfl | hpn
        · left; rfl
        · right; exact (isPNPrefixChars_iff _).mpr hpn
      have hlocNonEmpty : loc.toList.isEmpty = false := by
        cases h : loc.toList with
        | nil =>
          exact False.elim (hlocNe (by rw [← String.ofList_toList (s := loc), h]))
        | cons _ _ => rfl
      rw [ite_eq_left hcond, ite_eq_right (by rw [hlocNonEmpty]; decide),
        String.ofList_toList, String.ofList_toList]
    | nodeID lid =>
      rcases hm with ⟨hw, hlidNe, _⟩
      unfold classifyWord
      have hsp : splitFirstColon [] w = some (['_'], lid.toList) :=
        (splitFirstColon_some_iff [] w ['_'] lid.toList).mpr
          ⟨['_'], by simpa using hw, by decide, rfl⟩
      rw [hsp]; dsimp only
      simp only [beq_self_eq_true, ↓reduceIte]
      have hlidNonEmpty : lid.toList.isEmpty = false := by
        cases h : lid.toList with
        | nil =>
          exact False.elim (hlidNe (by rw [← String.ofList_toList (s := lid), h]))
        | cons _ _ => rfl
      rw [ite_eq_right (by rw [hlidNonEmpty]; decide), String.ofList_toList]

/-! ### 6. Greedy-Match Classification & Main Lexer Equivalence -/

/-- Every `MatchItemR item w` is nonempty and its first character determines its lexical class. -/
private theorem matchItemR_head_class {item : LexItem} {w : List Char} (hm : MatchItemR item w) :
    match item with
    | .ws => ∃ c rest, w = c :: rest ∧ IsWS c
    | .comment => ∃ rest, w = '#' :: rest
    | .tok .lparen => w = ['(']
    | .tok .rparen => w = [')']
    | .tok .eq => w = ['=']
    | .tok .caret2 => w = ['^', '^']
    | .tok (.fullIRI _) => ∃ rest, w = '<' :: rest
    | .tok (.quotedStr _) => ∃ rest, w = '"' :: rest
    | .tok (.langTag _) => ∃ rest, w = '@' :: rest
    | .tok _ => w ≠ [] ∧ ∀ c ∈ w, IsE2LocalChar c := by
  cases item with
  | ws =>
    rcases hm with ⟨hne, hall⟩
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons c rest => exact ⟨c, rest, rfl, hall c (List.mem_cons_self ..)⟩
  | comment =>
    rcases hm with ⟨body, rfl, _⟩; exact ⟨body, rfl⟩
  | tok t =>
    cases t with
    | lparen | rparen | eq | caret2 => exact hm
    | fullIRI iri => rcases hm with ⟨rfl, _⟩; exact ⟨iri.toList ++ ['>'], rfl⟩
    | quotedStr val => rcases hm with ⟨raw, rfl, _⟩; exact ⟨raw ++ ['"'], rfl⟩
    | langTag tag => rcases hm with ⟨rfl, _⟩; exact ⟨tag.toList, rfl⟩
    | keyword k =>
      rcases hm with ⟨hk, rfl⟩
      refine ⟨fun h => keyword_nonempty hk (by rw [← String.ofList_toList (s := k), h]),
        fun c hc => isE2LocalChar_of_alpha (keyword_mem_alpha hk c hc)⟩
    | nat n =>
      obtain ⟨hne, hall, _⟩ := all_digits_and_eq_of_digitsVal hm
      exact ⟨hne, fun c hc => isE2LocalChar_of_digit (hall c hc)⟩
    | prefixName pfx =>
      rcases hm with ⟨rfl, hpfx⟩
      refine ⟨by cases pfx.toList <;> simp, ?_⟩
      intro c hc
      rcases List.mem_append.mp hc with hm1 | hm2
      · rcases hpfx with rfl | hpn
        · simp at hm1
        · exact isE2LocalChar_of_pnPrefix hpn c hm1
      · simp at hm2; subst hm2; exact isE2LocalChar_colon
    | abbrevIRI pfx loc =>
      rcases hm with ⟨rfl, hpfx, _, hall⟩
      refine ⟨by cases pfx.toList <;> simp, ?_⟩
      intro c hc
      rcases List.mem_append.mp hc with hm1 | hm2
      · rcases hpfx with rfl | hpn
        · simp at hm1
        · exact isE2LocalChar_of_pnPrefix hpn c hm1
      · rcases List.mem_cons.mp hm2 with rfl | hm3
        · exact isE2LocalChar_colon
        · exact hall c hm3
    | nodeID lid =>
      rcases hm with ⟨rfl, _, hall⟩
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact isE2LocalChar_underscore
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact isE2LocalChar_colon
        · exact hall c hc

private theorem isLangTagChar_of_bcp47 {tag : List Char} (h : IsBCP47LangTag tag) :
    tag ≠ [] ∧ ∀ c ∈ tag, isLangTagChar c = true := by
  rcases h with ⟨lang, script, region, variants, exts, priv,
    hlang, hscript, hregion, hvars, hexts, hpriv, rfl⟩
  have hpartChar : ∀ s ∈ lang ++ script ++ region ++ variants ++ exts.flatten ++ priv,
      ∀ c ∈ s, isLangTagChar c = true := by
    intro s hs c hc
    have halnum : IsAsciiAlphanum c → isLangTagChar c = true := fun h => by
      simp [isLangTagChar, isAsciiAlphanum_iff, h]
    simp only [List.mem_append, List.mem_flatten] at hs
    rcases hs with (((((hs | hs) | hs) | hs) | ⟨e, he, hs⟩) | hs)
    · rcases hlang with ⟨p, ext, rfl, hp, hext⟩ | ⟨p, rfl, hp⟩
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact halnum (Or.inl (hp.2.2 c hc))
        · rcases hext with rfl | ⟨_, _, ha⟩
          · simp at hs
          · exact halnum (Or.inl ((ha s hs).2.2 c hc))
      · simp at hs; subst hs; exact halnum (Or.inl (hp.2.2 c hc))
    · rcases hscript with rfl | ⟨sc, rfl, hsc⟩
      · simp at hs
      · simp at hs; subst hs; exact halnum (Or.inl (hsc.2.2 c hc))
    · rcases hregion with rfl | ⟨rg, rfl, hrg⟩
      · simp at hs
      · simp at hs; subst hs
        rcases hrg with hrg | hrg
        · exact halnum (Or.inl (hrg.2.2 c hc))
        · exact halnum (Or.inr (hrg.2.2 c hc))
    · rcases hvars s hs with hv | ⟨d, a, b, c', rfl, hd, ha, hb, hc'⟩
      · exact halnum (hv.2.2 c hc)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact halnum (Or.inr hd)
        · exact halnum ha
        · exact halnum hb
        · exact halnum hc'
    · rcases hexts e he with ⟨sig, rest, rfl, ⟨c0, rfl, hc0, _, _⟩, _, hrest⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · simp at hc; subst hc; exact halnum hc0
      · exact halnum ((hrest s hs).2.2 c hc)
    · rcases hpriv with rfl | ⟨x, rest, rfl, hx, _, hrest⟩
      · simp at hs
      · rcases List.mem_cons.mp hs with rfl | hs
        · rcases hx with rfl | rfl <;> (simp at hc; subst hc; decide)
        · exact halnum ((hrest s hs).2.2 c hc)
  have hjoinChars : ∀ ps : List (List Char),
      (∀ s ∈ ps, ∀ c ∈ s, isLangTagChar c = true) →
      ∀ c ∈ JoinHyphen ps, isLangTagChar c = true := by
    intro ps hp c hc
    induction ps with
    | nil => simp [JoinHyphen] at hc
    | cons p rest ih =>
      cases rest with
      | nil => exact hp p (List.mem_cons_self ..) c hc
      | cons q qs =>
        simp only [JoinHyphen, List.mem_append, List.mem_cons] at hc
        rcases hc with h1 | rfl | h2
        · exact hp p (List.mem_cons_self ..) c h1
        · decide
        · exact ih (fun s hs => hp s (List.mem_cons_of_mem _ hs)) h2
  have hne : JoinHyphen (lang ++ script ++ region ++ variants ++ exts.flatten ++ priv) ≠ [] := by
    have hfirst : ∃ p rest, lang ++ script ++ region ++ variants ++ exts.flatten ++ priv = p :: rest ∧ p ≠ [] := by
      rcases hlang with ⟨p, ext, rfl, hp, _⟩ | ⟨p, rfl, hp⟩
      · refine ⟨p, ext ++ script ++ region ++ variants ++ exts.flatten ++ priv, by simp, ?_⟩
        intro heq; have := hp.1; simp [heq] at this
      · refine ⟨p, script ++ region ++ variants ++ exts.flatten ++ priv, by simp, ?_⟩
        intro heq; have := hp.1; simp [heq] at this
    rcases hfirst with ⟨p, rest, heq, hpne⟩
    rw [heq]
    cases rest with
    | nil => exact hpne
    | cons q qs =>
      simp only [JoinHyphen]
      intro h; cases p <;> simp at h hpne
  exact ⟨hne, hjoinChars _ hpartChar⟩

private theorem isLangTagChar_of_bcp47LanguageTag {tag : List Char}
    (h : IsBCP47LanguageTag tag) :
    tag ≠ [] ∧ ∀ c ∈ tag, isLangTagChar c = true := by
  have hjoinChars : ∀ ps : List (List Char),
      (∀ s ∈ ps, ∀ c ∈ s, isLangTagChar c = true) →
      ∀ c ∈ JoinHyphen ps, isLangTagChar c = true := by
    intro ps hp c hc
    induction ps with
    | nil => simp [JoinHyphen] at hc
    | cons p rest ih =>
      cases rest with
      | nil => exact hp p (List.mem_cons_self ..) c hc
      | cons q qs =>
        simp only [JoinHyphen, List.mem_append, List.mem_cons] at hc
        rcases hc with h1 | rfl | h2
        · exact hp p (List.mem_cons_self ..) c h1
        · decide
        · exact ih (fun s hs => hp s (List.mem_cons_of_mem _ hs)) h2
  rcases h with hlt | ⟨priv, ⟨x, rest, rfl, hx, hne, hall⟩, rfl⟩ | ⟨g, hg, hmap⟩
  · exact isLangTagChar_of_bcp47 hlt
  · have hne' : JoinHyphen (x :: rest) ≠ [] := by
      cases rest with
      | nil => exact False.elim (hne rfl)
      | cons _ _ => rcases hx with rfl | rfl <;> simp [JoinHyphen]
    refine ⟨hne', hjoinChars (x :: rest) ?_⟩
    intro s hs c hc
    rcases List.mem_cons.mp hs with rfl | hs
    · rcases hx with rfl | rfl <;> (simp at hc; subst hc; decide)
    · simp [isLangTagChar, isAsciiAlphanum_iff, (hall s hs).2.2 c hc]
  · have hgAll : ∀ g' ∈ FunctionalSyntaxSpec.bcp47Grandfathered,
        g'.toList ≠ [] ∧ ∀ d ∈ g'.toList, isLangTagChar d = true := by decide
    have ⟨hgNe, hgChars⟩ := hgAll g hg
    have htagNe : tag ≠ [] := by
      intro h0; subst h0; exact hgNe hmap.symm
    refine ⟨htagNe, fun c hc => ?_⟩
    have hmem : FunctionalSyntaxSpec.toAsciiLowerChar c ∈ g.toList := by
      rw [← hmap]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
    have hd := hgChars _ hmem
    unfold FunctionalSyntaxSpec.toAsciiLowerChar at hd
    by_cases hup : 'A' ≤ c ∧ c ≤ 'Z'
    · simp only [isLangTagChar, isAsciiAlphanum, isAsciiAlpha, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      exact Or.inl (Or.inl (Or.inl hup))
    · rw [ite_eq_right (fun h => False.elim (hup h))] at hd; exact hd

private theorem not_isLangTagChar_boundary {c : Char}
    (hb : IsDelimiter c ∨ IsWS c ∨ c = '#') : isLangTagChar c = false := by
  rcases hb with hd | hw | rfl
  · rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases hw with rfl | rfl | rfl | rfl <;> decide
  · decide

private theorem not_isE2LocalChar_boundary {c : Char}
    (hb : IsDelimiter c ∨ IsWS c ∨ c = '#') : ¬ IsE2LocalChar c := by
  intro he
  rcases hb with hd | hw | rfl
  · exact he.2.2.1 hd
  · exact he.2.1 hw
  · exact he.2.2.2.2 rfl

private theorem not_gt_of_isAbsoluteIRI {cs : List Char} (h : IsAbsoluteIRI cs) :
    ∀ c ∈ cs, c ≠ '>' := by
  rcases h with ⟨c0, sRest, tail, rfl, h0, hs, ht⟩
  intro c hc heq; subst heq
  rcases List.mem_cons.mp hc with h1 | h1
  · rcases h0 with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [← h1] at a1; simp [Char.le_def, UInt32.le_iff_toNat_le] at a1
    · rw [← h1] at a1; simp [Char.le_def, UInt32.le_iff_toNat_le] at a1
  · rcases List.mem_append.mp h1 with h2 | h2
    · have := hs '>' h2
      rcases this with ((⟨a1, a2⟩ | ⟨a1, a2⟩) | ⟨a1, a2⟩) | h3 | h3 | h3
      · simp [Char.le_def, UInt32.le_iff_toNat_le] at a1
      · simp [Char.le_def, UInt32.le_iff_toNat_le] at a1
      · simp [Char.le_def, UInt32.le_iff_toNat_le] at a2
      · cases h3
      · cases h3
      · cases h3
    · rcases List.mem_cons.mp h2 with h3 | h3
      · cases h3
      · exact (ht '>' h3).2.2.2.1 rfl

private theorem prefix_of_quotedStringBody {r1 r2 v1 v2 s1 s2 : List Char}
    (h1 : QuotedStringBody r1 v1) (h2 : QuotedStringBody r2 v2)
    (heq : r1 ++ '"' :: s1 = r2 ++ '"' :: s2) : r1 = r2 := by
  induction h1 generalizing r2 v2 with
  | nil =>
    cases h2 with
    | nil => rfl
    | plain _ hq _ _ => injection heq with h0 _; exact False.elim (hq h0.symm)
    | escQuote _ => cases heq
    | escBackslash _ => cases heq
  | plain _ hq hbs _ ih =>
    cases h2 with
    | nil => injection heq with h0 _; exact False.elim (hq h0)
    | plain _ _ _ h2' =>
      injection heq with h0 htl; subst h0; exact congrArg _ (ih h2' htl)
    | escQuote _ => injection heq with h0 _; exact False.elim (hbs h0)
    | escBackslash _ => injection heq with h0 _; exact False.elim (hbs h0)
  | escQuote _ ih =>
    cases h2 with
    | nil => cases heq
    | plain _ _ hbs _ => injection heq with h0 _; exact False.elim (hbs h0.symm)
    | escQuote h2' =>
      injection heq with _ h2''; injection h2'' with _ htl
      exact congrArg ('\\' :: '"' :: ·) (ih h2' htl)
    | escBackslash _ => injection heq with _ h2''; cases h2''
  | escBackslash _ ih =>
    cases h2 with
    | nil => cases heq
    | plain _ _ hbs _ => injection heq with h0 _; exact False.elim (hbs h0.symm)
    | escQuote _ => injection heq with _ h2''; cases h2''
    | escBackslash h2' =>
      injection heq with _ h2''; injection h2'' with _ htl
      exact congrArg ('\\' :: '\\' :: ·) (ih h2' htl)

private theorem not_endsWithDelimiter_of_no_delim {w : List Char}
    (h : ∀ c ∈ w, ¬ IsDelimiter c) : ¬ EndsWithDelimiter w := by
  rintro ⟨c, hlast, hd⟩
  exact h c (List.mem_of_getLast? hlast) hd

private theorem matchItemR_head_char {item : LexItem} {w rest' rest0 : List Char} {c0 : Char}
    (heq : c0 :: rest0 = w ++ rest') (hm : MatchItemR item w) :
    match item with
    | .ws => IsWS c0
    | .comment => c0 = '#'
    | .tok .lparen => c0 = '('
    | .tok .rparen => c0 = ')'
    | .tok .eq => c0 = '='
    | .tok .caret2 => c0 = '^'
    | .tok (.fullIRI _) => c0 = '<'
    | .tok (.quotedStr _) => c0 = '"'
    | .tok (.langTag _) => c0 = '@'
    | .tok _ => IsE2LocalChar c0 := by
  cases item with
  | ws =>
    obtain ⟨c, r, rfl, hc⟩ := matchItemR_head_class hm
    injection heq with h0 _; subst h0; exact hc
  | comment =>
    obtain ⟨r, rfl⟩ := matchItemR_head_class hm
    injection heq
  | tok t =>
    cases t with
    | lparen | rparen | eq | caret2 =>
      have h := matchItemR_head_class hm; rw [h] at heq; injection heq
    | fullIRI _ | quotedStr _ | langTag _ =>
      obtain ⟨r, rfl⟩ := matchItemR_head_class hm; injection heq
    | keyword _ | nat _ | prefixName _ | abbrevIRI _ _ | nodeID _ =>
      obtain ⟨hne, hall⟩ := matchItemR_head_class hm
      cases w with
      | nil => exact False.elim (hne rfl)
      | cons d ds =>
        injection heq with h0 _; subst h0
        exact hall c0 (List.mem_cons_self ..)

private theorem not_matchItemR_tok_of_ws_or_hash {t : Terminal} {w rest0 rest' : List Char}
    {c0 : Char} (heq : c0 :: rest0 = w ++ rest') (hm : MatchItemR (.tok t) w)
    (hsep : IsWS c0 ∨ c0 = '#') : False := by
  have hc := matchItemR_head_char heq hm
  cases t with
  | lparen | rparen | eq | caret2 | fullIRI _ | quotedStr _ | langTag _ =>
    subst hc; rcases hsep with hw | h
    · rcases hw with hw | hw | hw | hw <;> cases hw
    · cases h
  | keyword _ | nat _ | prefixName _ | abbrevIRI _ _ | nodeID _ =>
    rcases hsep with hw | rfl
    · exact hc.2.1 hw
    · exact hc.2.2.2.2 rfl

private theorem tokenizesR_emit_boundary {cs w rest : List Char} {t : Terminal} {ts : List Terminal}
    (hgm : GreedyMatchR cs (.tok t) w rest)
    (hnd : ¬ EndsWithDelimiter w)
    (htok : TokenizesR rest ts)
    (hb : isBoundaryHead rest = true) : TokenizesR cs (t :: ts) := by
  rw [isBoundaryHead_iff] at hb
  rcases hb with rfl | hdel | ⟨c, hhd, hsep⟩
  · exact .emitNoSep hgm (Or.inr (Or.inl rfl)) htok
  · exact .emitNoSep hgm (Or.inr (Or.inr hdel)) htok
  · cases rest with
    | nil => simp at hhd
    | cons c0 rest0 =>
      simp at hhd; subst hhd
      have hne : (c0 :: rest0) ≠ [] := List.cons_ne_nil _ _
      have hndel : ¬ StartsWithDelimiter (c0 :: rest0) := by
        rintro ⟨d, h1, hd⟩; simp at h1; subst h1
        rcases hsep with hw | rfl
        · rcases hw with rfl | rfl | rfl | rfl <;>
            rcases hd with hd | hd | hd | hd | hd | hd | hd <;> cases hd
        · rcases hd with hd | hd | hd | hd | hd | hd | hd <;> cases hd
      cases htok with
      | skipWS hgmSep htok' =>
        exact .emitWithSep hgm hnd hne hndel (Or.inl rfl) hgmSep htok'
      | skipComment hgmSep htok' =>
        exact .emitWithSep hgm hnd hne hndel (Or.inr rfl) hgmSep htok'
      | emitNoSep hgm2 _ _ =>
        exact False.elim (not_matchItemR_tok_of_ws_or_hash hgm2.1 hgm2.2.1 hsep)
      | emitWithSep hgm2 _ _ _ _ _ _ =>
        exact False.elim (not_matchItemR_tok_of_ws_or_hash hgm2.1 hgm2.2.1 hsep)

private theorem greedyMatchR_ws {c : Char} {rest : List Char} (hc : IsWS c) :
    ∃ w, GreedyMatchR (c :: rest) .ws w (dropWhileWS rest) := by
  obtain ⟨w, heq, hall, hstop⟩ := dropWhileWS_spec rest
  refine ⟨c :: w, congrArg (c :: ·) heq, ⟨List.cons_ne_nil _ _, fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx; exact hc; exact hall x hx⟩, ?_⟩
  intro item' w' rest' heq' hm'
  cases item' with
  | ws =>
    rcases hm' with ⟨_, hall'⟩
    exact Nat.le_of_not_lt fun hgt => by
      have heq2 : (c :: w) ++ dropWhileWS rest = w' ++ rest' :=
        (congrArg (c :: ·) heq).symm.trans heq'
      rcases List.append_eq_append_iff.mp heq2 with ⟨s, h1, h2⟩ | ⟨s, h1, _⟩
      · cases s with
        | nil => rw [List.append_nil] at h1; rw [h1] at hgt; exact Nat.lt_irrefl _ hgt
        | cons d ds =>
          have hd : IsWS d := hall' d (by rw [h1]; exact List.mem_append_right _ (List.mem_cons_self ..))
          exact hstop d (by rw [h2]; rfl) hd
      · have := congrArg List.length h1; simp at hgt this; omega
  | comment =>
    have h := matchItemR_head_char heq' hm'
    subst h; rcases hc with h | h | h | h <;> cases h
  | tok t' =>
    exact False.elim (not_matchItemR_tok_of_ws_or_hash heq' hm' (Or.inl hc))

private theorem greedyMatchR_comment {rest rem : List Char}
    (hc : skipCommentChars rest = .ok rem) :
    ∃ w, GreedyMatchR ('#' :: rest) .comment w rem := by
  obtain ⟨body, heq, hbody, hstop⟩ := (skipCommentChars_iff rest rem).mp hc
  refine ⟨'#' :: body, congrArg ('#' :: ·) heq, ⟨body, rfl, hbody⟩, ?_⟩
  intro item' w' rest' heq' hm'
  cases item' with
  | comment =>
    rcases hm' with ⟨body', rfl, hbody'⟩
    exact Nat.le_of_not_lt fun hgt => by
      injection heq' with _ htl
      have htl' : body ++ rem = body' ++ rest' := heq.symm.trans htl
      rcases List.append_eq_append_iff.mp htl' with ⟨s, h1, h2⟩ | ⟨s, h1, _⟩
      · cases s with
        | nil => rw [List.append_nil] at h1; rw [h1] at hgt; exact Nat.lt_irrefl _ hgt
        | cons d ds =>
          have hd := hbody' d (by rw [h1]; exact List.mem_append_right _ (List.mem_cons_self ..))
          rcases hstop d (by rw [h2]; rfl) with rfl | rfl
          · exact hd.2.1 rfl
          · exact hd.2.2 rfl
      · have := congrArg List.length h1; simp at hgt this; omega
  | ws =>
    have hw := matchItemR_head_char heq' hm'
    rcases hw with hw | hw | hw | hw <;> cases hw
  | tok t' =>
    exact False.elim (not_matchItemR_tok_of_ws_or_hash heq' hm' (Or.inr rfl))

private theorem greedyMatchR_single_delim {c : Char} {rest : List Char} {t : Terminal}
    (ht : (c = '(' ∧ t = .lparen) ∨ (c = ')' ∧ t = .rparen) ∨ (c = '=' ∧ t = .eq)) :
    GreedyMatchR (c :: rest) (.tok t) [c] rest := by
  refine ⟨rfl, ?_, ?_⟩
  · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro item' w' rest' heq' hm'
    have hch := matchItemR_head_char heq' hm'
    cases item' with
    | ws =>
      rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        (rcases hch with h | h | h | h <;> cases h)
    | comment =>
      rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases hch
    | tok t' =>
      cases t' with
      | lparen | rparen | eq =>
        have hw := matchItemR_head_class hm'; rw [hw]; exact Nat.le_refl 1
      | caret2 | fullIRI _ | quotedStr _ | langTag _ =>
        rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases hch
      | keyword _ | nat _ | prefixName _ | abbrevIRI _ _ | nodeID _ =>
        rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact False.elim (hch.2.2.1 (Or.inr (Or.inl rfl)))
        · exact False.elim (hch.2.2.1 (Or.inr (Or.inr (Or.inl rfl))))
        · exact False.elim (hch.2.2.1 (Or.inl rfl))

private theorem greedyMatchR_caret2 (rest : List Char) :
    GreedyMatchR ('^' :: '^' :: rest) (.tok .caret2) ['^', '^'] rest := by
  refine ⟨rfl, rfl, ?_⟩
  intro item' w' rest' heq' hm'
  have hch := matchItemR_head_char heq' hm'
  cases item' with
  | ws => rcases hch with h | h | h | h <;> cases h
  | comment => cases hch
  | tok t' =>
    cases t' with
    | caret2 => have hw := matchItemR_head_class hm'; rw [hw]; exact Nat.le_refl 2
    | lparen | rparen | eq | fullIRI _ | quotedStr _ | langTag _ => cases hch
    | keyword _ | nat _ | prefixName _ | abbrevIRI _ _ | nodeID _ =>
      exact False.elim (hch.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

private theorem greedyMatchR_fullIRI {rest iriChars rem : List Char}
    (hscan : scanIRIChars [] rest = .ok (iriChars, rem))
    (habs : IsAbsoluteIRI iriChars) :
    GreedyMatchR ('<' :: rest) (.tok (.fullIRI (String.ofList iriChars)))
      ('<' :: iriChars ++ ['>']) rem := by
  obtain ⟨body, heq, hno, hiri⟩ := (scanIRIChars_iff [] rest iriChars rem).mp hscan
  simp only [List.reverse_nil, List.nil_append] at hiri; subst hiri
  refine ⟨by
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    exact congrArg ('<' :: ·) heq,
    ⟨by simp, by simpa using habs⟩, ?_⟩
  intro item' w' rest' heq' hm'
  have hch := matchItemR_head_char heq' hm'
  cases item' with
  | ws => rcases hch with h | h | h | h <;> cases h
  | comment => cases hch
  | tok t' =>
    cases t' with
    | fullIRI iri' =>
      rcases hm' with ⟨rfl, habs'⟩
      injection heq' with _ htl
      have htl' : iriChars ++ '>' :: rem = iri'.toList ++ '>' :: rest' := by
        simpa [List.append_assoc] using heq.symm.trans htl
      have heqBody : iri'.toList = iriChars := by
        rcases List.append_eq_append_iff.mp htl' with ⟨s, h1, h2⟩ | ⟨s, h1, h2⟩
        · cases s with
          | nil => simpa using h1
          | cons d ds =>
            injection h2 with h0 _; subst h0
            exact False.elim (not_gt_of_isAbsoluteIRI habs' '>'
              (by rw [h1]; exact List.mem_append_right _ (List.mem_cons_self ..)) rfl)
        · cases s with
          | nil => simpa using h1.symm
          | cons d ds =>
            injection h2 with h0 _; subst h0
            exact False.elim (hno '>'
              (by rw [h1]; exact List.mem_append_right _ (List.mem_cons_self ..)) rfl)
      rw [heqBody]; exact Nat.le_refl _
    | lparen | rparen | eq | caret2 | quotedStr _ | langTag _ => cases hch
    | keyword _ | nat _ | prefixName _ | abbrevIRI _ _ | nodeID _ =>
      exact False.elim (hch.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

private theorem greedyMatchR_quotedStr {rest valChars rem : List Char}
    (hscan : scanQuotedChars [] rest = .ok (valChars, rem)) :
    ∃ raw, GreedyMatchR ('"' :: rest) (.tok (.quotedStr (String.ofList valChars)))
      ('"' :: raw ++ ['"']) rem := by
  obtain ⟨raw, valBody, heq, hbody, hval⟩ := (scanQuotedChars_iff [] rest valChars rem).mp hscan
  simp only [List.reverse_nil, List.nil_append] at hval; subst hval
  refine ⟨raw, by
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    exact congrArg ('"' :: ·) heq,
    ⟨raw, rfl, by simpa using hbody⟩, ?_⟩
  intro item' w' rest' heq' hm'
  have hch := matchItemR_head_char heq' hm'
  cases item' with
  | ws => rcases hch with h | h | h | h <;> cases h
  | comment => cases hch
  | tok t' =>
    cases t' with
    | quotedStr val' =>
      rcases hm' with ⟨raw', rfl, hbody'⟩
      injection heq' with _ htl
      have htl' : raw ++ '"' :: rem = raw' ++ '"' :: rest' := by
        simpa [List.append_assoc] using heq.symm.trans htl
      have := prefix_of_quotedStringBody hbody hbody' htl'
      subst this; exact Nat.le_refl _
    | lparen | rparen | eq | caret2 | fullIRI _ | langTag _ => cases hch
    | keyword _ | nat _ | prefixName _ | abbrevIRI _ _ | nodeID _ =>
      exact False.elim (hch.2.2.2.1 rfl)

private theorem greedyMatchR_langTag {rest : List Char}
    (hbcp : IsBCP47LanguageTag (spanLangChars [] rest).1) :
    GreedyMatchR ('@' :: rest) (.tok (.langTag (String.ofList (spanLangChars [] rest).1)))
      ('@' :: (spanLangChars [] rest).1) (spanLangChars [] rest).2 := by
  obtain ⟨mid, heq, h1, _, hstop⟩ := spanLangChars_spec [] rest
  simp only [List.reverse_nil, List.nil_append] at h1
  refine ⟨by rw [h1]; exact congrArg ('@' :: ·) heq, ⟨by simp, by simpa using hbcp⟩, ?_⟩
  intro item' w' rest' heq' hm'
  have hch := matchItemR_head_char heq' hm'
  cases item' with
  | ws => rcases hch with h | h | h | h <;> cases h
  | comment => cases hch
  | tok t' =>
    cases t' with
    | langTag tag' =>
      rcases hm' with ⟨rfl, hbcp'⟩
      obtain ⟨_, hchars'⟩ := isLangTagChar_of_bcp47LanguageTag hbcp'
      injection heq' with _ htl
      have htl' : mid ++ (spanLangChars [] rest).2 = tag'.toList ++ rest' := heq.symm.trans htl
      exact Nat.le_of_not_lt fun hlt => by
        have hgt : mid.length < tag'.toList.length := by
          simp [h1] at hlt; omega
        rcases List.append_eq_append_iff.mp htl' with ⟨s, h2, h3⟩ | ⟨s, h2, _⟩
        · cases s with
          | nil => rw [List.append_nil] at h2; rw [h2] at hgt; exact Nat.lt_irrefl _ hgt
          | cons d ds =>
            have hd := hchars' d (by rw [h2]; exact List.mem_append_right _ (List.mem_cons_self ..))
            rw [hstop d (by rw [h3]; rfl)] at hd; cases hd
        · have := congrArg List.length h2; simp at this; omega
    | lparen | rparen | eq | caret2 | fullIRI _ | quotedStr _ => cases hch
    | keyword _ | nat _ | prefixName _ | abbrevIRI _ _ | nodeID _ =>
      exact False.elim (hch.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))

private theorem greedyMatchR_word {c : Char} {rest : List Char} {tok : Token}
    (hc : IsE2LocalChar c)
    (hm : MatchItemR (.tok (toTerminal tok)) (spanE2Chars [c] rest).1) :
    GreedyMatchR (c :: rest) (.tok (toTerminal tok))
      (spanE2Chars [c] rest).1 (spanE2Chars [c] rest).2 := by
  obtain ⟨mid, heq, h1, _, hstop⟩ := spanE2Chars_spec [c] rest
  simp only [List.reverse_singleton, List.singleton_append] at h1
  refine ⟨by rw [h1]; exact congrArg (c :: ·) heq, hm, ?_⟩
  intro item' w' rest' heq' hm'
  have hch := matchItemR_head_char heq' hm'
  cases item' with
  | ws => exact False.elim (hc.2.1 hch)
  | comment => exact False.elim (hc.2.2.2.2 hch)
  | tok t' =>
    cases t' with
    | lparen => exact False.elim (hc.2.2.1 (hch ▸ Or.inr (Or.inl rfl)))
    | rparen => exact False.elim (hc.2.2.1 (hch ▸ Or.inr (Or.inr (Or.inl rfl))))
    | eq => exact False.elim (hc.2.2.1 (hch ▸ Or.inl rfl))
    | caret2 => exact False.elim (hc.2.2.1 (hch ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    | fullIRI _ => exact False.elim (hc.2.2.1 (hch ▸ Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | quotedStr _ => exact False.elim (hc.2.2.2.1 hch)
    | langTag _ => exact False.elim (hc.2.2.1 (hch ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    | keyword _ | nat _ | prefixName _ | abbrevIRI _ _ | nodeID _ =>
      obtain ⟨_, hall'⟩ := matchItemR_head_class hm'
      exact Nat.le_of_not_lt fun hlt => by
        have hgt : (c :: mid).length < w'.length := by rw [← h1]; exact hlt
        have heq2 : (c :: mid) ++ (spanE2Chars [c] rest).2 = w' ++ rest' :=
          (congrArg (c :: ·) heq).symm.trans heq'
        rcases List.append_eq_append_iff.mp heq2 with ⟨s, h2, h3⟩ | ⟨s, h2, _⟩
        · cases s with
          | nil => rw [List.append_nil] at h2; rw [h2] at hgt; exact Nat.lt_irrefl _ hgt
          | cons d ds =>
            have hd := hall' d (by rw [h2]; exact List.mem_append_right _ (List.mem_cons_self ..))
            exact hstop d (by rw [h3]; rfl) hd
        · have := congrArg List.length h2; simp at hgt this; omega

private theorem getLast?_append_singleton (xs : List Char) (b : Char) :
    (xs ++ [b]).getLast? = some b := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons a2 as2 => simp only [List.cons_append, List.getLast?_cons_cons]; exact ih

private theorem getLast?_cons_append_singleton (a b : Char) (xs : List Char) :
    (a :: (xs ++ [b])).getLast? = some b := by
  simpa [List.cons_append] using getLast?_append_singleton (a :: xs) b

/-! #### 6.1 Soundness (`tokenizeCharsGo = .ok ts → TokenizesR`) -/

private theorem dropWhileWS_len_le (cs : List Char) :
    (dropWhileWS cs).length ≤ cs.length := by
  obtain ⟨w, heq, _, _⟩ := dropWhileWS_spec cs
  have := congrArg List.length heq; simp at this; omega

private theorem skipCommentChars_len_le {cs rest : List Char}
    (h : skipCommentChars cs = .ok rest) : rest.length ≤ cs.length := by
  obtain ⟨body, heq, _, _⟩ := (skipCommentChars_iff cs rest).mp h
  have := congrArg List.length heq; simp at this; omega

private theorem scanIRIChars_len_lt {acc cs iri rest : List Char}
    (h : scanIRIChars acc cs = .ok (iri, rest)) : rest.length < cs.length := by
  obtain ⟨mid, heq, _, _⟩ := (scanIRIChars_iff acc cs iri rest).mp h
  have := congrArg List.length heq; simp at this; omega

private theorem scanQuotedChars_len_lt {acc cs val rest : List Char}
    (h : scanQuotedChars acc cs = .ok (val, rest)) : rest.length < cs.length := by
  obtain ⟨raw, _, heq, _, _⟩ := (scanQuotedChars_iff acc cs val rest).mp h
  have := congrArg List.length heq; simp at this; omega

private theorem spanLangChars_len_le (acc cs : List Char) :
    (spanLangChars acc cs).2.length ≤ cs.length := by
  obtain ⟨mid, heq, _, _, _⟩ := spanLangChars_spec acc cs
  have := congrArg List.length heq; simp at this; omega

private theorem spanE2Chars_len_le (acc cs : List Char) :
    (spanE2Chars acc cs).2.length ≤ cs.length := by
  obtain ⟨mid, heq, _, _, _⟩ := spanE2Chars_spec acc cs
  have := congrArg List.length heq; simp at this; omega

private theorem tokenizeCharsGo_sound_aux (n : Nat) :
    ∀ {cs : List Char} {acc ts : List Token}, cs.length ≤ n →
      tokenizeCharsGo cs acc = .ok ts →
      ∃ tail, ts = acc.reverse ++ tail ∧ TokenizesR cs (tail.map toTerminal) := by
  induction n with
  | zero =>
    intro cs acc ts hlen h
    cases cs with
    | nil =>
      simp [tokenizeCharsGo] at h; subst h
      exact ⟨[], by simp, .nil⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro cs acc ts hlen h
    cases cs with
    | nil =>
      simp [tokenizeCharsGo] at h; subst h
      exact ⟨[], by simp, .nil⟩
    | cons c rest =>
      unfold tokenizeCharsGo at h
      -- 1. Whitespace
      by_cases hws : isWSChar c = true
      · simp only [hws, ↓reduceIte] at h
        have hle := dropWhileWS_len_le rest
        obtain ⟨tail, rfl, htok⟩ := ih (by simp only [List.length_cons] at hlen; omega) h
        obtain ⟨w, hgm⟩ := greedyMatchR_ws ((isWSChar_iff c).mp hws)
        exact ⟨tail, rfl, .skipWS hgm htok⟩
      simp only [hws, Bool.false_eq_true, ↓reduceIte] at h
      -- 2. Comment
      by_cases hhash : c = '#'
      · subst hhash
        simp only [beq_self_eq_true, ↓reduceIte] at h
        split at h
        · cases h
        · rename_i rest' hc
          have hle := skipCommentChars_len_le hc
          obtain ⟨tail, rfl, htok⟩ := ih (by simp only [List.length_cons] at hlen; omega) h
          obtain ⟨w, hgm⟩ := greedyMatchR_comment hc
          exact ⟨tail, rfl, .skipComment hgm htok⟩
      simp only [beq_iff_eq, hhash, ↓reduceIte] at h
      -- 3. '('
      by_cases hlp : c = '('
      · subst hlp
        simp only [↓reduceIte] at h
        obtain ⟨tail, hts, htok⟩ := ih (by simp only [List.length_cons] at hlen; omega) h
        refine ⟨.lparen :: tail, by simpa [List.reverse_cons, List.append_assoc] using hts, ?_⟩
        exact .emitNoSep (greedyMatchR_single_delim (Or.inl ⟨rfl, rfl⟩))
          (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) htok
      simp only [hlp, ↓reduceIte] at h
      -- 4. ')'
      by_cases hrp : c = ')'
      · subst hrp
        simp only [↓reduceIte] at h
        obtain ⟨tail, hts, htok⟩ := ih (by simp only [List.length_cons] at hlen; omega) h
        refine ⟨.rparen :: tail, by simpa [List.reverse_cons, List.append_assoc] using hts, ?_⟩
        exact .emitNoSep (greedyMatchR_single_delim (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) htok
      simp only [hrp, ↓reduceIte] at h
      -- 5. '='
      by_cases heq : c = '='
      · subst heq
        simp only [↓reduceIte] at h
        obtain ⟨tail, hts, htok⟩ := ih (by simp only [List.length_cons] at hlen; omega) h
        refine ⟨.eq :: tail, by simpa [List.reverse_cons, List.append_assoc] using hts, ?_⟩
        exact .emitNoSep (greedyMatchR_single_delim (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          (Or.inl ⟨'=', rfl, Or.inl rfl⟩) htok
      simp only [heq, ↓reduceIte] at h
      -- 6. '^^'
      by_cases hcar : c = '^'
      · subst hcar
        simp only [↓reduceIte] at h
        split at h
        · rename_i rest'
          obtain ⟨tail, hts, htok⟩ := ih (by simp only [List.length_cons] at hlen; omega) h
          refine ⟨.caret2 :: tail, by simpa [List.reverse_cons, List.append_assoc] using hts, ?_⟩
          exact .emitNoSep (greedyMatchR_caret2 rest')
            (Or.inl ⟨'^', rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩) htok
        · cases h
      simp only [hcar, ↓reduceIte] at h
      -- 7. '<fullIRI>'
      by_cases hlt : c = '<'
      · subst hlt
        simp only [↓reduceIte] at h
        split at h
        · cases h
        · rename_i iriChars rest' hiri
          by_cases habs : isAbsoluteIRIChars iriChars = true
          · simp only [habs, ↓reduceIte] at h
            have hlt' := scanIRIChars_len_lt hiri
            obtain ⟨tail, hts, htok⟩ := ih (by simp only [List.length_cons] at hlen; omega) h
            refine ⟨.fullIRI (String.ofList iriChars) :: tail,
              by simpa [List.reverse_cons, List.append_assoc] using hts, ?_⟩
            have hgm := greedyMatchR_fullIRI hiri ((isAbsoluteIRIChars_iff iriChars).mp habs)
            exact .emitNoSep hgm
              (Or.inl ⟨'>', getLast?_cons_append_singleton '<' '>' iriChars,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) htok
          · simp only [habs, Bool.false_eq_true, ↓reduceIte] at h; cases h
      simp only [hlt, ↓reduceIte] at h
      -- 8. '"..."'
      by_cases hqt : c = '"'
      · subst hqt
        simp only [↓reduceIte] at h
        split at h
        · cases h
        · rename_i valChars rest' hq
          by_cases hb : isBoundaryHead rest' = true
          · simp only [hb, ↓reduceIte] at h
            have hlt' := scanQuotedChars_len_lt hq
            obtain ⟨tail, hts, htok⟩ := ih (by simp only [List.length_cons] at hlen; omega) h
            refine ⟨.quotedStr (String.ofList valChars) :: tail,
              by simpa [List.reverse_cons, List.append_assoc] using hts, ?_⟩
            obtain ⟨raw, hgm⟩ := greedyMatchR_quotedStr hq
            have hnd : ¬ EndsWithDelimiter ('"' :: raw ++ ['"']) := by
              rintro ⟨d, hlast, hd⟩
              rw [getLast?_append_singleton] at hlast
              injection hlast with hd'; subst hd'
              rcases hd with h | h | h | h | h | h | h <;> cases h
            exact tokenizesR_emit_boundary hgm hnd htok hb
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h; cases h
      simp only [hqt, ↓reduceIte] at h
      -- 9. '@langTag'
      by_cases hat : c = '@'
      · subst hat
        simp only [↓reduceIte] at h
        by_cases hemp : (spanLangChars [] rest).1.isEmpty = true
        · simp only [hemp, ↓reduceIte] at h; cases h
        simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hbcp : isBCP47LanguageTagChars (spanLangChars [] rest).1 = true
        · simp only [hbcp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hb : isBoundaryHead (spanLangChars [] rest).2 = true
          · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have hle := spanLangChars_len_le [] rest
            obtain ⟨tail, hts, htok⟩ := ih (by simp only [List.length_cons] at hlen; omega) h
            refine ⟨.langTag (String.ofList (spanLangChars [] rest).1) :: tail,
              by simpa [List.reverse_cons, List.append_assoc] using hts, ?_⟩
            have hbcpProp := (isBCP47LanguageTagChars_iff _).mp hbcp
            have hgm := greedyMatchR_langTag hbcpProp
            obtain ⟨hne, hchars⟩ := isLangTagChar_of_bcp47LanguageTag hbcpProp
            have hnd : ¬ EndsWithDelimiter ('@' :: (spanLangChars [] rest).1) := by
              rintro ⟨d, hlast, hd⟩
              have hmem : d ∈ (spanLangChars [] rest).1 := by
                cases hsp : (spanLangChars [] rest).1 with
                | nil => exact False.elim (hne hsp)
                | cons a as =>
                  rw [hsp] at hlast
                  simp only [List.getLast?_cons_cons] at hlast
                  exact List.mem_of_getLast? hlast
              have hltc := hchars d hmem
              rw [not_isLangTagChar_boundary (Or.inl hd)] at hltc; cases hltc
            exact tokenizesR_emit_boundary hgm hnd htok hb
          · simp only [Bool.eq_false_iff.mpr hb, Bool.not_false, ↓reduceIte] at h; cases h
        · simp only [Bool.eq_false_iff.mpr hbcp, Bool.not_false, ↓reduceIte] at h; cases h
      simp only [hat, ↓reduceIte] at h
      -- 10. E2 word token
      by_cases he2 : isE2LocalChar c = true
      · simp only [he2, ↓reduceIte] at h
        by_cases hb : isBoundaryHead (spanE2Chars [c] rest).2 = true
        · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hcw : classifyWord (spanE2Chars [c] rest).1 with
          | error e => simp [hcw] at h
          | ok tok =>
            simp only [hcw] at h
            have hle := spanE2Chars_len_le [c] rest
            obtain ⟨tail, hts, htok⟩ := ih (by simp only [List.length_cons] at hlen; omega) h
            refine ⟨tok :: tail, by simpa [List.reverse_cons, List.append_assoc] using hts, ?_⟩
            obtain ⟨mid, _, h1, hallMid, _⟩ := spanE2Chars_spec [c] rest
            simp only [List.reverse_singleton, List.singleton_append] at h1
            have hneW : (spanE2Chars [c] rest).1 ≠ [] := by rw [h1]; exact List.cons_ne_nil _ _
            have hallW : ∀ x ∈ (spanE2Chars [c] rest).1, IsE2LocalChar x := by
              intro x hx; rw [h1] at hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact (isE2LocalChar_iff x).mp he2
              · exact hallMid x hx
            have hm := (classifyWord_iff hneW hallW tok).mp hcw
            have hgm := greedyMatchR_word ((isE2LocalChar_iff c).mp he2) hm
            have hnd : ¬ EndsWithDelimiter (spanE2Chars [c] rest).1 :=
              not_endsWithDelimiter_of_no_delim (fun x hx => (hallW x hx).2.2.1)
            exact tokenizesR_emit_boundary hgm hnd htok hb
        · simp only [Bool.eq_false_iff.mpr hb, Bool.not_false, ↓reduceIte] at h; cases h
      · simp only [he2, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem tokenize_sound {s : String} {ts : List Token}
    (h : tokenize s = .ok ts) : TokenizesR s.toList (ts.map toTerminal) := by
  obtain ⟨tail, rfl, htok⟩ := tokenizeCharsGo_sound_aux s.toList.length (Nat.le_refl _) h
  simpa using htok

/-! #### 6.2 Completeness (`TokenizesR → tokenizeCharsGo = .ok ts`) -/

private theorem matchItemR_tok_head_isXMLChar {c0 : Char} {cs0 w rest : List Char}
    {t : Terminal} (hgm : GreedyMatchR (c0 :: cs0) (.tok t) w rest) : IsXMLChar c0 := by
  have hc := matchItemR_head_class hgm.2.1
  have he := hgm.1
  cases t with
  | lparen | rparen | eq | caret2 =>
    rw [hc] at he; injection he with h1 _; subst h1
    exact (isXMLChar_iff _).mp (by decide)
  | fullIRI _ | quotedStr _ | langTag _ =>
    rcases hc with ⟨_, hw⟩; rw [hw] at he; injection he with h1 _; subst h1
    exact (isXMLChar_iff _).mp (by decide)
  | keyword _ | nat _ | prefixName _ | abbrevIRI _ _ | nodeID _ =>
    rcases hc with ⟨hne, hall⟩
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons d ds =>
      injection he with h1 _; subst h1
      exact (hall c0 (List.mem_cons_self ..)).1

private theorem tokenizesR_head_isXMLChar {c0 : Char} {cs0 : List Char} {ts : List Terminal}
    (h : TokenizesR (c0 :: cs0) ts) : IsXMLChar c0 := by
  cases h with
  | skipWS hgm _ =>
    obtain ⟨_, _, hw, hws⟩ := matchItemR_head_class hgm.2.1
    have h0 := hgm.1; rw [hw] at h0; injection h0 with h1 _; subst h1
    rcases hws with rfl | rfl | rfl | rfl <;> exact (isXMLChar_iff _).mp (by decide)
  | skipComment hgm _ =>
    obtain ⟨_, hw⟩ := matchItemR_head_class hgm.2.1
    have h0 := hgm.1; rw [hw] at h0; injection h0 with h1 _; subst h1
    exact (isXMLChar_iff _).mp (by decide)
  | emitNoSep hgm _ _ => exact matchItemR_tok_head_isXMLChar hgm
  | emitWithSep hgm _ _ _ _ _ _ => exact matchItemR_tok_head_isXMLChar hgm

private theorem boundaryHead_of_sep {rest wSep rest' : List Char} {sep : LexItem}
    (hsep : sep = .ws ∨ sep = .comment) (hgm : GreedyMatchR rest sep wSep rest') :
    isBoundaryHead rest = true := by
  rw [isBoundaryHead_iff]
  right; right
  rcases hgm with ⟨heq, hm, _⟩
  rcases hsep with rfl | rfl
  · obtain ⟨c, r, rfl, hw⟩ := matchItemR_head_class hm
    exact ⟨c, by rw [heq]; rfl, Or.inl hw⟩
  · obtain ⟨r, rfl⟩ := matchItemR_head_class hm
    exact ⟨'#', by rw [heq]; rfl, Or.inr rfl⟩

private theorem step_sep {cs w rest : List Char} {sep : LexItem} {ts : List Terminal}
    (hsep : sep = .ws ∨ sep = .comment)
    (hgm : GreedyMatchR cs sep w rest)
    (htok : TokenizesR rest ts)
    (ih : ∀ acc, tokenizeCharsGo rest acc = .ok (acc.reverse ++ ts.map ofTerminal))
    (acc : List Token) :
    tokenizeCharsGo cs acc = .ok (acc.reverse ++ ts.map ofTerminal) := by
  rcases hsep with rfl | rfl
  · rcases hgm with ⟨heq, hm, hmax⟩
    obtain ⟨c, r, hw, hc⟩ := matchItemR_head_class hm
    have hcs : cs = c :: (r ++ rest) := by rw [heq, hw]; rfl
    obtain ⟨w0, hgm0⟩ := greedyMatchR_ws (rest := r ++ rest) hc
    have ⟨_, hrest_eq⟩ := greedyMatchR_unique ⟨heq, hm, hmax⟩ (hcs ▸ hgm0)
    rw [hcs]
    unfold tokenizeCharsGo
    simp only [(isWSChar_iff c).mpr hc, ↓reduceIte, ← hrest_eq]
    exact ih acc
  · rcases hgm with ⟨heq, hm, hmax⟩
    rcases hm with ⟨body, rfl, hbody⟩
    have hstop : ∀ c, rest.head? = some c → c = '\n' ∨ c = '\r' := by
      intro c hc
      cases rest with
      | nil => simp at hc
      | cons c0 cs0 =>
        simp at hc; subst hc
        by_cases h1 : c0 = '\n'
        · exact Or.inl h1
        · by_cases h2 : c0 = '\r'
          · exact Or.inr h2
          · have hxml := tokenizesR_head_isXMLChar htok
            have hlen := hmax .comment ('#' :: body ++ [c0]) cs0
              (by simp [heq, List.append_assoc])
              ⟨body ++ [c0], by simp, fun x hx => by
                rcases List.mem_append.mp hx with hx | hx
                · exact hbody x hx
                · simp at hx; subst hx; exact ⟨hxml, h1, h2⟩⟩
            simp at hlen; omega
    have hskip : skipCommentChars (body ++ rest) = .ok rest :=
      (skipCommentChars_iff (body ++ rest) rest).mpr ⟨body, rfl, hbody, hstop⟩
    rw [heq]; simp only [List.cons_append]
    unfold tokenizeCharsGo
    have hnotws : isWSChar '#' = false := rfl
    simp only [hnotws, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    split
    · rename_i e h'; rw [hskip] at h'; cases h'
    · rename_i rest' h'; rw [hskip] at h'; injection h' with h''; subst h''; exact ih acc

private theorem tokenizeCharsGo_lt_ok {rest iriChars rest' : List Char} {acc : List Token}
    (hscan : scanIRIChars [] rest = .ok (iriChars, rest'))
    (habs : isAbsoluteIRIChars iriChars = true) :
    tokenizeCharsGo ('<' :: rest) acc =
      tokenizeCharsGo rest' (.fullIRI (String.ofList iriChars) :: acc) := by
  conv => lhs; unfold tokenizeCharsGo
  simp only [show isWSChar '<' = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ('<' == '#') = false from rfl, show ('<' == '(') = false from rfl,
    show ('<' == ')') = false from rfl, show ('<' == '=') = false from rfl,
    show ('<' == '^') = false from rfl, beq_self_eq_true]
  split
  · rename_i e h; rw [hscan] at h; cases h
  · rename_i ic r' h
    rw [hscan] at h; injection h with h'; injection h' with h1 h2; subst h1; subst h2
    simp only [habs, ↓reduceIte]

private theorem tokenizeCharsGo_quote_ok {rest valChars rest' : List Char} {acc : List Token}
    (hscan : scanQuotedChars [] rest = .ok (valChars, rest'))
    (hbd : isBoundaryHead rest' = true) :
    tokenizeCharsGo ('"' :: rest) acc =
      tokenizeCharsGo rest' (.quotedStr (String.ofList valChars) :: acc) := by
  conv => lhs; unfold tokenizeCharsGo
  simp only [show isWSChar '"' = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ('"' == '#') = false from rfl, show ('"' == '(') = false from rfl,
    show ('"' == ')') = false from rfl, show ('"' == '=') = false from rfl,
    show ('"' == '^') = false from rfl, show ('"' == '<') = false from rfl, beq_self_eq_true]
  split
  · rename_i e h; rw [hscan] at h; cases h
  · rename_i vc r' h
    rw [hscan] at h; injection h with h'; injection h' with h1 h2; subst h1; subst h2
    simp only [hbd, ↓reduceIte]

private theorem tokenizeCharsGo_at (rest : List Char) (acc : List Token) :
    tokenizeCharsGo ('@' :: rest) acc =
      let pair := spanLangChars [] rest
      if pair.1.isEmpty then
        .error "invalid language tag after '@' (no whitespace allowed after '@')"
      else if !isBCP47LanguageTagChars pair.1 then
        .error s!"invalid BCP 47 language tag '@{String.ofList pair.1}'"
      else if !isBoundaryHead pair.2 then
        .error s!"missing whitespace or delimiter after language tag '@{String.ofList pair.1}'"
      else
        tokenizeCharsGo pair.2 (.langTag (String.ofList pair.1) :: acc) := by
  conv => lhs; unfold tokenizeCharsGo
  rfl

private theorem step_tok {cs w rest : List Char} {t : Terminal} {ts : List Terminal}
    (hgm : GreedyMatchR cs (.tok t) w rest)
    (hb : EndsWithDelimiter w ∨ isBoundaryHead rest = true)
    (ih : ∀ acc, tokenizeCharsGo rest acc = .ok (acc.reverse ++ ts.map ofTerminal))
    (acc : List Token) :
    tokenizeCharsGo cs acc = .ok (acc.reverse ++ (t :: ts).map ofTerminal) := by
  rcases hgm with ⟨heq, hm, hmax⟩
  cases t with
  | lparen =>
    rcases hm with rfl; rw [heq]; unfold tokenizeCharsGo
    simp [isWSChar, ih, List.reverse_cons, List.append_assoc, ofTerminal]
  | rparen =>
    rcases hm with rfl; rw [heq]; unfold tokenizeCharsGo
    simp [isWSChar, ih, List.reverse_cons, List.append_assoc, ofTerminal]
  | eq =>
    rcases hm with rfl; rw [heq]; unfold tokenizeCharsGo
    simp [isWSChar, ih, List.reverse_cons, List.append_assoc, ofTerminal]
  | caret2 =>
    rcases hm with rfl; rw [heq]; unfold tokenizeCharsGo
    simp [isWSChar, ih, List.reverse_cons, List.append_assoc, ofTerminal]
  | fullIRI iri =>
    rcases hm with ⟨rfl, habs⟩
    rw [heq]; simp only [List.cons_append, List.append_assoc, List.nil_append]
    have hscan : scanIRIChars [] (iri.toList ++ '>' :: rest) = .ok (iri.toList, rest) :=
      (scanIRIChars_iff [] _ iri.toList rest).mpr
        ⟨iri.toList, rfl, not_gt_of_isAbsoluteIRI habs, by simp⟩
    rw [tokenizeCharsGo_lt_ok hscan ((isAbsoluteIRIChars_iff iri.toList).mpr habs),
      String.ofList_toList, ih]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      ofTerminal]
  | quotedStr val =>
    rcases hm with ⟨raw, rfl, hbody⟩
    have hbd : isBoundaryHead rest = true := by
      rcases hb with ⟨d, hlast, hd⟩ | hb
      · rw [getLast?_append_singleton] at hlast
        injection hlast with hd'; subst hd'
        rcases hd with h | h | h | h | h | h | h <;> cases h
      · exact hb
    rw [heq]; simp only [List.cons_append, List.append_assoc, List.nil_append]
    have hscan : scanQuotedChars [] (raw ++ '"' :: rest) = .ok (val.toList, rest) :=
      (scanQuotedChars_iff [] _ val.toList rest).mpr ⟨raw, val.toList, rfl, hbody, by simp⟩
    rw [tokenizeCharsGo_quote_ok hscan hbd, String.ofList_toList, ih]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      ofTerminal]
  | langTag tag =>
    rcases hm with ⟨rfl, hbcp⟩
    obtain ⟨hne, hchars⟩ := isLangTagChar_of_bcp47LanguageTag hbcp
    have hbd : isBoundaryHead rest = true := by
      rcases hb with ⟨d, hlast, hd⟩ | hb
      · have hmem : d ∈ tag.toList := by
          cases htl : tag.toList with
          | nil => exact False.elim (hne htl)
          | cons a as =>
            rw [htl] at hlast; simp only [List.getLast?_cons_cons] at hlast
            exact List.mem_of_getLast? hlast
        have := hchars d hmem
        rw [not_isLangTagChar_boundary (Or.inl hd)] at this; cases this
      · exact hb
    have hstop : ∀ c, rest.head? = some c → isLangTagChar c = false := by
      intro c hc
      rcases (isBoundaryHead_iff rest).mp hbd with rfl | ⟨d, hd1, hd2⟩ | ⟨d, hd1, hd2⟩
      · simp at hc
      · rw [hc] at hd1; injection hd1 with h0; subst h0
        exact not_isLangTagChar_boundary (Or.inl hd2)
      · rw [hc] at hd1; injection hd1 with h0; subst h0
        exact not_isLangTagChar_boundary (Or.inr hd2)
    have hspan : spanLangChars [] (tag.toList ++ rest) = (tag.toList, rest) := by
      obtain ⟨mid, heqm, h1, hallm, hstopm⟩ := spanLangChars_spec [] (tag.toList ++ rest)
      have hmid_eq : mid = tag.toList := by
        rcases List.append_eq_append_iff.mp heqm with ⟨s, h2, h3⟩ | ⟨s, h2, h3⟩
        · cases s with
          | nil => simpa using h2
          | cons d ds =>
            have := hallm d (by rw [h2]; exact List.mem_append_right _ (List.mem_cons_self ..))
            rw [hstop d (by rw [h3]; rfl)] at this; cases this
        · cases s with
          | nil => simpa using h2.symm
          | cons d ds =>
            have := hchars d (by rw [h2]; exact List.mem_append_right _ (List.mem_cons_self ..))
            rw [hstopm d (by rw [h3]; rfl)] at this; cases this
      subst hmid_eq
      have hrest_eq : (spanLangChars [] (tag.toList ++ rest)).2 = rest :=
        (List.append_cancel_left heqm).symm
      exact Prod.ext (by simpa using h1) hrest_eq
    rw [heq]; simp only [List.cons_append]
    rw [tokenizeCharsGo_at]
    have hneBool : tag.toList.isEmpty = false := by
      cases htl : tag.toList with
      | nil => exact False.elim (hne htl)
      | cons _ _ => rfl
    simp only [hspan, hneBool, Bool.false_eq_true, ↓reduceIte,
      (isBCP47LanguageTagChars_iff _).mpr hbcp, Bool.not_true, hbd, String.ofList_toList, ih,
      List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, ofTerminal]
  | keyword _ | nat _ | prefixName _ | abbrevIRI _ _ | nodeID _ =>
    have ⟨hne, hall⟩ := matchItemR_head_class hm
    have hbd : isBoundaryHead rest = true := by
      rcases hb with ⟨d, hlast, hd⟩ | hb
      · exact False.elim ((hall d (List.mem_of_getLast? hlast)).2.2.1 hd)
      · exact hb
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons c0 wRest =>
      have hc0 : IsE2LocalChar c0 := hall c0 (List.mem_cons_self ..)
      have hstop : ∀ c, rest.head? = some c → ¬ IsE2LocalChar c := by
        intro c hc
        rcases (isBoundaryHead_iff rest).mp hbd with rfl | ⟨d, hd1, hd2⟩ | ⟨d, hd1, hd2⟩
        · simp at hc
        · rw [hc] at hd1; injection hd1 with h0; subst h0
          exact not_isE2LocalChar_boundary (Or.inl hd2)
        · rw [hc] at hd1; injection hd1 with h0; subst h0
          exact not_isE2LocalChar_boundary (Or.inr hd2)
      have hspan : spanE2Chars [c0] (wRest ++ rest) = (c0 :: wRest, rest) := by
        obtain ⟨mid, heqm, h1, hallm, hstopm⟩ := spanE2Chars_spec [c0] (wRest ++ rest)
        have hmid_eq : mid = wRest := by
          rcases List.append_eq_append_iff.mp heqm with ⟨s, h2, h3⟩ | ⟨s, h2, h3⟩
          · cases s with
            | nil => simpa using h2
            | cons d ds =>
              exact False.elim (hstop d (by rw [h3]; rfl)
                (hallm d (by rw [h2]; exact List.mem_append_right _ (List.mem_cons_self ..))))
          · cases s with
            | nil => simpa using h2.symm
            | cons d ds =>
              exact False.elim (hstopm d (by rw [h3]; rfl)
                (hall d (List.mem_cons_of_mem _
                  (by rw [h2]; exact List.mem_append_right _ (List.mem_cons_self ..)))))
        subst hmid_eq
        have hrest_eq : (spanE2Chars [c0] (mid ++ rest)).2 = rest :=
          (List.append_cancel_left heqm).symm
        exact Prod.ext (by simpa using h1) hrest_eq
      have hcw : classifyWord (c0 :: wRest) = .ok (ofTerminal _) :=
        (classifyWord_iff hne hall (ofTerminal _)).mpr (by simpa [toTerminal_ofTerminal] using hm)
      rw [heq]; simp only [List.cons_append]
      unfold tokenizeCharsGo
      have hnotWS : isWSChar c0 = false :=
        Bool.eq_false_iff.mpr fun h => hc0.2.1 ((isWSChar_iff c0).mp h)
      have hneHash : c0 ≠ '#' := hc0.2.2.2.2
      have hneLP : c0 ≠ '(' := fun h => hc0.2.2.1 (h ▸ Or.inr (Or.inl rfl))
      have hneRP : c0 ≠ ')' := fun h => hc0.2.2.1 (h ▸ Or.inr (Or.inr (Or.inl rfl)))
      have hneEq : c0 ≠ '=' := fun h => hc0.2.2.1 (h ▸ Or.inl rfl)
      have hneCar : c0 ≠ '^' :=
        fun h => hc0.2.2.1 (h ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      have hneLT : c0 ≠ '<' := fun h => hc0.2.2.1 (h ▸ Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hneQt : c0 ≠ '"' := hc0.2.2.2.1
      have hneAt : c0 ≠ '@' :=
        fun h => hc0.2.2.1 (h ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      simp only [hnotWS, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
        hneHash, hneLP, hneRP, hneEq, hneCar, hneLT, hneQt, hneAt,
        (isE2LocalChar_iff c0).mpr hc0, hspan, hbd, Bool.not_true, hcw, ih,
        List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem tokenizeCharsGo_complete_aux {cs : List Char} {ts : List Terminal}
    (h : TokenizesR cs ts) :
    ∀ acc : List Token, tokenizeCharsGo cs acc = .ok (acc.reverse ++ ts.map ofTerminal) := by
  induction h with
  | nil =>
    intro acc; simp [tokenizeCharsGo]
  | skipWS hgm htok ih =>
    exact step_sep (Or.inl rfl) hgm htok ih
  | skipComment hgm htok ih =>
    exact step_sep (Or.inr rfl) hgm htok ih
  | @emitNoSep _ _ w rest _ hgm hcond _ ih =>
    have hb : EndsWithDelimiter w ∨ isBoundaryHead rest = true := by
      rcases hcond with h1 | rfl | h3
      · exact Or.inl h1
      · exact Or.inr rfl
      · exact Or.inr ((isBoundaryHead_iff rest).mpr (Or.inr (Or.inl h3)))
    exact step_tok hgm hb ih
  | emitWithSep hgm _ _ _ hsep hgmSep htok' ih =>
    exact step_tok hgm (Or.inr (boundaryHead_of_sep hsep hgmSep))
      (step_sep hsep hgmSep htok' ih)

theorem tokenize_complete {s : String} {ts : List Terminal}
    (h : TokenizesR s.toList ts) : tokenize s = .ok (ts.map ofTerminal) := by
  simpa [tokenize] using tokenizeCharsGo_complete_aux h []

/-- **Main Lexer Theorem**: `FunctionalSyntax.tokenize` is an exact decision procedure for
    `FunctionalSyntaxSpec.TokenizesR` (up to the `Token ≃ Terminal` bijection `toTerminal`). -/
theorem tokenize_iff (s : String) (ts : List Token) :
    tokenize s = .ok ts ↔ TokenizesR s.toList (ts.map toTerminal) := by
  constructor
  · exact tokenize_sound
  · intro h
    have hc := tokenize_complete h
    rw [map_ofTerminal_toTerminal] at hc
    exact hc

end Sabrina.OWL2.FunctionalSyntaxComplete
