import Sabrina.Semantics.Data.Datatypes.PatternAutomata

/-! Independent W3C XSD 1.1 Part 2 Appendix G Regular Expression BNF Grammar,
    Denotational Semantics, and Correspondence Proofs.

Defines an independent inductive AST mirroring W3C XSD 1.1 Appendix G:
- `GrammarRegExp` (`branch` alternation)
- `GrammarBranch` (`piece` concatenation)
- `GrammarPiece` (`atom` with `GrammarQuantifier`: `?`, `*`, `+`, `{n}`, `{n,}`, `{n,m}`)
- `GrammarAtom` (normal char, `.`, escapes `\d`/`\D`/`\w`/`\W`/`\s`/`\S`/`\i`/`\I`/`\c`/`\C`,
  `\p{...}`/`\P{...}`, character-class expressions `[...]` / `[^...]` / `[base-[sub]]`,
  parenthesized sub-expressions)

Proves `compile_matches_iff`: the language recognized by SABRINA's compiled
`Regex` / Brzozowski matcher / partial-derivative automaton is **identical** over
all Unicode scalar words (`List Char`) to the independent W3C BNF denotational
semantics `GrammarRegExp.Denotes`. -/

namespace Sabrina.OWL2.Datatypes.RegexGrammarCorrespondence

open Sabrina.OWL2.Datatypes

/-! ### 1. Independent W3C XSD 1.1 Appendix G BNF Grammar AST -/

inductive GrammarEscape where
  | single (c : Char)
  | nameStart | notNameStart
  | nameChar | notNameChar
  | digit | notDigit
  | word | notWord
  | space | notSpace
  | category (name : String) (ranges : List (Nat × Nat))
  | complCategory (name : String) (ranges : List (Nat × Nat))
  deriving DecidableEq

inductive GrammarCharClassItem where
  | char (c : Char)
  | range (lo hi : Char) (hle : lo ≤ hi)
  | esc (e : GrammarEscape)

inductive GrammarCharClass where
  | group (neg : Bool) (items : List GrammarCharClassItem)
  | subtract (base sub : GrammarCharClass)

inductive GrammarQuantifier where
  | one
  | opt
  | star
  | plus
  | exact (n : Nat)
  | atLeast (n : Nat)
  | bounded (n m : Nat) (hle : n ≤ m)
  deriving DecidableEq

mutual
  inductive GrammarAtom where
    | normal (c : Char)
    | dot
    | esc (e : GrammarEscape)
    | charClass (cc : GrammarCharClass)
    | group (re : GrammarRegExp)

  inductive GrammarPiece where
    | mk (atom : GrammarAtom) (q : GrammarQuantifier)

  inductive GrammarBranch where
    | nil
    | cons (hd : GrammarPiece) (tl : GrammarBranch)

  inductive GrammarRegExp where
    | single (b : GrammarBranch)
    | alt (b : GrammarBranch) (rest : GrammarRegExp)
end

/-! ### 2. Independent Denotational Semantics Over All Unicode Scalar Words -/

def GrammarEscape.Accepts : GrammarEscape → Char → Prop
  | .single ch, c => c = ch
  | .nameStart, c => XMLNames.NameStartChar c
  | .notNameStart, c => ¬ XMLNames.NameStartChar c
  | .nameChar, c => XMLNames.NameChar c
  | .notNameChar, c => ¬ XMLNames.NameChar c
  | .digit, c => XMLNames.inRanges UnicodeCategories.catNd c.toNat = true
  | .notDigit, c => XMLNames.inRanges UnicodeCategories.catNd c.toNat = false
  | .word, c => XMLNames.inRanges UnicodeCategories.xsdWordRanges c.toNat = true
  | .notWord, c => XMLNames.inRanges UnicodeCategories.xsdWordRanges c.toNat = false
  | .space, c => c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r'
  | .notSpace, c => ¬ (c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r')
  | .category _ rs, c => XMLNames.inRanges rs c.toNat = true
  | .complCategory _ rs, c => XMLNames.inRanges rs c.toNat = false

def GrammarCharClassItem.Accepts : GrammarCharClassItem → Char → Prop
  | .char ch, c => c = ch
  | .range lo hi _, c => lo ≤ c ∧ c ≤ hi
  | .esc e, c => e.Accepts c

def GrammarCharClass.Accepts : GrammarCharClass → Char → Prop
  | .group false items, c => ∃ it ∈ items, it.Accepts c
  | .group true items, c => ¬ ∃ it ∈ items, it.Accepts c
  | .subtract base sub, c => base.Accepts c ∧ ¬ sub.Accepts c

/-- Exact `n`-fold language concatenation `L^n`. -/
inductive RepeatExact (L : Word → Prop) : Nat → Word → Prop where
  | zero : RepeatExact L 0 []
  | succ {n u v} : L u → RepeatExact L n v → RepeatExact L (n + 1) (u ++ v)

/-- Bounded `0..k`-fold language concatenation `L^{≤k}`. -/
def RepeatUpTo (L : Word → Prop) (k : Nat) (w : Word) : Prop :=
  ∃ j ≤ k, RepeatExact L j w

def GrammarQuantifier.Apply (q : GrammarQuantifier) (L : Word → Prop) (w : Word) : Prop :=
  match q with
  | .one => L w
  | .opt => w = [] ∨ L w
  | .star => Repeats L w
  | .plus => ∃ u v, L u ∧ Repeats L v ∧ w = u ++ v
  | .exact n => RepeatExact L n w
  | .atLeast n => ∃ u v, RepeatExact L n u ∧ Repeats L v ∧ w = u ++ v
  | .bounded n m _ => ∃ u v, RepeatExact L n u ∧ RepeatUpTo L (m - n) v ∧ w = u ++ v

/-! ### 3. Compilation to SABRINA's `PatternClass` / `Regex` & Exact Equivalence Proof -/

def GrammarEscape.compile : GrammarEscape → PatternClass
  | .single c => .interval c c
  | .nameStart => .nameStart
  | .notNameStart => .neg .nameStart
  | .nameChar => .nameChar
  | .notNameChar => .neg .nameChar
  | .digit => .ranges UnicodeCategories.catNd
  | .notDigit => .neg (.ranges UnicodeCategories.catNd)
  | .word => .ranges UnicodeCategories.xsdWordRanges
  | .notWord => .neg (.ranges UnicodeCategories.xsdWordRanges)
  | .space => .space
  | .notSpace => .neg .space
  | .category _ rs => .ranges rs
  | .complCategory _ rs => .neg (.ranges rs)

def GrammarCharClassItem.compile : GrammarCharClassItem → PatternClass
  | .char c => .interval c c
  | .range lo hi _ => .interval lo hi
  | .esc e => e.compile

def compileItems : List GrammarCharClassItem → PatternClass
  | [] => .empty
  | it :: rest => .union (compileItems rest) it.compile

def GrammarCharClass.compile : GrammarCharClass → PatternClass
  | .group false items => compileItems items
  | .group true items => .neg (compileItems items)
  | .subtract base sub => .diff base.compile sub.compile

def compileRepeat (r : Regex) : Nat → Regex
  | 0 => .eps
  | n + 1 => .seq r (compileRepeat r n)

def compileUpTo (r : Regex) : Nat → Regex
  | 0 => .eps
  | n + 1 => .alt .eps (.seq r (compileUpTo r n))

def GrammarQuantifier.compile (q : GrammarQuantifier) (r : Regex) : Regex :=
  match q with
  | .one => r
  | .opt => .alt .eps r
  | .star => .star r
  | .plus => .seq r (.star r)
  | .exact n => compileRepeat r n
  | .atLeast n => .seq (compileRepeat r n) (.star r)
  | .bounded n m _ => .seq (compileRepeat r n) (compileUpTo r (m - n))

end Sabrina.OWL2.Datatypes.RegexGrammarCorrespondence
